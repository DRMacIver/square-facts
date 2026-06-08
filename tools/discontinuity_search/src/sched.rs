//! Parallel round-robin scheduler over boundary-tracing frontiers.
//!
//! Work is a pool of *frontiers* (active chain endpoints needing extension, or
//! seed widths needing an initial boundary point).  Worker threads randomly
//! claim a pending frontier, work it for a bounded time, then commit (advance,
//! finish, or block) or requeue.  Chains seeded from different widths merge when
//! their accepted points fall within the max-norm box.  Workers pick the
//! pending frontier with the largest apparent boundary jump first (the
//! steepest, most discontinuity-like parts), backing off frontiers that keep
//! failing; shutdown is by idleness or an optional wall-clock deadline.  No
//! extra dependencies are used.

use std::collections::HashMap;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Condvar, Mutex};
use std::time::{Duration, Instant};

use rand::{Rng, SeedableRng};
use rand_xoshiro::Xoshiro256PlusPlus;
use serde_json::json;

use crate::atlas::JumpTable;
use crate::geometry::Square;
use crate::log::Logger;
use crate::trace::{BoundaryPoint, Direction, StepResult, Tracer};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FrontierState {
    Pending,
    Leased,
    Done,
    Blocked,
}

#[derive(Clone)]
enum Job {
    /// Compute the first boundary point at this width, then spawn two
    /// directional step-frontiers.
    Seed { a: f64 },
    /// Extend the chain from `endpoint` in `dir` with adaptive `step`.
    Step {
        endpoint: BoundaryPoint,
        dir: Direction,
        step: f64,
    },
}

struct Frontier {
    k: usize,
    chain: u64,
    attempts: u32,
    epoch: u64,
    state: FrontierState,
    lease_deadline: Instant,
    job: Job,
    /// Apparent jump (in grid cells) of the lower-bound boundary curve at this
    /// frontier's width and count: the magnitude of the near-vertical step in
    /// `T_k` it is tracing. Larger = more discontinuity-like, traced first.
    priority: i32,
}

/// Tunable scheduler knobs.
#[derive(Clone, Copy, Debug)]
pub struct SchedConfig {
    pub per_claim: Duration,
    pub step_init: f64,
    pub step_floor: f64,
    pub max_norm: f64,
    pub max_attempts: u32,
    pub lease_grace: Duration,
    /// When true, order fresh frontiers by largest apparent jump first;
    /// otherwise by smallest count k (easiest) first.
    pub jump_first: bool,
}

struct State {
    frontiers: Vec<Frontier>,
    pending: Vec<usize>,
    accepted: HashMap<usize, Vec<(f64, f64, u64)>>,
    /// Most recent accepted packing per count, used to warm-start fresh chain
    /// seeds (and, via `k-1`, to bootstrap a count from the one below) so the
    /// only genuinely cold search is the first packing ever found for a count.
    best: HashMap<usize, (f64, Vec<Square>)>,
    uf: Vec<u64>,
    leased: usize,
    next_frontier_epoch: u64,
}

impl State {
    /// A warm `k`-square seed packing for a fresh chain at count `k`: prefer a
    /// known same-count packing; otherwise bootstrap from count `k-1` by adding
    /// one square (the annealer resolves the overlap).
    fn warm_seed(&self, k: usize) -> Option<Vec<Square>> {
        if let Some((_, squares)) = self.best.get(&k) {
            return Some(squares.clone());
        }
        if k >= 2 {
            if let Some((_, squares)) = self.best.get(&(k - 1)) {
                let mut v = squares.clone();
                let extra = v.first().copied().unwrap_or(Square {
                    x: 0.0,
                    y: 0.0,
                    theta: 0.0,
                });
                v.push(extra);
                return Some(v);
            }
        }
        None
    }
}

impl State {
    fn new_chain(&mut self) -> u64 {
        let id = self.uf.len() as u64;
        self.uf.push(id);
        id
    }

    fn find(&mut self, x: u64) -> u64 {
        let mut r = x;
        while self.uf[r as usize] != r {
            self.uf[r as usize] = self.uf[self.uf[r as usize] as usize];
            r = self.uf[r as usize];
        }
        r
    }

    fn union(&mut self, a: u64, b: u64) {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra != rb {
            self.uf[ra as usize] = rb;
        }
    }

    /// Returns true if `(a, b)` for count `k` lands within the max-norm box of
    /// an already-accepted point from a different chain (which it then merges).
    fn check_meet(&mut self, k: usize, a: f64, b: f64, chain: u64, max_norm: f64) -> bool {
        let mine = self.find(chain);
        let candidates: Vec<u64> = self
            .accepted
            .get(&k)
            .map(|pts| {
                pts.iter()
                    .filter(|(oa, ob, _)| (oa - a).abs() <= max_norm && (ob - b).abs() <= max_norm)
                    .map(|(_, _, oc)| *oc)
                    .collect()
            })
            .unwrap_or_default();
        let mut met = false;
        for oc in candidates {
            if self.find(oc) != mine {
                self.union(chain, oc);
                met = true;
            }
        }
        met
    }

    fn reclaim_stale(&mut self, now: Instant, grace: Duration) {
        for idx in 0..self.frontiers.len() {
            let f = &mut self.frontiers[idx];
            if f.state == FrontierState::Leased && now > f.lease_deadline + grace {
                f.state = FrontierState::Pending;
                f.epoch += 1; // invalidate the stalled worker's claim
                self.pending.push(idx);
                self.leased -= 1;
            }
        }
    }
}

/// Shared scheduler context borrowed by all workers (via scoped threads).
pub struct Shared {
    state: Mutex<State>,
    cv: Condvar,
    stop: AtomicBool,
    deadline: Instant,
    cfg: SchedConfig,
}

impl Shared {
    pub fn new(
        seed_widths: HashMap<usize, Vec<f64>>,
        deadline: Instant,
        cfg: SchedConfig,
        jumps: &JumpTable,
    ) -> Shared {
        let mut frontiers = Vec::new();
        let mut pending = Vec::new();
        for (k, widths) in seed_widths {
            for a in widths {
                let idx = frontiers.len();
                let priority = jumps.jump(k, a);
                frontiers.push(Frontier {
                    k,
                    chain: u64::MAX, // assigned when the seed produces a point
                    attempts: 0,
                    epoch: 0,
                    state: FrontierState::Pending,
                    lease_deadline: deadline,
                    job: Job::Seed { a },
                    priority,
                });
                pending.push(idx);
            }
        }
        Shared {
            state: Mutex::new(State {
                frontiers,
                pending,
                accepted: HashMap::new(),
                best: HashMap::new(),
                uf: Vec::new(),
                leased: 0,
                next_frontier_epoch: 0,
            }),
            cv: Condvar::new(),
            stop: AtomicBool::new(false),
            deadline,
            cfg,
        }
    }

    pub fn request_stop(&self) {
        self.stop.store(true, Ordering::SeqCst);
        self.cv.notify_all();
    }

    /// True when there is no pending work and nothing is currently leased.
    pub fn is_idle(&self) -> bool {
        let st = self.state.lock().unwrap();
        st.pending.is_empty() && st.leased == 0
    }

    /// Build a status snapshot value.
    pub fn status_snapshot(&self, started: Instant, jobs: usize, total_certs: u64) -> serde_json::Value {
        let st = self.state.lock().unwrap();
        let mut per_k: HashMap<usize, (usize, usize, usize, usize, f64, f64)> = HashMap::new();
        for f in &st.frontiers {
            let entry = per_k.entry(f.k).or_insert((0, 0, 0, 0, f64::INFINITY, f64::NEG_INFINITY));
            match f.state {
                FrontierState::Pending => entry.0 += 1,
                FrontierState::Leased => entry.1 += 1,
                FrontierState::Done => entry.2 += 1,
                FrontierState::Blocked => entry.3 += 1,
            }
        }
        for (k, pts) in &st.accepted {
            let entry = per_k.entry(*k).or_insert((0, 0, 0, 0, f64::INFINITY, f64::NEG_INFINITY));
            for (a, _, _) in pts {
                entry.4 = entry.4.min(*a);
                entry.5 = entry.5.max(*a);
            }
        }
        let mut ks: Vec<usize> = per_k.keys().copied().collect();
        ks.sort_unstable();
        let per_k_json: Vec<_> = ks
            .iter()
            .map(|k| {
                let e = per_k[k];
                let accepted = st.accepted.get(k).map(|v| v.len()).unwrap_or(0);
                json!({
                    "k": k,
                    "accepted": accepted,
                    "pending": e.0,
                    "leased": e.1,
                    "done": e.2,
                    "blocked": e.3,
                    "a_covered": if e.4 <= e.5 { json!([e.4, e.5]) } else { json!(null) },
                })
            })
            .collect();
        json!({
            "elapsed_seconds": started.elapsed().as_secs_f64(),
            "jobs": jobs,
            "total_certs": total_certs,
            "pending": st.pending.len(),
            "leased": st.leased,
            "per_k": per_k_json,
        })
    }
}

impl Shared {
    /// A compact one-line progress summary for stdout heartbeats.
    pub fn progress_line(&self, started: Instant, total_certs: u64, disc: u64) -> String {
        let st = self.state.lock().unwrap();
        let accepted: usize = st.accepted.values().map(|v| v.len()).sum();
        let mut blocked = 0usize;
        let mut done = 0usize;
        let mut f_pending = 0usize;
        let mut f_leased = 0usize;
        let mut active_k = std::collections::HashSet::new();
        let mut all_k = std::collections::HashSet::new();
        for f in &st.frontiers {
            all_k.insert(f.k);
            match f.state {
                FrontierState::Blocked => blocked += 1,
                FrontierState::Done => done += 1,
                FrontierState::Pending => {
                    f_pending += 1;
                    active_k.insert(f.k);
                }
                FrontierState::Leased => {
                    f_leased += 1;
                    active_k.insert(f.k);
                }
            }
        }
        format!(
            "[t={:.0}s] certs={total_certs} accepted={accepted} \
             frontiers(pending={f_pending} leased={f_leased} done={done} blocked={blocked}) \
             k_active={}/{} candidates={disc}",
            started.elapsed().as_secs_f64(),
            active_k.len(),
            all_k.len(),
        )
    }
}

struct Claim {
    idx: usize,
    epoch: u64,
    k: usize,
    chain: u64,
    attempts: u32,
    job: Job,
    claim_deadline: Instant,
    /// Warm seed packing for a Seed job (None for Step jobs, which warm-start
    /// from their own endpoint).
    warm: Option<Vec<Square>>,
}

/// One worker thread.  Loops claiming, working, and committing until the
/// scheduler is idle or the deadline passes.
pub fn worker_loop(worker: usize, tracer: &Tracer, logger: &Logger, shared: &Shared) {
    let mut rng = Xoshiro256PlusPlus::seed_from_u64(0xD15C0u64.wrapping_add(worker as u64));
    let cfg = shared.cfg;
    loop {
        let claim = {
            let mut st = shared.state.lock().unwrap();
            loop {
                if shared.stop.load(Ordering::SeqCst) || Instant::now() >= shared.deadline {
                    return;
                }
                st.reclaim_stale(Instant::now(), cfg.lease_grace);
                if !st.pending.is_empty() {
                    break;
                }
                if st.leased == 0 {
                    // No work and nothing in flight: everything is resolved.
                    shared.cv.notify_all();
                    return;
                }
                let wait = Duration::from_millis(200);
                let (guard, _) = shared.cv.wait_timeout(st, wait).unwrap();
                st = guard;
            }
            // `attempts` is always the primary key so a frontier that keeps
            // failing yields to fresher ones (no worker grinds one cell). Then
            // either smallest k first (ease: steady progress) or largest jump
            // first (investigate the steepest, most discontinuity-like cells,
            // which are also the hardest to pack). The remaining field breaks
            // ties.
            let jump_first = cfg.jump_first;
            let key = |fidx: usize| {
                let f = &st.frontiers[fidx];
                if jump_first {
                    (f.attempts, -f.priority, f.k as i32)
                } else {
                    (f.attempts, f.k as i32, -f.priority)
                }
            };
            let best_key = st.pending.iter().map(|&fidx| key(fidx)).min().unwrap();
            let best_positions: Vec<usize> = st
                .pending
                .iter()
                .enumerate()
                .filter(|(_, &fidx)| key(fidx) == best_key)
                .map(|(pos, _)| pos)
                .collect();
            let pos = best_positions[rng.gen_range(0..best_positions.len())];
            let idx = st.pending.swap_remove(pos);
            let claim_deadline = (Instant::now() + cfg.per_claim).min(shared.deadline);
            st.next_frontier_epoch += 1;
            let epoch = st.next_frontier_epoch;
            st.leased += 1;
            {
                let f = &mut st.frontiers[idx];
                f.state = FrontierState::Leased;
                f.lease_deadline = claim_deadline;
                f.epoch = epoch;
            }
            let k = st.frontiers[idx].k;
            let warm = match &st.frontiers[idx].job {
                // Prefer a packing from this run (closest to the boundary we are
                // tracing), then an ingested known packing (committed witness or
                // prior log) near this width, then a k-1 bootstrap of either.
                Job::Seed { a } => {
                    let a = *a;
                    st.warm_seed(k)
                        .or_else(|| tracer.known.nearest(k, a).map(<[Square]>::to_vec))
                        .or_else(|| {
                            if k >= 2 {
                                tracer.known.nearest(k - 1, a).map(|sq| {
                                    let mut v = sq.to_vec();
                                    let extra = v.first().copied().unwrap_or(Square {
                                        x: 0.0,
                                        y: 0.0,
                                        theta: 0.0,
                                    });
                                    v.push(extra);
                                    v
                                })
                            } else {
                                None
                            }
                        })
                }
                Job::Step { .. } => None,
            };
            let f = &st.frontiers[idx];
            Claim {
                idx,
                epoch,
                k: f.k,
                chain: f.chain,
                attempts: f.attempts,
                job: f.job.clone(),
                claim_deadline,
                warm,
            }
        };

        match claim.job.clone() {
            Job::Seed { a } => {
                let result =
                    tracer.initial_boundary(claim.k, a, claim.claim_deadline, claim.warm.as_deref());
                commit_seed(tracer, logger, shared, &claim, result);
            }
            Job::Step {
                endpoint,
                dir,
                step,
            } => {
                let result = tracer.attempt_step(
                    claim.k,
                    &endpoint,
                    dir,
                    step,
                    claim.attempts as u64,
                    claim.claim_deadline,
                );
                commit_step(tracer, logger, shared, &claim, &endpoint, dir, result);
            }
        }
    }
}

fn commit_seed(
    _tracer: &Tracer,
    logger: &Logger,
    shared: &Shared,
    claim: &Claim,
    result: Option<(BoundaryPoint, bool)>,
) {
    let mut st = shared.state.lock().unwrap();
    if st.frontiers[claim.idx].epoch != claim.epoch {
        return; // claim was reclaimed underneath us
    }
    st.leased -= 1;
    let cfg = shared.cfg;
    match result {
        Some((bp, true)) => {
            let chain = st.new_chain();
            let _ = logger.record_boundary(claim.k, &bp, chain, "seed", 0.0, 0.0, None);
            st.accepted
                .entry(claim.k)
                .or_default()
                .push((bp.a, bp.b, chain));
            st.best.insert(claim.k, (bp.a, bp.squares.clone()));
            let a_min = _tracer.cfg.a_min;
            let a_max = _tracer.cfg.a_max;
            const EDGE_EPS: f64 = 1.0e-6;
            for dir in [Direction::AIncreasing, Direction::ADecreasing] {
                let at_edge = (dir == Direction::AIncreasing && bp.a >= a_max - EDGE_EPS)
                    || (dir == Direction::ADecreasing && bp.a <= a_min + EDGE_EPS);
                if at_edge {
                    continue;
                }
                let priority = _tracer.jumps.jump(claim.k, bp.a);
                let fidx = st.frontiers.len();
                st.frontiers.push(Frontier {
                    k: claim.k,
                    chain,
                    attempts: 0,
                    epoch: 0,
                    state: FrontierState::Pending,
                    lease_deadline: shared.deadline,
                    job: Job::Step {
                        endpoint: bp.clone(),
                        dir,
                        step: cfg.step_init,
                    },
                    priority,
                });
                st.pending.push(fidx);
            }
            st.frontiers[claim.idx].state = FrontierState::Done;
        }
        Some((_, false)) => {
            // Bisection did not converge within the claim budget: requeue, but
            // count it so a seed that never converges eventually blocks (this
            // guarantees the run reaches an idle/complete state).
            st.frontiers[claim.idx].attempts += 1;
            if st.frontiers[claim.idx].attempts > cfg.max_attempts {
                st.frontiers[claim.idx].state = FrontierState::Blocked;
            } else {
                st.frontiers[claim.idx].state = FrontierState::Pending;
                st.pending.push(claim.idx);
            }
        }
        None => {
            st.frontiers[claim.idx].attempts += 1;
            if st.frontiers[claim.idx].attempts > cfg.max_attempts {
                st.frontiers[claim.idx].state = FrontierState::Blocked;
            } else {
                st.frontiers[claim.idx].state = FrontierState::Pending;
                st.pending.push(claim.idx);
            }
        }
    }
    shared.cv.notify_all();
}

fn commit_step(
    tracer: &Tracer,
    logger: &Logger,
    shared: &Shared,
    claim: &Claim,
    prev: &BoundaryPoint,
    dir: Direction,
    result: StepResult,
) {
    let mut st = shared.state.lock().unwrap();
    if st.frontiers[claim.idx].epoch != claim.epoch {
        return;
    }
    st.leased -= 1;
    let cfg = shared.cfg;
    match result {
        StepResult::Advanced {
            point,
            kind,
            delta,
            max_norm_to_prev,
        } => {
            let _ = logger.record_boundary(
                claim.k,
                &point,
                claim.chain,
                kind.as_str(),
                delta,
                max_norm_to_prev,
                Some((prev.a, prev.b)),
            );
            let met = st.check_meet(claim.k, point.a, point.b, claim.chain, cfg.max_norm);
            st.accepted
                .entry(claim.k)
                .or_default()
                .push((point.a, point.b, claim.chain));
            st.best.insert(claim.k, (point.a, point.squares.clone()));
            if met {
                st.frontiers[claim.idx].state = FrontierState::Done;
            } else {
                let next_step = (max_norm_to_prev * 1.5).clamp(cfg.step_floor, cfg.max_norm);
                let priority = tracer.jumps.jump(claim.k, point.a);
                st.frontiers[claim.idx].attempts = 0;
                st.frontiers[claim.idx].job = Job::Step {
                    endpoint: point,
                    dir,
                    step: next_step,
                };
                st.frontiers[claim.idx].priority = priority;
                st.frontiers[claim.idx].state = FrontierState::Pending;
                st.pending.push(claim.idx);
            }
        }
        StepResult::Jump(gap) => {
            let _ = logger.record_discontinuity(&gap);
            st.frontiers[claim.idx].state = FrontierState::Blocked;
        }
        StepResult::Steep(partial) => {
            st.frontiers[claim.idx].attempts += 1;
            if st.frontiers[claim.idx].attempts > cfg.max_attempts {
                if let Some(mut g) = partial {
                    g.verdict = format!("unresolved_budget:{}", g.verdict);
                    let _ = logger.record_discontinuity(&g);
                }
                st.frontiers[claim.idx].state = FrontierState::Blocked;
            } else {
                st.frontiers[claim.idx].state = FrontierState::Pending;
                st.pending.push(claim.idx);
            }
        }
        StepResult::Exhausted => {
            st.frontiers[claim.idx].state = FrontierState::Done;
        }
        StepResult::Budget => {
            // Ran out of per-claim time mid-step: requeue, counting it so a
            // step that can never finish within a claim eventually blocks
            // instead of spinning forever.
            st.frontiers[claim.idx].attempts += 1;
            if st.frontiers[claim.idx].attempts > cfg.max_attempts {
                st.frontiers[claim.idx].state = FrontierState::Blocked;
            } else {
                st.frontiers[claim.idx].state = FrontierState::Pending;
                st.pending.push(claim.idx);
            }
        }
    }
    shared.cv.notify_all();
}
