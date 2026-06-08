//! The boundary tracer: feasibility oracle, two bisection primitives, and the
//! adaptive max-norm stepping with discontinuity detection.
//!
//! The threshold `T_k(a) = min{b : N_max(a,b) >= k}` is monotone nonincreasing
//! in `a`.  We trace its graph as a chain of interval-certified packings whose
//! consecutive points are within max-norm `0.01`.  Where the chain cannot be
//! bridged within `0.01` in *either* coordinate, even as the step shrinks to a
//! floor, we emit a candidate-discontinuity bracket.

use std::time::{Duration, Instant};

use crate::atlas::{Atlas, JumpTable};
use crate::known::KnownPackings;
use crate::cert::{self, CertResult};
use crate::geometry::{clamp_contained, score, Square};
use crate::search::{anneal, best_seed, Arrangement, SearchParams};

/// A certified packing on (or just above) the threshold boundary at `(a, b)`.
#[derive(Clone, Debug)]
pub struct BoundaryPoint {
    pub a: f64,
    pub b: f64,
    pub squares: Vec<Square>,
    pub cert: CertResult,
}

/// Which coordinate the accepted step moved along.
#[derive(Clone, Copy, Debug)]
pub enum StepKind {
    AlongA,
    AlongB,
}

impl StepKind {
    pub fn as_str(self) -> &'static str {
        match self {
            StepKind::AlongA => "a",
            StepKind::AlongB => "b",
        }
    }
}

/// Direction a frontier marches along the curve.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Direction {
    /// Toward larger `a` (smaller `b`).
    AIncreasing,
    /// Toward smaller `a` (larger `b`).
    ADecreasing,
}

impl Direction {
    fn a_target(self, a: f64, step: f64) -> f64 {
        match self {
            Direction::AIncreasing => a + step,
            Direction::ADecreasing => a - step,
        }
    }

    fn b_target(self, b: f64, step: f64) -> f64 {
        // Moving the same way along the curve: as `a` increases, `b` decreases.
        match self {
            Direction::AIncreasing => b - step,
            Direction::ADecreasing => b + step,
        }
    }
}

/// A bracketed candidate discontinuity (never a proof; always a candidate).
#[derive(Clone, Debug)]
pub struct GapInfo {
    pub k: usize,
    pub below: BoundaryPoint,
    pub across: BoundaryPoint,
    pub gap_a: f64,
    pub gap_b: f64,
    pub step_floor: f64,
    pub cert_slack_est: f64,
    pub verdict: String,
    /// `(delta, achieved |Δb|)` while shrinking the a-step.
    pub shrink_a: Vec<(f64, f64)>,
    /// `(delta, achieved |Δa|)` while shrinking the b-step.
    pub shrink_b: Vec<(f64, f64)>,
}

/// Result of one bounded stepping attempt.
pub enum StepResult {
    Advanced {
        point: BoundaryPoint,
        kind: StepKind,
        delta: f64,
        max_norm_to_prev: f64,
    },
    /// Both primitives certified far-side points exceeding the max-norm box.
    Jump(Box<GapInfo>),
    /// No clean bridge yet; requeue.  Carries partial evidence if any.
    Steep(Option<Box<GapInfo>>),
    /// Reached the edge of the atlas range; the frontier is finished.
    Exhausted,
    /// Per-claim time budget ran out mid-attempt; requeue.
    Budget,
}

/// Static configuration shared by all tracing work.
#[derive(Clone, Copy, Debug)]
pub struct TraceConfig {
    pub contained: bool,
    pub feas_seconds: f64,
    pub height_tol: f64,
    pub step_floor: f64,
    pub max_norm: f64,
    pub cert_slack_factor: f64,
    pub trials: usize,
    pub d_max: i32,
    pub search_seed_base: u64,
    /// Positive margin the search aims for, so found packings interval-certify.
    pub margin_target: f64,
    /// Budget (seconds) for the cold first-feasible search at a fresh seed
    /// width, before continuation seeding takes over. Scaled up with `k`.
    pub cold_seconds: f64,
    /// Restrict the swept width to `[a_min, a_max]` (chains stop at these edges).
    pub a_min: f64,
    pub a_max: f64,
}

/// Sink for certified packings (probes and accepted boundary points) and
/// candidate discontinuities.  Implemented by the logger; kept as a trait so
/// `trace` does not depend on `log`.
pub trait PackingSink: Sync {
    /// Record any certified packing found while probing.
    fn record_probe(&self, k: usize, cert: &CertResult);
}

fn derive_seed(base: u64, k: usize, a: f64, b: f64, nonce: u64) -> u64 {
    base.wrapping_add((k as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15))
        ^ a.to_bits().rotate_left(17)
        ^ b.to_bits().rotate_left(31)
        ^ nonce.wrapping_mul(0x632B_E59B_D9B4_E019)
}

/// The tracer holds shared, read-only context.
pub struct Tracer<'a> {
    pub atlas: &'a Atlas,
    pub jumps: &'a JumpTable,
    pub known: &'a KnownPackings,
    pub sink: &'a (dyn PackingSink + 'a),
    pub cfg: TraceConfig,
}

impl<'a> Tracer<'a> {
    /// Feasibility oracle: anneal `k` squares into `[0,a] x [0,b]` (optionally
    /// seeded for continuation), then interval-certify.  Returns the f64 squares
    /// and the certificate iff certified with a strictly positive margin.
    fn feas(
        &self,
        k: usize,
        a: f64,
        b: f64,
        seed: Option<&[Square]>,
        nonce: u64,
        deadline: Instant,
        budget: f64,
    ) -> Option<(Vec<Square>, CertResult)> {
        if a < 0.0 || b < 0.0 {
            return None;
        }
        let now = Instant::now();
        if now >= deadline {
            return None;
        }
        let remaining = deadline.duration_since(now).as_secs_f64();
        let seconds = remaining.min(budget);
        if seconds <= 0.0 {
            return None;
        }
        let params = SearchParams {
            a,
            b,
            n: k,
            seconds,
            seed: derive_seed(self.cfg.search_seed_base, k, a, b, nonce),
            d_max: self.cfg.d_max,
            trials: self.cfg.trials,
            contained: self.cfg.contained,
            margin_target: self.cfg.margin_target,
        };
        let initial_witness = seed.and_then(|sq| {
            if sq.len() != k {
                return None;
            }
            let mut squares = sq.to_vec();
            for s in &mut squares {
                clamp_contained(s, a, b, self.cfg.contained);
            }
            Some(Arrangement {
                squares,
                source: "continuation".to_string(),
            })
        });
        let lattice = best_seed(&params);
        let arrangement = anneal(&params, &lattice, initial_witness);
        let sc = score(
            &arrangement.squares,
            a,
            b,
            self.cfg.contained,
            self.cfg.margin_target,
        );
        if !sc.is_valid() {
            return None;
        }
        let certified = cert::certify(&arrangement.squares, a, b, self.cfg.contained).ok()?;
        if certified.valid && certified.min_margin_lower > 0.0 {
            self.sink.record_probe(k, &certified);
            Some((arrangement.squares, certified))
        } else {
            None
        }
    }

    /// Cold (first-feasible search) and warm (seeded bisection probe) budgets in
    /// seconds, scaled up with the count `k` since denser packings need more
    /// annealing effort.
    fn budgets(&self, k: usize, cold: bool) -> (f64, f64) {
        let mult = (k as f64 / 6.0).max(1.0);
        let find = if cold {
            self.cfg.cold_seconds
        } else {
            // A step's first probe is seeded by the neighbour, so it is usually
            // fast, but allow some slack for the rectangle having changed.
            self.cfg.feas_seconds * 3.0
        };
        (find * mult, self.cfg.feas_seconds * mult)
    }

    /// Raise `hi` until it certifies, capped by the atlas range and deadline.
    fn ensure_feasible_height(
        &self,
        k: usize,
        a: f64,
        mut hi: f64,
        seed: &[Square],
        nonce: u64,
        deadline: Instant,
        find_budget: f64,
    ) -> Option<(f64, Vec<Square>, CertResult)> {
        let max_b = self.atlas.max_b();
        for _ in 0..32 {
            if Instant::now() >= deadline {
                return None;
            }
            if let Some((sq, cert)) = self.feas(k, a, hi, Some(seed), nonce, deadline, find_budget) {
                return Some((hi, sq, cert));
            }
            if hi >= max_b {
                return None;
            }
            hi = (hi + self.cfg.max_norm).min(max_b);
        }
        None
    }

    /// Smallest certifiable height at fixed width `a` (bisection).  Returns the
    /// boundary point and whether the bracket converged below `height_tol`.
    fn boundary_b_at_a(
        &self,
        k: usize,
        a: f64,
        seed: &BoundaryPoint,
        nonce: u64,
        deadline: Instant,
        cold: bool,
    ) -> Option<(BoundaryPoint, bool)> {
        let (find_budget, probe_budget) = self.budgets(k, cold);
        // Bound the whole first-feasible search to `find_budget` so a hard seed
        // fails fast and the scheduler can back off, rather than burning the
        // entire claim retrying.
        let find_deadline = deadline.min(Instant::now() + Duration::from_secs_f64(find_budget));
        let mut lo = 0.0_f64;
        let mut hi = seed.b.max(0.0);
        if let Some(br) = self.atlas.bracket_for_width(k as i32, a) {
            lo = lo.max(br.lo);
            hi = hi.max(br.hi);
        }
        let (mut best_b, mut best_sq, mut best_cert) =
            self.ensure_feasible_height(k, a, hi, &seed.squares, nonce, find_deadline, find_budget)?;
        hi = best_b;
        if lo > hi {
            lo = 0.0;
        }
        while hi - lo > self.cfg.height_tol && Instant::now() < deadline {
            let mid = 0.5 * (lo + hi);
            match self.feas(k, a, mid, Some(&best_sq), nonce, deadline, probe_budget) {
                Some((sq, cert)) => {
                    hi = mid;
                    best_b = mid;
                    best_sq = sq;
                    best_cert = cert;
                }
                None => {
                    lo = mid;
                }
            }
        }
        let converged = hi - lo <= self.cfg.height_tol;
        Some((
            BoundaryPoint {
                a,
                b: best_b,
                squares: best_sq,
                cert: best_cert,
            },
            converged,
        ))
    }

    /// Smallest certifiable width at fixed height `b` (bisection in `a`).
    fn boundary_a_at_b(
        &self,
        k: usize,
        b: f64,
        seed: &BoundaryPoint,
        nonce: u64,
        deadline: Instant,
        cold: bool,
    ) -> Option<(BoundaryPoint, bool)> {
        let (find_budget, probe_budget) = self.budgets(k, cold);
        let find_deadline = deadline.min(Instant::now() + Duration::from_secs_f64(find_budget));
        let max_a = self.cfg.a_max;
        let mut lo = self.cfg.a_min.max(0.0);
        let mut hi = seed.a.max(lo);
        if let Some(br) = self.atlas.bracket_a_for_height(k as i32, b) {
            lo = lo.max(br.lo);
            hi = hi.max(br.hi);
        }
        hi = hi.min(max_a);
        // Raise hi (wider rectangle) until feasible, bounded by find_deadline.
        let mut feasible = None;
        let mut probe_hi = hi;
        for _ in 0..32 {
            if Instant::now() >= find_deadline {
                return None;
            }
            if let Some((sq, cert)) =
                self.feas(k, probe_hi, b, Some(&seed.squares), nonce, find_deadline, find_budget)
            {
                feasible = Some((probe_hi, sq, cert));
                break;
            }
            if probe_hi >= max_a {
                break;
            }
            probe_hi = (probe_hi + self.cfg.max_norm).min(max_a);
        }
        let (mut best_a, mut best_sq, mut best_cert) = feasible?;
        hi = best_a;
        if lo > hi {
            lo = 0.0;
        }
        while hi - lo > self.cfg.height_tol && Instant::now() < deadline {
            let mid = 0.5 * (lo + hi);
            match self.feas(k, mid, b, Some(&best_sq), nonce, deadline, probe_budget) {
                Some((sq, cert)) => {
                    hi = mid;
                    best_a = mid;
                    best_sq = sq;
                    best_cert = cert;
                }
                None => {
                    lo = mid;
                }
            }
        }
        let converged = hi - lo <= self.cfg.height_tol;
        Some((
            BoundaryPoint {
                a: best_a,
                b,
                squares: best_sq,
                cert: best_cert,
            },
            converged,
        ))
    }

    /// One bounded stepping attempt from `prev` in the given direction.
    pub fn attempt_step(
        &self,
        k: usize,
        prev: &BoundaryPoint,
        dir: Direction,
        start_step: f64,
        nonce: u64,
        claim_deadline: Instant,
    ) -> StepResult {
        let max_norm = self.cfg.max_norm;
        let floor = self.cfg.step_floor;
        let a_min = self.cfg.a_min;
        let a_max = self.cfg.a_max;
        let max_b = self.atlas.max_b();
        const EDGE_EPS: f64 = 1.0e-6;

        // Remaining room to move in `a` before hitting the swept-range edge.
        // The a-step is capped by this so it never leaves the range, and we
        // never "slide" along a clamped wall.
        let room = match dir {
            Direction::AIncreasing => a_max - prev.a,
            Direction::ADecreasing => prev.a - a_min,
        };
        if room <= EDGE_EPS {
            return StepResult::Exhausted;
        }
        // Near the edge the curve's continuation lies outside the range, so a
        // failed a-step there means we have traced to the edge, not a jump.
        let near_edge = room <= max_norm + EDGE_EPS;

        // Phase A: adaptive step along `a`.
        let mut shrink_a: Vec<(f64, f64)> = Vec::new();
        let mut a_gap_at_floor: Option<(f64, BoundaryPoint)> = None;
        let mut step = start_step.clamp(floor, max_norm).min(room);
        loop {
            if Instant::now() >= claim_deadline {
                return StepResult::Budget;
            }
            let a_t = dir.a_target(prev.a, step);
            match self.boundary_b_at_a(k, a_t, prev, nonce, claim_deadline, false) {
                Some((pt, converged)) => {
                    if !converged {
                        return StepResult::Budget;
                    }
                    let db = (pt.b - prev.b).abs();
                    if db <= max_norm {
                        // Stop if the chain has marched into territory the atlas
                        // already resolves for k (only re-confirmation possible).
                        if self.atlas.lower_at(pt.a, pt.b) >= k as i32 {
                            return StepResult::Exhausted;
                        }
                        return StepResult::Advanced {
                            max_norm_to_prev: step.max(db),
                            point: pt,
                            kind: StepKind::AlongA,
                            delta: step,
                        };
                    }
                    shrink_a.push((step, db));
                    if step <= floor {
                        a_gap_at_floor = Some((db, pt));
                        break;
                    }
                    step = (step * 0.5).max(floor).min(room);
                }
                None => {
                    if step <= floor {
                        break;
                    }
                    step = (step * 0.5).max(floor).min(room);
                }
            }
        }

        // If we are hard against the swept-range edge, the a-step failing is not
        // an interior near-vertical wall to probe with a b-step; we have simply
        // traced to the edge of the requested range.
        if near_edge {
            return StepResult::Exhausted;
        }

        // Phase B: adaptive step along `b` (full step first, then shrink).
        let mut shrink_b: Vec<(f64, f64)> = Vec::new();
        let mut b_gap_at_floor: Option<(f64, BoundaryPoint)> = None;
        let mut bstep = max_norm;
        loop {
            if Instant::now() >= claim_deadline {
                return StepResult::Budget;
            }
            let b_t = dir.b_target(prev.b, bstep);
            if b_t < 0.0 || b_t > max_b {
                break;
            }
            match self.boundary_a_at_b(k, b_t, prev, nonce, claim_deadline, false) {
                Some((pt, converged)) => {
                    if !converged {
                        return StepResult::Budget;
                    }
                    let da = (pt.a - prev.a).abs();
                    if da <= max_norm {
                        if self.atlas.lower_at(pt.a, pt.b) >= k as i32 {
                            return StepResult::Exhausted;
                        }
                        return StepResult::Advanced {
                            max_norm_to_prev: bstep.max(da),
                            point: pt,
                            kind: StepKind::AlongB,
                            delta: bstep,
                        };
                    }
                    shrink_b.push((bstep, da));
                    if bstep <= floor {
                        b_gap_at_floor = Some((da, pt));
                        break;
                    }
                    bstep = (bstep * 0.5).max(floor);
                }
                None => {
                    if bstep <= floor {
                        break;
                    }
                    bstep = (bstep * 0.5).max(floor);
                }
            }
        }

        // Phase C: decide.  A confident candidate jump needs *both* primitives
        // to have certified a far-side point exceeding the box at the floor.
        let cert_slack_est = self
            .cfg
            .height_tol
            .max(floor)
            .max(self.cfg.margin_target);
        let threshold = self.cfg.cert_slack_factor * cert_slack_est;
        match (a_gap_at_floor, b_gap_at_floor) {
            (Some((gap_b, across)), Some((gap_a, _))) => {
                let verdict = if gap_a > threshold && gap_b > threshold {
                    "candidate_jump"
                } else {
                    "unresolved"
                };
                let gap = GapInfo {
                    k,
                    below: prev.clone(),
                    across,
                    gap_a,
                    gap_b,
                    step_floor: floor,
                    cert_slack_est,
                    verdict: verdict.to_string(),
                    shrink_a,
                    shrink_b,
                };
                if verdict == "candidate_jump" {
                    StepResult::Jump(Box::new(gap))
                } else {
                    StepResult::Steep(Some(Box::new(gap)))
                }
            }
            // Only partial evidence: requeue, but keep what we have so the
            // scheduler can escalate it after the attempt budget is exhausted.
            (Some((gap_b, across)), None) => StepResult::Steep(Some(Box::new(GapInfo {
                k,
                below: prev.clone(),
                across,
                gap_a: f64::INFINITY,
                gap_b,
                step_floor: floor,
                cert_slack_est,
                verdict: "partial_a".to_string(),
                shrink_a,
                shrink_b,
            }))),
            (None, Some((gap_a, across))) => StepResult::Steep(Some(Box::new(GapInfo {
                k,
                below: prev.clone(),
                across,
                gap_a,
                gap_b: f64::INFINITY,
                step_floor: floor,
                cert_slack_est,
                verdict: "partial_b".to_string(),
                shrink_a,
                shrink_b,
            }))),
            (None, None) => StepResult::Steep(None),
        }
    }

    /// Find an initial boundary point at width `a` to seed a chain.  `warm` is
    /// an optional known-good `k`-square packing (from a nearby already-traced
    /// chain of the same count, or bootstrapped from count `k-1`); when present
    /// the search polishes it rather than cold-starting from the lattice
    /// construction.  Only the very first packing discovered for a count is ever
    /// genuinely cold.
    pub fn initial_boundary(
        &self,
        k: usize,
        a: f64,
        deadline: Instant,
        warm: Option<&[Square]>,
    ) -> Option<(BoundaryPoint, bool)> {
        let br = self.atlas.bracket_for_width(k as i32, a)?;
        let cold = warm.is_none();
        let seed = BoundaryPoint {
            a,
            b: br.hi,
            squares: warm.map(|w| w.to_vec()).unwrap_or_default(),
            cert: empty_cert(a, br.hi),
        };
        self.boundary_b_at_a(k, a, &seed, 0, deadline, cold)
    }
}

fn empty_cert(a: f64, b: f64) -> CertResult {
    CertResult {
        valid: false,
        min_margin_lower: f64::INFINITY,
        min_containment_margin_lower: None,
        pair_count: 0,
        squares: Vec::new(),
        a: cert::f64_to_decimal(a),
        b: cert::f64_to_decimal(b),
    }
}
