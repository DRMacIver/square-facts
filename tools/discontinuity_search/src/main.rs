//! `discontinuity-search`: trace the `T_k` boundary curves of the square-packing
//! atlas and look for genuine discontinuities.
//!
//! See `tools/discontinuity_search/README` discussion in the repo plan.  The
//! tool is deliberately separate from `square-packing-tools`; it copies the
//! useful f64 search and interval-certification primitives.

mod atlas;
mod cert;
mod constructions;
mod geometry;
mod known;
mod log;
mod sched;
mod search;
mod trace;

use std::collections::HashMap;
use std::path::PathBuf;
use std::thread;
use std::time::{Duration, Instant};

use anyhow::{anyhow, bail, Context, Result};
use clap::Parser;
use serde_json::Value;

use crate::atlas::{Atlas, GRID_STEP};
use crate::geometry::Square;
use crate::log::Logger;
use crate::sched::{worker_loop, SchedConfig, Shared};
use crate::trace::{TraceConfig, Tracer};

#[derive(Parser, Debug)]
#[command(
    version,
    about = "Trace T_k boundary curves and search for discontinuities"
)]
struct Args {
    /// Atlas CSV with per-cell N_max lower/upper bounds.
    #[arg(long, default_value = "atlas/bounds.csv")]
    atlas: PathBuf,

    /// Counts to trace, e.g. `3`, `5,7,22`, or `3..=30`.  Default: every count
    /// the atlas shows feasible at height <= 5.
    #[arg(long)]
    k: Option<String>,

    /// Output directory for witnesses, chains, discontinuities, and status.
    #[arg(long)]
    log_dir: Option<PathBuf>,

    /// Number of worker threads (variable parallelism).
    #[arg(long, default_value_t = 4)]
    jobs: usize,

    /// Optional global wall-clock cap (seconds). Omit to run until completion
    /// (every frontier resolved or blocked).
    #[arg(long)]
    seconds: Option<f64>,

    /// Bounded time spent on one frontier claim before requeueing.
    #[arg(long, default_value_t = 90.0)]
    per_claim_seconds: f64,

    /// Annealing budget per warm (seeded) feasibility probe; scaled up with k.
    #[arg(long, default_value_t = 1.5)]
    feas_seconds: f64,

    /// Annealing budget for the cold first-feasible search at a fresh seed
    /// width (scaled up with k). This is where most of the packing effort goes.
    #[arg(long, default_value_t = 12.0)]
    cold_seconds: f64,

    /// Bisection tolerance in the boundary coordinate.
    #[arg(long, default_value_t = 1.0e-3)]
    height_tol: f64,

    /// Initial / floor adaptive step and the max-norm acceptance box.
    #[arg(long, default_value_t = 0.01)]
    step_init: f64,
    #[arg(long, default_value_t = 1.0e-4)]
    step_floor: f64,
    #[arg(long, default_value_t = 0.01)]
    max_norm: f64,

    /// A residual gap must exceed this multiple of the certification slack to be
    /// reported as a candidate jump.
    #[arg(long, default_value_t = 4.0)]
    cert_slack_factor: f64,

    /// Positive separating-axis margin the search aims for, so packings found
    /// near the boundary still interval-certify (must be well under max-norm).
    #[arg(long, default_value_t = 2.0e-3)]
    margin_target: f64,

    /// Seed an extra interior frontier every this many grid widths (0 = only the
    /// extreme widths).
    #[arg(long, default_value_t = 0)]
    seed_stride: usize,

    /// Requeue attempts before a frontier is marked blocked.
    #[arg(long, default_value_t = 40)]
    max_attempts: u32,

    /// Restrict the swept width range (default: full atlas range).
    #[arg(long)]
    a_min: Option<f64>,
    #[arg(long)]
    a_max: Option<f64>,

    /// Search passthrough.
    #[arg(long, default_value_t = 80)]
    trials: usize,
    #[arg(long, default_value_t = 200)]
    d_max: i32,
    #[arg(long, default_value_t = 1)]
    search_seed: u64,

    /// Status-file flush cadence.
    #[arg(long, default_value_t = 30.0)]
    status_interval_seconds: f64,

    /// Stdout progress-heartbeat cadence (0 disables heartbeats).
    #[arg(long, default_value_t = 5.0)]
    progress_interval_seconds: f64,

    /// Frontier work order. `ease` (default) does the cheapest packings first
    /// so the search makes steady progress; `jump` does the largest apparent
    /// boundary jumps first (the candidate discontinuities) -- but since a large
    /// jump is a tight, hard-to-pack near-threshold configuration, jump order
    /// certifies very little early on. Chains are seeded at the apparent jumps
    /// in either mode, so discontinuities are investigated regardless of order.
    #[arg(long, default_value = "ease")]
    order: String,

    /// Search for contained packings instead of centers-in-rectangle.
    #[arg(long)]
    contained: bool,

    /// Re-certify a single witness JSON (off-grid friendly) and exit.
    #[arg(long)]
    recertify: Option<PathBuf>,
}

fn parse_counts(spec: &str) -> Result<Vec<usize>> {
    let mut out = Vec::new();
    for piece in spec.split(',') {
        let piece = piece.trim();
        if piece.is_empty() {
            continue;
        }
        if let Some((lo, hi)) = piece.split_once("..=") {
            let lo: usize = lo.trim().parse().context("bad range start")?;
            let hi: usize = hi.trim().parse().context("bad range end")?;
            out.extend(lo..=hi);
        } else if let Some((lo, hi)) = piece.split_once("..") {
            let lo: usize = lo.trim().parse().context("bad range start")?;
            let hi: usize = hi.trim().parse().context("bad range end")?;
            out.extend(lo..hi);
        } else {
            out.push(piece.parse().context("bad count")?);
        }
    }
    out.sort_unstable();
    out.dedup();
    if out.is_empty() {
        bail!("no counts parsed from {spec:?}");
    }
    Ok(out)
}

fn recertify(path: &PathBuf, contained: bool) -> Result<()> {
    let text =
        std::fs::read_to_string(path).with_context(|| format!("failed to read {}", path.display()))?;
    let value: Value = serde_json::from_str(&text)?;
    let a = value
        .get("a")
        .and_then(Value::as_f64)
        .ok_or_else(|| anyhow!("missing numeric a"))?;
    let b = value
        .get("b")
        .and_then(Value::as_f64)
        .ok_or_else(|| anyhow!("missing numeric b"))?;
    let contained = value
        .get("contained")
        .and_then(Value::as_bool)
        .unwrap_or(contained);
    let squares_json = value
        .get("squares")
        .and_then(Value::as_array)
        .ok_or_else(|| anyhow!("missing squares array"))?;
    let mut squares = Vec::with_capacity(squares_json.len());
    for s in squares_json {
        squares.push(Square {
            x: s.get("x").and_then(Value::as_f64).unwrap_or(0.0),
            y: s.get("y").and_then(Value::as_f64).unwrap_or(0.0),
            theta: s.get("theta").and_then(Value::as_f64).unwrap_or(0.0),
        });
    }
    let result = cert::certify(&squares, a, b, contained)?;
    println!(
        "recertify {}: valid={} min_margin_lower={:.12} pair_count={}",
        path.display(),
        result.valid,
        result.min_margin_lower,
        result.pair_count
    );
    if let Some(m) = result.min_containment_margin_lower {
        println!("min_containment_margin_lower={m:.12}");
    }
    if !result.valid {
        bail!("witness did not certify");
    }
    Ok(())
}

fn run() -> Result<()> {
    let args = Args::parse();

    if let Some(path) = &args.recertify {
        return recertify(path, args.contained);
    }

    let log_dir = args
        .log_dir
        .clone()
        .ok_or_else(|| anyhow!("--log-dir is required (except with --recertify)"))?;

    let atlas = Atlas::load(&args.atlas)?;
    let a_min = args.a_min.unwrap_or(0.0).max(0.0);
    let a_max = args.a_max.unwrap_or(atlas.max_a()).min(atlas.max_a());
    if a_min > a_max {
        bail!("--a-min {a_min} exceeds --a-max {a_max}");
    }

    let counts = match &args.k {
        Some(spec) => parse_counts(spec)?,
        // Default: only counts that are unresolved (lower < k <= upper)
        // somewhere -- tracing a count the atlas already pins down exactly
        // (e.g. k <= 4) can never find a new bound or a discontinuity.
        None => atlas.unresolved_counts().into_iter().map(|k| k as usize).collect(),
    };

    // Build seed widths per count, restricted to the swept range.
    let eps = GRID_STEP / 2.0;
    // Apparent-jump table drives both the seed placement (seed a chain at each
    // apparent discontinuity) and the work ordering (biggest jump first).
    let jumps = atlas.jump_table(&counts);
    const JUMP_SEED_THRESHOLD: i32 = 2; // grid cells (0.02) of boundary movement

    let mut seed_widths: HashMap<usize, Vec<f64>> = HashMap::new();
    for &k in &counts {
        // Only seed where count k is actually unresolved; resolved widths can
        // only re-confirm what the atlas already knows.
        let widths: Vec<f64> = atlas
            .unresolved_widths(k as i32)
            .into_iter()
            .map(|i| i as f64 * GRID_STEP)
            .filter(|&a| a >= a_min - eps && a <= a_max + eps)
            .collect();
        if widths.is_empty() {
            eprintln!("count k={k}: no unresolved widths in range; skipping");
            continue;
        }
        // Always seed the extremes; seed each apparent jump so a chain starts
        // right at the discontinuity; optionally add a coarse stride.
        let mut seeds = vec![widths[0], *widths.last().unwrap()];
        seeds.extend(
            jumps
                .peak_widths(k, JUMP_SEED_THRESHOLD)
                .into_iter()
                .filter(|&a| a >= a_min - eps && a <= a_max + eps),
        );
        if args.seed_stride > 0 {
            for (j, &a) in widths.iter().enumerate() {
                if j % args.seed_stride == 0 {
                    seeds.push(a);
                }
            }
        }
        seeds.sort_by(|x, y| x.partial_cmp(y).unwrap());
        seeds.dedup_by(|x, y| (*x - *y).abs() < eps);
        seed_widths.insert(k, seeds);
    }
    if seed_widths.is_empty() {
        bail!("no feasible counts to trace");
    }

    let total_seeds: usize = seed_widths.values().map(|v| v.len()).sum();
    let budget_desc = match args.seconds {
        Some(s) => format!("{s}s cap"),
        None => "until completion".to_string(),
    };
    println!(
        "tracing {} counts, {} seed frontiers, widths in [{:.2}, {:.2}], jobs={}, running {}",
        seed_widths.len(),
        total_seeds,
        a_min,
        a_max,
        args.jobs,
        budget_desc
    );

    // Ingest already-known packings to warm-start the search: committed
    // witnesses plus whatever is already in the log directory (so re-pointing at
    // the same --log-dir resumes). Each is interval-recertified on load.
    let mut known = known::KnownPackings::new(1.0 / GRID_STEP);
    let witness_dir = if args.contained {
        PathBuf::from("s_witnesses/candidates")
    } else {
        PathBuf::from("witnesses/candidates")
    };
    known.ingest(&[log_dir.clone(), witness_dir], args.contained);
    println!(
        "ingested {} known packings ({} dropped on re-certification)",
        known.loaded, known.dropped
    );

    let logger = Logger::new(log_dir.clone(), args.contained)?;
    let trace_cfg = TraceConfig {
        contained: args.contained,
        feas_seconds: args.feas_seconds,
        height_tol: args.height_tol,
        step_floor: args.step_floor,
        max_norm: args.max_norm,
        cert_slack_factor: args.cert_slack_factor,
        trials: args.trials,
        d_max: args.d_max,
        search_seed_base: args.search_seed,
        margin_target: args.margin_target,
        cold_seconds: args.cold_seconds,
        a_min,
        a_max,
    };
    let tracer = Tracer {
        atlas: &atlas,
        jumps: &jumps,
        known: &known,
        sink: &logger,
        cfg: trace_cfg,
    };
    let sched_cfg = SchedConfig {
        per_claim: Duration::from_secs_f64(args.per_claim_seconds),
        step_init: args.step_init,
        step_floor: args.step_floor,
        max_norm: args.max_norm,
        max_attempts: args.max_attempts,
        // A worker may overrun its claim by at most one feasibility probe;
        // reclaim only well after that so active claims are never stolen.
        lease_grace: Duration::from_secs_f64(args.per_claim_seconds + 60.0),
        jump_first: match args.order.as_str() {
            "ease" => false,
            "jump" => true,
            other => bail!("--order must be 'ease' or 'jump', got {other:?}"),
        },
    };
    // No --seconds means run until idle; use a far-future deadline so the
    // wall-clock check never fires and termination is driven by idleness.
    let deadline = Instant::now()
        + args
            .seconds
            .map(Duration::from_secs_f64)
            .unwrap_or_else(|| Duration::from_secs(10 * 365 * 24 * 3600));
    let shared = Shared::new(seed_widths, deadline, sched_cfg, &jumps);
    let started = Instant::now();
    let jobs = args.jobs.max(1);
    let status_interval = Duration::from_secs_f64(args.status_interval_seconds);

    thread::scope(|scope| {
        let handles: Vec<_> = (0..jobs)
            .map(|w| {
                let tr = &tracer;
                let lg = &logger;
                let sh = &shared;
                scope.spawn(move || worker_loop(w, tr, lg, sh))
            })
            .collect();

        let mut last_status = Instant::now();
        let mut last_progress = Instant::now();
        let progress_interval = Duration::from_secs_f64(args.progress_interval_seconds);
        let heartbeats = args.progress_interval_seconds > 0.0;
        // Write an initial status immediately and announce we are underway.
        let _ = logger.write_status(&shared.status_snapshot(started, jobs, logger.total_certs()));
        if heartbeats {
            println!(
                "{}",
                shared.progress_line(started, logger.total_certs(), logger.discontinuities())
            );
        }
        loop {
            thread::sleep(Duration::from_millis(250));
            let now = Instant::now();
            if heartbeats && now.duration_since(last_progress) >= progress_interval {
                println!(
                    "{}",
                    shared.progress_line(started, logger.total_certs(), logger.discontinuities())
                );
                last_progress = now;
            }
            if now.duration_since(last_status) >= status_interval {
                let _ = logger
                    .write_status(&shared.status_snapshot(started, jobs, logger.total_certs()));
                logger.flush();
                last_status = now;
            }
            if now >= deadline {
                shared.request_stop();
                break;
            }
            if shared.is_idle() {
                shared.request_stop();
                break;
            }
        }
        for h in handles {
            let _ = h.join();
        }
    });

    let snapshot = shared.status_snapshot(started, jobs, logger.total_certs());
    logger.write_status(&snapshot)?;
    logger.flush();
    println!(
        "done: elapsed={:.1}s, certified packings={}, status at {}",
        started.elapsed().as_secs_f64(),
        logger.total_certs(),
        log_dir.join("status.json").display()
    );
    Ok(())
}

fn main() -> Result<()> {
    run()
}
