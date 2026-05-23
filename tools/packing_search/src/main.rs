use std::collections::HashMap;
use std::f64::consts::FRAC_PI_2;
use std::fs;
use std::path::PathBuf;
use std::time::{Duration, Instant};

use anyhow::{bail, Context, Result};
use clap::Parser;
use rand::{Rng, SeedableRng};
use rand_xoshiro::Xoshiro256PlusPlus;
use serde::{Deserialize, Serialize};

#[derive(Parser, Debug)]
#[command(
    version,
    about = "Search for explicit unit-square packing constructions"
)]
struct Args {
    #[arg(long, default_value_t = 3.95)]
    a: f64,

    #[arg(long, default_value_t = 4.86)]
    b: f64,

    #[arg(long, default_value_t = 22)]
    n: usize,

    #[arg(long, default_value_t = 5.0)]
    seconds: f64,

    #[arg(long, default_value_t = 1)]
    seed: u64,

    #[arg(long, default_value_t = 200)]
    d_max: i32,

    #[arg(long, default_value_t = 64)]
    trials: usize,

    #[arg(long)]
    out: Option<PathBuf>,

    #[arg(long)]
    sat_seed: Option<PathBuf>,

    #[arg(long)]
    require_valid: bool,

    #[arg(long)]
    contained: bool,
}

#[derive(Clone, Copy, Debug, Serialize)]
struct Square {
    x: f64,
    y: f64,
    theta: f64,
}

impl Square {
    fn axes(self) -> [(f64, f64); 2] {
        let (s, c) = self.theta.sin_cos();
        [(c, s), (-s, c)]
    }
}

#[derive(Clone, Debug)]
struct Arrangement {
    squares: Vec<Square>,
    source: String,
}

#[derive(Clone, Copy, Debug, Serialize)]
struct Score {
    min_pair_margin: f64,
    min_containment_margin: Option<f64>,
    max_overlap: f64,
    max_containment_violation: f64,
    sum_overlap_squared: f64,
    sum_containment_violation_squared: f64,
}

impl Score {
    fn energy(self) -> f64 {
        let max_violation = self.max_overlap.max(self.max_containment_violation);
        1000.0 * max_violation
            + self.sum_overlap_squared
            + self.sum_containment_violation_squared
    }
}

#[derive(Clone, Debug)]
struct LatticeCandidate {
    squares: Vec<Square>,
    count: usize,
    d: i32,
    p: i32,
    q: i32,
}

#[derive(Clone, Copy, Debug)]
struct CenterSeed {
    x: f64,
    y: f64,
}

#[derive(Debug, Deserialize)]
struct SatSeedFile {
    center_search_result: Option<SatCenterSearchResult>,
}

#[derive(Debug, Deserialize)]
struct SatCenterSearchResult {
    centers: Option<Vec<CenterSeedText>>,
}

#[derive(Debug, Deserialize)]
struct CenterSeedText {
    x: f64,
    y: f64,
}

#[derive(Debug, Serialize)]
struct CandidateOutput<'a> {
    a: f64,
    b: f64,
    n: usize,
    source: &'a str,
    max_overlap: f64,
    min_pair_margin: f64,
    min_containment_margin: Option<f64>,
    max_containment_violation: f64,
    sum_overlap_squared: f64,
    sum_containment_violation_squared: f64,
    contained: bool,
    valid: bool,
    squares: &'a [Square],
}

fn validate_args(args: &Args) -> Result<()> {
    if args.a < 0.0 || args.b < 0.0 {
        bail!("rectangle side lengths must be nonnegative");
    }
    if args.n == 0 {
        bail!("--n must be positive");
    }
    if args.seconds <= 0.0 {
        bail!("--seconds must be positive");
    }
    if args.d_max < 1 {
        bail!("--d-max must be positive");
    }
    if args.trials == 0 {
        bail!("--trials must be positive");
    }
    Ok(())
}

fn dot(u: (f64, f64), v: (f64, f64)) -> f64 {
    u.0 * v.0 + u.1 * v.1
}

fn pair_margin(left: Square, right: Square) -> f64 {
    let left_axes = left.axes();
    let right_axes = right.axes();
    let delta = (right.x - left.x, right.y - left.y);
    let axes = [left_axes[0], left_axes[1], right_axes[0], right_axes[1]];
    let mut best = f64::NEG_INFINITY;

    for axis in axes {
        let projected_distance = dot(delta, axis).abs();
        let left_radius = 0.5 * (dot(left_axes[0], axis).abs() + dot(left_axes[1], axis).abs());
        let right_radius = 0.5 * (dot(right_axes[0], axis).abs() + dot(right_axes[1], axis).abs());
        best = best.max(projected_distance - left_radius - right_radius);
    }

    best
}

fn containment_margin(square: Square, args: &Args) -> f64 {
    let (s, c) = square.theta.sin_cos();
    let radius = 0.5 * (s + c);
    (square.x - radius)
        .min(args.a - radius - square.x)
        .min(square.y - radius)
        .min(args.b - radius - square.y)
}

fn score(args: &Args, squares: &[Square]) -> Score {
    let mut min_pair_margin = f64::INFINITY;
    let mut min_containment_margin = f64::INFINITY;
    let mut max_overlap = 0.0_f64;
    let mut max_containment_violation = 0.0_f64;
    let mut sum_overlap_squared = 0.0_f64;
    let mut sum_containment_violation_squared = 0.0_f64;
    for i in 0..squares.len() {
        for j in (i + 1)..squares.len() {
            let margin = pair_margin(squares[i], squares[j]);
            min_pair_margin = min_pair_margin.min(margin);
            if margin < 0.0 {
                let overlap = -margin;
                max_overlap = max_overlap.max(overlap);
                sum_overlap_squared += overlap * overlap;
            }
        }
    }
    if args.contained {
        for &square in squares {
            let margin = containment_margin(square, args);
            min_containment_margin = min_containment_margin.min(margin);
            if margin < 0.0 {
                let violation = -margin;
                max_containment_violation = max_containment_violation.max(violation);
                sum_containment_violation_squared += violation * violation;
            }
        }
    }
    Score {
        min_pair_margin,
        min_containment_margin: args.contained.then_some(min_containment_margin),
        max_overlap,
        max_containment_violation,
        sum_overlap_squared,
        sum_containment_violation_squared,
    }
}

fn wrap_theta(theta: f64) -> f64 {
    theta.rem_euclid(FRAC_PI_2)
}

fn random_feasible_theta(args: &Args, rng: &mut impl Rng) -> f64 {
    let min_side = args.a.min(args.b);
    if !args.contained || min_side >= 2.0_f64.sqrt() {
        return rng.gen_range(0.0..FRAC_PI_2);
    }
    let alpha = FRAC_PI_2 / 2.0 - (min_side / 2.0_f64.sqrt()).clamp(-1.0, 1.0).acos();
    if alpha <= 1.0e-15 {
        return 0.0;
    }
    if rng.gen::<bool>() {
        rng.gen_range(0.0..=alpha)
    } else {
        rng.gen_range((FRAC_PI_2 - alpha)..FRAC_PI_2)
    }
}

fn clamp_contained(square: &mut Square, args: &Args) {
    if !args.contained {
        square.x = square.x.clamp(0.0, args.a);
        square.y = square.y.clamp(0.0, args.b);
        return;
    }
    let (s, c) = square.theta.sin_cos();
    let radius = 0.5 * (s + c);
    if 2.0 * radius <= args.a {
        square.x = square.x.clamp(radius, args.a - radius);
    } else {
        square.x = 0.5 * args.a;
    }
    if 2.0 * radius <= args.b {
        square.y = square.y.clamp(radius, args.b - radius);
    } else {
        square.y = 0.5 * args.b;
    }
}

fn random_square(args: &Args, rng: &mut impl Rng) -> Square {
    let theta = random_feasible_theta(args, rng);
    let (s, c) = theta.sin_cos();
    let radius = if args.contained { 0.5 * (s + c) } else { 0.0 };
    Square {
        x: rng.gen_range(radius..=(args.a - radius).max(radius)),
        y: rng.gen_range(radius..=(args.b - radius).max(radius)),
        theta,
    }
}

fn load_sat_seed(args: &Args) -> Result<Option<Vec<CenterSeed>>> {
    let Some(path) = &args.sat_seed else {
        return Ok(None);
    };

    let text = fs::read_to_string(path)
        .with_context(|| format!("failed to read SAT seed {}", path.display()))?;
    let seed_file: SatSeedFile = serde_json::from_str(&text)
        .with_context(|| format!("failed to parse SAT seed {}", path.display()))?;
    let search_result = seed_file
        .center_search_result
        .with_context(|| format!("SAT seed {} has no center_search_result", path.display()))?;
    let centers = search_result
        .centers
        .with_context(|| format!("SAT seed {} has no centers", path.display()))?;
    if centers.len() < args.n {
        bail!(
            "SAT seed {} has only {} centers, but --n is {}",
            path.display(),
            centers.len(),
            args.n
        );
    }

    let mut seed = Vec::with_capacity(args.n);
    for (index, center) in centers.into_iter().take(args.n).enumerate() {
        if !(0.0..=args.a).contains(&center.x) || !(0.0..=args.b).contains(&center.y) {
            bail!(
                "SAT seed center {index} = ({:.12}, {:.12}) is outside [0,{:.12}] x [0,{:.12}]",
                center.x,
                center.y,
                args.a,
                args.b
            );
        }
        seed.push(CenterSeed {
            x: center.x,
            y: center.y,
        });
    }

    Ok(Some(seed))
}

fn lattice_key(p: i32, q: i32, d: i32, x: i32, y: i32) -> (i32, i32) {
    (
        (p * x + q * y).rem_euclid(d),
        (-q * x + p * y).rem_euclid(d),
    )
}

fn best_lattice_candidate(args: &Args) -> LatticeCandidate {
    let mut best = LatticeCandidate {
        squares: Vec::new(),
        count: 0,
        d: 1,
        p: 1,
        q: 0,
    };

    let limit = (args.d_max as f64).sqrt().floor() as i32;
    for p in 0..=limit {
        for q in 0..=limit {
            if p == 0 && q == 0 {
                continue;
            }
            let d = p * p + q * q;
            if d > args.d_max {
                continue;
            }

            let root = (d as f64).sqrt();
            let m = (args.a * root).floor() as i32;
            let n = (args.b * root).floor() as i32;
            let mut cosets: HashMap<(i32, i32), Vec<(i32, i32)>> = HashMap::new();
            for x in 0..=m {
                for y in 0..=n {
                    cosets
                        .entry(lattice_key(p, q, d, x, y))
                        .or_default()
                        .push((x, y));
                }
            }

            if let Some(points) = cosets.values().max_by_key(|points| points.len()) {
                let theta = (q as f64).atan2(p as f64);
                let mut squares: Vec<_> = points
                    .iter()
                    .map(|&(x, y)| Square {
                        x: (x as f64) / root,
                        y: (y as f64) / root,
                        theta,
                    })
                    .collect();
                if args.contained {
                    squares.retain(|square| containment_margin(*square, args) >= -1.0e-12);
                }
                if squares.len() > best.count {
                    best = LatticeCandidate {
                        count: squares.len(),
                        squares,
                        d,
                        p,
                        q,
                    };
                }
            }
        }
    }

    best
}

fn initial_arrangement(args: &Args, rng: &mut impl Rng, lattice: &LatticeCandidate) -> Arrangement {
    let mut squares = Vec::with_capacity(args.n);
    if args.contained {
        let columns = args.a.floor().max(0.0) as usize;
        let rows = args.b.floor().max(0.0) as usize;
        for y in 0..rows {
            for x in 0..columns {
                if squares.len() >= args.n {
                    break;
                }
                squares.push(Square {
                    x: x as f64 + 0.5,
                    y: y as f64 + 0.5,
                    theta: 0.0,
                });
            }
        }
    }
    for square in lattice.squares.iter().take(args.n) {
        if squares.len() >= args.n {
            break;
        }
        squares.push(*square);
    }
    while squares.len() < args.n {
        squares.push(random_square(args, rng));
    }

    Arrangement {
        squares,
        source: format!(
            "lattice_seed:D={},w=({},{}),seed_count={}",
            lattice.d,
            lattice.p,
            lattice.q,
            lattice.count.min(args.n)
        ),
    }
}

fn sat_seed_arrangement(args: &Args, rng: &mut impl Rng, seed: &[CenterSeed]) -> Arrangement {
    let squares = seed
        .iter()
        .take(args.n)
        .map(|center| {
            let mut square = Square {
                x: center.x,
                y: center.y,
                theta: random_feasible_theta(args, rng),
            };
            clamp_contained(&mut square, args);
            square
        })
        .collect();

    Arrangement {
        squares,
        source: format!(
            "sat_seed:{}",
            args.sat_seed
                .as_ref()
                .map(|path| path.display().to_string())
                .unwrap_or_else(|| "<none>".to_string())
        ),
    }
}

fn anneal(args: &Args, lattice: &LatticeCandidate, sat_seed: Option<&[CenterSeed]>) -> Arrangement {
    let deadline = Instant::now() + Duration::from_secs_f64(args.seconds);
    let mut rng = Xoshiro256PlusPlus::seed_from_u64(args.seed);
    let mut global_best = if let Some(seed) = sat_seed {
        sat_seed_arrangement(args, &mut rng, seed)
    } else {
        initial_arrangement(args, &mut rng, lattice)
    };
    let mut global_score = score(args, &global_best.squares);
    let mut trial = 0_usize;

    while trial < args.trials && Instant::now() < deadline {
        let mut current = if trial == 0 {
            global_best.clone()
        } else if trial == 1 && sat_seed.is_some() {
            initial_arrangement(args, &mut rng, lattice)
        } else {
            Arrangement {
                squares: (0..args.n).map(|_| random_square(args, &mut rng)).collect(),
                source: format!("random_seed:trial={trial}"),
            }
        };
        let mut current_score = score(args, &current.squares);
        let mut local_best = current.clone();
        let mut local_best_score = current_score;
        let mut iter = 0_usize;

        while Instant::now() < deadline {
            iter += 1;
            let progress = ((trial as f64) / (args.trials as f64)).min(1.0);
            let cooling = (1.0 - progress).max(0.05);
            let xy_step = 0.35 * cooling * args.a.max(args.b).max(1.0) + 0.002;
            let theta_step = 0.45 * cooling + 0.002;
            let temperature = 0.01 * cooling + 1.0e-6;

            let index = rng.gen_range(0..args.n);
            let old_square = current.squares[index];
            let mut new_square = old_square;
            new_square.x += rng.gen_range(-xy_step..=xy_step);
            new_square.y += rng.gen_range(-xy_step..=xy_step);
            new_square.theta =
                wrap_theta(new_square.theta + rng.gen_range(-theta_step..=theta_step));
            clamp_contained(&mut new_square, args);
            current.squares[index] = new_square;

            let new_score = score(args, &current.squares);
            let old_energy = current_score.energy();
            let new_energy = new_score.energy();
            let accept = new_energy <= old_energy
                || rng.gen::<f64>() < ((old_energy - new_energy) / temperature).exp();

            if accept {
                current_score = new_score;
                if new_energy < local_best_score.energy() {
                    local_best = current.clone();
                    local_best_score = new_score;
                }
            } else {
                current.squares[index] = old_square;
            }

            if local_best_score.max_overlap <= 1.0e-9
                && local_best_score.max_containment_violation <= 1.0e-9
            {
                local_best.source = format!("anneal:trial={trial},iterations={iter}");
                return local_best;
            }
        }

        if local_best_score.energy() < global_score.energy() {
            global_best = local_best;
            global_score = local_best_score;
        }
        trial += 1;
    }

    global_best.source = format!("anneal_best:{}", global_best.source);
    global_best
}

fn write_candidate(args: &Args, arrangement: &Arrangement, arrangement_score: Score) -> Result<()> {
    let Some(path) = &args.out else {
        return Ok(());
    };
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)
            .with_context(|| format!("failed to create {}", parent.display()))?;
    }
    let output = CandidateOutput {
        a: args.a,
        b: args.b,
        n: arrangement.squares.len(),
        source: &arrangement.source,
        max_overlap: arrangement_score.max_overlap,
        min_pair_margin: arrangement_score.min_pair_margin,
        min_containment_margin: arrangement_score.min_containment_margin,
        max_containment_violation: arrangement_score.max_containment_violation,
        sum_overlap_squared: arrangement_score.sum_overlap_squared,
        sum_containment_violation_squared: arrangement_score.sum_containment_violation_squared,
        contained: args.contained,
        valid: arrangement_score.max_overlap <= 1.0e-9
            && arrangement_score.max_containment_violation <= 1.0e-9,
        squares: &arrangement.squares,
    };
    let json = serde_json::to_string_pretty(&output)?;
    fs::write(path, json).with_context(|| format!("failed to write {}", path.display()))?;
    println!("wrote {}", path.display());
    Ok(())
}

fn run() -> Result<()> {
    let args = Args::parse();
    validate_args(&args)?;
    let sat_seed = load_sat_seed(&args)?;

    let lattice = best_lattice_candidate(&args);
    println!(
        "best exact lattice seed: {} squares from D={}, w=({}, {})",
        lattice.count, lattice.d, lattice.p, lattice.q
    );

    let arrangement = if lattice.count >= args.n {
        Arrangement {
            squares: lattice.squares.iter().copied().take(args.n).collect(),
            source: format!(
                "lattice_exact:D={},w=({},{})",
                lattice.d, lattice.p, lattice.q
            ),
        }
    } else {
        anneal(&args, &lattice, sat_seed.as_deref())
    };

    let arrangement_score = score(&args, &arrangement.squares);
    println!(
        "candidate: {} squares, min_pair_margin={:.12}, min_containment_margin={}, max_overlap={:.12}, max_containment_violation={:.12}, sum_overlap_squared={:.12}, source={}",
        arrangement.squares.len(),
        arrangement_score.min_pair_margin,
        arrangement_score
            .min_containment_margin
            .map(|value| format!("{value:.12}"))
            .unwrap_or_else(|| "n/a".to_string()),
        arrangement_score.max_overlap,
        arrangement_score.max_containment_violation,
        arrangement_score.sum_overlap_squared,
        arrangement.source
    );
    write_candidate(&args, &arrangement, arrangement_score)?;

    if args.require_valid
        && (arrangement_score.max_overlap > 1.0e-9
            || arrangement_score.max_containment_violation > 1.0e-9)
    {
        bail!("no valid construction found within the search budget")
    }

    Ok(())
}

fn main() -> Result<()> {
    run()
}
