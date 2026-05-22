use std::fs;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use anyhow::{bail, Context, Result};
use clap::{Parser, ValueEnum};
use rand::{Rng, SeedableRng};
use rand_xoshiro::Xoshiro256PlusPlus;
use serde::{Deserialize, Serialize};

const OVERLAP_TOLERANCE: f64 = 1.0e-9;

#[derive(Parser, Debug)]
#[command(
    version,
    about = "Tighten a saved square-packing witness by shrinking its center rectangle"
)]
struct Args {
    witness: PathBuf,

    #[arg(long, default_value_t = 5.0)]
    seconds: f64,

    #[arg(long, default_value_t = 1)]
    seed: u64,

    #[arg(long, default_value_t = 100)]
    scale: i64,

    #[arg(long)]
    out: Option<PathBuf>,

    #[arg(long)]
    require_improvement: bool,

    #[arg(long, value_enum, default_value_t = TightenObjective::Area)]
    objective: TightenObjective,
}

#[derive(Clone, Copy, Debug, ValueEnum)]
enum TightenObjective {
    Area,
    Width,
    Height,
    MaxSide,
}

#[derive(Clone, Copy, Debug, Deserialize, Serialize)]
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

#[derive(Clone, Debug, Deserialize)]
struct CandidateInput {
    a: f64,
    b: f64,
    n: usize,
    source: String,
    squares: Vec<Square>,
}

#[derive(Debug, Serialize)]
struct CandidateOutput<'a> {
    a: f64,
    b: f64,
    n: usize,
    source: &'a str,
    max_overlap: f64,
    min_pair_margin: f64,
    sum_overlap_squared: f64,
    valid: bool,
    squares: &'a [Square],
}

#[derive(Clone, Debug)]
struct Arrangement {
    squares: Vec<Square>,
    source: String,
}

#[derive(Clone, Copy, Debug)]
struct Dimensions {
    raw_width: f64,
    raw_height: f64,
    grid_a: f64,
    grid_b: f64,
    a_index: i64,
    b_index: i64,
}

#[derive(Clone, Copy, Debug, Serialize)]
struct Score {
    min_pair_margin: f64,
    max_overlap: f64,
    sum_overlap_squared: f64,
}

fn validate_args(args: &Args) -> Result<()> {
    if args.seconds <= 0.0 {
        bail!("--seconds must be positive");
    }
    if args.scale <= 0 {
        bail!("--scale must be positive");
    }
    Ok(())
}

fn wrap_theta(theta: f64) -> f64 {
    theta.rem_euclid(std::f64::consts::FRAC_PI_2)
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

fn score(squares: &[Square]) -> Score {
    let mut min_pair_margin = f64::INFINITY;
    let mut max_overlap = 0.0_f64;
    let mut sum_overlap_squared = 0.0_f64;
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
    Score {
        min_pair_margin,
        max_overlap,
        sum_overlap_squared,
    }
}

fn read_candidate(path: &Path) -> Result<Arrangement> {
    let text =
        fs::read_to_string(path).with_context(|| format!("failed to read {}", path.display()))?;
    let input: CandidateInput = serde_json::from_str(&text)
        .with_context(|| format!("failed to parse JSON from {}", path.display()))?;
    if input.n != input.squares.len() {
        bail!(
            "candidate declares n={} but contains {} squares",
            input.n,
            input.squares.len()
        );
    }
    for (index, square) in input.squares.iter().enumerate() {
        if !(0.0..=input.a).contains(&square.x) || !(0.0..=input.b).contains(&square.y) {
            bail!("square {index} has center outside the declared rectangle");
        }
    }

    Ok(Arrangement {
        squares: input.squares,
        source: format!("{};tighten_input={}", input.source, path.display()),
    })
}

fn bounding_box(squares: &[Square]) -> (f64, f64, f64, f64) {
    let mut min_x = f64::INFINITY;
    let mut max_x = f64::NEG_INFINITY;
    let mut min_y = f64::INFINITY;
    let mut max_y = f64::NEG_INFINITY;
    for square in squares {
        min_x = min_x.min(square.x);
        max_x = max_x.max(square.x);
        min_y = min_y.min(square.y);
        max_y = max_y.max(square.y);
    }
    (min_x, max_x, min_y, max_y)
}

fn normalize_to_origin(squares: &mut [Square]) {
    let (min_x, _, min_y, _) = bounding_box(squares);
    for square in squares {
        square.x -= min_x;
        square.y -= min_y;
    }
}

fn grid_index(value: f64, scale: i64) -> i64 {
    ((value * (scale as f64)) - 1.0e-10).ceil().max(0.0) as i64
}

fn grid_value(index: i64, scale: i64) -> f64 {
    (index as f64) / (scale as f64)
}

fn dimensions(squares: &[Square], scale: i64) -> Dimensions {
    let (min_x, max_x, min_y, max_y) = bounding_box(squares);
    let raw_width = (max_x - min_x).max(0.0);
    let raw_height = (max_y - min_y).max(0.0);
    let a_index = grid_index(raw_width, scale);
    let b_index = grid_index(raw_height, scale);
    Dimensions {
        raw_width,
        raw_height,
        grid_a: grid_value(a_index, scale),
        grid_b: grid_value(b_index, scale),
        a_index,
        b_index,
    }
}

fn valid(score: Score) -> bool {
    score.max_overlap <= OVERLAP_TOLERANCE
}

fn tightening_energy(
    squares: &[Square],
    scale: i64,
    initial: Dimensions,
    objective: TightenObjective,
) -> f64 {
    let dims = dimensions(squares, scale);
    let score = score(squares);
    let area = dims.grid_a * dims.grid_b;
    let perimeter = dims.grid_a + dims.grid_b;
    let max_side = dims.grid_a.max(dims.grid_b);
    let raw_area = dims.raw_width * dims.raw_height;
    let mut energy = match objective {
        TightenObjective::Area => area + 0.02 * perimeter + 0.0001 * raw_area,
        TightenObjective::Width => {
            dims.grid_a + 0.02 * area + 0.0002 * perimeter + 0.0001 * raw_area
        }
        TightenObjective::Height => {
            dims.grid_b + 0.02 * area + 0.0002 * perimeter + 0.0001 * raw_area
        }
        TightenObjective::MaxSide => {
            max_side + 0.02 * area + 0.0002 * perimeter + 0.0001 * raw_area
        }
    };
    energy += 200.0 * score.max_overlap + 500.0 * score.sum_overlap_squared;
    if dims.a_index > initial.a_index || dims.b_index > initial.b_index {
        let excess_a = (dims.a_index - initial.a_index).max(0) as f64;
        let excess_b = (dims.b_index - initial.b_index).max(0) as f64;
        energy += 10.0 * (excess_a + excess_b);
    }
    energy
}

fn better_valid_candidate(
    candidate: &[Square],
    candidate_score: Score,
    best: &[Square],
    scale: i64,
    initial: Dimensions,
    objective: TightenObjective,
) -> bool {
    if !valid(candidate_score) {
        return false;
    }
    let candidate_dims = dimensions(candidate, scale);
    if candidate_dims.a_index > initial.a_index || candidate_dims.b_index > initial.b_index {
        return false;
    }
    let best_dims = dimensions(best, scale);
    let key = |dims: Dimensions| {
        let primary = match objective {
            TightenObjective::Area => dims.a_index * dims.b_index,
            TightenObjective::Width => dims.a_index,
            TightenObjective::Height => dims.b_index,
            TightenObjective::MaxSide => dims.a_index.max(dims.b_index),
        };
        (
            primary,
            dims.a_index * dims.b_index,
            dims.a_index + dims.b_index,
            (1_000_000.0 * dims.raw_width * dims.raw_height).round() as i64,
            (1_000_000.0 * (dims.raw_width + dims.raw_height)).round() as i64,
        )
    };
    let candidate_key = key(candidate_dims);
    let best_key = key(best_dims);
    candidate_key < best_key
}

fn mutate_local(squares: &mut [Square], rng: &mut impl Rng, xy_step: f64, theta_step: f64) {
    let index = rng.gen_range(0..squares.len());
    squares[index].x += rng.gen_range(-xy_step..=xy_step);
    squares[index].y += rng.gen_range(-xy_step..=xy_step);
    squares[index].theta =
        wrap_theta(squares[index].theta + rng.gen_range(-theta_step..=theta_step));
}

fn mutate_scale(squares: &mut [Square], rng: &mut impl Rng, scale_step: f64) {
    let (_, max_x, _, max_y) = bounding_box(squares);
    let center_x = 0.5 * max_x;
    let center_y = 0.5 * max_y;
    let sx = 1.0 + rng.gen_range(-scale_step..=0.25 * scale_step);
    let sy = 1.0 + rng.gen_range(-scale_step..=0.25 * scale_step);
    for square in squares {
        square.x = center_x + sx * (square.x - center_x);
        square.y = center_y + sy * (square.y - center_y);
    }
}

fn mutate_boundary(squares: &mut [Square], rng: &mut impl Rng, xy_step: f64) {
    let (min_x, max_x, min_y, max_y) = bounding_box(squares);
    let side = rng.gen_range(0..4);
    let tolerance = 0.15_f64.max(2.0 * xy_step);
    let delta = rng.gen_range(0.0..=xy_step);
    for square in squares {
        match side {
            0 if square.x <= min_x + tolerance => square.x += delta,
            1 if square.x >= max_x - tolerance => square.x -= delta,
            2 if square.y <= min_y + tolerance => square.y += delta,
            3 if square.y >= max_y - tolerance => square.y -= delta,
            _ => {}
        }
    }
}

fn tighten(args: &Args, mut arrangement: Arrangement) -> Result<Arrangement> {
    normalize_to_origin(&mut arrangement.squares);
    let initial_score = score(&arrangement.squares);
    if !valid(initial_score) {
        bail!(
            "input witness is not valid enough to tighten: max_overlap={:.12}",
            initial_score.max_overlap
        );
    }

    let initial_dims = dimensions(&arrangement.squares, args.scale);
    let deadline = Instant::now() + Duration::from_secs_f64(args.seconds);
    let mut rng = Xoshiro256PlusPlus::seed_from_u64(args.seed);
    let mut current = arrangement.squares.clone();
    let mut current_energy = tightening_energy(&current, args.scale, initial_dims, args.objective);
    let mut best = current.clone();
    let mut iterations = 0_usize;
    let start = Instant::now();

    while Instant::now() < deadline {
        iterations += 1;
        let elapsed = start.elapsed().as_secs_f64();
        let progress = (elapsed / args.seconds).clamp(0.0, 1.0);
        let cooling = (1.0 - progress).max(0.03);
        let dims = dimensions(&current, args.scale);
        let xy_step = 0.04 * dims.raw_width.max(dims.raw_height).max(1.0) * cooling + 0.0002;
        let theta_step = 0.12 * cooling + 0.0002;
        let scale_step = 0.025 * cooling + 0.00002;
        let temperature = 0.04 * cooling + 1.0e-6;

        let old = current.clone();
        match rng.gen_range(0..10) {
            0 | 1 => mutate_scale(&mut current, &mut rng, scale_step),
            2 => mutate_boundary(&mut current, &mut rng, xy_step),
            _ => mutate_local(&mut current, &mut rng, xy_step, theta_step),
        }
        normalize_to_origin(&mut current);

        let new_energy = tightening_energy(&current, args.scale, initial_dims, args.objective);
        let accept = new_energy <= current_energy
            || rng.gen::<f64>() < ((current_energy - new_energy) / temperature).exp();
        if accept {
            current_energy = new_energy;
            let current_score = score(&current);
            if better_valid_candidate(
                &current,
                current_score,
                &best,
                args.scale,
                initial_dims,
                args.objective,
            ) {
                best = current.clone();
            }
        } else {
            current = old;
        }
    }

    let best_dims = dimensions(&best, args.scale);
    arrangement.squares = best;
    arrangement.source = format!(
        "{};tighten:objective={:?},seconds={:.3},iterations={},grid=({:.6},{:.6})",
        arrangement.source,
        args.objective,
        args.seconds,
        iterations,
        best_dims.grid_a,
        best_dims.grid_b
    );
    Ok(arrangement)
}

fn write_candidate(args: &Args, arrangement: &Arrangement, arrangement_score: Score) -> Result<()> {
    let Some(path) = &args.out else {
        return Ok(());
    };
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)
            .with_context(|| format!("failed to create {}", parent.display()))?;
    }
    let dims = dimensions(&arrangement.squares, args.scale);
    let output = CandidateOutput {
        a: dims.grid_a,
        b: dims.grid_b,
        n: arrangement.squares.len(),
        source: &arrangement.source,
        max_overlap: arrangement_score.max_overlap,
        min_pair_margin: arrangement_score.min_pair_margin,
        sum_overlap_squared: arrangement_score.sum_overlap_squared,
        valid: valid(arrangement_score),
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

    let input = read_candidate(&args.witness)?;
    let initial_dims = dimensions(&input.squares, args.scale);
    let tightened = tighten(&args, input)?;
    let tightened_score = score(&tightened.squares);
    let tightened_dims = dimensions(&tightened.squares, args.scale);
    println!(
        "tightened: {} squares, grid ({:.6},{:.6}) -> ({:.6},{:.6}), raw ({:.9},{:.9}), min_pair_margin={:.12}, max_overlap={:.12}",
        tightened.squares.len(),
        initial_dims.grid_a,
        initial_dims.grid_b,
        tightened_dims.grid_a,
        tightened_dims.grid_b,
        tightened_dims.raw_width,
        tightened_dims.raw_height,
        tightened_score.min_pair_margin,
        tightened_score.max_overlap
    );

    if args.require_improvement
        && tightened_dims.a_index >= initial_dims.a_index
        && tightened_dims.b_index >= initial_dims.b_index
    {
        bail!("tightening did not improve either grid side length");
    }

    write_candidate(&args, &tightened, tightened_score)?;
    Ok(())
}

fn main() -> Result<()> {
    run()
}
