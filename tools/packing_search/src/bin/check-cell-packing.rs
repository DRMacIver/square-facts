use std::fs;
use std::path::{Path, PathBuf};

use anyhow::{bail, Context, Result};
use clap::Parser;
use inari::Interval;
use serde::Deserialize;

#[derive(Parser, Debug)]
#[command(
    version,
    about = "Interval-check whether a SAT cell model can realize actual rotated unit squares"
)]
struct Args {
    input: PathBuf,

    #[arg(long, default_value_t = 500_000)]
    max_nodes: usize,

    #[arg(long, default_value_t = 64)]
    max_depth: usize,
}

#[derive(Debug, Deserialize)]
struct SatResult {
    selected_cells: Vec<SelectedCell>,
}

#[derive(Clone, Debug, Deserialize)]
struct SelectedCell {
    x_interval: [String; 2],
    y_interval: [String; 2],
}

#[derive(Clone, Copy, Debug)]
struct SquareBox {
    x_low: f64,
    x_high: f64,
    y_low: f64,
    y_high: f64,
    theta_low: f64,
    theta_high: f64,
}

#[derive(Clone, Debug)]
struct SearchBox {
    squares: Vec<SquareBox>,
    depth: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum BoxStatus {
    Feasible,
    Infeasible,
    Unknown,
}

fn parse_bound(text: &str) -> Result<f64> {
    if let Some((numerator, denominator)) = text.split_once('/') {
        let numerator: f64 = numerator
            .parse()
            .with_context(|| format!("invalid rational numerator {text:?}"))?;
        let denominator: f64 = denominator
            .parse()
            .with_context(|| format!("invalid rational denominator {text:?}"))?;
        if denominator == 0.0 {
            bail!("invalid zero denominator in {text:?}");
        }
        Ok(numerator / denominator)
    } else {
        text.parse()
            .with_context(|| format!("invalid numeric bound {text:?}"))
    }
}

fn next_down(value: f64) -> f64 {
    if value.is_nan() || value == f64::NEG_INFINITY {
        return value;
    }
    if value == 0.0 {
        return -f64::MIN_POSITIVE;
    }
    let bits = value.to_bits();
    if value > 0.0 {
        f64::from_bits(bits - 1)
    } else {
        f64::from_bits(bits + 1)
    }
}

fn next_up(value: f64) -> f64 {
    if value.is_nan() || value == f64::INFINITY {
        return value;
    }
    if value == -0.0 {
        return f64::MIN_POSITIVE;
    }
    let bits = value.to_bits();
    if value >= 0.0 {
        f64::from_bits(bits + 1)
    } else {
        f64::from_bits(bits - 1)
    }
}

fn interval(low: f64, high: f64) -> Result<Interval> {
    if low > high {
        bail!("invalid interval [{low}, {high}]");
    }
    let low = next_down(low);
    let high = next_up(high);
    format!("[{low:.17}, {high:.17}]")
        .parse::<Interval>()
        .with_context(|| format!("failed to parse interval [{low}, {high}]"))
}

fn dot(u: (Interval, Interval), v: (Interval, Interval)) -> Interval {
    u.0 * v.0 + u.1 * v.1
}

fn axes(theta: Interval) -> [(Interval, Interval); 2] {
    let c = theta.cos();
    let s = theta.sin();
    [(c, s), (-s, c)]
}

fn square_intervals(square: SquareBox) -> Result<(Interval, Interval, Interval)> {
    Ok((
        interval(square.x_low, square.x_high)?,
        interval(square.y_low, square.y_high)?,
        interval(square.theta_low, square.theta_high)?,
    ))
}

fn axis_margin(
    delta: (Interval, Interval),
    left_axes: [(Interval, Interval); 2],
    right_axes: [(Interval, Interval); 2],
    axis: (Interval, Interval),
) -> Result<Interval> {
    let half = interval(0.5, 0.5)?;
    let projected_distance = dot(delta, axis).abs();
    let left_radius = half * (dot(left_axes[0], axis).abs() + dot(left_axes[1], axis).abs());
    let right_radius = half * (dot(right_axes[0], axis).abs() + dot(right_axes[1], axis).abs());
    Ok(projected_distance - left_radius - right_radius)
}

fn pair_axis_margins(left: SquareBox, right: SquareBox) -> Result<[Interval; 4]> {
    let (left_x, left_y, left_theta) = square_intervals(left)?;
    let (right_x, right_y, right_theta) = square_intervals(right)?;
    let left_axes = axes(left_theta);
    let right_axes = axes(right_theta);
    let delta = (right_x - left_x, right_y - left_y);
    Ok([
        axis_margin(delta, left_axes, right_axes, left_axes[0])?,
        axis_margin(delta, left_axes, right_axes, left_axes[1])?,
        axis_margin(delta, left_axes, right_axes, right_axes[0])?,
        axis_margin(delta, left_axes, right_axes, right_axes[1])?,
    ])
}

fn classify(search_box: &SearchBox) -> Result<BoxStatus> {
    let mut all_pairs_forced_disjoint = true;
    for i in 0..search_box.squares.len() {
        for j in (i + 1)..search_box.squares.len() {
            let margins = pair_axis_margins(search_box.squares[i], search_box.squares[j])?;
            if margins.iter().all(|margin| margin.sup() < 0.0) {
                return Ok(BoxStatus::Infeasible);
            }
            if !margins.iter().any(|margin| margin.inf() >= 0.0) {
                all_pairs_forced_disjoint = false;
            }
        }
    }
    if all_pairs_forced_disjoint {
        Ok(BoxStatus::Feasible)
    } else {
        Ok(BoxStatus::Unknown)
    }
}

fn width(square: SquareBox, axis: usize) -> f64 {
    match axis {
        0 => square.x_high - square.x_low,
        1 => square.y_high - square.y_low,
        2 => square.theta_high - square.theta_low,
        _ => unreachable!(),
    }
}

fn choose_branch(search_box: &SearchBox) -> Option<(usize, usize)> {
    let mut best: Option<(f64, usize, usize)> = None;
    for (index, square) in search_box.squares.iter().copied().enumerate() {
        for axis in 0..3 {
            let width = width(square, axis);
            let normalized = if axis == 2 { width } else { 10.0 * width };
            if normalized <= 0.0 {
                continue;
            }
            if best.map_or(true, |(best_width, _, _)| normalized > best_width) {
                best = Some((normalized, index, axis));
            }
        }
    }
    best.map(|(_, index, axis)| (index, axis))
}

fn split(search_box: &SearchBox, index: usize, axis: usize) -> Option<(SearchBox, SearchBox)> {
    let mut left = search_box.clone();
    let mut right = search_box.clone();
    left.depth += 1;
    right.depth += 1;
    let square = search_box.squares[index];
    match axis {
        0 => {
            let midpoint = (square.x_low + square.x_high) / 2.0;
            if midpoint <= square.x_low || midpoint >= square.x_high {
                return None;
            }
            left.squares[index].x_high = midpoint;
            right.squares[index].x_low = midpoint;
        }
        1 => {
            let midpoint = (square.y_low + square.y_high) / 2.0;
            if midpoint <= square.y_low || midpoint >= square.y_high {
                return None;
            }
            left.squares[index].y_high = midpoint;
            right.squares[index].y_low = midpoint;
        }
        2 => {
            let midpoint = (square.theta_low + square.theta_high) / 2.0;
            if midpoint <= square.theta_low || midpoint >= square.theta_high {
                return None;
            }
            left.squares[index].theta_high = midpoint;
            right.squares[index].theta_low = midpoint;
        }
        _ => unreachable!(),
    }
    Some((left, right))
}

fn read_input(path: &Path) -> Result<Vec<SquareBox>> {
    let text =
        fs::read_to_string(path).with_context(|| format!("failed to read {}", path.display()))?;
    let result: SatResult = serde_json::from_str(&text)
        .with_context(|| format!("failed to parse {}", path.display()))?;
    if result.selected_cells.is_empty() {
        bail!("{} has no selected_cells", path.display());
    }

    let mut boxes = Vec::with_capacity(result.selected_cells.len());
    for cell in result.selected_cells {
        boxes.push(SquareBox {
            x_low: parse_bound(&cell.x_interval[0])?,
            x_high: parse_bound(&cell.x_interval[1])?,
            y_low: parse_bound(&cell.y_interval[0])?,
            y_high: parse_bound(&cell.y_interval[1])?,
            theta_low: 0.0,
            theta_high: std::f64::consts::FRAC_PI_2,
        });
    }
    Ok(boxes)
}

fn run() -> Result<()> {
    let args = Args::parse();
    let initial = SearchBox {
        squares: read_input(&args.input)?,
        depth: 0,
    };
    let mut stack = vec![initial];
    let mut nodes = 0usize;
    let mut unknown_leaves = 0usize;
    let mut feasible_leaves = 0usize;

    while let Some(search_box) = stack.pop() {
        nodes += 1;
        if nodes > args.max_nodes {
            println!(
                "unknown: nodes={nodes}, unknown_leaves={unknown_leaves}, feasible_leaves={feasible_leaves}, reason=max_nodes"
            );
            return Ok(());
        }

        match classify(&search_box)? {
            BoxStatus::Infeasible => continue,
            BoxStatus::Feasible => {
                feasible_leaves += 1;
                println!(
                    "feasible: nodes={nodes}, unknown_leaves={unknown_leaves}, feasible_leaves={feasible_leaves}"
                );
                return Ok(());
            }
            BoxStatus::Unknown => {
                if search_box.depth >= args.max_depth {
                    unknown_leaves += 1;
                    continue;
                }
                let Some((index, axis)) = choose_branch(&search_box) else {
                    unknown_leaves += 1;
                    continue;
                };
                let Some((left, right)) = split(&search_box, index, axis) else {
                    unknown_leaves += 1;
                    continue;
                };
                stack.push(left);
                stack.push(right);
            }
        }
    }

    if unknown_leaves == 0 {
        println!("infeasible: nodes={nodes}, unknown_leaves=0, feasible_leaves={feasible_leaves}");
    } else {
        println!(
            "unknown: nodes={nodes}, unknown_leaves={unknown_leaves}, feasible_leaves={feasible_leaves}, reason=depth"
        );
    }
    Ok(())
}

fn main() -> Result<()> {
    run()
}
