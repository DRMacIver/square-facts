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

    #[arg(long, default_value_t = 3)]
    axis_assignment_limit: usize,

    #[arg(long, default_value_t = 10.0)]
    position_branch_weight: f64,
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

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum SearchStatus {
    Feasible,
    Infeasible,
    UnknownMaxNodes,
    UnknownDepth,
}

#[derive(Clone, Copy, Debug)]
struct MarginBounds {
    lower: f64,
    upper: f64,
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

fn axis_margin_bounds(
    delta: (Interval, Interval),
    left_axes: [(Interval, Interval); 2],
    right_axes: [(Interval, Interval); 2],
    axis: (Interval, Interval),
) -> Result<MarginBounds> {
    let margin = axis_margin(delta, left_axes, right_axes, axis)?;
    let projected_distance = dot(delta, axis).abs();
    // Since this axis is one of the side axes of one square, that square has
    // projection radius exactly 1/2 on it.  Every unit square has projection
    // radius at least 1/2 on every direction, so the two radii sum to at
    // least 1.  This dependency-free upper bound is often much sharper than
    // the raw interval expression for broad angle boxes.
    Ok(MarginBounds {
        lower: margin.inf(),
        upper: margin.sup().min(projected_distance.sup() - 1.0),
    })
}

fn pair_axis_margin_bounds(left: SquareBox, right: SquareBox) -> Result<[MarginBounds; 4]> {
    let (left_x, left_y, left_theta) = square_intervals(left)?;
    let (right_x, right_y, right_theta) = square_intervals(right)?;
    let left_axes = axes(left_theta);
    let right_axes = axes(right_theta);
    let delta = (right_x - left_x, right_y - left_y);
    Ok([
        axis_margin_bounds(delta, left_axes, right_axes, left_axes[0])?,
        axis_margin_bounds(delta, left_axes, right_axes, left_axes[1])?,
        axis_margin_bounds(delta, left_axes, right_axes, right_axes[0])?,
        axis_margin_bounds(delta, left_axes, right_axes, right_axes[1])?,
    ])
}

fn interval_abs_sup(value: Interval) -> f64 {
    value.inf().abs().max(value.sup().abs())
}

fn forced_center_in_square_neighborhood(
    center_delta: (Interval, Interval),
    square_axes: [(Interval, Interval); 2],
) -> bool {
    let along_first = dot(center_delta, square_axes[0]);
    let along_second = dot(center_delta, square_axes[1]);
    let excess_first = (interval_abs_sup(along_first) - 0.5).max(0.0);
    let excess_second = (interval_abs_sup(along_second) - 0.5).max(0.0);
    excess_first * excess_first + excess_second * excess_second < 0.25
}

fn pair_forced_disk_overlap(left: SquareBox, right: SquareBox) -> Result<bool> {
    let (left_x, left_y, left_theta) = square_intervals(left)?;
    let (right_x, right_y, right_theta) = square_intervals(right)?;
    let left_axes = axes(left_theta);
    let right_axes = axes(right_theta);
    let left_to_right = (right_x - left_x, right_y - left_y);
    let right_to_left = (left_x - right_x, left_y - right_y);
    Ok(
        forced_center_in_square_neighborhood(left_to_right, left_axes)
            || forced_center_in_square_neighborhood(right_to_left, right_axes),
    )
}

fn classify(search_box: &SearchBox) -> Result<BoxStatus> {
    let mut all_pairs_forced_disjoint = true;
    for i in 0..search_box.squares.len() {
        for j in (i + 1)..search_box.squares.len() {
            if pair_forced_disk_overlap(search_box.squares[i], search_box.squares[j])? {
                return Ok(BoxStatus::Infeasible);
            }
            let margins = pair_axis_margin_bounds(search_box.squares[i], search_box.squares[j])?;
            if margins.iter().all(|margin| margin.upper < 0.0) {
                return Ok(BoxStatus::Infeasible);
            }
            if !margins.iter().any(|margin| margin.lower >= 0.0) {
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

fn classify_axis_assignment(
    search_box: &SearchBox,
    pairs: &[(usize, usize)],
    assignment: &[usize],
) -> Result<BoxStatus> {
    let mut forced = true;
    for (pair_index, &(i, j)) in pairs.iter().enumerate() {
        if pair_forced_disk_overlap(search_box.squares[i], search_box.squares[j])? {
            return Ok(BoxStatus::Infeasible);
        }
        let margins = pair_axis_margin_bounds(search_box.squares[i], search_box.squares[j])?;
        let margin = margins[assignment[pair_index]];
        if margin.upper < 0.0 {
            return Ok(BoxStatus::Infeasible);
        }
        if margin.lower < 0.0 {
            forced = false;
        }
    }
    if forced {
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

fn choose_branch(search_box: &SearchBox, position_branch_weight: f64) -> Option<(usize, usize)> {
    let mut best: Option<(f64, usize, usize)> = None;
    for (index, square) in search_box.squares.iter().copied().enumerate() {
        for axis in 0..3 {
            let width = width(square, axis);
            let normalized = if axis == 2 {
                width
            } else {
                position_branch_weight * width
            };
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

fn search_implicit(
    initial: SearchBox,
    max_nodes: usize,
    max_depth: usize,
    position_branch_weight: f64,
) -> Result<(SearchStatus, usize, usize, usize)> {
    let mut stack = vec![initial];
    let mut nodes = 0usize;
    let mut unknown_leaves = 0usize;
    let mut feasible_leaves = 0usize;

    while let Some(search_box) = stack.pop() {
        nodes += 1;
        if nodes > max_nodes {
            return Ok((
                SearchStatus::UnknownMaxNodes,
                nodes,
                unknown_leaves,
                feasible_leaves,
            ));
        }

        match classify(&search_box)? {
            BoxStatus::Infeasible => continue,
            BoxStatus::Feasible => {
                feasible_leaves += 1;
                return Ok((
                    SearchStatus::Feasible,
                    nodes,
                    unknown_leaves,
                    feasible_leaves,
                ));
            }
            BoxStatus::Unknown => {
                if search_box.depth >= max_depth {
                    unknown_leaves += 1;
                    continue;
                }
                let Some((index, axis)) = choose_branch(&search_box, position_branch_weight) else {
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
        Ok((
            SearchStatus::Infeasible,
            nodes,
            unknown_leaves,
            feasible_leaves,
        ))
    } else {
        Ok((
            SearchStatus::UnknownDepth,
            nodes,
            unknown_leaves,
            feasible_leaves,
        ))
    }
}

fn search_axis_assignment(
    initial: &SearchBox,
    pairs: &[(usize, usize)],
    assignment: &[usize],
    max_nodes: usize,
    max_depth: usize,
    position_branch_weight: f64,
    nodes: &mut usize,
) -> Result<(SearchStatus, usize, usize)> {
    let mut stack = vec![initial.clone()];
    let mut unknown_leaves = 0usize;
    let mut feasible_leaves = 0usize;

    while let Some(search_box) = stack.pop() {
        *nodes += 1;
        if *nodes > max_nodes {
            return Ok((
                SearchStatus::UnknownMaxNodes,
                unknown_leaves,
                feasible_leaves,
            ));
        }

        match classify_axis_assignment(&search_box, pairs, assignment)? {
            BoxStatus::Infeasible => continue,
            BoxStatus::Feasible => {
                feasible_leaves += 1;
                return Ok((SearchStatus::Feasible, unknown_leaves, feasible_leaves));
            }
            BoxStatus::Unknown => {
                if search_box.depth >= max_depth {
                    unknown_leaves += 1;
                    continue;
                }
                let Some((index, axis)) = choose_branch(&search_box, position_branch_weight) else {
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
        Ok((SearchStatus::Infeasible, unknown_leaves, feasible_leaves))
    } else {
        Ok((SearchStatus::UnknownDepth, unknown_leaves, feasible_leaves))
    }
}

fn search_axis_assignments(
    initial: SearchBox,
    max_nodes: usize,
    max_depth: usize,
    position_branch_weight: f64,
) -> Result<(SearchStatus, usize, usize, usize, usize, usize)> {
    let square_count = initial.squares.len();
    let pairs: Vec<_> = (0..square_count)
        .flat_map(|i| ((i + 1)..square_count).map(move |j| (i, j)))
        .collect();
    let assignment_count = 4usize.pow(pairs.len() as u32);
    let mut nodes = 0usize;
    let mut unknown_leaves = 0usize;
    let mut feasible_leaves = 0usize;
    let mut unknown_assignments = 0usize;

    for encoded in 0..assignment_count {
        let mut value = encoded;
        let mut assignment = vec![0usize; pairs.len()];
        for axis in &mut assignment {
            *axis = value % 4;
            value /= 4;
        }
        match search_axis_assignment(
            &initial,
            &pairs,
            &assignment,
            max_nodes,
            max_depth,
            position_branch_weight,
            &mut nodes,
        )? {
            (SearchStatus::Feasible, assignment_unknown, assignment_feasible) => {
                unknown_leaves += assignment_unknown;
                feasible_leaves += assignment_feasible;
                return Ok((
                    SearchStatus::Feasible,
                    nodes,
                    unknown_leaves,
                    feasible_leaves,
                    encoded + 1,
                    unknown_assignments,
                ));
            }
            (SearchStatus::Infeasible, assignment_unknown, assignment_feasible) => {
                unknown_leaves += assignment_unknown;
                feasible_leaves += assignment_feasible;
            }
            (SearchStatus::UnknownMaxNodes, assignment_unknown, assignment_feasible) => {
                unknown_leaves += assignment_unknown;
                feasible_leaves += assignment_feasible;
                unknown_assignments += 1;
                return Ok((
                    SearchStatus::UnknownMaxNodes,
                    nodes,
                    unknown_leaves,
                    feasible_leaves,
                    encoded + 1,
                    unknown_assignments,
                ));
            }
            (SearchStatus::UnknownDepth, assignment_unknown, assignment_feasible) => {
                unknown_leaves += assignment_unknown;
                feasible_leaves += assignment_feasible;
                unknown_assignments += 1;
            }
        }
    }

    if unknown_assignments == 0 {
        Ok((
            SearchStatus::Infeasible,
            nodes,
            unknown_leaves,
            feasible_leaves,
            assignment_count,
            unknown_assignments,
        ))
    } else {
        Ok((
            SearchStatus::UnknownDepth,
            nodes,
            unknown_leaves,
            feasible_leaves,
            assignment_count,
            unknown_assignments,
        ))
    }
}

fn run() -> Result<()> {
    let args = Args::parse();
    if !args.position_branch_weight.is_finite() || args.position_branch_weight <= 0.0 {
        bail!("--position-branch-weight must be positive and finite");
    }
    let initial = SearchBox {
        squares: read_input(&args.input)?,
        depth: 0,
    };
    let use_axis_assignments = initial.squares.len() <= args.axis_assignment_limit;
    if use_axis_assignments {
        let (status, nodes, unknown_leaves, feasible_leaves, assignments, unknown_assignments) =
            search_axis_assignments(
                initial,
                args.max_nodes,
                args.max_depth,
                args.position_branch_weight,
            )?;
        match status {
            SearchStatus::Feasible => println!(
                "feasible: nodes={nodes}, unknown_leaves={unknown_leaves}, feasible_leaves={feasible_leaves}, assignments={assignments}, unknown_assignments={unknown_assignments}, mode=axis_assignments"
            ),
            SearchStatus::Infeasible => println!(
                "infeasible: nodes={nodes}, unknown_leaves={unknown_leaves}, feasible_leaves={feasible_leaves}, assignments={assignments}, unknown_assignments={unknown_assignments}, mode=axis_assignments"
            ),
            SearchStatus::UnknownMaxNodes => println!(
                "unknown: nodes={nodes}, unknown_leaves={unknown_leaves}, feasible_leaves={feasible_leaves}, assignments={assignments}, unknown_assignments={unknown_assignments}, reason=max_nodes, mode=axis_assignments"
            ),
            SearchStatus::UnknownDepth => println!(
                "unknown: nodes={nodes}, unknown_leaves={unknown_leaves}, feasible_leaves={feasible_leaves}, assignments={assignments}, unknown_assignments={unknown_assignments}, reason=depth, mode=axis_assignments"
            ),
        }
    } else {
        let (status, nodes, unknown_leaves, feasible_leaves) = search_implicit(
            initial,
            args.max_nodes,
            args.max_depth,
            args.position_branch_weight,
        )?;
        match status {
            SearchStatus::Feasible => println!(
                "feasible: nodes={nodes}, unknown_leaves={unknown_leaves}, feasible_leaves={feasible_leaves}, mode=implicit"
            ),
            SearchStatus::Infeasible => println!(
                "infeasible: nodes={nodes}, unknown_leaves={unknown_leaves}, feasible_leaves={feasible_leaves}, mode=implicit"
            ),
            SearchStatus::UnknownMaxNodes => println!(
                "unknown: nodes={nodes}, unknown_leaves={unknown_leaves}, feasible_leaves={feasible_leaves}, reason=max_nodes, mode=implicit"
            ),
            SearchStatus::UnknownDepth => println!(
                "unknown: nodes={nodes}, unknown_leaves={unknown_leaves}, feasible_leaves={feasible_leaves}, reason=depth, mode=implicit"
            ),
        }
    }
    Ok(())
}

fn main() -> Result<()> {
    run()
}
