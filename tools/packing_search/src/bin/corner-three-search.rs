use std::f64::consts::{FRAC_PI_2, FRAC_PI_4, PI};
use std::fs;
use std::path::PathBuf;

use anyhow::{bail, Context, Result};
use clap::Parser;
use inari::Interval;
use serde::Serialize;

#[derive(Parser, Debug)]
#[command(
    version,
    about = "Search/prove the two-corner reduction for three rotated unit squares"
)]
struct Args {
    #[arg(long)]
    a: f64,

    #[arg(long)]
    b: f64,

    #[arg(long, default_value_t = 2_000_000)]
    max_nodes: usize,

    #[arg(long, default_value_t = 80)]
    max_depth: usize,

    #[arg(long, default_value_t = 10.0)]
    position_branch_weight: f64,

    #[arg(long, default_value_t = 1.0e-10)]
    witness_margin: f64,

    #[arg(long)]
    out: Option<PathBuf>,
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
    squares: [SquareBox; 3],
    depth: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum SearchStatus {
    Feasible,
    CornerInfeasible,
    UnknownMaxNodes,
    UnknownDepth,
}

#[derive(Clone, Copy, Debug)]
struct MarginBounds {
    lower: f64,
    upper: f64,
}

#[derive(Clone, Copy, Debug, Serialize)]
struct Square {
    x: f64,
    y: f64,
    theta: f64,
}

#[derive(Debug, Serialize)]
struct WitnessOutput {
    a: f64,
    b: f64,
    n: usize,
    source: String,
    max_overlap: f64,
    min_pair_margin: f64,
    sum_overlap_squared: f64,
    valid: bool,
    squares: [Square; 3],
}

#[derive(Clone, Debug)]
struct SearchResult {
    status: SearchStatus,
    nodes: usize,
    unknown_leaves: usize,
    feasible_leaves: usize,
    assignments: usize,
    unknown_assignments: usize,
    corner: (f64, f64),
    witness: Option<[Square; 3]>,
    min_pair_margin: f64,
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

fn dot_interval(u: (Interval, Interval), v: (Interval, Interval)) -> Interval {
    u.0 * v.0 + u.1 * v.1
}

fn axes_interval(theta: Interval) -> [(Interval, Interval); 2] {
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

fn axis_margin_bounds(
    delta: (Interval, Interval),
    left_axes: [(Interval, Interval); 2],
    right_axes: [(Interval, Interval); 2],
    axis: (Interval, Interval),
) -> Result<MarginBounds> {
    let half = interval(0.5, 0.5)?;
    let projected_distance = dot_interval(delta, axis).abs();
    let left_radius =
        half * (dot_interval(left_axes[0], axis).abs() + dot_interval(left_axes[1], axis).abs());
    let right_radius =
        half * (dot_interval(right_axes[0], axis).abs() + dot_interval(right_axes[1], axis).abs());
    let margin = projected_distance - left_radius - right_radius;
    Ok(MarginBounds {
        lower: margin.inf(),
        upper: margin.sup().min(projected_distance.sup() - 1.0),
    })
}

fn pair_axis_margin_bounds(left: SquareBox, right: SquareBox) -> Result<[MarginBounds; 4]> {
    let (left_x, left_y, left_theta) = square_intervals(left)?;
    let (right_x, right_y, right_theta) = square_intervals(right)?;
    let left_axes = axes_interval(left_theta);
    let right_axes = axes_interval(right_theta);
    let delta = (right_x - left_x, right_y - left_y);
    Ok([
        axis_margin_bounds(delta, left_axes, right_axes, left_axes[0])?,
        axis_margin_bounds(delta, left_axes, right_axes, left_axes[1])?,
        axis_margin_bounds(delta, left_axes, right_axes, right_axes[0])?,
        axis_margin_bounds(delta, left_axes, right_axes, right_axes[1])?,
    ])
}

fn interval_gap(left_low: f64, left_high: f64, right_low: f64, right_high: f64) -> f64 {
    if left_high < right_low {
        next_down(right_low - left_high).max(0.0)
    } else if right_high < left_low {
        next_down(left_low - right_high).max(0.0)
    } else {
        0.0
    }
}

fn pair_forced_circumdisk_disjoint(left: SquareBox, right: SquareBox) -> bool {
    let dx = interval_gap(left.x_low, left.x_high, right.x_low, right.x_high);
    let dy = interval_gap(left.y_low, left.y_high, right.y_low, right.y_high);
    next_down(dx * dx + dy * dy) > 2.0
}

fn interval_abs_sup(value: Interval) -> f64 {
    value.inf().abs().max(value.sup().abs())
}

fn forced_center_in_square_neighborhood(
    center_delta: (Interval, Interval),
    square_axes: [(Interval, Interval); 2],
) -> bool {
    let along_first = dot_interval(center_delta, square_axes[0]);
    let along_second = dot_interval(center_delta, square_axes[1]);
    let excess_first = (interval_abs_sup(along_first) - 0.5).max(0.0);
    let excess_second = (interval_abs_sup(along_second) - 0.5).max(0.0);
    excess_first * excess_first + excess_second * excess_second < 0.25
}

fn pair_forced_disk_overlap(left: SquareBox, right: SquareBox) -> Result<bool> {
    let (left_x, left_y, left_theta) = square_intervals(left)?;
    let (right_x, right_y, right_theta) = square_intervals(right)?;
    let left_axes = axes_interval(left_theta);
    let right_axes = axes_interval(right_theta);
    let left_to_right = (right_x - left_x, right_y - left_y);
    let right_to_left = (left_x - right_x, left_y - right_y);
    Ok(
        forced_center_in_square_neighborhood(left_to_right, left_axes)
            || forced_center_in_square_neighborhood(right_to_left, right_axes),
    )
}

fn axis_angle(mut angle: f64) -> f64 {
    angle %= PI;
    if angle < 0.0 {
        angle += PI;
    }
    if angle >= FRAC_PI_2 {
        angle -= FRAC_PI_2;
    }
    angle
}

fn angle_alignment_tolerance(distance_upper: f64) -> f64 {
    if distance_upper <= 1.0 {
        return 0.0;
    }
    let beta = (1.0 / distance_upper).clamp(-1.0, 1.0).acos();
    let support_limit = 2.0 * distance_upper - 1.0;
    let alpha = if support_limit >= 2.0_f64.sqrt() {
        FRAC_PI_2 / 2.0
    } else {
        let ratio = (support_limit / 2.0_f64.sqrt()).clamp(-1.0, 1.0);
        (FRAC_PI_2 / 2.0 - ratio.acos()).max(0.0)
    };
    beta + alpha
}

fn direction_axis_arc(dx_low: f64, dx_high: f64, dy_low: f64, dy_high: f64) -> Option<(f64, f64)> {
    if dx_low <= 0.0 && dx_high >= 0.0 && dy_low <= 0.0 && dy_high >= 0.0 {
        return None;
    }
    let mut points = [
        axis_angle(dy_low.atan2(dx_low)),
        axis_angle(dy_low.atan2(dx_high)),
        axis_angle(dy_high.atan2(dx_low)),
        axis_angle(dy_high.atan2(dx_high)),
    ];
    points.sort_by(|left, right| left.total_cmp(right));

    let mut largest_gap = -1.0;
    let mut gap_index = 0usize;
    for index in 0..points.len() {
        let next = (index + 1) % points.len();
        let gap = if next == 0 {
            points[0] + FRAC_PI_2 - points[index]
        } else {
            points[next] - points[index]
        };
        if gap > largest_gap {
            largest_gap = gap;
            gap_index = index;
        }
    }

    let start_index = (gap_index + 1) % points.len();
    let start = points[start_index];
    let length = FRAC_PI_2 - largest_gap;
    Some((start, length.max(0.0)))
}

fn add_allowed_arc(allowed: &mut Vec<(f64, f64)>, start: f64, length: f64, tolerance: f64) {
    let expanded_length = length + 2.0 * tolerance + 1e-12;
    if expanded_length >= FRAC_PI_2 {
        allowed.push((0.0, FRAC_PI_2));
        return;
    }
    let mut expanded_start = start - tolerance - 1e-12;
    while expanded_start < 0.0 {
        expanded_start += FRAC_PI_2;
    }
    while expanded_start >= FRAC_PI_2 {
        expanded_start -= FRAC_PI_2;
    }
    let expanded_end = expanded_start + expanded_length;
    if expanded_end <= FRAC_PI_2 {
        allowed.push((expanded_start, expanded_end));
    } else {
        allowed.push((expanded_start, FRAC_PI_2));
        allowed.push((0.0, expanded_end - FRAC_PI_2));
    }
}

fn intersect_allowed(current: &[(f64, f64)], allowed: &[(f64, f64)]) -> Vec<(f64, f64)> {
    let mut intersection = Vec::new();
    for &(left_low, left_high) in current {
        for &(right_low, right_high) in allowed {
            let low = left_low.max(right_low);
            let high = left_high.min(right_high);
            if low <= high {
                intersection.push((low, high));
            }
        }
    }
    intersection
}

fn pair_axis_alignment_constraint(square: SquareBox, other: SquareBox) -> Option<(f64, f64, f64)> {
    let dx_low = other.x_low - square.x_high;
    let dx_high = other.x_high - square.x_low;
    let dy_low = other.y_low - square.y_high;
    let dy_high = other.y_high - square.y_low;
    let distance_upper = dx_low
        .abs()
        .max(dx_high.abs())
        .hypot(dy_low.abs().max(dy_high.abs()));
    let tolerance = angle_alignment_tolerance(distance_upper);
    if tolerance >= FRAC_PI_2 / 2.0 {
        return None;
    }
    let (start, length) = direction_axis_arc(dx_low, dx_high, dy_low, dy_high)?;
    Some((start, length, tolerance))
}

fn forced_axis_alignment_infeasible(search_box: &SearchBox) -> bool {
    for (index, square) in search_box.squares.iter().copied().enumerate() {
        let mut possible = vec![(square.theta_low, square.theta_high)];
        for (other_index, other) in search_box.squares.iter().copied().enumerate() {
            if index == other_index {
                continue;
            }
            let Some((start, length, tolerance)) = pair_axis_alignment_constraint(square, other)
            else {
                continue;
            };
            let mut allowed = Vec::new();
            add_allowed_arc(&mut allowed, start, length, tolerance);
            possible = intersect_allowed(&possible, &allowed);
            if possible.is_empty() {
                return true;
            }
        }
    }
    false
}

fn classify_axis_assignment(
    search_box: &SearchBox,
    pairs: &[(usize, usize)],
    assignment: &[usize],
) -> Result<Option<bool>> {
    if forced_axis_alignment_infeasible(search_box) {
        return Ok(Some(false));
    }

    let mut forced = true;
    for (pair_index, &(i, j)) in pairs.iter().enumerate() {
        if pair_forced_circumdisk_disjoint(search_box.squares[i], search_box.squares[j]) {
            continue;
        }
        if pair_forced_disk_overlap(search_box.squares[i], search_box.squares[j])? {
            return Ok(Some(false));
        }
        let margins = pair_axis_margin_bounds(search_box.squares[i], search_box.squares[j])?;
        let margin = margins[assignment[pair_index]];
        if margin.upper < 0.0 {
            return Ok(Some(false));
        }
        if margin.lower < 0.0 {
            forced = false;
        }
    }
    if forced {
        Ok(Some(true))
    } else {
        Ok(None)
    }
}

fn axes(theta: f64) -> [(f64, f64); 2] {
    let (s, c) = theta.sin_cos();
    [(c, s), (-s, c)]
}

fn dot(u: (f64, f64), v: (f64, f64)) -> f64 {
    u.0 * v.0 + u.1 * v.1
}

fn pair_margin(left: Square, right: Square) -> f64 {
    let left_axes = axes(left.theta);
    let right_axes = axes(right.theta);
    let delta = (right.x - left.x, right.y - left.y);
    let mut best = f64::NEG_INFINITY;
    for axis in [left_axes[0], left_axes[1], right_axes[0], right_axes[1]] {
        let projected_distance = dot(delta, axis).abs();
        let left_radius = 0.5 * (dot(left_axes[0], axis).abs() + dot(left_axes[1], axis).abs());
        let right_radius = 0.5 * (dot(right_axes[0], axis).abs() + dot(right_axes[1], axis).abs());
        best = best.max(projected_distance - left_radius - right_radius);
    }
    best
}

fn score(squares: &[Square; 3]) -> (f64, f64, f64) {
    let mut min_margin = f64::INFINITY;
    let mut max_overlap = 0.0_f64;
    let mut sum_overlap_squared = 0.0_f64;
    for i in 0..3 {
        for j in (i + 1)..3 {
            let margin = pair_margin(squares[i], squares[j]);
            min_margin = min_margin.min(margin);
            let overlap = (-margin).max(0.0);
            max_overlap = max_overlap.max(overlap);
            sum_overlap_squared += overlap * overlap;
        }
    }
    (min_margin, max_overlap, sum_overlap_squared)
}

fn sample(search_box: &SearchBox) -> [Square; 3] {
    search_box.squares.map(|square| Square {
        x: 0.5 * (square.x_low + square.x_high),
        y: 0.5 * (square.y_low + square.y_high),
        theta: 0.5 * (square.theta_low + square.theta_high),
    })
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
            let midpoint = 0.5 * (square.x_low + square.x_high);
            if midpoint <= square.x_low || midpoint >= square.x_high {
                return None;
            }
            left.squares[index].x_high = midpoint;
            right.squares[index].x_low = midpoint;
        }
        1 => {
            let midpoint = 0.5 * (square.y_low + square.y_high);
            if midpoint <= square.y_low || midpoint >= square.y_high {
                return None;
            }
            left.squares[index].y_high = midpoint;
            right.squares[index].y_low = midpoint;
        }
        2 => {
            let midpoint = 0.5 * (square.theta_low + square.theta_high);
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

fn search_assignment(
    initial: &SearchBox,
    pairs: &[(usize, usize)],
    assignment: &[usize],
    max_nodes: usize,
    max_depth: usize,
    position_branch_weight: f64,
    witness_margin: f64,
    nodes: &mut usize,
) -> Result<(SearchStatus, usize, usize, Option<[Square; 3]>, f64)> {
    let mut stack = vec![initial.clone()];
    let mut unknown_leaves = 0usize;
    let mut feasible_leaves = 0usize;
    let mut best_witness = None;
    let mut best_margin = f64::NEG_INFINITY;

    while let Some(search_box) = stack.pop() {
        *nodes += 1;
        if *nodes > max_nodes {
            return Ok((
                SearchStatus::UnknownMaxNodes,
                unknown_leaves,
                feasible_leaves,
                best_witness,
                best_margin,
            ));
        }

        let sampled = sample(&search_box);
        let (sample_margin, _, _) = score(&sampled);
        if sample_margin > best_margin {
            best_margin = sample_margin;
            best_witness = Some(sampled);
        }
        if sample_margin >= witness_margin {
            return Ok((
                SearchStatus::Feasible,
                unknown_leaves,
                feasible_leaves + 1,
                Some(sampled),
                sample_margin,
            ));
        }

        match classify_axis_assignment(&search_box, pairs, assignment)? {
            Some(false) => continue,
            Some(true) => {
                feasible_leaves += 1;
                return Ok((
                    SearchStatus::Feasible,
                    unknown_leaves,
                    feasible_leaves,
                    best_witness,
                    best_margin,
                ));
            }
            None => {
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
            SearchStatus::CornerInfeasible,
            unknown_leaves,
            feasible_leaves,
            best_witness,
            best_margin,
        ))
    } else {
        Ok((
            SearchStatus::UnknownDepth,
            unknown_leaves,
            feasible_leaves,
            best_witness,
            best_margin,
        ))
    }
}

fn search_corner(initial: SearchBox, corner: (f64, f64), args: &Args) -> Result<SearchResult> {
    if let Some((witness, margin)) = seeded_witness(args.a, args.b, corner, args.witness_margin) {
        return Ok(SearchResult {
            status: SearchStatus::Feasible,
            nodes: 0,
            unknown_leaves: 0,
            feasible_leaves: 1,
            assignments: 0,
            unknown_assignments: 0,
            corner,
            witness: Some(witness),
            min_pair_margin: margin,
        });
    }

    let mut pairs = Vec::new();
    for i in 0..3 {
        for j in (i + 1)..3 {
            if pair_forced_circumdisk_disjoint(initial.squares[i], initial.squares[j]) {
                continue;
            }
            if pair_forced_disk_overlap(initial.squares[i], initial.squares[j])? {
                return Ok(SearchResult {
                    status: SearchStatus::CornerInfeasible,
                    nodes: 1,
                    unknown_leaves: 0,
                    feasible_leaves: 0,
                    assignments: 0,
                    unknown_assignments: 0,
                    corner,
                    witness: None,
                    min_pair_margin: f64::NEG_INFINITY,
                });
            }
            let margins = pair_axis_margin_bounds(initial.squares[i], initial.squares[j])?;
            if margins.iter().all(|margin| margin.upper < 0.0) {
                return Ok(SearchResult {
                    status: SearchStatus::CornerInfeasible,
                    nodes: 1,
                    unknown_leaves: 0,
                    feasible_leaves: 0,
                    assignments: 0,
                    unknown_assignments: 0,
                    corner,
                    witness: None,
                    min_pair_margin: f64::NEG_INFINITY,
                });
            }
            if !margins.iter().any(|margin| margin.lower >= 0.0) {
                pairs.push((i, j));
            }
        }
    }

    let assignment_count = 4usize.pow(pairs.len() as u32);
    let mut nodes = 0usize;
    let mut unknown_leaves = 0usize;
    let mut feasible_leaves = 0usize;
    let mut unknown_assignments = 0usize;
    let mut best_witness = None;
    let mut best_margin = f64::NEG_INFINITY;

    for encoded in 0..assignment_count {
        let mut value = encoded;
        let mut assignment = vec![0usize; pairs.len()];
        for axis in &mut assignment {
            *axis = value % 4;
            value /= 4;
        }
        let (status, assignment_unknown, assignment_feasible, witness, margin) = search_assignment(
            &initial,
            &pairs,
            &assignment,
            args.max_nodes,
            args.max_depth,
            args.position_branch_weight,
            args.witness_margin,
            &mut nodes,
        )?;
        unknown_leaves += assignment_unknown;
        feasible_leaves += assignment_feasible;
        if margin > best_margin {
            best_margin = margin;
            best_witness = witness;
        }
        match status {
            SearchStatus::Feasible => {
                return Ok(SearchResult {
                    status,
                    nodes,
                    unknown_leaves,
                    feasible_leaves,
                    assignments: encoded + 1,
                    unknown_assignments,
                    corner,
                    witness: best_witness,
                    min_pair_margin: best_margin,
                });
            }
            SearchStatus::CornerInfeasible => {}
            SearchStatus::UnknownMaxNodes => {
                unknown_assignments += 1;
                return Ok(SearchResult {
                    status,
                    nodes,
                    unknown_leaves,
                    feasible_leaves,
                    assignments: encoded + 1,
                    unknown_assignments,
                    corner,
                    witness: best_witness,
                    min_pair_margin: best_margin,
                });
            }
            SearchStatus::UnknownDepth => {
                unknown_assignments += 1;
            }
        }
    }

    let status = if unknown_assignments == 0 {
        SearchStatus::CornerInfeasible
    } else {
        SearchStatus::UnknownDepth
    };
    Ok(SearchResult {
        status,
        nodes,
        unknown_leaves,
        feasible_leaves,
        assignments: assignment_count,
        unknown_assignments,
        corner,
        witness: best_witness,
        min_pair_margin: best_margin,
    })
}

fn seeded_witness(
    a: f64,
    b: f64,
    corner: (f64, f64),
    witness_margin: f64,
) -> Option<([Square; 3], f64)> {
    let mut candidates = Vec::new();
    let theta_values = [0.0, FRAC_PI_4, FRAC_PI_2];

    for theta in theta_values {
        candidates.push([
            Square { x: 0.0, y: 0.0, theta },
            Square {
                x: corner.0,
                y: corner.1,
                theta,
            },
            Square {
                x: 0.5 * a,
                y: 0.5 * b,
                theta,
            },
        ]);
    }

    if corner.0 == 0.0 && corner.1 == b {
        candidates.push([
            Square {
                x: 0.0,
                y: 0.0,
                theta: FRAC_PI_4,
            },
            Square {
                x: 0.0,
                y: b,
                theta: FRAC_PI_4,
            },
            Square {
                x: a,
                y: 0.5 * b,
                theta: FRAC_PI_4,
            },
        ]);
    }
    if corner.0 == a && corner.1 == 0.0 {
        candidates.push([
            Square {
                x: 0.0,
                y: 0.0,
                theta: FRAC_PI_4,
            },
            Square {
                x: a,
                y: 0.0,
                theta: FRAC_PI_4,
            },
            Square {
                x: 0.5 * a,
                y: b,
                theta: FRAC_PI_4,
            },
        ]);
    }
    if corner.0 == a && corner.1 == b {
        candidates.push([
            Square {
                x: 0.0,
                y: 0.0,
                theta: FRAC_PI_4,
            },
            Square {
                x: a,
                y: b,
                theta: FRAC_PI_4,
            },
            Square {
                x: 0.0,
                y: 0.5 * b,
                theta: FRAC_PI_4,
            },
        ]);
        candidates.push([
            Square {
                x: 0.0,
                y: 0.0,
                theta: FRAC_PI_4,
            },
            Square {
                x: a,
                y: b,
                theta: FRAC_PI_4,
            },
            Square {
                x: a,
                y: 0.5 * b,
                theta: FRAC_PI_4,
            },
        ]);
        candidates.push([
            Square {
                x: 0.0,
                y: 0.0,
                theta: FRAC_PI_4,
            },
            Square {
                x: a,
                y: b,
                theta: FRAC_PI_4,
            },
            Square {
                x: 0.5 * a,
                y: 0.0,
                theta: FRAC_PI_4,
            },
        ]);
        candidates.push([
            Square {
                x: 0.0,
                y: 0.0,
                theta: FRAC_PI_4,
            },
            Square {
                x: a,
                y: b,
                theta: FRAC_PI_4,
            },
            Square {
                x: 0.5 * a,
                y: b,
                theta: FRAC_PI_4,
            },
        ]);
    }

    let mut best = None;
    for candidate in candidates {
        let (margin, _, _) = score(&candidate);
        if margin >= witness_margin {
            return Some((candidate, margin));
        }
        if best.map_or(true, |(_, best_margin)| margin > best_margin) {
            best = Some((candidate, margin));
        }
    }
    best.filter(|(_, margin)| *margin >= witness_margin)
}

fn initial_box(a: f64, b: f64, corner: (f64, f64)) -> SearchBox {
    SearchBox {
        squares: [
            SquareBox {
                x_low: 0.0,
                x_high: 0.0,
                y_low: 0.0,
                y_high: 0.0,
                theta_low: 0.0,
                theta_high: FRAC_PI_2,
            },
            SquareBox {
                x_low: corner.0,
                x_high: corner.0,
                y_low: corner.1,
                y_high: corner.1,
                theta_low: 0.0,
                theta_high: FRAC_PI_2,
            },
            SquareBox {
                x_low: 0.0,
                x_high: a,
                y_low: 0.0,
                y_high: b,
                theta_low: 0.0,
                theta_high: FRAC_PI_2,
            },
        ],
        depth: 0,
    }
}

fn write_witness(args: &Args, result: &SearchResult) -> Result<()> {
    let Some(path) = &args.out else {
        return Ok(());
    };
    let Some(squares) = result.witness else {
        return Ok(());
    };
    let (min_pair_margin, max_overlap, sum_overlap_squared) = score(&squares);
    let output = WitnessOutput {
        a: args.a,
        b: args.b,
        n: 3,
        source: format!(
            "corner-three-search:second=({:.12},{:.12})",
            result.corner.0, result.corner.1
        ),
        max_overlap,
        min_pair_margin,
        sum_overlap_squared,
        valid: max_overlap <= 0.0,
        squares,
    };
    let text = serde_json::to_string_pretty(&output)?;
    fs::write(path, format!("{text}\n"))
        .with_context(|| format!("failed to write {}", path.display()))
}

fn run() -> Result<()> {
    let args = Args::parse();
    if args.a < 0.0 || args.b < 0.0 {
        bail!("rectangle side lengths must be nonnegative");
    }
    if !args.position_branch_weight.is_finite() || args.position_branch_weight <= 0.0 {
        bail!("--position-branch-weight must be positive and finite");
    }
    if !args.witness_margin.is_finite() {
        bail!("--witness-margin must be finite");
    }

    let corners = [(args.a, 0.0), (0.0, args.b), (args.a, args.b)];
    let mut best: Option<SearchResult> = None;
    let mut total_nodes = 0usize;
    for corner in corners {
        let result = search_corner(initial_box(args.a, args.b, corner), corner, &args)?;
        total_nodes += result.nodes;
        println!(
            "corner=({:.12},{:.12}) status={:?} nodes={} unknown_leaves={} feasible_leaves={} assignments={} unknown_assignments={} best_margin={:.12}",
            corner.0,
            corner.1,
            result.status,
            result.nodes,
            result.unknown_leaves,
            result.feasible_leaves,
            result.assignments,
            result.unknown_assignments,
            result.min_pair_margin,
        );
        if result.status == SearchStatus::Feasible {
            write_witness(&args, &result)?;
            println!(
                "result=feasible total_nodes={} witness_margin={:.12}",
                total_nodes, result.min_pair_margin
            );
            return Ok(());
        }
        if best
            .as_ref()
            .map_or(true, |current| result.min_pair_margin > current.min_pair_margin)
        {
            best = Some(result);
        }
    }

    let best = best.expect("there are three corners");
    write_witness(&args, &best)?;
    if best.status == SearchStatus::CornerInfeasible {
        println!("result=corner-infeasible total_nodes={total_nodes}");
    } else {
        println!(
            "result=unknown total_nodes={} best_corner=({:.12},{:.12}) best_margin={:.12}",
            total_nodes, best.corner.0, best.corner.1, best.min_pair_margin
        );
    }
    Ok(())
}

fn main() {
    if let Err(error) = run() {
        eprintln!("{error:?}");
        std::process::exit(1);
    }
}
