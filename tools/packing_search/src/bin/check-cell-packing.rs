use std::f64::consts::{FRAC_PI_2, PI};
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
    container: Option<ContainerText>,
}

#[derive(Clone, Debug, Deserialize)]
struct SelectedCell {
    x_interval: [String; 2],
    y_interval: [String; 2],
}

#[derive(Clone, Debug, Deserialize)]
struct ContainerText {
    a: String,
    b: String,
    #[serde(default)]
    x_offset: Option<String>,
    #[serde(default)]
    y_offset: Option<String>,
}

#[derive(Clone, Copy, Debug)]
struct Container {
    a: f64,
    b: f64,
    x_offset: f64,
    y_offset: f64,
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
    container: Option<Container>,
    depth: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum BoxStatus {
    Feasible,
    Infeasible,
    Unknown,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ContainmentStatus {
    Forced,
    Impossible,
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

#[derive(Clone, Copy, Debug)]
struct ChordBounds {
    below: f64,
    above: f64,
    length: f64,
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

fn vertical_line_x(search_box: &SearchBox) -> Option<f64> {
    let x_low = search_box
        .squares
        .iter()
        .map(|square| square.x_low)
        .fold(f64::INFINITY, f64::min);
    let x_high = search_box
        .squares
        .iter()
        .map(|square| square.x_high)
        .fold(f64::NEG_INFINITY, f64::max);
    if !x_low.is_finite() || !x_high.is_finite() || x_high - x_low > 1.0 {
        None
    } else {
        Some((x_low + x_high) / 2.0)
    }
}

fn update_vertical_constraint(
    lower_sup: &mut f64,
    upper_inf: &mut f64,
    offset: Interval,
    coefficient: Interval,
    denominator: Interval,
) -> Result<()> {
    if denominator.inf() <= 0.0 {
        return Ok(());
    }
    let half = interval(0.5, 0.5)?;
    let lower = (-half - offset * coefficient) / denominator;
    let upper = (half - offset * coefficient) / denominator;
    *lower_sup = lower_sup.max(lower.sup());
    *upper_inf = upper_inf.min(upper.inf());
    Ok(())
}

fn vertical_chord_bounds(square: SquareBox, line_x: f64) -> Result<Option<ChordBounds>> {
    let max_offset = (line_x - square.x_low)
        .abs()
        .max((line_x - square.x_high).abs());
    if max_offset > 0.5 {
        return Ok(None);
    }
    let disk_half_chord = next_down((0.25 - max_offset * max_offset).max(0.0).sqrt());
    let offset_chord = next_down(1.0_f64.min(2.0_f64.sqrt() - 2.0 * max_offset).max(0.0));

    let (x, _, theta) = square_intervals(square)?;
    let offset = interval(line_x, line_x)? - x;
    let c = theta.cos();
    let s = theta.sin();
    let mut lower_sup = f64::NEG_INFINITY;
    let mut upper_inf = f64::INFINITY;

    // |offset*c + y*s| <= 1/2
    update_vertical_constraint(&mut lower_sup, &mut upper_inf, offset, c, s)?;
    // |-offset*s + y*c| <= 1/2
    update_vertical_constraint(&mut lower_sup, &mut upper_inf, -offset, s, c)?;

    if !lower_sup.is_finite() || !upper_inf.is_finite() {
        return Ok(Some(ChordBounds {
            below: disk_half_chord,
            above: disk_half_chord,
            length: offset_chord,
        }));
    }
    let below = next_down((-lower_sup).max(disk_half_chord).max(0.0));
    let above = next_down(upper_inf.max(disk_half_chord).max(0.0));
    let length = next_down((upper_inf - lower_sup).max(offset_chord).max(0.0));
    Ok(Some(ChordBounds {
        below,
        above,
        length,
    }))
}

fn vertical_chord_order_possible(
    search_box: &SearchBox,
    chords: &[ChordBounds],
    order: &[usize],
) -> bool {
    if order.is_empty() {
        return true;
    }
    if order.len() == 1 {
        return true;
    }
    for pair in order.windows(2) {
        let lower = pair[0];
        let upper = pair[1];
        let required_gap = next_down(chords[lower].above + chords[upper].below);
        let possible_gap =
            next_up(search_box.squares[upper].y_high - search_box.squares[lower].y_low);
        if possible_gap < required_gap {
            return false;
        }
    }

    let first = order[0];
    let last = *order.last().expect("nonempty order");
    let mut required_span = chords[first].above + chords[last].below;
    for &middle in &order[1..order.len() - 1] {
        required_span += chords[middle].length;
    }
    let possible_span = next_up(search_box.squares[last].y_high - search_box.squares[first].y_low);
    possible_span >= next_down(required_span)
}

fn any_vertical_chord_order_possible(
    search_box: &SearchBox,
    chords: &[ChordBounds],
    order: &mut Vec<usize>,
    remaining: &mut Vec<usize>,
) -> bool {
    if remaining.is_empty() {
        return vertical_chord_order_possible(search_box, chords, order);
    }

    for index in (0..remaining.len()).rev() {
        let value = remaining.remove(index);
        order.push(value);
        let prefix_possible =
            order.len() < 2 || vertical_chord_order_possible(search_box, chords, order);
        if prefix_possible
            && any_vertical_chord_order_possible(search_box, chords, order, remaining)
        {
            return true;
        }
        order.pop();
        remaining.insert(index, value);
    }
    false
}

fn vertical_chord_infeasible(search_box: &SearchBox) -> Result<bool> {
    if search_box.squares.len() > 7 {
        return Ok(false);
    }
    let Some(line_x) = vertical_line_x(search_box) else {
        return Ok(false);
    };

    let mut chords = Vec::with_capacity(search_box.squares.len());
    for square in search_box.squares.iter().copied() {
        let Some(chord) = vertical_chord_bounds(square, line_x)? else {
            return Ok(false);
        };
        chords.push(chord);
    }

    let mut order = Vec::with_capacity(search_box.squares.len());
    let mut remaining: Vec<_> = (0..search_box.squares.len()).collect();
    Ok(!any_vertical_chord_order_possible(
        search_box,
        &chords,
        &mut order,
        &mut remaining,
    ))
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

fn square_containment_status(square: SquareBox, container: Container) -> Result<ContainmentStatus> {
    let (raw_x, raw_y, theta) = square_intervals(square)?;
    let x = raw_x + interval(container.x_offset, container.x_offset)?;
    let y = raw_y + interval(container.y_offset, container.y_offset)?;
    let half = interval(0.5, 0.5)?;
    let radius = half * (theta.sin() + theta.cos());

    if radius.inf() > 0.5 * container.a
        || radius.inf() > 0.5 * container.b
        || x.sup() < radius.inf()
        || x.inf() > container.a - radius.inf()
        || y.sup() < radius.inf()
        || y.inf() > container.b - radius.inf()
    {
        return Ok(ContainmentStatus::Impossible);
    }

    if x.inf() >= radius.sup()
        && x.sup() <= container.a - radius.sup()
        && y.inf() >= radius.sup()
        && y.sup() <= container.b - radius.sup()
    {
        Ok(ContainmentStatus::Forced)
    } else {
        Ok(ContainmentStatus::Unknown)
    }
}

fn containment_status(search_box: &SearchBox) -> Result<ContainmentStatus> {
    let Some(container) = search_box.container else {
        return Ok(ContainmentStatus::Forced);
    };

    let mut forced = true;
    for square in search_box.squares.iter().copied() {
        match square_containment_status(square, container)? {
            ContainmentStatus::Impossible => return Ok(ContainmentStatus::Impossible),
            ContainmentStatus::Unknown => forced = false,
            ContainmentStatus::Forced => {}
        }
    }
    if forced {
        Ok(ContainmentStatus::Forced)
    } else {
        Ok(ContainmentStatus::Unknown)
    }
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

fn classify(search_box: &SearchBox) -> Result<BoxStatus> {
    let all_squares_forced_contained = match containment_status(search_box)? {
        ContainmentStatus::Impossible => return Ok(BoxStatus::Infeasible),
        ContainmentStatus::Forced => true,
        ContainmentStatus::Unknown => false,
    };
    if vertical_chord_infeasible(search_box)? {
        return Ok(BoxStatus::Infeasible);
    }
    if forced_axis_alignment_infeasible(search_box) {
        return Ok(BoxStatus::Infeasible);
    }
    let mut all_pairs_forced_disjoint = true;
    for i in 0..search_box.squares.len() {
        for j in (i + 1)..search_box.squares.len() {
            if pair_forced_circumdisk_disjoint(search_box.squares[i], search_box.squares[j]) {
                continue;
            }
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
    if all_squares_forced_contained && all_pairs_forced_disjoint {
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
    let all_squares_forced_contained = match containment_status(search_box)? {
        ContainmentStatus::Impossible => return Ok(BoxStatus::Infeasible),
        ContainmentStatus::Forced => true,
        ContainmentStatus::Unknown => false,
    };
    if vertical_chord_infeasible(search_box)? {
        return Ok(BoxStatus::Infeasible);
    }
    if forced_axis_alignment_infeasible(search_box) {
        return Ok(BoxStatus::Infeasible);
    }
    let mut forced = true;
    for (pair_index, &(i, j)) in pairs.iter().enumerate() {
        if pair_forced_circumdisk_disjoint(search_box.squares[i], search_box.squares[j]) {
            continue;
        }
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
    if all_squares_forced_contained && forced {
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

fn read_input(path: &Path) -> Result<SearchBox> {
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
    let container = result
        .container
        .map(|raw| -> Result<Container> {
            Ok(Container {
                a: parse_bound(&raw.a)?,
                b: parse_bound(&raw.b)?,
                x_offset: raw
                    .x_offset
                    .as_deref()
                    .map(parse_bound)
                    .transpose()?
                    .unwrap_or(0.0),
                y_offset: raw
                    .y_offset
                    .as_deref()
                    .map(parse_bound)
                    .transpose()?
                    .unwrap_or(0.0),
            })
        })
        .transpose()?;
    Ok(SearchBox {
        squares: boxes,
        container,
        depth: 0,
    })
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
    let mut pairs = Vec::new();
    for i in 0..square_count {
        for j in (i + 1)..square_count {
            if pair_forced_circumdisk_disjoint(initial.squares[i], initial.squares[j]) {
                continue;
            }
            if pair_forced_disk_overlap(initial.squares[i], initial.squares[j])? {
                return Ok((SearchStatus::Infeasible, 1, 0, 0, 0, 0));
            }
            let margins = pair_axis_margin_bounds(initial.squares[i], initial.squares[j])?;
            if margins.iter().all(|margin| margin.upper < 0.0) {
                return Ok((SearchStatus::Infeasible, 1, 0, 0, 0, 0));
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
    let initial = read_input(&args.input)?;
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
