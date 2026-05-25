//! Interval-certify alternating-edge strip chain inequalities.
//!
//! This is a proof-mining helper, not an atlas source.  It fixes a chain whose
//! consecutive horizontal displacements alternate signs.  In dual mode,
//! `--dual-dx-interval` proves the certificate uniformly for every displacement
//! magnitude in `[0, width]`; without that flag, it checks the endpoint
//! magnitude `width`.

use std::cmp::Ordering;
use std::collections::BinaryHeap;
use std::f64::consts::FRAC_PI_2;

use anyhow::{bail, Result};
use clap::Parser;
use inari::Interval;
use serde::Serialize;

#[derive(Parser, Debug)]
#[command(
    version,
    about = "Interval-certify alternating-edge strip chain lower bounds"
)]
struct Args {
    #[arg(long)]
    width: f64,

    #[arg(long)]
    height: f64,

    #[arg(long, default_value_t = 5)]
    gaps: usize,

    #[arg(long, default_value_t = 2_000_000)]
    max_nodes_per_case: usize,

    #[arg(long, default_value_t = 90)]
    max_depth: usize,

    #[arg(long)]
    json: bool,

    #[arg(long)]
    branch_pattern: Option<String>,

    #[arg(long, default_value_t = 0)]
    dp_bins: usize,

    #[arg(long)]
    dual_theta: Option<f64>,

    #[arg(long)]
    dual_lambdas: Option<String>,

    #[arg(long, default_value_t = 1e-9)]
    dual_tolerance: f64,

    #[arg(long)]
    dual_check_all_branches: bool,

    #[arg(long)]
    dual_dx_interval: bool,
}

#[derive(Clone, Debug)]
struct AngleBox {
    low: Vec<f64>,
    high: Vec<f64>,
    depth: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
enum Branch {
    LeftAxis,
    LeftPerp,
    RightAxis,
    RightPerp,
}

#[derive(Clone, Debug)]
struct QueueItem {
    lower: f64,
    angle_box: AngleBox,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
enum CaseStatus {
    Certified,
    UnknownMaxNodes,
    UnknownDepth,
}

#[derive(Clone, Debug, Serialize)]
struct CaseSummary {
    branches: Vec<Branch>,
    status: CaseStatus,
    nodes: usize,
    remaining_lower: Option<f64>,
    depth: usize,
}

#[derive(Debug, Serialize)]
struct CertificateSummary {
    width: f64,
    height: f64,
    gaps: usize,
    status: CaseStatus,
    cases: usize,
    total_nodes: usize,
    max_case_nodes: usize,
    max_depth_seen: usize,
    hardest_cases: Vec<CaseSummary>,
}

#[derive(Debug, Serialize)]
struct DpSummary {
    width: f64,
    height: f64,
    gaps: usize,
    bins: usize,
    status: CaseStatus,
    lower_bound: f64,
    path: Vec<usize>,
}

#[derive(Clone, Debug, Serialize)]
struct DualPairSummary {
    index: usize,
    branch: Branch,
    status: CaseStatus,
    nodes: usize,
    worst_lower: f64,
    depth: usize,
}

#[derive(Debug, Serialize)]
struct DualSummary {
    width: f64,
    height: f64,
    gaps: usize,
    theta: f64,
    threshold: f64,
    margin: f64,
    tolerance: f64,
    dx_interval: bool,
    status: CaseStatus,
    total_nodes: usize,
    max_depth_seen: usize,
    pairs: Vec<DualPairSummary>,
}

impl PartialEq for QueueItem {
    fn eq(&self, other: &Self) -> bool {
        self.lower.total_cmp(&other.lower) == Ordering::Equal
    }
}

impl Eq for QueueItem {}

impl PartialOrd for QueueItem {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for QueueItem {
    fn cmp(&self, other: &Self) -> Ordering {
        // BinaryHeap is a max-heap; reverse the ordering so that the smallest
        // lower bound is refined first.
        other.lower.total_cmp(&self.lower)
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
    Ok(Interval::try_from((low, high))?)
}

fn radius_lower(left: Interval, right: Interval) -> Result<f64> {
    let half = interval(0.5, 0.5)?;
    let one = interval(1.0, 1.0)?;
    let delta = left - right;
    Ok((half * (one + delta.cos() + delta.sin().abs())).inf())
}

fn radius_interval(left: Interval, right: Interval) -> Result<Interval> {
    let half = interval(0.5, 0.5)?;
    let one = interval(1.0, 1.0)?;
    let delta = left - right;
    Ok(half * (one + delta.cos() + delta.sin().abs()))
}

fn branch_lower(
    width: f64,
    dx_multiplier: isize,
    branch: Branch,
    angle_box: &AngleBox,
    pair: usize,
) -> Result<f64> {
    let left = interval(angle_box.low[pair], angle_box.high[pair])?;
    let right = interval(angle_box.low[pair + 1], angle_box.high[pair + 1])?;
    let radius = radius_lower(left, right)?;
    let dx = width * dx_multiplier as f64;

    let theta = match branch {
        Branch::LeftAxis | Branch::LeftPerp => left,
        Branch::RightAxis | Branch::RightPerp => right,
    };
    let sin = theta.sin();
    let cos = theta.cos();

    let (part, denominator_upper) = match branch {
        Branch::LeftAxis | Branch::RightAxis => {
            let coefficient = -dx;
            let part = if coefficient >= 0.0 {
                coefficient * cos.inf()
            } else {
                coefficient * cos.sup()
            };
            (part, sin.sup())
        }
        Branch::LeftPerp | Branch::RightPerp => {
            let coefficient = dx;
            let part = if coefficient >= 0.0 {
                coefficient * sin.inf()
            } else {
                coefficient * sin.sup()
            };
            (part, cos.sup())
        }
    };

    let numerator_lower = next_down(radius + next_down(part));
    if denominator_upper <= 0.0 {
        if numerator_lower > 0.0 {
            return Ok(f64::INFINITY);
        }
        return Ok(f64::NEG_INFINITY);
    }
    Ok(next_down(numerator_lower / denominator_upper))
}

fn branch_lower_pair(
    width: f64,
    dx_multiplier: isize,
    branch: Branch,
    left_bounds: (f64, f64),
    right_bounds: (f64, f64),
) -> Result<f64> {
    let left = interval(left_bounds.0, left_bounds.1)?;
    let right = interval(right_bounds.0, right_bounds.1)?;
    let radius = radius_lower(left, right)?;
    let dx = width * dx_multiplier as f64;

    let theta = match branch {
        Branch::LeftAxis | Branch::LeftPerp => left,
        Branch::RightAxis | Branch::RightPerp => right,
    };
    let sin = theta.sin();
    let cos = theta.cos();

    let (part, denominator_upper) = match branch {
        Branch::LeftAxis | Branch::RightAxis => {
            let coefficient = -dx;
            let part = if coefficient >= 0.0 {
                coefficient * cos.inf()
            } else {
                coefficient * cos.sup()
            };
            (part, sin.sup())
        }
        Branch::LeftPerp | Branch::RightPerp => {
            let coefficient = dx;
            let part = if coefficient >= 0.0 {
                coefficient * sin.inf()
            } else {
                coefficient * sin.sup()
            };
            (part, cos.sup())
        }
    };

    let numerator_lower = next_down(radius + next_down(part));
    if denominator_upper <= 0.0 {
        if numerator_lower > 0.0 {
            return Ok(f64::INFINITY);
        }
        return Ok(f64::NEG_INFINITY);
    }
    Ok(next_down(numerator_lower / denominator_upper))
}

fn branch_lower_pair_dx_interval(
    width: f64,
    dx_multiplier: isize,
    branch: Branch,
    left_bounds: (f64, f64),
    right_bounds: (f64, f64),
) -> Result<f64> {
    let left = interval(left_bounds.0, left_bounds.1)?;
    let right = interval(right_bounds.0, right_bounds.1)?;
    let radius = radius_interval(left, right)?;
    let dx = if dx_multiplier >= 0 {
        interval(0.0, width)?
    } else {
        interval(-width, 0.0)?
    };

    let theta = match branch {
        Branch::LeftAxis | Branch::LeftPerp => left,
        Branch::RightAxis | Branch::RightPerp => right,
    };
    let sin = theta.sin();
    let cos = theta.cos();

    let (part, denominator_upper) = match branch {
        Branch::LeftAxis | Branch::RightAxis => (-(dx * cos), sin.sup()),
        Branch::LeftPerp | Branch::RightPerp => (dx * sin, cos.sup()),
    };

    let numerator_lower = (radius + part).inf();
    if denominator_upper <= 0.0 {
        if numerator_lower > 0.0 {
            return Ok(f64::INFINITY);
        }
        return Ok(f64::NEG_INFINITY);
    }
    Ok(next_down(numerator_lower / denominator_upper))
}

fn pair_lower(
    width: f64,
    dx_multiplier: isize,
    left_bounds: (f64, f64),
    right_bounds: (f64, f64),
    allowed_branches: &[Branch],
) -> Result<f64> {
    let mut best = f64::INFINITY;
    for &branch in allowed_branches {
        best = best.min(branch_lower_pair(
            width,
            dx_multiplier,
            branch,
            left_bounds,
            right_bounds,
        )?);
    }
    Ok(best)
}

fn branch_value_point(
    width: f64,
    dx_multiplier: isize,
    branch: Branch,
    alpha: f64,
    beta: f64,
) -> f64 {
    let delta = alpha - beta;
    let radius = 0.5 * (1.0 + delta.cos() + delta.sin().abs());
    let dx = width * dx_multiplier as f64;
    match branch {
        Branch::LeftAxis => (radius - dx * alpha.cos()) / alpha.sin(),
        Branch::RightAxis => (radius - dx * beta.cos()) / beta.sin(),
        Branch::LeftPerp => (radius + dx * alpha.sin()) / alpha.cos(),
        Branch::RightPerp => (radius + dx * beta.sin()) / beta.cos(),
    }
}

fn linear_lower(coefficient: f64, low: f64, high: f64, theta: f64) -> f64 {
    if coefficient >= 0.0 {
        coefficient * (low - theta)
    } else {
        coefficient * (high - theta)
    }
}

#[derive(Clone, Debug)]
struct PairBox {
    low: [f64; 2],
    high: [f64; 2],
    depth: usize,
}

#[derive(Clone, Debug)]
struct PairQueueItem {
    lower: f64,
    pair_box: PairBox,
}

impl PartialEq for PairQueueItem {
    fn eq(&self, other: &Self) -> bool {
        self.lower.total_cmp(&other.lower) == Ordering::Equal
    }
}

impl Eq for PairQueueItem {}

impl PartialOrd for PairQueueItem {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for PairQueueItem {
    fn cmp(&self, other: &Self) -> Ordering {
        other.lower.total_cmp(&self.lower)
    }
}

fn dual_pair_lower(
    width: f64,
    dx_multiplier: isize,
    branch: Branch,
    pair_box: &PairBox,
    theta: f64,
    left_lambda: f64,
    right_lambda: f64,
    base_value: f64,
    dx_interval: bool,
) -> Result<f64> {
    let left_bounds = (pair_box.low[0], pair_box.high[0]);
    let right_bounds = (pair_box.low[1], pair_box.high[1]);
    let branch = if dx_interval {
        branch_lower_pair_dx_interval(width, dx_multiplier, branch, left_bounds, right_bounds)?
    } else {
        branch_lower_pair(width, dx_multiplier, branch, left_bounds, right_bounds)?
    };
    let right_potential = linear_lower(right_lambda, pair_box.low[1], pair_box.high[1], theta);
    let left_potential = -linear_lower(left_lambda, pair_box.low[0], pair_box.high[0], theta);
    Ok(next_down(
        next_down(branch + right_potential) + next_down(left_potential - base_value),
    ))
}

fn split_pair(pair_box: &PairBox) -> (PairBox, PairBox) {
    let split_index = if pair_box.high[0] - pair_box.low[0] >= pair_box.high[1] - pair_box.low[1] {
        0
    } else {
        1
    };
    let midpoint = 0.5 * (pair_box.low[split_index] + pair_box.high[split_index]);
    let mut left = pair_box.clone();
    let mut right = pair_box.clone();
    left.depth += 1;
    right.depth += 1;
    left.high[split_index] = midpoint;
    right.low[split_index] = midpoint;
    (left, right)
}

#[derive(Clone, Copy, Debug)]
struct DualPairParams {
    width: f64,
    theta: f64,
    tolerance: f64,
    max_nodes: usize,
    max_depth: usize,
    dx_interval: bool,
}

fn certify_dual_pair(
    params: DualPairParams,
    index: usize,
    branch: Branch,
    target_branch: Branch,
    left_lambda: f64,
    right_lambda: f64,
) -> Result<DualPairSummary> {
    let dx_multiplier = if index % 2 == 0 { 1 } else { -1 };
    let base_value = branch_value_point(
        params.width,
        dx_multiplier,
        target_branch,
        params.theta,
        params.theta,
    );
    let root = PairBox {
        low: [0.0, 0.0],
        high: [FRAC_PI_2, FRAC_PI_2],
        depth: 0,
    };
    let mut heap = BinaryHeap::new();
    heap.push(PairQueueItem {
        lower: dual_pair_lower(
            params.width,
            dx_multiplier,
            branch,
            &root,
            params.theta,
            left_lambda,
            right_lambda,
            base_value,
            params.dx_interval,
        )?,
        pair_box: root,
    });

    let mut nodes = 0usize;
    let mut max_depth_seen = 0usize;
    let mut worst_lower = f64::INFINITY;
    while let Some(item) = heap.pop() {
        nodes += 1;
        max_depth_seen = max_depth_seen.max(item.pair_box.depth);
        worst_lower = worst_lower.min(item.lower);
        if item.lower >= -params.tolerance {
            continue;
        }
        if nodes > params.max_nodes {
            return Ok(DualPairSummary {
                index,
                branch,
                status: CaseStatus::UnknownMaxNodes,
                nodes,
                worst_lower,
                depth: item.pair_box.depth,
            });
        }
        if item.pair_box.depth >= params.max_depth {
            return Ok(DualPairSummary {
                index,
                branch,
                status: CaseStatus::UnknownDepth,
                nodes,
                worst_lower,
                depth: item.pair_box.depth,
            });
        }
        let (left, right) = split_pair(&item.pair_box);
        heap.push(PairQueueItem {
            lower: dual_pair_lower(
                params.width,
                dx_multiplier,
                branch,
                &left,
                params.theta,
                left_lambda,
                right_lambda,
                base_value,
                params.dx_interval,
            )?,
            pair_box: left,
        });
        heap.push(PairQueueItem {
            lower: dual_pair_lower(
                params.width,
                dx_multiplier,
                branch,
                &right,
                params.theta,
                left_lambda,
                right_lambda,
                base_value,
                params.dx_interval,
            )?,
            pair_box: right,
        });
    }

    Ok(DualPairSummary {
        index,
        branch,
        status: CaseStatus::Certified,
        nodes,
        worst_lower,
        depth: max_depth_seen,
    })
}

fn lower_bound(width: f64, branches: &[Branch], angle_box: &AngleBox) -> Result<f64> {
    let mut total = 0.0;
    for (pair, branch) in branches.iter().enumerate() {
        let dx_multiplier = if pair % 2 == 0 { 1 } else { -1 };
        total += branch_lower(width, dx_multiplier, *branch, angle_box, pair)?;
    }
    Ok(next_down(total))
}

fn split(angle_box: &AngleBox) -> (AngleBox, AngleBox) {
    let mut split_index = 0usize;
    let mut split_width = angle_box.high[0] - angle_box.low[0];
    for index in 1..angle_box.low.len() {
        let width = angle_box.high[index] - angle_box.low[index];
        if width > split_width {
            split_width = width;
            split_index = index;
        }
    }

    let midpoint = 0.5 * (angle_box.low[split_index] + angle_box.high[split_index]);
    let mut left = angle_box.clone();
    let mut right = angle_box.clone();
    left.depth += 1;
    right.depth += 1;
    left.high[split_index] = midpoint;
    right.low[split_index] = midpoint;
    (left, right)
}

fn certify_case(
    width: f64,
    height: f64,
    branches: &[Branch],
    max_nodes: usize,
    max_depth: usize,
) -> Result<CaseSummary> {
    let root = AngleBox {
        low: vec![0.0; branches.len() + 1],
        high: vec![FRAC_PI_2; branches.len() + 1],
        depth: 0,
    };
    let mut heap = BinaryHeap::new();
    heap.push(QueueItem {
        lower: lower_bound(width, branches, &root)?,
        angle_box: root,
    });

    let mut nodes = 0usize;
    let mut max_depth_seen = 0usize;
    while let Some(item) = heap.pop() {
        nodes += 1;
        max_depth_seen = max_depth_seen.max(item.angle_box.depth);
        if item.lower > height {
            continue;
        }
        if nodes > max_nodes {
            return Ok(CaseSummary {
                branches: branches.to_vec(),
                status: CaseStatus::UnknownMaxNodes,
                nodes,
                remaining_lower: Some(item.lower),
                depth: item.angle_box.depth,
            });
        }
        if item.angle_box.depth >= max_depth {
            return Ok(CaseSummary {
                branches: branches.to_vec(),
                status: CaseStatus::UnknownDepth,
                nodes,
                remaining_lower: Some(item.lower),
                depth: item.angle_box.depth,
            });
        }
        let (left, right) = split(&item.angle_box);
        heap.push(QueueItem {
            lower: lower_bound(width, branches, &left)?,
            angle_box: left,
        });
        heap.push(QueueItem {
            lower: lower_bound(width, branches, &right)?,
            angle_box: right,
        });
    }

    Ok(CaseSummary {
        branches: branches.to_vec(),
        status: CaseStatus::Certified,
        nodes,
        remaining_lower: None,
        depth: max_depth_seen,
    })
}

fn all_branches(gaps: usize) -> Vec<Vec<Branch>> {
    let choices = [
        Branch::LeftAxis,
        Branch::LeftPerp,
        Branch::RightAxis,
        Branch::RightPerp,
    ];
    let mut branches = vec![Vec::new()];
    for _ in 0..gaps {
        let mut next = Vec::with_capacity(branches.len() * choices.len());
        for prefix in branches {
            for choice in choices {
                let mut item = prefix.clone();
                item.push(choice);
                next.push(item);
            }
        }
        branches = next;
    }
    branches
}

fn parse_branch(text: &str) -> Result<Branch> {
    match text.trim().to_ascii_lowercase().as_str() {
        "la" | "left-axis" | "left_axis" => Ok(Branch::LeftAxis),
        "lp" | "left-perp" | "left_perp" => Ok(Branch::LeftPerp),
        "ra" | "right-axis" | "right_axis" => Ok(Branch::RightAxis),
        "rp" | "right-perp" | "right_perp" => Ok(Branch::RightPerp),
        _ => bail!("unknown branch {text:?}"),
    }
}

fn parse_branch_pattern(text: &str, gaps: usize) -> Result<Vec<Branch>> {
    let branches = text
        .split(',')
        .map(parse_branch)
        .collect::<Result<Vec<_>>>()?;
    if branches.len() != gaps {
        bail!(
            "--branch-pattern has {} branches, but --gaps is {gaps}",
            branches.len()
        );
    }
    Ok(branches)
}

fn parse_float_list(text: &str, expected_len: usize, name: &str) -> Result<Vec<f64>> {
    let values = text
        .split(',')
        .map(|part| part.trim().parse::<f64>())
        .collect::<std::result::Result<Vec<_>, _>>()?;
    if values.len() != expected_len {
        bail!(
            "{name} has {} values, but expected {expected_len}",
            values.len()
        );
    }
    Ok(values)
}

fn run_dual(args: &Args, branches: &[Branch], theta: f64, lambdas: &[f64]) -> Result<DualSummary> {
    let mut pairs = Vec::new();
    let mut status = CaseStatus::Certified;
    let mut total_nodes = 0usize;
    let mut max_depth_seen = 0usize;
    let params = DualPairParams {
        width: args.width,
        theta,
        tolerance: args.dual_tolerance,
        max_nodes: args.max_nodes_per_case,
        max_depth: args.max_depth,
        dx_interval: args.dual_dx_interval,
    };
    let all_branch_choices = [
        Branch::LeftAxis,
        Branch::LeftPerp,
        Branch::RightAxis,
        Branch::RightPerp,
    ];
    for (index, &target_branch) in branches.iter().enumerate() {
        let checked_branches = if args.dual_check_all_branches {
            all_branch_choices.as_slice()
        } else {
            std::slice::from_ref(&target_branch)
        };
        for &branch in checked_branches {
            let pair = certify_dual_pair(
                params,
                index,
                branch,
                target_branch,
                lambdas[index],
                lambdas[index + 1],
            )?;
            total_nodes += pair.nodes;
            max_depth_seen = max_depth_seen.max(pair.depth);
            if pair.status != CaseStatus::Certified {
                status = pair.status;
            }
            pairs.push(pair);
            if status != CaseStatus::Certified {
                break;
            }
        }
        if status != CaseStatus::Certified {
            break;
        }
    }
    let threshold = branches
        .iter()
        .enumerate()
        .map(|(index, &branch)| {
            let dx_multiplier = if index % 2 == 0 { 1 } else { -1 };
            branch_value_point(args.width, dx_multiplier, branch, theta, theta)
        })
        .sum::<f64>();
    Ok(DualSummary {
        width: args.width,
        height: args.height,
        gaps: args.gaps,
        theta,
        threshold,
        margin: threshold - args.height,
        tolerance: args.dual_tolerance,
        dx_interval: args.dual_dx_interval,
        status,
        total_nodes,
        max_depth_seen,
        pairs,
    })
}

fn run_dp(args: &Args, allowed_patterns: &[Vec<Branch>]) -> Result<DpSummary> {
    if args.dp_bins == 0 {
        bail!("--dp-bins must be positive");
    }
    if allowed_patterns.len() != 1 && args.branch_pattern.is_some() {
        bail!("internal error: branch pattern parsing returned multiple patterns");
    }

    let bins = args.dp_bins;
    let step = FRAC_PI_2 / bins as f64;
    let angle_bins = (0..bins)
        .map(|index| {
            let low = index as f64 * step;
            let high = if index + 1 == bins {
                FRAC_PI_2
            } else {
                (index + 1) as f64 * step
            };
            (low, high)
        })
        .collect::<Vec<_>>();

    let all_branch_choices = [
        Branch::LeftAxis,
        Branch::LeftPerp,
        Branch::RightAxis,
        Branch::RightPerp,
    ];

    let mut previous = vec![0.0_f64; bins];
    let mut parents = vec![vec![0usize; bins]; args.gaps];
    for gap in 0..args.gaps {
        let dx_multiplier = if gap % 2 == 0 { 1 } else { -1 };
        let allowed_branches = if args.branch_pattern.is_some() {
            &allowed_patterns[0][gap..gap + 1]
        } else {
            &all_branch_choices
        };
        let mut next = vec![f64::INFINITY; bins];
        for left_index in 0..bins {
            let left_value = previous[left_index];
            if !left_value.is_finite() {
                continue;
            }
            let left_bounds = angle_bins[left_index];
            for right_index in 0..bins {
                let value = left_value
                    + pair_lower(
                        args.width,
                        dx_multiplier,
                        left_bounds,
                        angle_bins[right_index],
                        allowed_branches,
                    )?;
                if value < next[right_index] {
                    next[right_index] = value;
                    parents[gap][right_index] = left_index;
                }
            }
        }
        previous = next;
    }

    let mut best_index = 0usize;
    let mut best_value = previous[0];
    for (index, &value) in previous.iter().enumerate().skip(1) {
        if value < best_value {
            best_value = value;
            best_index = index;
        }
    }
    let mut path = vec![0usize; args.gaps + 1];
    path[args.gaps] = best_index;
    for gap in (0..args.gaps).rev() {
        path[gap] = parents[gap][path[gap + 1]];
    }

    Ok(DpSummary {
        width: args.width,
        height: args.height,
        gaps: args.gaps,
        bins,
        status: if best_value > args.height {
            CaseStatus::Certified
        } else {
            CaseStatus::UnknownMaxNodes
        },
        lower_bound: best_value,
        path,
    })
}

fn run() -> Result<()> {
    let args = Args::parse();
    if !(0.0..1.0).contains(&args.width) {
        bail!("--width must be in [0, 1)");
    }
    if args.height <= 0.0 {
        bail!("--height must be positive");
    }
    if args.gaps == 0 || args.gaps > 8 {
        bail!("--gaps must be between 1 and 8");
    }

    let all_cases = match &args.branch_pattern {
        Some(pattern) => vec![parse_branch_pattern(pattern, args.gaps)?],
        None => all_branches(args.gaps),
    };
    if let Some(theta) = args.dual_theta {
        let Some(lambdas_text) = &args.dual_lambdas else {
            bail!("--dual-theta requires --dual-lambdas");
        };
        if all_cases.len() != 1 {
            bail!("--dual-theta requires --branch-pattern");
        }
        let lambdas = parse_float_list(lambdas_text, args.gaps + 1, "--dual-lambdas")?;
        let summary = run_dual(&args, &all_cases[0], theta, &lambdas)?;
        if args.json {
            println!("{}", serde_json::to_string_pretty(&summary)?);
        } else {
            println!(
                "{:?}: width={}, height={}, gaps={}, threshold={:.12}, margin={:.12}, tolerance={}, dx_interval={}, total_nodes={}, max_depth={}",
                summary.status,
                summary.width,
                summary.height,
                summary.gaps,
                summary.threshold,
                summary.margin,
                summary.tolerance,
                summary.dx_interval,
                summary.total_nodes,
                summary.max_depth_seen
            );
        }
        return Ok(());
    }
    if args.dp_bins > 0 {
        let summary = run_dp(&args, &all_cases)?;
        if args.json {
            println!("{}", serde_json::to_string_pretty(&summary)?);
        } else {
            println!(
                "{:?}: width={}, height={}, gaps={}, bins={}, lower_bound={:.12}, path={:?}",
                summary.status,
                summary.width,
                summary.height,
                summary.gaps,
                summary.bins,
                summary.lower_bound,
                summary.path
            );
        }
        return Ok(());
    }
    let case_count = all_cases.len();
    let mut cases = Vec::new();
    let mut status = CaseStatus::Certified;
    let mut total_nodes = 0usize;
    let mut max_case_nodes = 0usize;
    let mut max_depth_seen = 0usize;
    for branches in all_cases {
        let case = certify_case(
            args.width,
            args.height,
            &branches,
            args.max_nodes_per_case,
            args.max_depth,
        )?;
        total_nodes += case.nodes;
        max_case_nodes = max_case_nodes.max(case.nodes);
        max_depth_seen = max_depth_seen.max(case.depth);
        if case.status != CaseStatus::Certified {
            status = case.status;
            cases.push(case);
            break;
        }
        cases.push(case);
    }

    cases.sort_by(|left, right| right.nodes.cmp(&left.nodes));
    cases.truncate(12);
    let summary = CertificateSummary {
        width: args.width,
        height: args.height,
        gaps: args.gaps,
        status,
        cases: if status == CaseStatus::Certified {
            case_count
        } else {
            cases.len()
        },
        total_nodes,
        max_case_nodes,
        max_depth_seen,
        hardest_cases: cases,
    };

    if args.json {
        println!("{}", serde_json::to_string_pretty(&summary)?);
    } else {
        println!(
            "{:?}: width={}, height={}, gaps={}, cases={}, total_nodes={}, max_case_nodes={}, max_depth={}",
            summary.status,
            summary.width,
            summary.height,
            summary.gaps,
            summary.cases,
            summary.total_nodes,
            summary.max_case_nodes,
            summary.max_depth_seen
        );
    }
    Ok(())
}

fn main() -> Result<()> {
    run()
}
