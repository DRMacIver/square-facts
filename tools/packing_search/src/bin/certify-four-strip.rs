//! Certify small-count upper bounds in a width-w strip.
//!
//! If centers are ordered by height, each consecutive pair must be separated
//! on one of the four side axes of the two corresponding squares.  For fixed
//! separating-axis choices, the lower bound on the total vertical span is
//! affine in the x-coordinates, so checking the side vertices covers all
//! x-positions in the strip.  The remaining search is over the square
//! orientations; this binary proves every branch/vertex case by interval
//! branch-and-bound.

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
    about = "Interval-certify four-square upper bounds in a width-w strip"
)]
struct Args {
    #[arg(long, default_value_t = 4)]
    count: usize,

    #[arg(long)]
    width: f64,

    #[arg(long)]
    height: f64,

    #[arg(long, default_value_t = 2_000_000)]
    max_nodes_per_case: usize,

    #[arg(long, default_value_t = 90)]
    max_depth: usize,

    #[arg(long)]
    json: bool,

    #[arg(long)]
    only_branches: Option<String>,

    #[arg(long)]
    only_vertex: Option<String>,

    #[arg(long, default_value_t = 0)]
    progress_every: usize,

    /// One-based global case index to start from after applying any filters.
    #[arg(long, default_value_t = 1)]
    start_case: usize,

    /// Maximum number of cases to attempt after applying --start-case.
    #[arg(long)]
    case_limit: Option<usize>,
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
    vertex: Vec<usize>,
    status: CaseStatus,
    nodes: usize,
    remaining_lower: Option<f64>,
    depth: usize,
}

#[derive(Debug, Serialize)]
struct CertificateSummary {
    count: usize,
    width: f64,
    height: f64,
    status: CaseStatus,
    start_case: usize,
    last_case: usize,
    cases: usize,
    total_cases: usize,
    total_nodes: usize,
    max_case_nodes: usize,
    max_depth_seen: usize,
    hardest_cases: Vec<CaseSummary>,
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

fn lower_bound(
    width: f64,
    branches: &[Branch],
    vertex: &[usize],
    angle_box: &AngleBox,
) -> Result<f64> {
    let mut total = 0.0;
    for pair in 0..branches.len() {
        let dx_multiplier = vertex[pair + 1] as isize - vertex[pair] as isize;
        total += branch_lower(width, dx_multiplier, branches[pair], angle_box, pair)?;
    }
    Ok(next_down(total))
}

fn split(angle_box: AngleBox) -> (AngleBox, AngleBox) {
    let mut split_index = 0;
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
    let mut right = angle_box;
    left.depth += 1;
    right.depth += 1;
    left.high[split_index] = midpoint;
    right.low[split_index] = midpoint;
    (left, right)
}

fn certify_case(
    width: f64,
    height: f64,
    branches: Vec<Branch>,
    vertex: Vec<usize>,
    max_nodes: usize,
    max_depth: usize,
) -> Result<CaseSummary> {
    let root = AngleBox {
        low: vec![0.0; vertex.len()],
        high: vec![FRAC_PI_2; vertex.len()],
        depth: 0,
    };
    let mut heap = BinaryHeap::new();
    heap.push(QueueItem {
        lower: lower_bound(width, &branches, &vertex, &root)?,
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
                branches,
                vertex,
                status: CaseStatus::UnknownMaxNodes,
                nodes,
                remaining_lower: Some(item.lower),
                depth: item.angle_box.depth,
            });
        }
        if item.angle_box.depth >= max_depth {
            return Ok(CaseSummary {
                branches,
                vertex,
                status: CaseStatus::UnknownDepth,
                nodes,
                remaining_lower: Some(item.lower),
                depth: item.angle_box.depth,
            });
        }
        let (left, right) = split(item.angle_box);
        heap.push(QueueItem {
            lower: lower_bound(width, &branches, &vertex, &left)?,
            angle_box: left,
        });
        heap.push(QueueItem {
            lower: lower_bound(width, &branches, &vertex, &right)?,
            angle_box: right,
        });
    }

    Ok(CaseSummary {
        branches,
        vertex,
        status: CaseStatus::Certified,
        nodes,
        remaining_lower: None,
        depth: max_depth_seen,
    })
}

fn all_branches(count: usize) -> Vec<Vec<Branch>> {
    let choices = [
        Branch::LeftAxis,
        Branch::LeftPerp,
        Branch::RightAxis,
        Branch::RightPerp,
    ];
    let gap_count = count - 1;
    let branch_count = 4usize.pow(gap_count as u32);
    let mut branches = Vec::with_capacity(branch_count);
    for encoded in 0..branch_count {
        let mut value = encoded;
        let mut branch = Vec::with_capacity(gap_count);
        for _ in 0..gap_count {
            branch.push(choices[value % 4]);
            value /= 4;
        }
        branches.push(branch);
    }
    branches
}

fn all_vertices(count: usize) -> Vec<Vec<usize>> {
    let vertex_count = 1usize << count;
    let mut vertices = Vec::with_capacity(vertex_count);
    for encoded in 0..vertex_count {
        let mut vertex = Vec::with_capacity(count);
        for index in 0..count {
            vertex.push((encoded >> index) & 1);
        }
        vertices.push(vertex);
    }
    vertices
}

fn parse_branch(text: &str) -> Result<Branch> {
    match text {
        "LeftAxis" | "left-axis" | "LA" => Ok(Branch::LeftAxis),
        "LeftPerp" | "left-perp" | "LP" => Ok(Branch::LeftPerp),
        "RightAxis" | "right-axis" | "RA" => Ok(Branch::RightAxis),
        "RightPerp" | "right-perp" | "RP" => Ok(Branch::RightPerp),
        _ => bail!("unknown branch {text:?}"),
    }
}

fn parse_branch_filter(text: &str, count: usize) -> Result<Vec<Branch>> {
    let branches = text
        .split(',')
        .map(|part| parse_branch(part.trim()))
        .collect::<Result<Vec<_>>>()?;
    if branches.len() + 1 != count {
        bail!(
            "--only-branches must specify {} branches for count {}",
            count - 1,
            count
        );
    }
    Ok(branches)
}

fn parse_vertex_filter(text: &str, count: usize) -> Result<Vec<usize>> {
    let vertex = if text.contains(',') {
        text.split(',')
            .map(|part| {
                let value = part.trim().parse::<usize>()?;
                if value > 1 {
                    bail!("vertex entries must be 0 or 1");
                }
                Ok(value)
            })
            .collect::<Result<Vec<_>>>()?
    } else {
        text.chars()
            .map(|value| match value {
                '0' => Ok(0),
                '1' => Ok(1),
                _ => bail!("vertex entries must be 0 or 1"),
            })
            .collect::<Result<Vec<_>>>()?
    };
    if vertex.len() != count {
        bail!("--only-vertex must specify {count} entries");
    }
    Ok(vertex)
}

fn run() -> Result<()> {
    let args = Args::parse();
    if !(0.0..1.0).contains(&args.width) {
        bail!("--width must be in [0, 1)");
    }
    if !(2..=8).contains(&args.count) {
        bail!("--count must be between 2 and 8");
    }
    if args.height <= 0.0 {
        bail!("--height must be positive");
    }
    if args.start_case == 0 {
        bail!("--start-case is one-based and must be positive");
    }
    if args.case_limit == Some(0) {
        bail!("--case-limit must be positive when supplied");
    }

    let branches = if let Some(text) = args.only_branches.as_deref() {
        vec![parse_branch_filter(text, args.count)?]
    } else {
        all_branches(args.count)
    };
    let vertices = if let Some(text) = args.only_vertex.as_deref() {
        vec![parse_vertex_filter(text, args.count)?]
    } else {
        all_vertices(args.count)
    };
    let total_cases = branches.len() * vertices.len();
    if args.start_case > total_cases {
        bail!(
            "--start-case {} is past the total case count {}",
            args.start_case,
            total_cases
        );
    }
    let last_case = args
        .case_limit
        .map(|limit| args.start_case.saturating_add(limit).saturating_sub(1))
        .unwrap_or(total_cases)
        .min(total_cases);
    let mut cases = Vec::new();
    let mut status = CaseStatus::Certified;
    let mut total_nodes = 0usize;
    let mut max_case_nodes = 0usize;
    let mut max_depth_seen = 0usize;
    let mut attempted_cases = 0usize;
    let mut visited_cases = 0usize;
    for vertex in vertices {
        for branches in &branches {
            visited_cases += 1;
            if visited_cases < args.start_case {
                continue;
            }
            if visited_cases > last_case {
                break;
            }
            attempted_cases += 1;
            if args.progress_every > 0 && visited_cases % args.progress_every == 0 {
                eprintln!(
                    "case {visited_cases}/{total_cases}: vertex={:?} branches={:?}",
                    vertex, branches
                );
            }
            let case = certify_case(
                args.width,
                args.height,
                branches.clone(),
                vertex.clone(),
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
        if visited_cases > last_case {
            break;
        }
        if status != CaseStatus::Certified {
            break;
        }
    }

    cases.sort_by(|left, right| right.nodes.cmp(&left.nodes));
    cases.truncate(12);
    let summary = CertificateSummary {
        count: args.count,
        width: args.width,
        height: args.height,
        status,
        start_case: args.start_case,
        last_case,
        cases: if status == CaseStatus::Certified {
            attempted_cases
        } else {
            attempted_cases
        },
        total_cases,
        total_nodes,
        max_case_nodes,
        max_depth_seen,
        hardest_cases: cases,
    };

    if args.json {
        println!("{}", serde_json::to_string_pretty(&summary)?);
    } else {
        println!(
            "{:?}: count={}, width={}, height={}, cases={}, total_nodes={}, max_case_nodes={}, max_depth={}",
            summary.status,
            summary.count,
            summary.width,
            summary.height,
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
