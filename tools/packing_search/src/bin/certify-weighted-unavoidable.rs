use std::fs;
use std::path::{Path, PathBuf};

use anyhow::{anyhow, bail, Context, Result};
use clap::Parser;
use inari::Interval;
use serde::Serialize;
use serde_json::Value;

#[derive(Parser, Debug)]
#[command(
    version,
    about = "Certify a weighted unavoidable point set for contained unit squares"
)]
struct Args {
    input: PathBuf,

    #[arg(long)]
    cert_out: Option<PathBuf>,

    #[arg(long)]
    failure_out: Option<PathBuf>,

    #[arg(long, default_value_t = 100)]
    scale: i64,

    #[arg(long, default_value_t = 50_000_000)]
    max_nodes: usize,

    #[arg(long, default_value_t = 64)]
    max_depth: usize,
}

#[derive(Clone, Debug)]
struct NumberText(String);

impl NumberText {
    fn interval(&self) -> Result<Interval> {
        interval_from_decimal(&self.0)
    }

    fn as_f64(&self) -> Result<f64> {
        self.0
            .parse::<f64>()
            .with_context(|| format!("invalid decimal number {}", self.0))
    }
}

#[derive(Clone, Debug)]
struct PointText {
    x: NumberText,
    y: NumberText,
    weight: u64,
}

#[derive(Clone, Debug)]
struct PreparedPoint {
    x: Interval,
    y: Interval,
    x_f64: f64,
    y_f64: f64,
    weight: u64,
}

#[derive(Debug)]
struct Input {
    a: NumberText,
    b: NumberText,
    source: String,
    denominator: u64,
    points: Vec<PointText>,
}

#[derive(Clone, Copy, Debug)]
struct SearchBox {
    x_low: f64,
    x_high: f64,
    y_low: f64,
    y_high: f64,
    theta_low: f64,
    theta_high: f64,
    depth: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum BoxStatus {
    Covered,
    Infeasible,
    Unknown,
}

#[derive(Debug, Serialize)]
struct Certificate {
    certificate_kind: String,
    method: String,
    valid: bool,
    input: String,
    scale: i64,
    a: String,
    b: String,
    strict_below_a_index: i64,
    strict_below_b_index: i64,
    upper_bound: usize,
    point_count: usize,
    denominator: u64,
    weight_numerator_total: u64,
    source: String,
    nodes: usize,
    covered_boxes: usize,
    infeasible_boxes: usize,
    max_depth_seen: usize,
}

#[derive(Debug, Serialize)]
struct FailureBox {
    x_low: f64,
    x_high: f64,
    y_low: f64,
    y_high: f64,
    theta_low: f64,
    theta_high: f64,
    depth: usize,
}

#[derive(Debug, Serialize)]
struct FailureArtifact {
    artifact_kind: String,
    input: String,
    reason: String,
    scale: i64,
    a: String,
    b: String,
    point_count: usize,
    denominator: u64,
    source: String,
    nodes: usize,
    covered_boxes: usize,
    infeasible_boxes: usize,
    max_depth_seen: usize,
    search_box: FailureBox,
}

fn interval_from_decimal(text: &str) -> Result<Interval> {
    format!("[{text}, {text}]")
        .parse::<Interval>()
        .with_context(|| format!("failed to parse decimal interval for {text}"))
}

fn interval_from_f64(low: f64, high: f64) -> Result<Interval> {
    if low > high {
        bail!("invalid interval [{low}, {high}]");
    }
    format!("[{low:.17}, {high:.17}]")
        .parse::<Interval>()
        .with_context(|| format!("failed to parse interval [{low}, {high}]"))
}

fn number_text(value: &Value, path: &str) -> Result<NumberText> {
    match value {
        Value::Number(number) => Ok(NumberText(number.to_string())),
        Value::String(text) => Ok(NumberText(text.clone())),
        _ => bail!("{path} must be a JSON number or decimal string"),
    }
}

fn required<'a>(value: &'a Value, key: &str, path: &str) -> Result<&'a Value> {
    value
        .get(key)
        .ok_or_else(|| anyhow!("{path}.{key} is missing"))
}

fn read_input(path: &Path) -> Result<Input> {
    let text =
        fs::read_to_string(path).with_context(|| format!("failed to read {}", path.display()))?;
    let value: Value = serde_json::from_str(&text)
        .with_context(|| format!("failed to parse JSON from {}", path.display()))?;

    let a = number_text(required(&value, "a", "$")?, "$.a")?;
    let b = number_text(required(&value, "b", "$")?, "$.b")?;
    let source = value
        .get("source")
        .and_then(Value::as_str)
        .unwrap_or("weighted unavoidable-set input")
        .to_string();
    let denominator = required(&value, "denominator", "$")?
        .as_u64()
        .ok_or_else(|| anyhow!("$.denominator must be a positive integer"))?;
    if denominator == 0 {
        bail!("$.denominator must be positive");
    }
    let point_values = required(&value, "points", "$")?
        .as_array()
        .ok_or_else(|| anyhow!("$.points must be an array"))?;
    if point_values.is_empty() {
        bail!("$.points must not be empty");
    }

    let mut points = Vec::with_capacity(point_values.len());
    for (index, point) in point_values.iter().enumerate() {
        let path = format!("$.points[{index}]");
        let weight = required(point, "weight_num", &path)?
            .as_u64()
            .ok_or_else(|| anyhow!("{path}.weight_num must be a non-negative integer"))?;
        if weight == 0 {
            bail!("{path}.weight_num must be positive; drop zero-weight points");
        }
        points.push(PointText {
            x: number_text(required(point, "x", &path)?, &format!("{path}.x"))?,
            y: number_text(required(point, "y", &path)?, &format!("{path}.y"))?,
            weight,
        });
    }

    Ok(Input {
        a,
        b,
        source,
        denominator,
        points,
    })
}

fn strict_below_index(value: f64, scale: i64) -> i64 {
    let scaled = value * (scale as f64);
    let mut index = scaled.floor() as i64;
    if (index as f64) / (scale as f64) >= value {
        index -= 1;
    }
    index
}

fn dot(left: (Interval, Interval), right: (Interval, Interval)) -> Interval {
    left.0 * right.0 + left.1 * right.1
}

fn axes(theta: Interval) -> [(Interval, Interval); 2] {
    let c = theta.cos();
    let s = theta.sin();
    [(c, s), (-s, c)]
}

fn square_box_intervals(search_box: SearchBox) -> Result<(Interval, Interval, Interval)> {
    Ok((
        interval_from_f64(search_box.x_low, search_box.x_high)?,
        interval_from_f64(search_box.y_low, search_box.y_high)?,
        interval_from_f64(search_box.theta_low, search_box.theta_high)?,
    ))
}

fn no_contained_square_possible(search_box: SearchBox, a: Interval, b: Interval) -> Result<bool> {
    let (x, y, theta) = square_box_intervals(search_box)?;
    let half = interval_from_decimal("0.5")?;
    let radius = half * (theta.sin() + theta.cos());
    let a_minus_radius = a - radius;
    let b_minus_radius = b - radius;

    Ok(radius.inf() > a.sup() * 0.5
        || radius.inf() > b.sup() * 0.5
        || x.sup() < radius.inf()
        || x.inf() > a_minus_radius.sup()
        || y.sup() < radius.inf()
        || y.inf() > b_minus_radius.sup())
}

fn covered_weight(
    search_box: SearchBox,
    points: &[PreparedPoint],
    a: Interval,
    b: Interval,
) -> Result<u64> {
    let (raw_x, raw_y, theta) = square_box_intervals(search_box)?;
    let half = interval_from_decimal("0.5")?;
    let radius = half * (theta.sin() + theta.cos());
    let x = raw_x.intersection(interval_from_f64(radius.inf(), (a - radius).sup())?);
    let y = raw_y.intersection(interval_from_f64(radius.inf(), (b - radius).sup())?);
    if x.is_empty() || y.is_empty() {
        return Ok(0);
    }
    // A point farther than the square circumradius from every feasible center
    // in the box cannot be contained; skip it with a cheap conservative
    // floating-point reach test before doing interval work.
    let reach = std::f64::consts::FRAC_1_SQRT_2 + 1.0e-9;
    let axes = axes(theta);
    let mut total = 0u64;
    for point in points {
        let dx_low = point.x_f64 - x.sup();
        let dx_high = point.x_f64 - x.inf();
        let dy_low = point.y_f64 - y.sup();
        let dy_high = point.y_f64 - y.inf();
        let dx_min = if dx_low > 0.0 {
            dx_low
        } else if dx_high < 0.0 {
            -dx_high
        } else {
            0.0
        };
        let dy_min = if dy_low > 0.0 {
            dy_low
        } else if dy_high < 0.0 {
            -dy_high
        } else {
            0.0
        };
        if dx_min > reach || dy_min > reach {
            continue;
        }
        let delta = (point.x - x, point.y - y);
        let along = dot(delta, axes[0]);
        if !(along.inf() >= -0.5 && along.sup() <= 0.5) {
            continue;
        }
        let across = dot(delta, axes[1]);
        if across.inf() >= -0.5 && across.sup() <= 0.5 {
            total += point.weight;
        }
    }
    Ok(total)
}

fn classify(
    search_box: SearchBox,
    a: Interval,
    b: Interval,
    points: &[PreparedPoint],
    denominator: u64,
) -> Result<BoxStatus> {
    if no_contained_square_possible(search_box, a, b)? {
        return Ok(BoxStatus::Infeasible);
    }
    if covered_weight(search_box, points, a, b)? >= denominator {
        return Ok(BoxStatus::Covered);
    }
    Ok(BoxStatus::Unknown)
}

fn split(search_box: SearchBox) -> [SearchBox; 2] {
    let x_width = search_box.x_high - search_box.x_low;
    let y_width = search_box.y_high - search_box.y_low;
    let theta_width = search_box.theta_high - search_box.theta_low;
    let depth = search_box.depth + 1;
    if x_width >= y_width && x_width >= theta_width {
        let mid = 0.5 * (search_box.x_low + search_box.x_high);
        [
            SearchBox {
                x_high: mid,
                depth,
                ..search_box
            },
            SearchBox {
                x_low: mid,
                depth,
                ..search_box
            },
        ]
    } else if y_width >= theta_width {
        let mid = 0.5 * (search_box.y_low + search_box.y_high);
        [
            SearchBox {
                y_high: mid,
                depth,
                ..search_box
            },
            SearchBox {
                y_low: mid,
                depth,
                ..search_box
            },
        ]
    } else {
        let mid = 0.5 * (search_box.theta_low + search_box.theta_high);
        [
            SearchBox {
                theta_high: mid,
                depth,
                ..search_box
            },
            SearchBox {
                theta_low: mid,
                depth,
                ..search_box
            },
        ]
    }
}

fn write_failure_artifact(
    args: &Args,
    input: &Input,
    reason: &str,
    search_box: SearchBox,
    nodes: usize,
    covered_boxes: usize,
    infeasible_boxes: usize,
    max_depth_seen: usize,
) -> Result<()> {
    let Some(path) = &args.failure_out else {
        return Ok(());
    };
    let artifact = FailureArtifact {
        artifact_kind: "weighted_unavoidable_failure_box_v1".to_string(),
        input: args.input.display().to_string(),
        reason: reason.to_string(),
        scale: args.scale,
        a: input.a.0.clone(),
        b: input.b.0.clone(),
        point_count: input.points.len(),
        denominator: input.denominator,
        source: input.source.clone(),
        nodes,
        covered_boxes,
        infeasible_boxes,
        max_depth_seen,
        search_box: FailureBox {
            x_low: search_box.x_low,
            x_high: search_box.x_high,
            y_low: search_box.y_low,
            y_high: search_box.y_high,
            theta_low: search_box.theta_low,
            theta_high: search_box.theta_high,
            depth: search_box.depth,
        },
    };
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)
            .with_context(|| format!("failed to create {}", parent.display()))?;
    }
    let json = serde_json::to_string_pretty(&artifact)?;
    fs::write(path, json).with_context(|| format!("failed to write {}", path.display()))
}

fn certify(args: &Args, input: &Input) -> Result<Certificate> {
    let a_interval = input.a.interval()?;
    let b_interval = input.b.interval()?;
    let a = input.a.as_f64()?;
    let b = input.b.as_f64()?;
    if a <= 0.0 || b <= 0.0 {
        bail!("rectangle sides must be positive");
    }

    let mut weight_total: u64 = 0;
    let mut points = Vec::with_capacity(input.points.len());
    for point in &input.points {
        weight_total = weight_total
            .checked_add(point.weight)
            .ok_or_else(|| anyhow!("total weight numerator overflows u64"))?;
        points.push(PreparedPoint {
            x: point.x.interval()?,
            y: point.y.interval()?,
            x_f64: point.x.as_f64()?,
            y_f64: point.y.as_f64()?,
            weight: point.weight,
        });
    }
    let upper_bound = (weight_total / input.denominator) as usize;

    let mut stack = vec![SearchBox {
        x_low: 0.0,
        x_high: a,
        y_low: 0.0,
        y_high: b,
        theta_low: 0.0,
        theta_high: std::f64::consts::FRAC_PI_2,
        depth: 0,
    }];
    let mut nodes = 0usize;
    let mut covered_boxes = 0usize;
    let mut infeasible_boxes = 0usize;
    let mut max_depth_seen = 0usize;

    while let Some(search_box) = stack.pop() {
        nodes += 1;
        if nodes > args.max_nodes {
            write_failure_artifact(
                args,
                input,
                "max_nodes",
                search_box,
                nodes,
                covered_boxes,
                infeasible_boxes,
                max_depth_seen,
            )?;
            bail!(
                "weighted unavoidable check exceeded max node budget {}",
                args.max_nodes
            );
        }
        max_depth_seen = max_depth_seen.max(search_box.depth);
        match classify(
            search_box,
            a_interval,
            b_interval,
            &points,
            input.denominator,
        )? {
            BoxStatus::Covered => covered_boxes += 1,
            BoxStatus::Infeasible => infeasible_boxes += 1,
            BoxStatus::Unknown => {
                if search_box.depth >= args.max_depth {
                    write_failure_artifact(
                        args,
                        input,
                        "max_depth",
                        search_box,
                        nodes,
                        covered_boxes,
                        infeasible_boxes,
                        max_depth_seen,
                    )?;
                    bail!(
                        "weighted unavoidable check reached max depth {}",
                        args.max_depth
                    );
                }
                let children = split(search_box);
                stack.push(children[0]);
                stack.push(children[1]);
            }
        }
    }

    Ok(Certificate {
        certificate_kind: "weighted_unavoidable_set_v1".to_string(),
        method: "interval_weighted_unavoidable_inari".to_string(),
        valid: true,
        input: args.input.display().to_string(),
        scale: args.scale,
        a: input.a.0.clone(),
        b: input.b.0.clone(),
        strict_below_a_index: strict_below_index(a, args.scale),
        strict_below_b_index: strict_below_index(b, args.scale),
        upper_bound,
        point_count: input.points.len(),
        denominator: input.denominator,
        weight_numerator_total: weight_total,
        source: input.source.clone(),
        nodes,
        covered_boxes,
        infeasible_boxes,
        max_depth_seen,
    })
}

fn write_certificate(path: &Path, certificate: &Certificate) -> Result<()> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)
            .with_context(|| format!("failed to create {}", parent.display()))?;
    }
    let json = serde_json::to_string_pretty(certificate)?;
    fs::write(path, json).with_context(|| format!("failed to write {}", path.display()))
}

fn main() -> Result<()> {
    let args = Args::parse();
    let input = read_input(&args.input)?;
    let certificate = certify(&args, &input)?;
    println!(
        "certified weighted unavoidable set: {} points, total weight {}/{} , upper bound {} after {} interval boxes",
        certificate.point_count,
        certificate.weight_numerator_total,
        certificate.denominator,
        certificate.upper_bound,
        certificate.nodes
    );
    if let Some(path) = &args.cert_out {
        write_certificate(path, &certificate)?;
    }
    Ok(())
}
