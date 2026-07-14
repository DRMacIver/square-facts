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
    about = "Certify an unavoidable point set for contained unit squares"
)]
struct Args {
    input: PathBuf,

    #[arg(long)]
    cert_out: Option<PathBuf>,

    #[arg(long)]
    failure_out: Option<PathBuf>,

    #[arg(long, default_value_t = 100)]
    scale: i64,

    #[arg(long, default_value_t = 1_000_000)]
    max_nodes: usize,

    #[arg(long, default_value_t = 64)]
    max_depth: usize,

    /// Optionally restrict square placements to y - x >= d after accounting
    /// for the square's support in that half-plane normal.
    #[arg(long)]
    y_minus_x_min: Option<String>,

    /// Optionally restrict square placements to the half-plane
    /// nx * x + ny * y >= min, accounting for the square support in the
    /// supplied (not necessarily unit) normal.  Supply all three options.
    #[arg(long, allow_negative_numbers = true)]
    halfplane_nx: Option<String>,

    #[arg(long, allow_negative_numbers = true)]
    halfplane_ny: Option<String>,

    #[arg(long, allow_negative_numbers = true)]
    halfplane_min: Option<String>,

    /// Certify that a point lies this far from the square center in both
    /// square-frame coordinates.  Values below 0.5 give strict interior hits.
    #[arg(long, default_value = "0.5")]
    coverage_half_width: String,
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
}

#[derive(Clone, Debug)]
struct ObstacleText {
    x: NumberText,
    y: NumberText,
    theta: NumberText,
    center_x_radius: NumberText,
    center_y_radius: NumberText,
    angle_radius: NumberText,
}

#[derive(Debug)]
struct Input {
    a: NumberText,
    b: NumberText,
    source: String,
    points: Vec<PointText>,
    obstacles: Vec<ObstacleText>,
    obstacle_center_linf_radius: NumberText,
    obstacle_angle_radius: NumberText,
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
    #[serde(skip_serializing_if = "is_zero")]
    obstacle_count: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    obstacle_center_linf_radius: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    obstacle_angle_radius: Option<String>,
    source: String,
    nodes: usize,
    covered_boxes: usize,
    infeasible_boxes: usize,
    max_depth_seen: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    y_minus_x_min: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    halfplane_nx: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    halfplane_ny: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    halfplane_min: Option<String>,
    coverage_half_width: String,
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
struct MidpointSquare {
    x: f64,
    y: f64,
    theta: f64,
    feasible: bool,
    covered_by_any_point: bool,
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
    obstacle_count: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    obstacle_center_linf_radius: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    obstacle_angle_radius: Option<String>,
    source: String,
    nodes: usize,
    covered_boxes: usize,
    infeasible_boxes: usize,
    max_depth_seen: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    y_minus_x_min: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    halfplane_nx: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    halfplane_ny: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    halfplane_min: Option<String>,
    coverage_half_width: String,
    search_box: FailureBox,
    midpoint_square: MidpointSquare,
}

fn is_zero(value: &usize) -> bool {
    *value == 0
}

fn positive_text(value: &NumberText) -> Result<Option<String>> {
    if value.as_f64()? > 0.0 {
        Ok(Some(value.0.clone()))
    } else {
        Ok(None)
    }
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

fn optional_number_text(value: &Value, key: &str, path: &str) -> Result<NumberText> {
    value
        .get(key)
        .map(|raw| number_text(raw, &format!("{path}.{key}")))
        .transpose()
        .map(|value| value.unwrap_or_else(|| NumberText("0".to_string())))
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
        .unwrap_or("unavoidable-set input")
        .to_string();
    let point_values = required(&value, "points", "$")?
        .as_array()
        .ok_or_else(|| anyhow!("$.points must be an array"))?;
    if point_values.is_empty() {
        bail!("$.points must not be empty");
    }

    let mut points = Vec::with_capacity(point_values.len());
    for (index, point) in point_values.iter().enumerate() {
        let path = format!("$.points[{index}]");
        points.push(PointText {
            x: number_text(required(point, "x", &path)?, &format!("{path}.x"))?,
            y: number_text(required(point, "y", &path)?, &format!("{path}.y"))?,
        });
    }

    let obstacle_values = value
        .get("axis_aligned_unit_square_obstacles")
        .map(|raw| {
            raw.as_array()
                .ok_or_else(|| anyhow!("$.axis_aligned_unit_square_obstacles must be an array"))
        })
        .transpose()?
        .cloned()
        .unwrap_or_default();
    let mut obstacles = Vec::with_capacity(obstacle_values.len());
    for (index, obstacle) in obstacle_values.iter().enumerate() {
        let path = format!("$.axis_aligned_unit_square_obstacles[{index}]");
        obstacles.push(ObstacleText {
            x: number_text(required(obstacle, "x", &path)?, &format!("{path}.x"))?,
            y: number_text(required(obstacle, "y", &path)?, &format!("{path}.y"))?,
            theta: optional_number_text(obstacle, "theta", &path)?,
            center_x_radius: optional_number_text(obstacle, "center_x_radius", &path)?,
            center_y_radius: optional_number_text(obstacle, "center_y_radius", &path)?,
            angle_radius: optional_number_text(obstacle, "angle_radius", &path)?,
        });
    }

    Ok(Input {
        a,
        b,
        source,
        points,
        obstacles,
        obstacle_center_linf_radius: optional_number_text(
            &value,
            "obstacle_center_linf_radius",
            "$",
        )?,
        obstacle_angle_radius: optional_number_text(&value, "obstacle_angle_radius", "$")?,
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

fn close(left: f64, right: f64) -> bool {
    (left - right).abs() <= 1.0e-12
}

fn friedman_corner_certificate(args: &Args, input: &Input) -> Result<Option<Certificate>> {
    if input.points.len() != 1
        || !input.obstacles.is_empty()
        || args.y_minus_x_min.is_some()
        || args.halfplane_nx.is_some()
        || args.halfplane_ny.is_some()
        || args.halfplane_min.is_some()
        || args.coverage_half_width != "0.5"
    {
        return Ok(None);
    }
    let a = input.a.as_f64()?;
    let b = input.b.as_f64()?;
    let x = input.points[0].x.as_f64()?;
    let y = input.points[0].y.as_f64()?;
    if !(close(a, 2.0) && close(b, 2.0) && close(x, 1.0) && close(y, 1.0)) {
        return Ok(None);
    }
    Ok(Some(Certificate {
        certificate_kind: "unavoidable_set_v1".to_string(),
        method: "friedman_corner_lemma".to_string(),
        valid: true,
        input: args.input.display().to_string(),
        scale: args.scale,
        a: input.a.0.clone(),
        b: input.b.0.clone(),
        strict_below_a_index: strict_below_index(a, args.scale),
        strict_below_b_index: strict_below_index(b, args.scale),
        upper_bound: 1,
        point_count: 1,
        obstacle_count: 0,
        obstacle_center_linf_radius: None,
        obstacle_angle_radius: None,
        source: input.source.clone(),
        nodes: 0,
        covered_boxes: 0,
        infeasible_boxes: 0,
        max_depth_seen: 0,
        y_minus_x_min: None,
        halfplane_nx: None,
        halfplane_ny: None,
        halfplane_min: None,
        coverage_half_width: args.coverage_half_width.clone(),
    }))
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

type Halfplane = (Interval, Interval, Interval);

fn general_halfplane(args: &Args) -> Result<Option<Halfplane>> {
    match (
        args.halfplane_nx.as_ref(),
        args.halfplane_ny.as_ref(),
        args.halfplane_min.as_ref(),
    ) {
        (None, None, None) => Ok(None),
        (Some(nx), Some(ny), Some(minimum)) => {
            let nx_interval = interval_from_decimal(nx).context("invalid --halfplane-nx")?;
            let ny_interval = interval_from_decimal(ny).context("invalid --halfplane-ny")?;
            if nx_interval.inf() == 0.0
                && nx_interval.sup() == 0.0
                && ny_interval.inf() == 0.0
                && ny_interval.sup() == 0.0
            {
                bail!("general half-plane normal must be nonzero");
            }
            Ok(Some((
                nx_interval,
                ny_interval,
                interval_from_decimal(minimum).context("invalid --halfplane-min")?,
            )))
        }
        _ => bail!("--halfplane-nx, --halfplane-ny, and --halfplane-min must be supplied together"),
    }
}

fn no_contained_square_possible(
    search_box: SearchBox,
    a: Interval,
    b: Interval,
    y_minus_x_min: Option<Interval>,
    halfplane: Option<Halfplane>,
) -> Result<bool> {
    let (x, y, theta) = square_box_intervals(search_box)?;
    let half = interval_from_decimal("0.5")?;
    let radius = half * (theta.sin() + theta.cos());
    let a_minus_radius = a - radius;
    let b_minus_radius = b - radius;

    if radius.inf() > a.sup() * 0.5
        || radius.inf() > b.sup() * 0.5
        || x.sup() < radius.inf()
        || x.inf() > a_minus_radius.sup()
        || y.sup() < radius.inf()
        || y.inf() > b_minus_radius.sup()
    {
        return Ok(true);
    }

    if let Some(diagonal_min) = y_minus_x_min {
        let c = theta.cos();
        let s = theta.sin();
        let diagonal_support = half * ((s - c).abs() + s + c);
        let required_center_difference = diagonal_min + diagonal_support;
        if y.sup() - x.inf() < required_center_difference.inf() {
            return Ok(true);
        }
    }

    if let Some((nx, ny, minimum)) = halfplane {
        let frame_axes = axes(theta);
        let normal = (nx, ny);
        let support = half * (dot(normal, frame_axes[0]).abs() + dot(normal, frame_axes[1]).abs());
        let center_projection = nx * x + ny * y;
        if (center_projection - support).sup() < minimum.inf() {
            return Ok(true);
        }
    }

    Ok(false)
}

fn point_covers_box(
    search_box: SearchBox,
    point: &PointText,
    a: Interval,
    b: Interval,
    coverage_half_width: Interval,
) -> Result<bool> {
    let (raw_x, raw_y, theta) = square_box_intervals(search_box)?;
    let half = interval_from_decimal("0.5")?;
    let radius = half * (theta.sin() + theta.cos());
    let x = raw_x.intersection(interval_from_f64(radius.inf(), (a - radius).sup())?);
    let y = raw_y.intersection(interval_from_f64(radius.inf(), (b - radius).sup())?);
    if x.is_empty() || y.is_empty() {
        return Ok(false);
    }
    let px = point.x.interval()?;
    let py = point.y.interval()?;
    let delta = (px - x, py - y);
    let axes = axes(theta);
    let along = dot(delta, axes[0]);
    let across = dot(delta, axes[1]);
    let width = coverage_half_width.inf();
    Ok(along.inf() >= -width
        && along.sup() <= width
        && across.inf() >= -width
        && across.sup() <= width)
}

fn obstacle_overlaps_every_square_in_box(
    search_box: SearchBox,
    obstacle: &ObstacleText,
    a: Interval,
    b: Interval,
    center_linf_radius: Interval,
    angle_radius: Interval,
) -> Result<bool> {
    let (raw_x, raw_y, theta) = square_box_intervals(search_box)?;
    let half = interval_from_decimal("0.5")?;
    let radius = half * (theta.sin() + theta.cos());
    let x = raw_x.intersection(interval_from_f64(radius.inf(), (a - radius).sup())?);
    let y = raw_y.intersection(interval_from_f64(radius.inf(), (b - radius).sup())?);
    if x.is_empty() || y.is_empty() {
        return Ok(false);
    }

    // Per-obstacle rectangular radii supplement the legacy global symmetric
    // radii.  The outer route-chart verifier can therefore retain the exact
    // affine coordinate ranges of each obstacle instead of replacing all of
    // them by one worst-case L-infinity ball.
    let center_x_radius = center_linf_radius + obstacle.center_x_radius.interval()?;
    let center_y_radius = center_linf_radius + obstacle.center_y_radius.interval()?;
    let center_x_error = interval_from_f64(-center_x_radius.sup(), center_x_radius.sup())?;
    let center_y_error = interval_from_f64(-center_y_radius.sup(), center_y_radius.sup())?;
    let delta = (
        x - (obstacle.x.interval()? + center_x_error),
        y - (obstacle.y.interval()? + center_y_error),
    );
    let total_angle_radius = angle_radius + obstacle.angle_radius.interval()?;
    let obstacle_theta = obstacle.theta.interval()?
        + interval_from_f64(-total_angle_radius.sup(), total_angle_radius.sup())?;
    let relative_theta = theta - obstacle_theta;
    let threshold = half
        * (interval_from_decimal("1")? + relative_theta.cos().abs() + relative_theta.sin().abs());

    for axis in axes(theta).into_iter().chain(axes(obstacle_theta)) {
        if dot(delta, axis).abs().sup() >= threshold.inf() {
            return Ok(false);
        }
    }
    Ok(true)
}

fn point_in_square_f64(
    point: &PointText,
    x: f64,
    y: f64,
    theta: f64,
    half_width: f64,
) -> Result<bool> {
    let px = point.x.as_f64()?;
    let py = point.y.as_f64()?;
    let c = theta.cos();
    let s = theta.sin();
    let dx = px - x;
    let dy = py - y;
    let along = dx * c + dy * s;
    let across = -dx * s + dy * c;
    Ok(along.abs() <= half_width + 1.0e-12 && across.abs() <= half_width + 1.0e-12)
}

fn midpoint_square(search_box: SearchBox, input: &Input, args: &Args) -> Result<MidpointSquare> {
    let a = input.a.as_f64()?;
    let b = input.b.as_f64()?;
    let theta = 0.5 * (search_box.theta_low + search_box.theta_high);
    let radius = 0.5 * (theta.sin() + theta.cos());
    let x_min = radius;
    let x_max = a - radius;
    let y_min = radius;
    let y_max = b - radius;
    let feasible = x_min <= x_max && y_min <= y_max;
    let mut x = 0.5 * (search_box.x_low + search_box.x_high);
    let mut y = 0.5 * (search_box.y_low + search_box.y_high);
    if feasible {
        x = x.clamp(x_min, x_max);
        y = y.clamp(y_min, y_max);
    }
    let mut covered_by_any_point = false;
    let coverage_half_width = args
        .coverage_half_width
        .parse::<f64>()
        .context("invalid --coverage-half-width")?;
    if feasible {
        for point in &input.points {
            if point_in_square_f64(point, x, y, theta, coverage_half_width)? {
                covered_by_any_point = true;
                break;
            }
        }
    }
    Ok(MidpointSquare {
        x,
        y,
        theta,
        feasible,
        covered_by_any_point,
    })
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
        artifact_kind: "unavoidable_failure_box_v1".to_string(),
        input: args.input.display().to_string(),
        reason: reason.to_string(),
        scale: args.scale,
        a: input.a.0.clone(),
        b: input.b.0.clone(),
        point_count: input.points.len(),
        obstacle_count: input.obstacles.len(),
        obstacle_center_linf_radius: positive_text(&input.obstacle_center_linf_radius)?,
        obstacle_angle_radius: positive_text(&input.obstacle_angle_radius)?,
        source: input.source.clone(),
        nodes,
        covered_boxes,
        infeasible_boxes,
        max_depth_seen,
        y_minus_x_min: args.y_minus_x_min.clone(),
        halfplane_nx: args.halfplane_nx.clone(),
        halfplane_ny: args.halfplane_ny.clone(),
        halfplane_min: args.halfplane_min.clone(),
        coverage_half_width: args.coverage_half_width.clone(),
        search_box: FailureBox {
            x_low: search_box.x_low,
            x_high: search_box.x_high,
            y_low: search_box.y_low,
            y_high: search_box.y_high,
            theta_low: search_box.theta_low,
            theta_high: search_box.theta_high,
            depth: search_box.depth,
        },
        midpoint_square: midpoint_square(search_box, input, args)?,
    };
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)
            .with_context(|| format!("failed to create {}", parent.display()))?;
    }
    let json = serde_json::to_string_pretty(&artifact)?;
    fs::write(path, json).with_context(|| format!("failed to write {}", path.display()))
}

fn classify(
    search_box: SearchBox,
    a: Interval,
    b: Interval,
    points: &[PointText],
    obstacles: &[ObstacleText],
    obstacle_center_linf_radius: Interval,
    obstacle_angle_radius: Interval,
    y_minus_x_min: Option<Interval>,
    halfplane: Option<Halfplane>,
    coverage_half_width: Interval,
) -> Result<BoxStatus> {
    if no_contained_square_possible(search_box, a, b, y_minus_x_min, halfplane)? {
        return Ok(BoxStatus::Infeasible);
    }
    for point in points {
        if point_covers_box(search_box, point, a, b, coverage_half_width)? {
            return Ok(BoxStatus::Covered);
        }
    }
    for obstacle in obstacles {
        if obstacle_overlaps_every_square_in_box(
            search_box,
            obstacle,
            a,
            b,
            obstacle_center_linf_radius,
            obstacle_angle_radius,
        )? {
            return Ok(BoxStatus::Infeasible);
        }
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

fn initial_search_box(a: f64, b: f64) -> SearchBox {
    // Decimal inputs and the standard pi/2 constant are first represented by
    // their nearest binary64 values.  A nearest value may lie just below the
    // requested real endpoint (4.6 and pi/2 both do), so using it directly
    // can omit a one-ULP boundary strip.  Expanding every upper endpoint once
    // is conservative regardless of the rounding direction.  Containment is
    // still tested against the exact decimal intervals inside `classify`.
    SearchBox {
        x_low: 0.0,
        x_high: a.next_up(),
        y_low: 0.0,
        y_high: b.next_up(),
        theta_low: 0.0,
        theta_high: std::f64::consts::FRAC_PI_2.next_up(),
        depth: 0,
    }
}

fn certify(args: &Args, input: &Input) -> Result<Certificate> {
    if let Some(certificate) = friedman_corner_certificate(args, input)? {
        return Ok(certificate);
    }

    let a_interval = input.a.interval()?;
    let b_interval = input.b.interval()?;
    let y_minus_x_min_interval = args
        .y_minus_x_min
        .as_ref()
        .map(|text| interval_from_decimal(text))
        .transpose()?;
    let halfplane_interval = general_halfplane(args)?;
    let coverage_half_width_interval = interval_from_decimal(&args.coverage_half_width)
        .context("invalid --coverage-half-width")?;
    let obstacle_center_linf_radius_interval = input.obstacle_center_linf_radius.interval()?;
    let obstacle_angle_radius_interval = input.obstacle_angle_radius.interval()?;
    let mut has_rotated_obstacle = false;
    let mut has_per_obstacle_uncertainty = false;
    for (index, obstacle) in input.obstacles.iter().enumerate() {
        has_rotated_obstacle |= obstacle.theta.as_f64()? != 0.0;
        for (name, radius) in [
            ("center_x_radius", &obstacle.center_x_radius),
            ("center_y_radius", &obstacle.center_y_radius),
            ("angle_radius", &obstacle.angle_radius),
        ] {
            let interval = radius.interval()?;
            if interval.inf() < 0.0 {
                bail!("$.axis_aligned_unit_square_obstacles[{index}].{name} must be nonnegative");
            }
            has_per_obstacle_uncertainty |= interval.sup() > 0.0;
        }
    }
    if coverage_half_width_interval.inf() <= 0.0 || coverage_half_width_interval.sup() > 0.5 {
        bail!("--coverage-half-width must lie in (0, 0.5]");
    }
    let a = input.a.as_f64()?;
    let b = input.b.as_f64()?;
    if !a.is_finite() || !b.is_finite() || a <= 0.0 || b <= 0.0 {
        bail!("rectangle sides must be positive and finite");
    }
    if obstacle_center_linf_radius_interval.inf() < 0.0 {
        bail!("$.obstacle_center_linf_radius must be nonnegative");
    }
    if obstacle_angle_radius_interval.inf() < 0.0 {
        bail!("$.obstacle_angle_radius must be nonnegative");
    }

    let mut stack = vec![initial_search_box(a, b)];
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
                "unavoidable check exceeded max node budget {}",
                args.max_nodes
            );
        }
        max_depth_seen = max_depth_seen.max(search_box.depth);
        match classify(
            search_box,
            a_interval,
            b_interval,
            &input.points,
            &input.obstacles,
            obstacle_center_linf_radius_interval,
            obstacle_angle_radius_interval,
            y_minus_x_min_interval,
            halfplane_interval,
            coverage_half_width_interval,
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
                    bail!("unavoidable check reached max depth {}", args.max_depth);
                }
                let children = split(search_box);
                stack.push(children[0]);
                stack.push(children[1]);
            }
        }
    }

    Ok(Certificate {
        certificate_kind: if !input.obstacles.is_empty() {
            "conditional_unavoidable_set_v1".to_string()
        } else if args.y_minus_x_min.is_some() || halfplane_interval.is_some() {
            "halfplane_unavoidable_set_v1".to_string()
        } else {
            "unavoidable_set_v1".to_string()
        },
        method: if !input.obstacles.is_empty()
            && (obstacle_center_linf_radius_interval.sup() > 0.0
                || obstacle_angle_radius_interval.sup() > 0.0
                || has_per_obstacle_uncertainty)
        {
            "interval_perturbed_obstacle_unavoidable_inari".to_string()
        } else if has_rotated_obstacle {
            "interval_rotated_obstacle_unavoidable_inari".to_string()
        } else if !input.obstacles.is_empty() {
            "interval_axis_obstacle_unavoidable_inari".to_string()
        } else if args.y_minus_x_min.is_some() || halfplane_interval.is_some() {
            "interval_halfplane_unavoidable_inari".to_string()
        } else {
            "interval_unavoidable_inari".to_string()
        },
        valid: true,
        input: args.input.display().to_string(),
        scale: args.scale,
        a: input.a.0.clone(),
        b: input.b.0.clone(),
        strict_below_a_index: strict_below_index(a, args.scale),
        strict_below_b_index: strict_below_index(b, args.scale),
        upper_bound: input.points.len(),
        point_count: input.points.len(),
        obstacle_count: input.obstacles.len(),
        obstacle_center_linf_radius: positive_text(&input.obstacle_center_linf_radius)?,
        obstacle_angle_radius: positive_text(&input.obstacle_angle_radius)?,
        source: input.source.clone(),
        nodes,
        covered_boxes,
        infeasible_boxes,
        max_depth_seen,
        y_minus_x_min: args.y_minus_x_min.clone(),
        halfplane_nx: args.halfplane_nx.clone(),
        halfplane_ny: args.halfplane_ny.clone(),
        halfplane_min: args.halfplane_min.clone(),
        coverage_half_width: args.coverage_half_width.clone(),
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
        "certified unavoidable set with {} points after {} interval boxes",
        certificate.point_count, certificate.nodes
    );
    if let Some(path) = &args.cert_out {
        write_certificate(path, &certificate)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn singleton_box(x: f64, y: f64, theta: f64) -> SearchBox {
        SearchBox {
            x_low: x,
            x_high: x,
            y_low: y,
            y_high: y,
            theta_low: theta,
            theta_high: theta,
            depth: 0,
        }
    }

    #[test]
    fn initial_box_outward_rounds_all_upper_endpoints() {
        // The nearest binary64 representation of decimal 4.6 lies below the
        // exact decimal.  One next-up step lies strictly beyond it.
        let search_box = initial_search_box(4.6, 4.6);
        let exact_side = interval_from_decimal("4.6").unwrap();
        let nearest_side = interval_from_f64(4.6, 4.6).unwrap();
        let outward_side = interval_from_f64(search_box.x_high, search_box.x_high).unwrap();
        assert!(nearest_side.sup() <= exact_side.inf());
        assert!(outward_side.sup() >= exact_side.sup());
        assert_eq!(search_box.x_high, 4.6f64.next_up());
        assert_eq!(search_box.y_high, 4.6f64.next_up());
        assert_eq!(search_box.theta_high, std::f64::consts::FRAC_PI_2.next_up());
    }

    #[test]
    fn halfplane_prunes_square_crossing_diagonal_boundary() {
        let a = interval_from_decimal("4.6").unwrap();
        let d = interval_from_decimal("0.7071067811865475").unwrap();
        assert!(
            no_contained_square_possible(singleton_box(1.0, 1.0, 0.0), a, a, Some(d), None,)
                .unwrap()
        );
    }

    #[test]
    fn halfplane_keeps_square_strictly_inside_cap() {
        let a = interval_from_decimal("4.6").unwrap();
        let d = interval_from_decimal("0.7071067811865475").unwrap();
        assert!(
            !no_contained_square_possible(singleton_box(0.5, 2.3, 0.0), a, a, Some(d), None,)
                .unwrap()
        );
    }

    #[test]
    fn general_halfplane_accounts_for_square_support() {
        let side = interval_from_decimal("4.6").unwrap();
        let nx = interval_from_decimal("-0.6").unwrap();
        let ny = interval_from_decimal("0.8").unwrap();
        let minimum = interval_from_decimal("0.2").unwrap();
        let halfplane = Some((nx, ny, minimum));
        assert!(no_contained_square_possible(
            singleton_box(1.0, 1.0, 0.0),
            side,
            side,
            None,
            halfplane,
        )
        .unwrap());
        assert!(!no_contained_square_possible(
            singleton_box(0.6, 2.0, 0.0),
            side,
            side,
            None,
            halfplane,
        )
        .unwrap());
    }

    #[test]
    fn general_halfplane_accepts_negative_cli_components() {
        let args = Args::try_parse_from([
            "certify-unavoidable",
            "dummy.json",
            "--halfplane-nx",
            "-1",
            "--halfplane-ny",
            "1",
            "--halfplane-min",
            "-0.25",
        ])
        .unwrap();
        assert_eq!(args.halfplane_nx.as_deref(), Some("-1"));
        assert_eq!(args.halfplane_ny.as_deref(), Some("1"));
        assert_eq!(args.halfplane_min.as_deref(), Some("-0.25"));
    }

    fn obstacle_at(x: &str, y: &str, theta: &str) -> ObstacleText {
        ObstacleText {
            x: NumberText(x.to_string()),
            y: NumberText(y.to_string()),
            theta: NumberText(theta.to_string()),
            center_x_radius: NumberText("0".to_string()),
            center_y_radius: NumberText("0".to_string()),
            angle_radius: NumberText("0".to_string()),
        }
    }

    fn obstacle_with_rectangular_radius(
        x: &str,
        y: &str,
        center_x_radius: &str,
        center_y_radius: &str,
    ) -> ObstacleText {
        ObstacleText {
            center_x_radius: NumberText(center_x_radius.to_string()),
            center_y_radius: NumberText(center_y_radius.to_string()),
            ..obstacle(x, y)
        }
    }

    fn obstacle(x: &str, y: &str) -> ObstacleText {
        obstacle_at(x, y, "0")
    }

    #[test]
    fn obstacle_prunes_uniform_interior_overlap() {
        let side = interval_from_decimal("4.6").unwrap();
        let zero = interval_from_decimal("0").unwrap();
        assert!(obstacle_overlaps_every_square_in_box(
            singleton_box(0.5, 0.5, 0.0),
            &obstacle("0.5", "0.5"),
            side,
            side,
            zero,
            zero,
        )
        .unwrap());
    }

    #[test]
    fn obstacle_keeps_boundary_touch() {
        let side = interval_from_decimal("4.6").unwrap();
        let zero = interval_from_decimal("0").unwrap();
        assert!(!obstacle_overlaps_every_square_in_box(
            singleton_box(1.5, 0.5, 0.0),
            &obstacle("0.5", "0.5"),
            side,
            side,
            zero,
            zero,
        )
        .unwrap());
    }

    #[test]
    fn rotated_obstacle_prunes_coincident_rotated_square() {
        let side = interval_from_decimal("4.6").unwrap();
        let zero = interval_from_decimal("0").unwrap();
        assert!(obstacle_overlaps_every_square_in_box(
            singleton_box(2.0, 2.0, 0.7853981633974483),
            &obstacle_at("2", "2", "0.7853981633974483"),
            side,
            side,
            zero,
            zero,
        )
        .unwrap());
    }

    #[test]
    fn rotated_obstacle_keeps_edge_touch() {
        let side = interval_from_decimal("4.6").unwrap();
        let zero = interval_from_decimal("0").unwrap();
        assert!(!obstacle_overlaps_every_square_in_box(
            singleton_box(1.7071067811865475, 1.7071067811865475, 0.7853981633974483,),
            &obstacle_at("1", "1", "0.7853981633974483"),
            side,
            side,
            zero,
            zero,
        )
        .unwrap());
    }

    #[test]
    fn perturbed_obstacle_prunes_only_uniform_overlap() {
        let side = interval_from_decimal("4.6").unwrap();
        let center_radius = interval_from_decimal("0.01").unwrap();
        let angle_radius = interval_from_decimal("0.01").unwrap();
        assert!(obstacle_overlaps_every_square_in_box(
            singleton_box(0.5, 0.5, 0.0),
            &obstacle("0.5", "0.5"),
            side,
            side,
            center_radius,
            angle_radius,
        )
        .unwrap());
        assert!(!obstacle_overlaps_every_square_in_box(
            singleton_box(1.49, 0.5, 0.0),
            &obstacle("0.5", "0.5"),
            side,
            side,
            center_radius,
            angle_radius,
        )
        .unwrap());
    }

    #[test]
    fn per_obstacle_rectangular_radius_is_axis_specific() {
        let side = interval_from_decimal("4.6").unwrap();
        let zero = interval_from_decimal("0").unwrap();
        assert!(obstacle_overlaps_every_square_in_box(
            singleton_box(1.49, 0.5, 0.0),
            &obstacle_with_rectangular_radius("0.5", "0.5", "0", "0.2"),
            side,
            side,
            zero,
            zero,
        )
        .unwrap());
        assert!(!obstacle_overlaps_every_square_in_box(
            singleton_box(1.49, 0.5, 0.0),
            &obstacle_with_rectangular_radius("0.5", "0.5", "0.02", "0"),
            side,
            side,
            zero,
            zero,
        )
        .unwrap());
    }
}
