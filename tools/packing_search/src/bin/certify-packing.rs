use std::fs;
use std::path::{Path, PathBuf};

use anyhow::{anyhow, bail, Context, Result};
use clap::Parser;
use inari::Interval;
use serde::Serialize;
use serde_json::Value;
use std::cmp::Ordering;

#[derive(Parser, Debug)]
#[command(
    version,
    about = "Certify a saved square-packing witness with interval arithmetic"
)]
struct Args {
    witness: PathBuf,

    #[arg(long)]
    cert_out: Option<PathBuf>,

    #[arg(long, default_value_t = 100)]
    scale: i64,

    #[arg(long)]
    contained: bool,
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
struct SquareText {
    x: NumberText,
    y: NumberText,
    theta: NumberText,
}

#[derive(Clone, Copy, Debug)]
struct IntervalSquare {
    x: Interval,
    y: Interval,
    theta: Interval,
}

impl IntervalSquare {
    fn axes(self) -> [(Interval, Interval); 2] {
        let c = self.theta.cos();
        let s = self.theta.sin();
        [(c, s), (-s, c)]
    }
}

#[derive(Debug)]
struct WitnessText {
    a: NumberText,
    b: NumberText,
    n: usize,
    source: String,
    squares: Vec<SquareText>,
}

#[derive(Debug, Serialize)]
struct Certificate {
    witness: String,
    method: String,
    valid: bool,
    contained: bool,
    scale: i64,
    a: String,
    b: String,
    a_index: i64,
    b_index: i64,
    n: usize,
    source: String,
    square_count: usize,
    pair_count: usize,
    min_margin_lower: f64,
    #[serde(skip_serializing_if = "Option::is_none")]
    min_containment_margin_lower: Option<f64>,
}

fn interval_from_decimal(text: &str) -> Result<Interval> {
    format!("[{text}, {text}]")
        .parse::<Interval>()
        .with_context(|| format!("failed to parse decimal interval for {text}"))
}

fn number_text(value: &Value, path: &str) -> Result<NumberText> {
    match value {
        // The crate enables serde_json's `arbitrary_precision` and
        // `float_roundtrip` features.  This path preserves JSON number text
        // for interval certification; any future direct f64 parsing gets the
        // round-trip parser too.
        Value::Number(number) => Ok(NumberText(number.to_string())),
        _ => bail!("{path} must be a JSON number"),
    }
}

fn required<'a>(value: &'a Value, key: &str, path: &str) -> Result<&'a Value> {
    value
        .get(key)
        .ok_or_else(|| anyhow!("{path}.{key} is missing"))
}

fn read_witness(path: &Path) -> Result<WitnessText> {
    let text =
        fs::read_to_string(path).with_context(|| format!("failed to read {}", path.display()))?;
    let value: Value = serde_json::from_str(&text)
        .with_context(|| format!("failed to parse JSON from {}", path.display()))?;

    let a = number_text(required(&value, "a", "$")?, "$.a")?;
    let b = number_text(required(&value, "b", "$")?, "$.b")?;
    let n = required(&value, "n", "$")?
        .as_u64()
        .ok_or_else(|| anyhow!("$.n must be a nonnegative integer"))? as usize;
    let source = required(&value, "source", "$")?
        .as_str()
        .ok_or_else(|| anyhow!("$.source must be a string"))?
        .to_string();
    let squares_value = required(&value, "squares", "$")?
        .as_array()
        .ok_or_else(|| anyhow!("$.squares must be an array"))?;

    let mut squares = Vec::with_capacity(squares_value.len());
    for (index, square) in squares_value.iter().enumerate() {
        let path = format!("$.squares[{index}]");
        squares.push(SquareText {
            x: number_text(required(square, "x", &path)?, &format!("{path}.x"))?,
            y: number_text(required(square, "y", &path)?, &format!("{path}.y"))?,
            theta: number_text(required(square, "theta", &path)?, &format!("{path}.theta"))?,
        });
    }

    Ok(WitnessText {
        a,
        b,
        n,
        source,
        squares,
    })
}

fn grid_index(value: &NumberText, scale: i64, label: &str) -> Result<i64> {
    let scaled = value.as_f64()? * (scale as f64);
    let index = scaled.round() as i64;
    if (scaled - (index as f64)).abs() > 1.0e-9 {
        bail!("{label}={} is not on the 1/{scale} grid", value.0);
    }
    Ok(index)
}

fn split_decimal(text: &str) -> Result<(String, String)> {
    if text.contains('e') || text.contains('E') || text.starts_with('-') {
        bail!("unsupported decimal syntax for exact comparison: {text}");
    }
    let (whole, frac) = text.split_once('.').unwrap_or((text, ""));
    let whole = whole.trim_start_matches('0');
    let whole = if whole.is_empty() { "0" } else { whole };
    Ok((whole.to_string(), frac.trim_end_matches('0').to_string()))
}

fn compare_nonnegative_decimals(left: &NumberText, right: &NumberText) -> Result<Ordering> {
    let (left_whole, left_frac) = split_decimal(&left.0)?;
    let (right_whole, right_frac) = split_decimal(&right.0)?;

    match left_whole.len().cmp(&right_whole.len()) {
        Ordering::Equal => {}
        ordering => return Ok(ordering),
    }
    match left_whole.cmp(&right_whole) {
        Ordering::Equal => {}
        ordering => return Ok(ordering),
    }

    let width = left_frac.len().max(right_frac.len());
    let mut left_frac = left_frac;
    let mut right_frac = right_frac;
    left_frac.extend(std::iter::repeat('0').take(width - left_frac.len()));
    right_frac.extend(std::iter::repeat('0').take(width - right_frac.len()));
    Ok(left_frac.cmp(&right_frac))
}

fn decimal_le(left: &NumberText, right: &NumberText) -> Result<bool> {
    Ok(compare_nonnegative_decimals(left, right)? != Ordering::Greater)
}

fn dot(u: (Interval, Interval), v: (Interval, Interval)) -> Interval {
    u.0 * v.0 + u.1 * v.1
}

fn pair_margin(left: IntervalSquare, right: IntervalSquare) -> Interval {
    let half = interval_from_decimal("0.5").expect("0.5 is a valid interval");
    let left_axes = left.axes();
    let right_axes = right.axes();
    let delta = (right.x - left.x, right.y - left.y);
    let axes = [left_axes[0], left_axes[1], right_axes[0], right_axes[1]];
    let mut best: Option<Interval> = None;

    for axis in axes {
        let projected_distance = dot(delta, axis).abs();
        let left_radius = half * (dot(left_axes[0], axis).abs() + dot(left_axes[1], axis).abs());
        let right_radius = half * (dot(right_axes[0], axis).abs() + dot(right_axes[1], axis).abs());
        let margin = projected_distance - left_radius - right_radius;
        if best.map_or(true, |current| margin.inf() > current.inf()) {
            best = Some(margin);
        }
    }

    best.expect("there is at least one separating-axis candidate")
}

fn containment_margins(square: IntervalSquare, a: Interval, b: Interval) -> [Interval; 4] {
    let half = interval_from_decimal("0.5").expect("0.5 is a valid interval");
    let axes = square.axes();
    let x_extent = half * (axes[0].0.abs() + axes[1].0.abs());
    let y_extent = half * (axes[0].1.abs() + axes[1].1.abs());

    [
        square.x - x_extent,
        a - square.x - x_extent,
        square.y - y_extent,
        b - square.y - y_extent,
    ]
}

fn certify(args: &Args, witness: WitnessText) -> Result<Certificate> {
    if witness.n != witness.squares.len() {
        bail!(
            "witness declares n={} but contains {} squares",
            witness.n,
            witness.squares.len()
        );
    }

    let zero_text = NumberText("0".to_string());
    let a_interval = witness.a.interval()?;
    let b_interval = witness.b.interval()?;
    let mut min_containment_margin_lower = if args.contained { f64::INFINITY } else { 0.0 };
    let mut squares = Vec::with_capacity(witness.squares.len());

    for (index, square) in witness.squares.iter().enumerate() {
        let certified_square = IntervalSquare {
            x: square.x.interval()?,
            y: square.y.interval()?,
            theta: square.theta.interval()?,
        };
        if !decimal_le(&zero_text, &square.x)? || !decimal_le(&square.x, &witness.a)? {
            bail!("square {index} has x-coordinate outside [0,a]");
        }
        if !decimal_le(&zero_text, &square.y)? || !decimal_le(&square.y, &witness.b)? {
            bail!("square {index} has y-coordinate outside [0,b]");
        }
        if args.contained {
            for margin in containment_margins(certified_square, a_interval, b_interval) {
                min_containment_margin_lower = min_containment_margin_lower.min(margin.inf());
                if margin.inf() <= 0.0 {
                    bail!(
                        "square {index} is not certified contained; containment margin interval is {}",
                        margin
                    );
                }
            }
        }
        squares.push(certified_square);
    }

    let mut min_margin_lower = f64::INFINITY;
    let mut pair_count = 0;
    for i in 0..squares.len() {
        for j in (i + 1)..squares.len() {
            pair_count += 1;
            let margin = pair_margin(squares[i], squares[j]);
            min_margin_lower = min_margin_lower.min(margin.inf());
            if margin.inf() <= 0.0 {
                bail!(
                    "squares {i} and {j} are not certified disjoint; best margin interval is {}",
                    margin
                );
            }
        }
    }

    Ok(Certificate {
        witness: args.witness.display().to_string(),
        method: if args.contained {
            "contained_interval_sat_inari"
        } else {
            "interval_sat_inari"
        }
        .to_string(),
        valid: true,
        contained: args.contained,
        scale: args.scale,
        a: witness.a.0.clone(),
        b: witness.b.0.clone(),
        a_index: grid_index(&witness.a, args.scale, "a")?,
        b_index: grid_index(&witness.b, args.scale, "b")?,
        n: witness.n,
        source: witness.source,
        square_count: squares.len(),
        pair_count,
        min_margin_lower,
        min_containment_margin_lower: args.contained.then_some(min_containment_margin_lower),
    })
}

fn write_certificate(path: &Path, certificate: &Certificate) -> Result<()> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)
            .with_context(|| format!("failed to create {}", parent.display()))?;
    }
    let json = serde_json::to_string_pretty(certificate)?;
    fs::write(path, json).with_context(|| format!("failed to write {}", path.display()))?;
    Ok(())
}

fn run() -> Result<()> {
    let args = Args::parse();
    let witness = read_witness(&args.witness)?;
    let certificate = certify(&args, witness)?;
    println!(
        "certified {} squares in {} with min interval margin lower bound {:.12}",
        certificate.n,
        args.witness.display(),
        certificate.min_margin_lower
    );
    if let Some(margin) = certificate.min_containment_margin_lower {
        println!("min interval containment margin lower bound {margin:.12}");
    }

    if let Some(path) = &args.cert_out {
        write_certificate(path, &certificate)?;
        println!("wrote {}", path.display());
    }

    Ok(())
}

fn main() -> Result<()> {
    run()
}
