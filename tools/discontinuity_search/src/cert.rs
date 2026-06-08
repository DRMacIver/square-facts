//! In-process interval-arithmetic certification of a packing.
//!
//! Copied from `tools/packing_search/src/bin/certify-packing.rs`, with the
//! `1/scale` grid requirement (`grid_index`) and the file I/O removed.  Boundary
//! points found by the tracer are off-grid by design, so the only requirements
//! kept are the rigorous ones: every pairwise separating-axis margin must have a
//! strictly positive lower bound, every center must satisfy `0 <= x <= a`,
//! `0 <= y <= b`, and (when contained) the whole rotated square must lie inside.
//!
//! The object that is certified is the arrangement at the *exact decimal*
//! coordinates returned in [`CertResult::squares`].  Those decimals are written
//! verbatim into the witness JSON, so the existing `certify-packing` tool
//! re-certifies the same arrangement bit-for-bit.

use anyhow::{bail, Context, Result};
use inari::Interval;
use std::cmp::Ordering;

use crate::geometry::Square;

/// Decimal-string coordinates of one square (exact text, as logged).
#[derive(Clone, Debug)]
pub struct DecimalSquare {
    pub x: String,
    pub y: String,
    pub theta: String,
}

/// Outcome of certifying an arrangement.
#[derive(Clone, Debug)]
pub struct CertResult {
    pub valid: bool,
    pub min_margin_lower: f64,
    pub min_containment_margin_lower: Option<f64>,
    pub pair_count: usize,
    /// The exact decimal coordinates that were certified (to be logged).
    pub squares: Vec<DecimalSquare>,
    pub a: String,
    pub b: String,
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

fn interval_from_decimal(text: &str) -> Result<Interval> {
    format!("[{text}, {text}]")
        .parse::<Interval>()
        .with_context(|| format!("failed to parse decimal interval for {text}"))
}

/// Format an f64 as a nonnegative decimal string with no exponent, suitable for
/// the exact-decimal comparison helpers below.  Tiny negatives from rounding are
/// clamped to zero.
pub fn f64_to_decimal(value: f64) -> String {
    let value = if value.is_finite() { value } else { 0.0 };
    let value = if value < 0.0 { 0.0 } else { value };
    // Rust's f64 Display is shortest round-trip and never uses exponent
    // notation, which is exactly what the decimal comparison helpers expect.
    format!("{value}")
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

fn compare_nonnegative_decimals(left: &str, right: &str) -> Result<Ordering> {
    let (left_whole, left_frac) = split_decimal(left)?;
    let (right_whole, right_frac) = split_decimal(right)?;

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

fn decimal_le(left: &str, right: &str) -> Result<bool> {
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

/// Certify a packing of f64 squares in `[0, a] x [0, b]` using interval
/// arithmetic.  Returns the certificate summary and the exact decimal
/// coordinates that were certified.  `valid` is true iff every pairwise margin
/// and (when `contained`) every containment margin has a strictly positive
/// interval lower bound, and every center lies within the rectangle.
///
/// Unlike the original tool this never bails on a failed disjointness check; it
/// reports `valid = false` instead, because the tracer's bisection treats
/// non-certification as "infeasible at this height" rather than an error.
pub fn certify(squares: &[Square], a: f64, b: f64, contained: bool) -> Result<CertResult> {
    let a_text = f64_to_decimal(a);
    let b_text = f64_to_decimal(b);
    let a_interval = interval_from_decimal(&a_text)?;
    let b_interval = interval_from_decimal(&b_text)?;

    let mut decimals = Vec::with_capacity(squares.len());
    let mut interval_squares = Vec::with_capacity(squares.len());
    let mut min_containment_margin_lower = if contained { f64::INFINITY } else { 0.0 };
    let mut valid = true;

    for square in squares {
        let x_text = f64_to_decimal(square.x);
        let y_text = f64_to_decimal(square.y);
        let theta_text = f64_to_decimal(square.theta);

        // Centers must lie within the rectangle (exact decimal comparison).
        if !decimal_le("0", &x_text)? || !decimal_le(&x_text, &a_text)? {
            valid = false;
        }
        if !decimal_le("0", &y_text)? || !decimal_le(&y_text, &b_text)? {
            valid = false;
        }

        let interval_square = IntervalSquare {
            x: interval_from_decimal(&x_text)?,
            y: interval_from_decimal(&y_text)?,
            theta: interval_from_decimal(&theta_text)?,
        };
        if contained {
            for margin in containment_margins(interval_square, a_interval, b_interval) {
                min_containment_margin_lower = min_containment_margin_lower.min(margin.inf());
                if margin.inf() <= 0.0 {
                    valid = false;
                }
            }
        }
        interval_squares.push(interval_square);
        decimals.push(DecimalSquare {
            x: x_text,
            y: y_text,
            theta: theta_text,
        });
    }

    let mut min_margin_lower = f64::INFINITY;
    let mut pair_count = 0;
    for i in 0..interval_squares.len() {
        for j in (i + 1)..interval_squares.len() {
            pair_count += 1;
            let margin = pair_margin(interval_squares[i], interval_squares[j]);
            min_margin_lower = min_margin_lower.min(margin.inf());
            if margin.inf() <= 0.0 {
                valid = false;
            }
        }
    }
    if interval_squares.len() < 2 {
        // A single square (or none) is trivially interior-disjoint.
        min_margin_lower = min_margin_lower.min(f64::INFINITY);
    }

    Ok(CertResult {
        valid,
        min_margin_lower,
        min_containment_margin_lower: contained.then_some(min_containment_margin_lower),
        pair_count,
        squares: decimals,
        a: a_text,
        b: b_text,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::geometry::Square;

    #[test]
    fn offgrid_disjoint_pair_certifies() {
        // Centers 1.2345678 apart (off the 0.01 grid): axis-parallel unit
        // squares are interior-disjoint, and the old grid requirement is gone.
        let squares = vec![
            Square { x: 0.0, y: 0.0, theta: 0.0 },
            Square { x: 1.2345678, y: 0.0, theta: 0.0 },
        ];
        let r = certify(&squares, 1.2345678, 0.0, false).unwrap();
        assert!(r.valid, "min_margin_lower={}", r.min_margin_lower);
        assert!(r.min_margin_lower > 0.0);
    }

    #[test]
    fn overlapping_pair_rejected() {
        let squares = vec![
            Square { x: 0.0, y: 0.0, theta: 0.0 },
            Square { x: 0.5, y: 0.0, theta: 0.0 },
        ];
        let r = certify(&squares, 0.5, 0.0, false).unwrap();
        assert!(!r.valid);
    }

    #[test]
    fn center_outside_rectangle_rejected() {
        let squares = vec![Square { x: 2.0, y: 0.0, theta: 0.0 }];
        let r = certify(&squares, 1.0, 1.0, false).unwrap();
        assert!(!r.valid);
    }

    #[test]
    fn contained_square_has_positive_margins() {
        let squares = vec![Square { x: 1.0, y: 1.0, theta: 0.0 }];
        let r = certify(&squares, 2.0, 2.0, true).unwrap();
        assert!(r.valid);
        assert!(r.min_containment_margin_lower.unwrap() > 0.0);
    }
}
