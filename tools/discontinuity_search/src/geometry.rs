//! f64 geometry primitives for unit-square packings.
//!
//! Copied from `tools/packing_search/src/main.rs` and adapted to take explicit
//! `(a, b, contained)` arguments instead of a `clap` `Args` struct, so they can
//! be called from the tracer's inner loops without any CLI coupling.

use std::f64::consts::FRAC_PI_2;

use rand::Rng;
use serde::{Deserialize, Serialize};

/// A unit square described by the center `(x, y)` and orientation `theta`.
#[derive(Clone, Copy, Debug, Deserialize, Serialize)]
pub struct Square {
    pub x: f64,
    pub y: f64,
    pub theta: f64,
}

impl Square {
    /// The two orthonormal side-axis directions of the square.
    pub fn axes(self) -> [(f64, f64); 2] {
        let (s, c) = self.theta.sin_cos();
        [(c, s), (-s, c)]
    }
}

/// Aggregate disjointness / containment quality of an arrangement.
///
/// `min_pair_margin` / `min_containment_margin` are retained from the original
/// search struct for fidelity even though the tracer only reads the violation
/// fields and `energy()`/`is_valid()`.
#[allow(dead_code)]
#[derive(Clone, Copy, Debug)]
pub struct Score {
    pub min_pair_margin: f64,
    pub min_containment_margin: Option<f64>,
    pub max_overlap: f64,
    pub max_containment_violation: f64,
    pub sum_overlap_squared: f64,
    pub sum_containment_violation_squared: f64,
}

impl Score {
    /// Simulated-annealing energy: large penalty for the worst violation plus a
    /// smooth squared-violation term.
    pub fn energy(self) -> f64 {
        let max_violation = self.max_overlap.max(self.max_containment_violation);
        1000.0 * max_violation
            + self.sum_overlap_squared
            + self.sum_containment_violation_squared
    }

    /// Whether the arrangement is numerically valid (no overlap, no containment
    /// violation when contained).  This matches the threshold used by the
    /// original search tool.
    pub fn is_valid(self) -> bool {
        self.max_overlap <= 1.0e-9 && self.max_containment_violation <= 1.0e-9
    }
}

pub fn dot(u: (f64, f64), v: (f64, f64)) -> f64 {
    u.0 * v.0 + u.1 * v.1
}

/// Separating-axis margin between two squares: positive means interior-disjoint,
/// with the value being the slack on the best separating axis.
pub fn pair_margin(left: Square, right: Square) -> f64 {
    let left_axes = left.axes();
    let right_axes = right.axes();
    let delta = (right.x - left.x, right.y - left.y);
    let axes = [left_axes[0], left_axes[1], right_axes[0], right_axes[1]];
    let mut best = f64::NEG_INFINITY;

    for axis in axes {
        let projected_distance = dot(delta, axis).abs();
        let left_radius = 0.5 * (dot(left_axes[0], axis).abs() + dot(left_axes[1], axis).abs());
        let right_radius = 0.5 * (dot(right_axes[0], axis).abs() + dot(right_axes[1], axis).abs());
        best = best.max(projected_distance - left_radius - right_radius);
    }

    best
}

/// Signed distance of a square from the nearest violated containment constraint
/// of the rectangle `[0, a] x [0, b]`.  Positive means wholly contained.
pub fn containment_margin(square: Square, a: f64, b: f64) -> f64 {
    let (s, c) = square.theta.sin_cos();
    let radius = 0.5 * (s + c);
    (square.x - radius)
        .min(a - radius - square.x)
        .min(square.y - radius)
        .min(b - radius - square.y)
}

/// Score an arrangement against the rectangle `[0, a] x [0, b]`.  When
/// `contained` is true, containment of the whole rotated square is also scored.
///
/// `margin_target` is the minimum separating-axis / containment margin the
/// search should achieve: a margin below the target counts as a (soft)
/// violation, so the annealer is pushed away from merely-touching packings
/// (margin 0) toward arrangements with strictly positive margins that the
/// interval certifier can validate.  Pass `0.0` to recover the original
/// touching-allowed behaviour.
pub fn score(squares: &[Square], a: f64, b: f64, contained: bool, margin_target: f64) -> Score {
    let mut min_pair_margin = f64::INFINITY;
    let mut min_containment_margin = f64::INFINITY;
    let mut max_overlap = 0.0_f64;
    let mut max_containment_violation = 0.0_f64;
    let mut sum_overlap_squared = 0.0_f64;
    let mut sum_containment_violation_squared = 0.0_f64;
    for i in 0..squares.len() {
        for j in (i + 1)..squares.len() {
            let margin = pair_margin(squares[i], squares[j]);
            min_pair_margin = min_pair_margin.min(margin);
            let slack = margin - margin_target;
            if slack < 0.0 {
                let overlap = -slack;
                max_overlap = max_overlap.max(overlap);
                sum_overlap_squared += overlap * overlap;
            }
        }
    }
    if contained {
        for &square in squares {
            let margin = containment_margin(square, a, b);
            min_containment_margin = min_containment_margin.min(margin);
            let slack = margin - margin_target;
            if slack < 0.0 {
                let violation = -slack;
                max_containment_violation = max_containment_violation.max(violation);
                sum_containment_violation_squared += violation * violation;
            }
        }
    }
    Score {
        min_pair_margin,
        min_containment_margin: contained.then_some(min_containment_margin),
        max_overlap,
        max_containment_violation,
        sum_overlap_squared,
        sum_containment_violation_squared,
    }
}

/// Wrap an orientation into the fundamental domain `[0, pi/2)`.
pub fn wrap_theta(theta: f64) -> f64 {
    theta.rem_euclid(FRAC_PI_2)
}

/// Sample an orientation that keeps a contained square feasible in the narrower
/// side.  When `contained` is false (centers-in-rectangle mode), all
/// orientations are feasible.
pub fn random_feasible_theta(a: f64, b: f64, contained: bool, rng: &mut impl Rng) -> f64 {
    let min_side = a.min(b);
    if !contained || min_side >= 2.0_f64.sqrt() {
        return rng.gen_range(0.0..FRAC_PI_2);
    }
    let alpha = FRAC_PI_2 / 2.0 - (min_side / 2.0_f64.sqrt()).clamp(-1.0, 1.0).acos();
    if alpha <= 1.0e-15 {
        return 0.0;
    }
    if rng.gen::<bool>() {
        rng.gen_range(0.0..=alpha)
    } else {
        rng.gen_range((FRAC_PI_2 - alpha)..FRAC_PI_2)
    }
}

/// Clamp a square's center back into the feasible region for the rectangle.
pub fn clamp_contained(square: &mut Square, a: f64, b: f64, contained: bool) {
    if !contained {
        square.x = square.x.clamp(0.0, a);
        square.y = square.y.clamp(0.0, b);
        return;
    }
    let (s, c) = square.theta.sin_cos();
    let radius = 0.5 * (s + c);
    if 2.0 * radius <= a {
        square.x = square.x.clamp(radius, a - radius);
    } else {
        square.x = 0.5 * a;
    }
    if 2.0 * radius <= b {
        square.y = square.y.clamp(radius, b - radius);
    } else {
        square.y = 0.5 * b;
    }
}

/// Sample a feasible random square for the rectangle.
pub fn random_square(a: f64, b: f64, contained: bool, rng: &mut impl Rng) -> Square {
    let theta = random_feasible_theta(a, b, contained, rng);
    let (s, c) = theta.sin_cos();
    let radius = if contained { 0.5 * (s + c) } else { 0.0 };
    Square {
        x: rng.gen_range(radius..=(a - radius).max(radius)),
        y: rng.gen_range(radius..=(b - radius).max(radius)),
        theta,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pair_margin_sign_matches_disjointness() {
        let a = Square { x: 0.0, y: 0.0, theta: 0.0 };
        let far = Square { x: 1.5, y: 0.0, theta: 0.0 };
        let near = Square { x: 0.5, y: 0.0, theta: 0.0 };
        assert!(pair_margin(a, far) > 0.0);
        assert!(pair_margin(a, near) < 0.0);
    }

    #[test]
    fn containment_margin_for_centered_axis_square() {
        let sq = Square { x: 1.0, y: 1.0, theta: 0.0 };
        let m = containment_margin(sq, 2.0, 2.0);
        assert!((m - 0.5).abs() < 1e-12);
    }
}
