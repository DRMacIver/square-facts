//! Explicit generators for the standard square-packing construction families
//! the atlas records (see `doc/chapters/lattice_constructions.tex`).
//!
//! Each generator returns the densest explicit packing of that family whose
//! centers fit in `[0,a] x [0,b]`, as `(x, y, theta)` squares sharing one
//! orientation.  These are used as *annealing seeds* (not as certified
//! witnesses), so touching / margin-0 constructions are fine: the search
//! polishes them to positive margin and the certifier validates afterwards.
//!
//! The rotated-lattice / axis-grid family lives in `search::best_lattice_candidate`;
//! this module adds the rest — rectangular sheared grids, the corner-centre
//! family (incl. tiled and half-tiled), the alternating 45-degree chain, the
//! two-column odd chain, and a one-level boundary-row stack.

use std::f64::consts::FRAC_PI_2;

use crate::geometry::Square;

const EPS: f64 = 1.0e-9;

fn theta_of(c: f64, s: f64) -> f64 {
    s.atan2(c)
}

/// Reflect a packing across `y = x` (centres `(x,y) -> (y,x)`, side angle
/// `theta -> pi/2 - theta`), turning a construction for `(b, a)` into one for
/// `(a, b)`.
fn transpose(squares: &[Square]) -> Vec<Square> {
    squares
        .iter()
        .map(|q| Square {
            x: q.y,
            y: q.x,
            theta: FRAC_PI_2 - q.theta,
        })
        .collect()
}

fn fits(squares: &[Square], a: f64, b: f64) -> bool {
    squares
        .iter()
        .all(|q| q.x >= -EPS && q.x <= a + EPS && q.y >= -EPS && q.y <= b + EPS)
}

/// Rectangular sheared grid (Prop. "Rectangular sheared grid"): rows step by the
/// square axis `u = (gamma, s)`, columns by `H = (1/s, 0)`.
fn sheared_grid(a: f64, b: f64) -> Vec<Square> {
    let mut best: Vec<Square> = Vec::new();
    let mut s = 0.02;
    while s <= 1.0 + EPS {
        let gamma = (1.0 - s * s).max(0.0).sqrt();
        let theta = theta_of(gamma, s);
        let r_max = ((b / s).floor() as i64 + 1).min(60);
        for r in 2..=r_max.max(2) {
            let height = (r as f64 - 1.0) * s;
            if height > b + EPS {
                break;
            }
            let room = a - (r as f64 - 1.0) * gamma;
            if room < -EPS {
                continue;
            }
            let q = (s * room + EPS).floor() as i64 + 1;
            if q < 2 {
                continue;
            }
            let count = (r * q) as usize;
            if count > best.len() {
                let mut squares = Vec::with_capacity(count);
                for k in 0..r {
                    for m in 0..q {
                        squares.push(Square {
                            x: (k as f64) * gamma + (m as f64) / s,
                            y: (k as f64) * s,
                            theta,
                        });
                    }
                }
                best = squares;
            }
        }
        s += 0.02;
    }
    best
}

/// Two-column odd chain (Prop. "Two-column odd chain"): `2r+1` squares in a
/// strip of width `w <= 1`, height `r/w`.
fn two_column_odd_chain(a: f64, b: f64) -> Vec<Square> {
    let w = a.min(1.0);
    if w <= EPS {
        return Vec::new();
    }
    let s = (1.0 - w * w).max(0.0).sqrt();
    let theta = theta_of(w, s);
    let r = (b * w + EPS).floor() as i64;
    if r < 1 {
        return Vec::new();
    }
    let mut squares = Vec::with_capacity((2 * r + 1) as usize);
    for k in 0..=r {
        squares.push(Square {
            x: 0.0,
            y: (k as f64) / w,
            theta,
        });
    }
    for k in 0..r {
        squares.push(Square {
            x: w,
            y: s + (k as f64) / w,
            theta,
        });
    }
    squares
}

/// Alternating 45-degree chain (Prop. "Alternating 45 chain").
fn alternating_45_chain(a: f64, b: f64) -> Vec<Square> {
    let w = a.min(1.0);
    if w < 0.0 {
        return Vec::new();
    }
    let tau = (1.0 / 2.0_f64.sqrt()).max(2.0_f64.sqrt() - w);
    if tau <= EPS {
        return Vec::new();
    }
    let n = (b / tau + EPS).floor() as i64 + 1;
    if n < 1 {
        return Vec::new();
    }
    let theta = std::f64::consts::FRAC_PI_4;
    let mut squares = Vec::with_capacity(n as usize);
    for k in 0..n {
        let x = if k % 2 == 0 { 0.0 } else { w };
        squares.push(Square {
            x,
            y: (k as f64) * tau,
            theta,
        });
    }
    squares
}

/// Tiled corner-centre construction (Prop. "Tiled corner-centre construction"),
/// which subsumes the five-square (`m=n=1`) case.
fn tiled_corner_center(a: f64, b: f64) -> Vec<Square> {
    let mut best: Vec<Square> = Vec::new();
    let m_max = a.floor() as i64;
    let n_max = b.floor() as i64;
    for m in 1..=m_max.max(0) {
        for n in 1..=n_max.max(0) {
            let mm = (m * m) as f64 / (a * a);
            let nn = (n * n) as f64 / (b * b);
            if mm + nn > 1.0 + EPS {
                continue;
            }
            let count = ((m + 1) * (n + 1) + m * n) as usize;
            if count <= best.len() {
                continue;
            }
            let big_a = a / m as f64;
            let big_b = b / n as f64;
            let c = 1.0 / big_a;
            let s = (1.0 - c * c).max(0.0).sqrt();
            let theta = theta_of(c, s);
            let mut squares = Vec::with_capacity(count);
            for r in 0..=m {
                for t in 0..=n {
                    squares.push(Square {
                        x: r as f64 * big_a,
                        y: t as f64 * big_b,
                        theta,
                    });
                }
            }
            for r in 0..m {
                for t in 0..n {
                    squares.push(Square {
                        x: (r as f64 + 0.5) * big_a,
                        y: (t as f64 + 0.5) * big_b,
                        theta,
                    });
                }
            }
            best = squares;
        }
    }
    best
}

/// Half-tiled corner-centre construction (Prop. "Half-tiled corner-centre").
fn half_tiled_corner_center(a: f64, b: f64) -> Vec<Square> {
    let mut best: Vec<Square> = Vec::new();
    let i_max = (2.0 * a).floor() as i64;
    let j_max = (2.0 * b).floor() as i64;
    for cap_i in 1..=i_max.max(0) {
        for cap_j in 1..=j_max.max(0) {
            let ii = (cap_i * cap_i) as f64 / (4.0 * a * a);
            let jj = (cap_j * cap_j) as f64 / (4.0 * b * b);
            if ii + jj > 1.0 + EPS {
                continue;
            }
            let e_i = cap_i / 2 + 1;
            let o_i = (cap_i + 1) / 2;
            let e_j = cap_j / 2 + 1;
            let o_j = (cap_j + 1) / 2;
            let count = (e_i * e_j + o_i * o_j) as usize;
            if count <= best.len() {
                continue;
            }
            let big_a = 2.0 * a / cap_i as f64;
            let big_b = 2.0 * b / cap_j as f64;
            let c = 1.0 / big_a;
            let s = (1.0 - c * c).max(0.0).sqrt();
            let theta = theta_of(c, s);
            let mut squares = Vec::with_capacity(count);
            for r in 0..=cap_i {
                for t in 0..=cap_j {
                    if r % 2 != t % 2 {
                        continue;
                    }
                    squares.push(Square {
                        x: r as f64 * big_a / 2.0,
                        y: t as f64 * big_b / 2.0,
                        theta,
                    });
                }
            }
            best = squares;
        }
    }
    best
}

/// Densest non-recursive construction packing fitting in `(a, b)`, trying both
/// orientations of the strip families.
fn core_seed(a: f64, b: f64) -> Vec<Square> {
    let mut best: Vec<Square> = Vec::new();
    let mut consider = |squares: Vec<Square>| {
        if squares.len() > best.len() && fits(&squares, a, b) {
            best = squares;
        }
    };
    consider(sheared_grid(a, b));
    consider(transpose(&sheared_grid(b, a)));
    consider(two_column_odd_chain(a, b));
    consider(transpose(&two_column_odd_chain(b, a)));
    consider(alternating_45_chain(a, b));
    consider(transpose(&alternating_45_chain(b, a)));
    consider(tiled_corner_center(a, b));
    consider(half_tiled_corner_center(a, b));
    best
}

/// Densest construction packing fitting in `(a, b)`, including a one-level
/// boundary-row stack (axis rows along one side plus the best inner
/// construction shifted clear of them).
pub fn best_construction_seed(a: f64, b: f64) -> Vec<Square> {
    let mut best = core_seed(a, b);

    // Stacked boundary lift: `r` axis rows along one side, plus the best inner
    // construction lifted by `r + eta` to clear them.  Built in a frame
    // `(fa, fb)`; when transposed the result is reflected back into `(a, b)`.
    let eta = (2.0_f64.sqrt() - 1.0) / 2.0;
    for &(fa, fb, transposed) in &[(a, b, false), (b, a, true)] {
        let columns = fa.floor() as i64; // bottom-row centers at x = 0..=columns
        let r_max = ((fb - eta).floor() as i64).min(8);
        for r in 1..=r_max.max(0) {
            let lift = r as f64 + eta;
            if lift > fb + EPS {
                break;
            }
            let mut squares = Vec::new();
            for row in 0..r {
                for col in 0..=columns {
                    squares.push(Square {
                        x: col as f64,
                        y: row as f64,
                        theta: 0.0,
                    });
                }
            }
            for inner in core_seed(fa, fb - lift) {
                squares.push(Square {
                    x: inner.x,
                    y: inner.y + lift,
                    theta: inner.theta,
                });
            }
            let squares = if transposed {
                transpose(&squares)
            } else {
                squares
            };
            if squares.len() > best.len() && fits(&squares, a, b) {
                best = squares;
            }
        }
    }
    best
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::geometry::pair_margin;

    #[test]
    fn constructions_are_disjoint_and_in_rect() {
        let mut a = 1.0;
        while a <= 3.0 + EPS {
            let mut b = 1.0;
            while b <= 3.0 + EPS {
                let squares = best_construction_seed(a, b);
                for q in &squares {
                    assert!(
                        q.x >= -1e-6 && q.x <= a + 1e-6 && q.y >= -1e-6 && q.y <= b + 1e-6,
                        "center ({},{}) out of [0,{}]x[0,{}]",
                        q.x,
                        q.y,
                        a,
                        b
                    );
                }
                for i in 0..squares.len() {
                    for j in (i + 1)..squares.len() {
                        let m = pair_margin(squares[i], squares[j]);
                        assert!(
                            m >= -1e-6,
                            "overlap at a={a}, b={b}, pair {i},{j}: margin {m}"
                        );
                    }
                }
                b += 0.5;
            }
            a += 0.5;
        }
    }

    #[test]
    fn sheared_grid_beats_axis_in_wide_short_strip() {
        // Axis grid in 3.0 x 0.8 gives (3+1)(0+1) = 4; a sheared/two-column
        // construction should do better.
        let squares = best_construction_seed(3.0, 0.8);
        assert!(squares.len() > 4, "only {} squares", squares.len());
    }
}
