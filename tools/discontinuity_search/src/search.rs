//! f64 simulated-annealing search for unit-square packings.
//!
//! Copied from `tools/packing_search/src/main.rs` and adapted to take a plain
//! [`SearchParams`] struct instead of a `clap` `Args`, so the tracer can call it
//! directly with per-probe deadlines.

use std::collections::HashMap;
use std::time::{Duration, Instant};

use rand::{Rng, SeedableRng};
use rand_xoshiro::Xoshiro256PlusPlus;

use crate::geometry::{
    clamp_contained, containment_margin, random_square, score, wrap_theta, Square,
};

/// Parameters for one annealing search of `n` squares in `[0, a] x [0, b]`.
#[derive(Clone, Copy, Debug)]
pub struct SearchParams {
    pub a: f64,
    pub b: f64,
    pub n: usize,
    pub seconds: f64,
    pub seed: u64,
    pub d_max: i32,
    pub trials: usize,
    pub contained: bool,
    /// Minimum margin the search should achieve (see [`crate::geometry::score`]).
    pub margin_target: f64,
}

/// A candidate placement together with a short provenance string.
#[derive(Clone, Debug)]
pub struct Arrangement {
    pub squares: Vec<Square>,
    pub source: String,
}

#[derive(Clone, Debug)]
pub struct LatticeCandidate {
    pub squares: Vec<Square>,
    pub count: usize,
    pub d: i32,
    pub p: i32,
    pub q: i32,
}

fn lattice_key(p: i32, q: i32, d: i32, x: i32, y: i32) -> (i32, i32) {
    ((p * x + q * y).rem_euclid(d), (-q * x + p * y).rem_euclid(d))
}

/// The densest seed packing across all construction families: the rotated
/// lattice/axis grid plus the explicit construction generators.  Used to seed
/// annealing, so it need not certify as-is.  (Construction families are only
/// generated for the centers-in-rectangle problem; for contained packings the
/// lattice seed is used, which already handles containment.)
pub fn best_seed(params: &SearchParams) -> LatticeCandidate {
    let lattice = best_lattice_candidate(params);
    if params.contained {
        return lattice;
    }
    let construction = crate::constructions::best_construction_seed(params.a, params.b);
    if construction.len() > lattice.count {
        LatticeCandidate {
            count: construction.len(),
            squares: construction,
            d: 0,
            p: 0,
            q: 0,
        }
    } else {
        lattice
    }
}

/// The best exact rotated-lattice seed achievable within `d_max`.
pub fn best_lattice_candidate(params: &SearchParams) -> LatticeCandidate {
    let mut best = LatticeCandidate {
        squares: Vec::new(),
        count: 0,
        d: 1,
        p: 1,
        q: 0,
    };

    let limit = (params.d_max as f64).sqrt().floor() as i32;
    for p in 0..=limit {
        for q in 0..=limit {
            if p == 0 && q == 0 {
                continue;
            }
            let d = p * p + q * q;
            if d > params.d_max {
                continue;
            }

            let root = (d as f64).sqrt();
            let m = (params.a * root).floor() as i32;
            let n = (params.b * root).floor() as i32;
            let mut cosets: HashMap<(i32, i32), Vec<(i32, i32)>> = HashMap::new();
            for x in 0..=m {
                for y in 0..=n {
                    cosets
                        .entry(lattice_key(p, q, d, x, y))
                        .or_default()
                        .push((x, y));
                }
            }

            if let Some(points) = cosets.values().max_by_key(|points| points.len()) {
                let theta = (q as f64).atan2(p as f64);
                let mut squares: Vec<_> = points
                    .iter()
                    .map(|&(x, y)| Square {
                        x: (x as f64) / root,
                        y: (y as f64) / root,
                        theta,
                    })
                    .collect();
                if params.contained {
                    squares.retain(|square| {
                        containment_margin(*square, params.a, params.b) >= -1.0e-12
                    });
                }
                if squares.len() > best.count {
                    best = LatticeCandidate {
                        count: squares.len(),
                        squares,
                        d,
                        p,
                        q,
                    };
                }
            }
        }
    }

    best
}

/// Build the starting arrangement: an axis-parallel grid prefix when contained,
/// then the lattice seed, padded with random squares.
pub fn initial_arrangement(
    params: &SearchParams,
    rng: &mut impl Rng,
    lattice: &LatticeCandidate,
) -> Arrangement {
    let mut squares = Vec::with_capacity(params.n);
    if params.contained {
        let columns = params.a.floor().max(0.0) as usize;
        let rows = params.b.floor().max(0.0) as usize;
        for y in 0..rows {
            for x in 0..columns {
                if squares.len() >= params.n {
                    break;
                }
                squares.push(Square {
                    x: x as f64 + 0.5,
                    y: y as f64 + 0.5,
                    theta: 0.0,
                });
            }
        }
    }
    for square in lattice.squares.iter().take(params.n) {
        if squares.len() >= params.n {
            break;
        }
        squares.push(*square);
    }
    while squares.len() < params.n {
        squares.push(random_square(params.a, params.b, params.contained, rng));
    }

    Arrangement {
        squares,
        source: format!(
            "lattice_seed:D={},w=({},{}),seed_count={}",
            lattice.d,
            lattice.p,
            lattice.q,
            lattice.count.min(params.n)
        ),
    }
}

/// Anneal toward a valid packing, returning as soon as a numerically valid
/// arrangement is found (or the best seen when the budget expires).  An optional
/// `initial_witness` seeds the first trial for continuation along a curve.
pub fn anneal(
    params: &SearchParams,
    lattice: &LatticeCandidate,
    initial_witness: Option<Arrangement>,
) -> Arrangement {
    let deadline = Instant::now() + Duration::from_secs_f64(params.seconds);
    let mut rng = Xoshiro256PlusPlus::seed_from_u64(params.seed);
    let has_initial_witness = initial_witness.is_some();
    let mut global_best =
        initial_witness.unwrap_or_else(|| initial_arrangement(params, &mut rng, lattice));
    let mut global_score = score(
        &global_best.squares,
        params.a,
        params.b,
        params.contained,
        params.margin_target,
    );
    let mut trial = 0_usize;

    while trial < params.trials && Instant::now() < deadline {
        let mut current = if trial == 0 {
            global_best.clone()
        } else if trial == 1 && has_initial_witness {
            initial_arrangement(params, &mut rng, lattice)
        } else {
            Arrangement {
                squares: (0..params.n)
                    .map(|_| random_square(params.a, params.b, params.contained, &mut rng))
                    .collect(),
                source: format!("random_seed:trial={trial}"),
            }
        };
        let mut current_score = score(
            &current.squares,
            params.a,
            params.b,
            params.contained,
            params.margin_target,
        );
        let mut local_best = current.clone();
        let mut local_best_score = current_score;
        let mut iter = 0_usize;

        while Instant::now() < deadline {
            iter += 1;
            let progress = ((trial as f64) / (params.trials as f64)).min(1.0);
            let cooling = (1.0 - progress).max(0.05);
            let xy_step = 0.35 * cooling * params.a.max(params.b).max(1.0) + 0.002;
            let theta_step = 0.45 * cooling + 0.002;
            let temperature = 0.01 * cooling + 1.0e-6;

            let index = rng.gen_range(0..params.n);
            let old_square = current.squares[index];
            let mut new_square = old_square;
            new_square.x += rng.gen_range(-xy_step..=xy_step);
            new_square.y += rng.gen_range(-xy_step..=xy_step);
            new_square.theta =
                wrap_theta(new_square.theta + rng.gen_range(-theta_step..=theta_step));
            clamp_contained(&mut new_square, params.a, params.b, params.contained);
            current.squares[index] = new_square;

            let new_score = score(
                &current.squares,
                params.a,
                params.b,
                params.contained,
                params.margin_target,
            );
            let old_energy = current_score.energy();
            let new_energy = new_score.energy();
            let accept = new_energy <= old_energy
                || rng.gen::<f64>() < ((old_energy - new_energy) / temperature).exp();

            if accept {
                current_score = new_score;
                if new_energy < local_best_score.energy() {
                    local_best = current.clone();
                    local_best_score = new_score;
                }
            } else {
                current.squares[index] = old_square;
            }

            if local_best_score.is_valid() {
                local_best.source = format!("anneal:trial={trial},iterations={iter}");
                return local_best;
            }
        }

        if local_best_score.energy() < global_score.energy() {
            global_best = local_best;
            global_score = local_best_score;
        }
        trial += 1;
    }

    global_best.source = format!("anneal_best:{}", global_best.source);
    global_best
}
