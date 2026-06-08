//! Minimal reader for `atlas/bounds.csv`.
//!
//! The atlas stores, per `0.01`-grid cell `(a, b)` in `[0, 5]^2`, integer lower
//! and upper bounds on `N_max(a, b)`.  We use it only to seed the discontinuity
//! search: which widths have `T_k(a) <= 5`, and a starting bisection bracket for
//! the boundary height at each width.  The tool never writes the atlas back.

use std::collections::HashMap;
use std::fs;
use std::path::Path;

use anyhow::{bail, Context, Result};

/// Grid spacing of the atlas (also the max-norm step target).
pub const GRID_STEP: f64 = 0.01;

/// Parsed atlas grid of `N_max` lower/upper bounds.
pub struct Atlas {
    /// `lower[a_index][b_index]` lower bound on `N_max`.
    lower: Vec<Vec<i32>>,
    /// `upper[a_index][b_index]` upper bound on `N_max`.
    upper: Vec<Vec<i32>>,
    /// Number of `a` columns (and `b` rows; the grid is square).
    a_count: usize,
    b_count: usize,
}

/// Per-count apparent-jump magnitudes of the lower-bound boundary curve,
/// indexed by width column. Used to prioritise tracing the steepest
/// (most discontinuity-like) parts of each threshold first.
pub struct JumpTable {
    per_k: HashMap<usize, Vec<i32>>,
}

impl JumpTable {
    /// Apparent boundary jump (in grid cells) for count `k` at width `a`.
    pub fn jump(&self, k: usize, a: f64) -> i32 {
        match self.per_k.get(&k) {
            Some(column) => {
                let i = coord_to_index(a, column.len());
                column.get(i).copied().unwrap_or(0)
            }
            None => 0,
        }
    }

    /// Widths that are local maxima of the apparent jump for count `k`, at least
    /// `threshold` grid cells tall -- i.e. the apparent discontinuities to seed
    /// chains at.  Always returns at least the single largest jump if any
    /// positive jump exists.  Nearby peaks (within ~0.03) are de-duplicated.
    pub fn peak_widths(&self, k: usize, threshold: i32) -> Vec<f64> {
        let column = match self.per_k.get(&k) {
            Some(c) => c,
            None => return Vec::new(),
        };
        let n = column.len();
        let mut peaks: Vec<f64> = Vec::new();
        let mut argmax = (0usize, i32::MIN);
        for i in 0..n {
            let v = column[i];
            if v > argmax.1 {
                argmax = (i, v);
            }
            let left = if i > 0 { column[i - 1] } else { i32::MIN };
            let right = if i + 1 < n { column[i + 1] } else { i32::MIN };
            if v > 0 && v >= threshold && v >= left && v >= right {
                let a = i as f64 * GRID_STEP;
                if peaks.last().map_or(true, |&p| a - p > 0.03) {
                    peaks.push(a);
                }
            }
        }
        if peaks.is_empty() && argmax.1 > 0 {
            peaks.push(argmax.0 as f64 * GRID_STEP);
        }
        peaks
    }
}

/// A bisection bracket `(b_lo, b_hi)` for the boundary height at a width:
/// `b_lo` is a believed-infeasible height (`< T_k`), `b_hi` a feasible-ish
/// height (`>= T_k`), so `T_k(a)` lies in `(b_lo, b_hi]`.
#[derive(Clone, Copy, Debug)]
pub struct Bracket {
    pub lo: f64,
    pub hi: f64,
}

fn index_to_coord(index: usize) -> f64 {
    (index as f64) * GRID_STEP
}

/// Round a coordinate to the nearest atlas grid index, clamped to range.
pub fn coord_to_index(value: f64, count: usize) -> usize {
    let raw = (value / GRID_STEP).round();
    if raw < 0.0 {
        0
    } else if raw as usize >= count {
        count - 1
    } else {
        raw as usize
    }
}

impl Atlas {
    pub fn load(path: &Path) -> Result<Atlas> {
        let text = fs::read_to_string(path)
            .with_context(|| format!("failed to read atlas {}", path.display()))?;
        let mut rows: Vec<(usize, usize, i32, i32)> = Vec::new();
        let mut max_a = 0usize;
        let mut max_b = 0usize;
        for (line_no, line) in text.lines().enumerate() {
            if line_no == 0 {
                // header: a,b,a_index,b_index,lower,upper,gap,lower_source,upper_source
                continue;
            }
            if line.trim().is_empty() {
                continue;
            }
            let fields: Vec<&str> = line.split(',').collect();
            if fields.len() < 6 {
                bail!("atlas line {} has too few fields: {line}", line_no + 1);
            }
            let a_index: usize = fields[2]
                .parse()
                .with_context(|| format!("bad a_index on line {}", line_no + 1))?;
            let b_index: usize = fields[3]
                .parse()
                .with_context(|| format!("bad b_index on line {}", line_no + 1))?;
            let lower: i32 = fields[4]
                .parse()
                .with_context(|| format!("bad lower on line {}", line_no + 1))?;
            let upper: i32 = fields[5]
                .parse()
                .with_context(|| format!("bad upper on line {}", line_no + 1))?;
            max_a = max_a.max(a_index);
            max_b = max_b.max(b_index);
            rows.push((a_index, b_index, lower, upper));
        }
        if rows.is_empty() {
            bail!("atlas {} contained no data rows", path.display());
        }
        let a_count = max_a + 1;
        let b_count = max_b + 1;
        let mut lower = vec![vec![0i32; b_count]; a_count];
        let mut upper = vec![vec![i32::MAX; b_count]; a_count];
        for (a_index, b_index, lo, hi) in rows {
            lower[a_index][b_index] = lo;
            upper[a_index][b_index] = hi;
        }
        Ok(Atlas {
            lower,
            upper,
            a_count,
            b_count,
        })
    }

    pub fn max_a(&self) -> f64 {
        index_to_coord(self.a_count - 1)
    }

    pub fn max_b(&self) -> f64 {
        index_to_coord(self.b_count - 1)
    }

    /// Largest lower bound recorded anywhere in the grid.
    pub fn max_lower(&self) -> i32 {
        self.lower
            .iter()
            .flat_map(|row| row.iter())
            .copied()
            .max()
            .unwrap_or(0)
    }

    /// Largest finite upper bound recorded anywhere in the grid.
    pub fn max_upper(&self) -> i32 {
        self.upper
            .iter()
            .flat_map(|row| row.iter())
            .copied()
            .filter(|&u| u != i32::MAX)
            .max()
            .unwrap_or(0)
    }

    /// Atlas lower bound at the grid cell nearest `(a, b)`.
    pub fn lower_at(&self, a: f64, b: f64) -> i32 {
        let i = coord_to_index(a, self.a_count);
        let j = coord_to_index(b, self.b_count);
        self.lower[i][j]
    }

    /// Width indices that have at least one cell where count `k` is unresolved
    /// (`lower < k <= upper`) -- the only widths where tracing `T_k` can find a
    /// new lower bound or a discontinuity.
    pub fn unresolved_widths(&self, k: i32) -> Vec<usize> {
        (0..self.a_count)
            .filter(|&i| (0..self.b_count).any(|j| self.lower[i][j] < k && self.upper[i][j] >= k))
            .collect()
    }

    /// Counts that are unresolved somewhere in the grid (so worth tracing).
    pub fn unresolved_counts(&self) -> Vec<i32> {
        (1..=self.max_upper())
            .filter(|&k| !self.unresolved_widths(k).is_empty())
            .collect()
    }

    /// Smallest `b` index at width `a_index` with `lower >= k`, if any (so `k`
    /// squares are recorded feasible there at height `<= 5`).
    fn first_feasible_b_index(&self, k: i32, a_index: usize) -> Option<usize> {
        self.lower[a_index].iter().position(|&v| v >= k)
    }

    /// The set of width indices where `T_k(a) <= 5`, i.e. some `b <= 5` records
    /// `lower >= k`.  (Retained for tests / reference; the search now seeds from
    /// [`Atlas::unresolved_widths`].)
    #[allow(dead_code)]
    pub fn feasible_widths(&self, k: i32) -> Vec<usize> {
        (0..self.a_count)
            .filter(|&a_index| self.first_feasible_b_index(k, a_index).is_some())
            .collect()
    }

    /// All counts `k` (from 1 up) that have at least one feasible width.
    #[allow(dead_code)]
    pub fn feasible_counts(&self) -> Vec<i32> {
        let max_k = self.max_lower();
        (1..=max_k)
            .filter(|&k| (0..self.a_count).any(|a| self.first_feasible_b_index(k, a).is_some()))
            .collect()
    }

    /// Bisection bracket for the boundary height of count `k` at the grid
    /// width nearest `a`.  Returns `None` when the width is not feasible at
    /// height `<= 5`.
    pub fn bracket_for_width(&self, k: i32, a: f64) -> Option<Bracket> {
        let a_index = coord_to_index(a, self.a_count);
        let hi_index = self.first_feasible_b_index(k, a_index)?;
        let hi = index_to_coord(hi_index);
        // Largest b strictly below hi with a recorded upper bound < k (so k
        // squares are recorded infeasible there).  Falls back to 0.
        let mut lo = 0.0;
        for b_index in (0..hi_index).rev() {
            if self.upper[a_index][b_index] < k {
                lo = index_to_coord(b_index);
                break;
            }
        }
        Some(Bracket { lo, hi })
    }

    /// Build per-count tables of the *apparent jump* in the lower-bound
    /// boundary curve: for each width column, how far (in grid cells) the
    /// boundary height `min{ j : lower >= k }` moves to its neighbouring column.
    /// Large values mark the near-vertical steps in `T_k` that look like
    /// discontinuities -- the cells this search most wants to investigate first.
    pub fn jump_table(&self, counts: &[usize]) -> JumpTable {
        let mut per_k: HashMap<usize, Vec<i32>> = HashMap::new();
        for &k in counts {
            let ki = k as i32;
            // Boundary height index per column (i64::MAX where k is infeasible
            // at height <= 5).
            let mut boundary: Vec<i64> = vec![i64::MAX; self.a_count];
            for (i, row) in self.lower.iter().enumerate() {
                if let Some(j) = row.iter().position(|&v| v >= ki) {
                    boundary[i] = j as i64;
                }
            }
            let mut jumps = vec![0i32; self.a_count];
            for i in 0..self.a_count {
                if boundary[i] == i64::MAX {
                    continue;
                }
                let mut m = 0i64;
                if i > 0 && boundary[i - 1] != i64::MAX {
                    m = m.max((boundary[i] - boundary[i - 1]).abs());
                }
                if i + 1 < self.a_count && boundary[i + 1] != i64::MAX {
                    m = m.max((boundary[i] - boundary[i + 1]).abs());
                }
                jumps[i] = m as i32;
            }
            per_k.insert(k, jumps);
        }
        JumpTable { per_k }
    }

    /// Bisection bracket for the boundary *width* of count `k` at the grid
    /// height nearest `b` (used by the `boundary_a_at_b` primitive).  `hi` is
    /// the smallest feasible width, `lo` a believed-infeasible smaller width.
    pub fn bracket_a_for_height(&self, k: i32, b: f64) -> Option<Bracket> {
        let b_index = coord_to_index(b, self.b_count);
        let hi_index = (0..self.a_count).find(|&a_index| self.lower[a_index][b_index] >= k)?;
        let hi = index_to_coord(hi_index);
        let mut lo = 0.0;
        for a_index in (0..hi_index).rev() {
            if self.upper[a_index][b_index] < k {
                lo = index_to_coord(a_index);
                break;
            }
        }
        Some(Bracket { lo, hi })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn write_tmp(label: &str, contents: &str) -> std::path::PathBuf {
        let path = std::env::temp_dir().join(format!(
            "disc_atlas_test_{}_{label}.csv",
            std::process::id()
        ));
        fs::write(&path, contents).unwrap();
        path
    }

    const SAMPLE: &str = "a,b,a_index,b_index,lower,upper,gap,lower_source,upper_source\n\
0.00,0.00,0,0,1,1,0,x,y\n\
0.00,0.01,0,1,2,2,0,x,y\n\
0.01,0.00,1,0,1,1,0,x,y\n\
0.01,0.01,1,1,1,2,1,x,y\n";

    #[test]
    fn feasible_widths_and_counts() {
        let path = write_tmp("counts", SAMPLE);
        let atlas = Atlas::load(&path).unwrap();
        let _ = fs::remove_file(&path);
        assert_eq!(atlas.max_lower(), 2);
        assert_eq!(atlas.feasible_counts(), vec![1, 2]);
        // Only the a_index=0 column reaches lower>=2 (at b_index=1).
        assert_eq!(atlas.feasible_widths(2), vec![0]);
        assert_eq!(atlas.feasible_widths(1), vec![0, 1]);
    }

    #[test]
    fn bracket_brackets_the_threshold() {
        let path = write_tmp("bracket", SAMPLE);
        let atlas = Atlas::load(&path).unwrap();
        let _ = fs::remove_file(&path);
        let br = atlas.bracket_for_width(2, 0.0).unwrap();
        assert!((br.hi - 0.01).abs() < 1e-12);
        assert!((br.lo - 0.0).abs() < 1e-12);
        assert!(atlas.bracket_for_width(2, 0.01).is_none());
    }
}
