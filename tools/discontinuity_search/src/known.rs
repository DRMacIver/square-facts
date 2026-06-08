//! A store of already-known packings used to warm-start the search.
//!
//! Sources are ingested at startup: the committed witness directory and the
//! run's own log directory (so pointing at the same `--log-dir` resumes -- the
//! prior run's logged packings are reused instead of being rediscovered).  Each
//! candidate is **re-certified with interval arithmetic on load** as a cheap
//! sanity check; anything that fails is dropped.
//!
//! Only one packing is kept per `(count, width-cell)`, the one closest to the
//! boundary (smallest height), since that makes the best warm seed.  The
//! standard *construction* families that the atlas records but does not store as
//! witness files (sheared grids, corner-centre, chains, boundary stacks) are a
//! later phase; the rotated-lattice / axis family is already used directly as
//! the annealer's seed.

use std::collections::{BTreeMap, HashMap};
use std::fs;
use std::path::{Path, PathBuf};

use serde_json::Value;

use crate::cert;
use crate::geometry::Square;

pub struct KnownPackings {
    /// `per_k[k]`: width-cell index -> (a, b, squares) of the tightest known
    /// `k`-packing at that width.
    per_k: HashMap<usize, BTreeMap<i64, (f64, f64, Vec<Square>)>>,
    scale: f64,
    pub loaded: usize,
    pub dropped: usize,
}

fn squares_from(value: &Value) -> Option<Vec<Square>> {
    let array = value.get("squares")?.as_array()?;
    if array.is_empty() {
        return None;
    }
    let mut squares = Vec::with_capacity(array.len());
    for s in array {
        squares.push(Square {
            x: s.get("x")?.as_f64()?,
            y: s.get("y")?.as_f64()?,
            theta: s.get("theta")?.as_f64()?,
        });
    }
    Some(squares)
}

fn collect_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let entries = match fs::read_dir(dir) {
        Ok(e) => e,
        Err(_) => return,
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            collect_files(&path, out);
        } else if let Some(ext) = path.extension().and_then(|e| e.to_str()) {
            if ext == "json" || ext == "jsonl" {
                out.push(path);
            }
        }
    }
}

impl KnownPackings {
    pub fn new(scale: f64) -> KnownPackings {
        KnownPackings {
            per_k: HashMap::new(),
            scale,
            loaded: 0,
            dropped: 0,
        }
    }

    fn cell(&self, a: f64) -> i64 {
        (a * self.scale).round() as i64
    }

    /// Read every witness-shaped JSON/JSONL record under `dir`, keeping the
    /// tightest raw candidate per `(count, width-cell)` for the matching
    /// `contained` mode.  Records without a `squares` array (e.g. chain or
    /// discontinuity log lines) are ignored.
    fn collect_raw(
        &self,
        dir: &Path,
        contained: bool,
        raw: &mut HashMap<usize, BTreeMap<i64, (f64, f64, Vec<Square>)>>,
    ) {
        let mut files = Vec::new();
        collect_files(dir, &mut files);
        for path in files {
            let text = match fs::read_to_string(&path) {
                Ok(t) => t,
                Err(_) => continue,
            };
            let is_lines = path.extension().and_then(|e| e.to_str()) == Some("jsonl");
            let records: Vec<Value> = if is_lines {
                text.lines()
                    .filter(|l| !l.trim().is_empty())
                    .filter_map(|l| serde_json::from_str(l).ok())
                    .collect()
            } else {
                serde_json::from_str(&text).ok().into_iter().collect()
            };
            for record in records {
                let (Some(a), Some(b), Some(n)) = (
                    record.get("a").and_then(Value::as_f64),
                    record.get("b").and_then(Value::as_f64),
                    record.get("n").and_then(Value::as_u64),
                ) else {
                    continue;
                };
                let record_contained = record
                    .get("contained")
                    .and_then(Value::as_bool)
                    .unwrap_or(false);
                if record_contained != contained {
                    continue;
                }
                let Some(squares) = squares_from(&record) else {
                    continue;
                };
                if squares.len() != n as usize {
                    continue;
                }
                let bucket = self.cell(a);
                let entry = raw.entry(n as usize).or_default();
                match entry.get(&bucket) {
                    Some((_, existing_b, _)) if *existing_b <= b => {}
                    _ => {
                        entry.insert(bucket, (a, b, squares));
                    }
                }
            }
        }
    }

    /// Ingest every source directory, then re-certify the surviving candidates
    /// and keep the valid ones.
    pub fn ingest(&mut self, dirs: &[PathBuf], contained: bool) {
        let mut raw: HashMap<usize, BTreeMap<i64, (f64, f64, Vec<Square>)>> = HashMap::new();
        for dir in dirs {
            self.collect_raw(dir, contained, &mut raw);
        }
        for (k, cells) in raw {
            for (bucket, (a, b, squares)) in cells {
                match cert::certify(&squares, a, b, contained) {
                    Ok(result) if result.valid && result.min_margin_lower > 0.0 => {
                        self.per_k
                            .entry(k)
                            .or_default()
                            .insert(bucket, (a, b, squares));
                        self.loaded += 1;
                    }
                    Ok(_) => self.dropped += 1,
                    Err(_) => self.dropped += 1,
                }
            }
        }
    }

    /// The known `k`-packing whose width is closest to `a`, if any.
    pub fn nearest(&self, k: usize, a: f64) -> Option<&[Square]> {
        let cells = self.per_k.get(&k)?;
        let target = self.cell(a);
        let below = cells.range(..=target).next_back();
        let above = cells.range(target..).next();
        let pick = match (below, above) {
            (Some(lo), Some(hi)) => {
                if (target - lo.0).abs() <= (hi.0 - target).abs() {
                    lo
                } else {
                    hi
                }
            }
            (Some(lo), None) => lo,
            (None, Some(hi)) => hi,
            (None, None) => return None,
        };
        Some(&pick.1 .2)
    }
}
