//! Logging of certified packings, boundary chains, and candidate
//! discontinuities under `--log-dir`.
//!
//! Every certified packing (including bisection probes) is appended to a per-`k`
//! `packings.jsonl`, each line a full witness record.  Accepted boundary points
//! additionally get their own witness file (handy for spot-checking) and a line
//! in `chain.jsonl`.  Candidate discontinuities go to `discontinuities.jsonl`
//! with bracketing witness files.  All witness records use the exact decimal
//! coordinates that were interval-certified, so they re-certify bit-for-bit.

use std::collections::HashMap;
use std::fs::{self, File, OpenOptions};
use std::io::{BufWriter, Write};
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Mutex;

use anyhow::{Context, Result};
use serde_json::{json, Map, Number, Value};

use crate::cert::CertResult;
use crate::trace::{BoundaryPoint, GapInfo, PackingSink};

struct Inner {
    packings: HashMap<usize, BufWriter<File>>,
    chains: HashMap<usize, BufWriter<File>>,
    discontinuities: HashMap<usize, BufWriter<File>>,
}

pub struct Logger {
    root: PathBuf,
    contained: bool,
    inner: Mutex<Inner>,
    total_certs: AtomicU64,
    next_id: AtomicU64,
    disc_count: AtomicU64,
}

fn num(text: &str) -> Value {
    match text.parse::<Number>() {
        Ok(n) => Value::Number(n),
        Err(_) => json!(0),
    }
}

fn num_f64(value: f64) -> Value {
    Number::from_f64(value).map(Value::Number).unwrap_or(json!(0))
}

impl Logger {
    pub fn new(root: PathBuf, contained: bool) -> Result<Logger> {
        fs::create_dir_all(&root)
            .with_context(|| format!("failed to create log dir {}", root.display()))?;
        Ok(Logger {
            root,
            contained,
            inner: Mutex::new(Inner {
                packings: HashMap::new(),
                chains: HashMap::new(),
                discontinuities: HashMap::new(),
            }),
            total_certs: AtomicU64::new(0),
            next_id: AtomicU64::new(0),
            disc_count: AtomicU64::new(0),
        })
    }

    pub fn total_certs(&self) -> u64 {
        self.total_certs.load(Ordering::Relaxed)
    }

    pub fn discontinuities(&self) -> u64 {
        self.disc_count.load(Ordering::Relaxed)
    }

    fn k_dir(&self, k: usize) -> PathBuf {
        self.root.join(format!("k{k}"))
    }

    fn open_append(&self, path: PathBuf) -> Result<BufWriter<File>> {
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent)?;
        }
        let file = OpenOptions::new().create(true).append(true).open(&path)?;
        Ok(BufWriter::new(file))
    }

    /// Build a witness record (superset of the existing witness schema) from a
    /// certificate plus optional trace metadata.
    fn witness_value(&self, k: usize, cert: &CertResult, source: &str, trace: Value) -> Value {
        let squares: Vec<Value> = cert
            .squares
            .iter()
            .map(|s| {
                json!({
                    "x": num(&s.x),
                    "y": num(&s.y),
                    "theta": num(&s.theta),
                })
            })
            .collect();
        let mut cert_obj = Map::new();
        cert_obj.insert("method".into(), json!("interval_sat_inari_offgrid"));
        cert_obj.insert("valid".into(), json!(cert.valid));
        cert_obj.insert("min_margin_lower".into(), num_f64(cert.min_margin_lower));
        cert_obj.insert("pair_count".into(), json!(cert.pair_count));
        if let Some(m) = cert.min_containment_margin_lower {
            cert_obj.insert("min_containment_margin_lower".into(), num_f64(m));
        }
        json!({
            "a": num(&cert.a),
            "b": num(&cert.b),
            "n": k,
            "source": source,
            "contained": self.contained,
            "valid": cert.valid,
            "max_overlap": 0.0,
            "min_pair_margin": num_f64(cert.min_margin_lower),
            "max_containment_violation": 0.0,
            "squares": squares,
            "cert": Value::Object(cert_obj),
            "trace": trace,
        })
    }

    /// Write a standalone witness file; returns the path relative to the log
    /// root.
    fn write_witness_file(&self, k: usize, value: &Value, label: &str) -> Result<String> {
        let id = self.next_id.fetch_add(1, Ordering::Relaxed);
        let rel = format!("k{k}/witnesses/{label}-{id:08}.json");
        let path = self.root.join(&rel);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent)?;
        }
        fs::write(&path, serde_json::to_string_pretty(value)?)
            .with_context(|| format!("failed to write witness {}", path.display()))?;
        Ok(rel)
    }

    /// Record an accepted boundary point: standalone witness file + chain line.
    /// Returns the relative witness path.
    pub fn record_boundary(
        &self,
        k: usize,
        point: &BoundaryPoint,
        chain_id: u64,
        step_kind: &str,
        delta: f64,
        max_norm_to_prev: f64,
        step_from: Option<(f64, f64)>,
    ) -> Result<String> {
        let trace = json!({
            "k": k,
            "chain_id": chain_id,
            "step_kind": step_kind,
            "delta": delta,
            "role": "boundary",
        });
        let value = self.witness_value(k, &point.cert, "discontinuity:boundary", trace);
        let label = format!(
            "a{:.4}-b{:.4}-n{}",
            point.a, point.b, k
        )
        .replace('.', "p");
        let rel = self.write_witness_file(k, &value, &label)?;

        let mut line = Map::new();
        line.insert("a".into(), num_f64(point.a));
        line.insert("b".into(), num_f64(point.b));
        line.insert("k".into(), json!(k));
        line.insert("chain_id".into(), json!(chain_id));
        line.insert("witness".into(), json!(rel));
        line.insert(
            "cert_min_margin_lower".into(),
            num_f64(point.cert.min_margin_lower),
        );
        line.insert("step_kind".into(), json!(step_kind));
        line.insert("max_norm_to_prev".into(), num_f64(max_norm_to_prev));
        if let Some((fa, fb)) = step_from {
            line.insert("step_from".into(), json!({"a": fa, "b": fb}));
        }
        let line = Value::Object(line);

        let mut inner = self.inner.lock().unwrap();
        if !inner.chains.contains_key(&k) {
            let w = self.open_append(self.k_dir(k).join("chain.jsonl"))?;
            inner.chains.insert(k, w);
        }
        let w = inner.chains.get_mut(&k).unwrap();
        writeln!(w, "{line}")?;
        w.flush()?;
        Ok(rel)
    }

    /// Record a candidate discontinuity: bracketing witness files + a jsonl line.
    pub fn record_discontinuity(&self, gap: &GapInfo) -> Result<()> {
        let k = gap.k;
        let below_rel = {
            let v = self.witness_value(
                k,
                &gap.below.cert,
                "discontinuity:bracket_below",
                json!({"role": "bracket_below", "k": k}),
            );
            self.write_witness_file(k, &v, "gap-below")?
        };
        let across_rel = {
            let v = self.witness_value(
                k,
                &gap.across.cert,
                "discontinuity:bracket_across",
                json!({"role": "bracket_across", "k": k}),
            );
            self.write_witness_file(k, &v, "gap-across")?
        };

        let line = json!({
            "k": k,
            "verdict": gap.verdict,
            "below": {"a": gap.below.a, "b": gap.below.b, "witness": below_rel},
            "across": {"a": gap.across.a, "b": gap.across.b, "witness": across_rel},
            "gap_a": gap.gap_a,
            "gap_b": gap.gap_b,
            "step_floor": gap.step_floor,
            "cert_slack_est": gap.cert_slack_est,
            "max_norm_metric": "chebyshev",
            "shrink_a": gap.shrink_a.iter().map(|(d, g)| json!([d, g])).collect::<Vec<_>>(),
            "shrink_b": gap.shrink_b.iter().map(|(d, g)| json!([d, g])).collect::<Vec<_>>(),
        });

        let mut inner = self.inner.lock().unwrap();
        if !inner.discontinuities.contains_key(&k) {
            let w = self.open_append(self.k_dir(k).join("discontinuities.jsonl"))?;
            inner.discontinuities.insert(k, w);
        }
        let w = inner.discontinuities.get_mut(&k).unwrap();
        writeln!(w, "{line}")?;
        w.flush()?;
        drop(inner);

        self.disc_count.fetch_add(1, Ordering::Relaxed);
        let a_lo = gap.below.a.min(gap.across.a);
        let a_hi = gap.below.a.max(gap.across.a);
        println!(
            "  >>> k={k} {} a in [{a_lo:.4}, {a_hi:.4}] gap_a={:.4} gap_b={:.4} (witnesses {below_rel}, {across_rel})",
            gap.verdict, gap.gap_a, gap.gap_b
        );
        Ok(())
    }

    /// Write the periodic run status file.
    pub fn write_status(&self, status: &Value) -> Result<()> {
        let path = self.root.join("status.json");
        fs::write(&path, serde_json::to_string_pretty(status)?)
            .with_context(|| format!("failed to write {}", path.display()))?;
        Ok(())
    }

    /// Flush all open append writers.
    pub fn flush(&self) {
        let mut inner = self.inner.lock().unwrap();
        for w in inner.packings.values_mut() {
            let _ = w.flush();
        }
        for w in inner.chains.values_mut() {
            let _ = w.flush();
        }
        for w in inner.discontinuities.values_mut() {
            let _ = w.flush();
        }
    }
}

impl PackingSink for Logger {
    fn record_probe(&self, k: usize, cert: &CertResult) {
        self.total_certs.fetch_add(1, Ordering::Relaxed);
        let value = self.witness_value(k, cert, "discontinuity:probe", json!({"role": "probe"}));
        let line = value.to_string();
        let mut inner = self.inner.lock().unwrap();
        if !inner.packings.contains_key(&k) {
            match self.open_append(self.k_dir(k).join("packings.jsonl")) {
                Ok(w) => {
                    inner.packings.insert(k, w);
                }
                Err(_) => return,
            }
        }
        if let Some(w) = inner.packings.get_mut(&k) {
            let _ = writeln!(w, "{line}");
        }
    }
}
