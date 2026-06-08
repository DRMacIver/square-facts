#!/usr/bin/env python3
"""Summarise where a discontinuity-search log suggests the threshold is steepest.

The tool is not expected to *prove* discontinuities; it gathers evidence for
where they could be by tracing each ``T_k`` boundary in small (max-norm 0.01)
steps.  A genuine discontinuity, if one existed, would show up as a boundary
segment that stays near-vertical no matter how finely it is sampled.  This
script reads the per-``k`` ``chain.jsonl`` files in a log directory and reports:

* the steepest traced steps per ``k`` (largest local ``|db/da|`` slope between a
  point and the predecessor it was actually traced from), the near-vertical
  spots most worth scrutinising; and
* any candidate brackets already written to ``discontinuities.jsonl``.

Steepness is computed from each accepted point's recorded ``step_from``
predecessor (a genuine <=0.01 tracing step), not from sorting all points by
width -- the latter would conflate separate chains and an incomplete run's
sparse coverage with real near-vertical boundary.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path


def load_chain(path: Path) -> list[dict]:
    records = []
    for line in path.read_text().splitlines():
        line = line.strip()
        if not line:
            continue
        try:
            records.append(json.loads(line))
        except json.JSONDecodeError:
            continue
    return records


def steep_steps(records: list[dict]):
    """Steepness of each genuine tracing step, via its `step_from` predecessor.

    Returns (slope, a, b, da, db) for each non-seed accepted point.
    """
    segs = []
    for r in records:
        prev = r.get("step_from")
        if not isinstance(prev, dict):
            continue
        try:
            a, b = float(r["a"]), float(r["b"])
            da = abs(a - float(prev["a"]))
            db = abs(b - float(prev["b"]))
        except (KeyError, TypeError, ValueError):
            continue
        slope = db / da if da > 1e-12 else float("inf")
        segs.append((slope, a, b, da, db))
    return segs


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("log_dir", type=Path)
    p.add_argument("--top", type=int, default=10, help="steepest segments to show per k")
    p.add_argument("--max-norm", type=float, default=0.01)
    args = p.parse_args(argv)

    k_dirs = sorted(
        (d for d in args.log_dir.glob("k*") if (d / "chain.jsonl").exists()),
        key=lambda d: int(d.name[1:]) if d.name[1:].isdigit() else 0,
    )
    if not k_dirs:
        print(f"no per-k chain logs under {args.log_dir}")
        return 0

    for d in k_dirs:
        k = d.name[1:]
        records = load_chain(d / "chain.jsonl")
        if len(records) < 2:
            continue
        segs = steep_steps(records)
        segs.sort(key=lambda s: s[0], reverse=True)
        a_vals = [float(r["a"]) for r in records if "a" in r]
        print(
            f"k={k}: {len(records)} boundary points, a in "
            f"[{min(a_vals):.3f}, {max(a_vals):.3f}], {len(segs)} traced steps"
        )
        for slope, a, b, da, db in segs[: args.top]:
            slope_str = "inf" if slope == float("inf") else f"{slope:.1f}"
            print(
                f"    steepest |db/da|={slope_str:>6} at (a={a:.3f}, b={b:.3f})  "
                f"da={da:.4f} db={db:.4f}"
            )
        disc = d / "discontinuities.jsonl"
        if disc.exists():
            for line in disc.read_text().splitlines():
                line = line.strip()
                if not line:
                    continue
                try:
                    g = json.loads(line)
                except json.JSONDecodeError:
                    continue
                print(
                    f"    ** {g.get('verdict','?')}: a in "
                    f"[{min(g['below']['a'], g['across']['a']):.3f}, "
                    f"{max(g['below']['a'], g['across']['a']):.3f}] "
                    f"gap_a={g.get('gap_a')} gap_b={g.get('gap_b')}"
                )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
