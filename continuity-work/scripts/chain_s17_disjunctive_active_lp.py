#!/usr/bin/env python3
"""Chain disjunctive-active LP escape steps for S17 near-miss witnesses.

The existing ``build/search/disjunctive_active_lp_s17.py`` script gives a
single first-order escape step from a selected 17-square witness.  Several
manual secondary-frontier runs showed persistent positive first-order
directions but only tiny finite-step margin improvements.  This wrapper makes
that continuation reproducible and summarizes whether the branch is moving
toward a new constructive basin.

This is numerical proof-search only.  The generated witnesses live under
``build/search`` and are not intended as committed certificates.
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from pathlib import Path
from typing import Any


def load_json(path: Path) -> dict[str, Any]:
    return json.loads(path.read_text())


def run_step(
    script: Path,
    start: Path,
    out: Path,
    mode: str,
    active_tol: float,
    axis_tol: float,
    time_limit: float,
    polish_iter: int,
    try_steps: list[float],
) -> dict[str, Any]:
    command = [
        sys.executable,
        str(script),
        "--start",
        str(start),
        "--mode",
        mode,
        "--active-tol",
        str(active_tol),
        "--axis-tol",
        str(axis_tol),
        "--time-limit",
        str(time_limit),
        "--polish-iter",
        str(polish_iter),
        "--out",
        str(out),
        "--try-steps",
        *[str(step) for step in try_steps],
    ]
    completed = subprocess.run(command, check=True, text=True, capture_output=True)
    report = load_json(out)
    report["stdout"] = completed.stdout
    report["stderr"] = completed.stderr
    return report


def summarize_step(index: int, start: Path, report: dict[str, Any]) -> dict[str, Any]:
    trials = report.get("trials", [])
    best_trial = max(trials, key=lambda row: float(row["polished_minimum"])) if trials else None
    return {
        "step_index": index,
        "start": str(start),
        "base_minimum": report.get("base_minimum"),
        "objective_t": report.get("objective_t"),
        "active_pair_count": report.get("pair_count"),
        "active_boundary_count": report.get("boundary_count"),
        "best_minimum": report.get("best_minimum"),
        "best_witness": report.get("best_witness"),
        "best_trial": best_trial,
        "trial_count": len(trials),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--start", type=Path, required=True)
    parser.add_argument(
        "--script",
        type=Path,
        default=Path("build/search/disjunctive_active_lp_s17.py"),
    )
    parser.add_argument("--steps", type=int, default=6)
    parser.add_argument("--mode", choices=["all", "core15", "tilted7", "axis_frame"], default="all")
    parser.add_argument("--active-tol", type=float, default=0.02)
    parser.add_argument("--axis-tol", type=float, default=1.0e-4)
    parser.add_argument("--time-limit", type=float, default=45.0)
    parser.add_argument("--polish-iter", type=int, default=350)
    parser.add_argument("--try-steps", type=float, nargs="+", default=[1.0e-7, 3.0e-7, 1.0e-6])
    parser.add_argument(
        "--out-prefix",
        type=Path,
        default=Path("build/search/s17-secondary-chain"),
    )
    parser.add_argument("--summary-out", type=Path, required=True)
    args = parser.parse_args()

    current = args.start
    rows = []
    for step_index in range(args.steps):
        out = args.out_prefix.with_name(f"{args.out_prefix.name}-{step_index}.json")
        print(f"chain_step={step_index} start={current}", flush=True)
        report = run_step(
            args.script,
            current,
            out,
            args.mode,
            args.active_tol,
            args.axis_tol,
            args.time_limit,
            args.polish_iter,
            args.try_steps,
        )
        row = summarize_step(step_index, current, report)
        rows.append(row)
        best_witness = row.get("best_witness")
        if not best_witness:
            break
        current = Path(str(best_witness))

    summary = {
        "start": str(args.start),
        "mode": args.mode,
        "active_tolerance": args.active_tol,
        "axis_tolerance": args.axis_tol,
        "time_limit": args.time_limit,
        "polish_iter": args.polish_iter,
        "try_steps": args.try_steps,
        "rows": rows,
    }
    if rows:
        summary["initial_minimum"] = rows[0].get("base_minimum")
        summary["final_minimum"] = rows[-1].get("best_minimum")
        if summary["initial_minimum"] is not None and summary["final_minimum"] is not None:
            summary["improvement"] = float(summary["final_minimum"]) - float(summary["initial_minimum"])
    args.summary_out.parent.mkdir(parents=True, exist_ok=True)
    args.summary_out.write_text(json.dumps(summary, indent=2) + "\n")
    print(
        f"wrote {args.summary_out} steps={len(rows)} "
        f"final_minimum={summary.get('final_minimum')} improvement={summary.get('improvement')}",
        flush=True,
    )


if __name__ == "__main__":
    main()
