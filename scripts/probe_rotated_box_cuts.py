#!/usr/bin/env python3
"""Compare axis-aligned and rotated atlas-box SAT cuts on random gapped cells.

This is an experiment harness, not an atlas update.  It samples currently
unresolved atlas cells, targets the current upper bound, and runs
``sat_impossible.py`` twice: once with only axis-aligned atlas-box cuts, and
once with additional rotated projected-box cuts.  Outputs are written under
``build/`` for inspection.
"""

from __future__ import annotations

import argparse
import csv
import json
import math
import random
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path


@dataclass(frozen=True)
class AtlasRow:
    a: str
    b: str
    a_index: int
    b_index: int
    lower: int
    upper: int

    @property
    def gap(self) -> int:
        return self.upper - self.lower


def slug(value: str | int) -> str:
    return str(value).replace(".", "p").replace("-", "m")


def read_gapped_rows(
    path: Path,
    grid: float,
    max_cells: int,
    max_upper: int,
    min_lower: int,
    max_side: float | None,
) -> list[AtlasRow]:
    rows: list[AtlasRow] = []
    with path.open(newline="") as file:
        for row in csv.DictReader(file):
            lower = int(row["lower"])
            upper = int(row["upper"])
            if upper <= lower or upper > max_upper or lower < min_lower:
                continue
            a = float(row["a"])
            b = float(row["b"])
            if max_side is not None and max(a, b) > max_side:
                continue
            variables = math.ceil(a / grid) * math.ceil(b / grid)
            if variables > max_cells:
                continue
            rows.append(
                AtlasRow(
                    a=row["a"],
                    b=row["b"],
                    a_index=int(row["a_index"]),
                    b_index=int(row["b_index"]),
                    lower=lower,
                    upper=upper,
                )
            )
    return rows


def run_sat(
    sat_script: Path,
    row: AtlasRow,
    grid: str,
    max_iterations: int,
    direction_max: int,
    timeout_seconds: float,
    rotated: bool,
    out_dir: Path,
) -> dict[str, object]:
    label = "rotated" if rotated else "axis"
    out_path = (
        out_dir
        / f"{slug(row.a)}x{slug(row.b)}-n{row.upper}-grid{slug(grid)}-{label}.json"
    )
    command = [
        sys.executable,
        str(sat_script),
        "--a",
        row.a,
        "--b",
        row.b,
        "--n",
        str(row.upper),
        "--grid",
        grid,
        "--cut-mode",
        "box",
        "--max-iterations",
        str(max_iterations),
        "--no-center-search",
        "--no-triple-area-cuts",
        "--no-distance-squeeze-cuts",
        "--no-ordered-chain-cuts",
        "--no-interval-center-cuts",
        "--out",
        str(out_path),
    ]
    if rotated:
        command.extend(
            [
                "--rotated-box-cuts",
                "--rotated-box-direction-max",
                str(direction_max),
            ]
        )
    else:
        command.append("--no-rotated-box-cuts")
    try:
        completed = subprocess.run(
            command,
            check=False,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            timeout=timeout_seconds,
        )
    except subprocess.TimeoutExpired as error:
        return {
            "status": "timeout",
            "timeout_seconds": timeout_seconds,
            "stdout": error.stdout or "",
            "stderr": error.stderr or "",
            "out": str(out_path),
        }
    if completed.returncode != 0:
        return {
            "status": "error",
            "returncode": completed.returncode,
            "stdout": completed.stdout,
            "stderr": completed.stderr,
            "out": str(out_path),
        }
    with out_path.open() as file:
        result = json.load(file)
    result["stdout"] = completed.stdout.strip()
    result["out"] = str(out_path)
    return result


def concise(result: dict[str, object]) -> str:
    if result.get("status") == "error":
        return f"error rc={result.get('returncode')}"
    return (
        f"{result.get('status')} "
        f"it={result.get('cegar_iterations')} "
        f"cuts={result.get('lazy_cuts')} "
        f"rot={result.get('lazy_rotated_box_cuts', 0)}"
    )


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Probe whether rotated projected-box SAT cuts help on random gaps."
    )
    parser.add_argument("--atlas-path", type=Path, default=Path("atlas/bounds.csv"))
    parser.add_argument("--sat-script", type=Path, default=Path("scripts/sat_impossible.py"))
    parser.add_argument("--out-dir", type=Path, default=Path("build/sat/rotated-box-probe"))
    parser.add_argument("--trials", type=int, default=8)
    parser.add_argument("--seed", type=int, default=20260523)
    parser.add_argument("--grid", default="0.05")
    parser.add_argument("--max-iterations", type=int, default=100)
    parser.add_argument("--rotated-box-direction-max", type=int, default=6)
    parser.add_argument("--timeout-seconds", type=float, default=30.0)
    parser.add_argument("--max-cells", type=int, default=900)
    parser.add_argument("--max-upper", type=int, default=8)
    parser.add_argument("--min-lower", type=int, default=1)
    parser.add_argument("--max-side", type=float)
    args = parser.parse_args()

    if args.trials <= 0:
        raise SystemExit("--trials must be positive")
    if args.max_iterations <= 0:
        raise SystemExit("--max-iterations must be positive")
    if args.max_cells <= 0:
        raise SystemExit("--max-cells must be positive")
    if args.timeout_seconds <= 0:
        raise SystemExit("--timeout-seconds must be positive")

    grid = float(args.grid)
    if grid <= 0:
        raise SystemExit("--grid must be positive")

    candidates = read_gapped_rows(
        args.atlas_path,
        grid,
        args.max_cells,
        args.max_upper,
        args.min_lower,
        args.max_side,
    )
    if not candidates:
        raise SystemExit("no matching gapped atlas cells")

    rng = random.Random(args.seed)
    sample = rng.sample(candidates, min(args.trials, len(candidates)))
    args.out_dir.mkdir(parents=True, exist_ok=True)

    useful = 0
    rows: list[dict[str, object]] = []
    for row in sample:
        axis = run_sat(
            args.sat_script,
            row,
            args.grid,
            args.max_iterations,
            args.rotated_box_direction_max,
            args.timeout_seconds,
            False,
            args.out_dir,
        )
        rotated = run_sat(
            args.sat_script,
            row,
            args.grid,
            args.max_iterations,
            args.rotated_box_direction_max,
            args.timeout_seconds,
            True,
            args.out_dir,
        )
        fired = int(rotated.get("lazy_rotated_box_cuts", 0) or 0) > 0
        status_improved = axis.get("status") != "unsat" and rotated.get("status") == "unsat"
        if fired or status_improved:
            useful += 1
        rows.append(
            {
                "a": row.a,
                "b": row.b,
                "n": row.upper,
                "gap": row.gap,
                "axis": axis,
                "rotated": rotated,
                "rotated_fired": fired,
                "status_improved": status_improved,
            }
        )
        print(
            f"{row.a} x {row.b}, n={row.upper}, gap={row.gap}: "
            f"axis[{concise(axis)}] rotated[{concise(rotated)}]"
        )

    summary = {
        "atlas_path": str(args.atlas_path),
        "grid": args.grid,
        "seed": args.seed,
        "trials": len(sample),
        "candidate_count": len(candidates),
        "max_cells": args.max_cells,
        "max_upper": args.max_upper,
        "max_side": args.max_side,
        "timeout_seconds": args.timeout_seconds,
        "rotated_box_direction_max": args.rotated_box_direction_max,
        "useful_trials": useful,
        "rows": rows,
    }
    summary_path = args.out_dir / "summary.json"
    with summary_path.open("w") as file:
        json.dump(summary, file, indent=2, sort_keys=True)
        file.write("\n")
    print(f"rotated useful in {useful}/{len(sample)} trials")
    print(f"wrote {summary_path}")


if __name__ == "__main__":
    main()
