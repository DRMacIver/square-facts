#!/usr/bin/env python3
"""Try to repair partial-open relabelled interpolation waypoints.

``partial_open_relabelled_path_probe.py`` shows that the direct labelled chord
from the left endpoint construction to the right branch crossing has large
overlaps.  This script uses those chord samples only as seeds: for each
intermediate fraction it writes a witness and runs ``tighten-packing`` with
``--max-a crossing_a --max-b T_left``.  The question is whether the local
tightener can find valid nearby waypoints inside the crossing rectangle.

This is heuristic exploration.  It writes only under ``build/`` and does not
update atlas data.
"""

from __future__ import annotations

import argparse
import csv
import json
import math
import subprocess
import sys
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from construct_boundary_stack_squeezes import shifted_to_origin, span
from partial_open_relabelled_path_probe import (
    audit_path,
    left_packing,
    read_jumps,
    relabelled_target,
    right_packing,
    transformed,
)
from probe_height_relaxed_paths import interpolate_squares, min_pair_margin


def best_relabelled_target(
    start: list[dict[str, float]],
    target: list[dict[str, float]],
    width_cap: float,
    height_cap: float,
    samples: int,
) -> tuple[str, list[dict[str, float]], dict[str, object]]:
    best_name = ""
    best_target: list[dict[str, float]] | None = None
    best_metrics: dict[str, object] | None = None
    best_cost = math.inf
    for reflect_x in (False, True):
        for reflect_y in (False, True):
            name = (
                ("reflect-x" if reflect_x else "identity-x")
                + "/"
                + ("reflect-y" if reflect_y else "identity-y")
            )
            candidate = transformed(target, reflect_x, reflect_y)
            relabelled, cost = relabelled_target(start, candidate)
            metrics = audit_path(start, relabelled, width_cap, height_cap, samples)
            key = (
                0 if metrics["status"] == "sampled-path-valid" else 1,
                max(0.0, -float(metrics["min_margin"])),
                max(0.0, float(metrics["max_width"]) - width_cap)
                + max(0.0, float(metrics["max_height"]) - height_cap),
                cost,
            )
            if best_metrics is None:
                best_key = (math.inf, math.inf, math.inf, math.inf)
            else:
                best_key = (
                    0 if best_metrics["status"] == "sampled-path-valid" else 1,
                    max(0.0, -float(best_metrics["min_margin"])),
                    max(0.0, float(best_metrics["max_width"]) - width_cap)
                    + max(0.0, float(best_metrics["max_height"]) - height_cap),
                    best_cost,
                )
            if key < best_key:
                best_name = name
                best_target = relabelled
                best_metrics = metrics
                best_cost = cost
    assert best_target is not None and best_metrics is not None
    return best_name, best_target, best_metrics


def write_witness(
    path: Path,
    *,
    squares: list[dict[str, float]],
    source: str,
) -> None:
    squares = [
        {"x": square["x"], "y": square["y"], "theta": square["theta"]}
        for square in squares
    ]
    from_origin = shifted_to_origin(squares)
    width, height = span(from_origin)
    margin, _ = min_pair_margin(from_origin)
    path.write_text(
        json.dumps(
            {
                "a": width,
                "b": height,
                "n": len(from_origin),
                "valid": margin >= -1.0e-9,
                "source": source,
                "squares": from_origin,
            },
            indent=2,
            sort_keys=True,
        )
        + "\n"
    )


def run_tightener(
    args: argparse.Namespace,
    input_path: Path,
    output_path: Path,
    width_cap: float,
    height_cap: float,
    seed: int,
) -> tuple[bool, str]:
    command = [
        str(args.tightener),
        str(input_path),
        "--objective",
        args.objective,
        "--max-a",
        f"{width_cap:.17g}",
        "--max-b",
        f"{height_cap:.17g}",
        "--seconds",
        f"{args.seconds:.17g}",
        "--seed",
        str(seed),
        "--scale",
        str(args.tighten_scale),
        "--out",
        str(output_path),
    ]
    completed = subprocess.run(
        command,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        check=False,
    )
    if completed.returncode != 0:
        message = completed.stdout.strip().splitlines()[-1] if completed.stdout else ""
        return False, message
    return True, ""


def read_squares(path: Path) -> list[dict[str, float]]:
    raw = json.loads(path.read_text())
    return [
        {
            "x": float(square["x"]),
            "y": float(square["y"]),
            "theta": float(square["theta"]),
        }
        for square in raw["squares"]
    ]


def parse_ranks(raw: str | None) -> set[int] | None:
    if raw is None:
        return None
    return {int(part) for part in raw.split(",") if part.strip()}


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--atlas-path", type=Path, default=Path("atlas/bounds.csv"))
    parser.add_argument(
        "--partial-envelope-csv",
        type=Path,
        default=Path("build/continuity-work/partial-open-bridge-envelopes.csv"),
    )
    parser.add_argument("--ranks")
    parser.add_argument("--steps", type=int, default=5)
    parser.add_argument("--path-samples", type=int, default=51)
    parser.add_argument("--seconds", type=float, default=1.0)
    parser.add_argument("--seed", type=int, default=20260607)
    parser.add_argument("--tighten-scale", type=int, default=1000000)
    parser.add_argument("--objective", default="area")
    parser.add_argument(
        "--tightener", type=Path, default=Path("target/release/tighten-packing")
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=Path("build/continuity-work/partial-open-tighten-waypoints"),
    )
    parser.add_argument(
        "--summary-csv",
        type=Path,
        default=Path("build/continuity-work/partial-open-tighten-waypoints.csv"),
    )
    args = parser.parse_args()
    if args.steps < 2:
        parser.error("--steps must be at least 2")
    if args.seconds <= 0.0:
        parser.error("--seconds must be positive")
    return args


def main() -> None:
    args = parse_args()
    rank_filter = parse_ranks(args.ranks)
    args.out_dir.mkdir(parents=True, exist_ok=True)
    rows: list[dict[str, object]] = []
    for jump in read_jumps(args.partial_envelope_csv):
        if rank_filter is not None and jump.rank not in rank_filter:
            continue
        left_error, left = left_packing(jump, args.atlas_path)
        right_error, right = right_packing(jump)
        if left is None or right is None:
            rows.append(
                {
                    "rank": jump.rank,
                    "step": "",
                    "fraction": "",
                    "status": "skipped",
                    "seed_margin": "",
                    "tightened_margin": "",
                    "tightened_width": "",
                    "tightened_height": "",
                    "message": left_error or right_error,
                }
            )
            continue
        transform, target, direct_metrics = best_relabelled_target(
            left, right, jump.crossing_a, jump.t_left, args.path_samples
        )
        for step in range(1, args.steps):
            fraction = step / args.steps
            seed_squares = interpolate_squares(left, target, fraction)
            seed_margin, seed_pair = min_pair_margin(seed_squares)
            seed_path = args.out_dir / f"rank{jump.rank:02d}-step{step:02d}-seed.json"
            output_path = args.out_dir / f"rank{jump.rank:02d}-step{step:02d}-tightened.json"
            write_witness(
                seed_path,
                squares=seed_squares,
                source=(
                    "partial_open_relabelled_seed:"
                    f"rank={jump.rank},transform={transform},fraction={fraction:.12g}"
                ),
            )
            ok, message = run_tightener(
                args,
                seed_path,
                output_path,
                jump.crossing_a,
                jump.t_left,
                args.seed + 1000 * jump.rank + step,
            )
            if not ok:
                rows.append(
                    {
                        "rank": jump.rank,
                        "step": step,
                        "fraction": f"{fraction:.12g}",
                        "status": "tightener-error",
                        "seed_margin": f"{seed_margin:.12g}",
                        "tightened_margin": "",
                        "tightened_width": "",
                        "tightened_height": "",
                        "message": message,
                    }
                )
                continue
            tightened = read_squares(output_path)
            width, height = span(tightened)
            margin, pair = min_pair_margin(tightened)
            rows.append(
                {
                    "rank": jump.rank,
                    "step": step,
                    "fraction": f"{fraction:.12g}",
                    "status": (
                        "valid-waypoint"
                        if width <= jump.crossing_a + 1.0e-9
                        and height <= jump.t_left + 1.0e-9
                        and margin >= -1.0e-9
                        else "not-repaired"
                    ),
                    "seed_margin": f"{seed_margin:.12g}",
                    "tightened_margin": f"{margin:.12g}",
                    "tightened_width": f"{width:.12g}",
                    "tightened_height": f"{height:.12g}",
                    "message": (
                        f"direct_margin={float(direct_metrics['min_margin']):.12g}; "
                        f"seed_pair={seed_pair[0]}-{seed_pair[1]}; "
                        f"tightened_pair={pair[0]}-{pair[1]}"
                    ),
                }
            )

    args.summary_csv.parent.mkdir(parents=True, exist_ok=True)
    fieldnames = [
        "rank",
        "step",
        "fraction",
        "status",
        "seed_margin",
        "tightened_margin",
        "tightened_width",
        "tightened_height",
        "message",
    ]
    with args.summary_csv.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=fieldnames, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    counts: dict[str, int] = {}
    for row in rows:
        counts[str(row["status"])] = counts.get(str(row["status"]), 0) + 1
    summary = " ".join(f"{status}={count}" for status, count in sorted(counts.items()))
    print(f"rows={len(rows)} {summary} output={args.summary_csv}")


if __name__ == "__main__":
    main()
