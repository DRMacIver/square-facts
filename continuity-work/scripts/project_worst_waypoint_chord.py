#!/usr/bin/env python3
"""Project the worst waypoint chord midpoint onto packing constraints.

The rank 6 and rank 16 waypoint paths have tiny overlaps along straight chords
between valid waypoint packings.  ``repair_worst_waypoint_chord.py`` tries a
penalty/local-neighbourhood repair.  This diagnostic instead solves an explicit
SLSQP projection problem at the worst sampled chord point, enforcing box bounds
and pairwise non-overlap constraints, then audits the two half-chords through
the projected midpoint.

This is numerical evidence only.  It writes under ``build/`` and does not
update atlas data.
"""

from __future__ import annotations

import argparse
import csv
import math
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, minimize

from audit_smooth_waypoint_paths import read_squares, waypoint_paths
from construct_boundary_stack_squeezes import span
from probe_height_relaxed_paths import (
    interpolate_angle,
    interpolate_squares,
    min_pair_margin,
    pair_margin,
)
from repair_worst_waypoint_chord import path_metrics, segment_metrics, worst_segment


def flatten(squares: list[dict[str, float]]) -> np.ndarray:
    return np.array(
        [
            value
            for square in squares
            for value in (square["x"], square["y"], square["theta"])
        ],
        dtype=float,
    )


def unflatten(values: np.ndarray, count: int) -> list[dict[str, float]]:
    return [
        {
            "x": float(values[3 * index]),
            "y": float(values[3 * index + 1]),
            "theta": float(values[3 * index + 2]),
        }
        for index in range(count)
    ]


def angle_difference(start: float, end: float) -> float:
    return interpolate_angle(end, start, 1.0) - start


def objective(values: np.ndarray, target: list[dict[str, float]]) -> float:
    total = 0.0
    for index, target_square in enumerate(target):
        total += (values[3 * index] - target_square["x"]) ** 2
        total += (values[3 * index + 1] - target_square["y"]) ** 2
        total += 0.05 * angle_difference(
            values[3 * index + 2], target_square["theta"]
        ) ** 2
    return total


def non_overlap_constraints(
    values: np.ndarray,
    count: int,
    contact_tolerance: float,
    pair_limit: int | None,
) -> np.ndarray:
    squares = unflatten(values, count)
    margins = []
    for first in range(count):
        for second in range(first + 1, count):
            if pair_limit is not None and abs(first - second) > pair_limit:
                continue
            margins.append(pair_margin(squares[first], squares[second]) - contact_tolerance)
    return np.array(margins, dtype=float)


def projected_midpoint(
    target: list[dict[str, float]],
    width_cap: float,
    height_cap: float,
    *,
    contact_tolerance: float,
    maxiter: int,
    pair_limit: int | None,
) -> tuple[object, list[dict[str, float]], float, tuple[int, int], float, float]:
    count = len(target)
    lower = []
    upper = []
    for _ in range(count):
        lower.extend([0.0, 0.0, -math.inf])
        upper.extend([width_cap, height_cap, math.inf])
    result = minimize(
        lambda values: objective(values, target),
        flatten(target),
        method="SLSQP",
        bounds=Bounds(lower, upper),
        constraints=[
            {
                "type": "ineq",
                "fun": lambda values: non_overlap_constraints(
                    values,
                    count,
                    contact_tolerance,
                    pair_limit,
                ),
            }
        ],
        options={"maxiter": maxiter, "ftol": 1.0e-10, "disp": False},
    )
    squares = unflatten(result.x, count)
    margin, pair = min_pair_margin(squares)
    width, height = span(squares)
    return result, squares, margin, pair, width, height


def inferred_caps(rank: int) -> tuple[float, float]:
    if rank == 6:
        return 5.0, 4.95
    if rank == 16:
        return 3.0, 4.0
    raise ValueError(f"no default caps for rank {rank}")


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--dirs",
        nargs="+",
        type=Path,
        default=[
            Path("build/continuity-work/boundary-stack-rank6-waypoint-path-rerun/segments256"),
            Path(
                "build/continuity-work/boundary-stack-residual-angle-waypoint-path-rerun/"
                "rank16-segments256"
            ),
        ],
    )
    parser.add_argument("--samples", type=int, default=11)
    parser.add_argument("--maxiter", type=int, default=500)
    parser.add_argument("--contact-tolerance", type=float, default=-1.0e-9)
    parser.add_argument(
        "--pair-limit",
        type=int,
        help="only constrain pairs whose labels differ by at most this amount",
    )
    parser.add_argument(
        "--summary-csv",
        type=Path,
        default=Path("build/continuity-work/worst-waypoint-chord-projection.csv"),
    )
    args = parser.parse_args()
    if args.samples < 2:
        parser.error("--samples must be at least 2")
    if args.maxiter < 1:
        parser.error("--maxiter must be positive")
    return args


def main() -> None:
    args = parse_args()
    rows: list[dict[str, object]] = []
    for directory in args.dirs:
        paths = waypoint_paths(directory)
        rank = int(paths[0].name[4:6])
        width_cap, height_cap = inferred_caps(rank)
        packings = [read_squares(path) for path in paths]
        segment, before = worst_segment(packings, args.samples)
        target = interpolate_squares(
            packings[segment],
            packings[segment + 1],
            before[2],
        )
        target_margin, target_pair = min_pair_margin(target)
        target_width, target_height = span(target)
        print(
            " ".join(
                [
                    f"rank={rank}",
                    f"segment={segment}",
                    f"fraction={before[2]:.12g}",
                    f"target_margin={target_margin:.12g}",
                    f"pair={target_pair[0]}-{target_pair[1]}",
                    f"span={target_width:.12g}x{target_height:.12g}",
                ]
            ),
            flush=True,
        )
        result, midpoint, mid_margin, mid_pair, mid_width, mid_height = projected_midpoint(
            target,
            width_cap,
            height_cap,
            contact_tolerance=args.contact_tolerance,
            maxiter=args.maxiter,
            pair_limit=args.pair_limit,
        )
        half_margin, half_pair, half_width, half_height = path_metrics(
            packings[segment],
            midpoint,
            packings[segment + 1],
            args.samples,
        )
        status = (
            "projected-path-valid"
            if half_margin >= -1.0e-9
            and half_width <= width_cap + 1.0e-9
            and half_height <= height_cap + 1.0e-9
            else "projected-midpoint-only"
            if mid_margin >= -1.0e-9
            and mid_width <= width_cap + 1.0e-9
            and mid_height <= height_cap + 1.0e-9
            else "projection-not-feasible"
        )
        rows.append(
            {
                "rank": rank,
                "segments": len(packings) - 1,
                "segment": segment,
                "samples": args.samples,
                "fraction": f"{before[2]:.12g}",
                "status": status,
                "target_margin": f"{target_margin:.12g}",
                "target_pair": f"{target_pair[0]}-{target_pair[1]}",
                "target_width": f"{target_width:.12g}",
                "target_height": f"{target_height:.12g}",
                "projected_margin": f"{mid_margin:.12g}",
                "projected_pair": f"{mid_pair[0]}-{mid_pair[1]}",
                "projected_width": f"{mid_width:.12g}",
                "projected_height": f"{mid_height:.12g}",
                "half_path_margin": f"{half_margin:.12g}",
                "half_path_pair": f"{half_pair[0]}-{half_pair[1]}",
                "half_path_max_width": f"{half_width:.12g}",
                "half_path_max_height": f"{half_height:.12g}",
                "optimizer_success": str(result.success).lower(),
                "objective": f"{float(result.fun):.12g}",
                "message": str(result.message),
                "pair_limit": "" if args.pair_limit is None else args.pair_limit,
                "directory": str(directory),
            }
        )
        print(
            " ".join(
                [
                    f"rank={rank}",
                    f"status={status}",
                    f"projected={mid_margin:.12g}",
                    f"half_path={half_margin:.12g}",
                    f"success={result.success}",
                ]
            ),
            flush=True,
        )

    args.summary_csv.parent.mkdir(parents=True, exist_ok=True)
    fieldnames = [
        "rank",
        "segments",
        "segment",
        "samples",
        "fraction",
        "status",
        "target_margin",
        "target_pair",
        "target_width",
        "target_height",
        "projected_margin",
        "projected_pair",
        "projected_width",
        "projected_height",
        "half_path_margin",
        "half_path_pair",
        "half_path_max_width",
        "half_path_max_height",
        "optimizer_success",
        "objective",
        "message",
        "pair_limit",
        "directory",
    ]
    with args.summary_csv.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=fieldnames, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    print(f"rows={len(rows)} output={args.summary_csv}")


if __name__ == "__main__":
    main()
