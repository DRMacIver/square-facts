#!/usr/bin/env python3
"""Sequential SLSQP projection probe for partial-open path gaps.

The direct relabelled chord between a partial-open left endpoint construction
and the right branch crossing is usually invalid.  This script tries a small
nonlinear repair: at each interpolation fraction, solve a constrained SLSQP
problem that stays close to the chord target while enforcing center bounds and
pairwise non-overlap.

This is a bounded diagnostic, not a proof-producing solver.  It writes only
under ``build/`` and does not update atlas data.
"""

from __future__ import annotations

import argparse
import csv
import math
import sys
from pathlib import Path

import numpy as np
from scipy.optimize import minimize

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from construct_boundary_stack_squeezes import span
from partial_open_relabelled_path_probe import left_packing, read_jumps, right_packing
from partial_open_tighten_waypoint_probe import best_relabelled_target
from probe_height_relaxed_paths import (
    interpolate_angle,
    interpolate_squares,
    min_pair_margin,
    pair_margin,
)


def parse_ranks(raw: str | None) -> set[int] | None:
    if raw is None:
        return None
    return {int(part) for part in raw.split(",") if part.strip()}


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


def objective(
    values: np.ndarray,
    target: list[dict[str, float]],
    previous: list[dict[str, float]],
    previous_weight: float,
) -> float:
    total = 0.0
    for index, target_square in enumerate(target):
        x = values[3 * index]
        y = values[3 * index + 1]
        theta = values[3 * index + 2]
        total += (x - target_square["x"]) ** 2
        total += (y - target_square["y"]) ** 2
        total += 0.05 * angle_difference(theta, target_square["theta"]) ** 2
        previous_square = previous[index]
        total += previous_weight * (x - previous_square["x"]) ** 2
        total += previous_weight * (y - previous_square["y"]) ** 2
        total += (
            previous_weight
            * 0.05
            * angle_difference(theta, previous_square["theta"]) ** 2
        )
    return total


def solve_projection(
    previous: list[dict[str, float]],
    target: list[dict[str, float]],
    width_cap: float,
    height_cap: float,
    *,
    contact_tolerance: float,
    previous_weight: float,
    maxiter: int,
) -> tuple[object, list[dict[str, float]], float, tuple[int, int], float, float]:
    count = len(previous)
    constraints: list[dict[str, object]] = []
    for index in range(count):
        constraints.extend(
            [
                {"type": "ineq", "fun": lambda z, index=index: z[3 * index]},
                {
                    "type": "ineq",
                    "fun": lambda z, index=index: width_cap - z[3 * index],
                },
                {"type": "ineq", "fun": lambda z, index=index: z[3 * index + 1]},
                {
                    "type": "ineq",
                    "fun": lambda z, index=index: height_cap - z[3 * index + 1],
                },
            ]
        )
    for first in range(count):
        for second in range(first + 1, count):
            constraints.append(
                {
                    "type": "ineq",
                    "fun": lambda z, first=first, second=second: pair_margin(
                        unflatten(z, count)[first], unflatten(z, count)[second]
                    )
                    - contact_tolerance,
                }
            )

    result = minimize(
        lambda z: objective(z, target, previous, previous_weight),
        flatten(previous),
        method="SLSQP",
        constraints=constraints,
        options={"maxiter": maxiter, "ftol": 1.0e-10, "disp": False},
    )
    squares = unflatten(result.x, count)
    margin, pair = min_pair_margin(squares)
    width, height = span(squares)
    return result, squares, margin, pair, width, height


def audit_path(
    packings: list[list[dict[str, float]]], samples: int
) -> tuple[float, int, float, tuple[int, int], float, float]:
    worst_margin = math.inf
    worst_segment = -1
    worst_fraction = 0.0
    worst_pair = (-1, -1)
    max_width = 0.0
    max_height = 0.0
    for segment, (start, end) in enumerate(zip(packings, packings[1:])):
        for sample in range(samples):
            fraction = sample / (samples - 1)
            candidate = interpolate_squares(start, end, fraction)
            margin, pair = min_pair_margin(candidate)
            width, height = span(candidate)
            max_width = max(max_width, width)
            max_height = max(max_height, height)
            if margin < worst_margin:
                worst_margin = margin
                worst_segment = segment
                worst_fraction = fraction
                worst_pair = pair
    return worst_margin, worst_segment, worst_fraction, worst_pair, max_width, max_height


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--atlas-path", type=Path, default=Path("atlas/bounds.csv"))
    parser.add_argument(
        "--partial-envelope-csv",
        type=Path,
        default=Path("build/continuity-work/partial-open-bridge-envelopes.csv"),
    )
    parser.add_argument("--ranks", default="29")
    parser.add_argument("--steps", type=int, default=20)
    parser.add_argument("--path-samples", type=int, default=51)
    parser.add_argument("--maxiter", type=int, default=400)
    parser.add_argument("--contact-tolerance", type=float, default=-1.0e-7)
    parser.add_argument("--accept-tolerance", type=float, default=2.0e-6)
    parser.add_argument("--previous-weight", type=float, default=1.0e-2)
    parser.add_argument(
        "--summary-csv",
        type=Path,
        default=Path("build/continuity-work/partial-open-slsqp-projection.csv"),
    )
    args = parser.parse_args()
    if args.steps < 2:
        parser.error("--steps must be at least 2")
    if args.path_samples < 2:
        parser.error("--path-samples must be at least 2")
    if args.maxiter < 1:
        parser.error("--maxiter must be positive")
    return args


def main() -> None:
    args = parse_args()
    rank_filter = parse_ranks(args.ranks)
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
                    "k": jump.k,
                    "status": "skipped",
                    "steps_completed": 0,
                    "failure_step": "",
                    "failure_fraction": "",
                    "last_margin": "",
                    "last_pair": "",
                    "last_width": "",
                    "last_height": "",
                    "path_margin": "",
                    "message": left_error or right_error,
                    "source": jump.source,
                }
            )
            continue
        transform, target, direct_metrics = best_relabelled_target(
            left, right, jump.crossing_a, jump.t_left, args.path_samples
        )
        previous = left
        packings = [left]
        status = "projected-path-complete"
        failure_step = ""
        failure_fraction = ""
        message = ""
        last_margin, last_pair = min_pair_margin(left)
        last_width, last_height = span(left)
        for step in range(1, args.steps + 1):
            fraction = step / args.steps
            chord_target = interpolate_squares(left, target, fraction)
            result, projected, margin, pair, width, height = solve_projection(
                previous,
                chord_target,
                jump.crossing_a,
                jump.t_left,
                contact_tolerance=args.contact_tolerance,
                previous_weight=args.previous_weight,
                maxiter=args.maxiter,
            )
            last_margin, last_pair, last_width, last_height = margin, pair, width, height
            if (
                margin < -args.accept_tolerance
                or width > jump.crossing_a + args.accept_tolerance
                or height > jump.t_left + args.accept_tolerance
            ):
                status = "projection-invalid"
                failure_step = step
                failure_fraction = f"{fraction:.12g}"
                message = str(result.message)
                break
            if not result.success:
                status = "projection-not-converged"
                failure_step = step
                failure_fraction = f"{fraction:.12g}"
                message = str(result.message)
                break
            packings.append(projected)
            previous = projected
        if len(packings) > 1:
            path_margin, segment, path_fraction, path_pair, path_width, path_height = audit_path(
                packings, args.path_samples
            )
        else:
            path_margin, segment, path_fraction, path_pair, path_width, path_height = (
                "",
                "",
                "",
                (-1, -1),
                "",
                "",
            )
        rows.append(
            {
                "rank": jump.rank,
                "k": jump.k,
                "status": status,
                "steps_completed": len(packings) - 1,
                "failure_step": failure_step,
                "failure_fraction": failure_fraction,
                "last_margin": f"{last_margin:.12g}",
                "last_pair": f"{last_pair[0]}-{last_pair[1]}",
                "last_width": f"{last_width:.12g}",
                "last_height": f"{last_height:.12g}",
                "path_margin": (
                    "" if path_margin == "" else f"{float(path_margin):.12g}"
                ),
                "path_worst_segment": segment,
                "path_worst_fraction": (
                    "" if path_fraction == "" else f"{float(path_fraction):.12g}"
                ),
                "path_worst_pair": f"{path_pair[0]}-{path_pair[1]}",
                "path_max_width": "" if path_width == "" else f"{float(path_width):.12g}",
                "path_max_height": "" if path_height == "" else f"{float(path_height):.12g}",
                "transform": transform,
                "direct_path_margin": f"{float(direct_metrics['min_margin']):.12g}",
                "message": message,
                "source": jump.source,
            }
        )
        print(
            " ".join(
                [
                    f"rank={jump.rank}",
                    f"status={status}",
                    f"steps={len(packings) - 1}/{args.steps}",
                    f"last_margin={last_margin:.12g}",
                    f"path_margin={path_margin if path_margin == '' else f'{float(path_margin):.12g}'}",
                ]
            ),
            flush=True,
        )

    args.summary_csv.parent.mkdir(parents=True, exist_ok=True)
    fieldnames = [
        "rank",
        "k",
        "status",
        "steps_completed",
        "failure_step",
        "failure_fraction",
        "last_margin",
        "last_pair",
        "last_width",
        "last_height",
        "path_margin",
        "path_worst_segment",
        "path_worst_fraction",
        "path_worst_pair",
        "path_max_width",
        "path_max_height",
        "transform",
        "direct_path_margin",
        "message",
        "source",
    ]
    with args.summary_csv.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=fieldnames, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    print(f"rows={len(rows)} output={args.summary_csv}")


if __name__ == "__main__":
    main()
