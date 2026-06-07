#!/usr/bin/env python3
"""Independently project partial-open relabelled chord samples.

The sequential SLSQP probe can fail because the continuation step is poor even
when each chord fraction has a nearby feasible packing.  This diagnostic tests
that weaker question directly: for each sampled fraction between the left
construction and the relabelled right-branch crossing, start from the chord
target itself and project onto the non-overlap and box constraints.

This is numerical path evidence only.  It writes under ``build/`` and does not
update atlas data.
"""

from __future__ import annotations

import argparse
import csv
import json
import math
import sys
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, minimize

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from construct_boundary_stack_squeezes import span
from partial_open_relabelled_path_probe import left_packing, read_jumps, right_packing
from partial_open_slsqp_projection_probe import audit_path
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


def write_witness(path: Path, squares: list[dict[str, float]], rank: int, step: int) -> None:
    width, height = span(squares)
    path.write_text(
        json.dumps(
            {
                "a": width,
                "b": height,
                "n": len(squares),
                "valid": True,
                "source": f"partial_open_independent_projection:rank{rank}:step{step}",
                "squares": squares,
            },
            indent=2,
            sort_keys=True,
        )
        + "\n"
    )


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


def projection_objective(values: np.ndarray, target: list[dict[str, float]]) -> float:
    total = 0.0
    for index, target_square in enumerate(target):
        total += (values[3 * index] - target_square["x"]) ** 2
        total += (values[3 * index + 1] - target_square["y"]) ** 2
        total += 0.05 * angle_difference(values[3 * index + 2], target_square["theta"]) ** 2
    return total


def projection_constraints(
    values: np.ndarray, count: int, contact_tolerance: float
) -> np.ndarray:
    squares = unflatten(values, count)
    margins = []
    for first in range(count):
        for second in range(first + 1, count):
            margins.append(pair_margin(squares[first], squares[second]) - contact_tolerance)
    return np.array(margins, dtype=float)


def fast_project(
    target: list[dict[str, float]],
    width_cap: float,
    height_cap: float,
    *,
    contact_tolerance: float,
    maxiter: int,
) -> tuple[object, list[dict[str, float]], float, tuple[int, int], float, float]:
    count = len(target)
    lower = []
    upper = []
    for _ in range(count):
        lower.extend([0.0, 0.0, -math.inf])
        upper.extend([width_cap, height_cap, math.inf])
    result = minimize(
        lambda values: projection_objective(values, target),
        flatten(target),
        method="SLSQP",
        bounds=Bounds(lower, upper),
        constraints=[
            {
                "type": "ineq",
                "fun": lambda values: projection_constraints(
                    values, count, contact_tolerance
                ),
            }
        ],
        options={"maxiter": maxiter, "ftol": 1.0e-10, "disp": False},
    )
    squares = unflatten(result.x, count)
    margin, pair = min_pair_margin(squares)
    width, height = span(squares)
    return result, squares, margin, pair, width, height


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--atlas-path", type=Path, default=Path("atlas/bounds.csv"))
    parser.add_argument(
        "--partial-envelope-csv",
        type=Path,
        default=Path("build/continuity-work/partial-open-bridge-envelopes.csv"),
    )
    parser.add_argument("--ranks", default="30,36")
    parser.add_argument("--steps", type=int, default=20)
    parser.add_argument("--max-fraction", type=float, default=1.0)
    parser.add_argument("--path-samples", type=int, default=51)
    parser.add_argument("--maxiter", type=int, default=1000)
    parser.add_argument("--contact-tolerance", type=float, default=-1.0e-7)
    parser.add_argument("--accept-tolerance", type=float, default=2.0e-6)
    parser.add_argument(
        "--summary-csv",
        type=Path,
        default=Path("build/continuity-work/partial-open-independent-projection.csv"),
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=Path("build/continuity-work/partial-open-independent-projection"),
    )
    parser.add_argument("--write-witnesses", action="store_true")
    args = parser.parse_args()
    if args.steps < 2:
        parser.error("--steps must be at least 2")
    if not 0.0 < args.max_fraction <= 1.0:
        parser.error("--max-fraction must be in (0, 1]")
    if args.path_samples < 2:
        parser.error("--path-samples must be at least 2")
    if args.maxiter < 1:
        parser.error("--maxiter must be positive")
    return args


def main() -> None:
    args = parse_args()
    rank_filter = parse_ranks(args.ranks)
    rows: list[dict[str, object]] = []
    if args.write_witnesses:
        args.out_dir.mkdir(parents=True, exist_ok=True)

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
                    "steps": args.steps,
                    "max_fraction": f"{args.max_fraction:.12g}",
                    "projected_steps": 0,
                    "projected_fraction": "",
                    "first_failure_step": "",
                    "first_failure_fraction": "",
                    "worst_margin": "",
                    "worst_pair": "",
                    "max_width": "",
                    "max_height": "",
                    "path_margin": "",
                    "path_worst_pair": "",
                    "message": left_error or right_error,
                    "source": jump.source,
                }
            )
            continue

        transform, target, direct_metrics = best_relabelled_target(
            left, right, jump.crossing_a, jump.t_left, args.path_samples
        )
        packings = [left]
        projected_steps = 0
        first_failure_step = ""
        first_failure_fraction = ""
        messages: list[str] = []
        worst_margin, worst_pair = min_pair_margin(left)
        max_width, max_height = span(left)
        status = "projected-samples-valid"

        if args.write_witnesses:
            write_witness(args.out_dir / f"rank{jump.rank:02d}-step00.json", left, jump.rank, 0)

        for step in range(1, args.steps + 1):
            fraction = args.max_fraction * step / args.steps
            chord_target = interpolate_squares(left, target, fraction)
            print(
                f"rank={jump.rank} step={step}/{args.steps} fraction={fraction:.12g}",
                flush=True,
            )
            result, projected, margin, pair, width, height = fast_project(
                chord_target,
                jump.crossing_a,
                jump.t_left,
                contact_tolerance=args.contact_tolerance,
                maxiter=args.maxiter,
            )
            print(
                " ".join(
                    [
                        f"rank={jump.rank}",
                        f"step={step}/{args.steps}",
                        f"success={result.success}",
                        f"margin={margin:.12g}",
                        f"pair={pair[0]}-{pair[1]}",
                        f"span={width:.12g}x{height:.12g}",
                    ]
                ),
                flush=True,
            )
            if margin < worst_margin:
                worst_margin, worst_pair = margin, pair
            max_width = max(max_width, width)
            max_height = max(max_height, height)
            valid = (
                margin >= -args.accept_tolerance
                and width <= jump.crossing_a + args.accept_tolerance
                and height <= jump.t_left + args.accept_tolerance
            )
            if valid:
                projected_steps += 1
                packings.append(projected)
                if args.write_witnesses:
                    write_witness(
                        args.out_dir / f"rank{jump.rank:02d}-step{step:02d}.json",
                        projected,
                        jump.rank,
                        step,
                    )
            else:
                status = "projection-invalid"
                if first_failure_step == "":
                    first_failure_step = step
                    first_failure_fraction = f"{fraction:.12g}"
                    messages.append(str(result.message))
            if valid and not result.success:
                messages.append(f"step {step}: {result.message}")

        if projected_steps == args.steps:
            path_margin, segment, path_fraction, path_pair, path_width, path_height = audit_path(
                packings, args.path_samples
            )
            if path_margin < -args.accept_tolerance:
                status = "projected-samples-valid-path-overlap"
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
                "steps": args.steps,
                "max_fraction": f"{args.max_fraction:.12g}",
                "projected_steps": projected_steps,
                "projected_fraction": f"{args.max_fraction * projected_steps / args.steps:.12g}",
                "first_failure_step": first_failure_step,
                "first_failure_fraction": first_failure_fraction,
                "worst_margin": f"{worst_margin:.12g}",
                "worst_pair": f"{worst_pair[0]}-{worst_pair[1]}",
                "max_width": f"{max_width:.12g}",
                "max_height": f"{max_height:.12g}",
                "path_margin": "" if path_margin == "" else f"{float(path_margin):.12g}",
                "path_worst_segment": segment,
                "path_worst_fraction": (
                    "" if path_fraction == "" else f"{float(path_fraction):.12g}"
                ),
                "path_worst_pair": f"{path_pair[0]}-{path_pair[1]}",
                "path_max_width": "" if path_width == "" else f"{float(path_width):.12g}",
                "path_max_height": "" if path_height == "" else f"{float(path_height):.12g}",
                "transform": transform,
                "direct_path_margin": f"{float(direct_metrics['min_margin']):.12g}",
                "message": "; ".join(messages),
                "source": jump.source,
            }
        )
        print(
            " ".join(
                [
                    f"rank={jump.rank}",
                    f"status={status}",
                    f"projected={projected_steps}/{args.steps}",
                    f"worst_margin={worst_margin:.12g}",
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
        "steps",
        "max_fraction",
        "projected_steps",
        "projected_fraction",
        "first_failure_step",
        "first_failure_fraction",
        "worst_margin",
        "worst_pair",
        "max_width",
        "max_height",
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
