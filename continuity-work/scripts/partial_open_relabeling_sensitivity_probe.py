#!/usr/bin/env python3
"""Test whether partial-open path failures depend on the relabelling.

The partial-open path probes choose a relabelling by minimum-cost matching
between the left construction and a reflected right-branch endpoint.  This
diagnostic varies the coordinate and angle weights in that matching, dedups
the resulting assignments, and audits the direct and midpoint-projected paths.

This is numerical evidence only.  It writes under ``build/`` and does not
update atlas data.
"""

from __future__ import annotations

import argparse
import csv
import math
import sys
from pathlib import Path

import numpy as np
from scipy.optimize import linear_sum_assignment

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from partial_open_independent_projection_probe import fast_project
from partial_open_relabelled_path_probe import (
    angle_delta,
    audit_path,
    left_packing,
    read_jumps,
    right_packing,
    transformed,
)
from probe_height_relaxed_paths import interpolate_squares, min_pair_margin


def parse_ranks(raw: str | None) -> set[int] | None:
    if raw is None:
        return None
    return {int(part) for part in raw.split(",") if part.strip()}


def parse_weight_grid(raw: str) -> list[tuple[float, float, float]]:
    result: list[tuple[float, float, float]] = []
    for entry in raw.split(";"):
        if not entry.strip():
            continue
        parts = [float(part) for part in entry.split(",")]
        if len(parts) != 3:
            raise ValueError(f"expected wx,wy,wtheta triple: {entry!r}")
        result.append((parts[0], parts[1], parts[2]))
    return result


def assignment_for_weights(
    start: list[dict[str, float]],
    target: list[dict[str, float]],
    weights: tuple[float, float, float],
) -> tuple[tuple[int, ...], float]:
    wx, wy, wtheta = weights
    count = len(start)
    costs = np.zeros((count, count))
    for row, first in enumerate(start):
        for column, second in enumerate(target):
            dx = first["x"] - second["x"]
            dy = first["y"] - second["y"]
            dtheta = angle_delta(first["theta"], second["theta"])
            costs[row, column] = wx * dx * dx + wy * dy * dy + wtheta * dtheta * dtheta
    rows, columns = linear_sum_assignment(costs)
    assignment = [-1] * count
    for row, column in zip(rows, columns, strict=True):
        assignment[row] = int(column)
    return tuple(assignment), float(costs[rows, columns].sum())


def apply_assignment(
    target: list[dict[str, float]], assignment: tuple[int, ...]
) -> list[dict[str, float]]:
    return [target[column] for column in assignment]


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--atlas-path", type=Path, default=Path("atlas/bounds.csv"))
    parser.add_argument(
        "--partial-envelope-csv",
        type=Path,
        default=Path("build/continuity-work/partial-open-bridge-envelopes.csv"),
    )
    parser.add_argument("--ranks", default="30,36")
    parser.add_argument("--samples", type=int, default=51)
    parser.add_argument(
        "--project-top",
        type=int,
        default=0,
        help="project this many best midpoint seeds; default only audits relabelled chords",
    )
    parser.add_argument("--maxiter", type=int, default=300)
    parser.add_argument("--contact-tolerance", type=float, default=-1.0e-7)
    parser.add_argument("--accept-tolerance", type=float, default=2.0e-6)
    parser.add_argument(
        "--weights",
        default=(
            "1,1,0.05;1,1,0;1,1,0.5;"
            "0.25,1,0.05;1,0.25,0.05;4,1,0.05;1,4,0.05;"
            "0.05,1,0.05;1,0.05,0.05;16,1,0.05;1,16,0.05"
        ),
    )
    parser.add_argument(
        "--summary-csv",
        type=Path,
        default=Path("build/continuity-work/partial-open-relabeling-sensitivity.csv"),
    )
    args = parser.parse_args()
    if args.samples < 2:
        parser.error("--samples must be at least 2")
    if args.project_top < 0:
        parser.error("--project-top must be non-negative")
    if args.maxiter < 1:
        parser.error("--maxiter must be positive")
    return args


def main() -> None:
    args = parse_args()
    rank_filter = parse_ranks(args.ranks)
    weights = parse_weight_grid(args.weights)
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
                    "status": "skipped",
                    "transform": "",
                    "weights": "",
                    "assignment_cost": "",
                    "direct_margin": "",
                    "mid_seed_margin": "",
                    "mid_projected_margin": "",
                    "message": left_error or right_error,
                }
            )
            continue

        candidates: list[dict[str, object]] = []
        seen: set[tuple[bool, bool, tuple[int, ...]]] = set()
        for reflect_x in (False, True):
            for reflect_y in (False, True):
                transform_name = (
                    ("reflect-x" if reflect_x else "identity-x")
                    + "/"
                    + ("reflect-y" if reflect_y else "identity-y")
                )
                transformed_right = transformed(right, reflect_x, reflect_y)
                for weight in weights:
                    assignment, cost = assignment_for_weights(left, transformed_right, weight)
                    key = (reflect_x, reflect_y, assignment)
                    if key in seen:
                        continue
                    seen.add(key)
                    relabelled = apply_assignment(transformed_right, assignment)
                    direct = audit_path(
                        left, relabelled, jump.crossing_a, jump.t_left, args.samples
                    )
                    midpoint = interpolate_squares(left, relabelled, 0.5)
                    mid_seed_margin, mid_seed_pair = min_pair_margin(midpoint)
                    candidates.append(
                        {
                            "rank": jump.rank,
                            "k": jump.k,
                            "status": "direct-only",
                            "transform": transform_name,
                            "weights": ",".join(f"{value:.12g}" for value in weight),
                            "assignment_cost": cost,
                            "direct_margin": float(direct["min_margin"]),
                            "direct_pair": direct["min_pair"],
                            "direct_fraction": float(direct["worst_fraction"]),
                            "mid_seed_margin": mid_seed_margin,
                            "mid_seed_pair": mid_seed_pair,
                            "mid_projected_margin": "",
                            "mid_projected_pair": "",
                            "mid_projected_width": "",
                            "mid_projected_height": "",
                            "optimizer_success": "",
                            "message": "",
                            "source": jump.source,
                            "_relabelled": relabelled,
                        }
                    )

        candidates.sort(
            key=lambda row: (
                -float(row["mid_seed_margin"]),
                -float(row["direct_margin"]),
                float(row["assignment_cost"]),
            )
        )
        for index, candidate in enumerate(candidates[: args.project_top]):
            midpoint = interpolate_squares(left, candidate["_relabelled"], 0.5)
            print(
                " ".join(
                    [
                        f"rank={jump.rank}",
                        f"candidate={index + 1}/{min(args.project_top, len(candidates))}",
                        f"transform={candidate['transform']}",
                        f"seed={float(candidate['mid_seed_margin']):.12g}",
                        "projecting=true",
                    ]
                ),
                flush=True,
            )
            result, projected, margin, pair, width, height = fast_project(
                midpoint,
                jump.crossing_a,
                jump.t_left,
                contact_tolerance=args.contact_tolerance,
                maxiter=args.maxiter,
            )
            candidate["mid_projected_margin"] = margin
            candidate["mid_projected_pair"] = f"{pair[0]}-{pair[1]}"
            candidate["mid_projected_width"] = width
            candidate["mid_projected_height"] = height
            candidate["optimizer_success"] = str(result.success).lower()
            valid = (
                margin >= -args.accept_tolerance
                and width <= jump.crossing_a + args.accept_tolerance
                and height <= jump.t_left + args.accept_tolerance
            )
            candidate["status"] = "midpoint-projected-valid" if valid else "midpoint-projected-invalid"
            candidate["message"] = str(result.message)
            print(
                " ".join(
                    [
                        f"rank={jump.rank}",
                        f"candidate={index + 1}/{min(args.project_top, len(candidates))}",
                        f"transform={candidate['transform']}",
                        f"seed={float(candidate['mid_seed_margin']):.12g}",
                        f"projected={margin:.12g}",
                        f"success={result.success}",
                    ]
                ),
                flush=True,
            )

        for candidate in candidates:
            relabelled = candidate.pop("_relabelled")
            assert relabelled is not None
            direct_pair = candidate["direct_pair"]
            seed_pair = candidate["mid_seed_pair"]
            rows.append(
                {
                    "rank": candidate["rank"],
                    "k": candidate["k"],
                    "status": candidate["status"],
                    "transform": candidate["transform"],
                    "weights": candidate["weights"],
                    "assignment_cost": f"{float(candidate['assignment_cost']):.12g}",
                    "direct_margin": f"{float(candidate['direct_margin']):.12g}",
                    "direct_pair": f"{direct_pair[0]}-{direct_pair[1]}",
                    "direct_fraction": f"{float(candidate['direct_fraction']):.12g}",
                    "mid_seed_margin": f"{float(candidate['mid_seed_margin']):.12g}",
                    "mid_seed_pair": f"{seed_pair[0]}-{seed_pair[1]}",
                    "mid_projected_margin": (
                        ""
                        if candidate["mid_projected_margin"] == ""
                        else f"{float(candidate['mid_projected_margin']):.12g}"
                    ),
                    "mid_projected_pair": candidate["mid_projected_pair"],
                    "mid_projected_width": (
                        ""
                        if candidate["mid_projected_width"] == ""
                        else f"{float(candidate['mid_projected_width']):.12g}"
                    ),
                    "mid_projected_height": (
                        ""
                        if candidate["mid_projected_height"] == ""
                        else f"{float(candidate['mid_projected_height']):.12g}"
                    ),
                    "optimizer_success": candidate["optimizer_success"],
                    "message": candidate["message"],
                    "source": candidate["source"],
                }
            )
        print(
            f"rank={jump.rank} candidates={len(candidates)} output_pending={args.summary_csv}",
            flush=True,
        )

    args.summary_csv.parent.mkdir(parents=True, exist_ok=True)
    fieldnames = [
        "rank",
        "k",
        "status",
        "transform",
        "weights",
        "assignment_cost",
        "direct_margin",
        "direct_pair",
        "direct_fraction",
        "mid_seed_margin",
        "mid_seed_pair",
        "mid_projected_margin",
        "mid_projected_pair",
        "mid_projected_width",
        "mid_projected_height",
        "optimizer_success",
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
