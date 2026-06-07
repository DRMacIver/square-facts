#!/usr/bin/env python3
"""Probe direct relabelled paths for partial-open envelope jumps.

For a partial-open bridge, the left endpoint construction fits in
``R_{a_left,T_left}`` and the right analytic branch crosses below ``T_left`` at
some ``crossing_a`` inside the next grid interval.  This script asks a narrow
configuration-space question: after relabelling the squares by a minimum-cost
matching, does straight-line interpolation connect those two packings inside
``R_{crossing_a,T_left}``?

This is deliberately only a first-pass path test.  A failure does not rule out
a nonlinear path or a different relabelling strategy.  The script writes only
under ``build/`` and does not update atlas data.
"""

from __future__ import annotations

import argparse
import csv
import math
import re
import sys
import warnings
from dataclasses import dataclass
from pathlib import Path

import numpy as np
from scipy.optimize import linear_sum_assignment, linprog, minimize_scalar

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from cell_squeeze_common import read_atlas
from cell_squeeze_formulas import (
    formula_record_for_cell,
    oriented_centers_for_cell,
    sheared_grid_centers,
)
from audit_jump_continuity_families import layered_ends_lengths
from construct_boundary_stack_squeezes import shifted_to_origin, span
from probe_height_relaxed_paths import interpolate_angle, interpolate_squares, min_pair_margin


@dataclass(frozen=True)
class Jump:
    rank: int
    k: int
    source: str
    a_left: float
    t_left: float
    crossing_a: float
    left_source: str


def read_jumps(path: Path) -> list[Jump]:
    jumps: list[Jump] = []
    with path.open(newline="") as stream:
        for raw in csv.DictReader(stream):
            jumps.append(
                Jump(
                    rank=int(raw["rank"]),
                    k=int(raw["k"]),
                    source=raw["source"],
                    a_left=float(raw["a_left"]),
                    t_left=float(raw["t_left"]),
                    crossing_a=float(raw["crossing_a"]),
                    left_source=raw["left_source"],
                )
            )
    return jumps


def shift(squares: list[dict[str, float]]) -> list[dict[str, float]]:
    return shifted_to_origin(
        [
            {"x": square["x"], "y": square["y"], "theta": square["theta"]}
            for square in squares
        ]
    )


def centers_to_squares(
    centers: list[tuple[float, float, float]], count: int
) -> list[dict[str, float]]:
    return shift(
        [
            {"x": x, "y": y, "theta": theta}
            for x, y, theta in centers[:count]
        ]
    )


def left_packing(jump: Jump, atlas_path: Path) -> tuple[str, list[dict[str, float]] | None]:
    atlas = read_atlas(atlas_path)
    cell = atlas.cell(
        int(round(jump.a_left * atlas.scale)),
        int(round(jump.t_left * atlas.scale)),
    )
    record = formula_record_for_cell(cell, atlas)
    if record is None:
        return f"left source {jump.left_source} could not be reconstructed", None
    oriented = oriented_centers_for_cell(record, cell)
    if oriented is None or len(oriented[0]) < jump.k:
        return f"left source {jump.left_source} has no oriented {jump.k}-packing", None
    return "", centers_to_squares(oriented[0], jump.k)


def layered_end_lp_centers_at_theta(
    lengths: list[int], width_cap: float, theta: float
) -> tuple[float, list[tuple[float, float, float]]] | None:
    rows = len(lengths)
    xmin_index = rows
    xmax_index = rows + 1
    ymin_index = rows + 2
    ymax_index = rows + 3
    variable_count = rows + 4

    cos_theta = math.cos(theta)
    sin_theta = math.sin(theta)

    objective = [0.0] * variable_count
    objective[ymin_index] = -1.0
    objective[ymax_index] = 1.0

    constraints: list[list[float]] = []
    bounds: list[float] = []

    for row, length in enumerate(lengths):
        for column in (0, length - 1):
            x_constant = cos_theta * column - sin_theta * row
            y_constant = sin_theta * column + cos_theta * row

            constraint = [0.0] * variable_count
            constraint[row] = cos_theta
            constraint[xmax_index] = -1.0
            constraints.append(constraint)
            bounds.append(-x_constant)

            constraint = [0.0] * variable_count
            constraint[row] = -cos_theta
            constraint[xmin_index] = 1.0
            constraints.append(constraint)
            bounds.append(x_constant)

            constraint = [0.0] * variable_count
            constraint[row] = sin_theta
            constraint[ymax_index] = -1.0
            constraints.append(constraint)
            bounds.append(-y_constant)

            constraint = [0.0] * variable_count
            constraint[row] = -sin_theta
            constraint[ymin_index] = 1.0
            constraints.append(constraint)
            bounds.append(y_constant)

    constraint = [0.0] * variable_count
    constraint[xmax_index] = 1.0
    constraint[xmin_index] = -1.0
    constraints.append(constraint)
    bounds.append(width_cap)

    variable_bounds = [(None, None)] * variable_count
    variable_bounds[0] = (0.0, 0.0)
    result = linprog(
        objective,
        A_ub=constraints,
        b_ub=bounds,
        bounds=variable_bounds,
        method="highs",
    )
    if not result.success:
        return None

    centers: list[tuple[float, float, float]] = []
    for row, length in enumerate(lengths):
        alpha = float(result.x[row])
        for column in range(length):
            centers.append(
                (
                    cos_theta * (column + alpha) - sin_theta * row,
                    sin_theta * (column + alpha) + cos_theta * row,
                    theta,
                )
            )
    return float(result.fun), centers


def layered_end_lp_centers(
    lengths: list[int], width_cap: float, angle_samples: int = 161
) -> list[tuple[float, float, float]] | None:
    lower = 1.0e-6
    upper = math.pi / 2.0 - 1.0e-6
    best: tuple[float, float] | None = None
    for index in range(angle_samples):
        theta = lower + index * (upper - lower) / (angle_samples - 1)
        placement = layered_end_lp_centers_at_theta(lengths, width_cap, theta)
        if placement is None:
            continue
        height, _ = placement
        if best is None or height < best[0]:
            best = (height, theta)
    if best is None:
        return None

    _, theta = best
    step = (upper - lower) / (angle_samples - 1)
    bracket_low = max(lower, theta - 2.0 * step)
    bracket_high = min(upper, theta + 2.0 * step)

    def objective(candidate_theta: float) -> float:
        placement = layered_end_lp_centers_at_theta(lengths, width_cap, candidate_theta)
        if placement is None:
            return float("inf")
        return placement[0]

    with warnings.catch_warnings():
        warnings.simplefilter("ignore", RuntimeWarning)
        refined = minimize_scalar(
            objective,
            bounds=(bracket_low, bracket_high),
            method="bounded",
            options={"xatol": 1.0e-12},
        )
    final_theta = float(refined.x) if refined.success else theta
    placement = layered_end_lp_centers_at_theta(lengths, width_cap, final_theta)
    if placement is None:
        return None
    return placement[1]


def right_packing(jump: Jump) -> tuple[str, list[dict[str, float]] | None]:
    if jump.source == "diagonal_chain":
        length = jump.k - 1
        theta = math.atan2(jump.t_left, jump.crossing_a)
        centers = [
            (index * math.cos(theta), index * math.sin(theta), theta)
            for index in range(length + 1)
        ]
        return "", centers_to_squares(centers, jump.k)

    match = re.fullmatch(r"sheared_grid:(\d+)x(\d+)", jump.source)
    if match is not None:
        rows = int(match.group(1))
        columns = int(match.group(2))
        centers = sheared_grid_centers(jump.crossing_a, jump.t_left, rows, columns)
        if centers is None:
            swapped = sheared_grid_centers(jump.t_left, jump.crossing_a, rows, columns)
            if swapped is not None:
                centers = [(y, x, math.pi / 2.0 - theta) for x, y, theta in swapped]
        if centers is None:
            return f"right source {jump.source} could not be reconstructed", None
        return "", centers_to_squares(centers, jump.k)

    layered_jump = type("LayeredJump", (), {"source": jump.source})()
    lengths = layered_ends_lengths(layered_jump)
    if lengths is not None:
        centers = layered_end_lp_centers(lengths, jump.crossing_a)
        if centers is None:
            return f"right source {jump.source} LP failed", None
        return "", centers_to_squares(centers, jump.k)

    return f"right source {jump.source} is not implemented", None


def angle_delta(first: float, second: float) -> float:
    delta = second - first
    while delta > math.pi / 2.0:
        delta -= math.pi
    while delta < -math.pi / 2.0:
        delta += math.pi
    return delta


def transformed(
    squares: list[dict[str, float]], reflect_x: bool, reflect_y: bool
) -> list[dict[str, float]]:
    width, height = span(squares)
    result: list[dict[str, float]] = []
    for square in squares:
        x = width - square["x"] if reflect_x else square["x"]
        y = height - square["y"] if reflect_y else square["y"]
        theta = square["theta"]
        if reflect_x:
            theta = math.pi - theta
        if reflect_y:
            theta = -theta
        result.append({"x": x, "y": y, "theta": theta})
    return shift(result)


def relabelled_target(
    start: list[dict[str, float]], target: list[dict[str, float]]
) -> tuple[list[dict[str, float]], float]:
    n = len(start)
    costs = np.zeros((n, n))
    for i, first in enumerate(start):
        for j, second in enumerate(target):
            dx = first["x"] - second["x"]
            dy = first["y"] - second["y"]
            dtheta = angle_delta(first["theta"], second["theta"])
            costs[i, j] = dx * dx + dy * dy + 0.05 * dtheta * dtheta
    rows, columns = linear_sum_assignment(costs)
    ordered = [target[0] for _ in range(n)]
    for row, column in zip(rows, columns, strict=True):
        ordered[row] = target[column]
    return ordered, float(costs[rows, columns].sum())


def audit_path(
    start: list[dict[str, float]],
    end: list[dict[str, float]],
    width_cap: float,
    height_cap: float,
    samples: int,
) -> dict[str, object]:
    min_margin = math.inf
    min_pair = (-1, -1)
    max_width = 0.0
    max_height = 0.0
    worst_fraction = 0.0
    for sample in range(samples):
        fraction = sample / (samples - 1)
        candidate = interpolate_squares(start, end, fraction)
        width, height = span(candidate)
        margin, pair = min_pair_margin(candidate)
        max_width = max(max_width, width)
        max_height = max(max_height, height)
        if margin < min_margin:
            min_margin = margin
            min_pair = pair
            worst_fraction = fraction
    return {
        "status": (
            "sampled-path-valid"
            if max_width <= width_cap + 1.0e-9
            and max_height <= height_cap + 1.0e-9
            and min_margin >= -1.0e-9
            else "sampled-path-overlap"
            if min_margin < -1.0e-9
            else "sampled-path-exceeds-box"
        ),
        "max_width": max_width,
        "max_height": max_height,
        "min_margin": min_margin,
        "min_pair": min_pair,
        "worst_fraction": worst_fraction,
    }


def best_path(
    start: list[dict[str, float]],
    target: list[dict[str, float]],
    width_cap: float,
    height_cap: float,
    samples: int,
) -> tuple[str, float, dict[str, object]]:
    best_name = ""
    best_cost = math.inf
    best_metrics: dict[str, object] | None = None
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
                best_tuple = (math.inf, math.inf, math.inf, math.inf)
            else:
                best_tuple = (
                    0 if best_metrics["status"] == "sampled-path-valid" else 1,
                    max(0.0, -float(best_metrics["min_margin"])),
                    max(0.0, float(best_metrics["max_width"]) - width_cap)
                    + max(0.0, float(best_metrics["max_height"]) - height_cap),
                    best_cost,
                )
            if key < best_tuple:
                best_name = name
                best_cost = cost
                best_metrics = metrics
    assert best_metrics is not None
    return best_name, best_cost, best_metrics


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--atlas-path", type=Path, default=Path("atlas/bounds.csv"))
    parser.add_argument(
        "--partial-envelope-csv",
        type=Path,
        default=Path("build/continuity-work/partial-open-bridge-envelopes.csv"),
    )
    parser.add_argument("--samples", type=int, default=101)
    parser.add_argument(
        "--output",
        type=Path,
        default=Path("build/continuity-work/partial-open-relabelled-paths.csv"),
    )
    args = parser.parse_args()
    if args.samples < 2:
        parser.error("--samples must be at least 2")
    return args


def main() -> None:
    args = parse_args()
    rows: list[dict[str, object]] = []
    for jump in read_jumps(args.partial_envelope_csv):
        left_error, left = left_packing(jump, args.atlas_path)
        right_error, right = right_packing(jump)
        if left is None or right is None:
            rows.append(
                {
                    "rank": jump.rank,
                    "k": jump.k,
                    "status": "skipped",
                    "transform": "",
                    "assignment_cost": "",
                    "max_width": "",
                    "max_height": "",
                    "min_margin": "",
                    "worst_pair": "",
                    "worst_fraction": "",
                    "width_cap": f"{jump.crossing_a:.12g}",
                    "height_cap": f"{jump.t_left:.12g}",
                    "note": left_error or right_error,
                }
            )
            continue
        transform, cost, metrics = best_path(
            left, right, jump.crossing_a, jump.t_left, args.samples
        )
        pair = metrics["min_pair"]
        rows.append(
            {
                "rank": jump.rank,
                "k": jump.k,
                "status": metrics["status"],
                "transform": transform,
                "assignment_cost": f"{cost:.12g}",
                "max_width": f"{float(metrics['max_width']):.12g}",
                "max_height": f"{float(metrics['max_height']):.12g}",
                "min_margin": f"{float(metrics['min_margin']):.12g}",
                "worst_pair": f"{pair[0]}-{pair[1]}",
                "worst_fraction": f"{float(metrics['worst_fraction']):.12g}",
                "width_cap": f"{jump.crossing_a:.12g}",
                "height_cap": f"{jump.t_left:.12g}",
                "note": f"{jump.left_source} to {jump.source}",
            }
        )

    args.output.parent.mkdir(parents=True, exist_ok=True)
    fieldnames = [
        "rank",
        "k",
        "status",
        "transform",
        "assignment_cost",
        "max_width",
        "max_height",
        "min_margin",
        "worst_pair",
        "worst_fraction",
        "width_cap",
        "height_cap",
        "note",
    ]
    with args.output.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=fieldnames, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    counts: dict[str, int] = {}
    for row in rows:
        counts[str(row["status"])] = counts.get(str(row["status"]), 0) + 1
    summary = " ".join(f"{status}={count}" for status, count in sorted(counts.items()))
    print(f"rows={len(rows)} {summary} output={args.output}")


if __name__ == "__main__":
    main()
