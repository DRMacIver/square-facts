#!/usr/bin/env python3
"""Probe fixed-orientation residual LP charts for boundary-stack jumps.

For the remaining boundary-stack jump candidates, the coupled row-offset model
is too rigid: it only allows the recursive residual rows to slide together.
This script relaxes the residual center positions completely while keeping the
square orientations fixed:

* the boundary stack is tilted to the full left grid width;
* the residual squares keep their original orientations;
* each residual center may move independently;
* a sampled separating axis is fixed for every square pair, making the
  endpoint feasibility problem linear.

The script samples separating-axis charts from the natural full-left-tilted
seed and from random residual jitters.  A feasible chart gives a genuine
fixed-orientation endpoint witness.  Failure only rules out the sampled charts,
not the full disjunctive fixed-orientation feasibility problem.  For infeasible
charts the script also solves a relaxed LP minimizing the uniform allowed
pair-overlap, giving a comparable obstruction scale for sampled charts.

This is exploratory continuity work.  It does not update atlas CSVs, import
bounds, certify witnesses, or participate in atlas closure.
"""

from __future__ import annotations

import argparse
import csv
import json
import math
import random
import sys
from dataclasses import dataclass
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from cell_squeeze_common import read_atlas
from cell_squeeze_formulas import formula_record_for_cell
from construct_boundary_stack_squeezes import (
    Candidate,
    minimum_margin,
    read_candidates,
    shifted_to_origin,
    span,
    support_radius,
)
from boundary_stack_coupled_residual_probe import JumpEndpoints, read_jump_endpoints


@dataclass(frozen=True)
class EndpointSeed:
    candidate: Candidate
    endpoints: JumpEndpoints
    boundary_count: int
    right_squares: tuple[dict[str, float], ...]
    squares: tuple[dict[str, float], ...]


def parse_rank_filter(raw: str | None) -> set[int] | None:
    if raw is None:
        return None
    return {int(part) for part in raw.split(",") if part.strip()}


def axes(square: dict[str, float]) -> tuple[tuple[float, float], tuple[float, float]]:
    theta = square["theta"]
    return (
        (math.cos(theta), math.sin(theta)),
        (-math.sin(theta), math.cos(theta)),
    )


def signed_axis_from_seed(
    first: dict[str, float],
    second: dict[str, float],
) -> tuple[float, float]:
    dx = second["x"] - first["x"]
    dy = second["y"] - first["y"]
    best: tuple[float, tuple[float, float]] | None = None
    for axis in axes(first) + axes(second):
        dot = dx * axis[0] + dy * axis[1]
        sign = 1.0 if dot >= 0.0 else -1.0
        direction = (sign * axis[0], sign * axis[1])
        margin = (
            dx * direction[0]
            + dy * direction[1]
            - support_radius(first, direction)
            - support_radius(second, direction)
        )
        if best is None or margin > best[0]:
            best = (margin, direction)
    assert best is not None
    return best[1]


def build_seed(atlas, endpoints_by_rank: dict[int, JumpEndpoints], candidate: Candidate) -> EndpointSeed:
    cell = atlas.cell(candidate.a_index, candidate.b_index)
    record = formula_record_for_cell(cell, atlas)
    if record is None:
        raise ValueError(f"no formula record for rank {candidate.rank}")
    endpoints = endpoints_by_rank[candidate.rank]
    integer_width = round(cell.a)
    columns = integer_width + 1
    boundary_count = candidate.rows * columns
    theta = math.acos(endpoints.a_left / endpoints.a_right)
    cos_theta = math.cos(theta)
    sin_theta = math.sin(theta)
    boundary = [
        {
            "x": column * cos_theta,
            "y": row / cos_theta + column * sin_theta,
            "theta": theta,
        }
        for row in range(candidate.rows)
        for column in range(columns)
    ]
    residual = [
        {
            "x": float(record.raw_squares[index]["x"]),
            "y": float(record.raw_squares[index]["y"]),
            "theta": float(record.raw_squares[index]["theta"]),
        }
        for index in record.square_indices[boundary_count:]
    ]
    residual = shifted_to_origin(residual)
    _, residual_height = span(residual)
    residual_shift_y = endpoints.t_left - residual_height
    squares = shifted_to_origin(
        boundary
        + [
            {
                "x": square["x"],
                "y": square["y"] + residual_shift_y,
                "theta": square["theta"],
            }
            for square in residual
        ]
    )
    return EndpointSeed(
        candidate=candidate,
        endpoints=endpoints,
        boundary_count=boundary_count,
        right_squares=tuple(
            shifted_to_origin(
                [
                    {
                        "x": float(record.raw_squares[index]["x"]),
                        "y": float(record.raw_squares[index]["y"]),
                        "theta": float(record.raw_squares[index]["theta"]),
                    }
                    for index in record.square_indices
                ]
            )
        ),
        squares=tuple(squares),
    )


def jittered_seed(seed: EndpointSeed, rng: random.Random, radius: float) -> tuple[dict[str, float], ...]:
    squares = [dict(square) for square in seed.squares]
    for index in range(seed.boundary_count, len(squares)):
        squares[index]["x"] += rng.uniform(-radius, radius)
        squares[index]["y"] += rng.uniform(-radius, radius)
    return tuple(shifted_to_origin(squares))


def variable_coefficients(
    index: int,
    direction: tuple[float, float],
    scale: float,
    seed: EndpointSeed,
    variable_count: int,
) -> tuple[list[float], float]:
    row = [0.0] * variable_count
    if index < seed.boundary_count:
        square = seed.squares[index]
        return row, scale * (
            square["x"] * direction[0] + square["y"] * direction[1]
        )
    residual_index = index - seed.boundary_count
    row[2 * residual_index] = scale * direction[0]
    row[2 * residual_index + 1] = scale * direction[1]
    return row, 0.0


def solve_chart(
    seed: EndpointSeed,
    chart_squares: tuple[dict[str, float], ...],
    coordinate_bound: float,
) -> tuple[list[dict[str, float]], str] | tuple[None, str]:
    square_count = len(seed.squares)
    residual_count = square_count - seed.boundary_count
    xmin = 2 * residual_count
    xmax = xmin + 1
    ymin = xmin + 2
    ymax = xmin + 3
    variable_count = 2 * residual_count + 4
    constraints: list[list[float]] = []
    bounds: list[float] = []

    def add(row: list[float], bound: float) -> None:
        constraints.append(row)
        bounds.append(bound)

    for index, square in enumerate(seed.squares):
        if index < seed.boundary_count:
            row = [0.0] * variable_count
            row[xmax] = -1.0
            add(row, -square["x"])

            row = [0.0] * variable_count
            row[xmin] = 1.0
            add(row, square["x"])

            row = [0.0] * variable_count
            row[ymax] = -1.0
            add(row, -square["y"])

            row = [0.0] * variable_count
            row[ymin] = 1.0
            add(row, square["y"])
        else:
            residual_index = index - seed.boundary_count
            x_var = 2 * residual_index
            y_var = x_var + 1

            row = [0.0] * variable_count
            row[x_var] = 1.0
            row[xmax] = -1.0
            add(row, 0.0)

            row = [0.0] * variable_count
            row[x_var] = -1.0
            row[xmin] = 1.0
            add(row, 0.0)

            row = [0.0] * variable_count
            row[y_var] = 1.0
            row[ymax] = -1.0
            add(row, 0.0)

            row = [0.0] * variable_count
            row[y_var] = -1.0
            row[ymin] = 1.0
            add(row, 0.0)

    row = [0.0] * variable_count
    row[xmax] = 1.0
    row[xmin] = -1.0
    add(row, seed.endpoints.a_left)

    row = [0.0] * variable_count
    row[ymax] = 1.0
    row[ymin] = -1.0
    add(row, seed.endpoints.t_left)

    for first_index in range(square_count):
        for second_index in range(first_index + 1, square_count):
            direction = signed_axis_from_seed(
                chart_squares[first_index], chart_squares[second_index]
            )
            first_radius = support_radius(seed.squares[first_index], direction)
            second_radius = support_radius(seed.squares[second_index], direction)
            first_row, first_constant = variable_coefficients(
                first_index, direction, -1.0, seed, variable_count
            )
            second_row, second_constant = variable_coefficients(
                second_index, direction, 1.0, seed, variable_count
            )
            row = [
                -(first_coefficient + second_coefficient)
                for first_coefficient, second_coefficient in zip(first_row, second_row)
            ]
            constant = first_constant + second_constant
            add(row, constant - first_radius - second_radius)

    objective = [0.0] * variable_count
    objective[ymax] = 1.0
    objective[ymin] = -1.0
    objective[xmax] += 1.0e-3
    objective[xmin] -= 1.0e-3
    variable_bounds = [(-coordinate_bound, coordinate_bound)] * variable_count
    result = linprog(
        objective,
        A_ub=np.array(constraints),
        b_ub=np.array(bounds),
        bounds=variable_bounds,
        method="highs",
    )
    if not result.success:
        return None, result.message

    z = result.x
    squares: list[dict[str, float]] = []
    for index, square in enumerate(seed.squares):
        if index < seed.boundary_count:
            squares.append(dict(square))
        else:
            residual_index = index - seed.boundary_count
            squares.append(
                {
                    "x": float(z[2 * residual_index]),
                    "y": float(z[2 * residual_index + 1]),
                    "theta": square["theta"],
                }
            )
    return shifted_to_origin(squares), "ok"


def solve_relaxed_chart(
    seed: EndpointSeed,
    chart_squares: tuple[dict[str, float], ...],
    coordinate_bound: float,
) -> tuple[float, list[dict[str, float]], str] | tuple[None, None, str]:
    square_count = len(seed.squares)
    residual_count = square_count - seed.boundary_count
    xmin = 2 * residual_count
    xmax = xmin + 1
    ymin = xmin + 2
    ymax = xmin + 3
    relaxation = xmin + 4
    variable_count = 2 * residual_count + 5
    constraints: list[list[float]] = []
    bounds: list[float] = []

    def add(row: list[float], bound: float) -> None:
        constraints.append(row)
        bounds.append(bound)

    for index, square in enumerate(seed.squares):
        if index < seed.boundary_count:
            row = [0.0] * variable_count
            row[xmax] = -1.0
            add(row, -square["x"])

            row = [0.0] * variable_count
            row[xmin] = 1.0
            add(row, square["x"])

            row = [0.0] * variable_count
            row[ymax] = -1.0
            add(row, -square["y"])

            row = [0.0] * variable_count
            row[ymin] = 1.0
            add(row, square["y"])
        else:
            residual_index = index - seed.boundary_count
            x_var = 2 * residual_index
            y_var = x_var + 1
            for kind in range(4):
                row = [0.0] * variable_count
                if kind == 0:
                    row[x_var] = 1.0
                    row[xmax] = -1.0
                elif kind == 1:
                    row[x_var] = -1.0
                    row[xmin] = 1.0
                elif kind == 2:
                    row[y_var] = 1.0
                    row[ymax] = -1.0
                else:
                    row[y_var] = -1.0
                    row[ymin] = 1.0
                add(row, 0.0)

    row = [0.0] * variable_count
    row[xmax] = 1.0
    row[xmin] = -1.0
    add(row, seed.endpoints.a_left)

    row = [0.0] * variable_count
    row[ymax] = 1.0
    row[ymin] = -1.0
    add(row, seed.endpoints.t_left)

    def variable_coefficients(
        index: int, direction: tuple[float, float], scale: float
    ) -> tuple[list[float], float]:
        row = [0.0] * variable_count
        if index < seed.boundary_count:
            square = seed.squares[index]
            return row, scale * (
                square["x"] * direction[0] + square["y"] * direction[1]
            )
        residual_index = index - seed.boundary_count
        row[2 * residual_index] = scale * direction[0]
        row[2 * residual_index + 1] = scale * direction[1]
        return row, 0.0

    for first_index in range(square_count):
        for second_index in range(first_index + 1, square_count):
            direction = signed_axis_from_seed(
                chart_squares[first_index], chart_squares[second_index]
            )
            first_radius = support_radius(seed.squares[first_index], direction)
            second_radius = support_radius(seed.squares[second_index], direction)
            first_row, first_constant = variable_coefficients(
                first_index, direction, -1.0
            )
            second_row, second_constant = variable_coefficients(
                second_index, direction, 1.0
            )
            row = [
                -(first_coefficient + second_coefficient)
                for first_coefficient, second_coefficient in zip(first_row, second_row)
            ]
            row[relaxation] = -1.0
            add(row, first_constant + second_constant - first_radius - second_radius)

    objective = [0.0] * variable_count
    objective[relaxation] = 1.0
    objective[ymax] += 1.0e-6
    objective[ymin] -= 1.0e-6
    result = linprog(
        objective,
        A_ub=np.array(constraints),
        b_ub=np.array(bounds),
        bounds=[(-coordinate_bound, coordinate_bound)] * (variable_count - 1)
        + [(0.0, None)],
        method="highs",
    )
    if not result.success:
        return None, None, result.message

    z = result.x
    squares: list[dict[str, float]] = []
    for index, square in enumerate(seed.squares):
        if index < seed.boundary_count:
            squares.append(dict(square))
        else:
            residual_index = index - seed.boundary_count
            squares.append(
                {
                    "x": float(z[2 * residual_index]),
                    "y": float(z[2 * residual_index + 1]),
                    "theta": square["theta"],
                }
            )
    return float(z[relaxation]), shifted_to_origin(squares), "ok"


def witness_json(seed: EndpointSeed, squares: list[dict[str, float]]) -> dict[str, object]:
    width, height = span(squares)
    margin, pair = minimum_margin(squares)
    return {
        "a": width,
        "b": height,
        "n": len(squares),
        "valid": margin >= -1.0e-9,
        "source": f"fixed_orientation_lp_chart:{seed.candidate.source}",
        "squares": squares,
        "probe": {
            "rank": seed.candidate.rank,
            "k": seed.candidate.k,
            "target_a": seed.endpoints.a_left,
            "target_b": seed.endpoints.t_left,
            "min_margin": margin,
            "margin_pair": list(pair),
        },
    }


def linear_path_metrics(
    seed: EndpointSeed, endpoint_squares: list[dict[str, float]], samples: int
) -> tuple[float, float, float, tuple[int, int]]:
    max_width = -math.inf
    max_height = -math.inf
    min_margin = math.inf
    min_pair = (-1, -1)
    for index in range(samples):
        fraction = index / (samples - 1) if samples > 1 else 1.0
        squares = shifted_to_origin(
            [
                {
                    "x": (1.0 - fraction) * start["x"] + fraction * end["x"],
                    "y": (1.0 - fraction) * start["y"] + fraction * end["y"],
                    "theta": (1.0 - fraction) * start["theta"]
                    + fraction * end["theta"],
                }
                for start, end in zip(seed.right_squares, endpoint_squares, strict=True)
            ]
        )
        width, height = span(squares)
        margin, pair = minimum_margin(squares)
        max_width = max(max_width, width)
        max_height = max(max_height, height)
        if margin < min_margin:
            min_margin = margin
            min_pair = pair
    return max_width, max_height, min_margin, min_pair


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--atlas-path", type=Path, default=Path("atlas/bounds.csv"))
    parser.add_argument(
        "--classification-csv",
        type=Path,
        default=Path("build/continuity-work/atlas-jump-candidate-classification.csv"),
    )
    parser.add_argument("--ranks", default=None)
    parser.add_argument("--charts", type=int, default=250)
    parser.add_argument("--jitter", type=float, default=0.35)
    parser.add_argument("--seed", type=int, default=20260607)
    parser.add_argument("--coordinate-bound", type=float, default=10.0)
    parser.add_argument("--path-samples", type=int, default=101)
    parser.add_argument(
        "--summary-csv",
        type=Path,
        default=Path("build/continuity-work/boundary-stack-fixed-orientation-lp.csv"),
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=Path("build/continuity-work/boundary-stack-fixed-orientation-lp"),
    )
    parser.add_argument("--write-witnesses", action="store_true")
    args = parser.parse_args()
    if args.charts < 1:
        parser.error("--charts must be positive")
    if args.jitter < 0.0:
        parser.error("--jitter must be nonnegative")
    return args


def main() -> None:
    args = parse_args()
    atlas = read_atlas(args.atlas_path)
    endpoints_by_rank = read_jump_endpoints(args.classification_csv)
    rank_filter = parse_rank_filter(args.ranks)
    candidates = [
        candidate
        for candidate in read_candidates(args.classification_csv, atlas.scale)
        if rank_filter is None or candidate.rank in rank_filter
    ]
    rng = random.Random(args.seed)
    args.summary_csv.parent.mkdir(parents=True, exist_ok=True)
    if args.write_witnesses:
        args.out_dir.mkdir(parents=True, exist_ok=True)

    fieldnames = [
        "rank",
        "k",
        "status",
        "charts_tried",
        "width",
        "height",
        "min_margin",
        "margin_pair",
        "linear_path_max_width",
        "linear_path_max_height",
        "linear_path_min_margin",
        "linear_path_margin_pair",
        "best_relaxed_overlap",
        "best_relaxed_width",
        "best_relaxed_height",
        "best_relaxed_margin",
        "best_relaxed_pair",
        "witness",
        "source",
        "message",
    ]
    with args.summary_csv.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=fieldnames)
        writer.writeheader()
        for candidate in candidates:
            seed = build_seed(atlas, endpoints_by_rank, candidate)
            best_margin = -math.inf
            best_dimensions = ("", "")
            best_pair = ""
            best_path_metrics = ("", "", "", "")
            best_relaxed_overlap = math.inf
            best_relaxed_metrics = ("", "", "", "")
            witness_path = ""
            status = "infeasible-sampled-charts"
            message = ""
            for chart_index in range(args.charts):
                chart = (
                    seed.squares
                    if chart_index == 0
                    else jittered_seed(seed, rng, args.jitter)
                )
                squares, solve_message = solve_chart(
                    seed, chart, args.coordinate_bound
                )
                if squares is None:
                    message = solve_message
                    relaxed_overlap, relaxed_squares, relaxed_message = solve_relaxed_chart(
                        seed, chart, args.coordinate_bound
                    )
                    if relaxed_squares is not None and relaxed_overlap is not None:
                        relaxed_width, relaxed_height = span(relaxed_squares)
                        relaxed_margin, relaxed_pair = minimum_margin(relaxed_squares)
                        if relaxed_overlap < best_relaxed_overlap:
                            best_relaxed_overlap = relaxed_overlap
                            best_relaxed_metrics = (
                                f"{relaxed_width:.12g}",
                                f"{relaxed_height:.12g}",
                                f"{relaxed_margin:.12g}",
                                f"{relaxed_pair[0]}-{relaxed_pair[1]}",
                            )
                    else:
                        message = relaxed_message
                    continue
                width, height = span(squares)
                margin, pair = minimum_margin(squares)
                if margin > best_margin:
                    best_margin = margin
                    best_dimensions = (f"{width:.12g}", f"{height:.12g}")
                    best_pair = f"{pair[0]}-{pair[1]}"
                if (
                    width <= seed.endpoints.a_left + 1.0e-9
                    and height <= seed.endpoints.t_left + 1.0e-9
                    and margin >= -1.0e-9
                ):
                    status = "lp-endpoint-fit"
                    path_width, path_height, path_margin, path_pair = linear_path_metrics(
                        seed, squares, args.path_samples
                    )
                    best_path_metrics = (
                        f"{path_width:.12g}",
                        f"{path_height:.12g}",
                        f"{path_margin:.12g}",
                        f"{path_pair[0]}-{path_pair[1]}",
                    )
                    if args.write_witnesses:
                        output = (
                            args.out_dir
                            / f"{candidate.stem}-fixed-orientation-lp.json"
                        )
                        output.write_text(
                            json.dumps(
                                witness_json(seed, squares),
                                indent=2,
                                sort_keys=True,
                            )
                            + "\n"
                        )
                        witness_path = str(output)
                    break
            writer.writerow(
                {
                    "rank": candidate.rank,
                    "k": candidate.k,
                    "status": status,
                    "charts_tried": chart_index + 1,
                    "width": best_dimensions[0],
                    "height": best_dimensions[1],
                    "min_margin": (
                        "" if best_margin == -math.inf else f"{best_margin:.12g}"
                    ),
                    "margin_pair": best_pair,
                    "linear_path_max_width": best_path_metrics[0],
                    "linear_path_max_height": best_path_metrics[1],
                    "linear_path_min_margin": best_path_metrics[2],
                    "linear_path_margin_pair": best_path_metrics[3],
                    "best_relaxed_overlap": (
                        ""
                        if best_relaxed_overlap == math.inf
                        else f"{best_relaxed_overlap:.12g}"
                    ),
                    "best_relaxed_width": best_relaxed_metrics[0],
                    "best_relaxed_height": best_relaxed_metrics[1],
                    "best_relaxed_margin": best_relaxed_metrics[2],
                    "best_relaxed_pair": best_relaxed_metrics[3],
                    "witness": witness_path,
                    "source": candidate.source,
                    "message": message if status != "lp-endpoint-fit" else "",
                }
            )
            print(
                " ".join(
                    [
                        f"rank={candidate.rank}",
                        f"status={status}",
                        f"charts={chart_index + 1}",
                        f"best_margin={best_margin:.12g}",
                        f"relaxed_overlap={best_relaxed_overlap:.12g}",
                        f"witness={witness_path or '-'}",
                    ]
                ),
                flush=True,
            )


if __name__ == "__main__":
    main()
