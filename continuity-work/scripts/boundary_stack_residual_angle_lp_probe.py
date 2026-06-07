#!/usr/bin/env python3
"""Probe boundary-stack endpoint fits with a common residual angle.

The fixed-orientation LP probe leaves four boundary-stack jumps with only
local-left evidence.  This script adds one degree of freedom: the recursively
generated residual block keeps a common orientation, but that orientation is
scanned over a small interval.  For each sampled residual angle, residual
centers may move independently and a separating-axis LP checks the full
left-endpoint rectangle.

The output is exploratory endpoint evidence.  A successful endpoint is not by
itself a continuous bridge; the script also audits the naive labelled linear
path from the original right witness to the endpoint.
"""

from __future__ import annotations

import argparse
import csv
import json
import math
import sys
from dataclasses import dataclass
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from boundary_stack_coupled_residual_probe import JumpEndpoints, read_jump_endpoints
from boundary_stack_fixed_orientation_lp_probe import signed_axis_from_seed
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
from probe_height_relaxed_paths import interpolate_squares, min_pair_margin


@dataclass(frozen=True)
class ResidualAngleModel:
    candidate: Candidate
    endpoints: JumpEndpoints
    boundary_count: int
    boundary: tuple[dict[str, float], ...]
    residual_template: tuple[dict[str, float], ...]
    right_squares: tuple[dict[str, float], ...]
    theta0: float


def parse_rank_filter(raw: str | None) -> set[int] | None:
    if raw is None:
        return None
    return {int(part) for part in raw.split(",") if part.strip()}


def build_model(atlas, endpoints_by_rank: dict[int, JumpEndpoints], candidate: Candidate) -> ResidualAngleModel:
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
    boundary = tuple(
        {
            "x": column * cos_theta,
            "y": row / cos_theta + column * sin_theta,
            "theta": theta,
        }
        for row in range(candidate.rows)
        for column in range(columns)
    )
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
    theta0 = residual[0]["theta"]
    return ResidualAngleModel(
        candidate=candidate,
        endpoints=endpoints,
        boundary_count=boundary_count,
        boundary=boundary,
        residual_template=tuple(
            {
                "x": square["x"],
                "y": square["y"] + residual_shift_y,
                "theta": theta0,
            }
            for square in residual
        ),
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
        theta0=theta0,
    )


def seed_for_angle(model: ResidualAngleModel, phi: float) -> list[dict[str, float]]:
    return shifted_to_origin(
        list(model.boundary)
        + [
            {"x": square["x"], "y": square["y"], "theta": phi}
            for square in model.residual_template
        ]
    )


def solve_angle(
    model: ResidualAngleModel,
    phi: float,
    *,
    relaxed: bool,
    coordinate_bound: float,
) -> tuple[float, list[dict[str, float]], str] | tuple[None, None, str]:
    seed = seed_for_angle(model, phi)
    square_count = len(seed)
    residual_count = square_count - model.boundary_count
    xmin = 2 * residual_count
    xmax = xmin + 1
    ymin = xmin + 2
    ymax = xmin + 3
    relaxation = ymax + 1
    variable_count = 2 * residual_count + 4 + (1 if relaxed else 0)
    constraints: list[list[float]] = []
    bounds: list[float] = []

    def add(row: list[float], bound: float) -> None:
        constraints.append(row)
        bounds.append(bound)

    for index, square in enumerate(seed):
        if index < model.boundary_count:
            for kind in range(4):
                row = [0.0] * variable_count
                if kind == 0:
                    row[xmax] = -1.0
                    bound = -square["x"]
                elif kind == 1:
                    row[xmin] = 1.0
                    bound = square["x"]
                elif kind == 2:
                    row[ymax] = -1.0
                    bound = -square["y"]
                else:
                    row[ymin] = 1.0
                    bound = square["y"]
                add(row, bound)
        else:
            residual_index = index - model.boundary_count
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
    add(row, model.endpoints.a_left)

    row = [0.0] * variable_count
    row[ymax] = 1.0
    row[ymin] = -1.0
    add(row, model.endpoints.t_left)

    def variable_coefficients(
        index: int, direction: tuple[float, float], scale: float
    ) -> tuple[list[float], float]:
        row = [0.0] * variable_count
        if index < model.boundary_count:
            square = seed[index]
            return row, scale * (
                square["x"] * direction[0] + square["y"] * direction[1]
            )
        residual_index = index - model.boundary_count
        row[2 * residual_index] = scale * direction[0]
        row[2 * residual_index + 1] = scale * direction[1]
        return row, 0.0

    for first_index in range(square_count):
        for second_index in range(first_index + 1, square_count):
            direction = signed_axis_from_seed(seed[first_index], seed[second_index])
            required = support_radius(seed[first_index], direction) + support_radius(
                seed[second_index], direction
            )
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
            if relaxed:
                row[relaxation] = -1.0
            add(row, first_constant + second_constant - required)

    objective = [0.0] * variable_count
    if relaxed:
        objective[relaxation] = 1.0
    else:
        objective[ymax] = 1.0
        objective[ymin] = -1.0

    result = linprog(
        objective,
        A_ub=np.array(constraints),
        b_ub=np.array(bounds),
        bounds=[(-coordinate_bound, coordinate_bound)] * (variable_count - (1 if relaxed else 0))
        + ([(0.0, None)] if relaxed else []),
        method="highs",
    )
    if not result.success:
        return None, None, result.message

    z = result.x
    squares: list[dict[str, float]] = []
    for index, square in enumerate(seed):
        if index < model.boundary_count:
            squares.append(dict(square))
        else:
            residual_index = index - model.boundary_count
            squares.append(
                {
                    "x": float(z[2 * residual_index]),
                    "y": float(z[2 * residual_index + 1]),
                    "theta": phi,
                }
            )
    return (
        float(z[relaxation]) if relaxed else 0.0,
        shifted_to_origin(squares),
        "ok",
    )


def linear_path_metrics(
    model: ResidualAngleModel, endpoint: list[dict[str, float]], samples: int
) -> tuple[float, float, float, tuple[int, int]]:
    min_margin = math.inf
    min_pair = (-1, -1)
    max_width = 0.0
    max_height = 0.0
    for sample in range(samples):
        fraction = sample / (samples - 1)
        squares = interpolate_squares(list(model.right_squares), endpoint, fraction)
        margin, pair = min_pair_margin(squares)
        width, height = span(squares)
        max_width = max(max_width, width)
        max_height = max(max_height, height)
        if margin < min_margin:
            min_margin = margin
            min_pair = pair
    return max_width, max_height, min_margin, min_pair


def witness_json(
    model: ResidualAngleModel,
    squares: list[dict[str, float]],
    angle_delta: float,
) -> dict[str, object]:
    width, height = span(squares)
    margin, pair = minimum_margin(squares)
    return {
        "a": width,
        "b": height,
        "n": len(squares),
        "valid": margin >= -1.0e-9,
        "source": f"residual_angle_lp_endpoint:{model.candidate.source}",
        "squares": squares,
        "probe": {
            "rank": model.candidate.rank,
            "k": model.candidate.k,
            "target_a": model.endpoints.a_left,
            "target_b": model.endpoints.t_left,
            "angle_delta": angle_delta,
            "residual_angle": model.theta0 + angle_delta,
            "min_margin": margin,
            "margin_pair": list(pair),
        },
    }


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--atlas-path", type=Path, default=Path("atlas/bounds.csv"))
    parser.add_argument(
        "--classification-csv",
        type=Path,
        default=Path("build/continuity-work/atlas-jump-candidate-classification.csv"),
    )
    parser.add_argument("--ranks", default="4,5,16,19")
    parser.add_argument("--angle-min", type=float, default=-0.4)
    parser.add_argument("--angle-max", type=float, default=0.4)
    parser.add_argument("--angle-samples", type=int, default=161)
    parser.add_argument("--path-samples", type=int, default=101)
    parser.add_argument("--coordinate-bound", type=float, default=10.0)
    parser.add_argument(
        "--summary-csv",
        type=Path,
        default=Path("build/continuity-work/boundary-stack-residual-angle-lp.csv"),
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=Path("build/continuity-work/boundary-stack-residual-angle-lp"),
    )
    parser.add_argument("--write-witnesses", action="store_true")
    args = parser.parse_args()
    if args.angle_samples < 2:
        parser.error("--angle-samples must be at least 2")
    if args.path_samples < 2:
        parser.error("--path-samples must be at least 2")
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
    args.summary_csv.parent.mkdir(parents=True, exist_ok=True)
    if args.write_witnesses:
        args.out_dir.mkdir(parents=True, exist_ok=True)

    fieldnames = [
        "rank",
        "k",
        "status",
        "angle_delta",
        "residual_angle",
        "width",
        "height",
        "min_margin",
        "margin_pair",
        "linear_path_max_width",
        "linear_path_max_height",
        "linear_path_min_margin",
        "linear_path_margin_pair",
        "best_relaxed_overlap",
        "best_relaxed_angle_delta",
        "best_relaxed_width",
        "best_relaxed_height",
        "best_relaxed_margin",
        "best_relaxed_pair",
        "witness",
        "source",
    ]
    rows: list[dict[str, object]] = []
    for candidate in candidates:
        model = build_model(atlas, endpoints_by_rank, candidate)
        best_relaxed = (math.inf, "", "", "", "", "")
        row: dict[str, object] | None = None
        for angle_delta in np.linspace(args.angle_min, args.angle_max, args.angle_samples):
            angle_delta = float(angle_delta)
            phi = model.theta0 + angle_delta
            _, squares, _ = solve_angle(
                model, phi, relaxed=False, coordinate_bound=args.coordinate_bound
            )
            if squares is not None:
                width, height = span(squares)
                margin, pair = minimum_margin(squares)
                path_width, path_height, path_margin, path_pair = linear_path_metrics(
                    model, squares, args.path_samples
                )
                witness_path = ""
                if args.write_witnesses:
                    output = (
                        args.out_dir
                        / f"rank{candidate.rank:02d}-k{candidate.k}-residual-angle-lp.json"
                    )
                    output.write_text(
                        json.dumps(
                            witness_json(model, squares, angle_delta),
                            indent=2,
                            sort_keys=True,
                        )
                        + "\n"
                    )
                    witness_path = str(output)
                row = {
                    "rank": candidate.rank,
                    "k": candidate.k,
                    "status": "residual-angle-endpoint-fit",
                    "angle_delta": f"{angle_delta:.12g}",
                    "residual_angle": f"{phi:.12g}",
                    "width": f"{width:.12g}",
                    "height": f"{height:.12g}",
                    "min_margin": f"{margin:.12g}",
                    "margin_pair": f"{pair[0]}-{pair[1]}",
                    "linear_path_max_width": f"{path_width:.12g}",
                    "linear_path_max_height": f"{path_height:.12g}",
                    "linear_path_min_margin": f"{path_margin:.12g}",
                    "linear_path_margin_pair": f"{path_pair[0]}-{path_pair[1]}",
                    "best_relaxed_overlap": "",
                    "best_relaxed_angle_delta": "",
                    "best_relaxed_width": "",
                    "best_relaxed_height": "",
                    "best_relaxed_margin": "",
                    "best_relaxed_pair": "",
                    "witness": witness_path,
                    "source": candidate.source,
                }
                break
            relaxed_overlap, relaxed_squares, _ = solve_angle(
                model, phi, relaxed=True, coordinate_bound=args.coordinate_bound
            )
            if relaxed_squares is not None and relaxed_overlap is not None:
                width, height = span(relaxed_squares)
                margin, pair = minimum_margin(relaxed_squares)
                if relaxed_overlap < best_relaxed[0]:
                    best_relaxed = (
                        relaxed_overlap,
                        f"{angle_delta:.12g}",
                        f"{width:.12g}",
                        f"{height:.12g}",
                        f"{margin:.12g}",
                        f"{pair[0]}-{pair[1]}",
                    )
        if row is None:
            row = {
                "rank": candidate.rank,
                "k": candidate.k,
                "status": "no-residual-angle-endpoint-fit",
                "angle_delta": "",
                "residual_angle": "",
                "width": "",
                "height": "",
                "min_margin": "",
                "margin_pair": "",
                "linear_path_max_width": "",
                "linear_path_max_height": "",
                "linear_path_min_margin": "",
                "linear_path_margin_pair": "",
                "best_relaxed_overlap": (
                    "" if best_relaxed[0] == math.inf else f"{best_relaxed[0]:.12g}"
                ),
                "best_relaxed_angle_delta": best_relaxed[1],
                "best_relaxed_width": best_relaxed[2],
                "best_relaxed_height": best_relaxed[3],
                "best_relaxed_margin": best_relaxed[4],
                "best_relaxed_pair": best_relaxed[5],
                "witness": "",
                "source": candidate.source,
            }
        rows.append(row)
        print(
            " ".join(
                [
                    f"rank={row['rank']}",
                    f"status={row['status']}",
                    f"angle_delta={row['angle_delta'] or row['best_relaxed_angle_delta']}",
                    f"margin={row['min_margin'] or row['best_relaxed_margin']}",
                    f"relaxed={row['best_relaxed_overlap']}",
                ]
            ),
            flush=True,
        )

    with args.summary_csv.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=fieldnames, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


if __name__ == "__main__":
    main()
