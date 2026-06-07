#!/usr/bin/env python3
"""Probe residual angle splits for the rank 19 boundary-stack jump.

Rank 19 is the only boundary-stack jump that still has no full left-endpoint
fit from the tested models.  The common residual-angle LP improves it but
still needs about ``0.0097`` uniform overlap relaxation.  This script allows
the three residual rows, and optionally the individual residual squares, to
take independent orientation offsets and samples the resulting endpoint LP
charts.

This is exploratory negative evidence.  It writes a summary CSV under
``build/`` and does not update atlas data.
"""

from __future__ import annotations

import argparse
import csv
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

from boundary_stack_coupled_residual_probe import read_jump_endpoints
from boundary_stack_fixed_orientation_lp_probe import signed_axis_from_seed
from cell_squeeze_common import read_atlas
from cell_squeeze_formulas import formula_record_for_cell
from construct_boundary_stack_squeezes import (
    read_candidates,
    shifted_to_origin,
    span,
    minimum_margin,
    support_radius,
)


@dataclass(frozen=True)
class Rank19Model:
    boundary_count: int
    endpoint_a: float
    endpoint_b: float
    boundary: tuple[dict[str, float], ...]
    residual_template: tuple[dict[str, float], ...]
    row_for_residual: tuple[int, ...]
    theta0: float


def build_model(atlas_path: Path, classification_csv: Path) -> Rank19Model:
    atlas = read_atlas(atlas_path)
    endpoints = read_jump_endpoints(classification_csv)[19]
    candidates = {
        candidate.rank: candidate
        for candidate in read_candidates(classification_csv, atlas.scale)
    }
    candidate = candidates[19]
    cell = atlas.cell(candidate.a_index, candidate.b_index)
    record = formula_record_for_cell(cell, atlas)
    if record is None:
        raise SystemExit("rank 19 formula record could not be reconstructed")

    columns = round(cell.a) + 1
    boundary_count = candidate.rows * columns
    boundary_theta = math.acos(endpoints.a_left / endpoints.a_right)
    cos_theta = math.cos(boundary_theta)
    sin_theta = math.sin(boundary_theta)
    boundary = tuple(
        {
            "x": column * cos_theta,
            "y": row / cos_theta + column * sin_theta,
            "theta": boundary_theta,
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

    row_keys: list[float] = []
    row_for_residual: list[int] = []
    for square in residual:
        for index, key in enumerate(row_keys):
            if abs(square["y"] - key) <= 1.0e-8:
                row_for_residual.append(index)
                break
        else:
            row_for_residual.append(len(row_keys))
            row_keys.append(square["y"])
    ordering = {
        old: new for new, old in enumerate(sorted(range(len(row_keys)), key=row_keys.__getitem__))
    }

    return Rank19Model(
        boundary_count=boundary_count,
        endpoint_a=endpoints.a_left,
        endpoint_b=endpoints.t_left,
        boundary=boundary,
        residual_template=tuple(
            {
                "x": square["x"],
                "y": square["y"] + residual_shift_y,
                "theta": theta0,
            }
            for square in residual
        ),
        row_for_residual=tuple(ordering[row] for row in row_for_residual),
        theta0=theta0,
    )


def solve_offsets(
    model: Rank19Model, offsets: tuple[float, ...], relaxed: bool
) -> tuple[float, float, float, float, tuple[int, int]] | None:
    if len(offsets) == len(model.residual_template):
        residual_offsets = offsets
    else:
        residual_offsets = tuple(
            offsets[model.row_for_residual[index]]
            for index in range(len(model.residual_template))
        )
    seed = shifted_to_origin(
        list(model.boundary)
        + [
            {
                "x": square["x"],
                "y": square["y"],
                "theta": model.theta0 + residual_offsets[index],
            }
            for index, square in enumerate(model.residual_template)
        ]
    )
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
    add(row, model.endpoint_a)

    row = [0.0] * variable_count
    row[ymax] = 1.0
    row[ymin] = -1.0
    add(row, model.endpoint_b)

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
        bounds=[(-10.0, 10.0)] * (variable_count - (1 if relaxed else 0))
        + ([(0.0, None)] if relaxed else []),
        method="highs",
    )
    if not result.success:
        return None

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
                    "theta": square["theta"],
                }
            )
    squares = shifted_to_origin(squares)
    width, height = span(squares)
    margin, pair = minimum_margin(squares)
    return (
        float(z[relaxation]) if relaxed else 0.0,
        width,
        height,
        margin,
        pair,
    )


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--atlas-path", type=Path, default=Path("atlas/bounds.csv"))
    parser.add_argument(
        "--classification-csv",
        type=Path,
        default=Path("build/continuity-work/atlas-jump-candidate-classification.csv"),
    )
    parser.add_argument("--samples", type=int, default=500)
    parser.add_argument("--individual-samples", type=int, default=1250)
    parser.add_argument("--seed", type=int, default=20260607)
    parser.add_argument("--angle-radius", type=float, default=0.6)
    parser.add_argument(
        "--summary-csv",
        type=Path,
        default=Path("build/continuity-work/boundary-stack-rank19-row-angle.csv"),
    )
    return parser.parse_args()


def main() -> None:
    args = parse_args()
    rng = random.Random(args.seed)
    model = build_model(args.atlas_path, args.classification_csv)
    row_count = max(model.row_for_residual) + 1
    candidates: list[tuple[str, tuple[float, ...]]] = []
    for common in (-0.4, -0.325, -0.2, 0.0, 0.2, 0.4):
        candidates.append(("row", tuple([common] * row_count)))
    for first in (-0.4, -0.2, 0.0, 0.2):
        for second in (-0.4, -0.2, 0.0, 0.2):
            for third in (-0.4, -0.2, 0.0, 0.2):
                candidates.append(("row", (first, second, third)))
    for _ in range(args.samples):
        candidates.append(
            (
                "row",
                tuple(
                    rng.uniform(-args.angle_radius, args.angle_radius)
                    for _ in range(row_count)
                ),
            )
        )
    base = tuple([-0.325] * len(model.residual_template))
    candidates.append(("individual", base))
    for amplitude in (0.05, 0.1, 0.2, 0.4):
        for index in range(len(model.residual_template)):
            offsets = list(base)
            offsets[index] += amplitude
            candidates.append(("individual", tuple(offsets)))
            offsets = list(base)
            offsets[index] -= amplitude
            candidates.append(("individual", tuple(offsets)))
    for sigma in (0.03, 0.06, 0.12, 0.24, 0.4):
        for _ in range(args.individual_samples // 5):
            candidates.append(
                (
                    "individual",
                    tuple(
                        max(
                            -args.angle_radius,
                            min(args.angle_radius, -0.325 + rng.gauss(0.0, sigma)),
                        )
                        for _ in range(len(model.residual_template))
                    ),
                )
            )

    exact_fit: tuple[
        float, float, float, float, tuple[int, int], str, tuple[float, ...]
    ] | None = None
    best_relaxed: tuple[
        float, float, float, float, tuple[int, int], str, tuple[float, ...]
    ] | None = None
    for mode, offsets in candidates:
        exact = solve_offsets(model, offsets, relaxed=False)
        if exact is not None:
            exact_fit = (*exact, mode, offsets)
            break
        relaxed = solve_offsets(model, offsets, relaxed=True)
        if relaxed is not None and (
            best_relaxed is None or relaxed[0] < best_relaxed[0]
        ):
            best_relaxed = (*relaxed, mode, offsets)

    args.summary_csv.parent.mkdir(parents=True, exist_ok=True)
    with args.summary_csv.open("w", newline="") as stream:
        fieldnames = [
            "status",
            "samples",
            "best_relaxed_overlap",
            "width",
            "height",
            "margin",
            "pair",
            "mode",
            "offsets",
        ]
        writer = csv.DictWriter(stream, fieldnames=fieldnames, lineterminator="\n")
        writer.writeheader()
        if exact_fit is not None:
            _, width, height, margin, pair, mode, offsets = exact_fit
            writer.writerow(
                {
                    "status": "angle-split-endpoint-fit",
                    "samples": len(candidates),
                    "best_relaxed_overlap": "",
                    "width": f"{width:.12g}",
                    "height": f"{height:.12g}",
                    "margin": f"{margin:.12g}",
                    "pair": f"{pair[0]}-{pair[1]}",
                    "mode": mode,
                    "offsets": ",".join(f"{offset:.12g}" for offset in offsets),
                }
            )
        elif best_relaxed is not None:
            overlap, width, height, margin, pair, mode, offsets = best_relaxed
            writer.writerow(
                {
                    "status": "no-angle-split-endpoint-fit",
                    "samples": len(candidates),
                    "best_relaxed_overlap": f"{overlap:.12g}",
                    "width": f"{width:.12g}",
                    "height": f"{height:.12g}",
                    "margin": f"{margin:.12g}",
                    "pair": f"{pair[0]}-{pair[1]}",
                    "mode": mode,
                    "offsets": ",".join(f"{offset:.12g}" for offset in offsets),
                }
            )
        else:
            writer.writerow(
                {
                    "status": "no-lp-solution",
                    "samples": len(candidates),
                    "best_relaxed_overlap": "",
                    "width": "",
                    "height": "",
                    "margin": "",
                    "pair": "",
                    "mode": "",
                    "offsets": "",
                }
            )
    row = next(csv.DictReader(args.summary_csv.open(newline="")))
    print(
        " ".join(
            [
                f"status={row['status']}",
                f"samples={row['samples']}",
                f"relaxed={row['best_relaxed_overlap']}",
                f"margin={row['margin']}",
                f"pair={row['pair']}",
                f"mode={row['mode']}",
                f"offsets={row['offsets']}",
            ]
        )
    )


if __name__ == "__main__":
    main()
