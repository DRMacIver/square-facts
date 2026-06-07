#!/usr/bin/env python3
"""Audit active overlaps in the rank 19 relaxed endpoint chart.

Rank 19 is the remaining boundary-stack jump with no full left-endpoint fit in
the tested LP charts.  This script reconstructs the best relaxed angle-split
placement from ``boundary_stack_rank19_row_angle_probe.py`` and ranks the
actual pairwise separating-axis margins by pair category.  The aim is to see
whether the near miss is driven by boundary/residual interaction or by an
internal obstruction inside the residual block.

This is exploratory evidence only.  It writes under ``build/`` and does not
update atlas data.
"""

from __future__ import annotations

import argparse
import csv
import sys
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from boundary_stack_fixed_orientation_lp_probe import signed_axis_from_seed
from boundary_stack_rank19_row_angle_probe import Rank19Model, build_model
from construct_boundary_stack_squeezes import shifted_to_origin, span, support_radius
from probe_height_relaxed_paths import pair_margin


def parse_offsets(raw: str) -> tuple[float, ...]:
    return tuple(float(part) for part in raw.split(",") if part.strip())


def offsets_from_summary(path: Path) -> tuple[float, ...]:
    if not path.exists():
        return tuple([-0.325] * 14)
    with path.open(newline="") as stream:
        row = next(csv.DictReader(stream))
    offsets = parse_offsets(row["offsets"])
    return offsets or tuple([-0.325] * 14)


def residual_offsets(model: Rank19Model, offsets: tuple[float, ...]) -> tuple[float, ...]:
    if len(offsets) == len(model.residual_template):
        return offsets
    return tuple(
        offsets[model.row_for_residual[index]]
        for index in range(len(model.residual_template))
    )


def relaxed_squares(
    model: Rank19Model, offsets: tuple[float, ...]
) -> tuple[float, list[dict[str, float]]]:
    residual_angle_offsets = residual_offsets(model, offsets)
    seed = shifted_to_origin(
        list(model.boundary)
        + [
            {
                "x": square["x"],
                "y": square["y"],
                "theta": model.theta0 + residual_angle_offsets[index],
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
    variable_count = 2 * residual_count + 5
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
            row[relaxation] = -1.0
            add(row, first_constant + second_constant - required)

    objective = [0.0] * variable_count
    objective[relaxation] = 1.0
    result = linprog(
        objective,
        A_ub=np.array(constraints),
        b_ub=np.array(bounds),
        bounds=[(-10.0, 10.0)] * (variable_count - 1) + [(0.0, None)],
        method="highs",
    )
    if not result.success:
        raise RuntimeError(result.message)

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
    return float(z[relaxation]), shifted_to_origin(squares)


def pair_category(model: Rank19Model, first: int, second: int) -> str:
    if first < model.boundary_count and second < model.boundary_count:
        return "boundary-boundary"
    if first >= model.boundary_count and second >= model.boundary_count:
        return "residual-residual"
    return "boundary-residual"


def residual_row(model: Rank19Model, index: int) -> str:
    if index < model.boundary_count:
        return ""
    return str(model.row_for_residual[index - model.boundary_count])


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--atlas-path", type=Path, default=Path("atlas/bounds.csv"))
    parser.add_argument(
        "--classification-csv",
        type=Path,
        default=Path("build/continuity-work/atlas-jump-candidate-classification.csv"),
    )
    parser.add_argument(
        "--row-angle-csv",
        type=Path,
        default=Path("build/continuity-work/boundary-stack-rank19-row-angle.csv"),
    )
    parser.add_argument("--top", type=int, default=20)
    parser.add_argument(
        "--summary-csv",
        type=Path,
        default=Path("build/continuity-work/boundary-stack-rank19-contact-audit.csv"),
    )
    args = parser.parse_args()
    if args.top < 1:
        parser.error("--top must be positive")
    return args


def main() -> None:
    args = parse_args()
    model = build_model(args.atlas_path, args.classification_csv)
    offsets = offsets_from_summary(args.row_angle_csv)
    relaxation, squares = relaxed_squares(model, offsets)
    width, height = span(squares)
    pair_rows: list[dict[str, object]] = []
    for first in range(len(squares)):
        for second in range(first + 1, len(squares)):
            margin = pair_margin(squares[first], squares[second])
            pair_rows.append(
                {
                    "rank": 19,
                    "relaxation": f"{relaxation:.12g}",
                    "width": f"{width:.12g}",
                    "height": f"{height:.12g}",
                    "pair": f"{first}-{second}",
                    "category": pair_category(model, first, second),
                    "margin": f"{margin:.12g}",
                    "first_row": residual_row(model, first),
                    "second_row": residual_row(model, second),
                    "first_theta": f"{squares[first]['theta']:.12g}",
                    "second_theta": f"{squares[second]['theta']:.12g}",
                    "offsets": ",".join(f"{offset:.12g}" for offset in offsets),
                }
            )
    pair_rows.sort(key=lambda row: float(row["margin"]))
    output_rows = pair_rows[: args.top]
    args.summary_csv.parent.mkdir(parents=True, exist_ok=True)
    fieldnames = [
        "rank",
        "relaxation",
        "width",
        "height",
        "pair",
        "category",
        "margin",
        "first_row",
        "second_row",
        "first_theta",
        "second_theta",
        "offsets",
    ]
    with args.summary_csv.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=fieldnames, lineterminator="\n")
        writer.writeheader()
        writer.writerows(output_rows)

    worst = output_rows[0]
    counts: dict[str, int] = {}
    for row in output_rows:
        counts[row["category"]] = counts.get(row["category"], 0) + 1
    print(
        " ".join(
            [
                f"relaxation={relaxation:.12g}",
                f"width={width:.12g}",
                f"height={height:.12g}",
                f"worst_pair={worst['pair']}",
                f"worst_category={worst['category']}",
                f"worst_margin={worst['margin']}",
                "top_counts="
                + ",".join(f"{key}:{counts[key]}" for key in sorted(counts)),
                f"output={args.summary_csv}",
            ]
        )
    )


if __name__ == "__main__":
    main()
