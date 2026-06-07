#!/usr/bin/env python3
"""Probe waypoint paths for the rank 6 fixed-orientation endpoint fit.

Rank 6 has a fixed-orientation LP endpoint at the full left grid width, but
the naive labelled straight-line path from the original right witness to that
endpoint has a small overlap.  This script constructs sequential LP waypoints:

* the boundary stack is fixed at evenly-spaced tilt parameters;
* residual orientations are kept fixed;
* residual centers are chosen by a separating-axis LP under the right-width
  and left-height caps;
* the LP objective minimizes L1 motion from the previous waypoint.

The resulting waypoints are then audited by labelled straight-line
interpolation between consecutive waypoints.  The output is heuristic path
evidence, not a certificate; in particular, a small negative straight-segment
margin may still be consistent with a smooth nonlinear path through the LP
waypoints.
"""

from __future__ import annotations

import argparse
import csv
import json
import math
import sys
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from boundary_stack_coupled_residual_probe import read_jump_endpoints
from cell_squeeze_common import read_atlas
from cell_squeeze_formulas import formula_record_for_cell
from construct_boundary_stack_squeezes import (
    read_candidates,
    shifted_to_origin,
    span,
    support_radius,
)
from probe_height_relaxed_paths import interpolate_squares, min_pair_margin


def square_axes(square: dict[str, float]) -> tuple[tuple[float, float], tuple[float, float]]:
    theta = square["theta"]
    return (
        (math.cos(theta), math.sin(theta)),
        (-math.sin(theta), math.cos(theta)),
    )


def signed_axis_from_seed(
    first: dict[str, float], second: dict[str, float]
) -> tuple[float, float]:
    dx = second["x"] - first["x"]
    dy = second["y"] - first["y"]
    best: tuple[float, tuple[float, float]] | None = None
    for axis in square_axes(first) + square_axes(second):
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


class Rank6Model:
    def __init__(self, atlas_path: Path, classification_csv: Path) -> None:
        atlas = read_atlas(atlas_path)
        endpoints_by_rank = read_jump_endpoints(classification_csv)
        candidates = {
            candidate.rank: candidate
            for candidate in read_candidates(classification_csv, atlas.scale)
        }
        self.candidate = candidates[6]
        self.endpoints = endpoints_by_rank[6]
        cell = atlas.cell(self.candidate.a_index, self.candidate.b_index)
        record = formula_record_for_cell(cell, atlas)
        if record is None:
            raise SystemExit("rank 6 formula record could not be reconstructed")
        self.integer_width = round(cell.a)
        self.columns = self.integer_width + 1
        self.boundary_count = self.candidate.rows * self.columns
        self.theta_target = math.acos(self.endpoints.a_left / self.endpoints.a_right)
        self.right_squares = shifted_to_origin(
            [
                {
                    "x": float(record.raw_squares[index]["x"]),
                    "y": float(record.raw_squares[index]["y"]),
                    "theta": float(record.raw_squares[index]["theta"]),
                }
                for index in record.square_indices
            ]
        )

    @property
    def residual_count(self) -> int:
        return len(self.right_squares) - self.boundary_count

    def boundary(self, fraction: float) -> list[dict[str, float]]:
        theta = fraction * self.theta_target
        cos_theta = math.cos(theta)
        sin_theta = math.sin(theta)
        return [
            {
                "x": column * cos_theta,
                "y": row / cos_theta + column * sin_theta,
                "theta": theta,
            }
            for row in range(self.candidate.rows)
            for column in range(self.columns)
        ]

    def chart_seed(
        self, fraction: float, previous: list[dict[str, float]]
    ) -> list[dict[str, float]]:
        return shifted_to_origin(
            self.boundary(fraction)
            + [
                {
                    "x": previous[self.boundary_count + index]["x"],
                    "y": previous[self.boundary_count + index]["y"],
                    "theta": previous[self.boundary_count + index]["theta"],
                }
                for index in range(self.residual_count)
            ]
        )

    def solve_waypoint(
        self, fraction: float, previous: list[dict[str, float]], width_cap: float
    ) -> list[dict[str, float]]:
        chart = self.chart_seed(fraction, previous)
        residual_count = self.residual_count
        base_variables = 2 * residual_count + 4
        deviation_start = base_variables
        variable_count = base_variables + 2 * residual_count
        xmin = 2 * residual_count
        xmax = xmin + 1
        ymin = xmin + 2
        ymax = xmin + 3
        constraints: list[list[float]] = []
        bounds: list[float] = []

        def add(row: list[float], bound: float) -> None:
            constraints.append(row)
            bounds.append(bound)

        for index, square in enumerate(chart):
            if index < self.boundary_count:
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
                residual_index = index - self.boundary_count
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
        add(row, width_cap)

        row = [0.0] * variable_count
        row[ymax] = 1.0
        row[ymin] = -1.0
        add(row, self.endpoints.t_left)

        def variable_coefficients(
            index: int, direction: tuple[float, float], scale: float
        ) -> tuple[list[float], float]:
            row = [0.0] * variable_count
            if index < self.boundary_count:
                square = chart[index]
                return row, scale * (
                    square["x"] * direction[0] + square["y"] * direction[1]
                )
            residual_index = index - self.boundary_count
            row[2 * residual_index] = scale * direction[0]
            row[2 * residual_index + 1] = scale * direction[1]
            return row, 0.0

        for first_index in range(len(chart)):
            for second_index in range(first_index + 1, len(chart)):
                direction = signed_axis_from_seed(
                    chart[first_index], chart[second_index]
                )
                required = support_radius(
                    chart[first_index], direction
                ) + support_radius(chart[second_index], direction)
                first_row, first_constant = variable_coefficients(
                    first_index, direction, -1.0
                )
                second_row, second_constant = variable_coefficients(
                    second_index, direction, 1.0
                )
                add(
                    [
                        -(first_coefficient + second_coefficient)
                        for first_coefficient, second_coefficient in zip(
                            first_row, second_row
                        )
                    ],
                    first_constant + second_constant - required,
                )

        for residual_index in range(residual_count):
            for coord in range(2):
                variable = 2 * residual_index + coord
                deviation = deviation_start + 2 * residual_index + coord
                target = chart[self.boundary_count + residual_index][
                    "x" if coord == 0 else "y"
                ]

                row = [0.0] * variable_count
                row[variable] = 1.0
                row[deviation] = -1.0
                add(row, target)

                row = [0.0] * variable_count
                row[variable] = -1.0
                row[deviation] = -1.0
                add(row, -target)

        objective = [0.0] * variable_count
        for index in range(deviation_start, variable_count):
            objective[index] = 1.0
        objective[ymax] += 1.0e-3
        objective[ymin] -= 1.0e-3

        result = linprog(
            objective,
            A_ub=np.array(constraints),
            b_ub=np.array(bounds),
            bounds=[(-10.0, 10.0)] * base_variables
            + [(0.0, 20.0)] * (2 * residual_count),
            method="highs",
        )
        if not result.success:
            raise SystemExit(f"LP failed at fraction={fraction}: {result.message}")

        z = result.x
        squares: list[dict[str, float]] = []
        for index, square in enumerate(chart):
            if index < self.boundary_count:
                squares.append({key: square[key] for key in ("x", "y", "theta")})
            else:
                residual_index = index - self.boundary_count
                squares.append(
                    {
                        "x": float(z[2 * residual_index]),
                        "y": float(z[2 * residual_index + 1]),
                        "theta": square["theta"],
                    }
                )
        return shifted_to_origin(squares)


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


def parse_segments(raw: str) -> list[int]:
    return [int(part) for part in raw.split(",") if part]


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--atlas-path", type=Path, default=Path("atlas/bounds.csv"))
    parser.add_argument(
        "--classification-csv",
        type=Path,
        default=Path("build/continuity-work/atlas-jump-candidate-classification.csv"),
    )
    parser.add_argument("--segments", default="8,16,32,64")
    parser.add_argument("--samples", type=int, default=51)
    parser.add_argument(
        "--summary-csv",
        type=Path,
        default=Path("build/continuity-work/boundary-stack-rank6-waypoint-path.csv"),
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=Path("build/continuity-work/boundary-stack-rank6-waypoint-path"),
    )
    parser.add_argument("--write-waypoints", action="store_true")
    args = parser.parse_args()
    if args.samples < 2:
        parser.error("--samples must be at least 2")
    if any(segment < 1 for segment in parse_segments(args.segments)):
        parser.error("--segments entries must be positive")
    return args


def main() -> None:
    args = parse_args()
    model = Rank6Model(args.atlas_path, args.classification_csv)
    args.summary_csv.parent.mkdir(parents=True, exist_ok=True)
    if args.write_waypoints:
        args.out_dir.mkdir(parents=True, exist_ok=True)

    fieldnames = [
        "segments",
        "status",
        "worst_margin",
        "worst_segment",
        "worst_fraction",
        "worst_pair",
        "max_width",
        "max_height",
        "endpoint_width",
        "endpoint_height",
        "endpoint_margin",
        "scaled_overlap_n2",
        "previous_slope",
        "out_dir",
    ]
    rows: list[dict[str, object]] = []
    previous_segment_count: int | None = None
    previous_overlap: float | None = None
    for segment_count in parse_segments(args.segments):
        packings = [model.right_squares]
        previous = model.right_squares
        for index in range(1, segment_count):
            previous = model.solve_waypoint(
                index / segment_count, previous, model.endpoints.a_right
            )
            packings.append(previous)
        endpoint = model.solve_waypoint(1.0, previous, model.endpoints.a_left)
        packings.append(endpoint)
        worst_margin, worst_segment, worst_fraction, worst_pair, max_width, max_height = (
            audit_path(packings, args.samples)
        )
        endpoint_width, endpoint_height = span(endpoint)
        endpoint_margin, _ = min_pair_margin(endpoint)
        overlap = max(0.0, -worst_margin)
        scaled_overlap = overlap * segment_count * segment_count
        previous_slope = ""
        if (
            previous_segment_count is not None
            and previous_overlap is not None
            and previous_overlap > 0.0
            and overlap > 0.0
        ):
            previous_slope = f"{math.log(overlap / previous_overlap) / math.log(segment_count / previous_segment_count):.12g}"
        output_dir = ""
        if args.write_waypoints:
            output_path = args.out_dir / f"segments{segment_count:03d}"
            output_path.mkdir(parents=True, exist_ok=True)
            for stale in output_path.glob("rank06-step*.json"):
                stale.unlink()
            for index, squares in enumerate(packings):
                width, height = span(squares)
                margin, pair = min_pair_margin(squares)
                (output_path / f"rank06-step{index:03d}.json").write_text(
                    json.dumps(
                        {
                            "a": width,
                            "b": height,
                            "n": len(squares),
                            "source": f"rank6_fixed_orientation_l1_waypoint:segments={segment_count}",
                            "valid": margin >= -1.0e-9,
                            "min_pair_margin": margin,
                            "worst_pair": list(pair),
                            "squares": squares,
                        },
                        indent=2,
                        sort_keys=True,
                    )
                    + "\n"
                )
            output_dir = str(output_path)
        rows.append(
            {
                "segments": segment_count,
                "status": "sampled-path-valid"
                if worst_margin >= 0.0
                else "sampled-path-overlap",
                "worst_margin": f"{worst_margin:.12g}",
                "worst_segment": worst_segment,
                "worst_fraction": f"{worst_fraction:.12g}",
                "worst_pair": f"{worst_pair[0]}-{worst_pair[1]}",
                "max_width": f"{max_width:.12g}",
                "max_height": f"{max_height:.12g}",
                "endpoint_width": f"{endpoint_width:.12g}",
                "endpoint_height": f"{endpoint_height:.12g}",
                "endpoint_margin": f"{endpoint_margin:.12g}",
                "scaled_overlap_n2": f"{scaled_overlap:.12g}",
                "previous_slope": previous_slope,
                "out_dir": output_dir,
            }
        )
        previous_segment_count = segment_count
        previous_overlap = overlap
        print(
            " ".join(
                [
                    f"segments={segment_count}",
                    f"status={rows[-1]['status']}",
                    f"worst_margin={worst_margin:.12g}",
                    f"scaled_n2={scaled_overlap:.12g}",
                    f"slope={previous_slope or '-'}",
                    f"worst_pair={worst_pair[0]}-{worst_pair[1]}",
                    f"max_span={max_width:.12g}x{max_height:.12g}",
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
