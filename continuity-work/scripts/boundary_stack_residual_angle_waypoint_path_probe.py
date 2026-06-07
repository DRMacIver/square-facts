#!/usr/bin/env python3
"""Probe waypoint paths for residual-angle endpoint fits.

The residual-angle LP probe gives left-endpoint fits for ranks 4, 5, and 16,
but their labelled straight-line paths from the original right witnesses
collide.  This script constructs sequential LP waypoints along the same
one-angle residual deformation:

* boundary tilt and residual angle are interpolated by a scalar parameter;
* residual centers are chosen by a separating-axis LP;
* the LP objective minimizes L1 center motion from the previous waypoint;
* consecutive waypoints are audited by labelled straight-line interpolation.

The output is heuristic path evidence, not a certificate.  A small negative
straight-segment margin may indicate only chord error along a smoother
contact-following branch.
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

from boundary_stack_coupled_residual_probe import read_jump_endpoints
from boundary_stack_fixed_orientation_lp_probe import signed_axis_from_seed
from cell_squeeze_common import read_atlas
from cell_squeeze_formulas import formula_record_for_cell
from construct_boundary_stack_squeezes import (
    Candidate,
    read_candidates,
    shifted_to_origin,
    span,
    support_radius,
)
from probe_height_relaxed_paths import interpolate_squares, min_pair_margin


@dataclass(frozen=True)
class RankModel:
    candidate: Candidate
    endpoint_a: float
    endpoint_b: float
    right_a: float
    boundary_count: int
    columns: int
    theta_target: float
    residual_angle_delta: float
    right_squares: tuple[dict[str, float], ...]

    @property
    def residual_count(self) -> int:
        return len(self.right_squares) - self.boundary_count

    @property
    def theta0(self) -> float:
        return self.right_squares[self.boundary_count]["theta"]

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
        residual_angle = self.theta0 + fraction * self.residual_angle_delta
        return shifted_to_origin(
            self.boundary(fraction)
            + [
                {
                    "x": previous[self.boundary_count + index]["x"],
                    "y": previous[self.boundary_count + index]["y"],
                    "theta": residual_angle,
                }
                for index in range(self.residual_count)
            ]
        )


def parse_int_set(raw: str | None) -> set[int] | None:
    if raw is None:
        return None
    return {int(part) for part in raw.split(",") if part.strip()}


def parse_segments(raw: str) -> list[int]:
    return [int(part) for part in raw.split(",") if part.strip()]


def load_angle_deltas(path: Path) -> dict[int, float]:
    result: dict[int, float] = {}
    if not path.exists():
        return result
    with path.open(newline="") as stream:
        for raw in csv.DictReader(stream):
            if raw["status"] == "residual-angle-endpoint-fit":
                result[int(raw["rank"])] = float(raw["angle_delta"])
    return result


def build_model(atlas, classification_csv: Path, angle_deltas: dict[int, float], candidate: Candidate) -> RankModel:
    endpoints = read_jump_endpoints(classification_csv)[candidate.rank]
    cell = atlas.cell(candidate.a_index, candidate.b_index)
    record = formula_record_for_cell(cell, atlas)
    if record is None:
        raise ValueError(f"could not reconstruct rank {candidate.rank}")
    columns = round(cell.a) + 1
    boundary_count = candidate.rows * columns
    theta_target = math.acos(endpoints.a_left / endpoints.a_right)
    right_squares = tuple(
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
    )
    return RankModel(
        candidate=candidate,
        endpoint_a=endpoints.a_left,
        endpoint_b=endpoints.t_left,
        right_a=endpoints.a_right,
        boundary_count=boundary_count,
        columns=columns,
        theta_target=theta_target,
        residual_angle_delta=angle_deltas[candidate.rank],
        right_squares=right_squares,
    )


def solve_waypoint(
    model: RankModel,
    fraction: float,
    previous: list[dict[str, float]],
    width_cap: float,
) -> list[dict[str, float]]:
    chart = model.chart_seed(fraction, previous)
    residual_count = model.residual_count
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
    add(row, width_cap)

    row = [0.0] * variable_count
    row[ymax] = 1.0
    row[ymin] = -1.0
    add(row, model.endpoint_b)

    def variable_coefficients(
        index: int, direction: tuple[float, float], scale: float
    ) -> tuple[list[float], float]:
        row = [0.0] * variable_count
        if index < model.boundary_count:
            square = chart[index]
            return row, scale * (
                square["x"] * direction[0] + square["y"] * direction[1]
            )
        residual_index = index - model.boundary_count
        row[2 * residual_index] = scale * direction[0]
        row[2 * residual_index + 1] = scale * direction[1]
        return row, 0.0

    for first_index in range(len(chart)):
        for second_index in range(first_index + 1, len(chart)):
            direction = signed_axis_from_seed(chart[first_index], chart[second_index])
            required = support_radius(chart[first_index], direction) + support_radius(
                chart[second_index], direction
            )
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
            target = chart[model.boundary_count + residual_index][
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
        raise ValueError(
            f"LP failed for rank {model.candidate.rank}, fraction={fraction}: {result.message}"
        )
    z = result.x
    squares: list[dict[str, float]] = []
    for index, square in enumerate(chart):
        if index < model.boundary_count:
            squares.append({key: square[key] for key in ("x", "y", "theta")})
        else:
            residual_index = index - model.boundary_count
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


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--atlas-path", type=Path, default=Path("atlas/bounds.csv"))
    parser.add_argument(
        "--classification-csv",
        type=Path,
        default=Path("build/continuity-work/atlas-jump-candidate-classification.csv"),
    )
    parser.add_argument(
        "--residual-angle-csv",
        type=Path,
        default=Path("build/continuity-work/boundary-stack-residual-angle-lp.csv"),
    )
    parser.add_argument("--ranks", default="4,5,16")
    parser.add_argument("--segments", default="8,16,32,64,128")
    parser.add_argument("--samples", type=int, default=51)
    parser.add_argument(
        "--summary-csv",
        type=Path,
        default=Path("build/continuity-work/boundary-stack-residual-angle-waypoint-path.csv"),
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=Path("build/continuity-work/boundary-stack-residual-angle-waypoint-path"),
    )
    parser.add_argument("--write-waypoints", action="store_true")
    args = parser.parse_args()
    if args.samples < 2:
        parser.error("--samples must be at least 2")
    return args


def main() -> None:
    args = parse_args()
    atlas = read_atlas(args.atlas_path)
    angle_deltas = load_angle_deltas(args.residual_angle_csv)
    rank_filter = parse_int_set(args.ranks)
    candidates = [
        candidate
        for candidate in read_candidates(args.classification_csv, atlas.scale)
        if (rank_filter is None or candidate.rank in rank_filter)
        and candidate.rank in angle_deltas
    ]
    segments_list = parse_segments(args.segments)
    args.summary_csv.parent.mkdir(parents=True, exist_ok=True)
    if args.write_waypoints:
        args.out_dir.mkdir(parents=True, exist_ok=True)

    fieldnames = [
        "rank",
        "k",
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
        "source",
    ]
    rows: list[dict[str, object]] = []
    for candidate in candidates:
        model = build_model(atlas, args.classification_csv, angle_deltas, candidate)
        previous_segment_count: int | None = None
        previous_overlap: float | None = None
        for segment_count in segments_list:
            packings = [list(model.right_squares)]
            previous = list(model.right_squares)
            failed = ""
            for index in range(1, segment_count):
                try:
                    previous = solve_waypoint(
                        model, index / segment_count, previous, model.right_a
                    )
                except ValueError as exc:
                    failed = str(exc)
                    break
                packings.append(previous)
            if failed:
                rows.append(
                    {
                        "rank": candidate.rank,
                        "k": candidate.k,
                        "segments": segment_count,
                        "status": "waypoint-lp-failed",
                        "worst_margin": "",
                        "worst_segment": "",
                        "worst_fraction": "",
                        "worst_pair": "",
                        "max_width": "",
                        "max_height": "",
                        "endpoint_width": "",
                        "endpoint_height": "",
                        "endpoint_margin": "",
                        "scaled_overlap_n2": "",
                        "previous_slope": "",
                        "out_dir": failed,
                        "source": candidate.source,
                    }
                )
                print(
                    f"rank={candidate.rank} segments={segment_count} status=waypoint-lp-failed",
                    flush=True,
                )
                continue
            try:
                endpoint = solve_waypoint(model, 1.0, previous, model.endpoint_a)
            except ValueError as exc:
                rows.append(
                    {
                        "rank": candidate.rank,
                        "k": candidate.k,
                        "segments": segment_count,
                        "status": "endpoint-lp-failed",
                        "worst_margin": "",
                        "worst_segment": "",
                        "worst_fraction": "",
                        "worst_pair": "",
                        "max_width": "",
                        "max_height": "",
                        "endpoint_width": "",
                        "endpoint_height": "",
                        "endpoint_margin": "",
                        "scaled_overlap_n2": "",
                        "previous_slope": "",
                        "out_dir": str(exc),
                        "source": candidate.source,
                    }
                )
                print(
                    f"rank={candidate.rank} segments={segment_count} status=endpoint-lp-failed",
                    flush=True,
                )
                continue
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
                output_path = args.out_dir / f"rank{candidate.rank:02d}-segments{segment_count:03d}"
                output_path.mkdir(parents=True, exist_ok=True)
                for stale in output_path.glob("rank??-step*.json"):
                    stale.unlink()
                for step, squares in enumerate(packings):
                    width, height = span(squares)
                    margin, pair = min_pair_margin(squares)
                    (output_path / f"rank{candidate.rank:02d}-step{step:03d}.json").write_text(
                        json.dumps(
                            {
                                "a": width,
                                "b": height,
                                "n": len(squares),
                                "source": (
                                    "residual_angle_l1_waypoint:"
                                    f"rank={candidate.rank},segments={segment_count}"
                                ),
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
                    "rank": candidate.rank,
                    "k": candidate.k,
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
                    "source": candidate.source,
                }
            )
            previous_segment_count = segment_count
            previous_overlap = overlap
            print(
                " ".join(
                    [
                        f"rank={candidate.rank}",
                        f"segments={segment_count}",
                        f"status={rows[-1]['status']}",
                        f"worst_margin={worst_margin:.12g}",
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
