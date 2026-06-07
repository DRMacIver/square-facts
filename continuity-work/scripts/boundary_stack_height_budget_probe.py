#!/usr/bin/env python3
"""Probe tilted-boundary stacks using the full left-side height budget.

The basic tilted-boundary construction keeps the residual component fixed and
top-aligned in the right-hand jump rectangle.  This script asks how far that
same one-parameter family can be pushed if the residual is instead top-aligned
inside the taller left-hand rectangle.

It is a source-specific diagnostic for the six boundary-stack jump candidates.
It does not search over new residual deformations, import bounds, or update the
atlas.
"""

from __future__ import annotations

import argparse
import csv
import json
import math
import re
import sys
from dataclasses import dataclass
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from cell_squeeze_common import read_atlas
from cell_squeeze_formulas import formula_record_for_cell
from construct_boundary_stack_squeezes import (
    minimum_margin,
    shifted_to_origin,
    span,
)


@dataclass(frozen=True)
class Candidate:
    rank: int
    k: int
    a_left: float
    a_right: float
    t_left: float
    t_right: float
    rows: int
    source: str


def read_candidates(path: Path) -> list[Candidate]:
    candidates: list[Candidate] = []
    with path.open(newline="") as stream:
        for raw in csv.DictReader(stream):
            if raw["classification"] != "squeezable-tilted-boundary":
                continue
            match = re.fullmatch(
                r"n_boundary_stack_y:rows=(\d+),clearance=(\d+)",
                raw["source"],
            )
            if match is None:
                continue
            candidates.append(
                Candidate(
                    rank=int(raw["rank"]),
                    k=int(raw["k"]),
                    a_left=float(raw["a_left"]),
                    a_right=float(raw["a_right"]),
                    t_left=float(raw["t_left"]),
                    t_right=float(raw["t_right"]),
                    rows=int(match.group(1)),
                    source=raw["source"],
                )
            )
    return candidates


def tilted_with_height_cap(
    cell,
    record,
    candidate: Candidate,
    theta: float,
    height_cap: float,
) -> list[dict[str, float]]:
    integer_width = round(cell.a)
    columns = int(integer_width) + 1
    boundary_count = candidate.rows * columns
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
    residual_shift_y = height_cap - residual_height
    shifted_residual = [
        {
            "x": square["x"],
            "y": square["y"] + residual_shift_y,
            "theta": square["theta"],
        }
        for square in residual
    ]
    return shifted_to_origin(boundary + shifted_residual)


def feasible(cell, record, candidate: Candidate, theta: float, height_cap: float) -> bool:
    squares = tilted_with_height_cap(cell, record, candidate, theta, height_cap)
    _, height = span(squares)
    margin, _ = minimum_margin(squares)
    return height <= height_cap + 1.0e-9 and margin >= -1.0e-9


def max_feasible_theta(
    cell,
    record,
    candidate: Candidate,
    height_cap: float,
    iterations: int,
) -> float:
    low = 0.0
    high = 0.1
    while feasible(cell, record, candidate, high, height_cap) and high < 1.0:
        low = high
        high *= 2.0
    for _ in range(iterations):
        middle = 0.5 * (low + high)
        if feasible(cell, record, candidate, middle, height_cap):
            low = middle
        else:
            high = middle
    return low


def parser() -> argparse.Namespace:
    argument_parser = argparse.ArgumentParser(description=__doc__)
    argument_parser.add_argument("--atlas-path", type=Path, default=Path("atlas/bounds.csv"))
    argument_parser.add_argument(
        "--classification-csv",
        type=Path,
        default=Path("build/continuity-work/atlas-jump-candidate-classification.csv"),
    )
    argument_parser.add_argument(
        "--output",
        type=Path,
        default=Path("build/continuity-work/boundary-stack-height-budget.csv"),
    )
    argument_parser.add_argument(
        "--curve-output",
        type=Path,
        default=Path("build/continuity-work/boundary-stack-height-budget-curve.csv"),
    )
    argument_parser.add_argument("--height-samples", type=int, default=9)
    argument_parser.add_argument("--iterations", type=int, default=80)
    args = argument_parser.parse_args()
    if args.height_samples < 2:
        argument_parser.error("--height-samples must be at least 2")
    if args.iterations < 1:
        argument_parser.error("--iterations must be positive")
    return args


def main() -> None:
    args = parser()
    atlas = read_atlas(args.atlas_path)
    rows: list[dict[str, object]] = []
    curve_rows: list[dict[str, object]] = []
    for candidate in read_candidates(args.classification_csv):
        cell = atlas.cell(
            int(round(candidate.a_right * atlas.scale)),
            int(round(candidate.t_right * atlas.scale)),
        )
        record = formula_record_for_cell(cell, atlas)
        if record is None:
            continue
        required_theta = math.acos(candidate.a_left / candidate.a_right)
        for sample in range(args.height_samples):
            fraction = sample / (args.height_samples - 1)
            height_cap = candidate.t_right + fraction * (
                candidate.t_left - candidate.t_right
            )
            sample_theta = max_feasible_theta(
                cell,
                record,
                candidate,
                height_cap,
                args.iterations,
            )
            sample_squares = tilted_with_height_cap(
                cell, record, candidate, sample_theta, height_cap
            )
            sample_width, sample_height = span(sample_squares)
            sample_margin, sample_pair = minimum_margin(sample_squares)
            curve_rows.append(
                {
                    "rank": candidate.rank,
                    "k": candidate.k,
                    "height_cap": f"{height_cap:.12g}",
                    "height_fraction": f"{fraction:.12g}",
                    "max_theta": f"{sample_theta:.12g}",
                    "theta_fraction": f"{sample_theta / required_theta:.12g}",
                    "width": f"{sample_width:.12g}",
                    "height": f"{sample_height:.12g}",
                    "width_delta": f"{candidate.a_right - sample_width:.12g}",
                    "min_margin": f"{sample_margin:.12g}",
                    "margin_pair": f"{sample_pair[0]}-{sample_pair[1]}",
                }
            )
        theta = max_feasible_theta(
            cell,
            record,
            candidate,
            candidate.t_left,
            args.iterations,
        )
        squares = tilted_with_height_cap(cell, record, candidate, theta, candidate.t_left)
        width, height = span(squares)
        margin, pair = minimum_margin(squares)
        rows.append(
            {
                "rank": candidate.rank,
                "k": candidate.k,
                "source": candidate.source,
                "a_left": f"{candidate.a_left:.12g}",
                "a_right": f"{candidate.a_right:.12g}",
                "t_left": f"{candidate.t_left:.12g}",
                "t_right": f"{candidate.t_right:.12g}",
                "required_theta": f"{required_theta:.12g}",
                "max_theta": f"{theta:.12g}",
                "theta_fraction": f"{theta / required_theta:.12g}",
                "width": f"{width:.12g}",
                "height": f"{height:.12g}",
                "width_delta": f"{candidate.a_right - width:.12g}",
                "needed_width_delta": f"{candidate.a_right - candidate.a_left:.12g}",
                "min_margin": f"{margin:.12g}",
                "margin_pair": f"{pair[0]}-{pair[1]}",
            }
        )

    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open("w", newline="") as stream:
        fieldnames = [
            "rank",
            "k",
            "source",
            "a_left",
            "a_right",
            "t_left",
            "t_right",
            "required_theta",
            "max_theta",
            "theta_fraction",
            "width",
            "height",
            "width_delta",
            "needed_width_delta",
            "min_margin",
            "margin_pair",
        ]
        writer = csv.DictWriter(stream, fieldnames=fieldnames, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    args.curve_output.parent.mkdir(parents=True, exist_ok=True)
    with args.curve_output.open("w", newline="") as stream:
        fieldnames = [
            "rank",
            "k",
            "height_cap",
            "height_fraction",
            "max_theta",
            "theta_fraction",
            "width",
            "height",
            "width_delta",
            "min_margin",
            "margin_pair",
        ]
        writer = csv.DictWriter(stream, fieldnames=fieldnames, lineterminator="\n")
        writer.writeheader()
        writer.writerows(curve_rows)
    print(
        f"rows={len(rows)} output={args.output} "
        f"curve_rows={len(curve_rows)} curve_output={args.curve_output}"
    )


if __name__ == "__main__":
    main()
