#!/usr/bin/env python3
"""Construct tiny explicit squeezes for boundary-stack jump candidates.

The current large-jump scan leaves six candidates whose selected formula is a
recursive ``n_boundary_stack_y`` witness at an exact integer width.  This script
builds a one-parameter tilted-boundary variant:

* replace the bottom axis-aligned ``rows x (width + 1)`` boundary stack by a
  shallow common-orientation grid with column step ``(cos t, sin t)`` and row
  step ``(0, 1 / cos t)``;
* keep the recursively generated residual packing unchanged, top-aligned in
  the original cell.

For sufficiently small positive ``t`` this reduces the boundary-stack width
from the integer width to ``width * cos(t)`` while preserving the cell height.
The script validates all pairwise separating margins numerically and writes
derived witness JSONs under ``build/`` when requested.

This is exploratory continuity work.  It does not update atlas CSVs, import
bounds, certify witnesses, or participate in atlas closure.
"""

from __future__ import annotations

import argparse
import csv
import json
import math
import re
from dataclasses import dataclass
from pathlib import Path

from cell_squeeze_common import read_atlas
from cell_squeeze_formulas import formula_record_for_cell


@dataclass(frozen=True)
class Candidate:
    rank: int
    k: int
    a_index: int
    b_index: int
    rows: int
    source: str

    @property
    def stem(self) -> str:
        return f"rank{self.rank:02d}-k{self.k}-a{self.a_index}-b{self.b_index}"


def read_candidates(path: Path, scale: int) -> list[Candidate]:
    result: list[Candidate] = []
    with path.open(newline="") as stream:
        for raw in csv.DictReader(stream):
            if raw["classification"] not in {
                "plausible-unsqueezable-target",
                "squeezable-tilted-boundary",
            }:
                continue
            match = re.fullmatch(
                r"n_boundary_stack_y:rows=(\d+),clearance=(\d+)", raw["source"]
            )
            if match is None:
                continue
            result.append(
                Candidate(
                    rank=int(raw["rank"]),
                    k=int(raw["k"]),
                    a_index=int(round(float(raw["a_right"]) * scale)),
                    b_index=int(round(float(raw["t_right"]) * scale)),
                    rows=int(match.group(1)),
                    source=raw["source"],
                )
            )
    return result


def support_radius(square: dict[str, float], direction: tuple[float, float]) -> float:
    theta = square["theta"]
    u = (math.cos(theta), math.sin(theta))
    v = (-math.sin(theta), math.cos(theta))
    return 0.5 * (
        abs(u[0] * direction[0] + u[1] * direction[1])
        + abs(v[0] * direction[0] + v[1] * direction[1])
    )


def pair_margin(first: dict[str, float], second: dict[str, float]) -> float:
    dx = second["x"] - first["x"]
    dy = second["y"] - first["y"]
    best = -math.inf
    for square in (first, second):
        theta = square["theta"]
        for axis in ((math.cos(theta), math.sin(theta)), (-math.sin(theta), math.cos(theta))):
            dot = dx * axis[0] + dy * axis[1]
            sign = 1.0 if dot >= 0.0 else -1.0
            direction = (sign * axis[0], sign * axis[1])
            margin = (
                dx * direction[0]
                + dy * direction[1]
                - support_radius(first, direction)
                - support_radius(second, direction)
            )
            best = max(best, margin)
    return best


def minimum_margin(squares: list[dict[str, float]]) -> tuple[float, tuple[int, int]]:
    minimum = math.inf
    pair = (-1, -1)
    for i in range(len(squares)):
        for j in range(i + 1, len(squares)):
            margin = pair_margin(squares[i], squares[j])
            if margin < minimum:
                minimum = margin
                pair = (i, j)
    return minimum, pair


def span(squares: list[dict[str, float]]) -> tuple[float, float]:
    xs = [square["x"] for square in squares]
    ys = [square["y"] for square in squares]
    return max(xs) - min(xs), max(ys) - min(ys)


def shifted_to_origin(squares: list[dict[str, float]]) -> list[dict[str, float]]:
    min_x = min(square["x"] for square in squares)
    min_y = min(square["y"] for square in squares)
    return [
        {
            "x": square["x"] - min_x,
            "y": square["y"] - min_y,
            "theta": square["theta"],
        }
        for square in squares
    ]


def cell_fits(
    squares: list[dict[str, float]],
    cell,
    margin_tolerance: float,
) -> tuple[bool, float, float, float, tuple[int, int]]:
    width, height = span(squares)
    margin, pair = minimum_margin(squares)
    ok = (
        width < cell.a
        and height <= cell.b + margin_tolerance
        and margin >= -margin_tolerance
    )
    return ok, width, height, margin, pair


def tilted_squeeze(
    cell,
    record,
    candidate: Candidate,
    theta: float,
) -> list[dict[str, float]]:
    integer_width = round(cell.a)
    columns = int(integer_width) + 1
    boundary_count = candidate.rows * columns
    if boundary_count >= record.n:
        raise ValueError("boundary stack has no residual component")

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
    residual_shift_y = cell.b - residual_height
    shifted_residual = [
        {"x": square["x"], "y": square["y"] + residual_shift_y, "theta": square["theta"]}
        for square in residual
    ]
    return shifted_to_origin(boundary + shifted_residual)


def optimized_theta(
    cell,
    record,
    candidate: Candidate,
    initial_theta: float,
    margin_tolerance: float,
    iterations: int,
) -> float:
    low = 0.0
    high = initial_theta
    while True:
        ok, _, _, _, _ = cell_fits(
            tilted_squeeze(cell, record, candidate, high), cell, margin_tolerance
        )
        if not ok:
            break
        low = high
        high *= 2.0
    for _ in range(iterations):
        middle = (low + high) / 2.0
        ok, _, _, _, _ = cell_fits(
            tilted_squeeze(cell, record, candidate, middle), cell, margin_tolerance
        )
        if ok:
            low = middle
        else:
            high = middle
    return low


def witness_json(cell, candidate: Candidate, squares: list[dict[str, float]]) -> dict[str, object]:
    width, height = span(squares)
    return {
        "a": width,
        "b": height,
        "n": len(squares),
        "valid": True,
        "source": f"tilted_boundary_stack_squeeze:{candidate.source}",
        "squares": squares,
        "target_cell": {
            "a": cell.a,
            "b": cell.b,
            "a_index": cell.a_index,
            "b_index": cell.b_index,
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
    parser.add_argument("--theta", type=float, default=1.0e-4)
    parser.add_argument("--optimize", action="store_true")
    parser.add_argument("--bisection-iterations", type=int, default=80)
    parser.add_argument("--margin-tolerance", type=float, default=1.0e-9)
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=Path("build/continuity-work/boundary-stack-squeezes"),
    )
    parser.add_argument("--write-witnesses", action="store_true")
    args = parser.parse_args()
    if not math.isfinite(args.theta) or args.theta <= 0.0:
        parser.error("--theta must be positive and finite")
    return args


def main() -> None:
    args = parse_args()
    atlas = read_atlas(args.atlas_path)
    candidates = read_candidates(args.classification_csv, atlas.scale)
    if args.write_witnesses:
        args.out_dir.mkdir(parents=True, exist_ok=True)
    print(f"candidates={len(candidates)} theta={args.theta:g}")
    failures = 0
    for candidate in candidates:
        cell = atlas.cell(candidate.a_index, candidate.b_index)
        record = formula_record_for_cell(cell, atlas)
        if record is None:
            print(f"rank={candidate.rank} status=no-formula")
            failures += 1
            continue
        theta = (
            optimized_theta(
                cell,
                record,
                candidate,
                args.theta,
                args.margin_tolerance,
                args.bisection_iterations,
            )
            if args.optimize
            else args.theta
        )
        squares = tilted_squeeze(cell, record, candidate, theta)
        _, width, height, margin, pair = cell_fits(squares, cell, args.margin_tolerance)
        status = "squeezed"
        if width >= cell.a:
            status = "not-narrower"
        elif height > cell.b + args.margin_tolerance:
            status = "too-tall"
        elif margin < -args.margin_tolerance:
            status = "overlap"
        if status != "squeezed":
            failures += 1
        pieces = [
            f"rank={candidate.rank}",
            f"k={candidate.k}",
            f"cell=({cell.a:.2f},{cell.b:.2f})",
            f"status={status}",
            f"theta={theta:.15g}",
            f"width={width:.15g}",
            f"height={height:.15g}",
            f"width_delta={cell.a - width:.12g}",
            f"min_margin={margin:.12g}",
            f"margin_pair={pair[0]}-{pair[1]}",
        ]
        if args.write_witnesses:
            label = f"theta-{theta:.12g}".replace(".", "p")
            output = args.out_dir / f"{candidate.stem}-{label}.json"
            output.write_text(
                json.dumps(witness_json(cell, candidate, squares), indent=2, sort_keys=True)
                + "\n"
            )
            pieces.append(f"witness={output}")
        print(" ".join(pieces))
    if failures:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
