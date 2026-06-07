#!/usr/bin/env python3
"""Sample the swapped sheared-grid family through an empirical jump.

The default parameters reproduce the rank 7 jump from
``atlas-jump-candidate-classification.csv``:

    k=30,  a in [4.98, 4.99],  source sheared_grid:6x5.

For ``rows = r + 1`` and ``columns = c + 1``, the swapped sheared-grid branch
has centers

    p_{ij}(a) = (i s, i gamma + j / s),
    s = a / r, gamma = sqrt(1 - s^2),

with common square angle ``phi = pi/2 - asin(s)``.  Its rectangle span is

    width = a,
    height = sqrt(r^2 - a^2) + r c / a.

The script writes sampled dimensions and a direct same-orientation
non-overlap check.  It can also materialize sampled witness JSON files under
``build/``.
"""

from __future__ import annotations

import argparse
import csv
import json
import math
from pathlib import Path


def centers_for(
    a: float, rows: int, columns: int
) -> tuple[list[dict[str, float]], float, float]:
    row_span = rows - 1
    column_span = columns - 1
    if row_span <= 0 or column_span <= 0:
        raise ValueError("rows and columns must both be at least 2")
    if not 0.0 < a < row_span:
        raise ValueError("a must lie strictly between 0 and rows - 1")
    s = a / row_span
    gamma = math.sqrt(max(0.0, 1.0 - s * s))
    theta = math.asin(s)
    angle = math.pi / 2.0 - theta
    centers = [
        {"x": i * s, "y": i * gamma + j / s, "theta": angle}
        for i in range(rows)
        for j in range(columns)
    ]
    height = math.sqrt(row_span * row_span - a * a) + row_span * column_span / a
    return centers, theta, height


def span(squares: list[dict[str, float]]) -> tuple[float, float]:
    xs = [square["x"] for square in squares]
    ys = [square["y"] for square in squares]
    return max(xs) - min(xs), max(ys) - min(ys)


def linf_margin(squares: list[dict[str, float]]) -> float:
    best = float("inf")
    for i, first in enumerate(squares):
        theta = first["theta"]
        cos_theta = math.cos(theta)
        sin_theta = math.sin(theta)
        for second in squares[i + 1 :]:
            dx = second["x"] - first["x"]
            dy = second["y"] - first["y"]
            u = dx * cos_theta + dy * sin_theta
            v = -dx * sin_theta + dy * cos_theta
            best = min(best, max(abs(u), abs(v)) - 1.0)
    return best


def write_witness(
    path: Path,
    a: float,
    b: float,
    rows: int,
    columns: int,
    squares: list[dict[str, float]],
) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(
        json.dumps(
            {
                "a": a,
                "b": b,
                "n": len(squares),
                "valid": True,
                "source": f"swapped_sheared_grid_family:{rows}x{columns}",
                "squares": squares,
            },
            indent=2,
            sort_keys=True,
        )
        + "\n"
    )


def parser() -> argparse.Namespace:
    argument_parser = argparse.ArgumentParser(description=__doc__)
    argument_parser.add_argument("--rows", type=int, default=6)
    argument_parser.add_argument("--columns", type=int, default=5)
    argument_parser.add_argument("--a-min", type=float, default=4.98)
    argument_parser.add_argument("--a-max", type=float, default=4.99)
    argument_parser.add_argument("--samples", type=int, default=11)
    argument_parser.add_argument(
        "--output",
        type=Path,
        default=Path("build/continuity-work/rank7-sheared-grid-family.csv"),
    )
    argument_parser.add_argument("--witness-dir", type=Path)
    args = argument_parser.parse_args()
    if args.samples < 2:
        argument_parser.error("--samples must be at least 2")
    if args.a_min >= args.a_max:
        argument_parser.error("--a-min must be smaller than --a-max")
    return args


def main() -> None:
    args = parser()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open("w", newline="") as stream:
        writer = csv.DictWriter(
            stream,
            fieldnames=[
                "sample",
                "a",
                "height",
                "theta",
                "square_angle",
                "span_width",
                "span_height",
                "grid_width_100",
                "grid_height_100",
                "linf_margin",
            ],
            lineterminator="\n",
        )
        writer.writeheader()
        for sample in range(args.samples):
            fraction = sample / (args.samples - 1)
            a = args.a_min + fraction * (args.a_max - args.a_min)
            squares, theta, height = centers_for(a, args.rows, args.columns)
            span_width, span_height = span(squares)
            margin = linf_margin(squares)
            writer.writerow(
                {
                    "sample": sample,
                    "a": f"{a:.12g}",
                    "height": f"{height:.12g}",
                    "theta": f"{theta:.12g}",
                    "square_angle": f"{math.pi / 2.0 - theta:.12g}",
                    "span_width": f"{span_width:.12g}",
                    "span_height": f"{span_height:.12g}",
                    "grid_width_100": math.ceil(span_width * 100 - 1.0e-9),
                    "grid_height_100": math.ceil(span_height * 100 - 1.0e-9),
                    "linf_margin": f"{margin:.12g}",
                }
            )
            if args.witness_dir is not None:
                path = args.witness_dir / f"sample-{sample:02d}-a{a:.4f}.json"
                write_witness(path, span_width, span_height, args.rows, args.columns, squares)
    print(f"wrote {args.samples} samples to {args.output}")


if __name__ == "__main__":
    main()
