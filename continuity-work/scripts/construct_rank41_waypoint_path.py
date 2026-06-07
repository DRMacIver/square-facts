#!/usr/bin/env python3
"""Insert a sampled waypoint resolving the rank 41 straight-line path failure.

Rank 41 is the remaining mixed-angle height-relaxed bridge whose saved
tightener outputs do not connect by labelled straight-line interpolation.  The
only sampled failure in the 48-step path is segment 1 -> 2, pair (12, 15).  This
script inserts a small hand-recorded waypoint for that segment and validates
the resulting sampled path.

The output is heuristic path evidence, not a certificate.  It writes only under
``build/`` by default.
"""

from __future__ import annotations

import argparse
import json
import math
import shutil
from pathlib import Path


WAYPOINT_SEGMENT = 1
WAYPOINT_FRACTION = 0.55
WAYPOINT_UPDATES = {
    12: {
        "x": 2.115143198810062,
        "y": -0.015356846225560356,
        "theta": 1.236678493861076,
    },
    15: {
        "x": 2.616731880881161,
        "y": 1.003540461386812,
        "theta": 0.9618452514600474,
    },
}


def square_axes(theta: float) -> tuple[tuple[float, float], tuple[float, float]]:
    return (
        (math.cos(theta), math.sin(theta)),
        (-math.sin(theta), math.cos(theta)),
    )


def pair_margin(first: dict[str, float], second: dict[str, float]) -> float:
    dx = second["x"] - first["x"]
    dy = second["y"] - first["y"]
    best = -float("inf")
    for axis_x, axis_y in (*square_axes(first["theta"]), *square_axes(second["theta"])):
        projected_distance = abs(dx * axis_x + dy * axis_y)
        first_radius = 0.5 * sum(
            abs(axis_x * basis_x + axis_y * basis_y)
            for basis_x, basis_y in square_axes(first["theta"])
        )
        second_radius = 0.5 * sum(
            abs(axis_x * basis_x + axis_y * basis_y)
            for basis_x, basis_y in square_axes(second["theta"])
        )
        best = max(best, projected_distance - first_radius - second_radius)
    return best


def min_pair_margin(squares: list[dict[str, float]]) -> tuple[float, tuple[int, int]]:
    worst = float("inf")
    worst_pair = (-1, -1)
    for first_index in range(len(squares)):
        for second_index in range(first_index + 1, len(squares)):
            margin = pair_margin(squares[first_index], squares[second_index])
            if margin < worst:
                worst = margin
                worst_pair = (first_index, second_index)
    return worst, worst_pair


def span(squares: list[dict[str, float]]) -> tuple[float, float]:
    xs = [square["x"] for square in squares]
    ys = [square["y"] for square in squares]
    return max(xs) - min(xs), max(ys) - min(ys)


def interpolate_angle(start: float, end: float, fraction: float) -> float:
    delta = end - start
    while delta > math.pi / 2.0:
        delta -= math.pi
    while delta < -math.pi / 2.0:
        delta += math.pi
    return start + fraction * delta


def interpolate_squares(
    start: list[dict[str, float]], end: list[dict[str, float]], fraction: float
) -> list[dict[str, float]]:
    return [
        {
            "x": (1.0 - fraction) * first["x"] + fraction * second["x"],
            "y": (1.0 - fraction) * first["y"] + fraction * second["y"],
            "theta": interpolate_angle(first["theta"], second["theta"], fraction),
        }
        for first, second in zip(start, end)
    ]


def normalize_to_origin(squares: list[dict[str, float]]) -> None:
    min_x = min(square["x"] for square in squares)
    min_y = min(square["y"] for square in squares)
    for square in squares:
        square["x"] -= min_x
        square["y"] -= min_y


def read_squares(path: Path) -> list[dict[str, float]]:
    raw = json.loads(path.read_text())
    return [
        {
            "x": float(square["x"]),
            "y": float(square["y"]),
            "theta": float(square["theta"]),
        }
        for square in raw["squares"]
    ]


def path_worst(
    packings: list[list[dict[str, float]]], samples: int
) -> tuple[float, int, float, tuple[int, int], float, float]:
    worst_margin = float("inf")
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


def parser() -> argparse.Namespace:
    argument_parser = argparse.ArgumentParser(description=__doc__)
    argument_parser.add_argument(
        "--input-dir",
        type=Path,
        default=Path("build/continuity-work/height-relaxed-path-rank41-fine"),
    )
    argument_parser.add_argument(
        "--out-dir",
        type=Path,
        default=Path("build/continuity-work/height-relaxed-path-rank41-waypoint"),
    )
    argument_parser.add_argument("--samples", type=int, default=101)
    args = argument_parser.parse_args()
    if args.samples < 2:
        argument_parser.error("--samples must be at least 2")
    return args


def main() -> None:
    args = parser()
    input_paths = sorted(args.input_dir.glob("rank41-step*.json"))
    if len(input_paths) < WAYPOINT_SEGMENT + 2:
        raise SystemExit("rank 41 path inputs are missing")
    args.out_dir.mkdir(parents=True, exist_ok=True)
    for stale in args.out_dir.glob("rank41-step*.json"):
        stale.unlink()
    for path in input_paths:
        shutil.copy2(path, args.out_dir / path.name)

    start = read_squares(input_paths[WAYPOINT_SEGMENT])
    end = read_squares(input_paths[WAYPOINT_SEGMENT + 1])
    waypoint = interpolate_squares(start, end, WAYPOINT_FRACTION)
    for index, update in WAYPOINT_UPDATES.items():
        waypoint[index].update(update)
    normalize_to_origin(waypoint)
    width, height = span(waypoint)
    margin, pair = min_pair_margin(waypoint)
    output = {
        "a": width,
        "b": height,
        "n": len(waypoint),
        "source": (
            "rank41_waypoint:"
            f"segment={WAYPOINT_SEGMENT},fraction={WAYPOINT_FRACTION}"
        ),
        "valid": margin >= 0.0,
        "min_pair_margin": margin,
        "worst_pair": pair,
        "squares": waypoint,
    }
    waypoint_path = args.out_dir / "rank41-step01_waypoint.json"
    waypoint_path.write_text(json.dumps(output, indent=2, sort_keys=True) + "\n")

    packings = [read_squares(path) for path in sorted(args.out_dir.glob("rank41-step*.json"))]
    worst_margin, segment, fraction, pair, max_width, max_height = path_worst(
        packings, args.samples
    )
    print(
        "waypoint="
        f"{waypoint_path} valid={output['valid']} "
        f"waypoint_margin={margin:.12g} waypoint_span={width:.12g}x{height:.12g}"
    )
    print(
        "path "
        f"segments={len(packings) - 1} worst_margin={worst_margin:.12g} "
        f"worst_segment={segment} worst_fraction={fraction:.12g} "
        f"worst_pair={pair[0]},{pair[1]} "
        f"max_span={max_width:.12g}x{max_height:.12g}"
    )


if __name__ == "__main__":
    main()
