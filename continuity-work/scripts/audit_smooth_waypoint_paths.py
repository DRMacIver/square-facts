#!/usr/bin/env python3
"""Audit smooth interpolants through saved waypoint paths.

The boundary-stack rank 6 and rank 16 endpoint paths have valid LP waypoints
but small overlaps along straight-line chords between consecutive waypoints.
This diagnostic tests whether the overlap is mainly chord error by replacing
the linear segment interpolation with a Catmull--Rom style cubic interpolation
through neighbouring waypoint positions and unwrapped angles.

This is sampled numerical path evidence only.  It writes under ``build/`` and
does not update atlas data.
"""

from __future__ import annotations

import argparse
import csv
import json
import math
import re
from pathlib import Path

from construct_boundary_stack_squeezes import span
from probe_height_relaxed_paths import interpolate_squares, min_pair_margin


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


def waypoint_paths(directory: Path) -> list[Path]:
    paths = sorted(directory.glob("rank??-step*.json"))
    if len(paths) < 2:
        raise FileNotFoundError(f"expected at least two waypoint files in {directory}")
    return paths


def rank_from_paths(paths: list[Path]) -> int:
    match = re.match(r"rank(\d\d)-step", paths[0].name)
    if match is None:
        raise ValueError(f"could not parse rank from {paths[0]}")
    return int(match.group(1))


def unwrap_angles(packings: list[list[dict[str, float]]]) -> list[list[float]]:
    square_count = len(packings[0])
    result = [[0.0] * square_count for _ in packings]
    for square_index in range(square_count):
        result[0][square_index] = packings[0][square_index]["theta"]
        for index in range(1, len(packings)):
            previous = result[index - 1][square_index]
            current = packings[index][square_index]["theta"]
            delta = current - previous
            while delta > math.pi / 2.0:
                current -= math.pi
                delta = current - previous
            while delta < -math.pi / 2.0:
                current += math.pi
                delta = current - previous
            result[index][square_index] = current
    return result


def catmull_rom(p0: float, p1: float, p2: float, p3: float, t: float) -> float:
    return 0.5 * (
        2.0 * p1
        + (-p0 + p2) * t
        + (2.0 * p0 - 5.0 * p1 + 4.0 * p2 - p3) * t * t
        + (-p0 + 3.0 * p1 - 3.0 * p2 + p3) * t * t * t
    )


def smooth_interpolate(
    packings: list[list[dict[str, float]]],
    angles: list[list[float]],
    segment: int,
    fraction: float,
) -> list[dict[str, float]]:
    last = len(packings) - 1
    before = max(0, segment - 1)
    start = segment
    end = segment + 1
    after = min(last, segment + 2)
    squares: list[dict[str, float]] = []
    for square_index in range(len(packings[start])):
        squares.append(
            {
                "x": catmull_rom(
                    packings[before][square_index]["x"],
                    packings[start][square_index]["x"],
                    packings[end][square_index]["x"],
                    packings[after][square_index]["x"],
                    fraction,
                ),
                "y": catmull_rom(
                    packings[before][square_index]["y"],
                    packings[start][square_index]["y"],
                    packings[end][square_index]["y"],
                    packings[after][square_index]["y"],
                    fraction,
                ),
                "theta": catmull_rom(
                    angles[before][square_index],
                    angles[start][square_index],
                    angles[end][square_index],
                    angles[after][square_index],
                    fraction,
                ),
            }
        )
    return squares


def audit_path(
    packings: list[list[dict[str, float]]],
    samples: int,
    *,
    smooth: bool,
) -> tuple[float, int, float, tuple[int, int], float, float]:
    angles = unwrap_angles(packings)
    worst_margin = math.inf
    worst_segment = -1
    worst_fraction = 0.0
    worst_pair = (-1, -1)
    max_width = 0.0
    max_height = 0.0
    for segment in range(len(packings) - 1):
        for sample in range(samples):
            fraction = sample / (samples - 1)
            if smooth:
                candidate = smooth_interpolate(packings, angles, segment, fraction)
            else:
                candidate = interpolate_squares(
                    packings[segment], packings[segment + 1], fraction
                )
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
    parser.add_argument(
        "--dirs",
        nargs="+",
        type=Path,
        default=[
            Path("build/continuity-work/boundary-stack-rank6-waypoint-path/segments128"),
            Path(
                "build/continuity-work/boundary-stack-residual-angle-waypoint-path/"
                "rank16-segments128"
            ),
        ],
    )
    parser.add_argument("--samples", type=int, default=51)
    parser.add_argument(
        "--summary-csv",
        type=Path,
        default=Path("build/continuity-work/smooth-waypoint-path-audit.csv"),
    )
    args = parser.parse_args()
    if args.samples < 2:
        parser.error("--samples must be at least 2")
    return args


def main() -> None:
    args = parse_args()
    rows: list[dict[str, object]] = []
    for directory in args.dirs:
        paths = waypoint_paths(directory)
        rank = rank_from_paths(paths)
        packings = [read_squares(path) for path in paths]
        segments = len(packings) - 1
        linear = audit_path(packings, args.samples, smooth=False)
        smooth = audit_path(packings, args.samples, smooth=True)
        rows.append(
            {
                "rank": rank,
                "segments": segments,
                "samples": args.samples,
                "linear_margin": f"{linear[0]:.12g}",
                "linear_worst_segment": linear[1],
                "linear_worst_fraction": f"{linear[2]:.12g}",
                "linear_worst_pair": f"{linear[3][0]}-{linear[3][1]}",
                "linear_max_width": f"{linear[4]:.12g}",
                "linear_max_height": f"{linear[5]:.12g}",
                "smooth_margin": f"{smooth[0]:.12g}",
                "smooth_worst_segment": smooth[1],
                "smooth_worst_fraction": f"{smooth[2]:.12g}",
                "smooth_worst_pair": f"{smooth[3][0]}-{smooth[3][1]}",
                "smooth_max_width": f"{smooth[4]:.12g}",
                "smooth_max_height": f"{smooth[5]:.12g}",
                "directory": str(directory),
            }
        )
        print(
            " ".join(
                [
                    f"rank={rank}",
                    f"segments={segments}",
                    f"linear={linear[0]:.12g}",
                    f"smooth={smooth[0]:.12g}",
                    f"smooth_span={smooth[4]:.12g}x{smooth[5]:.12g}",
                ]
            ),
            flush=True,
        )

    args.summary_csv.parent.mkdir(parents=True, exist_ok=True)
    fieldnames = [
        "rank",
        "segments",
        "samples",
        "linear_margin",
        "linear_worst_segment",
        "linear_worst_fraction",
        "linear_worst_pair",
        "linear_max_width",
        "linear_max_height",
        "smooth_margin",
        "smooth_worst_segment",
        "smooth_worst_fraction",
        "smooth_worst_pair",
        "smooth_max_width",
        "smooth_max_height",
        "directory",
    ]
    with args.summary_csv.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=fieldnames, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    print(f"rows={len(rows)} output={args.summary_csv}")


if __name__ == "__main__":
    main()
