#!/usr/bin/env python3
"""Sample linear paths through saved height-relaxed tightener outputs.

The height-relaxed bridge probe writes a sequence of valid packings for each
rank.  This script checks the simplest possible connecting path: linearly
interpolate the labelled centers and angles between consecutive saved outputs,
then sample that interpolation and test pairwise separating-axis margins.

This is heuristic path evidence, not a certificate.  It writes only a summary
CSV under ``build/`` by default.
"""

from __future__ import annotations

import argparse
import csv
import json
import math
from pathlib import Path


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


def rank_paths(input_dir: Path, rank: int) -> list[Path]:
    paths = sorted(input_dir.glob(f"rank{rank:02d}-step*.json"))
    if len(paths) < 2:
        raise FileNotFoundError(f"expected at least two saved paths for rank {rank}")
    return paths


def parse_ranks(text: str | None, input_dir: Path) -> list[int]:
    if text:
        return [int(part) for part in text.split(",") if part]
    ranks = {
        int(path.name[len("rank") : len("rank") + 2])
        for path in input_dir.glob("rank??-step00.json")
    }
    return sorted(ranks)


def audit_rank(input_dir: Path, rank: int, samples: int) -> dict[str, object]:
    paths = rank_paths(input_dir, rank)
    packings = [read_squares(path) for path in paths]
    worst_margin = float("inf")
    worst_segment = -1
    worst_fraction = 0.0
    worst_pair = (-1, -1)
    max_width = 0.0
    max_height = 0.0

    for segment, (start, end) in enumerate(zip(packings, packings[1:])):
        if len(start) != len(end):
            return {
                "rank": rank,
                "status": "incompatible-counts",
                "segments": len(packings) - 1,
                "worst_margin": "",
                "worst_segment": segment,
                "worst_fraction": "",
                "worst_pair": "",
                "max_width": "",
                "max_height": "",
            }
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

    return {
        "rank": rank,
        "status": "sampled-path-valid" if worst_margin >= 0.0 else "sampled-path-overlap",
        "segments": len(packings) - 1,
        "worst_margin": f"{worst_margin:.12g}",
        "worst_segment": worst_segment,
        "worst_fraction": f"{worst_fraction:.12g}",
        "worst_pair": f"{worst_pair[0]},{worst_pair[1]}",
        "max_width": f"{max_width:.12g}",
        "max_height": f"{max_height:.12g}",
    }


def parser() -> argparse.Namespace:
    argument_parser = argparse.ArgumentParser(description=__doc__)
    argument_parser.add_argument(
        "--input-dir",
        type=Path,
        default=Path("build/continuity-work/height-relaxed-path-fine"),
    )
    argument_parser.add_argument(
        "--output",
        type=Path,
        default=Path("build/continuity-work/height-relaxed-path-audit.csv"),
    )
    argument_parser.add_argument("--ranks")
    argument_parser.add_argument("--samples", type=int, default=101)
    args = argument_parser.parse_args()
    if args.samples < 2:
        argument_parser.error("--samples must be at least 2")
    return args


def main() -> None:
    args = parser()
    ranks = parse_ranks(args.ranks, args.input_dir)
    rows = [audit_rank(args.input_dir, rank, args.samples) for rank in ranks]
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open("w", newline="") as stream:
        fieldnames = [
            "rank",
            "status",
            "segments",
            "worst_margin",
            "worst_segment",
            "worst_fraction",
            "worst_pair",
            "max_width",
            "max_height",
        ]
        writer = csv.DictWriter(stream, fieldnames=fieldnames, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    counts: dict[str, int] = {}
    for row in rows:
        counts[str(row["status"])] = counts.get(str(row["status"]), 0) + 1
    summary = " ".join(f"{status}={count}" for status, count in sorted(counts.items()))
    print(f"audited={len(rows)} {summary} output={args.output}")


if __name__ == "__main__":
    main()
