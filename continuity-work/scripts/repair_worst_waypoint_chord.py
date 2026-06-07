#!/usr/bin/env python3
"""Try to repair the worst chord in saved waypoint paths by inserting a midpoint.

For rank 6 and rank 16 the waypoint paths have tiny overlaps along straight
segments between valid waypoint packings.  This diagnostic takes the worst
linear chord in each saved path, optimizes a single intermediate packing near
the chord midpoint, and audits the two half-chords through that midpoint.

This is local numerical evidence only.  It writes under ``build/`` and does
not update atlas data.
"""

from __future__ import annotations

import argparse
import csv
import math
from pathlib import Path

import numpy as np
from scipy.optimize import minimize

from audit_smooth_waypoint_paths import read_squares, waypoint_paths
from construct_boundary_stack_squeezes import span
from probe_height_relaxed_paths import (
    interpolate_angle,
    interpolate_squares,
    min_pair_margin,
    pair_margin,
)


def flatten(squares: list[dict[str, float]]) -> np.ndarray:
    return np.array(
        [
            value
            for square in squares
            for value in (square["x"], square["y"], square["theta"])
        ],
        dtype=float,
    )


def unflatten(values: np.ndarray, count: int) -> list[dict[str, float]]:
    return [
        {
            "x": float(values[3 * index]),
            "y": float(values[3 * index + 1]),
            "theta": float(values[3 * index + 2]),
        }
        for index in range(count)
    ]


def angle_difference(first: float, second: float) -> float:
    return interpolate_angle(second, first, 1.0) - first


def segment_metrics(
    start: list[dict[str, float]],
    end: list[dict[str, float]],
    samples: int,
) -> tuple[float, int, float, tuple[int, int], float, float]:
    worst_margin = math.inf
    worst_sample = -1
    worst_fraction = 0.0
    worst_pair = (-1, -1)
    max_width = 0.0
    max_height = 0.0
    for sample in range(samples):
        fraction = sample / (samples - 1)
        candidate = interpolate_squares(start, end, fraction)
        margin, pair = min_pair_margin(candidate)
        width, height = span(candidate)
        max_width = max(max_width, width)
        max_height = max(max_height, height)
        if margin < worst_margin:
            worst_margin = margin
            worst_sample = sample
            worst_fraction = fraction
            worst_pair = pair
    return worst_margin, worst_sample, worst_fraction, worst_pair, max_width, max_height


def worst_segment(
    packings: list[list[dict[str, float]]], samples: int
) -> tuple[int, tuple[float, int, float, tuple[int, int], float, float]]:
    worst_index = -1
    worst_metrics: tuple[float, int, float, tuple[int, int], float, float] | None = None
    for index, (start, end) in enumerate(zip(packings, packings[1:])):
        metrics = segment_metrics(start, end, samples)
        if worst_metrics is None or metrics[0] < worst_metrics[0]:
            worst_metrics = metrics
            worst_index = index
    assert worst_metrics is not None
    return worst_index, worst_metrics


def midpoint(start: list[dict[str, float]], end: list[dict[str, float]]) -> list[dict[str, float]]:
    return interpolate_squares(start, end, 0.5)


def path_metrics(
    start: list[dict[str, float]],
    middle: list[dict[str, float]],
    end: list[dict[str, float]],
    samples: int,
) -> tuple[float, tuple[int, int], float, float]:
    first = segment_metrics(start, middle, samples)
    second = segment_metrics(middle, end, samples)
    if first[0] <= second[0]:
        margin, pair = first[0], first[3]
    else:
        margin, pair = second[0], second[3]
    return margin, pair, max(first[4], second[4]), max(first[5], second[5])


def contact_neighborhood(
    start: list[dict[str, float]],
    middle: list[dict[str, float]],
    end: list[dict[str, float]],
    active_pair: tuple[int, int],
    tolerance: float,
) -> list[int]:
    moving = set(active_pair)
    packings = [start, middle, end]
    for active_index in active_pair:
        for other_index in range(len(middle)):
            if other_index == active_index:
                continue
            if any(
                pair_margin(packing[active_index], packing[other_index]) <= tolerance
                for packing in packings
            ):
                moving.add(other_index)
    return sorted(moving)


def flatten_indices(
    squares: list[dict[str, float]], moving_indices: list[int]
) -> np.ndarray:
    return np.array(
        [
            value
            for index in moving_indices
            for value in (
                squares[index]["x"],
                squares[index]["y"],
                squares[index]["theta"],
            )
        ],
        dtype=float,
    )


def replace_indices(
    base: list[dict[str, float]], moving_indices: list[int], values: np.ndarray
) -> list[dict[str, float]]:
    result = [dict(square) for square in base]
    for offset, index in enumerate(moving_indices):
        result[index] = {
            "x": float(values[3 * offset]),
            "y": float(values[3 * offset + 1]),
            "theta": float(values[3 * offset + 2]),
        }
    return result


def objective_factory(
    start: list[dict[str, float]],
    end: list[dict[str, float]],
    target: list[dict[str, float]],
    moving_indices: list[int],
    width_cap: float,
    height_cap: float,
    samples: int,
    displacement_weight: float,
):
    target_values = flatten_indices(target, moving_indices)

    def objective(values: np.ndarray) -> float:
        middle = replace_indices(target, moving_indices, values)
        mid_margin, _ = min_pair_margin(middle)
        path_margin, _, max_width, max_height = path_metrics(
            start, middle, end, samples
        )
        displacement = values - target_values
        score = displacement_weight * float(np.dot(displacement, displacement))
        score += 1.0e8 * max(0.0, -mid_margin) ** 2
        score += 1.0e8 * max(0.0, -path_margin) ** 2
        score += 1.0e7 * max(0.0, max_width - width_cap) ** 2
        score += 1.0e7 * max(0.0, max_height - height_cap) ** 2
        return score

    return objective


def repair_segment(
    start: list[dict[str, float]],
    end: list[dict[str, float]],
    moving_indices: list[int],
    width_cap: float,
    height_cap: float,
    samples: int,
    maxiter: int,
    displacement_weight: float,
) -> tuple[object, list[dict[str, float]], tuple[float, tuple[int, int], float, float]]:
    target = midpoint(start, end)
    result = minimize(
        objective_factory(
            start,
            end,
            target,
            moving_indices,
            width_cap,
            height_cap,
            samples,
            displacement_weight,
        ),
        flatten_indices(target, moving_indices),
        method="L-BFGS-B",
        options={"maxiter": maxiter, "ftol": 1.0e-15},
    )
    middle = replace_indices(target, moving_indices, result.x)
    return result, middle, path_metrics(start, middle, end, samples)


def inferred_caps(rank: int) -> tuple[float, float]:
    if rank == 6:
        return 5.0, 4.95
    if rank == 16:
        return 3.0, 4.0
    raise ValueError(f"no default caps for rank {rank}")


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--dirs",
        nargs="+",
        type=Path,
        default=[
            Path("build/continuity-work/boundary-stack-rank6-waypoint-path-rerun/segments256"),
            Path(
                "build/continuity-work/boundary-stack-residual-angle-waypoint-path-rerun/"
                "rank16-segments256"
            ),
        ],
    )
    parser.add_argument("--samples", type=int, default=11)
    parser.add_argument("--maxiter", type=int, default=250)
    parser.add_argument("--displacement-weight", type=float, default=1.0e-2)
    parser.add_argument(
        "--moving-mode",
        choices=["all", "contact-neighborhood", "worst-pair"],
        default="worst-pair",
        help="which midpoint variables to optimize",
    )
    parser.add_argument(
        "--contact-tolerance",
        type=float,
        default=1.0e-3,
        help="near-contact threshold for --moving-mode contact-neighborhood",
    )
    parser.add_argument(
        "--summary-csv",
        type=Path,
        default=Path("build/continuity-work/worst-waypoint-chord-repair.csv"),
    )
    args = parser.parse_args()
    if args.samples < 2:
        parser.error("--samples must be at least 2")
    if args.maxiter < 1:
        parser.error("--maxiter must be positive")
    return args


def main() -> None:
    args = parse_args()
    rows: list[dict[str, object]] = []
    for directory in args.dirs:
        paths = waypoint_paths(directory)
        rank = int(paths[0].name[4:6])
        packings = [read_squares(path) for path in paths]
        index, before = worst_segment(packings, args.samples)
        if args.moving_mode == "all":
            moving_indices = list(range(len(packings[index])))
        elif args.moving_mode == "contact-neighborhood":
            moving_indices = contact_neighborhood(
                packings[index],
                midpoint(packings[index], packings[index + 1]),
                packings[index + 1],
                before[3],
                args.contact_tolerance,
            )
        else:
            moving_indices = sorted(before[3])
        print(
            " ".join(
                [
                    f"rank={rank}",
                    f"segments={len(packings) - 1}",
                    f"worst_segment={index}",
                    f"before={before[0]:.12g}",
                    f"pair={before[3][0]}-{before[3][1]}",
                    f"fraction={before[2]:.12g}",
                    f"moving={','.join(str(i) for i in moving_indices)}",
                ]
            ),
            flush=True,
        )
        width_cap, height_cap = inferred_caps(rank)
        result, middle, after = repair_segment(
            packings[index],
            packings[index + 1],
            moving_indices,
            width_cap,
            height_cap,
            args.samples,
            args.maxiter,
            args.displacement_weight,
        )
        mid_margin, mid_pair = min_pair_margin(middle)
        mid_width, mid_height = span(middle)
        rows.append(
            {
                "rank": rank,
                "segments": len(packings) - 1,
                "segment": index,
                "samples": args.samples,
                "moving_mode": args.moving_mode,
                "moving_indices": ",".join(str(index) for index in moving_indices),
                "contact_tolerance": f"{args.contact_tolerance:.12g}",
                "before_margin": f"{before[0]:.12g}",
                "before_pair": f"{before[3][0]}-{before[3][1]}",
                "before_max_width": f"{before[4]:.12g}",
                "before_max_height": f"{before[5]:.12g}",
                "status": "repaired" if after[0] >= -1.0e-9 else "not-repaired",
                "after_margin": f"{after[0]:.12g}",
                "after_pair": f"{after[1][0]}-{after[1][1]}",
                "after_max_width": f"{after[2]:.12g}",
                "after_max_height": f"{after[3]:.12g}",
                "midpoint_margin": f"{mid_margin:.12g}",
                "midpoint_pair": f"{mid_pair[0]}-{mid_pair[1]}",
                "midpoint_width": f"{mid_width:.12g}",
                "midpoint_height": f"{mid_height:.12g}",
                "optimizer_success": str(result.success).lower(),
                "objective": f"{float(result.fun):.12g}",
                "message": str(result.message),
                "directory": str(directory),
            }
        )
        print(
            " ".join(
                [
                    f"rank={rank}",
                    f"segment={index}",
                    f"before={before[0]:.12g}",
                    f"after={after[0]:.12g}",
                    f"status={rows[-1]['status']}",
                    f"success={result.success}",
                ]
            ),
            flush=True,
        )

    args.summary_csv.parent.mkdir(parents=True, exist_ok=True)
    fieldnames = [
        "rank",
        "segments",
        "segment",
        "samples",
        "moving_mode",
        "moving_indices",
        "contact_tolerance",
        "before_margin",
        "before_pair",
        "before_max_width",
        "before_max_height",
        "status",
        "after_margin",
        "after_pair",
        "after_max_width",
        "after_max_height",
        "midpoint_margin",
        "midpoint_pair",
        "midpoint_width",
        "midpoint_height",
        "optimizer_success",
        "objective",
        "message",
        "directory",
    ]
    with args.summary_csv.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=fieldnames, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    print(f"rows={len(rows)} output={args.summary_csv}")


if __name__ == "__main__":
    main()
