#!/usr/bin/env python3
"""Try to repair the final waypoint chord for boundary-stack endpoint paths.

The rank 6 and rank 16 waypoint probes both produce valid left endpoints, but
the final labelled straight segment into the endpoint has a small overlap.  In
those probes the endpoint is chosen by an LP objective that minimizes residual
motion, not by sampled path clearance.  This script keeps the endpoint boundary
stack fixed, lets only the residual endpoint centers move, and directly
optimizes the sampled final segment.

This is exploratory path evidence.  It writes only under ``build/`` and does
not update atlas data.
"""

from __future__ import annotations

import argparse
import csv
import math
import random
import sys
from dataclasses import dataclass
from pathlib import Path

import numpy as np
from scipy.optimize import minimize

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from boundary_stack_rank6_waypoint_path_probe import Rank6Model
from boundary_stack_residual_angle_waypoint_path_probe import (
    build_model as build_residual_angle_model,
)
from boundary_stack_residual_angle_waypoint_path_probe import (
    load_angle_deltas,
    solve_waypoint as solve_residual_angle_waypoint,
)
from cell_squeeze_common import read_atlas
from construct_boundary_stack_squeezes import read_candidates, shifted_to_origin, span
from probe_height_relaxed_paths import interpolate_squares, min_pair_margin


@dataclass(frozen=True)
class RepairCase:
    rank: int
    boundary_count: int
    endpoint_a: float
    endpoint_b: float
    path_width_cap: float
    previous: list[dict[str, float]]
    prefix_packings: list[list[dict[str, float]]]
    boundary_endpoint: list[dict[str, float]]
    residual_thetas: tuple[float, ...]
    initial_endpoint: list[dict[str, float]]
    source: str


def parse_ranks(raw: str) -> list[int]:
    return [int(part) for part in raw.split(",") if part.strip()]


def residual_vector(squares: list[dict[str, float]], boundary_count: int) -> np.ndarray:
    values: list[float] = []
    for square in squares[boundary_count:]:
        values.extend([square["x"], square["y"]])
    return np.array(values, dtype=float)


def endpoint_from_vector(case: RepairCase, z: np.ndarray) -> list[dict[str, float]]:
    residual = []
    for index, theta in enumerate(case.residual_thetas):
        residual.append(
            {
                "x": float(z[2 * index]),
                "y": float(z[2 * index + 1]),
                "theta": theta,
            }
        )
    return shifted_to_origin(case.boundary_endpoint + residual)


def sampled_segment_metrics(
    start: list[dict[str, float]],
    end: list[dict[str, float]],
    samples: int,
) -> tuple[float, float, float, tuple[int, int]]:
    max_width = 0.0
    max_height = 0.0
    min_margin = math.inf
    min_pair = (-1, -1)
    for sample in range(samples):
        fraction = sample / (samples - 1)
        candidate = interpolate_squares(start, end, fraction)
        width, height = span(candidate)
        margin, pair = min_pair_margin(candidate)
        max_width = max(max_width, width)
        max_height = max(max_height, height)
        if margin < min_margin:
            min_margin = margin
            min_pair = pair
    return max_width, max_height, min_margin, min_pair


def full_path_metrics(
    packings: list[list[dict[str, float]]], samples: int
) -> tuple[float, float, float, tuple[int, int]]:
    max_width = 0.0
    max_height = 0.0
    min_margin = math.inf
    min_pair = (-1, -1)
    for start, end in zip(packings, packings[1:]):
        width, height, margin, pair = sampled_segment_metrics(start, end, samples)
        max_width = max(max_width, width)
        max_height = max(max_height, height)
        if margin < min_margin:
            min_margin = margin
            min_pair = pair
    return max_width, max_height, min_margin, min_pair


def build_rank6_case(
    atlas_path: Path,
    classification_csv: Path,
    segments: int,
) -> RepairCase:
    model = Rank6Model(atlas_path, classification_csv)
    prefix = [list(model.right_squares)]
    previous = list(model.right_squares)
    for index in range(1, segments):
        previous = model.solve_waypoint(index / segments, previous, model.endpoints.a_right)
        prefix.append(previous)
    endpoint = model.solve_waypoint(1.0, previous, model.endpoints.a_left)
    return RepairCase(
        rank=6,
        boundary_count=model.boundary_count,
        endpoint_a=model.endpoints.a_left,
        endpoint_b=model.endpoints.t_left,
        path_width_cap=model.endpoints.a_right,
        previous=previous,
        prefix_packings=prefix,
        boundary_endpoint=model.boundary(1.0),
        residual_thetas=tuple(
            square["theta"] for square in endpoint[model.boundary_count:]
        ),
        initial_endpoint=endpoint,
        source="fixed-orientation-rank6-waypoint",
    )


def build_residual_angle_case(
    atlas_path: Path,
    classification_csv: Path,
    residual_angle_csv: Path,
    rank: int,
    segments: int,
) -> RepairCase:
    atlas = read_atlas(atlas_path)
    candidates = {
        candidate.rank: candidate
        for candidate in read_candidates(classification_csv, atlas.scale)
    }
    angle_deltas = load_angle_deltas(residual_angle_csv)
    model = build_residual_angle_model(
        atlas, classification_csv, angle_deltas, candidates[rank]
    )
    prefix = [list(model.right_squares)]
    previous = list(model.right_squares)
    for index in range(1, segments):
        previous = solve_residual_angle_waypoint(
            model, index / segments, previous, model.right_a
        )
        prefix.append(previous)
    endpoint = solve_residual_angle_waypoint(
        model, 1.0, previous, model.endpoint_a
    )
    residual_theta = model.theta0 + model.residual_angle_delta
    return RepairCase(
        rank=rank,
        boundary_count=model.boundary_count,
        endpoint_a=model.endpoint_a,
        endpoint_b=model.endpoint_b,
        path_width_cap=model.right_a,
        previous=previous,
        prefix_packings=prefix,
        boundary_endpoint=model.boundary(1.0),
        residual_thetas=tuple(
            residual_theta for _ in endpoint[model.boundary_count:]
        ),
        initial_endpoint=endpoint,
        source="residual-angle-waypoint",
    )


def objective_factory(
    case: RepairCase,
    z_initial: np.ndarray,
    segment_samples: int,
    displacement_weight: float,
):
    def objective(z: np.ndarray) -> float:
        endpoint = endpoint_from_vector(case, z)
        endpoint_width, endpoint_height = span(endpoint)
        endpoint_margin, _ = min_pair_margin(endpoint)
        path_width, path_height, path_margin, _ = sampled_segment_metrics(
            case.previous, endpoint, segment_samples
        )
        score = 0.0
        score += 1.0e8 * max(0.0, endpoint_width - case.endpoint_a) ** 2
        score += 1.0e8 * max(0.0, endpoint_height - case.endpoint_b) ** 2
        score += 1.0e8 * max(0.0, -endpoint_margin) ** 2
        score += 1.0e7 * max(0.0, path_width - case.path_width_cap) ** 2
        score += 1.0e7 * max(0.0, path_height - case.endpoint_b) ** 2
        score += 1.0e8 * max(0.0, -path_margin) ** 2
        score += displacement_weight * float(np.dot(z - z_initial, z - z_initial))
        return score

    return objective


def optimize_case(
    case: RepairCase,
    *,
    tries: int,
    maxiter: int,
    segment_samples: int,
    audit_samples: int,
    seed: int,
    jitter: float,
    displacement_weight: float,
) -> dict[str, object]:
    rng = random.Random(seed + 1009 * case.rank)
    z_initial = residual_vector(case.initial_endpoint, case.boundary_count)
    objective = objective_factory(
        case, z_initial, segment_samples, displacement_weight
    )
    starts = [z_initial]
    while len(starts) < tries:
        starts.append(
            z_initial
            + np.array(
                [rng.gauss(0.0, jitter) for _ in range(len(z_initial))],
                dtype=float,
            )
        )
    best_z = z_initial
    best_value = math.inf
    for start_index, start in enumerate(starts, start=1):
        result = minimize(
            objective,
            start,
            method="Powell",
            options={"maxiter": maxiter, "xtol": 1.0e-11, "ftol": 1.0e-11},
        )
        value = float(result.fun)
        if value < best_value:
            best_value = value
            best_z = np.asarray(result.x, dtype=float)
            endpoint = endpoint_from_vector(case, best_z)
            width, height = span(endpoint)
            margin, pair = min_pair_margin(endpoint)
            path_width, path_height, path_margin, path_pair = sampled_segment_metrics(
                case.previous, endpoint, segment_samples
            )
            print(
                " ".join(
                    [
                        f"rank={case.rank}",
                        f"start={start_index}/{tries}",
                        f"objective={best_value:.12g}",
                        f"endpoint={width:.12g}x{height:.12g}",
                        f"endpoint_margin={margin:.12g}",
                        f"endpoint_pair={pair[0]}-{pair[1]}",
                        f"path_margin={path_margin:.12g}",
                        f"path_pair={path_pair[0]}-{path_pair[1]}",
                    ]
                ),
                flush=True,
            )
    endpoint = endpoint_from_vector(case, best_z)
    endpoint_width, endpoint_height = span(endpoint)
    endpoint_margin, endpoint_pair = min_pair_margin(endpoint)
    segment_width, segment_height, segment_margin, segment_pair = sampled_segment_metrics(
        case.previous, endpoint, audit_samples
    )
    full_width, full_height, full_margin, full_pair = full_path_metrics(
        case.prefix_packings + [endpoint], audit_samples
    )
    endpoint_ok = (
        endpoint_width <= case.endpoint_a + 1.0e-9
        and endpoint_height <= case.endpoint_b + 1.0e-9
        and endpoint_margin >= -1.0e-9
    )
    segment_ok = (
        segment_width <= case.path_width_cap + 1.0e-9
        and segment_height <= case.endpoint_b + 1.0e-9
        and segment_margin >= -1.0e-9
    )
    full_ok = (
        full_width <= case.path_width_cap + 1.0e-9
        and full_height <= case.endpoint_b + 1.0e-9
        and full_margin >= -1.0e-9
    )
    return {
        "rank": case.rank,
        "status": (
            "sampled-path-valid"
            if endpoint_ok and segment_ok and full_ok
            else "final-segment-valid"
            if endpoint_ok and segment_ok
            else "not-repaired"
        ),
        "objective": f"{best_value:.12g}",
        "endpoint_width": f"{endpoint_width:.12g}",
        "endpoint_height": f"{endpoint_height:.12g}",
        "endpoint_margin": f"{endpoint_margin:.12g}",
        "endpoint_pair": f"{endpoint_pair[0]}-{endpoint_pair[1]}",
        "segment_max_width": f"{segment_width:.12g}",
        "segment_max_height": f"{segment_height:.12g}",
        "segment_min_margin": f"{segment_margin:.12g}",
        "segment_pair": f"{segment_pair[0]}-{segment_pair[1]}",
        "full_max_width": f"{full_width:.12g}",
        "full_max_height": f"{full_height:.12g}",
        "full_min_margin": f"{full_margin:.12g}",
        "full_pair": f"{full_pair[0]}-{full_pair[1]}",
        "source": case.source,
    }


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
    parser.add_argument("--ranks", default="6,16")
    parser.add_argument("--segments", type=int, default=64)
    parser.add_argument("--tries", type=int, default=1)
    parser.add_argument("--maxiter", type=int, default=40)
    parser.add_argument("--segment-samples", type=int, default=11)
    parser.add_argument("--audit-samples", type=int, default=21)
    parser.add_argument("--seed", type=int, default=20260607)
    parser.add_argument("--jitter", type=float, default=0.01)
    parser.add_argument("--displacement-weight", type=float, default=1.0e-4)
    parser.add_argument(
        "--summary-csv",
        type=Path,
        default=Path("build/continuity-work/boundary-stack-final-segment-repair.csv"),
    )
    args = parser.parse_args()
    if args.segments < 2:
        parser.error("--segments must be at least 2")
    if args.tries < 1:
        parser.error("--tries must be positive")
    if args.segment_samples < 2 or args.audit_samples < 2:
        parser.error("sample counts must be at least 2")
    return args


def main() -> None:
    args = parse_args()
    rows: list[dict[str, object]] = []
    for rank in parse_ranks(args.ranks):
        if rank == 6:
            case = build_rank6_case(args.atlas_path, args.classification_csv, args.segments)
        else:
            case = build_residual_angle_case(
                args.atlas_path,
                args.classification_csv,
                args.residual_angle_csv,
                rank,
                args.segments,
            )
        rows.append(
            optimize_case(
                case,
                tries=args.tries,
                maxiter=args.maxiter,
                segment_samples=args.segment_samples,
                audit_samples=args.audit_samples,
                seed=args.seed,
                jitter=args.jitter,
                displacement_weight=args.displacement_weight,
            )
        )

    args.summary_csv.parent.mkdir(parents=True, exist_ok=True)
    fieldnames = [
        "rank",
        "status",
        "objective",
        "endpoint_width",
        "endpoint_height",
        "endpoint_margin",
        "endpoint_pair",
        "segment_max_width",
        "segment_max_height",
        "segment_min_margin",
        "segment_pair",
        "full_max_width",
        "full_max_height",
        "full_min_margin",
        "full_pair",
        "source",
    ]
    with args.summary_csv.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=fieldnames, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    for row in rows:
        print(
            " ".join(
                [
                    f"rank={row['rank']}",
                    f"status={row['status']}",
                    f"segment_margin={row['segment_min_margin']}",
                    f"full_margin={row['full_min_margin']}",
                    f"output={args.summary_csv}",
                ]
            )
        )


if __name__ == "__main__":
    main()
