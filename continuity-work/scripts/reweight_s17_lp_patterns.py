#!/usr/bin/env python3
"""Reweight the S17 necessary-point LP against observed cell LP patterns.

This is a finite proof-mining diagnostic.  It keeps the sampled unavoidable
cut-pool constraints from the weighted point set, caps total weight, and
chooses new point weights that maximize the worst margin

    pattern robust coverage + outside_mass * outside_floor - total_weight

over observed fractional weighted-cell LP patterns.

The output is not a certificate: the cut pool and observed patterns are finite.
It tests whether the current point weights are the bottleneck for the
weighted-cell route.
"""

from __future__ import annotations

import argparse
import json
import math
import sys
from pathlib import Path
from typing import Any

import numpy as np
from scipy.optimize import linprog

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts"))

from weighted_unavoidable_lp import cut_matrix, sweep_low_coverage


DEFAULT_WEIGHTS = Path(
    "build/unavoidable/weighted-lp-4p6001-fullgrid-probe13-ipm-inset0-cover1-solve.json"
)
DEFAULT_CUT_POOL = Path("build/unavoidable/weighted-lp-4p6001-cuts.npz")
DEFAULT_CELLS = Path("build/search/s17-adaptive-cell-refine5-role-corecuts8-extensioncuts.json")
DEFAULT_PATTERNS = [
    Path("build/search/s17-role-corecuts8-lp-role-expanded-rank-cuts24.json"),
    Path("build/search/s17-role-corecuts8-lp-mixed-rank-cuts40.json"),
    Path("build/search/s17-final-role-corecuts8-lp-profile.json"),
]


def load_weight_payload_cuts(payload: dict[str, Any]) -> np.ndarray:
    rows = []
    for entry in payload.get("worst_cuts", []):
        rows.append([float(entry["x"]), float(entry["y"]), float(entry["theta"]), 0.0])
    for path_text in payload.get("extra_cuts", []):
        path = Path(path_text)
        if not path.exists():
            continue
        data = json.loads(path.read_text())
        raw_rows = data.get("cuts", data if isinstance(data, list) else [])
        for row in raw_rows:
            rows.append([float(row[0]), float(row[1]), float(row[2]), 0.0])
    if not rows:
        return np.empty((0, 4))
    return np.array(rows, dtype=float)


def load_points(path: Path) -> tuple[dict[str, Any], np.ndarray, np.ndarray]:
    payload = json.loads(path.read_text())
    denominator = float(payload.get("denominator", 1.0))
    points = []
    weights = []
    for point in payload["points"]:
        points.append([float(point["x"]), float(point["y"])])
        if "w" in point:
            weights.append(float(point["w"]))
        else:
            weights.append(float(point["weight_num"]) / denominator)
    return payload, np.array(points, dtype=float), np.array(weights, dtype=float)


def robust_cell_mask(points: np.ndarray, cell: dict[str, Any]) -> np.ndarray:
    x = float(cell["x"])
    y = float(cell["y"])
    theta = float(cell["theta"])
    xy_radius = float(cell["xy_radius"])
    theta_radius = float(cell["theta_radius"])
    c = math.cos(theta)
    s = math.sin(theta)
    dx = points[:, 0] - x
    dy = points[:, 1] - y
    along = dx * c + dy * s
    across = -dx * s + dy * c
    pos_pad = math.sqrt(2.0) * xy_radius
    dist = np.sqrt(dx * dx + dy * dy) + pos_pad
    pad = pos_pad + theta_radius * dist
    return (np.abs(along) + pad <= 0.5) & (np.abs(across) + pad <= 0.5)


def robust_cell_matrix(points: np.ndarray, cells: list[dict[str, Any]]) -> np.ndarray:
    return np.vstack([robust_cell_mask(points, cell) for cell in cells]).astype(float)


def lp_rows_from_pattern_artifact(path: Path) -> list[tuple[dict[str, Any], int]]:
    payload = json.loads(path.read_text())
    if "lp_support_rank_cutting" in payload:
        return [
            (iteration["lp"], int(iteration["iteration"]))
            for iteration in payload["lp_support_rank_cutting"].get("iterations", [])
        ]
    return [
        (row, 0)
        for row in payload.get("family_cut_results", [])
        if abs(float(row.get("outside_floor", 0.0)) - 1.267) <= 1.0e-9
    ]


def load_patterns(
    paths: list[Path], cell_count: int
) -> list[dict[str, Any]]:
    patterns = []
    seen = set()
    for path in paths:
        for lp, iteration in lp_rows_from_pattern_artifact(path):
            x = np.zeros(cell_count)
            for row in lp.get("selected", []):
                x[int(row["cell_index"])] = float(row["mass"])
            outside_mass = float(lp.get("outside_mass", 0.0))
            key = tuple(np.round(x, 12)) + (round(outside_mass, 12),)
            if key in seen:
                continue
            seen.add(key)
            patterns.append(
                {
                    "source": str(path),
                    "iteration": iteration,
                    "x": x,
                    "outside_mass": outside_mass,
                    "cell_mass": float(np.sum(x)),
                    "support_size": int(np.count_nonzero(x > 1.0e-9)),
                    "objective": lp.get("objective"),
                    "gap_to_total_weight": lp.get("gap_to_total_weight"),
                }
            )
    return patterns


def solve_reweighting(
    cut_cover: np.ndarray,
    cell_cover: np.ndarray,
    patterns: list[dict[str, Any]],
    total_cap: float,
    outside_floor: float,
) -> Any:
    point_count = cut_cover.shape[1]
    variable_count = point_count + 1
    objective = np.zeros(variable_count)
    objective[-1] = -1.0

    rows = [np.r_[np.ones(point_count), 0.0]]
    rhs = [total_cap]
    for pattern in patterns:
        coeff = pattern["x"] @ cell_cover - np.ones(point_count)
        rows.append(np.r_[-coeff, 1.0])
        rhs.append(pattern["outside_mass"] * outside_floor)

    cut_rows = np.zeros((cut_cover.shape[0], variable_count))
    cut_rows[:, :point_count] = -cut_cover
    matrix = np.vstack([np.array(rows), cut_rows])
    bounds = np.r_[np.array(rhs), -np.ones(cut_cover.shape[0])]

    return linprog(
        objective,
        A_ub=matrix,
        b_ub=bounds,
        bounds=[(0.0, None)] * point_count + [(None, None)],
        method="highs",
    )


def pattern_margins(
    weights: np.ndarray,
    cell_cover: np.ndarray,
    patterns: list[dict[str, Any]],
    outside_floor: float,
) -> list[dict[str, Any]]:
    total = float(np.sum(weights))
    rows = []
    for pattern in patterns:
        value = float((pattern["x"] @ cell_cover) @ weights)
        margin = value + pattern["outside_mass"] * outside_floor - total
        rows.append(
            {
                "source": pattern["source"],
                "iteration": pattern["iteration"],
                "support_size": pattern["support_size"],
                "cell_mass": pattern["cell_mass"],
                "outside_mass": pattern["outside_mass"],
                "cell_coverage": value,
                "margin": margin,
                "previous_objective": pattern["objective"],
                "previous_gap_to_total_weight": pattern["gap_to_total_weight"],
            }
        )
    rows.sort(key=lambda row: row["margin"])
    return rows


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weights", type=Path, default=DEFAULT_WEIGHTS)
    parser.add_argument("--cut-pool", type=Path, default=DEFAULT_CUT_POOL)
    parser.add_argument("--cells", type=Path, default=DEFAULT_CELLS)
    parser.add_argument("--patterns", action="append", type=Path, default=[])
    parser.add_argument("--no-weight-payload-cuts", action="store_true")
    parser.add_argument("--total-cap", type=float, default=16.9995)
    parser.add_argument("--outside-floor", type=float, default=1.0)
    parser.add_argument("--sweep", action="store_true")
    parser.add_argument("--theta-count", type=int, default=180)
    parser.add_argument("--center-step", type=float, default=0.02)
    parser.add_argument("--sweep-cap", type=int, default=3000)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    weight_payload, points, original_weights = load_points(args.weights)
    cell_payload = json.loads(args.cells.read_text())
    cells = cell_payload["cells"]
    pattern_paths = args.patterns or DEFAULT_PATTERNS
    patterns = load_patterns(pattern_paths, len(cells))
    if not patterns:
        raise SystemExit("no LP patterns loaded")

    cuts = np.load(args.cut_pool)["cuts"]
    payload_cuts = (
        np.empty((0, 4))
        if args.no_weight_payload_cuts
        else load_weight_payload_cuts(weight_payload)
    )
    if payload_cuts.size:
        cuts = np.concatenate([cuts, payload_cuts], axis=0)
    cut_cover = cut_matrix(points, cuts, 0.0).toarray()
    cell_cover = robust_cell_matrix(points, cells)
    original_cell_cover = cell_cover @ original_weights
    robust_error = float(
        np.max(
            np.abs(
                original_cell_cover
                - np.array([float(cell["robust_lower"]) for cell in cells])
            )
        )
    )

    result = solve_reweighting(
        cut_cover,
        cell_cover,
        patterns,
        total_cap=args.total_cap,
        outside_floor=args.outside_floor,
    )
    if not result.success or result.x is None:
        raise SystemExit(f"reweighting LP failed: {result.message}")

    weights = result.x[:-1]
    gamma = float(result.x[-1])
    cut_values = cut_cover @ weights
    margins = pattern_margins(weights, cell_cover, patterns, args.outside_floor)

    sweep_summary = None
    if args.sweep:
        new_cuts, worst = sweep_low_coverage(
            points,
            weights,
            float(weight_payload["a"]),
            float(weight_payload["b"]),
            float(weight_payload.get("inset", 0.0)),
            requirement=float(weight_payload.get("coverage_requirement", 1.0)) - 1.0e-6,
            theta_count=args.theta_count,
            center_step=args.center_step,
            cap=args.sweep_cap,
            local_minima_only=True,
            random_per_slice=0,
            rng=np.random.default_rng(0),
        )
        sweep_summary = {
            "theta_count": args.theta_count,
            "center_step": args.center_step,
            "cap": args.sweep_cap,
            "worst_coverage": float(worst),
            "new_cut_count": int(new_cuts.shape[0]),
            "worst_new_cuts": [
                {
                    "x": float(row[0]),
                    "y": float(row[1]),
                    "theta": float(row[2]),
                    "coverage": float(row[3]),
                }
                for row in new_cuts[np.argsort(new_cuts[:, 3])[:20]]
            ],
        }

    support = weights > 1.0e-10
    payload = {
        "kind": "s17_lp_pattern_reweighting",
        "weights": str(args.weights),
        "cut_pool": str(args.cut_pool),
        "cells": str(args.cells),
        "patterns": [str(path) for path in pattern_paths],
        "base_cut_pool_count": int(np.load(args.cut_pool)["cuts"].shape[0]),
        "weight_payload_cut_count": int(payload_cuts.shape[0]),
        "total_cap": args.total_cap,
        "outside_floor": args.outside_floor,
        "objective_gamma": gamma,
        "total_weight": float(np.sum(weights)),
        "original_total_weight": float(np.sum(original_weights)),
        "support_count": int(np.count_nonzero(support)),
        "cut_count": int(cut_cover.shape[0]),
        "min_cut_cover": float(np.min(cut_values)),
        "robust_lower_reconstruction_error": robust_error,
        "pattern_count": len(patterns),
        "pattern_margin_range": [
            min(row["margin"] for row in margins),
            max(row["margin"] for row in margins),
        ],
        "tightest_pattern_margins": margins[:20],
        "sweep": sweep_summary,
        "points": [
            {"x": float(point[0]), "y": float(point[1]), "w": float(weight)}
            for point, weight in zip(points[support], weights[support])
        ],
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(payload, indent=2) + "\n")
    print(
        f"wrote {args.out} gamma={gamma:.12g} total={payload['total_weight']:.12g} "
        f"support={payload['support_count']} min_cut={payload['min_cut_cover']:.12g} "
        f"patterns={len(patterns)}",
        flush=True,
    )


if __name__ == "__main__":
    main()
