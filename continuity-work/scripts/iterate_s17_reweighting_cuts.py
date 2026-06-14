#!/usr/bin/env python3
"""Iterate S17 necessary-point reweighting with placement and cell separation.

This is a finite proof-mining driver for the weighted-cell route.  It alternates:

1. choose point weights under a total cap and sampled placement-cut constraints;
2. sweep for new low-coverage square placements under those weights;
3. solve the S17 cell LP with the current weights and add its minimizer as a
   new bad pattern if it does not beat total weight.

The output is not a certificate.  It is meant to test whether the adaptive
reweighting idea stabilizes, and which separator is currently responsible for
failure.
"""

from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
from typing import Any

import numpy as np
from scipy.optimize import linprog

from lp_s17_adaptive_cell_cover import (
    maximal_cliques,
    payload_incompatibility,
    rows_from_family_cuts,
    rows_from_joint_cuts,
)
from reweight_s17_lp_patterns import (
    DEFAULT_CELLS,
    DEFAULT_CUT_POOL,
    DEFAULT_PATTERNS,
    DEFAULT_WEIGHTS,
    load_patterns,
    load_points,
    load_weight_payload_cuts,
    pattern_margins,
    robust_cell_matrix,
    solve_reweighting,
)
from weighted_unavoidable_lp import cut_matrix, sweep_low_coverage


def solve_cell_lp(
    cell_payload: dict[str, Any],
    cell_cover: np.ndarray,
    weights: np.ndarray,
    outside_floor: float,
    target: int,
) -> dict[str, Any]:
    cells = cell_payload["cells"]
    n = len(cells)
    incompat = payload_incompatibility(cell_payload, cells)
    family_cliques = maximal_cliques(incompat)
    family_rows, family_rhs = rows_from_family_cuts(family_cliques, n)
    joint_rows, joint_rhs = rows_from_joint_cuts(cell_payload, n)
    rows = family_rows + joint_rows
    rhs = family_rhs + joint_rhs
    cell_costs = cell_cover @ weights
    costs = np.r_[cell_costs, outside_floor]
    result = linprog(
        costs,
        A_ub=np.array(rows) if rows else None,
        b_ub=np.array(rhs) if rhs else None,
        A_eq=np.ones((1, n + 1)),
        b_eq=np.array([float(target)]),
        bounds=[(0.0, 1.0)] * n + [(0.0, float(target))],
        method="highs",
    )
    if not result.success or result.x is None:
        return {
            "success": False,
            "message": result.message,
            "objective": None if result.fun is None else float(result.fun),
        }
    selected = [
        {
            "cell_index": int(index),
            "mass": float(value),
            "robust_lower": float(cell_costs[index]),
            "x": float(cells[index]["x"]),
            "y": float(cells[index]["y"]),
            "theta": float(cells[index]["theta"]),
            "source_kind": cells[index].get("source_kind"),
        }
        for index, value in enumerate(result.x[:n])
        if value > 1.0e-9
    ]
    selected.sort(key=lambda row: (row["robust_lower"], row["cell_index"]))
    fractional = [
        row for row in selected if 1.0e-7 < row["mass"] < 1.0 - 1.0e-7
    ]
    return {
        "success": True,
        "objective": float(result.fun),
        "outside_mass": float(result.x[-1]),
        "cell_mass": float(np.sum(result.x[:n])),
        "selected_cell_count": len(selected),
        "fractional_cell_count": len(fractional),
        "selected": selected,
        "x": result.x[:n],
    }


def pattern_from_cell_lp(row: dict[str, Any], cell_count: int, source: str) -> dict[str, Any]:
    x = np.zeros(cell_count)
    for selected in row["selected"]:
        x[int(selected["cell_index"])] = float(selected["mass"])
    return {
        "source": source,
        "iteration": -1,
        "x": x,
        "outside_mass": float(row["outside_mass"]),
        "cell_mass": float(np.sum(x)),
        "support_size": int(np.count_nonzero(x > 1.0e-9)),
        "objective": row["objective"],
        "gap_to_total_weight": row.get("gap_to_total_weight"),
    }


def pattern_key(pattern: dict[str, Any]) -> tuple[float, ...]:
    return tuple(np.round(pattern["x"], 12)) + (
        round(float(pattern["outside_mass"]), 12),
    )


def parse_float_list(text: str) -> list[float]:
    return [float(part) for part in text.split(",") if part]


def support_points_from_cuts(
    cuts: np.ndarray,
    offsets: list[float],
    a: float,
    b: float,
) -> np.ndarray:
    rows = []
    for cx, cy, theta, _coverage in cuts:
        c = math.cos(float(theta))
        s = math.sin(float(theta))
        ux, uy = c, s
        vx, vy = -s, c
        for along in offsets:
            for across in offsets:
                x = float(cx) + along * ux + across * vx
                y = float(cy) + along * uy + across * vy
                if 0.0 <= x <= a and 0.0 <= y <= b:
                    rows.append([x, y])
    if not rows:
        return np.empty((0, 2))
    return np.array(rows, dtype=float)


def append_unique_points(
    points: np.ndarray,
    new_points: np.ndarray,
    weights: np.ndarray,
    digits: int,
) -> tuple[np.ndarray, np.ndarray, int]:
    if not new_points.size:
        return points, weights, 0
    seen = {tuple(row) for row in np.round(points, digits)}
    kept = []
    for point in new_points:
        key = tuple(np.round(point, digits))
        if key in seen:
            continue
        seen.add(key)
        kept.append(point)
    if not kept:
        return points, weights, 0
    extra = np.array(kept, dtype=float)
    return (
        np.vstack([points, extra]),
        np.r_[weights, np.zeros(extra.shape[0])],
        int(extra.shape[0]),
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weights", type=Path, default=DEFAULT_WEIGHTS)
    parser.add_argument("--cut-pool", type=Path, default=DEFAULT_CUT_POOL)
    parser.add_argument("--cell-relaxation", type=Path, default=DEFAULT_CELLS)
    parser.add_argument("--patterns", action="append", type=Path, default=[])
    parser.add_argument("--no-weight-payload-cuts", action="store_true")
    parser.add_argument("--total-cap", type=float, default=16.9995)
    parser.add_argument("--outside-floor", type=float, default=1.0)
    parser.add_argument("--target", type=int, default=17)
    parser.add_argument("--iterations", type=int, default=6)
    parser.add_argument("--theta-count", type=int, default=120)
    parser.add_argument("--center-step", type=float, default=0.03)
    parser.add_argument("--sweep-cap", type=int, default=1000)
    parser.add_argument("--add-placement-cuts", type=int, default=80)
    parser.add_argument("--add-support-from-placement-cuts", action="store_true")
    parser.add_argument("--support-offsets", default="-0.35,-0.2,0,0.2,0.35")
    parser.add_argument("--max-support-cuts", type=int, default=20)
    parser.add_argument("--point-dedup-digits", type=int, default=9)
    parser.add_argument("--placement-tol", type=float, default=1.0e-6)
    parser.add_argument("--cell-gap-tol", type=float, default=1.0e-7)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    weight_payload, points, original_weights = load_points(args.weights)
    cell_payload = json.loads(args.cell_relaxation.read_text())
    cells = cell_payload["cells"]
    cell_cover = robust_cell_matrix(points, cells)
    support_offsets = parse_float_list(args.support_offsets)
    pattern_paths = args.patterns or DEFAULT_PATTERNS
    patterns = load_patterns(pattern_paths, len(cells))
    pattern_keys = {pattern_key(pattern) for pattern in patterns}

    cuts = np.load(args.cut_pool)["cuts"]
    payload_cuts = (
        np.empty((0, 4))
        if args.no_weight_payload_cuts
        else load_weight_payload_cuts(weight_payload)
    )
    if payload_cuts.size:
        cuts = np.concatenate([cuts, payload_cuts], axis=0)

    records = []
    status = "max_iterations"
    weights = original_weights
    for iteration in range(args.iterations):
        cut_cover = cut_matrix(points, cuts, 0.0).toarray()
        result = solve_reweighting(
            cut_cover,
            cell_cover,
            patterns,
            total_cap=args.total_cap,
            outside_floor=args.outside_floor,
        )
        if not result.success or result.x is None:
            status = "reweighting_failed"
            records.append({"iteration": iteration, "message": result.message})
            break
        weights = result.x[:-1]
        gamma = float(result.x[-1])
        total = float(np.sum(weights))
        cut_values = cut_cover @ weights
        margins = pattern_margins(weights, cell_cover, patterns, args.outside_floor)

        new_cuts, worst = sweep_low_coverage(
            points,
            weights,
            float(weight_payload["a"]),
            float(weight_payload["b"]),
            float(weight_payload.get("inset", 0.0)),
            requirement=float(weight_payload.get("coverage_requirement", 1.0))
            - args.placement_tol,
            theta_count=args.theta_count,
            center_step=args.center_step,
            cap=args.sweep_cap,
            local_minima_only=True,
            random_per_slice=0,
            rng=np.random.default_rng(0),
        )
        if new_cuts.shape[0]:
            new_cuts = new_cuts[np.argsort(new_cuts[:, 3])]
        kept_new_cuts = new_cuts[: args.add_placement_cuts]

        cell_lp = solve_cell_lp(
            cell_payload,
            cell_cover,
            weights,
            outside_floor=args.outside_floor,
            target=args.target,
        )
        if not cell_lp.get("success"):
            status = "cell_lp_failed"
            records.append({"iteration": iteration, "cell_lp": cell_lp})
            break
        cell_lp["gap_to_total_weight"] = float(cell_lp["objective"] - total)
        new_pattern = None
        if cell_lp["gap_to_total_weight"] <= args.cell_gap_tol:
            candidate = pattern_from_cell_lp(
                cell_lp,
                len(cells),
                f"iterate_s17_reweighting_cuts:{iteration}",
            )
            key = pattern_key(candidate)
            if key not in pattern_keys:
                pattern_keys.add(key)
                patterns.append(candidate)
                new_pattern = {
                    "outside_mass": candidate["outside_mass"],
                    "cell_mass": candidate["cell_mass"],
                    "support_size": candidate["support_size"],
                    "objective": candidate["objective"],
                    "gap_to_total_weight": candidate["gap_to_total_weight"],
                }

        record = {
            "iteration": iteration,
            "gamma": gamma,
            "total_weight": total,
            "point_count": int(points.shape[0]),
            "support_count": int(np.count_nonzero(weights > 1.0e-10)),
            "cut_count": int(cuts.shape[0]),
            "pattern_count": len(patterns),
            "min_cut_cover": float(np.min(cut_values)),
            "tightest_pattern_margin": margins[0] if margins else None,
            "sweep_worst_coverage": float(worst),
            "sweep_new_cut_count": int(new_cuts.shape[0]),
            "added_placement_cut_count": int(kept_new_cuts.shape[0]),
            "cell_lp": {
                key: value
                for key, value in cell_lp.items()
                if key not in ("x",)
            },
            "added_cell_pattern": new_pattern,
        }
        records.append(record)

        placement_clear = new_cuts.shape[0] == 0
        cell_clear = cell_lp["gap_to_total_weight"] > args.cell_gap_tol
        if placement_clear and cell_clear:
            status = "finite_model_clear"
            break
        if kept_new_cuts.shape[0]:
            cuts = np.concatenate([cuts, kept_new_cuts])
            cut_keys = np.round(cuts[:, :3] / 1.0e-9).astype(np.int64)
            _, unique = np.unique(cut_keys, axis=0, return_index=True)
            cuts = cuts[np.sort(unique)]
        added_support_points = 0
        if args.add_support_from_placement_cuts and kept_new_cuts.shape[0]:
            support_cuts = kept_new_cuts[: args.max_support_cuts]
            new_points = support_points_from_cuts(
                support_cuts,
                support_offsets,
                float(weight_payload["a"]),
                float(weight_payload["b"]),
            )
            points, weights, added_support_points = append_unique_points(
                points,
                new_points,
                weights,
                args.point_dedup_digits,
            )
            if added_support_points:
                cell_cover = robust_cell_matrix(points, cells)
        record["added_support_point_count"] = added_support_points
        if not kept_new_cuts.shape[0] and new_pattern is None:
            status = "no_new_separators"
            break

    support = weights > 1.0e-10
    payload = {
        "kind": "s17_iterative_reweighting_probe",
        "weights": str(args.weights),
        "cut_pool": str(args.cut_pool),
        "cell_relaxation": str(args.cell_relaxation),
        "patterns": [str(path) for path in pattern_paths],
        "used_weight_payload_cuts": not args.no_weight_payload_cuts,
        "total_cap": args.total_cap,
        "outside_floor": args.outside_floor,
        "target": args.target,
        "add_support_from_placement_cuts": args.add_support_from_placement_cuts,
        "support_offsets": support_offsets,
        "max_support_cuts": args.max_support_cuts,
        "status": status,
        "records": records,
        "final_cut_count": int(cuts.shape[0]),
        "final_pattern_count": len(patterns),
        "final_point_count": int(points.shape[0]),
        "final_weight_support_count": int(np.count_nonzero(support)),
        "final_points": [
            {"x": float(point[0]), "y": float(point[1]), "w": float(weight)}
            for point, weight in zip(points[support], weights[support])
        ],
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(payload, indent=2) + "\n")
    last = records[-1] if records else {}
    print(
        f"wrote {args.out} status={status} iterations={len(records)} "
        f"last_gamma={last.get('gamma')} last_cell_gap="
        f"{last.get('cell_lp', {}).get('gap_to_total_weight')} "
        f"last_sweep={last.get('sweep_worst_coverage')}",
        flush=True,
    )


if __name__ == "__main__":
    main()
