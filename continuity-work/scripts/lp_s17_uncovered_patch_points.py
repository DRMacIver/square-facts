#!/usr/bin/env python3
"""Patch-cost LP for uncovered S17 outside-floor samples.

The outside-floor cover report identifies sampled square placements below the
target floor that are not covered by the current adaptive cells.  This
diagnostic tests a narrow point-support question: if we add candidate support
points inside those uncovered representative squares, how much total point
weight is required to keep the existing unavoidable cut-pool constraints while
raising the representatives to a requested outside floor?

This is a finite LP over sampled cuts and sampled representatives.  It is not
a certificate, but it distinguishes a cheap support-patching opportunity from
a fundamentally more global reweighting problem.
"""

from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
from typing import Any

import numpy as np
from scipy.optimize import linprog

from reweight_s17_lp_patterns import DEFAULT_CUT_POOL, DEFAULT_WEIGHTS, load_points
from weighted_unavoidable_lp import cut_matrix


def parse_float_list(text: str) -> list[float]:
    return [float(part) for part in text.split(",") if part]


def representative_rows(
    report: dict[str, Any],
    max_clusters: int,
    max_coverage: float,
) -> list[dict[str, float]]:
    rows = []
    for cluster in report.get("clusters", [])[:max_clusters]:
        rep = cluster["representative"]
        if float(rep["coverage"]) <= max_coverage:
            rows.append(
                {
                    "x": float(rep["x"]),
                    "y": float(rep["y"]),
                    "theta": float(rep["theta"]),
                    "coverage": float(rep["coverage"]),
                    "cluster_size": int(cluster["size"]),
                    "cluster_coverage_max": float(cluster["coverage_range"][1]),
                }
            )
    return rows


def support_points_from_representatives(
    rows: list[dict[str, float]],
    offsets: list[float],
    a: float,
    b: float,
) -> np.ndarray:
    points = []
    for row in rows:
        c = math.cos(row["theta"])
        s = math.sin(row["theta"])
        ux, uy = c, s
        vx, vy = -s, c
        for along in offsets:
            for across in offsets:
                x = row["x"] + along * ux + across * vx
                y = row["y"] + along * uy + across * vy
                if 0.0 <= x <= a and 0.0 <= y <= b:
                    points.append([x, y])
    if not points:
        return np.empty((0, 2))
    return np.array(points, dtype=float)


def append_unique_points(
    points: np.ndarray,
    new_points: np.ndarray,
    digits: int,
) -> tuple[np.ndarray, int]:
    if new_points.size == 0:
        return points, 0
    seen = {tuple(row) for row in np.round(points, digits)}
    kept = []
    for point in new_points:
        key = tuple(np.round(point, digits))
        if key in seen:
            continue
        seen.add(key)
        kept.append(point)
    if not kept:
        return points, 0
    extra = np.array(kept, dtype=float)
    return np.vstack([points, extra]), int(extra.shape[0])


def rows_to_cuts(rows: list[dict[str, float]]) -> np.ndarray:
    if not rows:
        return np.empty((0, 4))
    return np.array(
        [[row["x"], row["y"], row["theta"], row["coverage"]] for row in rows],
        dtype=float,
    )


def solve_patch_lp(
    points: np.ndarray,
    base_cuts: np.ndarray,
    representatives: list[dict[str, float]],
    cut_requirement: float,
    outside_floor: float,
    inset: float,
) -> Any:
    cut_cover = cut_matrix(points, base_cuts, inset)
    rep_cuts = rows_to_cuts(representatives)
    if rep_cuts.size:
        rep_cover = cut_matrix(points, rep_cuts, 0.0)
        matrix = np.vstack([-cut_cover.toarray(), -rep_cover.toarray()])
        rhs = np.r_[
            -np.full(base_cuts.shape[0], cut_requirement),
            -np.full(rep_cuts.shape[0], outside_floor),
        ]
    else:
        matrix = -cut_cover.toarray()
        rhs = -np.full(base_cuts.shape[0], cut_requirement)
    return linprog(
        c=np.ones(points.shape[0]),
        A_ub=matrix,
        b_ub=rhs,
        bounds=(0.0, None),
        method="highs",
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cover_gap_report", type=Path)
    parser.add_argument("--weights", type=Path, default=DEFAULT_WEIGHTS)
    parser.add_argument("--cut-pool", type=Path, default=DEFAULT_CUT_POOL)
    parser.add_argument("--cut-requirement", type=float, default=1.0)
    parser.add_argument("--outside-floor", type=float, default=1.267)
    parser.add_argument("--max-coverage", type=float, default=1.0)
    parser.add_argument("--max-clusters", type=int, default=40)
    parser.add_argument("--offsets", default="-0.45,-0.3,-0.15,0,0.15,0.3,0.45")
    parser.add_argument("--point-dedup-digits", type=int, default=9)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    weight_payload, base_points, base_weights = load_points(args.weights)
    report = json.loads(args.cover_gap_report.read_text())
    representatives = representative_rows(report, args.max_clusters, args.max_coverage)
    offsets = parse_float_list(args.offsets)
    new_points = support_points_from_representatives(
        representatives,
        offsets,
        float(weight_payload["a"]),
        float(weight_payload["b"]),
    )
    points, added_point_count = append_unique_points(
        base_points,
        new_points,
        args.point_dedup_digits,
    )
    cuts = np.load(args.cut_pool)["cuts"]
    result = solve_patch_lp(
        points,
        cuts,
        representatives,
        args.cut_requirement,
        args.outside_floor,
        float(weight_payload.get("inset", 0.0)),
    )
    if not result.success or result.x is None:
        payload = {
            "status": "lp_failed",
            "message": result.message,
            "cover_gap_report": str(args.cover_gap_report),
            "representative_count": len(representatives),
            "candidate_point_count": int(points.shape[0]),
            "added_point_count": added_point_count,
        }
    else:
        weights = result.x
        rep_cuts = rows_to_cuts(representatives)
        rep_cover = (
            cut_matrix(points, rep_cuts, 0.0).toarray() @ weights
            if rep_cuts.size
            else np.empty(0)
        )
        base_cut_cover = (
            cut_matrix(points, cuts, float(weight_payload.get("inset", 0.0))).toarray()
            @ weights
        )
        support = weights > 1.0e-10
        base_point_mass = float(np.sum(weights[: base_points.shape[0]]))
        added_point_mass = float(np.sum(weights[base_points.shape[0] :]))
        payload = {
            "status": "ok",
            "cover_gap_report": str(args.cover_gap_report),
            "weights": str(args.weights),
            "cut_pool": str(args.cut_pool),
            "cut_requirement": args.cut_requirement,
            "outside_floor": args.outside_floor,
            "max_coverage": args.max_coverage,
            "max_clusters": args.max_clusters,
            "offsets": offsets,
            "original_total_weight": float(np.sum(base_weights)),
            "total_weight": float(np.sum(weights)),
            "total_gap_to_17": float(17.0 - np.sum(weights)),
            "base_point_mass": base_point_mass,
            "added_point_mass": added_point_mass,
            "candidate_point_count": int(points.shape[0]),
            "base_point_count": int(base_points.shape[0]),
            "added_point_count": added_point_count,
            "support_count": int(np.count_nonzero(support)),
            "added_support_count": int(
                np.count_nonzero(weights[base_points.shape[0] :] > 1.0e-10)
            ),
            "cut_count": int(cuts.shape[0]),
            "min_cut_cover": float(np.min(base_cut_cover)),
            "representative_count": len(representatives),
            "representative_coverage_range": [
                float(np.min(rep_cover)) if rep_cover.size else None,
                float(np.max(rep_cover)) if rep_cover.size else None,
            ],
            "representatives": [
                {
                    **row,
                    "new_coverage": float(rep_cover[index]),
                    "coverage_lift": float(rep_cover[index] - row["coverage"]),
                }
                for index, row in enumerate(representatives)
            ],
            "support_points": [
                {
                    "x": float(point[0]),
                    "y": float(point[1]),
                    "w": float(weight),
                    "kind": "base" if index < base_points.shape[0] else "added",
                }
                for index, (point, weight) in enumerate(zip(points, weights))
                if weight > 1.0e-10
            ],
        }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(payload, indent=2) + "\n")
    print(
        f"wrote {args.out} status={payload['status']} reps={payload['representative_count']} "
        f"points={payload['candidate_point_count']} total={payload.get('total_weight')}",
        flush=True,
    )


if __name__ == "__main__":
    main()
