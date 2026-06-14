#!/usr/bin/env python3
"""Classify S17 cover-gap representatives by nearest near-miss anchor role.

The weighted-cell cover-gap audit produces individual square placements, not
whole 17-square packings.  This diagnostic maps those placements to the nearest
square of the dominant S17 near-miss anchor.  The goal is to see whether the
uncovered low-coverage holes are perturbations of the known 15-core stress
chart, appendage positions, or a different placement family.
"""

from __future__ import annotations

import argparse
import json
import math
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any

import numpy as np

from scan_s17_core_chart_membership import CORE_ORDER, PI2, load_squares


def angle_distance(left: float, right: float) -> float:
    diff = abs((left - right) % PI2)
    return min(diff, PI2 - diff)


def role_distance(row: dict[str, Any], anchor_square: np.ndarray) -> dict[str, float]:
    dx = float(row["x"]) - float(anchor_square[0])
    dy = float(row["y"]) - float(anchor_square[1])
    da = angle_distance(float(row["theta"]), float(anchor_square[2]))
    cost = math.sqrt(dx * dx + dy * dy + 0.04 * da * da)
    return {
        "cost": cost,
        "dx": dx,
        "dy": dy,
        "angle": da,
        "xy": math.hypot(dx, dy),
    }


def nearest_role(row: dict[str, Any], anchor: np.ndarray) -> dict[str, Any]:
    distances = [role_distance(row, anchor[index]) for index in range(len(anchor))]
    role = min(range(len(anchor)), key=lambda index: distances[index]["cost"])
    return {
        "anchor_role": role,
        "role_kind": "core" if role in CORE_ORDER else "appendage",
        **distances[role],
    }


def cover_gap_rows(
    report: dict[str, Any], max_clusters: int, max_coverage: float
) -> list[dict[str, Any]]:
    rows = []
    for cluster_index, cluster in enumerate(report.get("clusters", [])[:max_clusters]):
        representative = cluster["representative"]
        if float(representative["coverage"]) > max_coverage:
            continue
        candidate = cluster.get("candidate_cell") or {}
        rows.append(
            {
                "cluster": cluster_index,
                "cluster_size": int(cluster["size"]),
                "coverage": float(representative["coverage"]),
                "cluster_coverage_max": float(cluster["coverage_range"][1]),
                "x": float(representative["x"]),
                "y": float(representative["y"]),
                "theta": float(representative["theta"]) % PI2,
                "candidate_robust_lower": (
                    None if not candidate else float(candidate["robust_lower"])
                ),
                "candidate_xy_radius": (
                    None if not candidate else float(candidate["xy_radius"])
                ),
                "candidate_theta_radius": (
                    None if not candidate else float(candidate["theta_radius"])
                ),
                "candidate_sampled_covered": (
                    None
                    if not candidate
                    else int(candidate.get("sampled_uncovered_covered_count", 0))
                ),
            }
        )
    return rows


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cover_gap_report", type=Path)
    parser.add_argument(
        "--anchor",
        type=Path,
        default=Path("build/search/nonsmooth-pair-ascent-s17-iter.json"),
    )
    parser.add_argument("--max-clusters", type=int, default=40)
    parser.add_argument("--max-coverage", type=float, default=1.267)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    anchor = load_squares(args.anchor)
    if anchor is None:
        raise SystemExit(f"could not load anchor {args.anchor}")
    report = json.loads(args.cover_gap_report.read_text())
    rows = cover_gap_rows(report, args.max_clusters, args.max_coverage)
    classified = []
    for row in rows:
        classified.append({**row, **nearest_role(row, anchor)})
    by_role: dict[int, list[dict[str, Any]]] = defaultdict(list)
    for row in classified:
        by_role[int(row["anchor_role"])].append(row)
    role_summary = []
    for role, role_rows in sorted(by_role.items()):
        role_summary.append(
            {
                "anchor_role": role,
                "role_kind": "core" if role in CORE_ORDER else "appendage",
                "count": len(role_rows),
                "cluster_size_sum": sum(row["cluster_size"] for row in role_rows),
                "coverage_range": [
                    min(row["coverage"] for row in role_rows),
                    max(row["coverage"] for row in role_rows),
                ],
                "cost_range": [
                    min(row["cost"] for row in role_rows),
                    max(row["cost"] for row in role_rows),
                ],
                "xy_range": [
                    min(row["xy"] for row in role_rows),
                    max(row["xy"] for row in role_rows),
                ],
                "angle_range": [
                    min(row["angle"] for row in role_rows),
                    max(row["angle"] for row in role_rows),
                ],
            }
        )
    payload = {
        "cover_gap_report": str(args.cover_gap_report),
        "anchor": str(args.anchor),
        "max_clusters": args.max_clusters,
        "max_coverage": args.max_coverage,
        "row_count": len(classified),
        "role_kind_counts": dict(Counter(row["role_kind"] for row in classified)),
        "anchor_role_counts": dict(Counter(str(row["anchor_role"]) for row in classified)),
        "role_summary": role_summary,
        "rows": classified,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(payload, indent=2) + "\n")
    print(
        f"wrote {args.out} rows={len(classified)} roles={len(role_summary)} "
        f"kinds={payload['role_kind_counts']}",
        flush=True,
    )


if __name__ == "__main__":
    main()
