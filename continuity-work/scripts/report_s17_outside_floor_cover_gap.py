#!/usr/bin/env python3
"""Report sampled outside-floor cover gaps for the S17 weighted-cell route.

The weighted-cell obstruction assumes that every placement outside the explicit
adaptive cells has weighted coverage at least a chosen outside floor.  Existing
coverage audits show sampled placements below that floor that are not covered
by the current cells, but their retained ``uncovered`` lists are truncated.

This diagnostic recomputes the full sampled uncovered set, clusters it in
``(x, y, theta)``, and proposes representative robust cells to add next.  It is
not a continuum certificate; it is a target-selection report for the next
adaptive cover refinement.
"""

from __future__ import annotations

import argparse
import json
import math
from collections import Counter
from pathlib import Path
from typing import Any

from audit_s17_adaptive_cell_pool_coverage import (
    DEFAULT_POOL,
    DEFAULT_WEIGHTS,
    angle_distance,
    contains,
    coverage,
    load_cells,
    load_pool,
    load_weights,
    normalized_distance,
)
from probe_s17_adaptive_low_coverage_cells import robust_coverage


def parse_float_list(text: str) -> list[float]:
    return [float(part) for part in text.split(",") if part]


def placement_distance(left: dict[str, Any], right: dict[str, Any]) -> float:
    return max(
        abs(float(left["x"]) - float(right["x"])),
        abs(float(left["y"]) - float(right["y"])),
        angle_distance(float(left["theta"]), float(right["theta"])),
    )


def cluster_rows(rows: list[dict[str, Any]], radius: float) -> list[list[dict[str, Any]]]:
    clusters: list[list[dict[str, Any]]] = []
    for row in rows:
        for cluster in clusters:
            if min(placement_distance(row, other) for other in cluster) <= radius:
                cluster.append(row)
                break
        else:
            clusters.append([row])
    clusters.sort(key=lambda cluster: (min(row["coverage"] for row in cluster), -len(cluster)))
    return clusters


def candidate_cell(
    points: Any,
    weights: Any,
    row: dict[str, Any],
    xy_radii: list[float],
    theta_radii: list[float],
    max_loss: float,
) -> dict[str, Any] | None:
    center_cover = float(row["coverage"])
    candidates = []
    for xy_radius in xy_radii:
        for theta_radius in theta_radii:
            if xy_radius <= 0.0 and theta_radius <= 0.0:
                continue
            lower, robust_inside = robust_coverage(
                points,
                weights,
                float(row["x"]),
                float(row["y"]),
                float(row["theta"]),
                xy_radius,
                theta_radius,
            )
            lost = center_cover - lower
            if lost <= max_loss:
                candidates.append(
                    {
                        "x": float(row["x"]),
                        "y": float(row["y"]),
                        "theta": float(row["theta"]),
                        "xy_radius": xy_radius,
                        "theta_radius": theta_radius,
                        "center_coverage": center_cover,
                        "robust_lower": float(lower),
                        "lost_weight": float(lost),
                        "robust_point_count": int(robust_inside.sum()),
                    }
                )
    if not candidates:
        return None
    return max(
        candidates,
        key=lambda cell: (
            min(float(cell["xy_radius"]), float(cell["theta_radius"])),
            float(cell["xy_radius"]) + float(cell["theta_radius"]),
            float(cell["robust_lower"]),
        ),
    )


def cell_contains_row(cell: dict[str, Any], row: dict[str, Any]) -> bool:
    return (
        abs(float(row["x"]) - float(cell["x"])) <= float(cell["xy_radius"]) + 1.0e-12
        and abs(float(row["y"]) - float(cell["y"])) <= float(cell["xy_radius"]) + 1.0e-12
        and angle_distance(float(row["theta"]), float(cell["theta"]))
        <= float(cell["theta_radius"]) + 1.0e-12
    )


def cluster_report(
    cluster: list[dict[str, Any]],
    cells: list[dict[str, Any]],
    all_uncovered: list[dict[str, Any]],
    points: Any,
    weights: Any,
    xy_radii: list[float],
    theta_radii: list[float],
    max_loss: float,
) -> dict[str, Any]:
    representative = min(cluster, key=lambda row: row["coverage"])
    nearest = [
        min((normalized_distance(cell, row), int(cell["index"])) for cell in cells)
        for row in cluster
    ]
    candidate = candidate_cell(points, weights, representative, xy_radii, theta_radii, max_loss)
    candidate_covered = []
    if candidate is not None:
        candidate_covered = [
            row for row in all_uncovered if cell_contains_row(candidate, row)
        ]
    return {
        "size": len(cluster),
        "coverage_range": [
            min(float(row["coverage"]) for row in cluster),
            max(float(row["coverage"]) for row in cluster),
        ],
        "x_range": [min(float(row["x"]) for row in cluster), max(float(row["x"]) for row in cluster)],
        "y_range": [min(float(row["y"]) for row in cluster), max(float(row["y"]) for row in cluster)],
        "theta_range": [
            min(float(row["theta"]) for row in cluster),
            max(float(row["theta"]) for row in cluster),
        ],
        "source_counts": dict(Counter(str(row.get("source")) for row in cluster)),
        "nearest_cell_distance_range": [
            min(distance for distance, _index in nearest),
            max(distance for distance, _index in nearest),
        ],
        "nearest_cell_indices": sorted({index for _distance, index in nearest}),
        "representative": {
            "x": float(representative["x"]),
            "y": float(representative["y"]),
            "theta": float(representative["theta"]),
            "coverage": float(representative["coverage"]),
            "source": representative.get("source"),
        },
        "candidate_cell": None
        if candidate is None
        else {
            **candidate,
            "sampled_uncovered_covered_count": len(candidate_covered),
            "sampled_uncovered_covered_min_coverage": min(
                (float(row["coverage"]) for row in candidate_covered),
                default=None,
            ),
        },
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("probe", type=Path)
    parser.add_argument("--pool", type=Path, default=DEFAULT_POOL)
    parser.add_argument("--weights", type=Path, default=DEFAULT_WEIGHTS)
    parser.add_argument(
        "--choice", choices=["no-loss", "near-loss", "positive"], default="near-loss"
    )
    parser.add_argument("--max-loss", type=float, default=0.08)
    parser.add_argument("--outside-floor", type=float, default=1.267)
    parser.add_argument("--cluster-radius", type=float, default=0.12)
    parser.add_argument("--xy-radii", default="0.002,0.005,0.01,0.02,0.04,0.08")
    parser.add_argument("--theta-radii", default="0.002,0.005,0.01,0.02,0.04,0.08")
    parser.add_argument("--keep-clusters", type=int, default=40)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    points, weights = load_weights(args.weights)
    cells = load_cells(args.probe, args.choice, args.max_loss)
    rows = load_pool(args.pool)
    for row in rows:
        row["coverage"] = coverage(points, weights, row)
    eligible = [row for row in rows if float(row["coverage"]) <= args.outside_floor]
    covered = []
    uncovered = []
    for row in eligible:
        if any(contains(cell, row) for cell in cells):
            covered.append(row)
        else:
            uncovered.append(row)
    uncovered.sort(key=lambda row: row["coverage"])
    clusters = cluster_rows(uncovered, args.cluster_radius)
    xy_radii = parse_float_list(args.xy_radii)
    theta_radii = parse_float_list(args.theta_radii)
    reports = [
        cluster_report(
            cluster,
            cells,
            uncovered,
            points,
            weights,
            xy_radii,
            theta_radii,
            args.max_loss,
        )
        for cluster in clusters[: args.keep_clusters]
    ]
    payload = {
        "probe": str(args.probe),
        "pool": str(args.pool),
        "weights": str(args.weights),
        "choice": args.choice,
        "max_loss": args.max_loss,
        "outside_floor": args.outside_floor,
        "cluster_radius": args.cluster_radius,
        "cell_count": len(cells),
        "pool_count": len(rows),
        "eligible_count": len(eligible),
        "covered_count": len(covered),
        "uncovered_count": len(uncovered),
        "uncovered_min_coverage": min((float(row["coverage"]) for row in uncovered), default=None),
        "uncovered_source_counts": dict(Counter(str(row.get("source")) for row in uncovered)),
        "cluster_count": len(clusters),
        "reported_cluster_count": len(reports),
        "clusters": reports,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(payload, indent=2) + "\n")
    first = reports[0] if reports else {}
    print(
        f"wrote {args.out} uncovered={len(uncovered)}/{len(eligible)} "
        f"clusters={len(clusters)} first_size={first.get('size')} "
        f"first_min={first.get('coverage_range', [None])[0]}",
        flush=True,
    )


if __name__ == "__main__":
    main()
