#!/usr/bin/env python3
"""Audit role-capacity cuts with stronger finite-pool coloring bounds.

``mine_s17_role_capacity_cuts.py`` uses a simple greedy coloring of the
finite-pool incompatibility graph to upper-bound extension cliques.  This
script targets selected role sets and tries several deterministic greedy
clique-cover orders on the same finite pool.  It is still sampled evidence,
but it distinguishes genuinely tight role-capacity cuts from artifacts of a
weak coloring order.
"""

from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
from typing import Any

import numpy as np

from audit_s17_milp_skeleton_extension import (
    DEFAULT_POOL,
    DEFAULT_WEIGHTS,
    extension_rows,
    load_pool,
    load_weights,
)
from mine_s17_role_capacity_cuts import (
    cluster_cells,
    collect_selected_indices,
    expand_clusters_to_all_cells,
    iteration_role_set,
    representative_positions,
    unextendable_iterations,
)


def parse_role_sets(text: str) -> list[tuple[int, ...]]:
    result = []
    for chunk in text.split(";"):
        roles = tuple(int(part) for part in chunk.split(",") if part)
        if roles:
            result.append(roles)
    return result


def incompatibility_adjacency(rows: list[dict[str, float]], tol: float) -> list[int]:
    n = len(rows)
    adj = [0] * n
    if n <= 1:
        return adj
    x = np.array([row["x"] for row in rows])
    y = np.array([row["y"] for row in rows])
    theta = np.array([row["theta"] % (0.5 * math.pi) for row in rows])
    cos = np.cos(theta)
    sin = np.sin(theta)
    ux = cos
    uy = sin
    vx = -sin
    vy = cos
    for i in range(n - 1):
        sl = slice(i + 1, n)
        dx = x[sl] - x[i]
        dy = y[sl] - y[i]

        # Separating axes of the left square.
        dist_u_i = np.abs(dx * ux[i] + dy * uy[i])
        right_u_i = 0.5 * (np.abs(ux[sl] * ux[i] + uy[sl] * uy[i]) + np.abs(vx[sl] * ux[i] + vy[sl] * uy[i]))
        margin_u_i = dist_u_i - 0.5 - right_u_i

        dist_v_i = np.abs(dx * vx[i] + dy * vy[i])
        right_v_i = 0.5 * (np.abs(ux[sl] * vx[i] + uy[sl] * vy[i]) + np.abs(vx[sl] * vx[i] + vy[sl] * vy[i]))
        margin_v_i = dist_v_i - 0.5 - right_v_i

        # Separating axes of the right square.
        dist_u_j = np.abs(dx * ux[sl] + dy * uy[sl])
        left_u_j = 0.5 * (np.abs(ux[i] * ux[sl] + uy[i] * uy[sl]) + np.abs(vx[i] * ux[sl] + vy[i] * uy[sl]))
        margin_u_j = dist_u_j - left_u_j - 0.5

        dist_v_j = np.abs(dx * vx[sl] + dy * vy[sl])
        left_v_j = 0.5 * (np.abs(ux[i] * vx[sl] + uy[i] * vy[sl]) + np.abs(vx[i] * vx[sl] + vy[i] * vy[sl]))
        margin_v_j = dist_v_j - left_v_j - 0.5

        margins = np.maximum.reduce([margin_u_i, margin_v_i, margin_u_j, margin_v_j])
        incompatible = np.flatnonzero(margins < -tol) + i + 1
        for j in incompatible.tolist():
            adj[i] |= 1 << j
            adj[j] |= 1 << i
    return adj


def clique_cover_bound(adj: list[int], order: list[int]) -> int:
    classes: list[int] = []
    for vertex in order:
        bit = 1 << vertex
        for index, color_class in enumerate(classes):
            if adj[vertex] & color_class == color_class:
                classes[index] |= bit
                break
        else:
            classes.append(bit)
    return len(classes)


def bounds_for_rows(rows: list[dict[str, float]], tol: float) -> dict[str, int]:
    n = len(rows)
    if n == 0:
        return {
            "original": 0,
            "incompat_degree_desc": 0,
            "incompat_degree_asc": 0,
            "coverage_asc_degree_desc": 0,
            "coverage_desc_degree_desc": 0,
        }
    adj = incompatibility_adjacency(rows, tol)
    degree = [mask.bit_count() for mask in adj]
    original = list(range(n))
    orders = {
        "original": original,
        "incompat_degree_desc": sorted(original, key=lambda i: (-degree[i], i)),
        "incompat_degree_asc": sorted(original, key=lambda i: (degree[i], i)),
        "coverage_asc_degree_desc": sorted(
            original, key=lambda i: (rows[i]["coverage"], -degree[i], i)
        ),
        "coverage_desc_degree_desc": sorted(
            original, key=lambda i: (-rows[i]["coverage"], -degree[i], i)
        ),
    }
    return {name: clique_cover_bound(adj, order) for name, order in orders.items()}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("milp_skeletons", nargs="+", type=Path)
    parser.add_argument("--roles", required=True, help="semicolon-separated role sets, e.g. 8,9,10,11;7,8,9,10,11")
    parser.add_argument("--pool", type=Path, default=DEFAULT_POOL)
    parser.add_argument("--weights", type=Path, default=DEFAULT_WEIGHTS)
    parser.add_argument("--cluster-radius", type=float, default=0.16)
    parser.add_argument("--no-expand-roles", action="store_true")
    parser.add_argument("--target", type=int, default=17)
    parser.add_argument("--tol", type=float, default=1.0e-9)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    payloads = [json.loads(path.read_text()) for path in args.milp_skeletons]
    cells = payloads[0]["cells"]
    selected = collect_selected_indices(payloads)
    clusters = cluster_cells(cells, selected, args.cluster_radius)
    if not args.no_expand_roles:
        clusters = expand_clusters_to_all_cells(cells, clusters, args.cluster_radius)
    role_by_index = {
        index: role for role, cluster in enumerate(clusters) for index in cluster
    }
    iterations = unextendable_iterations(payloads)
    pool = load_pool(args.pool)
    points, weights = load_weights(args.weights)

    role_sets = parse_role_sets(args.roles)
    reports = []
    for roles in role_sets:
        occurrence_rows = []
        needed = args.target - len(roles)
        for position, iteration in enumerate(iterations):
            iteration_roles = set(iteration_role_set(iteration, role_by_index))
            if not set(roles).issubset(iteration_roles):
                continue
            placed = representative_positions(iteration, roles, role_by_index)
            rows = extension_rows(placed, pool, points, weights, args.tol)
            bounds = bounds_for_rows(rows, args.tol)
            occurrence_rows.append(
                {
                    "position": position,
                    "selected_indices": iteration.get("selected_indices"),
                    "compatible_pool_count": len(rows),
                    "bounds": bounds,
                    "best_bound": min(bounds.values()),
                    "needed_extension_count": needed,
                    "best_slack": needed - min(bounds.values()),
                }
            )
        best_bounds = [row["best_bound"] for row in occurrence_rows]
        original_bounds = [row["bounds"]["original"] for row in occurrence_rows]
        role_indices = sorted({index for role in roles for index in clusters[role]})
        reports.append(
            {
                "roles": list(roles),
                "indices": role_indices,
                "role_count": len(roles),
                "occurrence_count": len(occurrence_rows),
                "needed_extension_count": needed,
                "original_bound_range": [
                    min(original_bounds, default=None),
                    max(original_bounds, default=None),
                ],
                "best_bound_range": [
                    min(best_bounds, default=None),
                    max(best_bounds, default=None),
                ],
                "best_slack_range": [
                    needed - max(best_bounds, default=needed),
                    needed - min(best_bounds, default=needed),
                ],
                "occurrences": occurrence_rows,
            }
        )

    result = {
        "milp_skeletons": [str(path) for path in args.milp_skeletons],
        "pool": str(args.pool),
        "weights": str(args.weights),
        "cluster_radius": args.cluster_radius,
        "role_sets": reports,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(result, indent=2) + "\n")
    print(
        f"wrote {args.out} role_sets={len(reports)} "
        f"occurrences={sum(row['occurrence_count'] for row in reports)}",
        flush=True,
    )


if __name__ == "__main__":
    main()
