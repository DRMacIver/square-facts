#!/usr/bin/env python3
"""Mine role-level finite-pool capacity cuts for S17 cell skeletons.

Cell-index completion cuts are too local: the MILP can swap to nearby cells
with the same geometric role.  This diagnostic clusters selected cell indices
by approximate geometry and then mines completion-capacity cuts over whole
role groups.

The output is still proof-mining evidence.  A role cut forbids selecting one
cell from each role in a mined role set; it is justified here only by sampled
finite-pool extension checks on observed polished representatives.
"""

from __future__ import annotations

import argparse
import json
import math
from collections import defaultdict
from pathlib import Path
from typing import Any

from audit_s17_milp_skeleton_extension import (
    DEFAULT_POOL,
    DEFAULT_WEIGHTS,
    extension_rows,
    load_pool,
    load_weights,
    pair_margin,
)


def angle_distance(left: float, right: float) -> float:
    period = 0.5 * math.pi
    diff = abs((left - right) % period)
    return min(diff, period - diff)


def cell_distance(left: dict[str, Any], right: dict[str, Any]) -> float:
    return max(
        abs(float(left["x"]) - float(right["x"])),
        abs(float(left["y"]) - float(right["y"])),
        angle_distance(float(left["theta"]), float(right["theta"])),
    )


def collect_selected_indices(payloads: list[dict[str, Any]]) -> list[int]:
    selected = set()
    for payload in payloads:
        for iteration in payload["milp_skeleton_cutting"]["iterations"]:
            selected.update(int(index) for index in iteration.get("selected_indices", []))
    return sorted(selected)


def cluster_cells(cells: list[dict[str, Any]], indices: list[int], radius: float) -> list[list[int]]:
    clusters: list[list[int]] = []
    for index in indices:
        cell = cells[index]
        for cluster in clusters:
            if min(cell_distance(cell, cells[other]) for other in cluster) <= radius:
                cluster.append(index)
                break
        else:
            clusters.append([index])
    return [sorted(cluster) for cluster in clusters]


def expand_clusters_to_all_cells(
    cells: list[dict[str, Any]], clusters: list[list[int]], radius: float
) -> list[list[int]]:
    expanded = [set(cluster) for cluster in clusters]
    assigned = {index for cluster in clusters for index in cluster}
    for index, cell in enumerate(cells):
        if index in assigned:
            continue
        distances = [
            min(cell_distance(cell, cells[other]) for other in cluster)
            for cluster in clusters
        ]
        if not distances:
            continue
        best = min(range(len(distances)), key=distances.__getitem__)
        if distances[best] <= radius:
            expanded[best].add(index)
    return [sorted(cluster) for cluster in expanded]


def iteration_role_set(iteration: dict[str, Any], role_by_index: dict[int, int]) -> list[int]:
    roles = sorted({role_by_index[int(index)] for index in iteration.get("selected_indices", [])})
    return roles


def representative_positions(
    iteration: dict[str, Any],
    roles: tuple[int, ...],
    role_by_index: dict[int, int],
) -> list[dict[str, float]]:
    selected = [int(index) for index in iteration["selected_indices"]]
    solution = iteration["feasibility"]["solution"]
    by_role = {}
    for index, (x, y, theta) in zip(selected, solution):
        role = role_by_index[index]
        if role in roles:
            by_role[role] = {"x": float(x), "y": float(y), "theta": float(theta)}
    return [by_role[role] for role in roles]


def greedy_clique_upper_bound(
    rows: list[dict[str, float]], tol: float, stop_at: int | None = None
) -> int:
    uncolored = list(range(len(rows)))
    color_count = 0
    while uncolored:
        color_count += 1
        if stop_at is not None and color_count >= stop_at:
            return color_count
        color_class: list[int] = []
        remaining = []
        for vertex in uncolored:
            if all(pair_margin(rows[vertex], rows[other]) < -tol for other in color_class):
                color_class.append(vertex)
            else:
                remaining.append(vertex)
        uncolored = remaining
    return color_count


def unextendable_iterations(payloads: list[dict[str, Any]]) -> list[dict[str, Any]]:
    rows = []
    for payload_index, payload in enumerate(payloads):
        for iteration in payload["milp_skeleton_cutting"]["iterations"]:
            cut = iteration.get("added_cut", {})
            if cut.get("kind") != "finite_pool_unextendable_milp_skeleton":
                continue
            if "solution" not in iteration.get("feasibility", {}):
                continue
            copy = dict(iteration)
            copy["payload_index"] = payload_index
            rows.append(copy)
    return rows


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("milp_skeletons", nargs="+", type=Path)
    parser.add_argument("--pool", type=Path, default=DEFAULT_POOL)
    parser.add_argument("--weights", type=Path, default=DEFAULT_WEIGHTS)
    parser.add_argument("--cluster-radius", type=float, default=0.16)
    parser.add_argument("--no-expand-roles", action="store_true")
    parser.add_argument("--target", type=int, default=17)
    parser.add_argument("--min-role-size", type=int, default=4)
    parser.add_argument("--max-role-size", type=int, default=6)
    parser.add_argument("--min-support", type=int, default=3)
    parser.add_argument("--max-cuts", type=int, default=40)
    parser.add_argument(
        "--exact-clique",
        action="store_true",
        help="Use exact extension cliques instead of greedy coloring bounds.",
    )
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
    support: dict[tuple[int, ...], list[int]] = defaultdict(list)
    for position, iteration in enumerate(iterations):
        roles = iteration_role_set(iteration, role_by_index)
        for size in range(args.min_role_size, min(args.max_role_size, len(roles)) + 1):
            # Only mine contiguous role combinations in sorted order.  This keeps
            # the diagnostic bounded while still catching repeated plateau cores.
            for start in range(0, len(roles) - size + 1):
                support[tuple(roles[start : start + size])].append(position)

    candidates = [
        (roles, positions)
        for roles, positions in support.items()
        if len(positions) >= args.min_support
    ]
    candidates.sort(key=lambda item: (-len(item[1]), len(item[0]), item[0]))

    pool = load_pool(args.pool)
    points, weights = load_weights(args.weights)
    checked = []
    cuts = []
    for roles, positions in candidates:
        clique_bounds = []
        compatible_counts = []
        needed = args.target - len(roles)
        for position in positions:
            placed = representative_positions(iterations[position], roles, role_by_index)
            rows = extension_rows(placed, pool, points, weights, args.tol)
            compatible_counts.append(len(rows))
            if args.exact_clique:
                from audit_s17_milp_skeleton_extension import extension_clique

                clique = extension_clique(rows, args.tol) if rows else []
                clique_bounds.append(len(clique))
            else:
                clique_bounds.append(greedy_clique_upper_bound(rows, args.tol, needed))
        max_clique = max(clique_bounds, default=0)
        role_indices = sorted({index for role in roles for index in clusters[role]})
        record = {
            "roles": list(roles),
            "indices": role_indices,
            "support": len(positions),
            "role_count": len(roles),
            "compatible_pool_count_range": [
                min(compatible_counts, default=0),
                max(compatible_counts, default=0),
            ],
            "extension_clique_range": [
                min(clique_bounds, default=0),
                max_clique,
            ],
            "extension_bound_kind": "exact" if args.exact_clique else "greedy_coloring",
            "needed_extension_count": needed,
        }
        checked.append(record)
        if max_clique < needed:
            cuts.append(
                {
                    **record,
                    "rhs": len(roles) - 1,
                    "kind": "finite_pool_role_capacity",
                    "source": [str(path) for path in args.milp_skeletons],
                }
            )
            if len(cuts) >= args.max_cuts:
                break

    result = dict(payloads[-1])
    result.setdefault("joint_incompatibility_cuts", []).extend(cuts)
    result["role_capacity_cut_mining"] = {
        "milp_skeletons": [str(path) for path in args.milp_skeletons],
        "pool": str(args.pool),
        "weights": str(args.weights),
        "cluster_radius": args.cluster_radius,
        "roles": [
            {
                "role": role,
                "indices": cluster,
                "min_coverage": min(cells[index]["robust_lower"] for index in cluster),
                "max_coverage": max(cells[index]["robust_lower"] for index in cluster),
            }
            for role, cluster in enumerate(clusters)
        ],
        "candidate_count": len(candidates),
        "checked_count": len(checked),
        "new_cut_count": len(cuts),
        "checked": checked,
        "new_cuts": cuts,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(result, indent=2) + "\n")
    print(
        f"wrote {args.out} roles={len(clusters)} candidates={len(candidates)} "
        f"checked={len(checked)} new_cuts={len(cuts)}",
        flush=True,
    )


if __name__ == "__main__":
    main()
