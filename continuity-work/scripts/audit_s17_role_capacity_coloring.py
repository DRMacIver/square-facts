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


def source_paths(source: Any) -> list[Path]:
    if source is None:
        return []
    if isinstance(source, list):
        return [Path(path) for path in source]
    return [Path(str(source))]


def role_sets_from_cuts(
    payload: dict[str, Any],
    definition_payloads: list[tuple[Path, dict[str, Any]]],
) -> list[dict[str, Any]]:
    targets = []
    by_key: dict[tuple[tuple[int, ...], tuple[Path, ...]], dict[str, Any]] = {}
    for position, cut in enumerate(payload.get("joint_incompatibility_cuts", [])):
        if cut.get("kind") != "finite_pool_role_capacity":
            continue
        roles = tuple(int(role) for role in cut.get("roles", []))
        if not roles:
            continue
        indices = [int(index) for index in cut.get("indices", [])]
        definitions = []
        for path, definition_payload in definition_payloads:
            for mined_cut in definition_payload.get("role_capacity_cut_mining", {}).get(
                "new_cuts", []
            ):
                if mined_cut.get("roles") == list(roles) and mined_cut.get("indices") == indices:
                    definitions.append(path)
                    break
        sources = tuple(definitions or source_paths(cut.get("source")))
        key = (roles, sources)
        if key in by_key:
            by_key[key]["source_cut_positions"].append(position)
            continue
        row = {
            "roles": roles,
            "source_artifacts": list(sources),
            "source_cut_positions": [position],
        }
        by_key[key] = row
        targets.append(row)
    return targets


def role_clusters_for_payload(
    payload: dict[str, Any],
    cluster_radius: float,
    expand_roles: bool,
) -> list[list[int]]:
    mining = payload.get("role_capacity_cut_mining", {})
    if mining.get("roles"):
        return [
            [int(index) for index in role["indices"]]
            for role in sorted(mining["roles"], key=lambda row: int(row["role"]))
        ]
    cells = payload["cells"]
    selected = collect_selected_indices([payload])
    clusters = cluster_cells(cells, selected, cluster_radius)
    if expand_roles:
        clusters = expand_clusters_to_all_cells(cells, clusters, cluster_radius)
    return clusters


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
    parser.add_argument(
        "--roles",
        default="",
        help="semicolon-separated role sets, e.g. 8,9,10,11;7,8,9,10,11",
    )
    parser.add_argument(
        "--from-cuts",
        action="store_true",
        help="Audit all unique finite_pool_role_capacity role sets in the input artifact.",
    )
    parser.add_argument(
        "--max-targets",
        type=int,
        default=None,
        help="Optional cap on loaded targets after sorting by cut position.",
    )
    parser.add_argument(
        "--definition-artifact",
        action="append",
        type=Path,
        default=[],
        help=(
            "Artifact whose role_capacity_cut_mining.new_cuts define source-local "
            "role IDs; may be repeated. The input artifact is always included."
        ),
    )
    parser.add_argument("--pool", type=Path, default=DEFAULT_POOL)
    parser.add_argument("--weights", type=Path, default=DEFAULT_WEIGHTS)
    parser.add_argument("--cluster-radius", type=float, default=0.16)
    parser.add_argument("--no-expand-roles", action="store_true")
    parser.add_argument("--target", type=int, default=17)
    parser.add_argument("--tol", type=float, default=1.0e-9)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    payloads = [json.loads(path.read_text()) for path in args.milp_skeletons]
    payload_cache = dict(zip(args.milp_skeletons, payloads))
    pool = load_pool(args.pool)
    points, weights = load_weights(args.weights)

    role_targets = [
        {
            "roles": roles,
            "source_artifacts": list(args.milp_skeletons),
            "source_cut_positions": [],
        }
        for roles in parse_role_sets(args.roles)
    ]
    if args.from_cuts:
        definition_payloads = [(path, payload_cache[path]) for path in args.milp_skeletons]
        for path in args.definition_artifact:
            if path not in payload_cache:
                payload_cache[path] = json.loads(path.read_text())
            definition_payloads.append((path, payload_cache[path]))
        existing = {
            (target["roles"], tuple(target["source_artifacts"]))
            for target in role_targets
        }
        for target in role_sets_from_cuts(payloads[-1], definition_payloads):
            key = (target["roles"], tuple(target["source_artifacts"]))
            if key not in existing:
                role_targets.append(target)
                existing.add(key)
    if args.max_targets is not None:
        role_targets = role_targets[: args.max_targets]
    if not role_targets:
        raise SystemExit("no role sets supplied; use --roles or --from-cuts")
    reports = []
    for target in role_targets:
        roles = target["roles"]
        occurrence_rows = []
        needed = args.target - len(roles)
        sources = target["source_artifacts"] or list(args.milp_skeletons)
        role_indices_by_source = []
        for source in sources:
            if source not in payload_cache:
                payload_cache[source] = json.loads(source.read_text())
            payload = payload_cache[source]
            cells = payload["cells"]
            clusters = role_clusters_for_payload(
                payload,
                args.cluster_radius,
                expand_roles=not args.no_expand_roles,
            )
            if max(roles, default=-1) >= len(clusters):
                continue
            role_by_index = {
                index: role for role, cluster in enumerate(clusters) for index in cluster
            }
            role_indices_by_source.extend(
                index for role in roles for index in clusters[role]
            )
            occurrence_sources = [
                Path(path)
                for path in payload.get("role_capacity_cut_mining", {}).get(
                    "milp_skeletons", [str(source)]
                )
            ]
            for occurrence_source in occurrence_sources:
                if occurrence_source not in payload_cache:
                    payload_cache[occurrence_source] = json.loads(
                        occurrence_source.read_text()
                    )
                iterations = unextendable_iterations([payload_cache[occurrence_source]])
                for position, iteration in enumerate(iterations):
                    try:
                        iteration_roles = set(iteration_role_set(iteration, role_by_index))
                    except KeyError:
                        continue
                    if not set(roles).issubset(iteration_roles):
                        continue
                    placed = representative_positions(iteration, roles, role_by_index)
                    rows = extension_rows(placed, pool, points, weights, args.tol)
                    bounds = bounds_for_rows(rows, args.tol)
                    occurrence_rows.append(
                        {
                            "role_source": str(source),
                            "source": str(occurrence_source),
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
        role_indices = sorted(set(role_indices_by_source))
        reports.append(
            {
                "roles": list(roles),
                "source_cut_positions": target["source_cut_positions"],
                "source_artifacts": [str(path) for path in sources],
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
        "from_cuts": args.from_cuts,
        "max_targets": args.max_targets,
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
