#!/usr/bin/env python3
"""Separate odd-cycle cuts for the S17 weighted-cell LP relaxation.

This is a proof-mining diagnostic for the branchless weighted-cell route.  The
existing LP uses maximal clique cuts in the cell incompatibility graph plus
sampled joint cuts.  This script asks whether the remaining fractional optima
are explained by missing stable-set odd-cycle inequalities of the form

    sum_{i in C} x_i <= (|C| - 1) / 2

for an odd cycle C in the incompatibility graph.

The separator uses the standard double-cover shortest-path test on the current
LP support.  A violated odd cycle exists when a shortest path from a vertex to
its opposite parity copy has edge weight less than 1/2, where an incompatibility
edge i-j has weight (1 - x_i - x_j) / 2.
"""

from __future__ import annotations

import argparse
import heapq
import json
from pathlib import Path
from typing import Any

import numpy as np

from lp_s17_adaptive_cell_cover import (
    DEFAULT_WEIGHTS,
    bit_indices,
    load_total_weight,
    maximal_cliques,
    payload_incompatibility,
    rows_from_family_cuts,
    rows_from_joint_cuts,
)
from separate_s17_lp_support_rank_cuts import cut_row, solve_lp


def existing_cut_bounds(payload: dict[str, Any]) -> dict[tuple[int, ...], float]:
    bounds: dict[tuple[int, ...], float] = {}
    for cut in payload.get("joint_incompatibility_cuts", []):
        key = tuple(sorted(int(index) for index in cut["indices"]))
        rhs = float(cut.get("rhs", len(key) - 1))
        bounds[key] = min(rhs, bounds.get(key, rhs))
    return bounds


def support_adjacency(adj: list[int], support: list[int]) -> dict[int, list[int]]:
    support_set = set(support)
    return {
        index: [other for other in bit_indices(adj[index]) if other in support_set]
        for index in support
    }


def shortest_odd_closed_walk(
    start: int,
    graph: dict[int, list[int]],
    x: np.ndarray,
) -> tuple[float, list[int]] | None:
    """Return a shortest odd closed walk through start in original vertices."""
    source = (start, 0)
    target = (start, 1)
    distances = {source: 0.0}
    parents: dict[tuple[int, int], tuple[int, int]] = {}
    heap = [(0.0, source)]
    while heap:
        distance, node = heapq.heappop(heap)
        if distance != distances.get(node):
            continue
        if node == target:
            path = [node]
            while path[-1] != source:
                path.append(parents[path[-1]])
            path.reverse()
            return distance, [vertex for vertex, _parity in path]
        vertex, parity = node
        for other in graph[vertex]:
            weight = max(0.0, (1.0 - float(x[vertex]) - float(x[other])) / 2.0)
            next_node = (other, 1 - parity)
            next_distance = distance + weight
            if next_distance + 1.0e-12 < distances.get(next_node, float("inf")):
                distances[next_node] = next_distance
                parents[next_node] = node
                heapq.heappush(heap, (next_distance, next_node))
    return None


def simple_odd_cycle_from_walk(walk: list[int]) -> list[int] | None:
    """Extract a simple odd cycle from a closed odd walk, if one is explicit."""
    if len(walk) < 2 or walk[0] != walk[-1]:
        return None
    stack: list[int] = []
    positions: dict[int, int] = {}
    for vertex in walk:
        if vertex in positions:
            start = positions[vertex]
            subcycle = stack[start:]
            if len(subcycle) >= 5 and len(subcycle) % 2 == 1:
                return subcycle
            for removed in stack[start:]:
                positions.pop(removed, None)
            stack = stack[:start]
        positions[vertex] = len(stack)
        stack.append(vertex)
    cycle = walk[:-1]
    if len(cycle) >= 5 and len(cycle) % 2 == 1 and len(set(cycle)) == len(cycle):
        return cycle
    return None


def violated_odd_cycles(
    adj: list[int],
    x: np.ndarray,
    support_tol: float,
    violation_tol: float,
) -> list[dict[str, Any]]:
    support = [int(index) for index, value in enumerate(x) if value > support_tol]
    graph = support_adjacency(adj, support)
    candidates = []
    seen = set()
    for start in support:
        if not graph[start]:
            continue
        found = shortest_odd_closed_walk(start, graph, x)
        if found is None:
            continue
        distance, walk = found
        if distance >= 0.5 - violation_tol:
            continue
        cycle = simple_odd_cycle_from_walk(walk)
        if cycle is None:
            continue
        key = tuple(sorted(cycle))
        if key in seen:
            continue
        seen.add(key)
        rhs = (len(cycle) - 1) / 2.0
        mass = float(sum(float(x[index]) for index in cycle))
        violation = mass - rhs
        if violation <= violation_tol:
            continue
        candidates.append(
            {
                "indices": cycle,
                "sorted_indices": list(key),
                "cycle_size": len(cycle),
                "support_mass": mass,
                "rhs": rhs,
                "violation": violation,
                "double_cover_distance": distance,
            }
        )
    candidates.sort(key=lambda row: (row["violation"], row["cycle_size"]), reverse=True)
    return candidates


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compatibility", type=Path)
    parser.add_argument("--weights", type=Path, default=DEFAULT_WEIGHTS)
    parser.add_argument("--outside-floor", type=float, default=1.267)
    parser.add_argument("--target", type=int, default=17)
    parser.add_argument("--max-iterations", type=int, default=16)
    parser.add_argument("--max-cuts-per-iteration", type=int, default=8)
    parser.add_argument("--support-tol", type=float, default=1.0e-8)
    parser.add_argument("--violation-tol", type=float, default=1.0e-7)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    payload = json.loads(args.compatibility.read_text())
    cells = payload["cells"]
    n = len(cells)
    total_weight = load_total_weight(args.weights)
    incompat = payload_incompatibility(payload, cells)
    family_cliques = maximal_cliques(incompat)
    rows, rhs = rows_from_family_cuts(family_cliques, n)
    joint_rows, joint_rhs = rows_from_joint_cuts(payload, n)
    rows.extend(joint_rows)
    rhs.extend(joint_rhs)
    cut_bounds = existing_cut_bounds(payload)
    added_cuts = []
    iterations = []
    status = "max_iterations"

    for iteration in range(args.max_iterations):
        lp = solve_lp(cells, rows, rhs, args.outside_floor, args.target)
        record: dict[str, Any] = {"iteration": iteration, "lp": dict(lp)}
        record["lp"].pop("x", None)
        if not lp.get("success"):
            status = "lp_failed"
            iterations.append(record)
            break
        lp["gap_to_total_weight"] = float(lp["objective"] - total_weight)
        record["lp"]["gap_to_total_weight"] = lp["gap_to_total_weight"]
        record["lp"]["beats_total_weight"] = bool(lp["objective"] > total_weight)
        if lp["objective"] > total_weight:
            status = "lp_beats_total_weight"
            iterations.append(record)
            break

        candidates = violated_odd_cycles(
            incompat,
            lp["x"][:n],
            args.support_tol,
            args.violation_tol,
        )
        filtered = []
        for candidate in candidates:
            key = tuple(candidate["sorted_indices"])
            existing_rhs = cut_bounds.get(key)
            if existing_rhs is not None and existing_rhs <= candidate["rhs"]:
                continue
            filtered.append(candidate)
        record["candidate_count"] = len(candidates)
        record["violated_odd_cycles"] = filtered[: max(20, args.max_cuts_per_iteration)]
        if not filtered:
            status = "no_violated_odd_cycle_cut"
            iterations.append(record)
            break

        new_cuts = []
        for candidate in filtered[: args.max_cuts_per_iteration]:
            key = tuple(candidate["sorted_indices"])
            cut = {
                "indices": list(key),
                "rhs": candidate["rhs"],
                "kind": "lp_odd_cycle_incompatibility",
                "cycle_indices": candidate["indices"],
                "cycle_size": candidate["cycle_size"],
                "source_iteration": iteration,
                "support_mass": candidate["support_mass"],
                "violation": candidate["violation"],
                "lp_objective": float(lp["objective"]),
                "gap_to_total_weight": float(lp["gap_to_total_weight"]),
                "source": str(args.compatibility),
            }
            rows.append(cut_row(list(key), n))
            rhs.append(candidate["rhs"])
            cut_bounds[key] = candidate["rhs"]
            added_cuts.append(cut)
            new_cuts.append(cut)
        record["added_cuts"] = new_cuts
        iterations.append(record)

    result_payload = dict(payload)
    result_payload.setdefault("joint_incompatibility_cuts", []).extend(added_cuts)
    result_payload["lp_odd_cycle_cutting"] = {
        "compatibility": str(args.compatibility),
        "weights": str(args.weights),
        "outside_floor": args.outside_floor,
        "target": args.target,
        "total_weight": total_weight,
        "initial_family_cut_count": len(family_cliques),
        "initial_joint_cut_count": len(joint_rows),
        "status": status,
        "iterations": iterations,
        "new_cut_count": len(added_cuts),
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(result_payload, indent=2) + "\n")
    last = iterations[-1]["lp"] if iterations else {}
    print(
        f"wrote {args.out} status={status} iterations={len(iterations)} "
        f"last_gap={last.get('gap_to_total_weight')} new_cuts={len(added_cuts)}",
        flush=True,
    )


if __name__ == "__main__":
    main()
