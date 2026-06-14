#!/usr/bin/env python3
"""Mine finite-pool completion-capacity cuts from MILP skeletons.

Given the output of ``cut_s17_cell_milp_skeletons.py --cut-unextendable``,
this script looks for cell-index subsets that occur in many unextendable
skeletons.  For each candidate subset, it uses the polished coordinates from
each occurrence and computes the largest compatible extension clique in the
finite sampled pool.  If even the largest observed extension clique is too
small to reach 17, it emits a joint cut forbidding that subset.

This is proof-mining evidence only: it is finite-pool and uses polished sample
positions for the cells.  The goal is to identify small completion-capacity
cuts worth interval-certifying later.
"""

from __future__ import annotations

import argparse
import itertools
import json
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


def unextendable_iterations(payload: dict[str, Any]) -> list[dict[str, Any]]:
    rows = []
    for iteration in payload["milp_skeleton_cutting"]["iterations"]:
        cut = iteration.get("added_cut", {})
        if cut.get("kind") != "finite_pool_unextendable_milp_skeleton":
            continue
        if "solution" not in iteration.get("feasibility", {}):
            continue
        rows.append(iteration)
    return rows


def candidate_occurrences(
    iterations: list[dict[str, Any]],
    min_size: int,
    max_size: int,
) -> dict[tuple[int, ...], list[int]]:
    occurrences: dict[tuple[int, ...], list[int]] = defaultdict(list)
    for position, iteration in enumerate(iterations):
        selected = sorted(int(index) for index in iteration["selected_indices"])
        for size in range(min_size, min(max_size, len(selected)) + 1):
            for candidate in itertools.combinations(selected, size):
                occurrences[candidate].append(position)
    return occurrences


def robust_lower_sum(payload: dict[str, Any], candidate: tuple[int, ...]) -> float:
    cells = payload["cells"]
    return float(sum(cells[index]["robust_lower"] for index in candidate))


def placed_subset(iteration: dict[str, Any], candidate: tuple[int, ...]) -> list[dict[str, float]]:
    selected = [int(index) for index in iteration["selected_indices"]]
    solution = iteration["feasibility"]["solution"]
    by_index = {
        index: {"x": float(x), "y": float(y), "theta": float(theta)}
        for index, (x, y, theta) in zip(selected, solution)
    }
    return [by_index[index] for index in candidate]


def greedy_clique_upper_bound(rows: list[dict[str, float]], tol: float) -> int:
    """Color the incompatibility graph; colors upper-bound compatible cliques."""
    uncolored = list(range(len(rows)))
    color_count = 0
    while uncolored:
        color_count += 1
        color_class: list[int] = []
        remaining = []
        for vertex in uncolored:
            if all(pair_margin(rows[vertex], rows[other]) < -tol for other in color_class):
                color_class.append(vertex)
            else:
                remaining.append(vertex)
        uncolored = remaining
    return color_count


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("milp_skeletons", type=Path)
    parser.add_argument("--pool", type=Path, default=DEFAULT_POOL)
    parser.add_argument("--weights", type=Path, default=DEFAULT_WEIGHTS)
    parser.add_argument("--target", type=int, default=17)
    parser.add_argument("--min-size", type=int, default=4)
    parser.add_argument("--max-size", type=int, default=6)
    parser.add_argument("--min-support", type=int, default=3)
    parser.add_argument("--max-cuts", type=int, default=24)
    parser.add_argument(
        "--exact-clique",
        action="store_true",
        help="Use exact max clique instead of the faster coloring upper bound.",
    )
    parser.add_argument("--tol", type=float, default=1.0e-9)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    payload = json.loads(args.milp_skeletons.read_text())
    iterations = unextendable_iterations(payload)
    pool = load_pool(args.pool)
    points, weights = load_weights(args.weights)
    occurrences = candidate_occurrences(iterations, args.min_size, args.max_size)
    candidates = [
        (candidate, positions)
        for candidate, positions in occurrences.items()
        if len(positions) >= args.min_support
    ]
    candidates.sort(
        key=lambda item: (
            -len(item[1]),
            len(item[0]),
            robust_lower_sum(payload, item[0]),
            item[0],
        )
    )

    existing = {
        tuple(sorted(int(index) for index in cut["indices"]))
        for cut in payload.get("joint_incompatibility_cuts", [])
    }
    new_cuts = []
    checked = []
    for candidate, positions in candidates:
        if candidate in existing:
            continue
        clique_sizes = []
        compatible_counts = []
        for position in positions:
            placed = placed_subset(iterations[position], candidate)
            rows = extension_rows(placed, pool, points, weights, args.tol)
            compatible_counts.append(len(rows))
            if args.exact_clique:
                from audit_s17_milp_skeleton_extension import extension_clique

                clique = extension_clique(rows, args.tol) if rows else []
                clique_sizes.append(len(clique))
            else:
                clique_sizes.append(greedy_clique_upper_bound(rows, args.tol))
        max_clique_bound = max(clique_sizes, default=0)
        needed = args.target - len(candidate)
        record = {
            "indices": list(candidate),
            "support": len(positions),
            "robust_lower_sum": robust_lower_sum(payload, candidate),
            "compatible_pool_count_range": [
                min(compatible_counts, default=0),
                max(compatible_counts, default=0),
            ],
            "extension_clique_bound_range": [
                min(clique_sizes, default=0),
                max_clique_bound,
            ],
            "extension_bound_kind": "exact" if args.exact_clique else "greedy_coloring",
            "needed_extension_count": needed,
        }
        checked.append(record)
        if max_clique_bound < needed:
            cut = {
                **record,
                "rhs": len(candidate) - 1,
                "kind": "finite_pool_capacity_core",
                "source": str(args.milp_skeletons),
            }
            new_cuts.append(cut)
            existing.add(candidate)
            if len(new_cuts) >= args.max_cuts:
                break

    result = dict(payload)
    result.setdefault("joint_incompatibility_cuts", []).extend(new_cuts)
    result["extension_capacity_cut_mining"] = {
        "milp_skeletons": str(args.milp_skeletons),
        "pool": str(args.pool),
        "weights": str(args.weights),
        "target": args.target,
        "min_size": args.min_size,
        "max_size": args.max_size,
        "min_support": args.min_support,
        "candidate_count": len(candidates),
        "checked_count": len(checked),
        "new_cut_count": len(new_cuts),
        "checked": checked,
        "new_cuts": new_cuts,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(result, indent=2) + "\n")
    print(
        f"wrote {args.out} candidates={len(candidates)} "
        f"checked={len(checked)} new_cuts={len(new_cuts)}",
        flush=True,
    )


if __name__ == "__main__":
    main()
