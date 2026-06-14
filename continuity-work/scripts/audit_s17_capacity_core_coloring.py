#!/usr/bin/env python3
"""Audit named S17 finite-pool capacity cores with stronger coloring bounds."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Any

from audit_s17_milp_skeleton_extension import (
    DEFAULT_POOL,
    DEFAULT_WEIGHTS,
    extension_rows,
    load_pool,
    load_weights,
)
from audit_s17_role_capacity_coloring import bounds_for_rows
from mine_s17_extension_capacity_cuts import placed_subset, unextendable_iterations


def parse_index_sets(text: str) -> list[tuple[int, ...]]:
    result = []
    for chunk in text.split(";"):
        indices = tuple(sorted(int(part) for part in chunk.split(",") if part))
        if indices:
            result.append(indices)
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("milp_skeletons", type=Path)
    parser.add_argument(
        "--indices",
        required=True,
        help="semicolon-separated index sets, e.g. 19,41,116,167;19,41,167,382",
    )
    parser.add_argument("--pool", type=Path, default=DEFAULT_POOL)
    parser.add_argument("--weights", type=Path, default=DEFAULT_WEIGHTS)
    parser.add_argument("--target", type=int, default=17)
    parser.add_argument("--tol", type=float, default=1.0e-9)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    payload = json.loads(args.milp_skeletons.read_text())
    iterations = unextendable_iterations(payload)
    pool = load_pool(args.pool)
    points, weights = load_weights(args.weights)
    index_sets = parse_index_sets(args.indices)

    reports = []
    for indices in index_sets:
        occurrence_rows = []
        needed = args.target - len(indices)
        for position, iteration in enumerate(iterations):
            selected = set(int(index) for index in iteration["selected_indices"])
            if not set(indices).issubset(selected):
                continue
            placed = placed_subset(iteration, indices)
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
        original_bounds = [row["bounds"]["original"] for row in occurrence_rows]
        best_bounds = [row["best_bound"] for row in occurrence_rows]
        reports.append(
            {
                "indices": list(indices),
                "support": len(occurrence_rows),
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
        "milp_skeletons": str(args.milp_skeletons),
        "pool": str(args.pool),
        "weights": str(args.weights),
        "index_sets": reports,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(result, indent=2) + "\n")
    print(
        f"wrote {args.out} index_sets={len(reports)} "
        f"occurrences={sum(row['support'] for row in reports)}",
        flush=True,
    )


if __name__ == "__main__":
    main()
