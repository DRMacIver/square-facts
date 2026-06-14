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


def source_paths(source: Any) -> list[Path]:
    if source is None:
        return []
    if isinstance(source, list):
        return [Path(path) for path in source]
    return [Path(str(source))]


def index_sets_from_cuts(
    payload: dict[str, Any],
) -> tuple[list[tuple[int, ...]], dict[tuple[int, ...], list[int]], dict[tuple[int, ...], list[Path]]]:
    result = []
    positions_by_indices: dict[tuple[int, ...], list[int]] = {}
    sources_by_indices: dict[tuple[int, ...], list[Path]] = {}
    seen = set()
    for position, cut in enumerate(payload.get("joint_incompatibility_cuts", [])):
        if cut.get("kind") != "finite_pool_capacity_core":
            continue
        indices = tuple(sorted(int(index) for index in cut.get("indices", [])))
        if not indices:
            continue
        positions_by_indices.setdefault(indices, []).append(position)
        sources_by_indices.setdefault(indices, [])
        for path in source_paths(cut.get("source")):
            if path not in sources_by_indices[indices]:
                sources_by_indices[indices].append(path)
        if indices in seen:
            continue
        seen.add(indices)
        result.append(indices)
    return result, positions_by_indices, sources_by_indices


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("milp_skeletons", type=Path)
    parser.add_argument(
        "--indices",
        default="",
        help="semicolon-separated index sets, e.g. 19,41,116,167;19,41,167,382",
    )
    parser.add_argument(
        "--from-cuts",
        action="store_true",
        help="Audit all unique finite_pool_capacity_core cuts in the input artifact.",
    )
    parser.add_argument(
        "--max-targets",
        type=int,
        default=None,
        help="Optional cap on loaded targets after sorting by cut position.",
    )
    parser.add_argument("--pool", type=Path, default=DEFAULT_POOL)
    parser.add_argument("--weights", type=Path, default=DEFAULT_WEIGHTS)
    parser.add_argument("--target", type=int, default=17)
    parser.add_argument("--tol", type=float, default=1.0e-9)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    payload = json.loads(args.milp_skeletons.read_text())
    payload_cache = {args.milp_skeletons: payload}
    pool = load_pool(args.pool)
    points, weights = load_weights(args.weights)
    index_sets = parse_index_sets(args.indices)
    positions_by_indices = {indices: [] for indices in index_sets}
    sources_by_indices = {indices: [] for indices in index_sets}
    if args.from_cuts:
        cut_index_sets, cut_positions, cut_sources = index_sets_from_cuts(payload)
        positions_by_indices.update(cut_positions)
        sources_by_indices.update(cut_sources)
        existing = set(index_sets)
        for indices in cut_index_sets:
            if indices not in existing:
                index_sets.append(indices)
                existing.add(indices)
    if args.max_targets is not None:
        index_sets = index_sets[: args.max_targets]
    if not index_sets:
        raise SystemExit("no index sets supplied; use --indices or --from-cuts")

    reports = []
    for indices in index_sets:
        occurrence_rows = []
        needed = args.target - len(indices)
        sources = sources_by_indices.get(indices) or [args.milp_skeletons]
        for source in sources:
            if source not in payload_cache:
                payload_cache[source] = json.loads(source.read_text())
            iterations = unextendable_iterations(payload_cache[source])
            for position, iteration in enumerate(iterations):
                selected = set(int(index) for index in iteration["selected_indices"])
                if not set(indices).issubset(selected):
                    continue
                placed = placed_subset(iteration, indices)
                rows = extension_rows(placed, pool, points, weights, args.tol)
                bounds = bounds_for_rows(rows, args.tol)
                occurrence_rows.append(
                    {
                        "source": str(source),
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
                "source_cut_positions": positions_by_indices.get(indices, []),
                "source_artifacts": [str(path) for path in sources],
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
        "from_cuts": args.from_cuts,
        "max_targets": args.max_targets,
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
