#!/usr/bin/env python3
"""Sample completion capacity for uncovered S17 role-local triples.

The compact sampled obstruction still needs a uniform explanation for a few
role-local cuts.  Local signed-axis certificates do not cover many role
products, so this diagnostic tests a complementary idea: after fixing one
representative cell from each role, does the finite completion pool still have
enough mutually compatible placements to reach 17 squares?

This is sampled proof mining, not a certificate.  It uses representative cell
centers and a finite pool, then reports deterministic clique-cover upper bounds
for the compatible extensions.
"""

from __future__ import annotations

import argparse
import itertools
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
from report_s17_role_local_core_coverage import (
    certified_cores,
    find_definition,
    pair_key,
    role_clusters,
    triple_has_pair_edge,
)


def parse_positions(text: str) -> set[int]:
    return {int(part) for part in text.split(",") if part.strip()}


def placed_from_cells(cells: list[dict[str, Any]], indices: tuple[int, ...]) -> list[dict[str, float]]:
    return [
        {
            "x": float(cells[index]["x"]),
            "y": float(cells[index]["y"]),
            "theta": float(cells[index]["theta"]),
        }
        for index in indices
    ]


def robust_sum(cells: list[dict[str, Any]], indices: tuple[int, ...]) -> float:
    return sum(float(cells[index]["robust_lower"]) for index in indices)


def spaced_sample(items: list[tuple[int, ...]], limit: int) -> list[tuple[int, ...]]:
    if limit <= 0 or len(items) <= limit:
        return items
    if limit == 1:
        return [items[0]]
    positions = {
        round(index * (len(items) - 1) / (limit - 1))
        for index in range(limit)
    }
    return [items[index] for index in sorted(positions)]


def uncovered_triples_for_cut(
    cut: dict[str, Any],
    definition_payloads: list[tuple[Path, dict[str, Any]]],
    certified: set[tuple[int, ...]],
    incompatibility_pairs: set[tuple[int, int]],
) -> tuple[Path | None, list[tuple[int, ...]], list[int]]:
    definition_path, definition_payload = find_definition(cut, definition_payloads)
    if definition_payload is None:
        return None, [], []
    clusters = role_clusters(definition_payload)
    roles = [int(role) for role in cut.get("roles", [])]
    role_indices = [clusters[role] for role in roles]
    uncovered = []
    for triple in itertools.product(*role_indices):
        key = tuple(sorted(int(index) for index in triple))
        if len(set(key)) < len(key):
            continue
        if key in certified:
            continue
        if triple_has_pair_edge(key, incompatibility_pairs):
            continue
        uncovered.append(key)
    return definition_path, sorted(uncovered), [len(indices) for indices in role_indices]


def audit_triple(
    cells: list[dict[str, Any]],
    triple: tuple[int, ...],
    pool: list[dict[str, float]],
    points: Any,
    weights: Any,
    tol: float,
) -> dict[str, Any]:
    placed = placed_from_cells(cells, triple)
    compatible = extension_rows(placed, pool, points, weights, tol)
    bounds = bounds_for_rows(compatible, tol)
    best_bound = min(bounds.values(), default=0)
    return {
        "triple": list(triple),
        "robust_lower_sum": robust_sum(cells, triple),
        "compatible_pool_count": len(compatible),
        "bounds": bounds,
        "best_extension_bound": best_bound,
        "needed_extension_count": 17 - len(triple),
        "best_slack": 17 - len(triple) - best_bound,
        "min_compatible_coverage": (
            None if not compatible else min(row["coverage"] for row in compatible)
        ),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compatibility", type=Path)
    parser.add_argument(
        "--definition-artifact",
        action="append",
        type=Path,
        default=[],
        help="Artifact with role_core_cut_mining.new_cuts and role definitions.",
    )
    parser.add_argument(
        "--certified-cores",
        action="append",
        type=Path,
        default=[],
        help="Signed-axis audit artifact containing interval-certified exact cores.",
    )
    parser.add_argument("--positions", default="195,280")
    parser.add_argument("--sample-limit", type=int, default=64)
    parser.add_argument("--pool", type=Path, default=DEFAULT_POOL)
    parser.add_argument("--weights", type=Path, default=DEFAULT_WEIGHTS)
    parser.add_argument("--tol", type=float, default=1.0e-9)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    payload = json.loads(args.compatibility.read_text())
    cells = payload["cells"]
    definition_payloads = [(args.compatibility, payload)]
    for path in args.definition_artifact:
        definition_payloads.append((path, json.loads(path.read_text())))
    certified = certified_cores(args.certified_cores)
    incompatibility_pairs = {
        pair_key(int(left), int(right))
        for left, right in payload.get("incompatibility_pairs", [])
    }
    pool = load_pool(args.pool)
    points, weights = load_weights(args.weights)
    selected_positions = parse_positions(args.positions)

    rows = []
    for position, cut in enumerate(payload.get("joint_incompatibility_cuts", [])):
        if cut.get("kind") != "sampled_role_local_infeasible_core":
            continue
        if selected_positions and position not in selected_positions:
            continue
        definition_path, uncovered, role_sizes = uncovered_triples_for_cut(
            cut,
            definition_payloads,
            certified,
            incompatibility_pairs,
        )
        robust_sorted = sorted(
            uncovered,
            key=lambda triple: (robust_sum(cells, triple), triple),
        )
        sample = spaced_sample(robust_sorted, args.sample_limit)
        audits = [
            audit_triple(cells, triple, pool, points, weights, args.tol)
            for triple in sample
        ]
        slacks = [row["best_slack"] for row in audits]
        bounds = [row["best_extension_bound"] for row in audits]
        compatible_counts = [row["compatible_pool_count"] for row in audits]
        rows.append(
            {
                "position": position,
                "roles": cut.get("roles", []),
                "definition_artifact": None if definition_path is None else str(definition_path),
                "role_sizes": role_sizes,
                "uncovered_count": len(uncovered),
                "sample_count": len(audits),
                "sample_strategy": "evenly spaced after sorting by robust_lower_sum",
                "best_extension_bound_range": (
                    [min(bounds), max(bounds)] if bounds else None
                ),
                "best_slack_range": [min(slacks), max(slacks)] if slacks else None,
                "compatible_pool_count_range": (
                    [min(compatible_counts), max(compatible_counts)]
                    if compatible_counts
                    else None
                ),
                "capacity_blocks_all_sampled": all(slack > 0 for slack in slacks),
                "sampled_triples": audits,
            }
        )

    result = {
        "compatibility": str(args.compatibility),
        "definition_artifacts": [str(path) for path in args.definition_artifact],
        "certified_cores": [str(path) for path in args.certified_cores],
        "positions": sorted(selected_positions),
        "pool": str(args.pool),
        "weights": str(args.weights),
        "sample_limit": args.sample_limit,
        "tol": args.tol,
        "row_count": len(rows),
        "rows": rows,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(result, indent=2) + "\n")
    print(
        f"wrote {args.out} rows={len(rows)} "
        f"all_blocked={sum(row['capacity_blocks_all_sampled'] for row in rows)}/{len(rows)}",
        flush=True,
    )


if __name__ == "__main__":
    main()
