#!/usr/bin/env python3
"""Mine role-level local-core cuts for repeated S17 MILP failures.

The MILP skeleton loop often finds the same small locally infeasible core after
nearby cell swaps.  Individual cell-index cuts then enumerate variants without
capturing the geometric reason.  This proof-mining diagnostic clusters the
cell indices appearing in repeated local infeasible cores, expands each cluster
to nearby cells, and emits a sampled role-level cut.

The resulting cuts are not certificates.  They record a finite sampled pattern
that a later interval proof would need to justify uniformly over the expanded
roles.
"""

from __future__ import annotations

import argparse
import json
from collections import defaultdict
from pathlib import Path
from typing import Any

from mine_s17_role_capacity_cuts import (
    cluster_cells,
    expand_clusters_to_all_cells,
)


def local_core_iterations(payloads: list[dict[str, Any]]) -> list[dict[str, Any]]:
    rows = []
    for payload_index, payload in enumerate(payloads):
        for iteration in payload["milp_skeleton_cutting"]["iterations"]:
            cut = iteration.get("added_cut", {})
            if cut.get("kind") != "local_infeasible_milp_core":
                continue
            indices = [int(index) for index in cut.get("indices", [])]
            if not indices:
                continue
            row = {
                "payload_index": payload_index,
                "iteration": int(iteration.get("iteration", -1)),
                "indices": indices,
                "min_margin": float(cut.get("min_margin", iteration["feasibility"]["min_margin"])),
                "robust_lower_sum": float(cut.get("robust_lower_sum", 0.0)),
            }
            rows.append(row)
    return rows


def collect_core_indices(cores: list[dict[str, Any]], min_size: int, max_size: int) -> list[int]:
    selected = set()
    for core in cores:
        if min_size <= len(core["indices"]) <= max_size:
            selected.update(core["indices"])
    return sorted(selected)


def core_role_set(core: dict[str, Any], role_by_index: dict[int, int]) -> tuple[int, ...] | None:
    roles = tuple(sorted({role_by_index[int(index)] for index in core["indices"]}))
    if len(roles) != len(core["indices"]):
        return None
    return roles


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("milp_skeletons", nargs="+", type=Path)
    parser.add_argument("--cluster-radius", type=float, default=0.16)
    parser.add_argument("--no-expand-roles", action="store_true")
    parser.add_argument("--min-core-size", type=int, default=3)
    parser.add_argument("--max-core-size", type=int, default=3)
    parser.add_argument("--min-support", type=int, default=3)
    parser.add_argument("--max-cuts", type=int, default=40)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    payloads = [json.loads(path.read_text()) for path in args.milp_skeletons]
    cells = payloads[0]["cells"]
    cores = local_core_iterations(payloads)
    selected = collect_core_indices(cores, args.min_core_size, args.max_core_size)
    clusters = cluster_cells(cells, selected, args.cluster_radius)
    if not args.no_expand_roles:
        clusters = expand_clusters_to_all_cells(cells, clusters, args.cluster_radius)
    role_by_index = {
        index: role for role, cluster in enumerate(clusters) for index in cluster
    }

    support: dict[tuple[int, ...], list[int]] = defaultdict(list)
    for position, core in enumerate(cores):
        if not (args.min_core_size <= len(core["indices"]) <= args.max_core_size):
            continue
        roles = core_role_set(core, role_by_index)
        if roles is not None:
            support[roles].append(position)

    candidates = [
        (roles, positions)
        for roles, positions in support.items()
        if len(positions) >= args.min_support
    ]
    candidates.sort(key=lambda item: (-len(item[1]), len(item[0]), item[0]))

    checked = []
    cuts = []
    existing = {
        tuple(sorted(int(index) for index in cut["indices"]))
        for cut in payloads[-1].get("joint_incompatibility_cuts", [])
    }
    for roles, positions in candidates:
        role_indices = sorted({index for role in roles for index in clusters[role]})
        core_rows = [cores[position] for position in positions]
        record = {
            "roles": list(roles),
            "indices": role_indices,
            "support": len(positions),
            "role_count": len(roles),
            "core_indices": [row["indices"] for row in core_rows],
            "min_margin_range": [
                min(row["min_margin"] for row in core_rows),
                max(row["min_margin"] for row in core_rows),
            ],
            "robust_lower_sum_range": [
                min(row["robust_lower_sum"] for row in core_rows),
                max(row["robust_lower_sum"] for row in core_rows),
            ],
        }
        checked.append(record)
        key = tuple(role_indices)
        if key in existing:
            continue
        cuts.append(
            {
                **record,
                "rhs": len(roles) - 1,
                "kind": "sampled_role_local_infeasible_core",
                "source": [str(path) for path in args.milp_skeletons],
            }
        )
        existing.add(key)
        if len(cuts) >= args.max_cuts:
            break

    result = dict(payloads[-1])
    result.setdefault("joint_incompatibility_cuts", []).extend(cuts)
    result["role_core_cut_mining"] = {
        "milp_skeletons": [str(path) for path in args.milp_skeletons],
        "cluster_radius": args.cluster_radius,
        "min_core_size": args.min_core_size,
        "max_core_size": args.max_core_size,
        "min_support": args.min_support,
        "roles": [
            {
                "role": role,
                "indices": cluster,
                "min_coverage": min(cells[index]["robust_lower"] for index in cluster),
                "max_coverage": max(cells[index]["robust_lower"] for index in cluster),
            }
            for role, cluster in enumerate(clusters)
        ],
        "core_count": len(cores),
        "candidate_count": len(candidates),
        "checked_count": len(checked),
        "new_cut_count": len(cuts),
        "checked": checked,
        "new_cuts": cuts,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(result, indent=2) + "\n")
    print(
        f"wrote {args.out} roles={len(clusters)} cores={len(cores)} "
        f"candidates={len(candidates)} checked={len(checked)} new_cuts={len(cuts)}",
        flush=True,
    )


if __name__ == "__main__":
    main()
