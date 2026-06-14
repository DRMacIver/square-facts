#!/usr/bin/env python3
"""Separate global role-partition rank cuts for the S17 weighted-cell LP.

Earlier branchless diagnostics separated cuts from the current fractional LP
support, low-coverage thresholds, and support-expanded neighbourhoods.  This
script tests a different aggregate: partition all adaptive cells into
geometric roles, then ask whether the LP puts more mass in any role than the
integer rank of that role under the existing family and joint cuts.

Each cut has the form ``sum_{i in role} x_i <= rank(role)``.  The roles are a
coarse proof-mining diagnostic; they are not continuum certificates by
themselves.
"""

from __future__ import annotations

import argparse
import json
from itertools import combinations
from pathlib import Path
from typing import Any

import numpy as np

from lp_s17_adaptive_cell_cover import (
    DEFAULT_WEIGHTS,
    load_total_weight,
    maximal_cliques,
    payload_incompatibility,
    rows_from_family_cuts,
    rows_from_joint_cuts,
)
from mine_s17_role_capacity_cuts import cluster_cells
from separate_s17_lp_support_rank_cuts import cut_row, solve_lp, support_rank


def parse_float_list(text: str) -> list[float]:
    return [float(part) for part in text.split(",") if part]


def partition_indices(cells: list[dict[str, Any]], radius: float) -> list[list[int]]:
    # Stable order makes runs reproducible and groups low-coverage alternatives
    # first inside nearby geometric plateaux.
    indices = sorted(
        range(len(cells)),
        key=lambda index: (
            float(cells[index]["robust_lower"]),
            float(cells[index]["x"]),
            float(cells[index]["y"]),
            float(cells[index]["theta"]),
        ),
    )
    return cluster_cells(cells, indices, radius)


def build_rows(payload: dict[str, Any]) -> tuple[list[np.ndarray], list[float], int]:
    cells = payload["cells"]
    incompat = payload_incompatibility(payload, cells)
    family_cliques = maximal_cliques(incompat)
    rows, rhs = rows_from_family_cuts(family_cliques, len(cells))
    joint_rows, joint_rhs = rows_from_joint_cuts(payload, len(cells))
    rows.extend(joint_rows)
    rhs.extend(joint_rhs)
    return rows, rhs, len(family_cliques)


def cut_key(indices: list[int]) -> tuple[int, ...]:
    return tuple(sorted(int(index) for index in indices))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compatibility", type=Path)
    parser.add_argument("--weights", type=Path, default=DEFAULT_WEIGHTS)
    parser.add_argument("--outside-floor", type=float, default=1.267)
    parser.add_argument("--target", type=int, default=17)
    parser.add_argument("--radii", default="0.04,0.08,0.12,0.16,0.24")
    parser.add_argument("--max-iterations", type=int, default=12)
    parser.add_argument("--max-cuts-per-iteration", type=int, default=8)
    parser.add_argument("--min-role-size", type=int, default=2)
    parser.add_argument(
        "--union-sizes",
        default="1",
        help="comma-separated counts of partition roles to union before ranking",
    )
    parser.add_argument(
        "--max-roles-for-unions",
        type=int,
        default=14,
        help="per radius, only the highest-mass occupied roles enter union candidates",
    )
    parser.add_argument("--violation-tol", type=float, default=1.0e-7)
    parser.add_argument("--time-limit", type=float, default=20.0)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    payload = json.loads(args.compatibility.read_text())
    cells = payload["cells"]
    n = len(cells)
    total_weight = load_total_weight(args.weights)
    radii = parse_float_list(args.radii)
    union_sizes = [int(part) for part in args.union_sizes.split(",") if part]
    rows, rhs, family_count = build_rows(payload)
    cut_by_key = {
        cut_key(cut["indices"]): cut
        for cut in payload.get("joint_incompatibility_cuts", [])
    }

    partitions = {
        radius: [
            cluster
            for cluster in partition_indices(cells, radius)
            if len(cluster) >= args.min_role_size
        ]
        for radius in radii
    }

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

        x = lp["x"]
        candidates = []
        seen = set()
        for radius, clusters in partitions.items():
            occupied_roles = []
            for role_index, cluster in enumerate(clusters):
                mass = float(sum(float(x[index]) for index in cluster))
                if mass > args.violation_tol:
                    occupied_roles.append((mass, role_index, cluster))
            occupied_roles.sort(reverse=True)
            role_pool = occupied_roles[: args.max_roles_for_unions]
            for union_size in union_sizes:
                if union_size <= 0 or union_size > len(role_pool):
                    continue
                for role_combo in combinations(role_pool, union_size):
                    combo_role_indices = [role_index for _, role_index, _ in role_combo]
                    combo_indices = sorted(
                        {
                            index
                            for _, _, cluster in role_combo
                            for index in cluster
                        }
                    )
                    key = cut_key(combo_indices)
                    combo_mass = float(sum(float(x[index]) for index in key))
                    if combo_mass <= args.violation_tol:
                        continue
                    role_label = "_".join(str(role) for role in combo_role_indices)
                    label = (
                        f"role_partition_radius_{radius:g}_roles_{role_label}"
                        if union_size > 1
                        else f"role_partition_radius_{radius:g}_role_{combo_role_indices[0]}"
                    )
                    if key in seen or key in cut_by_key:
                        continue
                    seen.add(key)
                    rank = support_rank(list(key), rows, rhs, args.time_limit)
                    report = {
                        "kind": "lp_role_partition_rank_cut",
                        "label": label,
                        "radius": radius,
                        "role_indices": combo_role_indices,
                        "role_count": union_size,
                        "indices": list(key),
                        "support_size": len(key),
                        "support_mass": combo_mass,
                        **rank,
                    }
                    if not rank.get("success"):
                        record["role_candidates"] = candidates + [report]
                        status = "rank_milp_failed"
                        iterations.append(record)
                        result_payload = dict(payload)
                        result_payload["lp_role_partition_cutting"] = {
                            "status": status,
                            "iterations": iterations,
                        }
                        args.out.parent.mkdir(parents=True, exist_ok=True)
                        args.out.write_text(json.dumps(result_payload, indent=2) + "\n")
                        print(f"wrote {args.out} status={status}", flush=True)
                        return
                    report["violation"] = combo_mass - float(rank["rank"])
                    candidates.append(report)

        violated = [
            report
            for report in candidates
            if float(report["violation"]) > args.violation_tol
        ]
        candidates.sort(key=lambda row: (row.get("violation", -1.0), row["support_mass"]), reverse=True)
        record["role_candidates_checked"] = len(candidates)
        record["top_role_candidates"] = candidates[:25]
        if not violated:
            status = "no_violated_role_partition_cut"
            iterations.append(record)
            break

        violated.sort(key=lambda row: (row["violation"], row["support_size"]), reverse=True)
        added = []
        for report in violated[: args.max_cuts_per_iteration]:
            key = cut_key(report["indices"])
            cut = {
                "indices": list(key),
                "rhs": int(report["rank"]),
                "kind": "lp_role_partition_rank_cut",
                "label": report["label"],
                "radius": report["radius"],
                "role_indices": report["role_indices"],
                "role_count": report["role_count"],
                "support_mass": report["support_mass"],
                "violation": report["violation"],
                "lp_objective": float(lp["objective"]),
                "gap_to_total_weight": float(lp["gap_to_total_weight"]),
                "rank_chosen_indices": report.get("chosen_indices", []),
                "source": str(args.compatibility),
            }
            rows.append(cut_row(list(key), n))
            rhs.append(float(report["rank"]))
            cut_by_key.setdefault(key, cut)
            added.append(cut)
        record["added_cuts"] = added
        iterations.append(record)

    result_payload = dict(payload)
    result_payload["joint_incompatibility_cuts"] = list(cut_by_key.values())
    result_payload["lp_role_partition_cutting"] = {
        "compatibility": str(args.compatibility),
        "weights": str(args.weights),
        "outside_floor": args.outside_floor,
        "target": args.target,
        "total_weight": total_weight,
        "initial_family_cut_count": family_count,
        "initial_joint_cut_count": len(payload.get("joint_incompatibility_cuts", [])),
        "radii": radii,
        "union_sizes": union_sizes,
        "max_roles_for_unions": args.max_roles_for_unions,
        "role_counts": {str(radius): len(clusters) for radius, clusters in partitions.items()},
        "status": status,
        "iterations": iterations,
        "new_cut_count": len(cut_by_key) - len(payload.get("joint_incompatibility_cuts", [])),
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(result_payload, indent=2) + "\n")
    last = iterations[-1]["lp"] if iterations else {}
    print(
        f"wrote {args.out} status={status} iterations={len(iterations)} "
        f"last_gap={last.get('gap_to_total_weight')} new_cuts="
        f"{result_payload['lp_role_partition_cutting']['new_cut_count']}",
        flush=True,
    )


if __name__ == "__main__":
    main()
