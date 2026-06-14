#!/usr/bin/env python3
"""Separate rank cuts from fractional S17 weighted-cell LP supports.

This is a proof-mining diagnostic for the weighted necessary-point route.  It
keeps the relaxation linear, but when an LP optimum spreads mass across a small
support, it checks the integer rank of that support under the already-known
family and joint cuts.  If the support has LP mass above its integer rank, the
script appends the valid linear cut ``sum_{i in support} x_i <= rank``.

It can also test threshold sets ``{i : robust_lower_i <= t}``.  These ask a
more global question: how many cells below a given weighted-coverage level can
survive the current cuts?

Finally, it can expand the current LP support into geometric roles before
computing rank.  This tests whether a support-rank cut is just a one-off basis
artifact or remains valid over nearby cell swaps.  A slightly sharper variant
intersects those expanded support roles with low-coverage bands; this asks
whether the LP is exploiting a whole geometric low-cost plateau, rather than
just a single basis support.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Any

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp

from lp_s17_adaptive_cell_cover import (
    DEFAULT_WEIGHTS,
    load_total_weight,
    maximal_cliques,
    payload_incompatibility,
    rows_from_family_cuts,
    rows_from_joint_cuts,
)
from mine_s17_role_capacity_cuts import cluster_cells, expand_clusters_to_all_cells


def solve_lp(
    cells: list[dict[str, Any]],
    rows: list[np.ndarray],
    rhs: list[float],
    outside_floor: float,
    target: int,
) -> dict[str, Any]:
    n = len(cells)
    costs = np.array([float(cell["robust_lower"]) for cell in cells] + [outside_floor])
    result = linprog(
        costs,
        A_ub=np.array(rows) if rows else None,
        b_ub=np.array(rhs) if rhs else None,
        A_eq=np.ones((1, n + 1)),
        b_eq=np.array([float(target)]),
        bounds=[(0.0, 1.0)] * n + [(0.0, float(target))],
        method="highs",
    )
    if not result.success or result.x is None:
        return {
            "success": False,
            "status": int(result.status),
            "message": result.message,
            "objective": None if result.fun is None else float(result.fun),
        }
    selected = [
        {
            "cell_index": int(index),
            "mass": float(value),
            "robust_lower": float(cells[index]["robust_lower"]),
            "x": float(cells[index]["x"]),
            "y": float(cells[index]["y"]),
            "theta": float(cells[index]["theta"]),
            "source_kind": cells[index].get("source_kind"),
        }
        for index, value in enumerate(result.x[:n])
        if value > 1.0e-9
    ]
    selected.sort(key=lambda row: (row["robust_lower"], row["cell_index"]))
    return {
        "success": True,
        "status": int(result.status),
        "message": result.message,
        "objective": float(result.fun),
        "outside_mass": float(result.x[-1]),
        "cell_mass": float(np.sum(result.x[:n])),
        "selected": selected,
        "x": result.x,
    }


def support_rank(
    indices: list[int],
    rows: list[np.ndarray],
    rhs: list[float],
    time_limit: float,
) -> dict[str, Any]:
    index_position = {index: position for position, index in enumerate(indices)}
    matrix_rows = []
    upper = []
    for row, bound in zip(rows, rhs):
        induced = np.zeros(len(indices))
        nonzero = False
        for index, position in index_position.items():
            coeff = float(row[index])
            if coeff:
                induced[position] = coeff
                nonzero = True
        if nonzero:
            matrix_rows.append(induced)
            upper.append(float(bound))
    constraints = []
    if matrix_rows:
        constraints = LinearConstraint(
            np.array(matrix_rows),
            -np.inf * np.ones(len(matrix_rows)),
            np.array(upper),
        )
    result = milp(
        c=-np.ones(len(indices)),
        integrality=np.ones(len(indices)),
        bounds=Bounds(np.zeros(len(indices)), np.ones(len(indices))),
        constraints=constraints,
        options={"time_limit": time_limit},
    )
    if not result.success or result.fun is None or result.x is None:
        return {
            "success": False,
            "status": int(result.status),
            "message": result.message,
            "rank": None,
        }
    chosen = [
        int(index)
        for index, value in zip(indices, result.x)
        if value > 0.5
    ]
    return {
        "success": True,
        "status": int(result.status),
        "message": result.message,
        "rank": int(round(-float(result.fun))),
        "chosen_indices": chosen,
    }


def cut_row(indices: list[int], n: int) -> np.ndarray:
    row = np.zeros(n + 1)
    for index in indices:
        row[index] = 1.0
    return row


def parse_float_list(text: str) -> list[float]:
    return [float(part) for part in text.split(",") if part]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compatibility", type=Path)
    parser.add_argument("--weights", type=Path, default=DEFAULT_WEIGHTS)
    parser.add_argument("--outside-floor", type=float, default=1.267)
    parser.add_argument("--target", type=int, default=17)
    parser.add_argument("--max-iterations", type=int, default=8)
    parser.add_argument("--support-tol", type=float, default=1.0e-8)
    parser.add_argument("--violation-tol", type=float, default=1.0e-7)
    parser.add_argument("--time-limit", type=float, default=30.0)
    parser.add_argument(
        "--thresholds",
        default="",
        help="comma-separated robust_lower thresholds for additional rank cuts",
    )
    parser.add_argument(
        "--support-expand-radii",
        default="",
        help="comma-separated geometric radii for role-expanded support rank cuts",
    )
    parser.add_argument(
        "--role-band-radii",
        default="",
        help=(
            "comma-separated geometric radii for rank cuts on expanded LP "
            "support roles intersected with robust_lower bands"
        ),
    )
    parser.add_argument(
        "--role-band-thresholds",
        default="",
        help=(
            "comma-separated robust_lower thresholds for role-band rank cuts; "
            "used only with --role-band-radii"
        ),
    )
    parser.add_argument("--max-cuts-per-iteration", type=int, default=1)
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
    cut_by_key = {
        tuple(sorted(int(index) for index in cut["indices"])): cut
        for cut in payload.get("joint_incompatibility_cuts", [])
    }
    thresholds = parse_float_list(args.thresholds)
    support_expand_radii = parse_float_list(args.support_expand_radii)
    role_band_radii = parse_float_list(args.role_band_radii)
    role_band_thresholds = parse_float_list(args.role_band_thresholds)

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
        support = [
            int(index)
            for index, value in enumerate(x[:n])
            if value > args.support_tol
        ]
        raw_candidates = [
            {
                "kind": "lp_support_rank_cut",
                "label": "support",
                "indices": support,
                "threshold": None,
                "radius": None,
                "role_count": None,
            }
        ]
        for radius in support_expand_radii:
            clusters = cluster_cells(cells, support, radius)
            expanded = expand_clusters_to_all_cells(cells, clusters, radius)
            raw_candidates.append(
                {
                    "kind": "lp_role_expanded_support_rank_cut",
                    "label": f"support_expanded_radius_{radius:g}",
                    "indices": sorted({index for cluster in expanded for index in cluster}),
                    "threshold": None,
                    "radius": radius,
                    "role_count": len(clusters),
                }
            )
        for radius in role_band_radii:
            clusters = cluster_cells(cells, support, radius)
            expanded = expand_clusters_to_all_cells(cells, clusters, radius)
            expanded_union = sorted({index for cluster in expanded for index in cluster})
            for threshold in role_band_thresholds:
                raw_candidates.append(
                    {
                        "kind": "lp_role_band_rank_cut",
                        "label": f"support_roles_radius_{radius:g}_robust_lower_le_{threshold:g}",
                        "indices": [
                            index
                            for index in expanded_union
                            if float(cells[index]["robust_lower"]) <= threshold
                        ],
                        "threshold": threshold,
                        "radius": radius,
                        "role_count": len(clusters),
                    }
                )
        for threshold in thresholds:
            raw_candidates.append(
                {
                    "kind": "lp_threshold_rank_cut",
                    "label": f"robust_lower_le_{threshold:g}",
                    "indices": [
                        int(index)
                        for index, cell in enumerate(cells)
                        if float(cell["robust_lower"]) <= threshold
                    ],
                    "threshold": threshold,
                    "radius": None,
                    "role_count": None,
                }
            )

        candidate_reports = []
        violated = []
        failed_rank = False
        seen_candidate_keys = set()
        for candidate in raw_candidates:
            key = tuple(candidate["indices"])
            support_mass = float(sum(float(x[index]) for index in key))
            if not key or key in cut_by_key or key in seen_candidate_keys:
                continue
            seen_candidate_keys.add(key)
            rank = support_rank(list(key), rows, rhs, args.time_limit)
            report = {
                "kind": candidate["kind"],
                "label": candidate["label"],
                "threshold": candidate["threshold"],
                "radius": candidate["radius"],
                "role_count": candidate["role_count"],
                "indices": list(key),
                "support_size": len(key),
                "support_mass": support_mass,
                **rank,
            }
            candidate_reports.append(report)
            if not rank.get("success"):
                failed_rank = True
                break
            violation = support_mass - float(rank["rank"])
            report["violation"] = violation
            if violation > args.violation_tol:
                violated.append(report)
        record["rank_candidates"] = candidate_reports
        if failed_rank:
            status = "rank_milp_failed"
            iterations.append(record)
            break
        if not violated:
            status = "no_violated_support_rank_cut"
            iterations.append(record)
            break

        violated.sort(key=lambda row: (row["violation"], row["support_size"]), reverse=True)
        added_cuts = []
        for report in violated[: args.max_cuts_per_iteration]:
            key = tuple(report["indices"])
            cut = {
                "indices": list(key),
                "rhs": int(report["rank"]),
                "kind": report["kind"],
                "label": report["label"],
                "threshold": report["threshold"],
                "radius": report["radius"],
                "role_count": report["role_count"],
                "source_iteration": iteration,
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
            added_cuts.append(cut)
        record["added_cuts"] = added_cuts
        iterations.append(record)

    result_payload = dict(payload)
    result_payload["joint_incompatibility_cuts"] = list(cut_by_key.values())
    result_payload["lp_support_rank_cutting"] = {
        "compatibility": str(args.compatibility),
        "weights": str(args.weights),
        "outside_floor": args.outside_floor,
        "target": args.target,
        "total_weight": total_weight,
        "initial_family_cut_count": len(family_cliques),
        "initial_joint_cut_count": len(joint_rows),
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
        f"{result_payload['lp_support_rank_cutting']['new_cut_count']}",
        flush=True,
    )


if __name__ == "__main__":
    main()
