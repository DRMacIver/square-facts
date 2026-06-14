#!/usr/bin/env python3
"""Cut locally infeasible integer S17 cell skeletons.

The family-cut LP can become fractional after small-core cuts, so this script
looks at the integer relaxation directly.  It solves the weighted-cell MILP at
a fixed outside coverage floor, locally checks the selected cell skeleton, and
adds either a mined small-core cut or a whole-skeleton no-good cut.

This is still proof mining: the local feasibility check is numerical.  Its
purpose is to identify the small integer skeleton obstructions that a later
interval certificate would need to justify.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Any

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp

from cut_s17_cell_skeleton_lp import check_skeleton
from audit_s17_milp_skeleton_extension import (
    DEFAULT_POOL,
    extension_clique,
    extension_rows,
    load_pool,
    load_weights,
    placed_from_solution,
)
from lp_s17_adaptive_cell_cover import (
    DEFAULT_WEIGHTS,
    load_total_weight,
    maximal_cliques,
    payload_incompatibility,
    rows_from_family_cuts,
    rows_from_joint_cuts,
)
from mine_s17_cell_core_cuts import negative_components, shrink_core


def solve_milp(
    cells: list[dict[str, Any]],
    rows: list[np.ndarray],
    rhs: list[float],
    outside_floor: float,
    target: int,
    time_limit: float,
) -> dict[str, Any]:
    n = len(cells)
    matrix_rows = []
    lower = []
    upper = []
    for row, bound in zip(rows, rhs):
        matrix_rows.append(row)
        lower.append(-np.inf)
        upper.append(bound)
    matrix_rows.append(np.ones(n + 1))
    lower.append(float(target))
    upper.append(float(target))
    costs = np.array([cell["robust_lower"] for cell in cells] + [outside_floor])
    result = milp(
        c=costs,
        integrality=np.ones(n + 1),
        bounds=Bounds(np.zeros(n + 1), np.array([1.0] * n + [float(target)])),
        constraints=LinearConstraint(np.array(matrix_rows), np.array(lower), np.array(upper)),
        options={"time_limit": time_limit},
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
            "cell_index": int(i),
            "robust_lower": float(cells[i]["robust_lower"]),
            "x": float(cells[i]["x"]),
            "y": float(cells[i]["y"]),
            "theta": float(cells[i]["theta"]),
            "source_kind": cells[i].get("source_kind"),
        }
        for i, value in enumerate(result.x[:n])
        if value > 0.5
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
    }


def cut_row(indices: list[int], n: int) -> np.ndarray:
    row = np.zeros(n + 1)
    for index in indices:
        row[index] = 1.0
    return row


def mine_core(
    cells: list[dict[str, Any]],
    indices: list[int],
    feasibility: dict[str, Any],
    starts: int,
    seed: int,
    feasible_tol: float,
    max_core_size: int,
) -> list[int]:
    cache: dict[tuple[int, ...], dict[str, Any]] = {}
    candidate_sets = negative_components(indices, feasibility.get("solution", []))
    candidate_sets.append(indices)
    for candidate in candidate_sets:
        if len(candidate) > max_core_size and candidate is not candidate_sets[-1]:
            continue
        core = shrink_core(
            cells,
            candidate,
            starts=starts,
            seed=seed,
            feasible_tol=feasible_tol,
            cache=cache,
        )
        if core and len(core) <= max_core_size:
            return core
    return []


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compatibility", type=Path)
    parser.add_argument("--weights", type=Path, default=DEFAULT_WEIGHTS)
    parser.add_argument("--outside-floor", type=float, default=1.267)
    parser.add_argument("--target", type=int, default=17)
    parser.add_argument("--max-iterations", type=int, default=12)
    parser.add_argument("--starts", type=int, default=6)
    parser.add_argument("--seed", type=int, default=98765)
    parser.add_argument("--feasible-tol", type=float, default=1.0e-5)
    parser.add_argument("--max-core-size", type=int, default=5)
    parser.add_argument("--time-limit", type=float, default=20.0)
    parser.add_argument("--cut-unextendable", action="store_true")
    parser.add_argument("--pool", type=Path, default=DEFAULT_POOL)
    parser.add_argument("--extension-tol", type=float, default=1.0e-9)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    payload = json.loads(args.compatibility.read_text())
    cells = payload["cells"]
    total_weight = load_total_weight(args.weights)
    pool = load_pool(args.pool) if args.cut_unextendable else []
    points_weights = load_weights(args.weights) if args.cut_unextendable else None
    incompat = payload_incompatibility(payload, cells)
    family_cliques = maximal_cliques(incompat)
    rows, rhs = rows_from_family_cuts(family_cliques, len(cells))
    joint_rows, joint_rhs = rows_from_joint_cuts(payload, len(cells))
    rows.extend(joint_rows)
    rhs.extend(joint_rhs)
    cut_by_key = {
        tuple(sorted(int(index) for index in cut["indices"])): cut
        for cut in payload.get("joint_incompatibility_cuts", [])
    }

    iterations = []
    status = "max_iterations"
    for iteration in range(args.max_iterations):
        milp_row = solve_milp(
            cells,
            rows,
            rhs,
            outside_floor=args.outside_floor,
            target=args.target,
            time_limit=args.time_limit,
        )
        record: dict[str, Any] = {"iteration": iteration, "milp": milp_row}
        if not milp_row.get("success"):
            status = "milp_failed"
            iterations.append(record)
            break
        milp_row["gap_to_total_weight"] = float(milp_row["objective"] - total_weight)
        milp_row["beats_total_weight"] = bool(milp_row["objective"] > total_weight)
        if milp_row["objective"] > total_weight:
            status = "milp_beats_total_weight"
            iterations.append(record)
            break
        selected = [row["cell_index"] for row in milp_row["selected"]]
        feasibility = check_skeleton(
            cells,
            selected,
            starts=args.starts,
            seed=args.seed + iteration,
        )
        record["selected_indices"] = selected
        record["feasibility"] = feasibility
        if feasibility["min_margin"] >= -args.feasible_tol:
            if args.cut_unextendable:
                assert points_weights is not None
                placed = placed_from_solution(feasibility["solution"])
                extension_candidates = extension_rows(
                    placed,
                    pool,
                    points_weights[0],
                    points_weights[1],
                    args.extension_tol,
                )
                extension = (
                    extension_clique(extension_candidates, args.extension_tol)
                    if extension_candidates
                    else []
                )
                record["extension"] = {
                    "pool": str(args.pool),
                    "compatible_pool_count": len(extension_candidates),
                    "max_extension_clique_size": len(extension),
                    "needed_extension_count": int(args.target - round(milp_row["cell_mass"])),
                }
                if len(extension) + round(milp_row["cell_mass"]) >= args.target:
                    status = "locally_feasible_extendable_integer_skeleton"
                    iterations.append(record)
                    break
                indices = selected
                key = tuple(sorted(indices))
                cut = {
                    "indices": list(key),
                    "rhs": len(key) - 1,
                    "kind": "finite_pool_unextendable_milp_skeleton",
                    "source_iteration": iteration,
                    "compatible_pool_count": len(extension_candidates),
                    "max_extension_clique_size": len(extension),
                    "needed_extension_count": int(args.target - round(milp_row["cell_mass"])),
                    "robust_lower_sum": float(
                        sum(cells[index]["robust_lower"] for index in key)
                    ),
                }
                cut_by_key.setdefault(key, cut)
                rows.append(cut_row(list(key), len(cells)))
                rhs.append(float(len(key) - 1))
                record["added_cut"] = cut
                iterations.append(record)
                continue
            status = "locally_feasible_integer_skeleton"
            iterations.append(record)
            break
        core = mine_core(
            cells,
            selected,
            feasibility,
            starts=args.starts,
            seed=args.seed + 1000 * iteration,
            feasible_tol=args.feasible_tol,
            max_core_size=args.max_core_size,
        )
        if core:
            indices = core
            kind = "local_infeasible_milp_core"
        else:
            indices = selected
            kind = "local_infeasible_milp_skeleton"
        key = tuple(sorted(indices))
        cut = {
            "indices": list(key),
            "rhs": len(key) - 1,
            "kind": kind,
            "source_iteration": iteration,
            "min_margin": feasibility["min_margin"],
            "robust_lower_sum": float(sum(cells[index]["robust_lower"] for index in key)),
        }
        cut_by_key.setdefault(key, cut)
        rows.append(cut_row(list(key), len(cells)))
        rhs.append(float(len(key) - 1))
        record["added_cut"] = cut
        iterations.append(record)

    result_payload = dict(payload)
    result_payload["joint_incompatibility_cuts"] = list(cut_by_key.values())
    result_payload["milp_skeleton_cutting"] = {
        "compatibility": str(args.compatibility),
        "weights": str(args.weights),
        "outside_floor": args.outside_floor,
        "cut_unextendable": args.cut_unextendable,
        "pool": None if not args.cut_unextendable else str(args.pool),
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
    last = iterations[-1]["milp"] if iterations else {}
    print(
        f"wrote {args.out} status={status} iterations={len(iterations)} "
        f"last_gap={last.get('gap_to_total_weight')} new_cuts="
        f"{result_payload['milp_skeleton_cutting']['new_cut_count']}",
        flush=True,
    )


if __name__ == "__main__":
    main()
