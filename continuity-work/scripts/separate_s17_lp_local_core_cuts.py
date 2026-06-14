#!/usr/bin/env python3
"""Separate local geometric core cuts from fractional S17 LP supports.

The rank and odd-cycle diagnostics only use the existing discrete relaxation.
This script asks a sharper geometric question: among the current fractional LP
support, are there small subsets whose LP mass exceeds ``k - 1`` but whose cell
boxes appear locally jointly infeasible?  Such a subset gives the sampled cut

    sum_{i in core} x_i <= len(core) - 1.

The resulting cuts are proof-mining evidence, not interval certificates.  They
identify concrete small geometric obligations that a rigorous replacement would
need to prove uniformly over the cell boxes.
"""

from __future__ import annotations

import argparse
import heapq
import itertools
import json
from pathlib import Path
from typing import Any

from cut_s17_cell_skeleton_lp import check_skeleton
from lp_s17_adaptive_cell_cover import (
    DEFAULT_WEIGHTS,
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


def violated_subset_candidates(
    selected: list[dict[str, Any]],
    min_size: int,
    max_size: int,
    max_candidates: int,
    violation_tol: float,
    cut_bounds: dict[tuple[int, ...], float],
) -> list[dict[str, Any]]:
    support = [
        (int(row["cell_index"]), float(row["mass"]), float(row["robust_lower"]))
        for row in selected
    ]
    candidates = []
    for size in range(min_size, max_size + 1):
        heap: list[tuple[float, tuple[int, ...], float]] = []
        for combo in itertools.combinations(support, size):
            indices = tuple(sorted(index for index, _mass, _coverage in combo))
            rhs = float(size - 1)
            if cut_bounds.get(indices, float("inf")) <= rhs:
                continue
            mass = float(sum(mass for _index, mass, _coverage in combo))
            violation = mass - rhs
            if violation <= violation_tol:
                continue
            item = (violation, indices, mass)
            if len(heap) < max_candidates:
                heapq.heappush(heap, item)
            elif item > heap[0]:
                heapq.heapreplace(heap, item)
        for violation, indices, mass in heap:
            candidates.append(
                {
                    "indices": list(indices),
                    "rhs": float(size - 1),
                    "support_mass": mass,
                    "violation": violation,
                    "core_size": size,
                }
            )
    candidates.sort(key=lambda row: (row["violation"], -row["core_size"]), reverse=True)
    return candidates


def local_core_cut(
    cells: list[dict[str, Any]],
    candidate: dict[str, Any],
    starts: int,
    seed: int,
    feasible_tol: float,
) -> dict[str, Any]:
    indices = [int(index) for index in candidate["indices"]]
    check = check_skeleton(cells, indices, starts=starts, seed=seed)
    result = {
        **candidate,
        "min_margin": check["min_margin"],
        "negative_pair_count": check["negative_pair_count"],
        "locally_infeasible": bool(check["min_margin"] < -feasible_tol),
        "solution": check["solution"],
    }
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compatibility", type=Path)
    parser.add_argument("--weights", type=Path, default=DEFAULT_WEIGHTS)
    parser.add_argument("--outside-floor", type=float, default=1.267)
    parser.add_argument("--target", type=int, default=17)
    parser.add_argument("--min-core-size", type=int, default=3)
    parser.add_argument("--max-core-size", type=int, default=5)
    parser.add_argument("--max-candidates-per-size", type=int, default=80)
    parser.add_argument("--max-checks-per-iteration", type=int, default=80)
    parser.add_argument("--max-cuts-per-iteration", type=int, default=4)
    parser.add_argument("--max-iterations", type=int, default=12)
    parser.add_argument("--starts", type=int, default=8)
    parser.add_argument("--seed", type=int, default=86420)
    parser.add_argument("--feasible-tol", type=float, default=1.0e-5)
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

        candidates = violated_subset_candidates(
            lp["selected"],
            args.min_core_size,
            args.max_core_size,
            args.max_candidates_per_size,
            args.violation_tol,
            cut_bounds,
        )
        checked = []
        new_cuts = []
        for check_index, candidate in enumerate(candidates[: args.max_checks_per_iteration]):
            checked_row = local_core_cut(
                cells,
                candidate,
                starts=args.starts,
                seed=args.seed + 1000 * iteration + check_index,
                feasible_tol=args.feasible_tol,
            )
            checked.append(checked_row)
            if not checked_row["locally_infeasible"]:
                continue
            key = tuple(int(index) for index in checked_row["indices"])
            cut = {
                "indices": list(key),
                "rhs": checked_row["rhs"],
                "kind": "lp_local_infeasible_core",
                "source_iteration": iteration,
                "support_mass": checked_row["support_mass"],
                "violation": checked_row["violation"],
                "min_margin": checked_row["min_margin"],
                "negative_pair_count": checked_row["negative_pair_count"],
                "robust_lower_sum": float(sum(cells[index]["robust_lower"] for index in key)),
                "lp_objective": float(lp["objective"]),
                "gap_to_total_weight": float(lp["gap_to_total_weight"]),
                "source": str(args.compatibility),
            }
            rows.append(cut_row(list(key), n))
            rhs.append(cut["rhs"])
            cut_bounds[key] = cut["rhs"]
            added_cuts.append(cut)
            new_cuts.append(cut)
            if len(new_cuts) >= args.max_cuts_per_iteration:
                break
        record["candidate_count"] = len(candidates)
        record["checked"] = checked
        record["added_cuts"] = new_cuts
        iterations.append(record)
        if not new_cuts:
            status = "no_violated_local_core_cut"
            break

    result_payload = dict(payload)
    result_payload.setdefault("joint_incompatibility_cuts", []).extend(added_cuts)
    result_payload["lp_local_core_cutting"] = {
        "compatibility": str(args.compatibility),
        "weights": str(args.weights),
        "outside_floor": args.outside_floor,
        "target": args.target,
        "total_weight": total_weight,
        "initial_family_cut_count": len(family_cliques),
        "initial_joint_cut_count": len(joint_rows),
        "min_core_size": args.min_core_size,
        "max_core_size": args.max_core_size,
        "starts": args.starts,
        "seed": args.seed,
        "feasible_tol": args.feasible_tol,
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
