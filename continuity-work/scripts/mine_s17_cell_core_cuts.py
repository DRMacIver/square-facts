#!/usr/bin/env python3
"""Mine small locally infeasible cores from S17 cell skeleton cuts.

Input is a compatibility/cell JSON and the output of
``cut_s17_cell_skeleton_lp.py``.  For each selected skeleton that the local
polish could not realize, greedily remove cells while preserving local
infeasibility.  The resulting cores are written back to a compatibility JSON as
``joint_incompatibility_cuts``.

These cuts are proof-mining evidence, not rigorous certificates: they inherit
the local optimizer's limitations.  They are useful because they are much
stronger than whole-skeleton no-good cuts and identify small geometric
obligations that can later be interval-certified.
"""

from __future__ import annotations

import argparse
import itertools
import json
from pathlib import Path
from typing import Any

import numpy as np

from cut_s17_cell_skeleton_lp import check_skeleton, pair_margin_values
from tighten_s17_cell_pair_compatibility import maximize_pair_margin


def locally_infeasible(
    cells: list[dict[str, Any]],
    indices: list[int],
    starts: int,
    seed: int,
    feasible_tol: float,
    cache: dict[tuple[int, ...], dict[str, Any]],
) -> bool:
    key = tuple(sorted(indices))
    if len(key) < 2:
        return False
    if key not in cache:
        cache[key] = check_skeleton(cells, list(key), starts=starts, seed=seed + len(cache))
    return cache[key]["min_margin"] < -feasible_tol


def shrink_core(
    cells: list[dict[str, Any]],
    indices: list[int],
    starts: int,
    seed: int,
    feasible_tol: float,
    cache: dict[tuple[int, ...], dict[str, Any]],
) -> list[int]:
    core = sorted(indices)
    if not locally_infeasible(cells, core, starts, seed, feasible_tol, cache):
        return []
    changed = True
    while changed:
        changed = False
        # Try removing high-coverage cells first; if infeasibility remains, the
        # lower-coverage obstruction becomes more directly useful to the LP.
        for index in sorted(core, key=lambda i: cells[i]["robust_lower"], reverse=True):
            trial = [candidate for candidate in core if candidate != index]
            if locally_infeasible(cells, trial, starts, seed, feasible_tol, cache):
                core = trial
                changed = True
                break
    return core


def existing_cuts(payload: dict[str, Any]) -> list[dict[str, Any]]:
    return list(payload.get("joint_incompatibility_cuts", []))


def iteration_seed_offset(iteration: dict[str, Any], fallback: int) -> int:
    label = iteration.get("iteration", fallback)
    if isinstance(label, int):
        return label * 1000
    return fallback * 1000


def negative_components(indices: list[int], solution: list[list[float]]) -> list[list[int]]:
    if not solution:
        return []
    arr = np.array(solution, dtype=float)
    neighbors = {index: set() for index in indices}
    for left_pos, left in enumerate(indices):
        for right_pos in range(left_pos + 1, len(indices)):
            right = indices[right_pos]
            if float(np.max(pair_margin_values(arr[left_pos], arr[right_pos]))) < 0.0:
                neighbors[left].add(right)
                neighbors[right].add(left)
    components = []
    remaining = set(indices)
    while remaining:
        start = remaining.pop()
        stack = [start]
        component = [start]
        while stack:
            current = stack.pop()
            for neighbor in list(neighbors[current] & remaining):
                remaining.remove(neighbor)
                stack.append(neighbor)
                component.append(neighbor)
        if len(component) >= 2:
            components.append(sorted(component))
    components.sort(key=len)
    return components


def selected_pair_cuts(
    cells: list[dict[str, Any]],
    iterations: list[dict[str, Any]],
    starts: int,
    seed: int,
    feasible_tol: float,
) -> list[dict[str, Any]]:
    cuts = []
    seen: set[tuple[int, int]] = set()
    for iteration in iterations:
        indices = [int(index) for index in iteration.get("selected_indices", [])]
        for offset, left in enumerate(indices):
            for right in indices[offset + 1 :]:
                key = tuple(sorted((left, right)))
                if key in seen:
                    continue
                seen.add(key)
                check = maximize_pair_margin(
                    cells[key[0]],
                    cells[key[1]],
                    starts=starts,
                    seed=seed + 1009 * key[0] + key[1],
                )
                if check["max_margin"] < -feasible_tol:
                    cuts.append(
                        {
                            "indices": list(key),
                            "rhs": 1,
                            "kind": "local_infeasible_pair_core",
                            "max_margin": check["max_margin"],
                            "robust_lower_sum": float(
                                cells[key[0]]["robust_lower"]
                                + cells[key[1]]["robust_lower"]
                            ),
                        }
                    )
    return cuts


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compatibility", type=Path)
    parser.add_argument("skeleton_cuts", type=Path)
    parser.add_argument("--lp-result", type=Path)
    parser.add_argument("--lp-floor", type=float, default=1.267)
    parser.add_argument("--max-lp-combinations", type=int, default=64)
    parser.add_argument(
        "--lp-variants-only",
        action="store_true",
        help="Mine only synthetic variants from --lp-result, skipping skeleton_cuts iterations.",
    )
    parser.add_argument(
        "--triples-only",
        action="store_true",
        help="Only enumerate locally infeasible triples in selected supports.",
    )
    parser.add_argument("--max-triples", type=int, default=400)
    parser.add_argument("--starts", type=int, default=5)
    parser.add_argument("--seed", type=int, default=54321)
    parser.add_argument("--feasible-tol", type=float, default=1.0e-5)
    parser.add_argument("--max-core-size", type=int, default=6)
    parser.add_argument(
        "--pairs-only",
        action="store_true",
        help="Only mine locally infeasible pairs inside selected skeletons.",
    )
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    payload = json.loads(args.compatibility.read_text())
    skeleton_payload = json.loads(args.skeleton_cuts.read_text())
    lp_payload = json.loads(args.lp_result.read_text()) if args.lp_result else None
    cells = payload["cells"]
    cache: dict[tuple[int, ...], dict[str, Any]] = {}
    cut_by_key = {
        tuple(sorted(int(index) for index in cut["indices"])): cut
        for cut in existing_cuts(payload)
    }
    mined = []
    synthetic_iterations = []
    if lp_payload is not None:
        floor_rows = [
            row
            for row in lp_payload.get("family_cut_results", [])
            if abs(float(row["outside_floor"]) - args.lp_floor) <= 1.0e-12
        ]
        for floor_row in floor_rows:
            integral = [
                int(row["cell_index"])
                for row in floor_row["selected"]
                if row["mass"] > 1.0 - 1.0e-7
            ]
            fractional = [
                int(row["cell_index"])
                for row in floor_row["selected"]
                if 1.0e-7 < row["mass"] < 1.0 - 1.0e-7
            ]
            target_size = round(float(floor_row["cell_mass"]))
            choose = target_size - len(integral)
            if 0 <= choose <= len(fractional):
                for combo_index, combo in enumerate(itertools.combinations(fractional, choose)):
                    if combo_index >= args.max_lp_combinations:
                        break
                    synthetic_iterations.append(
                        {
                            "iteration": f"lp_floor_{args.lp_floor}_{combo_index}",
                            "selected_indices": sorted(integral + list(combo)),
                            "feasibility": {"min_margin": -1.0},
                        }
                    )
    base_iterations = [] if args.lp_variants_only else list(skeleton_payload.get("iterations", []))
    all_iterations = base_iterations + synthetic_iterations
    pair_cuts = selected_pair_cuts(
        cells,
        all_iterations,
        starts=args.starts,
        seed=args.seed,
        feasible_tol=args.feasible_tol,
    )
    for cut in pair_cuts:
        key = tuple(cut["indices"])
        if key not in cut_by_key:
            cut_by_key[key] = cut
            mined.append(cut)
    if args.pairs_only:
        result = dict(payload)
        result["joint_incompatibility_cuts"] = list(cut_by_key.values())
        result["core_cut_mining"] = {
            "compatibility": str(args.compatibility),
            "skeleton_cuts": str(args.skeleton_cuts),
            "lp_result": None if args.lp_result is None else str(args.lp_result),
            "lp_floor": args.lp_floor,
            "lp_variants_only": args.lp_variants_only,
            "synthetic_iteration_count": len(synthetic_iterations),
            "starts": args.starts,
            "seed": args.seed,
            "feasible_tol": args.feasible_tol,
            "max_core_size": args.max_core_size,
            "pairs_only": True,
            "checked_subset_count": 0,
            "new_cut_count": len(mined),
            "new_pair_cut_count": len(mined),
            "new_cuts": mined,
        }
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(result, indent=2) + "\n")
        print(
            f"wrote {args.out} new_pair_cuts={len(mined)} "
            f"total_cuts={len(cut_by_key)}",
            flush=True,
        )
        return
    if args.triples_only:
        triple_checks = 0
        for fallback_index, iteration in enumerate(all_iterations):
            indices = [int(index) for index in iteration.get("selected_indices", [])]
            triples = list(itertools.combinations(indices, 3))
            triples.sort(key=lambda triple: sum(cells[index]["robust_lower"] for index in triple))
            for triple in triples:
                if triple_checks >= args.max_triples:
                    break
                triple_checks += 1
                if not locally_infeasible(
                    cells,
                    list(triple),
                    starts=args.starts,
                    seed=args.seed + fallback_index * 1000 + triple_checks,
                    feasible_tol=args.feasible_tol,
                    cache=cache,
                ):
                    continue
                key = tuple(sorted(triple))
                check = cache[key]
                cut = {
                    "indices": list(key),
                    "rhs": 2,
                    "kind": "local_infeasible_triple_core",
                    "source_iteration": iteration.get("iteration"),
                    "min_margin": check["min_margin"],
                    "negative_pair_count": check["negative_pair_count"],
                    "robust_lower_sum": float(
                        sum(cells[index]["robust_lower"] for index in key)
                    ),
                }
                if key not in cut_by_key:
                    cut_by_key[key] = cut
                    mined.append(cut)
            if triple_checks >= args.max_triples:
                break
        result = dict(payload)
        result["joint_incompatibility_cuts"] = list(cut_by_key.values())
        result["core_cut_mining"] = {
            "compatibility": str(args.compatibility),
            "skeleton_cuts": str(args.skeleton_cuts),
            "lp_result": None if args.lp_result is None else str(args.lp_result),
            "lp_floor": args.lp_floor,
            "lp_variants_only": args.lp_variants_only,
            "synthetic_iteration_count": len(synthetic_iterations),
            "starts": args.starts,
            "seed": args.seed,
            "feasible_tol": args.feasible_tol,
            "max_core_size": args.max_core_size,
            "pairs_only": False,
            "triples_only": True,
            "max_triples": args.max_triples,
            "checked_subset_count": len(cache),
            "new_cut_count": len(mined),
            "new_pair_cut_count": len(pair_cuts),
            "new_cuts": mined,
        }
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(result, indent=2) + "\n")
        print(
            f"wrote {args.out} new_triple_cuts={len(mined)} "
            f"total_cuts={len(cut_by_key)} checked={len(cache)}",
            flush=True,
        )
        return
    for fallback_index, iteration in enumerate(all_iterations):
        indices = iteration.get("selected_indices")
        feasibility = iteration.get("feasibility", {})
        if not indices or feasibility.get("min_margin", 0.0) >= -args.feasible_tol:
            continue
        seed_offset = iteration_seed_offset(iteration, fallback_index)
        candidate_sets = negative_components(
            [int(index) for index in indices],
            feasibility.get("solution", []),
        )
        candidate_sets.append([int(index) for index in indices])
        core = []
        for candidate in candidate_sets:
            if len(candidate) > args.max_core_size and candidate is not candidate_sets[-1]:
                continue
            if locally_infeasible(
                cells,
                candidate,
                starts=args.starts,
                seed=args.seed + seed_offset,
                feasible_tol=args.feasible_tol,
                cache=cache,
            ):
                core = shrink_core(
                    cells,
                    candidate,
                    starts=args.starts,
                    seed=args.seed + seed_offset,
                    feasible_tol=args.feasible_tol,
                    cache=cache,
                )
                break
        if not core:
            continue
        if not core or len(core) > args.max_core_size:
            continue
        key = tuple(core)
        check = cache[key]
        cut = {
            "indices": list(core),
            "rhs": len(core) - 1,
            "kind": "local_infeasible_core",
            "source_iteration": iteration.get("iteration"),
            "min_margin": check["min_margin"],
            "negative_pair_count": check["negative_pair_count"],
            "robust_lower_sum": float(sum(cells[index]["robust_lower"] for index in core)),
        }
        if key not in cut_by_key:
            cut_by_key[key] = cut
            mined.append(cut)

    result = dict(payload)
    result["joint_incompatibility_cuts"] = list(cut_by_key.values())
    result["core_cut_mining"] = {
        "compatibility": str(args.compatibility),
        "skeleton_cuts": str(args.skeleton_cuts),
        "lp_result": None if args.lp_result is None else str(args.lp_result),
        "lp_floor": args.lp_floor,
        "lp_variants_only": args.lp_variants_only,
        "synthetic_iteration_count": len(synthetic_iterations),
        "starts": args.starts,
        "seed": args.seed,
        "feasible_tol": args.feasible_tol,
        "max_core_size": args.max_core_size,
        "pairs_only": False,
        "triples_only": False,
        "checked_subset_count": len(cache),
        "new_cut_count": len(mined),
        "new_pair_cut_count": len(pair_cuts),
        "new_cuts": mined,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(result, indent=2) + "\n")
    print(
        f"wrote {args.out} new_cuts={len(mined)} total_cuts={len(cut_by_key)} "
        f"checked={len(cache)}",
        flush=True,
    )


if __name__ == "__main__":
    main()
