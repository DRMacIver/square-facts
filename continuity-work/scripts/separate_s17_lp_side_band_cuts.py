#!/usr/bin/env python3
"""Separate nearest-side/coverage-band rank cuts for the S17 cell LP.

This tests a branchless aggregate between simple coverage-threshold cuts and
geometric role cuts.  Cells are grouped by the boundary side nearest to the
represented square placement and by robust-coverage thresholds.  For each side
set and threshold, the script checks whether the LP mass exceeds the integer
rank of that side-band under the existing family and joint cuts.

The result is proof-mining evidence only; a useful cut would still need a
continuum interpretation of the side-band cover.
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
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
from separate_s17_lp_support_rank_cuts import cut_row, solve_lp, support_rank


SIDES = ("left", "right", "bottom", "top")
SIDE = 4.6


def nearest_side(cell: dict[str, Any]) -> str:
    x = float(cell["x"])
    y = float(cell["y"])
    theta = float(cell["theta"])
    radius = 0.5 * (abs(math.cos(theta)) + abs(math.sin(theta)))
    distances = {
        "left": x - radius,
        "right": SIDE - radius - x,
        "bottom": y - radius,
        "top": SIDE - radius - y,
    }
    return min(distances, key=distances.__getitem__)


def parse_float_list(text: str) -> list[float]:
    return [float(part) for part in text.split(",") if part]


def side_subsets(max_size: int) -> list[tuple[str, ...]]:
    subsets = []
    for size in range(1, min(max_size, len(SIDES)) + 1):
        subsets.extend(itertools.combinations(SIDES, size))
    return subsets


def cut_key(indices: list[int]) -> tuple[int, ...]:
    return tuple(sorted(int(index) for index in indices))


def build_rows(payload: dict[str, Any]) -> tuple[list[np.ndarray], list[float], int]:
    cells = payload["cells"]
    incompat = payload_incompatibility(payload, cells)
    family_cliques = maximal_cliques(incompat)
    rows, rhs = rows_from_family_cuts(family_cliques, len(cells))
    joint_rows, joint_rhs = rows_from_joint_cuts(payload, len(cells))
    rows.extend(joint_rows)
    rhs.extend(joint_rhs)
    return rows, rhs, len(family_cliques)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compatibility", type=Path)
    parser.add_argument("--weights", type=Path, default=DEFAULT_WEIGHTS)
    parser.add_argument("--outside-floor", type=float, default=1.267)
    parser.add_argument("--target", type=int, default=17)
    parser.add_argument(
        "--thresholds",
        default="0.7,0.8,0.85,0.9,0.925,0.95,0.975,1.0",
    )
    parser.add_argument("--max-side-subset-size", type=int, default=4)
    parser.add_argument("--max-iterations", type=int, default=8)
    parser.add_argument("--max-cuts-per-iteration", type=int, default=6)
    parser.add_argument("--violation-tol", type=float, default=1.0e-7)
    parser.add_argument("--time-limit", type=float, default=15.0)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    payload = json.loads(args.compatibility.read_text())
    cells = payload["cells"]
    n = len(cells)
    thresholds = parse_float_list(args.thresholds)
    total_weight = load_total_weight(args.weights)
    rows, rhs, family_count = build_rows(payload)
    side_by_index = [nearest_side(cell) for cell in cells]
    subsets = side_subsets(args.max_side_subset_size)
    cut_by_key = {
        cut_key(cut["indices"]): cut
        for cut in payload.get("joint_incompatibility_cuts", [])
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
        for threshold in thresholds:
            for sides in subsets:
                side_set = set(sides)
                indices = [
                    index
                    for index, cell in enumerate(cells)
                    if side_by_index[index] in side_set
                    and float(cell["robust_lower"]) <= threshold
                ]
                key = cut_key(indices)
                if not key or key in seen or key in cut_by_key:
                    continue
                seen.add(key)
                mass = float(sum(float(x[index]) for index in key))
                if mass <= args.violation_tol:
                    continue
                rank = support_rank(list(key), rows, rhs, args.time_limit)
                report = {
                    "kind": "lp_side_band_rank_cut",
                    "label": f"sides_{'+'.join(sides)}_robust_le_{threshold:g}",
                    "sides": list(sides),
                    "threshold": threshold,
                    "indices": list(key),
                    "support_size": len(key),
                    "support_mass": mass,
                    **rank,
                }
                candidates.append(report)
                if not rank.get("success"):
                    status = "rank_milp_failed"
                    record["side_band_candidates"] = candidates
                    iterations.append(record)
                    break
                report["violation"] = mass - float(rank["rank"])
            if status == "rank_milp_failed":
                break
        if status == "rank_milp_failed":
            break

        violated = [
            report
            for report in candidates
            if float(report.get("violation", 0.0)) > args.violation_tol
        ]
        candidates.sort(key=lambda row: (row.get("violation", -1.0), row["support_mass"]), reverse=True)
        record["side_band_candidates_checked"] = len(candidates)
        record["top_side_band_candidates"] = candidates[:30]
        if not violated:
            status = "no_violated_side_band_cut"
            iterations.append(record)
            break

        violated.sort(key=lambda row: (row["violation"], row["support_size"]), reverse=True)
        added = []
        for report in violated[: args.max_cuts_per_iteration]:
            key = cut_key(report["indices"])
            cut = {
                "indices": list(key),
                "rhs": int(report["rank"]),
                "kind": "lp_side_band_rank_cut",
                "label": report["label"],
                "sides": report["sides"],
                "threshold": report["threshold"],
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
    result_payload["lp_side_band_cutting"] = {
        "compatibility": str(args.compatibility),
        "weights": str(args.weights),
        "outside_floor": args.outside_floor,
        "target": args.target,
        "total_weight": total_weight,
        "initial_family_cut_count": family_count,
        "initial_joint_cut_count": len(payload.get("joint_incompatibility_cuts", [])),
        "thresholds": thresholds,
        "max_side_subset_size": args.max_side_subset_size,
        "nearest_side_counts": {
            side: sum(1 for value in side_by_index if value == side)
            for side in SIDES
        },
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
        f"{result_payload['lp_side_band_cutting']['new_cut_count']}",
        flush=True,
    )


if __name__ == "__main__":
    main()
