#!/usr/bin/env python3
"""Test reduced joint-cut cores for the final S17 weighted-cell obstruction.

The final sampled MILP crossing uses 281 joint cuts.  This diagnostic keeps
coherent subsets of those cuts, solves the LP and integer relaxation, and asks
whether the sampled crossing survives.  Its purpose is to shrink the
proof-mining target: a small cut core is easier to interval-certify than the
full generated pool.
"""

from __future__ import annotations

import argparse
import json
from collections import Counter
from pathlib import Path
from typing import Any, Callable

from report_s17_cut_family_sensitivity import annotate_result, cut_kind
from cut_s17_cell_milp_skeletons import solve_milp
from lp_s17_adaptive_cell_cover import (
    DEFAULT_WEIGHTS,
    load_total_weight,
    maximal_cliques,
    payload_incompatibility,
    rows_from_family_cuts,
    rows_from_joint_cuts,
    solve_floor_lp,
)


CAPACITY_KINDS = {"finite_pool_capacity_core", "finite_pool_role_capacity"}
LOCAL_KINDS = {
    "local_infeasible_core",
    "local_infeasible_milp_core",
    "local_infeasible_pair_core",
    "local_infeasible_triple_core",
    "sampled_role_local_infeasible_core",
}


def selected_indices(report: dict[str, Any]) -> set[int]:
    return set(int(index) for index in report["milp"]["selected_indices"])


def tight_at_selected(cut: dict[str, Any], selected: set[int]) -> bool:
    indices = set(int(index) for index in cut["indices"])
    rhs = int(cut.get("rhs", len(indices) - 1))
    return len(indices & selected) == rhs


def solve_with_cuts(
    payload: dict[str, Any],
    cuts: list[dict[str, Any]],
    outside_floor: float,
    target: int,
    total_weight: float,
    milp_time_limit: float,
    keep_selected: int,
) -> dict[str, Any]:
    cells = payload["cells"]
    filtered = dict(payload)
    filtered["joint_incompatibility_cuts"] = cuts
    incompat = payload_incompatibility(filtered, cells)
    family_cliques = maximal_cliques(incompat)
    rows, rhs = rows_from_family_cuts(family_cliques, len(cells))
    joint_rows, joint_rhs = rows_from_joint_cuts(filtered, len(cells))
    rows.extend(joint_rows)
    rhs.extend(joint_rhs)
    lp = solve_floor_lp(cells, rows, rhs, outside_floor, target)
    milp = solve_milp(cells, rows, rhs, outside_floor, target, milp_time_limit)
    return {
        "kept_joint_cut_count": len(cuts),
        "kept_kind_counts": dict(sorted(Counter(cut_kind(cut) for cut in cuts).items())),
        "family_cut_count": len(family_cliques),
        "lp": annotate_result(lp, total_weight, keep_selected),
        "milp": annotate_result(milp, total_weight, keep_selected),
    }


def scenario_predicates(selected: set[int]) -> list[tuple[str, Callable[[dict[str, Any]], bool]]]:
    return [
        ("no_joint_cuts", lambda cut: False),
        ("tight_only", lambda cut: tight_at_selected(cut, selected)),
        (
            "tight_capacity_plus_all_local",
            lambda cut: (
                cut_kind(cut) in LOCAL_KINDS
                or (cut_kind(cut) in CAPACITY_KINDS and tight_at_selected(cut, selected))
            ),
        ),
        (
            "all_capacity_plus_tight_local",
            lambda cut: (
                cut_kind(cut) in CAPACITY_KINDS
                or (cut_kind(cut) in LOCAL_KINDS and tight_at_selected(cut, selected))
            ),
        ),
        (
            "all_capacity_and_local",
            lambda cut: cut_kind(cut) in CAPACITY_KINDS or cut_kind(cut) in LOCAL_KINDS,
        ),
        (
            "all_non_skeleton_cuts",
            lambda cut: cut_kind(cut) != "finite_pool_unextendable_milp_skeleton",
        ),
        ("all_joint_cuts", lambda cut: True),
    ]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compatibility", type=Path)
    parser.add_argument(
        "--milp-report",
        type=Path,
        default=Path("build/search/s17-weighted-cell-obstruction-report.json"),
    )
    parser.add_argument("--weights", type=Path, default=DEFAULT_WEIGHTS)
    parser.add_argument("--outside-floor", type=float, default=1.267)
    parser.add_argument("--target", type=int, default=17)
    parser.add_argument("--milp-time-limit", type=float, default=20.0)
    parser.add_argument("--keep-selected", type=int, default=20)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    payload = json.loads(args.compatibility.read_text())
    milp_report = json.loads(args.milp_report.read_text())
    total_weight = load_total_weight(args.weights)
    selected = selected_indices(milp_report)
    cuts = payload.get("joint_incompatibility_cuts", [])

    scenarios = []
    for name, predicate in scenario_predicates(selected):
        kept = [cut for cut in cuts if predicate(cut)]
        result = solve_with_cuts(
            payload,
            kept,
            args.outside_floor,
            args.target,
            total_weight,
            args.milp_time_limit,
            args.keep_selected,
        )
        scenarios.append({"name": name, **result})

    result = {
        "compatibility": str(args.compatibility),
        "milp_report": str(args.milp_report),
        "weights": str(args.weights),
        "outside_floor": args.outside_floor,
        "target": args.target,
        "total_weight": total_weight,
        "final_selected_indices": sorted(selected),
        "joint_cut_kind_counts": dict(sorted(Counter(cut_kind(cut) for cut in cuts).items())),
        "tight_kind_counts": dict(
            sorted(
                Counter(
                    cut_kind(cut)
                    for cut in cuts
                    if tight_at_selected(cut, selected)
                ).items()
            )
        ),
        "scenarios": scenarios,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(result, indent=2) + "\n")
    for row in scenarios:
        print(
            f"{row['name']}: cuts={row['kept_joint_cut_count']} "
            f"lp_gap={row['lp'].get('gap_to_total_weight')} "
            f"milp_gap={row['milp'].get('gap_to_total_weight')}",
            flush=True,
        )
    print(f"wrote {args.out}", flush=True)


if __name__ == "__main__":
    main()
