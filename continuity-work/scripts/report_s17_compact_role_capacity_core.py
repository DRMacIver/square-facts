#!/usr/bin/env python3
"""Greedily reduce the S17 role-capacity sampled obstruction core.

The source-sensitivity report shows that the useful sampled obstruction is
mostly driven by role-capacity completion cuts plus sampled role-local
exclusions.  This diagnostic starts from exactly that coherent subset and
greedily drops provenance blocks while the target-floor integer weighted-cell
model still beats the weighted total.
"""

from __future__ import annotations

import argparse
import json
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any

from report_s17_cut_family_sensitivity import cut_kind
from report_s17_cut_source_sensitivity import source_items
from report_s17_reduced_cut_core import solve_with_cuts
from lp_s17_adaptive_cell_cover import DEFAULT_WEIGHTS, load_total_weight


BASE_KINDS = {"finite_pool_role_capacity", "sampled_role_local_infeasible_core"}


def source_key(cut: dict[str, Any], source: str) -> str:
    return f"{cut_kind(cut)}:{source}"


def grouped_by_kind_source(cuts: list[dict[str, Any]]) -> dict[str, list[dict[str, Any]]]:
    groups: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for cut in cuts:
        for source in source_items(cut):
            groups[source_key(cut, source)].append(cut)
    return dict(groups)


def cut_key(cut: dict[str, Any]) -> tuple[Any, ...]:
    return (
        cut_kind(cut),
        tuple(sorted(int(index) for index in cut.get("indices", []))),
        int(cut.get("rhs", len(cut.get("indices", [])) - 1)),
        tuple(source_items(cut)),
    )


def selected_indices(row: dict[str, Any]) -> list[int]:
    return [int(cell["cell_index"]) for cell in row.get("selected_head", [])]


def summarize_cuts(cuts: list[dict[str, Any]]) -> dict[str, Any]:
    return {
        "cut_count": len(cuts),
        "kind_counts": dict(sorted(Counter(cut_kind(cut) for cut in cuts).items())),
        "source_counts": dict(
            sorted(Counter(source for cut in cuts for source in source_items(cut)).items())
        ),
    }


def solve_subset(
    payload: dict[str, Any],
    cuts: list[dict[str, Any]],
    outside_floor: float,
    target: int,
    total_weight: float,
    milp_time_limit: float,
    keep_selected: int,
) -> dict[str, Any]:
    result = solve_with_cuts(
        payload,
        cuts,
        outside_floor,
        target,
        total_weight,
        milp_time_limit,
        keep_selected,
    )
    result["cut_summary"] = summarize_cuts(cuts)
    return result


def positive_gap(row: dict[str, Any], min_gap: float) -> bool:
    milp = row.get("milp", {})
    return bool(milp.get("success")) and float(milp.get("gap_to_total_weight", 0.0)) > min_gap


def greedy_reduce(
    payload: dict[str, Any],
    initial_cuts: list[dict[str, Any]],
    outside_floor: float,
    target: int,
    total_weight: float,
    milp_time_limit: float,
    keep_selected: int,
    min_gap: float,
) -> tuple[list[dict[str, Any]], list[dict[str, Any]], list[dict[str, Any]]]:
    current = initial_cuts[:]
    steps: list[dict[str, Any]] = []
    rejected: list[dict[str, Any]] = []

    while True:
        best: tuple[int, float, str, list[dict[str, Any]], list[dict[str, Any]], dict[str, Any]] | None = None
        rejected_this_round: list[dict[str, Any]] = []
        for label, group in sorted(grouped_by_kind_source(current).items()):
            drop_keys = {cut_key(cut) for cut in group}
            kept = [cut for cut in current if cut_key(cut) not in drop_keys]
            result = solve_subset(
                payload,
                kept,
                outside_floor,
                target,
                total_weight,
                milp_time_limit,
                keep_selected,
            )
            gap = result["milp"].get("gap_to_total_weight")
            record = {
                "label": label,
                "dropped": summarize_cuts(group),
                "remaining_cut_count": len(kept),
                "milp_gap": gap,
                "lp_gap": result["lp"].get("gap_to_total_weight"),
                "milp_success": bool(result["milp"].get("success")),
            }
            if positive_gap(result, min_gap):
                candidate = (len(group), float(gap), label, group, kept, result)
                if best is None or candidate[:3] > best[:3]:
                    best = candidate
            else:
                rejected_this_round.append(record)

        if best is None:
            rejected.extend(rejected_this_round)
            break

        drop_count, gap, label, group, kept, result = best
        steps.append(
            {
                "step": len(steps),
                "label": label,
                "dropped": summarize_cuts(group),
                "remaining_cut_count": len(kept),
                "lp_gap": result["lp"].get("gap_to_total_weight"),
                "milp_gap": gap,
                "selected_indices": selected_indices(result["milp"]),
            }
        )
        print(
            f"accepted step={len(steps) - 1} drop={drop_count} label={label} "
            f"remaining={len(kept)} milp_gap={gap}",
            flush=True,
        )
        current = kept

    return current, steps, rejected


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compatibility", type=Path)
    parser.add_argument("--weights", type=Path, default=DEFAULT_WEIGHTS)
    parser.add_argument("--outside-floor", type=float, default=1.267)
    parser.add_argument("--target", type=int, default=17)
    parser.add_argument("--milp-time-limit", type=float, default=12.0)
    parser.add_argument("--keep-selected", type=int, default=20)
    parser.add_argument("--min-gap", type=float, default=0.0)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    payload = json.loads(args.compatibility.read_text())
    total_weight = load_total_weight(args.weights)
    all_cuts = payload.get("joint_incompatibility_cuts", [])
    initial_cuts = [cut for cut in all_cuts if cut_kind(cut) in BASE_KINDS]

    initial_result = solve_subset(
        payload,
        initial_cuts,
        args.outside_floor,
        args.target,
        total_weight,
        args.milp_time_limit,
        args.keep_selected,
    )
    print(
        f"initial cuts={len(initial_cuts)} "
        f"milp_gap={initial_result['milp'].get('gap_to_total_weight')}",
        flush=True,
    )
    final_cuts, steps, rejected = greedy_reduce(
        payload,
        initial_cuts,
        args.outside_floor,
        args.target,
        total_weight,
        args.milp_time_limit,
        args.keep_selected,
        args.min_gap,
    )
    final_result = solve_subset(
        payload,
        final_cuts,
        args.outside_floor,
        args.target,
        total_weight,
        args.milp_time_limit,
        args.keep_selected,
    )

    result = {
        "compatibility": str(args.compatibility),
        "weights": str(args.weights),
        "outside_floor": args.outside_floor,
        "target": args.target,
        "total_weight": total_weight,
        "base_kinds": sorted(BASE_KINDS),
        "initial": initial_result,
        "steps": steps,
        "final": final_result,
        "final_cut_keys": [
            {
                "kind": cut_kind(cut),
                "indices": [int(index) for index in cut.get("indices", [])],
                "rhs": int(cut.get("rhs", len(cut.get("indices", [])) - 1)),
                "sources": source_items(cut),
            }
            for cut in final_cuts
        ],
        "rejected_final_round": rejected,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(result, indent=2) + "\n")
    print(
        f"wrote {args.out} initial_cuts={len(initial_cuts)} "
        f"initial_gap={initial_result['milp'].get('gap_to_total_weight')} "
        f"steps={len(steps)} final_cuts={len(final_cuts)} "
        f"final_gap={final_result['milp'].get('gap_to_total_weight')}",
        flush=True,
    )


if __name__ == "__main__":
    main()
