#!/usr/bin/env python3
"""Report S17 local/capacity obstruction sensitivity by cut provenance.

The reduced-cut audit showed that the final sampled obstruction is recovered
by keeping all reusable local infeasibility and completion-capacity cuts, while
the whole-skeleton no-good cuts are scaffolding.  This diagnostic asks a finer
proof-planning question: within that reusable local/capacity subset, which
source artifacts or mining passes are actually needed for the target-floor
integer crossing?
"""

from __future__ import annotations

import argparse
import json
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any

from report_s17_cut_family_sensitivity import cut_kind
from report_s17_reduced_cut_core import solve_with_cuts
from lp_s17_adaptive_cell_cover import DEFAULT_WEIGHTS, load_total_weight


CAPACITY_KINDS = {"finite_pool_capacity_core", "finite_pool_role_capacity"}
LOCAL_KINDS = {
    "local_infeasible_core",
    "local_infeasible_milp_core",
    "local_infeasible_pair_core",
    "local_infeasible_triple_core",
    "sampled_role_local_infeasible_core",
}
USEFUL_KINDS = CAPACITY_KINDS | LOCAL_KINDS


def source_items(cut: dict[str, Any]) -> list[str]:
    """Return normalized provenance atoms for one generated cut."""
    if "source" in cut:
        source = cut["source"]
        if isinstance(source, list):
            return [str(item) for item in source]
        return [str(source)]
    if "source_iteration" in cut:
        return [f"source_iteration:{cut['source_iteration']}"]
    return ["missing_source"]


def group_labels(cut: dict[str, Any]) -> set[str]:
    """Return drop-group labels to which this cut belongs."""
    kind = cut_kind(cut)
    labels = {f"kind:{kind}"}
    for item in source_items(cut):
        labels.add(f"source:{item}")
        labels.add(f"kind_source:{kind}:{item}")
    return labels


def summarize_group(cuts: list[dict[str, Any]]) -> dict[str, Any]:
    return {
        "cut_count": len(cuts),
        "kind_counts": dict(sorted(Counter(cut_kind(cut) for cut in cuts).items())),
        "source_counts": dict(
            sorted(Counter(item for cut in cuts for item in source_items(cut)).items())
        ),
    }


def make_scenarios(
    useful_cuts: list[dict[str, Any]],
    min_group_size: int,
) -> list[tuple[str, list[dict[str, Any]]]]:
    by_group: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for cut in useful_cuts:
        for label in group_labels(cut):
            by_group[label].append(cut)

    scenarios: list[tuple[str, list[dict[str, Any]]]] = [
        ("local_capacity_baseline", useful_cuts)
    ]
    for label, grouped in sorted(by_group.items()):
        if len(grouped) < min_group_size:
            continue
        drop_ids = {id(cut) for cut in grouped}
        kept = [cut for cut in useful_cuts if id(cut) not in drop_ids]
        scenarios.append((f"drop_{label}", kept))
    return scenarios


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compatibility", type=Path)
    parser.add_argument("--weights", type=Path, default=DEFAULT_WEIGHTS)
    parser.add_argument("--outside-floor", type=float, default=1.267)
    parser.add_argument("--target", type=int, default=17)
    parser.add_argument("--milp-time-limit", type=float, default=12.0)
    parser.add_argument("--keep-selected", type=int, default=20)
    parser.add_argument(
        "--min-group-size",
        type=int,
        default=1,
        help="skip provenance drop scenarios with fewer cuts than this",
    )
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    payload = json.loads(args.compatibility.read_text())
    total_weight = load_total_weight(args.weights)
    all_cuts = payload.get("joint_incompatibility_cuts", [])
    useful_cuts = [cut for cut in all_cuts if cut_kind(cut) in USEFUL_KINDS]

    group_summary: dict[str, dict[str, Any]] = {}
    for cut in useful_cuts:
        for label in group_labels(cut):
            group_summary.setdefault(label, {"cuts": []})["cuts"].append(cut)
    groups_out = {
        label: summarize_group(row["cuts"])
        for label, row in sorted(group_summary.items())
        if len(row["cuts"]) >= args.min_group_size
    }

    scenarios = []
    for name, kept in make_scenarios(useful_cuts, args.min_group_size):
        kept_ids = {id(cut) for cut in kept}
        dropped = [cut for cut in useful_cuts if id(cut) not in kept_ids]
        result = solve_with_cuts(
            payload,
            kept,
            args.outside_floor,
            args.target,
            total_weight,
            args.milp_time_limit,
            args.keep_selected,
        )
        scenarios.append(
            {
                "name": name,
                "dropped": summarize_group(dropped),
                **result,
            }
        )

    scenarios.sort(
        key=lambda row: (
            row["milp"].get("gap_to_total_weight", float("-inf")),
            row["lp"].get("gap_to_total_weight", float("-inf")),
            row["name"],
        )
    )

    result = {
        "compatibility": str(args.compatibility),
        "weights": str(args.weights),
        "outside_floor": args.outside_floor,
        "target": args.target,
        "total_weight": total_weight,
        "useful_kind_counts": dict(
            sorted(Counter(cut_kind(cut) for cut in useful_cuts).items())
        ),
        "ignored_kind_counts": dict(
            sorted(
                Counter(
                    cut_kind(cut)
                    for cut in all_cuts
                    if cut_kind(cut) not in USEFUL_KINDS
                ).items()
            )
        ),
        "groups": groups_out,
        "scenarios": scenarios,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(result, indent=2) + "\n")

    baseline = next(row for row in scenarios if row["name"] == "local_capacity_baseline")
    worst = scenarios[0] if scenarios else {}
    print(
        f"wrote {args.out} scenarios={len(scenarios)} "
        f"useful_cuts={len(useful_cuts)} baseline_milp_gap="
        f"{baseline['milp'].get('gap_to_total_weight')} worst={worst.get('name')} "
        f"worst_milp_gap={worst.get('milp', {}).get('gap_to_total_weight')}",
        flush=True,
    )


if __name__ == "__main__":
    main()
