#!/usr/bin/env python3
"""Report S17 weighted-cell sensitivity to removing joint-cut families.

The final sampled obstruction contains many joint cuts from different mining
passes.  This diagnostic answers a narrow proof-planning question: if one cut
family is removed while all others are kept, does the target-floor LP/MILP
still beat the weighted total?
"""

from __future__ import annotations

import argparse
import json
from collections import Counter
from pathlib import Path
from typing import Any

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


LOCAL_KINDS = {
    "local_infeasible_core",
    "local_infeasible_milp_core",
    "local_infeasible_triple_core",
    "sampled_role_local_infeasible_core",
}
CAPACITY_KINDS = {
    "finite_pool_capacity_core",
    "finite_pool_role_capacity",
}


def summarize_selected(selected: list[dict[str, Any]], keep: int) -> list[dict[str, Any]]:
    rows = []
    for row in selected[:keep]:
        rows.append(
            {
                key: row[key]
                for key in ("cell_index", "mass", "robust_lower", "source_kind")
                if key in row
            }
        )
    return rows


def annotate_result(
    result: dict[str, Any],
    total_weight: float,
    keep_selected: int,
) -> dict[str, Any]:
    row = dict(result)
    if row.get("success"):
        row["gap_to_total_weight"] = float(row["objective"] - total_weight)
        row["beats_total_weight"] = bool(row["objective"] > total_weight)
        row["selected_head"] = summarize_selected(row.get("selected", []), keep_selected)
        row.pop("selected", None)
    return row


def cut_kind(cut: dict[str, Any]) -> str:
    return str(cut.get("kind", "unknown"))


def scenario_specs(kinds: list[str]) -> list[dict[str, Any]]:
    specs = [
        {"name": "baseline", "remove_kinds": []},
        {"name": "drop_all_joint_cuts", "remove_kinds": kinds},
        {"name": "drop_local_core_cuts", "remove_kinds": sorted(LOCAL_KINDS & set(kinds))},
        {
            "name": "drop_capacity_cuts",
            "remove_kinds": sorted(CAPACITY_KINDS & set(kinds)),
        },
    ]
    for kind in kinds:
        specs.append({"name": f"drop_{kind}", "remove_kinds": [kind]})
    seen = set()
    unique = []
    for spec in specs:
        key = (spec["name"], tuple(spec["remove_kinds"]))
        if key in seen:
            continue
        seen.add(key)
        unique.append(spec)
    return unique


def solve_scenario(
    payload: dict[str, Any],
    remove_kinds: set[str],
    outside_floor: float,
    target: int,
    total_weight: float,
    milp_time_limit: float,
    keep_selected: int,
) -> dict[str, Any]:
    cells = payload["cells"]
    kept_cuts = [
        cut
        for cut in payload.get("joint_incompatibility_cuts", [])
        if cut_kind(cut) not in remove_kinds
    ]
    filtered_payload = dict(payload)
    filtered_payload["joint_incompatibility_cuts"] = kept_cuts

    incompat = payload_incompatibility(filtered_payload, cells)
    family_cliques = maximal_cliques(incompat)
    rows, rhs = rows_from_family_cuts(family_cliques, len(cells))
    joint_rows, joint_rhs = rows_from_joint_cuts(filtered_payload, len(cells))
    rows.extend(joint_rows)
    rhs.extend(joint_rhs)

    lp = solve_floor_lp(cells, rows, rhs, outside_floor, target)
    milp = solve_milp(
        cells,
        rows,
        rhs,
        outside_floor=outside_floor,
        target=target,
        time_limit=milp_time_limit,
    )
    return {
        "removed_cut_count": len(payload.get("joint_incompatibility_cuts", []))
        - len(kept_cuts),
        "kept_joint_cut_count": len(kept_cuts),
        "family_cut_count": len(family_cliques),
        "lp": annotate_result(lp, total_weight, keep_selected),
        "milp": annotate_result(milp, total_weight, keep_selected),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compatibility", type=Path)
    parser.add_argument("--weights", type=Path, default=DEFAULT_WEIGHTS)
    parser.add_argument("--outside-floor", type=float, default=1.267)
    parser.add_argument("--target", type=int, default=17)
    parser.add_argument("--milp-time-limit", type=float, default=20.0)
    parser.add_argument("--keep-selected", type=int, default=20)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    payload = json.loads(args.compatibility.read_text())
    total_weight = load_total_weight(args.weights)
    cuts = payload.get("joint_incompatibility_cuts", [])
    kind_counts = Counter(cut_kind(cut) for cut in cuts)
    kinds = sorted(kind_counts)

    rows = []
    for spec in scenario_specs(kinds):
        remove_kinds = set(spec["remove_kinds"])
        result = solve_scenario(
            payload,
            remove_kinds,
            outside_floor=args.outside_floor,
            target=args.target,
            total_weight=total_weight,
            milp_time_limit=args.milp_time_limit,
            keep_selected=args.keep_selected,
        )
        rows.append(
            {
                "name": spec["name"],
                "remove_kinds": sorted(remove_kinds),
                **result,
            }
        )

    rows.sort(
        key=lambda row: (
            row["milp"].get("gap_to_total_weight", float("-inf")),
            row["lp"].get("gap_to_total_weight", float("-inf")),
        )
    )
    payload_out = {
        "compatibility": str(args.compatibility),
        "weights": str(args.weights),
        "outside_floor": args.outside_floor,
        "target": args.target,
        "total_weight": total_weight,
        "joint_cut_kind_counts": dict(sorted(kind_counts.items())),
        "scenarios": rows,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(payload_out, indent=2) + "\n")
    baseline = next(row for row in rows if row["name"] == "baseline")
    worst = rows[0] if rows else {}
    print(
        f"wrote {args.out} scenarios={len(rows)} baseline_milp_gap="
        f"{baseline['milp'].get('gap_to_total_weight')} worst={worst.get('name')} "
        f"worst_milp_gap={worst.get('milp', {}).get('gap_to_total_weight')}",
        flush=True,
    )


if __name__ == "__main__":
    main()
