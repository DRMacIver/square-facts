#!/usr/bin/env python3
"""Report S17 weighted-cell objective sensitivity to the outside floor.

The weighted-cell obstruction combines two numbers:

* robust lower bounds on the explicitly represented low-coverage cells;
* an assumed outside floor for every placement not covered by those cells.

This diagnostic solves the same cell LP and integer cell MILP over a grid of
outside floors, using the current incompatibility, clique, and joint cuts.  It
quantifies how much cell-side strengthening would be needed if the point-weight
side can only support a lower outside floor.
"""

from __future__ import annotations

import argparse
import json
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


def parse_float_list(text: str) -> list[float]:
    return [float(part) for part in text.split(",") if part]


def summarize_selected(selected: list[dict[str, Any]], keep: int) -> list[dict[str, Any]]:
    rows = []
    for row in selected[:keep]:
        copy = {
            key: row[key]
            for key in ("cell_index", "robust_lower", "x", "y", "theta", "source_kind")
            if key in row
        }
        if "mass" in row:
            copy["mass"] = row["mass"]
        rows.append(copy)
    return rows


def annotate_result(row: dict[str, Any], total_weight: float, keep: int) -> dict[str, Any]:
    copy = dict(row)
    if copy.get("success"):
        copy["gap_to_total_weight"] = float(copy["objective"] - total_weight)
        copy["beats_total_weight"] = bool(copy["objective"] > total_weight)
        copy["selected_head"] = summarize_selected(copy.get("selected", []), keep)
        copy.pop("selected", None)
    return copy


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compatibility", type=Path)
    parser.add_argument("--weights", type=Path, default=DEFAULT_WEIGHTS)
    parser.add_argument("--target", type=int, default=17)
    parser.add_argument(
        "--outside-floors",
        default="0.9,1.0,1.05,1.1,1.15,1.2,1.25,1.267,1.3,1.337,1.4",
    )
    parser.add_argument("--milp-time-limit", type=float, default=20.0)
    parser.add_argument("--keep-selected", type=int, default=20)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    payload = json.loads(args.compatibility.read_text())
    cells = payload["cells"]
    total_weight = load_total_weight(args.weights)
    floors = parse_float_list(args.outside_floors)
    incompat = payload_incompatibility(payload, cells)
    family_cliques = maximal_cliques(incompat)
    rows, rhs = rows_from_family_cuts(family_cliques, len(cells))
    joint_rows, joint_rhs = rows_from_joint_cuts(payload, len(cells))
    rows.extend(joint_rows)
    rhs.extend(joint_rhs)

    floor_rows = []
    for floor in floors:
        lp = solve_floor_lp(cells, rows, rhs, floor, args.target)
        milp = solve_milp(
            cells,
            rows,
            rhs,
            outside_floor=floor,
            target=args.target,
            time_limit=args.milp_time_limit,
        )
        floor_rows.append(
            {
                "outside_floor": floor,
                "lp": annotate_result(lp, total_weight, args.keep_selected),
                "milp": annotate_result(milp, total_weight, args.keep_selected),
            }
        )

    lp_crossing = next(
        (
            row["outside_floor"]
            for row in floor_rows
            if row["lp"].get("success") and row["lp"].get("beats_total_weight")
        ),
        None,
    )
    milp_crossing = next(
        (
            row["outside_floor"]
            for row in floor_rows
            if row["milp"].get("success") and row["milp"].get("beats_total_weight")
        ),
        None,
    )
    payload_out = {
        "compatibility": str(args.compatibility),
        "weights": str(args.weights),
        "target": args.target,
        "total_weight": total_weight,
        "cell_count": len(cells),
        "incompatibility_edge_count": sum(mask.bit_count() for mask in incompat) // 2,
        "family_cut_count": len(family_cliques),
        "joint_cut_count": len(joint_rows),
        "floors": floor_rows,
        "lp_first_sampled_crossing": lp_crossing,
        "milp_first_sampled_crossing": milp_crossing,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(payload_out, indent=2) + "\n")
    last = floor_rows[-1] if floor_rows else {}
    print(
        f"wrote {args.out} floors={len(floor_rows)} lp_crossing={lp_crossing} "
        f"milp_crossing={milp_crossing} last_lp_gap="
        f"{last.get('lp', {}).get('gap_to_total_weight')} last_milp_gap="
        f"{last.get('milp', {}).get('gap_to_total_weight')}",
        flush=True,
    )


if __name__ == "__main__":
    main()
