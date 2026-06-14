#!/usr/bin/env python3
"""Augment an S17 cell compatibility artifact with cover-gap representative cells.

This is a diagnostic bridge between the outside-floor cover audit and the cell
LP/MILP model.  It appends the robust candidate cells reported for uncovered
outside-floor clusters, preserves the existing joint cuts, and adds pairwise
incompatibilities involving the new cells.

The output is not a certified refined cover.  It answers a finite modelling
question: if the current uncovered sampled holes are represented explicitly as
tiny cells, does the weighted-cell obstruction improve or does the model simply
gain new low-cost cell choices?
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Any

from lp_s17_adaptive_cell_cover import compatibility_pad, pair_margin
from report_s17_covergap_anchor_roles import nearest_role
from scan_s17_core_chart_membership import load_squares


def parse_role_list(text: str | None) -> set[int] | None:
    if text is None or not text.strip():
        return None
    return {int(part) for part in text.split(",") if part.strip()}


def candidate_cells(
    cover_gap: dict[str, Any],
    max_clusters: int,
    max_coverage: float,
    *,
    anchor: Any | None = None,
    role_kind: str = "any",
    roles: set[int] | None = None,
) -> list[dict[str, Any]]:
    rows = []
    for cluster_index, cluster in enumerate(cover_gap.get("clusters", [])[:max_clusters]):
        representative = cluster["representative"]
        if float(representative["coverage"]) > max_coverage:
            continue
        role_info = None
        if anchor is not None:
            role_info = nearest_role(representative, anchor)
            if role_kind != "any" and role_info["role_kind"] != role_kind:
                continue
            if roles is not None and int(role_info["anchor_role"]) not in roles:
                continue
        candidate = cluster.get("candidate_cell")
        if candidate is None:
            continue
        row = {
            "x": float(candidate["x"]),
            "y": float(candidate["y"]),
            "theta": float(candidate["theta"]),
            "xy_radius": float(candidate["xy_radius"]),
            "theta_radius": float(candidate["theta_radius"]),
            "robust_lower": float(candidate["robust_lower"]),
            "center_coverage": float(candidate["center_coverage"]),
            "source_kind": "cover_gap_representative",
            "cover_gap_cluster": cluster_index,
            "cover_gap_cluster_size": int(cluster["size"]),
            "cover_gap_representative_coverage": float(representative["coverage"]),
            "sampled_uncovered_covered_count": int(
                candidate.get("sampled_uncovered_covered_count", 0)
            ),
        }
        if role_info is not None:
            row.update(
                {
                    "anchor_role": int(role_info["anchor_role"]),
                    "role_kind": role_info["role_kind"],
                    "anchor_role_cost": float(role_info["cost"]),
                    "anchor_role_xy": float(role_info["xy"]),
                    "anchor_role_angle": float(role_info["angle"]),
                }
            )
        rows.append(row)
    return rows


def pair_key(left: int, right: int) -> tuple[int, int]:
    return (left, right) if left < right else (right, left)


def augment_pairs(
    cells: list[dict[str, Any]],
    original_count: int,
    existing_pairs: list[list[int]],
) -> tuple[list[list[int]], int]:
    pairs = {pair_key(int(left), int(right)) for left, right in existing_pairs}
    added = 0
    for i in range(len(cells)):
        for j in range(max(i + 1, original_count), len(cells)):
            key = pair_key(i, j)
            if key in pairs:
                continue
            if pair_margin(cells[i], cells[j]) < -compatibility_pad(cells[i], cells[j]):
                pairs.add(key)
                added += 1
    return [list(pair) for pair in sorted(pairs)], added


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compatibility", type=Path)
    parser.add_argument("cover_gap_report", type=Path)
    parser.add_argument("--max-clusters", type=int, default=40)
    parser.add_argument("--max-coverage", type=float, default=1.0)
    parser.add_argument(
        "--anchor",
        type=Path,
        default=Path("build/search/nonsmooth-pair-ascent-s17-iter.json"),
        help="near-miss anchor used when filtering by role",
    )
    parser.add_argument(
        "--role-kind",
        choices=("any", "core", "appendage"),
        default="any",
        help="keep only cover-gap representatives nearest to this anchor role kind",
    )
    parser.add_argument(
        "--roles",
        help="comma-separated anchor role indices to keep; requires loading --anchor",
    )
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    payload = json.loads(args.compatibility.read_text())
    cover_gap = json.loads(args.cover_gap_report.read_text())
    roles = parse_role_list(args.roles)
    anchor = None
    if args.role_kind != "any" or roles is not None:
        anchor = load_squares(args.anchor)
        if anchor is None:
            raise SystemExit(f"could not load anchor {args.anchor}")
    cells = list(payload["cells"])
    original_count = len(cells)
    new_cells = candidate_cells(
        cover_gap,
        args.max_clusters,
        args.max_coverage,
        anchor=anchor,
        role_kind=args.role_kind,
        roles=roles,
    )
    cells.extend(new_cells)
    pairs, added_pair_count = augment_pairs(
        cells,
        original_count,
        payload.get("incompatibility_pairs", []),
    )
    result = dict(payload)
    result["cells"] = cells
    result["cell_count"] = len(cells)
    result["incompatibility_pairs"] = pairs
    result["cover_gap_cell_augmentation"] = {
        "compatibility": str(args.compatibility),
        "cover_gap_report": str(args.cover_gap_report),
        "max_clusters": args.max_clusters,
        "max_coverage": args.max_coverage,
        "anchor": str(args.anchor) if anchor is not None else None,
        "role_kind": args.role_kind,
        "roles": sorted(roles) if roles is not None else None,
        "original_cell_count": original_count,
        "added_cell_count": len(new_cells),
        "original_pair_count": len(payload.get("incompatibility_pairs", [])),
        "added_pair_count": added_pair_count,
        "final_pair_count": len(pairs),
        "added_cells": new_cells,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(result, indent=2) + "\n")
    print(
        f"wrote {args.out} cells={len(cells)} added_cells={len(new_cells)} "
        f"pairs={len(pairs)} added_pairs={added_pair_count}",
        flush=True,
    )


if __name__ == "__main__":
    main()
