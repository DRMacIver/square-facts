#!/usr/bin/env python3
"""Audit explicit S17 cell-pair incompatibilities by padded subboxes.

The coarse adaptive-cell pair rule can miss true incompatibilities when one
cell is broad: the center overlap is negative, but not by more than the full
cell Lipschitz pad.  This diagnostic subdivides selected cell boxes and
re-applies the same conservative pair-margin-plus-pad check on each subbox.

It is still a floating diagnostic, not a formal interval certificate.  Its
purpose is to identify pair cuts that are strong enough to be replaced later by
a small rational/interval subbox proof.
"""

from __future__ import annotations

import argparse
import itertools
import json
from pathlib import Path
from typing import Any

from lp_s17_adaptive_cell_cover import compatibility_pad, pair_margin


def parse_pairs(text: str) -> list[tuple[int, int]]:
    pairs = []
    for chunk in text.split(";"):
        if not chunk.strip():
            continue
        left, right = chunk.split(",")
        pairs.append((int(left), int(right)))
    return pairs


def subcells(cell: dict[str, Any], subdivisions: int) -> list[dict[str, Any]]:
    if subdivisions <= 0:
        raise ValueError("subdivisions must be positive")
    if subdivisions == 1:
        return [dict(cell)]
    xy_radius = float(cell["xy_radius"])
    theta_radius = float(cell["theta_radius"])
    rows = []
    for ix, iy, itheta in itertools.product(range(subdivisions), repeat=3):
        row = dict(cell)
        row["xy_radius"] = xy_radius / subdivisions
        row["theta_radius"] = theta_radius / subdivisions
        row["x"] = float(cell["x"]) - xy_radius + (2 * ix + 1) * xy_radius / subdivisions
        row["y"] = float(cell["y"]) - xy_radius + (2 * iy + 1) * xy_radius / subdivisions
        row["theta"] = (
            float(cell["theta"])
            - theta_radius
            + (2 * itheta + 1) * theta_radius / subdivisions
        )
        rows.append(row)
    return rows


def compact_cell(cell: dict[str, Any]) -> dict[str, Any]:
    keys = [
        "x",
        "y",
        "theta",
        "xy_radius",
        "theta_radius",
        "robust_lower",
        "source_kind",
        "cover_gap_cluster",
        "anchor_role",
        "role_kind",
    ]
    return {key: cell[key] for key in keys if key in cell}


def audit_pair(
    cells: list[dict[str, Any]],
    left_index: int,
    right_index: int,
    left_subdivisions: int,
    right_subdivisions: int,
) -> dict[str, Any]:
    left = cells[left_index]
    right = cells[right_index]
    full_center_margin = pair_margin(left, right)
    full_pad = compatibility_pad(left, right)
    worst = None
    worst_record = None
    subbox_count = 0
    passing_count = 0
    for left_subbox_index, left_subbox in enumerate(subcells(left, left_subdivisions)):
        for right_subbox_index, right_subbox in enumerate(subcells(right, right_subdivisions)):
            margin = pair_margin(left_subbox, right_subbox)
            pad = compatibility_pad(left_subbox, right_subbox)
            value = margin + pad
            subbox_count += 1
            if value < 0.0:
                passing_count += 1
            if worst is None or value > worst:
                worst = value
                worst_record = {
                    "left_subbox": left_subbox_index,
                    "right_subbox": right_subbox_index,
                    "center_margin": margin,
                    "pad": pad,
                    "margin_plus_pad": value,
                    "left": compact_cell(left_subbox),
                    "right": compact_cell(right_subbox),
                }
    assert worst is not None
    assert worst_record is not None
    return {
        "left": left_index,
        "right": right_index,
        "left_cell": compact_cell(left),
        "right_cell": compact_cell(right),
        "full_center_margin": full_center_margin,
        "full_pad": full_pad,
        "full_margin_plus_pad": full_center_margin + full_pad,
        "left_subdivisions": left_subdivisions,
        "right_subdivisions": right_subdivisions,
        "subbox_count": subbox_count,
        "passing_subbox_count": passing_count,
        "all_subboxes_padded_incompatible": passing_count == subbox_count,
        "worst_subbox": worst_record,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compatibility", type=Path)
    parser.add_argument(
        "--pairs",
        required=True,
        help="semicolon-separated cell index pairs, e.g. '39,613;38,613'",
    )
    parser.add_argument("--left-subdivisions", type=int, default=2)
    parser.add_argument("--right-subdivisions", type=int, default=1)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    payload = json.loads(args.compatibility.read_text())
    cells = payload["cells"]
    pairs = parse_pairs(args.pairs)
    rows = [
        audit_pair(
            cells,
            left,
            right,
            args.left_subdivisions,
            args.right_subdivisions,
        )
        for left, right in pairs
    ]
    passing = [row for row in rows if row["all_subboxes_padded_incompatible"]]
    worst_value = max(row["worst_subbox"]["margin_plus_pad"] for row in rows)
    result = {
        "compatibility": str(args.compatibility),
        "pairs": [[left, right] for left, right in pairs],
        "left_subdivisions": args.left_subdivisions,
        "right_subdivisions": args.right_subdivisions,
        "pair_count": len(rows),
        "passing_pair_count": len(passing),
        "all_pairs_padded_incompatible": len(passing) == len(rows),
        "worst_margin_plus_pad": worst_value,
        "rows": rows,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(result, indent=2) + "\n")
    print(
        f"wrote {args.out} passing={len(passing)}/{len(rows)} "
        f"worst_margin_plus_pad={worst_value:.12g}",
        flush=True,
    )


if __name__ == "__main__":
    main()
