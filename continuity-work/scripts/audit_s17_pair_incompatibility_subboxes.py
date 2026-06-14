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
import math
from pathlib import Path
from typing import Any

from lp_s17_adaptive_cell_cover import compatibility_pad, pair_margin


OUTWARD_EPS = 1.0e-15


class Interval:
    def __init__(self, lo: float, hi: float):
        if lo > hi:
            raise ValueError((lo, hi))
        self.lo = float(lo) - OUTWARD_EPS
        self.hi = float(hi) + OUTWARD_EPS

    def __add__(self, other: "Interval") -> "Interval":
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other: "Interval") -> "Interval":
        return Interval(self.lo - other.hi, self.hi - other.lo)

    def __mul__(self, other: "Interval") -> "Interval":
        values = (
            self.lo * other.lo,
            self.lo * other.hi,
            self.hi * other.lo,
            self.hi * other.hi,
        )
        return Interval(min(values), max(values))

    def scale(self, value: float) -> "Interval":
        if value >= 0:
            return Interval(value * self.lo, value * self.hi)
        return Interval(value * self.hi, value * self.lo)

    def to_list(self) -> list[float]:
        return [self.lo, self.hi]


def interval_from_center_radius(center: float, radius: float) -> Interval:
    return Interval(center - radius, center + radius)


def trig_range(theta: Interval, fn: str) -> Interval:
    if fn == "sin":
        func = math.sin
        critical_offset = math.pi / 2.0
    elif fn == "cos":
        func = math.cos
        critical_offset = 0.0
    else:
        raise ValueError(fn)
    values = [func(theta.lo), func(theta.hi)]
    start = math.ceil((theta.lo - critical_offset) / math.pi)
    end = math.floor((theta.hi - critical_offset) / math.pi)
    for k in range(start, end + 1):
        point = critical_offset + k * math.pi
        if theta.lo <= point <= theta.hi:
            values.append(func(point))
    return Interval(min(values), max(values))


def abs_upper(value: Interval) -> float:
    return max(abs(value.lo), abs(value.hi)) + OUTWARD_EPS


def abs_lower(value: Interval) -> float:
    if value.lo <= 0.0 <= value.hi:
        return 0.0
    return max(0.0, min(abs(value.lo), abs(value.hi)) - OUTWARD_EPS)


def support_lower(square_theta: Interval, axis_theta: Interval, same_square: bool) -> float:
    if same_square:
        return 0.5
    delta = square_theta - axis_theta
    lower = 0.5 * (
        abs_lower(trig_range(delta, "cos")) + abs_lower(trig_range(delta, "sin"))
    )
    return max(0.0, lower - OUTWARD_EPS)


def interval_cell(cell: dict[str, Any]) -> dict[str, Interval]:
    return {
        "x": interval_from_center_radius(float(cell["x"]), float(cell["xy_radius"])),
        "y": interval_from_center_radius(float(cell["y"]), float(cell["xy_radius"])),
        "theta": interval_from_center_radius(
            float(cell["theta"]), float(cell["theta_radius"])
        ),
    }


def axis_interval(theta: Interval, perpendicular: bool) -> Interval:
    if not perpendicular:
        return theta
    return theta + Interval(math.pi / 2.0, math.pi / 2.0)


def interval_axis_margin_upper(
    left: dict[str, Interval],
    right: dict[str, Interval],
    axis_owner: str,
    perpendicular: bool,
) -> dict[str, Any]:
    axis_theta = axis_interval(
        left["theta"] if axis_owner == "left" else right["theta"],
        perpendicular,
    )
    axis_cos = trig_range(axis_theta, "cos")
    axis_sin = trig_range(axis_theta, "sin")
    dx = right["x"] - left["x"]
    dy = right["y"] - left["y"]
    projection = dx * axis_cos + dy * axis_sin
    distance_upper = abs_upper(projection)
    left_support_lower = support_lower(
        left["theta"], axis_theta, same_square=axis_owner == "left"
    )
    right_support_lower = support_lower(
        right["theta"], axis_theta, same_square=axis_owner == "right"
    )
    margin_upper = distance_upper - left_support_lower - right_support_lower
    return {
        "axis_owner": axis_owner,
        "perpendicular": perpendicular,
        "axis_theta": axis_theta.to_list(),
        "projection": projection.to_list(),
        "distance_upper": distance_upper,
        "left_support_lower": left_support_lower,
        "right_support_lower": right_support_lower,
        "margin_upper": margin_upper,
    }


def interval_pair_audit(left: dict[str, Any], right: dict[str, Any]) -> dict[str, Any]:
    left_interval = interval_cell(left)
    right_interval = interval_cell(right)
    axes = [
        interval_axis_margin_upper(left_interval, right_interval, "left", False),
        interval_axis_margin_upper(left_interval, right_interval, "left", True),
        interval_axis_margin_upper(left_interval, right_interval, "right", False),
        interval_axis_margin_upper(left_interval, right_interval, "right", True),
    ]
    worst = max(axis["margin_upper"] for axis in axes)
    return {
        "all_axis_margin_uppers_negative": worst < 0.0,
        "worst_axis_margin_upper": worst,
        "axes": axes,
    }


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
    worst_interval = None
    interval_passing_count = 0
    subbox_count = 0
    passing_count = 0
    for left_subbox_index, left_subbox in enumerate(subcells(left, left_subdivisions)):
        for right_subbox_index, right_subbox in enumerate(subcells(right, right_subdivisions)):
            margin = pair_margin(left_subbox, right_subbox)
            pad = compatibility_pad(left_subbox, right_subbox)
            value = margin + pad
            interval_check = interval_pair_audit(left_subbox, right_subbox)
            subbox_count += 1
            if value < 0.0:
                passing_count += 1
            if interval_check["all_axis_margin_uppers_negative"]:
                interval_passing_count += 1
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
            if (
                worst_interval is None
                or interval_check["worst_axis_margin_upper"]
                > worst_interval["worst_axis_margin_upper"]
            ):
                worst_interval = {
                    "left_subbox": left_subbox_index,
                    "right_subbox": right_subbox_index,
                    **interval_check,
                }
    assert worst is not None
    assert worst_record is not None
    assert worst_interval is not None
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
        "interval_passing_subbox_count": interval_passing_count,
        "all_subboxes_interval_incompatible": interval_passing_count == subbox_count,
        "worst_interval_subbox": worst_interval,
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
    interval_passing = [
        row for row in rows if row["all_subboxes_interval_incompatible"]
    ]
    worst_value = max(row["worst_subbox"]["margin_plus_pad"] for row in rows)
    worst_interval_value = max(
        row["worst_interval_subbox"]["worst_axis_margin_upper"] for row in rows
    )
    result = {
        "compatibility": str(args.compatibility),
        "pairs": [[left, right] for left, right in pairs],
        "left_subdivisions": args.left_subdivisions,
        "right_subdivisions": args.right_subdivisions,
        "pair_count": len(rows),
        "passing_pair_count": len(passing),
        "all_pairs_padded_incompatible": len(passing) == len(rows),
        "worst_margin_plus_pad": worst_value,
        "interval_passing_pair_count": len(interval_passing),
        "all_pairs_interval_incompatible": len(interval_passing) == len(rows),
        "worst_interval_axis_margin_upper": worst_interval_value,
        "rows": rows,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(result, indent=2) + "\n")
    print(
        f"wrote {args.out} passing={len(passing)}/{len(rows)} "
        f"worst_margin_plus_pad={worst_value:.12g} "
        f"interval_passing={len(interval_passing)}/{len(rows)} "
        f"worst_interval_axis_margin_upper={worst_interval_value:.12g}",
        flush=True,
    )


if __name__ == "__main__":
    main()
