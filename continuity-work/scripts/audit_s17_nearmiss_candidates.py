#!/usr/bin/env python3
"""Audit saved S17 contained-packing candidates and near-misses.

This scans JSON artifacts for 17 square placements, computes pair-separation
and containment margins in a target square, and reports the smallest axis-
aligned square side required by each placement after translation.

The output is a search-state diagnostic, not a certificate.
"""

from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
from typing import Any

import numpy as np

from scan_s17_core_chart_membership import (
    CORE_ORDER,
    align_to_anchor,
    load_squares as load_anchor_squares,
    row_metrics,
    structured_core,
)


PI2 = 0.5 * math.pi


def load_squares(path: Path, count: int) -> tuple[np.ndarray, dict[str, Any]] | None:
    try:
        payload = json.loads(path.read_text())
    except Exception:
        return None
    candidates: list[Any] = []
    if isinstance(payload, dict):
        candidates.extend([payload.get("squares"), payload.get("best_squares")])
        candidate = payload.get("candidate")
        if isinstance(candidate, dict):
            candidates.append(candidate.get("squares"))
    elif isinstance(payload, list):
        candidates.append(payload)
    for value in candidates:
        if not isinstance(value, list) or len(value) != count:
            continue
        try:
            squares = np.array(
                [
                    [float(row["x"]), float(row["y"]), float(row["theta"]) % PI2]
                    for row in value
                ],
                dtype=float,
            )
        except Exception:
            continue
        metadata = payload if isinstance(payload, dict) else {}
        return squares, metadata
    return None


def axes(theta: float) -> tuple[np.ndarray, np.ndarray]:
    c = math.cos(theta)
    s = math.sin(theta)
    return np.array([c, s]), np.array([-s, c])


def pair_margin(left: np.ndarray, right: np.ndarray) -> float:
    lu, lv = axes(float(left[2]))
    ru, rv = axes(float(right[2]))
    delta = right[:2] - left[:2]
    margins = []
    for axis in (lu, lv, ru, rv):
        distance = abs(float(delta @ axis))
        support = 0.5 * (
            abs(float(lu @ axis))
            + abs(float(lv @ axis))
            + abs(float(ru @ axis))
            + abs(float(rv @ axis))
        )
        margins.append(distance - support)
    return max(margins)


def half_extent(theta: float) -> float:
    return 0.5 * (abs(math.cos(theta)) + abs(math.sin(theta)))


def required_side(squares: np.ndarray) -> float:
    x_low = math.inf
    x_high = -math.inf
    y_low = math.inf
    y_high = -math.inf
    for x, y, theta in squares:
        radius = half_extent(float(theta))
        x_low = min(x_low, float(x) - radius)
        x_high = max(x_high, float(x) + radius)
        y_low = min(y_low, float(y) - radius)
        y_high = max(y_high, float(y) + radius)
    return max(x_high - x_low, y_high - y_low)


def containment_margin(squares: np.ndarray, side: float) -> float:
    margins = []
    for x, y, theta in squares:
        radius = half_extent(float(theta))
        margins.extend([float(x) - radius, side - (float(x) + radius)])
        margins.extend([float(y) - radius, side - (float(y) + radius)])
    return min(margins)


def min_pair_margin(squares: np.ndarray) -> float:
    return min(
        pair_margin(squares[i], squares[j])
        for i in range(len(squares))
        for j in range(i + 1, len(squares))
    )


def candidate_rows(
    paths: list[Path],
    count: int,
    side: float,
    anchor: np.ndarray | None,
    chart_labels: list[dict[str, Any]] | None,
    axis_tolerance: float,
) -> list[dict[str, Any]]:
    rows = []
    for path in paths:
        loaded = load_squares(path, count)
        if loaded is None:
            continue
        squares, metadata = loaded
        pair = min_pair_margin(squares)
        containment = containment_margin(squares, side)
        needed = required_side(squares)
        row = {
            "path": str(path),
            "source": metadata.get("source"),
            "declared_valid": metadata.get("valid"),
            "declared_a": metadata.get("a"),
            "declared_b": metadata.get("b"),
            "min_pair_margin": pair,
            "min_containment_margin": containment,
            "max_violation_at_side": max(0.0, -pair, -containment),
            "required_square_side_after_translation": needed,
            "valid_at_side": pair >= -1.0e-9 and containment >= -1.0e-9,
        }
        if anchor is not None:
            assignment, anchor_distance = align_to_anchor(squares, anchor)
            row["anchor_distance"] = anchor_distance
            if chart_labels is not None and all(index in assignment for index in CORE_ORDER):
                raw_core = np.array(
                    [squares[assignment[index]] for index in CORE_ORDER],
                    dtype=float,
                )
                core = structured_core(raw_core)
                failures, metrics = row_metrics(core, chart_labels, axis_tolerance)
                row["chart_ok"] = not failures
                row["chart_failure_count"] = len(failures)
                row["min_signed_projection"] = min(
                    (metric["signed_projection"] for metric in metrics),
                    default=None,
                )
                row["max_axis_gap"] = max(
                    (metric["axis_gap"] for metric in metrics),
                    default=None,
                )
        rows.append(row)
    return rows


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", action="append", type=Path, default=[])
    parser.add_argument("--count", type=int, default=17)
    parser.add_argument("--side", type=float, default=4.6)
    parser.add_argument("--top", type=int, default=30)
    parser.add_argument("--pair-tol", type=float, default=1.0e-9)
    parser.add_argument(
        "--anchor",
        type=Path,
        default=Path("build/search/nonsmooth-pair-ascent-s17-iter.json"),
    )
    parser.add_argument(
        "--certificate",
        type=Path,
        default=Path("continuity-work/certificates/s17-4p6-core-stress.json"),
    )
    parser.add_argument("--axis-tolerance", type=float, default=1.0e-4)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    anchor = load_anchor_squares(args.anchor) if args.anchor.exists() else None
    chart_labels = None
    if args.certificate.exists():
        certificate = json.loads(args.certificate.read_text())
        chart_labels = [row["label"] for row in certificate["support"]]

    roots = args.root or [Path("build/search")]
    paths = []
    for root in roots:
        if root.is_file():
            paths.append(root)
        elif root.exists():
            paths.extend(sorted(root.rglob("*.json")))
    rows = candidate_rows(
        paths,
        args.count,
        args.side,
        anchor,
        chart_labels,
        args.axis_tolerance,
    )
    by_required_side = sorted(
        rows,
        key=lambda row: (
            row["required_square_side_after_translation"],
            row["max_violation_at_side"],
            row["path"],
        ),
    )
    by_violation = sorted(
        rows,
        key=lambda row: (
            row["max_violation_at_side"],
            row["required_square_side_after_translation"],
            row["path"],
        ),
    )
    valid = [row for row in rows if row["valid_at_side"]]
    nonoverlapping = [
        row for row in rows if row["min_pair_margin"] >= -args.pair_tol
    ]
    nonoverlapping_by_required_side = sorted(
        nonoverlapping,
        key=lambda row: (
            row["required_square_side_after_translation"],
            row["max_violation_at_side"],
            row["path"],
        ),
    )
    payload = {
        "kind": "s17_nearmiss_candidate_audit",
        "roots": [str(root) for root in roots],
        "count": args.count,
        "side": args.side,
        "anchor": None if anchor is None else str(args.anchor),
        "certificate": None if chart_labels is None else str(args.certificate),
        "axis_tolerance": args.axis_tolerance,
        "candidate_count": len(rows),
        "valid_at_side_count": len(valid),
        "nonoverlapping_count": len(nonoverlapping),
        "anchor_rms_lt_0p01_count": sum(
            row.get("anchor_distance", {}).get("rms", math.inf) < 0.01
            for row in rows
        ),
        "anchor_rms_lt_0p01_chart_ok_count": sum(
            row.get("anchor_distance", {}).get("rms", math.inf) < 0.01
            and row.get("chart_ok") is True
            for row in rows
        ),
        "chart_ok_count": sum(row.get("chart_ok") is True for row in rows),
        "chart_failure_count": sum(row.get("chart_ok") is False for row in rows),
        "best_required_side": by_required_side[: args.top],
        "best_nonoverlapping_required_side": nonoverlapping_by_required_side[
            : args.top
        ],
        "best_at_target_side": by_violation[: args.top],
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(payload, indent=2) + "\n")
    best_side = (
        nonoverlapping_by_required_side[0]["required_square_side_after_translation"]
        if nonoverlapping_by_required_side
        else None
    )
    best_violation = by_violation[0]["max_violation_at_side"] if rows else None
    print(
        f"wrote {args.out} candidates={len(rows)} valid_at_side={len(valid)} "
        f"best_nonoverlap_side={best_side} best_violation={best_violation}",
        flush=True,
    )


if __name__ == "__main__":
    main()
