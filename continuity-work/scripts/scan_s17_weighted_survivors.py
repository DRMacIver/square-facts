#!/usr/bin/env python3
"""Scan S17 near-misses against a weighted necessary-point candidate.

This is an exploratory bridge between the weighted unavoidable-set LP and the
local S17 stress certificate.  It does not certify a continuum statement.  It
answers a narrower diagnostic question: among saved 17-square near-misses,
which configurations have weighted coverage sum below the total point weight,
and do the best such survivors lie in the signed chart already killed by the
stress certificate?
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
    load_squares,
    row_metrics,
    structured_core,
    true_min_margin,
)


def load_weights(path: Path) -> tuple[float, float, np.ndarray, np.ndarray]:
    payload = json.loads(path.read_text())
    denominator = float(payload.get("denominator", 1.0))
    points = []
    weights = []
    for point in payload["points"]:
        points.append([float(point["x"]), float(point["y"])])
        if "w" in point:
            weights.append(float(point["w"]))
        else:
            weights.append(float(point["weight_num"]) / denominator)
    return (
        float(payload["a"]),
        float(payload["b"]),
        np.array(points, dtype=float),
        np.array(weights, dtype=float),
    )


def coverage_of(
    points: np.ndarray,
    weights: np.ndarray,
    squares: np.ndarray,
    inset: float,
    block: int = 20_000,
) -> np.ndarray:
    out = np.empty(squares.shape[0], dtype=float)
    limit = 0.5 - inset
    for start in range(0, squares.shape[0], block):
        end = min(start + block, squares.shape[0])
        chunk = squares[start:end]
        cos = np.cos(chunk[:, 2])[:, None]
        sin = np.sin(chunk[:, 2])[:, None]
        dx = points[None, :, 0] - chunk[:, None, 0]
        dy = points[None, :, 1] - chunk[:, None, 1]
        along = dx * cos + dy * sin
        across = -dx * sin + dy * cos
        inside = (np.abs(along) <= limit) & (np.abs(across) <= limit)
        out[start:end] = inside @ weights
    return out


def chart_status(
    squares: np.ndarray,
    anchor: np.ndarray | None,
    labels: list[dict[str, Any]] | None,
    axis_tolerance: float,
) -> tuple[dict[str, Any] | None, bool | None, list[dict[str, Any]]]:
    if anchor is None or labels is None:
        return None, None, []
    assignment, anchor_distance = align_to_anchor(squares, anchor)
    if any(index not in assignment for index in CORE_ORDER):
        return anchor_distance, None, []
    raw_core = np.array([squares[assignment[index]] for index in CORE_ORDER], dtype=float)
    core = structured_core(raw_core)
    failures, metrics = row_metrics(core, labels, axis_tolerance)
    return (
        anchor_distance,
        not failures,
        [
            {
                "row": row["row"],
                "label": row["label"],
                "signed_projection": row["signed_projection"],
                "axis_gap": row["axis_gap"],
            }
            for row in failures[:8]
        ],
    )


def margin_bucket(rows: list[dict[str, Any]], floor: float) -> dict[str, Any]:
    kept = [row for row in rows if row["min_margin"] >= floor]
    low_sum = [row for row in kept if row["coverage_gap"] <= 0.0]
    chart_known = [row for row in low_sum if row["chart_ok"] is not None]
    return {
        "margin_floor": floor,
        "candidate_count": len(kept),
        "low_sum_count": len(low_sum),
        "low_sum_chart_ok_count": sum(row["chart_ok"] is True for row in chart_known),
        "low_sum_chart_fail_count": sum(row["chart_ok"] is False for row in chart_known),
        "best_low_sum_margin": max((row["min_margin"] for row in low_sum), default=None),
        "best_low_sum_chart_fail_margin": max(
            (row["min_margin"] for row in low_sum if row["chart_ok"] is False),
            default=None,
        ),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path("build/search"))
    parser.add_argument(
        "--weights",
        type=Path,
        default=Path(
            "build/unavoidable/"
            "weighted-lp-4p6001-fullgrid-probe13-ipm-inset0-cover1-solve.json"
        ),
    )
    parser.add_argument(
        "--anchor", type=Path, default=Path("build/search/nonsmooth-pair-ascent-s17-iter.json")
    )
    parser.add_argument(
        "--certificate",
        type=Path,
        default=Path("continuity-work/certificates/s17-4p6-core-stress.json"),
    )
    parser.add_argument("--max-deficit", type=float, default=0.06)
    parser.add_argument("--inset", type=float, default=0.0)
    parser.add_argument("--axis-tolerance", type=float, default=1.0e-4)
    parser.add_argument("--top", type=int, default=20)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    _, _, points, weights = load_weights(args.weights)
    total_weight = float(weights.sum())
    anchor = load_squares(args.anchor) if args.anchor.exists() else None
    labels = None
    if args.certificate.exists():
        certificate = json.loads(args.certificate.read_text())
        labels = [row["label"] for row in certificate["support"]]

    rows = []
    for path in sorted(args.root.glob("*.json")):
        squares = load_squares(path)
        if squares is None:
            continue
        min_margin = true_min_margin(squares)
        if min_margin < -args.max_deficit:
            continue
        coverages = coverage_of(points, weights, squares, args.inset)
        coverage_sum = float(coverages.sum())
        anchor_distance, chart_ok, chart_failures = chart_status(
            squares, anchor, labels, args.axis_tolerance
        )
        rows.append(
            {
                "path": str(path),
                "min_margin": min_margin,
                "coverage_sum": coverage_sum,
                "coverage_gap": coverage_sum - total_weight,
                "coverage_deficit_from_17": 17.0 - coverage_sum,
                "low_coverage_count": int((coverages < 1.0).sum()),
                "low_coverage_deficit": float(np.maximum(1.0 - coverages, 0.0).sum()),
                "min_square_coverage": float(coverages.min(initial=math.inf)),
                "max_square_coverage": float(coverages.max(initial=-math.inf)),
                "anchor_distance": anchor_distance,
                "chart_ok": chart_ok,
                "chart_failures": chart_failures,
            }
        )

    low_sum = [row for row in rows if row["coverage_gap"] <= 0.0]
    low_sum_by_margin = sorted(low_sum, key=lambda row: row["min_margin"], reverse=True)
    low_sum_chart_failures = [
        row for row in low_sum_by_margin if row["chart_ok"] is False
    ]
    payload = {
        "root": str(args.root),
        "weights": str(args.weights),
        "anchor": str(args.anchor),
        "certificate": str(args.certificate),
        "max_deficit": args.max_deficit,
        "inset": args.inset,
        "axis_tolerance": args.axis_tolerance,
        "total_weight": total_weight,
        "required_deficit_for_17": 17.0 - total_weight,
        "candidate_count": len(rows),
        "low_sum_count": len(low_sum),
        "chart_known_count": sum(row["chart_ok"] is not None for row in rows),
        "chart_ok_count": sum(row["chart_ok"] is True for row in rows),
        "chart_fail_count": sum(row["chart_ok"] is False for row in rows),
        "buckets": [
            margin_bucket(rows, floor)
            for floor in (-0.015, -0.016, -0.02, -0.03, -0.06)
        ],
        "best_by_margin": sorted(rows, key=lambda row: row["min_margin"], reverse=True)[
            : args.top
        ],
        "lowest_coverage_sum": sorted(rows, key=lambda row: row["coverage_sum"])[: args.top],
        "best_low_sum_by_margin": low_sum_by_margin[: args.top],
        "best_low_sum_chart_failures": low_sum_chart_failures[: args.top],
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(payload, indent=2) + "\n")
    print(
        f"wrote {args.out} candidates={payload['candidate_count']} "
        f"low_sum={payload['low_sum_count']} "
        f"best_low_sum_margin={payload['buckets'][-1]['best_low_sum_margin']} "
        f"best_low_sum_chart_fail_margin="
        f"{payload['buckets'][-1]['best_low_sum_chart_fail_margin']}",
        flush=True,
    )


if __name__ == "__main__":
    main()
