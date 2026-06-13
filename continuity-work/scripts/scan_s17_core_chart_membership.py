#!/usr/bin/env python3
"""Scan saved S17 near-misses for the committed core-stress chart.

This is a proof-mining diagnostic.  It aligns each saved 17-square candidate
to the anchor near-miss, deletes the two appendage slots, normalizes the
remaining 15 squares to the structured core orientation model, and checks that
the 13 support rows from the committed stress certificate have the expected
projection signs and selected-axis compatibility.
"""

from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
from typing import Any

import numpy as np
from scipy.optimize import linear_sum_assignment


SIDE = 4.6
PI2 = 0.5 * math.pi
CORE_ORDER = [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
AXIS_ORIENTATION = {
    0: 0.0,
    1: 0.0,
    2: PI2,
    3: 0.0,
    4: PI2,
    5: PI2,
    6: PI2,
    7: 0.0,
}
TILTED = list(range(8, 15))


def load_squares(path: Path) -> np.ndarray | None:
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
    for value in candidates:
        if not isinstance(value, list) or len(value) != 17:
            continue
        try:
            return np.array(
                [
                    [float(row["x"]), float(row["y"]), float(row["theta"]) % PI2]
                    for row in value
                ],
                dtype=float,
            )
        except Exception:
            pass
    return None


def axes(theta: float) -> tuple[np.ndarray, np.ndarray]:
    c = math.cos(theta)
    s = math.sin(theta)
    return np.array([c, s]), np.array([-s, c])


def pair_axis_rows(left: np.ndarray, right: np.ndarray) -> dict[str, dict[str, float]]:
    lu, lv = axes(float(left[2]))
    ru, rv = axes(float(right[2]))
    delta = right[:2] - left[:2]
    rows = {}
    for name, axis in (("L.u", lu), ("L.v", lv), ("R.u", ru), ("R.v", rv)):
        projection = float(delta @ axis)
        support = 0.5 * (
            abs(float(lu @ axis))
            + abs(float(lv @ axis))
            + abs(float(ru @ axis))
            + abs(float(rv @ axis))
        )
        rows[name] = {
            "projection": projection,
            "support": support,
            "margin": abs(projection) - support,
        }
    return rows


def true_min_margin(squares: np.ndarray) -> float:
    margins = []
    for i in range(len(squares)):
        for j in range(i + 1, len(squares)):
            margins.append(
                max(row["margin"] for row in pair_axis_rows(squares[i], squares[j]).values())
            )
    for x, y, theta in squares:
        radius = 0.5 * (abs(math.cos(theta)) + abs(math.sin(theta)))
        margins.extend([x - radius, SIDE - radius - x, y - radius, SIDE - radius - y])
    return float(min(margins))


def align_to_anchor(squares: np.ndarray, anchor: np.ndarray) -> tuple[dict[int, int], dict]:
    dx = squares[:, None, 0] - anchor[None, :, 0]
    dy = squares[:, None, 1] - anchor[None, :, 1]
    da = np.abs(squares[:, None, 2] - anchor[None, :, 2])
    da = np.minimum(da, PI2 - da)
    cost = dx * dx + dy * dy + 0.04 * da * da
    row_index, col_index = linear_sum_assignment(cost)
    assigned = cost[row_index, col_index]
    return (
        {int(col): int(row) for row, col in zip(row_index, col_index)},
        {
            "rms": float(math.sqrt(float(np.mean(assigned)))),
            "max": float(math.sqrt(float(np.max(assigned, initial=0.0)))),
        },
    )


def structured_core(core: np.ndarray) -> np.ndarray:
    out = core.copy()
    for index, theta in AXIS_ORIENTATION.items():
        out[index, 2] = theta
    tilted_theta = float(np.median(out[TILTED, 2]))
    for index in TILTED:
        out[index, 2] = tilted_theta
    return out


def row_metrics(
    core: np.ndarray, labels: list[dict], axis_tolerance: float
) -> tuple[list[dict], list[dict]]:
    failures = []
    metrics = []
    for row_index, label in enumerate(labels):
        if label["kind"] != "pair":
            continue
        i = int(label["i"])
        j = int(label["j"])
        axis = str(label["axis"])
        expected_sign = float(label["projection_sign"])
        rows = pair_axis_rows(core[i], core[j])
        row = rows[axis]
        best_margin = max(value["margin"] for value in rows.values())
        axis_gap = best_margin - row["margin"]
        signed_projection = row["projection"] * expected_sign
        sign_ok = row["projection"] * expected_sign > 0.0
        axis_ok = axis_gap <= axis_tolerance
        metric = {
            "row": row_index,
            "label": label,
            "signed_projection": signed_projection,
            "axis_gap": axis_gap,
            "axis_slack": axis_tolerance - axis_gap,
            "selected_margin": row["margin"],
            "best_margin": best_margin,
        }
        metrics.append(metric)
        if not sign_ok or not axis_ok:
            failures.append(
                {
                    "row": row_index,
                    "label": label,
                    "sign_ok": sign_ok,
                    "axis_ok": axis_ok,
                    "signed_projection": signed_projection,
                    "axis_gap": axis_gap,
                    "selected_margin": row["margin"],
                    "best_margin": best_margin,
                }
            )
    return failures, metrics


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path("build/search"))
    parser.add_argument(
        "--anchor", type=Path, default=Path("build/search/nonsmooth-pair-ascent-s17-iter.json")
    )
    parser.add_argument(
        "--certificate",
        type=Path,
        default=Path("continuity-work/certificates/s17-4p6-core-stress.json"),
    )
    parser.add_argument("--max-deficit", type=float, default=0.02)
    parser.add_argument(
        "--max-anchor-rms",
        type=float,
        default=None,
        help="skip candidates whose alignment RMS distance from the anchor exceeds this value",
    )
    parser.add_argument("--axis-tolerance", type=float, default=1.0e-4)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    anchor = load_squares(args.anchor)
    if anchor is None:
        raise SystemExit(f"could not load anchor {args.anchor}")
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
        assignment, anchor_distance = align_to_anchor(squares, anchor)
        if args.max_anchor_rms is not None and anchor_distance["rms"] > args.max_anchor_rms:
            continue
        if any(index not in assignment for index in CORE_ORDER):
            continue
        raw_core = np.array([squares[assignment[index]] for index in CORE_ORDER], dtype=float)
        core = structured_core(raw_core)
        failures, metrics = row_metrics(core, labels, args.axis_tolerance)
        min_projection_metric = min(
            metrics, key=lambda row: row["signed_projection"], default=None
        )
        max_axis_gap_metric = max(metrics, key=lambda row: row["axis_gap"], default=None)
        rows.append(
            {
                "path": str(path),
                "min_margin": min_margin,
                "anchor_distance": anchor_distance,
                "chart_ok": not failures,
                "failure_count": len(failures),
                "failures": failures[:8],
                "min_signed_projection": min(
                    (row["signed_projection"] for row in metrics), default=None
                ),
                "max_axis_gap": max((row["axis_gap"] for row in metrics), default=None),
                "min_axis_slack": min((row["axis_slack"] for row in metrics), default=None),
                "min_selected_margin": min(
                    (row["selected_margin"] for row in metrics), default=None
                ),
                "min_signed_projection_metric": min_projection_metric,
                "max_axis_gap_metric": max_axis_gap_metric,
            }
        )

    rows_with_projection = [row for row in rows if row["min_signed_projection"] is not None]
    rows_with_axis_gap = [row for row in rows if row["max_axis_gap"] is not None]
    passing = sorted(
        (row for row in rows if row["chart_ok"]),
        key=lambda row: row["min_margin"],
        reverse=True,
    )
    failing = sorted(
        (row for row in rows if not row["chart_ok"]),
        key=lambda row: row["min_margin"],
        reverse=True,
    )
    payload = {
        "root": str(args.root),
        "anchor": str(args.anchor),
        "certificate": str(args.certificate),
        "max_deficit": args.max_deficit,
        "max_anchor_rms": args.max_anchor_rms,
        "axis_tolerance": args.axis_tolerance,
        "candidate_count": len(rows),
        "chart_ok_count": sum(row["chart_ok"] for row in rows),
        "chart_failure_count": sum(not row["chart_ok"] for row in rows),
        "anchor_rms_lt_0p001_count": sum(row["anchor_distance"]["rms"] < 0.001 for row in rows),
        "anchor_rms_lt_0p001_chart_ok_count": sum(
            row["anchor_distance"]["rms"] < 0.001 and row["chart_ok"] for row in rows
        ),
        "anchor_rms_lt_0p01_count": sum(row["anchor_distance"]["rms"] < 0.01 for row in rows),
        "anchor_rms_lt_0p01_chart_ok_count": sum(
            row["anchor_distance"]["rms"] < 0.01 and row["chart_ok"] for row in rows
        ),
        "min_signed_projection": min(
            (row["min_signed_projection"] for row in rows_with_projection), default=None
        ),
        "max_axis_gap": max((row["max_axis_gap"] for row in rows_with_axis_gap), default=None),
        "min_axis_slack": min(
            (row["min_axis_slack"] for row in rows_with_axis_gap), default=None
        ),
        "min_selected_margin": min(
            (row["min_selected_margin"] for row in rows_with_projection), default=None
        ),
        "worst_signed_projection_row": min(
            rows_with_projection,
            key=lambda row: row["min_signed_projection"],
            default=None,
        ),
        "worst_axis_gap_row": max(
            rows_with_axis_gap,
            key=lambda row: row["max_axis_gap"],
            default=None,
        ),
        "best_passing_margin": passing[0]["min_margin"] if passing else None,
        "best_passing": passing[:10],
        "best_failing_margin": failing[0]["min_margin"] if failing else None,
        "best_failing": failing[:10],
        "min_failure_anchor_rms": min(
            (row["anchor_distance"]["rms"] for row in failing), default=None
        ),
        "failures": failing[:20],
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(payload, indent=2) + "\n")
    print(
        f"wrote {args.out} candidates={payload['candidate_count']} "
        f"chart_ok={payload['chart_ok_count']} "
        f"chart_fail={payload['chart_failure_count']} "
        f"min_signed_projection={payload['min_signed_projection']:.6g} "
        f"max_axis_gap={payload['max_axis_gap']:.6g}",
        flush=True,
    )


if __name__ == "__main__":
    main()
