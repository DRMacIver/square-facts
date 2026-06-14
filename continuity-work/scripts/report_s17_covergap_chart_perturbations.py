#!/usr/bin/env python3
"""Test S17 cover-gap representatives against the core stress chart.

The weighted-cell cover-gap audit produces single-square placements, not full
17-square candidates.  This diagnostic maps each uncovered representative to
the nearest role in the dominant near-miss anchor, substitutes it into the
corresponding 15-core slot, normalizes the core orientation model used by the
stress-certificate scan, and checks the certificate's selected pair rows.

This is not a certificate.  It asks whether the uncovered weighted-cell holes
look like perturbations that remain inside the already certified signed chart,
or whether they sit outside that chart and require a separate reduction.
"""

from __future__ import annotations

import argparse
import json
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any

import numpy as np

from report_s17_covergap_anchor_roles import cover_gap_rows, nearest_role
from scan_s17_core_chart_membership import (
    CORE_ORDER,
    PI2,
    load_squares,
    row_metrics,
    structured_core,
)


def angle_distance(left: float, right: float) -> float:
    diff = abs(float(left - right) % PI2)
    return min(diff, PI2 - diff)


def load_labels(path: Path) -> list[dict[str, Any]]:
    certificate = json.loads(path.read_text())
    return [row["label"] for row in certificate["support"]]


def perturbation_row(
    row: dict[str, Any],
    anchor: np.ndarray,
    labels: list[dict[str, Any]],
    axis_tolerance: float,
) -> dict[str, Any]:
    role_info = nearest_role(row, anchor)
    out = {**row, **role_info}
    role = int(role_info["anchor_role"])
    if role not in CORE_ORDER:
        out.update(
            {
                "chart_tested": False,
                "chart_ok": None,
                "failure_count": None,
                "failures": [],
            }
        )
        return out

    raw_core = np.array([anchor[index] for index in CORE_ORDER], dtype=float)
    core_slot = CORE_ORDER.index(role)
    anchor_square = anchor[role]
    replacement = np.array(
        [float(row["x"]), float(row["y"]), float(row["theta"]) % PI2],
        dtype=float,
    )
    raw_angle_delta = angle_distance(replacement[2], anchor_square[2])
    raw_core[core_slot] = replacement
    anchor_core = structured_core(
        np.array([anchor[index] for index in CORE_ORDER], dtype=float)
    )
    core = structured_core(raw_core)
    structured_replacement = core[core_slot]
    structured_angle_delta = angle_distance(
        structured_replacement[2], anchor_core[core_slot, 2]
    )
    failures, metrics = row_metrics(core, labels, axis_tolerance)
    min_projection_metric = min(
        metrics, key=lambda metric: metric["signed_projection"], default=None
    )
    max_axis_gap_metric = max(metrics, key=lambda metric: metric["axis_gap"], default=None)
    out.update(
        {
            "chart_tested": True,
            "core_slot": core_slot,
            "chart_ok": not failures,
            "failure_count": len(failures),
            "failures": failures[:8],
            "min_signed_projection": min(
                (metric["signed_projection"] for metric in metrics), default=None
            ),
            "max_axis_gap": max((metric["axis_gap"] for metric in metrics), default=None),
            "min_axis_slack": min(
                (metric["axis_slack"] for metric in metrics), default=None
            ),
            "min_selected_margin": min(
                (metric["selected_margin"] for metric in metrics), default=None
            ),
            "min_signed_projection_metric": min_projection_metric,
            "max_axis_gap_metric": max_axis_gap_metric,
            "raw_angle_delta": raw_angle_delta,
            "structured_angle_delta": structured_angle_delta,
        }
    )
    return out


def role_summary(rows: list[dict[str, Any]]) -> list[dict[str, Any]]:
    by_role: dict[int, list[dict[str, Any]]] = defaultdict(list)
    for row in rows:
        by_role[int(row["anchor_role"])].append(row)
    summary = []
    for role, role_rows in sorted(by_role.items()):
        tested = [row for row in role_rows if row["chart_tested"]]
        passing = [row for row in tested if row["chart_ok"]]
        failing = [row for row in tested if not row["chart_ok"]]
        summary.append(
            {
                "anchor_role": role,
                "role_kind": "core" if role in CORE_ORDER else "appendage",
                "count": len(role_rows),
                "tested_count": len(tested),
                "chart_ok_count": len(passing),
                "chart_failure_count": len(failing),
                "coverage_range": [
                    min(row["coverage"] for row in role_rows),
                    max(row["coverage"] for row in role_rows),
                ],
                "min_signed_projection": min(
                    (
                        row["min_signed_projection"]
                        for row in tested
                        if row["min_signed_projection"] is not None
                    ),
                    default=None,
                ),
                "max_axis_gap": max(
                    (
                        row["max_axis_gap"]
                        for row in tested
                        if row["max_axis_gap"] is not None
                    ),
                    default=None,
                ),
                "failure_rows": dict(
                    Counter(
                        str(failure["row"])
                        for row in failing
                        for failure in row["failures"]
                    )
                ),
            }
        )
    return summary


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cover_gap_report", type=Path)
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
    parser.add_argument("--max-clusters", type=int, default=40)
    parser.add_argument("--max-coverage", type=float, default=1.267)
    parser.add_argument("--axis-tolerance", type=float, default=1.0e-4)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    anchor = load_squares(args.anchor)
    if anchor is None:
        raise SystemExit(f"could not load anchor {args.anchor}")
    labels = load_labels(args.certificate)
    report = json.loads(args.cover_gap_report.read_text())
    rows = [
        perturbation_row(row, anchor, labels, args.axis_tolerance)
        for row in cover_gap_rows(report, args.max_clusters, args.max_coverage)
    ]
    tested = [row for row in rows if row["chart_tested"]]
    passing = [row for row in tested if row["chart_ok"]]
    failing = [row for row in tested if not row["chart_ok"]]
    payload = {
        "kind": "s17_covergap_chart_perturbation_report",
        "cover_gap_report": str(args.cover_gap_report),
        "anchor": str(args.anchor),
        "certificate": str(args.certificate),
        "max_clusters": args.max_clusters,
        "max_coverage": args.max_coverage,
        "axis_tolerance": args.axis_tolerance,
        "row_count": len(rows),
        "role_kind_counts": dict(Counter(row["role_kind"] for row in rows)),
        "anchor_role_counts": dict(Counter(str(row["anchor_role"]) for row in rows)),
        "chart_tested_count": len(tested),
        "chart_ok_count": len(passing),
        "chart_failure_count": len(failing),
        "failure_rows": dict(
            Counter(
                str(failure["row"])
                for row in failing
                for failure in row["failures"]
            )
        ),
        "min_signed_projection": min(
            (
                row["min_signed_projection"]
                for row in tested
                if row["min_signed_projection"] is not None
            ),
            default=None,
        ),
        "max_axis_gap": max(
            (
                row["max_axis_gap"]
                for row in tested
                if row["max_axis_gap"] is not None
            ),
            default=None,
        ),
        "role_summary": role_summary(rows),
        "rows": rows,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(payload, indent=2) + "\n")
    print(
        f"wrote {args.out} rows={len(rows)} tested={len(tested)} "
        f"ok={len(passing)} failures={len(failing)}",
        flush=True,
    )


if __name__ == "__main__":
    main()
