#!/usr/bin/env python3
"""Check S17 cover-gap representatives against exact stress chart certificates.

This diagnostic takes the low-coverage placement representatives from the
weighted-cell outside-floor cover-gap report, substitutes each representative
for its nearest core role in the dominant near-miss anchor, normalizes to the
same structured 15-core model used by the exact stress verifiers, and tests
which signed stress charts the substituted core satisfies.

The report is not itself a packing certificate.  It separates:

* pair-chart coverage: the selected pair-axis rows in a certificate have the
  expected projection sign and are selected up to ``--axis-tolerance``;
* full-margin coverage: the same pair rows and boundary rows also have
  nonnegative selected margins up to ``--margin-tolerance``.

The first condition is the useful chart-reduction diagnostic for sampled
cover-gap representatives.  The second is what a valid packing in the chart
would need before an exact stress certificate can be applied directly.
When candidate-cell radii are available, the report also includes conservative
Lipschitz-padded robust pair-chart checks.  Those are proof-mining diagnostics,
not formal interval certificates.
"""

from __future__ import annotations

import argparse
import json
import math
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path
from typing import Any

import numpy as np

from audit_s17_adaptive_cell_pool_coverage import (
    contains,
    coverage,
    load_cells,
    load_pool,
    load_weights,
)
from report_s17_covergap_anchor_roles import cover_gap_rows, nearest_role
from report_s17_outside_floor_cover_gap import cluster_rows
from scan_s17_core_chart_membership import (
    CORE_ORDER,
    PI2,
    SIDE,
    load_squares,
    pair_axis_rows,
    structured_core,
)


DEFAULT_CERTIFICATES = [
    Path("continuity-work/certificates/s17-4p6-core-stress.json"),
    Path("continuity-work/certificates/s17-4p6-role13-adjacent-stress.json"),
    Path("continuity-work/certificates/s17-4p6-role15-adjacent-low-stress.json"),
    Path("continuity-work/certificates/s17-4p6-role15-adjacent-high-stress.json"),
]


def angle_distance(left: float, right: float) -> float:
    diff = abs(float(left - right) % PI2)
    return min(diff, PI2 - diff)


def parse_interval(values: list[Any] | None) -> tuple[Fraction, Fraction]:
    if values is None:
        return Fraction(0), Fraction(1)
    start, end = values
    return Fraction(str(start)), Fraction(str(end))


def interval_contains(interval: tuple[Fraction, Fraction], value: float, tol: float) -> bool:
    start, end = (float(part) for part in interval)
    return start - tol <= value <= end + tol


def median(values: list[float]) -> float:
    ordered = sorted(values)
    return float(ordered[len(ordered) // 2])


def load_certificate(path: Path) -> dict[str, Any]:
    payload = json.loads(path.read_text())
    interval = parse_interval(payload.get("interval"))
    return {
        "path": str(path),
        "name": path.stem,
        "interval": [str(interval[0]), str(interval[1])],
        "interval_fraction": interval,
        "support": payload["support"],
        "labels": [row["label"] for row in payload["support"]],
    }


def boundary_margin(square: np.ndarray, side: str) -> float:
    x, y, theta = (float(value) for value in square)
    radius = 0.5 * (abs(math.cos(theta)) + abs(math.sin(theta)))
    if side == "left":
        return x - radius
    if side == "right":
        return SIDE - radius - x
    if side == "bottom":
        return y - radius
    if side == "top":
        return SIDE - radius - y
    raise ValueError(side)


def label_axis_square(label: dict[str, Any]) -> int:
    side, _axis_name = str(label["axis"]).split(".")
    return int(label["i"]) if side == "L" else int(label["j"])


def row_axis_vector(core: np.ndarray, label: dict[str, Any], axis: str) -> np.ndarray:
    side, axis_name = axis.split(".")
    square = int(label["i"]) if side == "L" else int(label["j"])
    theta = float(core[square, 2])
    c = math.cos(theta)
    s = math.sin(theta)
    if axis_name == "u":
        return np.array([c, s], dtype=float)
    if axis_name == "v":
        return np.array([-s, c], dtype=float)
    raise ValueError(axis)


def same_unoriented_axis(left: np.ndarray, right: np.ndarray) -> bool:
    return min(
        float(np.linalg.norm(left - right)),
        float(np.linalg.norm(left + right)),
    ) <= 1.0e-12


def local_angle_pad(square: int, moving_slot: int, theta_radius: float) -> float:
    if square < 8:
        return 0.0
    if moving_slot < 8:
        return 0.0
    return theta_radius


def pair_row_margin_pad(
    core: np.ndarray,
    label: dict[str, Any],
    axis: str,
    moving_slot: int,
    xy_radius: float,
    theta_radius: float,
) -> float:
    i = int(label["i"])
    j = int(label["j"])
    side, _axis_name = axis.split(".")
    axis_square = i if side == "L" else j
    position_pad = math.sqrt(2.0) * xy_radius if moving_slot in (i, j) else 0.0
    delta_norm = float(np.linalg.norm(core[j, :2] - core[i, :2])) + position_pad
    selected_axis_pad = local_angle_pad(axis_square, moving_slot, theta_radius)
    projection_pad = position_pad + delta_norm * selected_axis_pad
    component_axis_pad = max(
        local_angle_pad(i, moving_slot, theta_radius),
        local_angle_pad(j, moving_slot, theta_radius),
    )
    support_pad = 2.0 * (component_axis_pad + selected_axis_pad)
    return projection_pad + support_pad


def robust_pair_metric(
    core: np.ndarray,
    label: dict[str, Any],
    selected_metric: dict[str, Any],
    moving_slot: int,
    xy_radius: float,
    theta_radius: float,
) -> dict[str, Any]:
    i = int(label["i"])
    j = int(label["j"])
    selected_axis = str(label["axis"])
    axis_square = label_axis_square(label)
    position_pad = math.sqrt(2.0) * xy_radius if moving_slot in (i, j) else 0.0
    delta_norm = float(np.linalg.norm(core[j, :2] - core[i, :2])) + position_pad
    selected_axis_pad = local_angle_pad(axis_square, moving_slot, theta_radius)
    projection_pad = position_pad + delta_norm * selected_axis_pad
    selected_margin_pad = pair_row_margin_pad(
        core, label, selected_axis, moving_slot, xy_radius, theta_radius
    )
    all_margin_pads = {
        axis: pair_row_margin_pad(core, label, axis, moving_slot, xy_radius, theta_radius)
        for axis in ("L.u", "L.v", "R.u", "R.v")
    }
    rows = pair_axis_rows(core[i], core[j])
    selected_vector = row_axis_vector(core, label, selected_axis)
    selected_margin = rows[selected_axis]["margin"]
    axis_gap_upper = 0.0
    for axis, row in rows.items():
        if same_unoriented_axis(selected_vector, row_axis_vector(core, label, axis)):
            candidate_gap = 0.0
        else:
            candidate_gap = (
                row["margin"]
                - selected_margin
                + all_margin_pads[axis]
                + selected_margin_pad
            )
        axis_gap_upper = max(axis_gap_upper, candidate_gap)
    return {
        "signed_projection_lower": selected_metric["signed_projection"] - projection_pad,
        "projection_pad": projection_pad,
        "axis_gap_upper": axis_gap_upper,
        "axis_gap_pad": axis_gap_upper - selected_metric["axis_gap"],
        "selected_margin_lower": selected_metric["selected_margin"] - selected_margin_pad,
        "selected_margin_pad": selected_margin_pad,
    }


def certificate_metrics(
    core: np.ndarray,
    certificate: dict[str, Any],
    t_value: float,
    axis_tolerance: float,
    margin_tolerance: float,
    interval_tolerance: float,
    moving_slot: int | None = None,
    xy_radius: float | None = None,
    theta_radius: float | None = None,
) -> dict[str, Any]:
    pair_metrics = []
    boundary_metrics = []
    pair_failures = []
    margin_failures = []
    robust_pair_failures = []
    robust_margin_failures = []
    robust_available = (
        moving_slot is not None
        and xy_radius is not None
        and theta_radius is not None
    )
    for row_index, label in enumerate(certificate["labels"]):
        if label["kind"] == "pair":
            i = int(label["i"])
            j = int(label["j"])
            axis = str(label["axis"])
            expected_sign = float(label["projection_sign"])
            rows = pair_axis_rows(core[i], core[j])
            selected = rows[axis]
            best_margin = max(value["margin"] for value in rows.values())
            axis_gap = best_margin - selected["margin"]
            signed_projection = selected["projection"] * expected_sign
            sign_ok = signed_projection > 0.0
            axis_ok = axis_gap <= axis_tolerance
            margin_ok = selected["margin"] >= -margin_tolerance
            metric = {
                "row": row_index,
                "label": label,
                "signed_projection": signed_projection,
                "axis_gap": axis_gap,
                "axis_slack": axis_tolerance - axis_gap,
                "selected_margin": selected["margin"],
                "best_margin": best_margin,
                "sign_ok": sign_ok,
                "axis_ok": axis_ok,
                "margin_ok": margin_ok,
            }
            if robust_available:
                robust = robust_pair_metric(
                    core,
                    label,
                    metric,
                    int(moving_slot),
                    float(xy_radius),
                    float(theta_radius),
                )
                robust["sign_ok"] = robust["signed_projection_lower"] > 0.0
                robust["axis_ok"] = robust["axis_gap_upper"] <= axis_tolerance
                robust["margin_ok"] = (
                    robust["selected_margin_lower"] >= -margin_tolerance
                )
                metric["robust"] = robust
                if not robust["sign_ok"] or not robust["axis_ok"]:
                    robust_pair_failures.append(metric)
                if not robust["margin_ok"]:
                    robust_margin_failures.append(metric)
            pair_metrics.append(metric)
            if not sign_ok or not axis_ok:
                pair_failures.append(metric)
            if not margin_ok:
                margin_failures.append(metric)
        elif label["kind"] == "boundary":
            margin = boundary_margin(core[int(label["i"])], str(label["side"]))
            margin_ok = margin >= -margin_tolerance
            metric = {
                "row": row_index,
                "label": label,
                "margin": margin,
                "margin_ok": margin_ok,
            }
            boundary_metrics.append(metric)
            if not margin_ok:
                margin_failures.append(metric)
        else:
            raise ValueError(label["kind"])

    interval_ok = interval_contains(
        certificate["interval_fraction"], t_value, interval_tolerance
    )
    pair_chart_ok = interval_ok and not pair_failures
    full_margin_ok = pair_chart_ok and not margin_failures
    robust_pair_chart_ok = (
        None if not robust_available else interval_ok and not robust_pair_failures
    )
    robust_full_margin_ok = (
        None
        if not robust_available
        else bool(robust_pair_chart_ok) and not robust_margin_failures
    )
    return {
        "certificate": certificate["path"],
        "certificate_name": certificate["name"],
        "interval": certificate["interval"],
        "support_size": len(certificate["labels"]),
        "t": t_value,
        "interval_ok": interval_ok,
        "pair_chart_ok": pair_chart_ok,
        "full_margin_ok": full_margin_ok,
        "robust_available": robust_available,
        "robust_pair_chart_ok": robust_pair_chart_ok,
        "robust_full_margin_ok": robust_full_margin_ok,
        "pair_failure_count": len(pair_failures),
        "margin_failure_count": len(margin_failures),
        "robust_pair_failure_count": len(robust_pair_failures),
        "robust_margin_failure_count": len(robust_margin_failures),
        "min_signed_projection": min(
            (metric["signed_projection"] for metric in pair_metrics), default=None
        ),
        "max_axis_gap": max((metric["axis_gap"] for metric in pair_metrics), default=None),
        "min_robust_signed_projection_lower": min(
            (
                metric["robust"]["signed_projection_lower"]
                for metric in pair_metrics
                if "robust" in metric
            ),
            default=None,
        ),
        "max_robust_axis_gap_upper": max(
            (
                metric["robust"]["axis_gap_upper"]
                for metric in pair_metrics
                if "robust" in metric
            ),
            default=None,
        ),
        "min_robust_selected_pair_margin_lower": min(
            (
                metric["robust"]["selected_margin_lower"]
                for metric in pair_metrics
                if "robust" in metric
            ),
            default=None,
        ),
        "min_selected_pair_margin": min(
            (metric["selected_margin"] for metric in pair_metrics), default=None
        ),
        "min_boundary_margin": min(
            (metric["margin"] for metric in boundary_metrics), default=None
        ),
        "pair_failures": pair_failures[:8],
        "margin_failures": margin_failures[:8],
        "robust_pair_failures": robust_pair_failures[:8],
        "robust_margin_failures": robust_margin_failures[:8],
    }


def substituted_core(row: dict[str, Any], anchor: np.ndarray) -> tuple[np.ndarray | None, dict[str, Any]]:
    role_info = nearest_role(row, anchor)
    role = int(role_info["anchor_role"])
    out = {**row, **role_info}
    if role not in CORE_ORDER:
        out["chart_tested"] = False
        return None, out

    raw_core = np.array([anchor[index] for index in CORE_ORDER], dtype=float)
    core_slot = CORE_ORDER.index(role)
    anchor_square = anchor[role]
    replacement = np.array(
        [float(row["x"]), float(row["y"]), float(row["theta"]) % PI2],
        dtype=float,
    )
    raw_core[core_slot] = replacement
    anchor_core = structured_core(
        np.array([anchor[index] for index in CORE_ORDER], dtype=float)
    )
    core = structured_core(raw_core)
    tilted_theta = float(core[8, 2])
    tilted_theta_radius = None
    if row.get("candidate_theta_radius") is not None:
        theta_radius = float(row["candidate_theta_radius"])
        tilted_angles = [float(raw_core[index, 2]) for index in range(8, 15)]
        if core_slot >= 8:
            varied_index = core_slot - 8
            low_angles = list(tilted_angles)
            high_angles = list(tilted_angles)
            low_angles[varied_index] -= theta_radius
            high_angles[varied_index] += theta_radius
            tilted_theta_radius = max(
                abs(median(low_angles) - tilted_theta),
                abs(median(high_angles) - tilted_theta),
            )
        else:
            tilted_theta_radius = 0.0
    out.update(
        {
            "chart_tested": True,
            "core_slot": core_slot,
            "t": math.tan(0.5 * tilted_theta),
            "tilted_theta": tilted_theta,
            "tilted_theta_radius": tilted_theta_radius,
            "raw_angle_delta": angle_distance(replacement[2], anchor_square[2]),
            "structured_angle_delta": angle_distance(
                core[core_slot, 2], anchor_core[core_slot, 2]
            ),
        }
    )
    return core, out


def row_with_certificate_cover(
    row: dict[str, Any],
    anchor: np.ndarray,
    certificates: list[dict[str, Any]],
    axis_tolerance: float,
    margin_tolerance: float,
    interval_tolerance: float,
) -> dict[str, Any]:
    core, out = substituted_core(row, anchor)
    if core is None:
        out.update(
            {
                "pair_chart_cover_count": 0,
                "full_margin_cover_count": 0,
                "robust_pair_chart_cover_count": 0,
                "robust_full_margin_cover_count": 0,
                "pair_chart_certificates": [],
                "full_margin_certificates": [],
                "robust_pair_chart_certificates": [],
                "robust_full_margin_certificates": [],
                "certificate_results": [],
            }
        )
        return out

    results = [
        certificate_metrics(
            core,
            certificate,
            float(out["t"]),
            axis_tolerance,
            margin_tolerance,
            interval_tolerance,
            moving_slot=int(out["core_slot"]),
            xy_radius=(
                None
                if out.get("candidate_xy_radius") is None
                else float(out["candidate_xy_radius"])
            ),
            theta_radius=(
                None
                if out.get("candidate_theta_radius") is None
                else float(out["tilted_theta_radius"])
            ),
        )
        for certificate in certificates
    ]
    pair_chart_certificates = [
        result["certificate_name"] for result in results if result["pair_chart_ok"]
    ]
    full_margin_certificates = [
        result["certificate_name"] for result in results if result["full_margin_ok"]
    ]
    robust_pair_chart_certificates = [
        result["certificate_name"] for result in results if result["robust_pair_chart_ok"]
    ]
    robust_full_margin_certificates = [
        result["certificate_name"] for result in results if result["robust_full_margin_ok"]
    ]
    robust_covers = [result for result in results if result["robust_pair_chart_ok"]]
    best_robust = None
    if robust_covers:
        best_robust = max(
            robust_covers,
            key=lambda result: (
                result["min_robust_signed_projection_lower"] or -math.inf,
                -(result["max_robust_axis_gap_upper"] or math.inf),
            ),
        )
    best_pair = min(
        results,
        key=lambda result: (
            result["pair_failure_count"],
            0 if result["interval_ok"] else 1,
            -(result["min_signed_projection"] or -math.inf),
        ),
    )
    out.update(
        {
            "pair_chart_cover_count": len(pair_chart_certificates),
            "full_margin_cover_count": len(full_margin_certificates),
            "robust_pair_chart_cover_count": len(robust_pair_chart_certificates),
            "robust_full_margin_cover_count": len(robust_full_margin_certificates),
            "pair_chart_certificates": pair_chart_certificates,
            "full_margin_certificates": full_margin_certificates,
            "robust_pair_chart_certificates": robust_pair_chart_certificates,
            "robust_full_margin_certificates": robust_full_margin_certificates,
            "best_pair_chart_certificate": best_pair["certificate_name"],
            "best_pair_chart_failure_count": best_pair["pair_failure_count"],
            "best_robust_pair_chart_certificate": (
                None if best_robust is None else best_robust["certificate_name"]
            ),
            "best_robust_min_signed_projection_lower": (
                None
                if best_robust is None
                else best_robust["min_robust_signed_projection_lower"]
            ),
            "best_robust_max_axis_gap_upper": (
                None
                if best_robust is None
                else best_robust["max_robust_axis_gap_upper"]
            ),
            "best_robust_axis_slack": (
                None
                if best_robust is None
                else axis_tolerance - best_robust["max_robust_axis_gap_upper"]
            ),
            "certificate_results": results,
        }
    )
    return out


def representative_rows(
    report: dict[str, Any], max_clusters: int, max_coverage: float
) -> list[dict[str, Any]]:
    return cover_gap_rows(report, max_clusters, max_coverage)


def cluster_member_rows(
    report: dict[str, Any], max_clusters: int, max_coverage: float
) -> list[dict[str, Any]]:
    points, weights = load_weights(Path(report["weights"]))
    cells = load_cells(
        Path(report["probe"]),
        str(report.get("choice", "near-loss")),
        float(report.get("max_loss", 0.08)),
    )
    rows = load_pool(Path(report["pool"]))
    for row in rows:
        row["coverage"] = coverage(points, weights, row)
    eligible = [
        row
        for row in rows
        if float(row["coverage"]) <= float(report.get("outside_floor", max_coverage))
    ]
    uncovered = [row for row in eligible if not any(contains(cell, row) for cell in cells)]
    uncovered.sort(key=lambda row: row["coverage"])
    clusters = cluster_rows(uncovered, float(report.get("cluster_radius", 0.12)))
    out = []
    for cluster_index, cluster in enumerate(clusters[:max_clusters]):
        cluster_rows_under_floor = [
            row for row in cluster if float(row["coverage"]) <= max_coverage
        ]
        for member_index, row in enumerate(cluster_rows_under_floor):
            out.append(
                {
                    "cluster": cluster_index,
                    "cluster_member": member_index,
                    "cluster_size": len(cluster),
                    "coverage": float(row["coverage"]),
                    "cluster_coverage_max": max(float(row["coverage"]) for row in cluster),
                    "x": float(row["x"]),
                    "y": float(row["y"]),
                    "theta": float(row["theta"]) % PI2,
                    "candidate_robust_lower": None,
                    "candidate_xy_radius": None,
                    "candidate_theta_radius": None,
                    "candidate_sampled_covered": None,
                    "source": row.get("source"),
                }
            )
    return out


def candidate_cell_corner_rows(
    report: dict[str, Any], max_clusters: int, max_coverage: float
) -> list[dict[str, Any]]:
    out = []
    for row in cover_gap_rows(report, max_clusters, max_coverage):
        cell = {
            "x": row["x"],
            "y": row["y"],
            "theta": row["theta"],
            "xy_radius": row["candidate_xy_radius"],
            "theta_radius": row["candidate_theta_radius"],
            "robust_lower": row["candidate_robust_lower"],
        }
        if cell["xy_radius"] is None or cell["theta_radius"] is None:
            continue
        corner_index = 0
        for dx in (-1.0, 1.0):
            for dy in (-1.0, 1.0):
                for dt in (-1.0, 1.0):
                    out.append(
                        {
                            **row,
                            "cell_corner": corner_index,
                            "x": float(cell["x"]) + dx * float(cell["xy_radius"]),
                            "y": float(cell["y"]) + dy * float(cell["xy_radius"]),
                            "theta": (
                                float(cell["theta"])
                                + dt * float(cell["theta_radius"])
                            )
                            % PI2,
                        }
                    )
                    corner_index += 1
    return out


def candidate_cell_subbox_rows(
    report: dict[str, Any],
    max_clusters: int,
    max_coverage: float,
    subdivisions: int,
) -> list[dict[str, Any]]:
    if subdivisions < 1:
        raise ValueError("subdivisions must be positive")
    out = []
    for row in cover_gap_rows(report, max_clusters, max_coverage):
        if row["candidate_xy_radius"] is None or row["candidate_theta_radius"] is None:
            continue
        xy_radius = float(row["candidate_xy_radius"])
        theta_radius = float(row["candidate_theta_radius"])
        sub_xy_radius = xy_radius / subdivisions
        sub_theta_radius = theta_radius / subdivisions
        subbox_index = 0
        for ix in range(subdivisions):
            dx = -xy_radius + (2 * ix + 1) * sub_xy_radius
            for iy in range(subdivisions):
                dy = -xy_radius + (2 * iy + 1) * sub_xy_radius
                for itheta in range(subdivisions):
                    dt = -theta_radius + (2 * itheta + 1) * sub_theta_radius
                    out.append(
                        {
                            **row,
                            "cell_subdivision": subdivisions,
                            "cell_subbox": subbox_index,
                            "x": float(row["x"]) + dx,
                            "y": float(row["y"]) + dy,
                            "theta": (float(row["theta"]) + dt) % PI2,
                            "candidate_xy_radius": sub_xy_radius,
                            "candidate_theta_radius": sub_theta_radius,
                        }
                    )
                    subbox_index += 1
    return out


def source_rows(
    report: dict[str, Any],
    row_source: str,
    max_clusters: int,
    max_coverage: float,
    subdivisions: int,
) -> list[dict[str, Any]]:
    if row_source == "representatives":
        return representative_rows(report, max_clusters, max_coverage)
    if row_source == "cluster-members":
        return cluster_member_rows(report, max_clusters, max_coverage)
    if row_source == "candidate-cell-corners":
        return candidate_cell_corner_rows(report, max_clusters, max_coverage)
    if row_source == "candidate-cell-subboxes":
        return candidate_cell_subbox_rows(
            report, max_clusters, max_coverage, subdivisions
        )
    raise ValueError(row_source)


def role_summary(rows: list[dict[str, Any]]) -> list[dict[str, Any]]:
    by_role: dict[int, list[dict[str, Any]]] = defaultdict(list)
    for row in rows:
        by_role[int(row["anchor_role"])].append(row)
    summary = []
    for role, role_rows in sorted(by_role.items()):
        tested = [row for row in role_rows if row["chart_tested"]]
        pair_covered = [row for row in tested if row["pair_chart_cover_count"] > 0]
        margin_covered = [row for row in tested if row["full_margin_cover_count"] > 0]
        robust_pair_covered = [
            row for row in tested if row["robust_pair_chart_cover_count"] > 0
        ]
        robust_margin_covered = [
            row for row in tested if row["robust_full_margin_cover_count"] > 0
        ]
        summary.append(
            {
                "anchor_role": role,
                "role_kind": "core" if role in CORE_ORDER else "appendage",
                "count": len(role_rows),
                "tested_count": len(tested),
                "pair_chart_covered_count": len(pair_covered),
                "full_margin_covered_count": len(margin_covered),
                "robust_pair_chart_covered_count": len(robust_pair_covered),
                "robust_full_margin_covered_count": len(robust_margin_covered),
                "coverage_range": [
                    min(row["coverage"] for row in role_rows),
                    max(row["coverage"] for row in role_rows),
                ],
                "pair_chart_certificates": dict(
                    Counter(
                        certificate
                        for row in pair_covered
                        for certificate in row["pair_chart_certificates"]
                    )
                ),
                "robust_pair_chart_certificates": dict(
                    Counter(
                        certificate
                        for row in robust_pair_covered
                        for certificate in row["robust_pair_chart_certificates"]
                    )
                ),
                "min_best_robust_signed_projection_lower": min(
                    (
                        row["best_robust_min_signed_projection_lower"]
                        for row in robust_pair_covered
                        if row["best_robust_min_signed_projection_lower"] is not None
                    ),
                    default=None,
                ),
                "min_best_robust_axis_slack": min(
                    (
                        row["best_robust_axis_slack"]
                        for row in robust_pair_covered
                        if row["best_robust_axis_slack"] is not None
                    ),
                    default=None,
                ),
            }
        )
    return summary


def robust_slack_summary(rows: list[dict[str, Any]]) -> dict[str, Any]:
    covered = [row for row in rows if row["robust_pair_chart_cover_count"] > 0]
    if not covered:
        return {
            "covered_count": 0,
            "min_best_signed_projection_lower": None,
            "min_best_axis_slack": None,
            "max_best_axis_gap_upper": None,
        }
    worst_projection = min(
        covered,
        key=lambda row: row["best_robust_min_signed_projection_lower"],
    )
    worst_axis = min(
        covered,
        key=lambda row: row["best_robust_axis_slack"],
    )
    return {
        "covered_count": len(covered),
        "min_best_signed_projection_lower": worst_projection[
            "best_robust_min_signed_projection_lower"
        ],
        "min_best_signed_projection_row": {
            "cluster": worst_projection["cluster"],
            "anchor_role": worst_projection["anchor_role"],
            "certificate": worst_projection["best_robust_pair_chart_certificate"],
        },
        "min_best_axis_slack": worst_axis["best_robust_axis_slack"],
        "max_best_axis_gap_upper": worst_axis["best_robust_max_axis_gap_upper"],
        "min_best_axis_slack_row": {
            "cluster": worst_axis["cluster"],
            "anchor_role": worst_axis["anchor_role"],
            "certificate": worst_axis["best_robust_pair_chart_certificate"],
        },
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cover_gap_report", type=Path)
    parser.add_argument(
        "--anchor",
        type=Path,
        default=Path("build/search/nonsmooth-pair-ascent-s17-iter.json"),
    )
    parser.add_argument(
        "--certificates",
        type=Path,
        nargs="*",
        default=DEFAULT_CERTIFICATES,
    )
    parser.add_argument("--max-clusters", type=int, default=40)
    parser.add_argument("--max-coverage", type=float, default=1.267)
    parser.add_argument(
        "--row-source",
        choices=[
            "representatives",
            "cluster-members",
            "candidate-cell-corners",
            "candidate-cell-subboxes",
        ],
        default="representatives",
        help=(
            "test cluster representatives, recompute every sampled member of "
            "the first clusters, test corners of each proposed candidate cell, "
            "or test a uniform subbox cover of each candidate cell"
        ),
    )
    parser.add_argument("--cell-subdivisions", type=int, default=2)
    parser.add_argument("--axis-tolerance", type=float, default=1.0e-4)
    parser.add_argument("--margin-tolerance", type=float, default=1.0e-9)
    parser.add_argument("--interval-tolerance", type=float, default=1.0e-10)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    anchor = load_squares(args.anchor)
    if anchor is None:
        raise SystemExit(f"could not load anchor {args.anchor}")
    certificates = [load_certificate(path) for path in args.certificates]
    report = json.loads(args.cover_gap_report.read_text())
    rows = [
        row_with_certificate_cover(
            row,
            anchor,
            certificates,
            args.axis_tolerance,
            args.margin_tolerance,
            args.interval_tolerance,
        )
        for row in source_rows(
            report,
            args.row_source,
            args.max_clusters,
            args.max_coverage,
            args.cell_subdivisions,
        )
    ]
    tested = [row for row in rows if row["chart_tested"]]
    untested = [row for row in rows if not row["chart_tested"]]
    pair_covered = [row for row in tested if row["pair_chart_cover_count"] > 0]
    margin_covered = [row for row in tested if row["full_margin_cover_count"] > 0]
    robust_pair_covered = [
        row for row in tested if row["robust_pair_chart_cover_count"] > 0
    ]
    robust_margin_covered = [
        row for row in tested if row["robust_full_margin_cover_count"] > 0
    ]
    uncovered = [row for row in tested if row["pair_chart_cover_count"] == 0]
    robust_uncovered = [
        row for row in tested if row["robust_pair_chart_cover_count"] == 0
    ]
    payload = {
        "kind": "s17_covergap_stress_chart_cover_report",
        "cover_gap_report": str(args.cover_gap_report),
        "anchor": str(args.anchor),
        "certificates": [certificate["path"] for certificate in certificates],
        "max_clusters": args.max_clusters,
        "max_coverage": args.max_coverage,
        "row_source": args.row_source,
        "cell_subdivisions": args.cell_subdivisions,
        "axis_tolerance": args.axis_tolerance,
        "margin_tolerance": args.margin_tolerance,
        "interval_tolerance": args.interval_tolerance,
        "row_count": len(rows),
        "chart_tested_count": len(tested),
        "chart_untested_count": len(untested),
        "pair_chart_covered_count": len(pair_covered),
        "pair_chart_uncovered_count": len(uncovered),
        "full_margin_covered_count": len(margin_covered),
        "robust_pair_chart_covered_count": len(robust_pair_covered),
        "robust_pair_chart_uncovered_count": len(robust_uncovered),
        "robust_full_margin_covered_count": len(robust_margin_covered),
        "role_kind_counts": dict(Counter(row["role_kind"] for row in rows)),
        "anchor_role_counts": dict(Counter(str(row["anchor_role"]) for row in rows)),
        "pair_chart_certificate_counts": dict(
            Counter(
                certificate
                for row in pair_covered
                for certificate in row["pair_chart_certificates"]
            )
        ),
        "robust_pair_chart_certificate_counts": dict(
            Counter(
                certificate
                for row in robust_pair_covered
                for certificate in row["robust_pair_chart_certificates"]
            )
        ),
        "robust_slack_summary": robust_slack_summary(rows),
        "uncovered_rows": [
            {
                "cluster": row["cluster"],
                "coverage": row["coverage"],
                "anchor_role": row["anchor_role"],
                "best_pair_chart_certificate": row["best_pair_chart_certificate"],
                "best_pair_chart_failure_count": row["best_pair_chart_failure_count"],
            }
            for row in uncovered
        ],
        "robust_uncovered_rows": [
            {
                "cluster": row["cluster"],
                "coverage": row["coverage"],
                "anchor_role": row["anchor_role"],
                "best_pair_chart_certificate": row["best_pair_chart_certificate"],
                "best_pair_chart_failure_count": row["best_pair_chart_failure_count"],
            }
            for row in robust_uncovered
        ],
        "untested_rows": [
            {
                "cluster": row["cluster"],
                "coverage": row["coverage"],
                "anchor_role": row["anchor_role"],
                "role_kind": row["role_kind"],
                "candidate_robust_lower": row.get("candidate_robust_lower"),
                "candidate_xy_radius": row.get("candidate_xy_radius"),
                "candidate_theta_radius": row.get("candidate_theta_radius"),
            }
            for row in untested
        ],
        "role_summary": role_summary(rows),
        "rows": rows,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(payload, indent=2) + "\n")
    print(
        f"wrote {args.out} rows={len(rows)} tested={len(tested)} "
        f"pair_chart_covered={len(pair_covered)} "
        f"robust_pair_chart_covered={len(robust_pair_covered)} "
        f"full_margin_covered={len(margin_covered)}",
        flush=True,
    )


if __name__ == "__main__":
    main()
