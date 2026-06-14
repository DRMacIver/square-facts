#!/usr/bin/env python3
"""Sampled stress-LP probe for adjacent S17 core axis charts.

The exact S17 core stress certificate proves one fixed signed/selected-axis
chart.  Some cover-gap representatives remain in the same sign chamber but
flip one selected separating axis.  This diagnostic derives those adjacent
axis labels from a cover-gap chart-perturbation report and asks, at sampled
values of ``t = tan(theta / 2)``, whether a nonnegative stress on the same 13
row support can still cancel all center terms and make the weighted constant
negative.

This is proof-mining evidence only.  It tests whether adjacent charts are
plausible exact-certificate targets before doing rational-function synthesis.
"""

from __future__ import annotations

import argparse
import json
import math
import sys
from collections import defaultdict
from pathlib import Path
from typing import Any

import numpy as np
from scipy.optimize import linprog

REPO_ROOT = Path(__file__).resolve().parents[2]
SCRIPT_DIR = REPO_ROOT / "continuity-work" / "scripts"
sys.path.insert(0, str(SCRIPT_DIR))

from scan_s17_core_chart_membership import (  # noqa: E402
    CORE_ORDER,
    PI2,
    load_squares,
    pair_axis_rows,
    structured_core,
)
from verify_s17_core_stress_certificate import derived_expression  # noqa: E402


def angle_distance(left: float, right: float) -> float:
    diff = abs(float(left - right) % PI2)
    return min(diff, PI2 - diff)


def structured_replacement_core(row: dict[str, Any], anchor: np.ndarray) -> np.ndarray:
    raw_core = np.array([anchor[index] for index in CORE_ORDER], dtype=float)
    role = int(row["anchor_role"])
    if role not in CORE_ORDER:
        raise ValueError(f"anchor role {role} is not a core role")
    raw_core[CORE_ORDER.index(role)] = np.array(
        [float(row["x"]), float(row["y"]), float(row["theta"]) % PI2],
        dtype=float,
    )
    return structured_core(raw_core)


def sign_text(value: float) -> str:
    return "1" if value >= 0.0 else "-1"


def adjacent_modifications(report: dict[str, Any], anchor: np.ndarray) -> list[dict[str, Any]]:
    modifications = []
    seen = set()
    for row in report.get("rows", []):
        if row.get("chart_ok") is not False:
            continue
        core = structured_replacement_core(row, anchor)
        for failure in row.get("failures", []):
            label = failure["label"]
            if label["kind"] != "pair":
                continue
            pair_rows = pair_axis_rows(core[int(label["i"])], core[int(label["j"])])
            best_axis, best_row = max(
                pair_rows.items(), key=lambda item: item[1]["margin"]
            )
            replacement = {
                "kind": "pair",
                "i": int(label["i"]),
                "j": int(label["j"]),
                "axis": best_axis,
                "projection_sign": sign_text(best_row["projection"]),
            }
            key = (int(failure["row"]), json.dumps(replacement, sort_keys=True))
            if key in seen:
                continue
            seen.add(key)
            modifications.append(
                {
                    "source_cluster": int(row["cluster"]),
                    "source_anchor_role": int(row["anchor_role"]),
                    "support_row": int(failure["row"]),
                    "old_label": label,
                    "new_label": replacement,
                    "old_selected_margin": float(failure["selected_margin"]),
                    "new_selected_margin": float(best_row["margin"]),
                    "old_axis_gap": float(failure["axis_gap"]),
                }
            )
    return modifications


def apply_modifications(
    labels: list[dict[str, Any]], modifications: list[dict[str, Any]]
) -> list[dict[str, Any]]:
    out = [dict(label) for label in labels]
    for modification in modifications:
        out[int(modification["support_row"])] = dict(modification["new_label"])
    return out


def trig_value(triple: tuple[Any, Any, Any], t: float) -> float:
    cos_theta = (1.0 - t * t) / (1.0 + t * t)
    sin_theta = 2.0 * t / (1.0 + t * t)
    return float(triple[0]) + float(triple[1]) * cos_theta + float(triple[2]) * sin_theta


def expression_numeric_rows(labels: list[dict[str, Any]], t: float) -> tuple[np.ndarray, np.ndarray]:
    expressions = [derived_expression({"label": label}) for label in labels]
    keys = sorted(
        {
            key
            for expression in expressions
            for key in expression["terms"]
        }
    )
    matrix = np.zeros((len(keys), len(labels)), dtype=float)
    constants = np.zeros(len(labels), dtype=float)
    for col, expression in enumerate(expressions):
        constants[col] = trig_value(expression["const"], t)
        for row, key in enumerate(keys):
            if key in expression["terms"]:
                matrix[row, col] = trig_value(expression["terms"][key], t)
    return matrix, constants


def solve_stress_lp(labels: list[dict[str, Any]], t: float, tol: float) -> dict[str, Any]:
    matrix, constants = expression_numeric_rows(labels, t)
    a_eq = np.vstack([np.ones(len(labels)), matrix])
    b_eq = np.zeros(a_eq.shape[0], dtype=float)
    b_eq[0] = 1.0
    result = linprog(
        constants,
        A_eq=a_eq,
        b_eq=b_eq,
        bounds=[(0.0, None)] * len(labels),
        method="highs",
    )
    if not result.success or result.x is None:
        return {
            "t": t,
            "success": False,
            "message": result.message,
            "objective": None if result.fun is None else float(result.fun),
        }
    weights = result.x
    return {
        "t": t,
        "success": True,
        "objective": float(result.fun),
        "negative_ok": float(result.fun) < -tol,
        "support_count": int(np.count_nonzero(weights > 1.0e-9)),
        "min_weight": float(np.min(weights)),
        "max_weight": float(np.max(weights)),
        "weights": [float(value) for value in weights],
    }


def parse_t_samples(text: str) -> list[float]:
    return [float(part) for part in text.split(",") if part]


def t_grid(count: int) -> list[float]:
    if count <= 1:
        return [0.5]
    return [index / (count - 1) for index in range(count)]


def proposal_rows(
    base_labels: list[dict[str, Any]], modifications: list[dict[str, Any]]
) -> list[dict[str, Any]]:
    rows = [{"name": "base", "modifications": [], "labels": base_labels}]
    for modification in modifications:
        rows.append(
            {
                "name": f"row{modification['support_row']}-cluster{modification['source_cluster']}",
                "modifications": [modification],
                "labels": apply_modifications(base_labels, [modification]),
            }
        )
    by_row: dict[int, list[dict[str, Any]]] = defaultdict(list)
    for modification in modifications:
        by_row[int(modification["support_row"])].append(modification)
    if len(modifications) > 1:
        rows.append(
            {
                "name": "all-adjacent-failures",
                "modifications": modifications,
                "labels": apply_modifications(base_labels, modifications),
            }
        )
    for support_row, row_modifications in sorted(by_row.items()):
        if len(row_modifications) > 1:
            rows.append(
                {
                    "name": f"all-row{support_row}-failures",
                    "modifications": row_modifications,
                    "labels": apply_modifications(base_labels, row_modifications),
                }
            )
    return rows


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("chart_report", type=Path)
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
    parser.add_argument("--t-count", type=int, default=21)
    parser.add_argument("--t-samples", default=None)
    parser.add_argument("--negative-tol", type=float, default=1.0e-8)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    anchor = load_squares(args.anchor)
    if anchor is None:
        raise SystemExit(f"could not load anchor {args.anchor}")
    chart_report = json.loads(args.chart_report.read_text())
    certificate = json.loads(args.certificate.read_text())
    base_labels = [row["label"] for row in certificate["support"]]
    modifications = adjacent_modifications(chart_report, anchor)
    samples = parse_t_samples(args.t_samples) if args.t_samples else t_grid(args.t_count)
    proposals = []
    for proposal in proposal_rows(base_labels, modifications):
        sample_rows = [
            solve_stress_lp(proposal["labels"], float(t), args.negative_tol)
            for t in samples
        ]
        successful = [row for row in sample_rows if row["success"]]
        negative = [row for row in successful if row.get("negative_ok")]
        objectives = [
            row["objective"] for row in successful if row["objective"] is not None
        ]
        proposals.append(
            {
                "name": proposal["name"],
                "modifications": proposal["modifications"],
                "sample_count": len(sample_rows),
                "success_count": len(successful),
                "negative_count": len(negative),
                "all_success": len(successful) == len(sample_rows),
                "all_negative": len(negative) == len(sample_rows),
                "objective_range": [
                    min(objectives) if objectives else None,
                    max(objectives) if objectives else None,
                ],
                "worst_sample": (
                    max(
                        sample_rows,
                        key=lambda row: (
                            -1.0e100 if row["objective"] is None else row["objective"]
                        ),
                    )
                    if sample_rows
                    else None
                ),
                "samples": sample_rows,
            }
        )
    payload = {
        "kind": "s17_adjacent_axis_stress_lp_probe",
        "chart_report": str(args.chart_report),
        "anchor": str(args.anchor),
        "certificate": str(args.certificate),
        "t_samples": samples,
        "negative_tol": args.negative_tol,
        "modifications": modifications,
        "proposals": proposals,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(payload, indent=2) + "\n")
    for proposal in proposals:
        print(
            f"{proposal['name']}: success={proposal['success_count']}/{proposal['sample_count']} "
            f"negative={proposal['negative_count']}/{proposal['sample_count']} "
            f"objective_range={proposal['objective_range']}",
            flush=True,
        )


if __name__ == "__main__":
    main()
