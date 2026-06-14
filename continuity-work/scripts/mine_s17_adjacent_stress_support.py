#!/usr/bin/env python3
"""Mine sampled stress supports for adjacent S17 selected-axis charts.

The same-support adjacent-axis probe checks whether the existing 13 certificate
rows survive after a selected-axis flip.  This broader diagnostic builds a
local selected-axis row pool from a cover-gap representative: for each core
pair it keeps the best separating side-axis rows, plus all boundary rows, then
solves sampled nonnegative stress LPs over that pool.

The output is not a certificate.  It identifies whether adjacent charts have
any plausible stress supports at sampled tilted-angle values, and which labels
show up repeatedly in those sampled supports.
"""

from __future__ import annotations

import argparse
import json
import sys
from collections import Counter
from pathlib import Path
from typing import Any

import numpy as np

REPO_ROOT = Path(__file__).resolve().parents[2]
SCRIPT_DIR = REPO_ROOT / "continuity-work" / "scripts"
sys.path.insert(0, str(SCRIPT_DIR))

from probe_s17_adjacent_axis_stress_lp import (  # noqa: E402
    adjacent_modifications,
    parse_t_samples,
    solve_stress_lp,
    structured_replacement_core,
    t_grid,
)
from scan_s17_core_chart_membership import (  # noqa: E402
    load_squares,
    pair_axis_rows,
)


SIDE = 4.6
BOUNDARY_SIDES = ("left", "right", "bottom", "top")


def sign_text(value: float) -> str:
    return "1" if value >= 0.0 else "-1"


def label_key(label: dict[str, Any]) -> str:
    return json.dumps(label, sort_keys=True, separators=(",", ":"))


def boundary_margin(square: np.ndarray, side: str) -> float:
    x, y, theta = (float(value) for value in square)
    radius = 0.5 * (abs(np.cos(theta)) + abs(np.sin(theta)))
    if side == "left":
        return x - radius
    if side == "right":
        return SIDE - radius - x
    if side == "bottom":
        return y - radius
    if side == "top":
        return SIDE - radius - y
    raise ValueError(side)


def candidate_labels_for_core(
    core: np.ndarray,
    axis_gap: float,
    include_all_boundaries: bool,
    include_certificate_labels: list[dict[str, Any]],
) -> list[dict[str, Any]]:
    labels = []
    seen = set()

    def add(label: dict[str, Any]) -> None:
        key = label_key(label)
        if key in seen:
            return
        seen.add(key)
        labels.append(label)

    for label in include_certificate_labels:
        add(dict(label))

    for i in range(len(core)):
        for j in range(i + 1, len(core)):
            rows = pair_axis_rows(core[i], core[j])
            best_margin = max(row["margin"] for row in rows.values())
            for axis, row in rows.items():
                if best_margin - float(row["margin"]) > axis_gap:
                    continue
                add(
                    {
                        "kind": "pair",
                        "i": i,
                        "j": j,
                        "axis": axis,
                        "projection_sign": sign_text(float(row["projection"])),
                    }
                )

    for i in range(len(core)):
        if include_all_boundaries:
            sides = BOUNDARY_SIDES
        else:
            side_margins = {
                side: boundary_margin(core[i], side) for side in BOUNDARY_SIDES
            }
            best_margin = min(side_margins.values())
            sides = [
                side
                for side, margin in side_margins.items()
                if margin - best_margin <= axis_gap
            ]
        for side in sides:
            add({"kind": "boundary", "i": i, "side": side})
    return labels


def summarize_samples(
    labels: list[dict[str, Any]], samples: list[dict[str, Any]], support_tol: float
) -> dict[str, Any]:
    support_counter: Counter[str] = Counter()
    label_by_key = {label_key(label): label for label in labels}
    supports = []
    for sample in samples:
        support = []
        if sample["success"]:
            for index, weight in enumerate(sample["weights"]):
                if float(weight) > support_tol:
                    key = label_key(labels[index])
                    support_counter[key] += 1
                    support.append(
                        {
                            "index": index,
                            "weight": float(weight),
                            "label": labels[index],
                        }
                    )
        supports.append(
            {
                "t": sample["t"],
                "objective": sample["objective"],
                "success": sample["success"],
                "support": support,
            }
        )
    recurring = [
        {"count": count, "label": label_by_key[key]}
        for key, count in support_counter.most_common()
    ]
    return {
        "support_union_count": len(support_counter),
        "recurring_support": recurring,
        "sample_supports": supports,
    }


def target_rows(report: dict[str, Any], clusters: set[int] | None) -> list[dict[str, Any]]:
    rows = [row for row in report.get("rows", []) if row.get("chart_ok") is False]
    if clusters is not None:
        rows = [row for row in rows if int(row["cluster"]) in clusters]
    return rows


def parse_cluster_set(text: str | None) -> set[int] | None:
    if text is None:
        return None
    return {int(part) for part in text.split(",") if part}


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
    parser.add_argument("--clusters", default=None)
    parser.add_argument("--axis-gap", type=float, default=0.0)
    parser.add_argument("--include-certificate-labels", action="store_true")
    parser.add_argument("--nearest-boundaries-only", action="store_true")
    parser.add_argument("--t-count", type=int, default=21)
    parser.add_argument("--t-samples", default=None)
    parser.add_argument("--negative-tol", type=float, default=1.0e-8)
    parser.add_argument("--support-tol", type=float, default=1.0e-9)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    anchor = load_squares(args.anchor)
    if anchor is None:
        raise SystemExit(f"could not load anchor {args.anchor}")
    report = json.loads(args.chart_report.read_text())
    certificate = json.loads(args.certificate.read_text())
    certificate_labels = (
        [row["label"] for row in certificate["support"]]
        if args.include_certificate_labels
        else []
    )
    clusters = parse_cluster_set(args.clusters)
    samples = parse_t_samples(args.t_samples) if args.t_samples else t_grid(args.t_count)
    modifications = adjacent_modifications(report, anchor)

    targets = []
    for row in target_rows(report, clusters):
        core = structured_replacement_core(row, anchor)
        labels = candidate_labels_for_core(
            core,
            args.axis_gap,
            not args.nearest_boundaries_only,
            certificate_labels,
        )
        sample_rows = [
            solve_stress_lp(labels, float(t), args.negative_tol) for t in samples
        ]
        successful = [sample for sample in sample_rows if sample["success"]]
        negative = [sample for sample in successful if sample.get("negative_ok")]
        objectives = [
            sample["objective"]
            for sample in successful
            if sample["objective"] is not None
        ]
        targets.append(
            {
                "cluster": int(row["cluster"]),
                "anchor_role": int(row["anchor_role"]),
                "coverage": float(row["coverage"]),
                "candidate_label_count": len(labels),
                "sample_count": len(sample_rows),
                "success_count": len(successful),
                "negative_count": len(negative),
                "all_success": len(successful) == len(sample_rows),
                "all_negative": len(negative) == len(sample_rows),
                "objective_range": [
                    min(objectives) if objectives else None,
                    max(objectives) if objectives else None,
                ],
                "failures": row.get("failures", []),
                "support_summary": summarize_samples(
                    labels, sample_rows, args.support_tol
                ),
            }
        )

    payload = {
        "kind": "s17_adjacent_stress_support_mining",
        "chart_report": str(args.chart_report),
        "anchor": str(args.anchor),
        "certificate": str(args.certificate),
        "clusters": None if clusters is None else sorted(clusters),
        "axis_gap": args.axis_gap,
        "include_certificate_labels": args.include_certificate_labels,
        "include_all_boundaries": not args.nearest_boundaries_only,
        "t_samples": samples,
        "negative_tol": args.negative_tol,
        "support_tol": args.support_tol,
        "modifications": modifications,
        "targets": targets,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(payload, indent=2) + "\n")
    for target in targets:
        print(
            f"cluster={target['cluster']} role={target['anchor_role']} "
            f"labels={target['candidate_label_count']} "
            f"success={target['success_count']}/{target['sample_count']} "
            f"negative={target['negative_count']}/{target['sample_count']} "
            f"objective_range={target['objective_range']} "
            f"support_union={target['support_summary']['support_union_count']}",
            flush=True,
        )


if __name__ == "__main__":
    main()
