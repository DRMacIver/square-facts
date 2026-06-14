#!/usr/bin/env python3
"""Reduce sampled adjacent S17 stress supports to smaller row sets.

``mine_s17_adjacent_stress_support.py`` records the union of labels that occur
in sampled LP optima for adjacent selected-axis charts.  This diagnostic tries
to shrink those unions into compact certificate targets by:

1. testing prefixes of the recurring-label order;
2. greedily deleting labels from the first feasible prefix, keeping deletions
   that preserve feasible negative sampled stresses.

This remains numerical proof-mining.  The output is a small list of labels that
is a better target for exact rational stress synthesis.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[2]
SCRIPT_DIR = REPO_ROOT / "continuity-work" / "scripts"
sys.path.insert(0, str(SCRIPT_DIR))

from probe_s17_adjacent_axis_stress_lp import (  # noqa: E402
    solve_stress_lp,
    t_grid,
)


def label_key(label: dict[str, Any]) -> str:
    return json.dumps(label, sort_keys=True, separators=(",", ":"))


def unique_labels(labels: list[dict[str, Any]]) -> list[dict[str, Any]]:
    seen = set()
    out = []
    for label in labels:
        key = label_key(label)
        if key in seen:
            continue
        seen.add(key)
        out.append(label)
    return out


def solve_summary(
    labels: list[dict[str, Any]], t_samples: list[float], negative_tol: float
) -> dict[str, Any]:
    samples = [solve_stress_lp(labels, float(t), negative_tol) for t in t_samples]
    successful = [sample for sample in samples if sample["success"]]
    negative = [sample for sample in successful if sample.get("negative_ok")]
    objectives = [
        sample["objective"] for sample in successful if sample["objective"] is not None
    ]
    return {
        "label_count": len(labels),
        "sample_count": len(samples),
        "success_count": len(successful),
        "negative_count": len(negative),
        "all_success": len(successful) == len(samples),
        "all_negative": len(negative) == len(samples),
        "objective_range": [
            min(objectives) if objectives else None,
            max(objectives) if objectives else None,
        ],
        "worst_sample": (
            max(
                samples,
                key=lambda sample: (
                    -1.0e100 if sample["objective"] is None else sample["objective"]
                ),
            )
            if samples
            else None
        ),
    }


def first_working_prefix(
    labels: list[dict[str, Any]],
    t_samples: list[float],
    negative_tol: float,
    min_size: int,
) -> dict[str, Any] | None:
    for size in range(max(1, min_size), len(labels) + 1):
        prefix = labels[:size]
        summary = solve_summary(prefix, t_samples, negative_tol)
        if summary["all_negative"]:
            return {"size": size, "labels": prefix, "summary": summary}
    return None


def greedy_prune(
    labels: list[dict[str, Any]],
    t_samples: list[float],
    negative_tol: float,
) -> dict[str, Any]:
    kept = list(labels)
    removed = []
    changed = True
    while changed:
        changed = False
        # Low-recurring labels are at the end, so try removing those first.
        for index in reversed(range(len(kept))):
            trial = kept[:index] + kept[index + 1 :]
            if not trial:
                continue
            summary = solve_summary(trial, t_samples, negative_tol)
            if summary["all_negative"]:
                removed.append(kept[index])
                kept = trial
                changed = True
                break
    return {
        "labels": kept,
        "removed": removed,
        "summary": solve_summary(kept, t_samples, negative_tol),
    }


def recurring_labels(target: dict[str, Any]) -> list[dict[str, Any]]:
    return unique_labels(
        [row["label"] for row in target["support_summary"]["recurring_support"]]
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("support_mining_report", type=Path)
    parser.add_argument("--test-t-count", type=int, default=None)
    parser.add_argument("--min-prefix-size", type=int, default=1)
    parser.add_argument("--negative-tol", type=float, default=None)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    report = json.loads(args.support_mining_report.read_text())
    t_samples = (
        t_grid(args.test_t_count)
        if args.test_t_count is not None
        else [float(value) for value in report["t_samples"]]
    )
    negative_tol = (
        float(args.negative_tol)
        if args.negative_tol is not None
        else float(report.get("negative_tol", 1.0e-8))
    )
    targets = []
    for target in report["targets"]:
        labels = recurring_labels(target)
        union_summary = solve_summary(labels, t_samples, negative_tol)
        prefix = first_working_prefix(
            labels, t_samples, negative_tol, args.min_prefix_size
        )
        pruned = None
        if prefix is not None:
            pruned = greedy_prune(prefix["labels"], t_samples, negative_tol)
        targets.append(
            {
                "cluster": target["cluster"],
                "anchor_role": target["anchor_role"],
                "coverage": target["coverage"],
                "recurring_label_count": len(labels),
                "union_summary": union_summary,
                "first_working_prefix": prefix,
                "greedy_pruned": pruned,
            }
        )
    payload = {
        "kind": "s17_adjacent_stress_support_reduction",
        "support_mining_report": str(args.support_mining_report),
        "source_t_count": len(report["t_samples"]),
        "test_t_count": len(t_samples),
        "negative_tol": negative_tol,
        "targets": targets,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(payload, indent=2) + "\n")
    for target in targets:
        prefix = target["first_working_prefix"]
        pruned = target["greedy_pruned"]
        print(
            f"cluster={target['cluster']} role={target['anchor_role']} "
            f"union={target['recurring_label_count']} "
            f"union_negative={target['union_summary']['negative_count']}/"
            f"{target['union_summary']['sample_count']} "
            f"prefix={None if prefix is None else prefix['size']} "
            f"pruned={None if pruned is None else pruned['summary']['label_count']} "
            f"pruned_obj={None if pruned is None else pruned['summary']['objective_range']}",
            flush=True,
        )


if __name__ == "__main__":
    main()
