#!/usr/bin/env python3
"""Analyze sampled LP basis patterns for reduced S17 stress supports.

For a reduced support, this reruns the sampled nonnegative stress LP on a dense
``t`` grid and groups samples by the set of labels with positive weight.  This
is intended for underdetermined supports such as the role-15 adjacent chart,
where a single global sub-support did not certify but the LP may be selecting
different small bases on different parts of the interval.
"""

from __future__ import annotations

import argparse
import json
import sys
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[2]
SCRIPT_DIR = REPO_ROOT / "continuity-work" / "scripts"
sys.path.insert(0, str(SCRIPT_DIR))

from probe_s17_adjacent_axis_stress_lp import solve_stress_lp, t_grid  # noqa: E402


def target_labels(report: dict[str, Any], cluster: int) -> list[dict[str, Any]]:
    for target in report["targets"]:
        if int(target["cluster"]) != cluster:
            continue
        pruned = target.get("greedy_pruned")
        if pruned is not None:
            return pruned["labels"]
        prefix = target.get("first_working_prefix")
        if prefix is not None:
            return prefix["labels"]
    raise ValueError(f"cluster {cluster} not found")


def contiguous_runs(rows: list[dict[str, Any]]) -> list[dict[str, Any]]:
    runs = []
    if not rows:
        return runs
    start = rows[0]
    previous = rows[0]
    for row in rows[1:]:
        if row["support_key"] != previous["support_key"]:
            runs.append(
                {
                    "support_key": previous["support_key"],
                    "start_t": start["t"],
                    "end_t": previous["t"],
                    "count": previous["index"] - start["index"] + 1,
                    "support": previous["support"],
                    "objective_range": [
                        min(item["objective"] for item in rows[start["index"] : previous["index"] + 1]),
                        max(item["objective"] for item in rows[start["index"] : previous["index"] + 1]),
                    ],
                }
            )
            start = row
        previous = row
    runs.append(
        {
            "support_key": previous["support_key"],
            "start_t": start["t"],
            "end_t": previous["t"],
            "count": previous["index"] - start["index"] + 1,
            "support": previous["support"],
            "objective_range": [
                min(item["objective"] for item in rows[start["index"] : previous["index"] + 1]),
                max(item["objective"] for item in rows[start["index"] : previous["index"] + 1]),
            ],
        }
    )
    return runs


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reduced_support_report", type=Path)
    parser.add_argument("--cluster", type=int, required=True)
    parser.add_argument("--t-count", type=int, default=401)
    parser.add_argument("--weight-tol", type=float, default=1.0e-9)
    parser.add_argument("--negative-tol", type=float, default=1.0e-8)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    report = json.loads(args.reduced_support_report.read_text())
    labels = target_labels(report, args.cluster)
    samples = []
    pattern_counter: Counter[str] = Counter()
    support_rows: dict[str, list[int]] = {}
    objective_by_pattern: dict[str, list[float]] = defaultdict(list)
    for index, t in enumerate(t_grid(args.t_count)):
        result = solve_stress_lp(labels, t, args.negative_tol)
        if not result["success"]:
            support = []
            objective = None
        else:
            support = [
                label_index
                for label_index, weight in enumerate(result["weights"])
                if float(weight) > args.weight_tol
            ]
            objective = float(result["objective"])
        support_key = ",".join(str(label_index) for label_index in support)
        pattern_counter[support_key] += 1
        support_rows[support_key] = support
        if objective is not None:
            objective_by_pattern[support_key].append(objective)
        samples.append(
            {
                "index": index,
                "t": float(t),
                "success": bool(result["success"]),
                "negative_ok": bool(result.get("negative_ok", False)),
                "objective": objective,
                "support_key": support_key,
                "support": support,
                "support_size": len(support),
                "weights": result.get("weights"),
            }
        )

    patterns = []
    for key, count in pattern_counter.most_common():
        objectives = objective_by_pattern.get(key, [])
        patterns.append(
            {
                "support_key": key,
                "count": count,
                "support": support_rows[key],
                "support_size": len(support_rows[key]),
                "objective_range": [
                    min(objectives) if objectives else None,
                    max(objectives) if objectives else None,
                ],
                "labels": [labels[index] for index in support_rows[key]],
            }
        )
    payload = {
        "kind": "s17_reduced_stress_basis_patterns",
        "reduced_support_report": str(args.reduced_support_report),
        "cluster": args.cluster,
        "t_count": args.t_count,
        "weight_tol": args.weight_tol,
        "negative_tol": args.negative_tol,
        "label_count": len(labels),
        "success_count": sum(row["success"] for row in samples),
        "negative_count": sum(row["negative_ok"] for row in samples),
        "pattern_count": len(patterns),
        "patterns": patterns,
        "runs": contiguous_runs(samples),
        "samples": samples,
        "labels": labels,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(payload, indent=2) + "\n")
    print(
        f"cluster={args.cluster} labels={len(labels)} "
        f"success={payload['success_count']}/{args.t_count} "
        f"negative={payload['negative_count']}/{args.t_count} "
        f"patterns={len(patterns)} runs={len(payload['runs'])}",
        flush=True,
    )
    for pattern in patterns[:10]:
        print(
            f"  count={pattern['count']} size={pattern['support_size']} "
            f"support={pattern['support']} obj={pattern['objective_range']}",
            flush=True,
        )


if __name__ == "__main__":
    main()
