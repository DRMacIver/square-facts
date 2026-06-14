#!/usr/bin/env python3
"""Exact rational-sample audit for reduced S17 adjacent stress supports.

The reduced adjacent supports are numerical certificate targets.  This script
evaluates their linear stress equations at rational sample values of
``t = tan(theta / 2)`` using exact Fraction arithmetic, checks rank and
consistency, solves the equality system when unique, and reports sampled
positivity/objective margins.

This is still not a certificate over an interval.  It is a bridge diagnostic:
if the reduced supports have stable exact ranks and positive rational sampled
weights, rational-function synthesis is a plausible next step.
"""

from __future__ import annotations

import argparse
import json
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[2]
SCRIPT_DIR = REPO_ROOT / "continuity-work" / "scripts"
sys.path.insert(0, str(SCRIPT_DIR))

from verify_s17_core_stress_certificate import derived_expression  # noqa: E402


def parse_fraction_list(text: str) -> list[Fraction]:
    return [Fraction(part) for part in text.split(",") if part]


def fraction_grid(count: int) -> list[Fraction]:
    if count <= 1:
        return [Fraction(1, 2)]
    return [Fraction(index, count - 1) for index in range(count)]


def trig_value(triple: tuple[Any, Any, Any], t: Fraction) -> Fraction:
    den = 1 + t * t
    cos_theta = (1 - t * t) / den
    sin_theta = 2 * t / den
    return Fraction(triple[0]) + Fraction(triple[1]) * cos_theta + Fraction(triple[2]) * sin_theta


def expression_rows(labels: list[dict[str, Any]], t: Fraction) -> tuple[list[str], list[list[Fraction]], list[Fraction]]:
    expressions = [derived_expression({"label": label}) for label in labels]
    keys = sorted(
        {key for expression in expressions for key in expression["terms"]},
        key=lambda key: (str(key[0]), int(key[1])),
    )
    row_names = ["sum"] + [f"{field}{index}" for field, index in keys]
    rows = [[Fraction(1) for _ in labels]]
    rhs = [Fraction(1)]
    for key in keys:
        rows.append(
            [
                trig_value(expression["terms"].get(key, (0, 0, 0)), t)
                for expression in expressions
            ]
        )
        rhs.append(Fraction(0))
    constants = [trig_value(expression["const"], t) for expression in expressions]
    return row_names, rows, constants


def rational_to_payload(value: Fraction) -> dict[str, Any]:
    rational = Fraction(value)
    return {
        "exact": str(rational),
        "float": float(rational),
        "numerator_bits": int(abs(rational.numerator).bit_length()),
        "denominator_bits": int(abs(rational.denominator).bit_length()),
    }


def eliminate(
    rows: list[list[Fraction]],
    rhs: list[Fraction] | None = None,
) -> dict[str, Any]:
    if rhs is None:
        matrix = [list(row) for row in rows]
    else:
        matrix = [list(row) + [rhs[index]] for index, row in enumerate(rows)]
    row_sources = list(range(len(matrix)))
    row_count = len(matrix)
    col_count = len(rows[0]) if rows else 0
    pivot_cols = []
    pivot_sources = []
    pivot_row = 0
    for col in range(col_count):
        source = None
        for row in range(pivot_row, row_count):
            if matrix[row][col] != 0:
                source = row
                break
        if source is None:
            continue
        if source != pivot_row:
            matrix[pivot_row], matrix[source] = matrix[source], matrix[pivot_row]
            row_sources[pivot_row], row_sources[source] = (
                row_sources[source],
                row_sources[pivot_row],
            )
        scale = matrix[pivot_row][col]
        matrix[pivot_row] = [value / scale for value in matrix[pivot_row]]
        for row in range(row_count):
            if row == pivot_row or matrix[row][col] == 0:
                continue
            factor = matrix[row][col]
            matrix[row] = [
                value - factor * pivot_value
                for value, pivot_value in zip(matrix[row], matrix[pivot_row])
            ]
        pivot_cols.append(col)
        pivot_sources.append(row_sources[pivot_row])
        pivot_row += 1
        if pivot_row == row_count:
            break
    inconsistent = False
    if rhs is not None:
        for row in matrix:
            if all(row[col] == 0 for col in range(col_count)) and row[-1] != 0:
                inconsistent = True
                break
    return {
        "matrix": matrix,
        "rank": len(pivot_cols),
        "pivot_cols": pivot_cols,
        "pivot_sources": pivot_sources,
        "inconsistent": inconsistent,
        "variable_count": col_count,
    }


def solve_unique(rows: list[list[Fraction]], rhs: list[Fraction]) -> list[Fraction] | None:
    reduced = eliminate(rows, rhs)
    if reduced["inconsistent"] or reduced["rank"] != reduced["variable_count"]:
        return None
    solution = [Fraction(0) for _ in range(reduced["variable_count"])]
    for row_index, col in enumerate(reduced["pivot_cols"]):
        solution[col] = reduced["matrix"][row_index][-1]
    return solution


def solve_exact_sample(labels: list[dict[str, Any]], t: Fraction) -> dict[str, Any]:
    row_names, rows, constants = expression_rows(labels, t)
    rhs = [Fraction(1)] + [Fraction(0) for _ in range(len(rows) - 1)]
    reduced = eliminate(rows)
    augmented = eliminate(rows, rhs)
    rank = int(reduced["rank"])
    augmented_rank = rank + (1 if augmented["inconsistent"] else 0)
    result: dict[str, Any] = {
        "t": str(t),
        "t_float": float(t),
        "row_count": len(rows),
        "label_count": len(labels),
        "rank": rank,
        "augmented_rank": augmented_rank,
        "consistent": not augmented["inconsistent"],
        "unique": not augmented["inconsistent"] and rank == len(labels),
        "independent_rows": [row_names[index] for index in reduced["pivot_sources"]],
    }
    if not result["unique"]:
        return result
    weights = solve_unique(rows, rhs)
    if weights is None:
        result["unique"] = False
        return result
    result["parameter_count"] = 0
    objective = sum(
        weight * constants[index]
        for index, weight in enumerate(weights)
    )
    result.update(
        {
            "parameter_count": 0,
            "min_weight": rational_to_payload(min(weights)),
            "max_weight": rational_to_payload(max(weights)),
            "objective": rational_to_payload(objective),
            "positive": all(weight > 0 for weight in weights),
            "nonnegative": all(weight >= 0 for weight in weights),
            "negative_objective": objective < 0,
            "max_weight_denominator_bits": max(
                int(abs(weight.denominator).bit_length()) for weight in weights
            ),
            "weights": [rational_to_payload(weight) for weight in weights],
        }
    )
    return result


def target_labels(target: dict[str, Any]) -> list[dict[str, Any]]:
    pruned = target.get("greedy_pruned")
    if pruned is not None:
        return pruned["labels"]
    prefix = target.get("first_working_prefix")
    if prefix is not None:
        return prefix["labels"]
    raise ValueError(f"target {target.get('cluster')} has no reduced labels")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reduced_support_report", type=Path)
    parser.add_argument("--t-count", type=int, default=11)
    parser.add_argument("--t-samples", default=None)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    report = json.loads(args.reduced_support_report.read_text())
    samples = parse_fraction_list(args.t_samples) if args.t_samples else fraction_grid(args.t_count)
    targets = []
    for target in report["targets"]:
        labels = target_labels(target)
        sample_rows = [solve_exact_sample(labels, t) for t in samples]
        row_counter = Counter(
            tuple(row["independent_rows"]) for row in sample_rows if row["consistent"]
        )
        unique_rows = [row for row in sample_rows if row["unique"]]
        targets.append(
            {
                "cluster": target["cluster"],
                "anchor_role": target["anchor_role"],
                "label_count": len(labels),
                "sample_count": len(sample_rows),
                "consistent_count": sum(row["consistent"] for row in sample_rows),
                "unique_count": len(unique_rows),
                "positive_count": sum(row.get("positive", False) for row in sample_rows),
                "nonnegative_count": sum(
                    row.get("nonnegative", False) for row in sample_rows
                ),
                "negative_objective_count": sum(
                    row.get("negative_objective", False) for row in sample_rows
                ),
                "rank_range": [
                    min(row["rank"] for row in sample_rows),
                    max(row["rank"] for row in sample_rows),
                ],
                "independent_row_patterns": [
                    {"count": count, "rows": list(rows)}
                    for rows, count in row_counter.most_common()
                ],
                "samples": sample_rows,
                "labels": labels,
            }
        )
    payload = {
        "kind": "s17_reduced_stress_exact_sample_audit",
        "reduced_support_report": str(args.reduced_support_report),
        "t_samples": [str(sample) for sample in samples],
        "targets": targets,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(payload, indent=2) + "\n")
    for target in targets:
        print(
            f"cluster={target['cluster']} role={target['anchor_role']} "
            f"labels={target['label_count']} unique={target['unique_count']}/"
            f"{target['sample_count']} positive={target['positive_count']}/"
            f"{target['sample_count']} negative_obj="
            f"{target['negative_objective_count']}/{target['sample_count']} "
            f"rank_range={target['rank_range']}",
            flush=True,
        )


if __name__ == "__main__":
    main()
