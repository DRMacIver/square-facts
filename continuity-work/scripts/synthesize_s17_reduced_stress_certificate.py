#!/usr/bin/env python3
"""Synthesize a rational stress certificate from a reduced S17 support.

This targets the reduced adjacent-chart supports.  For a chosen cluster, it
solves a square subsystem of the stress equations over the rational-function
field Q(t), emits a certificate payload in the same shape as the committed
S17 core stress certificate, and leaves exact verification to
``verify_s17_core_stress_certificate.py``.
"""

from __future__ import annotations

import argparse
import json
import sys
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

REPO_ROOT = Path(__file__).resolve().parents[2]
SCRIPT_DIR = REPO_ROOT / "continuity-work" / "scripts"
sys.path.insert(0, str(SCRIPT_DIR))

from verify_s17_core_stress_certificate import (  # noqa: E402
    add_poly,
    derived_expression,
    is_zero,
    mul_poly,
    sign_check,
    stress_sum,
    trim,
    trig_linear_num,
)


POLY_ONE = [Fraction(1)]
POLY_ZERO = [Fraction(0)]
TRIG_DEN = [Fraction(1), Fraction(0), Fraction(1)]


def neg_poly(poly: list[Fraction]) -> list[Fraction]:
    return trim([-value for value in poly])


def divmod_poly(num: list[Fraction], den: list[Fraction]) -> tuple[list[Fraction], list[Fraction]]:
    num = trim(num)
    den = trim(den)
    if is_zero(den):
        raise ZeroDivisionError
    if len(num) < len(den):
        return POLY_ZERO, num
    quotient = [Fraction(0) for _ in range(len(num) - len(den) + 1)]
    rem = list(num)
    while len(rem) >= len(den) and not is_zero(rem):
        shift = len(rem) - len(den)
        coeff = rem[-1] / den[-1]
        quotient[shift] += coeff
        for index, value in enumerate(den):
            rem[index + shift] -= coeff * value
        rem = trim(rem)
    return trim(quotient), trim(rem)


def gcd_poly(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    a = trim(a)
    b = trim(b)
    while not is_zero(b):
        _q, r = divmod_poly(a, b)
        a, b = b, r
    if is_zero(a):
        return POLY_ONE
    lead = a[-1]
    return trim([value / lead for value in a])


def exact_div_poly(num: list[Fraction], den: list[Fraction]) -> list[Fraction]:
    q, r = divmod_poly(num, den)
    if not is_zero(r):
        raise ValueError("polynomial division was not exact")
    return q


@dataclass(frozen=True)
class RF:
    num: tuple[Fraction, ...]
    den: tuple[Fraction, ...] = (Fraction(1),)

    @staticmethod
    def make(num: list[Fraction], den: list[Fraction] | None = None) -> "RF":
        den = POLY_ONE if den is None else trim(den)
        num = trim(num)
        if is_zero(den):
            raise ZeroDivisionError
        if is_zero(num):
            return RF((Fraction(0),), (Fraction(1),))
        gcd = gcd_poly(num, den)
        num = exact_div_poly(num, gcd)
        den = exact_div_poly(den, gcd)
        if den[-1] < 0:
            num = neg_poly(num)
            den = neg_poly(den)
        return RF(tuple(num), tuple(den))

    @staticmethod
    def constant(value: Fraction | int) -> "RF":
        return RF.make([Fraction(value)])

    def __add__(self, other: "RF") -> "RF":
        return RF.make(
            add_poly(
                mul_poly(list(self.num), list(other.den)),
                mul_poly(list(other.num), list(self.den)),
            ),
            mul_poly(list(self.den), list(other.den)),
        )

    def __neg__(self) -> "RF":
        return RF(tuple(-value for value in self.num), self.den)

    def __sub__(self, other: "RF") -> "RF":
        return self + (-other)

    def __mul__(self, other: "RF") -> "RF":
        return RF.make(
            mul_poly(list(self.num), list(other.num)),
            mul_poly(list(self.den), list(other.den)),
        )

    def inv(self) -> "RF":
        return RF.make(list(self.den), list(self.num))

    def __truediv__(self, other: "RF") -> "RF":
        return self * other.inv()

    def is_zero(self) -> bool:
        return is_zero(list(self.num))


def rf_trig_linear(values: tuple[Any, Any, Any]) -> RF:
    a0, ac, asin = (Fraction(value) for value in values)
    return RF.make([a0 + ac, 2 * asin, a0 - ac], TRIG_DEN)


def expression_rows(labels: list[dict[str, Any]]) -> tuple[list[str], list[list[RF]], list[RF], list[dict[str, Any]]]:
    expressions = [derived_expression({"label": label}) for label in labels]
    keys = sorted(
        {key for expression in expressions for key in expression["terms"]},
        key=lambda key: (str(key[0]), int(key[1])),
    )
    row_names = ["sum"] + [f"{field}{index}" for field, index in keys]
    rows = [[RF.constant(1) for _ in labels]]
    for key in keys:
        rows.append(
            [
                rf_trig_linear(expression["terms"].get(key, (0, 0, 0)))
                for expression in expressions
            ]
        )
    constants = [rf_trig_linear(expression["const"]) for expression in expressions]
    return row_names, rows, constants, expressions


def solve_square(matrix: list[list[RF]], rhs: list[RF]) -> list[RF]:
    rows = [list(row) + [rhs[index]] for index, row in enumerate(matrix)]
    n = len(matrix)
    for col in range(n):
        pivot = None
        for row in range(col, n):
            if not rows[row][col].is_zero():
                pivot = row
                break
        if pivot is None:
            raise ValueError(f"singular matrix at column {col}")
        if pivot != col:
            rows[col], rows[pivot] = rows[pivot], rows[col]
        scale = rows[col][col]
        rows[col] = [value / scale for value in rows[col]]
        for row in range(n):
            if row == col or rows[row][col].is_zero():
                continue
            factor = rows[row][col]
            rows[row] = [
                value - factor * pivot_value
                for value, pivot_value in zip(rows[row], rows[col])
            ]
    return [rows[index][-1] for index in range(n)]


def parse_index_list(text: str) -> list[int]:
    return [int(part) for part in text.split(",") if part]


def target_labels(
    report: dict[str, Any], cluster: int, drop_label_indices: list[int]
) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    for target in report["targets"]:
        if int(target["cluster"]) != cluster:
            continue
        pruned = target.get("greedy_pruned")
        if pruned is not None:
            labels = pruned["labels"]
            break
        prefix = target.get("first_working_prefix")
        if prefix is not None:
            labels = prefix["labels"]
            break
    else:
        raise ValueError(f"cluster {cluster} not found")
    drop_set = set(drop_label_indices)
    unknown = sorted(index for index in drop_set if index < 0 or index >= len(labels))
    if unknown:
        raise ValueError(f"drop label indices out of range: {unknown}")
    kept = [label for index, label in enumerate(labels) if index not in drop_set]
    dropped = [label for index, label in enumerate(labels) if index in drop_set]
    return kept, dropped


def fraction_list(poly: tuple[Fraction, ...] | list[Fraction]) -> list[str]:
    return [str(value) for value in trim(list(poly))]


def rf_to_support_row(
    label: dict[str, Any],
    value: RF,
    positive_parts: int,
    interval: tuple[Fraction, Fraction],
) -> dict[str, Any]:
    num = list(value.num)
    den = list(value.den)
    num_ok, _num_worst = sign_check(num, 1, positive_parts, *interval)
    den_ok, _den_worst = sign_check(den, 1, positive_parts, *interval)
    if not den_ok:
        num = neg_poly(num)
        den = neg_poly(den)
        num_ok, _num_worst = sign_check(num, 1, positive_parts, *interval)
        den_ok, _den_worst = sign_check(den, 1, positive_parts, *interval)
    return {
        "label": label,
        "numerator": fraction_list(num),
        "denominator": fraction_list(den),
        "sampled_numerator_nonnegative": num_ok,
        "sampled_denominator_positive": den_ok,
    }


def certificate_payload(
    labels: list[dict[str, Any]],
    weights: list[RF],
    expressions: list[dict[str, Any]],
    source: str,
    positive_parts: int,
    negative_parts: int,
    interval: tuple[Fraction, Fraction],
) -> dict[str, Any]:
    support = [
        rf_to_support_row(label, weight, positive_parts, interval)
        for label, weight in zip(labels, weights)
    ]
    const_nums = [trig_linear_num(expression["const"]) for expression in expressions]
    objective_num, objective_den = stress_sum(
        support,
        const_nums,
        TRIG_DEN,
    )
    return {
        "schema": "square-facts.s17-reduced-stress-candidate.v1",
        "description": "Synthesized rational stress candidate for a reduced adjacent S17 core chart.",
        "variable": "t = tan(theta/2)",
        "interval": [str(interval[0]), str(interval[1])],
        "source_note": "continuity-work/notes/s17-weighted-cell-obstruction-certification.md",
        "source": source,
        "support": support,
        "objective": {
            "numerator": fraction_list(objective_num),
            "denominator": fraction_list(objective_den),
            "negative_check_parts": negative_parts,
        },
        "identity": {
            "coordinate_count": 15,
            "trig_denominator": fraction_list(TRIG_DEN),
            "row_expressions": [
                {
                    "const": [str(value) for value in expression["const"]],
                    "terms": [
                        {
                            "field": field,
                            "index": index,
                            "coeff": [str(value) for value in coeff],
                        }
                        for (field, index), coeff in sorted(
                            expression["terms"].items(),
                            key=lambda item: (str(item[0][0]), int(item[0][1])),
                        )
                    ],
                }
                for expression in expressions
            ],
        },
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reduced_support_report", type=Path)
    parser.add_argument("--cluster", type=int, required=True)
    parser.add_argument(
        "--drop-label-indices",
        default="",
        help="comma-separated label indices to omit from the reduced support",
    )
    parser.add_argument(
        "--rows",
        required=True,
        help="comma-separated independent row names, e.g. sum,x3,x5",
    )
    parser.add_argument("--positive-check-parts", type=int, default=32)
    parser.add_argument("--negative-check-parts", type=int, default=32)
    parser.add_argument(
        "--interval",
        default="0,1",
        help="closed t interval start,end for sign checks and certificate payload",
    )
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    report = json.loads(args.reduced_support_report.read_text())
    drop_label_indices = parse_index_list(args.drop_label_indices)
    interval_parts = [Fraction(part) for part in args.interval.split(",") if part]
    if len(interval_parts) != 2:
        raise SystemExit("--interval must contain exactly start,end")
    interval = (interval_parts[0], interval_parts[1])
    labels, dropped_labels = target_labels(report, args.cluster, drop_label_indices)
    row_names, rows, constants, expressions = expression_rows(labels)
    selected_names = [name for name in args.rows.split(",") if name]
    row_by_name = {name: row for name, row in zip(row_names, rows)}
    missing = [name for name in selected_names if name not in row_by_name]
    if missing:
        raise SystemExit(f"unknown rows: {missing}")
    if len(selected_names) != len(labels):
        raise SystemExit(
            f"need {len(labels)} independent rows for {len(labels)} labels, "
            f"got {len(selected_names)}"
        )
    matrix = [row_by_name[name] for name in selected_names]
    rhs = [RF.constant(1)] + [RF.constant(0) for _ in range(len(selected_names) - 1)]
    if selected_names[0] != "sum":
        raise SystemExit("first selected row must be sum so RHS is aligned")
    weights = solve_square(matrix, rhs)
    payload = certificate_payload(
        labels,
        weights,
        expressions,
        str(args.reduced_support_report),
        args.positive_check_parts,
        args.negative_check_parts,
        interval,
    )
    payload["synthesis"] = {
        "cluster": args.cluster,
        "drop_label_indices": drop_label_indices,
        "dropped_labels": dropped_labels,
        "selected_rows": selected_names,
        "weight_degrees": [
            {"numerator": len(weight.num) - 1, "denominator": len(weight.den) - 1}
            for weight in weights
        ],
        "support_sign_checks_pass": all(
            row["sampled_numerator_nonnegative"] and row["sampled_denominator_positive"]
            for row in payload["support"]
        ),
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(payload, indent=2) + "\n")
    print(
        f"wrote {args.out} labels={len(labels)} "
        f"support_signs={payload['synthesis']['support_sign_checks_pass']}",
        flush=True,
    )


if __name__ == "__main__":
    main()
