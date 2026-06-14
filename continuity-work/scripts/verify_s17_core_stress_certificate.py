#!/usr/bin/env python3
"""Verify exact sign checks for the S17 4.6 core stress candidate."""

from __future__ import annotations

import argparse
import json
import math
import sys
from fractions import Fraction
from pathlib import Path

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)


SIDE = Fraction(46, 10)
AXIS_ORIENTATIONS = {
    0: "horizontal",
    1: "horizontal",
    2: "vertical",
    3: "horizontal",
    4: "vertical",
    5: "vertical",
    6: "vertical",
    7: "horizontal",
}
TILTED = set(range(8, 15))
TRIPLE_ZERO = (Fraction(0), Fraction(0), Fraction(0))


def parse_poly(values: list[str]) -> list[Fraction]:
    return trim([Fraction(value) for value in values])


def trim(poly: list[Fraction]) -> list[Fraction]:
    out = list(poly)
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def add_poly(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    n = max(len(a), len(b))
    out = [Fraction(0) for _ in range(n)]
    for index, value in enumerate(a):
        out[index] += value
    for index, value in enumerate(b):
        out[index] += value
    return trim(out)


def sub_poly(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    return add_poly(a, [-value for value in b])


def mul_poly(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    out = [Fraction(0) for _ in range(len(a) + len(b) - 1)]
    for i, av in enumerate(a):
        for j, bv in enumerate(b):
            out[i + j] += av * bv
    return trim(out)


def is_zero(poly: list[Fraction]) -> bool:
    return all(value == 0 for value in poly)


def parse_triple(values: list[str]) -> tuple[Fraction, Fraction, Fraction]:
    a0, ac, asin = (Fraction(value) for value in values)
    return a0, ac, asin


def add_triple(
    a: tuple[Fraction, Fraction, Fraction], b: tuple[Fraction, Fraction, Fraction]
) -> tuple[Fraction, Fraction, Fraction]:
    return a[0] + b[0], a[1] + b[1], a[2] + b[2]


def scale_triple(
    scale: Fraction, value: tuple[Fraction, Fraction, Fraction]
) -> tuple[Fraction, Fraction, Fraction]:
    return scale * value[0], scale * value[1], scale * value[2]


def sub_triple(
    a: tuple[Fraction, Fraction, Fraction], b: tuple[Fraction, Fraction, Fraction]
) -> tuple[Fraction, Fraction, Fraction]:
    return add_triple(a, scale_triple(Fraction(-1), b))


def orientation_kind(square: int) -> str:
    if square in TILTED:
        return "tilted"
    return AXIS_ORIENTATIONS[square]


def axis_components(
    square: int, axis_name: str
) -> tuple[tuple[Fraction, Fraction, Fraction], tuple[Fraction, Fraction, Fraction]]:
    kind = orientation_kind(square)
    if kind == "horizontal":
        if axis_name == "u":
            return (Fraction(1), Fraction(0), Fraction(0)), TRIPLE_ZERO
        if axis_name == "v":
            return TRIPLE_ZERO, (Fraction(1), Fraction(0), Fraction(0))
    if kind == "vertical":
        if axis_name == "u":
            return TRIPLE_ZERO, (Fraction(1), Fraction(0), Fraction(0))
        if axis_name == "v":
            return (Fraction(-1), Fraction(0), Fraction(0)), TRIPLE_ZERO
    if kind == "tilted":
        if axis_name == "u":
            return (Fraction(0), Fraction(1), Fraction(0)), (
                Fraction(0),
                Fraction(0),
                Fraction(1),
            )
        if axis_name == "v":
            return (Fraction(0), Fraction(0), Fraction(-1)), (
                Fraction(0),
                Fraction(1),
                Fraction(0),
            )
    raise ValueError((square, axis_name, kind))


def axis_kind(square: int) -> str:
    return "tilted" if orientation_kind(square) == "tilted" else "axis_aligned"


def support_term(
    square: int, axis_square: int
) -> tuple[Fraction, Fraction, Fraction]:
    if axis_kind(square) == axis_kind(axis_square):
        return Fraction(1), Fraction(0), Fraction(0)
    return Fraction(0), Fraction(1), Fraction(1)


def add_expr_term(
    terms: dict[tuple[str, int], tuple[Fraction, Fraction, Fraction]],
    field: str,
    index: int,
    coeff: tuple[Fraction, Fraction, Fraction],
) -> None:
    key = (field, index)
    terms[key] = add_triple(terms.get(key, TRIPLE_ZERO), coeff)
    if terms[key] == TRIPLE_ZERO:
        del terms[key]


def derived_expression(row: dict) -> dict:
    label = row["label"]
    terms: dict[tuple[str, int], tuple[Fraction, Fraction, Fraction]] = {}
    const = TRIPLE_ZERO
    if label["kind"] == "pair":
        side, axis_name = str(label["axis"]).split(".")
        i = int(label["i"])
        j = int(label["j"])
        sign = Fraction(str(label["projection_sign"]))
        axis_square = i if side == "L" else j
        axis_x, axis_y = axis_components(axis_square, axis_name)
        add_expr_term(terms, "x", j, scale_triple(sign, axis_x))
        add_expr_term(terms, "x", i, scale_triple(-sign, axis_x))
        add_expr_term(terms, "y", j, scale_triple(sign, axis_y))
        add_expr_term(terms, "y", i, scale_triple(-sign, axis_y))
        support = add_triple(
            support_term(i, axis_square), support_term(j, axis_square)
        )
        const = scale_triple(Fraction(-1, 2), support)
    elif label["kind"] == "boundary":
        i = int(label["i"])
        side = str(label["side"])
        if orientation_kind(i) == "tilted":
            radius = Fraction(0), Fraction(1, 2), Fraction(1, 2)
        else:
            radius = Fraction(1, 2), Fraction(0), Fraction(0)
        if side == "left":
            add_expr_term(terms, "x", i, (Fraction(1), Fraction(0), Fraction(0)))
            const = scale_triple(Fraction(-1), radius)
        elif side == "right":
            add_expr_term(terms, "x", i, (Fraction(-1), Fraction(0), Fraction(0)))
            const = sub_triple((SIDE, Fraction(0), Fraction(0)), radius)
        elif side == "bottom":
            add_expr_term(terms, "y", i, (Fraction(1), Fraction(0), Fraction(0)))
            const = scale_triple(Fraction(-1), radius)
        elif side == "top":
            add_expr_term(terms, "y", i, (Fraction(-1), Fraction(0), Fraction(0)))
            const = sub_triple((SIDE, Fraction(0), Fraction(0)), radius)
        else:
            raise ValueError(side)
    else:
        raise ValueError(label["kind"])
    return {"const": const, "terms": terms}


def encoded_expression(expression: dict) -> dict:
    terms: dict[tuple[str, int], tuple[Fraction, Fraction, Fraction]] = {}
    for term in expression["terms"]:
        add_expr_term(
            terms,
            str(term["field"]),
            int(term["index"]),
            parse_triple(term["coeff"]),
        )
    return {"const": parse_triple(expression["const"]), "terms": terms}


def compose_affine(poly: list[Fraction], start: Fraction, end: Fraction) -> list[Fraction]:
    h = end - start
    out = [Fraction(0) for _ in range(len(poly))]
    for k, coeff in enumerate(poly):
        for j in range(k + 1):
            out[j] += coeff * math.comb(k, j) * (start ** (k - j)) * (h ** j)
    return trim(out)


def bernstein_coefficients(poly: list[Fraction]) -> list[Fraction]:
    degree = len(poly) - 1
    coeffs: list[Fraction] = []
    for k in range(degree + 1):
        total = poly[k] if k < len(poly) else Fraction(0)
        for i in range(k):
            total -= (
                coeffs[i]
                * math.comb(degree, i)
                * math.comb(degree - i, k - i)
                * ((-1) ** (k - i))
            )
        coeffs.append(total / math.comb(degree, k))
    return coeffs


def sign_check(
    poly: list[Fraction],
    sign: int,
    parts: int,
    start: Fraction = Fraction(0),
    end: Fraction = Fraction(1),
) -> tuple[bool, Fraction]:
    worst: Fraction | None = None
    ok = True
    for index in range(parts):
        local_start = start + (end - start) * Fraction(index, parts)
        local_end = start + (end - start) * Fraction(index + 1, parts)
        coeffs = bernstein_coefficients(compose_affine(poly, local_start, local_end))
        local = min(sign * coeff for coeff in coeffs)
        if worst is None or local < worst:
            worst = local
        if local < 0:
            ok = False
    return ok, worst if worst is not None else Fraction(0)


def sum_rational_terms(
    nums: list[list[Fraction]], dens: list[list[Fraction]]
) -> tuple[list[Fraction], list[Fraction]]:
    common = [Fraction(1)]
    for den in dens:
        common = mul_poly(common, den)
    total = [Fraction(0)]
    for skip_index, (num, _den) in enumerate(zip(nums, dens)):
        factor = [Fraction(1)]
        for index, other_den in enumerate(dens):
            if index != skip_index:
                factor = mul_poly(factor, other_den)
        total = add_poly(total, mul_poly(num, factor))
    return trim(total), trim(common)


def trig_linear_num(values: list[str]) -> list[Fraction]:
    a0, ac, asin = (Fraction(value) for value in values)
    # a0 + ac cos(theta) + asin sin(theta), with t = tan(theta/2):
    # cos = (1 - t^2)/(1 + t^2), sin = 2t/(1 + t^2).
    return trim([a0 + ac, 2 * asin, a0 - ac])


def stress_sum(
    support: list[dict], term_nums: list[list[Fraction]], trig_den: list[Fraction]
) -> tuple[list[Fraction], list[Fraction]]:
    nums = []
    dens = []
    for row, term_num in zip(support, term_nums):
        nums.append(mul_poly(parse_poly(row["numerator"]), term_num))
        dens.append(mul_poly(parse_poly(row["denominator"]), trig_den))
    return sum_rational_terms(nums, dens)


def verify_identities(payload: dict) -> dict:
    identity = payload["identity"]
    support = payload["support"]
    expressions = identity["row_expressions"]
    trig_den = parse_poly(identity["trig_denominator"])
    if len(expressions) != len(support):
        return {
            "ok": False,
            "error": "identity row count does not match support size",
        }
    structural_rows = []
    for index, (row, expression) in enumerate(zip(support, expressions)):
        if row["label"]["kind"] == "pair" and "projection_sign" not in row["label"]:
            structural_rows.append(
                {
                    "index": index,
                    "ok": False,
                    "error": "pair row is missing projection_sign",
                }
            )
            continue
        derived = derived_expression(row)
        encoded = encoded_expression(expression)
        structural_rows.append(
            {
                "index": index,
                "ok": derived == encoded,
                "label": row["label"],
            }
        )

    sum_num, sum_den = sum_rational_terms(
        [parse_poly(row["numerator"]) for row in support],
        [parse_poly(row["denominator"]) for row in support],
    )
    sum_residual = sub_poly(sum_num, sum_den)

    coordinate_count = int(identity["coordinate_count"])
    residuals = []
    for field in ("x", "y"):
        for index in range(coordinate_count):
            term_nums = [[Fraction(0)] for _ in support]
            for row_index, expression in enumerate(expressions):
                for term in expression["terms"]:
                    if term["field"] == field and int(term["index"]) == index:
                        term_nums[row_index] = add_poly(
                            term_nums[row_index], trig_linear_num(term["coeff"])
                        )
            num, _den = stress_sum(support, term_nums, trig_den)
            residuals.append(
                {
                    "field": field,
                    "index": index,
                    "ok": is_zero(num),
                    "degree": len(num) - 1,
                }
            )

    const_nums = [trig_linear_num(row["const"]) for row in expressions]
    objective_num, objective_den = stress_sum(support, const_nums, trig_den)
    expected_num = parse_poly(payload["objective"]["numerator"])
    expected_den = parse_poly(payload["objective"]["denominator"])
    objective_residual = sub_poly(
        mul_poly(objective_num, expected_den), mul_poly(expected_num, objective_den)
    )

    return {
        "ok": (
            all(row["ok"] for row in structural_rows)
            and
            is_zero(sum_residual)
            and all(row["ok"] for row in residuals)
            and is_zero(objective_residual)
        ),
        "structural_rows_ok": all(row["ok"] for row in structural_rows),
        "structural_rows": structural_rows,
        "sum_to_one_ok": is_zero(sum_residual),
        "cancellation_ok": all(row["ok"] for row in residuals),
        "cancellation_failure_count": sum(not row["ok"] for row in residuals),
        "objective_identity_ok": is_zero(objective_residual),
        "coordinate_residuals": residuals,
    }


def verify(path: Path) -> dict:
    payload = json.loads(path.read_text())
    interval = payload.get("interval", [0, 1])
    start, end = (Fraction(str(value)) for value in interval)
    support_rows = []
    for index, row in enumerate(payload["support"]):
        numerator = parse_poly(row["numerator"])
        denominator = parse_poly(row["denominator"])
        num_ok, num_worst = sign_check(numerator, 1, 1, start, end)
        den_ok, den_worst = sign_check(denominator, 1, 1, start, end)
        support_rows.append(
            {
                "index": index,
                "label": row["label"],
                "numerator_ok": num_ok,
                "numerator_worst": str(num_worst),
                "denominator_ok": den_ok,
                "denominator_worst": str(den_worst),
            }
        )
    objective = payload["objective"]
    obj_num = parse_poly(objective["numerator"])
    obj_den = parse_poly(objective["denominator"])
    parts = int(objective["negative_check_parts"])
    obj_num_ok, obj_num_worst = sign_check(obj_num, -1, parts, start, end)
    obj_den_ok, obj_den_worst = sign_check(obj_den, 1, parts, start, end)
    ok = (
        all(row["numerator_ok"] and row["denominator_ok"] for row in support_rows)
        and obj_num_ok
        and obj_den_ok
    )
    identity = None
    if "identity" in payload:
        identity = verify_identities(payload)
        ok = ok and bool(identity["ok"])
    conclusion = {
        "proved": ok,
        "hypotheses": [
            "the 15-core uses the structured orientation model encoded by the verifier",
            "the common tilted angle satisfies 0 <= t = tan(theta/2) <= 1",
            "the 13 selected signed pair and boundary margins encoded in the certificate are all nonnegative",
        ],
        "claim": (
            "no such structured signed-margin chart can contain a valid packing, "
            "because the nonnegative stress-weighted sum of those margins equals "
            "a strictly negative rational objective"
        ),
    }
    return {
        "certificate": str(path),
        "interval": [str(start), str(end)],
        "ok": ok,
        "support_size": len(support_rows),
        "support_rows": support_rows,
        "objective": {
            "parts": parts,
            "numerator_negative_ok": obj_num_ok,
            "numerator_signed_worst": str(obj_num_worst),
            "denominator_positive_ok": obj_den_ok,
            "denominator_worst": str(obj_den_worst),
        },
        "identity": identity,
        "conclusion": conclusion,
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "certificate",
        type=Path,
        nargs="?",
        default=Path("continuity-work/certificates/s17-4p6-core-stress.json"),
    )
    parser.add_argument("--out", type=Path, default=None)
    args = parser.parse_args()

    result = verify(args.certificate)
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(result, indent=2) + "\n")
    print(
        f"ok={result['ok']} support={result['support_size']} "
        f"objective_worst={result['objective']['numerator_signed_worst']}",
        flush=True,
    )
    if not result["ok"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
