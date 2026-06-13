#!/usr/bin/env python3
"""Verify exact sign checks for the S17 4.6 core stress candidate."""

from __future__ import annotations

import argparse
import json
import math
from fractions import Fraction
from pathlib import Path


def parse_poly(values: list[str]) -> list[Fraction]:
    return trim([Fraction(value) for value in values])


def trim(poly: list[Fraction]) -> list[Fraction]:
    out = list(poly)
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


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


def sign_check(poly: list[Fraction], sign: int, parts: int) -> tuple[bool, Fraction]:
    worst: Fraction | None = None
    ok = True
    for index in range(parts):
        start = Fraction(index, parts)
        end = Fraction(index + 1, parts)
        coeffs = bernstein_coefficients(compose_affine(poly, start, end))
        local = min(sign * coeff for coeff in coeffs)
        if worst is None or local < worst:
            worst = local
        if local < 0:
            ok = False
    return ok, worst if worst is not None else Fraction(0)


def verify(path: Path) -> dict:
    payload = json.loads(path.read_text())
    support_rows = []
    for index, row in enumerate(payload["support"]):
        numerator = parse_poly(row["numerator"])
        denominator = parse_poly(row["denominator"])
        num_ok, num_worst = sign_check(numerator, 1, 1)
        den_ok, den_worst = sign_check(denominator, 1, 1)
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
    obj_num_ok, obj_num_worst = sign_check(obj_num, -1, parts)
    obj_den_ok, obj_den_worst = sign_check(obj_den, 1, parts)
    ok = (
        all(row["numerator_ok"] and row["denominator_ok"] for row in support_rows)
        and obj_num_ok
        and obj_den_ok
    )
    return {
        "certificate": str(path),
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
