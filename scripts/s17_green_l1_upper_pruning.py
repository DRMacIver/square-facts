#!/usr/bin/env python3
"""Exact structural pruning for the upper Green ``L1`` domino.

This checker uses only the threaded square ``F``, the first singleton carrier
``A``, their selected separating axis, and the necessary exclusions of
``p13``, ``p10``, and ``p8`` from ``A``.  It drops the second carrier, the
``A--D`` separator, and every wall inequality.

There are 24 exact structural branch combinations

``(F--A owner axis, p13 escape, p10 escape, p8 escape)``.

Only five survive.  Each structural combination has 16 continuations from
the second-carrier escape, the four ``A--D`` owner axes, and its two signs.
Thus the lemma prunes 19*16=304 of the 384 upper-domino exact cases and leaves
80.  Its overlap with :mod:`s17_green_l1_upper_weak` is four cases, so the two
lemmas together leave 76 exact cases.

For a fixed angle-order chamber, containment and the three outside branches
give lower and upper bounds for the carrier coordinates ``X,Y``.  Separating
``F`` from ``A`` supplies one further support margin.  Every feasible branch
must make every recorded margin nonnegative.  For each rejected branch this
checker gives a nonnegative integer combination of one to three necessary
margins whose numerator is strictly negative.

Half-angle tangents map each of the two angle-order chambers polynomially from
a unit square.  Denominators are positive powers of ``1+x^2`` and ``1+y^2``.
The shared exact Bernstein kernel checks that every coefficient of each
cleared numerator is negative on the root square.  All signs lie in
``Q(sqrt(2))``; floating point is used only for display.

This is a document-proof checker, not an atlas bound source.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from dataclasses import dataclass
from fractions import Fraction
from typing import Any

import s17_green_l1_upper_weak as exact


KIND = "s17_green_l1_upper_structural_pruning_v1"
THEOREM_SCOPE = (
    "upper L1 middle domino; first carrier and F-A separator only; "
    "exact p13/p10/p8 escape branches"
)
TOTAL_STRUCTURAL_COMBINATIONS = 24
CONTINUATIONS_PER_COMBINATION = 16
TOTAL_EXACT_CASES = 384
WEAK_THEOREM_EXACT_CASES = 8
WEAK_THEOREM_OVERLAP = 4
ORDERS = ("F<A", "A<F")
HALF = Fraction(1, 2)

StructuralCombination = tuple[str, int, int, int]
SURVIVORS: tuple[StructuralCombination, ...] = (
    ("e", 0, 0, 2),
    ("e", 3, 0, 2),
    ("e", 3, 3, 2),
    ("f", 3, 0, 2),
    ("f", 3, 3, 2),
)
SURVIVOR_SET = frozenset(SURVIVORS)

P = exact.Polynomial
Q = exact.Quadratic


@dataclass(frozen=True)
class RationalFunction:
    """A numerator over positive powers of the two frame denominators."""

    numerator: P
    f_power: int
    a_power: int
    denominator_f: P
    denominator_a: P

    def constant_like(self, value: Q | Fraction | int) -> RationalFunction:
        return RationalFunction(
            P.constant(value),
            0,
            0,
            self.denominator_f,
            self.denominator_a,
        )

    @staticmethod
    def polynomial_power(value: P, exponent: int) -> P:
        result = P.constant(1)
        for _ in range(exponent):
            result = result * value
        return result

    def lifted_numerator(self, f_power: int, a_power: int) -> P:
        return (
            self.numerator
            * self.polynomial_power(
                self.denominator_f,
                f_power - self.f_power,
            )
            * self.polynomial_power(
                self.denominator_a,
                a_power - self.a_power,
            )
        )

    def _check_context(self, other: RationalFunction) -> None:
        if (
            self.denominator_f != other.denominator_f
            or self.denominator_a != other.denominator_a
        ):
            raise ValueError("incompatible rational-function contexts")

    def __add__(
        self,
        other: RationalFunction | Q | Fraction | int,
    ) -> RationalFunction:
        if not isinstance(other, RationalFunction):
            other = self.constant_like(other)
        self._check_context(other)
        f_power = max(self.f_power, other.f_power)
        a_power = max(self.a_power, other.a_power)
        return RationalFunction(
            self.lifted_numerator(f_power, a_power)
            + other.lifted_numerator(f_power, a_power),
            f_power,
            a_power,
            self.denominator_f,
            self.denominator_a,
        )

    __radd__ = __add__

    def __neg__(self) -> RationalFunction:
        return RationalFunction(
            -self.numerator,
            self.f_power,
            self.a_power,
            self.denominator_f,
            self.denominator_a,
        )

    def __sub__(
        self,
        other: RationalFunction | Q | Fraction | int,
    ) -> RationalFunction:
        if isinstance(other, RationalFunction):
            return self + (-other)
        return self + (-Q.coerce(other))

    def __rsub__(
        self,
        other: RationalFunction | Q | Fraction | int,
    ) -> RationalFunction:
        return (-self) + other

    def __mul__(
        self,
        other: RationalFunction | Q | Fraction | int,
    ) -> RationalFunction:
        if not isinstance(other, RationalFunction):
            return RationalFunction(
                self.numerator * other,
                self.f_power,
                self.a_power,
                self.denominator_f,
                self.denominator_a,
            )
        self._check_context(other)
        return RationalFunction(
            self.numerator * other.numerator,
            self.f_power + other.f_power,
            self.a_power + other.a_power,
            self.denominator_f,
            self.denominator_a,
        )

    __rmul__ = __mul__


def chamber_tangents(order: str) -> tuple[P, P]:
    """Map a unit square onto one ordered pair of half-angle tangents."""

    parameter = P.variable(0)
    gap = P.variable(1)
    threaded = (
        exact.TANGENT_LOWER + (exact.TANGENT_UPPER - exact.TANGENT_LOWER) * parameter
    )
    carrier = (
        threaded + (1 - threaded) * gap if order == "F<A" else threaded * (1 - gap)
    )
    return threaded, carrier


def trig_functions(
    value: P,
    owner: str,
    denominator_f: P,
    denominator_a: P,
) -> tuple[RationalFunction, RationalFunction]:
    f_power, a_power = (1, 0) if owner == "F" else (0, 1)
    return (
        RationalFunction(
            1 - value * value,
            f_power,
            a_power,
            denominator_f,
            denominator_a,
        ),
        RationalFunction(
            2 * value,
            f_power,
            a_power,
            denominator_f,
            denominator_a,
        ),
    )


def necessary_margins(
    combination: StructuralCombination,
    order: str,
) -> dict[str, RationalFunction]:
    """Return support margins that every fixed-angle branch must satisfy."""

    fa_axis, p13_branch, p10_branch, p8_branch = combination
    threaded, carrier = chamber_tangents(order)
    denominator_f = 1 + threaded * threaded
    denominator_a = 1 + carrier * carrier
    cosine_f, sine_f = trig_functions(
        threaded,
        "F",
        denominator_f,
        denominator_a,
    )
    cosine_a, sine_a = trig_functions(
        carrier,
        "A",
        denominator_f,
        denominator_a,
    )
    q_fa = cosine_f * cosine_a + sine_f * sine_a
    r_fa = sine_f * cosine_a - cosine_f * sine_a
    abs_r_fa = r_fa if order == "A<F" else -r_fa

    x13 = cosine_a * exact.A - sine_a * exact.T
    y13 = -sine_a * exact.A - cosine_a * exact.T
    constant = cosine_f.constant_like
    x_lowers = [("X>=-.5", constant(-HALF))]
    x_uppers = [("X<=.5", constant(HALF))]
    y_lowers = [("Y>=-.5", constant(-HALF))]
    y_uppers = [("Y<=.5", constant(HALF))]
    if p13_branch == 0:
        x_uppers.append(("p13:0", x13 - HALF))
    elif p13_branch == 1:
        x_lowers.append(("p13:1", x13 + HALF))
    else:
        y_lowers.append(("p13:3", y13 + HALF))
    if p10_branch == 0:
        x_uppers.append(("p10:0", cosine_a - HALF))
    else:
        y_lowers.append(("p10:3", HALF - sine_a))
    if p8_branch == 1:
        x_lowers.append(("p8:1", HALF - cosine_a * exact.U))
    else:
        y_uppers.append(("p8:2", sine_a * exact.U - HALF))

    margins: dict[str, RationalFunction] = {}
    for lower_name, lower in x_lowers:
        for upper_name, upper in x_uppers:
            margins[f"{upper_name}-{lower_name}"] = upper - lower
    for lower_name, lower in y_lowers:
        for upper_name, upper in y_uppers:
            margins[f"{upper_name}-{lower_name}"] = upper - lower

    u_upper = cosine_f * exact.A + sine_f * exact.T - HALF
    separator_halfwidth = (1 + q_fa + abs_r_fa) * HALF
    if fa_axis == "f":
        v_choice = (
            sine_f * exact.U + cosine_f * exact.T - HALF
            if order == "F<A"
            else HALF - sine_f
        )
        x_upper = q_fa * u_upper - r_fa * v_choice - separator_halfwidth
        for lower_name, lower in x_lowers:
            margins[f"FAf-{lower_name}"] = x_upper - lower
    elif order == "A<F":
        for x_name, x_lower in x_lowers:
            for y_name, y_lower in y_lowers:
                margins[f"FAe-{x_name}-{y_name}"] = (
                    u_upper - separator_halfwidth - q_fa * x_lower - r_fa * y_lower
                )
    else:
        for x_name, x_lower in x_lowers:
            for y_name, y_upper in y_uppers:
                margins[f"FAe-{x_name}-{y_name}"] = (
                    u_upper - separator_halfwidth - q_fa * x_lower - r_fa * y_upper
                )
    return margins


def margin_combination(
    combination: StructuralCombination,
    order: str,
) -> dict[str, int]:
    """Return the pinned nonnegative integer Farkas weights."""

    fa_axis, p13_branch, p10_branch, p8_branch = combination
    if order == "F<A":
        if fa_axis == "e" and p13_branch == 0 and p8_branch == 1:
            return {"p13:0-p8:1": 1}
        if fa_axis == "e" and p13_branch == 0 and p10_branch == 3 and p8_branch == 2:
            return {"p13:0-X>=-.5": 1}
        if fa_axis == "e" and p13_branch in (1, 3) and p8_branch == 1:
            return {"FAe-p8:1-Y<=.5": 1}
        if fa_axis == "e" and p13_branch == 1 and p8_branch == 2:
            return {"FAe-p13:1-p8:2": 1}
        if fa_axis == "f" and p13_branch == 0 and p8_branch == 1:
            return {"p13:0-p8:1": 1}
        if fa_axis == "f" and p13_branch == 0 and p8_branch == 2:
            return {"p13:0-X>=-.5": 1}
        if fa_axis == "f" and p13_branch in (1, 3) and p8_branch == 1:
            return {"FAf-p8:1": 1}
        if fa_axis == "f" and p13_branch == 1 and p8_branch == 2:
            return {"FAf-p13:1": 1}
    else:
        if fa_axis == "e" and p13_branch == 0 and p10_branch == 0 and p8_branch == 1:
            return {"FAe-p8:1-Y>=-.5": 1}
        if fa_axis == "e" and p13_branch == 0 and p10_branch == 3 and p8_branch == 1:
            return {"p13:0-p8:1": 28, "FAe-p8:1-p10:3": 225}
        if fa_axis == "e" and p13_branch == 0 and p10_branch == 3 and p8_branch == 2:
            return {"p13:0-X>=-.5": 51, "p8:2-p10:3": 43}
        if fa_axis == "e" and p13_branch == 1 and p10_branch == 0 and p8_branch == 1:
            return {
                "FAe-p13:1-Y>=-.5": 24,
                "FAe-p8:1-Y>=-.5": 7,
            }
        if fa_axis == "e" and p13_branch == 1 and p8_branch == 2:
            return {"FAe-p13:1-Y>=-.5": 1}
        if fa_axis == "e" and p13_branch == 1 and p10_branch == 3 and p8_branch == 1:
            return {
                "FAe-p13:1-p10:3": 3,
                "FAe-p8:1-p10:3": 32,
            }
        if fa_axis == "e" and p13_branch == 3 and p10_branch == 0 and p8_branch == 1:
            return {"FAe-p8:1-p13:3": 1}
        if fa_axis == "e" and p13_branch == 3 and p10_branch == 3 and p8_branch == 1:
            return {"FAe-p8:1-p10:3": 1}
        if fa_axis == "f" and p13_branch == 0 and p8_branch == 1:
            return {"FAf-p8:1": 1}
        if fa_axis == "f" and p13_branch == 0 and p10_branch == 0 and p8_branch == 2:
            return {"p13:0-X>=-.5": 15, "FAf-X>=-.5": 187}
        if fa_axis == "f" and p13_branch == 0 and p10_branch == 3 and p8_branch == 2:
            return {"p13:0-X>=-.5": 107, "p8:2-p10:3": 90}
        if fa_axis == "f" and p13_branch == 1 and p8_branch == 1:
            return {"FAf-p13:1": 3, "FAf-p8:1": 17}
        if fa_axis == "f" and p13_branch == 1 and p8_branch == 2:
            return {"FAf-p13:1": 1}
        if fa_axis == "f" and p13_branch == 3 and p8_branch == 1:
            return {"FAf-p8:1": 1}
    raise KeyError((combination, order))


def all_structural_combinations() -> tuple[StructuralCombination, ...]:
    return tuple(
        itertools.product(
            ("e", "f"),
            (0, 1, 3),
            (0, 3),
            (1, 2),
        )
    )


def generate_certificate() -> dict[str, Any]:
    """Generate all 38 exact root-square Bernstein certificates."""

    exact.validate_angle_domain()
    rejected = tuple(
        combination
        for combination in all_structural_combinations()
        if combination not in SURVIVOR_SET
    )
    assert len(rejected) == 19
    chambers: list[dict[str, Any]] = []
    transcript = hashlib.sha256()
    for combination in rejected:
        for order in ORDERS:
            margins = necessary_margins(combination, order)
            weights = margin_combination(combination, order)
            weighted_margin = sum(
                weight * margins[name] for name, weight in weights.items()
            )
            summary = exact.bernstein_summary(weighted_margin.numerator)
            if summary.maximum_coefficient.sign() >= 0:
                raise AssertionError((combination, order, summary.maximum_coefficient))
            transcript.update(
                (
                    repr(combination)
                    + "|"
                    + order
                    + "|"
                    + repr(tuple(weights.items()))
                    + "|"
                    + ",".join(map(str, summary.degrees))
                    + "|"
                    + summary.maximum_coefficient.transcript_text()
                    + "\n"
                ).encode()
            )
            chambers.append(
                {
                    "combination": list(combination),
                    "order": order,
                    "margin_weights": weights,
                    "denominator_powers": [
                        weighted_margin.f_power,
                        weighted_margin.a_power,
                    ],
                    "degrees": list(summary.degrees),
                    "power_term_count": summary.power_term_count,
                    "bernstein_coefficient_count": summary.coefficient_count,
                    "maximum_coefficient": summary.maximum_coefficient.as_json(),
                    "maximum_coefficient_float": (
                        summary.maximum_coefficient.to_float()
                    ),
                }
            )

    pruned_exact_cases = len(rejected) * CONTINUATIONS_PER_COMBINATION
    surviving_exact_cases = len(SURVIVORS) * CONTINUATIONS_PER_COMBINATION
    remaining_after_both = (
        surviving_exact_cases - WEAK_THEOREM_EXACT_CASES + WEAK_THEOREM_OVERLAP
    )
    assert pruned_exact_cases == 304
    assert surviving_exact_cases == 80
    assert remaining_after_both == 76
    return {
        "kind": KIND,
        "status": "certified",
        "theorem_scope": THEOREM_SCOPE,
        "threaded_half_tangent": [
            str(exact.TANGENT_LOWER),
            str(exact.TANGENT_UPPER),
        ],
        "carrier_half_tangent": ["0", "1"],
        "total_structural_combinations": TOTAL_STRUCTURAL_COMBINATIONS,
        "continuations_per_combination": CONTINUATIONS_PER_COMBINATION,
        "total_exact_cases": TOTAL_EXACT_CASES,
        "rejected_structural_combinations": len(rejected),
        "pruned_exact_cases": pruned_exact_cases,
        "surviving_combinations": [list(combination) for combination in SURVIVORS],
        "surviving_exact_cases": surviving_exact_cases,
        "weak_theorem_exact_cases": WEAK_THEOREM_EXACT_CASES,
        "weak_theorem_overlap": WEAK_THEOREM_OVERLAP,
        "remaining_after_both": remaining_after_both,
        "root_chamber_count": len(chambers),
        "chambers": chambers,
        "transcript_sha256": transcript.hexdigest(),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--format", choices=("text", "json"), default="text")
    args = parser.parse_args()
    certificate = generate_certificate()
    if args.format == "json":
        print(json.dumps(certificate, indent=2, sort_keys=True))
        return
    worst = max(
        chamber["maximum_coefficient_float"] for chamber in certificate["chambers"]
    )
    print(
        "Green upper-L1 structural pruning certificate: PASS "
        f"root_chambers={certificate['root_chamber_count']} "
        f"exact_cases={certificate['total_exact_cases']}->"
        f"{certificate['surviving_exact_cases']}->"
        f"{certificate['remaining_after_both']} "
        f"worst_coefficient={worst:.12g} "
        f"sha256={certificate['transcript_sha256']}"
    )


if __name__ == "__main__":
    main()
