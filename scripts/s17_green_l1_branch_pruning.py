#!/usr/bin/env python3
"""Exact F--A branch pruning for the lower Green ``L1`` relaxation.

The lower ``L1`` enumeration initially has 192 branches.  For each fixed
threaded/carrier orientation, the first carrier centre ``(X,Y)`` lies in the
owner square ``[-1/2,1/2]^2`` and satisfies two selected outside branches.
The F--A separator supplies one further half-plane.  Exact Bernstein checks on
the rational half-angle domain

    47/100 <= tan(theta/2) <= 169/250,
    0 <= tan(phi/2) <= 1

prove the following pruning theorem:

* for the ``f`` separator, only ``(p1,p6)=(3,2)`` can survive;
* for the ``e`` separator, only ``(0,1)``, ``(0,2)``, and ``(3,2)`` survive.

The other D-neighbour, A--D-axis, and A--D-sign choices are untouched.  Hence
exactly ``(1+3)*2*4*2 = 64`` branches remain.

All polynomial coefficients lie in ``Q(sqrt(2))``.  SymPy expands the displayed
formulas, but the tensor Bernstein conversion is replayed independently on the
rational and sqrt(2) parts by :mod:`exact_bernstein`; coefficient signs are
then decided by exact rational squaring.  No floating-point sign decision is
used.  This is a local branch-pruning theorem, not an atlas bound source and
not a complete proof of the middle-domino clause.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
from functools import cmp_to_key
from typing import Iterable

import sympy as sp

try:
    from exact_bernstein import SparsePolynomial, bernstein_on_box
except ModuleNotFoundError:  # pragma: no cover - package-style import
    from scripts.exact_bernstein import SparsePolynomial, bernstein_on_box


R2 = sp.sqrt(2)
T = (12 + 2 * R2) / 17
U = (8 * R2 - 3) / 17
A = 1 - U

HALF_ANGLE_LOWER = sp.Rational(47, 100)
HALF_ANGLE_UPPER = sp.Rational(169, 250)
P1_ZERO_CUT = sp.Rational(3, 10)

ORIENTED_ORDERS = ("af", "fa")
FA_F_SURVIVORS = ((3, 2),)
FA_E_SURVIVORS = ((0, 1), (0, 2), (3, 2))
ORIGINAL_BRANCH_COUNT = 192
SURVIVING_BRANCH_COUNT = 64
THEOREM_SCOPE = (
    "lower Green L1 F--A branch pruning only; exact 192-to-64 reduction"
)

SPECIAL_PATCH_CHECK = "af:e_p3_p6_1"
UNIT_BOX = ((Fraction(0), Fraction(1)), (Fraction(0), Fraction(1)))
SPECIAL_PATCHES = (
    ((Fraction(0), Fraction(1, 2)), (Fraction(0), Fraction(1, 2))),
    ((Fraction(0), Fraction(1, 2)), (Fraction(1, 2), Fraction(1))),
    ((Fraction(1, 2), Fraction(1)), (Fraction(1, 2), Fraction(1))),
    ((Fraction(1, 2), Fraction(1)), (Fraction(0), Fraction(1, 4))),
    ((Fraction(1, 2), Fraction(1)), (Fraction(1, 4), Fraction(1, 2))),
)


@dataclass(frozen=True, slots=True)
class QuadraticCoefficient:
    """The exact number ``rational + radical*sqrt(2)``."""

    rational: Fraction
    radical: Fraction

    def __sub__(self, other: QuadraticCoefficient) -> QuadraticCoefficient:
        return QuadraticCoefficient(
            self.rational - other.rational,
            self.radical - other.radical,
        )

    def sign(self) -> int:
        """Return the sign using exact rational arithmetic only."""

        a, b = self.rational, self.radical
        if not b:
            return (a > 0) - (a < 0)
        if not a:
            return (b > 0) - (b < 0)
        if (a > 0) == (b > 0):
            return 1 if a > 0 else -1
        comparison = a * a - 2 * b * b
        if not comparison:
            raise ArithmeticError("nonzero rational multiple of sqrt(2) became rational")
        if a > 0:  # a>0>b: sign follows whether a dominates |b|sqrt(2)
            return 1 if comparison > 0 else -1
        # b>0>a: positive exactly when b*sqrt(2) dominates |a|.
        return 1 if comparison < 0 else -1

    def is_negative(self) -> bool:
        return self.sign() < 0


@dataclass(frozen=True, slots=True)
class CheckSummary:
    name: str
    degrees: tuple[int, int]
    patch_count: int
    coefficient_count: int
    largest_coefficient: QuadraticCoefficient


@dataclass(frozen=True, slots=True)
class PruningSummary:
    theorem_scope: str
    half_angle_box: tuple[sp.Rational, sp.Rational]
    check_summaries: tuple[CheckSummary, ...]
    fa_f_survivors: tuple[tuple[int, int], ...]
    fa_e_survivors: tuple[tuple[int, int], ...]
    original_branch_count: int
    surviving_branch_count: int


def sine(value: sp.Expr) -> sp.Expr:
    return 2 * value / (1 + value**2)


def cosine(value: sp.Expr) -> sp.Expr:
    return (1 - value**2) / (1 + value**2)


def cosdiff(left: sp.Expr, right: sp.Expr) -> sp.Expr:
    return cosine(left) * cosine(right) + sine(left) * sine(right)


def sindiff(left: sp.Expr, right: sp.Expr) -> sp.Expr:
    return sine(left) * cosine(right) - cosine(left) * sine(right)


def ordered_map(
    order: str,
    theta: sp.Symbol,
    phi: sp.Symbol,
    first: sp.Symbol,
    second: sp.Symbol,
) -> dict[sp.Symbol, sp.Expr]:
    """Map the unit square to one of the two theta/phi order triangles."""

    threaded = HALF_ANGLE_LOWER + (
        HALF_ANGLE_UPPER - HALF_ANGLE_LOWER
    ) * first
    if order == "fa":  # theta <= phi
        return {theta: threaded, phi: threaded + (1 - threaded) * second}
    if order == "af":  # phi <= theta
        return {theta: threaded, phi: threaded * second}
    raise ValueError(order)


def separator_supports(
    theta: sp.Expr, phi: sp.Expr, order: str
) -> tuple[sp.Expr, sp.Expr]:
    """Return the exact maximum A projection allowed by FA=f and FA=e."""

    ct, st = cosine(theta), sine(theta)
    q, r = cosdiff(theta, phi), sindiff(theta, phi)
    if order == "af":  # theta>=phi, so r>=0
        abs_r = r
        v_choice = sp.Rational(1, 2) - st
    elif order == "fa":
        abs_r = -r
        v_choice = U * st + T * ct - sp.Rational(1, 2)
    else:
        raise ValueError(order)
    total_width = sp.Rational(1, 2) + (q + abs_r) / 2
    u_upper = A * ct + T * st - sp.Rational(1, 2)
    p_f = q * u_upper - r * v_choice - total_width
    p_e = u_upper - total_width
    return sp.cancel(p_f), sp.cancel(p_e)


def order_expressions(order: str) -> dict[str, sp.Expr]:
    """Return four strict-negative expressions for one orientation order."""

    theta, phi = sp.symbols("theta phi", nonnegative=True)
    p_f, p_e = separator_supports(theta, phi, order)
    c, s = cosine(phi), sine(phi)
    q, r = cosdiff(theta, phi), sindiff(theta, phi)
    p1_f = A * c - T * s
    p1_m = -A * s - T * c

    expressions = {
        # p6 branch 1 requires X>=1/2-cos(phi), contradicting X<=p_f.
        "f_p6_1": p_f - (sp.Rational(1, 2) - c),
        # p1 branch 1 requires X>=p1_f+1/2.
        "f_p1_1": p_f - (p1_f + sp.Rational(1, 2)),
    }

    # For FA=e and p1 branch 1, use only -1/2<=Y<=1/2.  The selected
    # endpoint minimizes qX+rY in the current order chamber.
    y_relaxed = (
        -sp.Rational(1, 2) if order == "af" else sp.Rational(1, 2)
    )
    p1_minimum = q * (p1_f + sp.Rational(1, 2)) + r * y_relaxed
    expressions["e_p1_1"] = p_e - p1_minimum

    # For (p1,p6)=(3,1), X>=1/2-cos(phi).  When r>=0 also use
    # Y>=p1_m+1/2; when r<=0, Y<=1/2 is the minimizing endpoint.
    y_choice = (
        p1_m + sp.Rational(1, 2)
        if order == "af"
        else sp.Rational(1, 2)
    )
    p31_minimum = q * (sp.Rational(1, 2) - c) + r * y_choice
    expressions["e_p3_p6_1"] = p_e - p31_minimum
    return {name: sp.cancel(value) for name, value in expressions.items()}


def p1_zero_expressions() -> tuple[
    tuple[str, sp.Expr, dict[sp.Symbol, sp.Expr]], ...
]:
    """Return the two rational-box checks excluding FA=f branch (0,2)."""

    theta, phi = sp.symbols("theta phi", nonnegative=True)
    first, second = sp.symbols("first second", real=True)
    p_f, _ = separator_supports(theta, phi, "af")
    low_map = {
        theta: HALF_ANGLE_LOWER
        + (HALF_ANGLE_UPPER - HALF_ANGLE_LOWER) * first,
        phi: P1_ZERO_CUT * second,
    }
    low = (
        "f_p1_0_p6_2_phi_low",
        sp.cancel(p_f + sp.Rational(1, 2)),
        low_map,
    )

    p1_f = A * cosine(phi) - T * sine(phi)
    high_map = {phi: P1_ZERO_CUT + (1 - P1_ZERO_CUT) * second}
    high = ("f_p1_0_p6_2_phi_high", sp.cancel(p1_f), high_map)
    return low, high


def _fraction(value: sp.Expr) -> Fraction:
    value = sp.cancel(value)
    if not isinstance(value, sp.Rational):
        raise TypeError(f"expected rational coefficient, received {value!r}")
    return Fraction(int(value.p), int(value.q))


def _split_quadratic(value: sp.Expr) -> QuadraticCoefficient:
    expanded = sp.expand(value)
    radical = sp.expand(expanded).coeff(R2)
    rational = sp.simplify(expanded - radical * R2)
    if sp.simplify(expanded - rational - radical * R2) != 0:
        raise ArithmeticError(f"coefficient is not in Q(sqrt(2)): {value!r}")
    return QuadraticCoefficient(_fraction(rational), _fraction(radical))


def _sparse_quadratic_polynomial(
    polynomial: sp.Expr,
    variables: tuple[sp.Symbol, sp.Symbol],
) -> tuple[SparsePolynomial, SparsePolynomial, tuple[int, int]]:
    expanded = sp.Poly(sp.expand(polynomial), *variables, extension=R2)
    rational_terms = []
    radical_terms = []
    for exponent, coefficient in expanded.terms():
        split = _split_quadratic(coefficient)
        if split.rational:
            rational_terms.append((exponent, split.rational))
        if split.radical:
            radical_terms.append((exponent, split.radical))
    degrees = tuple(expanded.degree(variable) for variable in variables)
    return (
        SparsePolynomial(2, rational_terms),
        SparsePolynomial(2, radical_terms),
        degrees,
    )


def _positive_denominator(
    denominator: sp.Expr,
    theta: sp.Symbol,
    phi: sp.Symbol,
    kind: str,
) -> bool:
    expected = {
        "f": 17 * (1 + phi**2) * (1 + theta**2) ** 2,
        "e": 17 * (1 + phi**2) ** 2 * (1 + theta**2),
        "p1": 17 * (1 + phi**2),
    }[kind]
    return sp.simplify(denominator - expected) == 0


def _patches(name: str) -> tuple[
    tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]], ...
]:
    return SPECIAL_PATCHES if name == SPECIAL_PATCH_CHECK else (UNIT_BOX,)


def _compare(left: QuadraticCoefficient, right: QuadraticCoefficient) -> int:
    return (left - right).sign()


def certify_polynomial(
    name: str,
    expression: sp.Expr,
    mapping: dict[sp.Symbol, sp.Expr],
    denominator_kind: str,
) -> CheckSummary:
    theta, phi = sp.symbols("theta phi", nonnegative=True)
    first, second = sp.symbols("first second", real=True)
    numerator, denominator = sp.fraction(expression)
    if not _positive_denominator(denominator, theta, phi, denominator_kind):
        raise AssertionError(f"{name}: unexpected or unproved-positive denominator")
    transformed = sp.factor(numerator.subs(mapping, simultaneous=True))
    rational, radical, degrees = _sparse_quadratic_polynomial(
        transformed, (first, second)
    )

    coefficients: list[QuadraticCoefficient] = []
    patches = _patches(name)
    for box in patches:
        rational_expansion = bernstein_on_box(rational, box, degrees)
        radical_expansion = bernstein_on_box(radical, box, degrees)
        for rational_value, radical_value in zip(
            rational_expansion.coefficients,
            radical_expansion.coefficients,
            strict=True,
        ):
            coefficient = QuadraticCoefficient(rational_value, radical_value)
            if not coefficient.is_negative():
                raise AssertionError(
                    f"{name}: nonnegative Bernstein coefficient {coefficient} on {box}"
                )
            coefficients.append(coefficient)
    largest = max(coefficients, key=cmp_to_key(_compare))
    return CheckSummary(name, degrees, len(patches), len(coefficients), largest)


def regenerate_checks() -> tuple[CheckSummary, ...]:
    theta, phi = sp.symbols("theta phi", nonnegative=True)
    first, second = sp.symbols("first second", real=True)
    summaries = []
    for order in ORIENTED_ORDERS:
        mapping = ordered_map(order, theta, phi, first, second)
        for short_name, expression in order_expressions(order).items():
            kind = "f" if short_name.startswith("f_") else "e"
            summaries.append(
                certify_polynomial(
                    f"{order}:{short_name}", expression, mapping, kind
                )
            )

    for short_name, expression, mapping in p1_zero_expressions():
        kind = "p1" if short_name.endswith("high") else "f"
        summaries.append(certify_polynomial(short_name, expression, mapping, kind))
    return tuple(summaries)


def survivor_count(
    fa_f_survivors: Iterable[tuple[int, int]] = FA_F_SURVIVORS,
    fa_e_survivors: Iterable[tuple[int, int]] = FA_E_SURVIVORS,
) -> int:
    remaining_branch_pairs = len(tuple(fa_f_survivors)) + len(
        tuple(fa_e_survivors)
    )
    return remaining_branch_pairs * 2 * 4 * 2


def run_audit() -> PruningSummary:
    checks = regenerate_checks()
    if len(checks) != 10:
        raise AssertionError(f"expected 10 pruning checks, received {len(checks)}")
    count = survivor_count()
    if count != SURVIVING_BRANCH_COUNT:
        raise AssertionError(f"survivor count changed: {count}")
    if ORIGINAL_BRANCH_COUNT != 2 * 2 * 4 * 2 * 3 * 2:
        raise AssertionError("original branch inventory changed")
    return PruningSummary(
        THEOREM_SCOPE,
        (HALF_ANGLE_LOWER, HALF_ANGLE_UPPER),
        checks,
        FA_F_SURVIVORS,
        FA_E_SURVIVORS,
        ORIGINAL_BRANCH_COUNT,
        count,
    )


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--quiet", action="store_true")
    arguments = parser.parse_args()
    summary = run_audit()
    if not arguments.quiet:
        for check in summary.check_summaries:
            print(
                f"{check.name}: degrees={check.degrees} patches={check.patch_count} "
                f"coefficients={check.coefficient_count} "
                f"largest={check.largest_coefficient}"
            )
        print(
            "Green lower-L1 F--A branch pruning: PASS "
            f"({summary.original_branch_count}->{summary.surviving_branch_count})"
        )


if __name__ == "__main__":
    main()
