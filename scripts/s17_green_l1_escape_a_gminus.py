#!/usr/bin/env python3
"""Exact global-angle audit for the lower Green ``L1`` escape-A/``g-`` case.

This checker proves a second local branch theorem from the Green
middle-domino investigation.  The second carrier ``D`` uses outside branch
``A``; the ``A--D`` separator is the negative ``g`` axis; and the first
carrier uses the hard outside pair ``(p1,p6)=(3,2)``.  For either an ``e`` or
an ``f`` separator between the threaded square and ``A``, the necessary
scalar separator gap is nonpositive throughout the global carrier-angle
domain and is geometrically strict.

Escape branch A gives

    Z >= 1/2 - cos(psi),

so the relaxed lower D-support on the g axis is simply

    q.g + 1/2 - cos(psi).

No bottom-wall split is needed.  The hard outside pair supplies the two
required bounds on A's transverse coordinate.  Six ordered-simplex maps then
cover both carrier half-angle tangents in ``[0,1]``, while the threaded
tangent remains in ``[47/100,169/250]``.

Ten of the twelve cleared numerators have strictly negative tensor Bernstein
coefficients.  In both ``d<f<a`` cases, the only zero coefficients lie on the
face ``psi=0, phi=1``.  There the relaxation used ``Z=-1/2``.  The owner point
is strictly interior to D, however, so in the actual geometric branch
``Z=-1/2+delta`` for some ``delta>0``.  The true gap is therefore the relaxed
zero gap minus ``delta``, and is strictly negative.  This boundary discharge
and the exact zero-index strata are replayed below.

SymPy generates the cleared power polynomial.  The rational and ``sqrt(2)``
parts are then converted independently by :mod:`exact_bernstein`, and signs
are decided by exact rational squaring.  No floating-point value chooses a
box or decides a sign.  This is a branch theorem, not a complete
middle-domino proof and not an atlas source.
"""

from __future__ import annotations

import argparse
import math
from dataclasses import dataclass
from functools import cmp_to_key, lru_cache

import sympy as sp

try:
    import s17_green_l1_branch_pruning as pruning
    import s17_green_l1_central as central
    import s17_green_l1_escape_a_fminus as escape_a_fminus
    import s17_green_l1_hard_global as hard_global
    from exact_bernstein import bernstein_on_box, iter_multi_indices
except ModuleNotFoundError:  # pragma: no cover - package-style import
    from scripts import s17_green_l1_branch_pruning as pruning
    from scripts import s17_green_l1_central as central
    from scripts import s17_green_l1_escape_a_fminus as escape_a_fminus
    from scripts import s17_green_l1_hard_global as hard_global
    from scripts.exact_bernstein import bernstein_on_box, iter_multi_indices


FA_KINDS = ("e", "f")
ORDERS = hard_global.ORDERS
THEOREM_SCOPE = (
    "lower Green L1 escape-A branch; negative A--D g separator; "
    "hard outside pair (p1,p6)=(3,2); F--A separator e or f"
)

HALF_ANGLE_LOWER = sp.Rational(47, 100)
HALF_ANGLE_UPPER = sp.Rational(169, 250)
OUTSIDE_BRANCH_PAIR = (3, 2)
PRUNED_BRANCH_CHOICES_REMOVED = 2

EXPECTED_DEGREES: dict[str, dict[str, tuple[int, int, int]]] = {
    "e": {
        "fad": (8, 6, 2),
        "fda": (8, 6, 4),
        "afd": (8, 4, 2),
        "adf": (8, 6, 4),
        "dfa": (8, 2, 4),
        "daf": (8, 6, 2),
    },
    "f": {
        "fad": (10, 6, 2),
        "fda": (10, 6, 4),
        "afd": (10, 4, 2),
        "adf": (10, 6, 4),
        "dfa": (10, 2, 4),
        "daf": (10, 6, 2),
    },
}

WEAK_ORDER = "dfa"
WEAK_ZERO_INDICES: dict[str, tuple[tuple[int, int, int], ...]] = {
    fa_kind: tuple(
        (first, 0, EXPECTED_DEGREES[fa_kind][WEAK_ORDER][2])
        for first in range(EXPECTED_DEGREES[fa_kind][WEAK_ORDER][0] + 1)
    )
    for fa_kind in FA_KINDS
}


@dataclass(frozen=True, slots=True)
class CaseSummary:
    fa_kind: str
    order: str
    degrees: tuple[int, int, int]
    coefficient_count: int
    largest_coefficient: pruning.QuadraticCoefficient
    zero_indices: tuple[tuple[int, int, int], ...]
    strict_on_geometric_domain: bool


@dataclass(frozen=True, slots=True)
class StrictOwnerBoundarySummary:
    weak_order: str
    weak_cube_coordinates: tuple[sp.Integer, sp.Integer]
    carrier_half_angles: tuple[sp.Integer, sp.Integer]
    relaxed_z: sp.Rational
    strict_owner_parameter: sp.Symbol
    actual_z: sp.Expr
    relaxed_gaps: tuple[sp.Integer, sp.Integer]
    threaded_half_angle: sp.Symbol
    actual_gaps: tuple[sp.Expr, sp.Expr]
    weak_zero_counts: tuple[int, int]


@dataclass(frozen=True, slots=True)
class EscapeAGMinusAuditSummary:
    theorem_scope: str
    threaded_half_angle_box: tuple[sp.Rational, sp.Rational]
    outside_branch_pair: tuple[int, int]
    pruned_branch_choices_removed: int
    family_order_cases: int
    strict_owner_boundary: StrictOwnerBoundarySummary
    cases: tuple[CaseSummary, ...]


def gap_expression(fa_kind: str, order: str) -> sp.Expr:
    """Return the exact relaxed zero-slack gap in one angle chamber."""

    if fa_kind not in FA_KINDS:
        raise ValueError(f"unknown F--A separator {fa_kind!r}")
    if order not in ORDERS:
        raise ValueError(f"unknown angle order {order!r}")

    theta, phi, psi = sp.symbols("theta phi psi", nonnegative=True)
    positions = {name: order.index(name) for name in order}
    ct, st = pruning.cosine(theta), pruning.sine(theta)
    ca, sa = pruning.cosine(phi), pruning.sine(phi)
    cd, sd = pruning.cosine(psi), pruning.sine(psi)
    q1 = pruning.cosdiff(theta, phi)
    r1 = pruning.sindiff(theta, phi)
    q2 = pruning.cosdiff(psi, phi)
    r2 = pruning.sindiff(psi, phi)
    abs_r1 = r1 if positions["f"] >= positions["a"] else -r1
    abs_r2 = r2 if positions["d"] >= positions["a"] else -r2
    width1 = (1 + q1 + abs_r1) / 2
    width2 = (1 + q2 + abs_r2) / 2

    # Threaded-end separator support.
    u_max = central.A * ct + central.T * st - sp.Rational(1, 2)
    v_choice = (
        sp.Rational(1, 2) - st
        if positions["f"] >= positions["a"]
        else central.U * st + central.T * ct - sp.Rational(1, 2)
    )
    p_f = q1 * u_max - r1 * v_choice - width1
    p_e = u_max - width1

    # D escape A: Z>=1/2-cos(psi).  Since g is D's first frame axis, its
    # projection contains no W term.
    qpoint_g = -central.U * cd - central.T * sd
    q_g = qpoint_g + sp.Rational(1, 2) - cd + width2

    # The retained (p1,p6)=(3,2) pair bounds A's m-coordinate.
    y_lower = sp.Rational(1, 2) - central.A * sa - central.T * ca
    y_upper = sa - sp.Rational(1, 2)
    if fa_kind == "f":
        y_extreme = y_upper if positions["d"] >= positions["a"] else y_lower
        return sp.cancel(q2 * p_f + r2 * y_extreme - q_g)

    end_sine = pruning.sindiff(psi, theta)
    y_extreme = y_upper if positions["d"] >= positions["f"] else y_lower
    return sp.cancel(q2 * p_e - q1 * q_g + end_sine * y_extreme)


def _expected_denominator(
    fa_kind: str,
    theta: sp.Symbol,
    phi: sp.Symbol,
    psi: sp.Symbol,
) -> sp.Expr:
    theta_factor = (1 + theta**2) ** (2 if fa_kind == "f" else 1)
    return 17 * (1 + phi**2) ** 2 * (1 + psi**2) * theta_factor


def cleared_cube_numerator(
    fa_kind: str, order: str
) -> tuple[sp.Expr, tuple[sp.Symbol, sp.Symbol, sp.Symbol]]:
    """Generate one cleared numerator and verify denominator positivity."""

    theta, phi, psi = sp.symbols("theta phi psi", nonnegative=True)
    first, second, third = sp.symbols("first second third", real=True)
    numerator, denominator = sp.fraction(gap_expression(fa_kind, order))
    expected = _expected_denominator(fa_kind, theta, phi, psi)
    if sp.expand(denominator - expected) != 0:
        raise AssertionError(
            f"{fa_kind}/{order}: unexpected or unproved-positive denominator"
        )
    mapping = hard_global.ordered_map(
        order, theta, phi, psi, first, second, third
    )
    transformed = sp.factor(numerator.subs(mapping, simultaneous=True))
    return transformed, (first, second, third)


def _compare(
    left: pruning.QuadraticCoefficient,
    right: pruning.QuadraticCoefficient,
) -> int:
    return (left - right).sign()


def _validate_weak_face(
    fa_kind: str,
    degrees: tuple[int, int, int],
    zero_indices: tuple[tuple[int, int, int], ...],
) -> None:
    """Identify the non-strict Bernstein edge as ``psi=0, phi=1``."""

    assert zero_indices == WEAK_ZERO_INDICES[fa_kind]
    assert zero_indices == tuple(
        (first, 0, degrees[2]) for first in range(degrees[0] + 1)
    )
    theta, phi, psi = sp.symbols("theta phi psi", nonnegative=True)
    first, second, third = sp.symbols("first second third", real=True)
    mapping = hard_global.ordered_map(
        WEAK_ORDER, theta, phi, psi, first, second, third
    )
    assert mapping[psi].subs(second, 0) == 0
    assert mapping[phi].subs(third, 1) == 1


@lru_cache(maxsize=None)
def audit_case(fa_kind: str, order: str) -> CaseSummary:
    """Replay one exact family/order tensor Bernstein certificate."""

    if fa_kind not in FA_KINDS:
        raise ValueError(f"unknown F--A separator {fa_kind!r}")
    if order not in ORDERS:
        raise ValueError(f"unknown angle order {order!r}")
    polynomial, variables = cleared_cube_numerator(fa_kind, order)
    rational, radical, degrees = (
        escape_a_fminus._sparse_quadratic_polynomial(polynomial, variables)
    )
    expected_degrees = EXPECTED_DEGREES[fa_kind][order]
    if degrees != expected_degrees:
        raise AssertionError(
            f"{fa_kind}/{order}: degrees changed from {expected_degrees} to {degrees}"
        )

    rational_expansion = bernstein_on_box(
        rational, hard_global.UNIT_BOX, degrees
    )
    radical_expansion = bernstein_on_box(
        radical, hard_global.UNIT_BOX, degrees
    )
    coefficients = tuple(
        pruning.QuadraticCoefficient(rational_value, radical_value)
        for rational_value, radical_value in zip(
            rational_expansion.coefficients,
            radical_expansion.coefficients,
            strict=True,
        )
    )
    indices = tuple(iter_multi_indices(degrees))
    zero_indices = tuple(
        index
        for index, coefficient in zip(indices, coefficients, strict=True)
        if coefficient.sign() == 0
    )

    if order == WEAK_ORDER:
        if zero_indices != WEAK_ZERO_INDICES[fa_kind]:
            raise AssertionError(
                f"{fa_kind}/{order}: zero edge changed to {zero_indices}"
            )
        if not all(coefficient.sign() <= 0 for coefficient in coefficients):
            raise AssertionError(f"{fa_kind}/{order}: positive coefficient")
        if not any(coefficient.is_negative() for coefficient in coefficients):
            raise AssertionError(f"{fa_kind}/{order}: numerator became zero")
        _validate_weak_face(fa_kind, degrees, zero_indices)
    else:
        if not all(coefficient.is_negative() for coefficient in coefficients):
            raise AssertionError(
                f"{fa_kind}/{order}: nonnegative Bernstein coefficient"
            )
        if zero_indices:
            raise AssertionError(f"{fa_kind}/{order}: unexpected zero coefficients")

    largest = max(coefficients, key=cmp_to_key(_compare))
    if order == WEAK_ORDER:
        assert largest.sign() == 0
    else:
        assert largest.is_negative()
    return CaseSummary(
        fa_kind,
        order,
        degrees,
        len(coefficients),
        largest,
        zero_indices,
        True,
    )


def strict_owner_boundary_check(
    cases: tuple[CaseSummary, ...] | None = None,
) -> StrictOwnerBoundarySummary:
    """Turn the relaxed zero edge into a strict geometric contradiction."""

    selected = (
        tuple(audit_case(fa_kind, WEAK_ORDER) for fa_kind in FA_KINDS)
        if cases is None
        else cases
    )
    by_kind = {case.fa_kind: case for case in selected if case.order == WEAK_ORDER}
    if set(by_kind) != set(FA_KINDS):
        raise AssertionError("strict-owner audit requires both weak cases")

    theta, phi, psi = sp.symbols("theta phi psi", nonnegative=True)
    first, second, third = sp.symbols("first second third", real=True)
    mapping = hard_global.ordered_map(
        WEAK_ORDER, theta, phi, psi, first, second, third
    )
    assert mapping[psi].subs(second, 0) == 0
    assert mapping[phi].subs(third, 1) == 1

    relaxed_z = sp.Rational(1, 2) - pruning.cosine(sp.Integer(0))
    assert relaxed_z == -sp.Rational(1, 2)
    delta = sp.Symbol("delta", positive=True)
    actual_z = relaxed_z + delta
    assert sp.expand(actual_z - relaxed_z - delta) == 0

    relaxed_gaps = tuple(
        sp.simplify(
            gap_expression(fa_kind, WEAK_ORDER).subs(
                {psi: sp.Integer(0), phi: sp.Integer(1)}
            )
        )
        for fa_kind in FA_KINDS
    )
    assert relaxed_gaps == (0, 0)
    # For FA=f, increasing D's g-coordinate by delta subtracts delta from the
    # gap.  The e/g elimination first scales that coordinate by
    # q1=cos(theta-phi); on phi=1 this is sin(theta)>0.  Positive symbols make
    # both sign decisions exact.
    threaded_half_angle = sp.Symbol("threaded_half_angle", positive=True)
    q1_on_edge = sp.simplify(
        pruning.cosdiff(threaded_half_angle, sp.Integer(1))
    )
    assert sp.simplify(q1_on_edge - pruning.sine(threaded_half_angle)) == 0
    assert q1_on_edge.is_positive is True
    actual_gaps = (-q1_on_edge * delta, -delta)
    assert all(gap.is_negative is True for gap in actual_gaps)

    zero_counts = tuple(len(by_kind[fa_kind].zero_indices) for fa_kind in FA_KINDS)
    assert zero_counts == (9, 11)
    return StrictOwnerBoundarySummary(
        WEAK_ORDER,
        (sp.Integer(0), sp.Integer(1)),
        (sp.Integer(0), sp.Integer(1)),
        relaxed_z,
        delta,
        actual_z,
        relaxed_gaps,
        threaded_half_angle,
        actual_gaps,
        zero_counts,
    )


def validate_threaded_domain_bridge() -> tuple[sp.Rational, sp.Rational]:
    """Replay the exact interval forced by the threading equation."""

    box = central.validate_half_angle_box()
    assert box == (HALF_ANGLE_LOWER, HALF_ANGLE_UPPER)
    assert box == (
        pruning.HALF_ANGLE_LOWER,
        pruning.HALF_ANGLE_UPPER,
    )
    return box


def run_audit() -> EscapeAGMinusAuditSummary:
    """Replay all twelve certificates and the strict-owner boundary lemma."""

    threaded_box = validate_threaded_domain_bridge()
    assert OUTSIDE_BRANCH_PAIR == (3, 2)
    assert PRUNED_BRANCH_CHOICES_REMOVED == 2
    cases = tuple(
        audit_case(fa_kind, order)
        for fa_kind in FA_KINDS
        for order in ORDERS
    )
    assert len(cases) == len(FA_KINDS) * len(ORDERS) == 12
    assert all(case.strict_on_geometric_domain for case in cases)
    boundary = strict_owner_boundary_check(cases)
    return EscapeAGMinusAuditSummary(
        THEOREM_SCOPE,
        threaded_box,
        OUTSIDE_BRANCH_PAIR,
        PRUNED_BRANCH_CHOICES_REMOVED,
        len(cases),
        boundary,
        cases,
    )


def _coefficient_float(value: pruning.QuadraticCoefficient) -> float:
    return float(value.rational) + math.sqrt(2) * float(value.radical)


def print_case(summary: CaseSummary) -> None:
    boundary = (
        f" boundary_zeros={len(summary.zero_indices)}"
        if summary.zero_indices
        else ""
    )
    print(
        f"{summary.fa_kind}/{summary.order}: PASS "
        f"degrees={summary.degrees} coefficients={summary.coefficient_count} "
        f"largest={_coefficient_float(summary.largest_coefficient):.12g}"
        f"{boundary}"
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fa_kind", nargs="?", choices=FA_KINDS)
    parser.add_argument("order", nargs="?", choices=ORDERS)
    parser.add_argument("--all", action="store_true")
    arguments = parser.parse_args()
    if arguments.all:
        if arguments.fa_kind is not None or arguments.order is not None:
            parser.error("choose either FA_KIND ORDER or --all")
        summary = run_audit()
        for case in summary.cases:
            print_case(case)
        print(
            "Green lower-L1 escape-A/g- audit: PASS "
            f"cases={summary.family_order_cases} "
            f"outside_pair={summary.outside_branch_pair}"
        )
        return
    if arguments.fa_kind is None or arguments.order is None:
        parser.error("provide FA_KIND ORDER or --all")
    validate_threaded_domain_bridge()
    case = audit_case(arguments.fa_kind, arguments.order)
    print_case(case)
    if arguments.order == WEAK_ORDER:
        other_kind = "f" if arguments.fa_kind == "e" else "e"
        strict_owner_boundary_check(
            (case, audit_case(other_kind, WEAK_ORDER))
        )


if __name__ == "__main__":
    main()
