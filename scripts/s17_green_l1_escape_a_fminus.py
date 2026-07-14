#!/usr/bin/env python3
"""Exact global-angle audit for the lower Green ``L1`` escape-A/``f-`` case.

This checker proves a local branch theorem used by the Green middle-domino
investigation.  Suppose the second carrier square ``D`` uses outside branch
``A`` and the ``A--D`` separator is the negative ``f`` axis.  For either an
``e`` or an ``f`` separator between the threaded square and the first carrier
``A``, the necessary scalar separator gap is strictly negative.  Both outside
conditions on ``A`` are forgotten, so the theorem covers every one of their
six branch pairs.

The threaded half-angle tangent stays in the exact interval

    47/100 <= theta <= 169/250,

while both carrier tangents range over ``[0,1]``.  Six ordered-simplex maps
cover the three-angle domain.  On ``psi < phi`` the proof uses the lower
support

    W >= 1/2 + sin(psi) - y0/cos(psi).

This remains valid even when it is below the carrier edge ``-1/2``.  On
``psi >= phi`` the minimizing support is ``W=1/2``.  Thus no wall-active split
is needed.

After clearing a proved-positive denominator, every one of the twelve
family/order numerators has a nonpositive tensor Bernstein expansion.  Ten
are strictly negative on the closed cube.  For the two ``f<d<a`` cases the
only zero coefficients are the face mapping to ``psi=phi=1``.  There
``cos(psi)=0`` and the wall formula is not used; the adjacent ``f<a<d``
formula has a strictly negative certificate on the same face.  The boundary
handoff is checked explicitly below.

SymPy generates the displayed cleared polynomial, but the shared
:mod:`exact_bernstein` kernel independently converts its rational and
``sqrt(2)`` parts to Bernstein form.  Coefficient signs use exact rational
squaring.  No floating-point value chooses a box or decides a sign.  This is a
branch theorem, not a complete middle-domino proof and not an atlas source.
"""

from __future__ import annotations

import argparse
import math
from dataclasses import dataclass
from fractions import Fraction
from functools import cmp_to_key, lru_cache

import sympy as sp

try:
    import s17_green_l1_branch_pruning as pruning
    import s17_green_l1_central as central
    import s17_green_l1_hard_global as hard_global
    from exact_bernstein import (
        SparsePolynomial,
        bernstein_on_box,
        iter_multi_indices,
    )
except ModuleNotFoundError:  # pragma: no cover - package-style import
    from scripts import s17_green_l1_branch_pruning as pruning
    from scripts import s17_green_l1_central as central
    from scripts import s17_green_l1_hard_global as hard_global
    from scripts.exact_bernstein import (
        SparsePolynomial,
        bernstein_on_box,
        iter_multi_indices,
    )


FA_KINDS = ("e", "f")
ORDERS = hard_global.ORDERS
WALL_ORDERS = tuple(order for order in ORDERS if order.index("d") < order.index("a"))
THEOREM_SCOPE = (
    "lower Green L1 escape-A branch; negative A--D f separator; "
    "F--A separator e or f; global carrier half-angle domain"
)

HALF_ANGLE_LOWER = sp.Rational(47, 100)
HALF_ANGLE_UPPER = sp.Rational(169, 250)

RAW_OUTSIDE_BRANCH_CHOICES_COVERED = 2 * 3 * 2
PRUNED_BRANCH_CHOICES_REMOVED = len(pruning.FA_E_SURVIVORS) + len(
    pruning.FA_F_SURVIVORS
)

EXPECTED_DEGREES: dict[str, dict[str, tuple[int, int, int]]] = {
    "e": {
        "fad": (10, 8, 4),
        "fda": (10, 8, 4),
        "afd": (10, 4, 4),
        "adf": (10, 8, 4),
        "dfa": (10, 4, 4),
        "daf": (10, 8, 4),
    },
    "f": {
        "fad": (10, 6, 4),
        "fda": (10, 6, 2),
        "afd": (10, 2, 4),
        "adf": (10, 6, 2),
        "dfa": (10, 4, 2),
        "daf": (10, 6, 4),
    },
}

WEAK_ORDER = "fda"
ADJACENT_ORDER = "fad"
WEAK_ZERO_INDICES: dict[str, tuple[tuple[int, int, int], ...]] = {
    "e": tuple(
        (first, EXPECTED_DEGREES["e"][WEAK_ORDER][1], third)
        for first in range(EXPECTED_DEGREES["e"][WEAK_ORDER][0] + 1)
        for third in range(EXPECTED_DEGREES["e"][WEAK_ORDER][2] + 1)
    ),
    "f": tuple(
        (first, EXPECTED_DEGREES["f"][WEAK_ORDER][1], third)
        for first in range(EXPECTED_DEGREES["f"][WEAK_ORDER][0] + 1)
        for third in range(EXPECTED_DEGREES["f"][WEAK_ORDER][2] + 1)
    ),
}


@dataclass(frozen=True, slots=True)
class CaseSummary:
    fa_kind: str
    order: str
    support_regime: str
    degrees: tuple[int, int, int]
    coefficient_count: int
    largest_coefficient: pruning.QuadraticCoefficient
    zero_indices: tuple[tuple[int, int, int], ...]
    strict_on_geometric_domain: bool


@dataclass(frozen=True, slots=True)
class BoundaryHandoffSummary:
    weak_order: str
    adjacent_order: str
    weak_cube_axis: int
    weak_cube_endpoint: Fraction
    carrier_half_angles: tuple[sp.Integer, sp.Integer]
    cosine_psi: sp.Integer
    adjacent_support_w: sp.Rational
    weak_zero_counts: tuple[int, int]
    adjacent_cases_strict: bool


@dataclass(frozen=True, slots=True)
class EscapeAFMinusAuditSummary:
    theorem_scope: str
    threaded_half_angle_box: tuple[sp.Rational, sp.Rational]
    raw_outside_branch_choices_covered: int
    pruned_branch_choices_removed: int
    family_order_cases: int
    boundary_handoff: BoundaryHandoffSummary
    cases: tuple[CaseSummary, ...]


def gap_expression(fa_kind: str, order: str) -> sp.Expr:
    """Return a branch-independent upper bound for the zero-slack gap."""

    if fa_kind not in FA_KINDS:
        raise ValueError(f"unknown F--A separator {fa_kind!r}")
    if order not in ORDERS:
        raise ValueError(f"unknown angle order {order!r}")

    theta, phi, psi = sp.symbols("theta phi psi", nonnegative=True)
    positions = {name: order.index(name) for name in order}
    ct, st = pruning.cosine(theta), pruning.sine(theta)
    ca, sa = pruning.cosine(phi), pruning.sine(phi)
    cd, sd = pruning.cosine(psi), pruning.sine(psi)

    # Maximum first-carrier f-coordinate allowed by the F--A separator.
    q = pruning.cosdiff(theta, phi)
    r = pruning.sindiff(theta, phi)
    abs_r = r if positions["f"] >= positions["a"] else -r
    fa_width = sp.Rational(1, 2) + (q + abs_r) / 2
    u_upper = central.A * ct + central.T * st - sp.Rational(1, 2)
    if fa_kind == "e":
        threshold = u_upper - fa_width
        # q X+r Y<=threshold and q>0.  Forget both outside rows and use only
        # -1/2<=Y<=1/2, selecting the endpoint that maximizes X.
        y_relaxed = (
            -sp.Rational(1, 2)
            if positions["f"] >= positions["a"]
            else sp.Rational(1, 2)
        )
        x_upper = (threshold - r * y_relaxed) / q
    else:
        v_choice = (
            sp.Rational(1, 2) - st
            if positions["f"] >= positions["a"]
            else central.U * st + central.T * ct - sp.Rational(1, 2)
        )
        x_upper = q * u_upper - r * v_choice - fa_width

    # Minimum D f-coordinate in outside branch A.  Here
    # s=sin(phi-psi).  For psi>=phi it is nonpositive, so W=1/2 minimizes.
    # For psi<phi it is positive and bottom containment gives W>=w_wall.
    c = pruning.cosdiff(phi, psi)
    s = pruning.sindiff(phi, psi)
    abs_s = s if positions["a"] >= positions["d"] else -s
    z_lower = sp.Rational(1, 2) - cd
    if positions["d"] >= positions["a"]:
        w_lower_support = sp.Rational(1, 2)
    else:
        w_lower_support = sp.Rational(1, 2) + sd - central.Y0 / cd
    q_projection = -central.U * ca - central.T * sa
    d_projection_lower = q_projection + c * z_lower + s * w_lower_support
    ad_width = sp.Rational(1, 2) + (c + abs_s) / 2
    return sp.cancel(x_upper - d_projection_lower - ad_width)


def _expected_denominator(
    fa_kind: str,
    order: str,
    theta: sp.Symbol,
    phi: sp.Symbol,
    psi: sp.Symbol,
) -> sp.Expr:
    """Return the positive denominator paired with the checked numerator."""

    psi_factor = (
        (1 - psi**2) * (1 + psi**2)
        if order in WALL_ORDERS
        else (1 + psi**2) ** 2
    )
    if fa_kind == "f":
        fa_factor = (1 + theta**2) ** 2
    else:
        # These are the two factors in the numerator of cos(theta-phi).
        fa_factor = (
            phi * theta - phi + theta + 1
        ) * (
            phi * theta + phi - theta + 1
        )
    return 17 * (1 + phi**2) * psi_factor * fa_factor


def validate_denominator_factors() -> None:
    """Check the exact algebra behind denominator positivity.

    In a wall regime the formula is used only for ``psi<phi<=1``, hence
    ``1-psi^2>0``.  The two additional ``e`` factors are positive because
    ``0<theta<1`` and ``0<=phi<=1``; the displayed decompositions make this
    elementary rather than a numerical assertion.
    """

    theta, phi = sp.symbols("theta phi", nonnegative=True)
    left = phi * theta - phi + theta + 1
    right = phi * theta + phi - theta + 1
    assert sp.expand(left - ((1 - phi) * (1 + theta) + 2 * phi * theta)) == 0
    assert sp.expand(right - ((1 - theta) * (1 + phi) + 2 * phi * theta)) == 0
    assert 0 < HALF_ANGLE_LOWER < HALF_ANGLE_UPPER < 1


def cleared_cube_numerator(
    fa_kind: str, order: str
) -> tuple[sp.Expr, tuple[sp.Symbol, sp.Symbol, sp.Symbol]]:
    """Generate one cleared numerator and verify its denominator exactly."""

    theta, phi, psi = sp.symbols("theta phi psi", nonnegative=True)
    first, second, third = sp.symbols("first second third", real=True)
    numerator, denominator = sp.fraction(gap_expression(fa_kind, order))

    # SymPy writes the wall denominator with psi^2-1.  Flip the fraction so
    # the numerator is paired with the geometrically positive 1-psi^2.
    if order in WALL_ORDERS:
        numerator, denominator = -numerator, -denominator
    expected = _expected_denominator(fa_kind, order, theta, phi, psi)
    if sp.expand(denominator - expected) != 0:
        raise AssertionError(
            f"{fa_kind}/{order}: unexpected or unproved-positive denominator"
        )

    mapping = hard_global.ordered_map(
        order, theta, phi, psi, first, second, third
    )
    transformed = sp.factor(numerator.subs(mapping, simultaneous=True))
    return transformed, (first, second, third)


def _sparse_quadratic_polynomial(
    polynomial: sp.Expr,
    variables: tuple[sp.Symbol, sp.Symbol, sp.Symbol],
) -> tuple[SparsePolynomial, SparsePolynomial, tuple[int, int, int]]:
    """Split a power polynomial into rational and ``sqrt(2)`` parts.

    Treating ``sqrt(2)`` as an indeterminate here avoids delegating algebraic
    coefficient signs to SymPy.  Expansion must be linear in that
    indeterminate; the actual signs are decided later by exact squaring.
    """

    radical_symbol = sp.Dummy("sqrt2")
    lifted = sp.Poly(
        sp.expand(polynomial.xreplace({central.R2: radical_symbol})),
        *variables,
        radical_symbol,
        domain=sp.QQ,
    )
    if lifted.degree(radical_symbol) > 1:
        raise AssertionError("cleared polynomial is not linear in sqrt(2)")

    rational_terms = []
    radical_terms = []
    for exponent, coefficient in lifted.terms():
        spatial_exponent = exponent[:-1]
        exact = Fraction(int(coefficient.p), int(coefficient.q))
        if exponent[-1] == 0:
            rational_terms.append((spatial_exponent, exact))
        elif exponent[-1] == 1:
            radical_terms.append((spatial_exponent, exact))
        else:  # pragma: no cover - guarded by the degree assertion
            raise AssertionError("unexpected sqrt(2) power")
    degrees = tuple(lifted.degree(variable) for variable in variables)
    return (
        SparsePolynomial(3, rational_terms),
        SparsePolynomial(3, radical_terms),
        degrees,
    )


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
    """Identify the sole non-strict Bernstein face as ``psi=phi=1``."""

    assert zero_indices == WEAK_ZERO_INDICES[fa_kind]
    assert zero_indices == tuple(
        (first, degrees[1], third)
        for first in range(degrees[0] + 1)
        for third in range(degrees[2] + 1)
    )

    theta, phi, psi = sp.symbols("theta phi psi", nonnegative=True)
    first, second, third = sp.symbols("first second third", real=True)
    wall_map = hard_global.ordered_map(
        WEAK_ORDER, theta, phi, psi, first, second, third
    )
    assert sp.expand(wall_map[psi].subs(second, 1) - 1) == 0
    assert sp.expand(wall_map[phi].subs(second, 1) - 1) == 0


@lru_cache(maxsize=None)
def audit_case(fa_kind: str, order: str) -> CaseSummary:
    """Replay one exact family/order tensor Bernstein certificate."""

    if fa_kind not in FA_KINDS:
        raise ValueError(f"unknown F--A separator {fa_kind!r}")
    if order not in ORDERS:
        raise ValueError(f"unknown angle order {order!r}")

    polynomial, variables = cleared_cube_numerator(fa_kind, order)
    rational, radical, degrees = _sparse_quadratic_polynomial(
        polynomial, variables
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
                f"{fa_kind}/{order}: zero face changed to {zero_indices}"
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
        "wall" if order in WALL_ORDERS else "upper-edge",
        degrees,
        len(coefficients),
        largest,
        zero_indices,
        True,
    )


def boundary_handoff_check(
    cases: tuple[CaseSummary, ...] | None = None,
) -> BoundaryHandoffSummary:
    """Discharge the wall formula's ``cos(psi)=0`` closure corner."""

    if cases is None:
        selected = tuple(
            audit_case(fa_kind, order)
            for fa_kind in FA_KINDS
            for order in (WEAK_ORDER, ADJACENT_ORDER)
        )
    else:
        selected = cases
    by_key = {(case.fa_kind, case.order): case for case in selected}

    theta, phi, psi = sp.symbols("theta phi psi", nonnegative=True)
    first, second, third = sp.symbols("first second third", real=True)
    wall_map = hard_global.ordered_map(
        WEAK_ORDER, theta, phi, psi, first, second, third
    )
    adjacent_map = hard_global.ordered_map(
        ADJACENT_ORDER, theta, phi, psi, first, second, third
    )
    assert wall_map[psi].subs(second, 1) == 1
    assert wall_map[phi].subs(second, 1) == 1
    assert adjacent_map[phi].subs(second, 1) == 1
    assert adjacent_map[psi].subs(second, 1) == 1
    assert pruning.cosine(sp.Integer(1)) == 0

    weak_counts = tuple(
        len(by_key[fa_kind, WEAK_ORDER].zero_indices)
        for fa_kind in FA_KINDS
    )
    assert weak_counts == (55, 33)
    adjacent_strict = all(
        by_key[fa_kind, ADJACENT_ORDER].largest_coefficient.is_negative()
        and not by_key[fa_kind, ADJACENT_ORDER].zero_indices
        for fa_kind in FA_KINDS
    )
    assert adjacent_strict
    return BoundaryHandoffSummary(
        WEAK_ORDER,
        ADJACENT_ORDER,
        1,
        Fraction(1),
        (sp.Integer(1), sp.Integer(1)),
        sp.Integer(0),
        sp.Rational(1, 2),
        weak_counts,
        adjacent_strict,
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


def run_audit() -> EscapeAFMinusAuditSummary:
    """Replay all twelve certificates and the boundary handoff."""

    validate_denominator_factors()
    threaded_box = validate_threaded_domain_bridge()
    assert RAW_OUTSIDE_BRANCH_CHOICES_COVERED == 12
    assert PRUNED_BRANCH_CHOICES_REMOVED == 4
    cases = tuple(
        audit_case(fa_kind, order)
        for fa_kind in FA_KINDS
        for order in ORDERS
    )
    assert len(cases) == len(FA_KINDS) * len(ORDERS) == 12
    assert all(case.strict_on_geometric_domain for case in cases)
    handoff = boundary_handoff_check(cases)
    return EscapeAFMinusAuditSummary(
        THEOREM_SCOPE,
        threaded_box,
        RAW_OUTSIDE_BRANCH_CHOICES_COVERED,
        PRUNED_BRANCH_CHOICES_REMOVED,
        len(cases),
        handoff,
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
        f"regime={summary.support_regime} degrees={summary.degrees} "
        f"coefficients={summary.coefficient_count} "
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
            "Green lower-L1 escape-A/f- audit: PASS "
            f"cases={summary.family_order_cases} "
            f"raw_outside_branches={summary.raw_outside_branch_choices_covered} "
            f"pruned_branches={summary.pruned_branch_choices_removed}"
        )
        return
    if arguments.fa_kind is None or arguments.order is None:
        parser.error("provide FA_KIND ORDER or --all")
    validate_denominator_factors()
    validate_threaded_domain_bridge()
    print_case(audit_case(arguments.fa_kind, arguments.order))


if __name__ == "__main__":
    main()
