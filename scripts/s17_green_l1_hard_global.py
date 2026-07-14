#!/usr/bin/env python3
"""Exact global-angle audit for the hard lower Green ``L1`` branch.

This checker promotes a genuinely global orientation calculation from the
Green middle-domino investigation.  It keeps the threaded square's
half-angle tangent in the exact interval

    47/100 <= theta <= 169/250,

but lets both carrier half-angle tangents ``phi`` and ``psi`` range over the
whole interval ``[0,1]``.  Six order chambers cover that three-angle domain.
On every chamber the four possible separator pairs

    f/f, e/f, f/g, e/g

give a necessary scalar gap.  After clearing a denominator that is positive
for ``psi>0``, the gap numerator is a polynomial in three unit-cube
coordinates with coefficients in ``Q(sqrt(2))``.  Fixed rational Bernstein
boxes prove every numerator strictly negative.  Two root expansions are only
nonpositive: ``f/f`` and ``e/f`` in the order ``d<f<a``.  Their zero
coefficients lie exactly on the edge mapping to ``psi=0, phi=1``; every point
with ``psi>0`` is still strict.  The whole ``psi=0`` face is separately
impossible from the selected D-neighbour branch and bottom containment.

The fixed cover has 24 family/order cases.  Eight cases require subdivision:
six use two half-cubes and two use the three intervals
``[0,1/2]``, ``[1/2,3/4]``, ``[3/4,1]``.  No floating-point value chooses a
box or decides a sign.  SymPy generates the cleared power polynomial; the
shared :mod:`exact_bernstein` kernel independently converts its rational and
``sqrt(2)`` parts, and exact rational squaring decides coefficient signs.

Within the original lower-``L1`` enumeration the relaxation covers fourteen
outside-branch choices: six each for ``f/f`` and ``e/f``, and the hard
``(p1,p6)=(3,2)`` choice for ``f/g`` and ``e/g``.  This is a branch theorem,
not a complete middle-domino proof and not an atlas bound source.
"""

from __future__ import annotations

import argparse
import itertools
import math
from dataclasses import dataclass
from fractions import Fraction
from functools import cmp_to_key, lru_cache

import sympy as sp

try:
    import s17_green_l1_branch_pruning as pruning
    import s17_green_l1_central as central
    from exact_bernstein import (
        SparsePolynomial,
        bernstein_on_box,
        iter_multi_indices,
    )
except ModuleNotFoundError:  # pragma: no cover - package-style import
    from scripts import s17_green_l1_branch_pruning as pruning
    from scripts import s17_green_l1_central as central
    from scripts.exact_bernstein import (
        SparsePolynomial,
        bernstein_on_box,
        iter_multi_indices,
    )


FAMILIES = ("ff", "ef", "fg", "eg")
ORDERS = tuple("".join(order) for order in itertools.permutations("fad"))
THEOREM_SCOPE = (
    "hard lower Green L1 branch; global carrier half-angle domain; "
    "f/f, e/f, f/g, and e/g separator families"
)
OUTSIDE_BRANCH_MULTIPLICITIES = {"ff": 6, "ef": 6, "fg": 1, "eg": 1}
OUTSIDE_BRANCH_CHOICES_COVERED = 14

HALF_ANGLE_LOWER = sp.Rational(47, 100)
HALF_ANGLE_UPPER = sp.Rational(169, 250)

RationalInterval = tuple[Fraction, Fraction]
RationalBox = tuple[RationalInterval, RationalInterval, RationalInterval]
UNIT_INTERVAL: RationalInterval = (Fraction(0), Fraction(1))
UNIT_BOX: RationalBox = (UNIT_INTERVAL, UNIT_INTERVAL, UNIT_INTERVAL)


def _axis_boxes(axis: int, cuts: tuple[Fraction, ...]) -> tuple[RationalBox, ...]:
    endpoints = (Fraction(0),) + cuts + (Fraction(1),)
    boxes = []
    for lower, upper in zip(endpoints, endpoints[1:]):
        intervals = [UNIT_INTERVAL, UNIT_INTERVAL, UNIT_INTERVAL]
        intervals[axis] = (lower, upper)
        boxes.append(tuple(intervals))
    return tuple(boxes)


Q_HALVES = _axis_boxes(1, (Fraction(1, 2),))
Q_THREE_QUARTERS = _axis_boxes(1, (Fraction(1, 2), Fraction(3, 4)))
R_HALVES = _axis_boxes(2, (Fraction(1, 2),))

# These are proof data, not search output.  Each listed box cover was selected
# during exploration and is now replayed verbatim with exact signs.
PATCH_BOXES: dict[tuple[str, str], tuple[RationalBox, ...]] = {
    ("ff", "adf"): Q_HALVES,
    ("ff", "daf"): Q_HALVES,
    ("ef", "adf"): Q_THREE_QUARTERS,
    ("ef", "daf"): Q_THREE_QUARTERS,
    ("fg", "dfa"): Q_HALVES,
    ("fg", "daf"): R_HALVES,
    ("eg", "dfa"): Q_HALVES,
    ("eg", "daf"): R_HALVES,
}

EXPECTED_DEGREES: dict[str, dict[str, tuple[int, int, int]]] = {
    "ff": {
        "fad": (10, 6, 4),
        "fda": (10, 6, 2),
        "afd": (10, 2, 4),
        "adf": (10, 6, 2),
        "dfa": (10, 4, 2),
        "daf": (10, 6, 4),
    },
    "ef": {
        "fad": (10, 8, 4),
        "fda": (10, 8, 4),
        "afd": (10, 4, 4),
        "adf": (10, 8, 4),
        "dfa": (10, 4, 4),
        "daf": (10, 8, 4),
    },
    "fg": {
        "fad": (12, 8, 4),
        "fda": (12, 8, 4),
        "afd": (12, 4, 4),
        "adf": (12, 8, 4),
        "dfa": (12, 4, 4),
        "daf": (12, 8, 4),
    },
    "eg": {
        "fad": (10, 8, 4),
        "fda": (10, 8, 4),
        "afd": (10, 4, 4),
        "adf": (10, 8, 4),
        "dfa": (10, 4, 4),
        "daf": (10, 8, 4),
    },
}

WEAK_ZERO_INDICES: dict[
    tuple[str, str], tuple[tuple[int, int, int], ...]
] = {
    ("ff", "dfa"): tuple((index, 0, 2) for index in range(11)),
    ("ef", "dfa"): tuple((index, 0, 4) for index in range(11)),
}


@dataclass(frozen=True, slots=True)
class PsiZeroBoundarySummary:
    d_neighbour_w_upper: sp.Expr
    carrier_w_lower: sp.Expr
    bottom_required_height: sp.Expr
    available_height: sp.Expr
    height_slack: pruning.QuadraticCoefficient


@dataclass(frozen=True, slots=True)
class CaseSummary:
    family: str
    order: str
    degrees: tuple[int, int, int]
    patch_count: int
    coefficient_count: int
    largest_coefficient: pruning.QuadraticCoefficient
    zero_indices: tuple[tuple[int, int, int], ...]
    strict_for_positive_psi: bool


@dataclass(frozen=True, slots=True)
class GlobalHardAuditSummary:
    theorem_scope: str
    threaded_half_angle_box: tuple[sp.Rational, sp.Rational]
    outside_branch_choices_covered: int
    family_order_cases: int
    psi_zero_boundary: PsiZeroBoundarySummary
    cases: tuple[CaseSummary, ...]


def ordered_map(
    order: str,
    theta: sp.Symbol,
    phi: sp.Symbol,
    psi: sp.Symbol,
    first: sp.Symbol,
    second: sp.Symbol,
    third: sp.Symbol,
) -> dict[sp.Symbol, sp.Expr]:
    """Map the unit cube onto one global angle-order chamber.

    ``theta`` is threaded through its rational interval.  The other two
    tangents range over ``[0,1]`` while respecting ``order``.  Ties occur on
    shared cube faces and are included in every certificate.
    """

    if order not in ORDERS:
        raise ValueError(f"unknown angle order {order!r}")
    threaded = HALF_ANGLE_LOWER + (
        HALF_ANGLE_UPPER - HALF_ANGLE_LOWER
    ) * first
    by_name = {"f": theta, "a": phi, "d": psi}
    result: dict[sp.Symbol, sp.Expr] = {theta: threaded}
    position = order.index("f")
    if position == 0:
        middle = threaded + (1 - threaded) * second
        upper = middle + (1 - middle) * third
        result[by_name[order[1]]] = middle
        result[by_name[order[2]]] = upper
    elif position == 1:
        result[by_name[order[0]]] = threaded * second
        result[by_name[order[2]]] = threaded + (1 - threaded) * third
    else:
        middle = threaded * second
        lower = middle * third
        result[by_name[order[1]]] = middle
        result[by_name[order[0]]] = lower
    return result


def gap_expression(family: str, order: str) -> sp.Expr:
    """Return the exact necessary separator gap in one order chamber."""

    if family not in FAMILIES:
        raise ValueError(f"unknown separator family {family!r}")
    if order not in ORDERS:
        raise ValueError(f"unknown angle order {order!r}")

    theta, phi, psi = sp.symbols("theta phi psi", nonnegative=True)
    positions = {name: order.index(name) for name in order}

    ct, st = pruning.cosine(theta), pruning.sine(theta)
    ca, sa = pruning.cosine(phi), pruning.sine(phi)
    cd, sd = pruning.cosine(psi), pruning.sine(psi)
    q1, r1 = pruning.cosdiff(theta, phi), pruning.sindiff(theta, phi)
    q2, r2 = pruning.cosdiff(psi, phi), pruning.sindiff(psi, phi)
    abs_r1 = r1 if positions["f"] >= positions["a"] else -r1
    abs_r2 = r2 if positions["d"] >= positions["a"] else -r2
    width1 = (1 + q1 + abs_r1) / 2
    width2 = (1 + q2 + abs_r2) / 2

    # Threaded-end separator supports, after maximizing over its carrier chart.
    u_max = central.A * ct + central.T * st - sp.Rational(1, 2)
    v_choice = (
        sp.Rational(1, 2) - st
        if positions["f"] >= positions["a"]
        else central.U * st + central.T * ct - sp.Rational(1, 2)
    )
    p_f = q1 * u_max - r1 * v_choice - width1
    p_e = u_max - width1

    # Hard D-neighbour branch B and the bottom-containment support.
    w_max = sd - sp.Rational(1, 2)
    z_min = (
        cd / sd
        + sp.Rational(1, 2)
        - cd
        - central.Y0 / sd
    )
    qpoint_f = -central.U * ca - central.T * sa
    qpoint_g = -central.U * cd - central.T * sd
    q_f = qpoint_f + q2 * z_min - r2 * w_max + width2
    q_g = qpoint_g + z_min + width2

    y_lower = (
        sp.Rational(1, 2)
        - central.A * sa
        - central.T * ca
    )
    y_upper = sa - sp.Rational(1, 2)

    if family == "ff":
        # No first-carrier singleton exclusion is used.
        return sp.cancel(p_f - q_f)
    if family == "ef":
        # Forget both singleton exclusions and retain only -1/2 <= Y <= 1/2.
        y_extreme = (
            -sp.Rational(1, 2)
            if positions["f"] >= positions["a"]
            else sp.Rational(1, 2)
        )
        return sp.cancel(p_e - q1 * q_f - r1 * y_extreme)
    if family == "fg":
        # The hard outside pair (p1,p6)=(3,2) supplies these Y bounds.
        y_extreme = y_upper if positions["d"] >= positions["a"] else y_lower
        return sp.cancel(q2 * p_f + r2 * y_extreme - q_g)

    end_sine = pruning.sindiff(psi, theta)
    y_extreme = y_upper if positions["d"] >= positions["f"] else y_lower
    return sp.cancel(q2 * p_e - q1 * q_g + end_sine * y_extreme)


def _expected_denominator(
    family: str,
    theta: sp.Symbol,
    phi: sp.Symbol,
    psi: sp.Symbol,
) -> sp.Expr:
    common = 68 * psi * (1 + psi**2)
    if family == "ff":
        return common * (1 + phi**2) * (1 + theta**2) ** 2
    if family in ("ef", "eg"):
        return common * (1 + phi**2) ** 2 * (1 + theta**2)
    if family == "fg":
        return common * (1 + phi**2) ** 2 * (1 + theta**2) ** 2
    raise ValueError(family)


def cleared_cube_numerator(
    family: str, order: str
) -> tuple[sp.Expr, tuple[sp.Symbol, sp.Symbol, sp.Symbol]]:
    """Return the cube polynomial after checking denominator positivity.

    The checked denominator has a single potentially zero factor, ``psi``.
    It is strictly positive throughout the geometric domain ``psi>0``.  The
    excluded face ``psi=0`` is discharged by :func:`psi_zero_boundary_check`.
    """

    theta, phi, psi = sp.symbols("theta phi psi", nonnegative=True)
    first, second, third = sp.symbols("first second third", real=True)
    numerator, denominator = sp.fraction(gap_expression(family, order))
    expected = _expected_denominator(family, theta, phi, psi)
    if sp.expand(denominator - expected) != 0:
        raise AssertionError(
            f"{family}/{order}: unexpected or unproved-positive denominator"
        )
    mapping = ordered_map(
        order, theta, phi, psi, first, second, third
    )
    transformed = sp.factor(numerator.subs(mapping, simultaneous=True))
    return transformed, (first, second, third)


def _sparse_quadratic_polynomial(
    polynomial: sp.Expr,
    variables: tuple[sp.Symbol, sp.Symbol, sp.Symbol],
) -> tuple[SparsePolynomial, SparsePolynomial, tuple[int, int, int]]:
    """Split a SymPy polynomial into exact rational and radical parts."""

    expanded = sp.Poly(
        sp.expand(polynomial), *variables, extension=central.R2
    )
    rational_terms = []
    radical_terms = []
    for exponent, coefficient in expanded.terms():
        # Reuse the exact Q(sqrt(2)) parser and sign type from the independent
        # branch-pruning replay; do not create a second arithmetic kernel.
        split = pruning._split_quadratic(coefficient)
        if split.rational:
            rational_terms.append((exponent, split.rational))
        if split.radical:
            radical_terms.append((exponent, split.radical))
    degrees = tuple(expanded.degree(variable) for variable in variables)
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


def _coefficients_on_box(
    rational: SparsePolynomial,
    radical: SparsePolynomial,
    degrees: tuple[int, int, int],
    box: RationalBox,
) -> tuple[pruning.QuadraticCoefficient, ...]:
    rational_expansion = bernstein_on_box(rational, box, degrees)
    radical_expansion = bernstein_on_box(radical, box, degrees)
    return tuple(
        pruning.QuadraticCoefficient(rational_value, radical_value)
        for rational_value, radical_value in zip(
            rational_expansion.coefficients,
            radical_expansion.coefficients,
            strict=True,
        )
    )


def validate_threaded_domain_bridge() -> tuple[sp.Rational, sp.Rational]:
    """Replay, rather than assume, the threaded-angle interval bridge."""

    box = central.validate_half_angle_box()
    assert box == (HALF_ANGLE_LOWER, HALF_ANGLE_UPPER)
    assert box == (
        pruning.HALF_ANGLE_LOWER,
        pruning.HALF_ANGLE_UPPER,
    )
    return box


def psi_zero_boundary_check() -> PsiZeroBoundarySummary:
    """Exclude the denominator face ``psi=0`` by exact geometry.

    In hard D-neighbour branch B, ``W <= sin(psi)-1/2``.  The carrier box
    always has ``W >= -1/2``, so at ``psi=0`` necessarily ``W=-1/2``.
    Bottom containment requires

        y0 + W >= (cos(psi)+sin(psi))/2 = 1/2,

    hence ``y0>=1``.  But ``y0=sqrt(2)-1/2<1``.  The final sign is decided by
    the same exact rational-squaring arithmetic as the Bernstein coefficients.
    """

    zero = sp.Integer(0)
    sine_zero = pruning.sine(zero)
    cosine_zero = pruning.cosine(zero)
    assert sine_zero == 0
    assert cosine_zero == 1

    d_neighbour_w_upper = sine_zero - sp.Rational(1, 2)
    carrier_w_lower = -sp.Rational(1, 2)
    assert d_neighbour_w_upper == carrier_w_lower
    bottom_required_height = (cosine_zero + sine_zero) / 2 - carrier_w_lower
    assert bottom_required_height == 1
    available_height = central.Y0
    slack_expression = sp.expand(available_height - bottom_required_height)
    height_slack = pruning._split_quadratic(slack_expression)
    assert height_slack == pruning.QuadraticCoefficient(
        Fraction(-3, 2), Fraction(1)
    )
    assert height_slack.is_negative()
    return PsiZeroBoundarySummary(
        d_neighbour_w_upper,
        carrier_w_lower,
        bottom_required_height,
        available_height,
        height_slack,
    )


def _validate_weak_zero_stratum(
    family: str,
    order: str,
    degrees: tuple[int, int, int],
    zero_indices: tuple[tuple[int, int, int], ...],
) -> None:
    """Identify the only non-strict Bernstein stratum exactly.

    All coefficients outside ``zero_indices`` are negative.  Tensor Bernstein
    basis functions are nonnegative on the closed cube and strictly positive
    away from their endpoint faces.  Since the zeros are exactly
    ``(i,0,max_k)``, the polynomial can vanish only when ``second=0`` and
    ``third=1``.  In order ``d<f<a`` this maps to ``psi=0, phi=1``.  In
    particular every point with ``psi>0`` has a strictly negative numerator,
    including all angle ties and outer cube faces.
    """

    assert (family, order) in WEAK_ZERO_INDICES
    assert order == "dfa"
    assert zero_indices == tuple(
        (index, 0, degrees[2]) for index in range(degrees[0] + 1)
    )

    theta, phi, psi = sp.symbols("theta phi psi", nonnegative=True)
    first, second, third = sp.symbols("first second third", real=True)
    mapping = ordered_map(
        order, theta, phi, psi, first, second, third
    )
    assert sp.expand(mapping[psi] - mapping[theta] * second) == 0
    assert mapping[psi].subs(second, 0) == 0
    assert sp.expand(mapping[phi].subs(third, 1) - 1) == 0


@lru_cache(maxsize=None)
def audit_case(family: str, order: str) -> CaseSummary:
    """Replay one exact family/order Bernstein certificate."""

    if family not in FAMILIES:
        raise ValueError(f"unknown separator family {family!r}")
    if order not in ORDERS:
        raise ValueError(f"unknown angle order {order!r}")

    polynomial, variables = cleared_cube_numerator(family, order)
    rational, radical, degrees = _sparse_quadratic_polynomial(
        polynomial, variables
    )
    expected_degrees = EXPECTED_DEGREES[family][order]
    if degrees != expected_degrees:
        raise AssertionError(
            f"{family}/{order}: degrees changed from {expected_degrees} to {degrees}"
        )

    weak_indices = WEAK_ZERO_INDICES.get((family, order))
    boxes = PATCH_BOXES.get((family, order), (UNIT_BOX,))
    all_coefficients: list[pruning.QuadraticCoefficient] = []
    observed_zero_indices: tuple[tuple[int, int, int], ...] = ()
    for box_index, box in enumerate(boxes):
        coefficients = _coefficients_on_box(
            rational, radical, degrees, box
        )
        all_coefficients.extend(coefficients)
        if weak_indices is None:
            if not all(coefficient.is_negative() for coefficient in coefficients):
                raise AssertionError(
                    f"{family}/{order}: nonnegative coefficient on patch {box}"
                )
            continue

        if boxes != (UNIT_BOX,) or box_index != 0:
            raise AssertionError("weak-edge audit must use the root cube")
        indices = tuple(iter_multi_indices(degrees))
        observed_zero_indices = tuple(
            index
            for index, coefficient in zip(indices, coefficients, strict=True)
            if coefficient.sign() == 0
        )
        if observed_zero_indices != weak_indices:
            raise AssertionError(
                f"{family}/{order}: zero stratum changed to "
                f"{observed_zero_indices}"
            )
        if not all(coefficient.sign() <= 0 for coefficient in coefficients):
            raise AssertionError(
                f"{family}/{order}: positive coefficient on weak root cube"
            )
        if not any(coefficient.is_negative() for coefficient in coefficients):
            raise AssertionError(f"{family}/{order}: numerator became identically zero")
        _validate_weak_zero_stratum(
            family, order, degrees, observed_zero_indices
        )

    largest = max(all_coefficients, key=cmp_to_key(_compare))
    if weak_indices is None:
        assert largest.is_negative()
    else:
        assert largest.sign() == 0
    return CaseSummary(
        family,
        order,
        degrees,
        len(boxes),
        len(all_coefficients),
        largest,
        observed_zero_indices,
        True,
    )


def run_audit() -> GlobalHardAuditSummary:
    """Replay all 24 certificates and the two exact domain bridges."""

    threaded_box = validate_threaded_domain_bridge()
    psi_zero = psi_zero_boundary_check()
    assert sum(OUTSIDE_BRANCH_MULTIPLICITIES.values()) == (
        OUTSIDE_BRANCH_CHOICES_COVERED
    )
    cases = tuple(
        audit_case(family, order)
        for family in FAMILIES
        for order in ORDERS
    )
    assert len(cases) == len(FAMILIES) * len(ORDERS) == 24
    assert all(case.strict_for_positive_psi for case in cases)
    return GlobalHardAuditSummary(
        THEOREM_SCOPE,
        threaded_box,
        OUTSIDE_BRANCH_CHOICES_COVERED,
        len(cases),
        psi_zero,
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
        f"{summary.family}/{summary.order}: PASS "
        f"degrees={summary.degrees} patches={summary.patch_count} "
        f"coefficients={summary.coefficient_count} "
        f"largest={_coefficient_float(summary.largest_coefficient):.12g}"
        f"{boundary}"
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("family", nargs="?", choices=FAMILIES)
    parser.add_argument("order", nargs="?", choices=ORDERS)
    parser.add_argument("--all", action="store_true")
    arguments = parser.parse_args()
    if arguments.all:
        if arguments.family is not None or arguments.order is not None:
            parser.error("choose either FAMILY ORDER or --all")
        summary = run_audit()
        for case in summary.cases:
            print_case(case)
        print(
            "Green hard lower-L1 global-angle audit: PASS "
            f"cases={summary.family_order_cases} "
            f"outside_branches={summary.outside_branch_choices_covered}"
        )
        return
    if arguments.family is None or arguments.order is None:
        parser.error("provide FAMILY ORDER or --all")
    validate_threaded_domain_bridge()
    psi_zero_boundary_check()
    print_case(audit_case(arguments.family, arguments.order))


if __name__ == "__main__":
    main()
