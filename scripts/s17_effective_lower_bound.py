#!/usr/bin/env python3
"""Audit the effective numerical extraction from the strict s(17) endpoint.

The Green-defect theorem proves that the packing optimum is strictly larger
than (40*sqrt(2)+19)/17.  Jeronimo--Perrucci--Tsigaridas give an explicit
separation bound for a nonzero polynomial minimum on a compact connected
component of a basic closed semialgebraic set.  This script checks the size
parameters of the quadratic packing branch used to apply that theorem.

The first encoding keeps all centre coordinates.  A stronger second rung
uses the two translation freedoms and one tight span of an attained optimum
to eliminate three centre coordinates before applying the same theorem.

This is a proof-document replay, not an atlas bound source.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import cache
from math import comb

import sympy as sp


SQUARE_COUNT = 17
PAIR_COUNT = SQUARE_COUNT * (SQUARE_COUNT - 1) // 2

VARIABLE_COUNT = 1 + 4 * SQUARE_COUNT
EQUALITY_COUNT = SQUARE_COUNT
ORIENTATION_INEQUALITY_COUNT = 2 * SQUARE_COUNT
CONTAINMENT_INEQUALITY_COUNT = 4 * SQUARE_COUNT
ORDER_INEQUALITY_COUNT = SQUARE_COUNT - 1
SEPARATION_INEQUALITY_COUNT = PAIR_COUNT
BOUND_INEQUALITY_COUNT = 1
INEQUALITY_COUNT = (
    ORIENTATION_INEQUALITY_COUNT
    + CONTAINMENT_INEQUALITY_COUNT
    + ORDER_INEQUALITY_COUNT
    + SEPARATION_INEQUALITY_COUNT
    + BOUND_INEQUALITY_COUNT
)
POLYNOMIAL_COUNT = EQUALITY_COUNT + INEQUALITY_COUNT

DEGREE_BOUND = 2
COEFFICIENT_BOUND = 150
TILDE_HEIGHT = max(
    COEFFICIENT_BOUND, 2 * VARIABLE_COUNT + 2 * POLYNOMIAL_COUNT
)
JPT_BASE = sp.simplify(
    sp.Rational(2) ** (4 - sp.Rational(VARIABLE_COUNT, 2))
    * TILDE_HEIGHT
    * DEGREE_BOUND**VARIABLE_COUNT
)
JPT_EXPONENT = (
    VARIABLE_COUNT
    * 2**VARIABLE_COUNT
    * DEGREE_BOUND**VARIABLE_COUNT
)
JPT_POWER_OF_TWO_EXPONENT = 77 * JPT_EXPONENT // 2
DYADIC_BASE_EXPONENT = 48
ROOT_DIFFERENCE_DENOMINATOR_BOUND = 17 * (57 + 57)
CONVERSION_POWER_OF_TWO_EXPONENT = 11
DYADIC_INCREMENT_EXPONENT = (
    DYADIC_BASE_EXPONENT * JPT_EXPONENT
    + CONVERSION_POWER_OF_TWO_EXPONENT
)

NORMALIZED_VARIABLE_COUNT = VARIABLE_COUNT - 3
NORMALIZED_INEQUALITY_COUNT = INEQUALITY_COUNT - 3
NORMALIZED_POLYNOMIAL_COUNT = EQUALITY_COUNT + NORMALIZED_INEQUALITY_COUNT
NORMALIZED_TILDE_HEIGHT = max(
    COEFFICIENT_BOUND,
    2 * NORMALIZED_VARIABLE_COUNT + 2 * NORMALIZED_POLYNOMIAL_COUNT,
)
NORMALIZED_JPT_BASE = sp.simplify(
    sp.Rational(2) ** (4 - sp.Rational(NORMALIZED_VARIABLE_COUNT, 2))
    * NORMALIZED_TILDE_HEIGHT
    * DEGREE_BOUND**NORMALIZED_VARIABLE_COUNT
)
NORMALIZED_JPT_EXPONENT = (
    NORMALIZED_VARIABLE_COUNT
    * 2**NORMALIZED_VARIABLE_COUNT
    * DEGREE_BOUND**NORMALIZED_VARIABLE_COUNT
)
NORMALIZED_JPT_POWER_OF_TWO_EXPONENT = 37 * NORMALIZED_JPT_EXPONENT
NORMALIZED_DYADIC_BASE_EXPONENT = 47
NORMALIZED_DYADIC_INCREMENT_EXPONENT = (
    NORMALIZED_DYADIC_BASE_EXPONENT * NORMALIZED_JPT_EXPONENT
    + CONVERSION_POWER_OF_TWO_EXPONENT
)

# A connected-component encoding needs only quadrant selectors for the first
# and last angle frames, rather than two sign inequalities for every frame.
# It also uses JPT Theorem 12 (compact minimizer set) and therefore omits the
# artificial upper bound on R.
CHAMBER_VARIABLE_COUNT = NORMALIZED_VARIABLE_COUNT
CHAMBER_EQUALITY_COUNT = EQUALITY_COUNT
CHAMBER_ORIENTATION_INEQUALITY_COUNT = 2
CHAMBER_CONTAINMENT_INEQUALITY_COUNT = CONTAINMENT_INEQUALITY_COUNT - 3
CHAMBER_INEQUALITY_COUNT = (
    CHAMBER_ORIENTATION_INEQUALITY_COUNT
    + CHAMBER_CONTAINMENT_INEQUALITY_COUNT
    + ORDER_INEQUALITY_COUNT
    + SEPARATION_INEQUALITY_COUNT
)
CHAMBER_POLYNOMIAL_COUNT = CHAMBER_EQUALITY_COUNT + CHAMBER_INEQUALITY_COUNT
CHAMBER_TILDE_HEIGHT = max(
    COEFFICIENT_BOUND,
    2 * CHAMBER_VARIABLE_COUNT + 2 * CHAMBER_POLYNOMIAL_COUNT,
)
CHAMBER_JPT_BASE = CHAMBER_TILDE_HEIGHT * 2**37
CHAMBER_JPT_EXPONENT = 66 * 2**132
CHAMBER_DYADIC_INCREMENT_EXPONENT = (
    47 * CHAMBER_JPT_EXPONENT + CONVERSION_POWER_OF_TWO_EXPONENT
)

# If both bounding spans are tight, a fourth wall contact removes another
# coordinate.  Otherwise rigid-rotation stationarity either supplies one
# affine vertex equality, another wall contact, or an axis-aligned frame.
# The unique-active-vertex case is the worst count and is audited below.
STATIONARY_VARIABLE_COUNT = CHAMBER_VARIABLE_COUNT - 1
STATIONARY_EQUALITY_COUNT = CHAMBER_EQUALITY_COUNT
STATIONARY_INEQUALITY_COUNT = CHAMBER_INEQUALITY_COUNT
STATIONARY_POLYNOMIAL_COUNT = (
    STATIONARY_EQUALITY_COUNT + STATIONARY_INEQUALITY_COUNT
)
STATIONARY_TILDE_HEIGHT = max(
    COEFFICIENT_BOUND,
    2 * STATIONARY_VARIABLE_COUNT + 2 * STATIONARY_POLYNOMIAL_COUNT,
)
STATIONARY_JPT_BASE = sp.simplify(
    STATIONARY_TILDE_HEIGHT * 2 ** sp.Rational(73, 2)
)
STATIONARY_JPT_EXPONENT = 65 * 2**130
STATIONARY_DYADIC_INCREMENT_EXPONENT = (
    46 * STATIONARY_JPT_EXPONENT + CONVERSION_POWER_OF_TWO_EXPONENT
)

# Proposition 10 of Jeronimo--Perrucci--Tsigaridas retains the active-set
# parameter s.  These exact-integer rational logarithm bounds are much sharper
# than the final uniform simplification in their Theorem 1.
PROPOSITION_TEN_LOG_DENOMINATOR = 100_000
PROPOSITION_TEN_OBJECTIVE_TWICE_HEIGHT = 224


@dataclass(frozen=True)
class AuditSummary:
    variable_count: int
    equality_count: int
    inequality_count: int
    polynomial_count: int
    pair_count: int
    order_inequality_count: int
    maximum_constraint_degree: int
    maximum_constraint_coefficient: int
    objective_degree: int
    objective_maximum_coefficient: int
    tilde_height: int
    jpt_base: sp.Expr
    jpt_exponent: int
    jpt_power_of_two_exponent: int
    root_difference_denominator_bound: int
    dyadic_increment_exponent: int


@dataclass(frozen=True)
class PropositionTenRung:
    """One rigorously audited specialization of JPT Proposition 10."""

    name: str
    variable_count: int
    polynomial_count: int
    tilde_height: int
    maximizing_active_count: int
    objective_gap_exponent: int
    additive_increment_exponent: int


@dataclass(frozen=True)
class PropositionTenParameters:
    """The specialized resultant parameters for one active-set size."""

    objective_degree: int
    constraint_degree: int
    objective_height: int
    tilde_height: int
    m1: int
    m2: int
    m3: int
    n1: int
    n2: int
    n3: int


def variables() -> tuple[
    sp.Symbol,
    tuple[sp.Symbol, ...],
    tuple[sp.Symbol, ...],
    tuple[sp.Symbol, ...],
    tuple[sp.Symbol, ...],
]:
    """Return the scaled side, centre, and frame coordinates."""

    side_offset = sp.symbols("R", real=True)
    xs = sp.symbols(f"X0:{SQUARE_COUNT}", real=True)
    ys = sp.symbols(f"Y0:{SQUARE_COUNT}", real=True)
    aa = sp.symbols(f"a0:{SQUARE_COUNT}", real=True)
    bb = sp.symbols(f"b0:{SQUARE_COUNT}", real=True)
    return side_offset, xs, ys, aa, bb


def polynomial_size(
    expression: sp.Expr, generators: tuple[sp.Symbol, ...]
) -> tuple[int, int]:
    """Return total degree and largest absolute integer coefficient."""

    polynomial = sp.Poly(sp.expand(expression), *generators, domain=sp.ZZ)
    return polynomial.total_degree(), max(
        abs(int(value)) for value in polynomial.coeffs()
    )


def cosine_and_sine(
    left: int,
    right: int,
    aa: tuple[sp.Symbol, ...],
    bb: tuple[sp.Symbol, ...],
) -> tuple[sp.Expr, sp.Expr]:
    """Return cos(theta_left-theta_right) and sin of that difference."""

    cosine = aa[left] * aa[right] + bb[left] * bb[right]
    sine = bb[left] * aa[right] - aa[left] * bb[right]
    return cosine, sine


def canonical_constraints() -> tuple[
    tuple[sp.Symbol, ...], tuple[sp.Expr, ...], tuple[sp.Expr, ...], sp.Expr
]:
    """Construct one fixed ordered separating-axis branch.

    The optimal squares are relabelled in nondecreasing frame angle.  Sixteen
    adjacent order inequalities then imply S_ij <= 0 for every i < j.  Each
    canonical pair row uses the left square's first frame axis and the
    positive centre-projection sign.  The other owner/sign choices have the
    same size and are checked by all_branch_separators.
    """

    side_offset, xs, ys, aa, bb = variables()
    generators = (side_offset, *xs, *ys, *aa, *bb)

    equalities = tuple(
        aa[index] ** 2 + bb[index] ** 2 - 1
        for index in range(SQUARE_COUNT)
    )

    inequalities: list[sp.Expr] = []
    for index in range(SQUARE_COUNT):
        inequalities.extend((aa[index], bb[index]))
        halfwidth_scaled_twice = 17 * (aa[index] + bb[index])
        inequalities.extend(
            (
                2 * xs[index] - halfwidth_scaled_twice,
                2 * side_offset
                + 150
                - 2 * xs[index]
                - halfwidth_scaled_twice,
                2 * ys[index] - halfwidth_scaled_twice,
                2 * side_offset
                + 150
                - 2 * ys[index]
                - halfwidth_scaled_twice,
            )
        )

    for left in range(SQUARE_COUNT - 1):
        _, sine = cosine_and_sine(left, left + 1, aa, bb)
        inequalities.append(-sine)

    for left in range(SQUARE_COUNT):
        for right in range(left + 1, SQUARE_COUNT):
            cosine, sine = cosine_and_sine(left, right, aa, bb)
            centre_projection = (
                (xs[right] - xs[left]) * aa[left]
                + (ys[right] - ys[left]) * bb[left]
            )
            inequalities.append(
                2 * centre_projection - 17 * (1 + cosine - sine)
            )

    inequalities.append(10 - side_offset)
    objective = side_offset**2 + 112 * side_offset - 64
    return generators, equalities, tuple(inequalities), objective


def all_branch_separators() -> tuple[sp.Expr, ...]:
    """Return every axis-owner and displacement-sign row for one pair."""

    side_offset, xs, ys, aa, bb = variables()
    del side_offset
    left, right = 0, 1
    cosine, sine = cosine_and_sine(left, right, aa, bb)
    displacement = (xs[right] - xs[left], ys[right] - ys[left])
    axes = (
        (aa[left], bb[left]),
        (-bb[left], aa[left]),
        (aa[right], bb[right]),
        (-bb[right], aa[right]),
    )
    rows: list[sp.Expr] = []
    for axis in axes:
        projection = displacement[0] * axis[0] + displacement[1] * axis[1]
        for centre_sign in (-1, 1):
            rows.append(
                2 * centre_sign * projection - 17 * (1 + cosine - sine)
            )
    return tuple(rows)


def wall_contact_substitutions(
    left_contact: int, bottom_contact: int, top_contact: int
) -> dict[sp.Symbol, sp.Expr]:
    """Return the substitutions for a left/bottom/top-normalized branch."""

    assert bottom_contact != top_contact
    side_offset, xs, ys, aa, bb = variables()
    return {
        xs[left_contact]: sp.Rational(17, 2)
        * (aa[left_contact] + bb[left_contact]),
        ys[bottom_contact]: sp.Rational(17, 2)
        * (aa[bottom_contact] + bb[bottom_contact]),
        ys[top_contact]: side_offset
        + 75
        - sp.Rational(17, 2) * (aa[top_contact] + bb[top_contact]),
    }


def stationary_contact_substitutions(
    left_contact: int, bottom_contact: int, top_contact: int
) -> dict[sp.Symbol, sp.Expr]:
    """Add the unique-active-vertex rigid-rotation equality.

    For a vertically tight bounding span, the derivative of the selected
    top-minus-bottom vertex branch is zero precisely when

        2 (X_top - X_bottom)
        + 17 (a_top - b_top + a_bottom - b_bottom) = 0.

    One of X_top and X_bottom is still free after the three wall contacts,
    since the top and bottom squares are distinct.  Solve for that coordinate.
    """

    substitutions = wall_contact_substitutions(
        left_contact, bottom_contact, top_contact
    )
    _, xs, _, aa, bb = variables()
    tangent = (
        aa[top_contact]
        - bb[top_contact]
        + aa[bottom_contact]
        - bb[bottom_contact]
    )
    half_tangent = sp.Rational(17, 2) * tangent
    if xs[top_contact] in substitutions:
        eliminated = xs[bottom_contact]
        expression = substitutions[xs[top_contact]] + half_tangent
    else:
        eliminated = xs[top_contact]
        expression = xs[bottom_contact] - half_tangent
    substitutions[eliminated] = sp.expand(
        expression.subs(substitutions, simultaneous=True)
    )
    assert len(substitutions) == 4
    return substitutions


def four_wall_contact_substitutions(
    left_contact: int,
    bottom_contact: int,
    top_contact: int,
    right_contact: int,
) -> dict[sp.Symbol, sp.Expr]:
    """Return substitutions when both bounding spans are tight."""

    assert left_contact != right_contact
    substitutions = wall_contact_substitutions(
        left_contact, bottom_contact, top_contact
    )
    side_offset, xs, _, aa, bb = variables()
    substitutions[xs[right_contact]] = (
        side_offset
        + 75
        - sp.Rational(17, 2)
        * (aa[right_contact] + bb[right_contact])
    )
    assert len(substitutions) == 4
    return substitutions


def axis_aligned_contact_substitutions(
    left_contact: int,
    bottom_contact: int,
    top_contact: int,
    axis_index: int,
    *,
    quarter_turn: bool,
) -> dict[sp.Symbol, sp.Expr]:
    """Fix one multiple-active support frame to (1,0) or (0,1)."""

    substitutions = wall_contact_substitutions(
        left_contact, bottom_contact, top_contact
    )
    _, _, _, aa, bb = variables()
    frame_substitutions = {
        aa[axis_index]: sp.Integer(0 if quarter_turn else 1),
        bb[axis_index]: sp.Integer(1 if quarter_turn else 0),
    }
    substitutions = {
        variable: sp.expand(value.subs(frame_substitutions))
        for variable, value in substitutions.items()
    }
    substitutions.update(frame_substitutions)
    assert len(substitutions) == 5
    return substitutions


def constraints_with_substitutions(
    substitutions: dict[sp.Symbol, sp.Expr],
    *,
    endpoint_chamber: bool,
    include_side_bound: bool,
) -> tuple[
    tuple[sp.Symbol, ...], tuple[sp.Expr, ...], tuple[sp.Expr, ...], sp.Expr
]:
    """Construct a packing branch after affine coordinate eliminations."""

    side_offset, xs, ys, aa, bb = variables()
    all_generators = (side_offset, *xs, *ys, *aa, *bb)
    generators = tuple(
        generator
        for generator in all_generators
        if generator not in substitutions
    )
    substituted_equalities = tuple(
        sp.expand(
            (aa[index] ** 2 + bb[index] ** 2 - 1).subs(substitutions)
        )
        for index in range(SQUARE_COUNT)
    )
    equalities = tuple(row for row in substituted_equalities if row != 0)

    inequalities: list[sp.Expr] = []
    if endpoint_chamber:
        inequalities.extend((aa[0] * bb[0], aa[-1] * bb[-1]))
    else:
        for index in range(SQUARE_COUNT):
            inequalities.extend((aa[index], bb[index]))

    for index in range(SQUARE_COUNT):
        halfwidth_scaled_twice = 17 * (aa[index] + bb[index])
        inequalities.extend(
            (
                2 * xs[index] - halfwidth_scaled_twice,
                2 * side_offset
                + 150
                - 2 * xs[index]
                - halfwidth_scaled_twice,
                2 * ys[index] - halfwidth_scaled_twice,
                2 * side_offset
                + 150
                - 2 * ys[index]
                - halfwidth_scaled_twice,
            )
        )

    for left in range(SQUARE_COUNT - 1):
        _, sine = cosine_and_sine(left, left + 1, aa, bb)
        inequalities.append(-sine)

    for left in range(SQUARE_COUNT):
        for right in range(left + 1, SQUARE_COUNT):
            cosine, sine = cosine_and_sine(left, right, aa, bb)
            centre_projection = (
                (xs[right] - xs[left]) * aa[left]
                + (ys[right] - ys[left]) * bb[left]
            )
            inequalities.append(
                2 * centre_projection - 17 * (1 + cosine - sine)
            )

    if include_side_bound:
        inequalities.append(10 - side_offset)
    substituted_inequalities = tuple(
        sp.expand(row.subs(substitutions)) for row in inequalities
    )
    reduced_inequalities = tuple(
        row for row in substituted_inequalities if row != 0
    )
    objective = side_offset**2 + 112 * side_offset - 64
    return generators, equalities, reduced_inequalities, objective


def chamber_normalized_constraints(
    left_contact: int, bottom_contact: int, top_contact: int
) -> tuple[
    tuple[sp.Symbol, ...], tuple[sp.Expr, ...], tuple[sp.Expr, ...], sp.Expr
]:
    """Return the three-wall component-chamber/Theorem 12 encoding."""

    return constraints_with_substitutions(
        wall_contact_substitutions(
            left_contact, bottom_contact, top_contact
        ),
        endpoint_chamber=True,
        include_side_bound=False,
    )


def stationary_normalized_constraints(
    left_contact: int, bottom_contact: int, top_contact: int
) -> tuple[
    tuple[sp.Symbol, ...], tuple[sp.Expr, ...], tuple[sp.Expr, ...], sp.Expr
]:
    """Return the worst-case 65-variable rigid-rotation branch."""

    return constraints_with_substitutions(
        stationary_contact_substitutions(
            left_contact, bottom_contact, top_contact
        ),
        endpoint_chamber=True,
        include_side_bound=False,
    )


def four_wall_normalized_constraints(
    left_contact: int,
    bottom_contact: int,
    top_contact: int,
    right_contact: int,
) -> tuple[
    tuple[sp.Symbol, ...], tuple[sp.Expr, ...], tuple[sp.Expr, ...], sp.Expr
]:
    """Return the 65-variable branch when both spans are tight."""

    return constraints_with_substitutions(
        four_wall_contact_substitutions(
            left_contact, bottom_contact, top_contact, right_contact
        ),
        endpoint_chamber=True,
        include_side_bound=False,
    )


def axis_aligned_normalized_constraints(
    left_contact: int,
    bottom_contact: int,
    top_contact: int,
    axis_index: int,
    *,
    quarter_turn: bool,
) -> tuple[
    tuple[sp.Symbol, ...], tuple[sp.Expr, ...], tuple[sp.Expr, ...], sp.Expr
]:
    """Return a branch with one axis-aligned multiple-active frame."""

    return constraints_with_substitutions(
        axis_aligned_contact_substitutions(
            left_contact,
            bottom_contact,
            top_contact,
            axis_index,
            quarter_turn=quarter_turn,
        ),
        endpoint_chamber=True,
        include_side_bound=False,
    )


def wall_normalized_constraints(
    left_contact: int, bottom_contact: int, top_contact: int
) -> tuple[
    tuple[sp.Symbol, ...], tuple[sp.Expr, ...], tuple[sp.Expr, ...], sp.Expr
]:
    """Eliminate three coordinates using supporting-wall equalities."""

    generators, equalities, inequalities, objective = canonical_constraints()
    substitutions = wall_contact_substitutions(
        left_contact, bottom_contact, top_contact
    )
    reduced_generators = tuple(
        generator for generator in generators if generator not in substitutions
    )
    reduced_equalities = tuple(
        sp.expand(row.subs(substitutions)) for row in equalities
    )
    substituted_inequalities = tuple(
        sp.expand(row.subs(substitutions)) for row in inequalities
    )
    reduced_inequalities = tuple(
        row for row in substituted_inequalities if row != 0
    )
    return reduced_generators, reduced_equalities, reduced_inequalities, objective


def all_wall_normalized_branch_separators(
    left_contact: int, bottom_contact: int, top_contact: int
) -> tuple[tuple[sp.Symbol, ...], tuple[sp.Expr, ...]]:
    """Return every pair/axis/sign row after the wall substitutions."""

    return all_branch_separators_with_substitutions(
        wall_contact_substitutions(
            left_contact, bottom_contact, top_contact
        )
    )


def all_branch_separators_with_substitutions(
    substitutions: dict[sp.Symbol, sp.Expr],
) -> tuple[tuple[sp.Symbol, ...], tuple[sp.Expr, ...]]:
    """Return every pair/axis/sign row after fixed substitutions."""

    side_offset, xs, ys, aa, bb = variables()
    generators = (side_offset, *xs, *ys, *aa, *bb)
    reduced_generators = tuple(
        generator for generator in generators if generator not in substitutions
    )
    rows: list[sp.Expr] = []
    for left in range(SQUARE_COUNT):
        for right in range(left + 1, SQUARE_COUNT):
            cosine, sine = cosine_and_sine(left, right, aa, bb)
            displacement = (xs[right] - xs[left], ys[right] - ys[left])
            axes = (
                (aa[left], bb[left]),
                (-bb[left], aa[left]),
                (aa[right], bb[right]),
                (-bb[right], aa[right]),
            )
            for axis in axes:
                projection = (
                    displacement[0] * axis[0] + displacement[1] * axis[1]
                )
                for centre_sign in (-1, 1):
                    row = (
                        2 * centre_sign * projection
                        - 17 * (1 + cosine - sine)
                    )
                    rows.append(sp.expand(row.subs(substitutions)))
    return reduced_generators, tuple(rows)


@cache
def run_audit() -> AuditSummary:
    """Check the semialgebraic encoding and JPT parameter arithmetic."""

    generators, equalities, inequalities, objective = canonical_constraints()
    assert len(generators) == VARIABLE_COUNT
    assert len(equalities) == EQUALITY_COUNT
    assert len(inequalities) == INEQUALITY_COUNT
    assert len(equalities) + len(inequalities) == POLYNOMIAL_COUNT

    constraint_sizes = tuple(
        polynomial_size(row, generators) for row in (*equalities, *inequalities)
    )
    objective_degree, objective_coefficient = polynomial_size(objective, generators)
    branch_sizes = tuple(
        polynomial_size(row, generators) for row in all_branch_separators()
    )

    maximum_degree = max(degree for degree, _ in constraint_sizes)
    maximum_coefficient = max(coefficient for _, coefficient in constraint_sizes)
    assert maximum_degree <= DEGREE_BOUND
    assert maximum_coefficient == COEFFICIENT_BOUND
    assert objective_degree <= DEGREE_BOUND
    assert objective_coefficient == 112
    assert all(
        degree <= DEGREE_BOUND and coefficient <= 17
        for degree, coefficient in branch_sizes
    )

    assert VARIABLE_COUNT == 69
    assert PAIR_COUNT == 136
    assert EQUALITY_COUNT == 17
    assert INEQUALITY_COUNT == 255
    assert POLYNOMIAL_COUNT == 272
    assert TILDE_HEIGHT == 682
    assert JPT_BASE == 682 * 2**38 * sp.sqrt(2)
    assert JPT_EXPONENT == 69 * 2**138

    # The JPT base is below 2^48 because 682*sqrt(2) < 2^10.
    assert 2 * 682**2 < 2**20
    assert JPT_EXPONENT > 0
    assert bool(JPT_BASE > 1)
    assert 3201 < 57**2
    assert ROOT_DIFFERENCE_DENOMINATOR_BOUND == 1938
    assert (
        ROOT_DIFFERENCE_DENOMINATOR_BOUND
        < 2**CONVERSION_POWER_OF_TWO_EXPONENT
    )
    assert JPT_EXPONENT % 2 == 0
    assert JPT_POWER_OF_TWO_EXPONENT == 77 * 69 * 2**137
    assert DYADIC_INCREMENT_EXPONENT == 3312 * 2**138 + 11
    assert (
        DYADIC_INCREMENT_EXPONENT
        == 1_154_063_564_023_959_747_574_473_420_609_552_707_934_486_539
    )

    # With R=17L-75, the objective is the endpoint's integer polynomial.
    side = sp.symbols("L", real=True)
    assert sp.expand(objective.subs(generators[0], 17 * side - 75)) == sp.expand(
        (17 * side - 19) ** 2 - 3200
    )
    endpoint_offset = 40 * sp.sqrt(2) - 56
    assert sp.expand(objective) == sp.expand(
        (generators[0] - endpoint_offset)
        * (generators[0] + 56 + 40 * sp.sqrt(2))
    )

    return AuditSummary(
        variable_count=VARIABLE_COUNT,
        equality_count=EQUALITY_COUNT,
        inequality_count=INEQUALITY_COUNT,
        polynomial_count=POLYNOMIAL_COUNT,
        pair_count=PAIR_COUNT,
        order_inequality_count=ORDER_INEQUALITY_COUNT,
        maximum_constraint_degree=maximum_degree,
        maximum_constraint_coefficient=maximum_coefficient,
        objective_degree=objective_degree,
        objective_maximum_coefficient=objective_coefficient,
        tilde_height=TILDE_HEIGHT,
        jpt_base=JPT_BASE,
        jpt_exponent=JPT_EXPONENT,
        jpt_power_of_two_exponent=JPT_POWER_OF_TWO_EXPONENT,
        root_difference_denominator_bound=ROOT_DIFFERENCE_DENOMINATOR_BOUND,
        dyadic_increment_exponent=DYADIC_INCREMENT_EXPONENT,
    )


@cache
def run_wall_normalized_audit() -> AuditSummary:
    """Check the stronger three-wall-normalized optimum encoding."""

    # These are the three coincidence types, since the bottom and top
    # contacts are distinct but the left contact may equal either one.
    contact_types = ((0, 1, 2), (0, 0, 1), (0, 1, 0))
    maximum_degree = 0
    maximum_coefficient = 0
    objective_degree = 0
    objective_coefficient = 0

    for left_contact, bottom_contact, top_contact in contact_types:
        generators, equalities, inequalities, objective = (
            wall_normalized_constraints(
                left_contact, bottom_contact, top_contact
            )
        )
        assert len(generators) == NORMALIZED_VARIABLE_COUNT
        assert len(equalities) == EQUALITY_COUNT
        assert len(inequalities) == NORMALIZED_INEQUALITY_COUNT
        assert len(equalities) + len(inequalities) == NORMALIZED_POLYNOMIAL_COUNT

        sizes = tuple(
            polynomial_size(row, generators)
            for row in (*equalities, *inequalities)
        )
        local_objective_degree, local_objective_coefficient = polynomial_size(
            objective, generators
        )
        maximum_degree = max(maximum_degree, *(degree for degree, _ in sizes))
        maximum_coefficient = max(
            maximum_coefficient, *(coefficient for _, coefficient in sizes)
        )
        objective_degree = max(objective_degree, local_objective_degree)
        objective_coefficient = max(
            objective_coefficient, local_objective_coefficient
        )

        branch_generators, branch_rows = all_wall_normalized_branch_separators(
            left_contact, bottom_contact, top_contact
        )
        assert branch_generators == generators
        branch_sizes = tuple(
            polynomial_size(row, branch_generators) for row in branch_rows
        )
        assert all(
            degree <= DEGREE_BOUND and coefficient <= COEFFICIENT_BOUND
            for degree, coefficient in branch_sizes
        )

    assert NORMALIZED_VARIABLE_COUNT == 66
    assert NORMALIZED_INEQUALITY_COUNT == 252
    assert NORMALIZED_POLYNOMIAL_COUNT == 269
    assert maximum_degree == DEGREE_BOUND
    assert maximum_coefficient == COEFFICIENT_BOUND
    assert objective_degree == DEGREE_BOUND
    assert objective_coefficient == 112
    assert NORMALIZED_TILDE_HEIGHT == 670
    assert NORMALIZED_JPT_BASE == 670 * 2**37
    assert NORMALIZED_JPT_EXPONENT == 66 * 2**132
    assert NORMALIZED_JPT_POWER_OF_TWO_EXPONENT == 37 * 66 * 2**132
    assert NORMALIZED_JPT_BASE < 2**NORMALIZED_DYADIC_BASE_EXPONENT
    assert NORMALIZED_JPT_EXPONENT < JPT_EXPONENT
    assert NORMALIZED_JPT_BASE < JPT_BASE
    assert NORMALIZED_DYADIC_INCREMENT_EXPONENT == 3102 * 2**132 + 11
    assert (
        NORMALIZED_DYADIC_INCREMENT_EXPONENT
        == 16_888_894_435_020_017_818_614_208_516_053_519_870_984_203
    )

    return AuditSummary(
        variable_count=NORMALIZED_VARIABLE_COUNT,
        equality_count=EQUALITY_COUNT,
        inequality_count=NORMALIZED_INEQUALITY_COUNT,
        polynomial_count=NORMALIZED_POLYNOMIAL_COUNT,
        pair_count=PAIR_COUNT,
        order_inequality_count=ORDER_INEQUALITY_COUNT,
        maximum_constraint_degree=maximum_degree,
        maximum_constraint_coefficient=maximum_coefficient,
        objective_degree=objective_degree,
        objective_maximum_coefficient=objective_coefficient,
        tilde_height=NORMALIZED_TILDE_HEIGHT,
        jpt_base=NORMALIZED_JPT_BASE,
        jpt_exponent=NORMALIZED_JPT_EXPONENT,
        jpt_power_of_two_exponent=NORMALIZED_JPT_POWER_OF_TWO_EXPONENT,
        root_difference_denominator_bound=ROOT_DIFFERENCE_DENOMINATOR_BOUND,
        dyadic_increment_exponent=NORMALIZED_DYADIC_INCREMENT_EXPONENT,
    )


def _run_component_encoding_audit(*, stationary: bool) -> AuditSummary:
    """Audit the chamber encoding, with optional rotation stationarity."""

    contact_types = ((0, 1, 2), (0, 0, 1), (0, 1, 0))
    maximum_degree = 0
    maximum_coefficient = 0
    objective_degree = 0
    objective_coefficient = 0
    expected_variables = (
        STATIONARY_VARIABLE_COUNT if stationary else CHAMBER_VARIABLE_COUNT
    )
    expected_equalities = (
        STATIONARY_EQUALITY_COUNT if stationary else CHAMBER_EQUALITY_COUNT
    )
    expected_inequalities = (
        STATIONARY_INEQUALITY_COUNT if stationary else CHAMBER_INEQUALITY_COUNT
    )
    expected_polynomials = (
        STATIONARY_POLYNOMIAL_COUNT if stationary else CHAMBER_POLYNOMIAL_COUNT
    )

    for left_contact, bottom_contact, top_contact in contact_types:
        if stationary:
            substitutions = stationary_contact_substitutions(
                left_contact, bottom_contact, top_contact
            )
            generators, equalities, inequalities, objective = (
                stationary_normalized_constraints(
                    left_contact, bottom_contact, top_contact
                )
            )
        else:
            substitutions = wall_contact_substitutions(
                left_contact, bottom_contact, top_contact
            )
            generators, equalities, inequalities, objective = (
                chamber_normalized_constraints(
                    left_contact, bottom_contact, top_contact
                )
            )

        assert len(generators) == expected_variables
        assert len(equalities) == expected_equalities
        assert len(inequalities) == expected_inequalities
        assert len(equalities) + len(inequalities) == expected_polynomials

        # These are the only absolute-orientation selectors.  The adjacent
        # order rows then keep every intermediate frame in the first-quadrant
        # ordered chamber on the connected component containing the optimum.
        _, _, _, aa, bb = variables()
        assert inequalities[0] == aa[0] * bb[0]
        assert inequalities[1] == aa[-1] * bb[-1]

        sizes = tuple(
            polynomial_size(row, generators)
            for row in (*equalities, *inequalities)
        )
        local_objective_degree, local_objective_coefficient = polynomial_size(
            objective, generators
        )
        maximum_degree = max(maximum_degree, *(degree for degree, _ in sizes))
        maximum_coefficient = max(
            maximum_coefficient, *(coefficient for _, coefficient in sizes)
        )
        objective_degree = max(objective_degree, local_objective_degree)
        objective_coefficient = max(
            objective_coefficient, local_objective_coefficient
        )

        branch_generators, branch_rows = (
            all_branch_separators_with_substitutions(substitutions)
        )
        assert branch_generators == generators
        branch_sizes = tuple(
            polynomial_size(row, branch_generators) for row in branch_rows
        )
        assert all(
            degree <= DEGREE_BOUND and coefficient <= COEFFICIENT_BOUND
            for degree, coefficient in branch_sizes
        )

    assert maximum_degree == DEGREE_BOUND
    assert maximum_coefficient == COEFFICIENT_BOUND
    assert objective_degree == DEGREE_BOUND
    assert objective_coefficient == 112

    if stationary:
        assert STATIONARY_VARIABLE_COUNT == 65
        assert STATIONARY_INEQUALITY_COUNT == 219
        assert STATIONARY_POLYNOMIAL_COUNT == 236
        assert STATIONARY_TILDE_HEIGHT == 602
        assert STATIONARY_JPT_BASE == 602 * 2**36 * sp.sqrt(2)
        assert STATIONARY_JPT_EXPONENT == 65 * 2**130
        assert STATIONARY_JPT_BASE < 2**46
        assert (
            STATIONARY_DYADIC_INCREMENT_EXPONENT
            == 2990 * 2**130 + 11
        )
        tilde_height = STATIONARY_TILDE_HEIGHT
        jpt_base = STATIONARY_JPT_BASE
        jpt_exponent = STATIONARY_JPT_EXPONENT
        jpt_power_of_two_exponent = 73 * STATIONARY_JPT_EXPONENT // 2
        dyadic_increment_exponent = STATIONARY_DYADIC_INCREMENT_EXPONENT
    else:
        assert CHAMBER_VARIABLE_COUNT == 66
        assert CHAMBER_INEQUALITY_COUNT == 219
        assert CHAMBER_POLYNOMIAL_COUNT == 236
        assert CHAMBER_TILDE_HEIGHT == 604
        assert CHAMBER_JPT_BASE == 604 * 2**37
        assert CHAMBER_JPT_EXPONENT == 66 * 2**132
        assert CHAMBER_JPT_BASE < 2**47
        assert (
            CHAMBER_DYADIC_INCREMENT_EXPONENT == 3102 * 2**132 + 11
        )
        tilde_height = CHAMBER_TILDE_HEIGHT
        jpt_base = CHAMBER_JPT_BASE
        jpt_exponent = CHAMBER_JPT_EXPONENT
        jpt_power_of_two_exponent = 37 * CHAMBER_JPT_EXPONENT
        dyadic_increment_exponent = CHAMBER_DYADIC_INCREMENT_EXPONENT

    return AuditSummary(
        variable_count=expected_variables,
        equality_count=expected_equalities,
        inequality_count=expected_inequalities,
        polynomial_count=expected_polynomials,
        pair_count=PAIR_COUNT,
        order_inequality_count=ORDER_INEQUALITY_COUNT,
        maximum_constraint_degree=maximum_degree,
        maximum_constraint_coefficient=maximum_coefficient,
        objective_degree=objective_degree,
        objective_maximum_coefficient=objective_coefficient,
        tilde_height=tilde_height,
        jpt_base=jpt_base,
        jpt_exponent=jpt_exponent,
        jpt_power_of_two_exponent=jpt_power_of_two_exponent,
        root_difference_denominator_bound=ROOT_DIFFERENCE_DENOMINATOR_BOUND,
        dyadic_increment_exponent=dyadic_increment_exponent,
    )


@cache
def run_component_chamber_audit() -> AuditSummary:
    """Check the 66-variable endpoint-chamber/Theorem 12 encoding."""

    return _run_component_encoding_audit(stationary=False)


@cache
def run_stationary_audit() -> AuditSummary:
    """Check the worst-case 65-variable rigid-rotation branch."""

    return _run_component_encoding_audit(stationary=True)


@cache
def run_four_wall_audit() -> AuditSummary:
    """Check every contact-coincidence type when both spans are tight."""

    # Restricted-growth representatives of all set partitions of
    # (left,bottom,top,right), subject to left != right and bottom != top.
    contact_types = (
        (0, 0, 1, 1),
        (0, 0, 1, 2),
        (0, 1, 0, 1),
        (0, 1, 0, 2),
        (0, 1, 2, 1),
        (0, 1, 2, 2),
        (0, 1, 2, 3),
    )
    maximum_degree = 0
    maximum_coefficient = 0
    objective_degree = 0
    objective_coefficient = 0
    for left, bottom, top, right in contact_types:
        substitutions = four_wall_contact_substitutions(
            left, bottom, top, right
        )
        generators, equalities, inequalities, objective = (
            four_wall_normalized_constraints(left, bottom, top, right)
        )
        assert len(generators) == 65
        assert len(equalities) == 17
        assert len(inequalities) == 218
        assert len(equalities) + len(inequalities) == 235
        sizes = tuple(
            polynomial_size(row, generators)
            for row in (*equalities, *inequalities)
        )
        local_objective_degree, local_objective_coefficient = polynomial_size(
            objective, generators
        )
        maximum_degree = max(maximum_degree, *(degree for degree, _ in sizes))
        maximum_coefficient = max(
            maximum_coefficient, *(coefficient for _, coefficient in sizes)
        )
        objective_degree = max(objective_degree, local_objective_degree)
        objective_coefficient = max(
            objective_coefficient, local_objective_coefficient
        )
        branch_generators, branch_rows = (
            all_branch_separators_with_substitutions(substitutions)
        )
        assert branch_generators == generators
        assert all(
            degree <= DEGREE_BOUND and coefficient <= COEFFICIENT_BOUND
            for degree, coefficient in (
                polynomial_size(row, branch_generators) for row in branch_rows
            )
        )

    assert maximum_degree == 2
    assert maximum_coefficient == 150
    assert objective_degree == 2
    assert objective_coefficient == 112
    tilde_height = max(150, 2 * 65 + 2 * 235)
    assert tilde_height == 600
    jpt_base = sp.simplify(tilde_height * 2 ** sp.Rational(73, 2))
    return AuditSummary(
        variable_count=65,
        equality_count=17,
        inequality_count=218,
        polynomial_count=235,
        pair_count=PAIR_COUNT,
        order_inequality_count=ORDER_INEQUALITY_COUNT,
        maximum_constraint_degree=maximum_degree,
        maximum_constraint_coefficient=maximum_coefficient,
        objective_degree=objective_degree,
        objective_maximum_coefficient=objective_coefficient,
        tilde_height=tilde_height,
        jpt_base=jpt_base,
        jpt_exponent=STATIONARY_JPT_EXPONENT,
        jpt_power_of_two_exponent=73 * STATIONARY_JPT_EXPONENT // 2,
        root_difference_denominator_bound=ROOT_DIFFERENCE_DENOMINATOR_BOUND,
        dyadic_increment_exponent=(
            46 * STATIONARY_JPT_EXPONENT
            + CONVERSION_POWER_OF_TWO_EXPONENT
        ),
    )


@cache
def run_axis_aligned_audit() -> tuple[AuditSummary, AuditSummary]:
    """Check interior and endpoint axis-aligned multiple-active cases."""

    # The first three representatives cover all relations of the support
    # square to the left contact.  The last two put it at an angle-order
    # endpoint, where its quadrant selector also vanishes.
    cases = (
        (3, 4, 5, 4),
        (4, 4, 5, 4),
        (5, 4, 5, 5),
        (2, 0, 1, 0),
        (2, 15, 16, 16),
    )
    maxima: dict[str, tuple[int, int, int, int]] = {
        "interior": (0, 0, 0, 0),
        "endpoint": (0, 0, 0, 0),
    }
    for left, bottom, top, axis_index in cases:
        kind = "endpoint" if axis_index in (0, SQUARE_COUNT - 1) else "interior"
        expected_inequalities = 218 if kind == "endpoint" else 219
        expected_polynomials = 234 if kind == "endpoint" else 235
        for quarter_turn in (False, True):
            substitutions = axis_aligned_contact_substitutions(
                left,
                bottom,
                top,
                axis_index,
                quarter_turn=quarter_turn,
            )
            generators, equalities, inequalities, objective = (
                axis_aligned_normalized_constraints(
                    left,
                    bottom,
                    top,
                    axis_index,
                    quarter_turn=quarter_turn,
                )
            )
            assert len(generators) == 64
            assert len(equalities) == 16
            assert len(inequalities) == expected_inequalities
            assert len(equalities) + len(inequalities) == expected_polynomials
            sizes = tuple(
                polynomial_size(row, generators)
                for row in (*equalities, *inequalities)
            )
            local_objective_degree, local_objective_coefficient = (
                polynomial_size(objective, generators)
            )
            local_degree = max(degree for degree, _ in sizes)
            local_coefficient = max(coefficient for _, coefficient in sizes)
            old_degree, old_coefficient, old_objective_degree, old_objective_coefficient = (
                maxima[kind]
            )
            maxima[kind] = (
                max(old_degree, local_degree),
                max(old_coefficient, local_coefficient),
                max(old_objective_degree, local_objective_degree),
                max(old_objective_coefficient, local_objective_coefficient),
            )
            branch_generators, branch_rows = (
                all_branch_separators_with_substitutions(substitutions)
            )
            assert branch_generators == generators
            assert all(
                degree <= DEGREE_BOUND and coefficient <= COEFFICIENT_BOUND
                for degree, coefficient in (
                    polynomial_size(row, branch_generators)
                    for row in branch_rows
                )
            )

    summaries: list[AuditSummary] = []
    for kind, polynomial_count, inequality_count in (
        ("interior", 235, 219),
        ("endpoint", 234, 218),
    ):
        degree, coefficient, objective_degree, objective_coefficient = maxima[kind]
        assert (degree, coefficient) == (2, 150)
        assert (objective_degree, objective_coefficient) == (2, 112)
        tilde_height = max(150, 2 * 64 + 2 * polynomial_count)
        jpt_exponent = 64 * 2**128
        summaries.append(
            AuditSummary(
                variable_count=64,
                equality_count=16,
                inequality_count=inequality_count,
                polynomial_count=polynomial_count,
                pair_count=PAIR_COUNT,
                order_inequality_count=ORDER_INEQUALITY_COUNT,
                maximum_constraint_degree=degree,
                maximum_constraint_coefficient=coefficient,
                objective_degree=objective_degree,
                objective_maximum_coefficient=objective_coefficient,
                tilde_height=tilde_height,
                jpt_base=tilde_height * 2**36,
                jpt_exponent=jpt_exponent,
                jpt_power_of_two_exponent=36 * jpt_exponent,
                root_difference_denominator_bound=(
                    ROOT_DIFFERENCE_DENOMINATOR_BOUND
                ),
                dyadic_increment_exponent=(
                    46 * jpt_exponent
                    + CONVERSION_POWER_OF_TWO_EXPONENT
                ),
            )
        )
    return tuple(summaries)


@cache
def rational_log2_numerator(base: int) -> int:
    """Return p with base^Q <= 2^p, using an exact integer power."""

    assert base >= 1
    power = pow(base, PROPOSITION_TEN_LOG_DENOMINATOR)
    numerator = (power - 1).bit_length()
    assert power <= 2**numerator
    return numerator


def proposition_ten_parameters(
    variable_count: int, polynomial_count: int, active_count: int
) -> PropositionTenParameters:
    """Specialize the parameters in JPT Proposition 10 to d=d0=2."""

    assert 0 <= active_count <= variable_count
    tilde_height = max(
        COEFFICIENT_BOUND,
        2 * variable_count + 2 * polynomial_count,
    )
    m1 = comb(variable_count, active_count) * 2**active_count
    m2 = m1
    m3 = (
        comb(variable_count - 1, active_count)
        * 2 ** (active_count + 1)
        if active_count < variable_count
        else 0
    )
    n1 = comb(variable_count + 2, variable_count)
    n2 = n1
    n3 = (variable_count + 1) * (active_count + 1)
    return PropositionTenParameters(
        objective_degree=DEGREE_BOUND,
        constraint_degree=DEGREE_BOUND,
        objective_height=112,
        tilde_height=tilde_height,
        m1=m1,
        m2=m2,
        m3=m3,
        n1=n1,
        n2=n2,
        n3=n3,
    )


@cache
def proposition_ten_row_exponent(
    variable_count: int, polynomial_count: int, active_count: int
) -> int:
    """Bound one exact Proposition 10 envelope by a dyadic power.

    With A=M1=M2, D=M3, N=N1=N2 and P=N3, Proposition 10 specializes to

      B_s = 224^A (2 Ht)^(s A+n D) 2^(n D)
            N^((s+1) A) P^(n D)
            binom(A+N-1,N-1)^(s+1)
            binom(D+P-1,P-1)^n.

    The returned integer E is certified to satisfy B_s <= 2^E.  Every
    logarithm of a fixed base is bounded using an exact Q-th integer power.
    For the two combinatorial factors, use

      binom(M+N-1,N-1) <= (M+1)^(N-1).
    """

    parameters = proposition_ten_parameters(
        variable_count, polynomial_count, active_count
    )
    a_value = parameters.m1
    d_value = parameters.m3
    n_value = parameters.n1
    p_value = parameters.n3
    denominator = PROPOSITION_TEN_LOG_DENOMINATOR
    numerator = (
        rational_log2_numerator(PROPOSITION_TEN_OBJECTIVE_TWICE_HEIGHT)
        * a_value
        + rational_log2_numerator(2 * parameters.tilde_height)
        * (active_count * a_value + variable_count * d_value)
        + denominator * variable_count * d_value
        + rational_log2_numerator(n_value)
        * ((active_count + 1) * a_value)
        + rational_log2_numerator(p_value)
        * variable_count
        * d_value
    )
    exponent = -(-numerator // denominator)

    # A+1 <= 2^bit_length(A), and likewise for D when D is nonzero.
    exponent += (
        (active_count + 1)
        * (n_value - 1)
        * a_value.bit_length()
    )
    if d_value:
        exponent += (
            variable_count
            * (p_value - 1)
            * d_value.bit_length()
        )
    return exponent


@cache
def run_proposition_ten_audit() -> tuple[PropositionTenRung, ...]:
    """Audit the parameter-specific JPT bound for all four encoding rungs."""

    specifications = (
        (
            "generic",
            VARIABLE_COUNT,
            POLYNOMIAL_COUNT,
            46,
            176_022_407_908_087_450_858_865_673_245_812_464,
        ),
        (
            "three_wall",
            NORMALIZED_VARIABLE_COUNT,
            NORMALIZED_POLYNOMIAL_COUNT,
            44,
            6_334_404_415_821_882_573_827_901_770_061_149,
        ),
        (
            "component_chamber",
            CHAMBER_VARIABLE_COUNT,
            CHAMBER_POLYNOMIAL_COUNT,
            44,
            6_292_208_408_982_331_820_914_161_484_136_543,
        ),
        (
            "rigid_rotation",
            STATIONARY_VARIABLE_COUNT,
            STATIONARY_POLYNOMIAL_COUNT,
            43,
            2_069_535_262_282_956_258_118_913_926_535_983,
        ),
    )
    rungs: list[PropositionTenRung] = []
    for (
        name,
        variable_count,
        polynomial_count,
        expected_active_count,
        expected_exponent,
    ) in specifications:
        row_exponents = tuple(
            proposition_ten_row_exponent(
                variable_count, polynomial_count, active_count
            )
            for active_count in range(variable_count + 1)
        )
        maximizing_active_count = max(
            range(variable_count + 1), key=row_exponents.__getitem__
        )
        objective_gap_exponent = row_exponents[maximizing_active_count]
        assert maximizing_active_count == expected_active_count
        assert objective_gap_exponent == expected_exponent
        parameters = proposition_ten_parameters(
            variable_count, polynomial_count, maximizing_active_count
        )
        rungs.append(
            PropositionTenRung(
                name=name,
                variable_count=variable_count,
                polynomial_count=polynomial_count,
                tilde_height=parameters.tilde_height,
                maximizing_active_count=maximizing_active_count,
                objective_gap_exponent=objective_gap_exponent,
                additive_increment_exponent=(
                    objective_gap_exponent
                    + CONVERSION_POWER_OF_TWO_EXPONENT
                ),
            )
        )

    assert all(
        rungs[index + 1].additive_increment_exponent
        < rungs[index].additive_increment_exponent
        for index in range(len(rungs) - 1)
    )
    return tuple(rungs)


@cache
def run_dominated_case_proposition_audit() -> tuple[PropositionTenRung, ...]:
    """Check that the other rotation alternatives beat the worst branch."""

    specifications = (
        (
            "fourth_wall",
            65,
            235,
            43,
            2_069_089_126_257_163_024_134_372_858_562_229,
        ),
        (
            "axis_aligned_interior",
            64,
            235,
            43,
            682_689_318_248_473_135_768_145_571_947_394,
        ),
        (
            "axis_aligned_endpoint",
            64,
            234,
            43,
            682_540_560_219_359_909_930_123_014_549_190,
        ),
    )
    rungs: list[PropositionTenRung] = []
    for name, variable_count, polynomial_count, expected_s, expected_e in specifications:
        exponents = tuple(
            proposition_ten_row_exponent(
                variable_count, polynomial_count, active_count
            )
            for active_count in range(variable_count + 1)
        )
        maximizing_s = max(
            range(variable_count + 1), key=exponents.__getitem__
        )
        exponent = exponents[maximizing_s]
        assert maximizing_s == expected_s
        assert exponent == expected_e
        rung = PropositionTenRung(
            name=name,
            variable_count=variable_count,
            polynomial_count=polynomial_count,
            tilde_height=max(
                COEFFICIENT_BOUND,
                2 * variable_count + 2 * polynomial_count,
            ),
            maximizing_active_count=maximizing_s,
            objective_gap_exponent=exponent,
            additive_increment_exponent=(
                exponent + CONVERSION_POWER_OF_TWO_EXPONENT
            ),
        )
        assert (
            rung.additive_increment_exponent
            < 2_069_535_262_282_956_258_118_913_926_535_994
        )
        rungs.append(rung)
    return tuple(rungs)


def main() -> None:
    summary = run_audit()
    normalized = run_wall_normalized_audit()
    chamber = run_component_chamber_audit()
    stationary = run_stationary_audit()
    fourth_wall = run_four_wall_audit()
    axis_aligned = run_axis_aligned_audit()
    proposition_ten_rungs = run_proposition_ten_audit()
    dominated_rungs = run_dominated_case_proposition_audit()
    print("effective s(17) semialgebraic extraction audit: PASS")
    print("generic branch")
    print(
        f"variables={summary.variable_count} equalities={summary.equality_count} "
        f"inequalities={summary.inequality_count} polynomials={summary.polynomial_count}"
    )
    print(
        f"degree<={summary.maximum_constraint_degree} "
        f"constraint_coeff={summary.maximum_constraint_coefficient} "
        f"objective_coeff={summary.objective_maximum_coefficient}"
    )
    print(
        f"H_tilde={summary.tilde_height} base=682*2^(77/2) "
        f"exponent=69*2^138"
    )
    print("eta = 1 / (682^(69*2^138) * 2^(5313*2^137))")
    print("s(17) >= (19 + sqrt(3200 + eta)) / 17")
    print(
        "simpler consequence: s(17) > Lambda + "
        "2^(-(3312*2^138+11))"
    )
    print(f"dyadic exponent={summary.dyadic_increment_exponent}")
    print("three-wall-normalized optimum branch")
    print(
        f"variables={normalized.variable_count} "
        f"equalities={normalized.equality_count} "
        f"inequalities={normalized.inequality_count} "
        f"polynomials={normalized.polynomial_count}"
    )
    print(
        f"degree<={normalized.maximum_constraint_degree} "
        f"constraint_coeff={normalized.maximum_constraint_coefficient} "
        f"objective_coeff={normalized.objective_maximum_coefficient}"
    )
    print(
        f"H_tilde={normalized.tilde_height} base=670*2^37 "
        f"exponent=66*2^132"
    )
    print("eta_wall = 1 / (670^(66*2^132) * 2^(2442*2^132))")
    print("s(17) >= (19 + sqrt(3200 + eta_wall)) / 17")
    print(
        "stronger consequence: s(17) > Lambda + "
        "2^(-(3102*2^132+11))"
    )
    print(f"stronger dyadic exponent={normalized.dyadic_increment_exponent}")
    print("connected-component chamber branch")
    print(
        f"variables={chamber.variable_count} "
        f"polynomials={chamber.polynomial_count} "
        f"H_tilde={chamber.tilde_height}"
    )
    print("rigid-rotation branch")
    print(
        f"variables={stationary.variable_count} "
        f"polynomials={stationary.polynomial_count} "
        f"H_tilde={stationary.tilde_height}"
    )
    print(
        f"dominated alternatives: fourth_wall=(n={fourth_wall.variable_count},"
        f"m={fourth_wall.polynomial_count}), "
        f"axis_aligned=(n={axis_aligned[0].variable_count},"
        f"m<={axis_aligned[0].polynomial_count})"
    )
    print("JPT Proposition 10 dyadic hierarchy")
    for rung in proposition_ten_rungs:
        print(
            f"{rung.name}: n={rung.variable_count} "
            f"m={rung.polynomial_count} H_tilde={rung.tilde_height} "
            f"max_s={rung.maximizing_active_count} "
            f"G_exponent={rung.objective_gap_exponent} "
            f"additive_exponent={rung.additive_increment_exponent}"
        )
    for rung in dominated_rungs:
        print(
            f"{rung.name} (dominated): n={rung.variable_count} "
            f"m={rung.polynomial_count} "
            f"additive_exponent={rung.additive_increment_exponent}"
        )


if __name__ == "__main__":
    main()
