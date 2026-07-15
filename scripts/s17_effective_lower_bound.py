#!/usr/bin/env python3
"""Audit the effective numerical extraction from the strict s(17) endpoint.

The Green-defect theorem proves that the packing optimum is strictly larger
than (40*sqrt(2)+19)/17.  Jeronimo--Perrucci--Tsigaridas give an explicit
separation bound for a nonzero polynomial minimum on a compact connected
component of a basic closed semialgebraic set.  This script checks the size
parameters of the quadratic packing branch used to apply that theorem.

This is a proof-document replay, not an atlas bound source.
"""

from __future__ import annotations

from dataclasses import dataclass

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


def main() -> None:
    summary = run_audit()
    print("effective s(17) semialgebraic extraction audit: PASS")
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


if __name__ == "__main__":
    main()
