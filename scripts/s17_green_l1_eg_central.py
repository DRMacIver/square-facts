#!/usr/bin/env python3
"""Exact six-simplex replay for the central hard lower-``L1`` ``e/g`` case.

The scope is deliberately local: this covers the ``e_F`` / ``g_D``
separator pair in the hard lower Green ``L1`` branch when all three
half-angle tangents lie in the central box certified by
``s17_green_l1_central.py``.  It is not a full middle-domino theorem.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass

import sympy as sp

import s17_green_l1_central as central


ORDER_NAMES = ("fad", "fda", "afd", "adf", "dfa", "daf")
THEOREM_SCOPE = (
    "hard lower L1 branch only; central half-angle box; e/g separator family"
)

LARGEST_A = (
    -sp.Rational(17263597088690921743545187, 82031250000000000000000)
    + sp.Rational(2030306862109384359587871, 13671875000000000000000)
    * central.R2
)
LARGEST_B = (
    -sp.Rational(40822039562869974771409, 250000000000000000000)
    + sp.Rational(14403646719077892594591, 125000000000000000000)
    * central.R2
)

EXPECTED_SUMMARIES = {
    "fad": ((10, 8, 4), 495, LARGEST_A),
    "fda": ((10, 8, 4), 495, LARGEST_A),
    "afd": ((10, 6, 4), 385, LARGEST_A),
    "dfa": ((10, 6, 4), 385, LARGEST_A),
    "adf": ((10, 6, 2), 231, LARGEST_B),
    "daf": ((10, 6, 2), 231, LARGEST_B),
}


@dataclass(frozen=True)
class EGOrderSummary:
    theorem_scope: str
    order: str
    degrees: tuple[int, int, int]
    coefficient_count: int
    largest_coefficient: sp.Expr


def cosine_difference(left: sp.Symbol, right: sp.Symbol) -> sp.Expr:
    return central.half_cosine(left) * central.half_cosine(
        right
    ) + central.half_sine(left) * central.half_sine(right)


def sine_difference(left: sp.Symbol, right: sp.Symbol) -> sp.Expr:
    return central.half_sine(left) * central.half_cosine(
        right
    ) - central.half_cosine(left) * central.half_sine(right)


def bernstein_3d(
    polynomial: sp.Expr,
    variables: tuple[sp.Symbol, sp.Symbol, sp.Symbol],
) -> tuple[tuple[tuple[sp.Expr, ...], ...], ...]:
    """Convert a power tensor on the unit cube to Bernstein form."""

    poly = sp.Poly(sp.expand(polynomial), *variables, extension=central.R2)
    first_degree, second_degree, third_degree = (
        poly.degree(variable) for variable in variables
    )
    powers = {
        (i, j, k): poly.coeff_monomial(
            variables[0] ** i * variables[1] ** j * variables[2] ** k
        )
        for i in range(first_degree + 1)
        for j in range(second_degree + 1)
        for k in range(third_degree + 1)
    }

    # The Bernstein transform is a tensor product.  Applying its three
    # one-dimensional factors successively avoids a large repeated triple sum.
    first_stage = {
        (order, j, k): sp.expand(
            sum(
                powers[i, j, k]
                * sp.binomial(order, i)
                / sp.binomial(first_degree, i)
                for i in range(order + 1)
            )
        )
        for order in range(first_degree + 1)
        for j in range(second_degree + 1)
        for k in range(third_degree + 1)
    }
    second_stage = {
        (first, order, k): sp.expand(
            sum(
                first_stage[first, j, k]
                * sp.binomial(order, j)
                / sp.binomial(second_degree, j)
                for j in range(order + 1)
            )
        )
        for first in range(first_degree + 1)
        for order in range(second_degree + 1)
        for k in range(third_degree + 1)
    }
    return tuple(
        tuple(
            tuple(
                sp.expand(
                    sum(
                        second_stage[first, second, k]
                        * sp.binomial(third, k)
                        / sp.binomial(third_degree, k)
                        for k in range(third + 1)
                    )
                )
                for third in range(third_degree + 1)
            )
            for second in range(second_degree + 1)
        )
        for first in range(first_degree + 1)
    )


def order_numerator(order: str) -> tuple[
    sp.Expr, tuple[sp.Symbol, sp.Symbol, sp.Symbol]
]:
    """Return the cube-mapped exact numerator for one angle ordering."""

    if order not in ORDER_NAMES:
        raise ValueError(f"unknown angle order {order!r}")

    theta, phi, psi = sp.symbols("theta phi psi", positive=True)
    first, second, third = sp.symbols("first second third", real=True)
    by_name = {"f": theta, "a": phi, "d": psi}
    position = {name: index for index, name in enumerate(order)}

    fa_cosine = cosine_difference(theta, phi)
    fa_sine = sine_difference(theta, phi)
    ad_cosine = cosine_difference(psi, phi)
    ad_sine = sine_difference(psi, phi)
    end_sine = sine_difference(psi, theta)
    fa_sign = 1 if position["f"] > position["a"] else -1
    ad_sign = 1 if position["d"] > position["a"] else -1
    end_sign = 1 if position["d"] > position["f"] else -1

    fa_width = sp.Rational(1, 2) * (
        1 + fa_cosine + fa_sign * fa_sine
    )
    ad_width = sp.Rational(1, 2) * (
        1 + ad_cosine + ad_sign * ad_sine
    )
    f_bound = (
        central.A * central.half_cosine(theta)
        + central.T * central.half_sine(theta)
        - sp.Rational(1, 2)
    )
    d_bound = (
        -central.U * central.half_cosine(psi)
        - central.T * central.half_sine(psi)
        + central.bottom_z_lower(psi)
    )
    y_lower = (
        sp.Rational(1, 2)
        - central.A * central.half_sine(phi)
        - central.T * central.half_cosine(phi)
    )
    y_upper = central.half_sine(phi) - sp.Rational(1, 2)
    y_extreme = y_upper if end_sign > 0 else y_lower

    gap = sp.cancel(
        ad_cosine * (f_bound - fa_width)
        - fa_cosine * (d_bound + ad_width)
        + end_sine * y_extreme
    )
    numerator, denominator = sp.fraction(gap)
    expected_denominator = (
        68
        * psi
        * (1 + theta**2)
        * (1 + phi**2) ** 2
        * (1 + psi**2)
    )
    assert sp.expand(denominator - expected_denominator) == 0

    mapped: dict[sp.Symbol, sp.Expr] = {}
    mapped[by_name[order[0]]] = central.HALF_ANGLE_LOWER + (
        central.HALF_ANGLE_UPPER - central.HALF_ANGLE_LOWER
    ) * first
    mapped[by_name[order[1]]] = mapped[by_name[order[0]]] + (
        central.HALF_ANGLE_UPPER - mapped[by_name[order[0]]]
    ) * second
    mapped[by_name[order[2]]] = mapped[by_name[order[1]]] + (
        central.HALF_ANGLE_UPPER - mapped[by_name[order[1]]]
    ) * third
    return (
        sp.expand(numerator.subs(mapped, simultaneous=True)),
        (first, second, third),
    )


def audit_order(order: str) -> EGOrderSummary:
    numerator, variables = order_numerator(order)
    rows = bernstein_3d(numerator, variables)
    flat = tuple(
        value for plane in rows for row in plane for value in row
    )
    assert all(central.negative(value) for value in flat)
    degrees = sp.Poly(
        numerator, *variables, extension=central.R2
    ).degree_list()
    largest = max(flat, key=lambda value: float(value))

    expected_degrees, expected_count, expected_largest = EXPECTED_SUMMARIES[order]
    assert degrees == expected_degrees
    assert len(flat) == expected_count
    assert sp.simplify(largest - expected_largest) == 0
    return EGOrderSummary(
        theorem_scope=THEOREM_SCOPE,
        order=order,
        degrees=degrees,
        coefficient_count=len(flat),
        largest_coefficient=largest,
    )


def audit_all_orders() -> tuple[EGOrderSummary, ...]:
    return tuple(audit_order(order) for order in ORDER_NAMES)


def print_summary(summary: EGOrderSummary) -> None:
    print(
        f"e/g central order {summary.order}: PASS; "
        f"degrees={summary.degrees}; "
        f"coefficients={summary.coefficient_count}; "
        f"largest={sp.sstr(summary.largest_coefficient)}"
    )


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("order", nargs="?", choices=ORDER_NAMES)
    parser.add_argument(
        "--all", action="store_true", help="replay all six angle orders"
    )
    args = parser.parse_args()
    if args.all and args.order is not None:
        parser.error("choose either one order or --all")
    if not args.all and args.order is None:
        parser.error("provide one order or --all")

    if args.all:
        print(f"Green lower-L1 e/g central audit: {THEOREM_SCOPE}")
        for summary in audit_all_orders():
            print_summary(summary)
    else:
        print_summary(audit_order(args.order))


if __name__ == "__main__":
    main()
