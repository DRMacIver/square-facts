#!/usr/bin/env python3
"""Exact audit of the terminal-equality hull-chamfer threshold.

All sign decisions use integer or Fraction arithmetic.  Floating point is
used only to print the isolated root and its angle.
"""

from fractions import Fraction
from math import atan, comb, degrees


Polynomial = tuple[int, ...]  # coefficients in increasing power order


def multiply(left: Polynomial, right: Polynomial) -> Polynomial:
    result = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i + j] += a * b
    return tuple(result)


def subtract(left: Polynomial, right: Polynomial) -> Polynomial:
    size = max(len(left), len(right))
    return tuple(
        (left[i] if i < len(left) else 0)
        - (right[i] if i < len(right) else 0)
        for i in range(size)
    )


def scale(polynomial: Polynomial, factor: int) -> Polynomial:
    return tuple(factor * coefficient for coefficient in polynomial)


def evaluate(polynomial: Polynomial, value: Fraction) -> Fraction:
    result = Fraction(0)
    for coefficient in reversed(polynomial):
        result = result * value + coefficient
    return result


def pull_back(
    polynomial: Polynomial, lower: Fraction, upper: Fraction
) -> tuple[Fraction, ...]:
    """Return power coefficients after t=lower+(upper-lower)x."""

    width = upper - lower
    degree = len(polynomial) - 1
    result = [Fraction(0)] * (degree + 1)
    for power, coefficient in enumerate(polynomial):
        for new_power in range(power + 1):
            result[new_power] += (
                coefficient
                * comb(power, new_power)
                * lower ** (power - new_power)
                * width**new_power
            )
    return tuple(result)


def bernstein_on_interval(
    polynomial: Polynomial, lower: Fraction, upper: Fraction
) -> tuple[Fraction, ...]:
    power = pull_back(polynomial, lower, upper)
    degree = len(power) - 1
    return tuple(
        sum(
            power[j] * Fraction(comb(k, j), comb(degree, j))
            for j in range(k + 1)
        )
        for k in range(degree + 1)
    )


def sign_variations(values: tuple[Fraction, ...]) -> int:
    signs = [1 if value > 0 else -1 for value in values if value]
    return sum(left != right for left, right in zip(signs, signs[1:]))


def rationalized_polynomial(
    numerator: Polynomial,
    radical_factor: int,
    affine_factor: Polynomial,
) -> Polynomial:
    """Return numerator^2-radical_factor*affine_factor^2*(1+t^2)."""

    return subtract(
        multiply(numerator, numerator),
        scale(multiply(multiply(affine_factor, affine_factor), (1, 0, 1)),
              radical_factor),
    )


def main() -> None:
    # q=10.  After multiplying the proposed feasibility difference by
    # 1+t^2, rationalization has positive non-radical factor
    # (5566+1200t+2366t^2)/25 and the following integer sign polynomial.
    p10 = rationalized_polynomial(
        (5566, 1200, 2366), 211_600, (12, 2)
    )
    assert p10 == (
        509_956,
        3_201_600,
        -3_538_488,
        -4_478_400,
        4_751_556,
    )
    b10 = bernstein_on_interval(p10, Fraction(0), Fraction(1))
    assert b10 == (
        Fraction(509_956),
        Fraction(1_310_356),
        Fraction(1_521_008),
        Fraction(22_312),
        Fraction(446_224),
    )
    assert all(coefficient > 0 for coefficient in b10)

    # q=11.  The corresponding positive non-radical factor is
    # (11757+2600t+5357t^2)/25.
    p11 = rationalized_polynomial(
        (11_757, 2_600, 5_357), 846_400, (13, 2)
    )
    assert p11 == (
        -4_814_551,
        17_123_600,
        -13_702_702,
        -16_156_400,
        25_311_849,
    )
    b11_left = bernstein_on_interval(p11, Fraction(0), Fraction(1, 2))
    b11_right = bernstein_on_interval(p11, Fraction(1, 2), Fraction(1))
    assert b11_left == (
        Fraction(-4_814_551),
        Fraction(-2_674_101),
        Fraction(-13_255_163, 12),
        Fraction(-2_443_705, 4),
        Fraction(-1_855_775, 16),
    )
    assert b11_right == (
        Fraction(-1_855_775, 16),
        Fraction(3_031_635, 8),
        Fraction(2_625_493, 3),
        Fraction(2_449_747),
        Fraction(7_761_796),
    )
    assert all(coefficient < 0 for coefficient in b11_left)
    assert sign_variations(b11_right) == 1

    lower = Fraction(529, 1000)
    upper = Fraction(53, 100)
    assert evaluate(p11, lower) == Fraction(
        -275_632_947_705_431, 1_000_000_000_000
    )
    assert evaluate(p11, upper) == Fraction(
        377_828_149_369, 100_000_000
    )
    assert evaluate(p11, lower) < 0 < evaluate(p11, upper)

    # The equality-complex hull count begins at q=10.
    for q in range(1, 10):
        assert Fraction(16) - Fraction(q, 2) > Fraction(q * q, 8)
    assert Fraction(16) - Fraction(10, 2) <= Fraction(10 * 10, 8)

    # The centered-intersection regime q >= 2W(c+s) holds for q >= 10:
    # max 2(23p/5-p^2) is attained at p=sqrt(2), and
    # 46sqrt(2)/5-4 < 10 is certified by 23sqrt(2)<35.
    assert 23 * 23 * 2 < 35 * 35

    # Above tan(theta)=1/2 the containing square has square-norm perimeter
    # below 12: 184/(5sqrt(5))-24/5 < 12 follows from 184<84sqrt(5).
    assert 184 * 184 < 84 * 84 * 5

    # Decimal output only: bisection is bracketed by exact signs above.
    lo = lower
    hi = upper
    for _ in range(80):
        midpoint = (lo + hi) / 2
        if evaluate(p11, midpoint) < 0:
            lo = midpoint
        else:
            hi = midpoint
    tau = float((lo + hi) / 2)

    print("PASS terminal-equality hull audit")
    print(f"q=10 Bernstein coefficients: {tuple(int(x) for x in b10)}")
    print(f"tau in [{float(lower):.12f}, {float(upper):.12f}]")
    print(f"tau approximately {tau:.12f}")
    print(f"delta degrees approximately {degrees(atan(tau)):.12f}")


if __name__ == "__main__":
    main()
