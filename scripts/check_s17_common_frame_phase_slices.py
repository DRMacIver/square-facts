#!/usr/bin/env python3
"""Exact audit of the proved common-frame angular endpoints.

For L=23/5 the chord superlevel lengths depend only on
P=cos(theta)+sin(theta): A_k=(23/5)P-k(P^2-1).  This script uses rational
arithmetic to isolate the two endpoints used in the 16-square corollary and
to check its two displayed phases at rational interior points.  It also
isolates the sine threshold for the complementary square-norm Oler bound.
Floating point is used only to print the corresponding angles.
"""

from fractions import Fraction
import math


def a_value(p: Fraction, k: int) -> Fraction:
    return Fraction(23, 5) * p - k * (p * p - 1)


def lattice_count(length: Fraction, phase: Fraction) -> int:
    return sum(
        1
        for j in range(-10, 11)
        if 2 * abs(phase + j) <= length
    )


def phase_value(p: Fraction, levels: int, phase: Fraction) -> int:
    return sum(lattice_count(a_value(p, k), phase) for k in range(1, levels + 1))


def polynomial(coefficients: tuple[int, int, int], x: Fraction) -> Fraction:
    a, b, c = coefficients
    return a * x * x + b * x + c


def isolate(
    coefficients: tuple[int, int, int],
    lower: Fraction,
    upper: Fraction,
    increasing: bool,
) -> None:
    left = polynomial(coefficients, lower)
    right = polynomial(coefficients, upper)
    if increasing:
        assert left < 0 < right
    else:
        assert left > 0 > right


def angle_from_p(p: float) -> float:
    return math.degrees(math.asin(p / math.sqrt(2)) - math.pi / 4)


def main() -> None:
    scale = 10_000_000_000
    transitions = [
        # name, polynomial, lower numerator, upper numerator, monotonicity
        ("alpha", (5, -23, 20), 11_642_183_308, 11_642_183_309, False),
        ("beta", (15, -23, 5), 12_710_915_316, 12_710_915_317, True),
        ("theta_0", (625, -1150, 433), 13_119_183_588, 13_119_183_589, True),
    ]
    brackets: list[tuple[Fraction, Fraction]] = []
    for _name, coefficients, low_num, high_num, increasing in transitions:
        lower = Fraction(low_num, scale)
        upper = Fraction(high_num, scale)
        isolate(coefficients, lower, upper, increasing)
        brackets.append((lower, upper))
    assert all(brackets[i][1] < brackets[i + 1][0] for i in range(2))

    # Exact interior checks of the two phases used in the proof.
    assert phase_value(Fraction(11, 10), 4, Fraction(1, 2)) == 16
    assert phase_value(Fraction(129, 100), 4, Fraction(0)) == 16

    # The Oler right side equals 17 precisely when
    # 25 sin(theta)^2 - 115 sin(theta) + 52 = 0.  Isolate its small root.
    gamma_lower = Fraction(5_083_527_132, scale)
    gamma_upper = Fraction(5_083_527_133, scale)
    gamma_polynomial = (25, -115, 52)
    assert polynomial(gamma_polynomial, gamma_lower) > 0
    assert polynomial(gamma_polynomial, gamma_upper) < 0
    assert 2 * gamma_upper * gamma_upper < 1

    def oler_bound(sine: Fraction) -> Fraction:
        return Fraction(529, 25) - Fraction(46, 5) * sine + 2 * sine * sine

    assert Fraction(25, 2) * (oler_bound(gamma_lower) - 17) == polynomial(
        gamma_polynomial, gamma_lower
    )
    assert Fraction(25, 2) * (oler_bound(gamma_upper) - 17) == polynomial(
        gamma_polynomial, gamma_upper
    )

    print("PASS common-frame endpoint audit")
    for (name, _coefficients, _low, _high, _inc), (lower, upper) in zip(
        transitions, brackets
    ):
        low_angle = angle_from_p(float(lower))
        high_angle = angle_from_p(float(upper))
        print(f"{name} degrees in [{low_angle:.12f}, {high_angle:.12f}]")
    print(f"theta_0 direct degrees = {math.degrees(math.acos(23 / 25)):.12f}")
    print(
        "gamma degrees in "
        f"[{math.degrees(math.asin(float(gamma_lower))):.12f}, "
        f"{math.degrees(math.asin(float(gamma_upper))):.12f}]"
    )


if __name__ == "__main__":
    main()
