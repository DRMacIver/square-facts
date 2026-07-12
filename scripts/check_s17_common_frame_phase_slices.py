#!/usr/bin/env python3
"""Exact audit of the common-frame phase-line angular sectors.

For L=23/5 the chord superlevel lengths depend only on
P=cos(theta)+sin(theta): A_k=(23/5)P-k(P^2-1).  This script uses rational
arithmetic to isolate every transition value and to evaluate the phase
minimum at a rational point in each resulting open sector.  Floating point
is used only to print the corresponding angles.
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


def phase_minimum(p: Fraction, levels: int) -> int:
    lengths = [a_value(p, k) for k in range(1, levels + 1)]
    breakpoints = {Fraction(0)}
    for length in lengths:
        breakpoints.add((length / 2) % 1)
        breakpoints.add((-length / 2) % 1)
    ordered = sorted(breakpoints)
    tests = list(ordered)
    for index, left in enumerate(ordered):
        right = ordered[(index + 1) % len(ordered)]
        if index + 1 == len(ordered):
            right += 1
        tests.append(((left + right) / 2) % 1)
    return min(
        sum(lattice_count(length, phase) for length in lengths)
        for phase in tests
    )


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
        ("delta", (25, -23, -15), 13_608_884_503, 13_608_884_504, True),
        ("epsilon", (900, -1380, 158), 14_087_120_094, 14_087_120_095, True),
    ]
    brackets: list[tuple[Fraction, Fraction]] = []
    for _name, coefficients, low_num, high_num, increasing in transitions:
        lower = Fraction(low_num, scale)
        upper = Fraction(high_num, scale)
        isolate(coefficients, lower, upper, increasing)
        brackets.append((lower, upper))
    assert all(brackets[i][1] < brackets[i + 1][0] for i in range(4))

    # Rational representatives of the six consecutive open sectors.
    representatives = [
        (Fraction(11, 10), 4, 16),
        (Fraction(6, 5), 4, 17),
        (Fraction(129, 100), 4, 16),
        (Fraction(4, 3), 5, 18),
        (Fraction(7, 5), 5, 17),
        (Fraction(141, 100), 6, 18),
    ]
    observed = []
    for p, levels, expected in representatives:
        result = phase_minimum(p, levels)
        assert result == expected
        observed.append(result)

    print("PASS common-frame phase-line sector audit")
    print("sector minima:", ",".join(map(str, observed)))
    for (name, _coefficients, _low, _high, _inc), (lower, upper) in zip(
        transitions, brackets
    ):
        low_angle = angle_from_p(float(lower))
        high_angle = angle_from_p(float(upper))
        print(f"{name} degrees in [{low_angle:.12f}, {high_angle:.12f}]")
    print(f"theta_0 direct degrees = {math.degrees(math.acos(23 / 25)):.12f}")
    print(f"epsilon direct degrees = {math.degrees(math.acos(23 / 30)):.12f}")


if __name__ == "__main__":
    main()
