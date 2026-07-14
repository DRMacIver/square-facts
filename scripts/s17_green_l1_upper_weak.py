#!/usr/bin/env python3
"""Exact Bernstein proof for the weak upper Green ``L1`` family.

The theorem checked here is deliberately local.  Use the standard middle-
tube coordinates and suppose the first separator is owned by the singleton
frame ``f``, the second is owned by ``h`` with positive sign, and ``p13``
escapes its singleton carrier through branch 3.  Then no contrary upper-domino
configuration exists.

The proof drops the ``p8`` and ``p10`` exclusions, the second carrier's
neighbour exclusion, and every wall inequality.  It therefore covers both
choices in each of those three binary branch families: eight exact SAT cases.

Write ``theta, phi, psi`` for the threaded, first-carrier, and second-carrier
angles.  The ``F--A`` separator implies ``X <= P``; since ``X >= -1/2``,

    M1 = P + 1/2 >= 0

is necessary.  Branch 3 for ``p13`` gives

    Y >= Ylo = 1/2 - a*sin(phi) - t*cos(phi).

The positive ``h`` separator and only ``W <= 1/2`` give a second necessary
margin ``M2 >= 0``.  On each of the six angle-order chambers the minimizing
choices of ``V`` and ``X`` have fixed signs.  This checker proves

    M1 + M2 < 0

on every chamber.

More explicitly, put ``q1=cos(theta-phi)`` and
``r1=sin(theta-phi)``.  Maximizing the threaded centre over its chart gives

    P = q1*Umax - r1*Vchoice - (1+q1+abs(r1))/2.

For ``q2=cos(psi-phi)``, ``r2=sin(psi-phi)``, and
``qh=u*sin(psi)-t*cos(psi)``, put

    R = qh - (q2+abs(r2))/2.

If ``r2 >= 0``, then ``M2=R-(-r2*P+q2*Ylo)``; otherwise
``M2=R-(r2/2+q2*Ylo)``.  A separate exact Bernstein check proves ``P<0``,
which justifies using ``X=P`` in the first case.

Half-angle tangents turn the inequality into a rational function with a
strictly positive denominator.  After clearing that denominator, each chamber
is a polynomial on a unit cube with coefficients in ``Q(sqrt(2))``.  All
tensor-product Bernstein coefficients are negative on the root cube, so no
subdivision or floating-point sign decision is required.

This is a document-proof checker, not an atlas bound source.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
from dataclasses import dataclass
from fractions import Fraction
from typing import Any

from exact_bernstein import SparsePolynomial, unit_box_bernstein


KIND = "s17_green_l1_upper_weak_bernstein_v1"
THEOREM_SCOPE = (
    "upper L1 middle domino; F-A axis f; A-D axis h with positive sign; "
    "p13 escape branch 3"
)
EXACT_CASES_COVERED = 8
ORDERS = tuple(itertools.permutations(("F", "A", "D")))
TANGENT_LOWER = Fraction(4793, 10000)
TANGENT_UPPER = Fraction(6753, 10000)


@dataclass(frozen=True)
class Quadratic:
    """An exact number ``rational + radical*sqrt(2)``."""

    rational: Fraction = Fraction(0)
    radical: Fraction = Fraction(0)

    @staticmethod
    def coerce(value: Quadratic | Fraction | int) -> Quadratic:
        if isinstance(value, Quadratic):
            return value
        return Quadratic(Fraction(value), Fraction(0))

    def __add__(self, other: Quadratic | Fraction | int) -> Quadratic:
        other = self.coerce(other)
        return Quadratic(
            self.rational + other.rational,
            self.radical + other.radical,
        )

    __radd__ = __add__

    def __neg__(self) -> Quadratic:
        return Quadratic(-self.rational, -self.radical)

    def __sub__(self, other: Quadratic | Fraction | int) -> Quadratic:
        return self + (-self.coerce(other))

    def __rsub__(self, other: Quadratic | Fraction | int) -> Quadratic:
        return self.coerce(other) - self

    def __mul__(self, other: Quadratic | Fraction | int) -> Quadratic:
        other = self.coerce(other)
        return Quadratic(
            self.rational * other.rational + 2 * self.radical * other.radical,
            self.rational * other.radical + self.radical * other.rational,
        )

    __rmul__ = __mul__

    def scale(self, value: Fraction | int) -> Quadratic:
        value = Fraction(value)
        return Quadratic(self.rational * value, self.radical * value)

    def sign(self) -> int:
        """Return the exact sign using rational comparisons only."""

        p = self.rational
        q = self.radical
        if q == 0:
            return (p > 0) - (p < 0)
        if p == 0:
            return (q > 0) - (q < 0)
        if (p > 0) == (q > 0):
            return 1 if p > 0 else -1
        magnitude_difference = p * p - 2 * q * q
        if magnitude_difference > 0:
            return 1 if p > 0 else -1
        if magnitude_difference < 0:
            return 1 if q > 0 else -1
        return 0

    def __lt__(self, other: Quadratic | Fraction | int) -> bool:
        return (self - self.coerce(other)).sign() < 0

    def to_float(self) -> float:
        """Return a display-only binary64 approximation."""

        return float(self.rational) + float(self.radical) * math.sqrt(2.0)

    def as_json(self) -> dict[str, str]:
        return {
            "rational": str(self.rational),
            "sqrt2": str(self.radical),
        }

    def transcript_text(self) -> str:
        return f"{self.rational}|{self.radical}"


ZERO = Quadratic()
ONE = Quadratic(Fraction(1))
SQRT2 = Quadratic(Fraction(0), Fraction(1))
T = (Quadratic(Fraction(12)) + 2 * SQRT2).scale(Fraction(1, 17))
U = (8 * SQRT2 - 3).scale(Fraction(1, 17))
A = ONE - U


def threaded_tangent_polynomial(value: Fraction) -> Quadratic:
    """Return the endpoint equation for ``tan(theta/2)=value``.

    At a threaded-angle endpoint, ``a*cos(theta)+t*sin(theta)=1``.
    The half-angle substitution gives

    ``(a+1) z^2 - 2t z + (1-a) = 0``.
    """

    return (A + 1).scale(value * value) - T.scale(2 * value) + (1 - A)


@dataclass(frozen=True)
class AngleDomainChecks:
    lower_value: Quadratic
    interior_value: Quadratic
    upper_value: Quadratic


def validate_angle_domain() -> AngleDomainChecks:
    """Prove the rational tangent chart encloses both threaded roots."""

    lower_value = threaded_tangent_polynomial(TANGENT_LOWER)
    interior_value = threaded_tangent_polynomial(Fraction(3, 5))
    upper_value = threaded_tangent_polynomial(TANGENT_UPPER)

    assert lower_value == Quadratic(
        Fraction(-35313211, 100000000),
        Fraction(3121303, 12500000),
    )
    assert interior_value == Quadratic(Fraction(-6, 25), Fraction(4, 25))
    assert upper_value == Quadratic(
        Fraction(-233408667, 1700000000),
        Fraction(20631991, 212500000),
    )
    assert lower_value.sign() > 0
    assert interior_value.sign() < 0
    assert upper_value.sign() > 0
    assert (A + 1).sign() > 0
    return AngleDomainChecks(lower_value, interior_value, upper_value)


@dataclass(frozen=True)
class Polynomial:
    """A sparse polynomial in three unit-cube variables."""

    coefficients: dict[tuple[int, int, int], Quadratic]

    @staticmethod
    def constant(value: Quadratic | Fraction | int) -> Polynomial:
        value = Quadratic.coerce(value)
        return Polynomial({(0, 0, 0): value} if value.sign() else {})

    @staticmethod
    def variable(index: int) -> Polynomial:
        exponent = [0, 0, 0]
        exponent[index] = 1
        return Polynomial({tuple(exponent): ONE})

    def __add__(self, other: Polynomial | Quadratic | Fraction | int) -> Polynomial:
        if not isinstance(other, Polynomial):
            other = Polynomial.constant(other)
        result = dict(self.coefficients)
        for exponent, value in other.coefficients.items():
            combined = result.get(exponent, ZERO) + value
            if combined.sign():
                result[exponent] = combined
            else:
                result.pop(exponent, None)
        return Polynomial(result)

    __radd__ = __add__

    def __neg__(self) -> Polynomial:
        return Polynomial(
            {exponent: -value for exponent, value in self.coefficients.items()}
        )

    def __sub__(self, other: Polynomial | Quadratic | Fraction | int) -> Polynomial:
        if isinstance(other, Polynomial):
            return self + (-other)
        return self + (-Quadratic.coerce(other))

    def __rsub__(self, other: Polynomial | Quadratic | Fraction | int) -> Polynomial:
        return (-self) + other

    def __mul__(self, other: Polynomial | Quadratic | Fraction | int) -> Polynomial:
        if not isinstance(other, Polynomial):
            other = Polynomial.constant(other)
        result: dict[tuple[int, int, int], Quadratic] = {}
        for left_exponent, left_value in self.coefficients.items():
            for right_exponent, right_value in other.coefficients.items():
                exponent = tuple(
                    left_exponent[index] + right_exponent[index] for index in range(3)
                )
                combined = result.get(exponent, ZERO) + left_value * right_value
                if combined.sign():
                    result[exponent] = combined
                else:
                    result.pop(exponent, None)
        return Polynomial(result)

    __rmul__ = __mul__

    def degrees(self) -> tuple[int, int, int]:
        return tuple(
            max(
                (exponent[index] for exponent in self.coefficients),
                default=0,
            )
            for index in range(3)
        )


def chamber_tangents(
    order: tuple[str, str, str],
) -> dict[str, Polynomial]:
    """Map a unit cube polynomially onto one angle-order chamber."""

    threaded_parameter = Polynomial.variable(0)
    first_gap_parameter = Polynomial.variable(1)
    second_gap_parameter = Polynomial.variable(2)
    threaded = TANGENT_LOWER + (TANGENT_UPPER - TANGENT_LOWER) * threaded_parameter
    position = order.index("F")
    tangents: dict[str, Polynomial] = {"F": threaded}
    if position == 0:
        middle_gap = (1 - threaded) * first_gap_parameter
        middle = threaded + middle_gap
        upper_gap = (1 - threaded) * (1 - first_gap_parameter) * second_gap_parameter
        tangents[order[1]] = middle
        tangents[order[2]] = middle + upper_gap
    elif position == 1:
        tangents[order[0]] = threaded - threaded * first_gap_parameter
        tangents[order[2]] = threaded + (1 - threaded) * second_gap_parameter
    else:
        middle_gap = threaded * first_gap_parameter
        middle = threaded - middle_gap
        lower_gap = threaded * (1 - first_gap_parameter) * second_gap_parameter
        tangents[order[1]] = middle
        tangents[order[0]] = middle - lower_gap
    return tangents


@dataclass(frozen=True)
class TrigNumerators:
    denominator: Polynomial
    cosine: Polynomial
    sine: Polynomial


def trig_numerators(tangent: Polynomial) -> TrigNumerators:
    squared = tangent * tangent
    return TrigNumerators(1 + squared, 1 - squared, 2 * tangent)


def relative_numerators(
    first: TrigNumerators,
    second: TrigNumerators,
) -> tuple[Polynomial, Polynomial]:
    cosine = first.cosine * second.cosine + first.sine * second.sine
    sine = first.sine * second.cosine - first.cosine * second.sine
    return cosine, sine


@dataclass(frozen=True)
class ChamberPolynomials:
    p_numerator: Polynomial
    total_numerator: Polynomial


def chamber_polynomials(order: tuple[str, str, str]) -> ChamberPolynomials:
    """Return cleared positive-denominator numerators for ``P`` and the sum."""

    tangents = chamber_tangents(order)
    frame_f = trig_numerators(tangents["F"])
    frame_a = trig_numerators(tangents["A"])
    frame_d = trig_numerators(tangents["D"])

    q_fa, r_fa = relative_numerators(frame_f, frame_a)
    abs_r_fa = r_fa if order.index("F") > order.index("A") else -r_fa
    u_numerator = (
        frame_f.cosine * A + frame_f.sine * T - Fraction(1, 2) * frame_f.denominator
    )
    if order.index("F") > order.index("A"):
        v_numerator = Fraction(1, 2) * frame_f.denominator - frame_f.sine
    else:
        v_numerator = (
            frame_f.sine * U + frame_f.cosine * T - Fraction(1, 2) * frame_f.denominator
        )

    # P = p_numerator / (2 D_F^2 D_A).
    p_numerator = 2 * (
        q_fa * u_numerator - r_fa * v_numerator
    ) - frame_f.denominator * (
        frame_f.denominator * frame_a.denominator + q_fa + abs_r_fa
    )
    m1_numerator = (
        p_numerator + frame_f.denominator * frame_f.denominator * frame_a.denominator
    )

    q_da, r_da = relative_numerators(frame_d, frame_a)
    abs_r_da = r_da if order.index("D") > order.index("A") else -r_da
    y_numerator = (
        frame_a.denominator - frame_a.sine * (2 * A) - frame_a.cosine * (2 * T)
    )
    qh_numerator = frame_d.sine * U - frame_d.cosine * T
    # R = r_bound_numerator / (2 D_D D_A).
    r_bound_numerator = 2 * qh_numerator * frame_a.denominator - (q_da + abs_r_da)

    if order.index("D") > order.index("A"):
        # Here r_DA >= 0 and exact negativity of P below proves P < 1/2,
        # so the minimizing carrier coordinate is X=P.
        m2_numerator = (
            r_bound_numerator
            * frame_f.denominator
            * frame_f.denominator
            * frame_a.denominator
            + r_da * p_numerator
            - q_da * y_numerator * frame_f.denominator * frame_f.denominator
        )
        total_numerator = (
            m1_numerator * frame_d.denominator * frame_a.denominator + m2_numerator
        )
    else:
        # Here r_DA <= 0 and the minimizing coordinate is X=-1/2.
        m2_numerator = (
            r_bound_numerator * frame_a.denominator
            - r_da * frame_a.denominator
            - q_da * y_numerator
        )
        total_numerator = (
            m1_numerator * frame_d.denominator * frame_a.denominator
            + m2_numerator * frame_f.denominator * frame_f.denominator
        )

    # In both cases
    # M1+M2 = total_numerator / (2 D_D D_F^2 D_A^2),
    # and every denominator factor is strictly positive.
    return ChamberPolynomials(p_numerator, total_numerator)


@dataclass(frozen=True)
class BernsteinSummary:
    degrees: tuple[int, int, int]
    power_term_count: int
    coefficient_count: int
    maximum_coefficient: Quadratic


def bernstein_summary(polynomial: Polynomial) -> BernsteinSummary:
    """Use the shared exact Bernstein kernel on both radical coordinates."""

    degrees = polynomial.degrees()
    rational_polynomial = SparsePolynomial(
        3,
        (
            (exponent, coefficient.rational)
            for exponent, coefficient in polynomial.coefficients.items()
        ),
    )
    radical_polynomial = SparsePolynomial(
        3,
        (
            (exponent, coefficient.radical)
            for exponent, coefficient in polynomial.coefficients.items()
        ),
    )
    rational_bernstein = unit_box_bernstein(rational_polynomial, degrees)
    radical_bernstein = unit_box_bernstein(radical_polynomial, degrees)
    coefficients = tuple(
        Quadratic(rational, radical)
        for rational, radical in zip(
            rational_bernstein.coefficients,
            radical_bernstein.coefficients,
            strict=True,
        )
    )

    maximum = coefficients[0]
    for coefficient in coefficients:
        if maximum < coefficient:
            maximum = coefficient
    return BernsteinSummary(
        degrees=degrees,
        power_term_count=len(polynomial.coefficients),
        coefficient_count=len(coefficients),
        maximum_coefficient=maximum,
    )


def generate_certificate() -> dict[str, Any]:
    """Generate and exactly verify all six root-cube certificates."""

    domain = validate_angle_domain()
    chambers: list[dict[str, Any]] = []
    transcript = hashlib.sha256()
    for order in ORDERS:
        polynomials = chamber_polynomials(order)
        p_summary = bernstein_summary(polynomials.p_numerator)
        total_summary = bernstein_summary(polynomials.total_numerator)
        assert p_summary.maximum_coefficient.sign() < 0
        assert total_summary.maximum_coefficient.sign() < 0

        transcript.update(
            (
                "".join(order)
                + "|"
                + ",".join(map(str, p_summary.degrees))
                + "|"
                + p_summary.maximum_coefficient.transcript_text()
                + "|"
                + ",".join(map(str, total_summary.degrees))
                + "|"
                + total_summary.maximum_coefficient.transcript_text()
                + "\n"
            ).encode()
        )
        chambers.append(
            {
                "order": list(order),
                "p": {
                    "degrees": list(p_summary.degrees),
                    "power_term_count": p_summary.power_term_count,
                    "bernstein_coefficient_count": p_summary.coefficient_count,
                    "maximum_coefficient": p_summary.maximum_coefficient.as_json(),
                    "maximum_coefficient_float": p_summary.maximum_coefficient.to_float(),
                },
                "m1_plus_m2": {
                    "degrees": list(total_summary.degrees),
                    "power_term_count": total_summary.power_term_count,
                    "bernstein_coefficient_count": total_summary.coefficient_count,
                    "maximum_coefficient": total_summary.maximum_coefficient.as_json(),
                    "maximum_coefficient_float": (
                        total_summary.maximum_coefficient.to_float()
                    ),
                },
            }
        )

    return {
        "kind": KIND,
        "status": "certified",
        "theorem_scope": THEOREM_SCOPE,
        "relaxations": [
            "drop p8 exclusion",
            "drop p10 exclusion",
            "drop second-carrier neighbour exclusion",
            "drop all wall inequalities",
        ],
        "exact_cases_covered": EXACT_CASES_COVERED,
        "angle_domain": {
            "threaded_half_tangent": [
                str(TANGENT_LOWER),
                str(TANGENT_UPPER),
            ],
            "lower_polynomial_value": domain.lower_value.as_json(),
            "interior_polynomial_value": domain.interior_value.as_json(),
            "upper_polynomial_value": domain.upper_value.as_json(),
            "carrier_half_tangent": ["0", "1"],
            "order_chambers": len(ORDERS),
        },
        "chambers": chambers,
        "transcript_sha256": transcript.hexdigest(),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--format", choices=("text", "json"), default="text")
    args = parser.parse_args()
    certificate = generate_certificate()
    if args.format == "json":
        print(json.dumps(certificate, indent=2, sort_keys=True))
        return
    worst = max(
        chamber["m1_plus_m2"]["maximum_coefficient_float"]
        for chamber in certificate["chambers"]
    )
    print(
        "Green upper-L1 weak-family Bernstein certificate: PASS "
        f"chambers={len(certificate['chambers'])} "
        f"root_boxes={len(certificate['chambers'])} "
        f"exact_cases={certificate['exact_cases_covered']} "
        f"worst_coefficient={worst:.12g} "
        f"sha256={certificate['transcript_sha256']}"
    )


if __name__ == "__main__":
    main()
