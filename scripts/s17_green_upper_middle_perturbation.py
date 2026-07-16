#!/usr/bin/env python3
"""Legacy independent-box kernel for the upper-middle Green loss clauses.

For ``0 <= delta <= TARGET_INCREMENT`` put ``w=w0+delta``, where
``w0=(6*sqrt(2)-15)/17``, and

``t=(sqrt(2-w^2)-w)/2``, ``u=(sqrt(2-w^2)+w)/2``.

The scaffold is bottom anchored in the square of side ``Lambda+delta``.
The upper horizontal fence can therefore have excess slack, while the lower
one remains exact.  This checker proves the two local implications

``L1 -> (p9 lost or p12 lost)`` and
``R1 -> (p6 lost or p3 lost)``.

At the current shared target ``TARGET_INCREMENT=7/2000`` this module supplies
the exact interval--Bernstein kernel, while the correlated range checker named
below supplies the production theorem over the full deformation interval.

It uses exact intervals with endpoints in ``Q(sqrt(2))``.  The intervals
deliberately forget every correlation among ``t,u,mx`` and the wall slack,
and one common wall interval covers both the upper ``L1`` and lower ``R1``
charts.  That independent enclosure is conclusive only at very small targets;
the production range theorem in :mod:`s17_green_upper_middle_correlated_range`
repairs the lost tangent correlation.  This module remains its exact
interval--Bernstein implementation kernel.

The six endpoint-nonstrict ``h+`` charts use an analytic stability identity.
For ``phi >= psi`` their relaxed gap factors as

``-(1-sin(phi))*cos(phi-psi)``
``- sin(phi-psi)*(u*cos(phi)+t*sin(phi)) <= 0``.

For ``phi <= psi`` the coefficient of ``u`` cancels and

``G(t)=G(t0)+2*(t-t0)*sin(psi-phi)*sin(theta) <= G(t0) <= 0``.

The last sign is replayed by the existing exact endpoint Bernstein checker;
``t<=t0`` follows from the exact deformation enclosure.  Equality still
uses the forbidden closed owner face ``W=1/2``, whereas strict ownership has
``W<1/2``.

No optimizer, floating-point interval, or numerical probe contributes to a
sign decision.  Binary64 values in the report are display-only diagnostics.
This is a local theorem checker, not an atlas bound source.
"""

from __future__ import annotations

import argparse
import functools
import gc
import hashlib
import itertools
import json
import math
import sys
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Iterable

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

import s17_green_l1_upper_projection as endpoint_projection  # noqa: E402
import s17_green_l1_upper_owner_pruning as endpoint_owner  # noqa: E402
import s17_green_l1_upper_pruning as endpoint_structural  # noqa: E402
import s17_green_l1_upper_weak as endpoint  # noqa: E402
from s17_green_deformed_target import TARGET_INCREMENT  # noqa: E402


Q = endpoint.Quadratic
ZERO_Q = Q()
ONE_Q = Q(Fraction(1))
SQRT2_Q = Q(Fraction(0), Fraction(1))
HALF = Fraction(1, 2)
DELTA = TARGET_INCREMENT
KIND = "s17_green_upper_middle_perturbation_v1"
THEOREM_SCOPE = (
    f"bottom-anchored deformed Green scaffold for 0 <= delta <= {DELTA}; "
    "L1 upper loss and R1 upper loss"
)


def qmin(values: Iterable[Q]) -> Q:
    iterator = iter(values)
    answer = next(iterator)
    for value in iterator:
        if (value - answer).sign() < 0:
            answer = value
    return answer


def qmax(values: Iterable[Q]) -> Q:
    iterator = iter(values)
    answer = next(iterator)
    for value in iterator:
        if (value - answer).sign() > 0:
            answer = value
    return answer


@dataclass(frozen=True)
class Interval:
    lo: Q
    hi: Q

    def __post_init__(self) -> None:
        if (self.hi - self.lo).sign() < 0:
            raise ValueError((self.lo, self.hi))

    @staticmethod
    def coerce(value: Interval | Q | Fraction | int) -> Interval:
        if isinstance(value, Interval):
            return value
        if not isinstance(value, Q):
            value = Q.coerce(value)
        return Interval(value, value)

    def __add__(self, other: Interval | Q | Fraction | int) -> Interval:
        other = self.coerce(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self) -> Interval:
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other: Interval | Q | Fraction | int) -> Interval:
        return self + (-self.coerce(other))

    def __rsub__(self, other: Interval | Q | Fraction | int) -> Interval:
        return self.coerce(other) - self

    def __mul__(self, other: Interval | Q | Fraction | int) -> Interval:
        other = self.coerce(other)
        products = (
            self.lo * other.lo,
            self.lo * other.hi,
            self.hi * other.lo,
            self.hi * other.hi,
        )
        return Interval(qmin(products), qmax(products))

    __rmul__ = __mul__

    def exact_zero(self) -> bool:
        return self.lo == ZERO_Q and self.hi == ZERO_Q

    def upper_float(self) -> float:
        return self.hi.to_float()


def quadratic_record(value: Q) -> dict[str, object]:
    """Return an exact value plus a display-only approximation."""

    return {
        "exact": value.as_json(),
        "float": value.to_float(),
    }


def interval_record(value: Interval) -> dict[str, object]:
    """Return an exact ``Q(sqrt(2))`` interval for the certificate."""

    return {
        "lower": quadratic_record(value.lo),
        "upper": quadratic_record(value.hi),
    }


ZERO = Interval.coerce(0)
ONE = Interval.coerce(1)


@dataclass(frozen=True)
class P:
    coefficients: dict[tuple[int, int, int], Interval]

    @staticmethod
    def constant(value: Interval | Q | Fraction | int) -> P:
        value = Interval.coerce(value)
        return P({(0, 0, 0): value} if not value.exact_zero() else {})

    @staticmethod
    def variable(index: int) -> P:
        exponent = [0, 0, 0]
        exponent[index] = 1
        return P({tuple(exponent): ONE})

    def __add__(self, other: P | Interval | Q | Fraction | int) -> P:
        if not isinstance(other, P):
            other = P.constant(other)
        result = dict(self.coefficients)
        for exponent, value in other.coefficients.items():
            combined = result.get(exponent, ZERO) + value
            if combined.exact_zero():
                result.pop(exponent, None)
            else:
                result[exponent] = combined
        return P(result)

    __radd__ = __add__

    def __neg__(self) -> P:
        return P({exponent: -value for exponent, value in self.coefficients.items()})

    def __sub__(self, other: P | Interval | Q | Fraction | int) -> P:
        return self + (-other if isinstance(other, P) else -Interval.coerce(other))

    def __rsub__(self, other: P | Interval | Q | Fraction | int) -> P:
        return (-self) + other

    def __mul__(self, other: P | Interval | Q | Fraction | int) -> P:
        if not isinstance(other, P):
            other = P.constant(other)
        result: dict[tuple[int, int, int], Interval] = {}
        for left_exp, left_value in self.coefficients.items():
            for right_exp, right_value in other.coefficients.items():
                exponent = tuple(
                    a + b for a, b in zip(left_exp, right_exp, strict=True)
                )
                combined = result.get(exponent, ZERO) + left_value * right_value
                if combined.exact_zero():
                    result.pop(exponent, None)
                else:
                    result[exponent] = combined
        return P(result)

    __rmul__ = __mul__

    def degrees(self) -> tuple[int, int, int]:
        return tuple(
            max((exponent[axis] for exponent in self.coefficients), default=0)
            for axis in range(3)
        )


def bernstein_upper_coefficients(polynomial: P) -> Iterable[Q]:
    """Stream exact upper endpoints of the unit-cube Bernstein tensor.

    The power-to-Bernstein map is a positive linear transformation.  Hence
    each interval power coefficient contributes through its upper endpoint
    to the transformed upper endpoint.  Streaming avoids retaining a dense
    tensor of large exact interval objects.
    """

    degrees = polynomial.degrees()
    for index in itertools.product(*(range(degree + 1) for degree in degrees)):
        value = ZERO_Q
        for exponent, coefficient in polynomial.coefficients.items():
            if any(
                source > target for source, target in zip(exponent, index, strict=True)
            ):
                continue
            factor = Fraction(1)
            for source, target, degree in zip(exponent, index, degrees, strict=True):
                factor *= Fraction(math.comb(target, source), math.comb(degree, source))
            value += coefficient.hi.scale(factor)
        yield value


def maximum_upper(polynomial: P) -> Q:
    """Fold the streamed exact Bernstein upper hull to its maximum."""

    return qmax(bernstein_upper_coefficients(polynomial))


@dataclass(frozen=True)
class UpperAudit:
    """A constant-space fold of exact chart upper bounds."""

    count: int
    largest_upper: Q
    negative_count: int
    zero_count: int
    transcript_sha256: str


class UpperFold:
    """Fold chart results without retaining charts or exact polynomials."""

    def __init__(self, family: str):
        self.family = family
        self.count = 0
        self.largest_upper: Q | None = None
        self.negative_count = 0
        self.zero_count = 0
        self.transcript = hashlib.sha256()

    def add(self, key: str, upper: Q) -> None:
        sign = upper.sign()
        if sign > 0:
            raise AssertionError((self.family, key, upper))
        self.count += 1
        self.negative_count += sign < 0
        self.zero_count += sign == 0
        if self.largest_upper is None or (upper - self.largest_upper).sign() > 0:
            self.largest_upper = upper
        self.transcript.update(
            f"{self.family}|{key}|{upper.transcript_text()}\n".encode()
        )

    def finish(self, expected_count: int, *, strictly_negative: bool) -> UpperAudit:
        assert self.count == expected_count
        assert self.largest_upper is not None
        if strictly_negative:
            assert self.negative_count == expected_count
            assert self.zero_count == 0
        return UpperAudit(
            count=self.count,
            largest_upper=self.largest_upper,
            negative_count=self.negative_count,
            zero_count=self.zero_count,
            transcript_sha256=self.transcript.hexdigest(),
        )


def polynomial_power(value: P, exponent: int) -> P:
    result = P.constant(1)
    for _ in range(exponent):
        result *= value
    return result


T0 = endpoint.T
U0 = endpoint.U
A0 = endpoint.A
T = Interval(T0 - DELTA, T0)
U = Interval(U0, U0 + DELTA)
A = Interval(A0 - DELTA, A0)
MX0 = SQRT2_Q - T0.scale(HALF)
Y00 = SQRT2_Q - HALF
MX = Interval(MX0, MX0 + DELTA * HALF)
Y0 = Interval(Y00, Y00 + 4 * DELTA)


def chamber_tangents(order: tuple[str, str, str]) -> dict[str, P]:
    threaded_parameter = P.variable(0)
    first_gap_parameter = P.variable(1)
    second_gap_parameter = P.variable(2)
    lower = endpoint.TANGENT_LOWER
    upper = endpoint.TANGENT_UPPER
    threaded = lower + (upper - lower) * threaded_parameter
    position = order.index("F")
    tangents: dict[str, P] = {"F": threaded}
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
class TN:
    denominator: P
    cosine: P
    sine: P


def trig_numerators(tangent: P) -> TN:
    squared = tangent * tangent
    return TN(1 + squared, 1 - squared, 2 * tangent)


def relative_numerators(first: TN, second: TN) -> tuple[P, P]:
    return (
        first.cosine * second.cosine + first.sine * second.sine,
        first.sine * second.cosine - first.cosine * second.sine,
    )


def weak_polynomials(order: tuple[str, str, str]) -> tuple[P, P]:
    tangents = chamber_tangents(order)
    frame_f = trig_numerators(tangents["F"])
    frame_a = trig_numerators(tangents["A"])
    frame_d = trig_numerators(tangents["D"])
    q_fa, r_fa = relative_numerators(frame_f, frame_a)
    abs_r_fa = r_fa if order.index("F") > order.index("A") else -r_fa
    u_numerator = frame_f.cosine * A + frame_f.sine * T - HALF * frame_f.denominator
    if order.index("F") > order.index("A"):
        v_numerator = HALF * frame_f.denominator - frame_f.sine
    else:
        v_numerator = frame_f.sine * U + frame_f.cosine * T - HALF * frame_f.denominator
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
    r_bound_numerator = 2 * qh_numerator * frame_a.denominator - (q_da + abs_r_da)
    if order.index("D") > order.index("A"):
        m2_numerator = (
            r_bound_numerator
            * frame_f.denominator
            * frame_f.denominator
            * frame_a.denominator
            + r_da * p_numerator
            - q_da * y_numerator * frame_f.denominator * frame_f.denominator
        )
        total = m1_numerator * frame_d.denominator * frame_a.denominator + m2_numerator
    else:
        m2_numerator = (
            r_bound_numerator * frame_a.denominator
            - r_da * frame_a.denominator
            - q_da * y_numerator
        )
        total = (
            m1_numerator * frame_d.denominator * frame_a.denominator
            + m2_numerator * frame_f.denominator * frame_f.denominator
        )
    return p_numerator, total


@dataclass(frozen=True)
class RF:
    numerator: P
    powers: tuple[int, int, int]
    denominators: tuple[P, P, P]

    def constant_like(self, value: Interval | Q | Fraction | int) -> RF:
        return RF(P.constant(value), (0, 0, 0), self.denominators)

    def lifted(self, powers: tuple[int, int, int]) -> P:
        result = self.numerator
        for denominator, source, target in zip(
            self.denominators, self.powers, powers, strict=True
        ):
            result *= polynomial_power(denominator, target - source)
        return result

    def __add__(self, other: RF | Interval | Q | Fraction | int) -> RF:
        if not isinstance(other, RF):
            other = self.constant_like(other)
        powers = tuple(
            max(a, b) for a, b in zip(self.powers, other.powers, strict=True)
        )
        return RF(self.lifted(powers) + other.lifted(powers), powers, self.denominators)

    __radd__ = __add__

    def __neg__(self) -> RF:
        return RF(-self.numerator, self.powers, self.denominators)

    def __sub__(self, other: RF | Interval | Q | Fraction | int) -> RF:
        return self + (-other if isinstance(other, RF) else -Interval.coerce(other))

    def __rsub__(self, other: RF | Interval | Q | Fraction | int) -> RF:
        return (-self) + other

    def __mul__(self, other: RF | Interval | Q | Fraction | int) -> RF:
        if not isinstance(other, RF):
            return RF(self.numerator * other, self.powers, self.denominators)
        return RF(
            self.numerator * other.numerator,
            tuple(a + b for a, b in zip(self.powers, other.powers, strict=True)),
            self.denominators,
        )

    __rmul__ = __mul__


@dataclass(frozen=True)
class Geometry:
    order: tuple[str, str, str]
    cosine: dict[str, RF]
    sine: dict[str, RF]
    q_fa: RF
    r_fa: RF
    q_ad: RF
    r_ad: RF
    q_fd: RF
    r_fd: RF

    def sign(self, first: str, second: str) -> int:
        return 1 if self.order.index(first) > self.order.index(second) else -1


P13_CAP = endpoint_projection.P13_CAP
P13_ORDERS = endpoint_projection.P13_ORDERS


def p13_tangents(order: tuple[str, str, str]) -> dict[str, P]:
    a_parameter, f_parameter, d_parameter = (P.variable(i) for i in range(3))
    tangent_a = P13_CAP * a_parameter
    tangent_f = (
        endpoint.TANGENT_LOWER
        + (endpoint.TANGENT_UPPER - endpoint.TANGENT_LOWER) * f_parameter
    )
    if order == ("D", "A", "F"):
        tangent_d = tangent_a * d_parameter
    elif order == ("A", "D", "F"):
        tangent_d = tangent_a + (tangent_f - tangent_a) * d_parameter
    elif order == ("A", "F", "D"):
        tangent_d = tangent_f + (1 - tangent_f) * d_parameter
    else:
        raise ValueError(order)
    return {"F": tangent_f, "A": tangent_a, "D": tangent_d}


def make_geometry(order: tuple[str, str, str], *, p13_cap: bool = False) -> Geometry:
    tangents = p13_tangents(order) if p13_cap else chamber_tangents(order)
    denominators = tuple(
        1 + tangents[name] * tangents[name] for name in ("F", "A", "D")
    )
    cosine: dict[str, RF] = {}
    sine: dict[str, RF] = {}
    for index, name in enumerate(("F", "A", "D")):
        powers = tuple(1 if axis == index else 0 for axis in range(3))
        cosine[name] = RF(1 - tangents[name] * tangents[name], powers, denominators)
        sine[name] = RF(2 * tangents[name], powers, denominators)

    def relative(first: str, second: str) -> tuple[RF, RF]:
        return (
            cosine[first] * cosine[second] + sine[first] * sine[second],
            sine[first] * cosine[second] - cosine[first] * sine[second],
        )

    q_fa, r_fa = relative("F", "A")
    q_ad, r_ad = relative("A", "D")
    q_fd, r_fd = relative("F", "D")
    return Geometry(order, cosine, sine, q_fa, r_fa, q_ad, r_ad, q_fd, r_fd)


def common_terms(geometry: Geometry) -> dict[str, RF]:
    c_f, c_a, c_d = (geometry.cosine[name] for name in ("F", "A", "D"))
    s_f, s_a, s_d = (geometry.sine[name] for name in ("F", "A", "D"))
    abs_r_fa = geometry.sign("F", "A") * geometry.r_fa
    abs_r_ad = geometry.sign("A", "D") * geometry.r_ad
    u_max = c_f * A + s_f * T - HALF
    v_choice = HALF - s_f if geometry.sign("F", "A") > 0 else s_f * U + c_f * T - HALF
    f_on_f = geometry.q_fa * u_max - geometry.r_fa * v_choice
    h_f = (geometry.q_fa + abs_r_fa) * HALF
    p = f_on_f - HALF - h_f
    k = u_max - (1 + geometry.q_fa + abs_r_fa) * HALF
    h_ad = (geometry.q_ad + abs_r_ad) * HALF
    wall_support = (c_d + s_d) * HALF
    x_lower = wall_support - MX
    y_lower = wall_support - Y0
    d_on_f_lower = c_a * x_lower + s_a * y_lower
    z_lower = c_d * x_lower + s_d * y_lower
    return {
        "u_max": u_max,
        "f_on_f": f_on_f,
        "h_f": h_f,
        "p": p,
        "k": k,
        "h_ad": h_ad,
        "d_on_f_lower": d_on_f_lower,
        "z_lower": z_lower,
        "q_f": -(c_a * U) - s_a * T,
        "q_g": -(c_d * U) - s_d * T,
        "q_h": s_d * U - c_d * T,
        "y_upper": s_a * U - HALF,
        "y_p13_lower": HALF - s_a * A - c_a * T,
        "x_p13_upper": c_a * A - s_a * T - HALF,
    }


def target(label: str, geometry: Geometry) -> RF:
    terms = common_terms(geometry)
    q1 = geometry.q_fa
    q2, r2 = geometry.q_ad, geometry.r_ad
    qfd, rfd = geometry.q_fd, geometry.r_fd
    h1, h2 = terms["h_f"], terms["h_ad"]
    if label == "f_f":
        return terms["f_on_f"] - terms["q_f"] - terms["d_on_f_lower"] - h1 - h2 - 1
    if label == "f_e":
        return (
            terms["u_max"]
            - (1 + q1) * HALF
            - q1 * (terms["q_f"] + terms["d_on_f_lower"] + HALF + h2)
        )
    if label in ("g_f_p13_3", "g_e_p13_3", "g_e_p13_0"):
        right = terms["q_g"] + terms["z_lower"] + h2 + HALF
        if label == "g_f_p13_3":
            y_choice = (
                terms["y_p13_lower"]
                if geometry.sign("A", "D") > 0
                else terms["y_upper"]
            )
            return q2 * terms["p"] - r2 * y_choice - right
        if label == "g_e_p13_3":
            y_choice = (
                terms["y_p13_lower"]
                if geometry.sign("F", "D") > 0
                else terms["y_upper"]
            )
            return q2 * terms["k"] - rfd * y_choice - q1 * right
        y_choice = -HALF if geometry.sign("A", "D") > 0 else terms["y_upper"]
        return q2 * terms["x_p13_upper"] - r2 * y_choice - right
    if label in ("hminus_f", "hminus_e"):
        right = terms["q_h"] + h2
        if label == "hminus_f":
            x_choice = terms["p"] if geometry.sign("A", "D") > 0 else -HALF
            return r2 * x_choice + q2 * terms["y_upper"] - right
        if geometry.sign("A", "D") > 0:
            return r2 * terms["k"] + qfd * terms["y_upper"] - q1 * right
        return -r2 * HALF + q2 * terms["y_upper"] - right
    if label == "hplus_e_p13_0":
        y_lower = -HALF
        if geometry.sign("A", "D") < 0:
            return q1 * (terms["q_h"] - h2) - r2 * terms["k"] - qfd * y_lower
        return terms["q_h"] + r2 * HALF - q2 * y_lower - h2
    raise ValueError(label)


STRICT_LABELS = endpoint_projection.STRICT_STANDARD_LABELS


def divide_by_sqrt2(value: Q) -> Q:
    """Divide a quadratic-field value by ``sqrt(2)`` exactly."""

    return value * SQRT2_Q.scale(HALF)


def audit_deformation_and_first_separator() -> dict[str, object]:
    """Check the scalar facts used before the finite branch ledger.

    On ``-1<w<0`` the radical ``p=sqrt(2-w^2)`` satisfies ``p>|w|``.
    Thus ``0<du/dw<1`` and ``-1/2<dt/dw<0``.  The exact signs below
    establish this domain for the complete deformation interval, so the
    interval constants ``T,U,MX,Y0`` used by the checker enclose the actual
    chart.  The remaining checks give a direct robust replay of the old
    first-separator argument.
    """

    w0 = U0 - T0
    w_upper = w0 + DELTA
    assert (w0 + 1).sign() > 0
    assert w_upper.sign() < 0
    assert (Q.coerce(HALF) - (U0 + DELTA)).sign() > 0

    # Since u increases, |B|=sqrt((1-u)^2+t^2)=sqrt(2-2u) does not
    # increase.  Compare its endpoint square with (1+3/250)^2.
    defect_square = A0 * A0 + T0 * T0
    defect_cap = Q.coerce(Fraction(253, 250) ** 2)
    assert (defect_cap - defect_square).sign() > 0

    # The deliberately weaker independent enclosure u+t<=u0+t0+delta
    # gives the exact lower bound for gamma=1-(u+t)/sqrt(2).  The first
    # separator needs only gamma>(3/250)*(5/2)=3/100: the first factor is
    # the defect-length excess and the second is the tangent upper bound.
    gamma_lower = 1 - divide_by_sqrt2(U0 + T0 + DELTA)
    required_gamma_lower = Fraction(3, 100)
    assert (gamma_lower - required_gamma_lower).sign() > 0

    tangent_lower = endpoint.TANGENT_LOWER
    tangent_upper = endpoint.TANGENT_UPPER
    tan_lower_numerator = 10 * tangent_lower - 6 * (1 - tangent_lower * tangent_lower)
    tan_upper_numerator = 5 * (1 - tangent_upper * tangent_upper) - 4 * (tangent_upper)
    sine_upper_numerator = 19 * (1 + tangent_upper * tangent_upper) - 40 * (
        tangent_upper
    )
    assert tan_lower_numerator > 0  # tan(theta)>6/5
    assert tan_upper_numerator > 0  # tan(theta)<5/2
    assert sine_upper_numerator > 0  # sin(theta)<19/20

    positive_order_margin = gamma_lower - required_gamma_lower
    negative_order_margin = Fraction(1, 20) - Fraction(5, 6) * Fraction(3, 250)
    assert positive_order_margin.sign() > 0
    assert negative_order_margin > 0

    return {
        "w_interval": {
            "lower": quadratic_record(w0),
            "upper": quadratic_record(w_upper),
            "strictly_inside": [-1, 0],
        },
        "calculus_enclosures": {
            "t": ["t0-delta", "t0"],
            "u": ["u0", "u0+delta"],
            "mx": ["mx0", "mx0+delta/2"],
            "horizontal_wall_support": ["my", "my+4*delta"],
            "derivative_facts": ["0<du/dw<1", "-1/2<dt/dw<0"],
        },
        "defect_length_cap": {
            "claim": "sqrt((1-u)^2+t^2)-1 < 3/250",
            "endpoint_square": quadratic_record(defect_square),
            "cap_square": str(Fraction(253, 250) ** 2),
        },
        "gamma_lower": quadratic_record(gamma_lower),
        "first_separator": {
            "required_gamma_lower": str(required_gamma_lower),
            "tan_theta_lower": "6/5",
            "tan_theta_upper": "5/2",
            "sin_theta_upper": "19/20",
            "r1_nonnegative_margin": quadratic_record(positive_order_margin),
            "r1_negative_margin": str(negative_order_margin),
        },
    }


def audit_angle_domain() -> list[tuple[str, Interval]]:
    def value(z: Fraction) -> Interval:
        return (A + 1) * (z * z) - T * (2 * z) + (1 - A)

    checks = [
        ("threaded lower outside", value(endpoint.TANGENT_LOWER)),
        ("threaded interior inside", -value(Fraction(3, 5))),
        ("threaded upper outside", value(endpoint.TANGENT_UPPER)),
        ("p13 cap negative", -(A * (1 - P13_CAP * P13_CAP) - T * (2 * P13_CAP))),
        ("1-t", 1 - T),
        ("t^2-a*u", T * T - A * U),
    ]
    for name, interval in checks:
        if interval.lo.sign() <= 0:
            raise AssertionError((name, interval))
    return checks


def audit_owner_pruning_ledger() -> dict[str, object]:
    """Replay and pin the discrete 80-to-44 owner-axis case partition.

    The case mapping is combinatorial and is imported from the endpoint
    checker.  Its sole deformation-sensitive scalar fact is
    ``t^2-a*u>0``; the independent interval enclosure below proves that fact
    uniformly on the perturbed scaffold.
    """

    endpoint_certificate = endpoint_owner.generate_certificate()
    expected_endpoint_hash = (
        "caa94aae6a7298d99c48f2113e464238e198e6a2a9b36a5628e133ad23440bed"
    )
    assert endpoint_certificate["kind"] == endpoint_owner.KIND
    assert endpoint_certificate["transcript_sha256"] == expected_endpoint_hash

    cases = endpoint_owner.structural_survivors()
    eliminated: dict[str, int] = {}
    remaining: dict[str, int] = {}
    for case in cases:
        reason = endpoint_owner.elimination(case)
        if reason is None:
            family = endpoint_owner.remaining_family(case)
            remaining[family] = remaining.get(family, 0) + 1
        else:
            eliminated[reason] = eliminated.get(reason, 0) + 1

    expected_eliminated = {
        "owner_sign_f_or_g_positive": 20,
        "unit_neighbour_m_positive_p13_3": 8,
        "angle_incompatible_m_positive_p13_0": 2,
        "unit_neighbour_f_negative_p13_0": 2,
        "prior_weak_h_positive_family": 4,
    }
    expected_remaining = {
        "m_negative": 10,
        "f_negative_p13_3": 8,
        "g_negative": 10,
        "h_negative": 10,
        "h_positive_fa_e": 6,
    }
    assert eliminated == expected_eliminated
    assert remaining == expected_remaining
    assert len(cases) == 80
    assert sum(eliminated.values()) == 36
    assert sum(remaining.values()) == 44

    perturbed_angle_gap = T * T - A * U
    assert perturbed_angle_gap.lo.sign() > 0
    return {
        "endpoint_checker_kind": endpoint_certificate["kind"],
        "endpoint_transcript_sha256": expected_endpoint_hash,
        "input_exact_cases": len(cases),
        "eliminated_exact_cases": sum(eliminated.values()),
        "remaining_exact_cases": sum(remaining.values()),
        "eliminated_families": eliminated,
        "remaining_families": remaining,
        "perturbed_angle_fact": {
            "name": "t^2-a*u",
            "interval": interval_record(perturbed_angle_gap),
        },
    }


def audit_structural() -> UpperAudit:
    # Rebuild the endpoint numerator with interval constants by temporarily
    # reproducing its two-frame formulas in the generic RF class.
    fold = UpperFold("structural")
    for combination in endpoint_structural.all_structural_combinations():
        if combination in endpoint_structural.SURVIVOR_SET:
            continue
        for order_text in endpoint_structural.ORDERS:
            # The unused D tangent is harmless; set it equal to A by fixing the
            # third variable to zero in a custom two-frame construction.
            parameter, gap = P.variable(0), P.variable(1)
            tf = (
                endpoint.TANGENT_LOWER
                + (endpoint.TANGENT_UPPER - endpoint.TANGENT_LOWER) * parameter
            )
            ta = tf + (1 - tf) * gap if order_text == "F<A" else tf * (1 - gap)
            df, da = 1 + tf * tf, 1 + ta * ta
            denoms = (df, da, P.constant(1))
            cf, sf = RF(1 - tf * tf, (1, 0, 0), denoms), RF(2 * tf, (1, 0, 0), denoms)
            ca, sa = RF(1 - ta * ta, (0, 1, 0), denoms), RF(2 * ta, (0, 1, 0), denoms)
            qfa, rfa = cf * ca + sf * sa, sf * ca - cf * sa
            absr = rfa if order_text == "A<F" else -rfa
            fa_axis, p13_branch, p10_branch, p8_branch = combination
            x13, y13 = ca * A - sa * T, -sa * A - ca * T
            constant = cf.constant_like
            xlo = [("X>=-.5", constant(-HALF))]
            xhi = [("X<=.5", constant(HALF))]
            ylo = [("Y>=-.5", constant(-HALF))]
            yhi = [("Y<=.5", constant(HALF))]
            if p13_branch == 0:
                xhi.append(("p13:0", x13 - HALF))
            elif p13_branch == 1:
                xlo.append(("p13:1", x13 + HALF))
            else:
                ylo.append(("p13:3", y13 + HALF))
            if p10_branch == 0:
                xhi.append(("p10:0", ca - HALF))
            else:
                ylo.append(("p10:3", HALF - sa))
            if p8_branch == 1:
                xlo.append(("p8:1", HALF - ca * U))
            else:
                yhi.append(("p8:2", sa * U - HALF))
            margins: dict[str, RF] = {}
            for ln, lo in xlo:
                for hn, hi in xhi:
                    margins[f"{hn}-{ln}"] = hi - lo
            for ln, lo in ylo:
                for hn, hi in yhi:
                    margins[f"{hn}-{ln}"] = hi - lo
            umax = cf * A + sf * T - HALF
            h = (1 + qfa + absr) * HALF
            if fa_axis == "f":
                v = sf * U + cf * T - HALF if order_text == "F<A" else HALF - sf
                xupper = qfa * umax - rfa * v - h
                for ln, lo in xlo:
                    margins[f"FAf-{ln}"] = xupper - lo
            elif order_text == "A<F":
                for xn, xl in xlo:
                    for yn, yl in ylo:
                        margins[f"FAe-{xn}-{yn}"] = umax - h - qfa * xl - rfa * yl
            else:
                for xn, xl in xlo:
                    for yn, yh in yhi:
                        margins[f"FAe-{xn}-{yn}"] = umax - h - qfa * xl - rfa * yh
            weights = endpoint_structural.margin_combination(combination, order_text)
            weighted = sum(
                (weight * margins[name] for name, weight in weights.items()),
                start=cf.constant_like(0),
            )
            upper = maximum_upper(weighted.numerator)
            fold.add(f"{combination!r}|{order_text}", upper)
            del weighted, margins, upper
            if fold.count % 4 == 0:
                gc.collect()
    return fold.finish(38, strictly_negative=True)


def audit_weak() -> tuple[UpperAudit, UpperAudit]:
    """Return exact upper hulls for ``P`` and the weak-family contradiction."""

    p_fold = UpperFold("weak-p")
    sum_fold = UpperFold("weak-sum")
    for order in endpoint.ORDERS:
        p_numerator, total_numerator = weak_polynomials(order)
        p_fold.add("".join(order), maximum_upper(p_numerator))
        del p_numerator
        sum_fold.add("".join(order), maximum_upper(total_numerator))
        del total_numerator
        gc.collect()
    return (
        p_fold.finish(6, strictly_negative=True),
        sum_fold.finish(6, strictly_negative=True),
    )


def audit_strict_projection() -> UpperAudit:
    """Replay the 42 projection charts that were strict at the endpoint."""

    fold = UpperFold("projection")
    for label in STRICT_LABELS:
        for order in endpoint.ORDERS:
            geometry = make_geometry(order)
            function = target(label, geometry)
            upper = maximum_upper(function.numerator)
            fold.add(f"{label}|{''.join(order)}|full", upper)
            del geometry, function, upper
            gc.collect()
    for label in ("g_e_p13_0", "hplus_e_p13_0"):
        for order in P13_ORDERS:
            geometry = make_geometry(order, p13_cap=True)
            function = target(label, geometry)
            upper = maximum_upper(function.numerator)
            fold.add(f"{label}|{''.join(order)}|p13-cap", upper)
            del geometry, function, upper
            gc.collect()
    return fold.finish(42, strictly_negative=True)


def audit_nonstrict_endpoint() -> UpperAudit:
    """Replay the six endpoint inequalities used by the monotonic argument."""

    fold = UpperFold("endpoint-hplus")
    for order in endpoint.ORDERS:
        record = endpoint_projection.chamber_record(
            "hplus_e_p13_3",
            order,
            p13_cap=False,
        )
        coefficient = record["maximum_coefficient"]
        upper = Q(
            Fraction(coefficient["rational"]),
            Fraction(coefficient["sqrt2"]),
        )
        fold.add("".join(order), upper)
        del record, coefficient, upper
    return fold.finish(6, strictly_negative=False)


def audit_hplus_identities() -> dict[str, str]:
    """Verify the two deformation identities in an exact tiny polynomial ring.

    Avoiding a computer-algebra import keeps the interval replay's resident
    memory small.  Angle differences are expanded into six formal sine and
    cosine variables, and the result is reduced exactly modulo the three
    unit-circle relations.
    """

    variable_count = 9
    ct_i, st_i, cp_i, sp_i, cq_i, sq_i, t_i, t0_i, u_i = range(variable_count)

    class Formal:
        def __init__(self, coefficients: dict[tuple[int, ...], Fraction]):
            self.coefficients = {
                exponent: coefficient
                for exponent, coefficient in coefficients.items()
                if coefficient
            }

        @staticmethod
        def coerce(value: Formal | Fraction | int) -> Formal:
            if isinstance(value, Formal):
                return value
            coefficient = Fraction(value)
            exponent = (0,) * variable_count
            return Formal({exponent: coefficient} if coefficient else {})

        @staticmethod
        def variable(index: int) -> Formal:
            exponent = [0] * variable_count
            exponent[index] = 1
            return Formal({tuple(exponent): Fraction(1)})

        def __add__(self, other: Formal | Fraction | int) -> Formal:
            other = self.coerce(other)
            result = dict(self.coefficients)
            for exponent, coefficient in other.coefficients.items():
                result[exponent] = result.get(exponent, Fraction(0)) + coefficient
                if not result[exponent]:
                    del result[exponent]
            return Formal(result)

        __radd__ = __add__

        def __neg__(self) -> Formal:
            return Formal(
                {
                    exponent: -coefficient
                    for exponent, coefficient in self.coefficients.items()
                }
            )

        def __sub__(self, other: Formal | Fraction | int) -> Formal:
            return self + (-self.coerce(other))

        def __rsub__(self, other: Formal | Fraction | int) -> Formal:
            return self.coerce(other) - self

        def __mul__(self, other: Formal | Fraction | int) -> Formal:
            other = self.coerce(other)
            result: dict[tuple[int, ...], Fraction] = {}
            for left_exponent, left_coefficient in self.coefficients.items():
                for right_exponent, right_coefficient in other.coefficients.items():
                    exponent = tuple(
                        left + right
                        for left, right in zip(
                            left_exponent, right_exponent, strict=True
                        )
                    )
                    result[exponent] = (
                        result.get(exponent, Fraction(0))
                        + left_coefficient * right_coefficient
                    )
                    if not result[exponent]:
                        del result[exponent]
            return Formal(result)

        __rmul__ = __mul__

        def __pow__(self, exponent: int) -> Formal:
            result = Formal.coerce(1)
            for _ in range(exponent):
                result *= self
            return result

        def substitute(self, index: int, replacement: Formal) -> Formal:
            result = Formal.coerce(0)
            for exponent, coefficient in self.coefficients.items():
                base_exponent = list(exponent)
                power = base_exponent[index]
                base_exponent[index] = 0
                result += (
                    Formal({tuple(base_exponent): coefficient}) * replacement**power
                )
            return result

        def reduced(self) -> Formal:
            result = dict(self.coefficients)
            for cosine_index, sine_index in (
                (ct_i, st_i),
                (cp_i, sp_i),
                (cq_i, sq_i),
            ):
                while True:
                    reducible = next(
                        (
                            (exponent, coefficient)
                            for exponent, coefficient in result.items()
                            if exponent[cosine_index] >= 2
                        ),
                        None,
                    )
                    if reducible is None:
                        break
                    exponent, coefficient = reducible
                    del result[exponent]
                    base = list(exponent)
                    base[cosine_index] -= 2
                    base_tuple = tuple(base)
                    result[base_tuple] = (
                        result.get(base_tuple, Fraction(0)) + coefficient
                    )
                    if not result[base_tuple]:
                        del result[base_tuple]
                    sine_term = list(base)
                    sine_term[sine_index] += 2
                    sine_tuple = tuple(sine_term)
                    result[sine_tuple] = (
                        result.get(sine_tuple, Fraction(0)) - coefficient
                    )
                    if not result[sine_tuple]:
                        del result[sine_tuple]
            return Formal(result)

    ct, st, cp, sp_, cq, sq, t, t0, u = (
        Formal.variable(index) for index in range(variable_count)
    )
    a = 1 - u
    q1 = ct * cp + st * sp_
    r1 = st * cp - ct * sp_
    q2 = cp * cq + sp_ * sq
    r2 = sp_ * cq - cp * sq
    qfd = ct * cq + st * sq
    qh = u * sq - t * cq
    y_lower = Fraction(1, 2) - a * sp_ - t * cp
    u_max = a * ct + t * st - Fraction(1, 2)

    # phi>=psi, so r2>=0 and h2=(q2+r2)/2.
    h2_positive = (q2 + r2) * Fraction(1, 2)
    gap_positive = qh + r2 * Fraction(1, 2) - q2 * y_lower - h2_positive
    factorization = -(1 - sp_) * q2 - r2 * (u * cp + t * sp_)
    assert not (gap_positive - factorization).reduced().coefficients

    # phi<=psi, so r2<=0.  Both signs of r1 occur among the six charts.
    h2_negative = (q2 - r2) * Fraction(1, 2)
    expected_slope = -2 * r2 * st
    for sign in (-1, 1):
        abs_r1 = sign * r1
        k_support = u_max - (1 + q1 + abs_r1) * Fraction(1, 2)
        gap_negative = q1 * (qh - h2_negative) - r2 * k_support - qfd * y_lower
        gap_at_t0 = gap_negative.substitute(t_i, t0)
        claimed_difference = (t - t0) * expected_slope
        assert (
            not (gap_negative - gap_at_t0 - claimed_difference).reduced().coefficients
        )

    return {
        "phi_at_least_psi": (
            "G=-(1-sin(phi))*cos(phi-psi)-sin(phi-psi)*(u*cos(phi)+t*sin(phi))"
        ),
        "phi_at_most_psi": ("G(t)-G(t0)=2*(t-t0)*sin(psi-phi)*sin(theta)"),
    }


@functools.lru_cache(maxsize=1)
def generate_certificate() -> dict[str, object]:
    """Generate and verify the complete local perturbation certificate."""

    deformation = audit_deformation_and_first_separator()
    domain_checks = audit_angle_domain()
    structural = audit_structural()
    weak_p, weak_sum = audit_weak()
    owner_pruning = audit_owner_pruning_ledger()
    projection = audit_strict_projection()
    nonstrict = audit_nonstrict_endpoint()
    hplus_identities = audit_hplus_identities()

    transcript = hashlib.sha256()
    transcript.update(f"kind|{KIND}\ndelta|{DELTA}\n".encode())
    for name, interval in domain_checks:
        transcript.update(
            (
                "domain|"
                + name
                + "|"
                + interval.lo.transcript_text()
                + "|"
                + interval.hi.transcript_text()
                + "\n"
            ).encode()
        )
    for family, audit in (
        ("structural", structural),
        ("weak-p", weak_p),
        ("weak-sum", weak_sum),
        ("projection", projection),
        ("endpoint-hplus", nonstrict),
    ):
        transcript.update(
            (
                f"{family}|{audit.count}|{audit.negative_count}|"
                f"{audit.zero_count}|{audit.largest_upper.transcript_text()}|"
                f"{audit.transcript_sha256}\n"
            ).encode()
        )
    transcript.update(
        (
            "owner-pruning|"
            + str(owner_pruning["input_exact_cases"])
            + "|"
            + str(owner_pruning["eliminated_exact_cases"])
            + "|"
            + str(owner_pruning["remaining_exact_cases"])
            + "|"
            + str(owner_pruning["endpoint_transcript_sha256"])
            + "\n"
        ).encode()
    )
    transcript.update(
        b"hplus-positive|-(1-sin(phi))*cos(phi-psi)-"
        b"sin(phi-psi)*(u*cos(phi)+t*sin(phi))\n"
    )
    transcript.update(b"hplus-negative|G(t)-G(t0)=2*(t-t0)*sin(psi-phi)*sin(theta)\n")

    return {
        "kind": KIND,
        "status": "certified",
        "theorem_scope": THEOREM_SCOPE,
        "claims": [
            "L1 hole implies p9 lost or p12 lost",
            "R1 hole implies p6 lost or p3 lost",
        ],
        "delta_interval": ["0", str(DELTA)],
        "arithmetic": {
            "decision_arithmetic": "exact Q(sqrt(2)) intervals and rational Bernstein conversion",
            "floating_point_used_for_decisions": False,
            "optimizer_used": False,
            "display_floats_are_diagnostics_only": True,
        },
        "deformation_and_first_separator": deformation,
        "domain_checks": {
            name: interval_record(interval) for name, interval in domain_checks
        },
        "owner_pruning_ledger": owner_pruning,
        "strict_certificates": {
            "structural": {
                "charts": structural.count,
                "largest_upper": quadratic_record(structural.largest_upper),
                "transcript_sha256": structural.transcript_sha256,
            },
            "weak_p_support": {
                "charts": weak_p.count,
                "largest_upper": quadratic_record(weak_p.largest_upper),
                "transcript_sha256": weak_p.transcript_sha256,
            },
            "weak_contradiction": {
                "charts": weak_sum.count,
                "largest_upper": quadratic_record(weak_sum.largest_upper),
                "transcript_sha256": weak_sum.transcript_sha256,
            },
            "projection": {
                "charts": projection.count,
                "largest_upper": quadratic_record(projection.largest_upper),
                "transcript_sha256": projection.transcript_sha256,
            },
        },
        "nonstrict_hplus": {
            "endpoint_charts": nonstrict.count,
            "endpoint_largest_upper": quadratic_record(nonstrict.largest_upper),
            "endpoint_zero_charts": nonstrict.zero_count,
            "endpoint_transcript_sha256": nonstrict.transcript_sha256,
            "exact_symbolic_identities": hplus_identities,
            "strict_face": "closed equality requires W=1/2, but ownership gives W<1/2",
        },
        "local_wall_charts": {
            "L1": "upper support Y0=my+eta with 0<=eta<4*delta",
            "R1": "bottom support Y0=my after reflection through p6",
            "common_interval": "my<=Y0<=my+4*delta",
        },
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

    strict = certificate["strict_certificates"]
    assert isinstance(strict, dict)
    structural = strict["structural"]
    weak = strict["weak_contradiction"]
    projection = strict["projection"]
    assert isinstance(structural, dict)
    assert isinstance(weak, dict)
    assert isinstance(projection, dict)
    print("Green perturbed upper-middle certificate: PASS")
    print(f"scope={certificate['theorem_scope']}")
    print(
        "strict charts="
        f"{structural['charts']}+{weak['charts']}+{projection['charts']} "
        "largest uppers="
        f"{structural['largest_upper']['float']:.12g},"
        f"{weak['largest_upper']['float']:.12g},"
        f"{projection['largest_upper']['float']:.12g}"
    )
    print("endpoint-nonstrict h+ charts=6 (analytic monotonic stability)")
    print(f"sha256={certificate['transcript_sha256']}")


if __name__ == "__main__":
    main()
