#!/usr/bin/env python3
"""Exact projection-chain proof for the final 44 upper Green ``L1`` cases.

The structural and owner-axis checkers leave five disjoint exact families:

``m-`` (10), ``f-`` with ``p13`` branch 3 (8), ``g-`` (10), ``h-`` (10),
and ``h+`` with first separator axis ``e`` (6).  This checker proves that
none is feasible.  It drops the second carrier's neighbour escape and every
``p10`` condition; those binary branches are therefore covered together.

Write ``c_F=Ue+Vn``, ``c_A=Xf+Ym`` and
``c_D=q+Zg+Wh``, where ``q=(-u,-t)``.  The two transformed wall inequalities
for ``D`` imply, with ``H_D=(cos(psi)+sin(psi))/2``,

``(Zg+Wh)_x >= H_D-mx`` and ``(Zg+Wh)_y >= H_D-y0``.       (2)

Because every frame angle is in the first quadrant, (2) gives lower support
bounds both on ``f`` and on ``g``.  These bounds turn the hard branches into
directed projection chains.

* On ``m-``, the ``p8`` branch gives ``Y<=u*sin(phi)-1/2``.  Combining this
  with the ``A--D`` separator and only ``|Z|,|W|<=1/2`` requires
  ``t*cos(phi)>=1``, impossible because ``t<1``.
* On ``f-``, ``A`` lies between ``F`` and ``D`` in the ``f`` projection.  If
  the first separator is owned by ``f`` this is literally the chain
  ``F>A>D``.  If it is owned by ``e``, eliminating ``X`` from that separator
  gives the same scalar obstruction.  Bound (2) closes both cases.
* On ``g-``, the ``A--D`` separator requires a lower ``g`` projection for
  ``A``.  The first separator and the ``p13``/``p8`` carrier bounds give a
  strictly smaller upper projection.  Bound (2) supplies the lower bound on
  ``Z``.
* On ``h-``, the crude bound ``W>=-1/2`` already suffices once the first
  separator and the ``p8`` upper bound are combined.
* On ``h+``, strict interior containment gives ``W<1/2``.  The separator
  therefore requires a strictly positive scalar margin, while the first
  separator and the appropriate ``p13`` lower bound make that margin
  nonpositive.

The branch-0 condition for ``p13`` additionally implies
``a*cos(phi)-t*sin(phi)>=0``.  In the half-angle tangent ``x`` its numerator
is ``a*(1-x^2)-2*t*x``, which is strictly decreasing.  This checker verifies
exactly that it is already negative at ``x=34/125``.  Hence the three
polynomial charts with ``x<=34/125`` cover every such branch.

For each remaining angle-order chart, half-angle tangents make the scalar
margin a rational function with a positive denominator.  Exact
tensor-product Bernstein coefficients in ``Q(sqrt(2))`` prove 42 cleared
numerators strictly negative.  The six ``h+``/``p13=3`` charts are merely
nonpositive, with equality possible only on closed relaxation faces; the
strict inequality from ``W<1/2`` still gives the contradiction.  There are
48 root charts in total and no subdivision.

This is a document-proof checker, not an atlas bound source.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from dataclasses import dataclass
from fractions import Fraction
from typing import Any

import s17_green_l1_upper_weak as exact


P = exact.Polynomial
Q = exact.Quadratic
KIND = "s17_green_l1_upper_projection_v1"
HALF = Fraction(1, 2)
P13_CAP = Fraction(34, 125)
P13_ORDERS = (("D", "A", "F"), ("A", "D", "F"), ("A", "F", "D"))
Y0 = exact.SQRT2 - HALF
MX = exact.SQRT2 - exact.T * HALF
EXACT_CASES_COVERED = 44


@dataclass(frozen=True)
class RationalFunction:
    numerator: P
    powers: tuple[int, int, int]
    denominators: tuple[P, P, P]

    def constant_like(self, value: Q | Fraction | int) -> RationalFunction:
        return RationalFunction(P.constant(value), (0, 0, 0), self.denominators)

    @staticmethod
    def polynomial_power(value: P, exponent: int) -> P:
        result = P.constant(1)
        for _ in range(exponent):
            result = result * value
        return result

    def lifted_numerator(self, powers: tuple[int, int, int]) -> P:
        result = self.numerator
        for denominator, source, target in zip(
            self.denominators, self.powers, powers, strict=True
        ):
            result = result * self.polynomial_power(denominator, target - source)
        return result

    def _check_context(self, other: RationalFunction) -> None:
        if self.denominators != other.denominators:
            raise ValueError("incompatible rational-function contexts")

    def __add__(self, other: RationalFunction | Q | Fraction | int) -> RationalFunction:
        if not isinstance(other, RationalFunction):
            other = self.constant_like(other)
        self._check_context(other)
        powers = tuple(max(a, b) for a, b in zip(self.powers, other.powers))
        return RationalFunction(
            self.lifted_numerator(powers) + other.lifted_numerator(powers),
            powers,
            self.denominators,
        )

    __radd__ = __add__

    def __neg__(self) -> RationalFunction:
        return RationalFunction(-self.numerator, self.powers, self.denominators)

    def __sub__(self, other: RationalFunction | Q | Fraction | int) -> RationalFunction:
        return self + (
            -other if isinstance(other, RationalFunction) else -Q.coerce(other)
        )

    def __rsub__(
        self, other: RationalFunction | Q | Fraction | int
    ) -> RationalFunction:
        return (-self) + other

    def __mul__(self, other: RationalFunction | Q | Fraction | int) -> RationalFunction:
        if not isinstance(other, RationalFunction):
            return RationalFunction(
                self.numerator * other, self.powers, self.denominators
            )
        self._check_context(other)
        return RationalFunction(
            self.numerator * other.numerator,
            tuple(a + b for a, b in zip(self.powers, other.powers)),
            self.denominators,
        )

    __rmul__ = __mul__


@dataclass(frozen=True)
class Geometry:
    order: tuple[str, str, str]
    cosine: dict[str, RationalFunction]
    sine: dict[str, RationalFunction]
    q_fa: RationalFunction
    r_fa: RationalFunction
    q_ad: RationalFunction
    r_ad: RationalFunction
    q_fd: RationalFunction
    r_fd: RationalFunction

    def sign(self, first: str, second: str) -> int:
        return 1 if self.order.index(first) > self.order.index(second) else -1


def p13_tangents(order: tuple[str, str, str]) -> dict[str, P]:
    if order not in P13_ORDERS:
        raise ValueError(order)
    a_parameter = P.variable(0)
    f_parameter = P.variable(1)
    d_parameter = P.variable(2)
    tangent_a = P13_CAP * a_parameter
    tangent_f = (
        exact.TANGENT_LOWER + (exact.TANGENT_UPPER - exact.TANGENT_LOWER) * f_parameter
    )
    if order == ("D", "A", "F"):
        tangent_d = tangent_a * d_parameter
    elif order == ("A", "D", "F"):
        tangent_d = tangent_a + (tangent_f - tangent_a) * d_parameter
    else:
        tangent_d = tangent_f + (1 - tangent_f) * d_parameter
    return {"F": tangent_f, "A": tangent_a, "D": tangent_d}


def make_geometry(order: tuple[str, str, str], *, p13_cap: bool = False) -> Geometry:
    tangents = p13_tangents(order) if p13_cap else exact.chamber_tangents(order)
    denominators = tuple(
        1 + tangents[name] * tangents[name] for name in ("F", "A", "D")
    )
    cosine: dict[str, RationalFunction] = {}
    sine: dict[str, RationalFunction] = {}
    for index, name in enumerate(("F", "A", "D")):
        powers = tuple(1 if axis == index else 0 for axis in range(3))
        cosine[name] = RationalFunction(
            1 - tangents[name] * tangents[name], powers, denominators
        )
        sine[name] = RationalFunction(2 * tangents[name], powers, denominators)

    def relative(first: str, second: str) -> tuple[RationalFunction, RationalFunction]:
        return (
            cosine[first] * cosine[second] + sine[first] * sine[second],
            sine[first] * cosine[second] - cosine[first] * sine[second],
        )

    q_fa, r_fa = relative("F", "A")
    q_ad, r_ad = relative("A", "D")
    q_fd, r_fd = relative("F", "D")
    return Geometry(order, cosine, sine, q_fa, r_fa, q_ad, r_ad, q_fd, r_fd)


def common_terms(geometry: Geometry) -> dict[str, RationalFunction]:
    c_f, c_a, c_d = (geometry.cosine[name] for name in ("F", "A", "D"))
    s_f, s_a, s_d = (geometry.sine[name] for name in ("F", "A", "D"))
    abs_r_fa = geometry.sign("F", "A") * geometry.r_fa
    abs_r_ad = geometry.sign("A", "D") * geometry.r_ad
    u_max = c_f * exact.A + s_f * exact.T - HALF
    v_choice = (
        HALF - s_f
        if geometry.sign("F", "A") > 0
        else s_f * exact.U + c_f * exact.T - HALF
    )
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
    q_f = -(c_a * exact.U) - s_a * exact.T
    q_g = -(c_d * exact.U) - s_d * exact.T
    q_h = s_d * exact.U - c_d * exact.T
    y_upper = s_a * exact.U - HALF
    y_p13_lower = HALF - s_a * exact.A - c_a * exact.T
    x_p13_upper = c_a * exact.A - s_a * exact.T - HALF
    return {
        "abs_r_fa": abs_r_fa,
        "abs_r_ad": abs_r_ad,
        "u_max": u_max,
        "f_on_f": f_on_f,
        "h_f": h_f,
        "p": p,
        "k": k,
        "h_ad": h_ad,
        "d_on_f_lower": d_on_f_lower,
        "z_lower": z_lower,
        "q_f": q_f,
        "q_g": q_g,
        "q_h": q_h,
        "y_upper": y_upper,
        "y_p13_lower": y_p13_lower,
        "x_p13_upper": x_p13_upper,
    }


def target(label: str, geometry: Geometry) -> RationalFunction:
    terms = common_terms(geometry)
    q1 = geometry.q_fa
    q2, r2 = geometry.q_ad, geometry.r_ad
    qfd, rfd = geometry.q_fd, geometry.r_fd
    h1, h2 = terms["h_f"], terms["h_ad"]
    if label == "f_f":
        return terms["f_on_f"] - terms["q_f"] - terms["d_on_f_lower"] - h1 - h2 - 1
    if label == "f_e":
        x_numerator = terms["u_max"] - (1 + q1) * HALF
        right = terms["q_f"] + terms["d_on_f_lower"] + HALF + h2
        return x_numerator - q1 * right
    if label in ("g_f_p13_3", "g_e_p13_3", "g_e_p13_0"):
        right = terms["q_g"] + terms["z_lower"] + h2 + HALF
        if label == "g_f_p13_3":
            y_choice = (
                terms["y_p13_lower"]
                if geometry.sign("A", "D") > 0
                else terms["y_upper"]
            )
            a_upper = q2 * terms["p"] - r2 * y_choice
            return a_upper - right
        if label == "g_e_p13_3":
            y_choice = (
                terms["y_p13_lower"]
                if geometry.sign("F", "D") > 0
                else terms["y_upper"]
            )
            return q2 * terms["k"] - rfd * y_choice - q1 * right
        y_choice = -HALF if geometry.sign("A", "D") > 0 else terms["y_upper"]
        a_upper = q2 * terms["x_p13_upper"] - r2 * y_choice
        return a_upper - right
    if label in ("hminus_f", "hminus_e"):
        right = terms["q_h"] + h2
        if label == "hminus_f":
            x_choice = terms["p"] if geometry.sign("A", "D") > 0 else -HALF
            return r2 * x_choice + q2 * terms["y_upper"] - right
        if geometry.sign("A", "D") > 0:
            return r2 * terms["k"] + qfd * terms["y_upper"] - q1 * right
        return -r2 * HALF + q2 * terms["y_upper"] - right
    if label in ("hplus_e_p13_3", "hplus_e_p13_0"):
        y_lower = terms["y_p13_lower"] if label.endswith("3") else -HALF
        if geometry.sign("A", "D") < 0:
            return q1 * (terms["q_h"] - h2) - r2 * terms["k"] - qfd * y_lower
        return terms["q_h"] + r2 * HALF - q2 * y_lower - h2
    raise ValueError(label)


STRICT_STANDARD_LABELS = (
    "f_f",
    "f_e",
    "g_f_p13_3",
    "g_e_p13_3",
    "hminus_f",
    "hminus_e",
)
POLYNOMIAL_EXACT_CASES = {
    "f_f": 4,
    "f_e": 4,
    "g_f_p13_3": 4,
    "g_e_p13_3": 4,
    "g_e_p13_0": 2,
    "hminus_f": 4,
    "hminus_e": 6,
    "hplus_e_p13_3": 4,
    "hplus_e_p13_0": 2,
}
DIRECT_M_NEGATIVE_CASES = 10


@dataclass(frozen=True)
class DomainChecks:
    p13_cap_numerator: Q
    t_minus_one: Q


def validate_domains() -> DomainChecks:
    """Check the threaded chart, the p13 cap, and the direct ``m-`` fact."""

    exact.validate_angle_domain()
    p13_cap_numerator = exact.A * (1 - P13_CAP * P13_CAP) - exact.T * (2 * P13_CAP)
    t_minus_one = exact.T - 1
    assert exact.A.sign() > 0
    assert exact.T.sign() > 0
    assert p13_cap_numerator == Q(Fraction(37476, 53125), Fraction(-132752, 265625))
    assert p13_cap_numerator.sign() < 0
    assert P13_CAP < exact.TANGENT_LOWER
    assert t_minus_one == Q(Fraction(-5, 17), Fraction(2, 17))
    assert t_minus_one.sign() < 0
    return DomainChecks(p13_cap_numerator, t_minus_one)


def chamber_record(
    label: str,
    order: tuple[str, str, str],
    *,
    p13_cap: bool,
) -> dict[str, Any]:
    geometry = make_geometry(order, p13_cap=p13_cap)
    function = target(label, geometry)
    summary = exact.bernstein_summary(function.numerator)
    nonpositive = label == "hplus_e_p13_3"
    if nonpositive:
        assert summary.maximum_coefficient.sign() <= 0
    else:
        assert summary.maximum_coefficient.sign() < 0
    return {
        "label": label,
        "order": list(order),
        "chart": "p13_branch_0_cap" if p13_cap else "full_order_chamber",
        "denominator_powers": list(function.powers),
        "degrees": list(summary.degrees),
        "power_term_count": summary.power_term_count,
        "bernstein_coefficient_count": summary.coefficient_count,
        "required_sign": "nonpositive" if nonpositive else "negative",
        "maximum_coefficient": summary.maximum_coefficient.as_json(),
        "maximum_coefficient_float": summary.maximum_coefficient.to_float(),
    }


def generate_certificate() -> dict[str, Any]:
    """Generate and exactly verify the 48 root-chart certificates."""

    domain = validate_domains()
    chambers: list[dict[str, Any]] = []
    for label in STRICT_STANDARD_LABELS + ("hplus_e_p13_3",):
        for order in exact.ORDERS:
            chambers.append(chamber_record(label, order, p13_cap=False))
    for label in ("g_e_p13_0", "hplus_e_p13_0"):
        for order in P13_ORDERS:
            chambers.append(chamber_record(label, order, p13_cap=True))

    assert len(chambers) == 48
    assert sum(POLYNOMIAL_EXACT_CASES.values()) + DIRECT_M_NEGATIVE_CASES == (
        EXACT_CASES_COVERED
    )
    transcript = hashlib.sha256()
    for chamber in chambers:
        coefficient = chamber["maximum_coefficient"]
        transcript.update(
            (
                chamber["label"]
                + "|"
                + "".join(chamber["order"])
                + "|"
                + chamber["chart"]
                + "|"
                + ",".join(map(str, chamber["denominator_powers"]))
                + "|"
                + ",".join(map(str, chamber["degrees"]))
                + "|"
                + coefficient["rational"]
                + "|"
                + coefficient["sqrt2"]
                + "\n"
            ).encode()
        )
    transcript.update(
        (
            "p13-cap|"
            + domain.p13_cap_numerator.transcript_text()
            + "\n"
            + "t-minus-one|"
            + domain.t_minus_one.transcript_text()
            + "\n"
        ).encode()
    )
    return {
        "kind": KIND,
        "status": "certified",
        "theorem_scope": "final 44 exact upper-L1 cases after owner-axis pruning",
        "relaxations": [
            "drop every p10 exclusion",
            "drop the second carrier's neighbour exclusion",
        ],
        "input_exact_cases": EXACT_CASES_COVERED,
        "direct_m_negative_cases": DIRECT_M_NEGATIVE_CASES,
        "polynomial_families": {
            label: {"exact_cases": count}
            for label, count in POLYNOMIAL_EXACT_CASES.items()
        },
        "polynomial_exact_cases": sum(POLYNOMIAL_EXACT_CASES.values()),
        "p13_branch_0_chart": {
            "half_tangent_cap": str(P13_CAP),
            "cap_polynomial_value": domain.p13_cap_numerator.as_json(),
            "cap_polynomial_value_float": domain.p13_cap_numerator.to_float(),
            "order_charts": [list(order) for order in P13_ORDERS],
        },
        "direct_m_negative_fact": {
            "name": "t-1",
            "value": domain.t_minus_one.as_json(),
            "value_float": domain.t_minus_one.to_float(),
        },
        "root_chamber_count": len(chambers),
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
    strict_worst = max(
        chamber["maximum_coefficient_float"]
        for chamber in certificate["chambers"]
        if chamber["required_sign"] == "negative"
    )
    print(
        "Green upper-L1 projection-chain certificate: PASS "
        f"exact_cases={certificate['input_exact_cases']}->0 "
        f"root_chambers={certificate['root_chamber_count']} "
        f"strict_worst={strict_worst:.12g} "
        f"sha256={certificate['transcript_sha256']}"
    )


if __name__ == "__main__":
    main()
