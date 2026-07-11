#!/usr/bin/env python3
"""Regenerate exact Bernstein certificates for the four-center transition.

The verifier works over ``QQ`` throughout.  It derives every tensor-product
Bernstein coefficient from the displayed polynomial formula; no floating-point
coefficient or precomputed sign assertion is trusted.

The large residual is deliberately split.  Mixed-axis cases and same-axis
cases away from the equality collar use squared diagonal residuals.  The
same-axis touching collar does not: its squared residual has a curved interior
zero set, so no finite rectangular subdivision can have coefficientwise
nonnegative Bernstein expansions across that curve.  Those cases are checked
by ``verify_four_center_same_axis.py`` using an unsquared comparison instead.
The aggregate hashes for this script are pinned in the committed transition
manifest.

This script is intentionally separate from atlas closure.  It verifies a book
theorem and does not read or update either persisted atlas.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
import sys
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Iterable, Sequence

import sympy as sp

try:
    from exact_bernstein import SparsePolynomial, unit_box_bernstein
except ModuleNotFoundError:  # Imported as ``scripts.verify_four_center_transition``.
    from scripts.exact_bernstein import SparsePolynomial, unit_box_bernstein


ROOT = Path(__file__).resolve().parents[1]
DEFAULT_MANIFEST = (
    ROOT
    / "continuity-work"
    / "certificates"
    / "four-center-transition"
    / "transition-bernstein-manifest.json"
)
MANIFEST_SCHEMA = "square-facts.four-center-transition-bernstein.v1"


@dataclass(frozen=True)
class CertificateSummary:
    """A compact reproducibility record for one Bernstein expansion."""

    name: str
    variables: tuple[str, ...]
    degrees: tuple[int, ...]
    coefficient_count: int
    zero_count: int
    minimum: Fraction
    digest: str


@dataclass(frozen=True)
class ResidualCertificateSummary:
    shard_index: int
    shard_count: int
    case_count: int
    coefficient_count: int
    zero_count: int
    minimum: Fraction
    digest: str


@dataclass(frozen=True)
class ScalarCrossoverSummary:
    """Exact Sturm data for the two scalar transition branches."""

    isolating_interval: tuple[Fraction, Fraction]
    roots_in_transition_interval: int


@dataclass(frozen=True)
class AnalyticRepairSummary:
    """Exact identity checks for repaired historical algebra steps."""

    half_width_integer_margin: int
    wide_coefficient_identity_count: int


def analytic_repair_certificates() -> AnalyticRepairSummary:
    """Check the exact identities used to repair three analytic reductions."""

    # The old rational estimate for F(1/2) had the wrong strict direction.
    # Two legitimate squarings reduce the needed radical inequality to this
    # positive integer margin.
    half_width_margin = 3 * 15_344**2 - 26_515**2
    if half_width_margin != 3_269_783:
        raise AssertionError("half-width radical comparison changed")

    z = sp.symbols("z")
    root_two = sp.sqrt(2)
    cosine = (1 - z**2) / (1 + z**2)
    sine = 2 * z / (1 + z**2)
    p = (cosine - sine) / 2
    n_at_root_two = cosine - root_two * sine - p * (
        root_two * cosine + sine
    ) ** 2
    kappa = (9 + 4 * root_two) / 7
    expected_endpoint = (
        z
        * (2 - 4 * root_two)
        / (1 + z**2) ** 3
        * (1 + z**4 - kappa * z * (1 - z**2))
    )
    if sp.cancel(n_at_root_two - expected_endpoint) != 0:
        raise AssertionError("the repaired t-cap endpoint factorization changed")
    if sp.ask(sp.Q.positive(sp.Rational(5, 2) - kappa)) is not True:
        raise AssertionError("the exact kappa bound could not be certified")
    # max z(1-z^2)=2/(3 sqrt(3)); its comparison with 2/5 squares to 25<27.

    d, m = sp.symbols("d m")
    wide_cosine = (m - d) / 2
    wide_sine = (m + d) / 2
    actual = (
        wide_cosine**2
        - wide_sine**2
        - wide_cosine**3
        + wide_cosine * (wide_cosine - wide_sine) * wide_sine**2 / 2
        + (1 + wide_cosine + wide_sine) * wide_sine**3 / 2,
        wide_sine * (wide_cosine**2 - wide_sine**2 - 2)
        + wide_cosine * (wide_cosine - wide_sine) * wide_sine
        + 3 * (1 + wide_cosine + wide_sine) * wide_sine**2 / 2,
        wide_cosine
        * (wide_cosine - wide_sine)
        * (wide_cosine**2 - wide_sine**2)
        / 2
        - 2 * wide_sine**2
        - 1
        + wide_cosine * (wide_cosine - wide_sine) / 2
        + 3 * (1 + wide_cosine + wide_sine) * wide_sine / 2,
        -wide_cosine * (wide_cosine - wide_sine) * wide_sine
        - wide_sine
        + (1 + wide_cosine + wide_sine) / 2,
        -wide_cosine * (wide_cosine - wide_sine) / 2,
    )
    expected = (
        (1 - d**2) * ((1 + 3 * d) * m - d * (3 + d)) / (8 * (m + 1)),
        (1 - d) * (3 - m + d * (2 * m - 1 - d)) / 4,
        (1 - d)
        * (d**3 + d**2 * m + d**2 + d * m + d + 3 * m - 2)
        / 4,
        (1 - d) * (d**2 + d + 1) / 2,
        d * (m - d) / 4,
    )
    relation = m**2 + d**2 - 2
    for index, (left, right) in enumerate(zip(actual, expected)):
        numerator = sp.fraction(sp.cancel(left - right))[0]
        _, remainder = sp.reduced(numerator, [relation], m, d)
        if sp.expand(remainder) != 0:
            raise AssertionError(f"wide coefficient a_{index} identity changed")

    return AnalyticRepairSummary(
        half_width_integer_margin=half_width_margin,
        wide_coefficient_identity_count=len(expected),
    )


def _load_manifest(path: Path) -> dict[str, object]:
    with path.open(encoding="utf-8") as handle:
        payload = json.load(handle)
    if not isinstance(payload, dict) or payload.get("schema") != MANIFEST_SCHEMA:
        raise ValueError(f"unexpected transition manifest schema in {path}")
    return payload


def _small_summary_record(summary: CertificateSummary) -> dict[str, object]:
    return {
        "name": summary.name,
        "variables": list(summary.variables),
        "degrees": list(summary.degrees),
        "coefficient_count": summary.coefficient_count,
        "zero_count": summary.zero_count,
        "minimum": str(summary.minimum),
        "sha256": summary.digest,
    }


def verify_small_family_manifest(
    family: str,
    summaries: Sequence[CertificateSummary],
    path: Path = DEFAULT_MANIFEST,
) -> None:
    """Reject any drift in a complete named small certificate family."""

    payload = _load_manifest(path)
    families = payload.get("small_families")
    if not isinstance(families, dict) or family not in families:
        raise ValueError(f"manifest has no small family {family!r}")
    expected = families[family]
    observed = [_small_summary_record(summary) for summary in summaries]
    if observed != expected:
        raise AssertionError(
            f"{family} certificate manifest changed:\n"
            f"  expected {expected}\n"
            f"  observed {observed}"
        )


def _residual_summary_record(
    summary: ResidualCertificateSummary,
) -> dict[str, object]:
    return {
        "shard_index": summary.shard_index,
        "case_count": summary.case_count,
        "coefficient_count": summary.coefficient_count,
        "zero_count": summary.zero_count,
        "minimum": str(summary.minimum),
        "sha256": summary.digest,
    }


def verify_residual_family_manifest(
    family: str,
    summary: ResidualCertificateSummary,
    *,
    max_cases: int | None,
    path: Path = DEFAULT_MANIFEST,
) -> None:
    """Pin a complete canonical residual shard while permitting dev subsets."""

    if max_cases is not None:
        return
    payload = _load_manifest(path)
    families = payload.get("residual_families")
    if not isinstance(families, dict) or family not in families:
        raise ValueError(f"manifest has no residual family {family!r}")
    metadata = families[family]
    if not isinstance(metadata, dict):
        raise ValueError(f"residual manifest entry {family!r} is not an object")
    canonical_shard_count = metadata.get("shard_count")
    if summary.shard_count != canonical_shard_count:
        # A different deterministic sharding still proves the signs, but it
        # cannot be compared coefficient-for-coefficient with this manifest.
        return
    shards = metadata.get("shards")
    if (
        not isinstance(shards, list)
        or len(shards) != canonical_shard_count
        or any(not isinstance(record, dict) for record in shards)
        or [record.get("shard_index") for record in shards]
        != list(range(canonical_shard_count))
    ):
        raise ValueError(f"residual manifest shards are incomplete for {family!r}")
    expected = shards[summary.shard_index]
    observed = _residual_summary_record(summary)
    if observed != expected:
        raise AssertionError(
            f"{family} shard {summary.shard_index} changed:\n"
            f"  expected {expected}\n"
            f"  observed {observed}"
        )


def scalar_crossover_certificate() -> ScalarCrossoverSummary:
    """Verify the unique scalar-branch crossover without decimal input."""

    t = sp.symbols("t")
    polynomial = sp.Poly(
        7 * t**6 - 3 * t**4 + 3 * t**3 - 9 * t**2 + 3 * t + 1,
        t,
        domain=sp.QQ,
    )
    lower_rational = sp.Rational(3, 4)
    split = sp.Rational(4, 5)
    upper = sp.S.One
    # Cubing proves 3/4 < 2^(-1/3) < 4/5.  Sturm counts on the two
    # surrounding rational intervals therefore count the exact transition
    # domain without introducing algebraic endpoints into the certificate.
    if not lower_rational**3 < sp.Rational(1, 2) < split**3:
        raise AssertionError("the rational crossover enclosure changed")
    if polynomial.count_roots(lower_rational, split) != 0:
        raise AssertionError("unexpected crossover root below 4/5")
    root_count = int(polynomial.count_roots(split, upper))
    if root_count != 1:
        raise AssertionError(f"expected one crossover root, found {root_count}")
    if not polynomial.eval(split) < 0 < polynomial.eval(upper):
        raise AssertionError("crossover endpoint signs changed")

    left = sp.Rational(8563, 10_000)
    right = sp.Rational(8564, 10_000)
    if polynomial.count_roots(left, right) != 1:
        raise AssertionError("the recorded rational isolating interval changed")
    if not polynomial.eval(left) < 0 < polynomial.eval(right):
        raise AssertionError("the isolating-interval signs changed")
    return ScalarCrossoverSummary(
        isolating_interval=(
            Fraction(int(left.p), int(left.q)),
            Fraction(int(right.p), int(right.q)),
        ),
        roots_in_transition_interval=root_count,
    )


def _multi_indices(degrees: Sequence[int]) -> Iterable[tuple[int, ...]]:
    return itertools.product(*(range(degree + 1) for degree in degrees))


def bernstein_coefficients(
    expression: sp.Expr,
    variables: Sequence[sp.Symbol],
    degrees: Sequence[int] | None = None,
) -> list[Fraction]:
    """Return tensor Bernstein coefficients on the unit cube, exactly.

    If

    ``p(x) = sum_i a_i x^i = sum_k b_k B_{k,d}(x)``, then

    ``b_k = sum_{i <= k} a_i prod_j binomial(k_j, i_j) / binomial(d_j, i_j)``.
    """

    polynomial = sp.Poly(sp.expand(expression), *variables, domain=sp.QQ)
    actual_degrees = tuple(polynomial.degree(variable) for variable in variables)
    if degrees is None:
        degrees = actual_degrees
    degrees = tuple(degrees)
    if len(degrees) != len(variables):
        raise ValueError("one Bernstein degree is required for each variable")
    if any(actual > requested for actual, requested in zip(actual_degrees, degrees)):
        raise ValueError(
            f"polynomial degrees {actual_degrees} exceed requested degrees {degrees}"
        )

    # Apply the one-dimensional triangular power-to-Bernstein transform along
    # one tensor axis at a time.  This is algebraically identical to the
    # displayed formula but avoids an O(number_of_coefficients * terms) loop,
    # which matters for the five-variable residual cases.
    data: dict[tuple[int, ...], tuple[int, int]] = {}
    for exponent, coefficient in polynomial.terms():
        rational = sp.Rational(coefficient)
        data[exponent] = (int(rational.p), int(rational.q))

    for axis, degree in enumerate(degrees):
        grouped: dict[tuple[int, ...], dict[int, tuple[int, int]]] = defaultdict(dict)
        for exponent, coefficient in data.items():
            key = exponent[:axis] + exponent[axis + 1 :]
            grouped[key][exponent[axis]] = coefficient

        transformed: dict[tuple[int, ...], tuple[int, int]] = {}
        for key, power_line in grouped.items():
            term_denominators = {
                power: denominator * math.comb(degree, power)
                for power, (_, denominator) in power_line.items()
            }
            common_denominator = math.lcm(*term_denominators.values())
            for bernstein in range(degree + 1):
                numerator = sum(
                    value_numerator
                    * math.comb(bernstein, power)
                    * (common_denominator // term_denominators[power])
                    for power, (value_numerator, _) in power_line.items()
                    if power <= bernstein
                )
                if numerator:
                    exponent = key[:axis] + (bernstein,) + key[axis:]
                    transformed[exponent] = (numerator, common_denominator)
        data = transformed

    return [
        Fraction(*data[index]) if index in data else Fraction()
        for index in _multi_indices(degrees)
    ]


def sparse_bernstein_coefficients(
    polynomial: SparsePolynomial,
    degrees: Sequence[int] | None = None,
) -> list[Fraction]:
    """Fast exact tensor conversion for the independent sparse representation."""

    actual_degrees = polynomial.degrees()
    if degrees is None:
        degrees = actual_degrees
    degrees = tuple(degrees)
    if len(degrees) != polynomial.variable_count:
        raise ValueError("one Bernstein degree is required for each variable")
    if any(actual > requested for actual, requested in zip(actual_degrees, degrees)):
        raise ValueError(
            f"polynomial degrees {actual_degrees} exceed requested degrees {degrees}"
        )

    data: dict[tuple[int, ...], tuple[int, int]] = {
        exponent: (coefficient.numerator, coefficient.denominator)
        for exponent, coefficient in polynomial.terms
    }
    for axis, degree in enumerate(degrees):
        grouped: dict[tuple[int, ...], dict[int, tuple[int, int]]] = defaultdict(dict)
        for exponent, coefficient in data.items():
            key = exponent[:axis] + exponent[axis + 1 :]
            grouped[key][exponent[axis]] = coefficient
        transformed: dict[tuple[int, ...], tuple[int, int]] = {}
        for key, power_line in grouped.items():
            term_denominators = {
                power: denominator * math.comb(degree, power)
                for power, (_, denominator) in power_line.items()
            }
            common_denominator = math.lcm(*term_denominators.values())
            for bernstein in range(degree + 1):
                numerator = sum(
                    value_numerator
                    * math.comb(bernstein, power)
                    * (common_denominator // term_denominators[power])
                    for power, (value_numerator, _) in power_line.items()
                    if power <= bernstein
                )
                if numerator:
                    exponent = key[:axis] + (bernstein,) + key[axis:]
                    transformed[exponent] = (numerator, common_denominator)
        data = transformed
    return [
        Fraction(*data[index]) if index in data else Fraction()
        for index in _multi_indices(degrees)
    ]


def verify_nonnegative_bernstein(
    name: str,
    expression: sp.Expr,
    variables: Sequence[sp.Symbol],
    degrees: Sequence[int] | None = None,
) -> CertificateSummary:
    """Verify a nonnegative Bernstein expansion and return stable statistics."""

    polynomial = sp.Poly(sp.expand(expression), *variables, domain=sp.QQ)
    if degrees is None:
        degrees = tuple(polynomial.degree(variable) for variable in variables)
    coefficients = bernstein_coefficients(polynomial.as_expr(), variables, degrees)
    independent_polynomial = SparsePolynomial(
        len(variables),
        (
            (
                exponent,
                Fraction(
                    int(sp.Rational(coefficient).p),
                    int(sp.Rational(coefficient).q),
                ),
            )
            for exponent, coefficient in polynomial.terms()
        ),
    )
    independent = unit_box_bernstein(independent_polynomial, degrees).coefficients
    if tuple(coefficients) != independent:
        raise AssertionError(f"{name}: independent Bernstein conversion disagrees")
    negative = [
        (index, coefficient)
        for index, coefficient in zip(_multi_indices(degrees), coefficients)
        if coefficient < 0
    ]
    if negative:
        preview = ", ".join(f"{index}: {value}" for index, value in negative[:8])
        raise AssertionError(
            f"{name}: {len(negative)} negative Bernstein coefficients; {preview}"
        )

    serialized = "\n".join(str(coefficient) for coefficient in coefficients).encode()
    return CertificateSummary(
        name=name,
        variables=tuple(str(variable) for variable in variables),
        degrees=tuple(degrees),
        coefficient_count=len(coefficients),
        zero_count=sum(coefficient == 0 for coefficient in coefficients),
        minimum=min(coefficients),
        digest=hashlib.sha256(serialized).hexdigest(),
    )


def _polynomial_after_clearing(
    name: str,
    expression: sp.Expr,
    variables: Sequence[sp.Symbol],
) -> sp.Expr:
    together = sp.cancel(expression)
    numerator, denominator = sp.fraction(together)
    if denominator != 1:
        raise AssertionError(f"{name}: uncleared denominator {denominator}")
    sp.Poly(numerator, *variables, domain=sp.QQ)
    return sp.expand(numerator)


def tangent_polynomial_criterion_certificates() -> list[CertificateSummary]:
    """Verify the four boxes in the tangent-coordinate polynomial criterion."""

    x, t, y, u, v, r, s = sp.symbols("x t y u v r s")

    def criterion_polynomial(x_value: sp.Expr, t_value: sp.Expr) -> sp.Expr:
        d = 1 + x_value**2
        k = 2 * d * (1 - t_value * x_value) - (1 - x_value) * (
            t_value + x_value
        ) ** 2
        m = (
            (1 - x_value) * t_value**3
            + (1 + 5 * x_value - x_value**2 + 3 * x_value**3) * t_value**2
            - 2 * (x_value + t_value) * (x_value**2 - x_value + 2)
        )
        return sp.expand(4 * (1 + t_value**2) * m**2 - 25 * k**2 * t_value**4)

    summaries: list[CertificateSummary] = []

    unit = criterion_polynomial(x, t)
    summaries.append(
        verify_nonnegative_bernstein("tangent/t<=1/x<=1", unit, (x, t), (6, 8))
    )

    reciprocal = _polynomial_after_clearing(
        "tangent/t<=1/x>=1",
        y**6 * unit.subs({x: 1 / y, t: u * y}),
        (y, u),
    )
    summaries.append(
        verify_nonnegative_bernstein(
            "tangent/t<=1/x>=1", reciprocal, (y, u), (14, 8)
        )
    )

    v_small = sp.Rational(7, 10) * r
    a_small = 4 - 4 * v_small + 4 * v_small**2 - 2 * v_small**3
    t_numerator = a_small + s * v_small**3
    unit_in_t = sp.Poly(unit.subs(x, 1 - v_small), t)
    curved = sp.expand(
        sum(
            coefficient
            * t_numerator**exponent[0]
            * a_small ** (8 - exponent[0])
            for exponent, coefficient in unit_in_t.terms()
        )
    )
    summaries.append(
        verify_nonnegative_bernstein(
            "tangent/t>1/v<=7/10", curved, (r, s), (30, 8)
        )
    )

    v_large = sp.Rational(7, 10) + sp.Rational(3, 10) * r
    slab = sp.expand(unit.subs({x: 1 - v_large, t: 1 + s / 5}))
    summaries.append(
        verify_nonnegative_bernstein(
            "tangent/t>1/v>=7/10", slab, (r, s), (6, 8)
        )
    )
    return summaries


def _half_angle_sine(value: sp.Expr) -> sp.Expr:
    return 2 * value / (1 + value**2)


def _half_angle_cosine(value: sp.Expr) -> sp.Expr:
    return (1 - value**2) / (1 + value**2)


def _support_radius_half_angle(left: sp.Expr, right: sp.Expr) -> sp.Expr:
    """Support radius for ordered half-angle variables ``left <= right``."""

    denominator = (1 + left**2) * (1 + right**2)
    cosine_difference = (
        (1 - left**2) * (1 - right**2) + 4 * left * right
    ) / denominator
    sine_difference = 2 * (right - left) * (1 + left * right) / denominator
    return (1 + cosine_difference + sine_difference) / 2


def lower_left_endpoint_face_certificates() -> list[CertificateSummary]:
    """Verify the two off-diagonal charts in the lower left endpoint face."""

    x, y, z = sp.symbols("x y z")
    sine_beta = _half_angle_sine(x)
    cosine_beta = _half_angle_cosine(x)

    def endpoint_expression(y_value: sp.Expr, beta_before_gamma: bool) -> sp.Expr:
        sine_gamma = _half_angle_sine(y_value)
        cosine_gamma = _half_angle_cosine(y_value)
        if beta_before_gamma:
            rho = _support_radius_half_angle(x, y_value)
        else:
            rho = _support_radius_half_angle(y_value, x)
        rho_endpoint_beta = (1 + sine_beta + cosine_beta) / 2
        return (
            rho_endpoint_beta
            + (rho - sine_beta / 2) / cosine_beta
            + (1 - cosine_gamma / 2) / sine_gamma
            - 3
        )

    beta_before_gamma = sp.cancel(endpoint_expression(x + (1 - x) * z, True))
    numerator_up, denominator_up = sp.fraction(beta_before_gamma)
    expected_up_denominator = sp.factor(
        4
        * (x - 1)
        * (x + 1)
        * (x**2 + 1)
        * (x * z - x - z)
        * (
            x**2 * z**2
            - 2 * x**2 * z
            + x**2
            - 2 * x * z**2
            + 2 * x * z
            + z**2
            + 1
        )
    )
    if sp.factor(denominator_up - expected_up_denominator) != 0:
        raise AssertionError("unexpected beta<gamma endpoint denominator")
    # The two displayed negative factors have positive product; the final
    # factor is 1 + y^2 after y=x+(1-x)z and is therefore positive.

    gamma_before_beta = sp.cancel(endpoint_expression(x * z, False))
    numerator_down, denominator_down = sp.fraction(gamma_before_beta)
    expected_down_denominator = sp.factor(
        4 * x * z * (x - 1) * (x + 1) * (x**2 + 1) * (x**2 * z**2 + 1)
    )
    if sp.factor(denominator_down - expected_down_denominator) != 0:
        raise AssertionError("unexpected gamma<beta endpoint denominator")
    # This denominator is negative on 0<x,z<1, so certify -numerator.
    numerator_down = -numerator_down

    return [
        verify_nonnegative_bernstein(
            "lower-left-endpoint/beta<gamma",
            numerator_up,
            (x, z),
            (40, 6),
        ),
        verify_nonnegative_bernstein(
            "lower-left-endpoint/gamma<beta",
            numerator_down,
            (x, z),
            (40, 6),
        ),
    ]


def narrow_asymmetric_quartic_certificates() -> list[CertificateSummary]:
    """Verify the quartic omitted from the narrow asymmetric sharp surface."""

    x, v, r = sp.symbols("x v r")
    c = (1 - x**2) / (1 + x**2)
    s = 2 * x / (1 + x**2)
    d = c - s
    u = v / d
    tangent_beta = (u + s) / c
    p = d / 2
    rho = (1 + c + s) / 2
    n_plus = c + tangent_beta * s + p * u**2
    residual = (
        (1 - tangent_beta**2) * n_plus
        - 1
        + p * tangent_beta**2
        + rho * tangent_beta**3
    )
    quartic = sp.cancel(c**3 * d**4 * residual)
    quartic_polynomial = sp.Poly(quartic, v)
    if quartic_polynomial.degree() != 4:
        raise AssertionError("narrow asymmetric residual is not quartic")

    power = [sp.expand(quartic_polynomial.coeff_monomial(v**index)) for index in range(5)]
    bernstein = []
    for index in range(5):
        bernstein.append(
            sp.factor(
                sum(
                    power[power_index]
                    * sp.binomial(index, power_index)
                    / sp.binomial(4, power_index)
                    for power_index in range(index + 1)
                )
            )
        )

    g = x**2 + 2 * x - 1
    p1 = 2 * x**5 + 6 * x**4 - 3 * x**3 - 8 * x**2 + 3 * x + 2
    p2 = (
        6 * x**6
        + 31 * x**5
        + 20 * x**4
        - 32 * x**3
        - 8 * x**2
        + 9 * x
        + 2
    )
    p3 = (
        8 * x**8
        + 55 * x**7
        + 43 * x**6
        - 95 * x**5
        - 27 * x**4
        + 37 * x**3
        + x**2
        - 5 * x
        - 1
    )
    p4 = (
        3 * x**6
        + 34 * x**5
        + 15 * x**4
        - 12 * x**3
        - 3 * x**2
        + 2 * x
        + 1
    )
    expected = [
        2 * x**3 * (x - 1) ** 2 * (x + 2) * g**4 / (1 + x**2) ** 7,
        x**2 * (x - 1) * g**3 * p1 / (1 + x**2) ** 7,
        x * (x - 1) ** 2 * (x + 1) * g**2 * p2 / (3 * (1 + x**2) ** 7),
        (x - 1) ** 2 * (x + 1) ** 2 * g * p3 / (4 * (1 + x**2) ** 7),
        (x - 1) ** 3 * (x + 1) ** 3 * g * p4 / (2 * (1 + x**2) ** 7),
    ]
    for index, (actual, claimed) in enumerate(zip(bernstein, expected)):
        if sp.cancel(actual - claimed) != 0:
            raise AssertionError(f"narrow asymmetric b_{index} factorization failed")

    # The geometric domain gives 0<x<sqrt(2)-1<1/2 and g<0.  The remaining
    # four polynomial signs are certified on the larger rational interval
    # 0<=x<=1/2, avoiding algebraic coefficients in the certificate kernel.
    return [
        verify_nonnegative_bernstein(
            "narrow-asymmetric/P1", p1.subs(x, r / 2), (r,), (5,)
        ),
        verify_nonnegative_bernstein(
            "narrow-asymmetric/P2", p2.subs(x, r / 2), (r,), (6,)
        ),
        verify_nonnegative_bernstein(
            "narrow-asymmetric/-P3", -p3.subs(x, r / 2), (r,), (8,)
        ),
        verify_nonnegative_bernstein(
            "narrow-asymmetric/P4", p4.subs(x, r / 2), (r,), (6,)
        ),
    ]


COMMON_ANGLE_MIXED_TRIPLES = (
    (1, -1, 0),
    (1, -1, 1),
    (1, -1, 2),
    (1, 0, -1),
    (1, 0, 0),
    (1, 0, 1),
    # (1, 1, -2) is the excluded axis-swapped sharp family.
    (1, 1, -1),
    (1, 1, 0),
    (2, -2, 1),
    (2, -1, 0),
    (2, -1, 1),
    (2, 0, -1),
    (2, 0, 0),
    (2, 0, 1),
    (2, 1, -1),
    (2, 1, 0),
    # (2, 2, -1) is the sharp axis/perp/axis family.
)

BRANCH_TYPES = ("LA", "LP", "RA", "RP")


def _diagonal_comparison_polynomial(
    rational_lower_bound: sp.Expr,
    width_parameter: sp.Symbol,
) -> sp.Expr:
    """Clear ``G >= sqrt(9-w^2)`` with ``lambda=2w`` and positive ``G``."""

    reduced = sp.cancel(rational_lower_bound)
    numerator, denominator = sp.fraction(reduced)
    return sp.expand(
        4 * numerator**2 - (36 - width_parameter**2) * denominator**2
    )


def common_angle_diagonal_certificates() -> list[CertificateSummary]:
    """Verify all sixteen residual common-angle triples in one half-angle chart."""

    x, width = sp.symbols("x lambda")
    sine = _half_angle_sine(x)
    cosine = _half_angle_cosine(x)
    summaries: list[CertificateSummary] = []
    for k, alpha, beta in COMMON_ANGLE_MIXED_TRIPLES:
        lower_bound = (
            (k - width * alpha * cosine / 2) / sine
            + (3 - k + width * beta * sine / 2) / cosine
        )
        polynomial = _diagonal_comparison_polynomial(lower_bound, width)
        polynomial = sp.primitive(sp.Poly(polynomial, x, width, domain=sp.QQ))[1].as_expr()
        summaries.append(
            verify_nonnegative_bernstein(
                f"common-angle/k={k}/alpha={alpha}/beta={beta}",
                polynomial,
                (x, width),
                (40, 6),
            )
        )
    if len(summaries) != 16:
        raise AssertionError("common-angle residual must contain exactly 16 triples")
    return summaries


def _branch_components(
    branch: str,
    left: sp.Expr,
    right: sp.Expr,
) -> tuple[sp.Expr, sp.Expr]:
    source = left if branch[0] == "L" else right
    sine = _half_angle_sine(source)
    cosine = _half_angle_cosine(source)
    if branch[1] == "A":
        return cosine, sine
    if branch[1] == "P":
        return -sine, cosine
    raise ValueError(f"unknown branch {branch}")


def finite_axis_lower_bound(
    branches: Sequence[str],
    vertex: Sequence[int],
    half_angles: Sequence[sp.Expr],
    width_parameter: sp.Symbol,
    order: Sequence[int],
) -> sp.Expr:
    """Return the rational finite-axis lower bound on one angle-order chamber."""

    if len(branches) != 3 or len(vertex) != 4 or len(half_angles) != 4:
        raise ValueError("a four-square finite-axis case has three gaps and four vertices")
    rank = {square: position for position, square in enumerate(order)}
    total = sp.S.Zero
    for index, branch in enumerate(branches):
        left = half_angles[index]
        right = half_angles[index + 1]
        if rank[index] <= rank[index + 1]:
            support = _support_radius_half_angle(left, right)
        else:
            support = _support_radius_half_angle(right, left)
        horizontal, vertical = _branch_components(branch, left, right)
        side_step = vertex[index + 1] - vertex[index]
        total += (support - width_parameter * side_step * horizontal / 2) / vertical
    return sp.cancel(total)


def residual_sparse_polynomial(
    branches: Sequence[str],
    vertex: Sequence[int],
    order: Sequence[int],
) -> SparsePolynomial:
    """Construct the same residual certificate with the independent sparse kernel."""

    variable_count = 5
    width, r0, r1, r2, r3 = (
        SparsePolynomial.variable(variable_count, axis) for axis in range(variable_count)
    )
    ordered_values = (
        r0 * r1 * r2 * r3,
        r1 * r2 * r3,
        r2 * r3,
        r3,
    )
    half_angles = [SparsePolynomial.zero(variable_count) for _ in range(4)]
    for position, square in enumerate(order):
        half_angles[square] = ordered_values[position]
    rank = {square: position for position, square in enumerate(order)}

    fractions: list[tuple[SparsePolynomial, SparsePolynomial]] = []
    one = SparsePolynomial.constant(variable_count, 1)
    for index, branch in enumerate(branches):
        left = half_angles[index]
        right = half_angles[index + 1]
        if rank[index] <= rank[index + 1]:
            low, high = left, right
        else:
            low, high = right, left
        support_numerator = (one + low * high) * (one + low * high - low + high)
        source = left if branch[0] == "L" else right
        other = right if branch[0] == "L" else left
        other_denominator = one + other**2
        side_step = vertex[index + 1] - vertex[index]
        if branch[1] == "A":
            numerator = (
                2 * support_numerator
                - side_step * width * (one - source**2) * other_denominator
            )
            denominator = 4 * source * other_denominator
        elif branch[1] == "P":
            numerator = (
                support_numerator
                + side_step * width * source * other_denominator
            )
            denominator = (one - source**2) * other_denominator
        else:
            raise ValueError(branch)
        fractions.append((numerator, denominator))

    common_denominator = fractions[0][1] * fractions[1][1] * fractions[2][1]
    common_numerator = (
        fractions[0][0] * fractions[1][1] * fractions[2][1]
        + fractions[1][0] * fractions[0][1] * fractions[2][1]
        + fractions[2][0] * fractions[0][1] * fractions[1][1]
    )
    return 4 * common_numerator**2 - (36 - width**2) * common_denominator**2


def iter_mixed_residual_cases() -> Iterable[
    tuple[tuple[str, str, str], tuple[int, int, int, int], tuple[int, int, int, int]]
]:
    """Enumerate the residual cases not covered by same-axis or sharp branches."""

    for branches in itertools.product(BRANCH_TYPES, repeat=3):
        axis_word = tuple(branch[1] for branch in branches)
        if len(set(axis_word)) == 1:
            continue
        for vertex in itertools.product((0, 1), repeat=4):
            if vertex in {(0, 0, 0, 0), (1, 1, 1, 1)}:
                continue
            if vertex == (0, 1, 0, 1) and axis_word == ("A", "P", "A"):
                continue
            if vertex == (1, 0, 1, 0) and axis_word == ("P", "A", "P"):
                continue
            for order in itertools.permutations(range(4)):
                yield branches, vertex, order


def _residual_case_id(
    branches: Sequence[str], vertex: Sequence[int], order: Sequence[int]
) -> str:
    return (
        "-".join(branches)
        + "/"
        + "".join(map(str, vertex))
        + "/"
        + "".join(map(str, order))
    )


def _horizontal_reflection_case(
    case: tuple[
        tuple[str, str, str],
        tuple[int, int, int, int],
        tuple[int, int, int, int],
    ]
) -> tuple[tuple[str, str, str], tuple[int, int, int, int], tuple[int, int, int, int]]:
    branches, vertex, order = case
    reflected_branches = tuple(
        branch[0] + ("P" if branch[1] == "A" else "A") for branch in branches
    )
    return (
        reflected_branches,
        tuple(1 - entry for entry in vertex),
        tuple(reversed(order)),
    )


def _chain_reversal_case(
    case: tuple[
        tuple[str, str, str],
        tuple[int, int, int, int],
        tuple[int, int, int, int],
    ]
) -> tuple[tuple[str, str, str], tuple[int, int, int, int], tuple[int, int, int, int]]:
    branches, vertex, order = case
    reversed_branches = tuple(
        ("R" if branch[0] == "L" else "L") + branch[1]
        for branch in reversed(branches)
    )
    return (
        reversed_branches,
        tuple(1 - entry for entry in reversed(vertex)),
        tuple(3 - entry for entry in order),
    )


def _canonical_residual_case(
    case: tuple[
        tuple[str, str, str],
        tuple[int, int, int, int],
        tuple[int, int, int, int],
    ]
) -> tuple[tuple[str, str, str], tuple[int, int, int, int], tuple[int, int, int, int]]:
    horizontal = _horizontal_reflection_case(case)
    reversal = _chain_reversal_case(case)
    both = _horizontal_reflection_case(reversal)
    return min((case, horizontal, reversal, both), key=lambda item: _residual_case_id(*item))


def verify_mixed_residual_shard(
    shard_index: int,
    shard_count: int,
    max_cases: int | None = None,
) -> ResidualCertificateSummary:
    """Verify one deterministic shard of the 15,744 mixed residual cases."""

    if shard_count <= 0 or not 0 <= shard_index < shard_count:
        raise ValueError("the shard index must lie in [0, shard_count)")
    if max_cases is not None and max_cases < 0:
        raise ValueError("max_cases must be nonnegative")
    all_cases = list(iter_mixed_residual_cases())
    if len(all_cases) != 15_744:
        raise AssertionError(
            f"mixed residual manifest has {len(all_cases)} cases, expected 15744"
        )
    representatives = [case for case in all_cases if case == _canonical_residual_case(case)]
    if len(representatives) != 3_936:
        raise AssertionError(
            f"mixed residual symmetry quotient has {len(representatives)} cases, "
            "expected 3936"
        )
    selected = [
        case
        for index, case in enumerate(representatives)
        if index % shard_count == shard_index
    ]
    if max_cases is not None:
        selected = selected[:max_cases]

    hasher = hashlib.sha256()
    hasher.update(b"square-facts.four-center-mixed-residual.v1\n")
    coefficient_count = 0
    zero_count = 0
    minimum: Fraction | None = None
    for position, (branches, vertex, order) in enumerate(selected, start=1):
        polynomial = residual_sparse_polynomial(branches, vertex, order)
        degrees = polynomial.degrees()
        coefficients = sparse_bernstein_coefficients(polynomial, degrees)
        negative = [
            (index, coefficient)
            for index, coefficient in zip(_multi_indices(degrees), coefficients)
            if coefficient < 0
        ]
        case_id = _residual_case_id(branches, vertex, order)
        if negative:
            preview = ", ".join(f"{index}: {value}" for index, value in negative[:8])
            raise AssertionError(
                f"mixed residual {case_id}: {len(negative)} negative coefficients; "
                f"{preview}"
            )
        coefficient_count += len(coefficients)
        zero_count += sum(coefficient == 0 for coefficient in coefficients)
        case_minimum = min(coefficients)
        minimum = case_minimum if minimum is None else min(minimum, case_minimum)
        hasher.update((case_id + "\n").encode("ascii"))
        hasher.update((",".join(map(str, degrees)) + "\n").encode("ascii"))
        for coefficient in coefficients:
            hasher.update((str(coefficient) + "\n").encode("ascii"))
        if position % 500 == 0:
            print(
                f"mixed residual shard {shard_index + 1}/{shard_count}: "
                f"verified {position}/{len(selected)} cases",
                file=sys.stderr,
                flush=True,
            )
    return ResidualCertificateSummary(
        shard_index=shard_index,
        shard_count=shard_count,
        case_count=len(selected),
        coefficient_count=coefficient_count,
        zero_count=zero_count,
        minimum=minimum if minimum is not None else Fraction(),
        digest=hasher.hexdigest(),
    )


def iter_nontouching_same_axis_representatives() -> Iterable[
    tuple[tuple[str, str, str], tuple[int, int, int, int], tuple[int, int, int, int]]
]:
    """Enumerate all-A representatives not containing the sharp 0-to-1 collar."""

    for branches in itertools.product(("LA", "RA"), repeat=3):
        for vertex in itertools.product((0, 1), repeat=4):
            if vertex in {(0, 0, 0, 0), (1, 1, 1, 1)}:
                continue
            if (vertex[0], vertex[3]) == (0, 1):
                continue
            for order in itertools.permutations(range(4)):
                case = branches, vertex, order
                if case == _canonical_residual_case(case):
                    yield case


def verify_nontouching_same_axis_shard(
    shard_index: int,
    shard_count: int,
    max_cases: int | None = None,
) -> ResidualCertificateSummary:
    """Verify the 960 same-axis orbit representatives with no sharp collar."""

    if shard_count <= 0 or not 0 <= shard_index < shard_count:
        raise ValueError("the shard index must lie in [0, shard_count)")
    if max_cases is not None and max_cases < 0:
        raise ValueError("max_cases must be nonnegative")
    representatives = list(iter_nontouching_same_axis_representatives())
    if len(representatives) != 960:
        raise AssertionError(
            f"same-axis non-touching manifest has {len(representatives)} cases, "
            "expected 960"
        )
    selected = [
        case
        for index, case in enumerate(representatives)
        if index % shard_count == shard_index
    ]
    if max_cases is not None:
        selected = selected[:max_cases]

    hasher = hashlib.sha256()
    hasher.update(b"square-facts.four-center-same-axis-nontouching.v1\n")
    coefficient_count = 0
    zero_count = 0
    minimum: Fraction | None = None
    for position, (branches, vertex, order) in enumerate(selected, start=1):
        polynomial = residual_sparse_polynomial(branches, vertex, order)
        degrees = polynomial.degrees()
        coefficients = sparse_bernstein_coefficients(polynomial, degrees)
        negative = [
            (index, coefficient)
            for index, coefficient in zip(_multi_indices(degrees), coefficients)
            if coefficient < 0
        ]
        case_id = _residual_case_id(branches, vertex, order)
        if negative:
            preview = ", ".join(f"{index}: {value}" for index, value in negative[:8])
            raise AssertionError(
                f"same-axis residual {case_id}: {len(negative)} negative "
                f"coefficients; {preview}"
            )
        coefficient_count += len(coefficients)
        zero_count += sum(coefficient == 0 for coefficient in coefficients)
        case_minimum = min(coefficients)
        minimum = case_minimum if minimum is None else min(minimum, case_minimum)
        hasher.update((case_id + "\n").encode("ascii"))
        hasher.update((",".join(map(str, degrees)) + "\n").encode("ascii"))
        for coefficient in coefficients:
            hasher.update((str(coefficient) + "\n").encode("ascii"))
        if position % 250 == 0:
            print(
                f"same-axis shard {shard_index + 1}/{shard_count}: "
                f"verified {position}/{len(selected)} cases",
                file=sys.stderr,
                flush=True,
            )
    return ResidualCertificateSummary(
        shard_index=shard_index,
        shard_count=shard_count,
        case_count=len(selected),
        coefficient_count=coefficient_count,
        zero_count=zero_count,
        minimum=minimum if minimum is not None else Fraction(),
        digest=hasher.hexdigest(),
    )


def print_summaries(summaries: Iterable[CertificateSummary]) -> None:
    for summary in summaries:
        print(
            f"PASS {summary.name}: degrees={summary.degrees} "
            f"coefficients={summary.coefficient_count} zeros={summary.zero_count} "
            f"minimum={summary.minimum} sha256={summary.digest}"
        )


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--family",
        choices=(
            "all",
            "scalar-crossover",
            "analytic-repairs",
            "tangent-polynomial",
            "lower-left-endpoint",
            "narrow-asymmetric",
            "common-angle",
            "mixed-residual",
            "same-axis-nontouching",
        ),
        default="all",
        help="certificate family to regenerate",
    )
    parser.add_argument("--shard-count", type=int, default=1)
    parser.add_argument("--shard-index", type=int, default=0)
    parser.add_argument(
        "--max-cases",
        type=int,
        help="development-only cap for a residual shard",
    )
    parser.add_argument(
        "--manifest",
        type=Path,
        default=DEFAULT_MANIFEST,
        help="pinned exact summary manifest",
    )
    return parser.parse_args()


def main() -> None:
    args = parse_args()
    if args.family in {"all", "scalar-crossover"}:
        crossover = scalar_crossover_certificate()
        left, right = crossover.isolating_interval
        print(
            "PASS scalar-crossover: "
            f"roots={crossover.roots_in_transition_interval} "
            f"isolating-interval=[{left},{right}]"
        )
    if args.family in {"all", "analytic-repairs"}:
        repairs = analytic_repair_certificates()
        print(
            "PASS analytic-repairs: "
            f"half-width-margin={repairs.half_width_integer_margin} "
            f"wide-identities={repairs.wide_coefficient_identity_count}"
        )
    summaries: list[CertificateSummary] = []

    def add_small_family(
        family: str, generated: Sequence[CertificateSummary]
    ) -> None:
        verify_small_family_manifest(family, generated, args.manifest)
        summaries.extend(generated)

    if args.family in {"all", "tangent-polynomial"}:
        add_small_family(
            "tangent-polynomial", tangent_polynomial_criterion_certificates()
        )
    if args.family in {"all", "lower-left-endpoint"}:
        add_small_family(
            "lower-left-endpoint", lower_left_endpoint_face_certificates()
        )
    if args.family in {"all", "narrow-asymmetric"}:
        add_small_family(
            "narrow-asymmetric", narrow_asymmetric_quartic_certificates()
        )
    if args.family in {"all", "common-angle"}:
        add_small_family("common-angle", common_angle_diagonal_certificates())
    print_summaries(summaries)
    if args.family in {"all", "mixed-residual"}:
        residual = verify_mixed_residual_shard(
            args.shard_index, args.shard_count, args.max_cases
        )
        verify_residual_family_manifest(
            "mixed-residual",
            residual,
            max_cases=args.max_cases,
            path=args.manifest,
        )
        print(
            f"PASS mixed-residual shard={residual.shard_index}/{residual.shard_count} "
            f"cases={residual.case_count} coefficients={residual.coefficient_count} "
            f"zeros={residual.zero_count} minimum={residual.minimum} "
            f"sha256={residual.digest}"
        )
    if args.family in {"all", "same-axis-nontouching"}:
        residual = verify_nontouching_same_axis_shard(
            args.shard_index, args.shard_count, args.max_cases
        )
        verify_residual_family_manifest(
            "same-axis-nontouching",
            residual,
            max_cases=args.max_cases,
            path=args.manifest,
        )
        print(
            f"PASS same-axis-nontouching "
            f"shard={residual.shard_index}/{residual.shard_count} "
            f"cases={residual.case_count} coefficients={residual.coefficient_count} "
            f"zeros={residual.zero_count} minimum={residual.minimum} "
            f"sha256={residual.digest}"
        )


if __name__ == "__main__":
    main()
