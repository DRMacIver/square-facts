#!/usr/bin/env python3
"""Replay the exact stationary-critical certificate for four centers.

The symbolic stage regenerates four named power polynomials from the displayed
stationarity formulas.  After that conversion, certificate replay uses only
``SparsePolynomial``, ``Fraction``, and the exact tensor Bernstein kernel in
``scripts/exact_bernstein.py``.  No floating-point sign decision is made.

In the notation regenerated below, ``2*D*R=A+Y``.  At an interior critical
point ``B*Y=X*(1+t)`` with ``B>0``, so ``R>=3`` is equivalent to ``Q>=0``.
The polynomial ``G`` is the squared stationarity equation and ``W`` is a
positive multiple of ``1/2-w``.  Thus the certified implication
``B>0 and W>0 and G=0 => Q>=0`` proves the required critical-value bound.

This is an opt-in book certificate.  It is independent of atlas closure and
does not read or update either persisted atlas.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any, Mapping, Sequence

import sympy as sp

try:
    from exact_bernstein import (
        BernsteinExpansion,
        SparsePolynomial,
        unit_box_bernstein,
    )
except ModuleNotFoundError:  # Imported as ``scripts.verify_four_center_stationary``.
    from scripts.exact_bernstein import (
        BernsteinExpansion,
        SparsePolynomial,
        unit_box_bernstein,
    )


SCHEMA = "square-facts.four-center-stationary-critical.v1"
VARIABLES = ("z", "u")
DESCRIPTION = (
    "Exact dyadic Bernstein cover for the upper-stationary four-center "
    "residual at an interior critical point."
)
COORDINATES = {
    "z": "2 tan(beta/2)",
    "u": "tan((gamma-beta)/2)",
    "domain": "0 <= z <= 1, 0 <= u <= 1",
}
IMPLICATION = "B > 0 and W > 0 and G = 0 imply Q >= 0"
ROOT = Path(__file__).resolve().parents[1]
DEFAULT_CERTIFICATE = (
    ROOT
    / "continuity-work"
    / "certificates"
    / "four-center-transition"
    / "stationary-critical-boxes.json"
)


@dataclass(frozen=True, slots=True)
class DyadicAxis:
    index: int
    depth: int

    @property
    def interval(self) -> tuple[Fraction, Fraction]:
        denominator = 1 << self.depth
        return (
            Fraction(self.index, denominator),
            Fraction(self.index + 1, denominator),
        )


@dataclass(frozen=True, slots=True)
class Leaf:
    axes: tuple[DyadicAxis, DyadicAxis]
    polynomial: str
    relation: str
    bernstein_sha256: str

    @property
    def box(self) -> tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]]:
        return self.axes[0].interval, self.axes[1].interval


@dataclass(frozen=True, slots=True)
class VerificationSummary:
    polynomial_count: int
    leaf_count: int
    coefficient_count: int
    reason_counts: tuple[tuple[str, int], ...]
    replay_sha256: str


def _cleared_numerator(
    name: str,
    expression: sp.Expr,
    expected_denominator: sp.Expr,
    variables: Sequence[sp.Symbol],
) -> sp.Poly:
    numerator, denominator = sp.fraction(sp.cancel(expression))
    if sp.expand(denominator - expected_denominator) == 0:
        normalized_numerator = numerator
    elif sp.expand(denominator + expected_denominator) == 0:
        normalized_numerator = -numerator
    else:
        raise AssertionError(
            f"{name}: unexpected denominator {sp.factor(denominator)}"
        )
    return sp.Poly(normalized_numerator, *variables, domain=sp.QQ)


def _normalize_beta_half_angle(
    polynomial: sp.Poly,
    beta_half_angle: sp.Symbol,
    normalized_beta: sp.Symbol,
    gap_half_angle: sp.Symbol,
) -> sp.Poly:
    """Substitute ``h=z/2`` and return the primitive integer polynomial."""

    pulled = sp.Poly(
        polynomial.as_expr().subs(beta_half_angle, normalized_beta / 2),
        normalized_beta,
        gap_half_angle,
        domain=sp.QQ,
    )
    denominator, integral = pulled.clear_denoms(convert=True)
    if denominator <= 0:
        raise AssertionError("polynomial denominator clearing changed sign")
    content, primitive = integral.primitive()
    if content <= 0:
        raise AssertionError("polynomial primitive normalization changed sign")
    return primitive


def _to_sparse(polynomial: sp.Poly) -> SparsePolynomial:
    def coefficient_fraction(coefficient: sp.Expr) -> Fraction:
        rational = sp.Rational(coefficient)
        return Fraction(int(rational.p), int(rational.q))

    return SparsePolynomial(
        2,
        (
            (
                tuple(int(power) for power in exponent),
                coefficient_fraction(coefficient),
            )
            for exponent, coefficient in polynomial.terms()
        ),
    )


def regenerate_polynomials() -> dict[str, SparsePolynomial]:
    """Regenerate the four exact polynomials used by the dyadic cover.

    Set ``u=tan((gamma-beta)/2)`` and ``d=(1+u^2)^3``.  If hats denote
    multiplication by ``d``, then

    ``Q = num(Ahat*Bhat + Xhat*(1+t)*d - 6*Bhat*D*d)``

    is the target sign, while

    ``G = num(Bhat^2*(D^2*d^2-Xhat^2) - Xhat^2*(1+t)^2*d^2)``

    is squared beta stationarity.  The final substitution is
    ``t=2h/(1-h^2)``, ``D=(1+h^2)/(1-h^2)``, and ``z=2h``.
    """

    t, u, h, z = sp.symbols("t u h z")
    d = (1 + u**2) ** 3
    d_squared = 1 + t**2
    cosine_gap = (1 - u**2) / (1 + u**2)
    sine_gap = 2 * u / (1 + u**2)
    p = (cosine_gap - sine_gap) / 2
    r = (1 + cosine_gap + sine_gap) / 2
    k = cosine_gap - t * sine_gap
    ell = t * cosine_gap + sine_gap
    n = k - p * ell**2
    x = 2 * n - 1 + t
    b = 1 - t + 2 * d_squared * (-p + r * t - n)
    a = 1 + t + 2 * r * d_squared - 2 * n * t + 2 * ell + 2 * p * k * ell

    a_hat = sp.Poly(sp.cancel(a * d), t, u, domain=sp.QQ).as_expr()
    b_hat = sp.Poly(sp.cancel(b * d), t, u, domain=sp.QQ).as_expr()
    x_hat = sp.Poly(sp.cancel(x * d), t, u, domain=sp.QQ).as_expr()
    target_before_beta = sp.expand(
        a_hat * b_hat + x_hat * (1 + t) * d
    )
    stationarity_before_beta = sp.expand(
        b_hat**2 * (d_squared * d**2 - x_hat**2)
        - x_hat**2 * (1 + t) ** 2 * d**2
    )

    tangent_beta = 2 * h / (1 - h**2)
    beta_denominator = (1 + h**2) / (1 - h**2)
    q_expression = (
        target_before_beta - 6 * b_hat * beta_denominator * d
    ).subs(t, tangent_beta)
    g_expression = stationarity_before_beta.subs(t, tangent_beta)
    b_expression = b.subs(t, tangent_beta)
    w_expression = n.subs(t, tangent_beta) / beta_denominator

    in_h_u = {
        "Q": _cleared_numerator(
            "Q", q_expression, (1 - h**2) ** 7, (h, u)
        ),
        "G": _cleared_numerator(
            "G", g_expression, (1 - h**2) ** 12, (h, u)
        ),
        "B": _cleared_numerator(
            "B",
            b_expression,
            (1 - h**2) ** 4 * (1 + u**2) ** 3,
            (h, u),
        ),
        "W": _cleared_numerator(
            "W",
            sp.Rational(1, 2) - w_expression,
            2 * (1 - h**2) * (1 + h**2) * (1 + u**2) ** 3,
            (h, u),
        ),
    }
    return {
        name: _to_sparse(_normalize_beta_half_angle(poly, h, z, u))
        for name, poly in in_h_u.items()
    }


def polynomial_digest(name: str, polynomial: SparsePolynomial) -> str:
    hasher = hashlib.sha256()
    hasher.update(b"square-facts.four-center-stationary-polynomial.v1\n")
    hasher.update((name + "\n").encode("ascii"))
    hasher.update((",".join(VARIABLES) + "\n").encode("ascii"))
    hasher.update((",".join(map(str, polynomial.degrees())) + "\n").encode("ascii"))
    for exponent, coefficient in polynomial.terms:
        hasher.update((",".join(map(str, exponent)) + ":").encode("ascii"))
        hasher.update((str(coefficient) + "\n").encode("ascii"))
    return hasher.hexdigest()


def _require_mapping(value: object, description: str) -> Mapping[str, Any]:
    if not isinstance(value, dict):
        raise ValueError(f"{description} must be a JSON object")
    return value


def _require_int(value: object, description: str) -> int:
    if isinstance(value, bool) or not isinstance(value, int):
        raise ValueError(f"{description} must be an integer")
    return value


def _require_digest(value: object, description: str) -> str:
    if not isinstance(value, str) or len(value) != 64:
        raise ValueError(f"{description} must be a 64-character SHA-256 digest")
    try:
        int(value, 16)
    except ValueError as error:
        raise ValueError(f"{description} is not hexadecimal") from error
    if value.lower() != value:
        raise ValueError(f"{description} must use lowercase hexadecimal")
    return value


def _parse_axis(value: object, description: str) -> DyadicAxis:
    mapping = _require_mapping(value, description)
    if set(mapping) != {"index", "depth"}:
        raise ValueError(f"{description} must contain exactly index and depth")
    index = _require_int(mapping["index"], f"{description}.index")
    depth = _require_int(mapping["depth"], f"{description}.depth")
    if depth < 0 or depth > 30:
        raise ValueError(f"{description}.depth must lie in [0,30]")
    if index < 0 or index >= 1 << depth:
        raise ValueError(f"{description}.index lies outside its dyadic depth")
    return DyadicAxis(index, depth)


def parse_leaves(payload: Mapping[str, Any]) -> tuple[Leaf, ...]:
    raw_leaves = payload.get("leaves")
    if not isinstance(raw_leaves, list) or not raw_leaves:
        raise ValueError("leaves must be a nonempty JSON array")
    leaves = []
    for position, raw_leaf in enumerate(raw_leaves):
        mapping = _require_mapping(raw_leaf, f"leaf {position}")
        required = {"box", "polynomial", "relation", "bernstein_sha256"}
        if set(mapping) != required:
            raise ValueError(f"leaf {position} must contain exactly {sorted(required)}")
        raw_box = mapping["box"]
        if not isinstance(raw_box, list) or len(raw_box) != 2:
            raise ValueError(f"leaf {position}.box must contain two dyadic axes")
        polynomial = mapping["polynomial"]
        relation = mapping["relation"]
        if not isinstance(polynomial, str) or not isinstance(relation, str):
            raise ValueError(f"leaf {position} polynomial and relation must be strings")
        leaves.append(
            Leaf(
                axes=(
                    _parse_axis(raw_box[0], f"leaf {position}.box[0]"),
                    _parse_axis(raw_box[1], f"leaf {position}.box[1]"),
                ),
                polynomial=polynomial,
                relation=relation,
                bernstein_sha256=_require_digest(
                    mapping["bernstein_sha256"],
                    f"leaf {position}.bernstein_sha256",
                ),
            )
        )
    return tuple(leaves)


def _boxes_overlap_interior(left: Leaf, right: Leaf) -> bool:
    return all(
        max(left_low, right_low) < min(left_high, right_high)
        for (left_low, left_high), (right_low, right_high) in zip(
            left.box, right.box
        )
    )


def verify_partition(leaves: Sequence[Leaf]) -> None:
    """Reject overlap or any positive-area gap in the unit square."""

    for left_index, left in enumerate(leaves):
        for right_index in range(left_index + 1, len(leaves)):
            right = leaves[right_index]
            if _boxes_overlap_interior(left, right):
                raise AssertionError(
                    f"certificate boxes {left_index} and {right_index} overlap"
                )
    area = sum(
        (leaf.box[0][1] - leaf.box[0][0])
        * (leaf.box[1][1] - leaf.box[1][0])
        for leaf in leaves
    )
    if area != 1:
        raise AssertionError(
            f"certificate boxes do not cover the unit square: total area {area}"
        )


def replay_digest(leaves: Sequence[Leaf]) -> str:
    hasher = hashlib.sha256()
    hasher.update(b"square-facts.four-center-stationary-replay.v1\n")
    for leaf in leaves:
        hasher.update(
            (
                f"{leaf.axes[0].index}/{leaf.axes[0].depth},"
                f"{leaf.axes[1].index}/{leaf.axes[1].depth}|"
                f"{leaf.polynomial}|{leaf.relation}|{leaf.bernstein_sha256}\n"
            ).encode("ascii")
        )
    return hasher.hexdigest()


def _validate_metadata(
    payload: Mapping[str, Any],
    polynomials: Mapping[str, SparsePolynomial],
    leaves: Sequence[Leaf],
) -> tuple[tuple[str, int], ...]:
    required_top_level = {
        "schema",
        "description",
        "variables",
        "coordinates",
        "implication",
        "polynomials",
        "partition",
        "leaves",
    }
    if set(payload) != required_top_level:
        raise ValueError(
            f"certificate must contain exactly {sorted(required_top_level)}"
        )
    if payload.get("schema") != SCHEMA:
        raise ValueError(f"unexpected certificate schema {payload.get('schema')!r}")
    if payload.get("description") != DESCRIPTION:
        raise ValueError("unexpected certificate description")
    if payload.get("variables") != list(VARIABLES):
        raise ValueError(f"certificate variables must be {list(VARIABLES)}")
    if payload.get("coordinates") != COORDINATES:
        raise ValueError("unexpected coordinate metadata")
    if payload.get("implication") != IMPLICATION:
        raise ValueError("unexpected certificate implication")

    expected_polynomials = _require_mapping(
        payload.get("polynomials"), "polynomials"
    )
    if set(expected_polynomials) != set(polynomials):
        raise AssertionError("certificate polynomial names do not match regeneration")
    for name, polynomial in polynomials.items():
        metadata = _require_mapping(expected_polynomials[name], f"polynomials.{name}")
        if set(metadata) != {"degrees", "term_count", "sha256"}:
            raise ValueError(
                f"polynomials.{name} must contain degrees, term_count, and sha256"
            )
        degrees = metadata["degrees"]
        if degrees != list(polynomial.degrees()):
            raise AssertionError(
                f"{name}: regenerated degrees {polynomial.degrees()} != {degrees}"
            )
        if _require_int(metadata["term_count"], f"{name}.term_count") != len(
            polynomial.terms
        ):
            raise AssertionError(f"{name}: regenerated sparse term count changed")
        expected_digest = _require_digest(metadata["sha256"], f"{name}.sha256")
        actual_digest = polynomial_digest(name, polynomial)
        if actual_digest != expected_digest:
            raise AssertionError(
                f"{name}: polynomial digest {actual_digest} != {expected_digest}"
            )

    partition = _require_mapping(payload.get("partition"), "partition")
    required_partition = {
        "leaf_count",
        "maximum_depth",
        "reason_counts",
        "replay_sha256",
    }
    if set(partition) != required_partition:
        raise ValueError(
            f"partition must contain exactly {sorted(required_partition)}"
        )
    if _require_int(partition["leaf_count"], "partition.leaf_count") != len(leaves):
        raise AssertionError("partition leaf count does not match leaves")
    maximum_depth = [
        max(leaf.axes[axis].depth for leaf in leaves) for axis in range(2)
    ]
    if partition["maximum_depth"] != maximum_depth:
        raise AssertionError("partition maximum depth metadata changed")
    counts = Counter(f"{leaf.polynomial}:{leaf.relation}" for leaf in leaves)
    expected_counts = partition["reason_counts"]
    if not isinstance(expected_counts, dict) or expected_counts != dict(
        sorted(counts.items())
    ):
        raise AssertionError("partition reason counts do not match leaves")
    expected_replay = _require_digest(
        partition["replay_sha256"], "partition.replay_sha256"
    )
    if replay_digest(leaves) != expected_replay:
        raise AssertionError("partition replay digest does not match leaves")
    return tuple(sorted(counts.items()))


def _check_relation(
    name: str,
    relation: str,
    minimum: Fraction,
    maximum: Fraction,
) -> None:
    allowed = {
        "Q": "nonnegative",
        "G": "nonzero",
        "B": "nonpositive",
        "W": "nonpositive",
    }
    if allowed.get(name) != relation:
        raise ValueError(f"unsupported leaf claim {name}:{relation}")
    if relation == "nonnegative" and minimum < 0:
        raise AssertionError(f"{name}: negative Bernstein coefficient {minimum}")
    if relation == "nonpositive" and maximum > 0:
        raise AssertionError(f"{name}: positive Bernstein coefficient {maximum}")
    if relation == "nonzero" and not (minimum > 0 or maximum < 0):
        raise AssertionError(
            f"{name}: Bernstein hull [{minimum},{maximum}] contains zero"
        )


def _split_bernstein_axis(
    expansion: BernsteinExpansion, axis: int
) -> tuple[BernsteinExpansion, BernsteinExpansion]:
    """Split a bivariate Bernstein expansion at one half, exactly."""

    if len(expansion.degrees) != 2 or axis not in (0, 1):
        raise ValueError("stationary replay expects a bivariate Bernstein patch")
    degree_z, degree_u = expansion.degrees
    rows = [
        list(
            expansion.coefficients[
                z_index * (degree_u + 1) : (z_index + 1) * (degree_u + 1)
            ]
        )
        for z_index in range(degree_z + 1)
    ]

    def split_line(line: Sequence[Fraction]) -> tuple[list[Fraction], list[Fraction]]:
        degree = len(line) - 1
        work = list(line)
        left = [Fraction()] * (degree + 1)
        right = [Fraction()] * (degree + 1)
        left[0] = work[0]
        right[degree] = work[degree]
        for level in range(1, degree + 1):
            work = [
                (work[index] + work[index + 1]) / 2
                for index in range(len(work) - 1)
            ]
            left[level] = work[0]
            right[degree - level] = work[-1]
        return left, right

    left_rows = [[Fraction()] * (degree_u + 1) for _ in range(degree_z + 1)]
    right_rows = [[Fraction()] * (degree_u + 1) for _ in range(degree_z + 1)]
    if axis == 0:
        for u_index in range(degree_u + 1):
            left, right = split_line(
                [rows[z_index][u_index] for z_index in range(degree_z + 1)]
            )
            for z_index in range(degree_z + 1):
                left_rows[z_index][u_index] = left[z_index]
                right_rows[z_index][u_index] = right[z_index]
    else:
        for z_index, row in enumerate(rows):
            left_rows[z_index], right_rows[z_index] = split_line(row)

    return (
        BernsteinExpansion(
            expansion.degrees,
            tuple(value for row in left_rows for value in row),
        ),
        BernsteinExpansion(
            expansion.degrees,
            tuple(value for row in right_rows for value in row),
        ),
    )


def bernstein_on_dyadic_leaf(
    expansion: BernsteinExpansion,
    axes: tuple[DyadicAxis, DyadicAxis],
) -> BernsteinExpansion:
    """Restrict a unit-square expansion to one dyadic leaf by de Casteljau."""

    patch = expansion
    for axis, dyadic in enumerate(axes):
        for level in range(dyadic.depth):
            left, right = _split_bernstein_axis(patch, axis)
            bit = (dyadic.index >> (dyadic.depth - 1 - level)) & 1
            patch = right if bit else left
    return patch


def verify_certificate(path: Path = DEFAULT_CERTIFICATE) -> VerificationSummary:
    with path.open(encoding="utf-8") as handle:
        payload = _require_mapping(json.load(handle), "certificate")
    leaves = parse_leaves(payload)
    verify_partition(leaves)

    polynomials = regenerate_polynomials()
    reason_counts = _validate_metadata(payload, polynomials, leaves)
    unit_expansions = {
        name: unit_box_bernstein(polynomial)
        for name, polynomial in polynomials.items()
    }
    coefficient_count = 0
    for position, leaf in enumerate(leaves):
        if leaf.polynomial not in polynomials:
            raise ValueError(
                f"leaf {position} references unknown polynomial {leaf.polynomial!r}"
            )
        summary = bernstein_on_dyadic_leaf(
            unit_expansions[leaf.polynomial], leaf.axes
        ).summary()
        _check_relation(
            leaf.polynomial, leaf.relation, summary.minimum, summary.maximum
        )
        if summary.digest != leaf.bernstein_sha256:
            raise AssertionError(
                f"leaf {position}: Bernstein digest {summary.digest} "
                f"!= {leaf.bernstein_sha256}"
            )
        coefficient_count += summary.coefficient_count

    return VerificationSummary(
        polynomial_count=len(polynomials),
        leaf_count=len(leaves),
        coefficient_count=coefficient_count,
        reason_counts=reason_counts,
        replay_sha256=replay_digest(leaves),
    )


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--certificate",
        type=Path,
        default=DEFAULT_CERTIFICATE,
        help="stationary-critical dyadic certificate to replay",
    )
    return parser.parse_args()


def main() -> None:
    args = parse_args()
    summary = verify_certificate(args.certificate)
    reasons = ",".join(f"{name}={count}" for name, count in summary.reason_counts)
    print(
        "PASS four-center/stationary-critical: "
        f"polynomials={summary.polynomial_count} leaves={summary.leaf_count} "
        f"coefficients={summary.coefficient_count} reasons={reasons} "
        f"sha256={summary.replay_sha256}"
    )


if __name__ == "__main__":
    main()
