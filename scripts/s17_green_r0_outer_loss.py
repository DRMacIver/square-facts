#!/usr/bin/env python3
"""Replay the outward-interval certificate for the Green ``R0`` loss.

The analytic reduction has two orientation branches.  Write ``s=sin(theta)``
for the threaded square and ``S=sin(phi)`` for a hypothetical singleton
carrier of ``p2``.  Threading confines ``s`` to ``(3/4, 15/16)``.  The two
closed parameter domains are

``S = lambda*s``                    when ``S <= s``;
``S = s + lambda*(1-s)``            when ``S >= s``.

On each domain four explicit expressions lower-bound the remaining
separating-axis overlaps, for the two ways in which ``p1`` can escape the
singleton carrier.  This checker proves all eight lower bounds positive by
adaptive outward-rounded binary64 interval arithmetic.

The non-product parameterization in the second branch is evaluated at its
monotone endpoints.  Those endpoints are checked against exact ``Fraction``
arithmetic, so correctness does not rely on one final ``nextafter`` covering
several floating-point operations.

This is a document-proof certificate, not an atlas bound source.
"""

from __future__ import annotations

import argparse
import functools
import hashlib
import json
import math
from dataclasses import asdict, dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any

from s17_green_adjacent_threading import (
    SQRT2,
    Interval,
    down,
    exact_float,
    square_interval,
    sqrt_interval,
    up,
)


KIND = "s17_green_r0_outer_loss_v1"
ROOT = Path(__file__).resolve().parents[1]
DEFAULT_CERTIFICATE = (
    ROOT / "doc" / "certificates" / "s17-green-r0-outer-loss.cert.json"
)
DEFAULT_MAX_DEPTH = 24
SINE_MIN = 0.75
SINE_MAX = 0.9375

Q2 = tuple[Fraction, Fraction]
ZERO_Q2: Q2 = (Fraction(0), Fraction(0))
ONE_Q2: Q2 = (Fraction(1), Fraction(0))
T_Q2: Q2 = (Fraction(12, 17), Fraction(2, 17))
U_Q2: Q2 = (Fraction(-3, 17), Fraction(8, 17))
A_Q2: Q2 = (Fraction(1) - U_Q2[0], -U_Q2[1])

Y0 = SQRT2 - 0.5
ROW_STEP = (12.0 + 2.0 * SQRT2) / 17.0
SHEAR = (8.0 * SQRT2 - 3.0) / 17.0
HORIZONTAL_STEP = 1.0 - SHEAR


def q2_add(left: Q2, right: Q2) -> Q2:
    """Add two elements of ``Q(sqrt(2))`` exactly."""

    return left[0] + right[0], left[1] + right[1]


def q2_neg(value: Q2) -> Q2:
    """Negate one element of ``Q(sqrt(2))`` exactly."""

    return -value[0], -value[1]


def q2_sub(left: Q2, right: Q2) -> Q2:
    """Subtract two elements of ``Q(sqrt(2))`` exactly."""

    return q2_add(left, q2_neg(right))


def q2_mul(left: Q2, right: Q2) -> Q2:
    """Multiply two elements of ``Q(sqrt(2))`` exactly."""

    return (
        left[0] * right[0] + 2 * left[1] * right[1],
        left[0] * right[1] + left[1] * right[0],
    )


def q2_scale(value: Q2, scalar: Fraction | int) -> Q2:
    """Multiply one element of ``Q(sqrt(2))`` by a rational."""

    scalar = Fraction(scalar)
    return scalar * value[0], scalar * value[1]


def q2_sign(value: Q2) -> int:
    """Return the exact sign of ``a+b*sqrt(2)``."""

    rational, radical = value
    if radical == 0:
        return (rational > 0) - (rational < 0)
    if rational == 0:
        return (radical > 0) - (radical < 0)
    if rational > 0 and radical > 0:
        return 1
    if rational < 0 and radical < 0:
        return -1
    magnitude_difference = rational * rational - 2 * radical * radical
    magnitude_sign = (magnitude_difference > 0) - (magnitude_difference < 0)
    if rational > 0:  # radical < 0
        return magnitude_sign
    return -magnitude_sign  # rational < 0 < radical


def q2_json(value: Q2) -> list[str]:
    """Serialize exact radical coefficients compactly."""

    return [str(value[0]), str(value[1])]


def angle_polynomial(sine: Fraction) -> Q2:
    """Return ``d^2*s^2 - 2*t*s + 1-a^2`` exactly."""

    defect_squared = q2_add(q2_mul(A_Q2, A_Q2), q2_mul(T_Q2, T_Q2))
    return q2_sub(
        q2_add(
            q2_scale(defect_squared, sine * sine),
            q2_scale(T_Q2, -2 * sine),
        ),
        q2_sub(q2_mul(A_Q2, A_Q2), ONE_Q2),
    )


@dataclass(frozen=True)
class AngleDomainChecks:
    """Exact checks enclosing every threaded angle in the replay domain."""

    defect_squared: Q2
    polynomial_at_lower: Q2
    polynomial_at_upper: Q2
    vertex_above_lower: Q2
    vertex_below_upper: Q2


def validate_angle_domain() -> AngleDomainChecks:
    """Prove that threading forces ``3/4 < sin(theta) < 15/16``.

    Threading gives ``a*c+t*s >= 1``.  Since ``1-t*s`` is positive,
    squaring gives ``P(s) <= 0`` for the upward quadratic returned by
    :func:`angle_polynomial`.  The four exact checks below put its vertex
    between the chosen endpoints and put both endpoint values above zero.
    Hence the entire nonpositive interval of ``P`` is strictly inside the
    replay domain.
    """

    defect_squared = q2_add(q2_mul(A_Q2, A_Q2), q2_mul(T_Q2, T_Q2))
    polynomial_at_lower = angle_polynomial(Fraction(3, 4))
    polynomial_at_upper = angle_polynomial(Fraction(15, 16))
    vertex_above_lower = q2_sub(q2_scale(T_Q2, 4), q2_scale(defect_squared, 3))
    vertex_below_upper = q2_sub(q2_scale(defect_squared, 15), q2_scale(T_Q2, 16))

    assert defect_squared == (Fraction(40, 17), Fraction(-16, 17))
    assert polynomial_at_lower == (Fraction(-325, 578), Fraction(116, 289))
    assert polynomial_at_upper == (Fraction(-763, 9248), Fraction(275, 4624))
    assert vertex_above_lower == (Fraction(-72, 17), Fraction(56, 17))
    assert vertex_below_upper == (Fraction(24), Fraction(-16))
    assert q2_sign(q2_sub(ONE_Q2, T_Q2)) > 0
    assert q2_sign(polynomial_at_lower) > 0
    assert q2_sign(polynomial_at_upper) > 0
    assert q2_sign(vertex_above_lower) > 0
    assert q2_sign(vertex_below_upper) > 0

    return AngleDomainChecks(
        defect_squared=defect_squared,
        polynomial_at_lower=polynomial_at_lower,
        polynomial_at_upper=polynomial_at_upper,
        vertex_above_lower=vertex_above_lower,
        vertex_below_upper=vertex_below_upper,
    )


def parameter_box(lower: float, upper: float) -> Interval:
    """Return a closed box whose binary64 endpoints are exact parameters."""

    if not math.isfinite(lower) or not math.isfinite(upper) or lower > upper:
        raise ValueError((lower, upper))
    return Interval(lower, upper)


def sqrt_nonnegative(value: Interval) -> Interval:
    """Enclose ``sqrt(value)`` when exact geometry proves nonnegativity."""

    if value.hi < 0.0:
        raise ValueError(value)
    if value.lo > 0.0:
        return sqrt_interval(value)
    high = math.sqrt(value.hi)
    while exact_float(high) ** 2 < exact_float(value.hi):
        high = up(high)
    result = Interval(0.0, up(high))
    if exact_float(result.hi) ** 2 < exact_float(value.hi):
        raise ArithmeticError("upper square-root endpoint is not outward")
    return result


def upper_orientation_sine(sine: Interval, interpolation: Interval) -> Interval:
    """Enclose ``s + lambda*(1-s)`` with exact endpoint validation."""

    if not (
        0.0 <= sine.lo <= sine.hi <= 1.0
        and 0.0 <= interpolation.lo <= interpolation.hi <= 1.0
    ):
        raise ValueError((sine, interpolation))

    exact_lower = exact_float(sine.lo) + exact_float(interpolation.lo) * (
        1 - exact_float(sine.lo)
    )
    exact_upper = exact_float(sine.hi) + exact_float(interpolation.hi) * (
        1 - exact_float(sine.hi)
    )
    lower = sine.lo + interpolation.lo * (1.0 - sine.lo)
    upper = sine.hi + interpolation.hi * (1.0 - sine.hi)
    while exact_float(lower) > exact_lower:
        lower = down(lower)
    while exact_float(upper) < exact_upper:
        upper = up(upper)
    result = Interval(down(lower), up(upper))
    if exact_float(result.lo) > exact_lower or exact_float(result.hi) < exact_upper:
        raise ArithmeticError("upper-orientation sine endpoint is not outward")
    return result


def evaluate_box(
    sine: Interval, interpolation: Interval, lower_orientation: bool
) -> dict[str, Interval]:
    """Evaluate the four scaled LP slacks on one parameter box."""

    cosine = sqrt_interval(1.0 - square_interval(sine))
    if lower_orientation:
        carrier_sine = interpolation * sine
    else:
        carrier_sine = upper_orientation_sine(sine, interpolation)

    carrier_radicand = 1.0 - square_interval(carrier_sine)
    # Exact parameterizations give 0 <= S <= 1.  Remove only a negative
    # interval-arithmetic tail before taking the square root.
    carrier_cosine = sqrt_nonnegative(
        Interval(max(0.0, carrier_radicand.lo), carrier_radicand.hi)
    )

    q = cosine * carrier_cosine + sine * carrier_sine
    if lower_orientation:
        rotation_sine = sine * carrier_cosine - cosine * carrier_sine
    else:
        rotation_sine = cosine * carrier_sine - sine * carrier_cosine

    delta = HORIZONTAL_STEP * cosine + ROW_STEP * sine - 1.0
    carrier_bottom = carrier_cosine + carrier_sine - Y0 - carrier_cosine * carrier_sine
    threaded_side_gap = 1.0 - SHEAR * sine - ROW_STEP * cosine

    if lower_orientation:
        branch_a_bottom = carrier_cosine - Y0 + carrier_cosine * carrier_sine
        return {
            "eA*C": carrier_cosine * q * (1.0 - carrier_cosine)
            + rotation_sine * branch_a_bottom
            - delta * carrier_cosine,
            "eB*S": q * carrier_bottom
            + rotation_sine * carrier_sine * carrier_sine
            - delta * carrier_sine,
            "fA": 1.0 - carrier_cosine - q * delta + rotation_sine * (1.0 - sine),
            "fB*S": carrier_bottom
            - q * delta * carrier_sine
            + rotation_sine * (1.0 - sine) * carrier_sine,
        }

    return {
        "eA": q * (1.0 - carrier_cosine) - delta,
        "eB*S": q * carrier_bottom
        + rotation_sine * (1.0 - carrier_sine) * carrier_sine
        - delta * carrier_sine,
        "fA": 1.0 - carrier_cosine - q * delta + rotation_sine * threaded_side_gap,
        "fB*S": carrier_bottom
        - q * delta * carrier_sine
        + rotation_sine * threaded_side_gap * carrier_sine,
    }


@dataclass(frozen=True)
class BranchSummary:
    """Compact deterministic transcript summary for one triangular branch."""

    leaf_count: int
    visited_node_count: int
    maximum_depth: int
    minimum_lower_bounds: dict[str, float]
    transcript_sha256: str


def update_leaf_transcript(
    digest: Any,
    sine_lower: float,
    sine_upper: float,
    interpolation_lower: float,
    interpolation_upper: float,
    depth: int,
    values: dict[str, Interval],
) -> None:
    """Bind one certified leaf and all its interval bounds into a hash."""

    fields = [
        sine_lower.hex(),
        sine_upper.hex(),
        interpolation_lower.hex(),
        interpolation_upper.hex(),
        str(depth),
    ]
    for name in sorted(values):
        fields.extend((name, values[name].lo.hex(), values[name].hi.hex()))
    digest.update(("|".join(fields) + "\n").encode("ascii"))


def certify_branch(lower_orientation: bool, max_depth: int) -> BranchSummary:
    """Adaptively certify one closed triangular parameter domain."""

    stack = [(SINE_MIN, SINE_MAX, 0.0, 1.0, 0)]
    leaf_count = 0
    visited_node_count = 0
    maximum_depth = 0
    minimum_lower_bounds: dict[str, float] = {}
    transcript = hashlib.sha256()

    while stack:
        sine_lower, sine_upper, lambda_lower, lambda_upper, depth = stack.pop()
        visited_node_count += 1
        values = evaluate_box(
            parameter_box(sine_lower, sine_upper),
            parameter_box(lambda_lower, lambda_upper),
            lower_orientation,
        )
        if all(value.lo > 0.0 for value in values.values()):
            leaf_count += 1
            maximum_depth = max(maximum_depth, depth)
            for name, value in values.items():
                minimum_lower_bounds[name] = min(
                    minimum_lower_bounds.get(name, math.inf), value.lo
                )
            update_leaf_transcript(
                transcript,
                sine_lower,
                sine_upper,
                lambda_lower,
                lambda_upper,
                depth,
                values,
            )
            continue

        if depth >= max_depth:
            raise AssertionError(
                "R0 outer-loss interval certification reached maximum depth: "
                f"branch={'lower' if lower_orientation else 'upper'} "
                f"box={(sine_lower, sine_upper, lambda_lower, lambda_upper)} "
                f"values={values}"
            )

        normalized_sine_width = (sine_upper - sine_lower) / (SINE_MAX - SINE_MIN)
        interpolation_width = lambda_upper - lambda_lower
        if normalized_sine_width >= interpolation_width:
            midpoint = (sine_lower + sine_upper) / 2.0
            if not sine_lower < midpoint < sine_upper:
                raise ArithmeticError("sine bisection did not shrink its parent")
            stack.extend(
                (
                    (sine_lower, midpoint, lambda_lower, lambda_upper, depth + 1),
                    (midpoint, sine_upper, lambda_lower, lambda_upper, depth + 1),
                )
            )
        else:
            midpoint = (lambda_lower + lambda_upper) / 2.0
            if not lambda_lower < midpoint < lambda_upper:
                raise ArithmeticError("lambda bisection did not shrink its parent")
            stack.extend(
                (
                    (sine_lower, sine_upper, lambda_lower, midpoint, depth + 1),
                    (sine_lower, sine_upper, midpoint, lambda_upper, depth + 1),
                )
            )

    return BranchSummary(
        leaf_count=leaf_count,
        visited_node_count=visited_node_count,
        maximum_depth=maximum_depth,
        minimum_lower_bounds=minimum_lower_bounds,
        transcript_sha256=transcript.hexdigest(),
    )


@functools.cache
def generate_certificate(max_depth: int = DEFAULT_MAX_DEPTH) -> dict[str, Any]:
    """Regenerate the compact deterministic R0 certificate."""

    angle_checks = validate_angle_domain()
    lower = certify_branch(True, max_depth)
    upper = certify_branch(False, max_depth)
    certified = all(
        bound > 0.0
        for branch in (lower, upper)
        for bound in branch.minimum_lower_bounds.values()
    )
    return {
        "kind": KIND,
        "status": "certified" if certified else "unresolved",
        "statement": {
            "threaded_tube": "R0=p2p6",
            "forced_lost_point": "p2",
            "half_turn_image": "L2=>p13_lost",
        },
        "parameterization": {
            "threaded_sine_interval": [SINE_MIN, SINE_MAX],
            "lower_orientation": "S=lambda*s",
            "upper_orientation": "S=s+lambda*(1-s)",
            "lambda_interval": [0.0, 1.0],
            "maximum_depth_limit": max_depth,
        },
        "exact_angle_checks": {
            name: q2_json(value) for name, value in asdict(angle_checks).items()
        },
        "branches": {
            "S<=s": asdict(lower),
            "S>=s": asdict(upper),
        },
    }


def render_certificate(certificate: dict[str, Any]) -> str:
    """Serialize a certificate canonically for byte-for-byte replay."""

    return json.dumps(certificate, indent=2, sort_keys=True) + "\n"


def certificate_sha256(text: str) -> str:
    """Return the SHA-256 digest of one rendered certificate."""

    return hashlib.sha256(text.encode("utf-8")).hexdigest()


@dataclass(frozen=True)
class ReplaySummary:
    """Headline values returned by successful certificate replay."""

    lower_leaves: int
    upper_leaves: int
    lower_maximum_depth: int
    upper_maximum_depth: int
    minimum_lower_bound: float
    sha256: str


def replay_certificate(path: Path = DEFAULT_CERTIFICATE) -> ReplaySummary:
    """Regenerate and compare the committed certificate byte for byte."""

    recorded_text = path.read_text(encoding="utf-8")
    recorded = json.loads(recorded_text)
    if recorded.get("kind") != KIND:
        raise AssertionError(f"unexpected certificate kind in {path}")
    max_depth = int(recorded["parameterization"]["maximum_depth_limit"])
    regenerated_text = render_certificate(generate_certificate(max_depth))
    if recorded_text != regenerated_text:
        raise AssertionError(f"certificate replay differs from {path}")
    if recorded.get("status") != "certified":
        raise AssertionError("certificate does not prove strict overlap")

    lower = recorded["branches"]["S<=s"]
    upper = recorded["branches"]["S>=s"]
    minimum = min(
        float(value)
        for branch in (lower, upper)
        for value in branch["minimum_lower_bounds"].values()
    )
    if minimum <= 0.0:
        raise AssertionError("certificate contains a nonpositive lower bound")
    return ReplaySummary(
        lower_leaves=int(lower["leaf_count"]),
        upper_leaves=int(upper["leaf_count"]),
        lower_maximum_depth=int(lower["maximum_depth"]),
        upper_maximum_depth=int(upper["maximum_depth"]),
        minimum_lower_bound=minimum,
        sha256=certificate_sha256(regenerated_text),
    )


def main() -> None:
    """Write or replay the deterministic R0 certificate."""

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", type=Path, default=DEFAULT_CERTIFICATE)
    parser.add_argument(
        "--write-certificate",
        action="store_true",
        help="regenerate and write --certificate instead of replaying it",
    )
    parser.add_argument("--max-depth", type=int, default=DEFAULT_MAX_DEPTH)
    args = parser.parse_args()

    if args.write_certificate:
        text = render_certificate(generate_certificate(args.max_depth))
        args.certificate.parent.mkdir(parents=True, exist_ok=True)
        args.certificate.write_text(text, encoding="utf-8", newline="\n")
        print(f"wrote {args.certificate} sha256={certificate_sha256(text)}")
        return

    summary = replay_certificate(args.certificate)
    print(
        "Green R0 outer-loss certificate: PASS "
        f"leaves={summary.lower_leaves}+{summary.upper_leaves} "
        f"depths={summary.lower_maximum_depth},{summary.upper_maximum_depth} "
        f"minimum_lower_bound={summary.minimum_lower_bound:.12g} "
        f"sha256={summary.sha256}"
    )


if __name__ == "__main__":
    main()
