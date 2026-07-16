#!/usr/bin/env python3
"""Certify the six deformed Green outer packages uniformly.

For the bottom-anchored deformation with container increment
``0 <= delta <= 1/10000``, this checker proves the four retained outer-loss
clauses

``L0 => p1 lost``, ``R0 => p2 lost``, ``L2 => p13 lost``, and
``R2 => p14 lost``,

and the two closed co-hit exclusions

``L0 excludes {p1,p2}`` and ``R2 excludes {p13,p14}``.

The top two loss clauses and the top co-hit clause do not use a symmetry of
the *container*.  Central inversion of the scaffold turns their local charts
into the bottom charts while replacing the wall distance ``y0`` by
``y0+eta``.  The exact audit below therefore uses the common wall domain

``y0 <= y <= y0 + 1/2500``.

The L0 loss and closed-doubleton proofs are analytic: every scalar strict
inequality used in the endpoint proof is replayed exactly on a conservative
uniform deformation enclosure.  The R0 proof has eight residual projection
slacks.  They are certified on the same enlarged geometry domain by adaptive
outward-rounded binary64 intervals.  Central inversion gives L2 from R0.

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

import sympy as sp

from s17_green_adjacent_threading import (
    SQRT2,
    Interval,
    down,
    exact_float,
    square_interval,
    sqrt_interval,
    up,
)
from s17_green_r0_outer_loss import (
    parameter_box,
    sqrt_nonnegative,
    upper_orientation_sine,
)
KIND = "s17_green_deformed_outer_packages_v1"
ROOT = Path(__file__).resolve().parents[1]
DEFAULT_CERTIFICATE = (
    ROOT / "doc" / "certificates" / "s17-green-deformed-outer-packages.cert.json"
)
DEFAULT_MAX_DEPTH = 24
# This certificate is the preserved 1e-4 checkpoint.  The shared theorem
# target may move independently; the wider production theorem lives in
# s17_green_deformed_outer_correlated_range.
MAX_INCREMENT = Fraction(1, 10_000)
SINE_MIN = 0.75
SINE_MAX = 0.9375

R2 = sp.sqrt(2)
D = sp.Rational(MAX_INCREMENT.numerator, MAX_INCREMENT.denominator)
T0_EXACT = (12 + 2 * R2) / 17
U0_EXACT = (8 * R2 - 3) / 17
A0_EXACT = 1 - U0_EXACT
Y0_EXACT = R2 - sp.Rational(1, 2)
W0_EXACT = U0_EXACT - T0_EXACT
L0_EXACT = (40 * R2 + 19) / 17

SCAFFOLD_LABELS = {
    "L0": (1, 5),
    "R0": (2, 6),
    "L2": (9, 13),
    "R2": (10, 14),
}


def positive(expression: sp.Expr) -> bool:
    """Decide a strict algebraic inequality exactly."""

    return sp.simplify(expression > 0) is sp.true


@dataclass(frozen=True)
class ExactAudit:
    """Exact margins transferring the endpoint analytic arguments."""

    margins: dict[str, sp.Expr]
    defect_excess_cap: sp.Expr
    wall_distance_cap: sp.Expr
    shear_cap: sp.Expr
    row_step_floor: sp.Expr


@dataclass(frozen=True)
class InversionAudit:
    """Exact combinatorics of inversion about the scaffold centre."""

    point_mapping: tuple[int, ...]
    label_mapping: dict[str, str]
    owner_neighbour_mapping: dict[str, tuple[tuple[int, int], tuple[int, int]]]
    cohit_mapping: tuple[tuple[int, int], tuple[int, int]]


def audit_scaffold_inversion() -> InversionAudit:
    """Prove the local top-to-bottom transfer symbolically for every delta.

    The container is not inversion-invariant after bottom anchoring.  The
    *scaffold* is: inversion about

    ``C_s=(L/2, my+3*t/2)``

    sends ``p_i`` to ``p_(15-i)``.  It sends the actual top wall to ordinate
    ``-eta`` in the bottom chart, so the mapped bottom row has wall distance
    exactly ``my+eta``.  This is the only support change used by the top R2
    and L2 clauses.
    """

    increment = sp.symbols("delta", real=True)
    w = W0_EXACT + increment
    p = sp.sqrt(2 - w**2)
    u = (p + w) / 2
    t = (p - w) / 2
    side = L0_EXACT + increment
    mx = R2 - t / 2
    my = Y0_EXACT
    eta = sp.simplify(side - 2 * my - 3 * t)
    center = (side / 2, my + 3 * t / 2)

    assert sp.simplify(t**2 + u**2 - 1) == 0
    assert sp.simplify(2 * mx + u + 2 - side) == 0

    rows = ((0, u, u + 1, u + 2), (0, 1, 2, u + 2))
    scaffold = tuple(
        (mx + offset, my + row * t)
        for row in range(4)
        for offset in rows[row % 2]
    )

    def invert(point: tuple[sp.Expr, sp.Expr]) -> tuple[sp.Expr, sp.Expr]:
        return (
            sp.simplify(2 * center[0] - point[0]),
            sp.simplify(2 * center[1] - point[1]),
        )

    point_mapping = tuple(15 - index for index in range(16))
    for source, target in enumerate(point_mapping):
        image = invert(scaffold[source])
        assert all(
            sp.simplify(value - expected) == 0
            for value, expected in zip(image, scaffold[target], strict=True)
        )

    transformed_top_wall = sp.simplify(2 * center[1] - side)
    assert sp.simplify(transformed_top_wall + eta) == 0
    mapped_bottom_row = invert(scaffold[12])[1]
    assert sp.simplify(mapped_bottom_row - my) == 0
    assert sp.simplify(mapped_bottom_row - transformed_top_wall - (my + eta)) == 0

    label_mapping = {"R2": "L0", "L2": "R0"}
    for source, target in label_mapping.items():
        mapped_edge = {point_mapping[index] for index in SCAFFOLD_LABELS[source]}
        assert mapped_edge == set(SCAFFOLD_LABELS[target])

    owner_neighbour_mapping = {
        "R2": ((14, 15), (1, 0)),
        "L2": ((13, 14), (2, 1)),
    }
    for (source_owner, source_neighbour), (
        target_owner,
        target_neighbour,
    ) in owner_neighbour_mapping.values():
        assert point_mapping[source_owner] == target_owner
        assert point_mapping[source_neighbour] == target_neighbour

    cohit_mapping = ((13, 14), (2, 1))
    assert tuple(point_mapping[index] for index in cohit_mapping[0]) == cohit_mapping[1]

    return InversionAudit(
        point_mapping=point_mapping,
        label_mapping=label_mapping,
        owner_neighbour_mapping=owner_neighbour_mapping,
        cohit_mapping=cohit_mapping,
    )


def audit_exact_transfer() -> ExactAudit:
    """Replay every scalar hypothesis used by the analytic outer proofs.

    Put ``epsilon=t0-t``.  On the deformation arc ``-1<w<0`` one has
    ``-1 < dt/dw < 0`` and ``0 < du/dw < 1``.  Consequently

    ``t0-D <= t <= t0``, ``u0 <= u <= u0+D``, and ``0 <= eta <= 4D``.

    The bounds below deliberately discard the correlation between these
    quantities.  Hence their positivity proves the original L0 loss and
    closed-doubleton calculations simultaneously for the bottom wall
    ``y0`` and the inverted top wall ``y0+eta``.
    """

    assert positive(W0_EXACT + 1)
    assert positive(-(W0_EXACT + D))
    # p^2-w^2=2(1-w^2)>0 on this arc, which gives the derivative bounds.
    assert positive(1 - W0_EXACT**2)
    assert positive(1 - (W0_EXACT + D) ** 2)

    w_target = W0_EXACT + D
    p_target = sp.sqrt(2 - w_target**2)
    t_target = (p_target - w_target) / 2
    u_target = (p_target + w_target) / 2
    eta_target = D + 3 * (T0_EXACT - t_target)

    t_floor = T0_EXACT - D
    u_cap = U0_EXACT + D
    a_floor = A0_EXACT - D
    y_cap = Y0_EXACT + 4 * D
    defect_length_cap = sp.sqrt(2 * (1 - U0_EXACT))
    defect_length_floor = sp.sqrt(2 * (1 - u_cap))
    defect_excess_cap = defect_length_cap - 1
    k_floor = sp.sqrt(1 - y_cap**2)
    # Since u+t <= u0+t0+D on the independent enclosure.
    g_floor = 1 - (U0_EXACT + T0_EXACT + D) / R2

    # Angle-polynomial endpoint values for the R0 chart.  For fixed sine
    # z, P=(a^2+t^2)z^2-2tz+1-a^2 decreases with a and t on this domain.
    def endpoint_polynomial(z: sp.Rational) -> sp.Expr:
        return sp.simplify(
            (A0_EXACT**2 + T0_EXACT**2) * z**2
            - 2 * T0_EXACT * z
            + 1
            - A0_EXACT**2
        )

    margins = {
        "deformation_t_floor": t_target - t_floor,
        "deformation_u_cap": u_cap - u_target,
        "deformation_eta_positive": eta_target,
        "deformation_eta_cap": 4 * D - eta_target,
        "deformed_defect_stays_long": defect_length_floor - 1,
        "wall_distance_stays_below_one": 1 - y_cap,
        "row_step_exceeds_shear": t_floor - u_cap,
        "wall_distance_exceeds_shear": Y0_EXACT - u_cap,
        "doubleton_angle_monotonicity": t_floor - A0_EXACT,
        "doubleton_angle_cap": 1 - (A0_EXACT + T0_EXACT) / R2,
        "doubleton_defect_below_wall_slack": 1 - y_cap - defect_excess_cap,
        "doubleton_positive_m_ratio": (
            g_floor - defect_excess_cap * y_cap / k_floor
        ),
        "doubleton_k_exceeds_wall_slack": k_floor - (1 - y_cap),
        "doubleton_concavity": Y0_EXACT - defect_excess_cap,
        "doubleton_negative_m": 1 / R2 - defect_excess_cap,
        "l0_e_axis_overlap": (1 - y_cap) / 3 - defect_excess_cap,
        "l0_positive_m_overlap": g_floor / 3 - defect_excess_cap,
        "l0_negative_m_overlap": 1 - 2 * R2 / 3 - defect_excess_cap,
        "l0_angle_derivative": 2 * R2 * a_floor - T0_EXACT,
        "l0_angle_cap": 1 - (A0_EXACT + 2 * R2 * T0_EXACT) / 3,
        "l0_bottom_support": 2 / (1 + R2) - u_cap,
        "r0_angle_polynomial_at_3_over_4": endpoint_polynomial(
            sp.Rational(3, 4)
        ),
        "r0_angle_polynomial_at_15_over_16": endpoint_polynomial(
            sp.Rational(15, 16)
        ),
        "r0_vertex_above_3_over_4": (
            4 * t_floor - 3 * (A0_EXACT**2 + T0_EXACT**2)
        ),
        "r0_vertex_below_15_over_16": (
            15 * (a_floor**2 + t_floor**2) - 16 * T0_EXACT
        ),
        "r0_global_squaring_sign": 1 - T0_EXACT,
        "r0_parameter_squaring_sign": 1
        - T0_EXACT * sp.Rational(15, 16),
        "threaded_angle_has_g_gap": g_floor,
    }
    failed = {name: value for name, value in margins.items() if not positive(value)}
    if failed:
        raise AssertionError(f"nonpositive exact transfer margins: {failed}")

    return ExactAudit(
        margins=margins,
        defect_excess_cap=defect_excess_cap,
        wall_distance_cap=y_cap,
        shear_cap=u_cap,
        row_step_floor=t_floor,
    )


def interval_from_fraction(value: Fraction) -> Interval:
    """Return a binary64 interval rigorously containing one rational."""

    approximate = float(value)
    lower = approximate
    upper = approximate
    while exact_float(lower) > value:
        lower = down(lower)
    while exact_float(upper) < value:
        upper = up(upper)
    return Interval(down(lower), up(upper))


INCREMENT_I = interval_from_fraction(MAX_INCREMENT)
T0_I = (12.0 + 2.0 * SQRT2) / 17.0
U0_I = (8.0 * SQRT2 - 3.0) / 17.0
Y0_I = SQRT2 - 0.5
T_I = Interval((T0_I - INCREMENT_I).lo, T0_I.hi)
U_I = Interval(U0_I.lo, (U0_I + INCREMENT_I).hi)
A_I = 1.0 - U_I
WALL_I = Interval(Y0_I.lo, (Y0_I + 4.0 * INCREMENT_I).hi)


@dataclass(frozen=True)
class UniformGeometry:
    """The deliberately independent interval enclosure used by replay."""

    row_step: Interval
    shear: Interval
    horizontal_step: Interval
    wall_distance: Interval


GEOMETRY = UniformGeometry(
    row_step=T_I,
    shear=U_I,
    horizontal_step=A_I,
    wall_distance=WALL_I,
)


def evaluate_box(
    sine: Interval, interpolation: Interval, lower_orientation: bool
) -> dict[str, Interval]:
    """Evaluate the four R0/L2 scaled slacks on one parameter box."""

    cosine = sqrt_interval(1.0 - square_interval(sine))
    if lower_orientation:
        carrier_sine = interpolation * sine
    else:
        carrier_sine = upper_orientation_sine(sine, interpolation)

    carrier_radicand = 1.0 - square_interval(carrier_sine)
    carrier_cosine = sqrt_nonnegative(
        Interval(max(0.0, carrier_radicand.lo), carrier_radicand.hi)
    )

    q = cosine * carrier_cosine + sine * carrier_sine
    if lower_orientation:
        rotation_sine = sine * carrier_cosine - cosine * carrier_sine
    else:
        rotation_sine = cosine * carrier_sine - sine * carrier_cosine

    defect_overhang = (
        GEOMETRY.horizontal_step * cosine
        + GEOMETRY.row_step * sine
        - 1.0
    )
    carrier_bottom = (
        carrier_cosine
        + carrier_sine
        - GEOMETRY.wall_distance
        - carrier_cosine * carrier_sine
    )
    threaded_side_gap = (
        1.0
        - GEOMETRY.shear * sine
        - GEOMETRY.row_step * cosine
    )

    if lower_orientation:
        branch_a_bottom = (
            carrier_cosine
            - GEOMETRY.wall_distance
            + carrier_cosine * carrier_sine
        )
        return {
            "eA*C": carrier_cosine * q * (1.0 - carrier_cosine)
            + rotation_sine * branch_a_bottom
            - defect_overhang * carrier_cosine,
            "eB*S": q * carrier_bottom
            + rotation_sine * carrier_sine * carrier_sine
            - defect_overhang * carrier_sine,
            "fA": 1.0
            - carrier_cosine
            - q * defect_overhang
            + rotation_sine * (1.0 - sine),
            "fB*S": carrier_bottom
            - q * defect_overhang * carrier_sine
            + rotation_sine * (1.0 - sine) * carrier_sine,
        }

    return {
        "eA": q * (1.0 - carrier_cosine) - defect_overhang,
        "eB*S": q * carrier_bottom
        + rotation_sine * (1.0 - carrier_sine) * carrier_sine
        - defect_overhang * carrier_sine,
        "fA": 1.0
        - carrier_cosine
        - q * defect_overhang
        + rotation_sine * threaded_side_gap,
        "fB*S": carrier_bottom
        - q * defect_overhang * carrier_sine
        + rotation_sine * threaded_side_gap * carrier_sine,
    }


@dataclass(frozen=True)
class BranchSummary:
    """Compact transcript summary for one triangular orientation branch."""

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
    """Bind one certified leaf and every outward interval into a hash."""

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
                "deformed outer-loss interval certification reached maximum "
                f"depth: branch={'lower' if lower_orientation else 'upper'} "
                f"box={(sine_lower, sine_upper, lambda_lower, lambda_upper)} "
                f"values={values}"
            )

        normalized_sine_width = (sine_upper - sine_lower) / (
            SINE_MAX - SINE_MIN
        )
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


def interval_record(value: Interval) -> list[str]:
    """Serialize an interval by exact hexadecimal binary64 endpoints."""

    return [value.lo.hex(), value.hi.hex()]


@functools.cache
def generate_certificate(max_depth: int = DEFAULT_MAX_DEPTH) -> dict[str, Any]:
    """Regenerate the complete deterministic certificate."""

    exact = audit_exact_transfer()
    inversion = audit_scaffold_inversion()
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
            "deformation_interval": ["0", str(MAX_INCREMENT)],
            "hypotheses": (
                "F is a contained unit square, its interior avoids all 16 "
                "scaffold points, and F properly threads the named defect; "
                "every comparison square D is contained and interior-disjoint "
                "from F"
            ),
            "outer_losses": {
                "L0": "p1",
                "R0": "p2",
                "L2": "p13",
                "R2": "p14",
            },
            "local_owner_implications": {
                "L0": "p1 in int(D) => p0 in int(D)",
                "R0": "p2 in int(D) => p1 in int(D)",
                "L2": "p13 in int(D) => p14 in int(D)",
                "R2": "p14 in int(D) => p15 in int(D)",
            },
            "forbidden_closed_cohits": {
                "L0": ["p1", "p2"],
                "R2": ["p13", "p14"],
            },
            "top_transfer": (
                "central inversion of the scaffold; wall distance enlarged "
                "from y0 to the common interval "
                f"[y0,y0+{4 * MAX_INCREMENT.numerator}/"
                f"{MAX_INCREMENT.denominator}]"
            ),
        },
        "exact_transfer": {
            "defect_excess_cap": sp.sstr(exact.defect_excess_cap),
            "wall_distance_cap": sp.sstr(exact.wall_distance_cap),
            "shear_cap": sp.sstr(exact.shear_cap),
            "row_step_floor": sp.sstr(exact.row_step_floor),
            "positive_margins": {
                name: sp.sstr(value) for name, value in exact.margins.items()
            },
            "decimal_margins": {
                name: str(sp.N(value, 18)) for name, value in exact.margins.items()
            },
        },
        "exact_scaffold_inversion": {
            "centre": "(L/2,my+3*t/2)",
            "point_mapping": list(inversion.point_mapping),
            "top_wall_image": "y=-eta",
            "mapped_top_row_wall_distance": "my+eta",
            "label_mapping": inversion.label_mapping,
            "owner_neighbour_mapping": {
                label: [list(source), list(target)]
                for label, (source, target) in inversion.owner_neighbour_mapping.items()
            },
            "closed_cohit_mapping": [
                list(inversion.cohit_mapping[0]),
                list(inversion.cohit_mapping[1]),
            ],
        },
        "interval_geometry": {
            "row_step": interval_record(GEOMETRY.row_step),
            "shear": interval_record(GEOMETRY.shear),
            "horizontal_step": interval_record(GEOMETRY.horizontal_step),
            "wall_distance": interval_record(GEOMETRY.wall_distance),
        },
        "parameterization": {
            "threaded_sine_interval": [SINE_MIN, SINE_MAX],
            "lower_orientation": "S=lambda*s",
            "upper_orientation": "S=s+lambda*(1-s)",
            "lambda_interval": [0.0, 1.0],
            "maximum_depth_limit": max_depth,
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
    """Headline values returned by a successful certificate replay."""

    lower_leaves: int
    upper_leaves: int
    lower_maximum_depth: int
    upper_maximum_depth: int
    minimum_lower_bound: float
    minimum_exact_margin: float
    minimum_geometric_margin: float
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
    exact = audit_exact_transfer()
    minimum_exact = min(float(sp.N(value, 18)) for value in exact.margins.values())
    minimum_geometric = min(
        float(sp.N(value, 18))
        for name, value in exact.margins.items()
        if not name.startswith("deformation_")
    )
    if minimum <= 0.0 or minimum_exact <= 0.0:
        raise AssertionError("certificate contains a nonpositive lower bound")
    return ReplaySummary(
        lower_leaves=int(lower["leaf_count"]),
        upper_leaves=int(upper["leaf_count"]),
        lower_maximum_depth=int(lower["maximum_depth"]),
        upper_maximum_depth=int(upper["maximum_depth"]),
        minimum_lower_bound=minimum,
        minimum_exact_margin=minimum_exact,
        minimum_geometric_margin=minimum_geometric,
        sha256=certificate_sha256(regenerated_text),
    )


def main() -> None:
    """Write or replay the deterministic deformed-outer certificate."""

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
        "deformed Green outer packages: PASS "
        f"leaves={summary.lower_leaves}+{summary.upper_leaves} "
        f"depths={summary.lower_maximum_depth},{summary.upper_maximum_depth} "
        f"interval_margin={summary.minimum_lower_bound:.12g} "
        f"geometric_margin={summary.minimum_geometric_margin:.12g} "
        f"domain_margin={summary.minimum_exact_margin:.12g} "
        f"sha256={summary.sha256}"
    )


if __name__ == "__main__":
    main()
