#!/usr/bin/env python3
"""Certify the conditional ``L2 + T13 => p13 unused`` lemma at ``delta=19/5000``.

Let ``F`` be a contained unit square threaded by ``L2=(p9,p13)``, and let
``Q`` be a contained unit square in the closed ``T13=(p13,p14)`` channel.
This checker proves that no contained unit square ``D`` can contain ``p13``
in its interior while ``D``, ``Q``, and ``F`` are pairwise interior-disjoint.
Thus, whenever the two threaded squares occur in a packing, ``p13`` is
unused by the packing squares.

For fixed orientation parameters, the checker retains one six-variable LP:

``(alpha,beta)``
    coordinates of ``p13`` in the owner ``D``;
``(tau,zeta)``
    the exact triangular translation region of the ``T13`` square ``Q``;
``(x,y)``
    the exact rectangular translation region of the ``L2`` square ``F``.

Each of the three square pairs keeps its own signed separating-axis row, so
the proof does not discard the shared channel/tube translations.  Three
additional support-function rows are redundant consequences used only to
reduce subdivision.  In particular, the ``D--F`` consequence uses
``p13-midpoint(L2)``; confusing this with ``midpoint(L2)-p13`` reverses its
constant term.

Generation uses SciPy only to propose sparse nonnegative dyadic Farkas
multipliers at box midpoints.  Normal replay checks those multipliers with
outward-rounded binary64 intervals and imports no optimizer.  The proof uses
the channel and threading charts, containment, and pairwise disjointness; it
does not assume any additional scaffold-point emptiness of ``Q`` or ``F``.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from types import SimpleNamespace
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
from s17_green_deformed_target import channel_radius_cover_reserve


ROOT = Path(__file__).resolve().parents[1]
KIND = "s17_green_l2_t13_p13_unused_full_farkas_v3"
DEFAULT_CERTIFICATE = (
    ROOT / "doc" / "certificates" / "s17-green-l2-t13-p13-unused-correlated.cert.json"
)


@dataclass(frozen=True)
class ProofParameters:
    delta: Fraction
    channel_radius: Fraction


PROOF_PARAMETERS = ProofParameters(
    delta=Fraction(19, 5000),
    channel_radius=Fraction(47, 200),
)
DELTA_EXACT = PROOF_PARAMETERS.delta
CHANNEL_RADIUS_EXACT = PROOF_PARAMETERS.channel_radius
DEFAULT_MAX_DEPTH = 32
NVAR = 6
VARIABLES = ("alpha", "beta", "tau", "zeta", "x", "y")
AXIS_INDEXES = range(4)
SIGNS = (-1, 1)


def require_exact_parameters(
    delta: Fraction,
    channel_radius: Fraction,
) -> ProofParameters:
    """Reject monotonic reuse: this certificate is tied to one exact target."""

    supplied = ProofParameters(delta=delta, channel_radius=channel_radius)
    if supplied != PROOF_PARAMETERS:
        raise AssertionError(
            f"L2+T13 certificate parameters {supplied!r} do not equal "
            f"{PROOF_PARAMETERS!r}"
        )
    return supplied


def rational_interval(value: Fraction) -> Interval:
    """Return a checked outward binary64 enclosure of one rational."""

    approximate = float(value)
    lower = approximate
    upper = approximate
    while exact_float(lower) > value:
        lower = down(lower)
    while exact_float(upper) < value:
        upper = up(upper)
    result = Interval(down(lower), up(upper))
    if not exact_float(result.lo) <= value <= exact_float(result.hi):
        raise ArithmeticError("rational interval missed its exact value")
    return result


def tight_rational_interval(value: Fraction) -> Interval:
    """Match the one-ulp rational enclosure used by the tube chart."""

    approximate = float(value)
    lower = approximate
    upper = approximate
    while exact_float(lower) > value:
        lower = down(lower)
    while exact_float(upper) < value:
        upper = up(upper)
    return Interval(lower, upper)


def exact(value: float) -> Interval:
    return Interval(value, value)


def midpoint(value: Interval) -> float:
    return value.lo / 2.0 + value.hi / 2.0


def dot(
    first: tuple[Interval, Interval],
    second: tuple[Interval, Interval],
) -> Interval:
    return first[0] * second[0] + first[1] * second[1]


def positive_part(value: Interval) -> Interval:
    return Interval(down(max(0.0, value.lo)), up(max(0.0, value.hi)))


ZERO = exact(0.0)
HALF = exact(0.5)
ONE = exact(1.0)
TWO = exact(2.0)
FOUR = exact(4.0)
DELTA_I = rational_interval(DELTA_EXACT)
TUBE_DELTA_I = tight_rational_interval(DELTA_EXACT)
RADIUS_I = rational_interval(CHANNEL_RADIUS_EXACT)
R_RANGE = Interval(-RADIUS_I.hi, RADIUS_I.hi)
H_RANGE = Interval(0.0, 1.0)

T0 = (12.0 + 2.0 * SQRT2) / 17.0
U0 = (8.0 * SQRT2 - 3.0) / 17.0
W = U0 - T0 + DELTA_I
TOTAL = sqrt_interval(TWO - square_interval(W))
U = (TOTAL + W) / TWO
T = (TOTAL - W) / TWO
DEFECT_A = ONE - U
LAMBDA = (40.0 * SQRT2 + 19.0) / 17.0
CONTAINER_SIDE = LAMBDA + DELTA_I
MX = SQRT2 - T / TWO
MY = SQRT2 - HALF
P13_X = MX + ONE
P13_Y = MY + 3.0 * T
ETA = CONTAINER_SIDE - (2.0 * SQRT2 - ONE + 3.0 * T)

# The L2 chart is independently outward-rounded, matching the established
# tube checker.  Both enclosures contain the same exact deformed scaffold.
TUBE_W = U0 - T0 + TUBE_DELTA_I
TUBE_TOTAL = sqrt_interval(TWO - square_interval(TUBE_W))
TUBE_U = (TUBE_TOTAL + TUBE_W) / TWO
TUBE_T = (TUBE_TOTAL - TUBE_W) / TWO
TUBE_DEFECT_A = ONE - TUBE_U
DEFECT_LENGTH = sqrt_interval(square_interval(TUBE_DEFECT_A) + square_interval(TUBE_T))
LONG_DIAGONAL = sqrt_interval(FOUR - square_interval(DEFECT_LENGTH))
ZMAX = sqrt_interval(square_interval(DEFECT_LENGTH) - ONE) / DEFECT_LENGTH
Z_RANGE = Interval(-ZMAX.hi, ZMAX.hi)
# This is midpoint(L2)-p13.  The eliminated D--F row needs its negative.
L2_MIDPOINT_OFFSET = (-TUBE_DEFECT_A / TWO, -TUBE_T / TWO)


@dataclass(frozen=True)
class ChannelTerms:
    q_e: tuple[Interval, Interval]
    q_f: tuple[Interval, Interval]
    kappa: Interval
    remaining: Interval
    d0: Interval
    qx0: Interval
    qx_y: Interval


def channel_orientation(reduced: Interval) -> tuple[Interval, Interval]:
    total = sqrt_interval(TWO - square_interval(reduced))
    return (total + reduced) / TWO, (total - reduced) / TWO


def channel_terms(reduced: Interval) -> ChannelTerms:
    """Return the exact reflected ``T13`` channel chart."""

    p = sqrt_interval(TWO - square_interval(reduced))
    c, s = (p + reduced) / TWO, (p - reduced) / TWO
    kappa = (ONE - square_interval(reduced)) / TWO
    angular_cost = square_interval(reduced) * (HALF - ONE / (SQRT2 + p))
    remaining = ETA - angular_cost
    d0 = MY + angular_cost - p / TWO
    qx0 = HALF - reduced * (2.0 * d0 * p - ONE) / (FOUR * kappa)
    qx_y = -(reduced * p) / (TWO * kappa)
    return ChannelTerms((c, -s), (s, c), kappa, remaining, d0, qx0, qx_y)


def feasible_channel_sample(reduced: Interval) -> float:
    middle = midpoint(reduced)
    if channel_terms(exact(middle)).remaining.hi >= 0.0:
        return middle
    if reduced.lo <= 0.0 <= reduced.hi:
        return 0.0
    return reduced.hi if reduced.hi < 0.0 else reduced.lo


def channel_bonus(
    terms: ChannelTerms,
    axis: tuple[Interval, Interval],
    sign: int,
) -> Interval:
    """Maximise ``sign*(p13-cQ translation).axis`` on the channel triangle."""

    cy = sign * (-terms.qx_y * axis[0] - axis[1])
    cz = sign * (-axis[0] / TWO)
    slope = cy + cz.abs() / terms.kappa
    if terms.remaining.lo >= 0.0:
        feasible_height = terms.remaining
    else:
        feasible_height = Interval(0.0, up(max(0.0, terms.remaining.hi)))
    return feasible_height * positive_part(slope)


def _half_angle_components(
    value: float,
) -> tuple[Interval, Interval, Interval]:
    h = exact(value)
    h_squared = square_interval(h)
    denominator = ONE + h_squared
    c = (ONE - h_squared) / denominator
    s = TWO * h / denominator
    return c, s, (c + s) / TWO


def owner_orientation(
    half_tangent: Interval,
) -> tuple[
    tuple[Interval, Interval],
    tuple[Interval, Interval],
    Interval,
]:
    """Cover every unoriented owner frame with ``h=tan(theta/2) in [0,1]``."""

    if half_tangent.lo < 0.0 or half_tangent.hi > 1.0:
        raise ValueError("owner half-angle tangent left [0,1]")
    c_lo, _, width_hi_endpoint = _half_angle_components(half_tangent.hi)
    c_hi, s_lo, width_lo_endpoint = _half_angle_components(half_tangent.lo)
    _, s_hi, _ = _half_angle_components(half_tangent.hi)
    c = Interval(c_lo.lo, c_hi.hi)
    s = Interval(s_lo.lo, s_hi.hi)
    lower = min(width_lo_endpoint.lo, width_hi_endpoint.lo)
    upper = max(width_lo_endpoint.hi, width_hi_endpoint.hi)
    critical = SQRT2 - ONE
    if half_tangent.lo <= critical.hi and critical.lo <= half_tangent.hi:
        upper = max(upper, (SQRT2 / TWO).hi)
    return (c, s), (-s, c), Interval(down(lower), up(upper))


def tube_frame(
    sine: Interval,
) -> tuple[
    tuple[Interval, Interval],
    tuple[Interval, Interval],
    Interval,
    Interval,
]:
    """Return the ``L2`` frame and its exact central translation rectangle."""

    cosine = sqrt_interval(ONE - square_interval(sine))
    edge = (TUBE_DEFECT_A / DEFECT_LENGTH, TUBE_T / DEFECT_LENGTH)
    transverse = (-TUBE_T / DEFECT_LENGTH, TUBE_DEFECT_A / DEFECT_LENGTH)
    normal = (
        cosine * edge[0] + sine * transverse[0],
        cosine * edge[1] + sine * transverse[1],
    )
    side = (
        -sine * edge[0] + cosine * transverse[0],
        -sine * edge[1] + cosine * transverse[1],
    )
    x_bound = (DEFECT_LENGTH * cosine - ONE) / TWO
    y_bound = (LONG_DIAGONAL * cosine - ONE) / TWO
    return (
        normal,
        side,
        Interval(0.0, up(max(0.0, x_bound.hi))),
        Interval(0.0, up(max(0.0, y_bound.hi))),
    )


def rectangle_bonus(
    normal_coefficient: Interval,
    side_coefficient: Interval,
    x_bound: Interval,
    y_bound: Interval,
) -> Interval:
    return normal_coefficient.abs() * x_bound + side_coefficient.abs() * y_bound


def _add_two_variable_row(
    rows: list[tuple[Interval, Interval, Interval]],
    alpha: Interval,
    beta: Interval,
    rhs: Interval,
) -> None:
    rows.append((alpha, beta, rhs))


def channel_separator_row(
    rows: list[tuple[Interval, Interval, Interval]],
    terms: ChannelTerms,
    owner_e: tuple[Interval, Interval],
    owner_f: tuple[Interval, Interval],
    axis_name: str,
    sign: int,
) -> None:
    """Eliminate the exact channel triangle from a ``D--Q`` SAT row."""

    if axis_name == "owner_e":
        axis, ev, fv = owner_e, ONE, ZERO
        radius = HALF + (dot(terms.q_e, axis).abs() + dot(terms.q_f, axis).abs()) / TWO
    elif axis_name == "owner_f":
        axis, ev, fv = owner_f, ZERO, ONE
        radius = HALF + (dot(terms.q_e, axis).abs() + dot(terms.q_f, axis).abs()) / TWO
    elif axis_name == "q_e":
        axis = terms.q_e
        ev, fv = dot(owner_e, axis), dot(owner_f, axis)
        radius = HALF + (ev.abs() + fv.abs()) / TWO
    elif axis_name == "q_f":
        axis = terms.q_f
        ev, fv = dot(owner_e, axis), dot(owner_f, axis)
        radius = HALF + (ev.abs() + fv.abs()) / TWO
    else:
        raise ValueError(axis_name)
    w_constant = -terms.qx0 * axis[0] - terms.d0 * axis[1]
    _add_two_variable_row(
        rows,
        sign * ev,
        sign * fv,
        sign * w_constant - radius + channel_bonus(terms, axis, sign),
    )


def tube_separator_row(
    rows: list[tuple[Interval, Interval, Interval]],
    owner_e: tuple[Interval, Interval],
    owner_f: tuple[Interval, Interval],
    tube_sine: Interval,
    reference_minus_midpoint: tuple[Interval, Interval],
    axis_name: str,
    sign: int,
    prefix: str,
) -> None:
    """Eliminate one exact tube rectangle from a ``D--F`` SAT row."""

    normal, side, x_bound, y_bound = tube_frame(tube_sine)
    if axis_name == "d_e":
        axis, ev, fv = owner_e, ONE, ZERO
        nv, sv = dot(normal, axis), dot(side, axis)
        correction = -HALF + nv.abs() * (x_bound - HALF) + sv.abs() * (y_bound - HALF)
    elif axis_name == "d_f":
        axis, ev, fv = owner_f, ZERO, ONE
        nv, sv = dot(normal, axis), dot(side, axis)
        correction = -HALF + nv.abs() * (x_bound - HALF) + sv.abs() * (y_bound - HALF)
    elif axis_name == f"{prefix}_n":
        axis, ev, fv = normal, dot(owner_e, normal), dot(owner_f, normal)
        correction = x_bound - HALF - (ev.abs() + fv.abs()) / TWO
    elif axis_name == f"{prefix}_s":
        axis, ev, fv = side, dot(owner_e, side), dot(owner_f, side)
        correction = y_bound - HALF - (ev.abs() + fv.abs()) / TWO
    else:
        raise ValueError(axis_name)
    sigma = exact(float(sign))
    _add_two_variable_row(
        rows,
        sigma * ev,
        sigma * fv,
        sigma * dot(reference_minus_midpoint, axis) + correction,
    )


def validate_channel_domain() -> dict[str, Any]:
    require_exact_parameters(DELTA_EXACT, CHANNEL_RADIUS_EXACT)
    if not exact_float(DELTA_I.lo) <= DELTA_EXACT <= exact_float(DELTA_I.hi):
        raise ArithmeticError("delta interval misses the exact target")
    if not exact_float(R_RANGE.lo) <= -CHANNEL_RADIUS_EXACT:
        raise ArithmeticError("lower channel radius is not outward")
    if not CHANNEL_RADIUS_EXACT <= exact_float(R_RANGE.hi):
        raise ArithmeticError("upper channel radius is not outward")
    if ETA.lo <= 0.0:
        raise ArithmeticError("target top slack is not positive")
    if exact_float(ETA.hi) >= 4 * DELTA_EXACT:
        raise ArithmeticError("failed to prove eta<4*delta")
    cover_reserve = channel_radius_cover_reserve(
        DELTA_EXACT, CHANNEL_RADIUS_EXACT
    )
    if not bool(cover_reserve > 0):
        raise ArithmeticError("channel radius does not cover every T13 angle")
    radius_square = CHANNEL_RADIUS_EXACT**2
    kappa_lower = (1 - radius_square) / 2
    if kappa_lower <= 0:
        raise ArithmeticError("channel kappa can vanish")
    return {
        "channel_cover_method": "exact monotone angular cost A(r^2)",
        "exact_channel_cover_reserve": float(sp.N(cover_reserve, 18)),
        "channel_reduced_interval": [
            str(-CHANNEL_RADIUS_EXACT),
            str(CHANNEL_RADIUS_EXACT),
        ],
        "delta": str(DELTA_EXACT),
        "eta_interval": [ETA.lo.hex(), ETA.hi.hex()],
        "kappa_lower": float(kappa_lower),
    }


def validate_tube_domain() -> dict[str, Any]:
    if TUBE_DEFECT_A.lo <= 0.0 or TUBE_T.lo <= 0.0:
        raise ArithmeticError("defect vector left the first quadrant")
    if DEFECT_LENGTH.lo <= 1.0:
        raise ArithmeticError("defect length is not greater than one")
    if square_interval(DEFECT_LENGTH).hi >= 2.0:
        raise ArithmeticError("defect length reached sqrt(2)")
    if LONG_DIAGONAL.lo <= DEFECT_LENGTH.hi:
        raise ArithmeticError("long diagonal is not longer than defect")
    if not 0.0 < ZMAX.lo <= ZMAX.hi < 1.0:
        raise ArithmeticError("invalid tube sine interval")
    _, _, x_bound, y_bound = tube_frame(Z_RANGE)
    if x_bound.lo < 0.0 or y_bound.lo < 0.0:
        raise ArithmeticError("tube translation bound became negative")
    if not 0.0 < P13_X.lo <= P13_X.hi < CONTAINER_SIDE.lo:
        raise ArithmeticError("p13 is not horizontally inside")
    if not 0.0 < P13_Y.lo <= P13_Y.hi < CONTAINER_SIDE.lo:
        raise ArithmeticError("p13 is not vertically inside")
    return {
        "container_side_interval": [
            CONTAINER_SIDE.lo.hex(),
            CONTAINER_SIDE.hi.hex(),
        ],
        "defect_length_interval": [
            DEFECT_LENGTH.lo.hex(),
            DEFECT_LENGTH.hi.hex(),
        ],
        "l2_midpoint_offset": [
            L2_MIDPOINT_OFFSET[0].lo.hex(),
            L2_MIDPOINT_OFFSET[1].lo.hex(),
        ],
        "tube_sine_interval": [Z_RANGE.lo.hex(), Z_RANGE.hi.hex()],
    }


def exact_identities() -> dict[str, str]:
    """Symbolically audit all centre charts and support-row signs."""

    root_two, delta = sp.sqrt(2), sp.symbols("delta", real=True)
    t0 = (12 + 2 * root_two) / 17
    u0 = (8 * root_two - 3) / 17
    w = u0 - t0 + delta
    total = sp.sqrt(2 - w**2)
    u, t = (total + w) / 2, (total - w) / 2
    defect_a = 1 - u
    assert sp.simplify(u**2 + t**2 - 1) == 0
    assert sp.simplify(defect_a**2 + t**2 - (2 - 2 * u)) == 0

    p9 = sp.Matrix([u, 2 * t])
    p13 = sp.Matrix([1, 3 * t])
    midpoint_l2 = (p9 + p13) / 2
    assert all(
        sp.simplify(actual - expected) == 0
        for actual, expected in zip(p9 - p13, (-defect_a, -t), strict=True)
    )
    assert all(
        sp.simplify(actual - expected) == 0
        for actual, expected in zip(
            midpoint_l2 - p13,
            (-defect_a / 2, -t / 2),
            strict=True,
        )
    )

    # T13 channel coordinates relative to p13.
    r, p, kappa, eta, angular, tau, zeta, my = sp.symbols(
        "r p kappa eta angular tau zeta my", real=True
    )
    y = eta - angular - tau
    depth = my + eta - tau - p / 2
    d0 = my + angular - p / 2
    assert sp.expand(depth - d0 - y) == 0
    qx = sp.Rational(1, 2) + zeta / 2 - r * (2 * depth * p - 1) / (4 * kappa)
    qx0 = sp.Rational(1, 2) - r * (2 * d0 * p - 1) / (4 * kappa)
    assert sp.simplify(qx - qx0 + r * p * y / (2 * kappa) - zeta / 2) == 0

    c, s = sp.symbols("C S", real=True)
    reflection = sp.diag(1, -1)
    assert reflection * sp.Matrix([c, s]) == sp.Matrix([c, -s])
    assert -(reflection * sp.Matrix([-s, c])) == sp.Matrix([s, c])

    h = sp.symbols("h", real=True)
    c_owner = (1 - h**2) / (1 + h**2)
    s_owner = 2 * h / (1 + h**2)
    assert sp.simplify(c_owner**2 + s_owner**2) == 1
    assert sp.simplify(s_owner / (1 + c_owner) - h) == 0

    # Primary SAT row: -sigma*(c_left-c_right variable part).v is the
    # coefficient of the <= row, with rhs sigma*constant.v-radius.
    sigma, radius = sp.symbols("sigma radius", real=True)
    constant, projected = sp.symbols("constant projected", real=True)
    variable = sp.symbols("variable", real=True)
    sat_gap = sigma * (constant + projected * variable) - radius
    sat_row = sigma * constant - radius + sigma * projected * variable
    assert sp.expand(sat_gap - sat_row) == 0

    # D--F: c_D-c_F=-alpha*e-beta*f-m-x*n-y*s.  After moving owner
    # coordinates to the left, the constant is -sigma*m, i.e. the helper
    # must receive reference-minus-midpoint=-m.
    alpha, beta, ev, fv, m, x, nv, yy, sv = sp.symbols(
        "alpha beta ev fv m x nv yy sv", real=True
    )
    df_gap = sigma * (-alpha * ev - beta * fv - m - x * nv - yy * sv) - radius
    df_rearranged = (
        -sigma * m
        - radius
        - sigma * x * nv
        - sigma * yy * sv
        - sigma * alpha * ev
        - sigma * beta * fv
    )
    assert sp.expand(df_gap - df_rearranged) == 0

    # Q--F: channel_bonus(sign=-sigma) maximises sigma*q_translation,
    # while the symmetric tube rectangle maximises -sigma*f_translation.
    q_translation, f_translation = sp.symbols("q_translation f_translation", real=True)
    assert sp.expand((-sigma) * (-q_translation) - sigma * q_translation) == 0
    assert (
        sp.expand(
            sigma * (q_translation - f_translation)
            - (sigma * q_translation - sigma * f_translation)
        )
        == 0
    )

    return {
        "channel_centre": "cQ-p13=(qx0,d0)+tau*(qx_y,1)+zeta*(1/2,0)",
        "channel_support_sign": (
            "Q-F uses channel_bonus(sign=-sigma) to maximise sigma*(cQ translation).v"
        ),
        "d_f_support_sign": (
            "D-F eliminated row uses p13-midpoint(L2)="
            "((1-u)/2,t/2), the negative of cF-p13"
        ),
        "deformation": "u^2+t^2=1",
        "global_channel_frame": "q_e=(C,-S), q_f=(S,C)",
        "l2_chart": ("cF-p13=(-(1-u)/2,-t/2)+x*n(z)+y*s(z)"),
        "l2_endpoints": "p9-p13=(-(1-u),-t)",
        "owner_centre": "cD-p13=-alpha*e_D-beta*f_D",
        "owner_chart": ("h=tan(theta/2), c=(1-h^2)/(1+h^2), s=2h/(1+h^2), 0<=h<=1"),
        "primary_sat_row": (
            "-sigma*(c_left-c_right variable part).v <= "
            "sigma*(constant difference).v-radius"
        ),
        "triangle_maximum": "h*max(0,cy+abs(cz)/kappa)",
    }


# Local namespaces keep the centre/row code legible while ensuring that the
# target geometry is wholly defined in this module (there is no run-time
# source rewriting or dependency on build/ scratch files).
channel = SimpleNamespace(
    CHANNEL_RADIUS_EXACT=CHANNEL_RADIUS_EXACT,
    CONTAINER_SIDE=CONTAINER_SIDE,
    DELTA_EXACT=DELTA_EXACT,
    HALF=HALF,
    Interval=Interval,
    ONE=ONE,
    P13_X=P13_X,
    P13_Y=P13_Y,
    R_RANGE=R_RANGE,
    TWO=TWO,
    ZERO=ZERO,
    channel_bonus=channel_bonus,
    channel_terms=channel_terms,
    dot=dot,
    exact=exact,
    feasible_channel_sample=feasible_channel_sample,
    midpoint=midpoint,
    up=up,
    validate_domain=validate_channel_domain,
)
tube = SimpleNamespace(
    H_RANGE=H_RANGE,
    RIGHT_OFFSET=L2_MIDPOINT_OFFSET,
    Z_RANGE=Z_RANGE,
    owner_orientation=owner_orientation,
    rectangle_bonus=rectangle_bonus,
    separator_row=tube_separator_row,
    tube_frame=tube_frame,
    validate_domain=validate_tube_domain,
)


def ivec(values=None):
    result = [ZERO for _ in range(NVAR)]
    if values:
        for index, value in values.items():
            result[index] = value if isinstance(value, Interval) else exact(value)
    return result


def add_row(rows, coefficients, rhs):
    if len(coefficients) != NVAR:
        raise AssertionError("wrong coefficient count")
    rows.append(
        tuple(coefficients) + (rhs if isinstance(rhs, Interval) else exact(rhs),)
    )


def scale_vector(vector, scalar):
    return [scalar * value for value in vector]


def vector_dot_matrix(axis, matrix):
    return [axis[0] * column[0] + axis[1] * column[1] for column in matrix]


def frame_halfwidth(frame, coordinate):
    return (frame[0][coordinate].abs() + frame[1][coordinate].abs()) / TWO


@dataclass(frozen=True)
class Centre:
    constant: tuple[Interval, Interval]
    matrix: tuple[tuple[Interval, Interval], ...]
    frame: tuple[tuple[Interval, Interval], tuple[Interval, Interval]]


@dataclass(frozen=True)
class Box:
    r: Interval
    h: Interval
    z: Interval
    depth: int = 0


@dataclass(frozen=True)
class ReplaySummary:
    branches: int
    accepted_leaves: int
    pruned_leaves: int
    binary_splits: int
    visited_nodes: int
    maximum_depth: int
    minimum_margin: float
    transcript_sha256: str
    certificate_sha256: str


def centres_and_bounds(box: Box):
    terms = channel.channel_terms(box.r)
    owner_e, owner_f, owner_halfwidth = tube.owner_orientation(box.h)
    normal, side, x_bound, y_bound = tube.tube_frame(box.z)

    zero2 = (ZERO, ZERO)
    d_matrix = tuple(
        (-owner_e[0], -owner_e[1])
        if index == 0
        else (-owner_f[0], -owner_f[1])
        if index == 1
        else zero2
        for index in range(NVAR)
    )
    q_matrix = tuple(
        (terms.qx_y, ONE) if index == 2 else (HALF, ZERO) if index == 3 else zero2
        for index in range(NVAR)
    )
    f_matrix = tuple(
        normal if index == 4 else side if index == 5 else zero2 for index in range(NVAR)
    )
    centres = (
        Centre(zero2, d_matrix, (owner_e, owner_f)),
        Centre((terms.qx0, terms.d0), q_matrix, (terms.q_e, terms.q_f)),
        Centre(tube.RIGHT_OFFSET, f_matrix, (normal, side)),
    )
    feasible_height = Interval(0.0, channel.up(max(0.0, terms.remaining.hi)))
    zeta_bound = feasible_height / terms.kappa
    variable_bounds = (
        HALF,
        HALF,
        feasible_height,
        zeta_bound,
        x_bound,
        y_bound,
    )
    return terms, owner_halfwidth, centres, variable_bounds


def add_containment(rows, centre: Centre, halfwidths):
    for coordinate in (0, 1):
        constant = (
            channel.P13_X if coordinate == 0 else channel.P13_Y
        ) + centre.constant[coordinate]
        coefficients = [column[coordinate] for column in centre.matrix]
        width = halfwidths[coordinate]
        add_row(rows, scale_vector(coefficients, -ONE), constant - width)
        add_row(
            rows,
            coefficients,
            channel.CONTAINER_SIDE - width - constant,
        )


def add_separation(rows, left: Centre, right: Centre, axis, sign):
    coefficient_matrix = tuple(
        (left_col[0] - right_col[0], left_col[1] - right_col[1])
        for left_col, right_col in zip(left.matrix, right.matrix, strict=True)
    )
    constant = (
        left.constant[0] - right.constant[0],
        left.constant[1] - right.constant[1],
    )
    projected = vector_dot_matrix(axis, coefficient_matrix)
    radius = (
        sum(
            (dot(frame_axis, axis).abs() for frame_axis in (*left.frame, *right.frame)),
            ZERO,
        )
        / TWO
    )
    sigma = exact(float(sign))
    add_row(
        rows,
        scale_vector(projected, -sigma),
        sigma * dot(constant, axis) - radius,
    )


def add_eliminated_separators(rows, terms, centres, box, branch):
    """Add three redundant support-function consequences of the SAT rows.

    These do not relax any pairwise correlation: the original six-variable
    rows remain present.  They merely expose consequences which interval
    replay otherwise rediscovers only after excessive subdivision.
    """

    owner_e, owner_f = centres[0].frame

    # D--Q: eliminate the exact channel triangle, retaining alpha,beta.
    dq_axis, dq_sign = branch[0]
    dq_names = ("owner_e", "owner_f", "q_e", "q_f")
    compact = []
    channel_separator_row(
        compact,
        terms,
        owner_e,
        owner_f,
        dq_names[dq_axis],
        dq_sign,
    )
    alpha, beta, rhs = compact[0]
    add_row(rows, ivec({0: alpha, 1: beta}), rhs)

    # D--F: eliminate the exact tube rectangle, retaining alpha,beta.
    df_axis, df_sign = branch[1]
    df_names = ("d_e", "d_f", "r_n", "r_s")
    compact = []
    tube.separator_row(
        compact,
        owner_e,
        owner_f,
        box.z,
        (-tube.RIGHT_OFFSET[0], -tube.RIGHT_OFFSET[1]),
        df_names[df_axis],
        df_sign,
        "r",
    )
    alpha, beta, rhs = compact[0]
    add_row(rows, ivec({0: alpha, 1: beta}), rhs)

    # Q--F: eliminate both independent translation regions.  The T13
    # triangle support uses channel_bonus with the opposite sign because
    # that helper is written for p13-cQ, whereas this row uses cQ-cF.
    qf_axis_index, qf_sign = branch[2]
    q_square, f_square = centres[1], centres[2]
    axis = (*q_square.frame, *f_square.frame)[qf_axis_index]
    radius = (
        sum(
            (
                dot(frame_axis, axis).abs()
                for frame_axis in (*q_square.frame, *f_square.frame)
            ),
            ZERO,
        )
        / TWO
    )
    normal, side, x_bound, y_bound = tube.tube_frame(box.z)
    tube_support = tube.rectangle_bonus(
        dot(normal, axis), dot(side, axis), x_bound, y_bound
    )
    channel_support = channel.channel_bonus(terms, axis, -qf_sign)
    constant = (
        q_square.constant[0] - f_square.constant[0],
        q_square.constant[1] - f_square.constant[1],
    )
    rhs = (
        exact(float(qf_sign)) * dot(constant, axis)
        - radius
        + channel_support
        + tube_support
    )
    add_row(rows, ivec(), rhs)


def build_rows(box: Box, branch):
    terms, owner_halfwidth, centres, variable_bounds = centres_and_bounds(box)
    if terms.remaining.hi < 0.0:
        return None, terms, variable_bounds
    rows = []

    # The p13 owner coordinate box.
    for index in (0, 1):
        unit = ivec({index: ONE})
        add_row(rows, unit, HALF)
        add_row(rows, scale_vector(unit, -ONE), HALF)

    # Exact channel triangle: 0<=tau<=remaining and |zeta|<=tau/kappa.
    tau = ivec({2: ONE})
    add_row(rows, scale_vector(tau, -ONE), ZERO)
    add_row(rows, tau, terms.remaining)
    for sign in SIGNS:
        add_row(rows, ivec({2: -ONE / terms.kappa, 3: float(sign)}), ZERO)

    # Exact L2 tube translation rectangle.
    for index, bound in ((4, variable_bounds[4]), (5, variable_bounds[5])):
        unit = ivec({index: ONE})
        add_row(rows, unit, bound)
        add_row(rows, scale_vector(unit, -ONE), bound)

    # Container containment for all three squares.
    d_widths = (owner_halfwidth, owner_halfwidth)
    q_widths = tuple(frame_halfwidth(centres[1].frame, i) for i in (0, 1))
    f_widths = tuple(frame_halfwidth(centres[2].frame, i) for i in (0, 1))
    for centre, widths in zip(centres, (d_widths, q_widths, f_widths), strict=True):
        add_containment(rows, centre, widths)

    # All three pairwise disjointness clauses.  A branch chooses one signed
    # separating axis for each pair.
    pairs = ((0, 1), (0, 2), (1, 2))
    for (left_index, right_index), (axis_index, sign) in zip(
        pairs, branch, strict=True
    ):
        left = centres[left_index]
        right = centres[right_index]
        axes = (*left.frame, *right.frame)
        add_separation(rows, left, right, axes[axis_index], sign)

    add_eliminated_separators(rows, terms, centres, box, branch)

    if len(rows) != 30:
        raise AssertionError(f"unexpected row count {len(rows)}")
    return rows, terms, variable_bounds


def sample_box(box: Box):
    return Box(
        exact(channel.feasible_channel_sample(box.r)),
        exact(midpoint(box.h)),
        exact(midpoint(box.z)),
        box.depth,
    )


def discover_weights(box: Box, branch):
    # Optimizer imports are deliberately confined to generation.  Normal
    # certificate replay does not import numpy or scipy.
    import numpy as np
    from scipy.optimize import linprog

    rows, _, _ = build_rows(sample_box(box), branch)
    if rows is None:
        return None
    matrix = np.asarray([[midpoint(value) for value in row[:-1]] for row in rows])
    rhs = np.asarray([midpoint(row[-1]) for row in rows])
    equality = np.vstack((matrix.T, np.ones(len(rows))))
    result = linprog(
        rhs,
        A_eq=equality,
        b_eq=np.asarray([0.0] * NVAR + [1.0]),
        bounds=(0.0, None),
        method="highs",
    )
    if not result.success or result.fun >= -1.0e-12:
        return None
    return [0.0 if value < 1.0e-14 else max(0.0, float(value)) for value in result.x]


def replay_weights(rows, bounds, sparse):
    residuals = [ZERO for _ in range(NVAR)]
    rhs_sum = ZERO
    if not isinstance(sparse, list) or not sparse:
        raise AssertionError("empty Farkas multiplier")
    seen: set[int] = set()
    for entry in sparse:
        if not isinstance(entry, list) or len(entry) != 2:
            raise AssertionError(f"malformed sparse weight: {entry!r}")
        index, encoded = entry
        if not isinstance(index, int) or not 0 <= index < len(rows) or index in seen:
            raise AssertionError(f"invalid sparse row index: {index!r}")
        if not isinstance(encoded, str):
            raise AssertionError("weight is not hexadecimal")
        weight = float.fromhex(encoded)
        if not math.isfinite(weight) or weight <= 0.0 or weight.hex() != encoded:
            raise AssertionError(f"invalid dyadic Farkas weight: {encoded!r}")
        seen.add(index)
        lam = exact(weight)
        for variable in range(NVAR):
            residuals[variable] = residuals[variable] + lam * rows[index][variable]
        rhs_sum = rhs_sum + lam * rows[index][-1]
    support = ZERO
    for residual, bound in zip(residuals, bounds, strict=True):
        support = support + residual.abs() * bound
    defect = rhs_sum + support
    if defect.hi >= 0.0:
        raise AssertionError(f"nonnegative interval Farkas defect: {defect}")
    return -defect.hi


def certify_box(box: Box, branch):
    weights = discover_weights(box, branch)
    if weights is None:
        return None
    sparse = [[index, value.hex()] for index, value in enumerate(weights) if value]
    rows, _, bounds = build_rows(box, branch)
    if rows is None:
        return None
    try:
        margin = replay_weights(rows, bounds, sparse)
    except AssertionError:
        return None
    return margin, sparse


ROOT_RANGES = {
    "r": channel.R_RANGE,
    "h": tube.H_RANGE,
    "z": tube.Z_RANGE,
}


def normalized_width(box: Box, coordinate: str):
    value = getattr(box, coordinate)
    root = ROOT_RANGES[coordinate]
    return (value.hi - value.lo) / (root.hi - root.lo)


def split_box(box: Box, *, force_r=False):
    coordinates = ("r", "h", "z")
    coordinate = (
        "r"
        if force_r
        else max(
            coordinates,
            key=lambda name: (normalized_width(box, name), -coordinates.index(name)),
        )
    )
    value = getattr(box, coordinate)
    split = value.lo / 2.0 + value.hi / 2.0
    if not value.lo < split < value.hi:
        raise AssertionError("failed to split")
    lower_fields = {name: getattr(box, name) for name in coordinates}
    upper_fields = dict(lower_fields)
    lower_fields[coordinate] = Interval(value.lo, split)
    upper_fields[coordinate] = Interval(split, value.hi)
    return (
        coordinate,
        split,
        Box(**lower_fields, depth=box.depth + 1),
        Box(**upper_fields, depth=box.depth + 1),
    )


def force_channel_split(box: Box, terms):
    return (
        terms.remaining.lo < 0.0 <= terms.remaining.hi
        and normalized_width(box, "r") > 2.0**-14
    )


def generate_tree(box: Box, branch, max_depth: int):
    rows, terms, _ = build_rows(box, branch)
    if rows is None:
        return ["prune", terms.remaining.hi.hex()]
    certified = certify_box(box, branch)
    if certified is not None:
        margin, weights = certified
        return ["leaf", margin.hex(), weights]
    if box.depth >= max_depth:
        raise RuntimeError(f"maximum depth at {branch=} {box=}")
    coordinate, split, lower, upper = split_box(
        box, force_r=force_channel_split(box, terms)
    )
    return [
        "split",
        coordinate,
        split.hex(),
        generate_tree(lower, branch, max_depth),
        generate_tree(upper, branch, max_depth),
    ]


def stats(tree, depth=0):
    if tree[0] == "leaf":
        return 1, 1, 0, 0, depth, float.fromhex(tree[1])
    if tree[0] == "prune":
        return 1, 0, 1, 0, depth, math.inf
    left = stats(tree[3], depth + 1)
    right = stats(tree[4], depth + 1)
    return (
        left[0] + right[0] + 1,
        left[1] + right[1],
        left[2] + right[2],
        left[3] + right[3] + 1,
        max(left[4], right[4]),
        min(left[5], right[5]),
    )


def parse_hex(value, label):
    if not isinstance(value, str):
        raise AssertionError(f"{label} is not a string")
    result = float.fromhex(value)
    if not math.isfinite(result) or result.hex() != value:
        raise AssertionError(f"invalid {label}: {value!r}")
    return result


def replay_tree(tree, box: Box, branch, max_depth):
    if not isinstance(tree, list) or not tree:
        raise AssertionError("malformed tree")
    if tree[0] == "prune":
        if len(tree) != 2:
            raise AssertionError("malformed prune")
        rows, terms, _ = build_rows(box, branch)
        stored = parse_hex(tree[1], "prune upper")
        if rows is not None or terms.remaining.hi >= 0.0:
            raise AssertionError("invalid channel prune")
        if stored != terms.remaining.hi:
            raise AssertionError("prune value mismatch")
        return 1, 0, 1, 0, box.depth, math.inf
    if tree[0] == "leaf":
        if len(tree) != 3:
            raise AssertionError("malformed leaf")
        rows, _, bounds = build_rows(box, branch)
        if rows is None:
            raise AssertionError("leaf in infeasible channel box")
        margin = replay_weights(rows, bounds, tree[2])
        stored = parse_hex(tree[1], "leaf margin")
        if stored != margin:
            raise AssertionError("leaf margin mismatch")
        return 1, 1, 0, 0, box.depth, margin
    if tree[0] != "split" or len(tree) != 5 or box.depth >= max_depth:
        raise AssertionError("malformed split")
    _, terms, _ = build_rows(box, branch)
    coordinate, split, lower, upper = split_box(
        box, force_r=force_channel_split(box, terms)
    )
    if tree[1] != coordinate or parse_hex(tree[2], "split") != split:
        raise AssertionError("split policy mismatch")
    left = replay_tree(tree[3], lower, branch, max_depth)
    right = replay_tree(tree[4], upper, branch, max_depth)
    return (
        left[0] + right[0] + 1,
        left[1] + right[1],
        left[2] + right[2],
        left[3] + right[3] + 1,
        max(left[4], right[4]),
        min(left[5], right[5]),
    )


def branches():
    return [
        ((dq, sq), (df, sf), (qf, st))
        for dq in AXIS_INDEXES
        for sq in SIGNS
        for df in AXIS_INDEXES
        for sf in SIGNS
        for qf in AXIS_INDEXES
        for st in SIGNS
    ]


def expected_statement() -> dict[str, Any]:
    return {
        "channel": "closed T13=(p13,p14) channel",
        "channel_radius": str(CHANNEL_RADIUS_EXACT),
        "conclusion": ("no contained packed unit square has p13 in its interior"),
        "container_increment": str(DELTA_EXACT),
        "hypotheses": [
            "a contained L2=(p9,p13)-threaded unit square F",
            "a contained unit square Q in the closed T13 channel",
            "D, Q, and F are pairwise interior-disjoint",
        ],
        "method": (
            "six-variable interval Farkas LP retaining all three pairwise "
            "separating-axis clauses"
        ),
    }


def expected_domain(max_depth: int) -> dict[str, Any]:
    return {
        "branch_count": 512,
        "channel_reduced_interval": [R_RANGE.lo.hex(), R_RANGE.hi.hex()],
        "closed_relaxation": "p13 may lie on the boundary of D",
        "hypotheses_used": [
            "containment of D, Q, and F in the common container",
            "the exact closed T13 channel triangle for Q",
            "the exact L2 threading rectangle for F",
            "one signed SAT clause for each of D-Q, D-F, and Q-F",
        ],
        "maximum_depth": max_depth,
        "not_assumed": [
            "that Q avoids any scaffold point beyond its channel chart",
            "that F avoids any scaffold point beyond its threading chart",
            "any additional scaffold-point exclusion",
        ],
        "owner_half_tangent_interval": [H_RANGE.lo.hex(), H_RANGE.hi.hex()],
        "pairwise_axes": {
            "D-F": ["d_e", "d_f", "f_n", "f_s"],
            "D-Q": ["d_e", "d_f", "q_e", "q_f"],
            "Q-F": ["q_e", "q_f", "f_n", "f_s"],
        },
        "parameter_split_policy": (
            "resolve partial channel feasibility in r down to normalized "
            "width 2^-14; otherwise longest root-normalized width with ties "
            "r before h before z"
        ),
        "primary_row_count": 27,
        "proof_parameters": {
            "channel_radius": str(CHANNEL_RADIUS_EXACT),
            "delta": str(DELTA_EXACT),
            "reuse_policy": "exact equality required",
        },
        "redundant_support_rows": [
            "D-Q channel triangle eliminated, alpha and beta retained",
            (
                "D-F tube rectangle eliminated using "
                "p13-midpoint(L2), alpha and beta retained"
            ),
            "Q-F independent channel and tube translations eliminated",
        ],
        "row_count": 30,
        "tube_sine_interval": [Z_RANGE.lo.hex(), Z_RANGE.hi.hex()],
        "variables": list(VARIABLES),
    }


def summary_from_stats(
    records: list[list[Any]],
    rows: list[tuple[int, int, int, int, int, float]],
) -> dict[str, Any]:
    return {
        "accepted_leaves": sum(row[1] for row in rows),
        "binary_splits": sum(row[3] for row in rows),
        "branch_count": len(records),
        "maximum_depth": max(row[4] for row in rows),
        "minimum_margin": min(row[5] for row in rows).hex(),
        "pruned_leaves": sum(row[2] for row in rows),
        "visited_node_count": sum(row[0] for row in rows),
    }


def transcript_sha256(records: list[list[Any]]) -> str:
    payload = json.dumps(records, separators=(",", ":"), sort_keys=True)
    return hashlib.sha256(payload.encode("ascii")).hexdigest()


def generate_record_batch(
    selected: list[tuple[int, Any]],
    root: Box,
    max_depth: int,
) -> list[list[Any]]:
    """Generate a small branch batch in a disposable optimizer process."""

    if not selected:
        return []
    if not hasattr(os, "fork"):
        return [
            [index, branch, generate_tree(root, branch, max_depth)]
            for index, branch in selected
        ]

    read_fd, write_fd = os.pipe()
    process_id = os.fork()
    if process_id == 0:  # pragma: no cover - checked through parent generation
        os.close(read_fd)
        try:
            payload: dict[str, Any] = {
                "ok": [
                    [index, branch, generate_tree(root, branch, max_depth)]
                    for index, branch in selected
                ]
            }
        except BaseException as error:
            payload = {"error": f"{type(error).__name__}: {error}"}
        data = json.dumps(payload, separators=(",", ":"), sort_keys=True).encode()
        try:
            while data:
                written = os.write(write_fd, data)
                data = data[written:]
        finally:
            os.close(write_fd)
        os._exit(0)

    os.close(write_fd)
    chunks: list[bytes] = []
    while True:
        chunk = os.read(read_fd, 65_536)
        if not chunk:
            break
        chunks.append(chunk)
    os.close(read_fd)
    _, status = os.waitpid(process_id, 0)
    if status != 0:
        raise RuntimeError(f"L2+T13 generation worker exited with status {status}")
    payload = json.loads(b"".join(chunks))
    if "error" in payload:
        raise RuntimeError(str(payload["error"]))
    records = payload["ok"]
    if not isinstance(records, list):
        raise TypeError(type(records))
    return records


def generate_certificate(max_depth: int = DEFAULT_MAX_DEPTH) -> dict[str, Any]:
    domain_audit = {
        "channel": channel.validate_domain(),
        "tube": tube.validate_domain(),
    }
    identities = exact_identities()
    root = Box(channel.R_RANGE, tube.H_RANGE, tube.Z_RANGE)
    indexed_branches = list(enumerate(branches()))
    records: list[list[Any]] = []
    batch_size = 8
    for start in range(0, len(indexed_branches), batch_size):
        records.extend(
            generate_record_batch(
                indexed_branches[start : start + batch_size], root, max_depth
            )
        )
    rows = [stats(record[2]) for record in records]
    return {
        "domain": expected_domain(max_depth),
        "domain_audit": domain_audit,
        "identities": identities,
        "kind": KIND,
        "records": records,
        "statement": expected_statement(),
        "status": "certified",
        "summary": summary_from_stats(records, rows),
        "transcript_sha256": transcript_sha256(records),
    }


def render_certificate(certificate: dict[str, Any]) -> str:
    return json.dumps(certificate, separators=(",", ":"), sort_keys=True) + "\n"


def certificate_sha256(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def replay_certificate(path: Path = DEFAULT_CERTIFICATE) -> ReplaySummary:
    recorded_text = path.read_text(encoding="utf-8")
    certificate = json.loads(recorded_text)
    if recorded_text != render_certificate(certificate):
        raise AssertionError("certificate is not in canonical byte format")
    if certificate.get("kind") != KIND or certificate.get("status") != "certified":
        raise AssertionError("unexpected L2+T13 conditional certificate")
    if certificate.get("statement") != expected_statement():
        raise AssertionError("L2+T13 conditional statement mismatch")
    domain = certificate.get("domain")
    if not isinstance(domain, dict):
        raise AssertionError("missing L2+T13 conditional domain")
    max_depth = domain.get("maximum_depth")
    if not isinstance(max_depth, int) or domain != expected_domain(max_depth):
        raise AssertionError("L2+T13 conditional domain mismatch")
    expected_audit = {
        "channel": channel.validate_domain(),
        "tube": tube.validate_domain(),
    }
    if certificate.get("domain_audit") != expected_audit:
        raise AssertionError("L2+T13 conditional domain audit mismatch")
    if certificate.get("identities") != exact_identities():
        raise AssertionError("L2+T13 conditional identity audit mismatch")

    expected_branches = branches()
    records = certificate.get("records")
    if not isinstance(records, list) or len(records) != len(expected_branches):
        raise AssertionError("incomplete L2+T13 conditional branch list")
    root = Box(channel.R_RANGE, tube.H_RANGE, tube.Z_RANGE)
    rows = []
    for index, (record, branch) in enumerate(
        zip(records, expected_branches, strict=True)
    ):
        if not isinstance(record, list) or len(record) != 3:
            raise AssertionError("malformed L2+T13 conditional branch record")
        stored_index, stored_branch, tree = record
        if not isinstance(stored_branch, list):
            raise AssertionError("malformed stored branch")
        normalized_branch = tuple(tuple(pair) for pair in stored_branch)
        if stored_index != index or normalized_branch != branch:
            raise AssertionError("L2+T13 conditional branch order mismatch")
        rows.append(replay_tree(tree, root, branch, max_depth))

    summary = summary_from_stats(records, rows)
    if certificate.get("summary") != summary:
        raise AssertionError("L2+T13 conditional summary mismatch")
    transcript = transcript_sha256(records)
    if certificate.get("transcript_sha256") != transcript:
        raise AssertionError("L2+T13 conditional transcript mismatch")
    return ReplaySummary(
        branches=len(records),
        accepted_leaves=summary["accepted_leaves"],
        pruned_leaves=summary["pruned_leaves"],
        binary_splits=summary["binary_splits"],
        visited_nodes=summary["visited_node_count"],
        maximum_depth=summary["maximum_depth"],
        minimum_margin=float.fromhex(summary["minimum_margin"]),
        transcript_sha256=transcript,
        certificate_sha256=certificate_sha256(recorded_text),
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", type=Path, default=DEFAULT_CERTIFICATE)
    parser.add_argument("--generate", action="store_true")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--max-depth", type=int, default=DEFAULT_MAX_DEPTH)
    args = parser.parse_args()
    if args.generate:
        output = args.output or args.certificate
        text = render_certificate(generate_certificate(args.max_depth))
        output.parent.mkdir(parents=True, exist_ok=True)
        output.write_text(text, encoding="utf-8", newline="\n")
        print(f"wrote {output} sha256={certificate_sha256(text)}")
        return
    if args.output is not None:
        parser.error("--output is only valid with --generate")
    summary = replay_certificate(args.certificate)
    print(
        "correlated Green L2+T13 p13-unused certificate: PASS "
        f"delta={DELTA_EXACT} radius={CHANNEL_RADIUS_EXACT} "
        f"branches={summary.branches} leaves={summary.accepted_leaves} "
        f"prunes={summary.pruned_leaves} splits={summary.binary_splits} "
        f"depth={summary.maximum_depth} "
        f"minimum_margin={summary.minimum_margin:.12g} "
        f"transcript={summary.transcript_sha256} "
        f"sha256={summary.certificate_sha256}"
    )


if __name__ == "__main__":
    main()
