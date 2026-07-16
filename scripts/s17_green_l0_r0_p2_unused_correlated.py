#!/usr/bin/env python3
"""Certify both outer two-tube exclusions at ``delta=481/250000``.

Let ``F_R`` be an empty unit square threaded by ``R0=(p2,p6)`` and
``F_L`` an empty unit square threaded by ``L0=(p1,p5)``.  This checker proves
that no contained unit square ``D`` whose interior contains ``p2`` can be
interior-disjoint from both ``F_R`` and ``F_L``.  It simultaneously proves
the half-turned assertion for ``L2=(p9,p13)``, ``R2=(p10,p14)``, and a
``p13``-owner.

The deformation is not centrally symmetric: after the half-turn, ``p13``
lands at bottom-wall distance ``MY+eta``, rather than ``MY``.  The certified
LP is therefore pinned to this larger, correct reference ordinate and uses
the corresponding upper-wall distance ``L-MY-eta``.  The top assertion is
direct.  For the bottom assertion, translate the entire auxiliary local
configuration upward by ``eta``: the owner, both (uncontained) tube squares,
the reference point, and both defect segments.  All relative offsets,
disjointness, and threading are unchanged.  The translated endpoint pairs
need not belong to the physical scaffold because the certified LP is purely
local.  The owner remains contained because its top is at most
``MY+eta+sqrt(2)<L``.

Each threaded square has the exact central centre chart

    c_F = m + x*n(z) + y*s(z),
    |x| <= (d*sqrt(1-z^2)-1)/2,
    |y| <= (D*sqrt(1-z^2)-1)/2.

For either ``D--F`` separating-axis row, the two centre coordinates of that
tube occur nowhere else.  They are therefore eliminated exactly by the
rectangle support ``abs(n.v)*X + abs(s.v)*Y``.  Every pair of signed SAT axes
then gives a ten-row linear system in only the two ``p2`` owner coordinates.
There are ``(4*2)^2=64`` such branches.  Generation uses SciPy only to propose
sparse Farkas multipliers; normal replay verifies the dyadic multipliers with
outward-rounded binary64 intervals and imports no optimizer.

The relaxation deliberately assumes neither containment of either threaded
square nor disjointness of the two threaded squares.  This is a local proof
certificate, not an atlas bound source.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
from dataclasses import dataclass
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


KIND = "s17_green_l0_r0_p2_unused_correlated_farkas_v3"
ROOT = Path(__file__).resolve().parents[1]
DEFAULT_CERTIFICATE = (
    ROOT
    / "doc"
    / "certificates"
    / "s17-green-l0-r0-p2-unused-correlated.cert.json"
)
DELTA_EXACT = Fraction(481, 250_000)
DEFAULT_MAX_DEPTH = 24
RIGHT_AXES = ("d_e", "d_f", "r_n", "r_s")
LEFT_AXES = ("d_e", "d_f", "l_n", "l_s")
SPLIT_COORDINATES = ("h", "r", "z")
ROW_COUNT = 10


def lower_float(value: Fraction) -> float:
    result = float(value)
    while exact_float(result) > value:
        result = down(result)
    return result


def upper_float(value: Fraction) -> float:
    result = float(value)
    while exact_float(result) < value:
        result = up(result)
    return result


def rational_interval(value: Fraction) -> Interval:
    return Interval(lower_float(value), upper_float(value))


def exact(value: float) -> Interval:
    return Interval(value, value)


ZERO = exact(0.0)
HALF = exact(0.5)
ONE = exact(1.0)
TWO = exact(2.0)
FOUR = exact(4.0)
DELTA_I = rational_interval(DELTA_EXACT)


def midpoint(value: Interval) -> float:
    return value.lo / 2.0 + value.hi / 2.0


def dot(
    first: tuple[Interval, Interval], second: tuple[Interval, Interval]
) -> Interval:
    return first[0] * second[0] + first[1] * second[1]


def _half_angle_components(value: float) -> tuple[Interval, Interval, Interval]:
    """Evaluate ``cos(theta),sin(theta),halfwidth`` at ``tan(theta/2)``."""

    h = exact(value)
    h_squared = square_interval(h)
    denominator = ONE + h_squared
    c = (ONE - h_squared) / denominator
    s = TWO * h / denominator
    halfwidth = (c + s) / TWO
    return c, s, halfwidth


def owner_orientation(
    half_tangent: Interval,
) -> tuple[
    tuple[Interval, Interval],
    tuple[Interval, Interval],
    Interval,
]:
    """Return the owner frame in the regular chart ``h=tan(theta/2)``.

    On ``0<=h<=1``, ``c`` decreases and ``s`` increases.  The axis-aligned
    halfwidth ``(c+s)/2`` increases to ``1/sqrt(2)`` at ``sqrt(2)-1`` and
    then decreases.  Endpoint evaluation therefore avoids both dependency
    loss and the singular endpoints of the reduced-orientation chart.
    """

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
    halfwidth = Interval(down(lower), up(upper))
    return (c, s), (-s, c), halfwidth


def add_row(
    rows: list[tuple[Interval, Interval, Interval]],
    alpha: Interval | float,
    beta: Interval | float,
    rhs: Interval | float,
) -> None:
    rows.append(
        (
            alpha if isinstance(alpha, Interval) else exact(float(alpha)),
            beta if isinstance(beta, Interval) else exact(float(beta)),
            rhs if isinstance(rhs, Interval) else exact(float(rhs)),
        )
    )


T0 = (12.0 + 2.0 * SQRT2) / 17.0
U0 = (8.0 * SQRT2 - 3.0) / 17.0
W = U0 - T0 + DELTA_I
TOTAL = sqrt_interval(TWO - square_interval(W))
U = (TOTAL + W) / TWO
T = (TOTAL - W) / TWO
DEFECT_A = ONE - U
DEFECT_LENGTH = sqrt_interval(
    square_interval(DEFECT_A) + square_interval(T)
)
LONG_DIAGONAL = sqrt_interval(FOUR - square_interval(DEFECT_LENGTH))
ZMAX = sqrt_interval(square_interval(DEFECT_LENGTH) - ONE) / DEFECT_LENGTH
Z_RANGE = Interval(-ZMAX.hi, ZMAX.hi)
H_RANGE = Interval(0.0, 1.0)
LAMBDA = (40.0 * SQRT2 + 19.0) / 17.0
CONTAINER_SIDE = LAMBDA + DELTA_I
MX = SQRT2 - T / TWO
MY = SQRT2 - HALF
P2_X = MX + U + ONE
ETA = CONTAINER_SIDE - (2.0 * SQRT2 - ONE + 3.0 * T)
REFERENCE_Y = MY + ETA
BOTTOM_TRANSFER_TOP_CLEARANCE = CONTAINER_SIDE - (
    REFERENCE_Y + SQRT2
)
RIGHT_OFFSET = (-DEFECT_A / TWO, -T / TWO)
LEFT_OFFSET = (ONE - DEFECT_A / TWO, -T / TWO)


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
    binary_splits: int
    visited_nodes: int
    maximum_depth: int
    minimum_margin: float
    transcript_sha256: str
    certificate_sha256: str


def tube_frame(
    sine: Interval,
) -> tuple[
    tuple[Interval, Interval],
    tuple[Interval, Interval],
    Interval,
    Interval,
]:
    """Return the common L0/R0 frame and exact central translation box."""

    cosine = sqrt_interval(ONE - square_interval(sine))
    edge = (DEFECT_A / DEFECT_LENGTH, T / DEFECT_LENGTH)
    transverse = (-T / DEFECT_LENGTH, DEFECT_A / DEFECT_LENGTH)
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
    # The exact bounds are nonnegative on |sine|<=ZMAX.  Remove only a
    # negative rounding tail, while retaining the outward upper endpoints.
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
    return (
        normal_coefficient.abs() * x_bound
        + side_coefficient.abs() * y_bound
    )


def exact_identities() -> dict[str, str]:
    """Symbolically audit the scaffold, tube chart, and elimination signs."""

    root_two, delta = sp.sqrt(2), sp.symbols("delta", real=True)
    t0 = (12 + 2 * root_two) / 17
    u0 = (8 * root_two - 3) / 17
    w = u0 - t0 + delta
    total = sp.sqrt(2 - w**2)
    u, t = (total + w) / 2, (total - w) / 2
    defect_a = 1 - u
    assert sp.simplify(u**2 + t**2 - 1) == 0
    assert sp.simplify(defect_a**2 + t**2 - (2 - 2 * u)) == 0

    p1 = sp.Matrix([u, 0])
    p2 = sp.Matrix([u + 1, 0])
    p5 = sp.Matrix([1, t])
    p6 = sp.Matrix([2, t])
    midpoint_l = (p1 + p5) / 2
    midpoint_r = (p2 + p6) / 2
    for actual, expected in zip(
        p2 - midpoint_l,
        (1 - defect_a / 2, -t / 2),
        strict=True,
    ):
        assert sp.simplify(actual - expected) == 0
    for actual, expected in zip(
        p2 - midpoint_r,
        (-defect_a / 2, -t / 2),
        strict=True,
    ):
        assert sp.simplify(actual - expected) == 0

    ell = (40 * root_two + 19) / 17 + delta
    mx = root_two - t / 2
    my = root_two - sp.Rational(1, 2)
    eta = sp.simplify(ell - (my + 3 * t) - my)
    row_offsets = ((0, u, u + 1, u + 2), (0, 1, 2, u + 2))
    scaffold = tuple(
        sp.Matrix([mx + offset, my + row * t])
        for row in range(4)
        for offset in row_offsets[row % 2]
    )
    vertical_shift = sp.Matrix([0, eta])
    for source, target in ((9, 6), (13, 2), (10, 5), (14, 1)):
        half_turn = sp.Matrix(
            [ell - scaffold[source][0], ell - scaffold[source][1]]
        )
        assert all(
            sp.simplify(actual - expected) == 0
            for actual, expected in zip(
                half_turn,
                scaffold[target] + vertical_shift,
                strict=True,
            )
        )

    h = sp.symbols("h", real=True)
    denominator = 1 + h**2
    c_owner = (1 - h**2) / denominator
    s_owner = 2 * h / denominator
    assert sp.simplify(c_owner**2 + s_owner**2) == 1
    assert sp.simplify(s_owner / (1 + c_owner) - h) == 0

    a, b, ev, fv, nv, sv, radius, sigma = sp.symbols(
        "alpha beta ev fv nv sv radius sigma", real=True
    )
    x, y, wv = sp.symbols("x y wv", real=True)
    signed_gap = sigma * (wv - a * ev - b * fv - x * nv - y * sv)
    row_difference = (
        sigma * wv
        - radius
        - sigma * x * nv
        - sigma * y * sv
        - sigma * a * ev
        - sigma * b * fv
    )
    assert sp.expand(signed_gap - radius - row_difference) == 0

    nv_abs, sv_abs, xb, yb = sp.symbols(
        "nv_abs sv_abs X Y", positive=True
    )
    for nv_sign in (-1, 1):
        for sv_sign in (-1, 1):
            selected = nv_abs * xb + sv_abs * yb
            nv_value, sv_value = nv_sign * nv_abs, sv_sign * sv_abs
            for x_sign in (-1, 1):
                for y_sign in (-1, 1):
                    vertex = (
                        nv_value * x_sign * xb + sv_value * y_sign * yb
                    )
                    assert sp.expand(selected - vertex).is_nonnegative is True

    q, z = sp.symbols("q z", positive=True)
    ex, ey = sp.symbols("ex ey", real=True)
    edge = sp.Matrix([ex, ey])
    transverse = sp.Matrix([-ey, ex])
    normal = q * edge + z * transverse
    side = -z * edge + q * transverse

    def reduce_frame(expression: sp.Expr) -> sp.Expr:
        return sp.simplify(
            sp.factor(expression)
            .subs(q**2 + z**2, 1)
            .subs(ex**2 + ey**2, 1)
        )

    assert reduce_frame(normal.dot(side)) == 0
    assert reduce_frame(normal.dot(normal)) == 1
    assert reduce_frame(side.dot(side)) == 1

    return {
        "deformation": "u^2+t^2=1",
        "defect_identity": "(1-u)^2+t^2=2-2u",
        "tube_frame": "n=q*e+z*e_perp, s=-z*e+q*e_perp, q^2+z^2=1",
        "owner_chart": (
            "h=tan(theta/2), c=(1-h^2)/(1+h^2), "
            "s=2h/(1+h^2), 0<=h<=1"
        ),
        "right_offset": "p2-midpoint(R0)=(-(1-u)/2,-t/2)",
        "left_offset": "p2-midpoint(L0)=(1-(1-u)/2,-t/2)",
        "half_turn_endpoints": (
            "H(p9,p13,p10,p14)=(p6,p2,p5,p1)+(0,eta)"
        ),
        "bottom_transfer": (
            "translate the entire auxiliary local configuration, including "
            "reference point and defect segments, upward by eta; "
            "top(D+eta)<=MY+eta+sqrt(2)<L"
        ),
        "rectangle_elimination": "abs(n.v)*X+abs(s.v)*Y",
        "separator_row": (
            "sigma*(alpha*d_e.v+beta*d_f.v) <= "
            "sigma*(p2-midpoint).v-radius+rectangle_support"
        ),
    }


def validate_domain() -> dict[str, Any]:
    """Check the fixed target and all prerequisites of the central tube chart."""

    if not exact_float(DELTA_I.lo) <= DELTA_EXACT <= exact_float(DELTA_I.hi):
        raise ArithmeticError("delta interval misses the exact target")
    if DEFECT_A.lo <= 0.0 or T.lo <= 0.0:
        raise ArithmeticError("defect vector left the first quadrant")
    if DEFECT_LENGTH.lo <= 1.0:
        raise ArithmeticError("defect length is not greater than one")
    if square_interval(DEFECT_LENGTH).hi >= 2.0:
        raise ArithmeticError("defect length reached sqrt(2)")
    if LONG_DIAGONAL.lo <= DEFECT_LENGTH.hi:
        raise ArithmeticError("long diagonal is not longer than defect")
    if not 0.0 < ZMAX.lo <= ZMAX.hi < 1.0:
        raise ArithmeticError("invalid tube sine interval")
    _, _, root_x, root_y = tube_frame(Z_RANGE)
    if root_x.lo < 0.0 or root_y.lo < 0.0:
        raise ArithmeticError("tube rectangle bound became negative")
    if ETA.lo <= 0.0:
        raise ArithmeticError("top-row displacement is not positive")
    if P2_X.lo <= 0.0 or P2_X.hi >= CONTAINER_SIDE.lo:
        raise ArithmeticError("reference point is not horizontally inside")
    if REFERENCE_Y.lo <= 0.0 or REFERENCE_Y.hi >= CONTAINER_SIDE.lo:
        raise ArithmeticError("reference point is not vertically inside")
    if BOTTOM_TRANSFER_TOP_CLEARANCE.lo <= 0.0:
        raise ArithmeticError("bottom-to-reference translation can hit top wall")
    return {
        "delta": str(DELTA_EXACT),
        "container_side_interval": [
            CONTAINER_SIDE.lo.hex(),
            CONTAINER_SIDE.hi.hex(),
        ],
        "defect_length_interval": [
            DEFECT_LENGTH.lo.hex(),
            DEFECT_LENGTH.hi.hex(),
        ],
        "long_diagonal_interval": [
            LONG_DIAGONAL.lo.hex(),
            LONG_DIAGONAL.hi.hex(),
        ],
        "tube_sine_interval": [Z_RANGE.lo.hex(), Z_RANGE.hi.hex()],
        "eta_interval": [ETA.lo.hex(), ETA.hi.hex()],
        "reference_point_interval": [
            [P2_X.lo.hex(), P2_X.hi.hex()],
            [REFERENCE_Y.lo.hex(), REFERENCE_Y.hi.hex()],
        ],
        "bottom_transfer_top_clearance_interval": [
            BOTTOM_TRANSFER_TOP_CLEARANCE.lo.hex(),
            BOTTOM_TRANSFER_TOP_CLEARANCE.hi.hex(),
        ],
    }


def separator_row(
    rows: list[tuple[Interval, Interval, Interval]],
    owner_e: tuple[Interval, Interval],
    owner_f: tuple[Interval, Interval],
    tube_sine: Interval,
    offset: tuple[Interval, Interval],
    axis_name: str,
    sign: int,
    prefix: str,
) -> None:
    normal, side, x_bound, y_bound = tube_frame(tube_sine)
    # Keep each projection correlated between the SAT support radius and the
    # translation support.  For an owner axis, for example,
    #
    #   -radius + bonus
    #     = -1/2 + |n.v|*(X-1/2) + |s.v|*(Y-1/2).
    #
    # Expanding these as separate interval expressions is sound but loses the
    # decisive orientation correlation.
    if axis_name == "d_e":
        axis, ev, fv = owner_e, ONE, ZERO
        nv, sv = dot(normal, axis), dot(side, axis)
        correction = (
            -HALF
            + nv.abs() * (x_bound - HALF)
            + sv.abs() * (y_bound - HALF)
        )
    elif axis_name == "d_f":
        axis, ev, fv = owner_f, ZERO, ONE
        nv, sv = dot(normal, axis), dot(side, axis)
        correction = (
            -HALF
            + nv.abs() * (x_bound - HALF)
            + sv.abs() * (y_bound - HALF)
        )
    elif axis_name == f"{prefix}_n":
        axis, nv, sv = normal, ONE, ZERO
        ev, fv = dot(owner_e, axis), dot(owner_f, axis)
        correction = (
            x_bound - HALF - (ev.abs() + fv.abs()) / TWO
        )
    elif axis_name == f"{prefix}_s":
        axis, nv, sv = side, ZERO, ONE
        ev, fv = dot(owner_e, axis), dot(owner_f, axis)
        correction = (
            y_bound - HALF - (ev.abs() + fv.abs()) / TWO
        )
    else:
        raise ValueError(axis_name)
    sigma = exact(float(sign))
    add_row(
        rows,
        sigma * ev,
        sigma * fv,
        sigma * dot(offset, axis) + correction,
    )


def build_rows(
    right_sine: Interval,
    owner_half_tangent: Interval,
    left_sine: Interval,
    right_axis: str,
    right_sign: int,
    left_axis: str,
    left_sign: int,
) -> list[tuple[Interval, Interval, Interval]]:
    """Build one translated-tube-eliminated two-coordinate feasibility LP."""

    owner_e, owner_f, halfwidth = owner_orientation(owner_half_tangent)
    c, s = owner_e
    rows: list[tuple[Interval, Interval, Interval]] = []

    # Write centre(D)=p-alpha*d_e-beta*d_f at the common reference point
    # p=(P2_X,MY+eta).  This is directly the half-turn image of p13.  The
    # closed owner box enlarges the desired interior-containment hypothesis.
    add_row(rows, ONE, ZERO, HALF)
    add_row(rows, -ONE, ZERO, HALF)
    add_row(rows, ZERO, ONE, HALF)
    add_row(rows, ZERO, -ONE, HALF)

    # Containment of D.  Its axis-aligned halfwidth is (c+s)/2.
    add_row(rows, c, -s, P2_X - halfwidth)
    add_row(rows, -c, s, CONTAINER_SIDE - halfwidth - P2_X)
    add_row(rows, s, c, REFERENCE_Y - halfwidth)
    add_row(rows, -s, -c, CONTAINER_SIDE - halfwidth - REFERENCE_Y)

    separator_row(
        rows,
        owner_e,
        owner_f,
        right_sine,
        RIGHT_OFFSET,
        right_axis,
        right_sign,
        "r",
    )
    separator_row(
        rows,
        owner_e,
        owner_f,
        left_sine,
        LEFT_OFFSET,
        left_axis,
        left_sign,
        "l",
    )
    if len(rows) != ROW_COUNT:
        raise AssertionError(f"unexpected row count: {len(rows)}")
    return rows


def discover_weights(
    r_mid: float,
    h_mid: float,
    z_mid: float,
    branch: tuple[str, int, str, int],
) -> list[float] | None:
    try:
        import numpy as np
        from scipy.optimize import linprog
    except ImportError as error:  # pragma: no cover
        raise RuntimeError("certificate generation requires numpy and scipy") from error

    rows = build_rows(exact(r_mid), exact(h_mid), exact(z_mid), *branch)
    matrix = np.asarray([[midpoint(a), midpoint(b)] for a, b, _ in rows])
    rhs = np.asarray([midpoint(value) for _, _, value in rows])
    equality = np.vstack((matrix.T, np.ones(len(rows))))
    result = linprog(
        rhs,
        A_eq=equality,
        b_eq=np.asarray((0.0, 0.0, 1.0)),
        bounds=(0.0, None),
        method="highs",
    )
    if not result.success or result.fun >= -1.0e-12:
        return None
    weights = [max(float(value), 0.0) for value in result.x]
    return [0.0 if value < 1.0e-14 else value for value in weights]


def replay_weights(
    rows: list[tuple[Interval, Interval, Interval]],
    sparse_weights: list[list[Any]],
) -> float:
    residual_alpha = ZERO
    residual_beta = ZERO
    rhs_sum = ZERO
    seen: set[int] = set()
    for entry in sparse_weights:
        if not isinstance(entry, list) or len(entry) != 2:
            raise AssertionError(f"malformed sparse weight: {entry!r}")
        index, encoded = entry
        if (
            not isinstance(index, int)
            or not 0 <= index < len(rows)
            or index in seen
        ):
            raise AssertionError(f"invalid sparse row index: {index!r}")
        if not isinstance(encoded, str):
            raise AssertionError("weight is not hexadecimal")
        weight = float.fromhex(encoded)
        if (
            not math.isfinite(weight)
            or weight <= 0.0
            or weight.hex() != encoded
        ):
            raise AssertionError(f"invalid dyadic Farkas weight: {encoded!r}")
        seen.add(index)
        lam = exact(weight)
        alpha, beta, rhs = rows[index]
        residual_alpha = residual_alpha + lam * alpha
        residual_beta = residual_beta + lam * beta
        rhs_sum = rhs_sum + lam * rhs
    if not seen:
        raise AssertionError("empty Farkas multiplier")
    defect = rhs_sum + (residual_alpha.abs() + residual_beta.abs()) / TWO
    if defect.hi >= 0.0:
        raise AssertionError(f"nonnegative interval Farkas defect: {defect}")
    return -defect.hi


def certify_box(
    box: Box, branch: tuple[str, int, str, int]
) -> tuple[float, list[list[Any]]] | None:
    weights = discover_weights(
        midpoint(box.r), midpoint(box.h), midpoint(box.z), branch
    )
    if weights is None:
        return None
    sparse = [
        [index, value.hex()]
        for index, value in enumerate(weights)
        if value
    ]
    try:
        margin = replay_weights(
            build_rows(box.r, box.h, box.z, *branch), sparse
        )
    except AssertionError:
        return None
    return margin, sparse


def normalized_width(box: Box, coordinate: str) -> float:
    value = getattr(box, coordinate)
    root = H_RANGE if coordinate == "h" else Z_RANGE
    return (value.hi - value.lo) / (root.hi - root.lo)


def split_box(box: Box) -> tuple[str, float, Box, Box]:
    coordinate = max(
        SPLIT_COORDINATES,
        key=lambda name: (
            normalized_width(box, name),
            -SPLIT_COORDINATES.index(name),
        ),
    )
    value = getattr(box, coordinate)
    split = value.lo / 2.0 + value.hi / 2.0
    if not value.lo < split < value.hi:
        raise ArithmeticError("parameter bisection did not shrink")
    lower_value = Interval(value.lo, split)
    upper_value = Interval(split, value.hi)
    lower_fields = {"r": box.r, "h": box.h, "z": box.z}
    upper_fields = dict(lower_fields)
    lower_fields[coordinate] = lower_value
    upper_fields[coordinate] = upper_value
    return (
        coordinate,
        split,
        Box(**lower_fields, depth=box.depth + 1),
        Box(**upper_fields, depth=box.depth + 1),
    )


def generate_tree(
    box: Box,
    branch: tuple[str, int, str, int],
    max_depth: int,
) -> list[Any]:
    certified = certify_box(box, branch)
    if certified is not None:
        margin, sparse = certified
        return ["leaf", margin.hex(), sparse]
    if box.depth >= max_depth:
        raise AssertionError(
            "two-tube generation reached maximum depth: "
            f"{branch, box}"
        )
    coordinate, split, lower, upper = split_box(box)
    return [
        "split",
        coordinate,
        split.hex(),
        generate_tree(lower, branch, max_depth),
        generate_tree(upper, branch, max_depth),
    ]


def tree_statistics(
    tree: list[Any], depth: int = 0
) -> tuple[int, int, int, int, float]:
    if tree[0] == "leaf":
        return 1, 1, 0, depth, float.fromhex(tree[1])
    left = tree_statistics(tree[3], depth + 1)
    right = tree_statistics(tree[4], depth + 1)
    return (
        left[0] + right[0] + 1,
        left[1] + right[1],
        left[2] + right[2] + 1,
        max(left[3], right[3]),
        min(left[4], right[4]),
    )


def transcript_sha256(branches: list[list[Any]]) -> str:
    payload = json.dumps(branches, separators=(",", ":"), sort_keys=True)
    return hashlib.sha256(payload.encode("ascii")).hexdigest()


def expected_statement() -> dict[str, Any]:
    return {
        "container_increment": str(DELTA_EXACT),
        "bottom_tubes": ["L0=(p1,p5)", "R0=(p2,p6)"],
        "top_tubes": ["L2=(p9,p13)", "R2=(p10,p14)"],
        "conclusions": [
            "L0 and R0 threaded implies p2 unused",
            "L2 and R2 threaded implies p13 unused",
        ],
        "certified_reference_ordinate": "MY+eta",
        "method": (
            "each exact tube translation rectangle eliminated in its own "
            "separation row before owner Farkas LP; top is direct and "
            "bottom transfers the entire auxiliary local configuration "
            "upward by eta"
        ),
    }


def expected_domain(max_depth: int) -> dict[str, Any]:
    return {
        "branch_count": len(RIGHT_AXES) * 2 * len(LEFT_AXES) * 2,
        "right_axes": list(RIGHT_AXES),
        "left_axes": list(LEFT_AXES),
        "row_count": ROW_COUNT,
        "maximum_depth": max_depth,
        "tube_sine_interval": [Z_RANGE.lo.hex(), Z_RANGE.hi.hex()],
        "owner_half_angle_tangent_interval": [
            H_RANGE.lo.hex(),
            H_RANGE.hi.hex(),
        ],
        "owner_coordinate_box": [(-0.5).hex(), (0.5).hex()],
        "closed_relaxation": "reference point may lie on owner boundary",
        "tube_translation_elimination": "abs(n.v)*X(z)+abs(s.v)*Y(z)",
        "separation": "one of four SAT axes with either sign for each tube",
        "dropped_conditions": [
            "containment of R0 tube square",
            "containment of L0 tube square",
            "interior-disjointness of the two tube squares",
            "all extra scaffold-point exclusions",
        ],
        "retained_condition": "containment of the reference-owner square",
        "reference_ordinate": "MY+eta with upper distance L-MY-eta",
        "bottom_transfer": (
            "translate owner, both tube squares, reference point, and both "
            "defect segments upward by eta; tube containment is dropped and "
            "owner top stays below L"
        ),
        "split_coordinates": list(SPLIT_COORDINATES),
        "parameter_split_policy": (
            "longest root-normalized width with ties h before r before z"
        ),
    }


def summary_from_stats(
    branches: list[list[Any]],
    stats: list[tuple[int, int, int, int, float]],
) -> dict[str, Any]:
    return {
        "accepted_leaves": sum(row[1] for row in stats),
        "binary_splits": sum(row[2] for row in stats),
        "branch_count": len(branches),
        "maximum_depth": max(row[3] for row in stats),
        "minimum_margin": min(row[4] for row in stats).hex(),
        "visited_node_count": sum(row[0] for row in stats),
    }


def root_box() -> Box:
    return Box(Z_RANGE, H_RANGE, Z_RANGE)


def generate_certificate(max_depth: int = DEFAULT_MAX_DEPTH) -> dict[str, Any]:
    audit = validate_domain()
    identities = exact_identities()
    branches: list[list[Any]] = []
    root = root_box()
    for right_axis in RIGHT_AXES:
        for right_sign in (-1, 1):
            for left_axis in LEFT_AXES:
                for left_sign in (-1, 1):
                    branch = (
                        right_axis,
                        right_sign,
                        left_axis,
                        left_sign,
                    )
                    branches.append(
                        [*branch, generate_tree(root, branch, max_depth)]
                    )
    stats = [tree_statistics(row[4]) for row in branches]
    return {
        "branches": branches,
        "domain": expected_domain(max_depth),
        "domain_audit": audit,
        "identities": identities,
        "kind": KIND,
        "statement": expected_statement(),
        "status": "certified",
        "summary": summary_from_stats(branches, stats),
        "transcript_sha256": transcript_sha256(branches),
    }


def render_certificate(certificate: dict[str, Any]) -> str:
    return json.dumps(certificate, separators=(",", ":"), sort_keys=True) + "\n"


def certificate_sha256(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def parse_hex(value: Any, label: str) -> float:
    if not isinstance(value, str):
        raise AssertionError(f"{label} is not a string")
    result = float.fromhex(value)
    if not math.isfinite(result) or result.hex() != value:
        raise AssertionError(f"invalid {label}: {value!r}")
    return result


def replay_tree(
    tree: Any,
    box: Box,
    branch: tuple[str, int, str, int],
    max_depth: int,
) -> tuple[int, int, int, int, float]:
    if not isinstance(tree, list) or not tree:
        raise AssertionError("malformed two-tube tree")
    if tree[0] == "leaf":
        if len(tree) != 3:
            raise AssertionError("malformed leaf")
        margin = replay_weights(
            build_rows(box.r, box.h, box.z, *branch), tree[2]
        )
        stored = parse_hex(tree[1], "leaf margin")
        if margin != stored:
            raise AssertionError("stored leaf margin mismatch")
        return 1, 1, 0, box.depth, margin
    if tree[0] != "split" or len(tree) != 5 or box.depth >= max_depth:
        raise AssertionError("malformed split")
    coordinate, split, lower, upper = split_box(box)
    stored = parse_hex(tree[2], "split point")
    if tree[1] != coordinate or stored != split:
        raise AssertionError("split policy mismatch")
    left = replay_tree(tree[3], lower, branch, max_depth)
    right = replay_tree(tree[4], upper, branch, max_depth)
    return (
        left[0] + right[0] + 1,
        left[1] + right[1],
        left[2] + right[2] + 1,
        max(left[3], right[3]),
        min(left[4], right[4]),
    )


def replay_certificate(path: Path = DEFAULT_CERTIFICATE) -> ReplaySummary:
    recorded_text = path.read_text(encoding="utf-8")
    certificate = json.loads(recorded_text)
    if certificate.get("kind") != KIND or certificate.get("status") != "certified":
        raise AssertionError("unexpected two-tube certificate")
    if certificate.get("statement") != expected_statement():
        raise AssertionError("two-tube statement mismatch")
    domain = certificate.get("domain")
    if not isinstance(domain, dict):
        raise AssertionError("missing two-tube domain")
    max_depth = domain.get("maximum_depth")
    if not isinstance(max_depth, int) or domain != expected_domain(max_depth):
        raise AssertionError("two-tube domain mismatch")
    if certificate.get("domain_audit") != validate_domain():
        raise AssertionError("two-tube domain audit mismatch")
    if certificate.get("identities") != exact_identities():
        raise AssertionError("two-tube identity audit mismatch")

    branches = certificate.get("branches")
    if not isinstance(branches, list):
        raise AssertionError("missing two-tube branches")
    expected = {
        (right_axis, right_sign, left_axis, left_sign)
        for right_axis in RIGHT_AXES
        for right_sign in (-1, 1)
        for left_axis in LEFT_AXES
        for left_sign in (-1, 1)
    }
    seen: set[tuple[str, int, str, int]] = set()
    stats = []
    root = root_box()
    for row in branches:
        if not isinstance(row, list) or len(row) != 5:
            raise AssertionError("malformed branch")
        key = tuple(row[:4])
        if key not in expected or key in seen:
            raise AssertionError(f"invalid branch key: {key!r}")
        seen.add(key)
        stats.append(replay_tree(row[4], root, key, max_depth))
    if seen != expected:
        raise AssertionError("two-tube branch cover is incomplete")
    summary = summary_from_stats(branches, stats)
    if certificate.get("summary") != summary:
        raise AssertionError("two-tube summary mismatch")
    transcript = transcript_sha256(branches)
    if certificate.get("transcript_sha256") != transcript:
        raise AssertionError("two-tube transcript mismatch")
    return ReplaySummary(
        len(branches),
        summary["accepted_leaves"],
        summary["binary_splits"],
        summary["visited_node_count"],
        summary["maximum_depth"],
        float.fromhex(summary["minimum_margin"]),
        transcript,
        certificate_sha256(recorded_text),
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
        "correlated Green outer two-tube unused certificate: PASS "
        f"delta={DELTA_EXACT} branches={summary.branches} "
        f"leaves={summary.accepted_leaves} splits={summary.binary_splits} "
        f"depth={summary.maximum_depth} "
        f"minimum_margin={summary.minimum_margin:.12g} "
        f"transcript={summary.transcript_sha256} "
        f"sha256={summary.certificate_sha256}"
    )


if __name__ == "__main__":
    main()
