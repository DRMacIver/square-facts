#!/usr/bin/env python3
"""Certify the conditional L1+T12 co-hit exclusion with exact correlations.

For a T12 channel reduced orientation ``r``, write

    0 <= y <= h = eta-A(r),       |zeta| <= y/kappa,
    qx = qx0 + qx_y*y + zeta/2,  qy = d0+y.

The channel variables occur only in the Q--D separating-axis row.  If their
coefficient is ``cy*y+cz*zeta``, existential elimination over the exact
triangle contributes

    h * max(0, cy + |cz|/kappa).

Likewise, the L1 centre variables occur only in the F--D separator.  If its
exact central chart is ``|x|<=X(z), |y|<=Y(z)``, they contribute

    |n.v| X(z) + |s.v| Y(z).

After both exact eliminations, each of 64 separating-axis branch pairs is a
ten-row linear system in only the two owner-centre coordinates.  Generation
uses SciPy merely to propose sparse Farkas multipliers.  Normal replay covers
the three angle parameters by outward interval arithmetic and imports no
optimizer.

This is a local proof certificate, not an atlas bound source.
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
KIND = "s17_green_t12_l1_cohit_correlated_farkas_v1"
ROOT = Path(__file__).resolve().parents[1]
DEFAULT_CERTIFICATE = (
    ROOT
    / "doc"
    / "certificates"
    / "s17-green-t12-l1-cohit-correlated.cert.json"
)
# Preserve the exact 1e-4 checkpoint even when the shared theorem target is
# promoted.  The uniform 1e-3 theorem has its own range certificate module.
DEFAULT_INCREMENT = Fraction(1, 10_000)
DEFAULT_CHANNEL_RADIUS = Fraction(1, 20)
DEFAULT_MAX_DEPTH = 28
QD_AXES = ("d_e", "d_f", "q_e", "q_f")
FD_AXES = ("d_e", "d_f", "f_n", "f_s")
ROW_COUNT = 10
SPLIT_COORDINATES = ("r", "a", "z")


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


def midpoint(value: Interval) -> float:
    return value.lo / 2.0 + value.hi / 2.0


def orientation(reduced: Interval) -> tuple[Interval, Interval]:
    total = sqrt_interval(TWO - square_interval(reduced))
    return (total + reduced) / TWO, (total - reduced) / TWO


def dot(
    first: tuple[Interval, Interval], second: tuple[Interval, Interval]
) -> Interval:
    return first[0] * second[0] + first[1] * second[1]


def positive_part(value: Interval) -> Interval:
    return Interval(down(max(0.0, value.lo)), up(max(0.0, value.hi)))


def l1_rectangle_bonus(
    normal_coefficient: Interval,
    side_coefficient: Interval,
    x_bound: Interval,
    y_bound: Interval,
) -> Interval:
    """Return the exact support of the L1 centre rectangle."""

    return (
        normal_coefficient.abs() * x_bound
        + side_coefficient.abs() * y_bound
    )


def parse_fraction(value: Any, label: str) -> Fraction:
    if not isinstance(value, str):
        raise AssertionError(f"{label} is not a string")
    try:
        result = Fraction(value)
    except (ValueError, ZeroDivisionError) as error:
        raise AssertionError(f"invalid {label}: {value!r}") from error
    if result <= 0 or str(result) != value:
        raise AssertionError(f"noncanonical {label}: {value!r}")
    return result


@dataclass(frozen=True)
class ProofParameters:
    increment: Fraction
    channel_radius: Fraction


@dataclass(frozen=True)
class Geometry:
    parameters: ProofParameters
    delta: Interval
    t: Interval
    u: Interval
    defect_a: Interval
    defect_length: Interval
    long_diagonal: Interval
    container_side: Interval
    my: Interval
    eta: Interval
    zmax: Interval
    r_range: Interval
    a_range: Interval


def make_geometry(parameters: ProofParameters) -> Geometry:
    delta = rational_interval(parameters.increment)
    t0 = (12.0 + 2.0 * SQRT2) / 17.0
    u0 = (8.0 * SQRT2 - 3.0) / 17.0
    w = u0 - t0 + delta
    total = sqrt_interval(TWO - square_interval(w))
    u, t = (total + w) / TWO, (total - w) / TWO
    defect_a = ONE - u
    defect_length = sqrt_interval(
        square_interval(defect_a) + square_interval(t)
    )
    long_diagonal = sqrt_interval(FOUR - square_interval(defect_length))
    lambda_side = (40.0 * SQRT2 + 19.0) / 17.0
    container_side = lambda_side + delta
    my = SQRT2 - HALF
    eta = container_side - (2.0 * SQRT2 - ONE + 3.0 * t)
    zmax = sqrt_interval(square_interval(defect_length) - ONE) / defect_length
    rlo = lower_float(-parameters.channel_radius)
    rhi = upper_float(parameters.channel_radius)
    return Geometry(
        parameters,
        delta,
        t,
        u,
        defect_a,
        defect_length,
        long_diagonal,
        container_side,
        my,
        eta,
        zmax,
        Interval(rlo, rhi),
        Interval(-1.0, 1.0),
    )


@dataclass(frozen=True)
class ChannelTerms:
    q_e: tuple[Interval, Interval]
    q_f: tuple[Interval, Interval]
    kappa: Interval
    remaining: Interval
    d0: Interval
    qx0: Interval
    qx_y: Interval


def channel_terms(geometry: Geometry, reduced: Interval) -> ChannelTerms:
    p = sqrt_interval(TWO - square_interval(reduced))
    c, s = (p + reduced) / TWO, (p - reduced) / TWO
    kappa = (ONE - square_interval(reduced)) / TWO
    angular_cost = square_interval(reduced) * (
        HALF - ONE / (SQRT2 + p)
    )
    remaining = geometry.eta - angular_cost
    d0 = geometry.my + angular_cost - p / TWO
    qx0 = HALF - reduced * (2.0 * d0 * p - ONE) / (FOUR * kappa)
    qx_y = -(reduced * p) / (TWO * kappa)
    return ChannelTerms((c, -s), (s, c), kappa, remaining, d0, qx0, qx_y)


def feasible_channel_sample(geometry: Geometry, reduced: Interval) -> float:
    """Choose a proposal point on the channel-feasible side of a box.

    A boundary-straddling interval can have an infeasible midpoint.  The
    angular cost is even and increasing in ``|r|`` on the certified domain,
    so the endpoint nearest zero is then a canonical feasible-side sample.
    The resulting multiplier is only a proposal: replay still checks it on
    the full outward interval box.
    """

    middle = midpoint(reduced)
    if channel_terms(geometry, exact(middle)).remaining.hi >= 0.0:
        return middle
    if reduced.lo <= 0.0 <= reduced.hi:
        return 0.0
    return reduced.hi if reduced.hi < 0.0 else reduced.lo


def l1_frame(
    geometry: Geometry, z: Interval
) -> tuple[
    tuple[Interval, Interval],
    tuple[Interval, Interval],
    Interval,
    Interval,
]:
    q = sqrt_interval(ONE - square_interval(z))
    edge = (
        -geometry.defect_a / geometry.defect_length,
        geometry.t / geometry.defect_length,
    )
    transverse = (
        -geometry.t / geometry.defect_length,
        -geometry.defect_a / geometry.defect_length,
    )
    normal = (
        q * edge[0] + z * transverse[0],
        q * edge[1] + z * transverse[1],
    )
    side = (
        -z * edge[0] + q * transverse[0],
        -z * edge[1] + q * transverse[1],
    )
    x_bound = (geometry.defect_length * q - ONE) / TWO
    y_bound = (geometry.long_diagonal * q - ONE) / TWO
    return normal, side, x_bound, y_bound


def validate_exact_identities() -> dict[str, str]:
    r, p, kappa, eta, angular, tau, zeta = sp.symbols(
        "r p kappa eta angular tau zeta", real=True
    )
    y = eta - angular - tau
    my = sp.symbols("my", real=True)
    d = my + eta - tau - p / 2
    d0 = my + angular - p / 2
    assert sp.expand(d - d0 - y) == 0
    qx = sp.Rational(1, 2) + zeta / 2 - r * (2 * d * p - 1) / (4 * kappa)
    qx0 = sp.Rational(1, 2) - r * (2 * d0 * p - 1) / (4 * kappa)
    assert sp.simplify(qx - qx0 + r * p * y / (2 * kappa) - zeta / 2) == 0

    cy = sp.symbols("cy", real=True)
    h, kappa_positive, cz_abs = sp.symbols(
        "h kappa_positive cz_abs", positive=True
    )
    for cz_sign in (-1, 1):
        cz = cz_sign * cz_abs
        endpoints = (
            h * (cy + cz / kappa_positive),
            h * (cy - cz / kappa_positive),
        )
        selected = endpoints[0] if cz_sign > 0 else endpoints[1]
        rejected = endpoints[1] if cz_sign > 0 else endpoints[0]
        assert sp.simplify(selected - h * (cy + cz_abs / kappa_positive)) == 0
        assert sp.simplify(
            selected - rejected - 2 * h * cz_abs / kappa_positive
        ) == 0

    nv_abs, sv_abs, x_bound, y_bound = sp.symbols(
        "nv_abs sv_abs X Y", positive=True
    )
    for nv_sign in (-1, 1):
        for sv_sign in (-1, 1):
            nv, sv = nv_sign * nv_abs, sv_sign * sv_abs
            selected = nv * nv_sign * x_bound + sv * sv_sign * y_bound
            assert sp.simplify(selected - nv_abs * x_bound - sv_abs * y_bound) == 0
            for x_sign in (-1, 1):
                for y_sign in (-1, 1):
                    vertex = nv * x_sign * x_bound + sv * y_sign * y_bound
                    difference = sp.expand(selected - vertex)
                    assert difference.is_nonnegative is True

    root_two, delta = sp.sqrt(2), sp.symbols("delta", real=True)
    t0 = (12 + 2 * root_two) / 17
    u0 = (8 * root_two - 3) / 17
    w = u0 - t0 + delta
    total = sp.sqrt(2 - w**2)
    u, t = (total + w) / 2, (total - w) / 2
    assert sp.simplify((1 - u) ** 2 + t**2 - (2 - 2 * u)) == 0
    return {
        "channel_centre": "qx=qx0-r*p*y/(2*kappa)+zeta/2; qy=d0+y",
        "channel_triangle": "h*max(0,cy+abs(cz)/kappa)",
        "l1_centre_rectangle": "abs(nv)*X(z)+abs(sv)*Y(z)",
        "cohit_vector": "p9-p13=(-(1-u),-t)",
        "defect_identity": "(1-u)^2+t^2=2-2u",
    }


def validate_domain(geometry: Geometry) -> dict[str, Any]:
    parameters = geometry.parameters
    if exact_float(geometry.eta.lo) <= 0:
        raise ArithmeticError("target top slack is not positive")
    if geometry.defect_length.lo <= 1.0:
        raise ArithmeticError("L1 defect length is not greater than one")
    if geometry.defect_length.hi >= math.sqrt(2.0):
        raise ArithmeticError("L1 defect length reached sqrt(2)")
    if geometry.long_diagonal.lo <= geometry.defect_length.hi:
        raise ArithmeticError("L1 long diagonal is not longer than its defect")
    radius_square = parameters.channel_radius * parameters.channel_radius
    angle_rhs = (
        6 + 4 * exact_float(SQRT2.hi)
    ) * exact_float(geometry.eta.hi)
    if radius_square <= angle_rhs:
        raise ArithmeticError("channel radius does not cover every T12 angle")
    kappa_lower = (1 - radius_square) / 2
    if kappa_lower <= 0:
        raise ArithmeticError("channel kappa can vanish")
    return {
        "angle_bound_reserve": float(radius_square - angle_rhs),
        "channel_radius": str(parameters.channel_radius),
        "delta": str(parameters.increment),
        "eta_interval": [geometry.eta.lo.hex(), geometry.eta.hi.hex()],
        "kappa_lower": float(kappa_lower),
        "l1_defect_length": [
            geometry.defect_length.lo.hex(),
            geometry.defect_length.hi.hex(),
        ],
        "l1_z_interval": [(-geometry.zmax.hi).hex(), geometry.zmax.hi.hex()],
    }


@dataclass(frozen=True)
class Box:
    r: Interval
    a: Interval
    z: Interval
    depth: int = 0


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


def channel_bonus(
    terms: ChannelTerms,
    axis: tuple[Interval, Interval],
    sign: int,
) -> Interval:
    cy = sign * (-terms.qx_y * axis[0] - axis[1])
    cz = sign * (-axis[0] / TWO)
    slope = cy + cz.abs() / terms.kappa
    if terms.remaining.lo >= 0.0:
        feasible_h = terms.remaining
    else:
        feasible_h = Interval(0.0, up(max(0.0, terms.remaining.hi)))
    return feasible_h * positive_part(slope)


def build_rows(
    geometry: Geometry,
    channel_reduced: Interval,
    owner_reduced: Interval,
    l1_z: Interval,
    qd_axis_name: str,
    qd_sign: int,
    fd_axis_name: str,
    fd_sign: int,
) -> tuple[list[tuple[Interval, Interval, Interval]] | None, Interval]:
    terms = channel_terms(geometry, channel_reduced)
    if terms.remaining.hi < 0.0:
        return None, terms.remaining

    c, s = orientation(owner_reduced)
    d_e, d_f = (c, s), (-s, c)
    f_n, f_s, x_bound, y_bound = l1_frame(geometry, l1_z)
    rows: list[tuple[Interval, Interval, Interval]] = []

    # p13 belongs to D.
    add_row(rows, ONE, ZERO, HALF)
    add_row(rows, -ONE, ZERO, HALF)
    add_row(rows, ZERO, ONE, HALF)
    add_row(rows, ZERO, -ONE, HALF)

    # p9-p13=(-(1-u),-t), and p9 also belongs to D.
    p9_e = -geometry.defect_a * c - geometry.t * s
    p9_f = geometry.defect_a * s - geometry.t * c
    add_row(rows, ONE, ZERO, HALF - p9_e)
    add_row(rows, -ONE, ZERO, HALF + p9_e)
    add_row(rows, ZERO, ONE, HALF - p9_f)
    add_row(rows, ZERO, -ONE, HALF + p9_f)

    if qd_axis_name == "d_e":
        qd_axis, ev, fv = d_e, ONE, ZERO
        qd_radius = HALF + (
            dot(terms.q_e, d_e).abs() + dot(terms.q_f, d_e).abs()
        ) / TWO
    elif qd_axis_name == "d_f":
        qd_axis, ev, fv = d_f, ZERO, ONE
        qd_radius = HALF + (
            dot(terms.q_e, d_f).abs() + dot(terms.q_f, d_f).abs()
        ) / TWO
    elif qd_axis_name == "q_e":
        qd_axis = terms.q_e
        ev, fv = dot(d_e, qd_axis), dot(d_f, qd_axis)
        qd_radius = HALF + (ev.abs() + fv.abs()) / TWO
    elif qd_axis_name == "q_f":
        qd_axis = terms.q_f
        ev, fv = dot(d_e, qd_axis), dot(d_f, qd_axis)
        qd_radius = HALF + (ev.abs() + fv.abs()) / TWO
    else:
        raise ValueError(qd_axis_name)
    sigma_q = exact(float(qd_sign))
    w_constant = (ONE - terms.qx0, -terms.d0)
    add_row(
        rows,
        sigma_q * ev,
        sigma_q * fv,
        sigma_q * dot(w_constant, qd_axis)
        - qd_radius
        + channel_bonus(terms, qd_axis, qd_sign),
    )

    if fd_axis_name == "d_e":
        fd_axis, ev, fv = d_e, ONE, ZERO
        nv, sv = dot(f_n, d_e), dot(f_s, d_e)
        fd_radius = HALF + (nv.abs() + sv.abs()) / TWO
    elif fd_axis_name == "d_f":
        fd_axis, ev, fv = d_f, ZERO, ONE
        nv, sv = dot(f_n, d_f), dot(f_s, d_f)
        fd_radius = HALF + (nv.abs() + sv.abs()) / TWO
    elif fd_axis_name == "f_n":
        fd_axis, nv, sv = f_n, ONE, ZERO
        ev, fv = dot(d_e, f_n), dot(d_f, f_n)
        fd_radius = HALF + (ev.abs() + fv.abs()) / TWO
    elif fd_axis_name == "f_s":
        fd_axis, nv, sv = f_s, ZERO, ONE
        ev, fv = dot(d_e, f_s), dot(d_f, f_s)
        fd_radius = HALF + (ev.abs() + fv.abs()) / TWO
    else:
        raise ValueError(fd_axis_name)
    l1_bonus = l1_rectangle_bonus(nv, sv, x_bound, y_bound)
    offset = (geometry.defect_a / TWO, 3.0 * geometry.t / TWO)
    sigma_f = exact(float(fd_sign))
    add_row(
        rows,
        sigma_f * ev,
        sigma_f * fv,
        sigma_f * dot(offset, fd_axis) - fd_radius + l1_bonus,
    )
    if len(rows) != ROW_COUNT:
        raise AssertionError(f"unexpected row count: {len(rows)}")
    return rows, terms.remaining


def discover_weights(
    geometry: Geometry,
    r_mid: float,
    a_mid: float,
    z_mid: float,
    branch: tuple[str, int, str, int],
) -> list[float] | None:
    try:
        import numpy as np
        from scipy.optimize import linprog
    except ImportError as error:  # pragma: no cover
        raise RuntimeError("certificate generation requires numpy and scipy") from error

    rows, _ = build_rows(
        geometry, exact(r_mid), exact(a_mid), exact(z_mid), *branch
    )
    if rows is None:
        return None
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
        if not isinstance(index, int) or not 0 <= index < len(rows) or index in seen:
            raise AssertionError(f"invalid sparse row index: {index!r}")
        if not isinstance(encoded, str):
            raise AssertionError("weight is not hexadecimal")
        weight = float.fromhex(encoded)
        if not math.isfinite(weight) or weight <= 0.0 or weight.hex() != encoded:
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
    geometry: Geometry,
    box: Box,
    branch: tuple[str, int, str, int],
) -> tuple[float, list[list[Any]]] | None:
    weights = discover_weights(
        geometry,
        feasible_channel_sample(geometry, box.r),
        midpoint(box.a),
        midpoint(box.z),
        branch,
    )
    if weights is None:
        return None
    sparse = [[index, value.hex()] for index, value in enumerate(weights) if value]
    rows, _ = build_rows(geometry, box.r, box.a, box.z, *branch)
    if rows is None:
        return None
    try:
        margin = replay_weights(rows, sparse)
    except AssertionError:
        return None
    return margin, sparse


def normalized_width(geometry: Geometry, box: Box, coordinate: str) -> float:
    value = getattr(box, coordinate)
    if coordinate == "r":
        root = geometry.r_range
    elif coordinate == "a":
        root = geometry.a_range
    else:
        root = Interval(-geometry.zmax.hi, geometry.zmax.hi)
    return (value.hi - value.lo) / (root.hi - root.lo)


def split_box(
    geometry: Geometry,
    box: Box,
    *,
    force_r: bool = False,
) -> tuple[str, float, Box, Box]:
    if force_r or box.depth == 0:
        coordinate = "r"
    else:
        coordinate = max(
            ("a", "z"),
            key=lambda name: (normalized_width(geometry, box, name), -SPLIT_COORDINATES.index(name)),
        )
    value = getattr(box, coordinate)
    split = value.lo / 2.0 + value.hi / 2.0
    if not value.lo < split < value.hi:
        raise ArithmeticError("parameter bisection did not shrink its parent")
    lower_value, upper_value = Interval(value.lo, split), Interval(split, value.hi)
    fields = {"r": box.r, "a": box.a, "z": box.z}
    fields[coordinate] = lower_value
    lower = Box(**fields, depth=box.depth + 1)
    fields = {"r": box.r, "a": box.a, "z": box.z}
    fields[coordinate] = upper_value
    upper = Box(**fields, depth=box.depth + 1)
    return coordinate, split, lower, upper


def force_channel_split(
    geometry: Geometry, box: Box, remaining: Interval
) -> bool:
    del geometry, box, remaining
    return False


def generate_tree(
    geometry: Geometry,
    box: Box,
    branch: tuple[str, int, str, int],
    max_depth: int,
) -> list[Any]:
    if box.depth == 0:
        coordinate, split, lower, upper = split_box(geometry, box)
        return [
            "split",
            coordinate,
            split.hex(),
            generate_tree(geometry, lower, branch, max_depth),
            generate_tree(geometry, upper, branch, max_depth),
        ]
    rows, remaining = build_rows(geometry, box.r, box.a, box.z, *branch)
    if rows is None:
        return ["prune", remaining.hi.hex()]
    certified = certify_box(geometry, box, branch)
    if certified is not None:
        margin, sparse = certified
        return ["leaf", margin.hex(), sparse]
    if box.depth >= max_depth:
        raise AssertionError(
            "correlated cohit generation reached maximum depth: "
            f"{branch, box}"
        )
    force_r = force_channel_split(geometry, box, remaining)
    coordinate, split, lower, upper = split_box(
        geometry, box, force_r=force_r
    )
    return [
        "split",
        coordinate,
        split.hex(),
        generate_tree(geometry, lower, branch, max_depth),
        generate_tree(geometry, upper, branch, max_depth),
    ]


def tree_statistics(
    tree: list[Any], depth: int = 0
) -> tuple[int, int, int, int, int, float]:
    if tree[0] == "leaf":
        return 1, 1, 0, 0, depth, float.fromhex(tree[1])
    if tree[0] == "prune":
        return 1, 0, 1, 0, depth, math.inf
    left = tree_statistics(tree[3], depth + 1)
    right = tree_statistics(tree[4], depth + 1)
    return (
        left[0] + right[0] + 1,
        left[1] + right[1],
        left[2] + right[2],
        left[3] + right[3] + 1,
        max(left[4], right[4]),
        min(left[5], right[5]),
    )


def transcript_sha256(branches: list[list[Any]]) -> str:
    payload = json.dumps(branches, separators=(",", ":"), sort_keys=True)
    return hashlib.sha256(payload.encode("ascii")).hexdigest()


def expected_statement(parameters: ProofParameters) -> dict[str, Any]:
    return {
        "channel": "T12=(p12,p13)",
        "conditional_on_tube": "L1=(p5,p9)",
        "container_increment": str(parameters.increment),
        "conclusion": "no cohit square is interior-disjoint from both T12 and L1",
        "forbidden_closed_cohit": ["p9", "p13"],
        "method": "exact channel triangle and L1 centre rectangle eliminated before owner Farkas LP",
    }


def expected_domain(
    geometry: Geometry, max_depth: int
) -> dict[str, Any]:
    return {
        "branch_count": len(QD_AXES) * 2 * len(FD_AXES) * 2,
        "channel_elimination": "h*max(0,cy+abs(cz)/kappa)",
        "channel_reduced_interval": [
            geometry.r_range.lo.hex(),
            geometry.r_range.hi.hex(),
        ],
        "dropped_conditions": [
            "containment of D",
            "containment of F",
            "disjointness of Q and F",
            "all extra scaffold-point exclusions",
        ],
        "fd_axes": list(FD_AXES),
        "l1_centre_elimination": "abs(nv)*X(z)+abs(sv)*Y(z)",
        "l1_z_interval": [(-geometry.zmax.hi).hex(), geometry.zmax.hi.hex()],
        "maximum_depth": max_depth,
        "owner_coordinate_box": ["-0x1.0000000000000p-1", "0x1.0000000000000p-1"],
        "owner_reduced_interval": ["-0x1.0000000000000p+0", "0x1.0000000000000p+0"],
        "parameter_split_policy": (
            "split every root once at r=0; thereafter split only the longest "
            "root-normalized width among a,z with ties a before z; proposal LPs "
            "sample the feasible-side r endpoint when a midpoint is infeasible"
        ),
        "qd_axes": list(QD_AXES),
        "row_count": ROW_COUNT,
        "split_coordinates": list(SPLIT_COORDINATES),
    }


def root_box(geometry: Geometry) -> Box:
    return Box(
        geometry.r_range,
        geometry.a_range,
        Interval(-geometry.zmax.hi, geometry.zmax.hi),
    )


def generate_certificate(
    parameters: ProofParameters = ProofParameters(
        DEFAULT_INCREMENT, DEFAULT_CHANNEL_RADIUS
    ),
    max_depth: int = DEFAULT_MAX_DEPTH,
) -> dict[str, Any]:
    geometry = make_geometry(parameters)
    validate_exact_identities()
    domain_audit = validate_domain(geometry)
    branches: list[list[Any]] = []
    root = root_box(geometry)
    for qd_axis in QD_AXES:
        for qd_sign in (-1, 1):
            for fd_axis in FD_AXES:
                for fd_sign in (-1, 1):
                    branch = (qd_axis, qd_sign, fd_axis, fd_sign)
                    branches.append(
                        [*branch, generate_tree(geometry, root, branch, max_depth)]
                    )
    stats = [tree_statistics(row[4]) for row in branches]
    summary = {
        "accepted_leaves": sum(row[1] for row in stats),
        "binary_splits": sum(row[3] for row in stats),
        "branch_count": len(branches),
        "maximum_depth": max(row[4] for row in stats),
        "minimum_margin": min(row[5] for row in stats).hex(),
        "pruned_leaves": sum(row[2] for row in stats),
        "visited_node_count": sum(row[0] for row in stats),
    }
    return {
        "branches": branches,
        "domain": expected_domain(geometry, max_depth),
        "domain_audit": domain_audit,
        "identities": validate_exact_identities(),
        "kind": KIND,
        "proof_parameters": {
            "channel_radius": str(parameters.channel_radius),
            "increment": str(parameters.increment),
        },
        "statement": expected_statement(parameters),
        "status": "certified",
        "summary": summary,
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
    geometry: Geometry,
    tree: Any,
    box: Box,
    branch: tuple[str, int, str, int],
    max_depth: int,
) -> tuple[int, int, int, int, int, float]:
    if not isinstance(tree, list) or not tree:
        raise AssertionError("malformed correlated cohit tree")
    if tree[0] == "prune":
        if len(tree) != 2:
            raise AssertionError("malformed prune")
        rows, remaining = build_rows(geometry, box.r, box.a, box.z, *branch)
        if rows is not None or remaining.hi >= 0.0:
            raise AssertionError("invalid channel-infeasibility prune")
        stored = parse_hex(tree[1], "prune upper")
        if stored != remaining.hi:
            raise AssertionError("stored prune upper mismatch")
        return 1, 0, 1, 0, box.depth, math.inf
    if tree[0] == "leaf":
        if len(tree) != 3:
            raise AssertionError("malformed leaf")
        rows, _ = build_rows(geometry, box.r, box.a, box.z, *branch)
        if rows is None:
            raise AssertionError("Farkas leaf lies in an infeasible channel box")
        margin = replay_weights(rows, tree[2])
        stored = parse_hex(tree[1], "leaf margin")
        if margin != stored:
            raise AssertionError("stored leaf margin mismatch")
        return 1, 1, 0, 0, box.depth, margin
    if tree[0] != "split" or len(tree) != 5 or box.depth >= max_depth:
        raise AssertionError("malformed split")
    _, remaining = build_rows(geometry, box.r, box.a, box.z, *branch)
    force_r = force_channel_split(geometry, box, remaining)
    coordinate, split, lower, upper = split_box(
        geometry, box, force_r=force_r
    )
    stored = parse_hex(tree[2], "split point")
    if tree[1] != coordinate or stored != split:
        raise AssertionError("split policy mismatch")
    left = replay_tree(geometry, tree[3], lower, branch, max_depth)
    right = replay_tree(geometry, tree[4], upper, branch, max_depth)
    return (
        left[0] + right[0] + 1,
        left[1] + right[1],
        left[2] + right[2],
        left[3] + right[3] + 1,
        max(left[4], right[4]),
        min(left[5], right[5]),
    )


@dataclass(frozen=True)
class ReplaySummary:
    parameters: ProofParameters
    branches: int
    accepted_leaves: int
    pruned_leaves: int
    binary_splits: int
    visited_nodes: int
    maximum_depth: int
    minimum_margin: float
    transcript_sha256: str
    certificate_sha256: str


def replay_certificate(path: Path = DEFAULT_CERTIFICATE) -> ReplaySummary:
    recorded_text = path.read_text(encoding="utf-8")
    certificate = json.loads(recorded_text)
    if certificate.get("kind") != KIND or certificate.get("status") != "certified":
        raise AssertionError("unexpected correlated cohit certificate")
    raw_parameters = certificate.get("proof_parameters")
    if not isinstance(raw_parameters, dict) or set(raw_parameters) != {
        "channel_radius", "increment"
    }:
        raise AssertionError("missing proof parameters")
    parameters = ProofParameters(
        parse_fraction(raw_parameters["increment"], "increment"),
        parse_fraction(raw_parameters["channel_radius"], "channel radius"),
    )
    geometry = make_geometry(parameters)
    if certificate.get("statement") != expected_statement(parameters):
        raise AssertionError("correlated cohit statement mismatch")
    domain = certificate.get("domain")
    if not isinstance(domain, dict):
        raise AssertionError("missing correlated cohit domain")
    max_depth = domain.get("maximum_depth")
    if not isinstance(max_depth, int) or domain != expected_domain(geometry, max_depth):
        raise AssertionError("correlated cohit domain mismatch")
    if certificate.get("domain_audit") != validate_domain(geometry):
        raise AssertionError("correlated cohit domain audit mismatch")
    if certificate.get("identities") != validate_exact_identities():
        raise AssertionError("correlated cohit identity audit mismatch")

    branches = certificate.get("branches")
    if not isinstance(branches, list):
        raise AssertionError("missing correlated cohit branches")
    expected = {
        (qa, qs, fa, fs)
        for qa in QD_AXES
        for qs in (-1, 1)
        for fa in FD_AXES
        for fs in (-1, 1)
    }
    seen: set[tuple[str, int, str, int]] = set()
    stats = []
    root = root_box(geometry)
    for row in branches:
        if not isinstance(row, list) or len(row) != 5:
            raise AssertionError("malformed branch")
        key = tuple(row[:4])
        if key not in expected or key in seen:
            raise AssertionError(f"invalid branch key: {key!r}")
        seen.add(key)
        stats.append(replay_tree(geometry, row[4], root, key, max_depth))
    if seen != expected:
        raise AssertionError("correlated cohit branch cover is incomplete")
    summary = {
        "accepted_leaves": sum(row[1] for row in stats),
        "binary_splits": sum(row[3] for row in stats),
        "branch_count": len(branches),
        "maximum_depth": max(row[4] for row in stats),
        "minimum_margin": min(row[5] for row in stats).hex(),
        "pruned_leaves": sum(row[2] for row in stats),
        "visited_node_count": sum(row[0] for row in stats),
    }
    if certificate.get("summary") != summary:
        raise AssertionError("correlated cohit summary mismatch")
    transcript = transcript_sha256(branches)
    if certificate.get("transcript_sha256") != transcript:
        raise AssertionError("correlated cohit transcript mismatch")
    return ReplaySummary(
        parameters,
        len(branches),
        summary["accepted_leaves"],
        summary["pruned_leaves"],
        summary["binary_splits"],
        summary["visited_node_count"],
        summary["maximum_depth"],
        float.fromhex(summary["minimum_margin"]),
        transcript,
        certificate_sha256(recorded_text),
    )


def cli_fraction(value: str) -> Fraction:
    try:
        result = Fraction(value)
    except (ValueError, ZeroDivisionError) as error:
        raise argparse.ArgumentTypeError(str(error)) from error
    if result <= 0:
        raise argparse.ArgumentTypeError("value must be positive")
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", type=Path, default=DEFAULT_CERTIFICATE)
    parser.add_argument("--generate", action="store_true")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--max-depth", type=int, default=DEFAULT_MAX_DEPTH)
    parser.add_argument("--increment", type=cli_fraction, default=DEFAULT_INCREMENT)
    parser.add_argument(
        "--channel-radius", type=cli_fraction, default=DEFAULT_CHANNEL_RADIUS
    )
    args = parser.parse_args()
    if args.generate:
        output = args.output or args.certificate
        parameters = ProofParameters(args.increment, args.channel_radius)
        text = render_certificate(generate_certificate(parameters, args.max_depth))
        output.parent.mkdir(parents=True, exist_ok=True)
        output.write_text(text, encoding="utf-8", newline="\n")
        print(f"wrote {output} sha256={certificate_sha256(text)}")
        return
    if args.output is not None:
        parser.error("--output is only valid with --generate")
    summary = replay_certificate(args.certificate)
    print(
        "correlated Green L1+T12 conditional cohit certificate: PASS "
        f"delta={summary.parameters.increment} branches={summary.branches} "
        f"leaves={summary.accepted_leaves} prunes={summary.pruned_leaves} "
        f"splits={summary.binary_splits} depth={summary.maximum_depth} "
        f"minimum_margin={summary.minimum_margin:.12g} "
        f"transcript={summary.transcript_sha256} "
        f"sha256={summary.certificate_sha256}"
    )


if __name__ == "__main__":
    main()
