#!/usr/bin/env python3
"""Certify the extra T13 endpoint loss at ``delta=481/250000``.

Let ``Q`` be a contained empty unit square through the open top channel
``T13=(p13,p14)``.  This checker proves that every contained unit square
``D`` which is interior-disjoint from ``Q`` and whose interior contains
``p13`` must also contain ``p9`` or ``p12`` in its interior.  Consequently
``p13`` is lost.

The exact channel triangle is eliminated before the two-coordinate owner
Farkas LP.  Generation uses HiGHS only to propose sparse dyadic multipliers;
normal replay imports no optimizer and verifies every multiplier with
outward-rounded binary64 interval arithmetic.  All target constants are
local to this module.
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


KIND = "s17_green_t13_p13_loss_correlated_farkas_v1"
ROOT = Path(__file__).resolve().parents[1]
DEFAULT_CERTIFICATE = (
    ROOT / "doc" / "certificates" / "s17-green-t13-p13-loss-correlated.cert.json"
)
DELTA_EXACT = Fraction(481, 250_000)
CHANNEL_RADIUS_EXACT = Fraction(27, 125)
DEFAULT_MAX_DEPTH = 50
FACES = ("e+", "e-", "f+", "f-")
AXES = ("owner_e", "owner_f", "q_e", "q_f")
ROW_COUNT = 11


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


def lower_float(value: Fraction) -> float:
    return rational_interval(value).lo


def upper_float(value: Fraction) -> float:
    return rational_interval(value).hi


def exact(value: float) -> Interval:
    """Return a singleton interval at one exact binary64 value."""

    return Interval(value, value)


def midpoint(value: Interval) -> float:
    return value.lo / 2.0 + value.hi / 2.0


def orientation(reduced: Interval) -> tuple[Interval, Interval]:
    total = sqrt_interval(exact(2.0) - square_interval(reduced))
    return (total + reduced) / exact(2.0), (total - reduced) / exact(2.0)


def dot(
    first: tuple[Interval, Interval], second: tuple[Interval, Interval]
) -> Interval:
    return first[0] * second[0] + first[1] * second[1]


def positive_part(value: Interval) -> Interval:
    return Interval(down(max(0.0, value.lo)), up(max(0.0, value.hi)))


ZERO = exact(0.0)
HALF = exact(0.5)
ONE = exact(1.0)
TWO = exact(2.0)
FOUR = exact(4.0)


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


def point_face_row(
    rows: list[tuple[Interval, Interval, Interval]],
    face: str,
    de: Interval,
    df: Interval,
) -> None:
    if face == "e+":
        add_row(rows, -ONE, ZERO, de - HALF)
    elif face == "e-":
        add_row(rows, ONE, ZERO, -HALF - de)
    elif face == "f+":
        add_row(rows, ZERO, -ONE, df - HALF)
    elif face == "f-":
        add_row(rows, ZERO, ONE, -HALF - df)
    else:
        raise ValueError(face)
DELTA_I = rational_interval(DELTA_EXACT)
R_LO = lower_float(-CHANNEL_RADIUS_EXACT)
R_HI = upper_float(CHANNEL_RADIUS_EXACT)
R_RANGE = Interval(R_LO, R_HI)
A_RANGE = Interval(-1.0, 1.0)

T0 = (12.0 + 2.0 * SQRT2) / 17.0
U0 = (8.0 * SQRT2 - 3.0) / 17.0
W0 = U0 - T0
W_SCAFFOLD = W0 + DELTA_I
P_SCAFFOLD = sqrt_interval(TWO - square_interval(W_SCAFFOLD))
U = (P_SCAFFOLD + W_SCAFFOLD) / TWO
T = (P_SCAFFOLD - W_SCAFFOLD) / TWO
DEFECT_A = ONE - U
LAMBDA = (40.0 * SQRT2 + 19.0) / 17.0
CONTAINER_SIDE = LAMBDA + DELTA_I
MX = SQRT2 - T / TWO
MY = SQRT2 - HALF
P13_X = MX + ONE
P13_Y = MY + 3.0 * T
ETA = CONTAINER_SIDE - (2.0 * SQRT2 - 1.0 + 3.0 * T)


@dataclass(frozen=True)
class Box:
    r: Interval
    a: Interval
    depth: int = 0


@dataclass(frozen=True)
class ChannelTerms:
    q_e: tuple[Interval, Interval]
    q_f: tuple[Interval, Interval]
    kappa: Interval
    remaining: Interval
    d0: Interval
    qx0: Interval
    qx_y: Interval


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


def feasible_channel_sample(reduced: Interval) -> float:
    middle = midpoint(reduced)
    if channel_terms(exact(middle)).remaining.hi >= 0.0:
        return middle
    if reduced.lo <= 0.0 <= reduced.hi:
        return 0.0
    return reduced.hi if reduced.hi < 0.0 else reduced.lo


def channel_terms(reduced: Interval) -> ChannelTerms:
    """Return the exact reflected T13 channel chart."""

    p = sqrt_interval(TWO - square_interval(reduced))
    c, s = (p + reduced) / TWO, (p - reduced) / TWO
    kappa = (ONE - square_interval(reduced)) / TWO
    angular_cost = square_interval(reduced) * (
        HALF - ONE / (SQRT2 + p)
    )
    remaining = ETA - angular_cost
    d0 = MY + angular_cost - p / TWO
    qx0 = HALF - reduced * (2.0 * d0 * p - ONE) / (FOUR * kappa)
    qx_y = -(reduced * p) / (TWO * kappa)
    return ChannelTerms((c, -s), (s, c), kappa, remaining, d0, qx0, qx_y)


def validate_domain() -> dict[str, Any]:
    """Check the exact target, radius, and complete channel-angle cover."""

    if not exact_float(DELTA_I.lo) <= DELTA_EXACT <= exact_float(DELTA_I.hi):
        raise ArithmeticError("delta interval misses the exact target")
    if not exact_float(R_RANGE.lo) <= -CHANNEL_RADIUS_EXACT:
        raise ArithmeticError("lower radius endpoint is not outward")
    if not CHANNEL_RADIUS_EXACT <= exact_float(R_RANGE.hi):
        raise ArithmeticError("upper radius endpoint is not outward")
    if exact_float(ETA.lo) <= 0:
        raise ArithmeticError("target top slack is not positive")
    if exact_float(ETA.hi) >= 4 * DELTA_EXACT:
        raise ArithmeticError("failed to prove eta<4*delta")
    radius_square = CHANNEL_RADIUS_EXACT**2
    angle_rhs = (6 + 4 * exact_float(SQRT2.hi)) * exact_float(ETA.hi)
    if radius_square <= angle_rhs:
        raise ArithmeticError("channel radius does not cover every T13 angle")
    kappa_lower = (1 - radius_square) / 2
    if kappa_lower <= 0:
        raise ArithmeticError("channel kappa can vanish")
    return {
        "delta": str(DELTA_EXACT),
        "channel_reduced_interval": [
            str(-CHANNEL_RADIUS_EXACT),
            str(CHANNEL_RADIUS_EXACT),
        ],
        "owner_reduced_interval": ["-1", "1"],
        "eta_interval": [ETA.lo.hex(), ETA.hi.hex()],
        "angle_bound_reserve": float(radius_square - angle_rhs),
        "kappa_lower": float(kappa_lower),
    }


def exact_identities() -> dict[str, str]:
    """Audit the channel elimination and the new p13-neighbour chart."""

    r, p, kappa, eta, angular, tau, zeta, my = sp.symbols(
        "r p kappa eta angular tau zeta my", real=True
    )
    y = eta - angular - tau
    d = my + eta - tau - p / 2
    d0 = my + angular - p / 2
    assert sp.expand(d - d0 - y) == 0
    qx = sp.Rational(1, 2) + zeta / 2 - r * (2 * d * p - 1) / (4 * kappa)
    qx0 = sp.Rational(1, 2) - r * (2 * d0 * p - 1) / (4 * kappa)
    assert sp.simplify(qx - qx0 + r * p * y / (2 * kappa) - zeta / 2) == 0

    c, s = sp.symbols("C S", real=True)
    reflection = sp.diag(1, -1)
    assert reflection * sp.Matrix([c, s]) == sp.Matrix([c, -s])
    assert -(reflection * sp.Matrix([-s, c])) == sp.Matrix([s, c])

    delta = sp.symbols("delta", real=True)
    root_two = sp.sqrt(2)
    t0 = (12 + 2 * root_two) / 17
    u0 = (8 * root_two - 3) / 17
    w = u0 - t0 + delta
    total = sp.sqrt(2 - w**2)
    u, t = (total + w) / 2, (total - w) / 2
    p9 = sp.Matrix([u, 2 * t])
    p12 = sp.Matrix([0, 3 * t])
    p13 = sp.Matrix([1, 3 * t])
    assert all(
        sp.simplify(actual - expected) == 0
        for actual, expected in zip(p9 - p13, (u - 1, -t), strict=True)
    )
    assert all(
        sp.simplify(actual - expected) == 0
        for actual, expected in zip(p12 - p13, (-1, 0), strict=True)
    )

    qx_symbol, d_symbol = sp.symbols("qx_symbol d_symbol", real=True)
    channel_center = sp.Matrix([qx_symbol, d_symbol])
    p13_origin = sp.zeros(2, 1)
    p14_local = sp.Matrix([1, 0])
    p13_to_channel = p13_origin - channel_center
    p14_to_channel = p14_local - channel_center
    assert p13_to_channel == sp.Matrix([-qx_symbol, -d_symbol])
    assert p13_to_channel == p14_to_channel - p14_local
    return {
        "channel_depth": "d=d0+y with y=eta-A-tau",
        "channel_centre": "qx=qx0-r*p*y/(2*kappa)+zeta/2",
        "triangle_maximum": "h*max(0,cy+abs(cz)/kappa)",
        "global_channel_frame": "q_e=(C,-S), q_f=(S,C)",
        "p13_neighbours": "p9-p13=(-(1-u),-t), p12-p13=(-1,0)",
        "p13_channel_vector": "p13-cQ=(-qx,-d)",
    }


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
    channel_reduced: Interval,
    owner_reduced: Interval,
    p9_face: str,
    p12_face: str,
    axis_name: str,
    sign: int,
) -> tuple[list[tuple[Interval, Interval, Interval]] | None, Interval]:
    """Build the p13-owner contradiction LP on one parameter box."""

    terms = channel_terms(channel_reduced)
    if terms.remaining.hi < 0.0:
        return None, terms.remaining
    c, s = orientation(owner_reduced)
    owner_e = (c, s)
    owner_f = (-s, c)
    rows: list[tuple[Interval, Interval, Interval]] = []

    add_row(rows, ONE, ZERO, HALF)
    add_row(rows, -ONE, ZERO, HALF)
    add_row(rows, ZERO, ONE, HALF)
    add_row(rows, ZERO, -ONE, HALF)

    halfwidth = (c + s) / TWO
    add_row(rows, c, -s, P13_X - halfwidth)
    add_row(rows, -c, s, CONTAINER_SIDE - halfwidth - P13_X)
    add_row(rows, s, c, P13_Y - halfwidth)
    add_row(rows, -s, -c, CONTAINER_SIDE - halfwidth - P13_Y)

    p9_e = -DEFECT_A * c - T * s
    p9_f = DEFECT_A * s - T * c
    p12_e = -c
    p12_f = s
    point_face_row(rows, p9_face, p9_e, p9_f)
    point_face_row(rows, p12_face, p12_e, p12_f)

    if axis_name == "owner_e":
        axis = owner_e
        ev, fv = ONE, ZERO
        radius = HALF + (
            dot(terms.q_e, axis).abs() + dot(terms.q_f, axis).abs()
        ) / TWO
    elif axis_name == "owner_f":
        axis = owner_f
        ev, fv = ZERO, ONE
        radius = HALF + (
            dot(terms.q_e, axis).abs() + dot(terms.q_f, axis).abs()
        ) / TWO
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

    # Now w=p13-cQ=(-qx,-d), rather than p14-cQ=(1-qx,-d).
    w_constant = -terms.qx0 * axis[0] - terms.d0 * axis[1]
    rhs = sign * w_constant - radius + channel_bonus(terms, axis, sign)
    add_row(rows, sign * ev, sign * fv, rhs)
    if len(rows) != ROW_COUNT:
        raise AssertionError(f"unexpected row count: {len(rows)}")
    return rows, terms.remaining


def discover_weights(
    r_mid: float,
    a_mid: float,
    branch: tuple[str, str, str, int],
) -> list[float] | None:
    try:
        import numpy as np
        from scipy.optimize import linprog
    except ImportError as error:  # pragma: no cover
        raise RuntimeError("certificate generation requires numpy and scipy") from error
    rows, _ = build_rows(exact(r_mid), exact(a_mid), *branch)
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
    box: Box, branch: tuple[str, str, str, int]
) -> tuple[float, list[list[Any]]] | None:
    weights = discover_weights(
        feasible_channel_sample(box.r), midpoint(box.a), branch
    )
    if weights is None:
        return None
    sparse = [[index, value.hex()] for index, value in enumerate(weights) if value]
    rows, _ = build_rows(box.r, box.a, *branch)
    if rows is None:
        return None
    try:
        margin = replay_weights(rows, sparse)
    except AssertionError:
        return None
    return margin, sparse


def split_box(box: Box, *, force_r: bool = False) -> tuple[str, float, Box, Box]:
    r_width = (box.r.hi - box.r.lo) / (R_HI - R_LO)
    a_width = (box.a.hi - box.a.lo) / 2.0
    coordinate = "r" if force_r or r_width >= a_width else "a"
    interval = box.r if coordinate == "r" else box.a
    split = interval.lo / 2.0 + interval.hi / 2.0
    if not interval.lo < split < interval.hi:
        raise ArithmeticError("parameter bisection did not shrink")
    if coordinate == "r":
        lower = Box(Interval(box.r.lo, split), box.a, box.depth + 1)
        upper = Box(Interval(split, box.r.hi), box.a, box.depth + 1)
    else:
        lower = Box(box.r, Interval(box.a.lo, split), box.depth + 1)
        upper = Box(box.r, Interval(split, box.a.hi), box.depth + 1)
    return coordinate, split, lower, upper


def force_channel_split(box: Box, remaining: Interval) -> bool:
    normalized_r_width = (box.r.hi - box.r.lo) / (R_HI - R_LO)
    return remaining.lo < 0.0 <= remaining.hi and normalized_r_width > 2.0**-12


def generate_tree(
    box: Box,
    branch: tuple[str, str, str, int],
    max_depth: int,
) -> list[Any]:
    rows, remaining = build_rows(box.r, box.a, *branch)
    if rows is None:
        return ["prune", remaining.hi.hex()]
    certified = certify_box(box, branch)
    if certified is not None:
        margin, sparse = certified
        return ["leaf", margin.hex(), sparse]
    if box.depth >= max_depth:
        raise AssertionError(
            f"correlated T13 p13-loss generation reached maximum depth: {branch, box}"
        )
    coordinate, split, lower, upper = split_box(
        box, force_r=force_channel_split(box, remaining)
    )
    return [
        "split",
        coordinate,
        split.hex(),
        generate_tree(lower, branch, max_depth),
        generate_tree(upper, branch, max_depth),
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


def expected_statement() -> dict[str, Any]:
    return {
        "channel": "T13=(p13,p14)",
        "container_increment": str(DELTA_EXACT),
        "forced_lost_point": "p13",
        "local_conclusion": "p13-owner contains p9 or p12",
        "method": "exact channel triangle eliminated before owner Farkas LP",
    }


def expected_domain(max_depth: int) -> dict[str, Any]:
    return {
        "axes": list(AXES),
        "branch_count": len(FACES) * len(FACES) * len(AXES) * 2,
        "channel_elimination": "h*max(0,cy+abs(cz)/kappa)",
        "channel_reduced_interval": [R_LO.hex(), R_HI.hex()],
        "closed_relaxation": "p13 may lie on owner boundary",
        "excluded_neighbours": ["p9", "p12"],
        "faces": list(FACES),
        "maximum_depth": max_depth,
        "owner_coordinate_box": [
            "-0x1.0000000000000p-1",
            "0x1.0000000000000p-1",
        ],
        "owner_reduced_interval": [
            "-0x1.0000000000000p+0",
            "0x1.0000000000000p+0",
        ],
        "parameter_split_policy": (
            "resolve partial channel feasibility in r down to normalized "
            "width 2^-12; otherwise longest root-normalized width with ties "
            "r before a"
        ),
        "row_count": ROW_COUNT,
        "separation": "one of four SAT axes with either sign",
    }


def summary_from_stats(
    branches: list[list[Any]],
    stats: list[tuple[int, int, int, int, int, float]],
) -> dict[str, Any]:
    return {
        "accepted_leaves": sum(row[1] for row in stats),
        "binary_splits": sum(row[3] for row in stats),
        "branch_count": len(branches),
        "maximum_depth": max(row[4] for row in stats),
        "minimum_margin": min(row[5] for row in stats).hex(),
        "pruned_leaves": sum(row[2] for row in stats),
        "visited_node_count": sum(row[0] for row in stats),
    }


def generate_certificate(max_depth: int = DEFAULT_MAX_DEPTH) -> dict[str, Any]:
    domain_audit = validate_domain()
    identities = exact_identities()
    branches: list[list[Any]] = []
    root = Box(R_RANGE, A_RANGE)
    for p9_face in FACES:
        for p12_face in FACES:
            for axis in AXES:
                for sign in (-1, 1):
                    branch = (p9_face, p12_face, axis, sign)
                    branches.append(
                        [*branch, generate_tree(root, branch, max_depth)]
                    )
    stats = [tree_statistics(row[4]) for row in branches]
    return {
        "branches": branches,
        "domain": expected_domain(max_depth),
        "domain_audit": domain_audit,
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
    branch: tuple[str, str, str, int],
    max_depth: int,
) -> tuple[int, int, int, int, int, float]:
    if not isinstance(tree, list) or not tree:
        raise AssertionError("malformed correlated T13 p13-loss tree")
    if tree[0] == "prune":
        if len(tree) != 2:
            raise AssertionError("malformed prune")
        rows, remaining = build_rows(box.r, box.a, *branch)
        if rows is not None or remaining.hi >= 0.0:
            raise AssertionError("invalid channel-infeasibility prune")
        stored = parse_hex(tree[1], "prune upper")
        if stored != remaining.hi:
            raise AssertionError("stored prune upper mismatch")
        return 1, 0, 1, 0, box.depth, math.inf
    if tree[0] == "leaf":
        if len(tree) != 3:
            raise AssertionError("malformed leaf")
        rows, _ = build_rows(box.r, box.a, *branch)
        if rows is None:
            raise AssertionError("Farkas leaf lies in an infeasible channel box")
        margin = replay_weights(rows, tree[2])
        stored = parse_hex(tree[1], "leaf margin")
        if margin != stored:
            raise AssertionError("stored leaf margin mismatch")
        return 1, 1, 0, 0, box.depth, margin
    if tree[0] != "split" or len(tree) != 5 or box.depth >= max_depth:
        raise AssertionError("malformed split")
    _, remaining = build_rows(box.r, box.a, *branch)
    coordinate, split, lower, upper = split_box(
        box, force_r=force_channel_split(box, remaining)
    )
    stored = parse_hex(tree[2], "split point")
    if tree[1] != coordinate or stored != split:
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


def replay_certificate(path: Path = DEFAULT_CERTIFICATE) -> ReplaySummary:
    recorded_text = path.read_text(encoding="utf-8")
    certificate = json.loads(recorded_text)
    if certificate.get("kind") != KIND or certificate.get("status") != "certified":
        raise AssertionError("unexpected correlated T13 p13-loss certificate")
    if certificate.get("statement") != expected_statement():
        raise AssertionError("correlated T13 p13-loss statement mismatch")
    domain = certificate.get("domain")
    if not isinstance(domain, dict):
        raise AssertionError("missing correlated T13 p13-loss domain")
    max_depth = domain.get("maximum_depth")
    if not isinstance(max_depth, int) or domain != expected_domain(max_depth):
        raise AssertionError("correlated T13 p13-loss domain mismatch")
    if certificate.get("domain_audit") != validate_domain():
        raise AssertionError("correlated T13 p13-loss domain audit mismatch")
    if certificate.get("identities") != exact_identities():
        raise AssertionError("correlated T13 p13-loss identity mismatch")
    branches = certificate.get("branches")
    if not isinstance(branches, list):
        raise AssertionError("missing correlated T13 p13-loss branches")
    expected = {
        (p9, p12, axis, sign)
        for p9 in FACES
        for p12 in FACES
        for axis in AXES
        for sign in (-1, 1)
    }
    seen: set[tuple[str, str, str, int]] = set()
    stats = []
    root = Box(R_RANGE, A_RANGE)
    for row in branches:
        if not isinstance(row, list) or len(row) != 5:
            raise AssertionError("malformed branch")
        key = tuple(row[:4])
        if key not in expected or key in seen:
            raise AssertionError(f"invalid branch key: {key!r}")
        seen.add(key)
        stats.append(replay_tree(row[4], root, key, max_depth))
    if seen != expected:
        raise AssertionError("correlated T13 p13-loss branch cover is incomplete")
    summary = summary_from_stats(branches, stats)
    if certificate.get("summary") != summary:
        raise AssertionError("correlated T13 p13-loss summary mismatch")
    transcript = transcript_sha256(branches)
    if certificate.get("transcript_sha256") != transcript:
        raise AssertionError("correlated T13 p13-loss transcript mismatch")
    return ReplaySummary(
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
        "correlated Green T13 p13-loss certificate: PASS "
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
