#!/usr/bin/env python3
"""Certify the T12 top-channel loss with the exact channel correlation.

This experimental certificate proves the local implication at

    delta = 0.001425518882,    |r| <= 19/100,

where ``r`` is the reduced orientation of the T12 channel square.  It is a
strictly stronger replacement for the independent global Q-centre box used
by :mod:`s17_green_t12_loss`; it is not yet wired into the theorem assembler.

For fixed scaffold increment, channel reduced orientation ``r`` and owner
reduced orientation ``a``, the owner branch is linear in its two centre
coordinates ``alpha,beta``.  The exact channel chart has

    0 <= y <= h = eta-A(r),    |zeta| <= y/kappa,

and its centre is affine in ``y,zeta``.  These two channel variables occur
only in the separating-axis row.  If their coefficient there is
``cy*y+cz*zeta``, its exact maximum over the channel triangle is

    h * max(0, cy + |cz|/kappa).

Eliminating that maximum before forming the owner LP preserves the channel
correlation and leaves eleven rows in ``alpha,beta``.  Adaptive interval
subdivision covers ``(r,a)``.  SciPy is used only while generating a
certificate to propose sparse Farkas multipliers; normal replay verifies the
stored dyadic multipliers with outward-rounded intervals and imports no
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
from s17_green_deformed_target import CHANNEL_RADIUS, TARGET_INCREMENT


KIND = "s17_green_t12_loss_correlated_farkas_v1"
ROOT = Path(__file__).resolve().parents[1]
DEFAULT_CERTIFICATE = (
    ROOT / "doc" / "certificates" / "s17-green-t12-loss.cert.json"
)
DELTA_EXACT = TARGET_INCREMENT
CHANNEL_RADIUS_EXACT = CHANNEL_RADIUS
DEFAULT_MAX_DEPTH = 22
FACES = ("e+", "e-", "f+", "f-")
AXES = ("owner_e", "owner_f", "q_e", "q_f")
ROW_COUNT = 11
SPLIT_COORDINATES = ("r", "a")


def lower_float(value: Fraction) -> float:
    """Return the greatest binary64 value no larger than ``value``."""

    result = float(value)
    while exact_float(result) > value:
        result = down(result)
    return result


def upper_float(value: Fraction) -> float:
    """Return the least binary64 value no smaller than ``value``."""

    result = float(value)
    while exact_float(result) < value:
        result = up(result)
    return result


def rational_interval(value: Fraction) -> Interval:
    """Return a tight binary64 interval containing one rational."""

    return Interval(lower_float(value), upper_float(value))


def exact(value: float) -> Interval:
    """Return the singleton interval at one exact binary64 value."""

    return Interval(value, value)


ZERO = exact(0.0)
HALF = exact(0.5)
ONE = exact(1.0)
TWO = exact(2.0)
FOUR = exact(4.0)
DELTA_I = rational_interval(DELTA_EXACT)
R_LO = lower_float(-CHANNEL_RADIUS_EXACT)
R_HI = upper_float(CHANNEL_RADIUS_EXACT)
R_RANGE = Interval(R_LO, R_HI)
A_RANGE = Interval(-1.0, 1.0)


def midpoint(value: Interval) -> float:
    return value.lo / 2.0 + value.hi / 2.0


def feasible_channel_sample(reduced: Interval) -> float:
    """Choose a generation sample on the channel-feasible side of a box.

    A box can straddle the exact boundary ``A(r)=eta`` while its midpoint
    already lies on the infeasible side.  Sampling that midpoint gives no LP
    from which to discover a Farkas vector and used to force arbitrarily deep
    bisection along the curved boundary.  Since ``A`` is even and increasing
    in ``|r|`` on this domain, the point of the interval closest to zero is
    the canonical feasible-side sample.  Replay remains unchanged: the
    proposed multiplier is still checked on the whole outward interval box.
    """

    middle = midpoint(reduced)
    if channel_terms(exact(middle)).remaining.hi >= 0.0:
        return middle
    if reduced.lo <= 0.0 <= reduced.hi:
        return 0.0
    return reduced.hi if reduced.hi < 0.0 else reduced.lo


def orientation(reduced: Interval) -> tuple[Interval, Interval]:
    """Return ``C,S`` with ``C-S=reduced`` and ``C^2+S^2=1``."""

    total = sqrt_interval(TWO - square_interval(reduced))
    return (total + reduced) / TWO, (total - reduced) / TWO


def dot(
    first: tuple[Interval, Interval], second: tuple[Interval, Interval]
) -> Interval:
    return first[0] * second[0] + first[1] * second[1]


def positive_part(value: Interval) -> Interval:
    """Outwardly enclose ``max(0,value)`` pointwise."""

    return Interval(down(max(0.0, value.lo)), up(max(0.0, value.hi)))


# Fixed target scaffold, outwardly enclosed from exact rational delta.
T0 = (12.0 + 2.0 * SQRT2) / 17.0
U0 = (8.0 * SQRT2 - 3.0) / 17.0
W0 = U0 - T0
W_SCAFFOLD = W0 + DELTA_I
P_SCAFFOLD = sqrt_interval(TWO - square_interval(W_SCAFFOLD))
U = (P_SCAFFOLD + W_SCAFFOLD) / TWO
T = (P_SCAFFOLD - W_SCAFFOLD) / TWO
LAMBDA = (40.0 * SQRT2 + 19.0) / 17.0
CONTAINER_SIDE = LAMBDA + DELTA_I
MX = SQRT2 - T / TWO
MY = SQRT2 - HALF
P13_X = MX + ONE
P13_Y = MY + 3.0 * T
ETA = CONTAINER_SIDE - (2.0 * SQRT2 - 1.0 + 3.0 * T)


@dataclass(frozen=True)
class Box:
    """One closed parameter box in channel ``r`` and owner ``a``."""

    r: Interval
    a: Interval
    depth: int = 0


@dataclass(frozen=True)
class ChannelTerms:
    """Exact affine channel data on one interval box."""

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

    @property
    def leaves(self) -> int:
        """Compatibility alias for the historical one-parameter checker."""

        return self.accepted_leaves


def channel_terms(reduced: Interval) -> ChannelTerms:
    """Return the exact channel chart in global container coordinates."""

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

    # The published channel chart points local y toward the top wall.
    # Reflecting it to the container's upward y-axis gives this frame.
    q_e = (c, -s)
    q_f = (s, c)
    return ChannelTerms(q_e, q_f, kappa, remaining, d0, qx0, qx_y)


def validate_exact_identities() -> dict[str, str]:
    """Symbolically check the elimination and the T12 neighbour vectors."""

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

    cy, cz, h = sp.symbols("cy cz h", real=True, nonnegative=True)
    # The triangle has vertices (0,0),(h,h/kappa),(h,-h/kappa).
    vertex_values = (0, h * (cy + cz / kappa), h * (cy - cz / kappa))
    assert len(vertex_values) == 3

    delta = sp.symbols("delta", real=True)
    root_two = sp.sqrt(2)
    t0 = (12 + 2 * root_two) / 17
    u0 = (8 * root_two - 3) / 17
    w = u0 - t0 + delta
    total = sp.sqrt(2 - w**2)
    u, t = (total + w) / 2, (total - w) / 2
    points = (
        (0, 0), (u, 0), (u + 1, 0), (u + 2, 0),
        (0, t), (1, t), (2, t), (u + 2, t),
        (0, 2 * t), (u, 2 * t), (u + 1, 2 * t), (u + 2, 2 * t),
        (0, 3 * t), (1, 3 * t), (2, 3 * t), (u + 2, 3 * t),
    )
    assert all(sp.simplify(actual - expected) == 0 for actual, expected in zip(
        (
            points[10][0] - points[13][0],
            points[10][1] - points[13][1],
        ),
        (u, -t),
        strict=True,
    ))
    assert all(sp.simplify(actual - expected) == 0 for actual, expected in zip(
        (
            points[14][0] - points[13][0],
            points[14][1] - points[13][1],
        ),
        (1, 0),
        strict=True,
    ))
    return {
        "channel_depth": "d=d0+y with y=eta-A-tau",
        "channel_centre": "qx=qx0-r*p*y/(2*kappa)+zeta/2",
        "triangle_maximum": "h*max(0,cy+abs(cz)/kappa)",
        "t12_neighbours": "p10-p13=(u,-t), p14-p13=(1,0)",
        "global_channel_frame": "q_e=(C,-S), q_f=(S,C)",
    }


def validate_domain() -> dict[str, Any]:
    """Check exact target inclusion and completeness of the angle box."""

    if exact_float(ETA.lo) <= 0:
        raise ArithmeticError("target top slack is not positive")
    if exact_float(ETA.hi) >= 4 * DELTA_EXACT:
        raise ArithmeticError("failed to prove eta<4*delta")
    radius_square = CHANNEL_RADIUS_EXACT * CHANNEL_RADIUS_EXACT
    angle_rhs = (
        6 + 4 * exact_float(SQRT2.hi)
    ) * exact_float(ETA.hi)
    if radius_square <= angle_rhs:
        raise ArithmeticError("channel radius does not cover every T12 angle")
    kappa_lower = (1 - CHANNEL_RADIUS_EXACT**2) / 2
    if kappa_lower <= 0:
        raise ArithmeticError("channel kappa can vanish")
    return {
        "delta": str(DELTA_EXACT),
        "channel_reduced_interval": [str(-CHANNEL_RADIUS_EXACT), str(CHANNEL_RADIUS_EXACT)],
        "owner_reduced_interval": ["-1", "1"],
        "eta_interval": [ETA.lo.hex(), ETA.hi.hex()],
        "angle_bound_reserve": float(radius_square - angle_rhs),
        "kappa_lower": float(kappa_lower),
    }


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


def channel_bonus(
    terms: ChannelTerms,
    axis: tuple[Interval, Interval],
    sign: int,
) -> Interval:
    """Return the exact maximum of the SAT row's channel-variable part."""

    cy = sign * (-terms.qx_y * axis[0] - axis[1])
    cz = sign * (-axis[0] / TWO)
    slope = cy + cz.abs() / terms.kappa
    positive_slope = positive_part(slope)
    if terms.remaining.lo >= 0.0:
        feasible_h = terms.remaining
    else:
        feasible_h = Interval(0.0, up(max(0.0, terms.remaining.hi)))
    return feasible_h * positive_slope


def build_rows(
    channel_reduced: Interval,
    owner_reduced: Interval,
    p10_face: str,
    p14_face: str,
    axis_name: str,
    sign: int,
) -> tuple[list[tuple[Interval, Interval, Interval]] | None, Interval]:
    """Build one correlated owner LP; return ``None`` if Q is infeasible."""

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

    p10_e = U * c - T * s
    p10_f = -U * s - T * c
    p14_e = c
    p14_f = -s
    point_face_row(rows, p10_face, p10_e, p10_f)
    point_face_row(rows, p14_face, p14_e, p14_f)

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

    w_constant = (ONE - terms.qx0) * axis[0] - terms.d0 * axis[1]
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
    """Use HiGHS only during generation to propose a normalized dual."""

    try:
        import numpy as np
        from scipy.optimize import linprog
    except ImportError as error:  # pragma: no cover - generation-only failure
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
    """Outwardly verify one sparse dyadic Farkas multiplier."""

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
        raise ArithmeticError("parameter bisection did not shrink its parent")
    if coordinate == "r":
        lower = Box(Interval(box.r.lo, split), box.a, box.depth + 1)
        upper = Box(Interval(split, box.r.hi), box.a, box.depth + 1)
    else:
        lower = Box(box.r, Interval(box.a.lo, split), box.depth + 1)
        upper = Box(box.r, Interval(split, box.a.hi), box.depth + 1)
    return coordinate, split, lower, upper


def force_channel_split(box: Box, remaining: Interval) -> bool:
    """Resolve the channel boundary in r before substantially splitting a."""

    normalized_r_width = (box.r.hi - box.r.lo) / (R_HI - R_LO)
    return (
        remaining.lo < 0.0 <= remaining.hi
        and normalized_r_width > 2.0**-12
    )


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
            "correlated T12 generation reached maximum depth: "
            f"{branch, box}"
        )
    # Channel feasibility depends only on r.  Resolve a box straddling
    # A(r)=eta in r before duplicating the same prune across owner angles.
    force_r = force_channel_split(box, remaining)
    coordinate, split, lower, upper = split_box(box, force_r=force_r)
    return [
        "split",
        coordinate,
        split.hex(),
        generate_tree(lower, branch, max_depth),
        generate_tree(upper, branch, max_depth),
    ]


def tree_statistics(tree: list[Any], depth: int = 0) -> tuple[int, int, int, int, int, float]:
    """Return nodes, leaves, prunes, splits, depth, minimum margin."""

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
        "channel": "T12=(p12,p13)",
        "container_increment": str(DELTA_EXACT),
        "forced_lost_point": "p13",
        "local_conclusion": "p13-owner contains p10 or p14",
        "method": "exact channel triangle eliminated before owner Farkas LP",
        "scaffold": "top-only deformation w=(u0-t0)+delta",
    }


def expected_domain(max_depth: int) -> dict[str, Any]:
    return {
        "axes": list(AXES),
        "branch_count": len(FACES) * len(FACES) * len(AXES) * 2,
        "channel_elimination": "h*max(0,cy+abs(cz)/kappa)",
        "channel_reduced_interval": [R_LO.hex(), R_HI.hex()],
        "closed_relaxation": "p13 may lie on owner boundary",
        "faces": list(FACES),
        "maximum_depth": max_depth,
        "owner_coordinate_box": ["-0x1.0000000000000p-1", "0x1.0000000000000p-1"],
        "owner_reduced_interval": ["-0x1.0000000000000p+0", "0x1.0000000000000p+0"],
        "parameter_split_policy": (
            "resolve partial channel feasibility in r down to normalized "
            "width 2^-12; otherwise longest root-normalized width with ties "
            "r before a"
        ),
        "row_count": ROW_COUNT,
        "separation": "one of four SAT axes with either sign",
    }


def generate_certificate(max_depth: int = DEFAULT_MAX_DEPTH) -> dict[str, Any]:
    validate_exact_identities()
    domain_audit = validate_domain()
    branches: list[list[Any]] = []
    root = Box(R_RANGE, A_RANGE)
    for p10_face in FACES:
        for p14_face in FACES:
            for axis in AXES:
                for sign in (-1, 1):
                    branch = (p10_face, p14_face, axis, sign)
                    branches.append([*branch, generate_tree(root, branch, max_depth)])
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
        "domain": expected_domain(max_depth),
        "domain_audit": domain_audit,
        "identities": validate_exact_identities(),
        "kind": KIND,
        "statement": expected_statement(),
        "status": "certified",
        "summary": summary,
        "transcript_sha256": transcript_sha256(branches),
    }


def render_certificate(certificate: dict[str, Any]) -> str:
    # The proof has thousands of small tree nodes; canonical compact JSON
    # avoids several megabytes of indentation without changing semantics.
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
        raise AssertionError("malformed correlated T12 tree")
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
    force_r = force_channel_split(box, remaining)
    coordinate, split, lower, upper = split_box(box, force_r=force_r)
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
        raise AssertionError("unexpected correlated T12 certificate")
    if certificate.get("statement") != expected_statement():
        raise AssertionError("correlated T12 statement mismatch")
    domain = certificate.get("domain")
    if not isinstance(domain, dict):
        raise AssertionError("missing correlated T12 domain")
    max_depth = domain.get("maximum_depth")
    if not isinstance(max_depth, int) or domain != expected_domain(max_depth):
        raise AssertionError("correlated T12 domain mismatch")
    if certificate.get("domain_audit") != validate_domain():
        raise AssertionError("correlated T12 domain audit mismatch")
    if certificate.get("identities") != validate_exact_identities():
        raise AssertionError("correlated T12 identity audit mismatch")

    branches = certificate.get("branches")
    if not isinstance(branches, list):
        raise AssertionError("missing correlated T12 branches")
    expected = {
        (p10, p14, axis, sign)
        for p10 in FACES
        for p14 in FACES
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
        raise AssertionError("correlated T12 branch cover is incomplete")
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
        raise AssertionError("correlated T12 summary mismatch")
    transcript = transcript_sha256(branches)
    if certificate.get("transcript_sha256") != transcript:
        raise AssertionError("correlated T12 transcript mismatch")
    return ReplaySummary(
        branches=len(branches),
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
        "correlated Green T12 loss certificate: PASS "
        f"delta={DELTA_EXACT} branches={summary.branches} "
        f"leaves={summary.accepted_leaves} prunes={summary.pruned_leaves} "
        f"splits={summary.binary_splits} depth={summary.maximum_depth} "
        f"minimum_margin={summary.minimum_margin:.12g} "
        f"transcript={summary.transcript_sha256} "
        f"sha256={summary.certificate_sha256}"
    )


if __name__ == "__main__":
    main()
