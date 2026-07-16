#!/usr/bin/env python3
"""Certify the conditional ``T12 + L1 => p8 lost`` residual lemma.

This is the four-variable certificate for the third Endpoint-A escape at
``delta=1/250``.  Let ``Q`` be a square in the closed T12 channel and let
``D`` be the canonical singleton owner of p12 in one of the two residual
Q--D branches.  Thus p8 leaves ``D`` through ``f-`` and Q--D separates on
either ``-e_D`` or ``-f_Q``.  Let ``F`` be an L1=(p5,p9)-threaded square.

The checker proves that p8 cannot also have a singleton owner ``S`` which
excludes p4 and is interior-disjoint from both ``D`` and ``F``.  It deliberately
does not use Q--S, D--F, or Q--F disjointness, nor any exclusion from ``S``
other than p4.

For fixed angle parameters the linear variables are the local coordinates
of p12 in ``D`` and p8 in ``S``.  The exact T12 channel triangle occurs only
in the Q--D row and is support-eliminated there.  The exact L1 translation
rectangle occurs only in the F--S row and is support-eliminated there.  The
512 roots are

    2 Q--D choices * 8 D--S choices * 8 F--S choices * 4 p4 faces.

Generation uses SciPy only to propose sparse dyadic Farkas multipliers.
Normal replay verifies the stored tree using outward binary64 intervals and
imports no optimizer.  This is a target-specific local certificate, not an
atlas source.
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
from typing import Any

import s17_green_t12_l1_cohit_correlated as core


ROOT = Path(__file__).resolve().parents[1]
KIND = "s17_green_t12_l1_p8_loss_correlated_farkas_v1"
DEFAULT_CERTIFICATE = (
    ROOT
    / "doc"
    / "certificates"
    / "s17-green-t12-l1-p8-loss-correlated.cert.json"
)

DELTA_EXACT = Fraction(1, 250)
# The full delta=.004 T12 channel reaches 0.2404995920...; 6/25 is just
# short of it.  The shared parent chart therefore uses the safe rational
# cutoff 241/1000.  This local lemma itself only uses r<=183/1000.
CHANNEL_RADIUS_EXACT = Fraction(241, 1000)
R_WINDOW_EXACT = (Fraction(3, 20), Fraction(183, 1000))
A12_WINDOW_EXACT = (Fraction(-19, 100), Fraction(-3, 25))
DEFAULT_MAX_DEPTH = 36

PARAMETERS = core.ProofParameters(DELTA_EXACT, CHANNEL_RADIUS_EXACT)
GEOMETRY = core.make_geometry(PARAMETERS)
Interval = core.Interval
ZERO, HALF, ONE, TWO = core.ZERO, core.HALF, core.ONE, core.TWO
R_RANGE = Interval(
    core.lower_float(R_WINDOW_EXACT[0]),
    core.upper_float(R_WINDOW_EXACT[1]),
)
A_RANGE = Interval(
    core.lower_float(A12_WINDOW_EXACT[0]),
    core.upper_float(A12_WINDOW_EXACT[1]),
)
B_RANGE = Interval(-1.0, 1.0)
Z_RANGE = Interval(-GEOMETRY.zmax.hi, GEOMETRY.zmax.hi)

QD_CHOICES = (("owner_e", -1), ("q_f", -1))
DS_AXES = ("d_e", "d_f", "s_e", "s_f")
FS_AXES = ("s_e", "s_f", "f_n", "f_s")
FACES = ("e+", "e-", "f+", "f-")
SIGNS = (-1, 1)
NVAR = 4
VARIABLES = ("alpha", "beta", "gamma", "theta")
ROW_COUNT = 21
# The whole r interval is retained at every leaf.  All but four roots also
# retain the whole z interval; the listed F--S boundary roots need z.
DEFAULT_SPLIT_COORDINATES = ("b", "a")
EXCEPTIONAL_Z_BRANCHES = frozenset(
    (
        qd_axis,
        qd_sign,
        ds_axis,
        -1,
        "f_s",
        1,
        "e-",
    )
    for qd_axis, qd_sign in QD_CHOICES
    for ds_axis in ("d_f", "s_f")
)


def interval_hex(value: Interval) -> list[str]:
    return [value.lo.hex(), value.hi.hex()]


def midpoint(value: Interval) -> float:
    return value.lo / 2.0 + value.hi / 2.0


def exact(value: float) -> Interval:
    return core.exact(value)


def frame(reduced: Interval) -> tuple[
    tuple[Interval, Interval], tuple[Interval, Interval]
]:
    c, s = core.orientation(reduced)
    return (c, s), (-s, c)


def owner_frame(reduced: Interval) -> tuple[
    tuple[Interval, Interval], tuple[Interval, Interval], Interval
]:
    """Return the frame and its exact common axis-aligned half-width."""

    total = core.sqrt_interval(TWO - core.square_interval(reduced))
    c, s = (total + reduced) / TWO, (total - reduced) / TWO
    return (c, s), (-s, c), total / TWO


def relative_owner_frame(
    first_reduced: Interval, second_reduced: Interval
) -> tuple[Interval, Interval]:
    """Return ``(e1.e2, f1.e2)`` without losing frame correlations."""

    first_total = core.sqrt_interval(TWO - core.square_interval(first_reduced))
    second_total = core.sqrt_interval(TWO - core.square_interval(second_reduced))
    cosine = (
        first_total * second_total + first_reduced * second_reduced
    ) / TWO
    sine = (
        first_reduced * second_total - first_total * second_reduced
    ) / TWO
    return cosine, sine


def ivec(values: dict[int, Interval | float] | None = None) -> list[Interval]:
    result = [ZERO for _ in range(NVAR)]
    if values:
        for index, value in values.items():
            result[index] = value if isinstance(value, Interval) else exact(value)
    return result


def add_row(
    rows: list[tuple[Interval, ...]],
    coefficients: list[Interval] | tuple[Interval, ...],
    rhs: Interval | float,
) -> None:
    if len(coefficients) != NVAR:
        raise AssertionError("wrong coefficient count")
    rows.append(
        tuple(coefficients)
        + (rhs if isinstance(rhs, Interval) else exact(float(rhs)),)
    )


def scale(vector: list[Interval], scalar: Interval) -> list[Interval]:
    return [scalar * value for value in vector]


def point_face_row(
    rows: list[tuple[Interval, ...]],
    displacement: tuple[Interval, Interval],
    owner_e: tuple[Interval, Interval],
    owner_f: tuple[Interval, Interval],
    face: str,
    offset: int,
) -> None:
    """Add one closed face through which a point leaves an owner square."""

    de = core.dot(displacement, owner_e)
    df = core.dot(displacement, owner_f)
    coefficients = ivec()
    if face == "e+":
        coefficients[offset] = -ONE
        rhs = de - HALF
    elif face == "e-":
        coefficients[offset] = ONE
        rhs = -HALF - de
    elif face == "f+":
        coefficients[offset + 1] = -ONE
        rhs = df - HALF
    elif face == "f-":
        coefficients[offset + 1] = ONE
        rhs = -HALF - df
    else:
        raise ValueError(face)
    add_row(rows, coefficients, rhs)


def add_owner_containment(
    rows: list[tuple[Interval, ...]],
    reference: tuple[Interval, Interval],
    owner_e: tuple[Interval, Interval],
    owner_f: tuple[Interval, Interval],
    halfwidth: Interval,
    offset: int,
) -> None:
    """Contain the owner whose centre is ``reference-alpha*e-beta*f``."""

    c, s = owner_e
    px, py = reference
    add_row(rows, ivec({offset: c, offset + 1: -s}), px - halfwidth)
    add_row(
        rows,
        ivec({offset: -c, offset + 1: s}),
        GEOMETRY.container_side - halfwidth - px,
    )
    add_row(rows, ivec({offset: s, offset + 1: c}), py - halfwidth)
    add_row(
        rows,
        ivec({offset: -s, offset + 1: -c}),
        GEOMETRY.container_side - halfwidth - py,
    )


def p12_rows(
    r: Interval,
    a: Interval,
    qd_choice: tuple[str, int],
) -> tuple[list[tuple[Interval, ...]] | None, Interval]:
    """Build the canonical p12-owner rows with exact channel elimination.

    This is the Endpoint-A ``p12_rows`` system specialised to the grouped
    residual face p8=f- and to one of its two surviving Q--D axes.
    """

    terms = core.channel_terms(GEOMETRY, r)
    if terms.remaining.hi < 0.0:
        return None, terms.remaining
    d_e, d_f, d_halfwidth = owner_frame(a)
    rows: list[tuple[Interval, ...]] = []

    for index in (0, 1):
        unit = ivec({index: ONE})
        add_row(rows, unit, HALF)
        add_row(rows, scale(unit, -ONE), HALF)

    mx = core.SQRT2 - GEOMETRY.t / TWO
    p12 = (mx, GEOMETRY.my + 3.0 * GEOMETRY.t)
    add_owner_containment(rows, p12, d_e, d_f, d_halfwidth, 0)

    # p8-p12=(0,-t), and p8 leaves D through the canonical f- face.
    p8_minus_p12 = (ZERO, -GEOMETRY.t)
    point_face_row(rows, p8_minus_p12, d_e, d_f, "f-", 0)

    axis_name, sign = qd_choice
    if axis_name == "owner_e":
        axis, ev, fv = d_e, ONE, ZERO
        radius = HALF + (
            core.dot(terms.q_e, axis).abs()
            + core.dot(terms.q_f, axis).abs()
        ) / TWO
    elif axis_name == "q_f":
        axis = terms.q_f
        ev, fv = core.dot(d_e, axis), core.dot(d_f, axis)
        radius = HALF + (ev.abs() + fv.abs()) / TWO
    else:
        raise ValueError(axis_name)
    sigma = exact(float(sign))
    w = (-terms.qx0, -terms.d0)
    add_row(
        rows,
        ivec({0: sigma * ev, 1: sigma * fv}),
        sigma * core.dot(w, axis)
        - radius
        + core.channel_bonus(terms, axis, sign),
    )
    if len(rows) != 10:
        raise AssertionError(f"unexpected p12 row count: {len(rows)}")
    return rows, terms.remaining


def add_ds_separator(
    rows: list[tuple[Interval, ...]],
    d_e: tuple[Interval, Interval],
    d_f: tuple[Interval, Interval],
    s_e: tuple[Interval, Interval],
    s_f: tuple[Interval, Interval],
    relative_cosine: Interval,
    relative_sine: Interval,
    axis_name: str,
    sign: int,
) -> None:
    """Add ``sign*(cS-cD).axis >= R_D+R_S`` as a ``<=`` row."""

    if axis_name == "d_e":
        axis = d_e
        projections = (ONE, ZERO, relative_cosine, -relative_sine)
    elif axis_name == "d_f":
        axis = d_f
        projections = (ZERO, ONE, relative_sine, relative_cosine)
    elif axis_name == "s_e":
        axis = s_e
        projections = (relative_cosine, relative_sine, ONE, ZERO)
    elif axis_name == "s_f":
        axis = s_f
        projections = (-relative_sine, relative_cosine, ZERO, ONE)
    else:
        raise ValueError(axis_name)
    radius = sum((value.abs() for value in projections), ZERO) / TWO
    sigma = exact(float(sign))
    displacement = (ZERO, -GEOMETRY.t)  # p8-p12
    add_row(
        rows,
        [
            -sigma * projections[0],
            -sigma * projections[1],
            sigma * projections[2],
            sigma * projections[3],
        ],
        sigma * core.dot(displacement, axis) - radius,
    )


def add_fs_separator(
    rows: list[tuple[Interval, ...]],
    s_e: tuple[Interval, Interval],
    s_f: tuple[Interval, Interval],
    z: Interval,
    axis_name: str,
    sign: int,
) -> None:
    """Eliminate the exact L1 rectangle from the F--S SAT clause."""

    f_n, f_s, x_bound, y_bound = core.l1_frame(GEOMETRY, z)
    relative_cosine = core.dot(s_e, f_n)
    relative_sine = core.dot(s_f, f_n)
    if axis_name == "s_e":
        axis = s_e
        se, sf = ONE, ZERO
        nv, sv = relative_cosine, -relative_sine
    elif axis_name == "s_f":
        axis = s_f
        se, sf = ZERO, ONE
        nv, sv = relative_sine, relative_cosine
    elif axis_name == "f_n":
        axis = f_n
        se, sf = relative_cosine, relative_sine
        nv, sv = ONE, ZERO
    elif axis_name == "f_s":
        axis = f_s
        se, sf = -relative_sine, relative_cosine
        nv, sv = ZERO, ONE
    else:
        raise ValueError(axis_name)
    radius = (se.abs() + sf.abs() + nv.abs() + sv.abs()) / TWO
    rectangle_support = core.l1_rectangle_bonus(
        nv, sv, x_bound, y_bound
    )
    # p8-midpoint(L1)=(-(1+u)/2,t/2).
    offset = (-(ONE + GEOMETRY.u) / TWO, GEOMETRY.t / TWO)
    sigma = exact(float(sign))
    add_row(
        rows,
        ivec({2: sigma * se, 3: sigma * sf}),
        sigma * core.dot(offset, axis) - radius + rectangle_support,
    )


def build_rows(
    box: "Box",
    branch: tuple[str, int, str, int, str, int, str],
) -> tuple[list[tuple[Interval, ...]] | None, Interval]:
    qd_axis, qd_sign, ds_axis, ds_sign, fs_axis, fs_sign, p4_face = branch
    rows, remaining = p12_rows(box.r, box.a, (qd_axis, qd_sign))
    if rows is None:
        return None, remaining
    d_e, d_f, _ = owner_frame(box.a)
    s_e, s_f, s_halfwidth = owner_frame(box.b)

    for index in (2, 3):
        unit = ivec({index: ONE})
        add_row(rows, unit, HALF)
        add_row(rows, scale(unit, -ONE), HALF)

    mx = core.SQRT2 - GEOMETRY.t / TWO
    p8 = (mx, GEOMETRY.my + 2.0 * GEOMETRY.t)
    add_owner_containment(rows, p8, s_e, s_f, s_halfwidth, 2)

    # A singleton p8 owner excludes p4, with p4-p8=(0,-t).
    point_face_row(rows, (ZERO, -GEOMETRY.t), s_e, s_f, p4_face, 2)
    relative_cosine, relative_sine = relative_owner_frame(box.a, box.b)
    add_ds_separator(
        rows,
        d_e,
        d_f,
        s_e,
        s_f,
        relative_cosine,
        relative_sine,
        ds_axis,
        ds_sign,
    )
    add_fs_separator(rows, s_e, s_f, box.z, fs_axis, fs_sign)
    if len(rows) != ROW_COUNT:
        raise AssertionError(f"unexpected row count: {len(rows)}")
    return rows, remaining


def branches() -> list[tuple[str, int, str, int, str, int, str]]:
    return [
        (qd_axis, qd_sign, ds_axis, ds_sign, fs_axis, fs_sign, face)
        for qd_axis, qd_sign in QD_CHOICES
        for ds_axis in DS_AXES
        for ds_sign in SIGNS
        for fs_axis in FS_AXES
        for fs_sign in SIGNS
        for face in FACES
    ]


@dataclass(frozen=True)
class Box:
    r: Interval
    a: Interval
    b: Interval
    z: Interval
    depth: int = 0


def root_box() -> Box:
    return Box(R_RANGE, A_RANGE, B_RANGE, Z_RANGE)


def sample_box(box: Box) -> Box:
    return Box(
        exact(midpoint(box.r)),
        exact(midpoint(box.a)),
        exact(midpoint(box.b)),
        exact(midpoint(box.z)),
        box.depth,
    )


def discover_weights(
    box: Box,
    branch: tuple[str, int, str, int, str, int, str],
) -> list[list[Any]] | None:
    """Propose a sparse midpoint Farkas multiplier (generation only)."""

    try:
        import numpy as np
        from scipy.optimize import linprog
    except ImportError as error:  # pragma: no cover - generation environment
        raise RuntimeError("certificate generation requires numpy and scipy") from error

    rows, _ = build_rows(sample_box(box), branch)
    if rows is None:
        return None
    matrix = np.asarray(
        [[midpoint(value) for value in row[:-1]] for row in rows]
    )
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
    weights = [0.0 if value < 1.0e-14 else max(0.0, float(value))
               for value in result.x]
    return [[index, value.hex()] for index, value in enumerate(weights) if value]


def replay_weights(
    rows: list[tuple[Interval, ...]], sparse: list[list[Any]]
) -> float:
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
    # Every local coordinate lies in [-1/2,1/2].  Allowing a small residual
    # and adding its exact box support makes replay robust to dyadic weights.
    support = sum((residual.abs() for residual in residuals), ZERO) / TWO
    defect = rhs_sum + support
    if defect.hi >= 0.0:
        raise AssertionError(f"nonnegative interval Farkas defect: {defect}")
    return -defect.hi


def certify_with_weights(
    box: Box,
    branch: tuple[str, int, str, int, str, int, str],
    sparse: list[list[Any]] | None,
) -> tuple[float, list[list[Any]]] | None:
    if sparse is None:
        return None
    rows, _ = build_rows(box, branch)
    if rows is None:
        return None
    try:
        return replay_weights(rows, sparse), sparse
    except AssertionError:
        return None


ROOT_RANGES = {"r": R_RANGE, "a": A_RANGE, "b": B_RANGE, "z": Z_RANGE}


def normalized_width(box: Box, coordinate: str) -> float:
    value = getattr(box, coordinate)
    root = ROOT_RANGES[coordinate]
    return (value.hi - value.lo) / (root.hi - root.lo)


def split_coordinates(
    branch: tuple[str, int, str, int, str, int, str]
) -> tuple[str, ...]:
    return (
        (*DEFAULT_SPLIT_COORDINATES, "z")
        if branch in EXCEPTIONAL_Z_BRANCHES
        else DEFAULT_SPLIT_COORDINATES
    )


def split_box(
    box: Box,
    branch: tuple[str, int, str, int, str, int, str],
) -> tuple[str, float, Box, Box]:
    coordinates = split_coordinates(branch)
    coordinate = max(
        coordinates,
        key=lambda name: (
            normalized_width(box, name),
            -coordinates.index(name),
        ),
    )
    value = getattr(box, coordinate)
    split = value.lo / 2.0 + value.hi / 2.0
    if not value.lo < split < value.hi:
        raise ArithmeticError("parameter bisection did not shrink")
    lower_fields = {name: getattr(box, name) for name in ROOT_RANGES}
    upper_fields = dict(lower_fields)
    lower_fields[coordinate] = Interval(value.lo, split)
    upper_fields[coordinate] = Interval(split, value.hi)
    return (
        coordinate,
        split,
        Box(**lower_fields, depth=box.depth + 1),
        Box(**upper_fields, depth=box.depth + 1),
    )


def generate_tree(
    box: Box,
    branch: tuple[str, int, str, int, str, int, str],
    max_depth: int,
    inherited: list[list[Any]] | None = None,
) -> list[Any]:
    rows, remaining = build_rows(box, branch)
    if rows is None:
        return ["prune", remaining.hi.hex()]
    certified = certify_with_weights(box, branch, inherited)
    proposal = inherited
    if certified is None:
        proposal = discover_weights(box, branch)
        certified = certify_with_weights(box, branch, proposal)
    if certified is not None:
        margin, sparse = certified
        return ["leaf", margin.hex(), sparse]
    if box.depth >= max_depth:
        raise RuntimeError(f"maximum depth at {branch=} {box=}")
    coordinate, split, lower, upper = split_box(box, branch)
    return [
        "split",
        coordinate,
        split.hex(),
        generate_tree(lower, branch, max_depth, proposal),
        generate_tree(upper, branch, max_depth, proposal),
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
    branch: tuple[str, int, str, int, str, int, str],
    max_depth: int,
) -> tuple[int, int, int, int, int, float]:
    if not isinstance(tree, list) or not tree:
        raise AssertionError("malformed p8-loss tree")
    if tree[0] == "prune":
        if len(tree) != 2:
            raise AssertionError("malformed prune")
        rows, remaining = build_rows(box, branch)
        stored = parse_hex(tree[1], "prune upper")
        if rows is not None or remaining.hi >= 0.0 or stored != remaining.hi:
            raise AssertionError("invalid channel prune")
        return 1, 0, 1, 0, box.depth, math.inf
    if tree[0] == "leaf":
        if len(tree) != 3:
            raise AssertionError("malformed leaf")
        rows, _ = build_rows(box, branch)
        if rows is None:
            raise AssertionError("leaf in an infeasible channel box")
        margin = replay_weights(rows, tree[2])
        if parse_hex(tree[1], "leaf margin") != margin:
            raise AssertionError("leaf margin mismatch")
        return 1, 1, 0, 0, box.depth, margin
    if tree[0] != "split" or len(tree) != 5 or box.depth >= max_depth:
        raise AssertionError("malformed split")
    coordinate, split, lower, upper = split_box(box, branch)
    if tree[1] != coordinate or parse_hex(tree[2], "split point") != split:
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


def validate_domain() -> dict[str, Any]:
    """Audit the exact target and the restricted Endpoint-A handoff box."""

    if GEOMETRY.parameters != PARAMETERS:
        raise ArithmeticError("geometry parameter mismatch")
    if not core.exact_float(GEOMETRY.delta.lo) <= DELTA_EXACT <= core.exact_float(
        GEOMETRY.delta.hi
    ):
        raise ArithmeticError("delta interval misses exact target")
    if R_WINDOW_EXACT[1] > CHANNEL_RADIUS_EXACT:
        raise ArithmeticError("residual r window exceeds declared radius")
    if GEOMETRY.eta.lo <= 0.0:
        raise ArithmeticError("target top slack is not positive")
    if not 1.0 < GEOMETRY.defect_length.lo <= GEOMETRY.defect_length.hi < math.sqrt(2.0):
        raise ArithmeticError("invalid L1 defect length")
    if not 0.0 < GEOMETRY.zmax.lo <= GEOMETRY.zmax.hi < 1.0:
        raise ArithmeticError("invalid L1 sine range")
    terms = core.channel_terms(GEOMETRY, R_RANGE)
    if terms.remaining.lo <= 0.0:
        raise ArithmeticError("restricted channel box is not uniformly feasible")
    radius_square = CHANNEL_RADIUS_EXACT**2
    kappa_lower = (1 - radius_square) / 2
    if kappa_lower <= 0:
        raise ArithmeticError("channel kappa can vanish")
    x = Interval(0.0, core.upper_float(radius_square))
    p = core.sqrt_interval(TWO - x)
    denominator = core.SQRT2 + p
    derivative = HALF - ONE / denominator - x / (
        TWO * p * denominator * denominator
    )
    if derivative.lo <= 0.0:
        raise ArithmeticError("channel angular cost is not increasing")
    radius_boundary = core.channel_terms(
        GEOMETRY, core.rational_interval(CHANNEL_RADIUS_EXACT)
    ).remaining
    if radius_boundary.hi >= 0.0:
        raise ArithmeticError("declared channel radius does not cover the channel")
    return {
        "a12_reduced_interval": [str(value) for value in A12_WINDOW_EXACT],
        "channel_angular_cost_derivative": interval_hex(derivative),
        "channel_boundary_remaining": interval_hex(radius_boundary),
        "channel_radius": str(CHANNEL_RADIUS_EXACT),
        "channel_radius_role": "safe parent-chart cutoff; local rows use only the residual r window",
        "channel_remaining_on_root": interval_hex(terms.remaining),
        "delta": str(DELTA_EXACT),
        "eta_interval": interval_hex(GEOMETRY.eta),
        "kappa_lower_on_declared_radius": str(kappa_lower),
        "l1_defect_length": interval_hex(GEOMETRY.defect_length),
        "l1_z_interval": interval_hex(Z_RANGE),
        "r_reduced_interval": [str(value) for value in R_WINDOW_EXACT],
    }


def validate_identities() -> dict[str, Any]:
    """Symbolically audit the owner-centre and SAT-row signs."""

    base = core.validate_exact_identities()
    sp = core.sp
    sigma, radius = sp.symbols("sigma radius", real=True)
    delta, d, s = sp.symbols("delta d s", real=True)
    # cS-cD=delta+d-s.  The stored <= row is -sigma*d+sigma*s
    # <= sigma*delta-radius.
    ds_gap = sigma * (delta + d - s) - radius
    ds_row_slack = sigma * delta - radius - (-sigma * d + sigma * s)
    assert sp.expand(ds_gap - ds_row_slack) == 0

    offset, translation = sp.symbols("offset translation", real=True)
    # cS-cF=offset-s-translation.  Moving s left leaves -sigma*translation
    # on the right, whose maximum on the symmetric rectangle is its support.
    fs_gap = sigma * (offset - s - translation) - radius
    fs_row_slack = sigma * offset - radius - sigma * s - sigma * translation
    assert sp.expand(fs_gap - fs_row_slack) == 0

    t, u = sp.symbols("t u", real=True)
    p12 = sp.Matrix([0, 3 * t])
    p8 = sp.Matrix([0, 2 * t])
    p4 = sp.Matrix([0, t])
    assert p8 - p12 == sp.Matrix([0, -t])
    assert p4 - p8 == sp.Matrix([0, -t])
    midpoint_l1 = sp.Matrix([(1 + u) / 2, sp.Rational(3, 2) * t])
    assert p8 - midpoint_l1 == sp.Matrix([-(1 + u) / 2, t / 2])

    # Both owner_frame and l1_frame are right-handed orthonormal frames.
    # Hence two scalar products determine the whole relative projection
    # matrix used in the interval rows.
    c1, s1, c2, s2 = sp.symbols("c1 s1 c2 s2", real=True)
    e1, f1 = sp.Matrix([c1, s1]), sp.Matrix([-s1, c1])
    e2, f2 = sp.Matrix([c2, s2]), sp.Matrix([-s2, c2])
    relative_c, relative_s = e1.dot(e2), f1.dot(e2)
    assert sp.expand(e1.dot(f2) + relative_s) == 0
    assert sp.expand(f1.dot(f2) - relative_c) == 0

    p, reduced = sp.symbols("p reduced", real=True)
    c_owner, s_owner = (p + reduced) / 2, (p - reduced) / 2
    assert sp.expand(c_owner + s_owner - p) == 0
    return {
        "base_eliminations": base,
        "d_s_row": (
            "-sigma*(D local projection)+sigma*(S local projection) "
            "<= sigma*(p8-p12).v-radius"
        ),
        "f_s_row": (
            "sigma*(S local projection) <= sigma*(p8-midpoint(L1)).v-"
            "radius+rectangle_support"
        ),
        "l1_offset": "p8-midpoint(p5,p9)=(-(1+u)/2,t/2)",
        "point_offsets": ["p8-p12=(0,-t)", "p4-p8=(0,-t)"],
        "relative_frame": (
            "if C=e1.e2 and S=f1.e2 then e1.f2=-S and f1.f2=C"
        ),
        "owner_halfwidth": "(c+s)/2=sqrt(2-reduced^2)/2",
    }


def expected_statement() -> dict[str, Any]:
    return {
        "channel": "closed T12=(p12,p13) channel",
        "channel_radius": str(CHANNEL_RADIUS_EXACT),
        "conclusion": "p8 has no singleton owner S",
        "container_increment": str(DELTA_EXACT),
        "hypotheses": [
            "r lies in the closed Endpoint-A middle slab",
            "D is a contained canonical p12 owner and p8 leaves D through f-",
            "Q--D uses one of the two residual signed SAT choices",
            "F is an L1=(p5,p9)-threaded square",
            "S is a contained p8 owner excluding p4",
            "D--S and F--S are interior-disjoint",
        ],
        "method": (
            "four-variable outward-interval Farkas proof with exact channel-"
            "triangle and L1-rectangle elimination"
        ),
        "residual_qd_choices": [list(choice) for choice in QD_CHOICES],
    }


def expected_domain(max_depth: int) -> dict[str, Any]:
    return {
        "branch_count": 512,
        "closed_relaxations": [
            "p12 and p8 may lie on their owner boundaries",
            "p8 and p4 may lie on the selected escape faces",
            "interior-disjoint squares may touch",
        ],
        "d_s_axes": list(DS_AXES),
        "dropped_conditions": [
            "Q--S disjointness",
            "D--F disjointness",
            "Q--F disjointness",
            "containment of Q and F beyond their exact charts",
            "every S point-exclusion except p4",
        ],
        "f_s_axes": list(FS_AXES),
        "exceptional_z_split_branches": [
            list(branch) for branch in sorted(EXCEPTIONAL_Z_BRANCHES)
        ],
        "maximum_depth": max_depth,
        "owner_coordinate_box": ["-0x1.0000000000000p-1", "0x1.0000000000000p-1"],
        "p4_escape_faces": list(FACES),
        "parameter_boxes": {
            "a12": interval_hex(A_RANGE),
            "b8": interval_hex(B_RANGE),
            "l1_z": interval_hex(Z_RANGE),
            "r": interval_hex(R_RANGE),
        },
        "proof_parameters": {
            "channel_radius": str(CHANNEL_RADIUS_EXACT),
            "delta": str(DELTA_EXACT),
            "reuse_policy": "exact target only",
        },
        "qd_choices": [list(choice) for choice in QD_CHOICES],
        "row_count": ROW_COUNT,
        "split_policy": (
            "retain the full r interval; normally retain full z and split the "
            "longest owner-angle width (ties b before a); in the four explicit "
            "exceptional roots also admit z after b and a"
        ),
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
    selected: list[tuple[int, tuple[str, int, str, int, str, int, str]]],
    max_depth: int,
) -> list[list[Any]]:
    """Generate a branch batch in a disposable optimizer process."""

    if not selected:
        return []
    root = root_box()
    if not hasattr(os, "fork"):
        return [
            [index, list(branch), generate_tree(root, branch, max_depth)]
            for index, branch in selected
        ]
    read_fd, write_fd = os.pipe()
    process_id = os.fork()
    if process_id == 0:  # pragma: no cover - exercised through parent process
        os.close(read_fd)
        try:
            payload: dict[str, Any] = {
                "ok": [
                    [index, list(branch), generate_tree(root, branch, max_depth)]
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
        raise RuntimeError(f"generation worker exited with status {status}")
    payload = json.loads(b"".join(chunks))
    if "error" in payload:
        raise RuntimeError(str(payload["error"]))
    records = payload.get("ok")
    if not isinstance(records, list):
        raise TypeError(type(records))
    return records


def generate_certificate(max_depth: int = DEFAULT_MAX_DEPTH) -> dict[str, Any]:
    domain_audit = validate_domain()
    identities = validate_identities()
    manifest = branches()
    indexed = list(enumerate(manifest))
    records: list[list[Any]] = []
    for start in range(0, len(indexed), 8):
        records.extend(generate_record_batch(indexed[start : start + 8], max_depth))
    rows = [tree_statistics(record[2]) for record in records]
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


def replay_certificate(path: Path = DEFAULT_CERTIFICATE) -> ReplaySummary:
    recorded_text = path.read_text(encoding="utf-8")
    certificate = json.loads(recorded_text)
    if recorded_text != render_certificate(certificate):
        raise AssertionError("certificate is not in canonical byte format")
    if certificate.get("kind") != KIND or certificate.get("status") != "certified":
        raise AssertionError("unexpected p8-loss certificate")
    if certificate.get("statement") != expected_statement():
        raise AssertionError("p8-loss statement mismatch")
    domain = certificate.get("domain")
    if not isinstance(domain, dict):
        raise AssertionError("missing p8-loss domain")
    max_depth = domain.get("maximum_depth")
    if not isinstance(max_depth, int) or domain != expected_domain(max_depth):
        raise AssertionError("p8-loss domain mismatch")
    if certificate.get("domain_audit") != validate_domain():
        raise AssertionError("p8-loss domain audit mismatch")
    if certificate.get("identities") != validate_identities():
        raise AssertionError("p8-loss identity audit mismatch")

    expected_branches = branches()
    records = certificate.get("records")
    if not isinstance(records, list) or len(records) != len(expected_branches):
        raise AssertionError("incomplete p8-loss branch list")
    root = root_box()
    stats = []
    for index, (record, branch) in enumerate(
        zip(records, expected_branches, strict=True)
    ):
        if not isinstance(record, list) or len(record) != 3:
            raise AssertionError("malformed p8-loss record")
        stored_index, stored_branch, tree = record
        if stored_index != index or stored_branch != list(branch):
            raise AssertionError("p8-loss branch order mismatch")
        stats.append(replay_tree(tree, root, branch, max_depth))
    summary = summary_from_stats(records, stats)
    if certificate.get("summary") != summary:
        raise AssertionError("p8-loss summary mismatch")
    transcript = transcript_sha256(records)
    if certificate.get("transcript_sha256") != transcript:
        raise AssertionError("p8-loss transcript mismatch")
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
        "correlated Green T12+L1 conditional p8-loss certificate: PASS "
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
