#!/usr/bin/env python3
"""Certify the disjunctive endpoint loss forced by a deformed Green R0 tube.

At the increment recorded in a certificate, let ``F`` be a unit square
threaded by ``R0=p2p6``.  Suppose that a contained unit square ``D`` contains
``p2`` and is interior-disjoint from ``F``.  This checker proves that there is
no unit square ``E`` which

* contains ``p1`` in its interior,
* is interior-disjoint from ``D``, and
* avoids both ``p0`` and ``p4`` in its interior.

The relaxation deliberately does not require ``E`` to be contained or to be
disjoint from ``F``.  If both ``p2`` and ``p1`` had singleton owners in a
packing, those owners would supply the forbidden ``D,E``.  Hence an R0 tube
forces ``p2`` or ``p1`` to be lost.  Inversion of the scaffold gives the
companion statement that an L2 tube forces ``p13`` or ``p14`` to be lost.

Use the exact threaded-rhombus chart

    c_F = (a,t)/2 + x*n + y*s,
    |x| <= (d*q-1)/2,  |y| <= (D*q-1)/2,

where ``z=sin(beta)``, ``q=sqrt(1-z^2)``, and ``n,s`` are the square
axes.  For fixed orientations and an F--D separating axis, ``x,y`` occur in
only that row and are eliminated exactly by the rectangle support function

    |n.v|*X(z) + |s.v|*Y(z).

There are eight signed separating-axis choices for F--D, eight for D--E,
and four escape faces for each of p0,p4: 1024 branches.  After eliminating
the F translation, each branch is a thirteen-row linear system in the four
owner coordinates.  Generation uses SciPy only to propose sparse Farkas
multipliers.  Normal replay checks the complete three-orientation cover with
outward-rounded binary64 intervals and imports no optimizer.

This is a standalone local proof certificate, not an atlas bound source.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
import os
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


KIND = "s17_green_r0_disjunctive_loss_correlated_farkas_v1"
ROOT = Path(__file__).resolve().parents[1]
DEFAULT_CERTIFICATE = (
    ROOT
    / "doc"
    / "certificates"
    / "s17-green-r0-disjunctive-loss-correlated.cert.json"
)
DEFAULT_INCREMENT = Fraction(31, 10_000)
DEFAULT_MAX_DEPTH = 28
FD_AXES = ("d_e", "d_f", "f_n", "f_s")
DE_AXES = ("d_e", "d_f", "e_e", "e_f")
FACES = ("e+", "e-", "f+", "f-")
SPLIT_COORDINATES = ("z", "d", "e")
ROW_COUNT = 13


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
    """Return first-quadrant ``C,S`` with ``C-S=reduced``."""

    total = sqrt_interval(TWO - square_interval(reduced))
    return (total + reduced) / TWO, (total - reduced) / TWO


def orientation_with_total(
    reduced: Interval,
) -> tuple[Interval, Interval, Interval]:
    total = sqrt_interval(TWO - square_interval(reduced))
    return (total + reduced) / TWO, (total - reduced) / TWO, total


def relative_orientation(
    first_reduced: Interval,
    first_total: Interval,
    second_reduced: Interval,
    second_total: Interval,
) -> tuple[Interval, Interval]:
    """Return cosine and signed sine of the first-minus-second angle."""

    cosine = (
        first_total * second_total + first_reduced * second_reduced
    ) / TWO
    sine = (
        first_total * second_reduced - first_reduced * second_total
    ) / TWO
    return cosine, sine


def dot(
    first: tuple[Interval, Interval], second: tuple[Interval, Interval]
) -> Interval:
    return first[0] * second[0] + first[1] * second[1]


def nonnegative(value: Interval) -> Interval:
    """Intersect a quantity known geometrically nonnegative with ``[0,inf)``."""

    return Interval(max(0.0, value.lo), up(max(0.0, value.hi)))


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
class Geometry:
    increment: Fraction
    delta: Interval
    t: Interval
    u: Interval
    defect_a: Interval
    defect_length: Interval
    long_diagonal: Interval
    bottom_distance: Interval
    zmax: Interval
    z_range: Interval
    owner_range: Interval


def make_geometry(increment: Fraction = DEFAULT_INCREMENT) -> Geometry:
    delta = rational_interval(increment)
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
    bottom_distance = my + eta
    zmax = sqrt_interval(square_interval(defect_length) - ONE) / defect_length
    return Geometry(
        increment,
        delta,
        t,
        u,
        defect_a,
        defect_length,
        long_diagonal,
        bottom_distance,
        zmax,
        Interval(-zmax.hi, zmax.hi),
        Interval(-1.0, 1.0),
    )


def threaded_frame(
    geometry: Geometry, z: Interval
) -> tuple[
    tuple[Interval, Interval],
    tuple[Interval, Interval],
    Interval,
    Interval,
]:
    """Return the R0 square axes and exact centre-rectangle halfwidths."""

    q = sqrt_interval(ONE - square_interval(z))
    edge = (
        geometry.defect_a / geometry.defect_length,
        geometry.t / geometry.defect_length,
    )
    transverse = (
        -geometry.t / geometry.defect_length,
        geometry.defect_a / geometry.defect_length,
    )
    normal = (
        q * edge[0] + z * transverse[0],
        q * edge[1] + z * transverse[1],
    )
    side = (
        -z * edge[0] + q * transverse[0],
        -z * edge[1] + q * transverse[1],
    )
    x_bound = nonnegative((geometry.defect_length * q - ONE) / TWO)
    y_bound = nonnegative((geometry.long_diagonal * q - ONE) / TWO)
    return normal, side, x_bound, y_bound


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


def validate_exact_identities() -> dict[str, str]:
    root_two, rho = sp.sqrt(2), sp.symbols("rho", real=True)
    t0 = (12 + 2 * root_two) / 17
    u0 = (8 * root_two - 3) / 17
    w = u0 - t0 + rho
    total = sp.sqrt(2 - w**2)
    u, t = (total + w) / 2, (total - w) / 2
    a = 1 - u
    assert sp.simplify(t**2 + u**2 - 1) == 0
    assert sp.simplify(a**2 + t**2 - (2 - 2 * u)) == 0

    alpha, beta, gamma, epsilon = sp.symbols(
        "alpha beta gamma epsilon", real=True
    )
    c_d, s_d, c_e, s_e = sp.symbols("Cd Sd Ce Se", real=True)
    d_e = sp.Matrix((c_d, s_d))
    d_f = sp.Matrix((-s_d, c_d))
    e_e = sp.Matrix((c_e, s_e))
    e_f = sp.Matrix((-s_e, c_e))
    p1 = sp.Matrix((-1, 0))
    c_d_owner = -alpha * d_e - beta * d_f
    c_e_owner = p1 - gamma * e_e - epsilon * e_f
    assert c_e_owner - c_d_owner == (
        p1 + alpha * d_e + beta * d_f - gamma * e_e - epsilon * e_f
    )

    lambda_side = (40 * root_two + 19) / 17 + rho
    mx = root_two - t / 2
    my = root_two - sp.Rational(1, 2)
    eta = sp.simplify(lambda_side - 2 * my - 3 * t)
    scaffold_centre = sp.Matrix((lambda_side / 2, my + 3 * t / 2))
    rows = ((0, u, u + 1, u + 2), (0, 1, 2, u + 2))
    points = tuple(
        sp.Matrix((mx + offset, my + row * t))
        for row in range(4)
        for offset in rows[row % 2]
    )
    for source in (0, 1, 2, 4, 6):
        assert all(
            sp.simplify(value) == 0
            for value in (
                2 * scaffold_centre - points[source] - points[15 - source]
            )
        )
    transformed_top_wall = sp.simplify(2 * scaffold_centre[1] - lambda_side)
    assert sp.simplify(transformed_top_wall + eta) == 0
    assert sp.simplify(points[2][1] - transformed_top_wall - (my + eta)) == 0

    return {
        "deformation_circle": "t^2+u^2=1",
        "defect_length": "(1-u)^2+t^2=2-2u",
        "f_centre_rectangle": "cF=((1-u)/2,t/2)+x*n+y*s",
        "f_rectangle_support": "abs(nv)*X(z)+abs(sv)*Y(z)",
        "owner_centres": "cD=-alpha*d_e-beta*d_f; cE=(-1,0)-gamma*e_e-epsilon*e_f",
        "neighbour_vectors": "p0-p1=(-u,0); p4-p1=(-u,t)",
        "scaffold_inversion": "p_i maps to p_(15-i); R0=(p2,p6) maps to L2=(p13,p9)",
        "inverted_top_wall": "top wall maps to y=-eta and has distance my+eta from p2",
    }


def validate_domain(geometry: Geometry) -> dict[str, Any]:
    if geometry.defect_length.lo <= 1.0:
        raise ArithmeticError("R0 defect length is not greater than one")
    if geometry.defect_length.hi >= math.sqrt(2.0):
        raise ArithmeticError("R0 defect length reached sqrt(2)")
    if geometry.long_diagonal.lo <= geometry.defect_length.hi:
        raise ArithmeticError("long rhombus diagonal is not longer than the defect")
    if geometry.zmax.lo <= 0.0 or geometry.zmax.hi >= 0.25:
        raise ArithmeticError("unexpected threaded-angle range")
    if geometry.bottom_distance.lo <= 0.9 or geometry.bottom_distance.hi >= 1.0:
        raise ArithmeticError("unexpected inverted bottom-wall distance")
    normal_vertex_offset = (
        geometry.long_diagonal * geometry.zmax
        + geometry.defect_length
        - ONE
    ) / TWO
    if normal_vertex_offset.hi >= 0.5:
        raise ArithmeticError("non-threaded rhombus vertex can leave a normal face")
    threaded_far_offset = (
        HALF + geometry.defect_length * geometry.zmax / TWO
    )
    far_branch_start = HALF + geometry.long_diagonal / geometry.defect_length / TWO
    if threaded_far_offset.hi >= far_branch_start.lo:
        raise ArithmeticError("threaded centre can reach the far centre branch")
    _, _, x_bound, y_bound = threaded_frame(geometry, ZERO)
    if x_bound.hi <= 0.0 or y_bound.lo <= 0.0:
        raise ArithmeticError("threaded centre rectangle degenerated at z=0")
    return {
        "bottom_distance_interval": [
            geometry.bottom_distance.lo.hex(),
            geometry.bottom_distance.hi.hex(),
        ],
        "delta": str(geometry.increment),
        "defect_length_interval": [
            geometry.defect_length.lo.hex(),
            geometry.defect_length.hi.hex(),
        ],
        "long_diagonal_interval": [
            geometry.long_diagonal.lo.hex(),
            geometry.long_diagonal.hi.hex(),
        ],
        "normal_vertex_offset_upper": normal_vertex_offset.hi.hex(),
        "threaded_far_offset_upper": threaded_far_offset.hi.hex(),
        "far_branch_start_lower": far_branch_start.lo.hex(),
        "z_interval": [geometry.z_range.lo.hex(), geometry.z_range.hi.hex()],
    }


@dataclass(frozen=True)
class Box:
    z: Interval
    d: Interval
    e: Interval
    depth: int = 0


Row = tuple[Interval, Interval, Interval, Interval, Interval]


def add_row(
    rows: list[Row],
    alpha: Interval | float,
    beta: Interval | float,
    gamma: Interval | float,
    epsilon: Interval | float,
    rhs: Interval | float,
) -> None:
    def as_exact(value: Interval | float) -> Interval:
        return value if isinstance(value, Interval) else exact(float(value))

    rows.append(
        tuple(
            as_exact(value)
            for value in (alpha, beta, gamma, epsilon, rhs)
        )
    )


def point_face_row(
    rows: list[Row], face: str, point_e: Interval, point_f: Interval
) -> None:
    """Add the selected closed face through which a point avoids E."""

    if face == "e+":
        add_row(rows, ZERO, ZERO, -ONE, ZERO, point_e - HALF)
    elif face == "e-":
        add_row(rows, ZERO, ZERO, ONE, ZERO, -HALF - point_e)
    elif face == "f+":
        add_row(rows, ZERO, ZERO, ZERO, -ONE, point_f - HALF)
    elif face == "f-":
        add_row(rows, ZERO, ZERO, ZERO, ONE, -HALF - point_f)
    else:
        raise ValueError(face)


def build_rows(
    geometry: Geometry,
    f_z: Interval,
    d_reduced: Interval,
    e_reduced: Interval,
    fd_axis_name: str,
    fd_sign: int,
    de_axis_name: str,
    de_sign: int,
    p0_face: str,
    p4_face: str,
) -> list[Row]:
    d_c, d_s, d_total = orientation_with_total(d_reduced)
    e_c, e_s, e_total = orientation_with_total(e_reduced)
    d_e, d_f = (d_c, d_s), (-d_s, d_c)
    e_e, e_f = (e_c, e_s), (-e_s, e_c)
    f_n, f_s, x_bound, y_bound = threaded_frame(geometry, f_z)
    rows: list[Row] = []

    # Owner-coordinate boxes: p2 is in D and p1 is in E.
    add_row(rows, ONE, ZERO, ZERO, ZERO, HALF)
    add_row(rows, -ONE, ZERO, ZERO, ZERO, HALF)
    add_row(rows, ZERO, ONE, ZERO, ZERO, HALF)
    add_row(rows, ZERO, -ONE, ZERO, ZERO, HALF)
    add_row(rows, ZERO, ZERO, ONE, ZERO, HALF)
    add_row(rows, ZERO, ZERO, -ONE, ZERO, HALF)
    add_row(rows, ZERO, ZERO, ZERO, ONE, HALF)
    add_row(rows, ZERO, ZERO, ZERO, -ONE, HALF)

    # Only bottom containment of D is retained.  In p2-local coordinates the
    # inverted bottom wall is y=-bottom_distance.
    halfwidth = d_total / TWO
    add_row(
        rows,
        d_s,
        d_c,
        ZERO,
        ZERO,
        geometry.bottom_distance - halfwidth,
    )

    # p0-p1=(-u,0) and p4-p1=(-u,t).
    p0_e = -geometry.u * e_c
    p0_f = geometry.u * e_s
    p4_e = -geometry.u * e_c + geometry.t * e_s
    p4_f = geometry.u * e_s + geometry.t * e_c
    point_face_row(rows, p0_face, p0_e, p0_f)
    point_face_row(rows, p4_face, p4_e, p4_f)

    # F--D separation.  cD-cF=(-a/2,-t/2)-alpha*d_e-beta*d_f-x*n-y*s.
    if fd_axis_name == "d_e":
        fd_axis = d_e
        fd_ev, fd_fv = ONE, ZERO
        fd_nv, fd_sv = dot(f_n, d_e), dot(f_s, d_e)
        fd_radius = HALF + (fd_nv.abs() + fd_sv.abs()) / TWO
    elif fd_axis_name == "d_f":
        fd_axis = d_f
        fd_ev, fd_fv = ZERO, ONE
        fd_nv, fd_sv = dot(f_n, d_f), dot(f_s, d_f)
        fd_radius = HALF + (fd_nv.abs() + fd_sv.abs()) / TWO
    elif fd_axis_name == "f_n":
        fd_axis = f_n
        fd_nv, fd_sv = ONE, ZERO
        fd_ev, fd_fv = dot(d_e, f_n), dot(d_f, f_n)
        fd_radius = HALF + (fd_ev.abs() + fd_fv.abs()) / TWO
    elif fd_axis_name == "f_s":
        fd_axis = f_s
        fd_nv, fd_sv = ZERO, ONE
        fd_ev, fd_fv = dot(d_e, f_s), dot(d_f, f_s)
        fd_radius = HALF + (fd_ev.abs() + fd_fv.abs()) / TWO
    else:
        raise ValueError(fd_axis_name)
    f_bonus = rectangle_bonus(fd_nv, fd_sv, x_bound, y_bound)
    f_offset = (-geometry.defect_a / TWO, -geometry.t / TWO)
    sigma_f = exact(float(fd_sign))
    add_row(
        rows,
        sigma_f * fd_ev,
        sigma_f * fd_fv,
        ZERO,
        ZERO,
        sigma_f * dot(f_offset, fd_axis) - fd_radius + f_bonus,
    )

    # D--E separation.  cE-cD=(-1,0)+alpha*d_e+beta*d_f
    #                              -gamma*e_e-epsilon*e_f.
    de_cosine, de_sine = relative_orientation(
        d_reduced, d_total, e_reduced, e_total
    )
    if de_axis_name == "d_e":
        de_axis = d_e
        de_dv, de_dfv = ONE, ZERO
        de_ev, de_efv = de_cosine, de_sine
        de_radius = HALF + (de_ev.abs() + de_efv.abs()) / TWO
    elif de_axis_name == "d_f":
        de_axis = d_f
        de_dv, de_dfv = ZERO, ONE
        de_ev, de_efv = -de_sine, de_cosine
        de_radius = HALF + (de_ev.abs() + de_efv.abs()) / TWO
    elif de_axis_name == "e_e":
        de_axis = e_e
        de_ev, de_efv = ONE, ZERO
        de_dv, de_dfv = de_cosine, -de_sine
        de_radius = HALF + (de_dv.abs() + de_dfv.abs()) / TWO
    elif de_axis_name == "e_f":
        de_axis = e_f
        de_ev, de_efv = ZERO, ONE
        de_dv, de_dfv = de_sine, de_cosine
        de_radius = HALF + (de_dv.abs() + de_dfv.abs()) / TWO
    else:
        raise ValueError(de_axis_name)
    de_offset = (-ONE, ZERO)
    sigma_e = exact(float(de_sign))
    add_row(
        rows,
        -sigma_e * de_dv,
        -sigma_e * de_dfv,
        sigma_e * de_ev,
        sigma_e * de_efv,
        sigma_e * dot(de_offset, de_axis) - de_radius,
    )

    if len(rows) != ROW_COUNT:
        raise AssertionError(f"unexpected row count: {len(rows)}")
    return rows


Branch = tuple[str, int, str, int, str, str]


def discover_weights(
    geometry: Geometry,
    z_mid: float,
    d_mid: float,
    e_mid: float,
    branch: Branch,
) -> list[float] | None:
    try:
        import numpy as np
        from scipy.optimize import linprog
    except ImportError as error:  # pragma: no cover - generation only
        raise RuntimeError("certificate generation requires numpy and scipy") from error

    rows = build_rows(
        geometry, exact(z_mid), exact(d_mid), exact(e_mid), *branch
    )
    matrix = np.asarray(
        [[midpoint(value) for value in row[:4]] for row in rows]
    )
    rhs = np.asarray([midpoint(row[4]) for row in rows])
    equality = np.vstack((matrix.T, np.ones(len(rows))))
    result = linprog(
        rhs,
        A_eq=equality,
        b_eq=np.asarray((0.0, 0.0, 0.0, 0.0, 1.0)),
        bounds=(0.0, None),
        method="highs",
    )
    if not result.success or result.fun >= -1.0e-12:
        return None
    weights = [max(float(value), 0.0) for value in result.x]
    return [0.0 if value < 1.0e-14 else value for value in weights]


def farkas_defect(
    rows: list[Row], sparse_weights: list[list[Any]]
) -> Interval:
    residuals = [ZERO, ZERO, ZERO, ZERO]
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
        row = rows[index]
        residuals = [
            residual + lam * coefficient
            for residual, coefficient in zip(residuals, row[:4], strict=True)
        ]
        rhs_sum = rhs_sum + lam * row[4]
    if not seen:
        raise AssertionError("empty Farkas multiplier")
    defect = rhs_sum
    for residual in residuals:
        defect = defect + residual.abs() / TWO
    return defect


def replay_weights(rows: list[Row], sparse_weights: list[list[Any]]) -> float:
    defect = farkas_defect(rows, sparse_weights)
    if defect.hi >= 0.0:
        raise AssertionError(f"nonnegative interval Farkas defect: {defect}")
    return -defect.hi


def certify_box(
    geometry: Geometry, box: Box, branch: Branch
) -> tuple[tuple[float, list[list[Any]]] | None, list[list[Any]] | None]:
    weights = discover_weights(
        geometry, midpoint(box.z), midpoint(box.d), midpoint(box.e), branch
    )
    if weights is None:
        return None, None
    sparse = [[index, value.hex()] for index, value in enumerate(weights) if value]
    rows = build_rows(geometry, box.z, box.d, box.e, *branch)
    try:
        margin = replay_weights(rows, sparse)
    except AssertionError:
        return None, sparse
    return (margin, sparse), sparse


def normalized_width(geometry: Geometry, box: Box, coordinate: str) -> float:
    value = getattr(box, coordinate)
    root = geometry.z_range if coordinate == "z" else geometry.owner_range
    return (value.hi - value.lo) / (root.hi - root.lo)


def split_box(
    geometry: Geometry, box: Box, coordinate: str | None = None
) -> tuple[str, float, Box, Box]:
    if coordinate is None:
        coordinate = max(
            SPLIT_COORDINATES,
            key=lambda name: (
                normalized_width(geometry, box, name),
                -SPLIT_COORDINATES.index(name),
            ),
        )
    value = getattr(box, coordinate)
    split = value.lo / 2.0 + value.hi / 2.0
    if not value.lo < split < value.hi:
        raise ArithmeticError("parameter bisection did not shrink its parent")
    fields = {"z": box.z, "d": box.d, "e": box.e}
    fields[coordinate] = Interval(value.lo, split)
    lower = Box(**fields, depth=box.depth + 1)
    fields = {"z": box.z, "d": box.d, "e": box.e}
    fields[coordinate] = Interval(split, value.hi)
    upper = Box(**fields, depth=box.depth + 1)
    return coordinate, split, lower, upper


def choose_split_coordinate(
    geometry: Geometry,
    box: Box,
    branch: Branch,
    proposal: list[list[Any]] | None,
) -> str:
    """Choose the midpoint split best tightening the current dual proposal."""

    widths = {
        name: normalized_width(geometry, box, name)
        for name in SPLIT_COORDINATES
    }
    widest = max(
        SPLIT_COORDINATES,
        key=lambda name: (widths[name], -SPLIT_COORDINATES.index(name)),
    )
    if widths[widest] > 8.0 * min(widths.values()):
        return widest
    if proposal is None:
        return widest
    scored: list[tuple[float, float, int, str]] = []
    for coordinate in SPLIT_COORDINATES:
        _, _, lower, upper = split_box(geometry, box, coordinate)
        child_defects = []
        for child in (lower, upper):
            rows = build_rows(geometry, child.z, child.d, child.e, *branch)
            child_defects.append(farkas_defect(rows, proposal).hi)
        scored.append(
            (
                max(child_defects),
                sum(child_defects),
                SPLIT_COORDINATES.index(coordinate),
                coordinate,
            )
        )
    return min(scored)[3]


def generate_tree(
    geometry: Geometry,
    box: Box,
    branch: Branch,
    max_depth: int,
) -> list[Any]:
    certified, proposal = certify_box(geometry, box, branch)
    if certified is not None:
        margin, sparse = certified
        return ["leaf", margin.hex(), sparse]
    if box.depth >= max_depth:
        raise AssertionError(
            "R0 disjunctive-loss generation reached maximum depth: "
            f"{branch, box}"
        )
    coordinate = choose_split_coordinate(geometry, box, branch, proposal)
    coordinate, split, lower, upper = split_box(geometry, box, coordinate)
    return [
        "split",
        coordinate,
        split.hex(),
        generate_tree(geometry, lower, branch, max_depth),
        generate_tree(geometry, upper, branch, max_depth),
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


def expected_statement(increment: Fraction) -> dict[str, Any]:
    return {
        "conclusion": "R0 forces p2 lost or p1 lost; scaffold inversion gives L2 forces p13 lost or p14 lost",
        "container_increment": str(increment),
        "dropped_conditions": [
            "containment of E",
            "disjointness of E and F",
            "containment of F after applying the exact threaded chart",
            "all scaffold-point exclusions except p0,p4 from E",
        ],
        "forbidden_chain": "R0-threaded F; contained p2-owner D disjoint from F; p1-owner E disjoint from D and avoiding p0,p4",
        "method": "exact F centre rectangle eliminated before a four-owner-coordinate Farkas LP",
        "threaded_tube": "R0=(p2,p6)",
    }


def expected_domain(geometry: Geometry, max_depth: int) -> dict[str, Any]:
    return {
        "branch_count": (
            len(FD_AXES)
            * 2
            * len(DE_AXES)
            * 2
            * len(FACES)
            * len(FACES)
        ),
        "de_axes": list(DE_AXES),
        "dropped_containment_rows": "only bottom containment of D is retained",
        "f_centre_elimination": "abs(nv)*X(z)+abs(sv)*Y(z)",
        "faces": list(FACES),
        "fd_axes": list(FD_AXES),
        "maximum_depth": max_depth,
        "owner_coordinate_box": [
            "-0x1.0000000000000p-1",
            "0x1.0000000000000p-1",
        ],
        "owner_reduced_interval": [
            geometry.owner_range.lo.hex(),
            geometry.owner_range.hi.hex(),
        ],
        "parameter_split_policy": (
            "at an uncertified box, test the midpoint Farkas proposal on "
            "both midpoint children for z,d,e and minimize the worst child "
            "defect, then the sum and z,d,e order; if no proposal exists, "
            "split the longest root-normalized width with ties z,d,e; a "
            "coordinate more than eight times wider than the narrowest is "
            "always split first"
        ),
        "row_count": ROW_COUNT,
        "split_coordinates": list(SPLIT_COORDINATES),
        "z_interval": [geometry.z_range.lo.hex(), geometry.z_range.hi.hex()],
    }


def root_box(geometry: Geometry) -> Box:
    return Box(geometry.z_range, geometry.owner_range, geometry.owner_range)


def all_branches() -> tuple[Branch, ...]:
    return tuple(
        itertools.product(
            FD_AXES, (-1, 1), DE_AXES, (-1, 1), FACES, FACES
        )
    )


def generate_branch_batch(
    geometry: Geometry,
    root: Box,
    selected: tuple[Branch, ...],
    max_depth: int,
) -> list[list[Any]]:
    """Generate a small branch batch in a disposable optimizer process."""

    if not selected:
        return []
    if not hasattr(os, "fork"):
        return [
            [*branch, generate_tree(geometry, root, branch, max_depth)]
            for branch in selected
        ]

    read_fd, write_fd = os.pipe()
    process_id = os.fork()
    if process_id == 0:  # pragma: no cover - checked through parent generation
        os.close(read_fd)
        try:
            payload: dict[str, Any] = {
                "ok": [
                    [*branch, generate_tree(geometry, root, branch, max_depth)]
                    for branch in selected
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
        raise RuntimeError(f"R0 generation worker exited with status {status}")
    payload = json.loads(b"".join(chunks))
    if "error" in payload:
        raise RuntimeError(str(payload["error"]))
    rows = payload["ok"]
    if not isinstance(rows, list):
        raise TypeError(type(rows))
    return rows


def generate_certificate(
    increment: Fraction = DEFAULT_INCREMENT,
    max_depth: int = DEFAULT_MAX_DEPTH,
    branch_limit: int | None = None,
) -> dict[str, Any]:
    geometry = make_geometry(increment)
    identities = validate_exact_identities()
    domain_audit = validate_domain(geometry)
    branches: list[list[Any]] = []
    selected = all_branches()
    if branch_limit is not None:
        if not 0 < branch_limit <= len(selected):
            raise ValueError("branch_limit must lie between 1 and 1024")
        selected = selected[:branch_limit]
    root = root_box(geometry)
    batch_size = 16
    for start in range(0, len(selected), batch_size):
        branches.extend(
            generate_branch_batch(
                geometry,
                root,
                selected[start : start + batch_size],
                max_depth,
            )
        )
    stats = [tree_statistics(row[6]) for row in branches]
    complete = len(branches) == len(all_branches())
    summary = {
        "accepted_leaves": sum(row[1] for row in stats),
        "binary_splits": sum(row[2] for row in stats),
        "branch_count": len(branches),
        "complete_branch_cover": complete,
        "maximum_depth": max(row[3] for row in stats),
        "minimum_margin": min(row[4] for row in stats).hex(),
        "visited_node_count": sum(row[0] for row in stats),
    }
    return {
        "branches": branches,
        "domain": expected_domain(geometry, max_depth),
        "domain_audit": domain_audit,
        "identities": identities,
        "kind": KIND,
        "proof_parameters": {"increment": str(increment)},
        "statement": expected_statement(increment),
        "status": "certified" if complete else "certified_partial",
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
    branch: Branch,
    max_depth: int,
) -> tuple[int, int, int, int, float]:
    if not isinstance(tree, list) or not tree:
        raise AssertionError("malformed R0 disjunctive-loss tree")
    if tree[0] == "leaf":
        if len(tree) != 3:
            raise AssertionError("malformed leaf")
        rows = build_rows(geometry, box.z, box.d, box.e, *branch)
        margin = replay_weights(rows, tree[2])
        stored = parse_hex(tree[1], "leaf margin")
        if margin != stored:
            raise AssertionError("stored leaf margin mismatch")
        return 1, 1, 0, box.depth, margin
    if tree[0] != "split" or len(tree) != 5 or box.depth >= max_depth:
        raise AssertionError("malformed split")
    coordinate = tree[1]
    if coordinate not in SPLIT_COORDINATES:
        raise AssertionError("invalid split coordinate")
    coordinate, split, lower, upper = split_box(geometry, box, coordinate)
    stored = parse_hex(tree[2], "split point")
    if stored != split:
        raise AssertionError("split policy mismatch")
    left = replay_tree(geometry, tree[3], lower, branch, max_depth)
    right = replay_tree(geometry, tree[4], upper, branch, max_depth)
    return (
        left[0] + right[0] + 1,
        left[1] + right[1],
        left[2] + right[2] + 1,
        max(left[3], right[3]),
        min(left[4], right[4]),
    )


@dataclass(frozen=True)
class ReplaySummary:
    increment: Fraction
    branches: int
    complete_branch_cover: bool
    accepted_leaves: int
    binary_splits: int
    visited_nodes: int
    maximum_depth: int
    minimum_margin: float
    transcript_sha256: str
    certificate_sha256: str


def replay_certificate(path: Path = DEFAULT_CERTIFICATE) -> ReplaySummary:
    recorded_text = path.read_text(encoding="utf-8")
    certificate = json.loads(recorded_text)
    if certificate.get("kind") != KIND or certificate.get("status") not in {
        "certified",
        "certified_partial",
    }:
        raise AssertionError("unexpected R0 disjunctive-loss certificate")
    raw_parameters = certificate.get("proof_parameters")
    if not isinstance(raw_parameters, dict) or set(raw_parameters) != {"increment"}:
        raise AssertionError("missing proof parameters")
    increment = parse_fraction(raw_parameters["increment"], "increment")
    geometry = make_geometry(increment)
    if certificate.get("statement") != expected_statement(increment):
        raise AssertionError("R0 disjunctive-loss statement mismatch")
    domain = certificate.get("domain")
    if not isinstance(domain, dict):
        raise AssertionError("missing R0 disjunctive-loss domain")
    max_depth = domain.get("maximum_depth")
    if not isinstance(max_depth, int) or domain != expected_domain(geometry, max_depth):
        raise AssertionError("R0 disjunctive-loss domain mismatch")
    if certificate.get("domain_audit") != validate_domain(geometry):
        raise AssertionError("R0 disjunctive-loss domain audit mismatch")
    if certificate.get("identities") != validate_exact_identities():
        raise AssertionError("R0 disjunctive-loss identity audit mismatch")

    branches = certificate.get("branches")
    if not isinstance(branches, list) or not branches:
        raise AssertionError("missing R0 disjunctive-loss branches")
    expected = set(all_branches())
    seen: set[Branch] = set()
    stats = []
    root = root_box(geometry)
    for row in branches:
        if not isinstance(row, list) or len(row) != 7:
            raise AssertionError("malformed branch")
        key = tuple(row[:6])
        if key not in expected or key in seen:
            raise AssertionError(f"invalid branch key: {key!r}")
        seen.add(key)
        stats.append(replay_tree(geometry, row[6], root, key, max_depth))
    complete = seen == expected
    if certificate.get("status") == "certified" and not complete:
        raise AssertionError("certified branch cover is incomplete")
    if certificate.get("status") == "certified_partial":
        ordered_prefix = set(all_branches()[: len(branches)])
        if seen != ordered_prefix:
            raise AssertionError("partial branch cover is not the canonical prefix")
    summary = {
        "accepted_leaves": sum(row[1] for row in stats),
        "binary_splits": sum(row[2] for row in stats),
        "branch_count": len(branches),
        "complete_branch_cover": complete,
        "maximum_depth": max(row[3] for row in stats),
        "minimum_margin": min(row[4] for row in stats).hex(),
        "visited_node_count": sum(row[0] for row in stats),
    }
    if certificate.get("summary") != summary:
        raise AssertionError("R0 disjunctive-loss summary mismatch")
    transcript = transcript_sha256(branches)
    if certificate.get("transcript_sha256") != transcript:
        raise AssertionError("R0 disjunctive-loss transcript mismatch")
    return ReplaySummary(
        increment,
        len(branches),
        complete,
        summary["accepted_leaves"],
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
    parser.add_argument("--branch-limit", type=int)
    args = parser.parse_args()
    if args.generate:
        output = args.output or args.certificate
        text = render_certificate(
            generate_certificate(args.increment, args.max_depth, args.branch_limit)
        )
        output.parent.mkdir(parents=True, exist_ok=True)
        output.write_text(text, encoding="utf-8", newline="\n")
        print(f"wrote {output} sha256={certificate_sha256(text)}")
        return
    if args.output is not None or args.branch_limit is not None:
        parser.error("--output and --branch-limit are only valid with --generate")
    summary = replay_certificate(args.certificate)
    print(
        "correlated Green R0 disjunctive-loss certificate: PASS "
        f"delta={summary.increment} branches={summary.branches} "
        f"complete={summary.complete_branch_cover} "
        f"leaves={summary.accepted_leaves} splits={summary.binary_splits} "
        f"depth={summary.maximum_depth} "
        f"minimum_margin={summary.minimum_margin:.12g} "
        f"transcript={summary.transcript_sha256} "
        f"sha256={summary.certificate_sha256}"
    )


if __name__ == "__main__":
    main()
