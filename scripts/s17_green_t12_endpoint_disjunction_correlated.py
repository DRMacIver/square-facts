#!/usr/bin/env python3
"""Certify the T12 endpoint disjunction at increment ``19/5000``.

Claim: a closed T12 channel square forces p12 or p13 to be lost.  If both
points had singleton owners, choose escape faces and a separating SAT axis
for each owner.  All but two p13 branches and eight p12 branches are excluded
over the full channel-angle interval.  The two p13 residual branches are
excluded up to r=3/20; the eight p12 residual branches are grouped into two
weaker LPs and excluded from r=183/1000.  On the middle slab the four grouped
branch pairs are excluded while retaining the shared channel translation
variables y,zeta in one six-variable LP.

Generation uses SciPy only to propose dyadic multipliers.  It deterministically
tries a parent's proposed multiplier on each child before resolving the child
LP, and the coupled trees also retain the two most recent proposals.  Replay
verifies the stored tree with outward binary64 interval arithmetic and imports
no optimizer.  This is a standalone local proof certificate, not an atlas
bound source.
"""

from __future__ import annotations

import argparse
import hashlib
import importlib.util
import itertools
import json
import math
import sys
import types
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any


ROOT = Path(__file__).resolve().parents[1]
SCRIPTS = ROOT / "scripts"
SOURCE = SCRIPTS / "s17_green_t12_loss_correlated.py"
DEFAULT_CERTIFICATE = (
    ROOT / "doc" / "certificates"
    / "s17-green-t12-endpoint-disjunction-correlated.cert.json"
)
KIND = "s17_green_t12_endpoint_disjunction_correlated_farkas_v1"
DELTA = Fraction(19, 5000)
RADIUS = Fraction(47, 200)
CUT_LEFT = Fraction(3, 20)
CUT_RIGHT = Fraction(183, 1000)
MAX_DEPTH_TWO = 48
MAX_DEPTH_SIX = 42
A12_WINDOW_EXACT = (Fraction(-19, 100), Fraction(-3, 25))
A13_WINDOW_EXACT = (Fraction(-41, 200), Fraction(-7, 40))


def load_module():
    scripts_path = str(SCRIPTS)
    sys.path.insert(0, scripts_path)
    target_names = (
        "s17_green_deformed_target",
        "s17_green_t12_loss_parameters",
    )
    missing = object()
    previous_targets = {
        target_name: sys.modules.get(target_name, missing)
        for target_name in target_names
    }
    injected_targets = {}
    for target_name in target_names:
        target = types.ModuleType(target_name)
        target.TARGET_INCREMENT = DELTA
        target.CHANNEL_RADIUS = RADIUS
        sys.modules[target_name] = target
        injected_targets[target_name] = target
    name = "s17_t12_endpoint_disjunction_certificate_geometry"
    spec = importlib.util.spec_from_file_location(name, SOURCE)
    if spec is None or spec.loader is None:
        raise RuntimeError
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    try:
        spec.loader.exec_module(module)
    finally:
        for target_name in target_names:
            previous_target = previous_targets[target_name]
            target = injected_targets[target_name]
            if previous_target is missing:
                if sys.modules.get(target_name) is target:
                    del sys.modules[target_name]
            else:
                sys.modules[target_name] = previous_target
        if sys.path and sys.path[0] == scripts_path:
            del sys.path[0]
        else:
            sys.path.remove(scripts_path)
    return module


m = load_module()
Interval = m.Interval
ZERO, HALF, ONE, TWO = m.ZERO, m.HALF, m.ONE, m.TWO
FULL_R = Interval(m.lower_float(-RADIUS), m.upper_float(RADIUS))
LEFT_R = Interval(FULL_R.lo, m.upper_float(CUT_LEFT))
RIGHT_R = Interval(m.lower_float(CUT_RIGHT), FULL_R.hi)
MIDDLE_R = Interval(m.lower_float(CUT_LEFT), m.upper_float(CUT_RIGHT))
A_RANGE = Interval(-1.0, 1.0)
A12_WINDOW = Interval(m.lower_float(A12_WINDOW_EXACT[0]),
                      m.upper_float(A12_WINDOW_EXACT[1]))
A13_WINDOW = Interval(m.lower_float(A13_WINDOW_EXACT[0]),
                      m.upper_float(A13_WINDOW_EXACT[1]))
A12_GUARDS = (
    ("low", Interval(-1.0, m.upper_float(A12_WINDOW_EXACT[0]))),
    ("high", Interval(m.lower_float(A12_WINDOW_EXACT[1]), 1.0)),
)
A13_GUARDS = (
    ("low", Interval(-1.0, m.upper_float(A13_WINDOW_EXACT[0]))),
    ("high", Interval(m.lower_float(A13_WINDOW_EXACT[1]), 1.0)),
)
P13_RESIDUAL_BRANCHES = (
    ("e-", "e+", "owner_f", -1),
    ("e-", "e+", "q_e", 1),
)
P12_GROUPED = (
    ("f-", None, "owner_e", -1),
    ("f-", None, "q_f", -1),
)
ALL_BRANCHES = tuple(itertools.product(m.FACES, m.FACES, m.AXES, (-1, 1)))
P12_CRITICAL_EXACT = frozenset(
    ("f-", second, axis, -1)
    for second in m.FACES
    for axis in ("owner_e", "q_f")
)


def interval_hex(value: Interval) -> list[str]:
    return [value.lo.hex(), value.hi.hex()]


def validate_channel_domain() -> dict[str, Any]:
    """Prove that ``[-RADIUS,RADIUS]`` covers every feasible T12 angle.

    The production certificate's convenient quadratic estimate is too weak
    at delta=19/5000.  Here we instead audit the exact angular cost

        A(x) = x * (1/2 - 1/(sqrt(2) + sqrt(2-x))),  x=r^2.

    Symbolically,

        A'(x) = (sqrt(2-x)-1)/(2*sqrt(2-x)) > 0

    throughout the full reduced-orientation chart ``0 <= x < 1``.  Since
    every reduced channel has ``r^2 <= 1`` and the remaining channel height
    is already negative at ``R``, every feasible channel has ``|r| < R``.
    """

    if m.exact_float(m.ETA.lo) <= 0:
        raise ArithmeticError("target top slack is not positive")
    sp = m.sp
    symbolic_x = sp.symbols("x", real=True)
    symbolic_p = sp.sqrt(2 - symbolic_x)
    symbolic_cost = symbolic_p + symbolic_x / 2 - sp.sqrt(2)
    symbolic_derivative = (symbolic_p - 1) / (2 * symbolic_p)
    assert sp.simplify(
        sp.diff(symbolic_cost, symbolic_x) - symbolic_derivative
    ) == 0
    radius_square = RADIUS * RADIUS
    if radius_square >= 1:
        raise ArithmeticError("channel kappa can vanish")
    x = Interval(0.0, m.upper_float(radius_square))
    p = m.sqrt_interval(TWO - x)
    denominator = m.SQRT2 + p
    derivative = HALF - ONE / denominator - x / (
        TWO * p * denominator * denominator
    )
    if derivative.lo <= 0.0:
        raise ArithmeticError(("angular cost is not proved increasing", derivative))
    boundary = m.channel_terms(m.rational_interval(RADIUS)).remaining
    if boundary.hi >= 0.0:
        raise ArithmeticError(("radius does not cover feasible angles", boundary))
    return {
        "argument": (
            "A(r^2) is even and strictly increasing on the full reduced "
            "chart; eta-A(R)<0"
        ),
        "angular_cost_identity": (
            "A'(x)=(sqrt(2-x)-1)/(2*sqrt(2-x))>0 for 0<=x<1"
        ),
        "angular_cost_derivative": interval_hex(derivative),
        "boundary_remaining": interval_hex(boundary),
        "eta": interval_hex(m.ETA),
        "radius": str(RADIUS),
        "radius_square": str(radius_square),
        "reduced_channel_chart": "x=r^2 with 0<=x<=1",
        "kappa_exact_lower": str((1 - radius_square) / 2),
    }


def validate_row_signs() -> dict[str, Any]:
    """Audit the retained channel variables and their triangle constraints."""

    sp = m.sp
    sigma, alpha, beta, ev, fv = sp.symbols(
        "sigma alpha beta ev fv", real=True
    )
    axis_x, axis_y, w_x, w_y, qx_y = sp.symbols(
        "axis_x axis_y w_x w_y qx_y", real=True
    )
    y, zeta, radius = sp.symbols("y zeta radius", real=True)
    cy = sigma * (-qx_y * axis_x - axis_y)
    cz = sigma * (-axis_x / 2)
    lifted_lhs = sigma * (ev * alpha + fv * beta) - cy * y - cz * zeta
    lifted_rhs = sigma * (w_x * axis_x + w_y * axis_y) - radius
    direct_separation_slack = sigma * (
        (w_x - qx_y * y - zeta / 2) * axis_x
        + (w_y - y) * axis_y
        - ev * alpha - fv * beta
    ) - radius
    assert sp.expand(lifted_rhs - lifted_lhs - direct_separation_slack) == 0

    kappa, height = sp.symbols("kappa height", positive=True)
    triangle_rows = (-y, y - height, -y / kappa + zeta,
                     -y / kappa - zeta)
    assert triangle_rows == (
        -y, y - height, zeta - y / kappa, -zeta - y / kappa
    )

    def overlaps(first: Interval, second: Interval) -> bool:
        return max(first.lo, second.lo) <= min(first.hi, second.hi)

    sample_r = m.exact(0.16)
    sample_a12 = m.exact(-0.15)
    sample_a13 = m.exact(-0.18)
    sample_box = Box6(sample_r, sample_a12, sample_a13)
    checked = 0
    for p12_branch, p13_branch in itertools.product(
        P12_GROUPED, P13_RESIDUAL_BRANCHES
    ):
        rows, remaining = combined_rows(sample_box, p12_branch, p13_branch)
        assert rows is not None and remaining.lo > 0.0 and len(rows) == 25
        terms = m.channel_terms(sample_r)
        expected12, _ = p12_rows(sample_r, sample_a12, p12_branch)
        expected13, _ = m.build_rows(sample_r, sample_a13, *p13_branch)
        assert expected12 is not None and expected13 is not None
        for combined, expected, offset in (
            (rows[9], expected12[-1], 0),
            (rows[20], expected13[-1], 2),
        ):
            assert overlaps(combined[offset], expected[0])
            assert overlaps(combined[offset + 1], expected[1])
            slope = -combined[4] + combined[5].abs() / terms.kappa
            eliminated_rhs = combined[6] + terms.remaining * m.positive_part(slope)
            assert overlaps(eliminated_rhs, expected[2])
        assert rows[-4:] == [
            (ZERO, ZERO, ZERO, ZERO, -ONE, ZERO, ZERO),
            (ZERO, ZERO, ZERO, ZERO, ONE, ZERO, terms.remaining),
            (ZERO, ZERO, ZERO, ZERO, -ONE / terms.kappa, ONE, ZERO),
            (ZERO, ZERO, ZERO, ZERO, -ONE / terms.kappa, -ONE, ZERO),
        ]
        checked += 1
    return {
        "symbolic_identity": "rhs-lhs equals signed SAT separation slack",
        "channel_chart": "qx=qx0+qx_y*y+zeta/2; qy=d0+y",
        "triangle": ["y>=0", "y<=h", "zeta<=y/kappa", "-zeta<=y/kappa"],
        "sample_reduced_parameters": ["0.16", "-0.15", "-0.18"],
        "checked_residual_branch_pairs": checked,
        "combined_rows_per_pair": 25,
        "separating_row_indices": [9, 20],
    }


def p12_rows(r: Interval, a: Interval, branch):
    terms = m.channel_terms(r)
    if terms.remaining.hi < 0.0:
        return None, terms.remaining
    c, s = m.orientation(a)
    owner_e, owner_f = (c, s), (-s, c)
    rows = []
    m.add_row(rows, ONE, ZERO, HALF)
    m.add_row(rows, -ONE, ZERO, HALF)
    m.add_row(rows, ZERO, ONE, HALF)
    m.add_row(rows, ZERO, -ONE, HALF)
    p12x = m.MX
    p12y = m.MY + 3.0 * m.T
    halfwidth = (c + s) / m.TWO
    m.add_row(rows, c, -s, p12x - halfwidth)
    m.add_row(rows, -c, s, m.CONTAINER_SIDE - halfwidth - p12x)
    m.add_row(rows, s, c, p12y - halfwidth)
    m.add_row(rows, -s, -c, m.CONTAINER_SIDE - halfwidth - p12y)
    p8_e, p8_f = -m.T * s, -m.T * c
    p13_e, p13_f = c, -s
    first_face, second_face, axis_name, sign = branch
    m.point_face_row(rows, first_face, p8_e, p8_f)
    if second_face is not None:
        m.point_face_row(rows, second_face, p13_e, p13_f)
    if axis_name == "owner_e":
        axis, ev, fv = owner_e, ONE, ZERO
        radius = HALF + (
            m.dot(terms.q_e, axis).abs() + m.dot(terms.q_f, axis).abs()
        ) / m.TWO
    elif axis_name == "owner_f":
        axis, ev, fv = owner_f, ZERO, ONE
        radius = HALF + (
            m.dot(terms.q_e, axis).abs() + m.dot(terms.q_f, axis).abs()
        ) / m.TWO
    elif axis_name == "q_e":
        axis = terms.q_e
        ev, fv = m.dot(owner_e, axis), m.dot(owner_f, axis)
        radius = HALF + (ev.abs() + fv.abs()) / m.TWO
    else:
        axis = terms.q_f
        ev, fv = m.dot(owner_e, axis), m.dot(owner_f, axis)
        radius = HALF + (ev.abs() + fv.abs()) / m.TWO
    sigma = m.exact(float(sign))
    w = (-terms.qx0, -terms.d0)
    m.add_row(
        rows,
        sigma * ev,
        sigma * fv,
        sigma * m.dot(w, axis) - radius + m.channel_bonus(terms, axis, sign),
    )
    return rows, terms.remaining


def owner_rows(endpoint: int, r: Interval, a: Interval, branch):
    return (m.build_rows(r, a, *branch) if endpoint == 13
            else p12_rows(r, a, branch))


@dataclass(frozen=True)
class Box2:
    r: Interval
    a: Interval
    depth: int = 0


def midpoint(value: Interval) -> float:
    return value.lo / 2.0 + value.hi / 2.0


def canonical_hex(encoded: str) -> float:
    """Decode one finite binary64 value and reject noncanonical spellings."""

    assert isinstance(encoded, str)
    value = float.fromhex(encoded)
    assert math.isfinite(value) and value.hex() == encoded
    return value


def discover(rows):
    import numpy as np
    from scipy.optimize import linprog

    matrix = np.asarray([[midpoint(x), midpoint(y)] for x, y, _ in rows])
    rhs = np.asarray([midpoint(value) for _, _, value in rows])
    equality = np.vstack((matrix.T, np.ones(len(rows))))
    result = linprog(
        rhs, A_eq=equality, b_eq=np.asarray((0.0, 0.0, 1.0)),
        bounds=(0.0, None), method="highs",
    )
    if not result.success or result.fun >= -1e-12:
        return None
    return [0.0 if value < 1e-14 else max(float(value), 0.0)
            for value in result.x]


def sample_r(box: Box2) -> float:
    return m.feasible_channel_sample(box.r)


def propose2(endpoint, box, branch):
    """Return the deterministic midpoint multiplier proposed for ``box``."""

    sample_rows, _ = owner_rows(endpoint, m.exact(sample_r(box)),
                                m.exact(midpoint(box.a)), branch)
    if sample_rows is None:
        return None
    weights = discover(sample_rows)
    if weights is None:
        return None
    return [[i, value.hex()] for i, value in enumerate(weights) if value]


def certify2(endpoint, box, branch, sparse=None):
    """Replay ``sparse`` on ``box``, proposing at its midpoint if needed."""

    if sparse is None:
        sparse = propose2(endpoint, box, branch)
    if sparse is None:
        return None
    rows, _ = owner_rows(endpoint, box.r, box.a, branch)
    if rows is None:
        return None
    try:
        margin = m.replay_weights(rows, sparse)
    except AssertionError:
        return None
    return margin, sparse


def split2(box: Box2, root_r: Interval, force_r=False):
    rw = (box.r.hi - box.r.lo) / (root_r.hi - root_r.lo)
    aw = (box.a.hi - box.a.lo) / 2.0
    coordinate = "r" if force_r or rw >= aw else "a"
    value = box.r if coordinate == "r" else box.a
    split = midpoint(value)
    if coordinate == "r":
        return coordinate, split, Box2(Interval(value.lo, split), box.a, box.depth + 1), Box2(Interval(split, value.hi), box.a, box.depth + 1)
    return coordinate, split, Box2(box.r, Interval(value.lo, split), box.depth + 1), Box2(box.r, Interval(split, value.hi), box.depth + 1)


def tree2(endpoint, box, root_r, branch, inherited=None):
    rows, remaining = owner_rows(endpoint, box.r, box.a, branch)
    if rows is None:
        return ["prune", remaining.hi.hex()]
    sparse = inherited
    certified = (
        certify2(endpoint, box, branch, sparse)
        if sparse is not None else None
    )
    if certified is None:
        sparse = propose2(endpoint, box, branch)
        certified = certify2(endpoint, box, branch, sparse)
    if certified:
        margin, sparse = certified
        return ["leaf", margin.hex(), sparse]
    if box.depth >= MAX_DEPTH_TWO:
        raise AssertionError(("depth2", endpoint, branch, box))
    force = (remaining.lo < 0.0 <= remaining.hi
             and (box.r.hi - box.r.lo) / (root_r.hi - root_r.lo) > 2**-12)
    coordinate, split, lo, hi = split2(box, root_r, force)
    return ["split", coordinate, split.hex(),
            tree2(endpoint, lo, root_r, branch, sparse),
            tree2(endpoint, hi, root_r, branch, sparse)]


def replay2(endpoint, tree, box, root_r, branch):
    if tree[0] == "prune":
        rows, remaining = owner_rows(endpoint, box.r, box.a, branch)
        assert rows is None and remaining.hi < 0.0
        assert canonical_hex(tree[1]) == remaining.hi
        return (1, 0, 1, 0, box.depth, math.inf)
    if tree[0] == "leaf":
        rows, _ = owner_rows(endpoint, box.r, box.a, branch)
        assert rows is not None
        margin = m.replay_weights(rows, tree[2])
        assert margin == canonical_hex(tree[1])
        return (1, 1, 0, 0, box.depth, margin)
    rows, remaining = owner_rows(endpoint, box.r, box.a, branch)
    assert rows is not None
    force = (remaining.lo < 0.0 <= remaining.hi
             and (box.r.hi - box.r.lo) / (root_r.hi - root_r.lo) > 2**-12)
    coordinate, split, lo, hi = split2(box, root_r, force)
    assert tree[1] == coordinate and canonical_hex(tree[2]) == split
    left = replay2(endpoint, tree[3], lo, root_r, branch)
    right = replay2(endpoint, tree[4], hi, root_r, branch)
    return combine_stats(left, right)


@dataclass(frozen=True)
class Box6:
    r: Interval
    a12: Interval
    a13: Interval
    depth: int = 0


def add6(rows, endpoint, x, y, rhs):
    coeff = [ZERO for _ in range(6)]
    offset = 0 if endpoint == 12 else 2
    coeff[offset], coeff[offset + 1] = x, y
    rows.append((*coeff, rhs))


def combined_rows(box: Box6, p12_branch, p13_branch):
    terms = m.channel_terms(box.r)
    if terms.remaining.hi < 0.0:
        return None, terms.remaining

    def add_endpoint(endpoint, a, branch):
        c, s = m.orientation(a)
        owner_e, owner_f = (c, s), (-s, c)
        add6(rows, endpoint, ONE, ZERO, HALF)
        add6(rows, endpoint, -ONE, ZERO, HALF)
        add6(rows, endpoint, ZERO, ONE, HALF)
        add6(rows, endpoint, ZERO, -ONE, HALF)
        px = m.MX + (ONE if endpoint == 13 else ZERO)
        py = m.MY + 3.0 * m.T
        halfwidth = (c + s) / m.TWO
        add6(rows, endpoint, c, -s, px - halfwidth)
        add6(rows, endpoint, -c, s, m.CONTAINER_SIDE - halfwidth - px)
        add6(rows, endpoint, s, c, py - halfwidth)
        add6(rows, endpoint, -s, -c, m.CONTAINER_SIDE - halfwidth - py)
        local = []
        first, second, axis_name, sign = branch
        if endpoint == 12:
            m.point_face_row(local, first, -m.T * s, -m.T * c)
            if second is not None:
                m.point_face_row(local, second, c, -s)
            w = (-terms.qx0, -terms.d0)
        else:
            m.point_face_row(local, first, m.U * c - m.T * s,
                             -m.U * s - m.T * c)
            m.point_face_row(local, second, c, -s)
            w = (ONE - terms.qx0, -terms.d0)
        for x, y, rhs in local:
            add6(rows, endpoint, x, y, rhs)
        if axis_name == "owner_e":
            axis, ev, fv = owner_e, ONE, ZERO
            radius = HALF + (m.dot(terms.q_e, axis).abs()
                             + m.dot(terms.q_f, axis).abs()) / m.TWO
        elif axis_name == "owner_f":
            axis, ev, fv = owner_f, ZERO, ONE
            radius = HALF + (m.dot(terms.q_e, axis).abs()
                             + m.dot(terms.q_f, axis).abs()) / m.TWO
        elif axis_name == "q_e":
            axis = terms.q_e
            ev, fv = m.dot(owner_e, axis), m.dot(owner_f, axis)
            radius = HALF + (ev.abs() + fv.abs()) / m.TWO
        else:
            axis = terms.q_f
            ev, fv = m.dot(owner_e, axis), m.dot(owner_f, axis)
            radius = HALF + (ev.abs() + fv.abs()) / m.TWO
        sigma = m.exact(float(sign))
        cy = sigma * (-terms.qx_y * axis[0] - axis[1])
        cz = sigma * (-axis[0] / m.TWO)
        coeff = [ZERO for _ in range(6)]
        offset = 0 if endpoint == 12 else 2
        coeff[offset], coeff[offset + 1] = sigma * ev, sigma * fv
        coeff[4], coeff[5] = -cy, -cz
        rows.append((*coeff, sigma * m.dot(w, axis) - radius))

    rows = []
    add_endpoint(12, box.a12, p12_branch)
    add_endpoint(13, box.a13, p13_branch)
    # 0 <= y <= h and |zeta| <= y/kappa.
    rows.extend((
        (ZERO, ZERO, ZERO, ZERO, -ONE, ZERO, ZERO),
        (ZERO, ZERO, ZERO, ZERO, ONE, ZERO, terms.remaining),
        (ZERO, ZERO, ZERO, ZERO, -ONE / terms.kappa, ONE, ZERO),
        (ZERO, ZERO, ZERO, ZERO, -ONE / terms.kappa, -ONE, ZERO),
    ))
    return rows, terms.remaining


def discover6(rows):
    import numpy as np
    from scipy.optimize import linprog

    matrix = np.asarray([[midpoint(value) for value in row[:6]] for row in rows])
    rhs = np.asarray([midpoint(row[6]) for row in rows])
    equality = np.vstack((matrix.T, np.ones(len(rows))))
    result = linprog(rhs, A_eq=equality,
                     b_eq=np.asarray((0.0,) * 6 + (1.0,)),
                     bounds=(0.0, None), method="highs")
    if not result.success or result.fun >= -1e-12:
        return None
    return [0.0 if value < 1e-14 else max(float(value), 0.0)
            for value in result.x]


def replay_weights6(rows, sparse, remaining, kappa):
    residual = [ZERO for _ in range(6)]
    rhs_sum = ZERO
    seen = set()
    for entry in sparse:
        assert isinstance(entry, list) and len(entry) == 2
        index, encoded = entry
        assert type(index) is int and 0 <= index < len(rows) and index not in seen
        weight = canonical_hex(encoded)
        assert weight > 0.0
        seen.add(index)
        lam = m.exact(weight)
        for coordinate in range(6):
            residual[coordinate] = residual[coordinate] + lam * rows[index][coordinate]
        rhs_sum = rhs_sum + lam * rows[index][6]
    assert seen and kappa.lo > 0.0
    h_upper = m.exact(max(0.0, remaining.hi))
    z_upper = h_upper / m.exact(kappa.lo)
    defect = rhs_sum
    for coordinate in range(4):
        defect = defect + HALF * residual[coordinate].abs()
    defect = defect + h_upper * residual[4].abs() + z_upper * residual[5].abs()
    if defect.hi >= 0.0:
        raise AssertionError(defect)
    return -defect.hi


def propose6(box, p12_branch, p13_branch):
    """Return the deterministic midpoint multiplier proposed for ``box``."""

    sample = Box6(m.exact(midpoint(box.r)), m.exact(midpoint(box.a12)),
                  m.exact(midpoint(box.a13)))
    rows, _ = combined_rows(sample, p12_branch, p13_branch)
    if rows is None:
        return None
    weights = discover6(rows)
    if weights is None:
        return None
    return [[i, value.hex()] for i, value in enumerate(weights) if value]


def certify6(box, p12_branch, p13_branch, sparse=None):
    """Replay ``sparse`` on ``box``, proposing at its midpoint if needed."""

    if sparse is None:
        sparse = propose6(box, p12_branch, p13_branch)
    if sparse is None:
        return None
    rows, remaining = combined_rows(box, p12_branch, p13_branch)
    if rows is None:
        return None
    try:
        margin = replay_weights6(rows, sparse, remaining, m.channel_terms(box.r).kappa)
    except AssertionError:
        return None
    return margin, sparse


def split6(box):
    widths = ((box.r.hi - box.r.lo) / (MIDDLE_R.hi - MIDDLE_R.lo),
              (box.a12.hi - box.a12.lo) / (A12_WINDOW.hi - A12_WINDOW.lo),
              (box.a13.hi - box.a13.lo) / (A13_WINDOW.hi - A13_WINDOW.lo))
    index = max(range(3), key=lambda i: (widths[i], -i))
    names = ("r", "a12", "a13")
    name = names[index]
    value = getattr(box, name)
    split = midpoint(value)
    fields = {"r": box.r, "a12": box.a12, "a13": box.a13}
    lo_fields, hi_fields = dict(fields), dict(fields)
    lo_fields[name], hi_fields[name] = Interval(value.lo, split), Interval(split, value.hi)
    return name, split, Box6(**lo_fields, depth=box.depth + 1), Box6(**hi_fields, depth=box.depth + 1)


def tree6(box, p12_branch, p13_branch, inherited=None, recent=None):
    """Generate one coupled tree with deterministic dual reuse.

    ``inherited`` is the multiplier last proposed or accepted by the parent.
    The shared two-entry ``recent`` list lets the depth-first traversal reuse
    a multiplier from the immediately preceding neighbouring box.  Neither
    optimization affects replay: every accepted leaf stores and outwardly
    rechecks its complete sparse multiplier.
    """

    if recent is None:
        recent = []
    rows, remaining = combined_rows(box, p12_branch, p13_branch)
    if rows is None:
        return ["prune", remaining.hi.hex()]
    sparse = inherited
    certified = (
        certify6(box, p12_branch, p13_branch, sparse)
        if sparse is not None else None
    )
    if certified is None:
        for candidate in reversed(recent):
            certified = certify6(
                box, p12_branch, p13_branch, candidate
            )
            if certified is not None:
                sparse = candidate
                break
    if certified is None:
        sparse = propose6(box, p12_branch, p13_branch)
        if sparse is not None:
            recent.append(sparse)
            del recent[:-2]
            certified = certify6(box, p12_branch, p13_branch, sparse)
    if certified:
        margin, sparse = certified
        return ["leaf", margin.hex(), sparse]
    if box.depth >= MAX_DEPTH_SIX:
        raise AssertionError(("depth6", p12_branch, p13_branch, box))
    coordinate, split, lo, hi = split6(box)
    return ["split", coordinate, split.hex(),
            tree6(lo, p12_branch, p13_branch, sparse, recent),
            tree6(hi, p12_branch, p13_branch, sparse, recent)]


def replay6(tree, box, p12_branch, p13_branch):
    if tree[0] == "prune":
        rows, remaining = combined_rows(box, p12_branch, p13_branch)
        assert rows is None and remaining.hi < 0.0
        assert canonical_hex(tree[1]) == remaining.hi
        return (1, 0, 1, 0, box.depth, math.inf)
    if tree[0] == "leaf":
        rows, remaining = combined_rows(box, p12_branch, p13_branch)
        assert rows is not None
        margin = replay_weights6(rows, tree[2], remaining, m.channel_terms(box.r).kappa)
        assert margin == canonical_hex(tree[1])
        return (1, 1, 0, 0, box.depth, margin)
    coordinate, split, lo, hi = split6(box)
    assert tree[1] == coordinate and canonical_hex(tree[2]) == split
    return combine_stats(
        replay6(tree[3], lo, p12_branch, p13_branch),
        replay6(tree[4], hi, p12_branch, p13_branch),
    )


def combine_stats(left, right):
    return (left[0] + right[0] + 1, left[1] + right[1],
            left[2] + right[2], left[3] + right[3] + 1,
            max(left[4], right[4]), min(left[5], right[5]))


def stats(tree, depth=0):
    if tree[0] == "leaf":
        return (1, 1, 0, 0, depth, canonical_hex(tree[1]))
    if tree[0] == "prune":
        return (1, 0, 1, 0, depth, math.inf)
    return combine_stats(stats(tree[3], depth + 1), stats(tree[4], depth + 1))


def owner_specs():
    """Return the exact one-owner trees required by the proof cover."""

    specs = []
    for branch in ALL_BRANCHES:
        if branch not in P13_RESIDUAL_BRANCHES:
            specs.append(("p13-noncritical-full", 13, branch, FULL_R, A_RANGE))
    for branch in P13_RESIDUAL_BRANCHES:
        specs.append(("p13-critical-left", 13, branch, LEFT_R, A_RANGE))
    for branch in ALL_BRANCHES:
        if branch not in P12_CRITICAL_EXACT:
            specs.append(("p12-noncritical-full", 12, branch, FULL_R, A_RANGE))
    for branch in P12_GROUPED:
        specs.append(("p12-grouped-right", 12, branch, RIGHT_R, A_RANGE))
        for side, a_range in A12_GUARDS:
            specs.append((f"p12-grouped-middle-{side}", 12, branch,
                          MIDDLE_R, a_range))
    for branch in P13_RESIDUAL_BRANCHES:
        for side, a_range in A13_GUARDS:
            specs.append((f"p13-critical-middle-{side}", 13, branch,
                          MIDDLE_R, a_range))
    return tuple(specs)


def validate_coverage_manifest() -> dict[str, Any]:
    """Audit the finite/disjunctive cover used by Lemma A.

    Exact noncritical branches are impossible on the full angle interval.
    Dropping p12's second escape-face row groups its eight critical exact
    branches into two weaker LPs.  The remaining middle rectangle is the
    product of the two displayed owner-angle windows and is covered by the
    shared-translation LP.
    """

    p13_noncritical = {
        branch for branch in ALL_BRANCHES
        if branch not in P13_RESIDUAL_BRANCHES
    }
    p12_noncritical = {b for b in ALL_BRANCHES if b not in P12_CRITICAL_EXACT}
    assert len(ALL_BRANCHES) == 128
    assert len(P13_RESIDUAL_BRANCHES) == 2 and len(p13_noncritical) == 126
    assert len(P12_CRITICAL_EXACT) == 8 and len(p12_noncritical) == 120
    expanded_grouped = {
        (first, second, axis, sign)
        for first, _, axis, sign in P12_GROUPED
        for second in m.FACES
    }
    assert expanded_grouped == P12_CRITICAL_EXACT
    assert len(owner_specs()) == 258
    return {
        "all_exact_branches_per_endpoint": 128,
        "p13_noncritical_full": 126,
        "p13_critical_left": len(P13_RESIDUAL_BRANCHES),
        "p12_noncritical_full": 120,
        "p12_critical_exact_grouped": 8,
        "p12_grouped_branches": len(P12_GROUPED),
        "owner_tree_records": len(owner_specs()),
        "combined_tree_records": len(P12_GROUPED) * len(P13_RESIDUAL_BRANCHES),
        "middle_r": interval_hex(MIDDLE_R),
        "p12_middle_window": interval_hex(A12_WINDOW),
        "p13_middle_window": interval_hex(A13_WINDOW),
    }


def expected_statement() -> dict[str, Any]:
    """Return the theorem and exact downstream residual-branch handoff."""

    return {
        "delta": str(DELTA),
        "channel_radius": str(RADIUS),
        "trigger": "T12",
        "conclusion_any": ["p12_lost", "p13_lost"],
        "cuts": [str(CUT_LEFT), str(CUT_RIGHT)],
        "p12_owner_window": [str(value) for value in A12_WINDOW_EXACT],
        "p13_owner_window": [str(value) for value in A13_WINDOW_EXACT],
        "p13_singleton_handoff": {
            "channel_reduced_interval": [str(CUT_LEFT), str(RADIUS)],
            "residual_qd_branches": [
                list(branch) for branch in P13_RESIDUAL_BRANCHES
            ],
        },
    }


def generate():
    records = []
    specs = owner_specs()
    for index, (label, endpoint, branch, root_r, root_a) in enumerate(specs, 1):
        tree = tree2(endpoint, Box2(root_r, root_a), root_r, branch)
        records.append(["owner", label, endpoint, list(branch),
                        interval_hex(root_r), interval_hex(root_a), tree])
        if index % 16 == 0 or index == len(specs):
            print(f"generated owner tree {index}/{len(specs)}",
                  file=sys.stderr, flush=True)
    for p12_branch in P12_GROUPED:
        for p13_branch in P13_RESIDUAL_BRANCHES:
            tree = tree6(Box6(MIDDLE_R, A12_WINDOW, A13_WINDOW),
                         p12_branch, p13_branch)
            records.append(["combined", list(p12_branch), list(p13_branch), tree])
            print(f"generated combined tree {list(p12_branch)} x {list(p13_branch)}",
                  file=sys.stderr, flush=True)
    payload = {
        "kind": KIND,
        "status": "certified",
        "statement": expected_statement(),
        "channel_domain_audit": validate_channel_domain(),
        "row_sign_audit": validate_row_signs(),
        "coverage_audit": validate_coverage_manifest(),
        "records": records,
    }
    payload["transcript_sha256"] = hashlib.sha256(
        json.dumps(records, separators=(",", ":"), sort_keys=True).encode("ascii")
    ).hexdigest()
    return payload


def replay(payload):
    assert payload["kind"] == KIND
    assert payload["status"] == "certified"
    assert payload["statement"] == expected_statement()
    assert payload["channel_domain_audit"] == validate_channel_domain()
    assert payload["row_sign_audit"] == validate_row_signs()
    assert payload["coverage_audit"] == validate_coverage_manifest()
    stats_rows = []
    specs = owner_specs()
    owner_records = payload["records"][:len(specs)]
    combined_records = payload["records"][len(specs):]
    assert len(owner_records) == len(specs)
    for record, spec in zip(owner_records, specs, strict=True):
        label, endpoint, branch, root_r, root_a = spec
        assert record[:6] == ["owner", label, endpoint, list(branch),
                              interval_hex(root_r), interval_hex(root_a)]
        stats_rows.append(replay2(endpoint, record[6], Box2(root_r, root_a),
                                  root_r, branch))
    combined_specs = tuple(itertools.product(
        P12_GROUPED, P13_RESIDUAL_BRANCHES
    ))
    assert len(combined_records) == len(combined_specs)
    for record, (p12_branch, p13_branch) in zip(
        combined_records, combined_specs, strict=True
    ):
        assert record[:3] == ["combined", list(p12_branch), list(p13_branch)]
        stats_rows.append(replay6(
            record[3], Box6(MIDDLE_R, A12_WINDOW, A13_WINDOW),
            p12_branch, p13_branch,
        ))
    records = payload["records"]
    assert payload["transcript_sha256"] == hashlib.sha256(
        json.dumps(records, separators=(",", ":"), sort_keys=True).encode("ascii")
    ).hexdigest()
    return {
        "records": len(stats_rows),
        "leaves": sum(row[1] for row in stats_rows),
        "prunes": sum(row[2] for row in stats_rows),
        "splits": sum(row[3] for row in stats_rows),
        "nodes": sum(row[0] for row in stats_rows),
        "maximum_depth": max(row[4] for row in stats_rows),
        "minimum_margin": min(row[5] for row in stats_rows),
    }


def replay_certificate(path: Path = DEFAULT_CERTIFICATE) -> dict[str, Any]:
    """Load and replay the canonical certificate without importing a solver."""

    payload = json.loads(path.read_text(encoding="utf-8"))
    return replay(payload)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--generate", action="store_true")
    parser.add_argument("--certificate", type=Path, default=DEFAULT_CERTIFICATE)
    args = parser.parse_args()
    if args.generate:
        payload = generate()
        args.certificate.write_text(
            json.dumps(payload, separators=(",", ":"), sort_keys=True) + "\n",
            encoding="utf-8",
        )
    print(json.dumps(replay_certificate(args.certificate), indent=2))


if __name__ == "__main__":
    main()
