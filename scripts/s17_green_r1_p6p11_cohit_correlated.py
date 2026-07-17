#!/usr/bin/env python3
"""Certify that an empty R1 square excludes a p6--p11 co-hit.

This is an independent two-square lemma at ``delta=3/500``.  Translate the
deformed Green scaffold so that ``p6=0`` and put

    A=p5=(-1,0), C=p10=(U-1,T), D=p11=(U,T).

If a unit square F is threaded by the defect segment 0--C and avoids A, and a
unit square O contains 0,D, then F and O cannot have disjoint interiors.  No
top-channel square, container wall, or other point exclusion is used.

The threading normal is parameterized relative to C.  The p5 side-escape
sign is fixed, while its normal-escape sign is correlated with the sign of
the relative sine.  Together with four midpoint-forced SAT axes this gives
exactly twelve roots.

Generation imports SciPy only to propose binary64 Farkas weights.  Replay
checks the stored subdivision and weights with outward-rounded interval
arithmetic and imports no optimizer.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
import sys
import time
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any


ROOT = Path(__file__).resolve().parents[1]
scripts_path = str(ROOT / "scripts")
if scripts_path not in sys.path:
    sys.path.insert(0, scripts_path)

import s17_green_adjacent_threading as m  # noqa: E402


Interval = m.Interval
KIND = "s17_green_r1_p6p11_cohit_correlated_farkas_v1"
DEFAULT_CERTIFICATE = (
    ROOT / "doc" / "certificates"
    / "s17-green-r1-p6p11-cohit-correlated.cert.json"
)
DELTA = Fraction(3, 500)
MAX_DEPTH = 24
NVAR = 4
VARIABLE_BOUNDS = (1.0,) * NVAR
ESCAPES = ("normal+", "normal-", "side-")
SAT_AXES = ("normal", "side", "oe", "of")
BRANCHES = tuple(itertools.product(ESCAPES, SAT_AXES))
SAT_SIGNS = {"normal": 1, "side": -1, "oe": -1, "of": 1}


def lower_float(value: Fraction) -> float:
    result = float(value)
    while m.exact_float(result) > value:
        result = m.down(result)
    return result


def upper_float(value: Fraction) -> float:
    result = float(value)
    while m.exact_float(result) < value:
        result = m.up(result)
    return result


def rational_interval(value: Fraction) -> Interval:
    return Interval(lower_float(value), upper_float(value))


def exact(value: float) -> Interval:
    """Match the deliberately conservative singleton convention."""

    return Interval.point(float(value))


ZERO = exact(0.0)
HALF = exact(0.5)
ONE = exact(1.0)
TWO = exact(2.0)
SCAFFOLD_TWO = Interval(2.0, 2.0)

# The deformed scaffold at delta=3/500.  As in the other deformed Green
# certificates, W=U-T is moved and P=U+T is restored to the unit circle.
T0 = (12.0 + 2.0 * m.SQRT2) / 17.0
U0 = (8.0 * m.SQRT2 - 3.0) / 17.0
W0 = U0 - T0
W = W0 + rational_interval(DELTA)
P = m.sqrt_interval(SCAFFOLD_TWO - m.square_interval(W))
U = (P + W) / SCAFFOLD_TWO
T = (P - W) / SCAFFOLD_TWO

A = (-ONE, ZERO)
C = (U - ONE, T)
D = (U, T)
D2 = m.dot(C, C)
DLEN = m.sqrt_interval(D2)
CDIR = (C[0] / DLEN, C[1] / DLEN)
SBASE = (CDIR[1], -CDIR[0])
VMAX = m.sqrt_interval(ONE - ONE / D2)


def interval_hex(value: Interval) -> list[str]:
    return [value.lo.hex(), value.hi.hex()]


def midpoint(value: Interval) -> float:
    return value.lo / 2.0 + value.hi / 2.0


def vdot(first, second):
    return first[0] * second[0] + first[1] * second[1]


def orientation(reduced: Interval):
    total = m.sqrt_interval(TWO - m.square_interval(reduced))
    return (total + reduced) / TWO, (total - reduced) / TWO


def frame(reduced: Interval):
    c, s = orientation(reduced)
    return (c, s), (-s, c)


def add(rows, coefficients, rhs):
    rows.append((
        tuple(coefficients),
        rhs if isinstance(rhs, Interval) else exact(rhs),
    ))


def support(e, f, axis):
    return (vdot(e, axis).abs() + vdot(f, axis).abs()) / TWO


@dataclass(frozen=True)
class Box:
    v: Interval
    o: Interval
    depth: int = 0


FULL_ROOT = Box(Interval(-VMAX.hi, VMAX.hi), Interval(-1.0, 1.0))


def root_for(branch) -> Box:
    escape = branch[0]
    if escape == "normal+":
        return Box(Interval(-VMAX.hi, 0.0), Interval(-1.0, 1.0))
    if escape == "normal-":
        return Box(Interval(0.0, VMAX.hi), Interval(-1.0, 1.0))
    if escape == "side-":
        return FULL_ROOT
    raise ValueError(escape)


def rows_for(box: Box, branch):
    v = box.v
    cosine = m.sqrt_interval(ONE - m.square_interval(v))
    normal = (
        cosine * CDIR[0] + v * SBASE[0],
        cosine * CDIR[1] + v * SBASE[1],
    )
    side = (
        cosine * SBASE[0] - v * CDIR[0],
        cosine * SBASE[1] - v * CDIR[1],
    )
    oe, of = frame(box.o)
    q = DLEN * cosine
    if q.hi <= 1.0:
        return None
    ratio = -v / cosine

    rows = []
    # Opposite-normal-face threading of 0--C.  The centre of F has local
    # coordinates (x,y) in (normal,side).
    add(rows, (-ONE, ZERO, ZERO, ZERO), -HALF)
    add(rows, (ONE, ZERO, ZERO, ZERO), q - HALF)
    for face_sign in (-1, 1):
        shift = exact(float(face_sign)) * HALF
        add(rows, (ratio, -ONE, ZERO, ZERO), HALF - ratio * shift)
        add(rows, (-ratio, ONE, ZERO, ZERO), HALF + ratio * shift)

    # O contains 0 and D.  Its centre has local coordinates (u,v) in
    # (oe,of); these are the final two LP variables.
    de, df = vdot(D, oe), vdot(D, of)
    add(rows, (ZERO, ZERO, ONE, ZERO), HALF)
    add(rows, (ZERO, ZERO, -ONE, ZERO), HALF)
    add(rows, (ZERO, ZERO, ZERO, ONE), HALF)
    add(rows, (ZERO, ZERO, ZERO, -ONE), HALF)
    add(rows, (ZERO, ZERO, -ONE, ZERO), HALF - de)
    add(rows, (ZERO, ZERO, ONE, ZERO), HALF + de)
    add(rows, (ZERO, ZERO, ZERO, -ONE), HALF - df)
    add(rows, (ZERO, ZERO, ZERO, ONE), HALF + df)

    escape, sat_axis = branch
    if escape == "normal-":
        add(rows, (-ONE, ZERO, ZERO, ZERO),
            -HALF - vdot(A, normal))
    elif escape == "normal+":
        add(rows, (ONE, ZERO, ZERO, ZERO),
            vdot(A, normal) - HALF)
    elif escape == "side-":
        add(rows, (ZERO, -ONE, ZERO, ZERO),
            -HALF - vdot(A, side))
    else:
        raise ValueError(escape)

    axes = {"normal": normal, "side": side, "oe": oe, "of": of}
    axis = axes[sat_axis]
    sign = SAT_SIGNS[sat_axis]
    radius = support(normal, side, axis) + support(oe, of, axis)
    # sign*(F-O).axis >= radius, with F=x*n+y*s and O=u*oe+v*of.
    add(rows, (
        -sign * vdot(normal, axis),
        -sign * vdot(side, axis),
        sign * vdot(oe, axis),
        sign * vdot(of, axis),
    ), -radius)
    if len(rows) != 16:
        raise AssertionError(len(rows))
    return rows


def discover(box: Box, branch):
    import numpy as np
    from scipy.optimize import linprog

    rows = rows_for(box, branch)
    if rows is None:
        return None
    matrix = np.asarray([
        [midpoint(value) for value in coefficients]
        for coefficients, _ in rows
    ])
    rhs = np.asarray([midpoint(value) for _, value in rows])
    equality = np.vstack((matrix.T, np.ones(len(rows))))
    result = linprog(
        rhs,
        A_eq=equality,
        b_eq=np.r_[np.zeros(NVAR), 1.0],
        bounds=(0.0, None),
        method="highs",
    )
    if not result.success or result.fun >= -1e-12:
        return None
    return [
        0.0 if value < 1e-14 else max(float(value), 0.0)
        for value in result.x
    ]


def replay_weights(rows, sparse):
    residual = [ZERO] * NVAR
    rhs = ZERO
    seen = set()
    for entry in sparse:
        if not isinstance(entry, list) or len(entry) != 2:
            raise AssertionError(entry)
        index, encoded = entry
        if type(index) is not int or index in seen or not 0 <= index < len(rows):
            raise AssertionError(index)
        weight = float.fromhex(encoded)
        if (
            not math.isfinite(weight)
            or weight <= 0.0
            or weight.hex() != encoded
        ):
            raise AssertionError(encoded)
        seen.add(index)
        lam = exact(weight)
        rhs = rhs + lam * rows[index][1]
        for variable in range(NVAR):
            residual[variable] = (
                residual[variable] + lam * rows[index][0][variable]
            )
    if not seen:
        raise AssertionError("empty Farkas multiplier")
    defect = rhs
    for value, bound in zip(residual, VARIABLE_BOUNDS):
        defect = defect + value.abs() * bound
    if defect.hi >= 0.0:
        raise AssertionError(("nonnegative defect", defect))
    return -defect.hi


def certify(box: Box, branch):
    weights = discover(box, branch)
    if weights is None:
        return None
    sparse = [
        [index, value.hex()]
        for index, value in enumerate(weights)
        if value
    ]
    rows = rows_for(box, branch)
    if rows is None:
        return None
    try:
        margin = replay_weights(rows, sparse)
    except AssertionError:
        return None
    return margin, sparse


def split_box(box: Box):
    widths = {
        "v": box.v.hi - box.v.lo,
        "o": box.o.hi - box.o.lo,
    }
    coordinate = max(("v", "o"), key=widths.get)
    value = getattr(box, coordinate)
    split = midpoint(value)
    if not value.lo < split < value.hi:
        raise AssertionError(("unsplittable box", box, coordinate))
    values = {"v": box.v, "o": box.o}
    low_values, high_values = dict(values), dict(values)
    low_values[coordinate] = Interval(value.lo, split)
    high_values[coordinate] = Interval(split, value.hi)
    return (
        coordinate,
        split,
        Box(**low_values, depth=box.depth + 1),
        Box(**high_values, depth=box.depth + 1),
    )


def generate_tree(box: Box, branch):
    rows = rows_for(box, branch)
    if rows is None:
        return ["prune"]
    certified = certify(box, branch)
    if certified is not None:
        margin, sparse = certified
        return ["leaf", margin.hex(), sparse]
    if box.depth >= MAX_DEPTH:
        raise AssertionError(("maximum depth", branch, box))
    coordinate, split, low, high = split_box(box)
    return [
        "split", coordinate, split.hex(),
        generate_tree(low, branch), generate_tree(high, branch),
    ]


def replay_tree(tree, box: Box, branch, stats):
    stats["nodes"] += 1
    stats["maximum_depth"] = max(stats["maximum_depth"], box.depth)
    tag = tree[0]
    if tag == "prune":
        if len(tree) != 1 or rows_for(box, branch) is not None:
            raise AssertionError(("bad prune", branch, box))
        stats["prunes"] += 1
        return
    if tag == "leaf":
        if len(tree) != 3:
            raise AssertionError(tree)
        rows = rows_for(box, branch)
        if rows is None:
            raise AssertionError("leaf on pruned box")
        margin = replay_weights(rows, tree[2])
        if tree[1] != margin.hex():
            raise AssertionError((tree[1], margin.hex()))
        stats["leaves"] += 1
        stats["minimum_margin"] = min(stats["minimum_margin"], margin)
        return
    if tag != "split" or len(tree) != 5:
        raise AssertionError(tree)
    coordinate = tree[1]
    if coordinate not in ("v", "o"):
        raise AssertionError(coordinate)
    value = getattr(box, coordinate)
    split = float.fromhex(tree[2])
    if not value.lo < split < value.hi or split.hex() != tree[2]:
        raise AssertionError((coordinate, tree[2]))
    values = {"v": box.v, "o": box.o}
    low_values, high_values = dict(values), dict(values)
    low_values[coordinate] = Interval(value.lo, split)
    high_values[coordinate] = Interval(split, value.hi)
    stats["splits"] += 1
    replay_tree(
        tree[3], Box(**low_values, depth=box.depth + 1), branch, stats
    )
    replay_tree(
        tree[4], Box(**high_values, depth=box.depth + 1), branch, stats
    )


def canonical_bytes(data) -> bytes:
    return (
        json.dumps(data, sort_keys=True, separators=(",", ":")) + "\n"
    ).encode()


def validate_identities() -> dict[str, Any]:
    """Audit the rhombus identities and the complete sign partition."""

    import sympy as sp

    u, t = sp.symbols("u t", positive=True, real=True)
    a = sp.Matrix((-1, 0))
    c = sp.Matrix((u - 1, t))
    d = sp.Matrix((u, t))
    w = a - c / 2
    unit_relation = {t**2: 1 - u**2}
    assert sp.expand((c.dot(c)).subs(unit_relation)) == 2 * (1 - u)
    assert c - d == sp.Matrix((-1, 0))
    assert sp.expand((w.dot(c)).subs(unit_relation)) == 0
    assert c / 2 - d / 2 == sp.Matrix((-sp.Rational(1, 2), 0))
    # Clockwise(C)=(t,1-u); w dot Clockwise(C)=-t after U^2+T^2=1.
    clockwise = sp.Matrix((t, 1 - u))
    assert sp.expand(w.dot(clockwise)) == -t

    unit_interval = U * U + T * T
    if not unit_interval.lo <= 1.0 <= unit_interval.hi:
        raise ArithmeticError(("unit relation", unit_interval))
    if not DLEN.lo > 1.0 or not 0.0 < VMAX.lo < VMAX.hi < 0.2:
        raise ArithmeticError((DLEN, VMAX))
    if not CDIR[0].hi < 0.0 or not CDIR[1].lo > 0.0:
        raise ArithmeticError(("C direction", CDIR))
    if not SBASE[0].lo > 0.0 or not SBASE[1].lo > 0.0:
        raise ArithmeticError(("side direction", SBASE))

    full_v = FULL_ROOT.v
    full_cosine = m.sqrt_interval(ONE - m.square_interval(full_v))
    normal = (
        full_cosine * CDIR[0] + full_v * SBASE[0],
        full_cosine * CDIR[1] + full_v * SBASE[1],
    )
    side_axis = (
        full_cosine * SBASE[0] - full_v * CDIR[0],
        full_cosine * SBASE[1] - full_v * CDIR[1],
    )
    if not normal[0].hi < 0.0 or not side_axis[0].lo > 0.0:
        raise ArithmeticError(("thread-frame x signs", normal, side_axis))

    # The residual correction in replay uses |x|,|y|,|u|,|v|<=1.  The
    # normal threading rows give 1/2<=x<=|C|-1/2.  Either crossing row then
    # gives |y|<=1/2+|v/cos|*(x+1/2), bounded here by replacing x+1/2 by
    # |C|.  Containment of 0 in O directly gives |u|,|v|<=1/2.
    relative_abs = Interval(0.0, VMAX.hi)
    ratio_abs = relative_abs / full_cosine
    y_bound = HALF + ratio_abs * DLEN
    x_bound = DLEN - HALF
    if not x_bound.hi < 1.0 or not y_bound.hi < 1.0:
        raise ArithmeticError(("translation bounds", x_bound, y_bound))

    expected_branches = [
        [escape, axis] for escape in ESCAPES for axis in SAT_AXES
    ]
    if [list(branch) for branch in BRANCHES] != expected_branches:
        raise AssertionError("branch product is not exhaustive")
    roots = {escape: root_for((escape, "normal")) for escape in ESCAPES}
    if not (
        roots["normal+"].v.lo == -VMAX.hi
        and roots["normal+"].v.hi == 0.0
        and roots["normal-"].v.lo == 0.0
        and roots["normal-"].v.hi == VMAX.hi
        and roots["side-"].v == FULL_ROOT.v
    ):
        raise AssertionError(("bad v-sign cover", roots))

    return {
        "unit_relation": "U^2+T^2=1",
        "defect_length_squared": "|C|^2=2(1-U)>1",
        "horizontal_midpoint_difference": "C/2-D/2=(-1/2,0)",
        "perpendicular_identity": "(A-C/2).C=0",
        "clockwise_sign_identity": (
            "(A-C/2).clockwise(C)=-T<0"
        ),
        "normal_escape_sign": (
            "(A-C/2).n has sign -v: normal+ uses v<=0; "
            "normal- uses v>=0"
        ),
        "side_escape_sign": "(A-C/2).s<0 on the full v-domain",
        "v_sign_partition": {
            "normal+": interval_hex(roots["normal+"].v),
            "normal-": interval_hex(roots["normal-"].v),
            "side-": interval_hex(roots["side-"].v),
        },
        "sat_signs": SAT_SIGNS,
        "thread_axis_x_signs": {
            "normal_x": interval_hex(normal[0]),
            "side_x": interval_hex(side_axis[0]),
        },
        "branch_manifest": expected_branches,
        "branch_count": 12,
        "translation_absolute_upper_bounds": {
            "x": interval_hex(x_bound),
            "y": interval_hex(y_bound),
            "u": "1/2",
            "v": "1/2",
        },
    }


def sensitivity_witness() -> dict[str, Any]:
    """Audit a strict counterexample after dropping only p5 avoidance."""

    rf = 0.3734483991161026
    ro = -0.5036562435662117
    f_center = (-0.68324667973794817, 0.19219448146009466)
    o_center = (0.65808561049053926, 0.25001349035156073)
    u = midpoint(U)
    t = midpoint(T)
    a = (-1.0, 0.0)
    c_point = (u - 1.0, t)
    d_point = (u, t)

    def dot(left, right):
        return left[0] * right[0] + left[1] * right[1]

    def sub(left, right):
        return left[0] - right[0], left[1] - right[1]

    def float_frame(reduced):
        total = math.sqrt(2.0 - reduced * reduced)
        cosine = (total + reduced) / 2.0
        sine = (total - reduced) / 2.0
        return (cosine, sine), (-sine, cosine)

    fe, ff = float_frame(rf)
    oe, of = float_frame(ro)
    normal, side = ff, fe
    q = dot(c_point, normal)
    k = dot(c_point, side)
    x = dot(f_center, normal)
    y = dot(f_center, side)
    thread_margins = [x - .5, q - .5 - x]
    for face_sign in (-1, 1):
        crossing = k * (x + face_sign * .5) / q - y
        thread_margins.append(.5 - abs(crossing))

    owner_margins = []
    for point in ((0.0, 0.0), d_point):
        for axis in (oe, of):
            owner_margins.append(.5 - abs(dot(sub(point, o_center), axis)))

    def square_support(e, f, axis):
        return .5 * (abs(dot(e, axis)) + abs(dot(f, axis)))

    separation_gaps = []
    for axis in (fe, ff, oe, of):
        separation_gaps.append(
            abs(dot(sub(f_center, o_center), axis))
            - square_support(fe, ff, axis)
            - square_support(oe, of, axis)
        )
    p5_depths = [
        .5 - abs(dot(sub(a, f_center), axis)) for axis in (fe, ff)
    ]
    minimum_thread = min(thread_margins)
    minimum_owner = min(owner_margins)
    separation = max(separation_gaps)
    minimum_p5_depth = min(p5_depths)
    if not (
        minimum_thread > .0016
        and minimum_owner > .0016
        and separation > .0016
        and minimum_p5_depth > .12
    ):
        raise ArithmeticError((
            thread_margins, owner_margins, separation_gaps, p5_depths
        ))
    return {
        "dropped_premise": "F avoids p5",
        "f_reduced_orientation": rf.hex(),
        "o_reduced_orientation": ro.hex(),
        "f_thread_axis": "f",
        "f_center_relative_to_p6": [value.hex() for value in f_center],
        "o_center_relative_to_p6": [value.hex() for value in o_center],
        "minimum_thread_margin": minimum_thread.hex(),
        "minimum_owner_margin": minimum_owner.hex(),
        "separation_margin": separation.hex(),
        "minimum_p5_interior_depth": minimum_p5_depth.hex(),
        "conclusion": (
            "all retained two-square premises are strict, but p5 lies "
            "strictly inside F"
        ),
    }


def expected_statement() -> dict[str, Any]:
    return {
        "delta": str(DELTA),
        "relative_points": {
            "p5": "A=(-1,0)",
            "p6": "0",
            "p10": "C=(U-1,T)",
            "p11": "D=(U,T)",
        },
        "hypotheses": [
            "F is a unit square threaded by segment p6--p10",
            "p5 is not in the interior of F",
            "O is a unit square whose interior contains p6 and p11",
        ],
        "conclusion": "F and O do not have disjoint interiors",
        "packing_consequence": (
            "a selected empty R1 square deletes co-hit edge (p6,p11)"
        ),
        "deliberately_unused": [
            "top-channel geometry",
            "container walls",
            "all scaffold point exclusions except p5",
        ],
        "relative_sine_domain": interval_hex(FULL_ROOT.v),
    }


def payload():
    records = []
    for index, branch in enumerate(BRANCHES, 1):
        started = time.monotonic()
        tree = generate_tree(root_for(branch), branch)
        print(
            f"R1-p6p11 {index}/{len(BRANCHES)} {branch} "
            f"seconds={time.monotonic() - started:.3f}",
            flush=True,
        )
        records.append([list(branch), tree])
    result = {
        "kind": KIND,
        "status": "certified",
        "delta": str(DELTA),
        "statement": expected_statement(),
        "identities": validate_identities(),
        "sensitivity_witness": sensitivity_witness(),
        "branches": records,
    }
    result["transcript_sha256"] = hashlib.sha256(
        canonical_bytes(records)
    ).hexdigest()
    return result


def replay(data):
    if data.get("kind") != KIND or data.get("status") != "certified":
        raise AssertionError(data.get("kind"))
    if data.get("delta") != str(DELTA):
        raise AssertionError(data.get("delta"))
    if data.get("statement") != expected_statement():
        raise AssertionError("statement mismatch")
    if data.get("identities") != validate_identities():
        raise AssertionError("identity/branch-cover audit mismatch")
    if data.get("sensitivity_witness") != sensitivity_witness():
        raise AssertionError("sensitivity witness mismatch")
    expected = [list(branch) for branch in BRANCHES]
    if [record[0] for record in data.get("branches", [])] != expected:
        raise AssertionError("branch manifest mismatch")
    stats = {
        "roots": len(BRANCHES),
        "nodes": 0,
        "leaves": 0,
        "prunes": 0,
        "splits": 0,
        "maximum_depth": 0,
        "minimum_margin": math.inf,
    }
    for encoded_branch, tree in data["branches"]:
        branch = tuple(encoded_branch)
        replay_tree(tree, root_for(branch), branch, stats)
    if data.get("transcript_sha256") != hashlib.sha256(
        canonical_bytes(data["branches"])
    ).hexdigest():
        raise AssertionError("transcript hash mismatch")
    stats["sha256"] = hashlib.sha256(canonical_bytes(data)).hexdigest()
    return stats


def replay_certificate(path: Path = DEFAULT_CERTIFICATE) -> dict[str, Any]:
    return replay(json.loads(path.read_text(encoding="utf-8")))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--certificate", type=Path, default=DEFAULT_CERTIFICATE)
    parser.add_argument("--generate", action="store_true")
    args = parser.parse_args()
    if args.generate:
        data = payload()
        args.certificate.write_bytes(canonical_bytes(data))
    print(json.dumps(replay_certificate(args.certificate), indent=2))


if __name__ == "__main__":
    main()
