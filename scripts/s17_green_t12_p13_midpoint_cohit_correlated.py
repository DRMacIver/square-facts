#!/usr/bin/env python3
"""Certify the conditional p10--p14 cohit deletion at ``delta=1/250``.

Candidate B first confines the p13-owner orientation to
[-241/1000,-17/100].
For either residual Q--D separating axis, this script proves that the
midpoint of p10 and p14 has both D-local coordinates strictly between
-37/100 and 37/100.  Its distance from every face of D is therefore strictly
greater than 13/100.

Generation uses SciPy only to propose binary64 Farkas weights.  Replay checks
the stored subdivision and weights with outward-rounded interval arithmetic
and imports no optimizer.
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

import s17_green_defect_midpoint_cohits as generic_midpoint  # noqa: E402
import s17_green_t12_endpoint_disjunction_correlated as endpoint  # noqa: E402


m = endpoint.m
Interval = m.Interval
ZERO, HALF, ONE, TWO = m.ZERO, m.HALF, m.ONE, m.TWO
KIND = "s17_green_t12_p13_midpoint_cohit_correlated_farkas_v1"
DEFAULT_CERTIFICATE = (
    ROOT / "doc" / "certificates"
    / "s17-green-t12-p13-midpoint-cohit-correlated.cert.json"
)
CUT = Fraction(3, 20)
R_UPPER = Fraction(241, 1000)
R_RANGE = Interval(m.lower_float(CUT), m.upper_float(R_UPPER))
OWNER_A_EXACT = (Fraction(-241, 1000), Fraction(-17, 100))
A_RANGE = Interval(
    m.lower_float(OWNER_A_EXACT[0]), m.upper_float(OWNER_A_EXACT[1])
)
QD_CHOICES = tuple(
    (branch[2], branch[3]) for branch in endpoint.P13_RESIDUAL_BRANCHES
)
THRESHOLD = Fraction(37, 100)
RESERVE = Fraction(13, 100)
TARGETS = tuple(itertools.product(("e", "f"), (-1, 1)))
BRANCHES = tuple((*qd_choice, axis, sign)
                 for qd_choice in QD_CHOICES for axis, sign in TARGETS)
MAX_DEPTH = 30


def interval_hex(value: Interval) -> list[str]:
    return [value.lo.hex(), value.hi.hex()]


def validate_domain() -> dict[str, Any]:
    """Certify that every feasible positive channel has ``r<R_UPPER``."""

    x = Interval(0.0, m.upper_float(R_UPPER * R_UPPER))
    p = m.sqrt_interval(TWO - x)
    denominator = m.SQRT2 + p
    derivative = HALF - ONE / denominator - x / (
        TWO * p * denominator * denominator
    )
    if derivative.lo <= 0.0:
        raise ArithmeticError(("angular cost not increasing", derivative))
    boundary = m.channel_terms(m.rational_interval(R_UPPER)).remaining
    if boundary.hi >= 0.0:
        raise ArithmeticError(("upper guard remains feasible", boundary))
    return {
        "argument": "angular cost A(r^2) increases for r>0; remaining(R_UPPER)<0",
        "angular_cost_derivative": interval_hex(derivative),
        "upper_remaining": interval_hex(boundary),
        "r_upper": str(R_UPPER),
    }


def frame(reduced: Interval):
    c, s = m.orientation(reduced)
    return (c, s), (-s, c)


def qd_halfplane(r: Interval, de, df, qd_choice):
    """Return the support-eliminated residual Q--D separating row."""

    terms = m.channel_terms(r)
    if terms.remaining.hi < 0.0:
        return None, terms.remaining
    qd_axis_name, qd_sign = qd_choice
    sigma = qd_sign
    if qd_axis_name == "owner_f":
        axis = df
        d_e_projection, d_f_projection = ZERO, ONE
        radius = HALF + (
            m.dot(terms.q_e, axis).abs() + m.dot(terms.q_f, axis).abs()
        ) / TWO
    elif qd_axis_name == "q_e":
        axis = terms.q_e
        d_e_projection = m.dot(de, axis)
        d_f_projection = m.dot(df, axis)
        radius = HALF + (
            d_e_projection.abs() + d_f_projection.abs()
        ) / TWO
    else:
        raise ValueError(qd_axis_name)
    w_constant = (ONE - terms.qx0) * axis[0] - terms.d0 * axis[1]
    rhs = (
        sigma * w_constant - radius
        + m.channel_bonus(terms, axis, sigma)
    )
    return (
        sigma * d_e_projection,
        sigma * d_f_projection,
        rhs,
    ), terms.remaining


def add(rows, x, y, rhs):
    m.add_row(rows, x, y, rhs)


def rows_for(r, a, branch):
    terms = m.channel_terms(r)
    if terms.remaining.hi < 0.0:
        return None, terms.remaining
    qd_axis, qd_sign, target_axis, target_sign = branch
    de, df = frame(a)
    rows = []
    add(rows, ONE, ZERO, HALF)
    add(rows, -ONE, ZERO, HALF)
    add(rows, ZERO, ONE, HALF)
    add(rows, ZERO, -ONE, HALF)

    # D contains p13; canonical escape has p10 beyond e- and p14 beyond e+.
    p10 = (m.U, -m.T)
    add(rows, ONE, ZERO, -HALF - m.dot(p10, de))
    add(rows, -ONE, ZERO, de[0] - HALF)

    halfplane, _ = qd_halfplane(
        r, de, df, (qd_axis, qd_sign)
    )
    if halfplane is None:
        raise AssertionError("feasible midpoint channel unexpectedly pruned")
    q_alpha, q_beta, q_rhs = halfplane
    add(rows, q_alpha, q_beta, q_rhs)

    # m=(p10+p14)/2, relative to p13.  If its selected signed local
    # coordinate were at least 37/100, this additional row would hold.
    midpoint_displacement = ((m.U + ONE) / m.TWO, -m.T / m.TWO)
    target_frame = de if target_axis == "e" else df
    midpoint_projection = m.dot(midpoint_displacement, target_frame)
    sign = m.exact(float(target_sign))
    if target_axis == "e":
        add(rows, -sign, ZERO,
            sign * midpoint_projection - m.rational_interval(THRESHOLD))
    else:
        add(rows, ZERO, -sign,
            sign * midpoint_projection - m.rational_interval(THRESHOLD))
    if len(rows) != 8:
        raise AssertionError(len(rows))
    return rows, terms.remaining


@dataclass(frozen=True)
class Box:
    r: Interval
    a: Interval
    depth: int = 0


def midpoint(value):
    return value.lo / 2.0 + value.hi / 2.0


def discover(box, branch):
    import numpy as np
    from scipy.optimize import linprog

    r = m.exact(m.feasible_channel_sample(box.r))
    rows, _ = rows_for(r, m.exact(midpoint(box.a)), branch)
    if rows is None:
        return None
    matrix = np.asarray([[midpoint(value) for value in row[:2]] for row in rows])
    rhs = np.asarray([midpoint(row[2]) for row in rows])
    equality = np.vstack((matrix.T, np.ones(len(rows))))
    result = linprog(rhs, A_eq=equality, b_eq=np.asarray((0.0, 0.0, 1.0)),
                     bounds=(0.0, None), method="highs")
    if not result.success or result.fun >= -1e-12:
        return None
    return [0.0 if value < 1e-14 else max(float(value), 0.0)
            for value in result.x]


def replay_weights(rows, sparse):
    residual_x = ZERO
    residual_y = ZERO
    rhs_sum = ZERO
    seen = set()
    for entry in sparse:
        if not isinstance(entry, list) or len(entry) != 2:
            raise AssertionError(entry)
        index, encoded = entry
        if type(index) is not int or index in seen or not 0 <= index < len(rows):
            raise AssertionError(index)
        weight = float.fromhex(encoded)
        if not math.isfinite(weight) or weight <= 0.0 or weight.hex() != encoded:
            raise AssertionError(encoded)
        seen.add(index)
        lam = m.exact(weight)
        residual_x = residual_x + lam * rows[index][0]
        residual_y = residual_y + lam * rows[index][1]
        rhs_sum = rhs_sum + lam * rows[index][2]
    if not seen:
        raise AssertionError("empty Farkas multiplier")
    defect = rhs_sum + HALF * (residual_x.abs() + residual_y.abs())
    if defect.hi >= 0.0:
        raise AssertionError(("nonnegative defect", defect))
    return -defect.hi


def certify(box, branch):
    weights = discover(box, branch)
    if weights is None:
        return None
    sparse = [[index, value.hex()] for index, value in enumerate(weights) if value]
    rows, _ = rows_for(box.r, box.a, branch)
    if rows is None:
        return None
    try:
        margin = replay_weights(rows, sparse)
    except AssertionError:
        return None
    return margin, sparse


def split_box(box, force_r=False):
    widths = {
        "r": (box.r.hi - box.r.lo) / (R_RANGE.hi - R_RANGE.lo),
        "a": (box.a.hi - box.a.lo) / (A_RANGE.hi - A_RANGE.lo),
    }
    coordinate = "r" if force_r else max(("r", "a"), key=widths.get)
    value = getattr(box, coordinate)
    split = midpoint(value)
    values = {"r": box.r, "a": box.a}
    lo_values, hi_values = dict(values), dict(values)
    lo_values[coordinate] = Interval(value.lo, split)
    hi_values[coordinate] = Interval(split, value.hi)
    return coordinate, split, Box(**lo_values, depth=box.depth + 1), Box(
        **hi_values, depth=box.depth + 1
    )


def generate_tree(box, branch):
    remaining = m.channel_terms(box.r).remaining
    if remaining.hi < 0.0:
        return ["prune", remaining.hi.hex()]
    certified = certify(box, branch)
    if certified is not None:
        margin, sparse = certified
        return ["leaf", margin.hex(), sparse]
    if box.depth >= MAX_DEPTH:
        raise AssertionError(("maximum depth", branch, box))
    normalized_r = (box.r.hi - box.r.lo) / (R_RANGE.hi - R_RANGE.lo)
    force_r = remaining.lo < 0.0 <= remaining.hi and normalized_r > 2**-14
    coordinate, split, low, high = split_box(box, force_r)
    return ["split", coordinate, split.hex(),
            generate_tree(low, branch), generate_tree(high, branch)]


def replay_tree(tree, box, branch, stats):
    stats["nodes"] += 1
    stats["maximum_depth"] = max(stats["maximum_depth"], box.depth)
    tag = tree[0]
    if tag == "prune":
        remaining = m.channel_terms(box.r).remaining
        if remaining.hi >= 0.0 or tree[1] != remaining.hi.hex():
            raise AssertionError(("bad prune", branch, box))
        stats["prunes"] += 1
        return
    if tag == "leaf":
        rows, _ = rows_for(box.r, box.a, branch)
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
    value = getattr(box, coordinate)
    split = float.fromhex(tree[2])
    if not value.lo < split < value.hi or split.hex() != tree[2]:
        raise AssertionError((coordinate, tree[2]))
    values = {"r": box.r, "a": box.a}
    low_values, high_values = dict(values), dict(values)
    low_values[coordinate] = Interval(value.lo, split)
    high_values[coordinate] = Interval(split, value.hi)
    stats["splits"] += 1
    replay_tree(tree[3], Box(**low_values, depth=box.depth + 1), branch, stats)
    replay_tree(tree[4], Box(**high_values, depth=box.depth + 1), branch, stats)


def canonical_bytes(data):
    return (json.dumps(data, sort_keys=True, separators=(",", ":")) + "\n").encode()


def validate_identities() -> dict[str, Any]:
    """Audit the midpoint signs, residual rows, and convexity handoff."""

    sp = m.sp
    u, t, c, s, alpha, beta = sp.symbols(
        "u t c s alpha beta", real=True
    )
    p10_e, p10_f = u * c - t * s, -u * s - t * c
    p14_e, p14_f = c, -s
    midpoint_e = alpha + (p10_e + p14_e) / 2
    midpoint_f = beta + (p10_f + p14_f) / 2
    assert sp.expand(
        midpoint_e - (alpha + ((u + 1) * c - t * s) / 2)
    ) == 0
    assert sp.expand(
        midpoint_f - (beta + (-(u + 1) * s - t * c) / 2)
    ) == 0
    assert THRESHOLD + RESERVE == Fraction(1, 2)
    assert QD_CHOICES == tuple(
        (branch[2], branch[3])
        for branch in endpoint.P13_RESIDUAL_BRANCHES
    )

    sample_r, sample_a = m.exact(0.18), m.exact(-0.18)
    for qd_choice in QD_CHOICES:
        base_rows, _ = m.build_rows(
            sample_r, sample_a, "e-", "e+", *qd_choice
        )
        assert base_rows is not None
        for target_axis, target_sign in TARGETS:
            rows, _ = rows_for(
                sample_r,
                sample_a,
                (*qd_choice, target_axis, target_sign),
            )
            assert rows is not None
            assert rows[:4] == base_rows[:4]
            assert rows[4] == base_rows[8]
            assert rows[5] == base_rows[9]
            assert rows[6] == base_rows[10]

    assert generic_midpoint.TUBE_ENDPOINTS["R2"] == (10, 14)
    assert Fraction(generic_midpoint.MAX_INCREMENT) >= endpoint.DELTA
    return {
        "p10_minus_p13": "(u,-t)",
        "p14_minus_p13": "(1,0)",
        "midpoint_owner_coordinates": [
            "alpha+((u+1)c-t*s)/2",
            "beta+(-(u+1)s-t*c)/2",
        ],
        "closed_violation_row": (
            "sign*coordinate>=37/100 is encoded as "
            "-sign*owner_coordinate<=sign*projection-37/100"
        ),
        "residual_rows_match_endpoint_certificate": True,
        "generic_r2_endpoints": [10, 14],
        "convexity_bridge": (
            "a closed square containing p10,p14 contains their midpoint; "
            "every neighbourhood of that point meets its interior"
        ),
    }


def expected_statement() -> dict[str, Any]:
    return {
        "delta": str(endpoint.DELTA),
        "channel_reduced_interval": [str(CUT), str(R_UPPER)],
        "owner_reduced_interval": [str(value) for value in OWNER_A_EXACT],
        "residual_qd_branches": [
            list(branch) for branch in endpoint.P13_RESIDUAL_BRANCHES
        ],
        "conditional_on": [
            "T12 channel geometry",
            "singleton p13-owner D",
            "p10 leaves D through e- and p14 leaves D through e+",
            "one endpoint-certificate residual Q--D SAT branch",
            "B guard confines the D orientation to [-241/1000,-17/100]",
        ],
        "point": "midpoint(p10,p14)",
        "strict_local_coordinate_absolute_upper": str(THRESHOLD),
        "strict_face_depth_lower": str(RESERVE),
        "conclusion": "midpoint(p10,p14) lies in the interior of D",
        "cohit_consequence": (
            "no unit square interior-disjoint from D can have both p10 and "
            "p14 in its closed set"
        ),
    }


def payload():
    root = Box(R_RANGE, A_RANGE)
    records = []
    for index, branch in enumerate(BRANCHES, 1):
        started = time.monotonic()
        tree = generate_tree(root, branch)
        print(f"midpoint {index}/{len(BRANCHES)} {branch} "
              f"seconds={time.monotonic() - started:.3f}", flush=True)
        records.append([list(branch), tree])
    result = {
        "kind": KIND,
        "status": "certified",
        "delta": str(endpoint.DELTA),
        "r_range": [R_RANGE.lo.hex(), R_RANGE.hi.hex()],
        "owner_orientation_window": [str(value) for value in OWNER_A_EXACT],
        "domain_audit": validate_domain(),
        "identities": validate_identities(),
        "statement": expected_statement(),
        "branches": records,
    }
    result["transcript_sha256"] = hashlib.sha256(
        canonical_bytes(records)
    ).hexdigest()
    return result


def replay(data):
    if data.get("kind") != KIND or data.get("status") != "certified":
        raise AssertionError(data.get("kind"))
    if data.get("delta") != str(endpoint.DELTA):
        raise AssertionError(data.get("delta"))
    if data.get("r_range") != [R_RANGE.lo.hex(), R_RANGE.hi.hex()]:
        raise AssertionError("r range mismatch")
    if data.get("owner_orientation_window") != [
        str(value) for value in OWNER_A_EXACT
    ]:
        raise AssertionError("owner orientation window mismatch")
    if data.get("domain_audit") != validate_domain():
        raise AssertionError("domain audit mismatch")
    if data.get("identities") != validate_identities():
        raise AssertionError("identity audit mismatch")
    if data.get("statement") != expected_statement():
        raise AssertionError("statement mismatch")
    expected = [list(branch) for branch in BRANCHES]
    if [record[0] for record in data["branches"]] != expected:
        raise AssertionError("branch manifest mismatch")
    stats = {
        "roots": len(BRANCHES), "nodes": 0, "leaves": 0, "prunes": 0,
        "splits": 0, "maximum_depth": 0, "minimum_margin": math.inf,
    }
    root = Box(R_RANGE, A_RANGE)
    for encoded_branch, tree in data["branches"]:
        replay_tree(tree, root, tuple(encoded_branch), stats)
    if data.get("transcript_sha256") != hashlib.sha256(
        canonical_bytes(data["branches"])
    ).hexdigest():
        raise AssertionError("transcript hash mismatch")
    stats["sha256"] = hashlib.sha256(canonical_bytes(data)).hexdigest()
    return stats


def replay_certificate(path: Path = DEFAULT_CERTIFICATE) -> dict[str, Any]:
    data = json.loads(path.read_text(encoding="utf-8"))
    return replay(data)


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
