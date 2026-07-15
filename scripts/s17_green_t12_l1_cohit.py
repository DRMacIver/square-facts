#!/usr/bin/env python3
"""Certify the conditional ``L1 + T12`` closed co-hit exclusion.

At ``delta=1/2500000``, no unit square D can contain both p9 and p13 in its
closed set while remaining interior-disjoint from both an L1-threaded empty
square F and a T12 top-channel square Q.  This is the conditional deletion
needed by the deformed Green matching ledger; the unconditional deletion is
false and is audited separately by :mod:`s17_green_t12_cohit_counterexample`.

The certificate proves a stronger relaxation.  It drops containment of D
and F, disjointness of Q and F, and all extra scaffold-point exclusions.
For fixed owner orientation and L1 threading angle, each of the 64 pairs of
separating-axis branches is a linear system in four centre coordinates.
Normal replay imports no optimizer and verifies stored dyadic Farkas vectors
over a complete outward-interval two-angle tree.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
from dataclasses import dataclass
from pathlib import Path
from typing import Any

import s17_green_t13_loss as base


KIND = "s17_green_t12_l1_cohit_farkas_v1"
ROOT = Path(__file__).resolve().parents[1]
DEFAULT_CERTIFICATE = (
    ROOT / "doc" / "certificates" / "s17-green-t12-l1-cohit.cert.json"
)
DEFAULT_MAX_DEPTH = 20
FOUR = base.exact(4.0)
A = base.ONE - base.U
DEFECT_LENGTH = base.sqrt_interval(
    base.square_interval(A) + base.square_interval(base.T)
)
LONG_DIAGONAL = base.sqrt_interval(
    FOUR - base.square_interval(DEFECT_LENGTH)
)
Z_MAX = base.sqrt_interval(
    base.square_interval(DEFECT_LENGTH) - base.ONE
) / DEFECT_LENGTH
X_GLOBAL = (DEFECT_LENGTH - base.ONE) / base.TWO
Y_GLOBAL = (LONG_DIAGONAL - base.ONE) / base.TWO
NORMAL_VERTEX_OFFSET = (
    LONG_DIAGONAL * Z_MAX + DEFECT_LENGTH - base.ONE
) / base.TWO
THREADED_FAR_OFFSET = base.HALF + DEFECT_LENGTH * Z_MAX / base.TWO
FAR_BRANCH_START = base.HALF + LONG_DIAGONAL / DEFECT_LENGTH / base.TWO
if DEFECT_LENGTH.lo <= 1.0 or DEFECT_LENGTH.hi >= math.sqrt(2.0):
    raise ArithmeticError("deformed L1 defect diagonal left (1,sqrt(2))")
if LONG_DIAGONAL.lo <= DEFECT_LENGTH.hi:
    raise ArithmeticError("deformed L1 long diagonal is not longer than defect")
if NORMAL_VERTEX_OFFSET.hi >= 0.5:
    raise ArithmeticError("non-threaded rhombus vertices can leave normal faces")
if THREADED_FAR_OFFSET.hi >= FAR_BRANCH_START.lo:
    raise ArithmeticError("L1 threaded centre can enter the far branch")
VARIABLE_BOUNDS = (
    base.HALF,
    base.HALF,
    base.exact(X_GLOBAL.hi),
    base.exact(Y_GLOBAL.hi),
)
QD_AXES = ("d_e", "d_f", "q_e", "q_f")
FD_AXES = ("d_e", "d_f", "f_n", "f_s")
ROW_COUNT = 14


def interval_hex(value: base.Interval) -> list[str]:
    return [value.lo.hex(), value.hi.hex()]


def midpoint(value: base.Interval) -> float:
    return value.lo / 2.0 + value.hi / 2.0


def l1_frame(
    z: base.Interval,
) -> tuple[
    tuple[base.Interval, base.Interval],
    tuple[base.Interval, base.Interval],
    base.Interval,
    base.Interval,
]:
    """Return L1 axes and exact central-chart halfwidth enclosures."""

    q = base.sqrt_interval(base.ONE - base.square_interval(z))
    edge = (-A / DEFECT_LENGTH, base.T / DEFECT_LENGTH)
    transverse = (-base.T / DEFECT_LENGTH, -A / DEFECT_LENGTH)
    normal = (
        q * edge[0] + z * transverse[0],
        q * edge[1] + z * transverse[1],
    )
    side = (
        -z * edge[0] + q * transverse[0],
        -z * edge[1] + q * transverse[1],
    )
    x_bound = (DEFECT_LENGTH * q - base.ONE) / base.TWO
    y_bound = (LONG_DIAGONAL * q - base.ONE) / base.TWO
    return normal, side, x_bound, y_bound


def add_row(
    rows: list[tuple[base.Interval, ...]],
    coefficients: tuple[base.Interval, ...],
    rhs: base.Interval,
) -> None:
    rows.append((*coefficients, rhs))


def build_rows(
    owner_r: base.Interval,
    l1_z: base.Interval,
    qd_axis: str,
    qd_sign: int,
    fd_axis: str,
    fd_sign: int,
    *,
    midpoint_q: bool = False,
) -> list[tuple[base.Interval, ...]]:
    """Build ``A(alpha,beta,x,y)<=b`` for one SAT-branch pair."""

    c, s = base.orientation(owner_r)
    e, f = (c, s), (-s, c)
    n, side, x_bound, y_bound = l1_frame(l1_z)
    zero, one = base.ZERO, base.ONE
    rows: list[tuple[base.Interval, ...]] = []

    # p13 belongs to D.
    add_row(rows, (one, zero, zero, zero), base.HALF)
    add_row(rows, (-one, zero, zero, zero), base.HALF)
    add_row(rows, (zero, one, zero, zero), base.HALF)
    add_row(rows, (zero, -one, zero, zero), base.HALF)

    # p9-p13=(-a,-t), and p9 also belongs to D.
    p9_e = -A * c - base.T * s
    p9_f = A * s - base.T * c
    add_row(rows, (one, zero, zero, zero), base.HALF - p9_e)
    add_row(rows, (-one, zero, zero, zero), base.HALF + p9_e)
    add_row(rows, (zero, one, zero, zero), base.HALF - p9_f)
    add_row(rows, (zero, -one, zero, zero), base.HALF + p9_f)

    # Exact central branch of the L1 threaded-square centre chart.
    add_row(rows, (zero, zero, one, zero), x_bound)
    add_row(rows, (zero, zero, -one, zero), x_bound)
    add_row(rows, (zero, zero, zero, one), y_bound)
    add_row(rows, (zero, zero, zero, -one), y_bound)

    if midpoint_q:
        qc, qs = base.orientation(base.exact(0.0))
        qe, qf = (qc, qs), (-qs, qc)
        w = (base.exact(midpoint(base.WX)), base.exact(midpoint(base.WY)))
    else:
        qe, qf = base.QE, base.QF
        w = base.W

    if qd_axis == "d_e":
        v = e
    elif qd_axis == "d_f":
        v = f
    elif qd_axis == "q_e":
        v = qe
    elif qd_axis == "q_f":
        v = qf
    else:
        raise ValueError(qd_axis)
    ev, fv = base.dot(e, v), base.dot(f, v)
    qd_radius = (
        ev.abs()
        + fv.abs()
        + base.dot(qe, v).abs()
        + base.dot(qf, v).abs()
    ) / base.TWO
    sigma = base.exact(float(qd_sign))
    add_row(
        rows,
        (sigma * ev, sigma * fv, zero, zero),
        sigma * base.dot(w, v) - qd_radius,
    )

    if fd_axis == "d_e":
        v = e
    elif fd_axis == "d_f":
        v = f
    elif fd_axis == "f_n":
        v = n
    elif fd_axis == "f_s":
        v = side
    else:
        raise ValueError(fd_axis)
    ev, fv = base.dot(e, v), base.dot(f, v)
    nv, sv = base.dot(n, v), base.dot(side, v)
    fd_radius = (ev.abs() + fv.abs() + nv.abs() + sv.abs()) / base.TWO
    # p13 minus the L1 defect midpoint is (a/2,3t/2).
    offset = (A / base.TWO, 3.0 * base.T / base.TWO)
    sigma = base.exact(float(fd_sign))
    add_row(
        rows,
        (sigma * ev, sigma * fv, sigma * nv, sigma * sv),
        sigma * base.dot(offset, v) - fd_radius,
    )
    if len(rows) != ROW_COUNT:
        raise AssertionError(f"unexpected row count: {len(rows)}")
    return rows


def expected_statement() -> dict[str, Any]:
    return {
        "channel": "T12=(p12,p13)",
        "container_increment": str(base.DELTA_EXACT),
        "forbidden_closed_cohit": ["p9", "p13"],
        "conditional_on_tube": "L1=(p5,p9)",
        "conclusion": "no cohit square is interior-disjoint from both T12 and L1",
    }


def expected_domain(max_depth: int) -> dict[str, Any]:
    return {
        "branch_count": len(QD_AXES) * 2 * len(FD_AXES) * 2,
        "dropped_conditions": [
            "containment of D",
            "containment of F",
            "disjointness of Q and F",
            "all extra scaffold-point exclusions",
        ],
        "fd_axes": list(FD_AXES),
        "l1_defect_length": interval_hex(DEFECT_LENGTH),
        "l1_long_diagonal": interval_hex(LONG_DIAGONAL),
        "l1_z_interval": [(-Z_MAX.hi).hex(), Z_MAX.hi.hex()],
        "maximum_depth": max_depth,
        "owner_reduced_interval": ["-0x1.0000000000000p+0", "0x1.0000000000000p+0"],
        "qd_axes": list(QD_AXES),
        "q_enclosure": "translated T13 global interval enclosure",
        "row_count": ROW_COUNT,
        "translation_variables": ["alpha", "beta", "x", "y"],
    }


def discover_weights(
    owner_mid: float,
    z_mid: float,
    branch: tuple[str, int, str, int],
) -> list[float] | None:
    """Use HiGHS only during generation to propose a normalized dual."""

    try:
        import numpy as np
        from scipy.optimize import linprog
    except ImportError as error:  # pragma: no cover - generation-only failure
        raise RuntimeError("--generate requires numpy and scipy") from error

    rows = build_rows(
        base.exact(owner_mid),
        base.exact(z_mid),
        *branch,
        midpoint_q=True,
    )
    matrix = np.asarray([[midpoint(value) for value in row[:-1]] for row in rows])
    rhs = np.asarray([midpoint(row[-1]) for row in rows])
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


def replay_weights(
    rows: list[tuple[base.Interval, ...]], sparse: Any
) -> float:
    """Outward-verify one stored sparse dual and return its reserve."""

    if not isinstance(sparse, list) or not sparse:
        raise AssertionError("empty or malformed sparse multiplier")
    residuals = [base.ZERO for _ in range(4)]
    rhs_sum = base.ZERO
    seen: set[int] = set()
    for entry in sparse:
        if not isinstance(entry, list) or len(entry) != 2:
            raise AssertionError("malformed sparse weight")
        index, encoded = entry
        if not isinstance(index, int) or not 0 <= index < len(rows) or index in seen:
            raise AssertionError("invalid sparse row index")
        if not isinstance(encoded, str):
            raise AssertionError("weight is not hexadecimal")
        weight = float.fromhex(encoded)
        if not math.isfinite(weight) or weight <= 0.0 or weight.hex() != encoded:
            raise AssertionError("invalid dyadic weight")
        seen.add(index)
        lam = base.exact(weight)
        row = rows[index]
        for variable in range(4):
            residuals[variable] = residuals[variable] + lam * row[variable]
        rhs_sum = rhs_sum + lam * row[-1]
    defect = rhs_sum
    for residual, bound in zip(residuals, VARIABLE_BOUNDS, strict=True):
        defect = defect + residual.abs() * bound
    if defect.hi >= 0.0:
        raise AssertionError(f"nonnegative interval Farkas defect: {defect}")
    return -defect.hi


def certify_box(
    rlo: float,
    rhi: float,
    zlo: float,
    zhi: float,
    branch: tuple[str, int, str, int],
) -> tuple[float, list[list[Any]]] | None:
    weights = discover_weights((rlo + rhi) / 2.0, (zlo + zhi) / 2.0, branch)
    if weights is None:
        return None
    sparse = [[index, weight.hex()] for index, weight in enumerate(weights) if weight]
    try:
        margin = replay_weights(
            build_rows(base.Interval(rlo, rhi), base.Interval(zlo, zhi), *branch),
            sparse,
        )
    except AssertionError:
        return None
    return margin, sparse


def generate_tree(
    rlo: float,
    rhi: float,
    zlo: float,
    zhi: float,
    depth: int,
    max_depth: int,
    branch: tuple[str, int, str, int],
) -> list[Any]:
    result = certify_box(rlo, rhi, zlo, zhi, branch)
    if result is not None:
        margin, sparse = result
        return ["leaf", margin.hex(), sparse]
    if depth >= max_depth:
        raise AssertionError(
            f"generation reached maximum depth: {branch,rlo,rhi,zlo,zhi,depth}"
        )
    if (rhi - rlo) >= (zhi - zlo) / Z_MAX.hi:
        mid = (rlo + rhi) / 2.0
        return [
            "split",
            "r",
            mid.hex(),
            generate_tree(rlo, mid, zlo, zhi, depth + 1, max_depth, branch),
            generate_tree(mid, rhi, zlo, zhi, depth + 1, max_depth, branch),
        ]
    mid = (zlo + zhi) / 2.0
    return [
        "split",
        "z",
        mid.hex(),
        generate_tree(rlo, rhi, zlo, mid, depth + 1, max_depth, branch),
        generate_tree(rlo, rhi, mid, zhi, depth + 1, max_depth, branch),
    ]


def tree_statistics(tree: list[Any], depth: int = 0) -> tuple[int, int, int, float]:
    if tree[0] == "leaf":
        return 1, 1, depth, float.fromhex(tree[1])
    left = tree_statistics(tree[3], depth + 1)
    right = tree_statistics(tree[4], depth + 1)
    return (
        left[0] + right[0] + 1,
        left[1] + right[1],
        max(left[2], right[2]),
        min(left[3], right[3]),
    )


def transcript_sha256(branches: list[list[Any]]) -> str:
    payload = json.dumps(branches, separators=(",", ":"), sort_keys=True)
    return hashlib.sha256(payload.encode("ascii")).hexdigest()


def generate_certificate(max_depth: int = DEFAULT_MAX_DEPTH) -> dict[str, Any]:
    branches: list[list[Any]] = []
    zmax = Z_MAX.hi
    for qd_axis in QD_AXES:
        for qd_sign in (-1, 1):
            for fd_axis in FD_AXES:
                for fd_sign in (-1, 1):
                    branch = (qd_axis, qd_sign, fd_axis, fd_sign)
                    tree = generate_tree(
                        -1.0, 1.0, -zmax, zmax, 0, max_depth, branch
                    )
                    branches.append([*branch, tree])
    stats = [tree_statistics(branch[-1]) for branch in branches]
    summary = {
        "branch_count": len(branches),
        "leaf_count": sum(row[1] for row in stats),
        "maximum_depth": max(row[2] for row in stats),
        "minimum_margin": min(row[3] for row in stats).hex(),
        "visited_node_count": sum(row[0] for row in stats),
    }
    return {
        "branches": branches,
        "domain": expected_domain(max_depth),
        "kind": KIND,
        "statement": expected_statement(),
        "status": "certified",
        "summary": summary,
        "transcript_sha256": transcript_sha256(branches),
    }


def render_certificate(certificate: dict[str, Any]) -> str:
    return json.dumps(certificate, indent=2, sort_keys=True) + "\n"


def certificate_sha256(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


@dataclass(frozen=True)
class ReplaySummary:
    branches: int
    leaves: int
    visited_nodes: int
    maximum_depth: int
    minimum_margin: float
    transcript_sha256: str
    certificate_sha256: str


def parse_hex(value: Any, label: str) -> float:
    if not isinstance(value, str):
        raise AssertionError(f"{label} is not a string")
    result = float.fromhex(value)
    if not math.isfinite(result) or result.hex() != value:
        raise AssertionError(f"invalid {label}: {value!r}")
    return result


def replay_tree(
    tree: Any,
    rlo: float,
    rhi: float,
    zlo: float,
    zhi: float,
    depth: int,
    max_depth: int,
    branch: tuple[str, int, str, int],
) -> tuple[int, int, int, float]:
    if not isinstance(tree, list) or not tree:
        raise AssertionError("malformed certificate tree")
    if tree[0] == "leaf":
        if len(tree) != 3:
            raise AssertionError("malformed leaf")
        stored = parse_hex(tree[1], "leaf margin")
        margin = replay_weights(
            build_rows(base.Interval(rlo, rhi), base.Interval(zlo, zhi), *branch),
            tree[2],
        )
        if margin != stored or margin.hex() != tree[1]:
            raise AssertionError("stored leaf margin mismatch")
        return 1, 1, depth, margin
    if tree[0] != "split" or len(tree) != 5 or depth >= max_depth:
        raise AssertionError("malformed split")
    dimension = tree[1]
    mid = parse_hex(tree[2], "split midpoint")
    if dimension == "r":
        expected = (rlo + rhi) / 2.0
        if mid != expected or tree[2] != expected.hex() or not rlo < mid < rhi:
            raise AssertionError("invalid r split")
        left = replay_tree(
            tree[3], rlo, mid, zlo, zhi, depth + 1, max_depth, branch
        )
        right = replay_tree(
            tree[4], mid, rhi, zlo, zhi, depth + 1, max_depth, branch
        )
    elif dimension == "z":
        expected = (zlo + zhi) / 2.0
        if mid != expected or tree[2] != expected.hex() or not zlo < mid < zhi:
            raise AssertionError("invalid z split")
        left = replay_tree(
            tree[3], rlo, rhi, zlo, mid, depth + 1, max_depth, branch
        )
        right = replay_tree(
            tree[4], rlo, rhi, mid, zhi, depth + 1, max_depth, branch
        )
    else:
        raise AssertionError("unknown split dimension")
    return (
        left[0] + right[0] + 1,
        left[1] + right[1],
        max(left[2], right[2]),
        min(left[3], right[3]),
    )


def replay_certificate(path: Path = DEFAULT_CERTIFICATE) -> ReplaySummary:
    recorded_text = path.read_text(encoding="utf-8")
    certificate = json.loads(recorded_text)
    if certificate.get("kind") != KIND or certificate.get("status") != "certified":
        raise AssertionError("unexpected conditional cohit certificate kind or status")
    if certificate.get("statement") != expected_statement():
        raise AssertionError("conditional cohit statement mismatch")
    domain = certificate.get("domain")
    if not isinstance(domain, dict):
        raise AssertionError("missing conditional cohit domain")
    max_depth = domain.get("maximum_depth")
    if not isinstance(max_depth, int) or domain != expected_domain(max_depth):
        raise AssertionError("conditional cohit domain mismatch")
    branches = certificate.get("branches")
    if not isinstance(branches, list):
        raise AssertionError("missing branches")
    expected_keys = {
        (qa, qs, fa, fs)
        for qa in QD_AXES
        for qs in (-1, 1)
        for fa in FD_AXES
        for fs in (-1, 1)
    }
    seen: set[tuple[str, int, str, int]] = set()
    stats = []
    zmax = Z_MAX.hi
    for row in branches:
        if not isinstance(row, list) or len(row) != 5:
            raise AssertionError("malformed branch")
        key = tuple(row[:4])
        if key not in expected_keys or key in seen:
            raise AssertionError(f"invalid branch key: {key!r}")
        seen.add(key)
        stats.append(
            replay_tree(row[4], -1.0, 1.0, -zmax, zmax, 0, max_depth, key)
        )
    if seen != expected_keys:
        raise AssertionError("certificate does not cover all 64 branches")
    summary = {
        "branch_count": len(branches),
        "leaf_count": sum(row[1] for row in stats),
        "maximum_depth": max(row[2] for row in stats),
        "minimum_margin": min(row[3] for row in stats).hex(),
        "visited_node_count": sum(row[0] for row in stats),
    }
    if certificate.get("summary") != summary:
        raise AssertionError("conditional cohit summary mismatch")
    transcript = transcript_sha256(branches)
    if certificate.get("transcript_sha256") != transcript:
        raise AssertionError("conditional cohit transcript hash mismatch")
    return ReplaySummary(
        branches=len(branches),
        leaves=summary["leaf_count"],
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
        "Green L1+T12 conditional cohit certificate: PASS "
        f"branches={summary.branches} leaves={summary.leaves} "
        f"nodes={summary.visited_nodes} depth={summary.maximum_depth} "
        f"minimum_margin={summary.minimum_margin:.12g} "
        f"transcript={summary.transcript_sha256} "
        f"sha256={summary.certificate_sha256}"
    )


if __name__ == "__main__":
    main()
