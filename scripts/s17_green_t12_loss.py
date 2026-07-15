#!/usr/bin/env python3
"""Certify that the deformed Green top channel ``T12`` forces ``p13`` lost.

The geometry and global top-channel enclosure are the translation by one
unit of those in :mod:`s17_green_t13_loss`.  If a contained unit square D
uses p13 without making it lost, then p10 and p14 avoid its interior.  Four
closed exterior-face choices for each point and eight separating-axis
choices give 128 linear systems in the two owner-centre coordinates.

``--generate`` uses HiGHS only to propose sparse Farkas multipliers.  Normal
replay imports no optimizer and verifies the complete dyadic orientation
cover using outward-rounded interval arithmetic.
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


KIND = "s17_green_t12_loss_farkas_v1"
ROOT = Path(__file__).resolve().parents[1]
DEFAULT_CERTIFICATE = ROOT / "doc" / "certificates" / "s17-green-t12-loss.cert.json"
DEFAULT_MAX_DEPTH = 18
P13_X = base.PX - base.ONE


def build_rows(
    owner_reduced: base.Interval,
    p10_face: str,
    p14_face: str,
    axis: str,
    sign: int,
    *,
    midpoint_q: bool = False,
) -> list[tuple[base.Interval, base.Interval, base.Interval]]:
    """Build ``A(alpha,beta)<=b`` for one complete closed branch."""

    c, s = base.orientation(owner_reduced)
    e, f = (c, s), (-s, c)
    if midpoint_q:
        qc, qs = base.orientation(base.exact(0.0))
        qe, qf = (qc, qs), (-qs, qc)
        w = (base.exact(base.midpoint(base.WX)), base.exact(base.midpoint(base.WY)))
    else:
        qe, qf = base.QE, base.QF
        w = base.W

    rows: list[tuple[base.Interval, base.Interval, base.Interval]] = []
    base.add_row(rows, base.ONE, base.ZERO, base.HALF)
    base.add_row(rows, -base.ONE, base.ZERO, base.HALF)
    base.add_row(rows, base.ZERO, base.ONE, base.HALF)
    base.add_row(rows, base.ZERO, -base.ONE, base.HALF)

    halfwidth = (c + s) / base.TWO
    base.add_row(rows, c, -s, P13_X - halfwidth)
    base.add_row(rows, -c, s, base.CONTAINER_SIDE - halfwidth - P13_X)
    base.add_row(rows, s, c, base.PY - halfwidth)
    base.add_row(rows, -s, -c, base.CONTAINER_SIDE - halfwidth - base.PY)

    # p10-p13=(u,-t), while p14-p13=(1,0).
    p10_e = base.U * c - base.T * s
    p10_f = -base.U * s - base.T * c
    p14_e = c
    p14_f = -s
    base.point_face_row(rows, p10_face, p10_e, p10_f)
    base.point_face_row(rows, p14_face, p14_e, p14_f)

    if axis == "owner_e":
        v = e
        ev, fv = base.ONE, base.ZERO
        radius = base.HALF + (
            base.dot(qe, e).abs() + base.dot(qf, e).abs()
        ) / base.TWO
    elif axis == "owner_f":
        v = f
        ev, fv = base.ZERO, base.ONE
        radius = base.HALF + (
            base.dot(qe, f).abs() + base.dot(qf, f).abs()
        ) / base.TWO
    elif axis == "q_e":
        v = qe
        ev, fv = base.dot(e, qe), base.dot(f, qe)
        radius = base.HALF + (ev.abs() + fv.abs()) / base.TWO
    elif axis == "q_f":
        v = qf
        ev, fv = base.dot(e, qf), base.dot(f, qf)
        radius = base.HALF + (ev.abs() + fv.abs()) / base.TWO
    else:
        raise ValueError(axis)

    sigma = base.exact(float(sign))
    base.add_row(
        rows,
        sigma * ev,
        sigma * fv,
        sigma * base.dot(w, v) - radius,
    )
    if len(rows) != base.ROW_COUNT:
        raise AssertionError(f"unexpected row count: {len(rows)}")
    return rows


def expected_statement() -> dict[str, Any]:
    return {
        "channel": "T12=(p12,p13)",
        "container_increment": str(base.DELTA_EXACT),
        "forced_lost_point": "p13",
        "local_conclusion": "p13-owner contains p10 or p14",
        "scaffold": "top-only deformation w=(u0-t0)+delta",
    }


def expected_domain(max_depth: int) -> dict[str, Any]:
    return {
        "axes": list(base.AXES),
        "branch_count": len(base.FACES) * len(base.FACES) * len(base.AXES) * 2,
        "closed_relaxation": "p13 may lie on owner boundary",
        "faces": list(base.FACES),
        "maximum_depth": max_depth,
        "owner_reduced_interval": ["-0x1.0000000000000p+0", "0x1.0000000000000p+0"],
        "q_enclosure": "translated T13 global interval enclosure",
        "row_count": base.ROW_COUNT,
        "separation": "one of four SAT axes with either sign",
    }


def discover_weights(
    owner_mid: float,
    p10_face: str,
    p14_face: str,
    axis: str,
    sign: int,
) -> list[float] | None:
    """Use HiGHS only during generation to propose one normalized dual."""

    try:
        import numpy as np
        from scipy.optimize import linprog
    except ImportError as error:  # pragma: no cover - generation-only failure
        raise RuntimeError("--generate requires numpy and scipy") from error

    rows = build_rows(
        base.exact(owner_mid),
        p10_face,
        p14_face,
        axis,
        sign,
        midpoint_q=True,
    )
    matrix = np.asarray([[base.midpoint(a), base.midpoint(b)] for a, b, _ in rows])
    rhs = np.asarray([base.midpoint(value) for _, _, value in rows])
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


def certify_box(
    lo: float,
    hi: float,
    branch: tuple[str, str, str, int],
) -> tuple[float, list[list[Any]]] | None:
    weights = discover_weights((lo + hi) / 2.0, *branch)
    if weights is None:
        return None
    sparse = [[index, weight.hex()] for index, weight in enumerate(weights) if weight]
    try:
        margin = base.replay_weights(build_rows(base.Interval(lo, hi), *branch), sparse)
    except AssertionError:
        return None
    return margin, sparse


def generate_tree(
    lo: float,
    hi: float,
    depth: int,
    max_depth: int,
    branch: tuple[str, str, str, int],
) -> list[Any]:
    result = certify_box(lo, hi, branch)
    if result is not None:
        margin, sparse = result
        return ["leaf", margin.hex(), sparse]
    if depth >= max_depth:
        raise AssertionError(f"generation reached maximum depth: {branch,lo,hi,depth}")
    mid = (lo + hi) / 2.0
    return [
        "split",
        mid.hex(),
        generate_tree(lo, mid, depth + 1, max_depth, branch),
        generate_tree(mid, hi, depth + 1, max_depth, branch),
    ]


def tree_statistics(tree: list[Any], depth: int = 0) -> tuple[int, int, int, float]:
    if tree[0] == "leaf":
        return 1, 1, depth, float.fromhex(tree[1])
    left = tree_statistics(tree[2], depth + 1)
    right = tree_statistics(tree[3], depth + 1)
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
    for p10_face in base.FACES:
        for p14_face in base.FACES:
            for axis in base.AXES:
                for sign in (-1, 1):
                    branch = (p10_face, p14_face, axis, sign)
                    branches.append([*branch, generate_tree(-1.0, 1.0, 0, max_depth, branch)])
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
    lo: float,
    hi: float,
    depth: int,
    max_depth: int,
    branch: tuple[str, str, str, int],
) -> tuple[int, int, int, float]:
    if not isinstance(tree, list) or not tree:
        raise AssertionError("malformed certificate tree")
    if tree[0] == "leaf":
        if len(tree) != 3:
            raise AssertionError("malformed leaf")
        stored = parse_hex(tree[1], "leaf margin")
        margin = base.replay_weights(build_rows(base.Interval(lo, hi), *branch), tree[2])
        if margin != stored or margin.hex() != tree[1]:
            raise AssertionError("stored leaf margin mismatch")
        return 1, 1, depth, margin
    if tree[0] != "split" or len(tree) != 4 or depth >= max_depth:
        raise AssertionError("malformed split")
    mid = parse_hex(tree[1], "split midpoint")
    expected_mid = (lo + hi) / 2.0
    if mid != expected_mid or tree[1] != expected_mid.hex() or not lo < mid < hi:
        raise AssertionError("invalid split midpoint")
    left = replay_tree(tree[2], lo, mid, depth + 1, max_depth, branch)
    right = replay_tree(tree[3], mid, hi, depth + 1, max_depth, branch)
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
        raise AssertionError("unexpected T12 certificate kind or status")
    if certificate.get("statement") != expected_statement():
        raise AssertionError("T12 certificate statement mismatch")
    domain = certificate.get("domain")
    if not isinstance(domain, dict):
        raise AssertionError("missing T12 certificate domain")
    max_depth = domain.get("maximum_depth")
    if not isinstance(max_depth, int) or domain != expected_domain(max_depth):
        raise AssertionError("T12 certificate domain mismatch")
    branches = certificate.get("branches")
    if not isinstance(branches, list):
        raise AssertionError("missing T12 certificate branches")
    expected_keys = {
        (p10, p14, axis, sign)
        for p10 in base.FACES
        for p14 in base.FACES
        for axis in base.AXES
        for sign in (-1, 1)
    }
    seen: set[tuple[str, str, str, int]] = set()
    stats = []
    for row in branches:
        if not isinstance(row, list) or len(row) != 5:
            raise AssertionError("malformed branch")
        key = tuple(row[:4])
        if key not in expected_keys or key in seen:
            raise AssertionError(f"invalid branch key: {key!r}")
        seen.add(key)
        stats.append(replay_tree(row[4], -1.0, 1.0, 0, max_depth, key))
    if seen != expected_keys:
        raise AssertionError("certificate does not cover all 128 branches")
    summary = {
        "branch_count": len(branches),
        "leaf_count": sum(row[1] for row in stats),
        "maximum_depth": max(row[2] for row in stats),
        "minimum_margin": min(row[3] for row in stats).hex(),
        "visited_node_count": sum(row[0] for row in stats),
    }
    if certificate.get("summary") != summary:
        raise AssertionError("T12 certificate summary mismatch")
    transcript = transcript_sha256(branches)
    if certificate.get("transcript_sha256") != transcript:
        raise AssertionError("T12 certificate transcript hash mismatch")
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
        "Green T12 loss certificate: PASS "
        f"branches={summary.branches} leaves={summary.leaves} "
        f"nodes={summary.visited_nodes} depth={summary.maximum_depth} "
        f"minimum_margin={summary.minimum_margin:.12g} "
        f"transcript={summary.transcript_sha256} "
        f"sha256={summary.certificate_sha256}"
    )


if __name__ == "__main__":
    main()
