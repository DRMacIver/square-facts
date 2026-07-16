#!/usr/bin/env python3
"""Certify that the new Green top channel ``T13`` forces ``p14`` lost.

At ``delta = 19/5000`` the Green scaffold is deformed only in its horizontal
shear: if ``w0=u0-t0``, put ``w=w0+delta``,
``p=sqrt(2-w^2)``, ``u=(p+w)/2``, and ``t=(p-w)/2``.  This absorbs the
container increment horizontally and leaves a small derived top slack
``eta``.  Every top-channel square through the open gap ``p13 p14`` lies in
the global interval box checked below.

Suppose a contained unit square ``O`` uses ``p14`` without making it lost.
Then ``p11`` and ``p15`` are outside its interior.  In owner coordinates
``(alpha,beta)=(p14-centre(O))_(e,f)``, choose one of four closed exterior
faces for each point.  If the channel square and ``O`` are interior-disjoint,
the separating-axis theorem chooses one of four axes and one of two signs.
This gives 128 linear systems in ``alpha,beta`` whose coefficients depend
only on the reduced owner orientation ``r=cos(phi)-sin(phi)``.

The historical coarse certificate covers ``r in [-1,1]`` by dyadic intervals.  Each
leaf stores sparse nonnegative dyadic Farkas weights.  Normal replay uses
only outward-rounded interval arithmetic: SciPy is imported only by
``--generate`` to discover candidate weights, and solver output is never
trusted without the interval Farkas check.

This independent channel box remains an input to the conditional co-hit
checker, but it is no longer the production proof of the T13 loss.  That
role belongs to :mod:`s17_green_t13_loss_correlated`, which retains the exact
channel triangle.  Running this module delegates to that checker.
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

from s17_green_adjacent_threading import (
    SQRT2,
    Interval,
    exact_float,
    square_interval,
    sqrt_interval,
)
from s17_green_t13_loss_parameters import (
    CHANNEL_RADIUS,
    TARGET_INCREMENT,
    channel_radius_cover_reserve,
)


KIND = "s17_green_t13_loss_farkas_v1"
ROOT = Path(__file__).resolve().parents[1]
DEFAULT_CERTIFICATE = (
    ROOT / "doc" / "certificates" / "s17-green-t13-loss.cert.json"
)
DEFAULT_MAX_DEPTH = 18
FACES = ("e+", "e-", "f+", "f-")
AXES = ("owner_e", "owner_f", "q_e", "q_f")
ROW_COUNT = 11


def lower_float(value: Fraction) -> float:
    """Return the greatest binary64 value no larger than ``value``."""

    result = float(value)
    while exact_float(result) > value:
        result = math.nextafter(result, -math.inf)
    return result


def upper_float(value: Fraction) -> float:
    """Return the least binary64 value no smaller than ``value``."""

    result = float(value)
    while exact_float(result) < value:
        result = math.nextafter(result, math.inf)
    return result


def float_interval(value: Fraction) -> tuple[float, float]:
    """Return the tight outward binary64 enclosure of one rational."""

    return lower_float(value), upper_float(value)


DELTA_EXACT = TARGET_INCREMENT
R_Q = upper_float(CHANNEL_RADIUS)


def exact(value: float) -> Interval:
    """Return the singleton interval containing one exact binary64 dyadic."""

    return Interval(value, value)


ZERO = exact(0.0)
HALF = exact(0.5)
ONE = exact(1.0)
TWO = exact(2.0)
DELTA_I = Interval(*float_interval(DELTA_EXACT))
R_Q_I = exact(R_Q)


def midpoint(value: Interval) -> float:
    """Return a numerical midpoint used only to propose Farkas weights."""

    return value.lo / 2.0 + value.hi / 2.0


def orientation(reduced: Interval) -> tuple[Interval, Interval]:
    """Enclose ``C,S`` from the reduced orientation ``r=C-S``."""

    p = sqrt_interval(TWO - square_interval(reduced))
    return (p + reduced) / TWO, (p - reduced) / TWO


def dot(a: tuple[Interval, Interval], b: tuple[Interval, Interval]) -> Interval:
    """Outward interval dot product in the plane."""

    return a[0] * b[0] + a[1] * b[1]


def add_row(
    rows: list[tuple[Interval, Interval, Interval]],
    a: Interval | float,
    b: Interval | float,
    rhs: Interval | float,
) -> None:
    """Append one row ``a*alpha+b*beta <= rhs``."""

    rows.append(
        (
            a if isinstance(a, Interval) else exact(a),
            b if isinstance(b, Interval) else exact(b),
            rhs if isinstance(rhs, Interval) else exact(rhs),
        )
    )


# Endpoint constants and the top-only deformed scaffold.
T0 = (12.0 + 2.0 * SQRT2) / 17.0
U0 = (8.0 * SQRT2 - 3.0) / 17.0
W0 = U0 - T0
W_SCAFFOLD = W0 + DELTA_I
P_SCAFFOLD = sqrt_interval(TWO - square_interval(W_SCAFFOLD))
U = (P_SCAFFOLD + W_SCAFFOLD) / TWO
T = (P_SCAFFOLD - W_SCAFFOLD) / TWO
LAMBDA = (40.0 * SQRT2 + 19.0) / 17.0
MX = SQRT2 - T / TWO
MY = SQRT2 - HALF
PX = MX + 2.0
PY = MY + 3.0 * T
CONTAINER_SIDE = LAMBDA + DELTA_I

# The exact target lies in every interval below.  These comparisons use the
# exact dyadic values of the interval endpoints and exact decimal delta.
ETA = CONTAINER_SIDE - (2.0 * SQRT2 - 1.0 + 3.0 * T)
if exact_float(ETA.lo) <= 0:
    raise ArithmeticError("top-only deformation did not leave positive eta")
if exact_float(ETA.hi) >= 4 * DELTA_EXACT:
    raise ArithmeticError("failed to prove eta < 4*delta")
if not bool(channel_radius_cover_reserve(DELTA_EXACT, CHANNEL_RADIUS) > 0):
    raise ArithmeticError("exact angular cost does not cover the T13 domain")

Q_REDUCED = Interval(-R_Q, R_Q)
Q_C, Q_S = orientation(Q_REDUCED)
QE = (Q_C, Q_S)
QF = (-Q_S, Q_C)

# If Q is a genuine T13 square, its exact wall-slack/chord chart implies
# these independent global enclosures.  Independence only enlarges the
# certified domain.
X_ERROR = R_Q_I * (ONE + SQRT2) / TWO + exact(ETA.hi) / (
    ONE - R_Q_I * R_Q_I
)
Y_ERROR = exact(ETA.hi) + R_Q_I * R_Q_I / TWO
A0 = SQRT2 / TWO - HALF
WX = HALF + Interval(-X_ERROR.hi, X_ERROR.hi)  # p14_x-Q_x
WY = -A0 - Interval(0.0, Y_ERROR.hi)  # p14_y-Q_y
W = (WX, WY)


def interval_hex(value: Interval) -> list[str]:
    """Serialize an interval by its exact binary64 endpoints."""

    return [value.lo.hex(), value.hi.hex()]


def expected_statement() -> dict[str, Any]:
    """Return the theorem statement pinned by the certificate."""

    return {
        "channel": "T13=(p13,p14)",
        "container_increment": str(DELTA_EXACT),
        "forced_lost_point": "p14",
        "local_conclusion": "p14-owner contains p11 or p15",
        "scaffold": "top-only deformation w=(u0-t0)+delta",
    }


def expected_domain(max_depth: int) -> dict[str, Any]:
    """Return exact metadata for the deliberately enlarged proof domain."""

    return {
        "axes": list(AXES),
        "branch_count": len(FACES) * len(FACES) * len(AXES) * 2,
        "closed_relaxation": "p14 may lie on owner boundary",
        "eta_interval": interval_hex(ETA),
        "eta_upper_bound": (
            f"{4 * DELTA_EXACT.numerator}/{DELTA_EXACT.denominator}"
        ),
        "faces": list(FACES),
        "maximum_depth": max_depth,
        "owner_coordinate_box": ["-0x1.0000000000000p-1", "0x1.0000000000000p-1"],
        "owner_reduced_interval": ["-0x1.0000000000000p+0", "0x1.0000000000000p+0"],
        "q_center_x_error": interval_hex(X_ERROR),
        "q_center_y_error": interval_hex(Y_ERROR),
        "q_reduced_bound": R_Q.hex(),
        "row_count": ROW_COUNT,
        "separation": "one of four SAT axes with either sign",
        "top_channel_center_difference_x": interval_hex(WX),
        "top_channel_center_difference_y": interval_hex(WY),
    }


def point_face_row(
    rows: list[tuple[Interval, Interval, Interval]],
    face: str,
    de: Interval,
    df: Interval,
) -> None:
    """Add one closed face through which a point avoids owner interior."""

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


def build_rows(
    owner_reduced: Interval,
    p11_face: str,
    p15_face: str,
    axis: str,
    sign: int,
    *,
    midpoint_q: bool = False,
) -> list[tuple[Interval, Interval, Interval]]:
    """Build ``A(alpha,beta)<=b`` for one complete closed branch."""

    C, S = orientation(owner_reduced)
    e = (C, S)
    f = (-S, C)
    if midpoint_q:
        q_c, q_s = orientation(exact(0.0))
        qe, qf = (q_c, q_s), (-q_s, q_c)
        w = (exact(midpoint(WX)), exact(midpoint(WY)))
    else:
        qe, qf = QE, QF
        w = W

    rows: list[tuple[Interval, Interval, Interval]] = []
    add_row(rows, ONE, ZERO, HALF)
    add_row(rows, -ONE, ZERO, HALF)
    add_row(rows, ZERO, ONE, HALF)
    add_row(rows, ZERO, -ONE, HALF)

    h = (C + S) / TWO
    add_row(rows, C, -S, PX - h)
    add_row(rows, -C, S, CONTAINER_SIDE - h - PX)
    add_row(rows, S, C, PY - h)
    add_row(rows, -S, -C, CONTAINER_SIDE - h - PY)

    p15_e = U * C
    p15_f = -U * S
    p11_e = U * C - T * S
    p11_f = -U * S - T * C
    point_face_row(rows, p11_face, p11_e, p11_f)
    point_face_row(rows, p15_face, p15_e, p15_f)

    if axis == "owner_e":
        v = e
        ev, fv = ONE, ZERO
        radius = HALF + (dot(qe, e).abs() + dot(qf, e).abs()) / TWO
    elif axis == "owner_f":
        v = f
        ev, fv = ZERO, ONE
        radius = HALF + (dot(qe, f).abs() + dot(qf, f).abs()) / TWO
    elif axis == "q_e":
        v = qe
        ev, fv = dot(e, qe), dot(f, qe)
        radius = HALF + (ev.abs() + fv.abs()) / TWO
    elif axis == "q_f":
        v = qf
        ev, fv = dot(e, qf), dot(f, qf)
        radius = HALF + (ev.abs() + fv.abs()) / TWO
    else:
        raise ValueError(axis)

    sigma = exact(float(sign))
    add_row(rows, sigma * ev, sigma * fv, sigma * dot(w, v) - radius)
    if len(rows) != ROW_COUNT:
        raise AssertionError(f"unexpected row count: {len(rows)}")
    return rows


def discover_farkas_weights(
    owner_mid: float,
    p11_face: str,
    p15_face: str,
    axis: str,
    sign: int,
) -> list[float] | None:
    """Use HiGHS only to propose one normalized nonnegative multiplier."""

    try:
        import numpy as np
        from scipy.optimize import linprog
    except ImportError as error:  # pragma: no cover - generation-only failure
        raise RuntimeError("--generate requires numpy and scipy") from error

    rows = build_rows(
        exact(owner_mid), p11_face, p15_face, axis, sign, midpoint_q=True
    )
    matrix = np.asarray([[midpoint(a), midpoint(b)] for a, b, _ in rows])
    rhs = np.asarray([midpoint(b) for _, _, b in rows])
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
    """Verify sparse dyadic weights and return their strict Farkas margin."""

    residual_a = ZERO
    residual_b = ZERO
    rhs_sum = ZERO
    seen: set[int] = set()
    for entry in sparse_weights:
        if not isinstance(entry, list) or len(entry) != 2:
            raise AssertionError(f"malformed sparse weight: {entry!r}")
        index, encoded = entry
        if not isinstance(index, int) or not 0 <= index < len(rows) or index in seen:
            raise AssertionError(f"invalid sparse row index: {index!r}")
        if not isinstance(encoded, str):
            raise AssertionError("weight is not a hexadecimal string")
        weight = float.fromhex(encoded)
        if not math.isfinite(weight) or weight <= 0.0 or weight.hex() != encoded:
            raise AssertionError(f"invalid dyadic Farkas weight: {encoded!r}")
        seen.add(index)
        lam = exact(weight)
        a, b, rhs = rows[index]
        residual_a = residual_a + lam * a
        residual_b = residual_b + lam * b
        rhs_sum = rhs_sum + lam * rhs
    if not seen:
        raise AssertionError("empty Farkas multiplier")
    defect = rhs_sum + (residual_a.abs() + residual_b.abs()) / TWO
    if defect.hi >= 0.0:
        raise AssertionError(f"nonnegative interval Farkas defect: {defect}")
    return -defect.hi


def certify_box(
    lo: float,
    hi: float,
    p11_face: str,
    p15_face: str,
    axis: str,
    sign: int,
) -> tuple[float, list[float]] | None:
    """Discover and outward-verify one leaf during generation."""

    weights = discover_farkas_weights(
        (lo + hi) / 2.0, p11_face, p15_face, axis, sign
    )
    if weights is None:
        return None
    sparse = [[index, weight.hex()] for index, weight in enumerate(weights) if weight]
    try:
        margin = replay_weights(
            build_rows(Interval(lo, hi), p11_face, p15_face, axis, sign), sparse
        )
    except AssertionError:
        # A midpoint multiplier need not survive interval widening.  It is
        # only a proposal; subdivision will try smaller boxes.
        return None
    return margin, weights


def transcript_sha256(branches: list[list[Any]]) -> str:
    """Hash the complete branch cover and every stored multiplier."""

    payload = json.dumps(branches, separators=(",", ":"), sort_keys=True)
    return hashlib.sha256(payload.encode("ascii")).hexdigest()


def generate_certificate(max_depth: int = DEFAULT_MAX_DEPTH) -> dict[str, Any]:
    """Generate the compact solver-proposed, interval-checked certificate."""

    branches: list[list[Any]] = []
    total_leaves = 0
    maximum_depth = 0
    minimum_margin = math.inf
    for p11_face in FACES:
        for p15_face in FACES:
            for axis in AXES:
                for sign in (-1, 1):
                    leaves: list[list[Any]] = []
                    stack = [(-1.0, 1.0, 0)]
                    while stack:
                        lo, hi, depth = stack.pop()
                        result = certify_box(
                            lo, hi, p11_face, p15_face, axis, sign
                        )
                        if result is not None:
                            margin, weights = result
                            sparse = [
                                [index, weight.hex()]
                                for index, weight in enumerate(weights)
                                if weight
                            ]
                            leaves.append(
                                [lo.hex(), hi.hex(), depth, margin.hex(), sparse]
                            )
                            total_leaves += 1
                            maximum_depth = max(maximum_depth, depth)
                            minimum_margin = min(minimum_margin, margin)
                            continue
                        if depth >= max_depth:
                            raise AssertionError(
                                "generation reached maximum depth: "
                                f"{(p11_face,p15_face,axis,sign,lo,hi,depth)}"
                            )
                        mid = (lo + hi) / 2.0
                        stack.append((lo, mid, depth + 1))
                        stack.append((mid, hi, depth + 1))
                    branches.append([p11_face, p15_face, axis, sign, leaves])

    branch_count = len(branches)
    summary = {
        "branch_count": branch_count,
        "leaf_count": total_leaves,
        "maximum_depth": maximum_depth,
        "minimum_margin": minimum_margin.hex(),
        "visited_node_count": 2 * total_leaves - branch_count,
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
    """Serialize a certificate canonically."""

    return json.dumps(certificate, indent=2, sort_keys=True) + "\n"


def certificate_sha256(text: str) -> str:
    """Hash one canonical certificate text."""

    return hashlib.sha256(text.encode("utf-8")).hexdigest()


@dataclass(frozen=True)
class ReplaySummary:
    """Headline data from a successful solver-free replay."""

    branches: int
    leaves: int
    visited_nodes: int
    maximum_depth: int
    minimum_margin: float
    transcript_sha256: str
    certificate_sha256: str


def parse_hex(value: Any, label: str) -> float:
    """Parse and require the canonical exact hexadecimal float spelling."""

    if not isinstance(value, str):
        raise AssertionError(f"{label} is not a string")
    result = float.fromhex(value)
    if not math.isfinite(result) or result.hex() != value:
        raise AssertionError(f"invalid {label}: {value!r}")
    return result


def replay_certificate(path: Path = DEFAULT_CERTIFICATE) -> ReplaySummary:
    """Replay every stored leaf without importing an optimization package."""

    recorded_text = path.read_text(encoding="utf-8")
    certificate = json.loads(recorded_text)
    if certificate.get("kind") != KIND or certificate.get("status") != "certified":
        raise AssertionError("unexpected T13 certificate kind or status")
    if certificate.get("statement") != expected_statement():
        raise AssertionError("T13 certificate statement mismatch")
    domain = certificate.get("domain")
    if not isinstance(domain, dict):
        raise AssertionError("missing T13 certificate domain")
    max_depth = domain.get("maximum_depth")
    if not isinstance(max_depth, int) or domain != expected_domain(max_depth):
        raise AssertionError("T13 certificate domain mismatch")

    branches = certificate.get("branches")
    if not isinstance(branches, list):
        raise AssertionError("missing T13 certificate branches")
    expected_keys = {
        (p11, p15, axis, sign)
        for p11 in FACES
        for p15 in FACES
        for axis in AXES
        for sign in (-1, 1)
    }
    seen_keys: set[tuple[str, str, str, int]] = set()
    total_leaves = 0
    maximum_depth = 0
    minimum_margin = math.inf

    for branch in branches:
        if not isinstance(branch, list) or len(branch) != 5:
            raise AssertionError(f"malformed branch: {branch!r}")
        p11_face, p15_face, axis, sign, leaves = branch
        key = (p11_face, p15_face, axis, sign)
        if key not in expected_keys or key in seen_keys:
            raise AssertionError(f"invalid or duplicate branch key: {key!r}")
        if not isinstance(leaves, list) or not leaves:
            raise AssertionError(f"empty leaf cover for {key!r}")
        seen_keys.add(key)

        cover: list[tuple[float, float]] = []
        for leaf in leaves:
            if not isinstance(leaf, list) or len(leaf) != 5:
                raise AssertionError(f"malformed leaf in {key!r}")
            lo = parse_hex(leaf[0], "leaf lower endpoint")
            hi = parse_hex(leaf[1], "leaf upper endpoint")
            depth = leaf[2]
            stored_margin = parse_hex(leaf[3], "leaf margin")
            if (
                not isinstance(depth, int)
                or not 0 <= depth <= max_depth
                or not -1.0 <= lo < hi <= 1.0
                or exact_float(hi) - exact_float(lo) != Fraction(2, 2**depth)
            ):
                raise AssertionError(f"invalid dyadic leaf domain: {leaf[:4]!r}")
            rows = build_rows(Interval(lo, hi), *key)
            margin = replay_weights(rows, leaf[4])
            if margin.hex() != leaf[3] or stored_margin != margin:
                raise AssertionError("stored T13 leaf margin mismatch")
            cover.append((lo, hi))
            total_leaves += 1
            maximum_depth = max(maximum_depth, depth)
            minimum_margin = min(minimum_margin, margin)

        cover.sort()
        if cover[0][0] != -1.0 or cover[-1][1] != 1.0:
            raise AssertionError(f"branch does not cover [-1,1]: {key!r}")
        if any(left[1] != right[0] for left, right in zip(cover, cover[1:])):
            raise AssertionError(f"branch cover has a gap or overlap: {key!r}")

    if seen_keys != expected_keys:
        raise AssertionError("T13 certificate does not contain all 128 branches")
    transcript = transcript_sha256(branches)
    if certificate.get("transcript_sha256") != transcript:
        raise AssertionError("T13 certificate transcript hash mismatch")
    derived_summary = {
        "branch_count": len(branches),
        "leaf_count": total_leaves,
        "maximum_depth": maximum_depth,
        "minimum_margin": minimum_margin.hex(),
        "visited_node_count": 2 * total_leaves - len(branches),
    }
    if certificate.get("summary") != derived_summary:
        raise AssertionError("T13 certificate summary mismatch")

    return ReplaySummary(
        branches=len(branches),
        leaves=total_leaves,
        visited_nodes=2 * total_leaves - len(branches),
        maximum_depth=maximum_depth,
        minimum_margin=minimum_margin,
        transcript_sha256=transcript,
        certificate_sha256=certificate_sha256(recorded_text),
    )


def legacy_main() -> None:
    """Generate or replay the retired independent-box certificate."""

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
        print(
            f"wrote {output} sha256={certificate_sha256(text)}"
        )
        return
    if args.output is not None:
        parser.error("--output is only valid with --generate")

    summary = replay_certificate(args.certificate)
    print(
        "Green T13 loss certificate: PASS "
        f"branches={summary.branches} leaves={summary.leaves} "
        f"nodes={summary.visited_nodes} depth={summary.maximum_depth} "
        f"minimum_margin={summary.minimum_margin:.12g} "
        f"transcript={summary.transcript_sha256} "
        f"sha256={summary.certificate_sha256}"
    )


def main() -> None:
    """Run the production exact-correlation T13 checker."""

    from s17_green_t13_loss_correlated import main as correlated_main

    correlated_main()


if __name__ == "__main__":
    main()
