#!/usr/bin/env python3
"""Certify the deformed Green top-channel/outer-tube exclusions directly.

For every ``0 <= delta <= 1/200`` this checker proves

    T13 is incompatible with R2, and T12 is incompatible with L2.

The local ``T13``/``R2`` charts reduce the problem to four separating-axis
tests.  Channel wall slack and endpoint imbalance are minimized exactly, as
are both tube centre coordinates, leaving eight directed projection-overlap
expressions depending only on ``(delta, r, a)``.  Here ``r=C-S`` is the
channel reduced orientation and ``a=c-s`` is the tube reduced orientation.

The proof is a deterministic adaptive interval subdivision.  Normal replay
regenerates every leaf with outward-rounded binary64 arithmetic, hashes the
canonical leaf transcript, and compares the resulting small manifest byte
for byte with the committed certificate.  There is no optimizer or solver in
either certificate generation or replay.  Boxes are discarded only when an
outward interval proves the channel or tube chart infeasible; every retained
box proves all eight directed overlaps strictly greater than ``1/50``.

This is a local proof certificate, not an atlas bound source.
"""

from __future__ import annotations

import argparse
import hashlib
import heapq
import json
import math
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any

import sympy as sp

import s17_green_adjacent_threading as interval_kernel


KIND = "s17_green_top_channel_tube_direct_v1"
ROOT = Path(__file__).resolve().parents[1]
DEFAULT_CERTIFICATE = (
    ROOT / "doc" / "certificates" / "s17-green-top-channel-tube-direct.cert.json"
)

DELTA_EXACT = Fraction(1, 200)
CHANNEL_R_CAP_EXACT = Fraction(7, 20)
TARGET_MARGIN_EXACT = Fraction(1, 50)
DEFAULT_MAX_BOXES = 100_000
AXIS_NAMES = ("E+", "E-", "N+", "N-", "F+", "F-", "M+", "M-")
COORDINATE_NAMES = ("delta", "r", "a")

Interval = interval_kernel.Interval
SQRT2 = interval_kernel.SQRT2
down = interval_kernel.down
up = interval_kernel.up
exact_float = interval_kernel.exact_float
square_interval = interval_kernel.square_interval
sqrt_interval = interval_kernel.sqrt_interval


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
    """Return the tight binary64 interval containing one exact rational."""

    return Interval(lower_float(value), upper_float(value))


def interval_hull(lo: float, hi: float) -> Interval:
    """Outward-enclose two already representable endpoints."""

    return Interval(down(lo), up(hi))


def interval_json(value: Interval) -> list[str]:
    """Serialize an interval without losing its exact binary64 endpoints."""

    return [value.lo.hex(), value.hi.hex()]


ZERO = Interval.point(0.0)
HALF = Interval.point(0.5)
ONE = Interval.point(1.0)
TWO = Interval.point(2.0)
DELTA_RANGE = Interval(0.0, upper_float(DELTA_EXACT))
CHANNEL_R_RANGE = Interval(
    lower_float(-CHANNEL_R_CAP_EXACT), upper_float(CHANNEL_R_CAP_EXACT)
)
TUBE_A_RANGE = Interval(-1.0, 0.0)
TARGET_MARGIN_UPPER = upper_float(TARGET_MARGIN_EXACT)

MY = SQRT2 - HALF
T0 = (12.0 + 2.0 * SQRT2) / 17.0
U0 = (8.0 * SQRT2 - 3.0) / 17.0
W0 = U0 - T0
LAMBDA = (40.0 * SQRT2 + 19.0) / 17.0


def scaffold(delta: Interval) -> tuple[Interval, Interval, Interval]:
    """Return outward intervals for the exact ``(t,u,eta)`` deformation."""

    w = W0 + delta
    total = sqrt_interval(TWO - square_interval(w))
    u = (total + w) / 2.0
    t = (total - w) / 2.0
    eta = LAMBDA + delta - (2.0 * SQRT2 - 1.0 + 3.0 * t)
    return t, u, eta


def interval_minimum(left: Interval, right: Interval) -> Interval:
    """Outward-enclose ``min(left_value,right_value)`` pointwise."""

    return Interval(
        down(min(left.lo, right.lo)),
        up(min(left.hi, right.hi)),
    )


def interval_maximum(left: Interval, right: Interval) -> Interval:
    """Outward-enclose ``max(left_value,right_value)`` pointwise."""

    return Interval(
        down(max(left.lo, right.lo)),
        up(max(left.hi, right.hi)),
    )


@dataclass(frozen=True)
class Box:
    """One closed parameter box in ``(delta,r,a)``."""

    delta: Interval
    r: Interval
    a: Interval
    depth: int = 0


@dataclass(frozen=True)
class BoxEvaluation:
    """Either an infeasibility prune or eight certified overlap bounds."""

    prune_reason: str | None
    prune_upper: float | None
    lower_bounds: dict[str, float]


@dataclass(frozen=True)
class ProofSummary:
    """Deterministic output of one complete interval proof run."""

    accepted_leaves: int
    channel_prunes: int
    tube_prunes: int
    binary_splits: int
    visited_boxes: int
    maximum_depth: int
    lower_bounds: dict[str, float]
    global_lower_bound: float
    transcript_sha256: str


@dataclass(frozen=True)
class ReplaySummary:
    """Public summary returned after byte-for-byte certificate replay."""

    accepted_leaves: int
    pruned_leaves: int
    binary_splits: int
    global_lower_bound: float
    transcript_sha256: str
    certificate_sha256: str


def validate_exact_identities() -> dict[str, str]:
    """Symbolically check the deformation and exact parameter eliminations."""

    w, total = sp.symbols("w total", real=True)
    u = (total + w) / 2
    t = (total - w) / 2
    circle = {total**2: 2 - w**2}
    assert sp.simplify(sp.expand(u**2 + t**2 - 1).xreplace(circle)) == 0
    assert sp.simplify(u - t - w) == 0

    eta, angular_cost, tau = sp.symbols("eta angular_cost tau", real=True)
    r, p, kappa, zeta, my = sp.symbols(
        "r p kappa zeta my", real=True
    )
    remaining = eta - angular_cost
    y = remaining - tau
    d = my + eta - tau - p / 2
    d0 = my + angular_cost - p / 2
    assert sp.expand(d - (d0 + y)) == 0
    qx = sp.Rational(1, 2) + zeta / 2 - r * (2 * d * p - 1) / (4 * kappa)
    qx0 = sp.Rational(1, 2) - r * (2 * d0 * p - 1) / (4 * kappa)
    assert sp.simplify(qx - (qx0 - r * p * y / (2 * kappa) + zeta / 2)) == 0

    a, q = sp.symbols("a q", real=True)
    c, s = (q + a) / 2, (q - a) / 2
    assert sp.simplify(c - s - a) == 0
    tube_circle = sp.expand(c**2 + s**2 - 1).subs(q**2, 2 - a**2)
    assert sp.simplify(tube_circle) == 0

    C, S = sp.symbols("C S", real=True)
    chi = c * C + s * S
    sigma = s * C - c * S
    e, n = sp.Matrix([c, s]), sp.Matrix([-s, c])
    f, m = sp.Matrix([C, S]), sp.Matrix([-S, C])
    assert sp.simplify(e.dot(f) - chi) == 0
    assert sp.simplify(n.dot(f) + sigma) == 0
    assert sp.simplify(e.dot(m) - sigma) == 0
    assert sp.simplify(n.dot(m) - chi) == 0

    # The local inversion about p14 gives the T13/R2 chart, while inversion
    # about p13 gives exactly the same O,H,A,B chart for T12/L2.
    scaffold_points = (
        (0, 0),
        (u, 0),
        (u + 1, 0),
        (u + 2, 0),
        (0, t),
        (1, t),
        (2, t),
        (u + 2, t),
        (0, 2 * t),
        (u, 2 * t),
        (u + 1, 2 * t),
        (u + 2, 2 * t),
        (0, 3 * t),
        (1, 3 * t),
        (2, 3 * t),
        (u + 2, 3 * t),
    )

    def invert_about(
        anchor: tuple[sp.Expr, sp.Expr],
        point: tuple[sp.Expr, sp.Expr],
    ) -> tuple[sp.Expr, sp.Expr]:
        return (
            sp.simplify(anchor[0] - point[0]),
            sp.simplify(anchor[1] - point[1]),
        )

    O, H, A, B = (0, 0), (1, 0), (-u, t), (1 - u, t)
    assert tuple(
        invert_about(scaffold_points[14], scaffold_points[index])
        for index in (14, 13, 11, 10)
    ) == (O, H, A, B)
    assert tuple(
        invert_about(scaffold_points[13], scaffold_points[index])
        for index in (13, 12, 10, 9)
    ) == (O, H, A, B)

    bx, bd = sp.symbols("bx bd", real=True)
    affine = sp.expand(bx * qx + bd * d)
    affine_base = sp.expand(bx * qx0 + bd * d0)
    assert sp.simplify(
        affine
        - affine_base
        - y * (bd - bx * r * p / (2 * kappa))
        - bx * zeta / 2
    ) == 0

    return {
        "deformation": "t^2+u^2=1 and u-t=w",
        "channel_depth": "d=d0+y with y=eta-A-tau",
        "channel_centre": "qx=qx0-r*p*y/(2*kappa)+zeta/2",
        "channel_affine_minimum": (
            "base+(eta-A)*min(0,bd-(bx*r*p+abs(bx))/(2*kappa))"
        ),
        "tube_frame": "c-s=a and c^2+s^2=1",
        "relative_frame": "e.f=chi,n.f=-sigma,e.m=sigma,n.m=chi",
        "label_isometry": "T13/R2 and T12/L2 both map to O,H,A,B",
    }


def validate_domain() -> dict[str, Any]:
    """Check completeness of the rational root box and positive denominators."""

    # eta is increasing on this interval.  Indeed w<0, w^2<1, and
    # t'(w)=(-w/sqrt(2-w^2)-1)/2<0, so eta'=1-3t'>0.
    w = W0 + DELTA_RANGE
    if w.hi >= 0.0 or square_interval(w).hi >= 1.0:
        raise AssertionError("eta monotonicity domain was not certified")

    _, _, eta_top = scaffold(rational_interval(DELTA_EXACT))
    r_cap = rational_interval(CHANNEL_R_CAP_EXACT)
    angle_rhs = (6.0 + 4.0 * SQRT2) * eta_top
    angle_reserve = square_interval(r_cap).lo - angle_rhs.hi
    if angle_reserve <= 0.0:
        raise AssertionError("the rational channel-angle cap is incomplete")

    kappa = (ONE - square_interval(CHANNEL_R_RANGE)) / 2.0
    if kappa.lo <= 0.0:
        raise AssertionError("channel kappa can vanish on the root box")
    p = sqrt_interval(TWO - square_interval(CHANNEL_R_RANGE))
    if p.lo <= 0.0:
        raise AssertionError("channel frame leaves its positive chart")
    C = (p + CHANNEL_R_RANGE) / 2.0
    S = (p - CHANNEL_R_RANGE) / 2.0
    frame_component_lower = min(C.lo, S.lo)
    if frame_component_lower <= 0.0:
        raise AssertionError("channel frame components can change sign")

    return {
        "delta_interval": ["0", str(DELTA_EXACT)],
        "channel_r_interval": [
            str(-CHANNEL_R_CAP_EXACT),
            str(CHANNEL_R_CAP_EXACT),
        ],
        "tube_a_interval": ["-1", "0"],
        "eta_at_delta_max": interval_json(eta_top),
        "channel_angle_cap_reserve_lower": angle_reserve,
        "kappa_lower": kappa.lo,
        "p_lower": p.lo,
        "channel_frame_component_lower": frame_component_lower,
        "eta_monotonicity": "w<0,w^2<1 imply t'<0 and eta'=1-3t'>0",
    }


def channel_affine_lower(
    constant: Interval,
    bx: Interval,
    bd: Interval,
    *,
    qx0: Interval,
    d0: Interval,
    remaining_upper: float,
    r: Interval,
    p: Interval,
    kappa: Interval,
) -> float:
    """Lower-bound the exact channel minimum of ``K+bx*qx+bd*d``.

    Write ``y=eta-A-tau``.  The exact channel chart gives

    ``d=d0+y`` and
    ``qx=qx0-r*p*y/(2*kappa)+zeta/2``,

    where ``0<=y<=eta-A`` and ``|zeta|<=y/kappa``.  Minimizing first over
    ``zeta`` and then over ``y`` gives the scalar formula checked above.
    This routine evaluates an outward lower bound for that formula on one
    parameter box.  A partially infeasible box is safely enlarged by using
    zero and the outward upper bound for ``eta-A`` as the ``y`` endpoints.
    """

    base = constant + bx * qx0 + bd * d0
    slope = bd - bx * r * p / (2.0 * kappa) - bx.abs() / (2.0 * kappa)
    extra_lower = min(0.0, remaining_upper * min(0.0, slope.lo))
    return down(base.lo + extra_lower)


def evaluate_box(box: Box) -> BoxEvaluation:
    """Prune one infeasible box or bound all eight directed SAT overlaps."""

    t, u, eta = scaffold(box.delta)
    r, a = box.r, box.a

    # Channel orientation and exact angular cost.
    p = sqrt_interval(TWO - square_interval(r))
    C, S = (p + r) / 2.0, (p - r) / 2.0
    kappa = (ONE - square_interval(r)) / 2.0
    angular_cost = square_interval(r) * (HALF - ONE / (SQRT2 + p))
    remaining = eta - angular_cost
    if remaining.hi < 0.0:
        return BoxEvaluation("channel", remaining.hi, {})
    remaining_upper = max(0.0, remaining.hi)

    # Tube orientation.  The necessary chart condition is B>=1.
    q = sqrt_interval(TWO - square_interval(a))
    c, s = (q + a) / 2.0, (q - a) / 2.0
    B = (ONE - u) * c + t * s
    if B.hi < 1.0:
        return BoxEvaluation("tube", B.hi - 1.0, {})

    chi = c * C + s * S
    sigma = s * C - c * S
    cross_halfwidth = (chi.abs() + sigma.abs()) / 2.0

    # At y=0 the channel centre is (qx0,-d0).
    d0 = MY + angular_cost - p / 2.0
    qx0 = HALF - r * (2.0 * d0 * p - ONE) / (4.0 * kappa)

    Ulo, Uhi = HALF, B - HALF
    Vlo, Vhi = HALF - s, u * s + t * c - HALF

    def affine(constant: Interval, bx: Interval, bd: Interval) -> float:
        return channel_affine_lower(
            constant,
            bx,
            bd,
            qx0=qx0,
            d0=d0,
            remaining_upper=remaining_upper,
            r=r,
            p=p,
            kappa=kappa,
        )

    bounds: dict[str, float] = {}
    bounds["E+"] = affine(ONE + cross_halfwidth, -c, s)
    bounds["E-"] = affine(ONE + cross_halfwidth - B, c, -s)
    bounds["N+"] = affine(ONE - s + cross_halfwidth, s, c)
    bounds["N-"] = affine(
        ONE + cross_halfwidth - u * s - t * c,
        -s,
        -c,
    )

    # The tube centre projection is affine on its U,V rectangle.  Pointwise
    # endpoint minima/maxima exactly eliminate both translation coordinates.
    f_minimum = interval_minimum(chi * Ulo, chi * Uhi) + interval_minimum(
        -sigma * Vlo, -sigma * Vhi
    )
    f_maximum = interval_maximum(chi * Ulo, chi * Uhi) + interval_maximum(
        -sigma * Vlo, -sigma * Vhi
    )
    bounds["F+"] = affine(
        f_minimum + cross_halfwidth + HALF,
        -C,
        S,
    )
    bounds["F-"] = affine(
        HALF - f_maximum + cross_halfwidth,
        C,
        -S,
    )

    m_minimum = interval_minimum(sigma * Ulo, sigma * Uhi) + interval_minimum(
        chi * Vlo, chi * Vhi
    )
    m_maximum = interval_maximum(sigma * Ulo, sigma * Uhi) + interval_maximum(
        chi * Vlo, chi * Vhi
    )
    bounds["M+"] = affine(
        m_minimum + cross_halfwidth + HALF,
        S,
        C,
    )
    bounds["M-"] = affine(
        HALF - m_maximum + cross_halfwidth,
        -S,
        -C,
    )

    if tuple(bounds) != AXIS_NAMES:
        raise AssertionError("directed overlap inventory changed")
    return BoxEvaluation(None, None, bounds)


def split_box(box: Box) -> tuple[Box, Box]:
    """Bisect the longest root-normalized coordinate, with fixed tie order."""

    root_widths = {
        "delta": DELTA_RANGE.hi - DELTA_RANGE.lo,
        "r": CHANNEL_R_RANGE.hi - CHANNEL_R_RANGE.lo,
        "a": TUBE_A_RANGE.hi - TUBE_A_RANGE.lo,
    }
    widths = {
        name: (getattr(box, name).hi - getattr(box, name).lo) / root_widths[name]
        for name in COORDINATE_NAMES
    }
    coordinate = max(COORDINATE_NAMES, key=widths.__getitem__)
    old = getattr(box, coordinate)
    midpoint = old.lo / 2.0 + old.hi / 2.0
    lower, upper = (
        interval_hull(old.lo, midpoint),
        interval_hull(midpoint, old.hi),
    )

    values = {name: getattr(box, name) for name in COORDINATE_NAMES}
    first_values = dict(values)
    first_values[coordinate] = lower
    second_values = dict(values)
    second_values[coordinate] = upper
    return (
        Box(**first_values, depth=box.depth + 1),
        Box(**second_values, depth=box.depth + 1),
    )


def transcript_box(box: Box) -> str:
    """Return the canonical exact-binary64 description of one box."""

    fields = [str(box.depth)]
    for name in COORDINATE_NAMES:
        value = getattr(box, name)
        fields.extend((value.lo.hex(), value.hi.hex()))
    return "|".join(fields)


def update_transcript(
    transcript: Any,
    box: Box,
    evaluation: BoxEvaluation,
) -> None:
    """Hash one terminal proof leaf in deterministic traversal order."""

    fields = [transcript_box(box)]
    if evaluation.prune_reason is not None:
        assert evaluation.prune_upper is not None
        fields.extend(
            (
                f"prune:{evaluation.prune_reason}",
                evaluation.prune_upper.hex(),
            )
        )
    else:
        fields.append("accept")
        fields.extend(
            f"{name}:{evaluation.lower_bounds[name].hex()}" for name in AXIS_NAMES
        )
    transcript.update(("|".join(fields) + "\n").encode("ascii"))


def run_interval_proof(max_boxes: int = DEFAULT_MAX_BOXES) -> ProofSummary:
    """Replay the complete deterministic adaptive interval proof."""

    root = Box(DELTA_RANGE, CHANNEL_R_RANGE, TUBE_A_RANGE)
    serial = 0
    queue: list[tuple[int, int, Box]] = [(0, serial, root)]
    accepted = channel_prunes = tube_prunes = splits = visited = 0
    maximum_depth = 0
    lower_bounds = {name: math.inf for name in AXIS_NAMES}
    transcript = hashlib.sha256()

    while queue:
        _, _, box = heapq.heappop(queue)
        visited += 1
        maximum_depth = max(maximum_depth, box.depth)
        evaluation = evaluate_box(box)
        if evaluation.prune_reason == "channel":
            channel_prunes += 1
            update_transcript(transcript, box, evaluation)
            continue
        if evaluation.prune_reason == "tube":
            tube_prunes += 1
            update_transcript(transcript, box, evaluation)
            continue

        worst = min(evaluation.lower_bounds.values())
        if worst > TARGET_MARGIN_UPPER:
            accepted += 1
            for name in AXIS_NAMES:
                lower_bounds[name] = min(
                    lower_bounds[name], evaluation.lower_bounds[name]
                )
            update_transcript(transcript, box, evaluation)
            continue

        if visited + len(queue) >= max_boxes:
            raise RuntimeError(
                "direct channel/tube proof exceeded its deterministic box budget: "
                f"box={transcript_box(box)} worst={worst.hex()}"
            )
        for child in split_box(box):
            serial += 1
            heapq.heappush(queue, (child.depth, serial, child))
        splits += 1

    if visited != 2 * splits + 1:
        raise AssertionError("subdivision tree is not a full binary tree")
    if accepted + channel_prunes + tube_prunes != splits + 1:
        raise AssertionError("terminal leaf count does not match split count")
    global_lower_bound = min(lower_bounds.values())
    if global_lower_bound <= TARGET_MARGIN_UPPER:
        raise AssertionError("interval proof did not establish its rational margin")

    return ProofSummary(
        accepted_leaves=accepted,
        channel_prunes=channel_prunes,
        tube_prunes=tube_prunes,
        binary_splits=splits,
        visited_boxes=visited,
        maximum_depth=maximum_depth,
        lower_bounds=lower_bounds,
        global_lower_bound=global_lower_bound,
        transcript_sha256=transcript.hexdigest(),
    )


def expected_statement() -> dict[str, Any]:
    """Return the theorem statement pinned by the certificate."""

    return {
        "delta_interval": ["0", str(DELTA_EXACT)],
        "local_chart": "T13 versus R2",
        "isometric_image": "T12 versus L2",
        "conclusion": "the two square interiors intersect",
        "equivalent_sat_claim": (
            "all eight directed overlaps on axes e,n,f,m exceed 1/50"
        ),
        "boundary_scaffold_contacts_allowed": True,
        "tube_hypothesis": "proper outer-defect tube square",
        "channel_hypothesis": "closed top-channel family, including zero clearance",
    }


def generate_certificate(max_boxes: int = DEFAULT_MAX_BOXES) -> dict[str, Any]:
    """Regenerate the solver-free direct channel/tube certificate manifest."""

    exact_identities = validate_exact_identities()
    domain = validate_domain()
    proof = run_interval_proof(max_boxes=max_boxes)
    return {
        "kind": KIND,
        "status": "certified",
        "statement": expected_statement(),
        "exact_identities": exact_identities,
        "domain": domain,
        "channel_elimination": {
            "remaining_variable": "y=eta-A(r)-tau",
            "range": "0<=y<=eta-A(r)",
            "imbalance": "abs(zeta)<=y/kappa",
            "affine_minimum": (
                "K+bx*qx0+bd*d0+(eta-A)*min(0,"
                "bd-(bx*r*p+abs(bx))/(2*kappa))"
            ),
        },
        "tube_elimination": {
            "coordinates": [
                "1/2<=U<=B-1/2",
                "1/2-s<=V<=u*s+t*c-1/2",
            ],
            "method": "pointwise endpoint minima/maxima of affine projections",
        },
        "separating_axis_replay": {
            "directed_overlaps": list(AXIS_NAMES),
            "target_margin": str(TARGET_MARGIN_EXACT),
            "arithmetic": (
                "outward-rounded binary64 intervals; square-root endpoints "
                "checked by exact rational squaring"
            ),
            "pruning": ["A(r)>eta", "B=(1-u)c+t*s<1"],
            "split_policy": (
                "bisect longest root-normalized coordinate; tie order delta,r,a; "
                "visit lower child before upper child breadth-first"
            ),
            "certificate_semantics": (
                "normal replay regenerates every terminal leaf, hashes its exact "
                "binary64 box and bounds, and compares this manifest byte for byte"
            ),
            "accepted_leaves": proof.accepted_leaves,
            "channel_infeasibility_prunes": proof.channel_prunes,
            "tube_infeasibility_prunes": proof.tube_prunes,
            "binary_splits": proof.binary_splits,
            "visited_boxes": proof.visited_boxes,
            "maximum_depth": proof.maximum_depth,
            "per_axis_leaf_lower_bounds_hex": {
                name: proof.lower_bounds[name].hex() for name in AXIS_NAMES
            },
            "global_leaf_lower_bound_hex": proof.global_lower_bound.hex(),
            "transcript_sha256": proof.transcript_sha256,
        },
    }


def render_certificate(certificate: dict[str, Any]) -> str:
    """Serialize a certificate manifest canonically."""

    return json.dumps(certificate, indent=2, sort_keys=True) + "\n"


def certificate_sha256(text: str) -> str:
    """Hash the complete canonical certificate file."""

    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def replay_certificate(path: Path = DEFAULT_CERTIFICATE) -> ReplaySummary:
    """Regenerate the full proof and compare its manifest byte for byte."""

    recorded_text = path.read_text(encoding="utf-8")
    recorded = json.loads(recorded_text)
    if recorded.get("kind") != KIND or recorded.get("status") != "certified":
        raise AssertionError(f"unexpected direct channel/tube certificate in {path}")
    if recorded.get("statement") != expected_statement():
        raise AssertionError("direct channel/tube certificate statement mismatch")

    regenerated_text = render_certificate(generate_certificate())
    if recorded_text != regenerated_text:
        raise AssertionError(f"direct channel/tube replay differs from {path}")

    replay = recorded["separating_axis_replay"]
    global_lower_bound = float.fromhex(replay["global_leaf_lower_bound_hex"])
    if global_lower_bound <= TARGET_MARGIN_UPPER:
        raise AssertionError("recorded direct channel/tube margin is not strict")
    return ReplaySummary(
        accepted_leaves=int(replay["accepted_leaves"]),
        pruned_leaves=(
            int(replay["channel_infeasibility_prunes"])
            + int(replay["tube_infeasibility_prunes"])
        ),
        binary_splits=int(replay["binary_splits"]),
        global_lower_bound=global_lower_bound,
        transcript_sha256=str(replay["transcript_sha256"]),
        certificate_sha256=certificate_sha256(recorded_text),
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", type=Path, default=DEFAULT_CERTIFICATE)
    parser.add_argument(
        "--write-certificate",
        action="store_true",
        help="regenerate and write --certificate instead of replaying it",
    )
    args = parser.parse_args()

    if args.write_certificate:
        text = render_certificate(generate_certificate())
        args.certificate.parent.mkdir(parents=True, exist_ok=True)
        args.certificate.write_text(text, encoding="utf-8", newline="\n")
        print(f"wrote {args.certificate} sha256={certificate_sha256(text)}")
        return

    summary = replay_certificate(args.certificate)
    print(
        "deformed Green direct channel/tube certificate: PASS "
        f"delta<=1/200 accepted={summary.accepted_leaves} "
        f"pruned={summary.pruned_leaves} splits={summary.binary_splits} "
        f"overlap_lower={summary.global_lower_bound:.12g} "
        f"transcript={summary.transcript_sha256} "
        f"sha256={summary.certificate_sha256}"
    )


if __name__ == "__main__":
    main()
