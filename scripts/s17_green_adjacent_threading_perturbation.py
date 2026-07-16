#!/usr/bin/env python3
"""Certify same- and adjacent-tube exclusion for the deformed Green set.

For ``0 <= delta <= 0.001425518882`` the deformed scaffold has unit-circle
parameters

    w = w0 + delta,  p = sqrt(2-w^2),
    u = (p+w)/2,     t = (p-w)/2.

Its six defect vectors are still ``(+/-(1-u),t)``.  This checker replays the
threaded-rhombus separating-axis proof over the *whole* delta interval and
all four labelled adjacent pairs.  It deliberately uses the rational angle
cap ``|sin(beta)| <= 3/20`` rather than transferring the endpoint radical
cap by an unquantified continuity argument.

The same certificate also records the uniform ``d < 2`` inequality needed
for one-square-per-tube: two disjoint square interiors would cut two disjoint
open chords, each of length at least one, from a defect segment of length
``d``.

This is a document-proof certificate, not an atlas bound source.  All
numerical arithmetic is outward-rounded binary64 interval arithmetic.  The
underlying deformation, rhombus, midpoint, and pair-isometry identities are
checked symbolically.  Square-root endpoints are checked by exact rational
squaring in the imported endpoint interval kernel.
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

import s17_green_adjacent_threading as endpoint
from s17_green_deformed_target import TARGET_INCREMENT


KIND = "s17_green_adjacent_threading_perturbation_v1"
ROOT = Path(__file__).resolve().parents[1]
DEFAULT_CERTIFICATE = (
    ROOT
    / "doc"
    / "certificates"
    / "s17-green-adjacent-threading-perturbation.cert.json"
)
DEFAULT_SPLITS = 8
DELTA_EXACT = TARGET_INCREMENT
ANGLE_CAP_EXACT = Fraction(3, 20)
AXIS_NAMES = ("n0", "s0", "n1", "s1")
TUBE_LABELS = ("L0", "L1", "L2", "R0", "R1", "R2")
PAIR_SIGNS: dict[tuple[str, str], tuple[int, int]] = {
    ("L0", "L1"): (1, -1),
    ("L1", "L2"): (-1, 1),
    ("R0", "R1"): (1, -1),
    ("R1", "R2"): (-1, 1),
}

Interval = endpoint.Interval
down = endpoint.down
up = endpoint.up
exact_float = endpoint.exact_float
square_interval = endpoint.square_interval
sqrt_interval = endpoint.sqrt_interval
dot = endpoint.dot


def lower_float(value: Fraction) -> float:
    """Largest convenient binary64 lower bound for an exact rational."""

    result = float(value)
    while exact_float(result) > value:
        result = down(result)
    return result


def upper_float(value: Fraction) -> float:
    """Smallest convenient binary64 upper bound for an exact rational."""

    result = float(value)
    while exact_float(result) < value:
        result = up(result)
    return result


def rational_interval(value: Fraction) -> Interval:
    """Return a tight binary64 interval containing an exact rational."""

    return Interval(lower_float(value), upper_float(value))


SQRT2 = endpoint.SQRT2
DELTA_RANGE = Interval(0.0, upper_float(DELTA_EXACT))
T0 = (12.0 + 2.0 * SQRT2) / 17.0
U0 = (8.0 * SQRT2 - 3.0) / 17.0
W0 = U0 - T0
W = W0 + DELTA_RANGE
P = sqrt_interval(2.0 - square_interval(W))
U = (P + W) * 0.5
T = (P - W) * 0.5
A = 1.0 - U

# The exact circle identity gives d^2=(1-u)^2+t^2=2(1-u).  Using the
# latter expression avoids needless interval dependency while remaining an
# exact description of every member of the deformation family.
DEFECT_SQUARED_LENGTH = 2.0 - 2.0 * U
DEFECT_LENGTH = sqrt_interval(DEFECT_SQUARED_LENGTH)
LONG_DIAGONAL = sqrt_interval(4.0 - DEFECT_SQUARED_LENGTH)
ANGLE_CAP = rational_interval(ANGLE_CAP_EXACT)


def validate_exact_identities() -> dict[str, str]:
    """Check the algebraic family and all labelled pair congruences."""

    w, p = sp.symbols("w p", real=True)
    u = (p + w) / 2
    t = (p - w) / 2
    circle_relation = {p**2: 2 - w**2}

    def reduce_circle(expression: sp.Expr) -> sp.Expr:
        expanded = sp.expand(expression)
        return sp.simplify(expanded.xreplace(circle_relation))

    assert reduce_circle(u**2 + t**2 - 1) == 0
    assert sp.simplify(u - t - w) == 0
    assert reduce_circle((1 - u) ** 2 + t**2 - 2 * (1 - u)) == 0

    # Local row coordinates, with the common (mx,my) translation removed.
    points = (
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
    defects = {
        "L0": (1, 5),
        "L1": (5, 9),
        "L2": (9, 13),
        "R0": (2, 6),
        "R1": (6, 10),
        "R2": (10, 14),
    }
    rhombi = {
        "L0": (1, 2, 5, 4),
        "L1": (5, 4, 9, 10),
        "L2": (9, 10, 13, 12),
        "R0": (2, 3, 6, 5),
        "R1": (6, 5, 10, 11),
        "R2": (10, 11, 14, 13),
    }
    expected_vectors = {
        "L0": (1 - u, t),
        "L1": (u - 1, t),
        "L2": (1 - u, t),
        "R0": (1 - u, t),
        "R1": (u - 1, t),
        "R2": (1 - u, t),
    }
    centres: dict[str, tuple[sp.Expr, sp.Expr]] = {}
    for label, (first, second) in defects.items():
        start, finish = points[first], points[second]
        vector = (finish[0] - start[0], finish[1] - start[1])
        assert all(
            sp.simplify(actual - expected) == 0
            for actual, expected in zip(vector, expected_vectors[label], strict=True)
        )
        centres[label] = (
            sp.simplify((start[0] + finish[0]) / 2),
            sp.simplify((start[1] + finish[1]) / 2),
        )

        # All four enclosing scaffold edges remain exactly unit.  Hence the
        # second diagonal really has square length 4-d^2, as used below.
        rhombus = rhombi[label]
        first_vertex, second_vertex, third_vertex, fourth_vertex = (
            points[index] for index in rhombus
        )
        midpoint_residual = tuple(
            first_vertex[axis]
            + third_vertex[axis]
            - second_vertex[axis]
            - fourth_vertex[axis]
            for axis in (0, 1)
        )
        assert all(
            sp.simplify(residual) == 0 for residual in midpoint_residual
        )
        for index, vertex in enumerate(rhombus):
            neighbour = rhombus[(index + 1) % 4]
            difference = (
                points[neighbour][0] - points[vertex][0],
                points[neighbour][1] - points[vertex][1],
            )
            assert reduce_circle(difference[0] ** 2 + difference[1] ** 2 - 1) == 0
        other_diagonal = (
            fourth_vertex[0] - second_vertex[0],
            fourth_vertex[1] - second_vertex[1],
        )
        defect_diagonal = (
            third_vertex[0] - first_vertex[0],
            third_vertex[1] - first_vertex[1],
        )
        diagonal_square_sum = sum(value**2 for value in other_diagonal) + sum(
            value**2 for value in defect_diagonal
        )
        assert reduce_circle(diagonal_square_sum - 4) == 0

    for lower, upper in PAIR_SIGNS:
        displacement = (
            sp.simplify(centres[upper][0] - centres[lower][0]),
            sp.simplify(centres[upper][1] - centres[lower][1]),
        )
        assert displacement == (0, t)

    def glide(point: tuple[sp.Expr, sp.Expr]) -> tuple[sp.Expr, sp.Expr]:
        return (u + 1 - point[0], point[1] + t)

    def translate(point: tuple[sp.Expr, sp.Expr]) -> tuple[sp.Expr, sp.Expr]:
        return (point[0] + 1, point[1])

    assert tuple(map(sp.simplify, glide(points[1]))) == points[5]
    assert tuple(map(sp.simplify, glide(points[5]))) == points[9]
    assert tuple(map(sp.simplify, glide(points[9]))) == points[13]
    assert tuple(map(sp.simplify, translate(points[1]))) == points[2]
    assert tuple(map(sp.simplify, translate(points[5]))) == points[6]
    assert tuple(map(sp.simplify, translate(points[9]))) == points[10]
    assert tuple(map(sp.simplify, translate(points[13]))) == points[14]

    return {
        "circle": "t^2+u^2=1",
        "defect_square": "d^2=(1-u)^2+t^2=2(1-u)",
        "adjacent_midpoint_displacement": "(0,t)",
        "upper_pair_isometry": "(x,y)->(u+1-x,y+t)",
        "right_pair_isometry": "(x,y)->(x+1,y)",
    }


@dataclass(frozen=True)
class GeometryChecks:
    """Uniform prerequisites for the threaded-rhombus chart."""

    defect_square_threshold_reserve: float
    normal_vertex_offset: Interval
    threaded_far_offset: Interval
    far_branch_start: Interval
    same_tube_length_reserve: float


def validate_geometry() -> GeometryChecks:
    """Prove the angle cap, central branch, and same-tube inequalities."""

    threshold = Fraction(400, 391)
    if T.lo <= 0.0 or U.lo <= 0.0 or A.lo <= 0.0:
        raise ArithmeticError("the interval evaluation left the geometric domain")
    if exact_float(DEFECT_SQUARED_LENGTH.lo) <= 1:
        raise ArithmeticError("the deformed defect was not proved longer than one")
    if exact_float(DEFECT_SQUARED_LENGTH.hi) >= threshold:
        raise ArithmeticError("d^2 < 400/391 was not proved")
    if DEFECT_SQUARED_LENGTH.hi >= 2.0:
        raise ArithmeticError("d^2 < 2 was not proved")
    if LONG_DIAGONAL.lo <= DEFECT_LENGTH.hi:
        raise ArithmeticError("D > d was not proved")

    # If q=cos(beta), threading gives d*q>=1.  Thus
    # sin(beta)^2 <= (d^2-1)/d^2.  The rational comparison
    # d^2<400/391 is exactly what makes this less than (3/20)^2.
    defect_square_threshold_reserve = float(
        threshold - exact_float(DEFECT_SQUARED_LENGTH.hi)
    )

    # The two non-threaded rhombus vertices remain strictly between the
    # square's normal faces.  We use q<=1 and the larger rational angle cap.
    normal_vertex_offset = (
        LONG_DIAGONAL * ANGLE_CAP + DEFECT_LENGTH - 1.0
    ) * 0.5
    if normal_vertex_offset.hi >= 0.5:
        raise ArithmeticError("a transverse rhombus vertex can leave a normal face")

    # Threading bounds the side-offset by 1/2+d|sin(beta)|/2.  The far
    # branch starts no earlier than 1/2+D/(2d), since q>=1/d.
    threaded_far_offset = 0.5 + DEFECT_LENGTH * ANGLE_CAP * 0.5
    far_branch_start = 0.5 + LONG_DIAGONAL / DEFECT_LENGTH * 0.5
    if threaded_far_offset.hi >= far_branch_start.lo:
        raise ArithmeticError("the threaded diagonal can reach the far branch")

    same_tube_length_reserve = 2.0 - DEFECT_LENGTH.hi
    if same_tube_length_reserve <= 0.0:
        raise ArithmeticError("same-tube uniqueness requires d<2")

    return GeometryChecks(
        defect_square_threshold_reserve=defect_square_threshold_reserve,
        normal_vertex_offset=normal_vertex_offset,
        threaded_far_offset=threaded_far_offset,
        far_branch_start=far_branch_start,
        same_tube_length_reserve=same_tube_length_reserve,
    )


def square_axes(
    sign: int, sine: Interval
) -> tuple[
    tuple[Interval, Interval],
    tuple[Interval, Interval],
    Interval,
    Interval,
]:
    """Enclose a threaded square's frame and centre-coordinate bounds."""

    if sign not in (-1, 1):
        raise ValueError(f"invalid defect sign {sign}")
    cosine = sqrt_interval(1.0 - square_interval(sine))
    edge = (sign * A / DEFECT_LENGTH, T / DEFECT_LENGTH)
    transverse = (-T / DEFECT_LENGTH, sign * A / DEFECT_LENGTH)
    normal = (
        cosine * edge[0] + sine * transverse[0],
        cosine * edge[1] + sine * transverse[1],
    )
    side = (
        -sine * edge[0] + cosine * transverse[0],
        -sine * edge[1] + cosine * transverse[1],
    )
    normal_bound = (DEFECT_LENGTH * cosine - 1.0) * 0.5
    side_bound = (LONG_DIAGONAL * cosine - 1.0) * 0.5

    # The rational cap slightly enlarges the true threaded angle interval,
    # so an outermost box can include formal points with d*cos(beta)<1.
    # Actual threaded points have nonnegative coordinate bounds.  Intersecting
    # with [0,infinity) and retaining the computed upper endpoint is therefore
    # a safe (and intentionally loose) enclosure of every actual chart point.
    return (
        normal,
        side,
        Interval(0.0, max(0.0, normal_bound.hi)),
        Interval(0.0, max(0.0, side_bound.hi)),
    )


def axis_gap(
    sine0: Interval,
    sine1: Interval,
    sign0: int,
    sign1: int,
    owner: int,
    side_axis: bool,
) -> Interval:
    """Upper-bound one separating-axis gap for an adjacent labelled pair."""

    chart0 = square_axes(sign0, sine0)
    chart1 = square_axes(sign1, sine1)
    charts = (chart0, chart1)
    normal, side, normal_bound, side_bound = charts[owner]
    other_normal, other_side, other_x, other_y = charts[1 - owner]
    axis = side if side_axis else normal
    own_bound = side_bound if side_axis else normal_bound

    # Adjacent rhombus centres differ by exactly (0,t).  Maximizing the
    # centre difference in this projection and subtracting the two unit
    # square support radii yields the grouped formula below.  Grouping the
    # repeated projections reduces interval dependency without changing the
    # exact expression.
    base_projection = (T * axis[1]).abs()
    normal_projection = dot(other_normal, axis).abs()
    side_projection = dot(other_side, axis).abs()
    return (
        base_projection
        + own_bound
        - 0.5
        + (other_x - 0.5) * normal_projection
        + (other_y - 0.5) * side_projection
    )


def exact_grid_edges(splits: int) -> tuple[Fraction, ...]:
    if splits <= 0:
        raise ValueError("splits must be positive")
    return tuple(
        -ANGLE_CAP_EXACT + 2 * ANGLE_CAP_EXACT * index / splits
        for index in range(splits + 1)
    )


def compute_pair_bounds(
    sign0: int, sign1: int, splits: int
) -> dict[str, dict[str, Any]]:
    """Evaluate four SAT axes on an exact rational uniform cover."""

    edges = exact_grid_edges(splits)
    worst = [-math.inf] * 4
    worst_box: list[list[str] | None] = [None] * 4
    axis_specs = ((0, False), (0, True), (1, False), (1, True))
    for first in range(splits):
        lo0, hi0 = edges[first], edges[first + 1]
        sine0 = Interval(lower_float(lo0), upper_float(hi0))
        for second in range(splits):
            lo1, hi1 = edges[second], edges[second + 1]
            sine1 = Interval(lower_float(lo1), upper_float(hi1))
            for axis_index, (owner, side_axis) in enumerate(axis_specs):
                upper = axis_gap(
                    sine0,
                    sine1,
                    sign0,
                    sign1,
                    owner,
                    side_axis,
                ).hi
                if upper > worst[axis_index]:
                    worst[axis_index] = upper
                    worst_box[axis_index] = [
                        str(lo0),
                        str(hi0),
                        str(lo1),
                        str(hi1),
                    ]
    return {
        name: {"upper": value, "box": box}
        for name, value, box in zip(AXIS_NAMES, worst, worst_box, strict=True)
    }


def interval_json(value: Interval) -> list[float]:
    return [value.lo, value.hi]


def generate_certificate(splits: int = DEFAULT_SPLITS) -> dict[str, Any]:
    """Regenerate the uniform deformed adjacent-threading certificate."""

    identities = validate_exact_identities()
    geometry = validate_geometry()
    pair_bounds = {
        "-".join(pair): compute_pair_bounds(*signs, splits)
        for pair, signs in PAIR_SIGNS.items()
    }
    all_upper_bounds = [
        float(row["upper"])
        for bounds in pair_bounds.values()
        for row in bounds.values()
    ]
    maximum_gap = max(all_upper_bounds)
    status = (
        "certified"
        if maximum_gap < 0.0 and geometry.same_tube_length_reserve > 0.0
        else "unresolved"
    )
    return {
        "kind": KIND,
        "status": status,
        "statement": {
            "delta_interval": ["0", str(DELTA_EXACT)],
            "hypotheses": (
                "two empty unit squares with disjoint interiors, "
                "properly threaded by labelled deformed Green defect edges"
            ),
            "same_tube_labels": list(TUBE_LABELS),
            "incompatible_adjacent_pairs": [list(pair) for pair in PAIR_SIGNS],
            "boundary_scaffold_contacts_allowed": True,
        },
        "exact_identities": identities,
        "angle_parameter": {
            "name": "sin_beta",
            "uniform_cap": [str(-ANGLE_CAP_EXACT), str(ANGLE_CAP_EXACT)],
            "proof": "d^2<400/391 implies (d^2-1)/d^2<(3/20)^2",
        },
        "splits_per_angle_axis": splits,
        "boxes_per_adjacent_pair": splits * splits,
        "total_pair_boxes": len(PAIR_SIGNS) * splits * splits,
        "constant_enclosures": {
            "t": interval_json(T),
            "u": interval_json(U),
            "one_minus_u": interval_json(A),
            "defect_squared_length": interval_json(DEFECT_SQUARED_LENGTH),
            "defect_length": interval_json(DEFECT_LENGTH),
            "long_diagonal": interval_json(LONG_DIAGONAL),
        },
        "geometry_checks": {
            "d_squared_below_400_over_391_reserve": (
                geometry.defect_square_threshold_reserve
            ),
            "normal_vertex_offset_upper": geometry.normal_vertex_offset.hi,
            "threaded_far_offset_upper": geometry.threaded_far_offset.hi,
            "far_branch_start_lower": geometry.far_branch_start.lo,
            "same_tube_two_minus_d_lower": geometry.same_tube_length_reserve,
        },
        "same_tube_argument": {
            "threaded_open_chord_length_lower": 1,
            "two_disjoint_open_chords_total_length_lower": 2,
            "defect_segment_length_upper": DEFECT_LENGTH.hi,
            "strict_reserve": geometry.same_tube_length_reserve,
            "dependency": "proper threading; no containment assumption is used",
        },
        "adjacent_pair_axis_gap_upper_bounds": pair_bounds,
        "maximum_adjacent_axis_gap_upper_bound": maximum_gap,
    }


def render_certificate(certificate: dict[str, Any]) -> str:
    return json.dumps(certificate, indent=2, sort_keys=True) + "\n"


def certificate_sha256(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


@dataclass(frozen=True)
class ReplaySummary:
    pairs: int
    boxes: int
    maximum_axis_gap: float
    same_tube_length_reserve: float
    sha256: str


def replay_certificate(path: Path = DEFAULT_CERTIFICATE) -> ReplaySummary:
    """Regenerate and compare a committed certificate byte for byte."""

    recorded_text = path.read_text(encoding="utf-8")
    recorded = json.loads(recorded_text)
    if recorded.get("kind") != KIND:
        raise AssertionError(f"unexpected certificate kind in {path}")
    splits = int(recorded["splits_per_angle_axis"])
    regenerated = generate_certificate(splits)
    regenerated_text = render_certificate(regenerated)
    if recorded_text != regenerated_text:
        raise AssertionError(f"certificate replay differs from {path}")
    if regenerated["status"] != "certified":
        raise AssertionError("certificate does not prove both exclusion claims")
    return ReplaySummary(
        pairs=len(regenerated["statement"]["incompatible_adjacent_pairs"]),
        boxes=int(regenerated["total_pair_boxes"]),
        maximum_axis_gap=float(
            regenerated["maximum_adjacent_axis_gap_upper_bound"]
        ),
        same_tube_length_reserve=float(
            regenerated["geometry_checks"]["same_tube_two_minus_d_lower"]
        ),
        sha256=certificate_sha256(regenerated_text),
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", type=Path, default=DEFAULT_CERTIFICATE)
    parser.add_argument(
        "--write-certificate",
        action="store_true",
        help="regenerate and write --certificate instead of replaying it",
    )
    parser.add_argument("--splits", type=int, default=DEFAULT_SPLITS)
    args = parser.parse_args()

    if args.write_certificate:
        text = render_certificate(generate_certificate(args.splits))
        args.certificate.parent.mkdir(parents=True, exist_ok=True)
        args.certificate.write_text(text, encoding="utf-8", newline="\n")
        print(f"wrote {args.certificate} sha256={certificate_sha256(text)}")
        return

    summary = replay_certificate(args.certificate)
    print(
        "deformed Green same/adjacent threading certificate: PASS "
        f"pairs={summary.pairs} boxes={summary.boxes} "
        f"maximum_gap={summary.maximum_axis_gap:.12g} "
        f"same_tube_reserve={summary.same_tube_length_reserve:.12g} "
        f"sha256={summary.sha256}"
    )


if __name__ == "__main__":
    main()
