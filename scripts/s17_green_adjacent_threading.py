#!/usr/bin/env python3
"""Replay the Green adjacent-defect threading certificate.

Each Green defect edge is the short diagonal of a unit rhombus.  Threading
that diagonal through opposite sides of a Green-empty unit square gives an
exact two-coordinate centre chart.  For two adjacent defects, the four
separating-axis gaps then depend only on ``sin(beta_0)`` and
``sin(beta_1)``.  This module proves all four gaps negative on a uniform
eight-by-eight interval cover.

The centre chart's second coordinate has a central and a far branch.  The far
branch is excluded because threading puts some point of the defect diagonal
inside the square, so its centre offset is at most
``1/2 + d*abs(sin(beta))/2``.  The far branch starts at
``1/2 + D*cos(beta)/2``, and ``d*abs(sin(beta)) < D*cos(beta)`` throughout
the chart.  Here ``d`` and ``D`` are the short and long rhombus diagonals.

The replay treats ``L0,L1`` directly.  The upper pair ``L1,L2`` is its image
under the glide reflection ``(x,y) -> (u+1-x,y+t)``: reflection in a vertical
line followed by translation in the y-direction.  The two right-chain pairs
are x-translates of the corresponding left-chain pairs.  The exact inequality
``d^2 < 2`` gives ``D > d`` and is checked before replay.

This is a document-proof certificate, not an atlas bound source.  Arithmetic
uses outward-rounded binary64 intervals.  Every square-root endpoint is
checked by exact rational squaring, so correctness does not rely on libm
returning a correctly rounded square root.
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


KIND = "s17_green_adjacent_threading_v1"
DEFAULT_SPLITS = 8
ROOT = Path(__file__).resolve().parents[1]
DEFAULT_CERTIFICATE = (
    ROOT / "doc" / "certificates" / "s17-green-adjacent-threading.cert.json"
)
AXIS_NAMES = ("n0", "s0", "n1", "s1")
INCOMPATIBLE_PAIRS = (
    ("L0", "L1"),
    ("L1", "L2"),
    ("R0", "R1"),
    ("R1", "R2"),
)


def down(value: float) -> float:
    """Round one representable step toward negative infinity."""

    return math.nextafter(value, -math.inf)


def up(value: float) -> float:
    """Round one representable step toward positive infinity."""

    return math.nextafter(value, math.inf)


def exact_float(value: float) -> Fraction:
    """Return the exact rational represented by one binary64 value."""

    return Fraction(*value.as_integer_ratio())


@dataclass(frozen=True)
class Interval:
    """A closed outward-rounded binary64 interval."""

    lo: float
    hi: float

    @staticmethod
    def point(value: float) -> Interval:
        return Interval(down(value), up(value))

    def __add__(self, other: Interval | float) -> Interval:
        other = as_interval(other)
        return Interval(down(self.lo + other.lo), up(self.hi + other.hi))

    __radd__ = __add__

    def __neg__(self) -> Interval:
        return Interval(down(-self.hi), up(-self.lo))

    def __sub__(self, other: Interval | float) -> Interval:
        return self + (-as_interval(other))

    def __rsub__(self, other: Interval | float) -> Interval:
        return as_interval(other) - self

    def __mul__(self, other: Interval | float) -> Interval:
        other = as_interval(other)
        values = (
            self.lo * other.lo,
            self.lo * other.hi,
            self.hi * other.lo,
            self.hi * other.hi,
        )
        return Interval(down(min(values)), up(max(values)))

    __rmul__ = __mul__

    def reciprocal(self) -> Interval:
        if self.lo <= 0.0 <= self.hi:
            raise ZeroDivisionError(self)
        return Interval(down(1.0 / self.hi), up(1.0 / self.lo))

    def __truediv__(self, other: Interval | float) -> Interval:
        return self * as_interval(other).reciprocal()

    def __rtruediv__(self, other: Interval | float) -> Interval:
        return as_interval(other) * self.reciprocal()

    def abs(self) -> Interval:
        if self.lo >= 0.0:
            return self
        if self.hi <= 0.0:
            return -self
        return Interval(0.0, up(max(-self.lo, self.hi)))

    def as_json(self) -> list[float]:
        return [self.lo, self.hi]


def as_interval(value: Interval | float) -> Interval:
    return value if isinstance(value, Interval) else Interval.point(float(value))


def square_interval(value: Interval) -> Interval:
    """Enclose ``x^2`` without the dependency loss of ``value * value``."""

    endpoint_squares = (value.lo * value.lo, value.hi * value.hi)
    low = 0.0 if value.lo <= 0.0 <= value.hi else min(endpoint_squares)
    return Interval(down(low), up(max(endpoint_squares)))


def sqrt_interval(value: Interval) -> Interval:
    """Enclose a square root and verify both endpoints by exact squaring."""

    if value.lo < 0.0:
        raise ValueError(value)
    low = math.sqrt(value.lo)
    high = math.sqrt(value.hi)
    while exact_float(low) ** 2 > exact_float(value.lo):
        low = down(low)
    while exact_float(high) ** 2 < exact_float(value.hi):
        high = up(high)
    result = Interval(down(low), up(high))
    if exact_float(result.lo) ** 2 > exact_float(value.lo):
        raise ArithmeticError("lower square-root endpoint is not outward")
    if exact_float(result.hi) ** 2 < exact_float(value.hi):
        raise ArithmeticError("upper square-root endpoint is not outward")
    return result


def dot(
    first: tuple[Interval, Interval], second: tuple[Interval, Interval]
) -> Interval:
    return first[0] * second[0] + first[1] * second[1]


_root_two = math.sqrt(2.0)
_root_two_low = down(_root_two)
_root_two_high = up(_root_two)
if not exact_float(_root_two_low) ** 2 < 2 < exact_float(_root_two_high) ** 2:
    raise ArithmeticError("failed to construct a rationally checked sqrt(2) interval")

SQRT2 = Interval(_root_two_low, _root_two_high)
ROW_STEP = (12.0 + 2.0 * SQRT2) / 17.0
SHEAR = 4.0 * ROW_STEP - 3.0
HORIZONTAL_STEP = 1.0 - SHEAR
DEFECT_SQUARED_LENGTH = HORIZONTAL_STEP * HORIZONTAL_STEP + ROW_STEP * ROW_STEP
DEFECT_LENGTH = sqrt_interval(DEFECT_SQUARED_LENGTH)
LONG_DIAGONAL = sqrt_interval(4.0 - DEFECT_SQUARED_LENGTH)
SIN_BETA_MAX = sqrt_interval(DEFECT_SQUARED_LENGTH - 1.0) / DEFECT_LENGTH
SIN_BETA_MAX_EXACT_FORM = (2.0 - SQRT2) / 4.0


@dataclass(frozen=True)
class GeometryChecks:
    """Uniform interval checks used to justify the threaded-square chart."""

    normal_vertex_offset: Interval
    threaded_far_offset: Interval
    far_branch_start: Interval


def validate_geometry() -> GeometryChecks:
    """Check the exact rhombus and far-centre-branch prerequisites."""

    if DEFECT_SQUARED_LENGTH.hi >= 2.0:
        raise ArithmeticError("the replay did not prove d^2 < 2")
    if LONG_DIAGONAL.lo <= DEFECT_LENGTH.hi:
        raise ArithmeticError("the replay did not prove D > d")
    if not (
        SIN_BETA_MAX.lo <= SIN_BETA_MAX_EXACT_FORM.lo
        and SIN_BETA_MAX_EXACT_FORM.hi <= SIN_BETA_MAX.hi
    ):
        raise ArithmeticError("sin(beta) bound missed its exact radical form")

    # The two non-threaded rhombus vertices have normal coordinate
    # D*sin(beta)/2, while the square centre has normal offset at most
    # (d*cos(beta)-1)/2 <= (d-1)/2.  The following strict bound puts both
    # vertices between the square's normal faces.
    normal_vertex_offset = (LONG_DIAGONAL * SIN_BETA_MAX + DEFECT_LENGTH - 1.0) * 0.5
    if normal_vertex_offset.hi >= 0.5:
        raise ArithmeticError("non-threaded rhombus vertex can leave a normal face")

    # Threading gives |centre side-offset| <= 1/2+d|sin(beta)|/2.
    # The discarded far branch begins at 1/2+D*cos(beta)/2.  Since
    # cos(beta) >= 1/d, these two interval bounds prove a strict gap.
    threaded_far_offset = 0.5 + DEFECT_LENGTH * SIN_BETA_MAX * 0.5
    far_branch_start = 0.5 + LONG_DIAGONAL / DEFECT_LENGTH * 0.5
    if threaded_far_offset.hi >= far_branch_start.lo:
        raise ArithmeticError("threaded centre can reach the far side-offset branch")

    return GeometryChecks(
        normal_vertex_offset=normal_vertex_offset,
        threaded_far_offset=threaded_far_offset,
        far_branch_start=far_branch_start,
    )


def square_axes(
    kind: int, sine: Interval
) -> tuple[
    tuple[Interval, Interval],
    tuple[Interval, Interval],
    Interval,
    Interval,
]:
    """Return the two axes and centre-coordinate bounds for one defect."""

    cosine = sqrt_interval(1.0 - square_interval(sine))
    if kind == 0:
        edge = (
            HORIZONTAL_STEP / DEFECT_LENGTH,
            ROW_STEP / DEFECT_LENGTH,
        )
        transverse = (
            -ROW_STEP / DEFECT_LENGTH,
            HORIZONTAL_STEP / DEFECT_LENGTH,
        )
    elif kind == 1:
        edge = (
            -HORIZONTAL_STEP / DEFECT_LENGTH,
            ROW_STEP / DEFECT_LENGTH,
        )
        transverse = (
            -ROW_STEP / DEFECT_LENGTH,
            -HORIZONTAL_STEP / DEFECT_LENGTH,
        )
    else:
        raise ValueError(f"unknown defect kind {kind}")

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
    # Both exact bounds are nonnegative.  Removing only a negative rounding
    # tail preserves the exact range and makes later products tighter.
    return (
        normal,
        side,
        Interval(0.0, normal_bound.hi),
        Interval(0.0, side_bound.hi),
    )


def axis_gap(
    sine0: Interval,
    sine1: Interval,
    owner: int,
    side_axis: bool,
) -> Interval:
    """Upper-bound one SAT gap over a two-parameter interval box."""

    n0, s0, x0, y0 = square_axes(0, sine0)
    n1, s1, x1, y1 = square_axes(1, sine1)
    axis = (s0 if side_axis else n0) if owner == 0 else (s1 if side_axis else n1)
    own_bound = (y0 if side_axis else x0) if owner == 0 else (y1 if side_axis else x1)
    if owner == 0:
        other_n, other_s, other_x, other_y = n1, s1, x1, y1
    elif owner == 1:
        other_n, other_s, other_x, other_y = n0, s0, x0, y0
    else:
        raise ValueError(f"unknown axis owner {owner}")

    base_projection = (ROW_STEP * axis[1]).abs()
    normal_projection = dot(other_n, axis).abs()
    side_projection = dot(other_s, axis).abs()
    # The same projections occur in the centre bound and support radius.
    # Grouping them before interval evaluation avoids dependency loss.
    return (
        base_projection
        + own_bound
        - 0.5
        + (other_x - 0.5) * normal_projection
        + (other_y - 0.5) * side_projection
    )


def uniform_edges(bound: float, splits: int) -> tuple[float, ...]:
    if splits <= 0:
        raise ValueError("splits must be positive")
    interior = tuple(
        -bound + 2.0 * bound * index / splits for index in range(1, splits)
    )
    return (-bound, *interior, bound)


def compute_axis_bounds(splits: int) -> dict[str, dict[str, Any]]:
    """Evaluate all four SAT gaps on the fixed uniform interval cover."""

    bound = SIN_BETA_MAX.hi
    edges = uniform_edges(bound, splits)
    worst = [-math.inf] * 4
    worst_box: list[list[float] | None] = [None] * 4
    axis_specs = ((0, False), (0, True), (1, False), (1, True))
    for first in range(splits):
        lo0, hi0 = edges[first], edges[first + 1]
        sine0 = Interval(down(lo0), up(hi0))
        for second in range(splits):
            lo1, hi1 = edges[second], edges[second + 1]
            sine1 = Interval(down(lo1), up(hi1))
            for axis_index, (owner, side_axis) in enumerate(axis_specs):
                upper = axis_gap(sine0, sine1, owner, side_axis).hi
                if upper > worst[axis_index]:
                    worst[axis_index] = upper
                    worst_box[axis_index] = [lo0, hi0, lo1, hi1]
    return {
        name: {"upper": value, "box": box}
        for name, value, box in zip(AXIS_NAMES, worst, worst_box, strict=True)
    }


def generate_certificate(splits: int = DEFAULT_SPLITS) -> dict[str, Any]:
    """Regenerate the deterministic adjacent-threading certificate."""

    geometry = validate_geometry()
    axis_bounds = compute_axis_bounds(splits)
    maximum_gap = max(float(row["upper"]) for row in axis_bounds.values())
    return {
        "kind": KIND,
        "status": "certified" if maximum_gap < 0.0 else "unresolved",
        "statement": {
            "incompatible_pairs": [list(pair) for pair in INCOMPATIBLE_PAIRS],
            "lower_pair": ["L0", "L1"],
            "upper_pair_isometry": "glide_reflection_(x,y)->(u+1-x,y+t)",
            "right_pair_isometry": "x_translation",
        },
        "parameter": "sin_beta",
        "splits_per_axis": splits,
        "box_count": splits * splits,
        "constants": {
            "row_step": ROW_STEP.as_json(),
            "defect_squared_length": DEFECT_SQUARED_LENGTH.as_json(),
            "defect_length": DEFECT_LENGTH.as_json(),
            "long_diagonal": LONG_DIAGONAL.as_json(),
            "sin_beta_max": [-SIN_BETA_MAX.hi, SIN_BETA_MAX.hi],
        },
        "geometry_checks": {
            "normal_vertex_offset_upper": geometry.normal_vertex_offset.hi,
            "threaded_far_offset_upper": geometry.threaded_far_offset.hi,
            "far_branch_start_lower": geometry.far_branch_start.lo,
        },
        "axis_gap_upper_bounds": axis_bounds,
        "maximum_axis_gap_upper_bound": maximum_gap,
    }


def render_certificate(certificate: dict[str, Any]) -> str:
    """Serialize a certificate canonically for byte-for-byte replay."""

    return json.dumps(certificate, indent=2, sort_keys=True) + "\n"


def certificate_sha256(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


@dataclass(frozen=True)
class ReplaySummary:
    splits: int
    boxes: int
    maximum_axis_gap: float
    sha256: str


def replay_certificate(path: Path = DEFAULT_CERTIFICATE) -> ReplaySummary:
    """Regenerate and compare one committed certificate byte for byte."""

    recorded_text = path.read_text(encoding="utf-8")
    recorded = json.loads(recorded_text)
    if recorded.get("kind") != KIND:
        raise AssertionError(f"unexpected certificate kind in {path}")
    splits = int(recorded["splits_per_axis"])
    regenerated = generate_certificate(splits)
    regenerated_text = render_certificate(regenerated)
    if recorded_text != regenerated_text:
        raise AssertionError(f"certificate replay differs from {path}")
    maximum_gap = float(regenerated["maximum_axis_gap_upper_bound"])
    if regenerated["status"] != "certified" or maximum_gap >= 0.0:
        raise AssertionError("certificate does not prove strict overlap")
    return ReplaySummary(
        splits=splits,
        boxes=int(regenerated["box_count"]),
        maximum_axis_gap=maximum_gap,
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
        "Green adjacent-threading certificate: PASS "
        f"boxes={summary.boxes} maximum_gap={summary.maximum_axis_gap:.12g} "
        f"sha256={summary.sha256}"
    )


if __name__ == "__main__":
    main()
