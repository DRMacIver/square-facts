#!/usr/bin/env python3
"""Scan scalar necessary conditions for threshold jump shelves.

This is an exploratory companion to the threshold-continuity chapter.  It
samples possible pairs ``(a, c)``, where ``c`` is the left limit of
``T_k`` at a hypothetical jump, and rejects points that violate the scalar
obstructions proved in the book:

* exact strip ranges;
* the diagonal position forced by the symmetric shelf;
* the center-distance height lower bound in strips of width below one;
* ordered small-block lower bounds from the exact thresholds for ``k <= 3``;
* the middle-line chord strip lower bound;
* the endpoint-line chord strip lower bound;
* the need for some threshold height ``b < c`` not already removed by the
  pointwise center-bound, grid-capacity, rotated-lattice excess, and exact
  sampled-coset criteria;
* integer-grid, rotated-lattice, and exact sampled-coset lower-left capacity;
* diagonal-chain, alternating-chain, odd two-column, tiled corner-center,
  half-tiled corner-center, and rectangular sheared-grid construction
  envelopes.
* bounded alternating-axis zigzag construction envelopes, in either rectangle
  orientation.
* exact global thresholds for ``k <= 3`` and proved construction bounds for
  four centers inside recursive filters;
* catalogued finite layered-row construction points.
* optional generated bounded layered-row construction points.
* optional read-only persisted atlas lower points.
* recursive stacked-boundary rows, with an optional sampled separated-sum
  filter.
* survivor profiles by side band, diagonal side, and floor box.
* nearest minimal-count tiled and half-tiled corner-center profiles for
  surviving samples.
* nearest scalar-envelope profiles for surviving samples.

The script is deliberately not an atlas source step.  It does not import
witnesses, update CSVs, certify bounds, or participate in atlas closure.
Surviving sampled points are not candidate jumps; they are only places where
the current scalar obstructions do not yet explain continuity.
"""

from __future__ import annotations

import argparse
import csv
import itertools
import math
import random
from collections import Counter
from collections.abc import Callable, Iterable
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path


TAU = (math.sqrt(2.0) - 1.0) / 2.0
WIDE_STRIP_START = 1.0 / math.sqrt(2.0)
XI = (4.0 * math.sqrt(2.0) - 2.0 * math.sqrt(3.0)) / 5.0
ETA = 2.0 * math.sqrt(2.0) - 2.0 * XI


@dataclass(frozen=True)
class ShelfPoint:
    a: float
    c: float


@dataclass(frozen=True)
class ConstructionPoint:
    width: float
    height: float
    count: int
    source: str


@dataclass(frozen=True)
class LatticeVector:
    p: int
    q: int
    d: int


@dataclass(frozen=True)
class AtlasLowerPrefix:
    scale: int
    max_i: int
    max_j: int
    prefix: list[list[int]]


def explicit_construction_points() -> list[ConstructionPoint]:
    """Catalogued finite lower-bound points from lattice_constructions.tex."""

    root2 = math.sqrt(2.0)
    root5 = math.sqrt(5.0)
    points = [
        ConstructionPoint(4.0 / root5, root5, 7, "seven-square-layered-rows"),
        ConstructionPoint(5.0 / (2.0 * root2), 5.0 / (2.0 * root2), 6, "small-45-layered-square"),
        ConstructionPoint(7.0 / (2.0 * root2), 7.0 / (2.0 * root2), 10, "small-45-layered-square"),
        ConstructionPoint(11.0 / (2.0 * root2), 11.0 / (2.0 * root2), 21, "small-45-layered-square"),
        ConstructionPoint(13.0 / (2.0 * root2), 13.0 / (2.0 * root2), 28, "small-45-layered-square"),
        ConstructionPoint(6.0 / math.sqrt(10.0), 20.0 / (3.0 * math.sqrt(10.0)), 7, "rational-offset-layered-rows"),
        ConstructionPoint(10.0 / math.sqrt(29.0), 58.0 / (5.0 * math.sqrt(29.0)), 7, "rational-offset-layered-rows"),
        ConstructionPoint(6.0 / math.sqrt(13.0), 26.0 / (3.0 * math.sqrt(13.0)), 7, "rational-offset-layered-rows"),
        ConstructionPoint(10.0 / math.sqrt(34.0), 68.0 / (5.0 * math.sqrt(34.0)), 7, "rational-offset-layered-rows"),
        ConstructionPoint(10.0 / math.sqrt(26.0), 57.0 / (5.0 * math.sqrt(26.0)), 8, "rational-offset-layered-rows"),
        ConstructionPoint(8.0 / math.sqrt(17.0), 19.0 / (2.0 * math.sqrt(17.0)), 8, "rational-offset-layered-rows"),
        ConstructionPoint(6.0 / math.sqrt(10.0), math.sqrt(10.0), 10, "rational-offset-layered-rows"),
        ConstructionPoint(10.0 / math.sqrt(29.0), 87.0 / (5.0 * math.sqrt(29.0)), 10, "rational-offset-layered-rows"),
        ConstructionPoint(4.0 / root5, 15.0 / (2.0 * root5), 10, "rational-offset-layered-rows"),
        ConstructionPoint(10.0 / math.sqrt(34.0), 102.0 / (5.0 * math.sqrt(34.0)), 10, "rational-offset-layered-rows"),
        ConstructionPoint(6.0 / math.sqrt(13.0), math.sqrt(13.0), 10, "rational-offset-layered-rows"),
        ConstructionPoint(10.0 / math.sqrt(41.0), 123.0 / (5.0 * math.sqrt(41.0)), 10, "rational-offset-layered-rows"),
        ConstructionPoint(8.0 / 5.0, 15.0 / 4.0, 10, "rational-offset-layered-rows"),
        ConstructionPoint(6.0 / root5, 13.0 / (2.0 * root5), 12, "rational-offset-layered-rows"),
        ConstructionPoint(15.0 / math.sqrt(29.0), 77.0 / (5.0 * math.sqrt(29.0)), 12, "rational-offset-layered-rows"),
        ConstructionPoint(79.0 / (16.0 * root2), 41.0 / (8.0 * root2), 17, "rational-offset-layered-rows"),
    ]
    return points


def pareto_construction_points(
    points: Iterable[ConstructionPoint],
    tolerance: float,
) -> list[ConstructionPoint]:
    deduped: dict[tuple[int, int, int], ConstructionPoint] = {}
    for point in points:
        width = min(point.width, point.height)
        height = max(point.width, point.height)
        key = (point.count, round(width, 12), round(height, 12))
        deduped.setdefault(
            key, ConstructionPoint(width, height, point.count, point.source)
        )

    by_count: dict[int, list[ConstructionPoint]] = {}
    for point in deduped.values():
        by_count.setdefault(point.count, []).append(point)

    frontier: list[ConstructionPoint] = []
    for count, count_points in by_count.items():
        best_height = math.inf
        for point in sorted(count_points, key=lambda item: (item.width, item.height)):
            if point.height < best_height - tolerance:
                frontier.append(point)
                best_height = point.height
    return frontier


def centered_offsets(lengths: tuple[int, ...]) -> tuple[float, ...]:
    return tuple(-(length - 1) / 2.0 for length in lengths)


def sampled_offsets(
    lengths: tuple[int, ...], denominator: int
) -> Iterable[tuple[float, ...]]:
    if denominator <= 0 or len(lengths) == 1:
        yield centered_offsets(lengths)
        return

    values = [index / denominator for index in range(1 - denominator, denominator)]
    for tail in itertools.product(values, repeat=len(lengths) - 1):
        yield (0.0, *tail)


def all_row_lengths(
    rows: int, max_row_length: int, max_count: int
) -> Iterable[tuple[int, ...]]:
    lengths = [1] * rows

    def backtrack(index: int, total: int) -> Iterable[tuple[int, ...]]:
        if index == rows:
            if total <= max_count:
                yield tuple(lengths)
            return
        remaining = rows - index - 1
        limit = min(max_row_length, max_count - total - remaining)
        for length in range(1, limit + 1):
            lengths[index] = length
            yield from backtrack(index + 1, total + length)

    yield from backtrack(0, 0)


def profile_dimensions(
    lengths: tuple[int, ...],
    offsets: tuple[float, ...],
    angle: float,
) -> tuple[float, float]:
    cosine = math.cos(angle)
    sine = math.sin(angle)
    points: list[tuple[float, float]] = []
    for row, (length, offset) in enumerate(zip(lengths, offsets, strict=True)):
        for column in range(length):
            x_square_axis = offset + column
            y_square_axis = float(row)
            points.append(
                (
                    x_square_axis * cosine - y_square_axis * sine,
                    x_square_axis * sine + y_square_axis * cosine,
                )
            )
    xs = [point[0] for point in points]
    ys = [point[1] for point in points]
    return max(xs) - min(xs), max(ys) - min(ys)


def generated_layered_row_points(
    max_count: int,
    max_rows: int,
    max_row_length: int,
    angle_samples: int,
    offset_denominator: int,
) -> list[ConstructionPoint]:
    if max_count <= 0 or max_rows <= 0 or max_row_length <= 0 or angle_samples <= 0:
        return []

    points: list[ConstructionPoint] = []
    seen: set[tuple[int, int, int]] = set()
    for rows in range(1, max_rows + 1):
        for lengths in all_row_lengths(rows, max_row_length, max_count):
            count = sum(lengths)
            if count < 2:
                continue
            for offsets in sampled_offsets(lengths, offset_denominator):
                for index in range(angle_samples + 1):
                    angle = (math.pi / 2.0) * index / angle_samples
                    width, height = profile_dimensions(lengths, offsets, angle)
                    if width > height:
                        width, height = height, width
                    key = (count, round(width, 12), round(height, 12))
                    if key in seen:
                        continue
                    seen.add(key)
                    points.append(
                        ConstructionPoint(
                            width,
                            height,
                            count,
                            "generated-layered-rows",
                        )
                    )
    return pareto_construction_points(points, 1e-12)


def lattice_vectors(max_d: int) -> list[LatticeVector]:
    limit = math.isqrt(max_d) + 1
    vectors: list[LatticeVector] = []
    for p in range(0, limit + 1):
        for q in range(0, limit + 1):
            d = p * p + q * q
            if d == 0 or d > max_d:
                continue
            vectors.append(LatticeVector(p, q, d))
    return vectors


def represented_square_sums(max_d: int) -> list[int]:
    limit = math.isqrt(max_d) + 1
    values: set[int] = set()
    for p in range(-limit, limit + 1):
        for q in range(-limit, limit + 1):
            d = p * p + q * q
            if 0 < d <= max_d:
                values.add(d)
    return sorted(values)


def read_atlas_lower_prefix(path: Path, scale: int) -> AtlasLowerPrefix:
    """Read persisted atlas lower bounds into a lower-left prefix maximum."""

    if scale <= 0:
        raise ValueError("atlas scale must be positive")

    rows: list[tuple[int, int, int]] = []
    with path.open(newline="") as handle:
        for raw in csv.DictReader(handle):
            a_index = int(raw["a_index"])
            b_index = int(raw["b_index"])
            lower = int(raw["lower"])
            rows.append((a_index, b_index, lower))

    if not rows:
        return AtlasLowerPrefix(scale, -1, -1, [])

    max_i = max(row[0] for row in rows)
    max_j = max(row[1] for row in rows)
    lower = [[0] * (max_j + 1) for _ in range(max_i + 1)]
    for a_index, b_index, value in rows:
        lower[a_index][b_index] = max(lower[a_index][b_index], value)

    prefix = [[0] * (max_j + 1) for _ in range(max_i + 1)]
    for i in range(max_i + 1):
        row_max = 0
        previous = prefix[i - 1] if i > 0 else None
        for j in range(max_j + 1):
            row_max = max(row_max, lower[i][j])
            prefix[i][j] = max(row_max, previous[j] if previous is not None else 0)

    return AtlasLowerPrefix(scale, max_i, max_j, prefix)


def strict_atlas_index(
    side: float, scale: int, max_index: int, tolerance: float
) -> int:
    return min(max_index, math.floor((side - tolerance) * scale))


def violates_atlas_lower_point(
    a: float,
    c: float,
    k: int,
    atlas_lower_prefix: AtlasLowerPrefix | None,
    tolerance: float,
) -> bool:
    if atlas_lower_prefix is None or atlas_lower_prefix.max_i < 0:
        return False

    a_index = strict_atlas_index(
        a, atlas_lower_prefix.scale, atlas_lower_prefix.max_i, tolerance
    )
    c_index = strict_atlas_index(
        c, atlas_lower_prefix.scale, atlas_lower_prefix.max_j, tolerance
    )
    if a_index < 0 or c_index < 0:
        return False

    return atlas_lower_prefix.prefix[a_index][c_index] >= k


def in_fixed_side_exact_range(a: float, tolerance: float) -> bool:
    return a <= TAU + tolerance or (
        WIDE_STRIP_START - tolerance <= a <= 1.0 + tolerance
    )


def possible_shelf_height_interval(
    c: float, tolerance: float
) -> tuple[float, float] | None:
    """Return the possible range for b, given the exact-strip shelf exclusion."""

    if c <= TAU + tolerance:
        return None
    if c <= WIDE_STRIP_START + tolerance:
        return (TAU, c)
    if c <= 1.0 + tolerance:
        return None
    return (1.0, c)


def has_possible_threshold_height(
    a: float,
    c: float,
    k: int,
    square_sums: Iterable[int],
    exact_lattice_vectors: Iterable[LatticeVector],
    tolerance: float,
) -> bool:
    """Check whether some b<c survives the threshold-point no-jump tests."""

    interval = possible_shelf_height_interval(c, tolerance)
    if interval is None:
        return False

    low, high = interval
    if c > a + tolerance:
        low = max(low, a)
    low = max(low, shelf_height_lower_bound(a, k))
    if low >= high - tolerance:
        return False

    square_sums = list(square_sums)
    exact_lattice_vectors = list(exact_lattice_vectors)

    q = math.floor(a)
    alpha = a - q

    # Try each possible value r=floor(b).  The tests are monotone in b on a
    # fixed floor interval, so it is enough to look at the supremum below the
    # right endpoint.
    for r in range(0, max(1, math.ceil(high + tolerance)) + 1):
        if k <= (q + 1) * (r + 1):
            continue

        lower = max(low, float(r), k / (a + 1.0) - 1.0)
        upper = min(high, float(r + 1))
        if lower >= upper - tolerance:
            continue
        if shelf_height_lower_bound(upper, k) > a + tolerance:
            continue

        beta_sup = upper - r
        fractional_excess_sup = (
            alpha * (r + 1) + beta_sup * (q + 1) + alpha * beta_sup
        )
        if fractional_excess_sup < 1.0 - tolerance:
            continue
        probes = pointwise_rotated_lattice_excess_probes(
            a,
            lower,
            upper,
            square_sums,
            tolerance,
        )
        for probe in probes:
            if passes_pointwise_exact_sampled_lattice(
                a,
                probe,
                k,
                exact_lattice_vectors,
                tolerance,
            ):
                return True

    return False


def center_distance_height_lower_bound(width: float, k: int) -> float:
    if k <= 1 or width >= 1.0:
        return 0.0
    return (k - 1) * math.sqrt(max(0.0, 1.0 - width * width))


def middle_line_chord_height_lower_bound(width: float, k: int) -> float:
    if k <= 1 or width >= 1.0:
        return 0.0
    disk_gap = math.sqrt(max(0.0, 1.0 - width * width))
    chord_length = min(1.0, math.sqrt(2.0) - width)
    return disk_gap + (k - 2) * chord_length


def endpoint_chord_height_lower_bound(width: float, k: int) -> float:
    """Conservative lower bound from the endpoint-line chord obstruction."""

    if k <= 2 or width <= 0.0 or width >= 1.0:
        return 0.0

    m = k - 1
    d = math.sqrt(max(0.0, 1.0 - width * width))
    diagonal_top = math.sqrt(max(0.0, m * m - width * width))

    if width <= TAU:
        return diagonal_top

    short_offset_top = min(diagonal_top, m * TAU * d / width)

    full_start = TAU * width / math.sqrt(max(0.0, width * width - TAU * TAU))
    full_top = min(
        diagonal_top,
        m * d / (2.0 * width),
        m * m * d * d / (2.0 * (m - 1) * width),
    )
    if full_start > full_top or full_start > short_offset_top:
        return short_offset_top

    target = 1.0 + (m - 1) * math.sqrt(2.0)

    def chord_expression(height: float) -> float:
        diagonal = math.sqrt(width * width + height * height)
        return diagonal + 2.0 * (m - 1) * width * height / diagonal

    if chord_expression(full_start) >= target:
        return short_offset_top

    if chord_expression(full_top) < target:
        full_certified_top = full_top
    else:
        low = full_start
        high = full_top
        for _ in range(80):
            mid = (low + high) / 2.0
            if chord_expression(mid) < target:
                low = mid
            else:
                high = mid
        full_certified_top = low

    return max(short_offset_top, full_certified_top)


def ordered_small_block_height_lower_bound(width: float, k: int) -> float:
    gaps = k - 1
    if gaps <= 0:
        return 0.0
    # The fourth-center threshold is also known exactly, but its numerical
    # transition evaluator below samples valid constructions and is therefore
    # one-sided in the wrong direction for an obstruction.  Keep this dynamic
    # program on the exact two- and three-center evaluators.
    block_values = [
        small_threshold_construction_bound(block_gaps + 1, width) or 0.0
        for block_gaps in range(1, 3)
    ]
    best = [0.0] * (gaps + 1)
    for index in range(1, gaps + 1):
        best[index] = max(
            best[index - block_gaps] + block_values[block_gaps - 1]
            for block_gaps in range(1, min(2, index) + 1)
        )
    return best[gaps]


def shelf_height_lower_bound(width: float, k: int) -> float:
    return max(
        center_distance_height_lower_bound(width, k),
        middle_line_chord_height_lower_bound(width, k),
        endpoint_chord_height_lower_bound(width, k),
        ordered_small_block_height_lower_bound(width, k),
    )


def violates_rotated_lattice(
    a: float, c: float, k: int, square_sums: Iterable[int], tolerance: float
) -> bool:
    for d in square_sums:
        root = math.sqrt(d)
        if (
            math.ceil(a * root - tolerance)
            * math.ceil(c * root - tolerance)
            > d * (k - 1)
        ):
            return True
    return False


def pointwise_rotated_lattice_excess_probes(
    a: float,
    lower: float,
    upper: float,
    square_sums: Iterable[int],
    tolerance: float,
) -> Iterable[float]:
    """Yield probe heights in (lower, upper) passing the pointwise excess test."""

    if lower >= upper - tolerance:
        return

    breakpoints = {lower, upper}
    for d in square_sums:
        root = math.sqrt(d)
        first = max(0, math.floor(lower * root - tolerance))
        last = max(first, math.ceil(upper * root + tolerance))
        for value in range(first, last + 1):
            breakpoint = value / root
            if lower + tolerance < breakpoint < upper - tolerance:
                breakpoints.add(breakpoint)

    ordered = sorted(breakpoints)
    for lo, hi in zip(ordered, ordered[1:]):
        if lo >= hi - tolerance:
            continue
        probe = math.nextafter(hi, lo)
        if probe <= lo:
            probe = (lo + hi) / 2.0

        lhs = (a + 1.0) * (probe + 1.0)
        passes = True
        for d in square_sums:
            root = math.sqrt(d)
            horizontal = math.ceil(a * root - tolerance)
            vertical = math.floor(probe * root - tolerance) + 1
            required = 1 + math.ceil((horizontal * vertical) / d - tolerance)
            if lhs + tolerance < required:
                passes = False
                break
        if passes:
            yield probe


@lru_cache(maxsize=None)
def max_sampled_coset_count(p: int, q: int, m: int, n: int) -> int:
    d = p * p + q * q
    counts: Counter[tuple[int, int]] = Counter()
    for x in range(m + 1):
        for y in range(n + 1):
            # A difference lies in L_w exactly when both coordinates of
            # A^{-1}(x,y) have numerator divisible by d.
            key = ((p * x + q * y) % d, (-q * x + p * y) % d)
            counts[key] += 1
    return max(counts.values(), default=0)


def passes_pointwise_exact_sampled_lattice(
    a: float,
    b: float,
    k: int,
    vectors: Iterable[LatticeVector],
    tolerance: float,
) -> bool:
    for vector in vectors:
        root = math.sqrt(vector.d)
        m = math.ceil(a * root - tolerance) - 1
        n = math.floor(b * root - tolerance)
        if m < 0 or n < 0:
            continue
        if max_sampled_coset_count(vector.p, vector.q, m, n) >= k:
            return False
    return True


def violates_exact_sampled_lattice(
    a: float,
    c: float,
    k: int,
    vectors: Iterable[LatticeVector],
    tolerance: float,
) -> bool:
    for vector in vectors:
        root = math.sqrt(vector.d)
        m = math.ceil(a * root - tolerance) - 1
        n = math.ceil(c * root - tolerance) - 1
        if m < 0 or n < 0:
            continue
        if max_sampled_coset_count(vector.p, vector.q, m, n) >= k:
            return True
    return False


def tiled_corner_count(m: int, n: int) -> int:
    return (m + 1) * (n + 1) + m * n


def violates_tiled_corner_center(
    a: float, c: float, k: int, tolerance: float
) -> bool:
    limit = math.isqrt(k) + 4
    for m in range(1, limit + 1):
        a_term = (m * m) / (a * a)
        for n in range(1, limit + 1):
            if tiled_corner_count(m, n) < k:
                continue
            if a_term + (n * n) / (c * c) < 1.0 - tolerance:
                return True
    return False


def half_tiled_corner_count(horizontal_steps: int, vertical_steps: int) -> int:
    even_horizontal = horizontal_steps // 2 + 1
    odd_horizontal = (horizontal_steps + 1) // 2
    even_vertical = vertical_steps // 2 + 1
    odd_vertical = (vertical_steps + 1) // 2
    return even_horizontal * even_vertical + odd_horizontal * odd_vertical


def violates_half_tiled_corner_center(
    a: float, c: float, k: int, tolerance: float
) -> bool:
    limit = max(1, 2 * k)
    for horizontal_steps in range(1, limit + 1):
        a_term = (horizontal_steps / (2.0 * a)) ** 2
        if a_term >= 1.0 - tolerance:
            continue
        for vertical_steps in range(1, limit + 1):
            if half_tiled_corner_count(horizontal_steps, vertical_steps) < k:
                continue
            if a_term + (vertical_steps / (2.0 * c)) ** 2 < 1.0 - tolerance:
                return True
    return False


def violates_sheared_grid(a: float, c: float, k: int, tolerance: float) -> bool:
    for rows in range(2, k + 2):
        row_span = rows - 1
        for columns in range(2, k + 2):
            if rows * columns < k:
                continue

            column_span = columns - 1
            if c <= row_span + tolerance:
                bound = column_span * row_span / c + math.sqrt(
                    max(0.0, row_span * row_span - c * c)
                )
                if a > bound + tolerance:
                    return True
            elif a > column_span + tolerance:
                return True

            if a <= row_span + tolerance:
                bound = column_span * row_span / a + math.sqrt(
                    max(0.0, row_span * row_span - a * a)
                )
                if c > bound + tolerance:
                    return True
            elif c > column_span + tolerance:
                return True

    return False


def violates_explicit_construction_point(
    a: float,
    c: float,
    k: int,
    construction_points: Iterable[ConstructionPoint],
    tolerance: float,
) -> bool:
    for point in construction_points:
        if point.count < k:
            continue
        if point.width < a - tolerance and point.height < c - tolerance:
            return True
        if point.height < a - tolerance and point.width < c - tolerance:
            return True
    return False


def axis_zigzag_points(
    width: float, gaps: int, p: int, q: int
) -> list[tuple[float, float]] | None:
    root = math.hypot(p, q)
    plus_gap = (root - p * width) / q
    minus_gap = (root - q * width) / p
    if plus_gap < 0.0 or minus_gap < 0.0:
        return None

    points = [(0.0, 0.0)]
    x = 0.0
    y = 0.0
    for step in range(gaps):
        if step % 2 == 0:
            x += width
            y += plus_gap
        else:
            x -= width
            y += minus_gap
        points.append((x, y))
    return points


def axis_zigzag_is_separated(
    points: list[tuple[float, float]],
    p: int,
    q: int,
    tolerance: float,
) -> bool:
    root = math.hypot(p, q)
    for first in range(len(points)):
        x0, y0 = points[first]
        for second in range(first + 1, len(points)):
            x1, y1 = points[second]
            dx = x1 - x0
            dy = y1 - y0
            if (
                abs(p * dx + q * dy) >= root - tolerance
                or abs(-q * dx + p * dy) >= root - tolerance
            ):
                continue
            return False
    return True


def violates_axis_zigzag(
    a: float,
    c: float,
    k: int,
    direction_max: int,
    extra_gaps: int,
    tolerance: float,
) -> bool:
    if direction_max <= 0 or extra_gaps < 0 or k <= 1:
        return False

    width = a - max(1.0e-9, 10.0 * tolerance)
    if width <= 0.0:
        return False

    for gaps in range(k - 1, k + extra_gaps):
        for p in range(1, direction_max + 1):
            for q in range(1, direction_max + 1):
                if math.gcd(p, q) != 1:
                    continue
                points = axis_zigzag_points(width, gaps, p, q)
                if points is None:
                    continue
                if not axis_zigzag_is_separated(points, p, q, 1.0e-10):
                    continue
                y_values = [point[1] for point in points]
                height = max(y_values) - min(y_values)
                if height < c - tolerance:
                    return True

    return False


def violates_axis_zigzag_either_orientation(
    a: float,
    c: float,
    k: int,
    direction_max: int,
    extra_gaps: int,
    tolerance: float,
) -> bool:
    # A construction in the transposed rectangle also obstructs a shelf, by
    # symmetry of N_max.
    return violates_axis_zigzag(
        a, c, k, direction_max, extra_gaps, tolerance
    ) or violates_axis_zigzag(c, a, k, direction_max, extra_gaps, tolerance)


def strip_three_threshold(width: float) -> float:
    if width <= XI:
        return math.sqrt(max(0.0, 4.0 - width * width))
    if width <= WIDE_STRIP_START:
        return 2.0 * math.sqrt(2.0) - 2.0 * width
    return 1.0 / width


def transition_branch_height(width: float, theta: float) -> float:
    cosine = math.cos(theta)
    sine = math.sin(theta)
    return (
        2.0 * (1.0 - width * cosine) / sine
        + (1.0 - width * sine) / cosine
    )


def golden_minimum(
    func: Callable[[float], float], low: float, high: float, iterations: int = 100
) -> float:
    inv_phi = (math.sqrt(5.0) - 1.0) / 2.0
    left = high - inv_phi * (high - low)
    right = low + inv_phi * (high - low)
    f_left = func(left)
    f_right = func(right)
    for _ in range(iterations):
        if f_left <= f_right:
            high = right
            right = left
            f_right = f_left
            left = high - inv_phi * (high - low)
            f_left = func(left)
        else:
            low = left
            left = right
            f_left = f_right
            right = low + inv_phi * (high - low)
            f_right = func(right)
    return min(f_left, f_right)


@lru_cache(maxsize=None)
def transition_four_construction_height(width: float, samples: int = 96) -> float:
    eps = 1e-10
    values = [math.inf]
    for index in range(1, samples):
        theta = (math.pi / 2.0) * index / samples
        values.append(transition_branch_height(width, theta))
    values.append(math.inf)

    best = min(values)
    for index in range(1, samples):
        if values[index] <= values[index - 1] and values[index] <= values[index + 1]:
            low_index = max(1, index - 1)
            high_index = min(samples - 1, index + 1)
            low = max(eps, (math.pi / 2.0) * low_index / samples)
            high = min(math.pi / 2.0 - eps, (math.pi / 2.0) * high_index / samples)
            best = min(
                best,
                golden_minimum(
                    lambda theta: transition_branch_height(width, theta), low, high
                ),
            )
    return best


@lru_cache(maxsize=None)
def strip_four_construction_height(width: float) -> float:
    if width <= TAU:
        return math.sqrt(max(0.0, 9.0 - width * width))
    if width < WIDE_STRIP_START:
        return min(
            math.sqrt(max(0.0, 9.0 - width * width)),
            transition_four_construction_height(width),
        )
    return 1.0 / width + math.sqrt(max(0.0, 1.0 - width * width))


def small_threshold_construction_bound(count: int, width: float) -> float | None:
    """Return exact thresholds through three and a proved four-center upper bound.

    The four-center construction is now known to attain the exact threshold.
    Its numerical transition minimizer is nevertheless evaluated from actual
    sampled configurations, so this function retains its one-sided
    construction-bound contract.
    """
    if count <= 1:
        return 0.0
    if count == 2:
        if width >= 1.0:
            return 0.0
        return math.sqrt(max(0.0, 1.0 - width * width))
    if count == 3:
        if width >= 2.0:
            return 0.0
        if width <= 1.0:
            return strip_three_threshold(width)
        if width <= math.sqrt(2.0):
            return 1.0 / width
        if width <= ETA:
            return math.sqrt(2.0) - width / 2.0
        return math.sqrt(max(0.0, 4.0 - width * width))
    if count == 4:
        if width >= 3.0:
            return 0.0
        if width <= 1.0:
            return strip_four_construction_height(width)

        low = 0.0
        high = 1.0
        for _ in range(80):
            mid = (low + high) / 2.0
            if strip_four_construction_height(mid) > width:
                low = mid
            else:
                high = mid
        return high
    return None


@lru_cache(maxsize=None)
def sheared_grid_upper_bound(width: float, count: int, tolerance: float) -> float:
    best = math.inf
    for rows in range(2, count + 2):
        row_span = rows - 1
        for columns in range(2, count + 2):
            if rows * columns < count:
                continue
            column_span = columns - 1
            if width + tolerance < column_span:
                continue
            if abs(width - column_span) <= tolerance:
                best = min(best, float(row_span))
                continue

            low = 0.0
            high = float(row_span)
            for _ in range(80):
                mid = (low + high) / 2.0
                if mid <= 0.0:
                    low = mid
                    continue
                required_width = (
                    column_span * row_span / mid
                    + math.sqrt(max(0.0, row_span * row_span - mid * mid))
                )
                if required_width > width:
                    low = mid
                else:
                    high = mid
            best = min(best, high)
    return best


@lru_cache(maxsize=None)
def half_tiled_corner_upper_bound(
    width: float, count: int, tolerance: float
) -> float:
    best = math.inf
    limit = max(1, 2 * count)
    for horizontal_steps in range(1, limit + 1):
        horizontal_term = (horizontal_steps / (2.0 * width)) ** 2
        if horizontal_term >= 1.0 - tolerance:
            continue
        denominator = math.sqrt(max(0.0, 1.0 - horizontal_term))
        if denominator <= tolerance:
            continue
        for vertical_steps in range(1, limit + 1):
            if half_tiled_corner_count(horizontal_steps, vertical_steps) < count:
                continue
            best = min(best, vertical_steps / (2.0 * denominator))
    return best


def construction_upper_bound(
    count: int,
    width: float,
    construction_points: Iterable[ConstructionPoint],
    tolerance: float,
) -> float:
    return _construction_upper_bound_cached(
        count, width, tuple(construction_points), tolerance
    )


@lru_cache(maxsize=None)
def _construction_upper_bound_cached(
    count: int,
    width: float,
    construction_points: tuple[ConstructionPoint, ...],
    tolerance: float,
) -> float:
    small_bound = small_threshold_construction_bound(count, width)
    if small_bound is not None:
        return small_bound
    if width >= count - 1 - tolerance:
        return 0.0

    candidates: list[float] = []

    if width <= count - 1 + tolerance:
        candidates.append(math.sqrt(max(0.0, (count - 1) ** 2 - width * width)))

    candidates.append(
        (count - 1) * max(1.0 / math.sqrt(2.0), math.sqrt(2.0) - width)
    )

    if WIDE_STRIP_START - tolerance <= width <= 1.0 + tolerance:
        r = count // 2
        if count % 2 == 1:
            candidates.append(r / width)
        else:
            candidates.append(
                (r - 1) / width + math.sqrt(max(0.0, 1.0 - width * width))
            )
    elif count % 2 == 1 and 0.0 < width <= 1.0 + tolerance:
        candidates.append(((count - 1) // 2) / width)

    limit = math.isqrt(count) + 4
    for m in range(1, limit + 1):
        if width <= m + tolerance:
            continue
        denominator = math.sqrt(max(0.0, 1.0 - (m / width) ** 2))
        if denominator <= tolerance:
            continue
        for n in range(1, limit + 1):
            if (m + 1) * (n + 1) + m * n >= count:
                candidates.append(n / denominator)

    candidates.append(sheared_grid_upper_bound(width, count, tolerance))
    candidates.append(half_tiled_corner_upper_bound(width, count, tolerance))

    for point in construction_points:
        if point.count < count:
            continue
        if point.width <= width + tolerance:
            candidates.append(point.height)
        if point.height <= width + tolerance:
            candidates.append(point.width)

    return min(candidates, default=math.inf)


def violates_recursive_stacked_boundary(
    a: float,
    c: float,
    k: int,
    construction_points: list[ConstructionPoint],
    tolerance: float,
) -> bool:
    eta = TAU
    q = max(1, math.ceil(a - tolerance))
    for rows in range(1, k):
        remaining = k - rows * q
        if remaining <= 0:
            break
        bound = rows + eta + construction_upper_bound(
            remaining, a, construction_points, tolerance
        )
        if c > bound + tolerance:
            return True

    p = max(1, math.ceil(c - tolerance))
    for columns in range(1, k):
        remaining = k - columns * p
        if remaining <= 0:
            break
        bound = columns + eta + construction_upper_bound(
            remaining, c, construction_points, tolerance
        )
        if a > bound + tolerance:
            return True

    return False


def separated_sum_samples(limit: float, samples: int) -> Iterable[tuple[float, float]]:
    if samples <= 0 or limit <= 0.0:
        return
    for i in range(samples):
        u = limit * (i + 0.5) / samples
        remaining = limit - u
        if remaining <= 0.0:
            continue
        for j in range(samples):
            yield u, remaining * (j + 0.5) / samples


def violates_recursive_separated_sum(
    a: float,
    c: float,
    k: int,
    construction_points: list[ConstructionPoint],
    samples: int,
    tolerance: float,
) -> bool:
    width_limit = a - math.sqrt(2.0)
    for ell in range(1, k):
        for u, v in separated_sum_samples(width_limit, samples):
            height = max(
                construction_upper_bound(ell, u, construction_points, tolerance),
                construction_upper_bound(k - ell, v, construction_points, tolerance),
            )
            if height < c - tolerance:
                return True

    height_limit = c - math.sqrt(2.0)
    for ell in range(1, k):
        for s, t in separated_sum_samples(height_limit, samples):
            width = max(
                construction_upper_bound(ell, s, construction_points, tolerance),
                construction_upper_bound(k - ell, t, construction_points, tolerance),
            )
            if width < a - tolerance:
                return True

    return False


def rejection_reason(
    point: ShelfPoint,
    k: int,
    square_sums: list[int],
    exact_lattice_vectors: list[LatticeVector],
    construction_points: list[ConstructionPoint],
    axis_zigzag_direction_max: int,
    axis_zigzag_extra_gaps: int,
    atlas_lower_prefix: AtlasLowerPrefix | None,
    use_recursive_stacked: bool,
    recursive_separated_samples: int,
    tolerance: float,
) -> str:
    a = point.a
    c = point.c

    if k <= 8:
        return "known-continuous-k<=8"
    if in_fixed_side_exact_range(a, tolerance):
        return "fixed-side-exact-strip-range"
    if possible_shelf_height_interval(c, tolerance) is None:
        return "shelf-height-exact-strip-range"
    if c <= endpoint_chord_height_lower_bound(a, k) + tolerance:
        return "endpoint-chord-height-lower-bound"
    if c <= middle_line_chord_height_lower_bound(a, k) + tolerance:
        return "middle-line-chord-height-lower-bound"
    if c <= ordered_small_block_height_lower_bound(a, k) + tolerance:
        return "ordered-small-block-height-lower-bound"
    if c <= center_distance_height_lower_bound(a, k) + tolerance:
        return "center-distance-height-lower-bound"
    if not has_possible_threshold_height(
        a,
        c,
        k,
        square_sums,
        exact_lattice_vectors,
        tolerance,
    ):
        return "no-threshold-b-survives-pointwise-tests"
    if (a + 1.0) * (c + 1.0) <= k + tolerance:
        return "center-bound-below-left-limit"
    if math.ceil(a - tolerance) * math.ceil(c - tolerance) > k - 1:
        return "integer-grid-lower-left"
    if a * a + c * c > (k - 1) * (k - 1) + tolerance:
        return "diagonal-chain-envelope"

    alternating_bound = (k - 1) * max(1.0 / math.sqrt(2.0), math.sqrt(2.0) - a)
    if c > alternating_bound + tolerance:
        return "alternating-chain-envelope"

    if k % 2 == 1 and a <= 1.0 + tolerance:
        if c > ((k - 1) // 2) / a + tolerance:
            return "odd-two-column-envelope"

    if violates_rotated_lattice(a, c, k, square_sums, tolerance):
        return "rotated-lattice-lower-left"
    if violates_exact_sampled_lattice(a, c, k, exact_lattice_vectors, tolerance):
        return "exact-sampled-lattice-lower-left"
    if violates_tiled_corner_center(a, c, k, tolerance):
        return "tiled-corner-center-envelope"
    if violates_half_tiled_corner_center(a, c, k, tolerance):
        return "half-tiled-corner-center-envelope"
    if violates_sheared_grid(a, c, k, tolerance):
        return "rectangular-sheared-grid-envelope"
    if violates_explicit_construction_point(a, c, k, construction_points, tolerance):
        return "explicit-construction-point"
    if violates_axis_zigzag_either_orientation(
        a,
        c,
        k,
        axis_zigzag_direction_max,
        axis_zigzag_extra_gaps,
        tolerance,
    ):
        return "alternating-axis-zigzag-envelope"
    if violates_atlas_lower_point(a, c, k, atlas_lower_prefix, tolerance):
        return "atlas-lower-point"
    if use_recursive_stacked and violates_recursive_stacked_boundary(
        a, c, k, construction_points, tolerance
    ):
        return "recursive-stacked-boundary"
    if recursive_separated_samples > 0 and violates_recursive_separated_sum(
        a, c, k, construction_points, recursive_separated_samples, tolerance
    ):
        return "recursive-separated-sum"

    return "survives"


def band_samples(low: float, high: float, samples: int) -> Iterable[float]:
    if high <= low:
        return
    for index in range(samples):
        yield low + (high - low) * (index + 0.5) / samples


def deterministic_points(k: int, samples: int, max_side: float) -> Iterable[ShelfPoint]:
    side_limit = min(float(k - 1), max_side)
    a_bands = [(TAU, WIDE_STRIP_START)]
    c_bands = [(TAU, WIDE_STRIP_START)]
    if side_limit > 1.0:
        a_bands.append((1.0, side_limit))
        c_bands.append((1.0, side_limit))

    for a_low, a_high in a_bands:
        for c_low, c_high in c_bands:
            for a in band_samples(a_low, a_high, samples):
                for c in band_samples(c_low, c_high, samples):
                    yield ShelfPoint(a, c)


def random_points(
    k: int, count: int, max_side: float, rng: random.Random
) -> Iterable[ShelfPoint]:
    side_limit = min(float(k - 1), max_side)
    a_bands = [(TAU, WIDE_STRIP_START)]
    c_bands = [(TAU, WIDE_STRIP_START)]
    if side_limit > 1.0:
        a_bands.append((1.0, side_limit))
        c_bands.append((1.0, side_limit))

    for _ in range(count):
        a_low, a_high = rng.choice(a_bands)
        c_low, c_high = rng.choice(c_bands)
        yield ShelfPoint(
            rng.uniform(a_low, a_high),
            rng.uniform(c_low, c_high),
        )


def summarize_survivors(survivors: list[ShelfPoint]) -> str:
    if not survivors:
        return ""
    a_values = [point.a for point in survivors]
    c_values = [point.c for point in survivors]
    return (
        f" a=[{min(a_values):.6g},{max(a_values):.6g}]"
        f" c=[{min(c_values):.6g},{max(c_values):.6g}]"
    )


def side_band(value: float, tolerance: float) -> str:
    if value <= TAU + tolerance:
        return "exact-thin"
    if value < WIDE_STRIP_START - tolerance:
        return "thin-transition"
    if value <= 1.0 + tolerance:
        return "exact-wide"
    return "broad"


def survivor_profile(point: ShelfPoint, tolerance: float) -> str:
    if point.a + tolerance < point.c:
        diagonal_side = "a<c"
    elif point.c + tolerance < point.a:
        diagonal_side = "c<a"
    else:
        diagonal_side = "diagonal"
    return (
        f"a={side_band(point.a, tolerance)} "
        f"c={side_band(point.c, tolerance)} "
        f"{diagonal_side} "
        f"floors=({math.floor(point.a)},{math.floor(point.c)})"
    )


def survivor_tiled_profile(point: ShelfPoint, k: int) -> str:
    limit = math.isqrt(k) + 4
    min_count = min(
        tiled_corner_count(m, n)
        for m in range(1, limit + 1)
        for n in range(1, limit + 1)
        if tiled_corner_count(m, n) >= k
    )
    best_margin = -math.inf
    best_pair: tuple[int, int] | None = None
    for m in range(1, limit + 1):
        for n in range(1, limit + 1):
            if tiled_corner_count(m, n) != min_count:
                continue
            margin = 1.0 - (m * m) / (point.a * point.a) - (
                n * n
            ) / (point.c * point.c)
            if best_pair is None or margin > best_margin:
                best_margin = margin
                best_pair = (m, n)
    assert best_pair is not None
    m, n = best_pair
    return f"m={m} n={n} count={min_count}"


def survivor_half_tiled_profile(point: ShelfPoint, k: int) -> str:
    limit = max(1, 2 * k)
    min_count = min(
        half_tiled_corner_count(horizontal_steps, vertical_steps)
        for horizontal_steps in range(1, limit + 1)
        for vertical_steps in range(1, limit + 1)
        if half_tiled_corner_count(horizontal_steps, vertical_steps) >= k
    )
    best_margin = -math.inf
    best_pair: tuple[int, int] | None = None
    for horizontal_steps in range(1, limit + 1):
        for vertical_steps in range(1, limit + 1):
            if half_tiled_corner_count(horizontal_steps, vertical_steps) != min_count:
                continue
            margin = 1.0 - (horizontal_steps / (2.0 * point.a)) ** 2 - (
                vertical_steps / (2.0 * point.c)
            ) ** 2
            if best_pair is None or margin > best_margin:
                best_margin = margin
                best_pair = (horizontal_steps, vertical_steps)
    assert best_pair is not None
    horizontal_steps, vertical_steps = best_pair
    return f"I={horizontal_steps} J={vertical_steps} count={min_count}"


def tiled_corner_deficit(point: ShelfPoint, k: int) -> float:
    limit = math.isqrt(k) + 4
    return min(
        (m * m) / (point.a * point.a) + (n * n) / (point.c * point.c) - 1.0
        for m in range(1, limit + 1)
        for n in range(1, limit + 1)
        if tiled_corner_count(m, n) >= k
    )


def half_tiled_corner_deficit(point: ShelfPoint, k: int) -> float:
    limit = max(1, 2 * k)
    return min(
        (horizontal_steps / (2.0 * point.a)) ** 2
        + (vertical_steps / (2.0 * point.c)) ** 2
        - 1.0
        for horizontal_steps in range(1, limit + 1)
        for vertical_steps in range(1, limit + 1)
        if half_tiled_corner_count(horizontal_steps, vertical_steps) >= k
    )


def survivor_nearest_scalar_envelope_profile(
    point: ShelfPoint, k: int, tolerance: float
) -> str:
    """Return the closest scalar envelope that did not reject this survivor.

    The slacks mix height units and dimensionless ellipse deficits, so this is
    only a prioritization diagnostic.  It is still useful for grouping sampled
    survivors by the proof family whose inequality is closest to becoming
    decisive.
    """

    candidates = [
        (
            "endpoint-height",
            point.c - endpoint_chord_height_lower_bound(point.a, k),
        ),
        (
            "symmetric-endpoint-height",
            point.a - endpoint_chord_height_lower_bound(point.c, k),
        ),
        (
            "diagonal-chain",
            (k - 1) * (k - 1) - point.a * point.a - point.c * point.c,
        ),
        ("tiled-corner-center", tiled_corner_deficit(point, k)),
        ("half-tiled-corner-center", half_tiled_corner_deficit(point, k)),
    ]
    surviving_candidates = [
        (abs(slack), label)
        for label, slack in candidates
        if slack >= -tolerance
    ]
    if not surviving_candidates:
        return "numerical-boundary"
    _, label = min(surviving_candidates)
    return label


def limited_counter_items(
    counter: Counter[str], limit: int
) -> tuple[list[tuple[str, int]], int]:
    items = sorted(counter.items(), key=lambda item: (-item[1], item[0]))
    if limit <= 0 or len(items) <= limit:
        return items, 0
    shown = items[:limit]
    remainder = sum(count for _, count in items[limit:])
    return shown, remainder


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--k-min", type=int, default=5)
    parser.add_argument("--k-max", type=int, default=16)
    parser.add_argument(
        "--samples",
        type=int,
        default=80,
        help="Deterministic midpoint samples per side band.",
    )
    parser.add_argument(
        "--random-samples",
        type=int,
        default=0,
        help="Use this many random points per k instead of the deterministic grid.",
    )
    parser.add_argument("--seed", type=int, default=20260613)
    parser.add_argument(
        "--max-side",
        type=float,
        default=8.0,
        help="Largest a or c value sampled in the broad bands.",
    )
    parser.add_argument(
        "--rotated-d-max",
        type=int,
        default=80,
        help="Check rotated-lattice obstructions for D up to this value.",
    )
    parser.add_argument(
        "--exact-coset-d-max",
        type=int,
        default=40,
        help="Check exact sampled-coset obstructions for vectors with D up to this value; use 0 to disable.",
    )
    parser.add_argument(
        "--max-examples",
        type=int,
        default=4,
        help="Number of surviving sampled points to print for each k.",
    )
    parser.add_argument(
        "--reason-limit",
        type=int,
        default=5,
        help="Number of rejection reasons to print per k; use 0 for all reasons.",
    )
    parser.add_argument(
        "--survivor-profile-limit",
        type=int,
        default=6,
        help=(
            "Number of survivor band/floor profiles to print per k; "
            "use 0 for all profiles."
        ),
    )
    parser.add_argument(
        "--survivor-tiled-profile-limit",
        type=int,
        default=6,
        help=(
            "Number of nearest minimal-count tiled corner-center profiles "
            "to print per k; use 0 for all profiles."
        ),
    )
    parser.add_argument(
        "--survivor-half-tiled-profile-limit",
        type=int,
        default=6,
        help=(
            "Number of nearest minimal-count half-tiled corner-center profiles "
            "to print per k; use 0 for all profiles."
        ),
    )
    parser.add_argument(
        "--survivor-nearest-envelope-limit",
        type=int,
        default=6,
        help=(
            "Number of nearest scalar-envelope survivor profiles to print per "
            "k; use 0 for all profiles."
        ),
    )
    parser.add_argument(
        "--no-recursive-stacked",
        action="store_true",
        help="Disable the recursive stacked-boundary shelf obstruction.",
    )
    parser.add_argument(
        "--recursive-separated-samples",
        type=int,
        default=0,
        help=(
            "Sample this many split points per side for the recursive "
            "separated-sum obstruction; 0 disables the sampled filter."
        ),
    )
    parser.add_argument(
        "--layered-row-max-count",
        type=int,
        default=0,
        help=(
            "Generate bounded layered-row construction points up to this "
            "many centers; 0 disables generated layered points."
        ),
    )
    parser.add_argument(
        "--layered-row-max-rows",
        type=int,
        default=5,
        help="Maximum number of rows for generated layered-row points.",
    )
    parser.add_argument(
        "--layered-row-max-length",
        type=int,
        default=6,
        help="Maximum row length for generated layered-row points.",
    )
    parser.add_argument(
        "--layered-row-angle-samples",
        type=int,
        default=24,
        help=(
            "Number of equal angle intervals in [0, pi/2] for generated "
            "layered-row points."
        ),
    )
    parser.add_argument(
        "--layered-row-offset-denominator",
        type=int,
        default=0,
        help=(
            "If positive, sample row offsets from multiples of this reciprocal "
            "with the first row fixed at offset 0; otherwise use centered rows."
        ),
    )
    parser.add_argument(
        "--axis-zigzag-direction-max",
        type=int,
        default=20,
        help=(
            "Maximum p and q for bounded alternating-axis zigzag construction "
            "envelopes; 0 disables this filter."
        ),
    )
    parser.add_argument(
        "--axis-zigzag-extra-gaps",
        type=int,
        default=4,
        help=(
            "Also test alternating-axis zigzag chains with this many more gaps "
            "than k-1."
        ),
    )
    parser.add_argument(
        "--atlas-lower-points",
        type=Path,
        default=None,
        help=(
            "Optional path to a persisted N_max atlas CSV.  When set, use its "
            "lower bounds as read-only point obstructions for sampled shelves."
        ),
    )
    parser.add_argument(
        "--atlas-lower-scale",
        type=int,
        default=100,
        help="Grid scale for --atlas-lower-points.",
    )
    parser.add_argument("--tolerance", type=float, default=1.0e-12)
    return parser.parse_args()


def main() -> None:
    args = parse_args()
    square_sums = represented_square_sums(args.rotated_d_max)
    exact_lattice_vectors = (
        lattice_vectors(args.exact_coset_d_max)
        if args.exact_coset_d_max > 0
        else []
    )
    construction_points = [
        *explicit_construction_points(),
        *generated_layered_row_points(
            args.layered_row_max_count,
            args.layered_row_max_rows,
            args.layered_row_max_length,
            args.layered_row_angle_samples,
            args.layered_row_offset_denominator,
        ),
    ]
    construction_points = pareto_construction_points(
        construction_points, args.tolerance
    )
    atlas_lower_prefix = (
        read_atlas_lower_prefix(args.atlas_lower_points, args.atlas_lower_scale)
        if args.atlas_lower_points is not None
        else None
    )
    rng = random.Random(args.seed)

    for k in range(args.k_min, args.k_max + 1):
        reasons: Counter[str] = Counter()
        survivors: list[ShelfPoint] = []
        if args.random_samples:
            points = random_points(k, args.random_samples, args.max_side, rng)
        else:
            points = deterministic_points(k, args.samples, args.max_side)

        for point in points:
            reason = rejection_reason(
                point,
                k,
                square_sums,
                exact_lattice_vectors,
                construction_points,
                args.axis_zigzag_direction_max,
                args.axis_zigzag_extra_gaps,
                atlas_lower_prefix,
                not args.no_recursive_stacked,
                args.recursive_separated_samples,
                args.tolerance,
            )
            reasons[reason] += 1
            if reason == "survives":
                survivors.append(point)

        tested = sum(reasons.values())
        print(
            f"k={k}: tested={tested} survivors={len(survivors)}"
            f"{summarize_survivors(survivors)}"
        )
        if survivors and args.max_examples > 0:
            for point in survivors[: args.max_examples]:
                print(f"  example a={point.a:.9g} c={point.c:.9g}")
        profiles = Counter(
            survivor_profile(point, args.tolerance) for point in survivors
        )
        profile_items, profile_remainder = limited_counter_items(
            profiles, args.survivor_profile_limit
        )
        for profile, count in profile_items:
            print(f"  survivor-profile {profile}: {count}")
        if profile_remainder:
            print(f"  survivor-profile other: {profile_remainder}")
        tiled_profiles = Counter(
            survivor_tiled_profile(point, k) for point in survivors
        )
        tiled_items, tiled_remainder = limited_counter_items(
            tiled_profiles, args.survivor_tiled_profile_limit
        )
        for profile, count in tiled_items:
            print(f"  survivor-tiled-profile {profile}: {count}")
        if tiled_remainder:
            print(f"  survivor-tiled-profile other: {tiled_remainder}")
        half_tiled_profiles = Counter(
            survivor_half_tiled_profile(point, k) for point in survivors
        )
        half_tiled_items, half_tiled_remainder = limited_counter_items(
            half_tiled_profiles, args.survivor_half_tiled_profile_limit
        )
        for profile, count in half_tiled_items:
            print(f"  survivor-half-tiled-profile {profile}: {count}")
        if half_tiled_remainder:
            print(f"  survivor-half-tiled-profile other: {half_tiled_remainder}")
        nearest_envelope_profiles = Counter(
            survivor_nearest_scalar_envelope_profile(point, k, args.tolerance)
            for point in survivors
        )
        nearest_envelope_items, nearest_envelope_remainder = limited_counter_items(
            nearest_envelope_profiles, args.survivor_nearest_envelope_limit
        )
        for profile, count in nearest_envelope_items:
            print(f"  survivor-nearest-envelope {profile}: {count}")
        if nearest_envelope_remainder:
            print(f"  survivor-nearest-envelope other: {nearest_envelope_remainder}")
        reason_items = reasons.most_common()
        if args.reason_limit > 0:
            reason_items = reason_items[: args.reason_limit]
        for reason, count in reason_items:
            if reason == "survives":
                continue
            print(f"  {reason}: {count}")


if __name__ == "__main__":
    main()
