#!/usr/bin/env python3
"""Explicit one-off bound sources for the persistent square-packing atlases.

This module contains direct formulas, certificate readers, literature imports,
and expensive bound-family computations.  It is deliberately separate from
``scripts/bounds_atlas.py``, whose command-line entry point is pure consistency
propagation over already persisted rows.  Keep explicit bound logic here (or
in another opt-in tool), not in the routine atlas closure path.
"""

from __future__ import annotations

import csv
import json
from collections.abc import Iterable
from dataclasses import dataclass
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR
from functools import cache
from fractions import Fraction
from math import ceil, gcd, isqrt
from pathlib import Path

import numpy as np

from bounds_atlas import AtlasRow


@dataclass(frozen=True)
class LayeredRowConstruction:
    source: str
    lengths: tuple[int, ...]
    direction: tuple[int, int]
    denominator: int
    offsets: tuple[int, ...]


MAX_SHEARED_GRID_ROWS = 12
MAX_SHEARED_GRID_COLUMNS = 12
LAYERED_45_ROW_BOUNDS = (
    ("layered_45_rows:1-3-2", 6, 5, 5),
    ("layered_45_rows:1-3-4-2", 10, 7, 7),
    ("layered_45_rows:1-3-5-6-4-2", 21, 11, 11),
    ("layered_45_rows:1-3-5-7-6-4-2", 28, 13, 13),
)
LAYERED_ROW_CONSTRUCTIONS = (
    LayeredRowConstruction(
        "layered_rows:2-3-2:D10",
        (2, 3, 2),
        (3, 1),
        3,
        (0, -2, -1),
    ),
    LayeredRowConstruction(
        "layered_rows:2-3-2:D29",
        (2, 3, 2),
        (5, 2),
        5,
        (0, -3, -1),
    ),
    LayeredRowConstruction(
        "layered_rows:2-3-2:D13",
        (2, 3, 2),
        (3, 2),
        3,
        (0, -1, 1),
    ),
    LayeredRowConstruction(
        "layered_rows:2-3-2:D34",
        (2, 3, 2),
        (5, 3),
        5,
        (0, -2, 1),
    ),
    LayeredRowConstruction(
        "layered_rows:3-3-2:D26",
        (3, 3, 2),
        (5, 1),
        5,
        (0, 1, 2),
    ),
    LayeredRowConstruction(
        "layered_rows:3-3-2:D17",
        (3, 3, 2),
        (4, 1),
        4,
        (0, 1, 2),
    ),
    LayeredRowConstruction(
        "layered_rows:2-3-3-2:D10",
        (2, 3, 3, 2),
        (3, 1),
        3,
        (0, -2, -1, 0),
    ),
    LayeredRowConstruction(
        "layered_rows:2-3-3-2:D29",
        (2, 3, 3, 2),
        (5, 2),
        5,
        (0, -3, -1, 1),
    ),
    LayeredRowConstruction(
        "layered_rows:2-3-3-2:D5",
        (2, 3, 3, 2),
        (2, 1),
        2,
        (0, -1, 0, 1),
    ),
    LayeredRowConstruction(
        "layered_rows:2-3-3-2:D34",
        (2, 3, 3, 2),
        (5, 3),
        5,
        (0, -2, 1, 4),
    ),
    LayeredRowConstruction(
        "layered_rows:2-3-3-2:D13",
        (2, 3, 3, 2),
        (3, 2),
        3,
        (0, -1, 1, 3),
    ),
    LayeredRowConstruction(
        "layered_rows:2-3-3-2:D41",
        (2, 3, 3, 2),
        (5, 4),
        5,
        (0, -1, 3, 7),
    ),
    LayeredRowConstruction(
        "layered_rows:2-3-3-2:D25",
        (2, 3, 3, 2),
        (4, 3),
        4,
        (0, -1, 2, 5),
    ),
    LayeredRowConstruction(
        "layered_rows:1-3-2:D25:den20",
        (1, 3, 2),
        (4, 3),
        20,
        (0, -26, -13),
    ),
    LayeredRowConstruction(
        "layered_rows:1-3-1:D1465:den23",
        (1, 3, 1),
        (21, 32),
        23,
        (0, -11, 24),
    ),
    LayeredRowConstruction(
        "layered_rows:1-3-1:D250:den9",
        (1, 3, 1),
        (9, 13),
        9,
        (0, -5, 8),
    ),
    LayeredRowConstruction(
        "layered_rows:1-3-1:D18097:den76",
        (1, 3, 1),
        (76, 111),
        76,
        (0, -41, 70),
    ),
    LayeredRowConstruction(
        "layered_rows:1-3-1:D1994:den25",
        (1, 3, 1),
        (25, 37),
        25,
        (0, -13, 24),
    ),
    LayeredRowConstruction(
        "layered_rows:1-3-1:D13:den2",
        (1, 3, 1),
        (2, 3),
        2,
        (0, -1, 2),
    ),
    LayeredRowConstruction(
        "layered_rows:1-3-1:D5245:den42",
        (1, 3, 1),
        (42, 59),
        42,
        (0, -25, 34),
    ),
    LayeredRowConstruction(
        "layered_rows:1-3-1:D949:den18",
        (1, 3, 1),
        (18, 25),
        18,
        (0, -11, 14),
    ),
    LayeredRowConstruction(
        "layered_rows:1-3-1:D41:den4",
        (1, 3, 1),
        (4, 5),
        4,
        (0, -3, 2),
    ),
    LayeredRowConstruction(
        "layered_rows:2-4-4-2:D5",
        (2, 4, 4, 2),
        (2, 1),
        2,
        (0, -3, -2, -1),
    ),
    LayeredRowConstruction(
        "layered_rows:2-4-4-2:D29",
        (2, 4, 4, 2),
        (5, 2),
        5,
        (0, -8, -6, -4),
    ),
    LayeredRowConstruction(
        "layered_rows:2-4-5-4-2:D2",
        (2, 4, 5, 4, 2),
        (1, 1),
        16,
        (0, -17, -17, -15, 1),
    ),
)
LAYERED_ROW_FAMILY_INTERIOR_MIN = 2
LAYERED_ROW_FAMILY_INTERIOR_MAX = 8
LAYERED_ROW_FAMILY_ROWS_MIN = 3
LAYERED_ROW_FAMILY_ROWS_MAX = 9
LAYERED_ROW_FAMILY_DIRECTION_MAX = 160
LAYERED_ROW_FAMILY_MAX_COUNT = 36
SHEARED_LAYERED_ROW_DIRECTION_MAX = 120
SHEARED_LAYERED_ROW_SHEAR_MIN = -8
SHEARED_LAYERED_ROW_SHEAR_MAX = -1
AXIS_ZIGZAG_DIRECTION_MAX = 100
AXIS_ZIGZAG_GAPS_MAX = 7
QUADRATIC_AXIS_ZIGZAG_DIRECTION_MAX = 100
QUADRATIC_AXIS_ZIGZAG_GAPS_MAX = 8
ROTATED_WITNESS_DIRECTIONS = (
    (1, 20),
    (1, 10),
    (1, 5),
    (1, 4),
    (1, 3),
    (1, 2),
    (2, 3),
    (1, 1),
    (3, 2),
    (2, 1),
    (3, 1),
    (4, 1),
    (5, 1),
    (10, 1),
    (20, 1),
)
FOUR_STRIP_INTERVAL_CERTIFICATES = (
    # Each pair (short, long) records an interval branch-and-bound certificate
    # for N_max(short/100, long/100) <= 3.  Monotonicity applies the same upper
    # bound to smaller atlas rectangles.  These certificates are generated by
    # target/release/certify-four-strip and kept here as an opt-in direct
    # source, not as atlas closure.
    (24, 299),
    (34, 298),
    (41, 297),
    (42, 296),
    (43, 293),
    (44, 290),
    (45, 287),
    (46, 284),
    (47, 281),
    (48, 278),
    (49, 275),
    (50, 272),
    (51, 270),
    (52, 267),
)
TARGETED_CELL_COVER_CERTIFICATES = (
    # Uniform cell-cover certificates that are useful but too expensive to add
    # to the general small-cell-cover partition sweep.
    (118, 196, 6, 22, 5),
    (120, 195, 11, 22, 5),
    (123, 191, 9, 14, 5),
    (125, 190, 9, 18, 5),
    (129, 186, 8, 16, 5),
    (133, 185, 11, 18, 5),
    (134, 181, 7, 18, 5),
    (135, 179, 7, 18, 5),
    (137, 178, 7, 18, 5),
    (140, 177, 10, 18, 5),
    (143, 176, 16, 20, 5),
    (144, 169, 11, 12, 5),
    (145, 168, 11, 12, 5),
    (147, 167, 11, 12, 5),
    (149, 166, 11, 12, 5),
    (151, 164, 11, 12, 5),
    (152, 159, 12, 13, 5),
    (152, 160, 12, 13, 5),
    (153, 159, 12, 13, 5),
)


@dataclass(frozen=True)
class BoundSourceConfig:
    scale: int
    max_index: int
    d_max: int
    exact_d_max: int
    atlas_path: Path
    s_atlas_path: Path
    cert_dir: Path
    sat_cert_dir: Path
    s_witness_manifest: Path
    s_thresholds_path: Path
    s_cert_dir: Path
    s_unavoidable_cert_dir: Path


def ceil_div(numerator: int, denominator: int) -> int:
    return -(-numerator // denominator)


def sum_of_two_squares(max_d: int) -> dict[int, tuple[int, int]]:
    reps: dict[int, tuple[int, int]] = {}
    limit = isqrt(max_d)
    for p in range(limit + 1):
        for q in range(limit + 1):
            if p == 0 and q == 0:
                continue
            d = p * p + q * q
            if d <= max_d and d not in reps:
                reps[d] = (p, q)
    return dict(sorted(reps.items()))


def floor_scaled_sqrt(index: int, d: int, scale: int) -> int:
    return isqrt(index * index * d) // scale


def center_bound_upper(i: int, j: int, scale: int) -> int:
    return ((i + scale) * (j + scale)) // (scale * scale)


def floor_div_sqrt(numerator: int, denominator: int) -> int:
    value = isqrt((numerator * numerator) // denominator)
    while (value + 1) * (value + 1) * denominator <= numerator * numerator:
        value += 1
    while value * value * denominator > numerator * numerator:
        value -= 1
    return value


def below_narrow_three_linear_gap(
    gaps: int, short: int, long: int, scale: int
) -> bool:
    """Return whether gaps * (2 sqrt(2) scale - 2 short) <= long."""

    return 8 * gaps * gaps * scale * scale <= (long + 2 * gaps * short) ** 2


def floor_div_narrow_three_linear_gap(short: int, long: int, scale: int) -> int:
    """Return floor(long / (2 sqrt(2) scale - 2 short)), exactly."""

    low = 0
    high = 1
    while below_narrow_three_linear_gap(high, short, long, scale):
        low = high
        high *= 2
    while high - low > 1:
        middle = (low + high) // 2
        if below_narrow_three_linear_gap(middle, short, long, scale):
            low = middle
        else:
            high = middle
    return low


def below_reciprocal_plus_disk_threshold(short: int, long: int, scale: int) -> bool:
    """Return whether long/scale < scale/short + sqrt(scale^2-short^2)/scale."""

    offset = long * short - scale * scale
    if offset < 0:
        return True
    return offset * offset < short * short * (scale * scale - short * short)


def below_wide_sheared_threshold(
    short: int, long: int, scale: int, forbidden_count: int
) -> bool:
    """Return whether a wide strip is too short for ``forbidden_count`` centers.

    This is the exact integer form of the threshold
        T_{2k+1}=k/w,  T_{2k+2}=k/w+sqrt(1-w^2)
    with w=short/scale and h=long/scale.
    """

    if forbidden_count < 3:
        raise ValueError("wide sheared thresholds start at three centers")
    gaps = forbidden_count - 1
    k = gaps // 2
    if forbidden_count % 2 == 1:
        return long * short < k * scale * scale

    offset = long * short - k * scale * scale
    if offset < 0:
        return True
    return offset * offset < short * short * (scale * scale - short * short)


def four_strip_interval_certificate(
    short: int, long: int, scale: int
) -> tuple[int, int] | None:
    if scale != 100:
        return None
    for certified_short, certified_long in FOUR_STRIP_INTERVAL_CERTIFICATES:
        if short <= certified_short and long <= certified_long:
            return certified_short, certified_long
    return None


def less_than_sum_of_square_roots(value: int, first: int, second: int) -> bool:
    """Return whether value < sqrt(first) + sqrt(second), exactly."""

    if value < 0:
        return True
    if first < 0 or second < 0:
        raise ValueError("square-root radicands must be nonnegative")
    if first == 0:
        return value * value < second
    if second == 0:
        return value * value < first

    remainder = value * value - first - second
    if remainder < 0:
        return True
    return remainder * remainder < 4 * first * second


def ceil_div_sqrt_units(numerator: int, denominator: int) -> int:
    """Return ceil(numerator / sqrt(denominator)) for positive integers."""

    if numerator <= 0:
        return 0
    value = isqrt((numerator * numerator) // denominator)
    while value * value * denominator < numerator * numerator:
        value += 1
    while (
        value > 0
        and (value - 1) * (value - 1) * denominator >= numerator * numerator
    ):
        value -= 1
    return value


def layered_row_threshold(
    construction: LayeredRowConstruction, scale: int
) -> tuple[int, int, int]:
    """Return count and atlas grid side indices for a layered-row construction."""

    p, q = construction.direction
    denominator = construction.denominator
    norm_square = p * p + q * q
    x_values: list[int] = []
    y_values: list[int] = []
    for row, length in enumerate(construction.lengths):
        offset = construction.offsets[row]
        for endpoint in (0, length - 1):
            t_numerator = offset + endpoint * denominator
            x_values.append(p * t_numerator - q * row * denominator)
            y_values.append(q * t_numerator + p * row * denominator)

    width_numerator = max(x_values) - min(x_values)
    height_numerator = max(y_values) - min(y_values)
    denominator_square = denominator * denominator * norm_square
    width = ceil_div_sqrt_units(scale * width_numerator, denominator_square)
    height = ceil_div_sqrt_units(scale * height_numerator, denominator_square)
    return sum(construction.lengths), width, height


def generated_layered_row_constructions() -> Iterable[LayeredRowConstruction]:
    """Generate exact end-capped layered-row profiles with rational offsets."""

    for interior_length in range(
        LAYERED_ROW_FAMILY_INTERIOR_MIN, LAYERED_ROW_FAMILY_INTERIOR_MAX + 1
    ):
        for first_length in range(1, interior_length + 1):
            offset_shift = interior_length - first_length
            for last_length in range(1, interior_length + 1):
                yield from generated_layered_row_constructions_for_lengths(
                    interior_length,
                    first_length,
                    last_length,
                    offset_shift,
                )
                yield from generated_sheared_layered_row_constructions_for_lengths(
                    interior_length,
                    first_length,
                    last_length,
                    offset_shift,
                )


def generated_layered_row_constructions_for_lengths(
    interior_length: int,
    first_length: int,
    last_length: int,
    offset_shift: int,
) -> Iterable[LayeredRowConstruction]:
    for rows in range(LAYERED_ROW_FAMILY_ROWS_MIN, LAYERED_ROW_FAMILY_ROWS_MAX + 1):
        lengths = (first_length,) + (interior_length,) * (rows - 2) + (
            last_length,
        )
        if sum(lengths) > LAYERED_ROW_FAMILY_MAX_COUNT:
            continue
        for p in range(1, LAYERED_ROW_FAMILY_DIRECTION_MAX + 1):
            for q in range(p + 1):
                if q == 0 and p != 1:
                    continue
                if gcd(p, q) != 1:
                    continue
                offsets = (0,) + tuple(
                    row * q - offset_shift * p for row in range(1, rows)
                )
                norm_square = p * p + q * q
                yield LayeredRowConstruction(
                    (
                        "layered_ends:"
                        f"m={interior_length},e0={first_length},"
                        f"e1={last_length},rows={rows},D={norm_square},"
                        f"w=({p},{q})"
                    ),
                    lengths,
                    (p, q),
                    p,
                    offsets,
                )


def generated_sheared_layered_row_constructions_for_lengths(
    interior_length: int,
    first_length: int,
    last_length: int,
    offset_shift: int,
) -> Iterable[LayeredRowConstruction]:
    for rows in range(LAYERED_ROW_FAMILY_ROWS_MIN, LAYERED_ROW_FAMILY_ROWS_MAX + 1):
        lengths = (first_length,) + (interior_length,) * (rows - 2) + (
            last_length,
        )
        if sum(lengths) > LAYERED_ROW_FAMILY_MAX_COUNT:
            continue
        for p in range(1, SHEARED_LAYERED_ROW_DIRECTION_MAX + 1):
            for q in range(p + 1):
                if q == 0 and p != 1:
                    continue
                if gcd(p, q) != 1:
                    continue
                norm_square = p * p + q * q
                for shear in range(
                    SHEARED_LAYERED_ROW_SHEAR_MIN,
                    SHEARED_LAYERED_ROW_SHEAR_MAX + 1,
                ):
                    offsets = (0,) + tuple(
                        row * q - offset_shift * p + row * shear
                        for row in range(1, rows)
                    )
                    yield LayeredRowConstruction(
                        (
                            "layered_sheared_ends:"
                            f"m={interior_length},e0={first_length},"
                            f"e1={last_length},rows={rows},D={norm_square},"
                            f"w=({p},{q}),s={shear}"
                        ),
                        lengths,
                        (p, q),
                        p,
                        offsets,
                    )


def read_n_layered_row_lowers(
    config: BoundSourceConfig,
    existing: dict[tuple[int, int], AtlasRow],
) -> dict[tuple[int, int], tuple[int, str]]:
    """Import explicit rational-offset layered-row lower bounds."""

    updates: dict[tuple[int, int], tuple[int, str]] = {}
    constructions = (
        *LAYERED_ROW_CONSTRUCTIONS,
        *tuple(generated_layered_row_constructions()),
    )
    for construction in constructions:
        count, width, height = layered_row_threshold(construction, config.scale)
        if width > config.max_index or height > config.max_index:
            continue
        for key in {(width, height), (height, width)}:
            row = existing.get(key)
            if row is not None and row.lower >= count:
                continue
            previous = updates.get(key)
            if previous is None or count > previous[0]:
                updates[key] = (count, construction.source)
    return updates


def pythagorean_directions(max_component: int) -> Iterable[tuple[int, int, int]]:
    for p in range(1, max_component + 1):
        for q in range(1, max_component + 1):
            if gcd(p, q) != 1:
                continue
            norm_square = p * p + q * q
            norm = isqrt(norm_square)
            if norm * norm == norm_square:
                yield p, q, norm


def ceil_fraction(value: Fraction) -> int:
    return ceil_div(value.numerator, value.denominator)


def axis_zigzag_is_separated(
    points: list[tuple[Fraction, Fraction]], p: int, q: int, norm: int
) -> bool:
    for first in range(len(points)):
        x0, y0 = points[first]
        for second in range(first + 1, len(points)):
            x1, y1 = points[second]
            dx = x1 - x0
            dy = y1 - y0
            along_first = p * dx + q * dy
            along_second = -q * dx + p * dy
            if abs(along_first) < norm and abs(along_second) < norm:
                return False
    return True


def qsqrt_sign(rational: Fraction, coefficient: Fraction, radicand: int) -> int:
    """Return the sign of rational + coefficient * sqrt(radicand)."""

    if coefficient == 0:
        return (rational > 0) - (rational < 0)
    if rational == 0:
        return (coefficient > 0) - (coefficient < 0)
    if rational > 0 and coefficient > 0:
        return 1
    if rational < 0 and coefficient < 0:
        return -1

    rational_square = rational * rational
    irrational_square = coefficient * coefficient * radicand
    if rational > 0:
        return 1 if rational_square >= irrational_square else -1
    return 1 if irrational_square >= rational_square else -1


def qsqrt_abs_ge_sqrt(
    rational: Fraction, coefficient: Fraction, radicand: int
) -> bool:
    """Return whether |rational + coefficient * sqrt(radicand)| >= sqrt(radicand)."""

    return (
        qsqrt_sign(rational, coefficient - 1, radicand) >= 0
        or qsqrt_sign(rational, coefficient + 1, radicand) <= 0
    )


def qsqrt_ceil(rational: Fraction, coefficient: Fraction, radicand: int) -> int:
    """Return ceil(rational + coefficient * sqrt(radicand)) exactly."""

    approximate = float(rational) + float(coefficient) * (radicand**0.5)
    value = int(approximate)
    while qsqrt_sign(rational - (value + 1), coefficient, radicand) >= 0:
        value += 1
    while qsqrt_sign(rational - value, coefficient, radicand) < 0:
        value -= 1
    if qsqrt_sign(rational - value, coefficient, radicand) == 0:
        return value
    return value + 1


def qsqrt_floor(rational: Fraction, coefficient: Fraction, radicand: int) -> int:
    """Return floor(rational + coefficient * sqrt(radicand)) exactly."""

    return -qsqrt_ceil(-rational, -coefficient, radicand)


def qsqrt_floor_scaled_sqrt(numerator: int, radicand: int, denominator: int) -> int:
    """Return floor(numerator * sqrt(radicand) / denominator)."""

    value = isqrt((numerator * numerator * radicand) // (denominator * denominator))
    while (value + 1) * (value + 1) * denominator * denominator <= (
        numerator * numerator * radicand
    ):
        value += 1
    while value * value * denominator * denominator > numerator * numerator * radicand:
        value -= 1
    return value


def qsqrt_value_less(
    first: tuple[Fraction, Fraction],
    second: tuple[Fraction, Fraction],
    radicand: int,
) -> bool:
    return qsqrt_sign(first[0] - second[0], first[1] - second[1], radicand) < 0


def quadratic_axis_zigzag_height(
    width: int, scale: int, gaps: int, p: int, q: int
) -> int | None:
    """Return an exact height index for a non-Pythagorean zigzag, if valid."""

    radicand = p * p + q * q
    x = Fraction(0)
    y = (Fraction(0), Fraction(0))
    points: list[tuple[Fraction, tuple[Fraction, Fraction]]] = [(x, y)]
    strip_width = Fraction(width, scale)
    for step in range(gaps):
        if step % 2 == 0:
            x += strip_width
            y = (
                y[0] - Fraction(p * width, scale * q),
                y[1] + Fraction(1, q),
            )
        else:
            x -= strip_width
            y = (
                y[0] - Fraction(q * width, scale * p),
                y[1] + Fraction(1, p),
            )
        points.append((x, y))

    for first in range(len(points)):
        x0, y0 = points[first]
        for second in range(first + 1, len(points)):
            x1, y1 = points[second]
            dx = x1 - x0
            dy_rational = y1[0] - y0[0]
            dy_coefficient = y1[1] - y0[1]
            along_first = (
                p * dx + q * dy_rational,
                q * dy_coefficient,
            )
            along_second = (
                -q * dx + p * dy_rational,
                p * dy_coefficient,
            )
            if qsqrt_abs_ge_sqrt(*along_first, radicand) or qsqrt_abs_ge_sqrt(
                *along_second, radicand
            ):
                continue
            return None

    y_values = [point[1] for point in points]
    minimum = y_values[0]
    maximum = y_values[0]
    for value in y_values[1:]:
        if qsqrt_value_less(value, minimum, radicand):
            minimum = value
        if qsqrt_value_less(maximum, value, radicand):
            maximum = value

    return qsqrt_ceil(
        scale * (maximum[0] - minimum[0]),
        scale * (maximum[1] - minimum[1]),
        radicand,
    )


def read_n_axis_zigzag_lowers(
    config: BoundSourceConfig,
    existing: dict[tuple[int, int], AtlasRow],
) -> dict[tuple[int, int], tuple[int, str]]:
    """Import same-orientation alternating-axis zigzag lower bounds.

    Consecutive centers alternate between the two sides of a strip.  A rightward
    step is separated by one unit along the first square axis, and a leftward
    step is separated by one unit along the second square axis.  Pythagorean
    directions keep all coordinates rational, and every pair is checked exactly
    in the two square-axis coordinates before the bound is imported.
    """

    updates: dict[tuple[int, int], tuple[int, str]] = {}
    scale = config.scale
    directions = tuple(pythagorean_directions(AXIS_ZIGZAG_DIRECTION_MAX))
    for gaps in range(2, AXIS_ZIGZAG_GAPS_MAX + 1):
        count = gaps + 1
        for p, q, norm in directions:
            source = f"axis_zigzag:gaps={gaps},w=({p},{q},{norm})"
            for width in range(config.max_index + 1):
                plus_numerator = scale * norm - p * width
                minus_numerator = scale * norm - q * width
                if plus_numerator < 0 or minus_numerator < 0:
                    continue
                plus_gap = Fraction(plus_numerator, scale * q)
                minus_gap = Fraction(minus_numerator, scale * p)
                x = Fraction(0)
                y = Fraction(0)
                points = [(x, y)]
                strip_width = Fraction(width, scale)
                for step in range(gaps):
                    if step % 2 == 0:
                        x += strip_width
                        y += plus_gap
                    else:
                        x -= strip_width
                        y += minus_gap
                    points.append((x, y))
                if not axis_zigzag_is_separated(points, p, q, norm):
                    continue
                y_values = [point[1] for point in points]
                height = ceil_fraction(
                    scale * (max(y_values) - min(y_values))
                )
                if height > config.max_index:
                    continue
                for key in {(width, height), (height, width)}:
                    row = existing.get(key)
                    if row is not None and row.lower >= count:
                        continue
                    previous = updates.get(key)
                    if previous is None or count > previous[0]:
                        updates[key] = (count, source)
    return updates


def read_n_quadratic_axis_zigzag_lowers(
    config: BoundSourceConfig,
    existing: dict[tuple[int, int], AtlasRow],
) -> dict[tuple[int, int], tuple[int, str]]:
    """Import non-Pythagorean alternating-axis zigzag lower bounds.

    A floating-point pass only proposes candidates; every imported candidate is
    then checked exactly in Q(sqrt(p^2+q^2)).
    """

    updates: dict[tuple[int, int], tuple[int, str]] = {}
    scale = config.scale
    max_index = config.max_index
    for gaps in range(2, QUADRATIC_AXIS_ZIGZAG_GAPS_MAX + 1):
        count = gaps + 1
        for p in range(1, QUADRATIC_AXIS_ZIGZAG_DIRECTION_MAX + 1):
            for q in range(1, QUADRATIC_AXIS_ZIGZAG_DIRECTION_MAX + 1):
                if gcd(p, q) != 1:
                    continue
                radicand = p * p + q * q
                root = isqrt(radicand)
                if root * root == radicand:
                    continue
                width_limit = min(
                    max_index,
                    qsqrt_floor_scaled_sqrt(scale, radicand, max(p, q)),
                )
                root_float = radicand**0.5
                for width in range(width_limit + 1):
                    strip_width = width / scale
                    x = 0.0
                    y = 0.0
                    points: list[tuple[float, float]] = [(x, y)]
                    for step in range(gaps):
                        if step % 2 == 0:
                            x += strip_width
                            y += (root_float - p * strip_width) / q
                        else:
                            x -= strip_width
                            y += (root_float - q * strip_width) / p
                        points.append((x, y))
                    height_estimate = int(
                        ceil(
                            (
                                max(point[1] for point in points)
                                - min(point[1] for point in points)
                            )
                            * scale
                            - 1e-10
                        )
                    )
                    if height_estimate > max_index:
                        continue

                    possible_update = False
                    for nearby_height in range(
                        max(0, height_estimate - 1),
                        min(max_index, height_estimate + 1) + 1,
                    ):
                        for key in {
                            (width, nearby_height),
                            (nearby_height, width),
                        }:
                            row = existing.get(key)
                            current = row.lower if row is not None else 0
                            proposed = updates.get(key)
                            if count > current and (
                                proposed is None or count > proposed[0]
                            ):
                                possible_update = True
                    if not possible_update:
                        continue

                    separated = True
                    for first in range(len(points)):
                        x0, y0 = points[first]
                        for second in range(first + 1, len(points)):
                            x1, y1 = points[second]
                            dx = x1 - x0
                            dy = y1 - y0
                            if (
                                abs(p * dx + q * dy) >= root_float - 1e-10
                                or abs(-q * dx + p * dy) >= root_float - 1e-10
                            ):
                                continue
                            separated = False
                            break
                        if not separated:
                            break
                    if not separated:
                        continue

                    height = quadratic_axis_zigzag_height(width, scale, gaps, p, q)
                    if height is None or height > max_index:
                        continue
                    source = (
                        "axis_zigzag_quadratic:"
                        f"gaps={gaps},w=({p},{q}),D={radicand}"
                    )
                    for key in {(width, height), (height, width)}:
                        row = existing.get(key)
                        current = row.lower if row is not None else 0
                        if current >= count:
                            continue
                        previous = updates.get(key)
                        if previous is None or count > previous[0]:
                            updates[key] = (count, source)
    return updates


def ceil_sqrt(value: int) -> int:
    root = isqrt(value)
    if root * root == value:
        return root
    return root + 1


def sqrt2_margin_units(scale: int) -> int:
    """Return ceil(scale * sqrt(2))."""

    value = scale
    while value * value < 2 * scale * scale:
        value += 1
    while value > 0 and (value - 1) * (value - 1) >= 2 * scale * scale:
        value -= 1
    return value


def one_sided_boundary_margin_units(scale: int) -> int:
    """Return ceil(scale * (1 + sqrt(2)) / 2)."""

    value = scale
    while (2 * value - scale) ** 2 < 2 * scale * scale:
        value += 1
    while (
        value > 0
        and 2 * (value - 1) >= scale
        and (2 * (value - 1) - scale) ** 2 >= 2 * scale * scale
    ):
        value -= 1
    return value


def boundary_stack_clearance_units(scale: int) -> int:
    """Return ceil(scale * (sqrt(2) - 1) / 2)."""

    value = 0
    while (2 * value + scale) ** 2 < 2 * scale * scale:
        value += 1
    while value > 0 and (2 * (value - 1) + scale) ** 2 >= 2 * scale * scale:
        value -= 1
    return value


def read_n_one_sided_boundary_lowers(
    config: BoundSourceConfig,
    existing: dict[tuple[int, int], AtlasRow],
) -> dict[tuple[int, int], tuple[int, str]]:
    """Build lower bounds from one boundary row plus a shifted N packing.

    A row of axis-aligned unit squares centered on one side of the rectangle
    occupies only the half-unit collar next to that side.  Any other unit
    square is contained in its circumdisk of radius sqrt(2)/2, so an arbitrary
    N_max packing shifted past a margin (1+sqrt(2))/2 is disjoint from the
    boundary row.
    """

    size = config.max_index + 1
    margin = one_sided_boundary_margin_units(config.scale)
    lower = [[0] * size for _ in range(size)]
    original = [[0] * size for _ in range(size)]
    source = [[""] * size for _ in range(size)]

    for i in range(size):
        for j in range(size):
            row = existing.get((i, j))
            if row is not None:
                lower[i][j] = original[i][j] = row.lower

    for i in range(size):
        for j in range(size):
            if j >= margin:
                candidate = i // config.scale + 1 + lower[i][j - margin]
                if candidate > lower[i][j]:
                    lower[i][j] = candidate
                    source[i][j] = f"one_sided_boundary_y:margin={margin}"
            if i >= margin:
                candidate = j // config.scale + 1 + lower[i - margin][j]
                if candidate > lower[i][j]:
                    lower[i][j] = candidate
                    source[i][j] = f"one_sided_boundary_x:margin={margin}"

    updates: dict[tuple[int, int], tuple[int, str]] = {}
    for i in range(size):
        for j in range(size):
            if lower[i][j] > original[i][j]:
                updates[(i, j)] = (lower[i][j], source[i][j])
    return updates


def read_n_boundary_stack_lowers(
    config: BoundSourceConfig,
    existing: dict[tuple[int, int], AtlasRow],
) -> dict[tuple[int, int], tuple[int, str]]:
    """Build lower bounds from several boundary rows plus a shifted N packing.

    A stack of r axis-aligned unit-square rows centered at heights
    0, ..., r-1 occupies the half-plane y <= r - 1/2.  Any arbitrary unit
    square shifted above r + (sqrt(2)-1)/2 has its circumdisk above that line,
    so only one clearance term is needed no matter how many boundary rows are
    used.
    """

    size = config.max_index + 1
    clearance = boundary_stack_clearance_units(config.scale)
    lower = [[0] * size for _ in range(size)]
    original = [[0] * size for _ in range(size)]
    source = [[""] * size for _ in range(size)]

    for i in range(size):
        for j in range(size):
            row = existing.get((i, j))
            if row is not None:
                lower[i][j] = original[i][j] = row.lower

    max_rows = config.max_index // config.scale
    for i in range(size):
        horizontal_count = i // config.scale + 1
        for j in range(size):
            vertical_count = j // config.scale + 1
            for rows in range(1, max_rows + 1):
                margin = rows * config.scale + clearance
                if j >= margin:
                    candidate = rows * horizontal_count + lower[i][j - margin]
                    if candidate > lower[i][j]:
                        lower[i][j] = candidate
                        source[i][j] = (
                            f"n_boundary_stack_y:rows={rows},clearance={clearance}"
                        )
                if i >= margin:
                    candidate = rows * vertical_count + lower[i - margin][j]
                    if candidate > lower[i][j]:
                        lower[i][j] = candidate
                        source[i][j] = (
                            f"n_boundary_stack_x:rows={rows},clearance={clearance}"
                        )

    updates: dict[tuple[int, int], tuple[int, str]] = {}
    for i in range(size):
        for j in range(size):
            if lower[i][j] > original[i][j]:
                updates[(i, j)] = (lower[i][j], source[i][j])
    return updates


def read_n_separated_sum_lowers(
    config: BoundSourceConfig,
    existing: dict[tuple[int, int], AtlasRow],
) -> dict[tuple[int, int], tuple[int, str]]:
    """Build lower bounds by joining N packings with a sqrt(2) gap."""

    size = config.max_index + 1
    margin = sqrt2_margin_units(config.scale)
    lower = np.zeros((size, size), dtype=np.int16)
    original = np.zeros((size, size), dtype=np.int16)
    source = [[""] * size for _ in range(size)]

    for i in range(size):
        for j in range(size):
            row = existing.get((i, j))
            if row is not None:
                lower[i, j] = original[i, j] = row.lower

    for _ in range(size):
        pass_updates = 0
        for height in range(size):
            values = lower[:, height]
            for split in range(size - margin):
                limit = size - margin - split
                candidate = values[split] + values[:limit]
                target = lower[split + margin : split + margin + limit, height]
                mask = candidate > target
                if not mask.any():
                    continue
                offsets = np.nonzero(mask)[0]
                target[mask] = candidate[mask]
                pass_updates += int(mask.sum())
                for offset in offsets:
                    source[split + margin + int(offset)][
                        height
                    ] = f"n_separated_sum_x:margin={margin},split={split}"

        for width in range(size):
            values = lower[width, :]
            for split in range(size - margin):
                limit = size - margin - split
                candidate = values[split] + values[:limit]
                target = lower[width, split + margin : split + margin + limit]
                mask = candidate > target
                if not mask.any():
                    continue
                offsets = np.nonzero(mask)[0]
                target[mask] = candidate[mask]
                pass_updates += int(mask.sum())
                for offset in offsets:
                    source[width][
                        split + margin + int(offset)
                    ] = f"n_separated_sum_y:margin={margin},split={split}"

        if pass_updates == 0:
            break
    else:
        raise SystemExit("separated N lower construction did not converge")

    updates: dict[tuple[int, int], tuple[int, str]] = {}
    changed = np.argwhere(lower > original)
    for i, j in changed:
        updates[(int(i), int(j))] = (int(lower[i, j]), source[int(i)][int(j)])
    return updates


def below_small_area_chord_threshold(product: int, scale: int) -> bool:
    """Return whether (product / scale^2) < sqrt(4*sqrt(2)-5)/2."""

    scale_fourth = scale**4
    # Square the equivalent inequality
    #   4 product^2 < (4 sqrt(2) - 5) scale^4.
    return (4 * product * product + 5 * scale_fourth) ** 2 < 32 * scale_fourth**2


def ratio_at_least_short_offset_threshold(
    numerator: int, denominator_squared: int, scale: int
) -> bool:
    """Return whether numerator/(scale*sqrt(denominator_squared)) >= tau."""

    left = 2 * numerator
    base = scale * scale * denominator_squared
    left_squared = left * left
    if left_squared >= base:
        return True
    return 4 * left_squared * base >= (base - left_squared) ** 2


def below_three_square_offset_chord_threshold(i: int, j: int, scale: int) -> bool:
    """Return whether the variable-offset three-square chord rule applies."""

    diagonal_squared = i * i + j * j
    if diagonal_squared >= 4 * scale * scale:
        return False
    short = min(i, j)
    long = max(i, j)
    product = short * long
    d_squared_scaled = scale * scale - short * short
    if not ratio_at_least_short_offset_threshold(
        product, diagonal_squared, scale
    ):
        return False
    # The proof uses that c -> c + 2P/c is increasing on the possible endpoint
    # distance interval c >= 2*sqrt(1-w^2), and that P/c <= 1/2 there.
    if 2 * d_squared_scaled < product:
        return False
    if product * product > scale * scale * d_squared_scaled:
        return False
    # With D=sqrt(i^2+j^2)/scale and P=ij/scale^2, the final contradiction is
    # D + 2P/D < 1 + sqrt(2), equivalently
    #   (i+j)^2 / (scale*sqrt(i^2+j^2)) < 1 + sqrt(2).
    left = (i + j) * (i + j)
    base = scale * scale * diagonal_squared
    left_squared = left * left
    if left_squared <= base:
        return True
    return (left_squared - base) ** 2 < 4 * left_squared * base


def below_chord_strip_threshold(
    short: int, long: int, scale: int, endpoint_gaps: int
) -> bool:
    """Return whether wh <= endpoint_gaps*((sqrt(2)-1)/2)*sqrt(1-w^2)."""

    q = scale * scale - short * short
    if q <= 0:
        return False
    # With w=short/scale, h=long/scale, and tau=(sqrt(2)-1)/2, the
    # inequality wh <= m*tau*sqrt(1-w^2) is equivalent to
    #   2*short*long <= m*scale*(sqrt(2)-1)*sqrt(scale^2-short^2).
    # Write L=2*short*long, M=m*scale.  For t=L/(M*sqrt(q)), this is
    # t <= sqrt(2)-1.  Since t>=0, that is equivalent to t^2+2t <= 1;
    # the final comparison below is the squared integer form.
    l_value = 2 * short * long
    m_value = endpoint_gaps * scale
    rhs_base = m_value * m_value * q - l_value * l_value
    return (
        rhs_base >= 0
        and 4 * l_value * l_value * m_value * m_value * q <= rhs_base * rhs_base
    )


def below_offset_chord_strip_threshold(
    short: int, long: int, scale: int, endpoint_gaps: int
) -> bool:
    """Return whether the variable-offset chord strip rule applies."""

    diagonal_squared = short * short + long * long
    d_squared_scaled = scale * scale - short * short
    if short >= scale or d_squared_scaled <= 0:
        return False
    if diagonal_squared >= endpoint_gaps * endpoint_gaps * scale * scale:
        return False
    product = short * long
    middle_count = endpoint_gaps - 1
    if not ratio_at_least_short_offset_threshold(
        product, diagonal_squared, scale
    ):
        return False
    # The proof needs P/(m*d) <= 1/2 and monotonicity of
    # c + 2(m-1)P/c on c >= m*d.
    if 4 * product * product > (
        endpoint_gaps * endpoint_gaps * scale * scale * d_squared_scaled
    ):
        return False
    if (
        endpoint_gaps * endpoint_gaps * d_squared_scaled
        < 2 * middle_count * product
    ):
        return False
    # With D=sqrt(A)/scale, P=product/scale^2, and r=m-1, the contradiction is
    # D + 2rP/D < 1 + r*sqrt(2), i.e.
    #   (A + 2r*product) / (scale*sqrt(A)) < 1 + r*sqrt(2).
    left = diagonal_squared + 2 * middle_count * product
    base = scale * scale * diagonal_squared
    comparison = left * left + base * (1 - 2 * middle_count * middle_count)
    return comparison <= 0 or comparison * comparison < 4 * left * left * base


@cache
def independence_number(adjacency: tuple[int, ...]) -> int:
    """Return the exact independence number of a small bitset graph."""

    memo = {0: 0}

    def solve(candidates: int) -> int:
        cached = memo.get(candidates)
        if cached is not None:
            return cached

        remaining = candidates
        pivot = 0
        pivot_degree = -1
        while remaining:
            bit = remaining & -remaining
            vertex = bit.bit_length() - 1
            remaining ^= bit
            degree = (adjacency[vertex] & candidates).bit_count()
            if degree > pivot_degree:
                pivot = vertex
                pivot_degree = degree

        pivot_bit = 1 << pivot
        value = max(
            solve(candidates & ~pivot_bit),
            1 + solve(candidates & ~(pivot_bit | adjacency[pivot])),
        )
        memo[candidates] = value
        return value

    return solve((1 << len(adjacency)) - 1)


def cell_cover_graph_bound(
    i: int, j: int, scale: int, columns: int, rows: int
) -> int:
    vertex_count = columns * rows
    adjacency = [0] * vertex_count
    threshold = scale * scale * columns * columns * rows * rows
    for x1 in range(columns):
        for y1 in range(rows):
            left = x1 * rows + y1
            for x2 in range(columns):
                for y2 in range(rows):
                    right = x2 * rows + y2
                    if right <= left:
                        continue
                    dx = (abs(x1 - x2) + 1) * i * rows
                    dy = (abs(y1 - y2) + 1) * j * columns
                    if dx * dx + dy * dy < threshold:
                        adjacency[left] |= 1 << right
                        adjacency[right] |= 1 << left

    return independence_number(tuple(adjacency))


def diameter_cover_bound(i: int, j: int, scale: int) -> tuple[int, str] | None:
    best: tuple[int, int, int] | None = None
    for m in range(1, 10):
        for n in range(1, 10):
            pieces = m * n
            if best is not None and pieces >= best[0]:
                continue
            if i * i * n * n + j * j * m * m < scale * scale * m * m * n * n:
                best = (pieces, m, n)
    if best is None:
        return None
    pieces, m, n = best
    return pieces, f"diameter_cover:{m}x{n}"


@cache
def cell_cover_bound(
    i: int, j: int, scale: int, columns: int, rows: int
) -> int | None:
    """Upper bound from a uniform cell cover and center-distance incompatibility."""

    if rows > columns:
        return cell_cover_bound(j, i, scale, rows, columns)

    threshold = scale * scale * columns * columns * rows * rows

    def cells_conflict(column_gap: int, row_gap: int) -> bool:
        dx = (column_gap + 1) * i * rows
        dy = (row_gap + 1) * j * columns
        return dx * dx + dy * dy < threshold

    if not cells_conflict(0, 0):
        return None

    if rows > 5 or columns > 12:
        return cell_cover_graph_bound(i, j, scale, columns, rows)

    same_column_conflicts = [0] * rows
    for row in range(rows):
        for other in range(rows):
            if row != other and cells_conflict(0, abs(row - other)):
                same_column_conflicts[row] |= 1 << other

    valid_masks: list[int] = []
    for mask in range(1 << rows):
        remaining = mask
        valid = True
        while remaining and valid:
            bit = remaining & -remaining
            row = bit.bit_length() - 1
            remaining ^= bit
            if remaining & same_column_conflicts[row]:
                valid = False
        if valid:
            valid_masks.append(mask)

    max_column_gap = 0
    for column_gap in range(1, columns):
        if any(cells_conflict(column_gap, row_gap) for row_gap in range(rows)):
            max_column_gap = column_gap

    forbidden: dict[tuple[int, int], int] = {}
    for column_gap in range(1, max_column_gap + 1):
        row_forbidden = [0] * rows
        for row in range(rows):
            for other in range(rows):
                if cells_conflict(column_gap, abs(row - other)):
                    row_forbidden[row] |= 1 << other

        for mask in valid_masks:
            blocked = 0
            remaining = mask
            while remaining:
                bit = remaining & -remaining
                row = bit.bit_length() - 1
                remaining ^= bit
                blocked |= row_forbidden[row]
            forbidden[(column_gap, mask)] = blocked

    weights = {mask: mask.bit_count() for mask in valid_masks}
    states: dict[tuple[int, ...], int] = {(): 0}
    for _ in range(columns):
        next_states: dict[tuple[int, ...], int] = {}
        for state, value in states.items():
            for mask in valid_masks:
                if any(
                    mask & forbidden[(column_gap, previous)]
                    for column_gap, previous in enumerate(state, start=1)
                ):
                    continue
                if max_column_gap == 0:
                    next_state = ()
                else:
                    next_state = (mask,) + state[: max_column_gap - 1]
                next_value = value + weights[mask]
                if next_value > next_states.get(next_state, -1):
                    next_states[next_state] = next_value
        states = next_states
        if len(states) > 50_000:
            return cell_cover_graph_bound(i, j, scale, columns, rows)

    return max(states.values())


def small_cell_cover_bound(i: int, j: int, scale: int) -> tuple[int, str] | None:
    if i > 2 * scale or j > 2 * scale:
        return None

    partitions = (
        (4, 8),
        (8, 4),
        (5, 8),
        (8, 5),
        (6, 8),
        (8, 6),
        (6, 7),
        (7, 6),
        (4, 10),
        (10, 4),
        (6, 10),
        (10, 6),
        (7, 8),
        (8, 7),
        (4, 12),
        (12, 4),
        (5, 12),
        (12, 5),
        (6, 11),
        (11, 6),
        (6, 12),
        (12, 6),
        (7, 10),
        (10, 7),
        (8, 8),
        (8, 9),
        (9, 8),
        (5, 14),
        (14, 5),
        (6, 14),
        (14, 6),
        (6, 15),
        (15, 6),
        (6, 16),
        (16, 6),
        (7, 12),
        (12, 7),
        (8, 10),
        (10, 8),
        (5, 18),
        (18, 5),
        (6, 18),
        (18, 6),
        (7, 14),
        (14, 7),
        (8, 12),
        (12, 8),
        (8, 14),
        (14, 8),
        (9, 9),
        (9, 11),
        (11, 9),
        (9, 12),
        (12, 9),
        (10, 10),
    )
    best: tuple[int, int, int] | None = None
    for columns, rows in partitions:
        bound = cell_cover_bound(i, j, scale, columns, rows)
        if bound is not None and (best is None or bound < best[0]):
            best = (bound, columns, rows)
    if best is None:
        return None
    bound, columns, rows = best
    return bound, f"cell_cover:{columns}x{rows}"


def targeted_cell_cover_bound(i: int, j: int, scale: int) -> tuple[int, str] | None:
    if scale != 100:
        return None

    for (
        a_index,
        b_index,
        columns,
        rows,
        certified_upper,
    ) in TARGETED_CELL_COVER_CERTIFICATES:
        if (i, j) == (a_index, b_index):
            pass
        elif (i, j) == (b_index, a_index):
            columns, rows = rows, columns
        else:
            continue

        bound = cell_cover_bound(i, j, scale, columns, rows)
        if bound > certified_upper:
            raise SystemExit(
                "targeted cell-cover certificate failed: "
                f"{i}x{j} with {columns}x{rows} gives {bound}, "
                f"expected <= {certified_upper}"
            )
        return bound, f"cell_cover:{columns}x{rows}"

    return None


def upper_bound(
    i: int, j: int, scale: int, *, include_cell_cover: bool = False
) -> tuple[int, str]:
    upper = center_bound_upper(i, j, scale)
    source = "center_bound"

    cover = diameter_cover_bound(i, j, scale)
    if cover is not None and cover[0] < upper:
        upper, source = cover

    if i * i + j * j < scale * scale and upper > 1:
        upper = 1
        source = "diameter_lt_one"

    if min(i, j) < scale and max(i, j) <= scale and upper > 2:
        upper = 2
        source = "thin_rectangle"

    short = min(i, j)
    long = max(i, j)
    if short <= scale:
        slab_upper = 2 * (long // scale + 1)
        if slab_upper < upper:
            upper = slab_upper
            source = "unit_width_slab"

    if i * j < scale * scale and i * i + j * j < 2 * scale * scale and upper > 2:
        upper = 2
        source = "area_diameter_three"

    diagonal_squared = i * i + j * j
    if (
        diagonal_squared < 4 * scale * scale
        and 4 * i * i * j * j
        < diagonal_squared * (4 * scale * scale - diagonal_squared)
        and upper > 2
    ):
        upper = 2
        source = "three_square_area_diagonal"

    if (
        diagonal_squared < 4 * scale * scale
        and below_small_area_chord_threshold(i * j, scale)
        and upper > 2
    ):
        upper = 2
        source = "small_area_chord_three"

    if below_three_square_offset_chord_threshold(i, j, scale) and upper > 2:
        upper = 2
        source = "three_square_offset_chord"

    if (
        2 * short * short <= scale * scale
        and diagonal_squared < 4 * scale * scale
        and (long + 2 * short) * (long + 2 * short) < 8 * scale * scale
        and upper > 2
    ):
        upper = 2
        source = "narrow_three_square"

    if 2 * short * short <= scale * scale:
        diagonal_gap_count = floor_div_sqrt(long, 4 * scale * scale - short * short)
        linear_gap_count = floor_div_narrow_three_linear_gap(short, long, scale)
        parity_upper = 2 * (max(diagonal_gap_count, linear_gap_count) + 1)
        if parity_upper < upper:
            upper = parity_upper
            source = "narrow_three_parity_strip"

    if (
        short < scale
        and long * long < 4 * (scale * scale - short * short)
        and upper > 2
    ):
        upper = 2
        source = "three_center_strip"

    if short < scale:
        for endpoint_gaps in range(2, upper):
            if (
                diagonal_squared < endpoint_gaps * endpoint_gaps * scale * scale
                and (
                    below_offset_chord_strip_threshold(
                        short, long, scale, endpoint_gaps
                    )
                    or below_chord_strip_threshold(
                        short, long, scale, endpoint_gaps
                    )
                )
            ):
                upper = endpoint_gaps
                source = "offset_chord_strip"
                break

    if short < scale:
        strip_upper = floor_div_sqrt(long, scale * scale - short * short) + 1
        if strip_upper < upper:
            upper = strip_upper
            source = "ordered_center_strip"

    if short < scale and 2 * short * short >= scale * scale:
        if long * short < scale * scale and 2 < upper:
            upper = 2
            source = "wide_three_sheared_threshold"
        if (
            below_reciprocal_plus_disk_threshold(short, long, scale)
            and 3 < upper
        ):
            upper = 3
            source = "wide_four_sheared_threshold"
        for forbidden_count in range(5, upper + 1):
            if below_wide_sheared_threshold(short, long, scale, forbidden_count):
                upper = forbidden_count - 1
                source = "wide_sheared_parity_strip"
                break

    four_strip_certificate = four_strip_interval_certificate(short, long, scale)
    if four_strip_certificate is not None and upper > 3:
        upper = 3
        source = (
            "four_strip_interval:"
            f"{four_strip_certificate[0]}x{four_strip_certificate[1]}"
        )

    if (scale + 2 * short) * (scale + 2 * short) <= 2 * scale * scale:
        very_narrow_upper = isqrt(diagonal_squared) // scale + 1
        if very_narrow_upper < upper:
            upper = very_narrow_upper
            source = "exact_very_narrow_strip"

    if (
        short <= scale
        and (short + scale) * (short + scale) <= 2 * scale * scale
    ):
        disk_chord = ceil_sqrt(scale * scale - short * short)
        chord_upper = max(1, ((long - disk_chord) // scale) + 2)
        if chord_upper < upper:
            upper = chord_upper
            source = "middle_line_chord_strip"

    if (
        0 < short <= scale
        and (short + scale) * (short + scale) > 2 * scale * scale
    ):
        # The middle-line proof still works when the middle chord length is
        # bounded below by sqrt(2)-w rather than by 1.  To rule out n centers
        # we check
        #   h < sqrt(1-w^2) + (n-2)(sqrt(2)-w)
        # exactly after multiplying by scale.
        disk_radicand = scale * scale - short * short
        for forbidden_count in range(2, upper + 1):
            middle_count = forbidden_count - 2
            if less_than_sum_of_square_roots(
                long + middle_count * short,
                disk_radicand,
                2 * middle_count * middle_count * scale * scale,
            ):
                upper = forbidden_count - 1
                source = "middle_line_offset_chord_strip"
                break

    if include_cell_cover and upper > 5:
        targeted_cell_cover = targeted_cell_cover_bound(i, j, scale)
        if targeted_cell_cover is not None and targeted_cell_cover[0] < upper:
            upper, source = targeted_cell_cover

    if include_cell_cover and upper > 5:
        cell_cover = small_cell_cover_bound(i, j, scale)
        if cell_cover is not None and cell_cover[0] < upper:
            upper, source = cell_cover

    return upper, source


def initial_lower_bound(i: int, j: int, scale: int) -> tuple[int, str]:
    lower = (i // scale + 1) * (j // scale + 1)
    source = "axis_grid"

    if i * i + j * j >= scale * scale and lower < 2:
        lower = 2
        source = "two_corners"

    diagonal_chain = isqrt(i * i + j * j) // scale + 1
    if diagonal_chain > lower:
        lower = diagonal_chain
        source = "diagonal_chain"

    short = min(i, j)
    long = max(i, j)
    if (
        0 < short <= scale
        and 2 * short * short >= scale * scale
        and long * short >= scale * scale
        and lower < 3
    ):
        lower = 3
        source = "three_square_sheared_l"

    if (
        long * long >= 2 * scale * scale
        and (2 * short + long) * (2 * short + long) >= 8 * scale * scale
        and lower < 3
    ):
        lower = 3
        source = "three_square_side_midpoint"

    max_chain_gaps = isqrt(2 * long * long) // scale + 2
    for gaps in range(1, max_chain_gaps + 1):
        if (
            gaps * gaps * scale * scale <= 2 * long * long
            and 2 * gaps * gaps * scale * scale <= (long + gaps * short) ** 2
        ):
            candidate = gaps + 1
            if candidate > lower:
                lower = candidate
                source = "alternating_45_chain"

    layered_width = ceil_div_sqrt_units(4 * scale, 5)
    layered_height = ceil_sqrt(5 * scale * scale)
    if (
        (
            (i >= layered_width and j >= layered_height)
            or (i >= layered_height and j >= layered_width)
        )
        and lower < 7
    ):
        lower = 7
        source = "seven_square_layered_rows"

    for (
        layered_source,
        count,
        width_numerator,
        height_numerator,
    ) in LAYERED_45_ROW_BOUNDS:
        width = ceil_div_sqrt_units(width_numerator * scale, 8)
        height = ceil_div_sqrt_units(height_numerator * scale, 8)
        if (
            (
                (i >= width and j >= height)
                or (i >= height and j >= width)
            )
            and lower < count
        ):
            lower = count
            source = layered_source

    if 0 < short <= scale:
        chain_rows = (short * long) // (scale * scale)
        odd_chain = 2 * chain_rows + 1
        if odd_chain > lower:
            lower = odd_chain
            source = "two_column_odd_chain"

    def sheared_grid(width: int, height: int, rows: int, columns: int) -> bool:
        if rows < 2 or columns < 2 or height <= 0:
            return False
        row_span = (rows - 1) * scale
        column_span = (columns - 1) * scale
        if height >= row_span:
            return width >= column_span
        required_numerator = (rows - 1) * (columns - 1) * scale * scale
        remainder = width * height - required_numerator
        return (
            remainder >= 0
            and remainder * remainder
            >= height * height * (row_span * row_span - height * height)
        )

    for rows in range(2, MAX_SHEARED_GRID_ROWS + 1):
        for columns in range(2, MAX_SHEARED_GRID_COLUMNS + 1):
            candidate = rows * columns
            if candidate <= lower:
                continue
            if sheared_grid(i, j, rows, columns) or sheared_grid(
                j, i, rows, columns
            ):
                lower = candidate
                source = f"sheared_grid:{rows}x{columns}"

    if (
        i > 0
        and j > 0
        and i * i * j * j >= scale * scale * (i * i + j * j)
        and lower < 5
    ):
        lower = 5
        source = "five_square_corner_center"

    for x_cells in range(1, i // scale + 1):
        for y_cells in range(1, j // scale + 1):
            # Tile the rectangle into x_cells*y_cells subrectangles and use the
            # corner-centre construction in every tile with a common
            # orientation.  For cell dimensions u=i/(x_cells*scale) and
            # v=j/(y_cells*scale), the condition is 1/u^2 + 1/v^2 <= 1.
            if (
                x_cells * x_cells * scale * scale * j * j
                + y_cells * y_cells * scale * scale * i * i
                <= i * i * j * j
            ):
                candidate = (x_cells + 1) * (y_cells + 1) + x_cells * y_cells
                if candidate > lower:
                    lower = candidate
                    source = f"tiled_corner_center:{x_cells}x{y_cells}"

    return lower, source


def lattice_source(kind: str, d: int, p: int, q: int) -> str:
    return f"lattice_{kind}:D={d},w=({p},{q})"


def exact_coset_table(
    p: int, q: int, d: int, m_max: int, n_max: int
) -> list[list[int]]:
    """Return max exact coset counts for all grid rectangles.

    The color key is the pair

        (p*x + q*y, -q*x + p*y) mod d,

    whose kernel is the integer lattice generated by (p,q) and (-q,p).
    Therefore the largest color class in [0,m] x [0,n] is exactly the largest
    sampled coset count for this orientation and sample grid.
    """

    colors_by_y = [
        [((p * x + q * y) % d) * d + ((-q * x + p * y) % d) for x in range(m_max + 1)]
        for y in range(n_max + 1)
    ]
    table = [[0] * (n_max + 1) for _ in range(m_max + 1)]

    for m in range(m_max + 1):
        counts: dict[int, int] = {}
        max_count = 0
        for n in range(n_max + 1):
            for x in range(m + 1):
                color = colors_by_y[n][x]
                count = counts.get(color, 0) + 1
                counts[color] = count
                if count > max_count:
                    max_count = count
            table[m][n] = max_count

    return table


def build_lower_tables(
    config: BoundSourceConfig, reps: dict[int, tuple[int, int]]
) -> tuple[list[list[int]], list[list[str]]]:
    size = config.max_index + 1
    lower = [[0] * size for _ in range(size)]
    lower_source = [[""] * size for _ in range(size)]

    for i in range(size):
        for j in range(i, size):
            value, source = initial_lower_bound(i, j, config.scale)
            lower[i][j] = lower[j][i] = value
            lower_source[i][j] = lower_source[j][i] = source

    for d, (p, q) in reps.items():
        values = [
            floor_scaled_sqrt(index, d, config.scale) + 1
            for index in range(size)
        ]
        source = lattice_source("average", d, p, q)
        for i in range(size):
            vi = values[i]
            for j in range(i, size):
                candidate = ceil_div(vi * values[j], d)
                if candidate > lower[i][j]:
                    lower[i][j] = lower[j][i] = candidate
                    lower_source[i][j] = lower_source[j][i] = source

        if d <= config.exact_d_max:
            exact_source = lattice_source("exact", d, p, q)
            m_values = [value - 1 for value in values]
            table = exact_coset_table(p, q, d, max(m_values), max(m_values))
            for i in range(size):
                mi = m_values[i]
                for j in range(i, size):
                    candidate = table[mi][m_values[j]]
                    if candidate > lower[i][j]:
                        lower[i][j] = lower[j][i] = candidate
                        lower_source[i][j] = lower_source[j][i] = exact_source

    return lower, lower_source


def add_certified_lower(
    certified: dict[tuple[int, int], tuple[int, str]],
    key: tuple[int, int],
    value: int,
    source: str,
) -> None:
    previous = certified.get(key)
    if previous is None or value > previous[0]:
        certified[key] = (value, source)


def decimal_value(value: object) -> Decimal:
    if isinstance(value, Decimal):
        return value
    return Decimal(str(value))


def fraction_value(value: object) -> Fraction:
    if isinstance(value, Fraction):
        return value
    if isinstance(value, Decimal):
        return Fraction(value)
    return Fraction(str(value))


def ceil_scaled(value: Decimal, scale: int) -> int:
    return int((value * scale).to_integral_value(rounding=ROUND_CEILING))


def ceil_scaled_projection_span(span: Decimal, norm_square: int, scale: int) -> int:
    """Return ceil(scale * span / sqrt(norm_square)) for a nonnegative span."""

    if span < 0:
        raise ValueError("projection span must be nonnegative")
    if span == 0:
        return 0

    scaled = span * Decimal(scale)
    estimate = int(
        (scaled / Decimal(norm_square).sqrt()).to_integral_value(
            rounding=ROUND_CEILING
        )
    )
    while Decimal(estimate * estimate * norm_square) < scaled * scaled:
        estimate += 1
    while estimate > 0 and Decimal((estimate - 1) * (estimate - 1) * norm_square) >= (
        scaled * scaled
    ):
        estimate -= 1
    return estimate


def add_witness_subset_lowers(
    certified: dict[tuple[int, int], tuple[int, str]],
    certificate_path: Path,
    certificate: dict[str, object],
    config: BoundSourceConfig,
) -> None:
    witness_path = Path(str(certificate["witness"]))
    if not witness_path.exists():
        raise SystemExit(f"certified witness is missing: {witness_path}")

    with witness_path.open() as file:
        witness = json.load(file, parse_float=Decimal)

    points = [
        (decimal_value(square["x"]), decimal_value(square["y"]))
        for square in witness["squares"]
    ]
    xs = sorted({x for x, _ in points})
    ys = sorted({y for _, y in points})
    source = f"witness_subset:{certificate_path.name}"

    for left in xs:
        for right in xs:
            if right < left:
                continue
            width_index = ceil_scaled(right - left, config.scale)
            if width_index > config.max_index:
                continue
            x_filtered = [(x, y) for x, y in points if left <= x <= right]
            for bottom in ys:
                for top in ys:
                    if top < bottom:
                        continue
                    height_index = ceil_scaled(top - bottom, config.scale)
                    if height_index > config.max_index:
                        continue
                    count = sum(1 for _, y in x_filtered if bottom <= y <= top)
                    if count == 0:
                        continue
                    add_certified_lower(
                        certified,
                        (width_index, height_index),
                        count,
                        source,
                    )


def add_rotated_witness_subset_lowers(
    certified: dict[tuple[int, int], tuple[int, str]],
    certificate_path: Path,
    certificate: dict[str, object],
    config: BoundSourceConfig,
) -> None:
    witness_path = Path(str(certificate["witness"]))
    if not witness_path.exists():
        raise SystemExit(f"certified witness is missing: {witness_path}")

    with witness_path.open() as file:
        witness = json.load(file, parse_float=Decimal)

    points = [
        (decimal_value(square["x"]), decimal_value(square["y"]))
        for square in witness["squares"]
    ]
    if len(points) < 2:
        return

    for p, q in ROTATED_WITNESS_DIRECTIONS:
        norm_square = p * p + q * q
        projected = [(p * x + q * y, -q * x + p * y) for x, y in points]
        xs = sorted({x for x, _ in projected})
        source = f"rotated_witness_subset:{certificate_path.name}:dir={p},{q}"

        for left in xs:
            for right in xs:
                if right < left:
                    continue
                width_index = ceil_scaled_projection_span(
                    right - left, norm_square, config.scale
                )
                if width_index > config.max_index:
                    continue
                y_values = sorted(y for x, y in projected if left <= x <= right)
                for bottom_index, bottom in enumerate(y_values):
                    for top_index, top in enumerate(
                        y_values[bottom_index:], start=bottom_index
                    ):
                        height_index = ceil_scaled_projection_span(
                            top - bottom, norm_square, config.scale
                        )
                        if height_index > config.max_index:
                            continue
                        count = top_index - bottom_index + 1
                        if count == 0:
                            continue
                        for key in {
                            (width_index, height_index),
                            (height_index, width_index),
                        }:
                            add_certified_lower(certified, key, count, source)


def read_certified_lowers(config: BoundSourceConfig) -> dict[tuple[int, int], tuple[int, str]]:
    certified: dict[tuple[int, int], tuple[int, str]] = {}
    if not config.cert_dir.exists():
        return certified

    for path in sorted(config.cert_dir.glob("*.json")):
        with path.open() as file:
            certificate = json.load(file)
        if not certificate.get("valid"):
            continue
        if int(certificate["scale"]) != config.scale:
            continue

        a_index = int(certificate["a_index"])
        b_index = int(certificate["b_index"])
        n = int(certificate["n"])
        source = f"certified_witness:{path.name}"
        for key in {(a_index, b_index), (b_index, a_index)}:
            add_certified_lower(certified, key, n, source)
        add_witness_subset_lowers(certified, path, certificate, config)

    return certified


def read_rotated_witness_subset_lowers(
    config: BoundSourceConfig,
) -> dict[tuple[int, int], tuple[int, str]]:
    certified: dict[tuple[int, int], tuple[int, str]] = {}
    if not config.cert_dir.exists():
        return certified

    for path in sorted(config.cert_dir.glob("*.json")):
        with path.open() as file:
            certificate = json.load(file)
        if not certificate.get("valid"):
            continue
        if int(certificate["scale"]) != config.scale:
            continue
        add_rotated_witness_subset_lowers(certified, path, certificate, config)

    return certified


def add_sat_upper(
    sat_uppers: dict[tuple[int, int], tuple[int, str]],
    key: tuple[int, int],
    value: int,
    source: str,
) -> None:
    previous = sat_uppers.get(key)
    if previous is None or value < previous[0]:
        sat_uppers[key] = (value, source)


def exact_scaled_index(value: object, scale: int, path: Path, field: str) -> int:
    scaled = fraction_value(value) * scale
    if scaled.denominator != 1:
        raise SystemExit(
            f"{path}: SAT certificate field {field}={value!r} is not on "
            f"the 1/{scale} atlas grid"
        )
    return scaled.numerator


def read_sat_upper_certificates(
    config: BoundSourceConfig,
) -> dict[tuple[int, int], tuple[int, str]]:
    sat_uppers: dict[tuple[int, int], tuple[int, str]] = {}
    if not config.sat_cert_dir.exists():
        return sat_uppers

    for path in sorted(config.sat_cert_dir.glob("*.json")):
        with path.open() as file:
            certificate = json.load(file, parse_float=Decimal)

        if certificate.get("status") != "unsat":
            raise SystemExit(f"{path}: SAT certificate status is not unsat")
        if certificate.get("reason") == "atlas_full_rectangle":
            raise SystemExit(
                f"{path}: refusing circular SAT certificate from full-atlas upper bound"
            )

        a_index = exact_scaled_index(certificate["a"], config.scale, path, "a")
        b_index = exact_scaled_index(certificate["b"], config.scale, path, "b")
        if a_index > config.max_index or b_index > config.max_index:
            continue

        target_n = int(certificate["n"])
        if target_n <= 0:
            raise SystemExit(f"{path}: target n must be positive")
        upper = target_n - 1
        recorded_upper = certificate.get("target_upper_bound")
        if recorded_upper is not None and int(recorded_upper) != upper:
            raise SystemExit(f"{path}: target_upper_bound does not equal n - 1")
        source = f"sat_certificate:{path.name}"
        add_sat_upper(sat_uppers, (a_index, b_index), upper, source)

    return sat_uppers


def floor_scaled(value: Decimal, scale: int) -> int:
    return int((value * scale).to_integral_value(rounding=ROUND_FLOOR))


def contained_grid_lower(i: int, j: int, scale: int) -> tuple[int, str]:
    return (i // scale) * (j // scale), "contained_axis_grid"


def contained_area_upper(i: int, j: int, scale: int) -> tuple[int, str]:
    if min(i, j) < scale:
        return 0, "side_lt_one"
    return (i * j) // (scale * scale), "area"


def contained_multiline_strip_upper(i: int, j: int, scale: int) -> tuple[int, str] | None:
    short = min(i, j)
    long = max(i, j)
    for line_count in range(1, 16):
        # short/scale <= sqrt(2) + line_count * (sqrt(2) - 1)
        # is equivalent, after moving the rational term to the left and
        # squaring positive sides, to this integer inequality.
        left = short + line_count * scale
        right_square = 2 * (line_count + 1) * (line_count + 1) * scale * scale
        if left * left <= right_square:
            return line_count * (long // scale), f"contained_multiline_strip:{line_count}"
    return None


def contained_two_thirds_strip_upper(i: int, j: int, scale: int) -> tuple[int, str] | None:
    short = min(i, j)
    long = max(i, j)
    if 2 * short <= 5 * scale:
        return (2 * long) // scale, "contained_two_thirds_strip"
    return None


def contained_two_thirds_chord_upper(i: int, j: int, scale: int) -> tuple[int, str] | None:
    short = min(i, j)
    long = max(i, j)
    if short >= 3 * scale:
        return None

    # For w = short/scale <= 3, two vertical lines at w/3 and 2w/3 collect
    # total chord length at least min(1, 2 sqrt(2) - 2w/3) from every contained
    # unit square.  The first branch is the range where this lower bound is 1.
    if (2 * short + 3 * scale) * (2 * short + 3 * scale) <= 72 * scale * scale:
        return (2 * long) // scale, "contained_two_thirds_chord"

    denominator = 18 * scale * scale - short * short
    rational = Fraction(3 * long * short, denominator)
    coefficient = Fraction(9 * long * scale, denominator)
    return qsqrt_floor(rational, coefficient, 2), "contained_two_thirds_chord"


def contained_equal_spaced_chord_one_way(
    span: int, line_length: int, scale: int, line_count: int
) -> int | None:
    gap_count = line_count + 1
    if span >= gap_count * scale:
        return None

    # With line_count equally spaced parallel lines, the spacing is
    # D = span / (gap_count * scale).  Every contained square contributes total
    # chord length at least min(1, 2 sqrt(2) - 2D) to these lines.
    if (2 * span + gap_count * scale) * (
        2 * span + gap_count * scale
    ) <= 8 * gap_count * gap_count * scale * scale:
        return (line_count * line_length) // scale

    denominator = 2 * (2 * gap_count * gap_count * scale * scale - span * span)
    rational = Fraction(line_count * gap_count * line_length * span, denominator)
    coefficient = Fraction(
        line_count * gap_count * gap_count * line_length * scale, denominator
    )
    return qsqrt_floor(rational, coefficient, 2)


def contained_equal_spaced_chord_upper(i: int, j: int, scale: int) -> tuple[int, str] | None:
    best: tuple[int, str] | None = None
    for span, line_length, axis in ((i, j, "x"), (j, i, "y")):
        for line_count in range(1, 9):
            upper = contained_equal_spaced_chord_one_way(
                span, line_length, scale, line_count
            )
            if upper is None:
                continue
            if best is None or upper < best[0]:
                best = (upper, f"contained_equal_spaced_chord:{axis}:{line_count}")
    return best


def contained_combined_chord_upper(i: int, j: int, scale: int) -> tuple[int, str] | None:
    best: tuple[int, str] | None = None
    for tight_span, tight_length, loose_span, loose_length, axis in (
        (i, j, j, i, "x"),
        (j, i, i, j, "y"),
    ):
        for tight_count in range(1, 9):
            if 100 * tight_span > 81 * (tight_count + 1) * scale:
                continue
            for loose_count in range(1, 9):
                if 100 * loose_span > 99 * (loose_count + 1) * scale:
                    continue
                capacity_units = tight_count * tight_length + loose_count * loose_length
                upper = (20 * capacity_units) // (39 * scale)
                if best is None or upper < best[0]:
                    best = (
                        upper,
                        f"contained_combined_chord:{axis}:{tight_count},{loose_count}",
                    )
    return best


def nagamochi_parameter(index: int, scale: int) -> tuple[int, int, bool]:
    """Return the one-sided parameter data for Nagamochi's rectangle theorem.

    Nagamochi's theorem applies to rectangles with side lengths strictly less
    than theorem parameters a,b >= 2.  For an atlas side A=index/scale, the
    best parameter is therefore:

    * a=2, attained, when A<2;
    * a -> A from above, when A>=2.

    The second component is the value of ceil(a) on that limiting side.  At an
    integer A>=2 this is floor(A)+1, because the parameter must be strictly
    larger than A.
    """

    two = 2 * scale
    if index < two:
        return two, 2, True
    if index % scale == 0:
        return index, index // scale + 1, False
    return index, ceil_div(index, scale), False


def contained_nagamochi_upper(i: int, j: int, scale: int) -> tuple[int, str]:
    p, ceil_a, attained_a = nagamochi_parameter(i, scale)
    q, ceil_b, attained_b = nagamochi_parameter(j, scale)
    scale_squared = scale * scale

    # F = ab - (a + 1 - ceil(a)) - (b + 1 - ceil(b)), represented with
    # denominator scale^2 at the limiting theorem parameters.
    numerator = (
        p * q
        - scale * (p + scale - ceil_a * scale)
        - scale * (q + scale - ceil_b * scale)
    )
    if attained_a and attained_b:
        # Here both atlas sides are strictly below 2, so the theorem parameters
        # a=b=2 are actually available and give S_max < F.
        upper = ceil_div(numerator, scale_squared) - 1
    else:
        # Otherwise the displayed F is only an infimum over admissible
        # parameters approached from above.  An integer bounded by F+epsilon
        # for every epsilon>0 is at most floor(F).
        upper = numerator // scale_squared
    return upper, "nagamochi_rectangle"


def contained_upper_bound(i: int, j: int, scale: int) -> tuple[int, str]:
    upper, source = contained_area_upper(i, j, scale)
    strip = contained_multiline_strip_upper(i, j, scale)
    if strip is not None and strip[0] < upper:
        upper, source = strip
    two_thirds_strip = contained_two_thirds_strip_upper(i, j, scale)
    if two_thirds_strip is not None and two_thirds_strip[0] < upper:
        upper, source = two_thirds_strip
    two_thirds_chord = contained_two_thirds_chord_upper(i, j, scale)
    if two_thirds_chord is not None and two_thirds_chord[0] < upper:
        upper, source = two_thirds_chord
    equal_spaced_chord = contained_equal_spaced_chord_upper(i, j, scale)
    if equal_spaced_chord is not None and equal_spaced_chord[0] < upper:
        upper, source = equal_spaced_chord
    combined_chord = contained_combined_chord_upper(i, j, scale)
    if combined_chord is not None and combined_chord[0] < upper:
        upper, source = combined_chord
    nagamochi_upper, nagamochi_source = contained_nagamochi_upper(i, j, scale)
    if nagamochi_upper < upper:
        return nagamochi_upper, nagamochi_source
    return upper, source


def read_s_witness_bounds(
    config: BoundSourceConfig,
) -> tuple[
    dict[tuple[int, int], tuple[int, str]],
    dict[tuple[int, int], tuple[int, str]],
    int,
    int,
]:
    """Read imported S_max witnesses and proved square-side thresholds."""

    lowers: dict[tuple[int, int], tuple[int, str]] = {}
    uppers: dict[tuple[int, int], tuple[int, str]] = {}
    witness_count = 0
    proved_count = 0
    if not config.s_witness_manifest.exists():
        return lowers, uppers, witness_count, proved_count

    with config.s_witness_manifest.open(newline="") as file:
        for raw in csv.DictReader(file):
            n = int(raw["n"])
            side = decimal_value(raw["side"])
            side_index = ceil_scaled(side, config.scale)
            source = f"s_witness:{config.s_witness_manifest.parent.name}:{n}"
            if side_index <= config.max_index:
                add_certified_lower(lowers, (side_index, side_index), n, source)
                witness_count += 1

            if raw.get("proved", "").strip().lower() == "true":
                proved_count += 1
                below_index = threshold_below_index(side, config.scale)
                if 0 <= below_index <= config.max_index:
                    upper = n - 1
                    upper_source = (
                        f"s_square_threshold:{config.s_witness_manifest.parent.name}:{n}"
                    )
                    add_sat_upper(
                        uppers,
                        (below_index, below_index),
                        upper,
                        upper_source,
                    )

    return lowers, uppers, witness_count, proved_count


def threshold_below_index(side: Decimal, scale: int) -> int:
    below_index = floor_scaled(side, scale)
    if Decimal(below_index) / Decimal(scale) >= side:
        below_index -= 1
    return below_index


def threshold_below_sqrt2_shift_index(
    side: Decimal, scale: int, max_index: int
) -> int:
    """Return largest grid index i with i/scale + sqrt(2) < side."""

    decimal_scale = Decimal(scale)
    two = Decimal(2)
    for index in range(min(max_index, floor_scaled(side, scale)), -1, -1):
        remainder = side - Decimal(index) / decimal_scale
        if remainder > 0 and remainder * remainder > two:
            return index
    return -1


def read_s_literature_thresholds(
    config: BoundSourceConfig,
) -> tuple[dict[tuple[int, int], tuple[int, str]], int]:
    """Read standalone lower bounds for square-in-square thresholds.

    A row with n and side means s(n) >= side, hence every smaller square has
    S_max <= n - 1.  These are upper-bound inputs only; witnesses live in the
    Kingbird manifest or in certified contained-packing JSON files.
    """

    uppers: dict[tuple[int, int], tuple[int, str]] = {}
    threshold_count = 0
    if not config.s_thresholds_path.exists():
        return uppers, threshold_count

    with config.s_thresholds_path.open(newline="") as file:
        for raw in csv.DictReader(file):
            n = int(raw["n"])
            side = decimal_value(raw["side"])
            below_index = threshold_below_index(side, config.scale)
            if 0 <= below_index <= config.max_index:
                source_name = raw.get("source", "").strip() or config.s_thresholds_path.stem
                add_sat_upper(
                    uppers,
                    (below_index, below_index),
                    n - 1,
                    f"s_literature_threshold:{source_name}:{n}",
                )
                threshold_count += 1

    return uppers, threshold_count


def read_shifted_s_square_threshold_n_uppers(
    config: BoundSourceConfig,
) -> tuple[dict[tuple[int, int], tuple[int, str]], int]:
    """Read S-square thresholds as shifted N_max upper bounds.

    If S_max(t,t) <= n-1 for every square side below a threshold T, then
    N_max(a,b) <= n-1 whenever a+sqrt(2) < T and b+sqrt(2) < T.
    """

    uppers: dict[tuple[int, int], tuple[int, str]] = {}
    threshold_count = 0

    if config.s_witness_manifest.exists():
        with config.s_witness_manifest.open(newline="") as file:
            for raw in csv.DictReader(file):
                if raw.get("proved", "").strip().lower() != "true":
                    continue
                n = int(raw["n"])
                side = decimal_value(raw["side"])
                below_index = threshold_below_sqrt2_shift_index(
                    side, config.scale, config.max_index
                )
                if below_index >= 0:
                    add_sat_upper(
                        uppers,
                        (below_index, below_index),
                        n - 1,
                        f"n_shifted_s_square_threshold:"
                        f"{config.s_witness_manifest.parent.name}:{n}",
                    )
                    threshold_count += 1

    if config.s_thresholds_path.exists():
        with config.s_thresholds_path.open(newline="") as file:
            for raw in csv.DictReader(file):
                n = int(raw["n"])
                side = decimal_value(raw["side"])
                below_index = threshold_below_sqrt2_shift_index(
                    side, config.scale, config.max_index
                )
                if below_index >= 0:
                    source_name = (
                        raw.get("source", "").strip() or config.s_thresholds_path.stem
                    )
                    add_sat_upper(
                        uppers,
                        (below_index, below_index),
                        n - 1,
                        f"n_shifted_s_literature_threshold:{source_name}:{n}",
                    )
                    threshold_count += 1

    return uppers, threshold_count


def read_s_certified_lowers(
    config: BoundSourceConfig,
) -> dict[tuple[int, int], tuple[int, str]]:
    certified: dict[tuple[int, int], tuple[int, str]] = {}
    if not config.s_cert_dir.exists():
        return certified

    for path in sorted(config.s_cert_dir.glob("*.json")):
        with path.open() as file:
            certificate = json.load(file)
        if not certificate.get("valid"):
            continue
        if not certificate.get("contained"):
            raise SystemExit(f"{path}: S certificate is not marked contained")
        if int(certificate["scale"]) != config.scale:
            continue

        a_index = int(certificate["a_index"])
        b_index = int(certificate["b_index"])
        if a_index > config.max_index or b_index > config.max_index:
            continue
        n = int(certificate["n"])
        source = f"s_certified_witness:{path.name}"
        for key in {(a_index, b_index), (b_index, a_index)}:
            add_certified_lower(certified, key, n, source)

    return certified


def read_s_unavoidable_uppers(
    config: BoundSourceConfig,
) -> tuple[dict[tuple[int, int], tuple[int, str]], int]:
    uppers: dict[tuple[int, int], tuple[int, str]] = {}
    certificate_count = 0
    if not config.s_unavoidable_cert_dir.exists():
        return uppers, certificate_count

    for path in sorted(config.s_unavoidable_cert_dir.glob("*.json")):
        with path.open() as file:
            certificate = json.load(file, parse_float=Decimal)
        if not certificate.get("valid"):
            continue
        kind = certificate.get("certificate_kind")
        if kind in (
            "conditional_unavoidable_set_v1",
            "halfplane_unavoidable_set_v1",
        ):
            continue
        if kind not in ("unavoidable_set_v1", "weighted_unavoidable_set_v1"):
            raise SystemExit(f"{path}: unexpected S unavoidable certificate kind")
        if kind == "weighted_unavoidable_set_v1":
            numerator = int(certificate["weight_numerator_total"])
            denominator = int(certificate["denominator"])
            if denominator <= 0 or numerator <= 0:
                raise SystemExit(f"{path}: invalid weighted certificate weights")
            if int(certificate["upper_bound"]) != numerator // denominator:
                raise SystemExit(
                    f"{path}: weighted certificate upper bound does not match weights"
                )
        if int(certificate["scale"]) != config.scale:
            continue

        a_index = int(certificate["strict_below_a_index"])
        b_index = int(certificate["strict_below_b_index"])
        if a_index > config.max_index or b_index > config.max_index:
            continue
        upper = int(certificate["upper_bound"])
        source = f"s_unavoidable:{path.name}"
        for key in {(a_index, b_index), (b_index, a_index)}:
            add_sat_upper(uppers, key, upper, source)
        certificate_count += 1

    return uppers, certificate_count
