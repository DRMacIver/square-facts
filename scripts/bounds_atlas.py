#!/usr/bin/env python3
"""Update persistent grids of currently known bounds for N_max(a,b) and S_max(a,b).

The atlas is a snapshot of rigorous bounds, not a claim of optimality.  The
default update loads the persistent CSV rows, closes them under consistency
rules, and preserves any stronger lower or upper bounds already present.
Importing certificates, witnesses, theorem/formula bounds, and expensive direct
bound families is handled by separate one-off update tools.

For N_max, upper bounds come from the center-bound theorem, diameter-cover
obstructions, three-square thin-rectangle and area-diameter obstructions,
ordered-strip bounds, SAT certificates, and subadditivity propagation.  Lower
bounds come from explicit center constructions.

For S_max, lower bounds come from contained axis-aligned grids and imported
square-in-square witnesses.  Upper bounds come from area, Nagamochi's
rectangle bound, proved square-side thresholds, standalone literature
thresholds, unavoidable-set certificates, and the relationship with N_max.
The two atlases are propagated together using the elementary inequalities
relating N_max and S_max.
"""

from __future__ import annotations

import argparse
import csv
import json
from collections import Counter
from dataclasses import dataclass
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR
from functools import cache
from math import isqrt
from pathlib import Path

import numpy as np


MAX_SHEARED_GRID_ROWS = 12
MAX_SHEARED_GRID_COLUMNS = 12


@dataclass(frozen=True)
class AtlasConfig:
    scale: int
    max_index: int
    d_max: int
    exact_d_max: int
    recompute_direct_lowers: bool
    recompute_direct_bounds: bool
    recompute_bound_families: bool
    import_source_bounds: bool
    atlas_path: Path
    s_atlas_path: Path
    report_dir: Path
    s_report_dir: Path
    cert_dir: Path
    sat_cert_dir: Path
    s_witness_manifest: Path
    s_thresholds_path: Path
    s_cert_dir: Path
    s_unavoidable_cert_dir: Path


@dataclass
class AtlasRow:
    a_index: int
    b_index: int
    lower: int
    upper: int
    lower_source: str
    upper_source: str

    def key(self) -> tuple[int, int]:
        return (self.a_index, self.b_index)

    def gap(self) -> int:
        return self.upper - self.lower


@dataclass
class PropagationStats:
    symmetry_lower: int = 0
    symmetry_upper: int = 0
    monotone_lower: int = 0
    monotone_upper: int = 0
    subadditive_upper: int = 0
    top_strip_upper: int = 0
    subadditive_lower: int = 0
    passes: int = 0

    def total_lower(self) -> int:
        return self.symmetry_lower + self.monotone_lower + self.subadditive_lower

    def total_upper(self) -> int:
        return (
            self.symmetry_upper
            + self.monotone_upper
            + self.subadditive_upper
            + self.top_strip_upper
        )

    def add(self, other: "PropagationStats") -> None:
        self.symmetry_lower += other.symmetry_lower
        self.symmetry_upper += other.symmetry_upper
        self.monotone_lower += other.monotone_lower
        self.monotone_upper += other.monotone_upper
        self.subadditive_upper += other.subadditive_upper
        self.top_strip_upper += other.top_strip_upper
        self.subadditive_lower += other.subadditive_lower
        self.passes += other.passes


@dataclass
class SPropagationStats:
    symmetry_lower: int = 0
    symmetry_upper: int = 0
    monotone_lower: int = 0
    monotone_upper: int = 0
    superadditive_lower: int = 0
    superadditive_upper: int = 0
    passes: int = 0

    def total_lower(self) -> int:
        return self.symmetry_lower + self.monotone_lower + self.superadditive_lower

    def total_upper(self) -> int:
        return self.symmetry_upper + self.monotone_upper + self.superadditive_upper

    def add(self, other: "SPropagationStats") -> None:
        self.symmetry_lower += other.symmetry_lower
        self.symmetry_upper += other.symmetry_upper
        self.monotone_lower += other.monotone_lower
        self.monotone_upper += other.monotone_upper
        self.superadditive_lower += other.superadditive_lower
        self.superadditive_upper += other.superadditive_upper
        self.passes += other.passes


@dataclass
class CrossPropagationStats:
    n_from_s_lower: int = 0
    n_boundary_from_s_lower: int = 0
    s_from_n_lower: int = 0
    s_from_n_upper: int = 0
    s_from_same_n_upper: int = 0

    def total_lower(self) -> int:
        return (
            self.n_from_s_lower
            + self.n_boundary_from_s_lower
            + self.s_from_n_lower
        )

    def total_upper(self) -> int:
        return self.s_from_n_upper + self.s_from_same_n_upper

    def total(self) -> int:
        return self.total_lower() + self.total_upper()

    def add(self, other: "CrossPropagationStats") -> None:
        self.n_from_s_lower += other.n_from_s_lower
        self.n_boundary_from_s_lower += other.n_boundary_from_s_lower
        self.s_from_n_lower += other.s_from_n_lower
        self.s_from_n_upper += other.s_from_n_upper
        self.s_from_same_n_upper += other.s_from_same_n_upper


@dataclass
class JointPropagationStats:
    n: PropagationStats
    s: SPropagationStats
    cross: CrossPropagationStats
    passes: int = 0


def ceil_div(numerator: int, denominator: int) -> int:
    return -(-numerator // denominator)


def decimal(index: int, scale: int) -> str:
    whole, frac = divmod(index, scale)
    width = len(str(scale - 1))
    return f"{whole}.{frac:0{width}d}"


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


def ceil_sqrt(value: int) -> int:
    root = isqrt(value)
    if root * root == value:
        return root
    return root + 1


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


@cache
def cell_cover_bound(
    i: int, j: int, scale: int, columns: int, rows: int
) -> int | None:
    """Upper bound from a uniform cell cover and center-distance incompatibility."""

    if i * i * rows * rows + j * j * columns * columns >= (
        scale * scale * columns * columns * rows * rows
    ):
        return None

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
        short < scale
        and long * long < 4 * (scale * scale - short * short)
        and upper > 2
    ):
        upper = 2
        source = "three_center_strip"

    if short < scale:
        strip_upper = floor_div_sqrt(long, scale * scale - short * short) + 1
        if strip_upper < upper:
            upper = strip_upper
            source = "ordered_center_strip"

    if (
        short <= scale
        and (short + scale) * (short + scale) <= 2 * scale * scale
    ):
        disk_chord = ceil_sqrt(scale * scale - short * short)
        chord_upper = max(1, ((long - disk_chord) // scale) + 2)
        if chord_upper < upper:
            upper = chord_upper
            source = "middle_line_chord_strip"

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
    config: AtlasConfig, reps: dict[int, tuple[int, int]]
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


FIELDNAMES = [
    "a",
    "b",
    "a_index",
    "b_index",
    "lower",
    "upper",
    "gap",
    "lower_source",
    "upper_source",
]


def read_existing_atlas(path: Path) -> dict[tuple[int, int], AtlasRow]:
    if not path.exists():
        return {}

    rows: dict[tuple[int, int], AtlasRow] = {}
    with path.open(newline="") as file:
        reader = csv.DictReader(file)
        for raw in reader:
            row = AtlasRow(
                a_index=int(raw["a_index"]),
                b_index=int(raw["b_index"]),
                lower=int(raw["lower"]),
                upper=int(raw["upper"]),
                lower_source=raw["lower_source"],
                upper_source=raw["upper_source"],
            )
            rows[row.key()] = row
    return rows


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


def ceil_scaled(value: Decimal, scale: int) -> int:
    return int((value * scale).to_integral_value(rounding=ROUND_CEILING))


def add_witness_subset_lowers(
    certified: dict[tuple[int, int], tuple[int, str]],
    certificate_path: Path,
    certificate: dict[str, object],
    config: AtlasConfig,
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


def read_certified_lowers(config: AtlasConfig) -> dict[tuple[int, int], tuple[int, str]]:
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
    scaled = decimal_value(value) * scale
    integral = scaled.to_integral_value()
    if scaled != integral:
        raise SystemExit(
            f"{path}: SAT certificate field {field}={value!r} is not on "
            f"the 1/{scale} atlas grid"
        )
    return int(integral)


def read_sat_upper_certificates(
    config: AtlasConfig,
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


def sqrt2_margin_units(scale: int) -> int:
    square = 2 * scale * scale
    root = isqrt(square)
    if root * root == square:
        return root
    return root + 1


def contained_grid_lower(i: int, j: int, scale: int) -> tuple[int, str]:
    return (i // scale) * (j // scale), "contained_axis_grid"


def contained_area_upper(i: int, j: int, scale: int) -> tuple[int, str]:
    if min(i, j) < scale:
        return 0, "side_lt_one"
    return (i * j) // (scale * scale), "area"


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
    nagamochi_upper, nagamochi_source = contained_nagamochi_upper(i, j, scale)
    if nagamochi_upper < upper:
        return nagamochi_upper, nagamochi_source
    return upper, source


def read_s_witness_bounds(
    config: AtlasConfig,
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


def read_s_literature_thresholds(
    config: AtlasConfig,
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


def read_s_certified_lowers(
    config: AtlasConfig,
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
    config: AtlasConfig,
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
        if certificate.get("certificate_kind") != "unavoidable_set_v1":
            raise SystemExit(f"{path}: unexpected S unavoidable certificate kind")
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


def merge_row(existing: AtlasRow | None, candidate: AtlasRow) -> tuple[AtlasRow, bool, bool]:
    if existing is None:
        return candidate, True, True

    row = AtlasRow(
        a_index=candidate.a_index,
        b_index=candidate.b_index,
        lower=existing.lower,
        upper=existing.upper,
        lower_source=existing.lower_source,
        upper_source=existing.upper_source,
    )
    lower_updated = False
    upper_updated = False

    if candidate.lower > row.lower:
        row.lower = candidate.lower
        row.lower_source = candidate.lower_source
        lower_updated = True
    elif candidate.lower == row.lower and not row.lower_source:
        row.lower_source = candidate.lower_source

    if candidate.upper < row.upper:
        row.upper = candidate.upper
        row.upper_source = candidate.upper_source
        upper_updated = True
    elif candidate.upper == row.upper and not row.upper_source:
        row.upper_source = candidate.upper_source

    return row, lower_updated, upper_updated


def row_dict(row: AtlasRow, scale: int) -> dict[str, str | int]:
    return {
        "a": decimal(row.a_index, scale),
        "b": decimal(row.b_index, scale),
        "a_index": row.a_index,
        "b_index": row.b_index,
        "lower": row.lower,
        "upper": row.upper,
        "gap": row.gap(),
        "lower_source": row.lower_source,
        "upper_source": row.upper_source,
    }


def write_rows(path: Path, rows: list[AtlasRow], scale: int) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp_path = path.with_suffix(path.suffix + ".tmp")
    with tmp_path.open("w", newline="") as file:
        writer = csv.DictWriter(file, fieldnames=FIELDNAMES, lineterminator="\n")
        writer.writeheader()
        for row in rows:
            writer.writerow(row_dict(row, scale))
    tmp_path.replace(path)


def set_source_mask(
    source: list[list[str]],
    mask: np.ndarray,
    label: str,
    row_offset: int = 0,
    col_offset: int = 0,
) -> None:
    for row, col in np.argwhere(mask):
        source[int(row) + row_offset][int(col) + col_offset] = label


def set_symmetry_source_mask(
    source: list[list[str]], mask: np.ndarray, label: str
) -> None:
    for row, col in np.argwhere(mask):
        source[int(row)][int(col)] = f"{label}:{int(col)},{int(row)}"


def propagate_consistency(
    lower: list[list[int]],
    lower_source: list[list[str]],
    upper: list[list[int]],
    upper_source: list[list[str]],
    scale: int,
) -> PropagationStats:
    stats = PropagationStats()
    lower_array = np.array(lower, dtype=np.int16)
    upper_array = np.array(upper, dtype=np.int16)
    size = lower_array.shape[0]
    max_passes = 20

    for _ in range(max_passes):
        stats.passes += 1
        before = (stats.total_lower(), stats.total_upper())

        transposed_lower = lower_array.T
        mask = transposed_lower > lower_array
        if mask.any():
            lower_array[mask] = transposed_lower[mask]
            stats.symmetry_lower += int(mask.sum())
            set_symmetry_source_mask(lower_source, mask, "symmetry")

        transposed_upper = upper_array.T
        mask = transposed_upper < upper_array
        if mask.any():
            upper_array[mask] = transposed_upper[mask]
            stats.symmetry_upper += int(mask.sum())
            set_symmetry_source_mask(upper_source, mask, "symmetry")

        prefix_lower = np.maximum.accumulate(
            np.maximum.accumulate(lower_array, axis=0), axis=1
        )
        mask = prefix_lower > lower_array
        if mask.any():
            lower_array[mask] = prefix_lower[mask]
            stats.monotone_lower += int(mask.sum())
            set_source_mask(lower_source, mask, "monotone_lower")

        suffix_upper = np.flip(
            np.minimum.accumulate(
                np.minimum.accumulate(np.flip(upper_array, axis=(0, 1)), axis=0),
                axis=1,
            ),
            axis=(0, 1),
        )
        mask = suffix_upper < upper_array
        if mask.any():
            upper_array[mask] = suffix_upper[mask]
            stats.monotone_upper += int(mask.sum())
            set_source_mask(upper_source, mask, "monotone_upper")

        for split in range(1, size):
            candidate = upper_array[:, [split]] + upper_array[:, : size - split]
            target = upper_array[:, split:]
            mask = candidate < target
            if mask.any():
                target[mask] = candidate[mask]
                stats.subadditive_upper += int(mask.sum())
                set_source_mask(
                    upper_source,
                    mask,
                    f"subadditive_y:{split}+*",
                    col_offset=split,
                )

        for split in range(1, size):
            candidate = upper_array[[split], :] + upper_array[: size - split, :]
            target = upper_array[split:, :]
            mask = candidate < target
            if mask.any():
                target[mask] = candidate[mask]
                stats.subadditive_upper += int(mask.sum())
                set_source_mask(
                    upper_source,
                    mask,
                    f"subadditive_x:{split}+*",
                    row_offset=split,
                )

        # If a width-<1 rectangle gains a point in its top grid strip, all
        # other centers must lie at least sqrt(1-width^2) below it.
        for narrow in range(1, min(size, scale)):
            drop = isqrt(scale * scale - narrow * narrow)
            if drop <= 0:
                continue
            for height in range(1, size):
                lower_height = max(0, height - drop)
                candidate = max(
                    int(upper_array[narrow, height - 1]),
                    1 + int(upper_array[narrow, lower_height]),
                )
                if candidate < upper_array[narrow, height]:
                    upper_array[narrow, height] = candidate
                    stats.top_strip_upper += 1
                    upper_source[narrow][height] = f"top_strip_y:{drop}"

        for split in range(size):
            candidate = lower_array[:, split:] - upper_array[:, [split]]
            target = lower_array[:, : size - split]
            mask = candidate > target
            if mask.any():
                target[mask] = candidate[mask]
                stats.subadditive_lower += int(mask.sum())
                set_source_mask(lower_source, mask, f"subadditive_y_lower:*-{split}")

        for split in range(size):
            candidate = lower_array[split:, :] - upper_array[[split], :]
            target = lower_array[: size - split, :]
            mask = candidate > target
            if mask.any():
                target[mask] = candidate[mask]
                stats.subadditive_lower += int(mask.sum())
                set_source_mask(lower_source, mask, f"subadditive_x_lower:*-{split}")

        transposed_lower = lower_array.T
        mask = transposed_lower > lower_array
        if mask.any():
            lower_array[mask] = transposed_lower[mask]
            stats.symmetry_lower += int(mask.sum())
            set_symmetry_source_mask(lower_source, mask, "symmetry")

        transposed_upper = upper_array.T
        mask = transposed_upper < upper_array
        if mask.any():
            upper_array[mask] = transposed_upper[mask]
            stats.symmetry_upper += int(mask.sum())
            set_symmetry_source_mask(upper_source, mask, "symmetry")

        if before == (stats.total_lower(), stats.total_upper()):
            break
    else:
        raise SystemExit("consistency propagation did not converge")

    for index in range(size):
        lower[index][:] = [int(value) for value in lower_array[index]]
        upper[index][:] = [int(value) for value in upper_array[index]]

    return stats


def propagate_s_consistency(
    lower: list[list[int]],
    lower_source: list[list[str]],
    upper: list[list[int]],
    upper_source: list[list[str]],
) -> SPropagationStats:
    stats = SPropagationStats()
    lower_array = np.array(lower, dtype=np.int16)
    upper_array = np.array(upper, dtype=np.int16)
    size = lower_array.shape[0]
    max_passes = 20

    for _ in range(max_passes):
        stats.passes += 1
        before = (stats.total_lower(), stats.total_upper())

        transposed_lower = lower_array.T
        mask = transposed_lower > lower_array
        if mask.any():
            lower_array[mask] = transposed_lower[mask]
            stats.symmetry_lower += int(mask.sum())
            set_symmetry_source_mask(lower_source, mask, "s_symmetry")

        transposed_upper = upper_array.T
        mask = transposed_upper < upper_array
        if mask.any():
            upper_array[mask] = transposed_upper[mask]
            stats.symmetry_upper += int(mask.sum())
            set_symmetry_source_mask(upper_source, mask, "s_symmetry")

        prefix_lower = np.maximum.accumulate(
            np.maximum.accumulate(lower_array, axis=0), axis=1
        )
        mask = prefix_lower > lower_array
        if mask.any():
            lower_array[mask] = prefix_lower[mask]
            stats.monotone_lower += int(mask.sum())
            set_source_mask(lower_source, mask, "s_monotone_lower")

        suffix_upper = np.flip(
            np.minimum.accumulate(
                np.minimum.accumulate(np.flip(upper_array, axis=(0, 1)), axis=0),
                axis=1,
            ),
            axis=(0, 1),
        )
        mask = suffix_upper < upper_array
        if mask.any():
            upper_array[mask] = suffix_upper[mask]
            stats.monotone_upper += int(mask.sum())
            set_source_mask(upper_source, mask, "s_monotone_upper")

        for split in range(1, size):
            candidate = lower_array[:, [split]] + lower_array[:, : size - split]
            target = lower_array[:, split:]
            mask = candidate > target
            if mask.any():
                target[mask] = candidate[mask]
                stats.superadditive_lower += int(mask.sum())
                set_source_mask(
                    lower_source,
                    mask,
                    f"s_superadditive_y:{split}+*",
                    col_offset=split,
                )

        for split in range(1, size):
            candidate = lower_array[[split], :] + lower_array[: size - split, :]
            target = lower_array[split:, :]
            mask = candidate > target
            if mask.any():
                target[mask] = candidate[mask]
                stats.superadditive_lower += int(mask.sum())
                set_source_mask(
                    lower_source,
                    mask,
                    f"s_superadditive_x:{split}+*",
                    row_offset=split,
                )

        for split in range(size):
            candidate = upper_array[:, split:] - lower_array[:, [split]]
            target = upper_array[:, : size - split]
            mask = candidate < target
            if mask.any():
                target[mask] = candidate[mask]
                stats.superadditive_upper += int(mask.sum())
                set_source_mask(
                    upper_source,
                    mask,
                    f"s_superadditive_y_upper:*-{split}",
                )

        for split in range(size):
            candidate = upper_array[split:, :] - lower_array[[split], :]
            target = upper_array[: size - split, :]
            mask = candidate < target
            if mask.any():
                target[mask] = candidate[mask]
                stats.superadditive_upper += int(mask.sum())
                set_source_mask(
                    upper_source,
                    mask,
                    f"s_superadditive_x_upper:*-{split}",
                )

        transposed_lower = lower_array.T
        mask = transposed_lower > lower_array
        if mask.any():
            lower_array[mask] = transposed_lower[mask]
            stats.symmetry_lower += int(mask.sum())
            set_symmetry_source_mask(lower_source, mask, "s_symmetry")

        transposed_upper = upper_array.T
        mask = transposed_upper < upper_array
        if mask.any():
            upper_array[mask] = transposed_upper[mask]
            stats.symmetry_upper += int(mask.sum())
            set_symmetry_source_mask(upper_source, mask, "s_symmetry")

        if before == (stats.total_lower(), stats.total_upper()):
            break
    else:
        raise SystemExit("S_max consistency propagation did not converge")

    for index in range(size):
        lower[index][:] = [int(value) for value in lower_array[index]]
        upper[index][:] = [int(value) for value in upper_array[index]]

    return stats


def propagate_cross_consistency(
    n_lower: list[list[int]],
    n_lower_source: list[list[str]],
    n_upper: list[list[int]],
    s_lower: list[list[int]],
    s_lower_source: list[list[str]],
    s_upper: list[list[int]],
    s_upper_source: list[list[str]],
    scale: int,
) -> CrossPropagationStats:
    stats = CrossPropagationStats()
    n_lower_array = np.array(n_lower, dtype=np.int16)
    n_upper_array = np.array(n_upper, dtype=np.int16)
    s_lower_array = np.array(s_lower, dtype=np.int16)
    s_upper_array = np.array(s_upper, dtype=np.int16)
    size = n_lower_array.shape[0]

    mask = s_lower_array > n_lower_array
    if mask.any():
        n_lower_array[mask] = s_lower_array[mask]
        stats.n_from_s_lower += int(mask.sum())
        set_source_mask(n_lower_source, mask, "from_s_lower")

    mask = n_upper_array < s_upper_array
    if mask.any():
        s_upper_array[mask] = n_upper_array[mask]
        stats.s_from_same_n_upper += int(mask.sum())
        set_source_mask(s_upper_source, mask, "from_n_same_upper")

    margin = sqrt2_margin_units(scale)
    if margin < size:
        candidate = n_lower_array[: size - margin, : size - margin]
        target = s_lower_array[margin:, margin:]
        mask = candidate > target
        if mask.any():
            target[mask] = candidate[mask]
            stats.s_from_n_lower += int(mask.sum())
            set_source_mask(
                s_lower_source,
                mask,
                f"from_n_sqrt2_margin:{margin}",
                row_offset=margin,
                col_offset=margin,
            )

    if scale < size:
        candidate = n_upper_array[: size - scale, : size - scale]
        target = s_upper_array[scale:, scale:]
        mask = candidate < target
        if mask.any():
            target[mask] = candidate[mask]
            stats.s_from_n_upper += int(mask.sum())
            set_source_mask(
                s_upper_source,
                mask,
                f"from_n_unit_margin:{scale}",
                row_offset=scale,
                col_offset=scale,
            )

        boundary = np.zeros((size - scale, size - scale), dtype=np.int16)
        for i in range(scale, size):
            for j in range(scale, size):
                boundary[i - scale, j - scale] = 2 * (
                    i // scale + j // scale
                )
        candidate = boundary + s_lower_array[: size - scale, : size - scale]
        target = n_lower_array[scale:, scale:]
        mask = candidate > target
        if mask.any():
            target[mask] = candidate[mask]
            stats.n_boundary_from_s_lower += int(mask.sum())
            set_source_mask(
                n_lower_source,
                mask,
                "boundary_plus_s",
                row_offset=scale,
                col_offset=scale,
            )

    for index in range(size):
        n_lower[index][:] = [int(value) for value in n_lower_array[index]]
        s_lower[index][:] = [int(value) for value in s_lower_array[index]]
        s_upper[index][:] = [int(value) for value in s_upper_array[index]]

    return stats


def propagate_joint_consistency(
    n_lower: list[list[int]],
    n_lower_source: list[list[str]],
    n_upper: list[list[int]],
    n_upper_source: list[list[str]],
    s_lower: list[list[int]],
    s_lower_source: list[list[str]],
    s_upper: list[list[int]],
    s_upper_source: list[list[str]],
    scale: int,
) -> JointPropagationStats:
    stats = JointPropagationStats(
        n=PropagationStats(),
        s=SPropagationStats(),
        cross=CrossPropagationStats(),
    )
    max_passes = 20

    def totals() -> tuple[int, int, int, int]:
        return (
            sum(sum(row) for row in n_lower),
            sum(sum(row) for row in n_upper),
            sum(sum(row) for row in s_lower),
            sum(sum(row) for row in s_upper),
        )

    for _ in range(max_passes):
        stats.passes += 1
        before = totals()
        stats.n.add(
            propagate_consistency(
                n_lower, n_lower_source, n_upper, n_upper_source, scale
            )
        )
        stats.s.add(
            propagate_s_consistency(
                s_lower, s_lower_source, s_upper, s_upper_source
            )
        )
        stats.cross.add(
            propagate_cross_consistency(
                n_lower,
                n_lower_source,
                n_upper,
                s_lower,
                s_lower_source,
                s_upper,
                s_upper_source,
                scale,
            )
        )
        if before == totals():
            break
    else:
        raise SystemExit("joint N_max/S_max propagation did not converge")

    return stats


def write_atlas(config: AtlasConfig) -> None:
    config.report_dir.mkdir(parents=True, exist_ok=True)
    config.s_report_dir.mkdir(parents=True, exist_ok=True)
    existing_rows = read_existing_atlas(config.atlas_path)
    existing_s_rows = read_existing_atlas(config.s_atlas_path)
    expected_rows = (config.max_index + 1) * (config.max_index + 1)
    if (
        not existing_rows
        and not config.recompute_direct_lowers
        and not config.recompute_direct_bounds
        and not config.recompute_bound_families
        and not config.import_source_bounds
    ):
        raise SystemExit(
            f"{config.atlas_path} is missing or empty; run with "
            "scripts/update_atlas_bounds.py --direct-bounds to seed "
            "the N_max atlas"
        )
    if (
        len(existing_rows) != expected_rows
        and not config.recompute_direct_lowers
        and not config.recompute_direct_bounds
        and not config.recompute_bound_families
    ):
        raise SystemExit(
            f"{config.atlas_path} has {len(existing_rows)} rows; expected "
            f"{expected_rows}. Seed missing rows before pure propagation."
        )
    if (
        len(existing_s_rows) != expected_rows
        and not config.recompute_direct_bounds
        and not config.recompute_bound_families
    ):
        raise SystemExit(
            f"{config.s_atlas_path} has {len(existing_s_rows)} rows; expected "
            f"{expected_rows}. Seed missing rows before pure propagation."
        )
    reps: dict[int, tuple[int, int]] = {}
    base_lower: list[list[int]] | None = None
    base_lower_source: list[list[str]] | None = None
    if config.recompute_bound_families:
        reps = sum_of_two_squares(config.d_max)
        base_lower, base_lower_source = build_lower_tables(config, reps)
    if config.import_source_bounds:
        certified_lowers = read_certified_lowers(config)
        sat_uppers = read_sat_upper_certificates(config)
        s_witness_lowers, s_witness_uppers, s_witness_count, s_proved_count = (
            read_s_witness_bounds(config)
        )
        s_literature_uppers, s_literature_threshold_count = (
            read_s_literature_thresholds(config)
        )
        s_certified_lowers = read_s_certified_lowers(config)
        s_unavoidable_uppers, s_unavoidable_count = read_s_unavoidable_uppers(config)
    else:
        certified_lowers = {}
        sat_uppers = {}
        s_witness_lowers = {}
        s_witness_uppers = {}
        s_witness_count = 0
        s_proved_count = 0
        s_literature_uppers = {}
        s_literature_threshold_count = 0
        s_certified_lowers = {}
        s_unavoidable_uppers = {}
        s_unavoidable_count = 0
    size = config.max_index + 1
    lower = [[0] * size for _ in range(size)]
    upper = [[0] * size for _ in range(size)]
    lower_source = [[""] * size for _ in range(size)]
    upper_source = [[""] * size for _ in range(size)]
    s_lower = [[0] * size for _ in range(size)]
    s_upper = [[0] * size for _ in range(size)]
    s_lower_source = [[""] * size for _ in range(size)]
    s_upper_source = [[""] * size for _ in range(size)]

    unresolved_path = config.report_dir / "unresolved.csv"
    summary_path = config.report_dir / "summary.txt"
    s_unresolved_path = config.s_report_dir / "unresolved.csv"
    s_summary_path = config.s_report_dir / "summary.txt"

    total = 0
    resolved = 0
    contradictions: list[tuple[int, int, int, int]] = []
    s_total = 0
    s_resolved = 0
    s_contradictions: list[tuple[int, int, int, int]] = []
    gap_counter: Counter[int] = Counter()
    upper_counter: Counter[int] = Counter()
    lower_counter: Counter[int] = Counter()
    lower_source_counter: Counter[str] = Counter()
    upper_source_counter: Counter[str] = Counter()
    unresolved_rows: list[AtlasRow] = []
    merged_rows: list[AtlasRow] = []
    s_gap_counter: Counter[int] = Counter()
    s_upper_counter: Counter[int] = Counter()
    s_lower_counter: Counter[int] = Counter()
    s_lower_source_counter: Counter[str] = Counter()
    s_upper_source_counter: Counter[str] = Counter()
    s_unresolved_rows: list[AtlasRow] = []
    s_merged_rows: list[AtlasRow] = []

    for i in range(config.max_index + 1):
        for j in range(config.max_index + 1):
            existing = existing_rows.get((i, j))
            if config.recompute_bound_families:
                assert base_lower is not None
                assert base_lower_source is not None
                hi, hi_source = upper_bound(
                    i, j, config.scale, include_cell_cover=True
                )
                lo = base_lower[i][j]
                lo_source = base_lower_source[i][j]
            elif config.recompute_direct_bounds:
                lo, lo_source = initial_lower_bound(i, j, config.scale)
                hi, hi_source = upper_bound(i, j, config.scale)
            elif config.recompute_direct_lowers:
                lo, lo_source = initial_lower_bound(i, j, config.scale)
                if existing is not None:
                    hi, hi_source = existing.upper, existing.upper_source
                else:
                    hi, hi_source = center_bound_upper(i, j, config.scale), "center_bound_seed"
            elif existing is not None:
                lo, hi = existing.lower, existing.upper
                lo_source, hi_source = existing.lower_source, existing.upper_source
            else:
                lo, hi = 0, center_bound_upper(i, j, config.scale)
                lo_source, hi_source = "unseeded", "center_bound_seed"
            certified = certified_lowers.get((i, j))
            if certified is not None and certified[0] > lo:
                lo, lo_source = certified
            sat_upper = sat_uppers.get((i, j))
            if sat_upper is not None and sat_upper[0] < hi:
                hi, hi_source = sat_upper
            candidate = AtlasRow(
                a_index=i,
                b_index=j,
                lower=lo,
                upper=hi,
                lower_source=lo_source,
                upper_source=hi_source,
            )
            row, _, _ = merge_row(
                existing_rows.get(candidate.key()),
                candidate,
            )
            lower[i][j] = row.lower
            upper[i][j] = row.upper
            lower_source[i][j] = row.lower_source
            upper_source[i][j] = row.upper_source

            existing_s = existing_s_rows.get((i, j))
            if existing_s is not None:
                s_lo, s_hi = existing_s.lower, existing_s.upper
                s_lo_source = existing_s.lower_source
                s_hi_source = existing_s.upper_source
            else:
                s_lo, s_lo_source = contained_grid_lower(i, j, config.scale)
                s_hi, s_hi_source = contained_upper_bound(i, j, config.scale)
            if config.recompute_bound_families or config.recompute_direct_lowers:
                direct_s_lo, direct_s_lo_source = contained_grid_lower(
                    i, j, config.scale
                )
                if direct_s_lo > s_lo:
                    s_lo, s_lo_source = direct_s_lo, direct_s_lo_source
            if config.recompute_bound_families or config.recompute_direct_bounds:
                direct_s_hi, direct_s_hi_source = contained_upper_bound(
                    i, j, config.scale
                )
                if direct_s_hi < s_hi:
                    s_hi, s_hi_source = direct_s_hi, direct_s_hi_source
            s_witness = s_witness_lowers.get((i, j))
            if s_witness is not None and s_witness[0] > s_lo:
                s_lo, s_lo_source = s_witness
            s_certified = s_certified_lowers.get((i, j))
            if s_certified is not None and s_certified[0] > s_lo:
                s_lo, s_lo_source = s_certified
            s_threshold = s_witness_uppers.get((i, j))
            if s_threshold is not None and s_threshold[0] < s_hi:
                s_hi, s_hi_source = s_threshold
            s_literature_threshold = s_literature_uppers.get((i, j))
            if s_literature_threshold is not None and s_literature_threshold[0] < s_hi:
                s_hi, s_hi_source = s_literature_threshold
            s_unavoidable = s_unavoidable_uppers.get((i, j))
            if s_unavoidable is not None and s_unavoidable[0] < s_hi:
                s_hi, s_hi_source = s_unavoidable
            s_candidate = AtlasRow(
                a_index=i,
                b_index=j,
                lower=s_lo,
                upper=s_hi,
                lower_source=s_lo_source,
                upper_source=s_hi_source,
            )
            s_row, _, _ = merge_row(
                existing_s_rows.get(s_candidate.key()), s_candidate
            )
            s_lower[i][j] = s_row.lower
            s_upper[i][j] = s_row.upper
            s_lower_source[i][j] = s_row.lower_source
            s_upper_source[i][j] = s_row.upper_source

    propagation_stats = propagate_joint_consistency(
        lower,
        lower_source,
        upper,
        upper_source,
        s_lower,
        s_lower_source,
        s_upper,
        s_upper_source,
        config.scale,
    )

    lower_updates = 0
    upper_updates = 0
    s_lower_updates = 0
    s_upper_updates = 0
    for i in range(config.max_index + 1):
        for j in range(config.max_index + 1):
            existing = existing_rows.get((i, j))
            if existing is None or lower[i][j] > existing.lower:
                lower_updates += 1
            if existing is None or upper[i][j] < existing.upper:
                upper_updates += 1
            row = AtlasRow(
                a_index=i,
                b_index=j,
                lower=lower[i][j],
                upper=upper[i][j],
                lower_source=lower_source[i][j],
                upper_source=upper_source[i][j],
            )
            gap = row.gap()
            if gap < 0:
                contradictions.append((i, j, row.lower, row.upper))

            total += 1
            if gap == 0:
                resolved += 1
            else:
                unresolved_rows.append(row)
            gap_counter[gap] += 1
            upper_counter[row.upper] += 1
            lower_counter[row.lower] += 1
            lower_source_counter[row.lower_source] += 1
            upper_source_counter[row.upper_source] += 1
            merged_rows.append(row)

            existing_s = existing_s_rows.get((i, j))
            if existing_s is None or s_lower[i][j] > existing_s.lower:
                s_lower_updates += 1
            if existing_s is None or s_upper[i][j] < existing_s.upper:
                s_upper_updates += 1
            s_row = AtlasRow(
                a_index=i,
                b_index=j,
                lower=s_lower[i][j],
                upper=s_upper[i][j],
                lower_source=s_lower_source[i][j],
                upper_source=s_upper_source[i][j],
            )
            s_gap = s_row.gap()
            if s_gap < 0:
                s_contradictions.append((i, j, s_row.lower, s_row.upper))

            s_total += 1
            if s_gap == 0:
                s_resolved += 1
            else:
                s_unresolved_rows.append(s_row)
            s_gap_counter[s_gap] += 1
            s_upper_counter[s_row.upper] += 1
            s_lower_counter[s_row.lower] += 1
            s_lower_source_counter[s_row.lower_source] += 1
            s_upper_source_counter[s_row.upper_source] += 1
            s_merged_rows.append(s_row)

    merged_rows.sort(key=lambda row: row.key())
    write_rows(config.atlas_path, merged_rows, config.scale)
    s_merged_rows.sort(key=lambda row: row.key())
    write_rows(config.s_atlas_path, s_merged_rows, config.scale)

    unresolved_rows.sort(
        key=lambda row: (
            -row.gap(),
            row.upper,
            row.a_index + row.b_index,
            row.a_index,
            row.b_index,
        )
    )

    with unresolved_path.open("w", newline="") as unresolved_file:
        writer = csv.DictWriter(
            unresolved_file, fieldnames=FIELDNAMES, lineterminator="\n"
        )
        writer.writeheader()
        for row in unresolved_rows:
            writer.writerow(row_dict(row, config.scale))

    s_unresolved_rows.sort(
        key=lambda row: (
            -row.gap(),
            row.upper,
            row.a_index + row.b_index,
            row.a_index,
            row.b_index,
        )
    )

    with s_unresolved_path.open("w", newline="") as unresolved_file:
        writer = csv.DictWriter(
            unresolved_file, fieldnames=FIELDNAMES, lineterminator="\n"
        )
        writer.writeheader()
        for row in s_unresolved_rows:
            writer.writerow(row_dict(row, config.scale))

    max_gap = max(gap_counter) if gap_counter else 0
    s_max_gap = max(s_gap_counter) if s_gap_counter else 0
    with summary_path.open("w") as summary_file:
        summary_file.write("Square packing bounds atlas\n")
        summary_file.write("===========================\n\n")
        summary_file.write(f"grid: 0 <= a,b <= {decimal(config.max_index, config.scale)}\n")
        summary_file.write(f"scale: {config.scale} points per unit\n")
        summary_file.write(f"points: {total}\n")
        summary_file.write(f"atlas file: {config.atlas_path}\n")
        summary_file.write(f"certificate directory: {config.cert_dir}\n")
        summary_file.write(f"SAT certificate directory: {config.sat_cert_dir}\n")
        summary_file.write(
            f"direct lower-bound recomputation: {config.recompute_direct_lowers}\n"
        )
        summary_file.write(
            f"direct bound recomputation: {config.recompute_direct_bounds}\n"
        )
        summary_file.write(
            f"direct bound-family recomputation: {config.recompute_bound_families}\n"
        )
        if config.recompute_bound_families:
            summary_file.write(f"sum-of-two-squares D cutoff: {config.d_max}\n")
            summary_file.write(
                f"exact sampled-lattice D cutoff: {config.exact_d_max}\n"
            )
            summary_file.write(f"lattice D values used: {len(reps)}\n")
        summary_file.write(f"certified witness bounds loaded: {len(certified_lowers)}\n")
        summary_file.write(f"SAT upper bounds loaded: {len(sat_uppers)}\n\n")

        summary_file.write(f"lower-bound updates this run: {lower_updates}\n")
        summary_file.write(f"upper-bound updates this run: {upper_updates}\n")
        summary_file.write(f"joint consistency propagation passes: {propagation_stats.passes}\n")
        summary_file.write(
            "N propagation lower updates: "
            f"{propagation_stats.n.total_lower()} "
            f"(symmetry {propagation_stats.n.symmetry_lower}, "
            f"monotone {propagation_stats.n.monotone_lower}, "
            f"subadditive {propagation_stats.n.subadditive_lower})\n"
        )
        summary_file.write(
            "N propagation upper updates: "
            f"{propagation_stats.n.total_upper()} "
            f"(symmetry {propagation_stats.n.symmetry_upper}, "
            f"monotone {propagation_stats.n.monotone_upper}, "
            f"subadditive {propagation_stats.n.subadditive_upper}, "
            f"top-strip {propagation_stats.n.top_strip_upper})\n"
        )
        summary_file.write(
            "cross propagation updates affecting N: "
            f"lower {propagation_stats.cross.n_from_s_lower}, "
            f"boundary lower {propagation_stats.cross.n_boundary_from_s_lower}\n"
        )
        summary_file.write(f"resolved points: {resolved}\n")
        summary_file.write(f"unresolved points: {total - resolved}\n")
        summary_file.write(f"max gap: {max_gap}\n")
        summary_file.write(f"contradictions: {len(contradictions)}\n\n")

        summary_file.write("gap distribution:\n")
        for gap, count in sorted(gap_counter.items()):
            summary_file.write(f"  {gap}: {count}\n")

        summary_file.write("\nlower bound values:\n")
        for value, count in sorted(lower_counter.items()):
            summary_file.write(f"  {value}: {count}\n")

        summary_file.write("\nupper bound values:\n")
        for value, count in sorted(upper_counter.items()):
            summary_file.write(f"  {value}: {count}\n")

        summary_file.write("\nlower bound sources:\n")
        for source, count in lower_source_counter.most_common():
            summary_file.write(f"  {source}: {count}\n")

        summary_file.write("\nupper bound sources:\n")
        for source, count in upper_source_counter.most_common():
            summary_file.write(f"  {source}: {count}\n")

        summary_file.write("\nlargest unresolved examples:\n")
        for row in unresolved_rows[:25]:
            summary_file.write(
                "  "
                f"a={decimal(row.a_index, config.scale)}, "
                f"b={decimal(row.b_index, config.scale)}: "
                f"{row.lower} <= N_max <= {row.upper} "
                f"(gap {row.gap()}; lower {row.lower_source}; "
                f"upper {row.upper_source})\n"
            )

        if contradictions:
            summary_file.write("\ncontradictions:\n")
            for i, j, lo, hi in contradictions[:25]:
                summary_file.write(
                    f"  a={decimal(i, config.scale)}, b={decimal(j, config.scale)}: "
                    f"lower {lo} > upper {hi}\n"
                )

    with s_summary_path.open("w") as summary_file:
        summary_file.write("Contained square packing bounds atlas\n")
        summary_file.write("=====================================\n\n")
        summary_file.write(f"grid: 0 <= a,b <= {decimal(config.max_index, config.scale)}\n")
        summary_file.write(f"scale: {config.scale} points per unit\n")
        summary_file.write(f"points: {s_total}\n")
        summary_file.write(f"S atlas file: {config.s_atlas_path}\n")
        summary_file.write(f"N atlas file: {config.atlas_path}\n")
        summary_file.write(f"S witness manifest: {config.s_witness_manifest}\n")
        summary_file.write(f"S literature thresholds: {config.s_thresholds_path}\n")
        summary_file.write(f"S certificate directory: {config.s_cert_dir}\n")
        summary_file.write(
            f"S unavoidable certificate directory: {config.s_unavoidable_cert_dir}\n"
        )
        summary_file.write(f"imported S witnesses loaded: {s_witness_count}\n")
        summary_file.write(f"proved S square thresholds loaded: {s_proved_count}\n")
        summary_file.write(
            f"literature S thresholds loaded: {s_literature_threshold_count}\n"
        )
        summary_file.write(f"certified S witness bounds loaded: {len(s_certified_lowers)}\n")
        summary_file.write(
            f"S unavoidable certificates loaded: {s_unavoidable_count}\n\n"
        )

        summary_file.write(f"lower-bound updates this run: {s_lower_updates}\n")
        summary_file.write(f"upper-bound updates this run: {s_upper_updates}\n")
        summary_file.write(f"joint consistency propagation passes: {propagation_stats.passes}\n")
        summary_file.write(
            "S propagation lower updates: "
            f"{propagation_stats.s.total_lower()} "
            f"(symmetry {propagation_stats.s.symmetry_lower}, "
            f"monotone {propagation_stats.s.monotone_lower}, "
            f"superadditive {propagation_stats.s.superadditive_lower})\n"
        )
        summary_file.write(
            "S propagation upper updates: "
            f"{propagation_stats.s.total_upper()} "
            f"(symmetry {propagation_stats.s.symmetry_upper}, "
            f"monotone {propagation_stats.s.monotone_upper}, "
            f"superadditive {propagation_stats.s.superadditive_upper})\n"
        )
        summary_file.write(
            "cross propagation updates affecting S: "
            f"lower from sqrt2 margin {propagation_stats.cross.s_from_n_lower}, "
            f"upper from unit margin {propagation_stats.cross.s_from_n_upper}, "
            f"upper from N >= S {propagation_stats.cross.s_from_same_n_upper}\n"
        )
        summary_file.write(f"resolved points: {s_resolved}\n")
        summary_file.write(f"unresolved points: {s_total - s_resolved}\n")
        summary_file.write(f"max gap: {s_max_gap}\n")
        summary_file.write(f"contradictions: {len(s_contradictions)}\n\n")

        summary_file.write("gap distribution:\n")
        for gap, count in sorted(s_gap_counter.items()):
            summary_file.write(f"  {gap}: {count}\n")

        summary_file.write("\nlower bound values:\n")
        for value, count in sorted(s_lower_counter.items()):
            summary_file.write(f"  {value}: {count}\n")

        summary_file.write("\nupper bound values:\n")
        for value, count in sorted(s_upper_counter.items()):
            summary_file.write(f"  {value}: {count}\n")

        summary_file.write("\nlower bound sources:\n")
        for source, count in s_lower_source_counter.most_common():
            summary_file.write(f"  {source}: {count}\n")

        summary_file.write("\nupper bound sources:\n")
        for source, count in s_upper_source_counter.most_common():
            summary_file.write(f"  {source}: {count}\n")

        summary_file.write("\nlargest unresolved examples:\n")
        for row in s_unresolved_rows[:25]:
            summary_file.write(
                "  "
                f"a={decimal(row.a_index, config.scale)}, "
                f"b={decimal(row.b_index, config.scale)}: "
                f"{row.lower} <= S_max <= {row.upper} "
                f"(gap {row.gap()}; lower {row.lower_source}; "
                f"upper {row.upper_source})\n"
            )

        if s_contradictions:
            summary_file.write("\ncontradictions:\n")
            for i, j, lo, hi in s_contradictions[:25]:
                summary_file.write(
                    f"  a={decimal(i, config.scale)}, b={decimal(j, config.scale)}: "
                    f"lower {lo} > upper {hi}\n"
                )

    if contradictions or s_contradictions:
        raise SystemExit(
            f"found {len(contradictions)} N contradictions and "
            f"{len(s_contradictions)} S contradictions; see {summary_path} "
            f"and {s_summary_path}"
        )

    print(f"Updated {config.atlas_path}")
    print(f"Updated {config.s_atlas_path}")
    print(f"Wrote {unresolved_path}")
    print(f"Wrote {summary_path}")
    print(f"Wrote {s_unresolved_path}")
    print(f"Wrote {s_summary_path}")
    print(f"Resolved {resolved}/{total} grid points; max gap {max_gap}.")
    print(f"Resolved {s_resolved}/{s_total} S grid points; max gap {s_max_gap}.")


def parse_args() -> AtlasConfig:
    parser = argparse.ArgumentParser()
    parser.add_argument("--atlas-path", type=Path, default=Path("atlas/bounds.csv"))
    parser.add_argument("--s-atlas-path", type=Path, default=Path("atlas/s_bounds.csv"))
    parser.add_argument("--report-dir", type=Path, default=Path("build/atlas"))
    parser.add_argument("--s-report-dir", type=Path, default=Path("build/s_atlas"))
    parser.add_argument("--cert-dir", type=Path, default=Path("witnesses/certificates"))
    parser.add_argument("--sat-cert-dir", type=Path, default=Path("sat/certificates"))
    parser.add_argument(
        "--s-witness-manifest",
        type=Path,
        default=Path("s_witnesses/kingbird/manifest.csv"),
    )
    parser.add_argument(
        "--s-thresholds-path",
        type=Path,
        default=Path("s_witnesses/literature_thresholds.csv"),
    )
    parser.add_argument(
        "--s-cert-dir",
        type=Path,
        default=Path("s_witnesses/certificates"),
    )
    parser.add_argument(
        "--s-unavoidable-cert-dir",
        type=Path,
        default=Path("s_witnesses/unavoidable"),
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        help="deprecated alias for --report-dir",
    )
    parser.add_argument("--scale", type=int, default=100)
    parser.add_argument("--max-index", type=int, default=500)
    parser.add_argument("--d-max", type=int, default=500)
    parser.add_argument("--exact-d-max", type=int, default=500)
    args = parser.parse_args()
    report_dir = args.out_dir if args.out_dir is not None else args.report_dir

    if args.scale <= 0:
        raise SystemExit("--scale must be positive")
    if args.max_index < 0:
        raise SystemExit("--max-index must be nonnegative")
    if args.d_max < 1:
        raise SystemExit("--d-max must be positive")
    if args.exact_d_max < 0:
        raise SystemExit("--exact-d-max must be nonnegative")

    return AtlasConfig(
        scale=args.scale,
        max_index=args.max_index,
        d_max=args.d_max,
        exact_d_max=args.exact_d_max,
        recompute_direct_lowers=False,
        recompute_direct_bounds=False,
        recompute_bound_families=False,
        import_source_bounds=False,
        atlas_path=args.atlas_path,
        s_atlas_path=args.s_atlas_path,
        report_dir=report_dir,
        s_report_dir=args.s_report_dir,
        cert_dir=args.cert_dir,
        sat_cert_dir=args.sat_cert_dir,
        s_witness_manifest=args.s_witness_manifest,
        s_thresholds_path=args.s_thresholds_path,
        s_cert_dir=args.s_cert_dir,
        s_unavoidable_cert_dir=args.s_unavoidable_cert_dir,
    )


if __name__ == "__main__":
    write_atlas(parse_args())
