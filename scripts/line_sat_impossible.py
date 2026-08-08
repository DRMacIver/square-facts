#!/usr/bin/env python3
"""SAT workbench using adaptive line-side variables for center abstractions.

This is an opt-in experiment, separate from routine atlas closure.  For a fixed
target N it orders the centers by x-coordinate and represents each center by
which side of a sparse set of vertical and horizontal lines it lies on.

The initial line set is deliberately coarse: atlas threshold positions for the
target rectangle and their reflected positions.  The CEGAR loop currently adds
only sound pairwise distance cuts and exact atlas rectangle no-goods by default.
Optional lazy cuts add triple-area, distance-squeeze, ordered-chain, side-chain,
and center-interval obstructions when explicitly requested.
It does not add local-search no-goods or other survivor-pruning cuts.
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
import re
import subprocess
import tempfile
import time
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Iterator, Sequence

try:
    from pysat.card import CardEnc, EncType
    from pysat.formula import IDPool
    from pysat.solvers import Solver
except ImportError as error:  # pragma: no cover - exercised only before setup.
    raise SystemExit(
        "PySAT is not installed. Run 'make python-env' or install the project "
        "dependencies with uv."
    ) from error

from sat_impossible import (
    ATLAS_SCALE,
    Atlas,
    Cell as GridCell,
    CornerSatCheck,
    OrientationCellCheck,
    atlas_index,
    check_corner_sat_feasibility,
    corner_sat_check_payload,
    file_sha256,
    fraction_to_units,
    lcm,
    parse_fraction,
    primitive_rotated_directions,
    projection_atlas_index,
    orientation_cell_check_payload,
    read_atlas,
    write_result,
)


CARDINALITY_ENCODINGS = {
    "seqcounter": EncType.seqcounter,
    "totalizer": EncType.totalizer,
    "mtotalizer": EncType.mtotalizer,
    "kmtotalizer": EncType.kmtotalizer,
    "cardnetwrk": EncType.cardnetwrk,
    "sortnetwrk": EncType.sortnetwrk,
}

SQUARE_SEARCH_REFINEMENT_DENOMINATOR = 1_000


@dataclass(frozen=True)
class AbstractCell:
    x_low: int
    x_high: int
    y_low: int
    y_high: int


@dataclass(frozen=True)
class CenterBox:
    square: int
    x_low: int
    x_high: int
    y_low: int
    y_high: int


@dataclass(frozen=True)
class ScaledBox:
    x_low: int
    x_high: int
    y_low: int
    y_high: int


@dataclass(frozen=True)
class RectangleViolation:
    left: int
    right: int
    bottom: int
    top: int
    width_index: int
    height_index: int
    upper: int
    inside: tuple[int, ...]

    @property
    def overage(self) -> int:
        return len(self.inside) - self.upper


@dataclass(frozen=True)
class PairwiseViolation:
    first: int
    second: int
    first_cell: AbstractCell
    second_cell: AbstractCell


@dataclass(frozen=True)
class TripleAreaViolation:
    squares: tuple[int, int, int]
    cells: tuple[AbstractCell, AbstractCell, AbstractCell]
    max_area_numerator: int
    max_area_denominator: int
    max_pair_distance_squared: tuple[Fraction, Fraction, Fraction]


@dataclass(frozen=True)
class SqrtBound:
    source: int
    axis: str
    sense: str
    anchor: int
    root_square: int


@dataclass(frozen=True)
class DistanceSqueezeViolation:
    squares: tuple[int, int, int]
    pivot: int
    axis: str
    lower: SqrtBound
    upper: SqrtBound
    cells: tuple[AbstractCell, AbstractCell, AbstractCell]


@dataclass(frozen=True)
class OrderedChainViolation:
    axis: str
    squares: tuple[int, ...]
    cells: tuple[AbstractCell, ...]
    required_span: float
    available_span: float
    excess: float


@dataclass(frozen=True)
class SideChainSegment:
    kind: str
    start: int
    end: int
    sides: str
    required_scaled: int


@dataclass(frozen=True)
class SideChainViolation:
    squares: tuple[int, ...]
    cells: tuple[AbstractCell, ...]
    sides: str
    segments: tuple[SideChainSegment, ...]
    required_scaled: int
    available_scaled: int
    scale: int

    @property
    def required_span(self) -> float:
        return self.required_scaled / self.scale

    @property
    def available_span(self) -> float:
        return self.available_scaled / self.scale

    @property
    def excess(self) -> float:
        return (self.required_scaled - self.available_scaled) / self.scale


@dataclass(frozen=True)
class RotatedProjectionViolation:
    squares: tuple[int, ...]
    cells: tuple[AbstractCell, ...]
    direction: tuple[int, int]
    axis_min: int
    axis_max: int
    perp_min: int
    perp_max: int
    width_index: int
    height_index: int
    upper: int

    @property
    def overage(self) -> int:
        return len(self.squares) - self.upper


@dataclass(frozen=True)
class OrientationExpansionResult:
    primary: tuple[CenterBox, ...]
    certified: tuple[tuple[CenterBox, ...], ...]
    checks: int
    elapsed: float


@dataclass(frozen=True)
class OrientationMinimizationResult:
    primary: tuple[CenterBox, ...]
    certified: tuple[tuple[CenterBox, ...], ...]
    checks: int
    elapsed: float


@dataclass(frozen=True)
class OrderStripRule:
    left: int
    right: int
    width_index: int
    height_index: int
    upper: int


@dataclass(frozen=True)
class RectangleAxisInterval:
    low: int
    high: int
    atlas_index: int
    inside: frozenset[int]
    span: int


@dataclass(frozen=True)
class CenterSearchResult:
    status: str
    starts: int
    min_margin: float | None
    message: str
    centers: tuple[tuple[float, float], ...] | None = None


@dataclass(frozen=True)
class SquareSearchResult:
    status: str
    starts: int
    max_overlap: float | None
    sum_overlap_squared: float | None
    message: str
    squares: tuple[tuple[float, float, float], ...] | None = None
    worst_pair: tuple[int, int] | None = None
    worst_margin: float | None = None


@dataclass(frozen=True)
class CenterIntervalCheck:
    status: str
    nodes: int
    resolution_depth: int
    max_nodes: int


@dataclass
class RefinementCandidate:
    axis: str
    coordinate: Fraction
    score: Fraction
    reasons: set[str]
    squares: set[int]


class LineVars:
    def __init__(self, n: int, x_count: int, y_count: int, vpool: IDPool) -> None:
        self.n = n
        self.x_count = x_count
        self.y_count = y_count
        self.vpool = vpool

    def x(self, square: int, line: int) -> int:
        return self.vpool.id(("x", square, line))

    def y(self, square: int, line: int) -> int:
        return self.vpool.id(("y", square, line))

    def cell_literals(self, square: int, cell: AbstractCell) -> list[int]:
        return [
            self.x(square, cell.x_low),
            -self.x(square, cell.x_high),
            self.y(square, cell.y_low),
            -self.y(square, cell.y_high),
        ]

    def rectangle_literals(
        self,
        square: int,
        *,
        left: int,
        right: int,
        bottom: int,
        top: int,
    ) -> list[int]:
        return [
            self.x(square, left),
            -self.x(square, right),
            self.y(square, bottom),
            -self.y(square, top),
        ]


def fraction_to_line_units(value: Fraction, denominator: int) -> int:
    return fraction_to_units(value, denominator)


def line_payload(lines: Sequence[int], denominator: int) -> list[str]:
    return [str(Fraction(line, denominator)) for line in lines]


def line_fractions(lines: Sequence[int], denominator: int) -> set[Fraction]:
    return {Fraction(line, denominator) for line in lines}


def add_clause(solver: Solver, clause: Sequence[int]) -> int:
    solver.add_clause(list(clause))
    return 1


def add_unit_clause(
    solver: Solver,
    unit_values: dict[int, bool],
    literal: int,
) -> int:
    variable = abs(literal)
    value = literal > 0
    previous = unit_values.get(variable)
    if previous is not None and previous != value:
        # The SAT solver will report the contradiction from the two units.
        pass
    else:
        unit_values[variable] = value
    return add_clause(solver, [literal])


def add_cardinality_atmost(
    solver: Solver,
    vpool: IDPool,
    literals: Sequence[int],
    bound: int,
    encoding: int,
) -> int:
    cnf = CardEnc.atmost(
        lits=list(literals),
        bound=bound,
        encoding=encoding,
        vpool=vpool,
    )
    for clause in cnf.clauses:
        solver.add_clause(clause)
    return len(cnf.clauses)


def threshold_indices(
    atlas: Atlas,
    *,
    varying_limit: int,
    fixed_index: int,
    horizontal: bool,
) -> list[int]:
    """Return atlas indices where the upper-bound step function changes."""

    indices: list[int] = []
    previous: int | None = None
    for index in range(varying_limit + 1):
        upper = (
            atlas.upper_bound(fixed_index, index)
            if horizontal
            else atlas.upper_bound(index, fixed_index)
        )
        if upper is None:
            continue
        if previous is None or upper != previous:
            indices.append(index)
        previous = upper
    return indices


def add_threshold_lines(
    lines: set[Fraction],
    *,
    extent: Fraction,
    threshold_index: int,
) -> None:
    coordinate = Fraction(threshold_index, ATLAS_SCALE)
    if 0 <= coordinate <= extent:
        lines.add(coordinate)
        lines.add(extent - coordinate)


def parse_extra_lines(texts: Sequence[str], name: str) -> list[Fraction]:
    values: list[Fraction] = []
    for text in texts:
        for part in text.split(","):
            part = part.strip()
            if part:
                values.append(parse_fraction(part, name))
    return values


def load_extra_lines_from_results(paths: Sequence[Path]) -> tuple[list[Fraction], list[Fraction]]:
    x_values: list[Fraction] = []
    y_values: list[Fraction] = []
    for path in paths:
        try:
            with path.open() as file:
                payload = json.load(file)
        except FileNotFoundError as error:
            raise SystemExit(f"--extra-lines-from-result does not exist: {path}") from error
        except json.JSONDecodeError as error:
            raise SystemExit(f"--extra-lines-from-result is not valid JSON: {path}") from error
        if not isinstance(payload, dict):
            raise SystemExit(f"--extra-lines-from-result must contain a JSON object: {path}")
        for key, target in (("x_lines", x_values), ("y_lines", y_values)):
            raw_lines = payload.get(key)
            if not isinstance(raw_lines, list):
                raise SystemExit(
                    f"--extra-lines-from-result {path} does not contain a {key} list"
                )
            for value in raw_lines:
                if not isinstance(value, (str, int, float)):
                    raise SystemExit(
                        f"--extra-lines-from-result {path} has a non-scalar {key} entry"
                    )
                target.append(parse_fraction(str(value), f"{path}:{key}"))
    return x_values, y_values


def build_lines(
    *,
    a: Fraction,
    b: Fraction,
    denominator: int,
    atlas: Atlas,
    extra_x: Sequence[Fraction],
    extra_y: Sequence[Fraction],
) -> tuple[list[int], list[int], dict[str, object]]:
    a_units = fraction_to_line_units(a, denominator)
    b_units = fraction_to_line_units(b, denominator)
    a_index = atlas_index(a_units, denominator)
    b_index = atlas_index(b_units, denominator)

    x_fractions: set[Fraction] = {Fraction(0), a}
    y_fractions: set[Fraction] = {Fraction(0), b}
    x_thresholds = threshold_indices(
        atlas,
        varying_limit=a_index,
        fixed_index=b_index,
        horizontal=False,
    )
    y_thresholds = threshold_indices(
        atlas,
        varying_limit=b_index,
        fixed_index=a_index,
        horizontal=True,
    )
    for index in x_thresholds:
        add_threshold_lines(x_fractions, extent=a, threshold_index=index)
    for index in y_thresholds:
        add_threshold_lines(y_fractions, extent=b, threshold_index=index)

    for value in extra_x:
        if value < 0 or value > a:
            raise SystemExit(f"--extra-x-line {value} is outside [0,{a}]")
        x_fractions.add(value)
    for value in extra_y:
        if value < 0 or value > b:
            raise SystemExit(f"--extra-y-line {value} is outside [0,{b}]")
        y_fractions.add(value)

    x_lines = sorted(fraction_to_line_units(value, denominator) for value in x_fractions)
    y_lines = sorted(fraction_to_line_units(value, denominator) for value in y_fractions)
    metadata = {
        "x_threshold_indices": x_thresholds,
        "y_threshold_indices": y_thresholds,
        "atlas_indices": [a_index, b_index],
    }
    return x_lines, y_lines, metadata


def interval_max_distance(
    left_a: int,
    right_a: int,
    left_b: int,
    right_b: int,
) -> int:
    return max(abs(right_b - left_a), abs(right_a - left_b))


def interval_min_distance(
    left_a: int,
    right_a: int,
    left_b: int,
    right_b: int,
) -> int:
    if right_a <= left_b:
        return left_b - right_a
    if right_b <= left_a:
        return left_a - right_b
    return 0


def cells_incompatible(
    first: AbstractCell,
    second: AbstractCell,
    *,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
    denominator: int,
) -> bool:
    dx = interval_max_distance(
        x_lines[first.x_low],
        x_lines[first.x_high],
        x_lines[second.x_low],
        x_lines[second.x_high],
    )
    dy = interval_max_distance(
        y_lines[first.y_low],
        y_lines[first.y_high],
        y_lines[second.y_low],
        y_lines[second.y_high],
    )
    return dx * dx + dy * dy < denominator * denominator


def add_basic_line_constraints(
    solver: Solver,
    line_vars: LineVars,
    unit_values: dict[int, bool],
) -> int:
    clauses = 0
    for square in range(line_vars.n):
        clauses += add_unit_clause(solver, unit_values, line_vars.x(square, 0))
        clauses += add_unit_clause(
            solver,
            unit_values,
            -line_vars.x(square, line_vars.x_count - 1),
        )
        clauses += add_unit_clause(solver, unit_values, line_vars.y(square, 0))
        clauses += add_unit_clause(
            solver,
            unit_values,
            -line_vars.y(square, line_vars.y_count - 1),
        )

        for line in range(line_vars.x_count - 1):
            clauses += add_clause(
                solver,
                [-line_vars.x(square, line + 1), line_vars.x(square, line)],
            )
        for line in range(line_vars.y_count - 1):
            clauses += add_clause(
                solver,
                [-line_vars.y(square, line + 1), line_vars.y(square, line)],
            )

    for square in range(line_vars.n - 1):
        for line in range(line_vars.x_count):
            clauses += add_clause(
                solver,
                [-line_vars.x(square, line), line_vars.x(square + 1, line)],
            )
    return clauses


def add_order_bound_constraints(
    solver: Solver,
    line_vars: LineVars,
    unit_values: dict[int, bool],
    *,
    x_lines: Sequence[int],
    b_units: int,
    denominator: int,
    atlas: Atlas,
) -> tuple[int, list[dict[str, object]]]:
    clauses = 0
    constraints: list[dict[str, object]] = []
    full_width = x_lines[-1]
    full_height_index = atlas_index(b_units, denominator)
    for square in range(line_vars.n):
        left_count = square + 1
        right_count = line_vars.n - square
        for line_index, line in enumerate(x_lines):
            left_width_index = atlas_index(line, denominator)
            left_upper = atlas.upper_bound(left_width_index, full_height_index)
            if left_upper is not None and left_upper < left_count:
                clauses += add_unit_clause(
                    solver,
                    unit_values,
                    line_vars.x(square, line_index),
                )
                constraints.append(
                    {
                        "square": square + 1,
                        "line": line_index,
                        "sense": "right_of",
                        "width_index": left_width_index,
                        "height_index": full_height_index,
                        "upper": left_upper,
                        "required_count": left_count,
                    }
                )

            right_width_index = atlas_index(full_width - line, denominator)
            right_upper = atlas.upper_bound(right_width_index, full_height_index)
            if right_upper is not None and right_upper < right_count:
                clauses += add_unit_clause(
                    solver,
                    unit_values,
                    -line_vars.x(square, line_index),
                )
                constraints.append(
                    {
                        "square": square + 1,
                        "line": line_index,
                        "sense": "left_of",
                        "width_index": right_width_index,
                        "height_index": full_height_index,
                        "upper": right_upper,
                        "required_count": right_count,
                    }
                )
    return clauses, constraints


def order_strip_rules(
    line_vars: LineVars,
    *,
    x_lines: Sequence[int],
    b_units: int,
    denominator: int,
    atlas: Atlas,
) -> list[OrderStripRule]:
    rules: list[OrderStripRule] = []
    full_height_index = atlas_index(b_units, denominator)
    for left in range(len(x_lines)):
        for right in range(left + 1, len(x_lines)):
            width_index = atlas_index(x_lines[right] - x_lines[left], denominator)
            upper = atlas.upper_bound(width_index, full_height_index)
            if upper is None or upper >= line_vars.n:
                continue
            rules.append(
                OrderStripRule(
                    left=left,
                    right=right,
                    width_index=width_index,
                    height_index=full_height_index,
                    upper=upper,
                )
            )
    return sorted(
        rules,
        key=lambda rule: (
            rule.upper,
            rule.width_index,
            rule.right - rule.left,
            rule.left,
            rule.right,
        ),
    )


def add_order_strip_clause(
    solver: Solver,
    unit_values: dict[int, bool],
    literals: Sequence[int],
) -> int:
    clause: list[int] = []
    for literal in literals:
        unit_value = unit_values.get(abs(literal))
        literal_value = literal > 0
        if unit_value is None:
            clause.append(literal)
        elif unit_value == literal_value:
            return 0
    if len(clause) == 1:
        return add_unit_clause(solver, unit_values, clause[0])
    return add_clause(solver, tuple(sorted(set(clause))))


def add_order_strip_constraints(
    solver: Solver,
    line_vars: LineVars,
    unit_values: dict[int, bool],
    rules: Sequence[OrderStripRule],
    *,
    max_clauses: int,
) -> tuple[int, int, bool]:
    clauses = 0
    used_rules = 0
    truncated = False
    seen_clauses: set[tuple[int, ...]] = set()
    for rule in rules:
        rule_clauses = 0
        for first_square in range(line_vars.n - rule.upper):
            last_square = first_square + rule.upper
            clause = (
                -line_vars.x(first_square, rule.left),
                line_vars.x(last_square, rule.right),
            )
            clause_key = tuple(sorted(set(clause)))
            if clause_key in seen_clauses:
                continue
            if max_clauses >= 0 and clauses >= max_clauses:
                truncated = True
                return clauses, used_rules, truncated
            seen_clauses.add(clause_key)
            added = add_order_strip_clause(solver, unit_values, clause_key)
            clauses += added
            rule_clauses += added
        if rule_clauses > 0:
            used_rules += 1
    return clauses, used_rules, truncated


def abstract_cells(x_count: int, y_count: int) -> list[AbstractCell]:
    return [
        AbstractCell(x_low=x, x_high=x + 1, y_low=y, y_high=y + 1)
        for x in range(x_count - 1)
        for y in range(y_count - 1)
    ]


def add_pairwise_distance_clauses(
    solver: Solver,
    line_vars: LineVars,
    *,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
    denominator: int,
    max_pair_clauses: int,
) -> tuple[int, int]:
    clauses = 0
    incompatible_cell_pairs = 0
    cells = abstract_cells(len(x_lines), len(y_lines))
    incompatible_pairs: list[tuple[AbstractCell, AbstractCell]] = []
    for first in cells:
        for second in cells:
            if x_lines[first.x_low] > x_lines[second.x_high]:
                continue
            if not cells_incompatible(
                first,
                second,
                x_lines=x_lines,
                y_lines=y_lines,
                denominator=denominator,
            ):
                continue
            incompatible_pairs.append((first, second))
    incompatible_cell_pairs = len(incompatible_pairs)

    for square, other in itertools.combinations(range(line_vars.n), 2):
        for first, second in incompatible_pairs:
            literals = line_vars.cell_literals(square, first)
            literals.extend(line_vars.cell_literals(other, second))
            clauses += 1
            if clauses > max_pair_clauses:
                raise SystemExit(
                    "pairwise line-cell clause budget exceeded "
                    f"({max_pair_clauses}). Try fewer lines or raise "
                    "--max-pair-clauses for this targeted run."
                )
            solver.add_clause([-literal for literal in literals])
    return clauses, incompatible_cell_pairs


def box_cell(box: CenterBox) -> AbstractCell:
    return AbstractCell(
        x_low=box.x_low,
        x_high=box.x_high,
        y_low=box.y_low,
        y_high=box.y_high,
    )


def cell_area(cell: AbstractCell) -> int:
    return (cell.x_high - cell.x_low) * (cell.y_high - cell.y_low)


def expand_pairwise_cells(
    first: AbstractCell,
    second: AbstractCell,
    *,
    x_count: int,
    y_count: int,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
    denominator: int,
) -> tuple[AbstractCell, AbstractCell]:
    """Greedily enlarge an incompatible cell pair while preserving soundness."""

    first_cell = first
    second_cell = second
    while True:
        candidates: list[tuple[int, int, AbstractCell, AbstractCell]] = []
        current_coverage = cell_area(first_cell) * cell_area(second_cell)

        def consider(
            order: int,
            new_first: AbstractCell,
            new_second: AbstractCell,
        ) -> None:
            if not cells_incompatible(
                new_first,
                new_second,
                x_lines=x_lines,
                y_lines=y_lines,
                denominator=denominator,
            ):
                return
            coverage = cell_area(new_first) * cell_area(new_second)
            if coverage <= current_coverage:
                return
            candidates.append((coverage - current_coverage, -order, new_first, new_second))

        if first_cell.x_low > 0:
            consider(
                0,
                AbstractCell(
                    first_cell.x_low - 1,
                    first_cell.x_high,
                    first_cell.y_low,
                    first_cell.y_high,
                ),
                second_cell,
            )
        if first_cell.x_high < x_count - 1:
            consider(
                1,
                AbstractCell(
                    first_cell.x_low,
                    first_cell.x_high + 1,
                    first_cell.y_low,
                    first_cell.y_high,
                ),
                second_cell,
            )
        if first_cell.y_low > 0:
            consider(
                2,
                AbstractCell(
                    first_cell.x_low,
                    first_cell.x_high,
                    first_cell.y_low - 1,
                    first_cell.y_high,
                ),
                second_cell,
            )
        if first_cell.y_high < y_count - 1:
            consider(
                3,
                AbstractCell(
                    first_cell.x_low,
                    first_cell.x_high,
                    first_cell.y_low,
                    first_cell.y_high + 1,
                ),
                second_cell,
            )
        if second_cell.x_low > 0:
            consider(
                4,
                first_cell,
                AbstractCell(
                    second_cell.x_low - 1,
                    second_cell.x_high,
                    second_cell.y_low,
                    second_cell.y_high,
                ),
            )
        if second_cell.x_high < x_count - 1:
            consider(
                5,
                first_cell,
                AbstractCell(
                    second_cell.x_low,
                    second_cell.x_high + 1,
                    second_cell.y_low,
                    second_cell.y_high,
                ),
            )
        if second_cell.y_low > 0:
            consider(
                6,
                first_cell,
                AbstractCell(
                    second_cell.x_low,
                    second_cell.x_high,
                    second_cell.y_low - 1,
                    second_cell.y_high,
                ),
            )
        if second_cell.y_high < y_count - 1:
            consider(
                7,
                first_cell,
                AbstractCell(
                    second_cell.x_low,
                    second_cell.x_high,
                    second_cell.y_low,
                    second_cell.y_high + 1,
                ),
            )

        if not candidates:
            return first_cell, second_cell
        _, _, first_cell, second_cell = max(candidates)


PairwiseExpansionCache = dict[
    tuple[AbstractCell, AbstractCell],
    tuple[AbstractCell, AbstractCell],
]

RotatedProjectionExpansionCache = dict[
    tuple[tuple[int, ...], tuple[AbstractCell, ...], tuple[int, int]],
    RotatedProjectionViolation,
]


def cached_expand_pairwise_cells(
    first: AbstractCell,
    second: AbstractCell,
    *,
    x_count: int,
    y_count: int,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
    denominator: int,
    cache: PairwiseExpansionCache,
) -> tuple[tuple[AbstractCell, AbstractCell], bool]:
    key = (first, second)
    cached = cache.get(key)
    if cached is not None:
        return cached, True
    expanded = expand_pairwise_cells(
        first,
        second,
        x_count=x_count,
        y_count=y_count,
        x_lines=x_lines,
        y_lines=y_lines,
        denominator=denominator,
    )
    cache[key] = expanded
    return expanded, False


def find_pairwise_violations(
    boxes: Sequence[CenterBox],
    *,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
    denominator: int,
    max_violations: int,
    cut_mode: str,
    expansion_cache: PairwiseExpansionCache,
) -> tuple[list[PairwiseViolation], int, int]:
    violations: list[PairwiseViolation] = []
    cache_hits = 0
    cache_misses = 0
    for first, second in itertools.combinations(boxes, 2):
        first_cell = box_cell(first)
        second_cell = box_cell(second)
        if cells_incompatible(
            first_cell,
            second_cell,
            x_lines=x_lines,
            y_lines=y_lines,
            denominator=denominator,
        ):
            if cut_mode in {"expanded", "expanded-ordered"}:
                (first_cell, second_cell), cache_hit = cached_expand_pairwise_cells(
                    first_cell,
                    second_cell,
                    x_count=len(x_lines),
                    y_count=len(y_lines),
                    x_lines=x_lines,
                    y_lines=y_lines,
                    denominator=denominator,
                    cache=expansion_cache,
                )
                if cache_hit:
                    cache_hits += 1
                else:
                    cache_misses += 1
            violations.append(
                PairwiseViolation(
                    first=first.square,
                    second=second.square,
                    first_cell=first_cell,
                    second_cell=second_cell,
                )
            )
            if len(violations) >= max_violations:
                break
    return violations, cache_hits, cache_misses


def pairwise_cut_key(
    violation: PairwiseViolation,
) -> tuple[int, int, AbstractCell, AbstractCell]:
    return (
        violation.first,
        violation.second,
        violation.first_cell,
        violation.second_cell,
    )


def add_pairwise_violation_cut(
    solver: Solver,
    line_vars: LineVars,
    unit_values: dict[int, bool],
    violation: PairwiseViolation,
    *,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
    denominator: int,
    cut_mode: str,
) -> tuple[int, int, str]:
    if cut_mode in {"ordered", "expanded-ordered"}:
        ordered_clause = ordered_pairwise_violation_clause(
            line_vars,
            unit_values,
            violation,
            x_lines=x_lines,
            y_lines=y_lines,
            denominator=denominator,
        )
        if ordered_clause is not None:
            clause_key = tuple(sorted(set(ordered_clause)))
            return add_clause(solver, clause_key), len(clause_key), "ordered"

    clause: list[int] = []
    for literal in (
        line_vars.cell_literals(violation.first, violation.first_cell)
        + line_vars.cell_literals(violation.second, violation.second_cell)
    ):
        unit_value = unit_values.get(abs(literal))
        literal_value = literal > 0
        if unit_value is None:
            clause.append(-literal)
        elif unit_value == literal_value:
            continue
        else:
            return 0, 0, "none"
    clause_key = tuple(sorted(set(clause)))
    return add_clause(solver, clause_key), len(clause_key), "cell"


def ordered_pairwise_violation_clause(
    line_vars: LineVars,
    unit_values: dict[int, bool],
    violation: PairwiseViolation,
    *,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
    denominator: int,
) -> list[int] | None:
    if violation.first >= violation.second:
        return None
    # Since centers are globally x-ordered, x_first >= L and x_second <= R
    # forces both centers into the same x-slab [L, R].  If that slab together
    # with the two y-cells has diameter < 1, the broader no-good is sound.
    x_span = x_lines[violation.second_cell.x_high] - x_lines[violation.first_cell.x_low]
    if x_span < 0:
        return None
    dy = interval_max_distance(
        y_lines[violation.first_cell.y_low],
        y_lines[violation.first_cell.y_high],
        y_lines[violation.second_cell.y_low],
        y_lines[violation.second_cell.y_high],
    )
    if x_span * x_span + dy * dy >= denominator * denominator:
        return None

    conditions = [
        line_vars.x(violation.first, violation.first_cell.x_low),
        -line_vars.x(violation.second, violation.second_cell.x_high),
        line_vars.y(violation.first, violation.first_cell.y_low),
        -line_vars.y(violation.first, violation.first_cell.y_high),
        line_vars.y(violation.second, violation.second_cell.y_low),
        -line_vars.y(violation.second, violation.second_cell.y_high),
    ]
    clause: list[int] = []
    for literal in conditions:
        unit_value = unit_values.get(abs(literal))
        literal_value = literal > 0
        if unit_value is None:
            clause.append(-literal)
        elif unit_value == literal_value:
            continue
        else:
            return None
    return clause


def cell_corners(
    cell: AbstractCell,
    *,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
) -> tuple[tuple[int, int], tuple[int, int], tuple[int, int], tuple[int, int]]:
    return (
        (x_lines[cell.x_low], y_lines[cell.y_low]),
        (x_lines[cell.x_low], y_lines[cell.y_high]),
        (x_lines[cell.x_high], y_lines[cell.y_low]),
        (x_lines[cell.x_high], y_lines[cell.y_high]),
    )


def max_pair_distance_squared_units(
    first: AbstractCell,
    second: AbstractCell,
    *,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
) -> int:
    dx = interval_max_distance(
        x_lines[first.x_low],
        x_lines[first.x_high],
        x_lines[second.x_low],
        x_lines[second.x_high],
    )
    dy = interval_max_distance(
        y_lines[first.y_low],
        y_lines[first.y_high],
        y_lines[second.y_low],
        y_lines[second.y_high],
    )
    return dx * dx + dy * dy


def max_triangle_double_area_units(
    first: AbstractCell,
    second: AbstractCell,
    third: AbstractCell,
    *,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
) -> int:
    best = 0
    for ax, ay in cell_corners(first, x_lines=x_lines, y_lines=y_lines):
        for bx, by in cell_corners(second, x_lines=x_lines, y_lines=y_lines):
            for cx, cy in cell_corners(third, x_lines=x_lines, y_lines=y_lines):
                double_area = abs((bx - ax) * (cy - ay) - (by - ay) * (cx - ax))
                best = max(best, double_area)
    return best


def sum_sqrt_gt(left_square: int, right_square: int, limit: int) -> bool:
    """Return whether sqrt(left_square) + sqrt(right_square) > limit exactly."""
    if limit < 0:
        return True
    limit_square = limit * limit
    base = left_square + right_square
    if base > limit_square:
        return True
    gap = limit_square - base
    return 4 * left_square * right_square > gap * gap


def find_triple_area_violations(
    boxes: Sequence[CenterBox],
    *,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
    denominator: int,
    max_violations: int,
) -> list[TripleAreaViolation]:
    if len(boxes) < 3 or max_violations <= 0:
        return []
    violations: list[TripleAreaViolation] = []
    sqrt_two_squared = 2 * denominator * denominator
    half_area_double_threshold = denominator * denominator
    for first_box, second_box, third_box in itertools.combinations(boxes, 3):
        cells = (box_cell(first_box), box_cell(second_box), box_cell(third_box))
        pair_distances = (
            max_pair_distance_squared_units(
                cells[0],
                cells[1],
                x_lines=x_lines,
                y_lines=y_lines,
            ),
            max_pair_distance_squared_units(
                cells[0],
                cells[2],
                x_lines=x_lines,
                y_lines=y_lines,
            ),
            max_pair_distance_squared_units(
                cells[1],
                cells[2],
                x_lines=x_lines,
                y_lines=y_lines,
            ),
        )
        if any(distance >= sqrt_two_squared for distance in pair_distances):
            continue
        max_double_area = max_triangle_double_area_units(
            cells[0],
            cells[1],
            cells[2],
            x_lines=x_lines,
            y_lines=y_lines,
        )
        if max_double_area >= half_area_double_threshold:
            continue
        violations.append(
            TripleAreaViolation(
                squares=(first_box.square, second_box.square, third_box.square),
                cells=cells,
                max_area_numerator=max_double_area,
                max_area_denominator=2 * denominator * denominator,
                max_pair_distance_squared=tuple(
                    Fraction(distance, denominator * denominator)
                    for distance in pair_distances
                ),
            )
        )
        if len(violations) >= max_violations:
            break
    return violations


def triple_area_cut_key(
    violation: TripleAreaViolation,
) -> tuple[tuple[int, AbstractCell], ...]:
    return tuple(zip(violation.squares, violation.cells))


def add_triple_area_cut(
    solver: Solver,
    line_vars: LineVars,
    unit_values: dict[int, bool],
    violation: TripleAreaViolation,
) -> int:
    clause: list[int] = []
    for square, cell in zip(violation.squares, violation.cells):
        for literal in line_vars.cell_literals(square, cell):
            unit_value = unit_values.get(abs(literal))
            literal_value = literal > 0
            if unit_value is None:
                clause.append(-literal)
            elif unit_value == literal_value:
                continue
            else:
                return 0
    return add_clause(solver, tuple(sorted(set(clause))))


def squeeze_bounds_from_pair(
    pivot: AbstractCell,
    other_square: int,
    other: AbstractCell,
    *,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
    denominator: int,
) -> list[SqrtBound]:
    bounds: list[SqrtBound] = []
    unit_square = denominator * denominator

    max_dy = interval_max_distance(
        y_lines[pivot.y_low],
        y_lines[pivot.y_high],
        y_lines[other.y_low],
        y_lines[other.y_high],
    )
    if max_dy < denominator:
        root_square = unit_square - max_dy * max_dy
        if x_lines[other.x_low] >= x_lines[pivot.x_high]:
            bounds.append(
                SqrtBound(
                    source=other_square,
                    axis="x",
                    sense="upper",
                    anchor=x_lines[other.x_high],
                    root_square=root_square,
                )
            )
        elif x_lines[other.x_high] <= x_lines[pivot.x_low]:
            bounds.append(
                SqrtBound(
                    source=other_square,
                    axis="x",
                    sense="lower",
                    anchor=x_lines[other.x_low],
                    root_square=root_square,
                )
            )

    max_dx = interval_max_distance(
        x_lines[pivot.x_low],
        x_lines[pivot.x_high],
        x_lines[other.x_low],
        x_lines[other.x_high],
    )
    if max_dx < denominator:
        root_square = unit_square - max_dx * max_dx
        if y_lines[other.y_low] >= y_lines[pivot.y_high]:
            bounds.append(
                SqrtBound(
                    source=other_square,
                    axis="y",
                    sense="upper",
                    anchor=y_lines[other.y_high],
                    root_square=root_square,
                )
            )
        elif y_lines[other.y_high] <= y_lines[pivot.y_low]:
            bounds.append(
                SqrtBound(
                    source=other_square,
                    axis="y",
                    sense="lower",
                    anchor=y_lines[other.y_low],
                    root_square=root_square,
                )
            )

    return bounds


def find_distance_squeeze_violations(
    boxes: Sequence[CenterBox],
    *,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
    denominator: int,
    max_violations: int,
) -> list[DistanceSqueezeViolation]:
    if len(boxes) < 3 or max_violations <= 0:
        return []

    cells_by_square = {box.square: box_cell(box) for box in boxes}
    violations: list[DistanceSqueezeViolation] = []
    seen_subsets: set[tuple[int, int, int]] = set()
    for pivot_box in boxes:
        pivot_square = pivot_box.square
        pivot_cell = cells_by_square[pivot_square]
        bounds_by_axis: dict[str, dict[str, list[SqrtBound]]] = {
            "x": {"lower": [], "upper": []},
            "y": {"lower": [], "upper": []},
        }
        for other_box in boxes:
            other_square = other_box.square
            if other_square == pivot_square:
                continue
            for bound in squeeze_bounds_from_pair(
                pivot_cell,
                other_square,
                cells_by_square[other_square],
                x_lines=x_lines,
                y_lines=y_lines,
                denominator=denominator,
            ):
                bounds_by_axis[bound.axis][bound.sense].append(bound)

        for axis, axis_bounds in bounds_by_axis.items():
            for lower in axis_bounds["lower"]:
                for upper in axis_bounds["upper"]:
                    if lower.source == upper.source:
                        continue
                    limit = upper.anchor - lower.anchor
                    if not sum_sqrt_gt(lower.root_square, upper.root_square, limit):
                        continue
                    subset = tuple(sorted((pivot_square, lower.source, upper.source)))
                    if subset in seen_subsets:
                        continue
                    seen_subsets.add(subset)
                    violations.append(
                        DistanceSqueezeViolation(
                            squares=subset,
                            pivot=pivot_square,
                            axis=axis,
                            lower=lower,
                            upper=upper,
                            cells=tuple(cells_by_square[square] for square in subset),
                        )
                    )
                    if len(violations) >= max_violations:
                        return violations
    return violations


def distance_squeeze_cut_key(
    violation: DistanceSqueezeViolation,
) -> tuple[tuple[int, AbstractCell], ...]:
    return tuple(zip(violation.squares, violation.cells))


def add_distance_squeeze_cut(
    solver: Solver,
    line_vars: LineVars,
    unit_values: dict[int, bool],
    violation: DistanceSqueezeViolation,
) -> int:
    clause: list[int] = []
    for square, cell in zip(violation.squares, violation.cells):
        for literal in line_vars.cell_literals(square, cell):
            unit_value = unit_values.get(abs(literal))
            literal_value = literal > 0
            if unit_value is None:
                clause.append(-literal)
            elif unit_value == literal_value:
                continue
            else:
                return 0
    return add_clause(solver, tuple(sorted(set(clause))))


ORDERED_CHAIN_SQRT_SCALE = 1_000_000
SIDE_CHAIN_SCALE = 1_000_000

# Conservative lower bounds, rounded down, for alternating edge-chain
# thresholds that have been interval-certified by certify-alternating-chain.
# Keys are (strip width, number of adjacent alternating gaps).
CERTIFIED_ALTERNATING_CHAIN_BOUNDS: dict[tuple[Fraction, int], int] = {
    (Fraction(67, 100), 5): 3_720_714,
    (Fraction(66, 100), 5): 3_770_512,
    (Fraction(65, 100), 5): 3_820_271,
    (Fraction(65, 100), 4): 3_056_854,
    (Fraction(65, 100), 3): 2_291_307,
}


def axis_low(cell: AbstractCell, axis: str, lines: Sequence[int]) -> int:
    return lines[cell.y_low] if axis == "y" else lines[cell.x_low]


def axis_high(cell: AbstractCell, axis: str, lines: Sequence[int]) -> int:
    return lines[cell.y_high] if axis == "y" else lines[cell.x_high]


def perpendicular_max_distance(
    first: AbstractCell,
    second: AbstractCell,
    *,
    axis: str,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
) -> int:
    if axis == "y":
        return interval_max_distance(
            x_lines[first.x_low],
            x_lines[first.x_high],
            x_lines[second.x_low],
            x_lines[second.x_high],
        )
    return interval_max_distance(
        y_lines[first.y_low],
        y_lines[first.y_high],
        y_lines[second.y_low],
        y_lines[second.y_high],
    )


def axis_gap_lower_bound_scaled(
    first: AbstractCell,
    second: AbstractCell,
    *,
    axis: str,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
    denominator: int,
) -> int:
    perpendicular = perpendicular_max_distance(
        first,
        second,
        axis=axis,
        x_lines=x_lines,
        y_lines=y_lines,
    )
    if perpendicular >= denominator:
        return 0
    root_square = denominator * denominator - perpendicular * perpendicular
    return math.isqrt(root_square * ORDERED_CHAIN_SQRT_SCALE * ORDERED_CHAIN_SQRT_SCALE)


def ordered_chain_axes(axis: str) -> tuple[str, ...]:
    return ("x", "y") if axis == "both" else (axis,)


def find_axis_ordered_chain_violations(
    boxes: Sequence[CenterBox],
    *,
    axis: str,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
    denominator: int,
    tolerance: float,
    max_violations: int,
) -> list[OrderedChainViolation]:
    axis_lines = y_lines if axis == "y" else x_lines
    cells_by_square = {box.square: box_cell(box) for box in boxes}
    sorted_squares = sorted(
        cells_by_square,
        key=lambda square: (
            axis_low(cells_by_square[square], axis, axis_lines),
            axis_high(cells_by_square[square], axis, axis_lines),
            square,
        ),
    )
    tolerance_scaled = math.ceil(tolerance * denominator * ORDERED_CHAIN_SQRT_SCALE)
    threshold_extra = max(0, tolerance_scaled)
    violations: list[OrderedChainViolation] = []
    for start_position, start_square in enumerate(sorted_squares):
        start_cell = cells_by_square[start_square]
        best_required: dict[int, int] = {start_square: 0}
        predecessor: dict[int, int] = {}
        for current_square in sorted_squares[start_position:]:
            if current_square not in best_required:
                continue
            current_cell = cells_by_square[current_square]
            required_scaled = best_required[current_square]
            available_units = (
                axis_high(current_cell, axis, axis_lines)
                - axis_low(start_cell, axis, axis_lines)
            )
            excess_scaled = (
                required_scaled
                - available_units * ORDERED_CHAIN_SQRT_SCALE
                - threshold_extra
            )
            if excess_scaled > 0:
                chain = [current_square]
                while chain[-1] != start_square:
                    chain.append(predecessor[chain[-1]])
                chain.reverse()
                if len(chain) >= 3:
                    chain_cells = tuple(cells_by_square[square] for square in chain)
                    required_span = required_scaled / (
                        denominator * ORDERED_CHAIN_SQRT_SCALE
                    )
                    available_span = available_units / denominator
                    violations.append(
                        OrderedChainViolation(
                            axis=axis,
                            squares=tuple(chain),
                            cells=chain_cells,
                            required_span=required_span,
                            available_span=available_span,
                            excess=required_span - available_span,
                        )
                    )
                    if len(violations) >= max_violations:
                        break

            for next_square in sorted_squares:
                if next_square == current_square:
                    continue
                next_cell = cells_by_square[next_square]
                if axis_high(current_cell, axis, axis_lines) > axis_low(
                    next_cell,
                    axis,
                    axis_lines,
                ):
                    continue
                edge = axis_gap_lower_bound_scaled(
                    current_cell,
                    next_cell,
                    axis=axis,
                    x_lines=x_lines,
                    y_lines=y_lines,
                    denominator=denominator,
                )
                candidate = required_scaled + edge
                if candidate > best_required.get(next_square, -1):
                    best_required[next_square] = candidate
                    predecessor[next_square] = current_square
        if len(violations) >= max_violations:
            break
    return violations


def minimize_ordered_chain_violations(
    violations: Sequence[OrderedChainViolation],
    *,
    max_violations: int,
) -> list[OrderedChainViolation]:
    unique: dict[tuple[int, ...], OrderedChainViolation] = {}
    for violation in violations:
        key = tuple(sorted(violation.squares))
        current = unique.get(key)
        if current is None or violation.excess > current.excess:
            unique[key] = violation
    ordered = sorted(
        unique.values(),
        key=lambda violation: (len(violation.squares), -violation.excess),
    )
    minimal: list[OrderedChainViolation] = []
    minimal_square_sets: list[set[int]] = []
    for violation in ordered:
        square_set = set(violation.squares)
        if any(other < square_set for other in minimal_square_sets):
            continue
        minimal.append(violation)
        minimal_square_sets.append(square_set)
        if len(minimal) >= max_violations:
            break
    return minimal


def find_ordered_chain_violations(
    boxes: Sequence[CenterBox],
    *,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
    denominator: int,
    axis: str,
    tolerance: float,
    max_violations: int,
) -> list[OrderedChainViolation]:
    if len(boxes) < 2 or max_violations <= 0:
        return []
    violations: list[OrderedChainViolation] = []
    for current_axis in ordered_chain_axes(axis):
        violations.extend(
            find_axis_ordered_chain_violations(
                boxes,
                axis=current_axis,
                x_lines=x_lines,
                y_lines=y_lines,
                denominator=denominator,
                tolerance=tolerance,
                max_violations=max_violations,
            )
        )
    return minimize_ordered_chain_violations(
        violations,
        max_violations=max_violations,
    )


def side_for_edge_cell(cell: AbstractCell, x_line_count: int) -> str | None:
    if cell.x_low == 0:
        return "L"
    if cell.x_high == x_line_count - 1:
        return "R"
    return None


def center_gap_lower_bound_scaled(
    first: AbstractCell,
    second: AbstractCell,
    *,
    x_lines: Sequence[int],
    denominator: int,
) -> int:
    horizontal = interval_max_distance(
        x_lines[first.x_low],
        x_lines[first.x_high],
        x_lines[second.x_low],
        x_lines[second.x_high],
    )
    if horizontal >= denominator:
        return 0
    root_square = denominator * denominator - horizontal * horizontal
    return math.isqrt(root_square * SIDE_CHAIN_SCALE * SIDE_CHAIN_SCALE) // denominator


def alternating_chain_lower_bound_scaled(
    *,
    width: Fraction,
    gaps: int,
) -> int | None:
    certified = CERTIFIED_ALTERNATING_CHAIN_BOUNDS.get((width, gaps))
    if certified is not None:
        return certified
    width_units = width.numerator * SIDE_CHAIN_SCALE // width.denominator
    if width_units >= SIDE_CHAIN_SCALE:
        return 0
    root_square = SIDE_CHAIN_SCALE * SIDE_CHAIN_SCALE - width_units * width_units
    return gaps * math.isqrt(root_square)


def side_chain_bound_for_order(
    cells: Sequence[AbstractCell],
    sides: Sequence[str],
    *,
    width: Fraction,
    x_lines: Sequence[int],
    denominator: int,
) -> tuple[int, tuple[SideChainSegment, ...]]:
    segments: list[SideChainSegment] = []
    required_scaled = 0
    index = 0
    while index + 1 < len(cells):
        if (
            sides[index] in {"L", "R"}
            and sides[index + 1] in {"L", "R"}
            and sides[index] != sides[index + 1]
        ):
            end = index + 1
            while (
                end + 1 < len(cells)
                and sides[end] in {"L", "R"}
                and sides[end + 1] in {"L", "R"}
                and sides[end] != sides[end + 1]
            ):
                end += 1
            gaps = end - index
            bound = alternating_chain_lower_bound_scaled(width=width, gaps=gaps)
            if bound is None:
                raise RuntimeError("alternating-chain fallback unexpectedly failed")
            side_text = "".join(sides[index : end + 1])
            segments.append(
                SideChainSegment(
                    kind="alternating",
                    start=index,
                    end=end,
                    sides=side_text,
                    required_scaled=bound,
                )
            )
            required_scaled += bound
            index = end
            continue

        bound = center_gap_lower_bound_scaled(
            cells[index],
            cells[index + 1],
            x_lines=x_lines,
            denominator=denominator,
        )
        side_text = sides[index] + sides[index + 1]
        segments.append(
            SideChainSegment(
                kind="center-gap",
                start=index,
                end=index + 1,
                sides=side_text,
                required_scaled=bound,
            )
        )
        required_scaled += bound
        index += 1
    return required_scaled, tuple(segments)


def y_order_is_consistent(
    order: Sequence[int],
    cells: Sequence[AbstractCell],
    *,
    y_lines: Sequence[int],
) -> bool:
    positions = {item: position for position, item in enumerate(order)}
    for first, second in itertools.permutations(range(len(cells)), 2):
        if y_lines[cells[first].y_high] < y_lines[cells[second].y_low]:
            if positions[first] > positions[second]:
                return False
    return True


def side_chain_violation_for_subset(
    squares: Sequence[int],
    cells: Sequence[AbstractCell],
    sides: Sequence[str],
    *,
    width: Fraction,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
    denominator: int,
    tolerance_scaled: int,
) -> SideChainViolation | None:
    if len(squares) < 2:
        return None

    best_order: tuple[int, ...] | None = None
    best_segments: tuple[SideChainSegment, ...] = ()
    best_required_scaled: int | None = None
    for order in itertools.permutations(range(len(cells))):
        if not y_order_is_consistent(order, cells, y_lines=y_lines):
            continue
        ordered_cells = [cells[index] for index in order]
        ordered_sides = [sides[index] for index in order]
        required_scaled, segments = side_chain_bound_for_order(
            ordered_cells,
            ordered_sides,
            width=width,
            x_lines=x_lines,
            denominator=denominator,
        )
        if best_required_scaled is None or required_scaled < best_required_scaled:
            best_order = tuple(order)
            best_required_scaled = required_scaled
            best_segments = segments
    if best_order is None or best_required_scaled is None:
        return None

    available_units = max(y_lines[cell.y_high] for cell in cells) - min(
        y_lines[cell.y_low] for cell in cells
    )
    available_scaled = (
        available_units * SIDE_CHAIN_SCALE + denominator - 1
    ) // denominator
    if best_required_scaled <= available_scaled + tolerance_scaled:
        return None
    ordered_squares = tuple(squares[index] for index in best_order)
    ordered_cells = tuple(cells[index] for index in best_order)
    ordered_sides = "".join(sides[index] for index in best_order)
    return SideChainViolation(
        squares=ordered_squares,
        cells=ordered_cells,
        sides=ordered_sides,
        segments=best_segments,
        required_scaled=best_required_scaled,
        available_scaled=available_scaled,
        scale=SIDE_CHAIN_SCALE,
    )


def minimize_side_chain_violations(
    violations: Sequence[SideChainViolation],
    *,
    max_violations: int,
) -> list[SideChainViolation]:
    unique: dict[tuple[int, ...], SideChainViolation] = {}
    for violation in violations:
        key = tuple(sorted(violation.squares))
        current = unique.get(key)
        if current is None or violation.excess > current.excess:
            unique[key] = violation
    ordered = sorted(
        unique.values(),
        key=lambda violation: (len(violation.squares), -violation.excess),
    )
    minimal: list[SideChainViolation] = []
    minimal_square_sets: list[set[int]] = []
    for violation in ordered:
        square_set = set(violation.squares)
        if any(other < square_set for other in minimal_square_sets):
            continue
        minimal.append(violation)
        minimal_square_sets.append(square_set)
        if len(minimal) >= max_violations:
            break
    return minimal


def find_side_chain_violations(
    boxes: Sequence[CenterBox],
    *,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
    denominator: int,
    tolerance: float,
    max_violations: int,
) -> list[SideChainViolation]:
    if len(boxes) < 2 or max_violations <= 0:
        return []
    width = Fraction(x_lines[-1], denominator)
    cells_by_square = {box.square: box_cell(box) for box in boxes}
    sorted_squares = sorted(
        cells_by_square,
        key=lambda square: (
            y_lines[cells_by_square[square].y_low],
            y_lines[cells_by_square[square].y_high],
            x_lines[cells_by_square[square].x_low],
            square,
        ),
    )
    tolerance_scaled = math.ceil(tolerance * SIDE_CHAIN_SCALE)
    violations: list[SideChainViolation] = []
    for start in range(len(sorted_squares)):
        cells: list[AbstractCell] = []
        squares: list[int] = []
        sides: list[str] = []
        for end in range(start, len(sorted_squares)):
            square = sorted_squares[end]
            cell = cells_by_square[square]
            side = side_for_edge_cell(cell, len(x_lines))
            if side is None:
                side = "?"
            cells.append(cell)
            squares.append(square)
            sides.append(side)
            violation = side_chain_violation_for_subset(
                squares,
                cells,
                sides,
                width=width,
                x_lines=x_lines,
                y_lines=y_lines,
                denominator=denominator,
                tolerance_scaled=tolerance_scaled,
            )
            if violation is not None:
                violations.append(violation)
                if len(violations) >= max_violations:
                    return minimize_side_chain_violations(
                        violations,
                        max_violations=max_violations,
                    )
    return minimize_side_chain_violations(
        violations,
        max_violations=max_violations,
    )


def ordered_chain_cut_key(
    violation: OrderedChainViolation,
) -> tuple[tuple[int, AbstractCell], ...]:
    return tuple(sorted(zip(violation.squares, violation.cells)))


def side_chain_cut_key(
    violation: SideChainViolation,
) -> tuple[tuple[int, AbstractCell], ...]:
    return tuple(sorted(zip(violation.squares, violation.cells)))


def add_ordered_chain_cut(
    solver: Solver,
    line_vars: LineVars,
    unit_values: dict[int, bool],
    violation: OrderedChainViolation,
) -> int:
    clause: list[int] = []
    for square, cell in zip(violation.squares, violation.cells):
        for literal in line_vars.cell_literals(square, cell):
            unit_value = unit_values.get(abs(literal))
            literal_value = literal > 0
            if unit_value is None:
                clause.append(-literal)
            elif unit_value == literal_value:
                continue
            else:
                return 0
    return add_clause(solver, tuple(sorted(set(clause))))


def add_side_chain_cut(
    solver: Solver,
    line_vars: LineVars,
    unit_values: dict[int, bool],
    violation: SideChainViolation,
) -> int:
    clause: list[int] = []
    for square, cell in zip(violation.squares, violation.cells):
        for literal in line_vars.cell_literals(square, cell):
            unit_value = unit_values.get(abs(literal))
            literal_value = literal > 0
            if unit_value is None:
                clause.append(-literal)
            elif unit_value == literal_value:
                continue
            else:
                return 0
    return add_clause(solver, tuple(sorted(set(clause))))


def projection_range(
    cell: AbstractCell,
    direction: tuple[int, int],
    *,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
) -> tuple[int, int]:
    u, v = direction
    values = [
        u * x + v * y
        for x, y in cell_corners(cell, x_lines=x_lines, y_lines=y_lines)
    ]
    return min(values), max(values)


def subset_projection_box(
    cells: Sequence[AbstractCell],
    direction: tuple[int, int],
    *,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
) -> tuple[int, int, int, int]:
    axis_min = math.inf
    axis_max = -math.inf
    perp_min = math.inf
    perp_max = -math.inf
    u, v = direction
    for cell in cells:
        low, high = projection_range(
            cell,
            direction,
            x_lines=x_lines,
            y_lines=y_lines,
        )
        perp_low, perp_high = projection_range(
            cell,
            (-v, u),
            x_lines=x_lines,
            y_lines=y_lines,
        )
        axis_min = min(axis_min, low)
        axis_max = max(axis_max, high)
        perp_min = min(perp_min, perp_low)
        perp_max = max(perp_max, perp_high)
    return int(axis_min), int(axis_max), int(perp_min), int(perp_max)


def minimize_rotated_projection_violations(
    violations: Sequence[RotatedProjectionViolation],
    *,
    max_violations: int,
) -> list[RotatedProjectionViolation]:
    minimal: list[RotatedProjectionViolation] = []
    violation_sets = [
        (frozenset(violation.squares), violation) for violation in violations
    ]
    for subset, violation in violation_sets:
        if any(other_subset < subset for other_subset, _ in violation_sets):
            continue
        minimal.append(violation)
    return sorted(
        minimal,
        key=lambda violation: (
            -violation.overage,
            violation.upper,
            violation.width_index * violation.height_index,
            violation.width_index + violation.height_index,
            len(violation.squares),
            violation.squares,
        ),
    )[:max_violations]


def find_rotated_projection_violations(
    boxes: Sequence[CenterBox],
    *,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
    denominator: int,
    atlas: Atlas,
    direction_max: int,
    max_violations: int,
    cut_mode: str,
    expansion_cache: RotatedProjectionExpansionCache,
) -> list[RotatedProjectionViolation]:
    if direction_max <= 0 or max_violations <= 0:
        return []
    directions = primitive_rotated_directions(direction_max)
    if not directions:
        return []
    violations: list[RotatedProjectionViolation] = []
    for size in range(2, len(boxes) + 1):
        for subset in itertools.combinations(boxes, size):
            squares = tuple(box.square for box in subset)
            cells = tuple(
                AbstractCell(box.x_low, box.x_high, box.y_low, box.y_high)
                for box in subset
            )
            best: RotatedProjectionViolation | None = None
            for direction in directions:
                violation = rotated_projection_violation_for_cells(
                    squares,
                    cells,
                    direction,
                    x_lines=x_lines,
                    y_lines=y_lines,
                    denominator=denominator,
                    atlas=atlas,
                )
                if violation is None:
                    continue
                if best is None or (
                    violation.upper,
                    violation.width_index * violation.height_index,
                    violation.width_index + violation.height_index,
                    violation.direction,
                ) < (
                    best.upper,
                    best.width_index * best.height_index,
                    best.width_index + best.height_index,
                    best.direction,
                ):
                    best = violation
            if best is not None:
                if cut_mode == "expanded":
                    best = cached_expand_rotated_projection_violation(
                        best,
                        x_count=len(x_lines),
                        y_count=len(y_lines),
                        x_lines=x_lines,
                        y_lines=y_lines,
                        denominator=denominator,
                        atlas=atlas,
                        cache=expansion_cache,
                    )
                violations.append(best)
    return minimize_rotated_projection_violations(
        violations,
        max_violations=max_violations,
    )


def rotated_projection_expansion_key(
    violation: RotatedProjectionViolation,
) -> tuple[tuple[int, ...], tuple[AbstractCell, ...], tuple[int, int]]:
    return violation.squares, violation.cells, violation.direction


def cached_expand_rotated_projection_violation(
    violation: RotatedProjectionViolation,
    *,
    x_count: int,
    y_count: int,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
    denominator: int,
    atlas: Atlas,
    cache: RotatedProjectionExpansionCache,
) -> RotatedProjectionViolation:
    key = rotated_projection_expansion_key(violation)
    cached = cache.get(key)
    if cached is not None:
        return cached
    expanded = expand_rotated_projection_violation(
        violation,
        x_count=x_count,
        y_count=y_count,
        x_lines=x_lines,
        y_lines=y_lines,
        denominator=denominator,
        atlas=atlas,
    )
    cache[key] = expanded
    return expanded


def rotated_projection_violation_for_cells(
    squares: tuple[int, ...],
    cells: tuple[AbstractCell, ...],
    direction: tuple[int, int],
    *,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
    denominator: int,
    atlas: Atlas,
) -> RotatedProjectionViolation | None:
    axis_min, axis_max, perp_min, perp_max = subset_projection_box(
        cells,
        direction,
        x_lines=x_lines,
        y_lines=y_lines,
    )
    u, v = direction
    norm_square = u * u + v * v
    width_index = projection_atlas_index(
        axis_max - axis_min,
        norm_square,
        denominator,
    )
    height_index = projection_atlas_index(
        perp_max - perp_min,
        norm_square,
        denominator,
    )
    upper = atlas.upper_bound(width_index, height_index)
    if upper is None or len(squares) <= upper:
        return None
    return RotatedProjectionViolation(
        squares=squares,
        cells=cells,
        direction=direction,
        axis_min=axis_min,
        axis_max=axis_max,
        perp_min=perp_min,
        perp_max=perp_max,
        width_index=width_index,
        height_index=height_index,
        upper=upper,
    )


def expand_rotated_projection_violation(
    violation: RotatedProjectionViolation,
    *,
    x_count: int,
    y_count: int,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
    denominator: int,
    atlas: Atlas,
) -> RotatedProjectionViolation:
    """Greedily enlarge rotated-projection line boxes while preserving the cut."""

    current = violation
    cells = list(violation.cells)
    while True:
        current_coverage = math.prod(cell_area(cell) for cell in cells)
        candidates: list[tuple[int, int, RotatedProjectionViolation]] = []

        def consider(order: int, index: int, cell: AbstractCell) -> None:
            new_cells = list(cells)
            new_cells[index] = cell
            new_violation = rotated_projection_violation_for_cells(
                current.squares,
                tuple(new_cells),
                current.direction,
                x_lines=x_lines,
                y_lines=y_lines,
                denominator=denominator,
                atlas=atlas,
            )
            if new_violation is None:
                return
            coverage = math.prod(cell_area(candidate) for candidate in new_cells)
            if coverage <= current_coverage:
                return
            candidates.append((coverage - current_coverage, -order, new_violation))

        for index, cell in enumerate(cells):
            base_order = 4 * index
            if cell.x_low > 0:
                consider(
                    base_order,
                    index,
                    AbstractCell(
                        cell.x_low - 1,
                        cell.x_high,
                        cell.y_low,
                        cell.y_high,
                    ),
                )
            if cell.x_high < x_count - 1:
                consider(
                    base_order + 1,
                    index,
                    AbstractCell(
                        cell.x_low,
                        cell.x_high + 1,
                        cell.y_low,
                        cell.y_high,
                    ),
                )
            if cell.y_low > 0:
                consider(
                    base_order + 2,
                    index,
                    AbstractCell(
                        cell.x_low,
                        cell.x_high,
                        cell.y_low - 1,
                        cell.y_high,
                    ),
                )
            if cell.y_high < y_count - 1:
                consider(
                    base_order + 3,
                    index,
                    AbstractCell(
                        cell.x_low,
                        cell.x_high,
                        cell.y_low,
                        cell.y_high + 1,
                    ),
                )

        if not candidates:
            return current
        _, _, current = max(candidates)
        cells = list(current.cells)


def rotated_projection_cut_key(
    violation: RotatedProjectionViolation,
) -> tuple[tuple[int, AbstractCell], ...]:
    return tuple(sorted(zip(violation.squares, violation.cells)))


def add_rotated_projection_cut(
    solver: Solver,
    line_vars: LineVars,
    unit_values: dict[int, bool],
    violation: RotatedProjectionViolation,
) -> int:
    clause: list[int] = []
    for square, cell in zip(violation.squares, violation.cells):
        for literal in line_vars.cell_literals(square, cell):
            unit_value = unit_values.get(abs(literal))
            literal_value = literal > 0
            if unit_value is None:
                clause.append(-literal)
            elif unit_value == literal_value:
                continue
            else:
                return 0
    return add_clause(solver, tuple(sorted(set(clause))))


def transition_interval(model: set[int], variables: Sequence[int]) -> tuple[int, int]:
    true_indices = [index for index, variable in enumerate(variables) if variable in model]
    false_indices = [index for index, variable in enumerate(variables) if variable not in model]
    if not true_indices or not false_indices:
        raise RuntimeError("line assignment is missing a boundary transition")
    low = max(true_indices)
    high = min(index for index in false_indices if index > low)
    return low, high


def model_boxes(model: Sequence[int], line_vars: LineVars) -> list[CenterBox]:
    positives = {literal for literal in model if literal > 0}
    boxes: list[CenterBox] = []
    for square in range(line_vars.n):
        x_low, x_high = transition_interval(
            positives,
            [line_vars.x(square, line) for line in range(line_vars.x_count)],
        )
        y_low, y_high = transition_interval(
            positives,
            [line_vars.y(square, line) for line in range(line_vars.y_count)],
        )
        boxes.append(
            CenterBox(
                square=square,
                x_low=x_low,
                x_high=x_high,
                y_low=y_low,
                y_high=y_high,
            )
        )
    return boxes


def box_payload(
    boxes: Sequence[CenterBox],
    *,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
    denominator: int,
) -> list[dict[str, object]]:
    return [
        {
            "square": box.square + 1,
            "x_line_indices": [box.x_low, box.x_high],
            "y_line_indices": [box.y_low, box.y_high],
            "x_interval": [
                str(Fraction(x_lines[box.x_low], denominator)),
                str(Fraction(x_lines[box.x_high], denominator)),
            ],
            "y_interval": [
                str(Fraction(y_lines[box.y_low], denominator)),
                str(Fraction(y_lines[box.y_high], denominator)),
            ],
        }
        for box in boxes
    ]


def center_search_start(
    bounds: Sequence[tuple[float, float]],
    start_index: int,
) -> list[float]:
    if start_index == 0:
        return [(low + high) / 2 for low, high in bounds]
    values: list[float] = []
    pattern = start_index - 1
    for coordinate, (low, high) in enumerate(bounds):
        values.append(high if (pattern >> (coordinate % 8)) & 1 else low)
    return values


def search_center_feasible_model(
    boxes: Sequence[CenterBox],
    *,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
    denominator: int,
    starts: int,
    tolerance: float,
    maxiter: int,
) -> CenterSearchResult:
    intervals: list[tuple[float, float]] = []
    for box in boxes:
        intervals.append(
            (x_lines[box.x_low] / denominator, x_lines[box.x_high] / denominator)
        )
        intervals.append(
            (y_lines[box.y_low] / denominator, y_lines[box.y_high] / denominator)
        )

    pairs = [(i, j) for i in range(len(boxes)) for j in range(i + 1, len(boxes))]
    if not pairs:
        centers = tuple(
            (
                (intervals[2 * index][0] + intervals[2 * index][1]) / 2,
                (intervals[2 * index + 1][0] + intervals[2 * index + 1][1]) / 2,
            )
            for index in range(len(boxes))
        )
        return CenterSearchResult(
            status="feasible",
            starts=0,
            min_margin=None,
            message="no pair constraints",
            centers=centers,
        )

    try:
        import numpy as np
        from scipy.optimize import minimize
    except ImportError as error:  # pragma: no cover - exercised only before setup.
        return CenterSearchResult(
            status="unavailable",
            starts=starts,
            min_margin=None,
            message=str(error),
        )

    def margins(point: np.ndarray) -> np.ndarray:
        return np.array(
            [
                (point[2 * i] - point[2 * j]) ** 2
                + (point[2 * i + 1] - point[2 * j + 1]) ** 2
                - 1.0
                for i, j in pairs
            ]
        )

    def objective(point: np.ndarray) -> float:
        deficits = np.maximum(0.0, -margins(point))
        return float(np.dot(deficits, deficits))

    best_point: np.ndarray | None = None
    best_margin: float | None = None
    best_message = "no optimization run"
    bounded_starts = max(1, starts)
    for start_index in range(bounded_starts):
        initial = np.array(center_search_start(intervals, start_index), dtype=float)
        result = minimize(
            objective,
            initial,
            bounds=intervals,
            method="SLSQP",
            options={"maxiter": maxiter, "ftol": 1e-12, "disp": False},
        )
        margin = float(margins(result.x).min())
        if best_margin is None or margin > best_margin:
            best_point = result.x
            best_margin = margin
            best_message = str(result.message)
        if margin >= -tolerance:
            centers = tuple(
                (float(result.x[2 * index]), float(result.x[2 * index + 1]))
                for index in range(len(boxes))
            )
            return CenterSearchResult(
                status="feasible",
                starts=start_index + 1,
                min_margin=margin,
                message=str(result.message),
                centers=centers,
            )

    centers = None
    if best_point is not None:
        centers = tuple(
            (float(best_point[2 * index]), float(best_point[2 * index + 1]))
            for index in range(len(boxes))
        )
    return CenterSearchResult(
        status="not_found",
        starts=bounded_starts,
        min_margin=best_margin,
        message=best_message,
        centers=centers,
    )


def center_search_payload(result: CenterSearchResult) -> dict[str, object]:
    payload: dict[str, object] = {
        "status": result.status,
        "starts": result.starts,
        "min_margin": result.min_margin,
        "message": result.message,
    }
    if result.centers is not None:
        payload["centers"] = [{"x": x, "y": y} for x, y in result.centers]
    return payload


def square_pair_margin(left: Sequence[float], right: Sequence[float]) -> float:
    left_theta = left[2]
    right_theta = right[2]
    left_axes = (
        (math.cos(left_theta), math.sin(left_theta)),
        (-math.sin(left_theta), math.cos(left_theta)),
    )
    right_axes = (
        (math.cos(right_theta), math.sin(right_theta)),
        (-math.sin(right_theta), math.cos(right_theta)),
    )
    delta = (right[0] - left[0], right[1] - left[1])
    best = -math.inf
    for axis in (left_axes[0], left_axes[1], right_axes[0], right_axes[1]):
        projected_distance = abs(delta[0] * axis[0] + delta[1] * axis[1])
        left_radius = 0.5 * (
            abs(left_axes[0][0] * axis[0] + left_axes[0][1] * axis[1])
            + abs(left_axes[1][0] * axis[0] + left_axes[1][1] * axis[1])
        )
        right_radius = 0.5 * (
            abs(right_axes[0][0] * axis[0] + right_axes[0][1] * axis[1])
            + abs(right_axes[1][0] * axis[0] + right_axes[1][1] * axis[1])
        )
        best = max(best, projected_distance - left_radius - right_radius)
    return best


def square_overlap_score(
    squares: Sequence[Sequence[float]],
) -> tuple[float, float]:
    max_overlap, sum_overlap_squared, _, _ = square_overlap_details(squares)
    return max_overlap, sum_overlap_squared


def square_overlap_details(
    squares: Sequence[Sequence[float]],
) -> tuple[float, float, tuple[int, int] | None, float | None]:
    sum_overlap_squared = 0.0
    worst_pair: tuple[int, int] | None = None
    worst_margin: float | None = None
    for first_index, second_index in itertools.combinations(range(len(squares)), 2):
        margin = square_pair_margin(squares[first_index], squares[second_index])
        if worst_margin is None or margin < worst_margin:
            worst_margin = margin
            worst_pair = (first_index, second_index)
        if margin < 0.0:
            overlap = -margin
            sum_overlap_squared += overlap * overlap
    max_overlap = max(0.0, -worst_margin) if worst_margin is not None else 0.0
    return max_overlap, sum_overlap_squared, worst_pair, worst_margin


def square_search_start(
    bounds: Sequence[tuple[float, float]],
    start_index: int,
) -> list[float]:
    if start_index == 0:
        values: list[float] = []
        for coordinate, (low, high) in enumerate(bounds):
            if coordinate % 3 == 2:
                values.append(math.pi / 4)
            else:
                values.append((low + high) / 2)
        return values

    strip_theta_starts = (math.pi / 4, 0.72, 0.78)
    strip_start_count = 2 * len(strip_theta_starts)
    if start_index <= strip_start_count:
        theta = strip_theta_starts[(start_index - 1) % len(strip_theta_starts)]
        phase = (start_index - 1) // len(strip_theta_starts)
        count = len(bounds) // 3
        values = [
            (low + high) / 2 if coordinate % 3 != 2 else theta
            for coordinate, (low, high) in enumerate(bounds)
        ]
        ordered = sorted(
            range(count),
            key=lambda index: (
                bounds[3 * index + 1][0],
                bounds[3 * index + 1][1],
                bounds[3 * index][0],
                bounds[3 * index][1],
                index,
            ),
        )
        for rank, index in enumerate(ordered):
            x_low, x_high = bounds[3 * index]
            y_low, y_high = bounds[3 * index + 1]
            use_high_x = (rank + phase) % 2 == 0
            values[3 * index] = x_high if use_high_x else x_low
            values[3 * index + 1] = y_low if use_high_x else y_high
        return values

    values = []
    seed = (start_index - strip_start_count) * 1_103_515_245
    for coordinate, (low, high) in enumerate(bounds):
        fraction = ((seed + coordinate * 12_345) % 997) / 996
        if coordinate % 3 == 2:
            values.append((math.pi / 2) * fraction)
        else:
            values.append(low + (high - low) * fraction)
    return values


def search_square_feasible_model(
    boxes: Sequence[CenterBox],
    *,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
    denominator: int,
    starts: int,
    tolerance: float,
    maxiter: int,
) -> SquareSearchResult:
    bounds: list[tuple[float, float]] = []
    for box in boxes:
        bounds.append(
            (x_lines[box.x_low] / denominator, x_lines[box.x_high] / denominator)
        )
        bounds.append(
            (y_lines[box.y_low] / denominator, y_lines[box.y_high] / denominator)
        )
        bounds.append((0.0, math.pi / 2))

    if len(boxes) <= 1:
        squares = tuple(
            (
                (bounds[3 * index][0] + bounds[3 * index][1]) / 2,
                (bounds[3 * index + 1][0] + bounds[3 * index + 1][1]) / 2,
                math.pi / 4,
            )
            for index in range(len(boxes))
        )
        return SquareSearchResult(
            status="feasible",
            starts=0,
            max_overlap=0.0,
            sum_overlap_squared=0.0,
            message="no pair constraints",
            squares=squares,
            worst_pair=None,
            worst_margin=None,
        )

    try:
        import numpy as np
        from scipy.optimize import minimize
    except ImportError as error:  # pragma: no cover - exercised only before setup.
        return SquareSearchResult(
            status="unavailable",
            starts=starts,
            max_overlap=None,
            sum_overlap_squared=None,
            message=str(error),
        )

    def unpack(point: np.ndarray) -> list[tuple[float, float, float]]:
        return [
            (
                float(point[3 * index]),
                float(point[3 * index + 1]),
                float(point[3 * index + 2]),
            )
            for index in range(len(boxes))
        ]

    def objective(point: np.ndarray) -> float:
        _, sum_overlap = square_overlap_score(unpack(point))
        return sum_overlap

    best_point: np.ndarray | None = None
    best_overlap: float | None = None
    best_sum: float | None = None
    best_worst_pair: tuple[int, int] | None = None
    best_worst_margin: float | None = None
    best_message = "no optimization run"
    bounded_starts = max(1, starts)
    for start_index in range(bounded_starts):
        initial = np.array(square_search_start(bounds, start_index), dtype=float)
        result = minimize(
            objective,
            initial,
            bounds=bounds,
            method="SLSQP",
            options={"maxiter": maxiter, "ftol": 1e-12, "disp": False},
        )
        squares = unpack(result.x)
        overlap, sum_overlap, worst_pair, worst_margin = square_overlap_details(
            squares
        )
        if best_sum is None or sum_overlap < best_sum:
            best_point = result.x
            best_overlap = overlap
            best_sum = sum_overlap
            best_worst_pair = worst_pair
            best_worst_margin = worst_margin
            best_message = str(result.message)
        if overlap <= tolerance:
            return SquareSearchResult(
                status="feasible",
                starts=start_index + 1,
                max_overlap=overlap,
                sum_overlap_squared=sum_overlap,
                message=str(result.message),
                squares=tuple(squares),
                worst_pair=worst_pair,
                worst_margin=worst_margin,
            )

    squares = tuple(unpack(best_point)) if best_point is not None else None
    return SquareSearchResult(
        status="not_found",
        starts=bounded_starts,
        max_overlap=best_overlap,
        sum_overlap_squared=best_sum,
        message=best_message,
        squares=squares,
        worst_pair=best_worst_pair,
        worst_margin=best_worst_margin,
    )


def square_search_payload(result: SquareSearchResult) -> dict[str, object]:
    payload: dict[str, object] = {
        "status": result.status,
        "starts": result.starts,
        "max_overlap": result.max_overlap,
        "sum_overlap_squared": result.sum_overlap_squared,
        "worst_margin": result.worst_margin,
        "message": result.message,
    }
    if result.worst_pair is not None:
        payload["worst_pair"] = [index + 1 for index in result.worst_pair]
    if result.squares is not None:
        payload["squares"] = [
            {"x": x, "y": y, "theta": theta}
            for x, y, theta in result.squares
        ]
    return payload


def scaled_boxes_for_center_boxes(
    boxes: Sequence[CenterBox],
    *,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
    scale_factor: int,
) -> tuple[ScaledBox, ...]:
    return tuple(
        ScaledBox(
            x_lines[box.x_low] * scale_factor,
            x_lines[box.x_high] * scale_factor,
            y_lines[box.y_low] * scale_factor,
            y_lines[box.y_high] * scale_factor,
        )
        for box in boxes
    )


def scaled_box_max_pair_distance_squared(
    first: ScaledBox,
    second: ScaledBox,
) -> int:
    dx = interval_max_distance(first.x_low, first.x_high, second.x_low, second.x_high)
    dy = interval_max_distance(first.y_low, first.y_high, second.y_low, second.y_high)
    return dx * dx + dy * dy


def scaled_box_min_pair_distance_squared(
    first: ScaledBox,
    second: ScaledBox,
) -> int:
    dx = interval_min_distance(first.x_low, first.x_high, second.x_low, second.x_high)
    dy = interval_min_distance(first.y_low, first.y_high, second.y_low, second.y_high)
    return dx * dx + dy * dy


def classify_center_boxes(
    boxes: tuple[ScaledBox, ...],
    threshold_squared: int,
) -> str:
    all_pairs_forced_apart = True
    for first, second in itertools.combinations(boxes, 2):
        if scaled_box_max_pair_distance_squared(first, second) < threshold_squared:
            return "infeasible"
        if scaled_box_min_pair_distance_squared(first, second) < threshold_squared:
            all_pairs_forced_apart = False
    if all_pairs_forced_apart:
        return "feasible"
    return "unknown"


def choose_center_branch(
    boxes: tuple[ScaledBox, ...],
    threshold_squared: int,
) -> tuple[int, str] | None:
    best: tuple[int, int, str] | None = None
    for first_index, second_index in itertools.combinations(range(len(boxes)), 2):
        first = boxes[first_index]
        second = boxes[second_index]
        if scaled_box_min_pair_distance_squared(first, second) >= threshold_squared:
            continue
        for index, box in ((first_index, first), (second_index, second)):
            x_width = box.x_high - box.x_low
            y_width = box.y_high - box.y_low
            if x_width > 1 and (best is None or x_width > best[0]):
                best = (x_width, index, "x")
            if y_width > 1 and (best is None or y_width > best[0]):
                best = (y_width, index, "y")
    if best is None:
        return None
    _, index, axis = best
    return index, axis


def split_center_boxes(
    boxes: tuple[ScaledBox, ...],
    index: int,
    axis: str,
) -> tuple[tuple[ScaledBox, ...], tuple[ScaledBox, ...]] | None:
    box = boxes[index]
    if axis == "x":
        if box.x_high - box.x_low <= 1:
            return None
        midpoint = (box.x_low + box.x_high) // 2
        low_box = ScaledBox(box.x_low, midpoint, box.y_low, box.y_high)
        high_box = ScaledBox(midpoint, box.x_high, box.y_low, box.y_high)
    else:
        if box.y_high - box.y_low <= 1:
            return None
        midpoint = (box.y_low + box.y_high) // 2
        low_box = ScaledBox(box.x_low, box.x_high, box.y_low, midpoint)
        high_box = ScaledBox(box.x_low, box.x_high, midpoint, box.y_high)

    first = list(boxes)
    second = list(boxes)
    first[index] = low_box
    second[index] = high_box
    return tuple(first), tuple(second)


def check_center_interval_feasibility(
    boxes: Sequence[CenterBox],
    *,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
    denominator: int,
    resolution_depth: int,
    max_nodes: int,
) -> CenterIntervalCheck:
    scale_factor = 1 << resolution_depth
    scaled_denominator = denominator * scale_factor
    threshold_squared = scaled_denominator * scaled_denominator
    initial = scaled_boxes_for_center_boxes(
        boxes,
        x_lines=x_lines,
        y_lines=y_lines,
        scale_factor=scale_factor,
    )
    stack = [initial]
    nodes = 0
    while stack:
        current = stack.pop()
        nodes += 1
        if nodes > max_nodes:
            return CenterIntervalCheck(
                status="unknown",
                nodes=nodes,
                resolution_depth=resolution_depth,
                max_nodes=max_nodes,
            )

        status = classify_center_boxes(current, threshold_squared)
        if status == "infeasible":
            continue
        if status == "feasible":
            return CenterIntervalCheck(
                status="feasible",
                nodes=nodes,
                resolution_depth=resolution_depth,
                max_nodes=max_nodes,
            )

        branch = choose_center_branch(current, threshold_squared)
        if branch is None:
            return CenterIntervalCheck(
                status="unknown",
                nodes=nodes,
                resolution_depth=resolution_depth,
                max_nodes=max_nodes,
            )
        split = split_center_boxes(current, branch[0], branch[1])
        if split is None:
            return CenterIntervalCheck(
                status="unknown",
                nodes=nodes,
                resolution_depth=resolution_depth,
                max_nodes=max_nodes,
            )
        stack.extend(split)

    return CenterIntervalCheck(
        status="infeasible",
        nodes=nodes,
        resolution_depth=resolution_depth,
        max_nodes=max_nodes,
    )


def center_interval_check_payload(check: CenterIntervalCheck) -> dict[str, object]:
    return {
        "status": check.status,
        "nodes": check.nodes,
        "resolution_depth": check.resolution_depth,
        "max_nodes": check.max_nodes,
    }


def center_interval_cut_key(
    boxes: Sequence[CenterBox],
) -> tuple[tuple[int, AbstractCell], ...]:
    return tuple((box.square, box_cell(box)) for box in boxes)


def add_center_interval_cut(
    solver: Solver,
    line_vars: LineVars,
    unit_values: dict[int, bool],
    boxes: Sequence[CenterBox],
) -> int:
    clause: list[int] = []
    for box in boxes:
        for literal in line_vars.cell_literals(box.square, box_cell(box)):
            unit_value = unit_values.get(abs(literal))
            literal_value = literal > 0
            if unit_value is None:
                clause.append(-literal)
            elif unit_value == literal_value:
                continue
            else:
                return 0
    return add_clause(solver, tuple(sorted(set(clause))))


def corner_sat_cells_for_boxes(
    boxes: Sequence[CenterBox],
    *,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
) -> list[GridCell]:
    cells: list[GridCell | None] = [None] * len(boxes)
    for box in boxes:
        cells[box.square] = GridCell(
            ix=box.x_low,
            iy=box.y_low,
            left=x_lines[box.x_low],
            right=x_lines[box.x_high],
            bottom=y_lines[box.y_low],
            top=y_lines[box.y_high],
        )
    result: list[GridCell] = []
    for cell in cells:
        if cell is None:
            raise RuntimeError("line SAT model did not assign one box per square")
        result.append(cell)
    return result


def corner_sat_cut_key(
    boxes: Sequence[CenterBox],
    subset: Sequence[int],
) -> tuple[tuple[int, AbstractCell], ...]:
    boxes_by_square = {box.square: box for box in boxes}
    key: list[tuple[int, AbstractCell]] = []
    for variable in subset:
        square = variable - 1
        key.append((square, box_cell(boxes_by_square[square])))
    return tuple(key)


def add_corner_sat_cut(
    solver: Solver,
    line_vars: LineVars,
    unit_values: dict[int, bool],
    boxes: Sequence[CenterBox],
    subset: Sequence[int],
) -> int:
    boxes_by_square = {box.square: box for box in boxes}
    clause: list[int] = []
    for variable in subset:
        square = variable - 1
        box = boxes_by_square[square]
        for literal in line_vars.cell_literals(square, box_cell(box)):
            unit_value = unit_values.get(abs(literal))
            literal_value = literal > 0
            if unit_value is None:
                clause.append(-literal)
            elif unit_value == literal_value:
                continue
            else:
                return 0
    return add_clause(solver, tuple(sorted(set(clause))))


def add_orientation_cell_cut(
    solver: Solver,
    line_vars: LineVars,
    unit_values: dict[int, bool],
    boxes: Sequence[CenterBox],
) -> int:
    return add_corner_sat_cut(
        solver,
        line_vars,
        unit_values,
        boxes,
        [box.square + 1 for box in boxes],
    )


def check_orientation_boxes_feasibility(
    boxes: Sequence[CenterBox],
    *,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
    denominator: int,
    args: argparse.Namespace,
    timeout_seconds: float,
) -> OrientationCellCheck:
    selected_cells = []
    for box in boxes:
        selected_cells.append(
            {
                "var": box.square + 1,
                "ix": box.x_low,
                "iy": box.y_low,
                "x_interval": [
                    str(Fraction(x_lines[box.x_low], denominator)),
                    str(Fraction(x_lines[box.x_high], denominator)),
                ],
                "y_interval": [
                    str(Fraction(y_lines[box.y_low], denominator)),
                    str(Fraction(y_lines[box.y_high], denominator)),
                ],
            }
        )
    payload: dict[str, object] = {"selected_cells": selected_cells}
    with tempfile.NamedTemporaryFile(
        "w", suffix=".json", prefix="line-orientation-cells-", delete=False
    ) as file:
        json.dump(payload, file)
        file.write("\n")
        temp_path = Path(file.name)

    try:
        try:
            result = subprocess.run(
                [
                    str(args.orientation_checker),
                    str(temp_path),
                    "--max-nodes",
                    str(args.orientation_cell_max_nodes),
                    "--max-depth",
                    str(args.orientation_cell_max_depth),
                    "--position-branch-weight",
                    str(args.orientation_cell_position_branch_weight),
                ],
                check=False,
                text=True,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                timeout=timeout_seconds if timeout_seconds > 0 else None,
            )
        except subprocess.TimeoutExpired as error:
            output = (error.stdout or "").strip()
            return OrientationCellCheck(
                status="timeout",
                nodes=None,
                max_nodes=args.orientation_cell_max_nodes,
                max_depth=args.orientation_cell_max_depth,
                checker=str(args.orientation_checker),
                output=output,
            )
    finally:
        try:
            temp_path.unlink()
        except FileNotFoundError:
            pass

    output = result.stdout.strip()
    if result.returncode != 0:
        return OrientationCellCheck(
            status="error",
            nodes=None,
            max_nodes=args.orientation_cell_max_nodes,
            max_depth=args.orientation_cell_max_depth,
            checker=str(args.orientation_checker),
            output=output,
        )
    first_line = output.splitlines()[-1] if output else ""
    status = first_line.split(":", 1)[0] if ":" in first_line else "unknown"
    if status not in {"infeasible", "feasible", "unknown"}:
        status = "unknown"
    match = re.search(r"nodes=(\d+)", first_line)
    nodes = int(match.group(1)) if match else None
    return OrientationCellCheck(
        status=status,
        nodes=nodes,
        max_nodes=args.orientation_cell_max_nodes,
        max_depth=args.orientation_cell_max_depth,
        checker=str(args.orientation_checker),
        output=output,
    )


def orientation_cell_expansion_coverage(boxes: Sequence[CenterBox]) -> int:
    return math.prod(
        (box.x_high - box.x_low) * (box.y_high - box.y_low) for box in boxes
    )


def minimize_orientation_cell_cut_boxes(
    boxes: Sequence[CenterBox],
    *,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
    denominator: int,
    args: argparse.Namespace,
) -> OrientationMinimizationResult:
    if not args.orientation_cell_minimize:
        return OrientationMinimizationResult(
            primary=tuple(boxes),
            certified=(),
            checks=0,
            elapsed=0.0,
        )

    checks = 0
    elapsed = 0.0
    min_size = max(1, args.orientation_cell_minimize_min_size)
    max_size = min(
        len(boxes) - 1,
        args.orientation_cell_minimize_max_size
        if args.orientation_cell_minimize_max_size > 0
        else len(boxes) - 1,
    )
    if min_size > max_size:
        return OrientationMinimizationResult(
            primary=tuple(boxes),
            certified=(),
            checks=0,
            elapsed=0.0,
        )

    for size in range(min_size, max_size + 1):
        certified_at_size: list[tuple[CenterBox, ...]] = []
        for indices in itertools.combinations(range(len(boxes)), size):
            if checks >= args.orientation_cell_max_minimization_checks:
                return OrientationMinimizationResult(
                    primary=certified_at_size[0] if certified_at_size else tuple(boxes),
                    certified=tuple(certified_at_size),
                    checks=checks,
                    elapsed=elapsed,
                )
            candidate = [boxes[index] for index in indices]
            started = time.monotonic()
            check = check_orientation_boxes_feasibility(
                candidate,
                x_lines=x_lines,
                y_lines=y_lines,
                denominator=denominator,
                args=args,
                timeout_seconds=args.orientation_cell_minimization_timeout_seconds,
            )
            elapsed += time.monotonic() - started
            checks += 1
            if check.status == "infeasible":
                certified = tuple(candidate)
                if args.orientation_cell_minimize_mode == "first":
                    return OrientationMinimizationResult(
                        primary=certified,
                        certified=(certified,),
                        checks=checks,
                        elapsed=elapsed,
                    )
                certified_at_size.append(certified)
        if certified_at_size:
            return OrientationMinimizationResult(
                primary=certified_at_size[0],
                certified=tuple(certified_at_size),
                checks=checks,
                elapsed=elapsed,
            )

    return OrientationMinimizationResult(
        primary=tuple(boxes),
        certified=(),
        checks=checks,
        elapsed=elapsed,
    )


def orientation_cell_expansion_candidates(
    boxes: Sequence[CenterBox],
    *,
    x_count: int,
    y_count: int,
) -> Iterator[list[CenterBox]]:
    for index, box in enumerate(boxes):
        replacements = []
        if box.x_low > 0:
            replacements.append(
                CenterBox(
                    box.square,
                    box.x_low - 1,
                    box.x_high,
                    box.y_low,
                    box.y_high,
                )
            )
        if box.x_high < x_count - 1:
            replacements.append(
                CenterBox(
                    box.square,
                    box.x_low,
                    box.x_high + 1,
                    box.y_low,
                    box.y_high,
                )
            )
        if box.y_low > 0:
            replacements.append(
                CenterBox(
                    box.square,
                    box.x_low,
                    box.x_high,
                    box.y_low - 1,
                    box.y_high,
                )
            )
        if box.y_high < y_count - 1:
            replacements.append(
                CenterBox(
                    box.square,
                    box.x_low,
                    box.x_high,
                    box.y_low,
                    box.y_high + 1,
                )
            )
        for replacement in replacements:
            candidate = list(boxes)
            candidate[index] = replacement
            yield candidate


def orientation_cell_expansion_added_span(
    current: Sequence[CenterBox],
    candidate: Sequence[CenterBox],
    *,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
) -> int:
    added = 0
    for old, new in zip(current, candidate):
        added += x_lines[old.x_low] - x_lines[new.x_low]
        added += x_lines[new.x_high] - x_lines[old.x_high]
        added += y_lines[old.y_low] - y_lines[new.y_low]
        added += y_lines[new.y_high] - y_lines[old.y_high]
    return added


def expand_orientation_cell_cut_boxes(
    boxes: Sequence[CenterBox],
    *,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
    denominator: int,
    args: argparse.Namespace,
) -> OrientationExpansionResult:
    current = list(boxes)
    certified: list[tuple[CenterBox, ...]] = []
    checks = 0
    elapsed = 0.0
    seen = {center_interval_cut_key(current)}
    while checks < args.orientation_cell_max_expansion_checks:
        current_coverage = orientation_cell_expansion_coverage(current)
        best: tuple[int, list[CenterBox]] | None = None
        candidates = sorted(
            orientation_cell_expansion_candidates(
                current,
                x_count=len(x_lines),
                y_count=len(y_lines),
            ),
            key=lambda candidate: (
                orientation_cell_expansion_added_span(
                    current,
                    candidate,
                    x_lines=x_lines,
                    y_lines=y_lines,
                ),
                -orientation_cell_expansion_coverage(candidate),
            ),
        )
        for candidate in candidates:
            key = center_interval_cut_key(candidate)
            if key in seen:
                continue
            seen.add(key)
            if checks >= args.orientation_cell_max_expansion_checks:
                break
            candidate_coverage = orientation_cell_expansion_coverage(candidate)
            if candidate_coverage <= current_coverage:
                continue
            started = time.monotonic()
            check = check_orientation_boxes_feasibility(
                candidate,
                x_lines=x_lines,
                y_lines=y_lines,
                denominator=denominator,
                args=args,
                timeout_seconds=args.orientation_cell_expansion_timeout_seconds,
            )
            elapsed += time.monotonic() - started
            checks += 1
            if check.status != "infeasible":
                continue
            certified.append(tuple(candidate))
            gain = candidate_coverage - current_coverage
            if best is None or (gain, candidate_coverage) > (
                best[0],
                orientation_cell_expansion_coverage(best[1]),
            ):
                best = (gain, candidate)
        if best is None:
            break
        current = best[1]
    return OrientationExpansionResult(
        primary=tuple(current),
        certified=tuple(certified),
        checks=checks,
        elapsed=elapsed,
    )


def neighborhood_orientation_cell_cut_boxes(
    boxes: Sequence[CenterBox],
    *,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
    denominator: int,
    args: argparse.Namespace,
) -> OrientationExpansionResult:
    current = list(boxes)
    current_coverage = orientation_cell_expansion_coverage(current)
    certified: list[tuple[CenterBox, ...]] = []
    checks = 0
    elapsed = 0.0
    candidates = sorted(
        orientation_cell_expansion_candidates(
            current,
            x_count=len(x_lines),
            y_count=len(y_lines),
        ),
        key=lambda candidate: (
            orientation_cell_expansion_added_span(
                current,
                candidate,
                x_lines=x_lines,
                y_lines=y_lines,
            ),
            -orientation_cell_expansion_coverage(candidate),
        ),
    )
    for candidate in candidates:
        if checks >= args.orientation_cell_max_expansion_checks:
            break
        candidate_coverage = orientation_cell_expansion_coverage(candidate)
        if candidate_coverage <= current_coverage:
            continue
        started = time.monotonic()
        check = check_orientation_boxes_feasibility(
            candidate,
            x_lines=x_lines,
            y_lines=y_lines,
            denominator=denominator,
            args=args,
            timeout_seconds=args.orientation_cell_expansion_timeout_seconds,
        )
        elapsed += time.monotonic() - started
        checks += 1
        if check.status == "infeasible":
            certified.append(tuple(candidate))
    primary = max(
        certified,
        key=orientation_cell_expansion_coverage,
        default=tuple(current),
    )
    return OrientationExpansionResult(
        primary=tuple(primary),
        certified=tuple(certified),
        checks=checks,
        elapsed=elapsed,
    )


def rectangle_axis_intervals(
    boxes: Sequence[CenterBox],
    *,
    lows: Sequence[int],
    highs: Sequence[int],
    lines: Sequence[int],
    denominator: int,
    axis: str,
    check_order: str,
) -> list[RectangleAxisInterval]:
    intervals: list[RectangleAxisInterval] = []
    for low in lows:
        for high in highs:
            if high <= low:
                continue
            if axis == "x":
                inside = frozenset(
                    box.square
                    for box in boxes
                    if low <= box.x_low and box.x_high <= high
                )
            else:
                inside = frozenset(
                    box.square
                    for box in boxes
                    if low <= box.y_low and box.y_high <= high
                )
            intervals.append(
                RectangleAxisInterval(
                    low=low,
                    high=high,
                    atlas_index=atlas_index(lines[high] - lines[low], denominator),
                    inside=inside,
                    span=lines[high] - lines[low],
                )
            )
    if check_order == "balanced":
        full_span = lines[-1] - lines[0]
        return sorted(
            intervals,
            key=lambda interval: (
                -len(interval.inside),
                -interval.span,
                abs(lines[interval.low] + lines[interval.high] - full_span),
                interval.low,
                interval.high,
            ),
        )
    return sorted(intervals, key=lambda interval: (interval.low, interval.high))


def rectangle_interval_pairs(
    x_intervals: Sequence[RectangleAxisInterval],
    y_intervals: Sequence[RectangleAxisInterval],
    *,
    check_order: str,
) -> Iterator[tuple[RectangleAxisInterval, RectangleAxisInterval]]:
    if check_order == "balanced":
        for rank_sum in range(len(x_intervals) + len(y_intervals) - 1):
            first_x = max(0, rank_sum - len(y_intervals) + 1)
            last_x = min(len(x_intervals) - 1, rank_sum)
            for x_rank in range(first_x, last_x + 1):
                yield x_intervals[x_rank], y_intervals[rank_sum - x_rank]
        return

    for x_interval in x_intervals:
        for y_interval in y_intervals:
            yield x_interval, y_interval


def projection_strip_upper(
    width: int,
    height: int,
    denominator: int,
) -> int | None:
    unit_square = denominator * denominator
    upper: int | None = None
    if width < denominator:
        required_y_square = unit_square - width * width
        y_steps = math.isqrt((height * height) // required_y_square)
        upper = y_steps + 1
    if height < denominator:
        required_x_square = unit_square - height * height
        x_steps = math.isqrt((width * width) // required_x_square)
        horizontal_upper = x_steps + 1
        upper = horizontal_upper if upper is None else min(upper, horizontal_upper)
    return upper


def find_rectangle_violations(
    boxes: Sequence[CenterBox],
    *,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
    denominator: int,
    atlas: Atlas,
    max_violations: int,
    max_rectangle_checks: int,
    selection: str,
    check_order: str,
    projection_strip_bounds: bool,
) -> tuple[list[RectangleViolation], int, bool]:
    x_lefts = sorted({box.x_low for box in boxes})
    x_rights = sorted({box.x_high for box in boxes})
    y_bottoms = sorted({box.y_low for box in boxes})
    y_tops = sorted({box.y_high for box in boxes})
    checks = 0
    truncated = False
    best_by_key: dict[tuple[int, int, int, int, int], RectangleViolation] = {}
    first_violations: list[RectangleViolation] = []

    x_intervals = rectangle_axis_intervals(
        boxes,
        lows=x_lefts,
        highs=x_rights,
        lines=x_lines,
        denominator=denominator,
        axis="x",
        check_order=check_order,
    )
    y_intervals = rectangle_axis_intervals(
        boxes,
        lows=y_bottoms,
        highs=y_tops,
        lines=y_lines,
        denominator=denominator,
        axis="y",
        check_order=check_order,
    )

    for x_interval, y_interval in rectangle_interval_pairs(
        x_intervals,
        y_intervals,
        check_order=check_order,
    ):
        if checks >= max_rectangle_checks:
            truncated = True
            break
        checks += 1
        inside = tuple(sorted(x_interval.inside & y_interval.inside))
        if len(inside) <= 1:
            continue
        upper = atlas.upper_bound(x_interval.atlas_index, y_interval.atlas_index)
        if projection_strip_bounds:
            projection_upper = projection_strip_upper(
                x_interval.span,
                y_interval.span,
                denominator,
            )
            if projection_upper is not None:
                upper = projection_upper if upper is None else min(upper, projection_upper)
        if upper is None or len(inside) <= upper:
            continue
        violation = RectangleViolation(
            left=x_interval.low,
            right=x_interval.high,
            bottom=y_interval.low,
            top=y_interval.high,
            width_index=x_interval.atlas_index,
            height_index=y_interval.atlas_index,
            upper=upper,
            inside=inside,
        )
        if selection == "first":
            first_violations.append(violation)
            if len(first_violations) >= max_violations:
                return first_violations, checks, False
            continue
        key = (violation.left, violation.right, violation.bottom, violation.top, upper)
        best_by_key[key] = violation

    violations = sorted(
        best_by_key.values(),
        key=lambda violation: (
            -violation.overage,
            violation.upper,
            violation.width_index * violation.height_index,
            violation.width_index + violation.height_index,
            len(violation.inside),
        ),
    )
    violations = maximal_rectangle_violations(violations)
    return violations[:max_violations], checks, truncated


def rectangle_contains(first: RectangleViolation, second: RectangleViolation) -> bool:
    return (
        first.left <= second.left
        and second.right <= first.right
        and first.bottom <= second.bottom
        and second.top <= first.top
    )


def maximal_rectangle_violations(
    violations: Sequence[RectangleViolation],
) -> list[RectangleViolation]:
    maximal: list[RectangleViolation] = []
    for violation in violations:
        if any(
            other is not violation
            and other.upper <= violation.upper
            and rectangle_contains(other, violation)
            for other in violations
        ):
            continue
        maximal.append(violation)
    return maximal


def rectangle_check_limit_for_iteration(
    args: argparse.Namespace,
    iteration: int,
) -> int:
    if (
        args.initial_rectangle_checks <= 0
        or args.rectangle_check_growth_interval <= 0
    ):
        return args.max_rectangle_checks
    phases = (iteration - 1) // args.rectangle_check_growth_interval
    limit = args.initial_rectangle_checks
    for _ in range(phases):
        if limit >= args.max_rectangle_checks:
            return args.max_rectangle_checks
        limit *= args.rectangle_check_growth_factor
    return min(limit, args.max_rectangle_checks)


def rectangle_cardinality_key(
    violation: RectangleViolation,
) -> tuple[int, int, int, int, int]:
    return (
        violation.left,
        violation.right,
        violation.bottom,
        violation.top,
        violation.upper,
    )


def rectangle_spans_axis(violation: RectangleViolation, line_vars: LineVars) -> bool:
    return (
        (violation.left == 0 and violation.right == line_vars.x_count - 1)
        or (violation.bottom == 0 and violation.top == line_vars.y_count - 1)
    )


def axis_strip_cardinality_rules(
    line_vars: LineVars,
    *,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
    denominator: int,
    atlas: Atlas,
) -> list[RectangleViolation]:
    rules: list[RectangleViolation] = []
    all_squares = tuple(range(line_vars.n))
    full_width_index = atlas_index(x_lines[-1] - x_lines[0], denominator)
    full_height_index = atlas_index(y_lines[-1] - y_lines[0], denominator)

    for bottom in range(len(y_lines)):
        for top in range(bottom + 1, len(y_lines)):
            height_index = atlas_index(y_lines[top] - y_lines[bottom], denominator)
            upper = atlas.upper_bound(full_width_index, height_index)
            if upper is None or upper >= line_vars.n:
                continue
            rules.append(
                RectangleViolation(
                    left=0,
                    right=line_vars.x_count - 1,
                    bottom=bottom,
                    top=top,
                    width_index=full_width_index,
                    height_index=height_index,
                    upper=upper,
                    inside=all_squares,
                )
            )

    for left in range(len(x_lines)):
        for right in range(left + 1, len(x_lines)):
            width_index = atlas_index(x_lines[right] - x_lines[left], denominator)
            upper = atlas.upper_bound(width_index, full_height_index)
            if upper is None or upper >= line_vars.n:
                continue
            rules.append(
                RectangleViolation(
                    left=left,
                    right=right,
                    bottom=0,
                    top=line_vars.y_count - 1,
                    width_index=width_index,
                    height_index=full_height_index,
                    upper=upper,
                    inside=all_squares,
                )
            )

    return sorted(
        rules,
        key=lambda rule: (
            rule.upper,
            rule.width_index * rule.height_index,
            rule.width_index + rule.height_index,
            rule.left,
            rule.right,
            rule.bottom,
            rule.top,
        ),
    )


def frontier_axis_strip_cardinality_rules(
    rules: Sequence[RectangleViolation],
) -> list[RectangleViolation]:
    frontier: list[RectangleViolation] = []
    for rule in rules:
        if any(
            other is not rule
            and other.upper <= rule.upper
            and rectangle_contains(other, rule)
            for other in rules
        ):
            continue
        frontier.append(rule)
    return sorted(
        frontier,
        key=lambda rule: (
            rule.upper,
            rule.width_index * rule.height_index,
            rule.width_index + rule.height_index,
            rule.left,
            rule.right,
            rule.bottom,
            rule.top,
        ),
    )


def axis_strip_rule_axis(rule: RectangleViolation, line_vars: LineVars) -> str:
    if rule.left == 0 and rule.right == line_vars.x_count - 1:
        return "horizontal"
    if rule.bottom == 0 and rule.top == line_vars.y_count - 1:
        return "vertical"
    raise ValueError("axis strip rule does not span either axis")


def select_axis_strip_cardinality_rules(
    rules: Sequence[RectangleViolation],
    line_vars: LineVars,
    *,
    limit: int,
    selection: str,
) -> tuple[list[RectangleViolation], bool]:
    if limit < 0 or len(rules) <= limit:
        return list(rules), False
    if selection == "tight":
        return list(rules[:limit]), True

    horizontal = [
        rule
        for rule in rules
        if axis_strip_rule_axis(rule, line_vars) == "horizontal"
    ]
    vertical = [
        rule
        for rule in rules
        if axis_strip_rule_axis(rule, line_vars) == "vertical"
    ]
    selected: list[RectangleViolation] = []
    for pair in itertools.zip_longest(horizontal, vertical):
        for rule in pair:
            if rule is None:
                continue
            selected.append(rule)
            if len(selected) >= limit:
                return selected, True
    return selected, len(selected) < len(rules)


def rectangle_exact_key(
    violation: RectangleViolation,
    subset: tuple[int, ...],
) -> tuple[int, int, int, int, tuple[int, ...]]:
    return (
        violation.left,
        violation.right,
        violation.bottom,
        violation.top,
        subset,
    )


def rectangle_current_key(
    violation: RectangleViolation,
) -> tuple[int, int, int, int, tuple[int, ...]]:
    return (
        violation.left,
        violation.right,
        violation.bottom,
        violation.top,
        violation.inside,
    )


def exact_rectangle_square_clause(
    line_vars: LineVars,
    unit_values: dict[int, bool],
    violation: RectangleViolation,
    square: int,
) -> list[int] | None:
    literals: list[int] = []
    for literal in line_vars.rectangle_literals(
        square,
        left=violation.left,
        right=violation.right,
        bottom=violation.bottom,
        top=violation.top,
    ):
        unit_value = unit_values.get(abs(literal))
        literal_value = literal > 0
        if unit_value is None:
            literals.append(-literal)
        elif unit_value == literal_value:
            continue
        else:
            return None
    return literals


def ordered_rectangle_subset_clause(
    line_vars: LineVars,
    unit_values: dict[int, bool],
    violation: RectangleViolation,
    subset: Sequence[int],
) -> list[int] | None:
    if not subset:
        return []
    conditions = [
        line_vars.x(subset[0], violation.left),
        -line_vars.x(subset[-1], violation.right),
    ]
    for square in subset:
        conditions.append(line_vars.y(square, violation.bottom))
        conditions.append(-line_vars.y(square, violation.top))

    clause: list[int] = []
    for literal in conditions:
        unit_value = unit_values.get(abs(literal))
        literal_value = literal > 0
        if unit_value is None:
            clause.append(-literal)
        elif unit_value == literal_value:
            continue
        else:
            return None
    return clause


def balanced_indices(count: int) -> Iterator[int]:
    seen: set[int] = set()

    def emit(index: int) -> Iterator[int]:
        if 0 <= index < count and index not in seen:
            seen.add(index)
            yield index

    yield from emit(0)
    yield from emit(count - 1)

    def recurse(low: int, high: int) -> Iterator[int]:
        if low > high:
            return
        middle = (low + high) // 2
        yield from emit(middle)
        yield from recurse(low, middle - 1)
        yield from recurse(middle + 1, high)

    yield from recurse(1, count - 2)


def exact_rectangle_subsets(
    *,
    candidates: Sequence[int],
    inside: Sequence[int],
    subset_size: int,
    subset_order: str,
) -> Iterator[tuple[int, ...]]:
    yielded: set[tuple[int, ...]] = set()
    if subset_order == "window":
        candidate_set = set(candidates)
        ordered_inside = [square for square in inside if square in candidate_set]
        window_count = len(ordered_inside) - subset_size + 1
        for start in balanced_indices(window_count):
            subset = tuple(ordered_inside[start : start + subset_size])
            if subset in yielded:
                continue
            yielded.add(subset)
            yield subset

    for subset in itertools.combinations(candidates, subset_size):
        if subset in yielded:
            continue
        yielded.add(subset)
        yield subset


def add_rectangle_exact_cuts(
    solver: Solver,
    line_vars: LineVars,
    unit_values: dict[int, bool],
    violation: RectangleViolation,
    cut_keys: set[tuple[int, int, int, int, tuple[int, ...]]],
    clause_keys: set[tuple[int, ...]],
    *,
    max_clauses: int,
    subset_order: str,
) -> tuple[int, bool]:
    clauses = 0
    subset_size = violation.upper + 1
    truncated = False
    square_clauses: dict[int, list[int]] = {}
    for square in violation.inside:
        clause = exact_rectangle_square_clause(
            line_vars,
            unit_values,
            violation,
            square,
        )
        if clause is not None:
            square_clauses[square] = clause
    candidates = sorted(
        square_clauses,
        key=lambda square: (len(square_clauses[square]), square),
    )
    for subset in exact_rectangle_subsets(
        candidates=candidates,
        inside=violation.inside,
        subset_size=subset_size,
        subset_order=subset_order,
    ):
        if max_clauses >= 0 and clauses >= max_clauses:
            truncated = True
            break
        key = rectangle_exact_key(violation, subset)
        if key in cut_keys:
            continue
        clause = [
            literal
            for square in subset
            for literal in square_clauses[square]
        ]
        clause_key = tuple(sorted(set(clause)))
        if clause_key in clause_keys:
            cut_keys.add(key)
            continue
        clause_keys.add(clause_key)
        cut_keys.add(key)
        clauses += add_clause(solver, clause_key)
    return clauses, truncated


def window_rectangle_subsets(
    *,
    candidates: Sequence[int],
    inside: Sequence[int],
    subset_size: int,
) -> Iterator[tuple[int, ...]]:
    candidate_set = set(candidates)
    ordered_inside = [square for square in inside if square in candidate_set]
    window_count = len(ordered_inside) - subset_size + 1
    for start in balanced_indices(window_count):
        yield tuple(ordered_inside[start : start + subset_size])


def add_rectangle_window_cuts(
    solver: Solver,
    line_vars: LineVars,
    unit_values: dict[int, bool],
    violation: RectangleViolation,
    cut_keys: set[tuple[int, int, int, int, tuple[int, ...]]],
    clause_keys: set[tuple[int, ...]],
    *,
    max_clauses: int,
) -> tuple[int, bool]:
    clauses = 0
    subset_size = violation.upper + 1
    truncated = False
    square_clauses: dict[int, list[int]] = {}
    for square in violation.inside:
        clause = exact_rectangle_square_clause(
            line_vars,
            unit_values,
            violation,
            square,
        )
        if clause is not None:
            square_clauses[square] = clause

    for subset in window_rectangle_subsets(
        candidates=tuple(square_clauses),
        inside=violation.inside,
        subset_size=subset_size,
    ):
        if max_clauses >= 0 and clauses >= max_clauses:
            truncated = True
            break
        key = rectangle_exact_key(violation, subset)
        if key in cut_keys:
            continue
        clause = [
            literal
            for square in subset
            for literal in square_clauses[square]
        ]
        clause_key = tuple(sorted(set(clause)))
        if clause_key in clause_keys:
            cut_keys.add(key)
            continue
        clause_keys.add(clause_key)
        cut_keys.add(key)
        clauses += add_clause(solver, clause_key)
    return clauses, truncated


def add_rectangle_ordered_exact_cuts(
    solver: Solver,
    line_vars: LineVars,
    unit_values: dict[int, bool],
    violation: RectangleViolation,
    cut_keys: set[tuple[int, int, int, int, tuple[int, ...]]],
    clause_keys: set[tuple[int, ...]],
    *,
    max_clauses: int,
    subset_order: str,
) -> tuple[int, bool]:
    clauses = 0
    subset_size = violation.upper + 1
    truncated = False
    candidates = tuple(sorted(violation.inside))
    for subset in exact_rectangle_subsets(
        candidates=candidates,
        inside=violation.inside,
        subset_size=subset_size,
        subset_order=subset_order,
    ):
        if max_clauses >= 0 and clauses >= max_clauses:
            truncated = True
            break
        key = rectangle_exact_key(violation, subset)
        if key in cut_keys:
            continue
        clause = ordered_rectangle_subset_clause(
            line_vars,
            unit_values,
            violation,
            subset,
        )
        if clause is None:
            cut_keys.add(key)
            continue
        clause_key = tuple(sorted(set(clause)))
        if clause_key in clause_keys:
            cut_keys.add(key)
            continue
        clause_keys.add(clause_key)
        cut_keys.add(key)
        clauses += add_clause(solver, clause_key)
    return clauses, truncated


def add_rectangle_current_cut(
    solver: Solver,
    line_vars: LineVars,
    unit_values: dict[int, bool],
    violation: RectangleViolation,
    cut_keys: set[tuple[int, int, int, int, tuple[int, ...]]],
    clause_keys: set[tuple[int, ...]],
) -> int:
    key = rectangle_current_key(violation)
    if key in cut_keys:
        return 0

    clause: list[int] = []
    for square in violation.inside:
        square_clause = exact_rectangle_square_clause(
            line_vars,
            unit_values,
            violation,
            square,
        )
        if square_clause is None:
            cut_keys.add(key)
            return 0
        clause.extend(square_clause)

    clause_key = tuple(sorted(set(clause)))
    cut_keys.add(key)
    if clause_key in clause_keys:
        return 0
    clause_keys.add(clause_key)
    return add_clause(solver, clause_key)


def add_rectangle_ordered_current_cut(
    solver: Solver,
    line_vars: LineVars,
    unit_values: dict[int, bool],
    violation: RectangleViolation,
    cut_keys: set[tuple[int, int, int, int, tuple[int, ...]]],
    clause_keys: set[tuple[int, ...]],
) -> int:
    key = rectangle_current_key(violation)
    if key in cut_keys:
        return 0

    clause = ordered_rectangle_subset_clause(
        line_vars,
        unit_values,
        violation,
        tuple(sorted(violation.inside)),
    )
    cut_keys.add(key)
    if clause is None:
        return 0

    clause_key = tuple(sorted(set(clause)))
    if clause_key in clause_keys:
        return 0
    clause_keys.add(clause_key)
    return add_clause(solver, clause_key)


def rectangle_condition_literals(
    line_vars: LineVars,
    unit_values: dict[int, bool],
    violation: RectangleViolation,
    square: int,
) -> list[int] | None:
    literals: list[int] = []
    for literal in line_vars.rectangle_literals(
        square,
        left=violation.left,
        right=violation.right,
        bottom=violation.bottom,
        top=violation.top,
    ):
        unit_value = unit_values.get(abs(literal))
        literal_value = literal > 0
        if unit_value is None:
            literals.append(literal)
        elif unit_value == literal_value:
            continue
        else:
            return None
    return literals


def add_rectangle_cardinality_cut(
    solver: Solver,
    vpool: IDPool,
    line_vars: LineVars,
    unit_values: dict[int, bool],
    violation: RectangleViolation,
    cardinality_encoding: int,
) -> int:
    clauses = 0
    forced_inside = 0
    optional_conditions: list[tuple[int, list[int]]] = []
    for square in range(line_vars.n):
        condition = rectangle_condition_literals(
            line_vars,
            unit_values,
            violation,
            square,
        )
        if condition is None:
            continue
        if not condition:
            forced_inside += 1
            continue
        optional_conditions.append((square, condition))

    optional_bound = violation.upper - forced_inside
    if optional_bound < 0:
        return add_clause(solver, [])
    if optional_bound >= len(optional_conditions):
        return 0
    if optional_bound == 0:
        for _, condition in optional_conditions:
            clause = [-literal for literal in condition]
            if len(clause) == 1:
                clauses += add_unit_clause(solver, unit_values, clause[0])
            else:
                clauses += add_clause(solver, clause)
        return clauses

    inside_literals: list[int] = []
    for square, condition in optional_conditions:
        if len(condition) == 1:
            inside_literals.append(condition[0])
            continue
        inside = vpool.id(
            (
                "inside",
                violation.left,
                violation.right,
                violation.bottom,
                violation.top,
                violation.upper,
                square,
            )
        )
        inside_literals.append(inside)
        clauses += add_clause(solver, [-literal for literal in condition] + [inside])
    clauses += add_cardinality_atmost(
        solver,
        vpool,
        inside_literals,
        optional_bound,
        cardinality_encoding,
    )
    return clauses


def cardinality_promotion_available(
    *,
    added_promotions: int,
    max_promotions: int,
) -> bool:
    return max_promotions < 0 or added_promotions < max_promotions


def violation_payload(
    violation: RectangleViolation,
    *,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
    denominator: int,
) -> dict[str, object]:
    return {
        "inside": [square + 1 for square in violation.inside],
        "x_line_indices": [violation.left, violation.right],
        "y_line_indices": [violation.bottom, violation.top],
        "x_interval": [
            str(Fraction(x_lines[violation.left], denominator)),
            str(Fraction(x_lines[violation.right], denominator)),
        ],
        "y_interval": [
            str(Fraction(y_lines[violation.bottom], denominator)),
            str(Fraction(y_lines[violation.top], denominator)),
        ],
        "width_index": violation.width_index,
        "height_index": violation.height_index,
        "upper": violation.upper,
        "overage": violation.overage,
    }


def pairwise_violation_payload(
    violation: PairwiseViolation,
    *,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
    denominator: int,
) -> dict[str, object]:
    return {
        "squares": [violation.first + 1, violation.second + 1],
        "first_cell": abstract_cell_payload(
            violation.first_cell,
            x_lines=x_lines,
            y_lines=y_lines,
            denominator=denominator,
        ),
        "second_cell": abstract_cell_payload(
            violation.second_cell,
            x_lines=x_lines,
            y_lines=y_lines,
            denominator=denominator,
        ),
    }


def abstract_cell_payload(
    cell: AbstractCell,
    *,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
    denominator: int,
) -> dict[str, object]:
    return {
        "x_line_indices": [cell.x_low, cell.x_high],
        "y_line_indices": [cell.y_low, cell.y_high],
        "x_interval": [
            str(Fraction(x_lines[cell.x_low], denominator)),
            str(Fraction(x_lines[cell.x_high], denominator)),
        ],
        "y_interval": [
            str(Fraction(y_lines[cell.y_low], denominator)),
            str(Fraction(y_lines[cell.y_high], denominator)),
        ],
    }


def triple_area_violation_payload(
    violation: TripleAreaViolation,
    *,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
    denominator: int,
) -> dict[str, object]:
    return {
        "squares": [square + 1 for square in violation.squares],
        "max_area": str(
            Fraction(violation.max_area_numerator, violation.max_area_denominator)
        ),
        "max_pair_distance_squared": [
            str(distance) for distance in violation.max_pair_distance_squared
        ],
        "cells": [
            abstract_cell_payload(
                cell,
                x_lines=x_lines,
                y_lines=y_lines,
                denominator=denominator,
            )
            for cell in violation.cells
        ],
    }


def sqrt_bound_payload(bound: SqrtBound, denominator: int) -> dict[str, object]:
    relation = ">=" if bound.sense == "lower" else "<="
    sign = "+" if bound.sense == "lower" else "-"
    anchor = Fraction(bound.anchor, denominator)
    root_square = Fraction(bound.root_square, denominator * denominator)
    return {
        "source": bound.source + 1,
        "axis": bound.axis,
        "sense": bound.sense,
        "anchor": str(anchor),
        "root_square": str(root_square),
        "description": f"{bound.axis} {relation} {anchor} {sign} sqrt({root_square})",
    }


def distance_squeeze_violation_payload(
    violation: DistanceSqueezeViolation,
    *,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
    denominator: int,
) -> dict[str, object]:
    return {
        "squares": [square + 1 for square in violation.squares],
        "pivot": violation.pivot + 1,
        "axis": violation.axis,
        "lower": sqrt_bound_payload(violation.lower, denominator),
        "upper": sqrt_bound_payload(violation.upper, denominator),
        "cells": [
            abstract_cell_payload(
                cell,
                x_lines=x_lines,
                y_lines=y_lines,
                denominator=denominator,
            )
            for cell in violation.cells
        ],
    }


def ordered_chain_violation_payload(
    violation: OrderedChainViolation,
    *,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
    denominator: int,
) -> dict[str, object]:
    return {
        "axis": violation.axis,
        "squares": [square + 1 for square in violation.squares],
        "required_span": violation.required_span,
        "available_span": violation.available_span,
        "excess": violation.excess,
        "cells": [
            abstract_cell_payload(
                cell,
                x_lines=x_lines,
                y_lines=y_lines,
                denominator=denominator,
            )
            for cell in violation.cells
        ],
    }


def side_chain_violation_payload(
    violation: SideChainViolation,
    *,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
    denominator: int,
) -> dict[str, object]:
    return {
        "squares": [square + 1 for square in violation.squares],
        "sides": violation.sides,
        "required_span": violation.required_span,
        "available_span": violation.available_span,
        "excess": violation.excess,
        "segments": [
            {
                "kind": segment.kind,
                "start": segment.start,
                "end": segment.end,
                "sides": segment.sides,
                "required_span": segment.required_scaled / violation.scale,
            }
            for segment in violation.segments
        ],
        "cells": [
            abstract_cell_payload(
                cell,
                x_lines=x_lines,
                y_lines=y_lines,
                denominator=denominator,
            )
            for cell in violation.cells
        ],
    }


def rotated_projection_violation_payload(
    violation: RotatedProjectionViolation,
    *,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
    denominator: int,
) -> dict[str, object]:
    u, v = violation.direction
    norm_square = u * u + v * v
    return {
        "squares": [square + 1 for square in violation.squares],
        "direction": [u, v],
        "axis_interval": [
            str(Fraction(violation.axis_min, denominator)),
            str(Fraction(violation.axis_max, denominator)),
        ],
        "perp_interval": [
            str(Fraction(violation.perp_min, denominator)),
            str(Fraction(violation.perp_max, denominator)),
        ],
        "norm_square": norm_square,
        "width_index": violation.width_index,
        "height_index": violation.height_index,
        "upper": violation.upper,
        "overage": violation.overage,
        "cells": [
            abstract_cell_payload(
                cell,
                x_lines=x_lines,
                y_lines=y_lines,
                denominator=denominator,
            )
            for cell in violation.cells
        ],
    }


def add_refinement_candidate(
    candidates: dict[tuple[str, Fraction], RefinementCandidate],
    *,
    axis: str,
    coordinate: Fraction,
    score: Fraction,
    reason: str,
    squares: Sequence[int],
    existing_lines: set[Fraction],
) -> None:
    if coordinate in existing_lines or score <= 0:
        return
    key = (axis, coordinate)
    candidate = candidates.get(key)
    if candidate is None:
        candidates[key] = RefinementCandidate(
            axis=axis,
            coordinate=coordinate,
            score=score,
            reasons={reason},
            squares=set(squares),
        )
        return
    candidate.score += score
    candidate.reasons.add(reason)
    candidate.squares.update(squares)


def midpoint(low: int, high: int, denominator: int) -> Fraction:
    return Fraction(low + high, 2 * denominator)


def line_fraction(value: int, denominator: int) -> Fraction:
    return Fraction(value, denominator)


def square_search_fraction(value: float) -> Fraction:
    return Fraction(
        round(value * SQUARE_SEARCH_REFINEMENT_DENOMINATOR),
        SQUARE_SEARCH_REFINEMENT_DENOMINATOR,
    )


def add_refinement_candidates(
    candidates: dict[tuple[str, Fraction], RefinementCandidate],
    boxes: Sequence[CenterBox],
    pairwise_violations: Sequence[PairwiseViolation],
    rectangle_violations: Sequence[RectangleViolation],
    *,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
    denominator: int,
) -> None:
    existing_x = line_fractions(x_lines, denominator)
    existing_y = line_fractions(y_lines, denominator)

    for box in boxes:
        x_span = x_lines[box.x_high] - x_lines[box.x_low]
        y_span = y_lines[box.y_high] - y_lines[box.y_low]
        add_refinement_candidate(
            candidates,
            axis="x",
            coordinate=midpoint(x_lines[box.x_low], x_lines[box.x_high], denominator),
            score=Fraction(x_span, denominator),
            reason="wide_center_box",
            squares=[box.square],
            existing_lines=existing_x,
        )
        add_refinement_candidate(
            candidates,
            axis="y",
            coordinate=midpoint(y_lines[box.y_low], y_lines[box.y_high], denominator),
            score=Fraction(y_span, denominator),
            reason="wide_center_box",
            squares=[box.square],
            existing_lines=existing_y,
        )

    box_by_square = {box.square: box for box in boxes}
    for violation in pairwise_violations:
        for square in (violation.first, violation.second):
            box = box_by_square.get(square)
            if box is None:
                continue
            x_span = x_lines[box.x_high] - x_lines[box.x_low]
            y_span = y_lines[box.y_high] - y_lines[box.y_low]
            if x_span >= y_span and x_span > 0:
                add_refinement_candidate(
                    candidates,
                    axis="x",
                    coordinate=midpoint(
                        x_lines[box.x_low],
                        x_lines[box.x_high],
                        denominator,
                    ),
                    score=2 * Fraction(x_span, denominator),
                    reason="pairwise_violation_box",
                    squares=[violation.first, violation.second],
                    existing_lines=existing_x,
                )
            elif y_span > 0:
                add_refinement_candidate(
                    candidates,
                    axis="y",
                    coordinate=midpoint(
                        y_lines[box.y_low],
                        y_lines[box.y_high],
                        denominator,
                    ),
                    score=2 * Fraction(y_span, denominator),
                    reason="pairwise_violation_box",
                    squares=[violation.first, violation.second],
                    existing_lines=existing_y,
                )

    for violation in rectangle_violations:
        x_span = x_lines[violation.right] - x_lines[violation.left]
        y_span = y_lines[violation.top] - y_lines[violation.bottom]
        weight = violation.overage * len(violation.inside)
        if x_span > 0:
            add_refinement_candidate(
                candidates,
                axis="x",
                coordinate=midpoint(
                    x_lines[violation.left],
                    x_lines[violation.right],
                    denominator,
                ),
                score=weight * Fraction(x_span, denominator),
                reason="rectangle_violation_span",
                squares=violation.inside,
                existing_lines=existing_x,
            )
        if y_span > 0:
            add_refinement_candidate(
                candidates,
                axis="y",
                coordinate=midpoint(
                    y_lines[violation.bottom],
                    y_lines[violation.top],
                    denominator,
                ),
                score=weight * Fraction(y_span, denominator),
                reason="rectangle_violation_span",
                squares=violation.inside,
                existing_lines=existing_y,
            )


def add_square_search_refinement_candidates(
    candidates: dict[tuple[str, Fraction], RefinementCandidate],
    boxes: Sequence[CenterBox],
    square_search_result: SquareSearchResult,
    *,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
    denominator: int,
) -> None:
    if square_search_result.squares is None:
        return

    existing_x = line_fractions(x_lines, denominator)
    existing_y = line_fractions(y_lines, denominator)
    squares_by_square = {
        box.square: square
        for box, square in zip(boxes, square_search_result.squares)
    }
    boxes_by_square = {box.square: box for box in boxes}

    for box in boxes:
        square = squares_by_square[box.square]
        x_span = x_lines[box.x_high] - x_lines[box.x_low]
        y_span = y_lines[box.y_high] - y_lines[box.y_low]
        x_coordinate = square_search_fraction(square[0])
        if (
            line_fraction(x_lines[box.x_low], denominator)
            < x_coordinate
            < line_fraction(x_lines[box.x_high], denominator)
        ):
            add_refinement_candidate(
                candidates,
                axis="x",
                coordinate=x_coordinate,
                score=2 * Fraction(x_span, denominator),
                reason="square_search_center",
                squares=[box.square],
                existing_lines=existing_x,
            )
        y_coordinate = square_search_fraction(square[1])
        if (
            line_fraction(y_lines[box.y_low], denominator)
            < y_coordinate
            < line_fraction(y_lines[box.y_high], denominator)
        ):
            add_refinement_candidate(
                candidates,
                axis="y",
                coordinate=y_coordinate,
                score=2 * Fraction(y_span, denominator),
                reason="square_search_center",
                squares=[box.square],
                existing_lines=existing_y,
            )

    full_x_low = line_fraction(x_lines[0], denominator)
    full_x_high = line_fraction(x_lines[-1], denominator)
    full_y_low = line_fraction(y_lines[0], denominator)
    full_y_high = line_fraction(y_lines[-1], denominator)

    def add_overlap_midpoint_candidates(
        first_square: int,
        second_square: int,
        *,
        score: Fraction,
        reason: str,
    ) -> None:
        first = squares_by_square[first_square]
        second = squares_by_square[second_square]
        x_coordinate = square_search_fraction((first[0] + second[0]) / 2)
        if full_x_low < x_coordinate < full_x_high:
            add_refinement_candidate(
                candidates,
                axis="x",
                coordinate=x_coordinate,
                score=score,
                reason=reason,
                squares=[first_square, second_square],
                existing_lines=existing_x,
            )
        y_coordinate = square_search_fraction((first[1] + second[1]) / 2)
        if full_y_low < y_coordinate < full_y_high:
            add_refinement_candidate(
                candidates,
                axis="y",
                coordinate=y_coordinate,
                score=score,
                reason=reason,
                squares=[first_square, second_square],
                existing_lines=existing_y,
            )

    def pair_localization_score(first_square: int, second_square: int) -> Fraction:
        score = Fraction(0)
        for square in (first_square, second_square):
            box = boxes_by_square[square]
            score += Fraction(
                x_lines[box.x_high]
                - x_lines[box.x_low]
                + y_lines[box.y_high]
                - y_lines[box.y_low],
                denominator,
            )
        return score

    for first_square, second_square in itertools.combinations(squares_by_square, 2):
        first = squares_by_square[first_square]
        second = squares_by_square[second_square]
        margin = square_pair_margin(first, second)
        if margin >= 0:
            continue
        score = Fraction(-margin).limit_denominator(
            SQUARE_SEARCH_REFINEMENT_DENOMINATOR
        )
        add_overlap_midpoint_candidates(
            first_square,
            second_square,
            score=score,
            reason="square_search_overlap_midpoint",
        )

    if (
        square_search_result.worst_pair is not None
        and square_search_result.worst_margin is not None
        and square_search_result.worst_margin < 0
    ):
        first_index, second_index = square_search_result.worst_pair
        if 0 <= first_index < len(boxes) and 0 <= second_index < len(boxes):
            first_square = boxes[first_index].square
            second_square = boxes[second_index].square
            overlap_score = Fraction(
                -square_search_result.worst_margin
            ).limit_denominator(
                SQUARE_SEARCH_REFINEMENT_DENOMINATOR
            )
            score = (
                pair_localization_score(first_square, second_square)
                + overlap_score
            )
            add_overlap_midpoint_candidates(
                first_square,
                second_square,
                score=score,
                reason="square_search_worst_overlap_midpoint",
            )


def format_refinement_suggestions(
    candidates: dict[tuple[str, Fraction], RefinementCandidate],
    *,
    limit: int,
) -> list[dict[str, object]]:
    if limit <= 0:
        return []
    ordered = sorted(
        candidates.values(),
        key=lambda candidate: (
            -float(candidate.score),
            candidate.axis,
            candidate.coordinate,
        ),
    )
    return [
        {
            "axis": candidate.axis,
            "coordinate": str(candidate.coordinate),
            "score": str(candidate.score),
            "reasons": sorted(candidate.reasons),
            "squares": [square + 1 for square in sorted(candidate.squares)],
        }
        for candidate in ordered[:limit]
    ]


def refinement_suggestions(
    boxes: Sequence[CenterBox],
    pairwise_violations: Sequence[PairwiseViolation],
    rectangle_violations: Sequence[RectangleViolation],
    square_search_result: SquareSearchResult | None,
    *,
    x_lines: Sequence[int],
    y_lines: Sequence[int],
    denominator: int,
    limit: int,
) -> list[dict[str, object]]:
    candidates: dict[tuple[str, Fraction], RefinementCandidate] = {}
    add_refinement_candidates(
        candidates,
        boxes,
        pairwise_violations,
        rectangle_violations,
        x_lines=x_lines,
        y_lines=y_lines,
        denominator=denominator,
    )
    if square_search_result is not None:
        add_square_search_refinement_candidates(
            candidates,
            boxes,
            square_search_result,
            x_lines=x_lines,
            y_lines=y_lines,
            denominator=denominator,
        )
    return format_refinement_suggestions(candidates, limit=limit)


def _suggestion_key(suggestion: object) -> tuple[str, str] | None:
    if not isinstance(suggestion, dict):
        return None
    axis = suggestion.get("axis")
    coordinate = suggestion.get("coordinate")
    if axis not in {"x", "y"} or not isinstance(coordinate, str):
        return None
    return str(axis), coordinate


def _suggestion_reasons(suggestion: object) -> list[str]:
    if not isinstance(suggestion, dict):
        return []
    reasons = suggestion.get("reasons")
    if not isinstance(reasons, list):
        return []
    return [str(reason) for reason in reasons]


def _ordered_refinement_suggestions(
    suggestions: list[object],
    *,
    selection: str,
) -> list[object]:
    if selection == "search":
        search_suggestions: list[object] = []
        other_suggestions: list[object] = []
        for suggestion in suggestions:
            reasons = _suggestion_reasons(suggestion)
            if any(reason.startswith("square_search_") for reason in reasons):
                search_suggestions.append(suggestion)
            else:
                other_suggestions.append(suggestion)
        return [*search_suggestions, *other_suggestions]

    if selection in {"overlap", "overlap-balanced"}:
        ordered: list[object] = []
        seen_keys: set[tuple[str, str]] = set()

        def collect(reason: str) -> None:
            for suggestion in suggestions:
                key = _suggestion_key(suggestion)
                if key is None or key in seen_keys:
                    continue
                if reason not in _suggestion_reasons(suggestion):
                    continue
                ordered.append(suggestion)
                seen_keys.add(key)

        collect("square_search_worst_overlap_midpoint")
        collect("square_search_overlap_midpoint")
        collect("square_search_center")
        for suggestion in suggestions:
            key = _suggestion_key(suggestion)
            if key is None or key in seen_keys:
                continue
            ordered.append(suggestion)
            seen_keys.add(key)
        return ordered

    return suggestions


def select_refinement_lines(
    result: dict[str, object],
    *,
    existing_x: set[str],
    existing_y: set[str],
    limit: int,
    selection: str,
) -> tuple[list[str], list[str]]:
    suggestions = result.get("refinement_suggestions") or []
    if not isinstance(suggestions, list) or limit <= 0:
        return [], []

    ordered = _ordered_refinement_suggestions(suggestions, selection=selection)
    extra_x: list[str] = []
    extra_y: list[str] = []

    def add_suggestion(suggestion: object) -> bool:
        key = _suggestion_key(suggestion)
        if key is None:
            return False
        axis, coordinate = key
        if axis == "x" and coordinate not in existing_x:
            extra_x.append(coordinate)
            existing_x.add(coordinate)
            return True
        if axis == "y" and coordinate not in existing_y:
            extra_y.append(coordinate)
            existing_y.add(coordinate)
            return True
        return False

    if selection in {"balanced", "overlap-balanced"}:
        by_axis: dict[str, list[object]] = {"x": [], "y": []}
        for suggestion in ordered:
            key = _suggestion_key(suggestion)
            if key is not None:
                by_axis[key[0]].append(suggestion)
        first_axis = "x"
        for suggestion in ordered:
            key = _suggestion_key(suggestion)
            if key is not None:
                first_axis = key[0]
                break
        axes = [first_axis, "y" if first_axis == "x" else "x"]
        offsets = {"x": 0, "y": 0}
        while len(extra_x) + len(extra_y) < limit:
            changed = False
            for axis in axes:
                while offsets[axis] < len(by_axis[axis]):
                    suggestion = by_axis[axis][offsets[axis]]
                    offsets[axis] += 1
                    if add_suggestion(suggestion):
                        changed = True
                        break
                if len(extra_x) + len(extra_y) >= limit:
                    break
            if not changed:
                break
        return extra_x, extra_y

    for suggestion in ordered:
        add_suggestion(suggestion)
        if len(extra_x) + len(extra_y) >= limit:
            break
    return extra_x, extra_y


def solve_with_line_refinement(args: argparse.Namespace) -> dict[str, object]:
    result_history: list[dict[str, object]] = []
    total_started = time.monotonic()
    run_args = argparse.Namespace(**vars(args))
    existing_x = {str(line) for line in run_args.extra_x_line}
    existing_y = {str(line) for line in run_args.extra_y_line}
    added_x_total: list[str] = []
    added_y_total: list[str] = []

    for refinement_pass in range(args.line_refinement_passes + 1):
        result = solve(run_args)
        result["line_refinement_pass"] = refinement_pass
        result["line_refinement_passes_requested"] = args.line_refinement_passes
        result["line_refinement_lines_per_pass"] = args.refinement_lines_per_pass
        result["line_refinement_selection"] = args.refinement_line_selection
        if result.get("status") == "unsat":
            break
        if refinement_pass >= args.line_refinement_passes:
            break

        added_x, added_y = select_refinement_lines(
            result,
            existing_x=existing_x,
            existing_y=existing_y,
            limit=args.refinement_lines_per_pass,
            selection=args.refinement_line_selection,
        )
        result["line_refinement_x_lines_selected"] = added_x
        result["line_refinement_y_lines_selected"] = added_y
        result_history.append(result)
        if not added_x and not added_y:
            break
        added_x_total.extend(added_x)
        added_y_total.extend(added_y)
        if args.verbose:
            print(
                "line refinement: pass {pass_index} adding x={x_lines} y={y_lines}".format(
                    pass_index=refinement_pass + 1,
                    x_lines=",".join(added_x) or "-",
                    y_lines=",".join(added_y) or "-",
                ),
                flush=True,
            )
        run_args = argparse.Namespace(**vars(run_args))
        run_args.extra_x_line = [*run_args.extra_x_line, *added_x]
        run_args.extra_y_line = [*run_args.extra_y_line, *added_y]
    else:  # pragma: no cover - loop always breaks explicitly.
        result = solve(run_args)

    result["line_refinement_x_lines_added"] = added_x_total
    result["line_refinement_y_lines_added"] = added_y_total
    result["line_refinement_total_elapsed_seconds"] = time.monotonic() - total_started
    if result_history:
        result["line_refinement_history"] = [
            {
                "pass": int(previous.get("line_refinement_pass", 0)),
                "status": previous.get("status"),
                "iterations": previous.get("cegar_iterations"),
                "x_line_count": previous.get("x_line_count"),
                "y_line_count": previous.get("y_line_count"),
                "selected_x": previous.get("line_refinement_x_lines_selected", []),
                "selected_y": previous.get("line_refinement_y_lines_selected", []),
            }
            for previous in result_history
        ]
    return result


def solve(args: argparse.Namespace) -> dict[str, object]:
    started = time.monotonic()
    a = parse_fraction(args.a, "--a")
    b = parse_fraction(args.b, "--b")
    if args.n <= 0:
        raise SystemExit("--n must be positive")
    if args.max_rectangle_checks < 0:
        raise SystemExit("--max-rectangle-checks must be nonnegative")
    if args.ordered_chain_cuts and args.max_ordered_chain_violations_per_iteration <= 0:
        raise SystemExit("--max-ordered-chain-violations-per-iteration must be positive")
    if not math.isfinite(args.ordered_chain_tolerance) or args.ordered_chain_tolerance < 0:
        raise SystemExit("--ordered-chain-tolerance must be a nonnegative finite value")
    if args.side_chain_cuts and args.max_side_chain_violations_per_iteration <= 0:
        raise SystemExit("--max-side-chain-violations-per-iteration must be positive")
    if not math.isfinite(args.side_chain_tolerance) or args.side_chain_tolerance < 0:
        raise SystemExit("--side-chain-tolerance must be a nonnegative finite value")
    if args.triple_area_cuts and args.max_triple_area_violations_per_iteration <= 0:
        raise SystemExit("--max-triple-area-violations-per-iteration must be positive")
    if (
        args.distance_squeeze_cuts
        and args.max_distance_squeeze_violations_per_iteration <= 0
    ):
        raise SystemExit(
            "--max-distance-squeeze-violations-per-iteration must be positive"
        )
    if args.rotated_projection_cuts and args.rotated_projection_direction_max <= 0:
        raise SystemExit("--rotated-projection-direction-max must be positive")
    if (
        args.rotated_projection_cut_mode == "expanded"
        and not args.rotated_projection_cuts
    ):
        raise SystemExit(
            "--rotated-projection-cut-mode=expanded requires "
            "--rotated-projection-cuts"
        )
    if (
        args.rotated_projection_cuts
        and args.max_rotated_projection_violations_per_iteration <= 0
    ):
        raise SystemExit(
            "--max-rotated-projection-violations-per-iteration must be positive"
        )
    if args.center_search and args.center_search_starts <= 0:
        raise SystemExit("--center-search-starts must be positive")
    if args.center_search and args.center_search_maxiter <= 0:
        raise SystemExit("--center-search-maxiter must be positive")
    if args.center_search_tolerance < 0 or not math.isfinite(args.center_search_tolerance):
        raise SystemExit("--center-search-tolerance must be a nonnegative finite value")
    if args.square_search and args.square_search_starts <= 0:
        raise SystemExit("--square-search-starts must be positive")
    if args.square_search and args.square_search_maxiter <= 0:
        raise SystemExit("--square-search-maxiter must be positive")
    if args.square_search_tolerance < 0 or not math.isfinite(args.square_search_tolerance):
        raise SystemExit("--square-search-tolerance must be a nonnegative finite value")
    if args.center_interval_cuts and args.center_interval_resolution_depth < 0:
        raise SystemExit("--center-interval-resolution-depth must be nonnegative")
    if args.center_interval_max_nodes <= 0:
        raise SystemExit("--center-interval-max-nodes must be positive")
    if args.center_interval_period < 0:
        raise SystemExit("--center-interval-period must be nonnegative")
    corner_grid = parse_fraction(args.corner_grid, "--corner-grid")
    if corner_grid < 0:
        raise SystemExit("--corner-grid must be nonnegative")
    args.corner_grid_value = float(corner_grid)
    if args.corner_grid_floor <= 0 or not math.isfinite(args.corner_grid_floor):
        raise SystemExit("--corner-grid-floor must be a positive finite value")
    if args.corner_center_subdivisions <= 0:
        raise SystemExit("--corner-center-subdivisions must be positive")
    if args.corner_sat_max_corner_cells_per_center <= 0:
        raise SystemExit("--corner-sat-max-corner-cells-per-center must be positive")
    if args.corner_sat_max_pair_checks <= 0:
        raise SystemExit("--corner-sat-max-pair-checks must be positive")
    if args.corner_local_search_starts < 0:
        raise SystemExit("--corner-local-search-starts must be nonnegative")
    if (
        args.corner_local_search_tolerance < 0
        or not math.isfinite(args.corner_local_search_tolerance)
    ):
        raise SystemExit(
            "--corner-local-search-tolerance must be a nonnegative finite value"
        )
    if args.orientation_cell_cuts and not args.orientation_checker.exists():
        raise SystemExit(
            f"--orientation-checker does not exist: {args.orientation_checker}"
        )
    if args.orientation_cell_max_nodes <= 0:
        raise SystemExit("--orientation-cell-max-nodes must be positive")
    if args.orientation_cell_max_depth < 0:
        raise SystemExit("--orientation-cell-max-depth must be nonnegative")
    if (
        args.orientation_cell_timeout_seconds < 0
        or not math.isfinite(args.orientation_cell_timeout_seconds)
    ):
        raise SystemExit(
            "--orientation-cell-timeout-seconds must be a nonnegative finite value"
        )
    if (
        args.orientation_cell_expansion_timeout_seconds < 0
        or not math.isfinite(args.orientation_cell_expansion_timeout_seconds)
    ):
        raise SystemExit(
            "--orientation-cell-expansion-timeout-seconds must be a nonnegative finite value"
        )
    if (
        args.orientation_cell_position_branch_weight < 0
        or not math.isfinite(args.orientation_cell_position_branch_weight)
    ):
        raise SystemExit(
            "--orientation-cell-position-branch-weight must be a nonnegative finite value"
        )
    if args.orientation_cell_period < 0:
        raise SystemExit("--orientation-cell-period must be nonnegative")
    if args.orientation_cell_minimize and not args.orientation_cell_cuts:
        raise SystemExit("--orientation-cell-minimize requires --orientation-cell-cuts")
    if args.orientation_cell_minimize_mode != "first" and not args.orientation_cell_minimize:
        raise SystemExit(
            "--orientation-cell-minimize-mode other than first requires "
            "--orientation-cell-minimize"
        )
    if args.orientation_cell_minimize_min_size <= 0:
        raise SystemExit("--orientation-cell-minimize-min-size must be positive")
    if args.orientation_cell_minimize_max_size < 0:
        raise SystemExit("--orientation-cell-minimize-max-size must be nonnegative")
    if args.orientation_cell_max_minimization_checks < 0:
        raise SystemExit("--orientation-cell-max-minimization-checks must be nonnegative")
    if (
        args.orientation_cell_minimization_timeout_seconds < 0
        or not math.isfinite(args.orientation_cell_minimization_timeout_seconds)
    ):
        raise SystemExit(
            "--orientation-cell-minimization-timeout-seconds must be a nonnegative finite value"
        )
    if (
        args.orientation_cell_cut_mode
        in {"expanded", "expanded-batch", "expanded-neighborhood"}
        and not args.orientation_cell_cuts
    ):
        raise SystemExit(
            "--orientation-cell-cut-mode expanded modes require "
            "--orientation-cell-cuts"
        )
    if args.orientation_cell_max_expansion_checks < 0:
        raise SystemExit("--orientation-cell-max-expansion-checks must be nonnegative")
    if args.initial_rectangle_checks < 0:
        raise SystemExit("--initial-rectangle-checks must be nonnegative")
    if args.rectangle_check_growth_interval < 0:
        raise SystemExit("--rectangle-check-growth-interval must be nonnegative")
    if (
        args.initial_rectangle_checks > 0
        and args.rectangle_check_growth_interval > 0
        and args.rectangle_check_growth_factor < 2
    ):
        raise SystemExit("--rectangle-check-growth-factor must be at least 2")
    extra_x = parse_extra_lines(args.extra_x_line, "--extra-x-line")
    extra_y = parse_extra_lines(args.extra_y_line, "--extra-y-line")
    replay_x, replay_y = load_extra_lines_from_results(args.extra_lines_from_result)
    extra_x.extend(replay_x)
    extra_y.extend(replay_y)
    if args.break_vertical_reflection:
        extra_y.append(b / 2)
    denominator = lcm(
        [a.denominator, b.denominator, ATLAS_SCALE]
        + [value.denominator for value in extra_x]
        + [value.denominator for value in extra_y]
    )
    a_units = fraction_to_line_units(a, denominator)
    b_units = fraction_to_line_units(b, denominator)
    atlas = read_atlas(args.atlas_path)
    atlas_sha256 = file_sha256(args.atlas_path)
    full_width_index = atlas_index(a_units, denominator)
    full_height_index = atlas_index(b_units, denominator)
    full_upper = atlas.upper_bound(full_width_index, full_height_index)
    if full_upper is not None and full_upper < args.n and not args.ignore_full_atlas_upper:
        return {
            "status": "unsat",
            "reason": "atlas_full_rectangle",
            "a": args.a,
            "b": args.b,
            "n": args.n,
            "atlas_path": str(args.atlas_path),
            "atlas_sha256": atlas_sha256,
            "atlas_indices": [full_width_index, full_height_index],
            "atlas_upper": full_upper,
            "target_upper_bound": args.n - 1,
            "elapsed_seconds": time.monotonic() - started,
        }
    if args.ignore_full_atlas_upper:
        atlas.upper.pop((full_width_index, full_height_index), None)
        atlas.upper.pop((full_height_index, full_width_index), None)

    x_lines, y_lines, line_metadata = build_lines(
        a=a,
        b=b,
        denominator=denominator,
        atlas=atlas,
        extra_x=extra_x,
        extra_y=extra_y,
    )
    if len(x_lines) < 2 or len(y_lines) < 2:
        raise RuntimeError("line construction produced a degenerate partition")

    vpool = IDPool()
    line_vars = LineVars(args.n, len(x_lines), len(y_lines), vpool)
    unit_values: dict[int, bool] = {}
    cegar_iterations = 0
    initial_clauses = 0
    symmetry_clauses = 0
    upfront_axis_strip_candidate_rules = 0
    upfront_axis_strip_rules = 0
    upfront_axis_strip_clauses = 0
    upfront_axis_strip_truncated = False
    upfront_order_strip_candidate_rules = 0
    upfront_order_strip_rules = 0
    upfront_order_strip_clauses = 0
    upfront_order_strip_truncated = False
    lazy_rectangle_rules = 0
    lazy_rectangle_cuts = 0
    lazy_rectangle_clauses = 0
    lazy_rectangle_exact_truncated = 0
    lazy_rectangle_cardinality_promotions = 0
    lazy_rectangle_cardinality_promotion_clauses = 0
    lazy_pairwise_cuts = 0
    lazy_triple_area_cuts = 0
    lazy_distance_squeeze_cuts = 0
    lazy_ordered_chain_cuts = 0
    lazy_side_chain_cuts = 0
    lazy_rotated_projection_cuts = 0
    lazy_center_interval_cuts = 0
    lazy_corner_sat_cuts = 0
    lazy_orientation_cell_cuts = 0
    lazy_pairwise_cut_literals = 0
    lazy_ordered_pairwise_cuts = 0
    lazy_cell_pairwise_cuts = 0
    center_interval_checks = 0
    corner_sat_checks = 0
    orientation_cell_checks = 0
    orientation_cell_minimization_checks = 0
    orientation_cell_expansion_checks = 0
    last_boxes: list[CenterBox] = []
    last_pairwise_violations: list[PairwiseViolation] = []
    last_triple_area_violations: list[TripleAreaViolation] = []
    last_distance_squeeze_violations: list[DistanceSqueezeViolation] = []
    last_ordered_chain_violations: list[OrderedChainViolation] = []
    last_side_chain_violations: list[SideChainViolation] = []
    last_rotated_projection_violations: list[RotatedProjectionViolation] = []
    last_violations: list[RectangleViolation] = []
    last_center_search_result: CenterSearchResult | None = None
    last_square_search_result: SquareSearchResult | None = None
    last_center_interval_check: CenterIntervalCheck | None = None
    last_corner_sat_check: CornerSatCheck | None = None
    last_orientation_cell_check: OrientationCellCheck | None = None
    last_orientation_cell_base_boxes: list[CenterBox] = []
    last_orientation_cell_cut_boxes: list[CenterBox] = []
    last_orientation_cell_minimized_boxes: list[list[CenterBox]] = []
    last_orientation_cell_certified_boxes: list[list[CenterBox]] = []
    last_orientation_cell_cut_count = 0
    last_orientation_cell_minimization_checks = 0
    last_orientation_cell_minimization_seconds = 0.0
    last_orientation_cell_expansion_checks = 0
    last_orientation_cell_expansion_seconds = 0.0
    refinement_candidate_history: dict[tuple[str, Fraction], RefinementCandidate] = {}
    last_rectangle_checks = 0
    last_rectangle_check_limit = args.max_rectangle_checks
    max_rectangle_check_limit_used = 0
    last_rectangle_checks_truncated = False
    total_pairwise_violations = 0
    total_triple_area_violations = 0
    total_distance_squeeze_violations = 0
    total_ordered_chain_violations = 0
    total_side_chain_violations = 0
    total_rotated_projection_violations = 0
    total_rectangle_violations = 0
    total_rectangle_checks = 0
    cegar_solve_seconds = 0.0
    cegar_model_decode_seconds = 0.0
    cegar_pairwise_scan_seconds = 0.0
    cegar_triple_area_scan_seconds = 0.0
    cegar_distance_squeeze_scan_seconds = 0.0
    cegar_ordered_chain_scan_seconds = 0.0
    cegar_side_chain_scan_seconds = 0.0
    cegar_rotated_projection_scan_seconds = 0.0
    cegar_rectangle_scan_seconds = 0.0
    cegar_pairwise_cut_seconds = 0.0
    cegar_triple_area_cut_seconds = 0.0
    cegar_distance_squeeze_cut_seconds = 0.0
    cegar_ordered_chain_cut_seconds = 0.0
    cegar_side_chain_cut_seconds = 0.0
    cegar_rotated_projection_cut_seconds = 0.0
    cegar_rectangle_cut_seconds = 0.0
    center_search_seconds = 0.0
    square_search_seconds = 0.0
    center_interval_check_seconds = 0.0
    corner_sat_check_seconds = 0.0
    orientation_cell_check_seconds = 0.0
    orientation_cell_minimization_seconds = 0.0
    orientation_cell_expansion_seconds = 0.0
    rectangle_cardinality_cut_keys: set[tuple[int, int, int, int, int]] = set()
    rectangle_exact_cut_keys: set[tuple[int, int, int, int, tuple[int, ...]]] = set()
    rectangle_current_cut_keys: set[tuple[int, int, int, int, tuple[int, ...]]] = set()
    rectangle_clause_keys: set[tuple[int, ...]] = set()
    pairwise_cut_keys: set[tuple[int, int, AbstractCell, AbstractCell]] = set()
    triple_area_cut_keys: set[tuple[tuple[int, AbstractCell], ...]] = set()
    distance_squeeze_cut_keys: set[tuple[tuple[int, AbstractCell], ...]] = set()
    ordered_chain_cut_keys: set[tuple[tuple[int, AbstractCell], ...]] = set()
    side_chain_cut_keys: set[tuple[tuple[int, AbstractCell], ...]] = set()
    rotated_projection_cut_keys: set[tuple[tuple[int, AbstractCell], ...]] = set()
    center_interval_cut_keys: set[tuple[tuple[int, AbstractCell], ...]] = set()
    corner_sat_check_keys: set[tuple[tuple[int, AbstractCell], ...]] = set()
    corner_sat_cut_keys: set[tuple[tuple[int, AbstractCell], ...]] = set()
    orientation_cell_check_keys: set[tuple[tuple[int, AbstractCell], ...]] = set()
    orientation_cell_cut_keys: set[tuple[tuple[int, AbstractCell], ...]] = set()
    pairwise_expansion_cache: PairwiseExpansionCache = {}
    rotated_projection_expansion_cache: RotatedProjectionExpansionCache = {}
    pairwise_expansion_cache_hits = 0
    pairwise_expansion_cache_misses = 0
    status = "unknown"

    with Solver(name=args.solver) as solver:
        line_clauses = add_basic_line_constraints(solver, line_vars, unit_values)
        initial_clauses += line_clauses
        if args.break_vertical_reflection:
            half_height = fraction_to_line_units(b / 2, denominator)
            half_height_index = y_lines.index(half_height)
            symmetry_clauses += add_unit_clause(
                solver,
                unit_values,
                -line_vars.y(0, half_height_index),
            )
        initial_clauses += symmetry_clauses
        order_bound_clauses, order_bounds = add_order_bound_constraints(
            solver,
            line_vars,
            unit_values,
            x_lines=x_lines,
            b_units=b_units,
            denominator=denominator,
            atlas=atlas,
        )
        initial_clauses += order_bound_clauses
        if args.upfront_order_strip_clauses:
            order_rules = order_strip_rules(
                line_vars,
                x_lines=x_lines,
                b_units=b_units,
                denominator=denominator,
                atlas=atlas,
            )
            upfront_order_strip_candidate_rules = len(order_rules)
            (
                upfront_order_strip_clauses,
                upfront_order_strip_rules,
                upfront_order_strip_truncated,
            ) = add_order_strip_constraints(
                solver,
                line_vars,
                unit_values,
                order_rules,
                max_clauses=args.max_upfront_order_strip_clauses,
            )
            initial_clauses += upfront_order_strip_clauses
        if args.upfront_axis_strip_cardinality:
            axis_rules = axis_strip_cardinality_rules(
                line_vars,
                x_lines=x_lines,
                y_lines=y_lines,
                denominator=denominator,
                atlas=atlas,
            )
            upfront_axis_strip_candidate_rules = len(axis_rules)
            if args.upfront_axis_strip_frontier:
                axis_rules = frontier_axis_strip_cardinality_rules(axis_rules)
            axis_rules, upfront_axis_strip_truncated = (
                select_axis_strip_cardinality_rules(
                    axis_rules,
                    line_vars,
                    limit=args.max_upfront_axis_strip_cardinality_rules,
                    selection=args.upfront_axis_strip_selection,
                )
            )
            for violation in axis_rules:
                key = rectangle_cardinality_key(violation)
                if key in rectangle_cardinality_cut_keys:
                    continue
                rectangle_cardinality_cut_keys.add(key)
                cardinality_clauses = add_rectangle_cardinality_cut(
                    solver,
                    vpool,
                    line_vars,
                    unit_values,
                    violation,
                    CARDINALITY_ENCODINGS[args.cardinality_encoding],
                )
                if cardinality_clauses > 0:
                    upfront_axis_strip_clauses += cardinality_clauses
                    upfront_axis_strip_rules += 1
            initial_clauses += upfront_axis_strip_clauses
        if args.verbose:
            print(
                "line-sat lines: "
                f"x_lines={len(x_lines)}, y_lines={len(y_lines)}, "
                f"cells={(len(x_lines) - 1) * (len(y_lines) - 1)}, "
                f"initial_clauses={initial_clauses}, "
                f"pairwise_mode={args.pairwise_mode}, "
                f"upfront_order_strip_rules={upfront_order_strip_rules}, "
                f"upfront_axis_strip_rules={upfront_axis_strip_rules}"
            )
        if args.pairwise_mode == "upfront":
            pairwise_clauses, incompatible_cell_pairs = add_pairwise_distance_clauses(
                solver,
                line_vars,
                x_lines=x_lines,
                y_lines=y_lines,
                denominator=denominator,
                max_pair_clauses=args.max_pair_clauses,
            )
        else:
            pairwise_clauses = 0
            incompatible_cell_pairs = 0
        initial_clauses += pairwise_clauses
        if args.verbose:
            print(
                "line-sat setup: "
                f"x_lines={len(x_lines)}, y_lines={len(y_lines)}, "
                f"cells={(len(x_lines) - 1) * (len(y_lines) - 1)}, "
                f"initial_clauses={initial_clauses}, "
                f"pairwise_clauses={pairwise_clauses}, "
                f"order_bound_units={len(order_bounds)}"
            )

        def run_diagnostic_searches() -> None:
            nonlocal center_search_seconds
            nonlocal square_search_seconds
            nonlocal last_center_search_result
            nonlocal last_square_search_result

            if args.center_search:
                center_search_started = time.monotonic()
                last_center_search_result = search_center_feasible_model(
                    last_boxes,
                    x_lines=x_lines,
                    y_lines=y_lines,
                    denominator=denominator,
                    starts=args.center_search_starts,
                    tolerance=args.center_search_tolerance,
                    maxiter=args.center_search_maxiter,
                )
                center_search_seconds += time.monotonic() - center_search_started
                if args.verbose:
                    print(
                        "center search: "
                        f"{last_center_search_result.status}, "
                        f"starts={last_center_search_result.starts}, "
                        f"min_margin={last_center_search_result.min_margin}"
                    )
            if args.square_search:
                square_search_started = time.monotonic()
                last_square_search_result = search_square_feasible_model(
                    last_boxes,
                    x_lines=x_lines,
                    y_lines=y_lines,
                    denominator=denominator,
                    starts=args.square_search_starts,
                    tolerance=args.square_search_tolerance,
                    maxiter=args.square_search_maxiter,
                )
                square_search_seconds += time.monotonic() - square_search_started
                if args.verbose:
                    print(
                        "square search: "
                        f"{last_square_search_result.status}, "
                        f"starts={last_square_search_result.starts}, "
                        f"max_overlap={last_square_search_result.max_overlap}"
                    )

        while cegar_iterations < args.max_iterations:
            cegar_iterations += 1
            iteration_started = time.monotonic()
            sat = solver.solve()
            solve_elapsed = time.monotonic() - iteration_started
            cegar_solve_seconds += solve_elapsed
            if not sat:
                status = "unsat"
                break

            model_started = time.monotonic()
            last_boxes = model_boxes(solver.get_model(), line_vars)
            cegar_model_decode_seconds += time.monotonic() - model_started
            pairwise_scan_started = time.monotonic()
            if args.pairwise_mode != "lazy":
                pairwise_violations = []
                pairwise_cache_hits = 0
                pairwise_cache_misses = 0
            else:
                (
                    pairwise_violations,
                    pairwise_cache_hits,
                    pairwise_cache_misses,
                ) = find_pairwise_violations(
                    last_boxes,
                    x_lines=x_lines,
                    y_lines=y_lines,
                    denominator=denominator,
                    max_violations=args.max_pairwise_violations_per_iteration,
                    cut_mode=args.lazy_pairwise_cut_mode,
                    expansion_cache=pairwise_expansion_cache,
                )
                pairwise_expansion_cache_hits += pairwise_cache_hits
                pairwise_expansion_cache_misses += pairwise_cache_misses
            cegar_pairwise_scan_seconds += time.monotonic() - pairwise_scan_started
            last_pairwise_violations = pairwise_violations
            total_pairwise_violations += len(pairwise_violations)
            triple_area_scan_started = time.monotonic()
            triple_area_violations = (
                find_triple_area_violations(
                    last_boxes,
                    x_lines=x_lines,
                    y_lines=y_lines,
                    denominator=denominator,
                    max_violations=args.max_triple_area_violations_per_iteration,
                )
                if args.triple_area_cuts
                else []
            )
            cegar_triple_area_scan_seconds += (
                time.monotonic() - triple_area_scan_started
            )
            last_triple_area_violations = triple_area_violations
            total_triple_area_violations += len(triple_area_violations)
            distance_squeeze_scan_started = time.monotonic()
            distance_squeeze_violations = (
                find_distance_squeeze_violations(
                    last_boxes,
                    x_lines=x_lines,
                    y_lines=y_lines,
                    denominator=denominator,
                    max_violations=(
                        args.max_distance_squeeze_violations_per_iteration
                    ),
                )
                if args.distance_squeeze_cuts
                else []
            )
            cegar_distance_squeeze_scan_seconds += (
                time.monotonic() - distance_squeeze_scan_started
            )
            last_distance_squeeze_violations = distance_squeeze_violations
            total_distance_squeeze_violations += len(distance_squeeze_violations)
            rotated_projection_scan_started = time.monotonic()
            rotated_projection_violations = (
                find_rotated_projection_violations(
                    last_boxes,
                    x_lines=x_lines,
                    y_lines=y_lines,
                    denominator=denominator,
                    atlas=atlas,
                    direction_max=args.rotated_projection_direction_max,
                    max_violations=(
                        args.max_rotated_projection_violations_per_iteration
                    ),
                    cut_mode=args.rotated_projection_cut_mode,
                    expansion_cache=rotated_projection_expansion_cache,
                )
                if args.rotated_projection_cuts
                else []
            )
            cegar_rotated_projection_scan_seconds += (
                time.monotonic() - rotated_projection_scan_started
            )
            last_rotated_projection_violations = rotated_projection_violations
            total_rotated_projection_violations += len(rotated_projection_violations)
            rectangle_check_limit = rectangle_check_limit_for_iteration(
                args,
                cegar_iterations,
            )
            max_rectangle_check_limit_used = max(
                max_rectangle_check_limit_used,
                rectangle_check_limit,
            )
            rectangle_scan_started = time.monotonic()
            violations, checks, truncated = find_rectangle_violations(
                last_boxes,
                x_lines=x_lines,
                y_lines=y_lines,
                denominator=denominator,
                atlas=atlas,
                max_violations=args.max_violations_per_iteration,
                max_rectangle_checks=rectangle_check_limit,
                selection=args.rectangle_violation_selection,
                check_order=args.rectangle_check_order,
                projection_strip_bounds=args.projection_strip_rectangle_bounds,
            )
            cegar_rectangle_scan_seconds += time.monotonic() - rectangle_scan_started
            last_violations = violations
            last_rectangle_checks = checks
            last_rectangle_check_limit = rectangle_check_limit
            last_rectangle_checks_truncated = truncated
            total_rectangle_violations += len(violations)
            total_rectangle_checks += checks
            ordered_chain_scan_started = time.monotonic()
            ordered_chain_violations = (
                find_ordered_chain_violations(
                    last_boxes,
                    x_lines=x_lines,
                    y_lines=y_lines,
                    denominator=denominator,
                    axis=args.ordered_chain_axis,
                    tolerance=args.ordered_chain_tolerance,
                    max_violations=args.max_ordered_chain_violations_per_iteration,
                )
                if args.ordered_chain_cuts
                else []
            )
            cegar_ordered_chain_scan_seconds += (
                time.monotonic() - ordered_chain_scan_started
            )
            last_ordered_chain_violations = ordered_chain_violations
            total_ordered_chain_violations += len(ordered_chain_violations)
            side_chain_scan_started = time.monotonic()
            side_chain_violations = (
                find_side_chain_violations(
                    last_boxes,
                    x_lines=x_lines,
                    y_lines=y_lines,
                    denominator=denominator,
                    tolerance=args.side_chain_tolerance,
                    max_violations=args.max_side_chain_violations_per_iteration,
                )
                if args.side_chain_cuts
                else []
            )
            cegar_side_chain_scan_seconds += (
                time.monotonic() - side_chain_scan_started
            )
            last_side_chain_violations = side_chain_violations
            total_side_chain_violations += len(side_chain_violations)
            if args.refinement_suggestion_source == "history":
                add_refinement_candidates(
                    refinement_candidate_history,
                    last_boxes,
                    pairwise_violations,
                    violations,
                    x_lines=x_lines,
                    y_lines=y_lines,
                    denominator=denominator,
                )
            if args.verbose:
                print(
                    "iteration "
                    f"{cegar_iterations}: sat in {solve_elapsed:.3f}s, "
                    f"rectangle_checks={checks}/{rectangle_check_limit}"
                    f"{' (truncated)' if truncated else ''}, "
                    f"pairwise_violations={len(pairwise_violations)}, "
                    f"triple_area_violations={len(triple_area_violations)}, "
                    f"distance_squeeze_violations={len(distance_squeeze_violations)}, "
                    f"rotated_projection_violations={len(rotated_projection_violations)}, "
                    f"ordered_chain_violations={len(ordered_chain_violations)}, "
                    f"side_chain_violations={len(side_chain_violations)}, "
                    f"rectangle_violations={len(violations)}"
                )
                if args.report_boxes:
                    for box in box_payload(
                        last_boxes,
                        x_lines=x_lines,
                        y_lines=y_lines,
                        denominator=denominator,
                    ):
                        print(f"  square {box['square']}: x={box['x_interval']} y={box['y_interval']}")
                for violation in violations[: args.report_violations]:
                    payload = violation_payload(
                        violation,
                        x_lines=x_lines,
                        y_lines=y_lines,
                        denominator=denominator,
                    )
                    print(
                        "  cut: "
                        f"inside={payload['inside']}, "
                        f"x={payload['x_interval']}, y={payload['y_interval']}, "
                        f"upper={payload['upper']}, overage={payload['overage']}"
                    )

            added_pairwise = 0
            added_pairwise_literals = 0
            pairwise_cut_started = time.monotonic()
            for violation in pairwise_violations:
                key = pairwise_cut_key(violation)
                if key in pairwise_cut_keys:
                    continue
                pairwise_cut_keys.add(key)
                (
                    pairwise_clause,
                    pairwise_literals,
                    pairwise_cut_kind,
                ) = add_pairwise_violation_cut(
                    solver,
                    line_vars,
                    unit_values,
                    violation,
                    x_lines=x_lines,
                    y_lines=y_lines,
                    denominator=denominator,
                    cut_mode=args.lazy_pairwise_cut_mode,
                )
                if pairwise_clause > 0:
                    added_pairwise += pairwise_clause
                    added_pairwise_literals += pairwise_literals
                    lazy_pairwise_cut_literals += pairwise_literals
                    lazy_pairwise_cuts += 1
                    if pairwise_cut_kind == "ordered":
                        lazy_ordered_pairwise_cuts += 1
                    elif pairwise_cut_kind == "cell":
                        lazy_cell_pairwise_cuts += 1
            cegar_pairwise_cut_seconds += time.monotonic() - pairwise_cut_started
            if added_pairwise > 0:
                if args.verbose:
                    print(
                        f"iteration {cegar_iterations}: added "
                        f"{added_pairwise} lazy pairwise clauses "
                        f"({added_pairwise_literals} literals)"
                    )

            added_triple_area = 0
            triple_area_cut_started = time.monotonic()
            for violation in triple_area_violations:
                key = triple_area_cut_key(violation)
                if key in triple_area_cut_keys:
                    continue
                triple_area_cut_keys.add(key)
                triple_area_clause = add_triple_area_cut(
                    solver,
                    line_vars,
                    unit_values,
                    violation,
                )
                if triple_area_clause > 0:
                    added_triple_area += triple_area_clause
                    lazy_triple_area_cuts += 1
            cegar_triple_area_cut_seconds += (
                time.monotonic() - triple_area_cut_started
            )
            if added_triple_area > 0:
                if args.verbose:
                    print(
                        f"iteration {cegar_iterations}: added "
                        f"{added_triple_area} triple-area clauses"
                    )

            added_distance_squeeze = 0
            distance_squeeze_cut_started = time.monotonic()
            for violation in distance_squeeze_violations:
                key = distance_squeeze_cut_key(violation)
                if key in distance_squeeze_cut_keys:
                    continue
                distance_squeeze_cut_keys.add(key)
                distance_squeeze_clause = add_distance_squeeze_cut(
                    solver,
                    line_vars,
                    unit_values,
                    violation,
                )
                if distance_squeeze_clause > 0:
                    added_distance_squeeze += distance_squeeze_clause
                    lazy_distance_squeeze_cuts += 1
            cegar_distance_squeeze_cut_seconds += (
                time.monotonic() - distance_squeeze_cut_started
            )
            if added_distance_squeeze > 0:
                if args.verbose:
                    print(
                        f"iteration {cegar_iterations}: added "
                        f"{added_distance_squeeze} distance-squeeze clauses"
                    )

            added_rotated_projection = 0
            rotated_projection_cut_started = time.monotonic()
            for violation in rotated_projection_violations:
                key = rotated_projection_cut_key(violation)
                if key in rotated_projection_cut_keys:
                    continue
                rotated_projection_cut_keys.add(key)
                rotated_projection_clause = add_rotated_projection_cut(
                    solver,
                    line_vars,
                    unit_values,
                    violation,
                )
                if rotated_projection_clause > 0:
                    added_rotated_projection += rotated_projection_clause
                    lazy_rotated_projection_cuts += 1
            cegar_rotated_projection_cut_seconds += (
                time.monotonic() - rotated_projection_cut_started
            )
            if added_rotated_projection > 0:
                if args.verbose:
                    print(
                        f"iteration {cegar_iterations}: added "
                        f"{added_rotated_projection} rotated-projection clauses"
                    )

            added_ordered_chain = 0
            ordered_chain_cut_started = time.monotonic()
            for violation in ordered_chain_violations:
                key = ordered_chain_cut_key(violation)
                if key in ordered_chain_cut_keys:
                    continue
                ordered_chain_cut_keys.add(key)
                ordered_chain_clause = add_ordered_chain_cut(
                    solver,
                    line_vars,
                    unit_values,
                    violation,
                )
                if ordered_chain_clause > 0:
                    added_ordered_chain += ordered_chain_clause
                    lazy_ordered_chain_cuts += 1
            cegar_ordered_chain_cut_seconds += (
                time.monotonic() - ordered_chain_cut_started
            )
            if added_ordered_chain > 0:
                if args.verbose:
                    print(
                        f"iteration {cegar_iterations}: added "
                        f"{added_ordered_chain} ordered-chain clauses"
                    )

            added_side_chain = 0
            side_chain_cut_started = time.monotonic()
            for violation in side_chain_violations:
                key = side_chain_cut_key(violation)
                if key in side_chain_cut_keys:
                    continue
                side_chain_cut_keys.add(key)
                side_chain_clause = add_side_chain_cut(
                    solver,
                    line_vars,
                    unit_values,
                    violation,
                )
                if side_chain_clause > 0:
                    added_side_chain += side_chain_clause
                    lazy_side_chain_cuts += 1
            cegar_side_chain_cut_seconds += (
                time.monotonic() - side_chain_cut_started
            )
            if added_side_chain > 0:
                if args.verbose:
                    print(
                        f"iteration {cegar_iterations}: added "
                        f"{added_side_chain} side-chain clauses"
                    )

            added_rectangle_clauses = 0
            added_rectangle_rules = 0
            added_rectangle_cardinality_promotions = 0
            added_rectangle_cardinality_promotion_clauses = 0
            exact_truncated = 0
            rectangle_cut_started = time.monotonic()
            for violation in violations:
                if args.rectangle_cut_mode == "promoted-cardinality":
                    if not cardinality_promotion_available(
                        added_promotions=added_rectangle_cardinality_promotions,
                        max_promotions=args.max_cardinality_promotions_per_iteration,
                    ):
                        continue
                    key = rectangle_cardinality_key(violation)
                    if key in rectangle_cardinality_cut_keys:
                        continue
                    rectangle_cardinality_cut_keys.add(key)
                    promotion_clauses = add_rectangle_cardinality_cut(
                        solver,
                        vpool,
                        line_vars,
                        unit_values,
                        violation,
                        CARDINALITY_ENCODINGS[args.cardinality_encoding],
                    )
                    if promotion_clauses > 0:
                        added_rectangle_clauses += promotion_clauses
                        added_rectangle_rules += 1
                        added_rectangle_cardinality_promotion_clauses += (
                            promotion_clauses
                        )
                        added_rectangle_cardinality_promotions += 1
                    continue

                use_cardinality = (
                    args.rectangle_cut_mode == "cardinality"
                    or (
                        args.rectangle_cut_mode == "strip-cardinality"
                        and rectangle_spans_axis(violation, line_vars)
                    )
                )
                if use_cardinality:
                    key = rectangle_cardinality_key(violation)
                    if key in rectangle_cardinality_cut_keys:
                        continue
                    rectangle_cardinality_cut_keys.add(key)
                    cardinality_clauses = add_rectangle_cardinality_cut(
                        solver,
                        vpool,
                        line_vars,
                        unit_values,
                        violation,
                        CARDINALITY_ENCODINGS[args.cardinality_encoding],
                    )
                    if cardinality_clauses > 0:
                        added_rectangle_clauses += cardinality_clauses
                        added_rectangle_rules += 1
                    continue

                if args.rectangle_cut_mode in {"current", "ordered-current"}:
                    current_cut = (
                        add_rectangle_ordered_current_cut
                        if args.rectangle_cut_mode == "ordered-current"
                        else add_rectangle_current_cut
                    )
                    current_clauses = current_cut(
                        solver,
                        line_vars,
                        unit_values,
                        violation,
                        rectangle_current_cut_keys,
                        rectangle_clause_keys,
                    )
                    if current_clauses > 0:
                        added_rectangle_clauses += current_clauses
                        added_rectangle_rules += 1
                    continue

                if args.rectangle_cut_mode == "window-exact":
                    exact_clauses, was_truncated = add_rectangle_window_cuts(
                        solver,
                        line_vars,
                        unit_values,
                        violation,
                        rectangle_exact_cut_keys,
                        rectangle_clause_keys,
                        max_clauses=args.max_exact_rectangle_clauses_per_rule,
                    )
                else:
                    exact_cut = (
                        add_rectangle_ordered_exact_cuts
                        if args.rectangle_cut_mode == "ordered-exact"
                        else add_rectangle_exact_cuts
                    )
                    exact_clauses, was_truncated = exact_cut(
                        solver,
                        line_vars,
                        unit_values,
                        violation,
                        rectangle_exact_cut_keys,
                        rectangle_clause_keys,
                        max_clauses=args.max_exact_rectangle_clauses_per_rule,
                        subset_order=args.exact_rectangle_subset_order,
                    )
                if exact_clauses > 0:
                    added_rectangle_clauses += exact_clauses
                    added_rectangle_rules += 1
                if was_truncated:
                    exact_truncated += 1
                    can_promote = (
                        args.promote_truncated_rectangle_cardinality
                        and cardinality_promotion_available(
                            added_promotions=(
                                added_rectangle_cardinality_promotions
                            ),
                            max_promotions=(
                                args.max_cardinality_promotions_per_iteration
                            ),
                        )
                    )
                    key = rectangle_cardinality_key(violation)
                    if can_promote and key not in rectangle_cardinality_cut_keys:
                        rectangle_cardinality_cut_keys.add(key)
                        promotion_clauses = add_rectangle_cardinality_cut(
                            solver,
                            vpool,
                            line_vars,
                            unit_values,
                            violation,
                            CARDINALITY_ENCODINGS[args.cardinality_encoding],
                        )
                        if promotion_clauses > 0:
                            added_rectangle_clauses += promotion_clauses
                            added_rectangle_cardinality_promotion_clauses += (
                                promotion_clauses
                            )
                            added_rectangle_cardinality_promotions += 1

            cegar_rectangle_cut_seconds += time.monotonic() - rectangle_cut_started
            lazy_rectangle_rules += added_rectangle_rules
            lazy_rectangle_cuts += added_rectangle_clauses
            lazy_rectangle_clauses += added_rectangle_clauses
            lazy_rectangle_exact_truncated += exact_truncated
            lazy_rectangle_cardinality_promotions += (
                added_rectangle_cardinality_promotions
            )
            lazy_rectangle_cardinality_promotion_clauses += (
                added_rectangle_cardinality_promotion_clauses
            )
            if added_rectangle_clauses > 0:
                if args.verbose:
                    print(
                        f"iteration {cegar_iterations}: added "
                        f"{added_rectangle_clauses} rectangle-cut clauses "
                        f"from {added_rectangle_rules} rectangle rules"
                        f", promotions={added_rectangle_cardinality_promotions}"
                        f"{' (truncated)' if exact_truncated else ''}"
                    )
            added_center_interval = 0
            added_simple_clauses = (
                added_pairwise
                + added_triple_area
                + added_distance_squeeze
                + added_rotated_projection
                + added_ordered_chain
                + added_side_chain
                + added_rectangle_clauses
            )
            idle_center_interval = (
                not pairwise_violations
                and not triple_area_violations
                and not distance_squeeze_violations
                and not rotated_projection_violations
                and not ordered_chain_violations
                and not side_chain_violations
                and not violations
                and not truncated
                and added_simple_clauses == 0
            )
            periodic_center_interval = (
                args.center_interval_period > 0
                and cegar_iterations % args.center_interval_period == 0
            )
            if args.center_interval_cuts and (
                idle_center_interval or periodic_center_interval
            ):
                center_interval_key = center_interval_cut_key(last_boxes)
                center_interval_started = time.monotonic()
                if center_interval_key in center_interval_cut_keys:
                    last_center_interval_check = None
                else:
                    center_interval_checks += 1
                    last_center_interval_check = check_center_interval_feasibility(
                        last_boxes,
                        x_lines=x_lines,
                        y_lines=y_lines,
                        denominator=denominator,
                        resolution_depth=args.center_interval_resolution_depth,
                        max_nodes=args.center_interval_max_nodes,
                    )
                center_interval_check_seconds += (
                    time.monotonic() - center_interval_started
                )
                if args.verbose and last_center_interval_check is not None:
                    print(
                        "center interval check: "
                        f"{last_center_interval_check.status}, "
                        f"nodes={last_center_interval_check.nodes}"
                    )
                if (
                    last_center_interval_check is not None
                    and last_center_interval_check.status == "infeasible"
                ):
                    center_interval_cut_keys.add(center_interval_key)
                    added_center_interval = add_center_interval_cut(
                        solver,
                        line_vars,
                        unit_values,
                        last_boxes,
                    )
                    if added_center_interval > 0:
                        lazy_center_interval_cuts += 1
            added_corner_sat = 0
            if (
                args.corner_sat_cuts
                and idle_center_interval
                and added_center_interval == 0
            ):
                corner_full_key = center_interval_cut_key(last_boxes)
                corner_sat_started = time.monotonic()
                if corner_full_key in corner_sat_check_keys:
                    last_corner_sat_check = None
                else:
                    corner_sat_check_keys.add(corner_full_key)
                    corner_sat_checks += 1
                    corner_cells = corner_sat_cells_for_boxes(
                        last_boxes,
                        x_lines=x_lines,
                        y_lines=y_lines,
                    )
                    last_corner_sat_check = check_corner_sat_feasibility(
                        [box.square + 1 for box in last_boxes],
                        corner_cells,
                        denominator,
                        args,
                    )
                corner_sat_check_seconds += time.monotonic() - corner_sat_started
                if args.verbose and last_corner_sat_check is not None:
                    print(
                        "corner SAT check: "
                        f"{last_corner_sat_check.status}, "
                        f"vars={last_corner_sat_check.variables}, "
                        f"pair_checks={last_corner_sat_check.pair_checks}, "
                        f"grid={last_corner_sat_check.corner_grid}"
                    )
                if (
                    last_corner_sat_check is not None
                    and last_corner_sat_check.status == "unsat"
                ):
                    corner_key = corner_sat_cut_key(
                        last_boxes,
                        last_corner_sat_check.minimized_subset,
                    )
                    if corner_key not in corner_sat_cut_keys:
                        corner_sat_cut_keys.add(corner_key)
                        added_corner_sat = add_corner_sat_cut(
                            solver,
                            line_vars,
                            unit_values,
                            last_boxes,
                            last_corner_sat_check.minimized_subset,
                        )
                        if added_corner_sat > 0:
                            lazy_corner_sat_cuts += 1
                            if args.verbose:
                                print(
                                    f"iteration {cegar_iterations}: added "
                                    "1 corner-SAT no-good over "
                                    f"{len(last_corner_sat_check.minimized_subset)} "
                                    "squares"
                                )
            added_orientation_cell = 0
            periodic_orientation_cell = (
                args.orientation_cell_period > 0
                and cegar_iterations % args.orientation_cell_period == 0
            )
            if (
                args.orientation_cell_cuts
                and (idle_center_interval or periodic_orientation_cell)
                and added_center_interval == 0
                and added_corner_sat == 0
            ):
                orientation_key = center_interval_cut_key(last_boxes)
                orientation_started = time.monotonic()
                if orientation_key in orientation_cell_check_keys:
                    last_orientation_cell_check = None
                else:
                    orientation_cell_check_keys.add(orientation_key)
                    orientation_cell_checks += 1
                    last_orientation_cell_check = check_orientation_boxes_feasibility(
                        last_boxes,
                        x_lines=x_lines,
                        y_lines=y_lines,
                        denominator=denominator,
                        args=args,
                        timeout_seconds=args.orientation_cell_timeout_seconds,
                    )
                orientation_cell_check_seconds += (
                    time.monotonic() - orientation_started
                )
                if args.verbose and last_orientation_cell_check is not None:
                    print(
                        "orientation cell check: "
                        f"{last_orientation_cell_check.status}, "
                        f"nodes={last_orientation_cell_check.nodes}"
                    )
                if (
                    last_orientation_cell_check is not None
                    and last_orientation_cell_check.status == "infeasible"
                ):
                    last_orientation_cell_base_boxes = list(last_boxes)
                    minimization = minimize_orientation_cell_cut_boxes(
                        last_boxes,
                        x_lines=x_lines,
                        y_lines=y_lines,
                        denominator=denominator,
                        args=args,
                    )
                    orientation_cell_minimization_checks += minimization.checks
                    orientation_cell_minimization_seconds += minimization.elapsed
                    last_orientation_cell_minimization_checks = minimization.checks
                    last_orientation_cell_minimization_seconds = minimization.elapsed
                    orientation_boxes = list(minimization.primary)
                    last_orientation_cell_minimized_boxes = [
                        list(boxes) for boxes in minimization.certified
                    ]
                    if args.verbose and minimization.checks:
                        print(
                            "orientation minimization: "
                            f"checks={minimization.checks}, "
                            f"squares={len(last_boxes)}->{len(orientation_boxes)}, "
                            f"certified={len(last_orientation_cell_minimized_boxes)}"
                        )
                    if (
                        args.orientation_cell_minimize_mode == "batch"
                        and last_orientation_cell_minimized_boxes
                    ):
                        orientation_cut_candidates = [
                            list(boxes)
                            for boxes in last_orientation_cell_minimized_boxes
                        ]
                    else:
                        orientation_cut_candidates: list[list[CenterBox]] = [
                            orientation_boxes
                        ]
                    certified_orientation_boxes: list[list[CenterBox]] = []
                    expansion_checks = 0
                    expansion_seconds = 0.0
                    if (
                        args.orientation_cell_cut_mode
                        in {
                            "expanded",
                            "expanded-batch",
                            "expanded-neighborhood",
                        }
                        and args.orientation_cell_max_expansion_checks > 0
                    ):
                        expansion = (
                            neighborhood_orientation_cell_cut_boxes(
                                orientation_boxes,
                                x_lines=x_lines,
                                y_lines=y_lines,
                                denominator=denominator,
                                args=args,
                            )
                            if args.orientation_cell_cut_mode
                            == "expanded-neighborhood"
                            else expand_orientation_cell_cut_boxes(
                                orientation_boxes,
                                x_lines=x_lines,
                                y_lines=y_lines,
                                denominator=denominator,
                                args=args,
                            )
                        )
                        orientation_boxes = list(expansion.primary)
                        certified_orientation_boxes = [
                            list(boxes) for boxes in expansion.certified
                        ]
                        if args.orientation_cell_cut_mode in {
                            "expanded-batch",
                            "expanded-neighborhood",
                        }:
                            orientation_cut_candidates = (
                                certified_orientation_boxes or [orientation_boxes]
                            )
                        else:
                            orientation_cut_candidates = [orientation_boxes]
                        expansion_checks = expansion.checks
                        expansion_seconds = expansion.elapsed
                        orientation_cell_expansion_checks += expansion_checks
                        orientation_cell_expansion_seconds += expansion_seconds
                        if args.verbose and expansion_checks:
                            base_coverage = orientation_cell_expansion_coverage(
                                last_orientation_cell_base_boxes
                            )
                            print(
                                "orientation expansion: "
                                f"checks={expansion_checks}, "
                                "coverage="
                                f"{base_coverage}->"
                                f"{orientation_cell_expansion_coverage(orientation_boxes)}"
                            )
                    added_orientation_cut_count = 0
                    for candidate_boxes in orientation_cut_candidates:
                        orientation_cut_key = center_interval_cut_key(candidate_boxes)
                        if orientation_cut_key in orientation_cell_cut_keys:
                            continue
                        orientation_cell_cut_keys.add(orientation_cut_key)
                        candidate_clause_count = add_orientation_cell_cut(
                            solver,
                            line_vars,
                            unit_values,
                            candidate_boxes,
                        )
                        if candidate_clause_count <= 0:
                            continue
                        added_orientation_cell += candidate_clause_count
                        added_orientation_cut_count += 1
                        last_orientation_cell_cut_boxes = list(candidate_boxes)
                    if added_orientation_cut_count > 0:
                        last_orientation_cell_certified_boxes = (
                            certified_orientation_boxes
                        )
                        last_orientation_cell_cut_count = added_orientation_cut_count
                        last_orientation_cell_expansion_checks = expansion_checks
                        last_orientation_cell_expansion_seconds = expansion_seconds
                        lazy_orientation_cell_cuts += added_orientation_cut_count
                        if args.verbose:
                            print(
                                f"iteration {cegar_iterations}: added "
                                f"{added_orientation_cut_count} "
                                "orientation-cell no-good"
                                + ("" if added_orientation_cut_count == 1 else "s")
                            )
            if (
                added_simple_clauses
                + added_center_interval
                + added_corner_sat
                + added_orientation_cell
                > 0
            ):
                continue
            if triple_area_violations:
                status = "unknown"
                break
            if distance_squeeze_violations:
                status = "unknown"
                break
            if rotated_projection_violations:
                status = "unknown"
                break
            if ordered_chain_violations:
                status = "unknown"
                break
            if side_chain_violations:
                status = "unknown"
                break
            if violations:
                status = "cut_limit" if exact_truncated else "unknown"
                break
            if truncated:
                status = "unknown"
                break
            run_diagnostic_searches()
            status = "sat"
            break
        else:
            status = "iteration_limit"
            if args.search_on_limit and last_boxes:
                run_diagnostic_searches()

        result: dict[str, object] = {
            "status": status,
            "a": args.a,
            "b": args.b,
            "n": args.n,
            "solver": args.solver,
            "atlas_path": str(args.atlas_path),
            "atlas_sha256": atlas_sha256,
            "atlas_indices": [full_width_index, full_height_index],
            "atlas_upper": full_upper,
            "ignore_full_atlas_upper": args.ignore_full_atlas_upper,
            "refinement_suggestion_source": args.refinement_suggestion_source,
            "denominator": denominator,
            "x_lines": line_payload(x_lines, denominator),
            "y_lines": line_payload(y_lines, denominator),
            "x_line_count": len(x_lines),
            "y_line_count": len(y_lines),
            "abstract_cell_count": (len(x_lines) - 1) * (len(y_lines) - 1),
            "line_metadata": line_metadata,
            "variables": vpool.top,
            "initial_clauses": initial_clauses,
            "line_clauses": line_clauses,
            "symmetry_clauses": symmetry_clauses,
            "break_vertical_reflection": args.break_vertical_reflection,
            "upfront_axis_strip_cardinality": args.upfront_axis_strip_cardinality,
            "upfront_axis_strip_frontier": args.upfront_axis_strip_frontier,
            "upfront_axis_strip_candidate_rules": upfront_axis_strip_candidate_rules,
            "upfront_axis_strip_rules": upfront_axis_strip_rules,
            "upfront_axis_strip_clauses": upfront_axis_strip_clauses,
            "upfront_axis_strip_truncated": upfront_axis_strip_truncated,
            "upfront_axis_strip_selection": args.upfront_axis_strip_selection,
            "max_upfront_axis_strip_cardinality_rules": (
                args.max_upfront_axis_strip_cardinality_rules
            ),
            "upfront_order_strip_clauses": args.upfront_order_strip_clauses,
            "upfront_order_strip_candidate_rules": (
                upfront_order_strip_candidate_rules
            ),
            "upfront_order_strip_rules": upfront_order_strip_rules,
            "upfront_order_strip_clause_count": upfront_order_strip_clauses,
            "upfront_order_strip_truncated": upfront_order_strip_truncated,
            "max_upfront_order_strip_clauses": (
                args.max_upfront_order_strip_clauses
            ),
            "order_bound_clauses": order_bound_clauses,
            "order_bounds": order_bounds[: args.report_order_bounds],
            "order_bound_count": len(order_bounds),
            "pairwise_clauses": pairwise_clauses,
            "incompatible_cell_pairs": incompatible_cell_pairs,
            "rectangle_cut_mode": args.rectangle_cut_mode,
            "lazy_rectangle_rules": lazy_rectangle_rules,
            "lazy_rectangle_cuts": lazy_rectangle_cuts,
            "lazy_rectangle_clauses": lazy_rectangle_clauses,
            "lazy_rectangle_exact_truncated": lazy_rectangle_exact_truncated,
            "lazy_rectangle_cardinality_promotions": (
                lazy_rectangle_cardinality_promotions
            ),
            "lazy_rectangle_cardinality_promotion_clauses": (
                lazy_rectangle_cardinality_promotion_clauses
            ),
            "promote_truncated_rectangle_cardinality": (
                args.promote_truncated_rectangle_cardinality
            ),
            "max_cardinality_promotions_per_iteration": (
                args.max_cardinality_promotions_per_iteration
            ),
            "cardinality_encoding": args.cardinality_encoding,
            "lazy_pairwise_cuts": lazy_pairwise_cuts,
            "lazy_pairwise_cut_literals": lazy_pairwise_cut_literals,
            "lazy_ordered_pairwise_cuts": lazy_ordered_pairwise_cuts,
            "lazy_cell_pairwise_cuts": lazy_cell_pairwise_cuts,
            "pairwise_expansion_cache_entries": len(pairwise_expansion_cache),
            "pairwise_expansion_cache_hits": pairwise_expansion_cache_hits,
            "pairwise_expansion_cache_misses": pairwise_expansion_cache_misses,
            "rotated_projection_expansion_cache_entries": len(
                rotated_projection_expansion_cache
            ),
            "triple_area_cuts": args.triple_area_cuts,
            "max_triple_area_violations_per_iteration": (
                args.max_triple_area_violations_per_iteration
            ),
            "lazy_triple_area_cuts": lazy_triple_area_cuts,
            "distance_squeeze_cuts": args.distance_squeeze_cuts,
            "max_distance_squeeze_violations_per_iteration": (
                args.max_distance_squeeze_violations_per_iteration
            ),
            "lazy_distance_squeeze_cuts": lazy_distance_squeeze_cuts,
            "rotated_projection_cuts": args.rotated_projection_cuts,
            "rotated_projection_cut_mode": args.rotated_projection_cut_mode,
            "rotated_projection_direction_max": (
                args.rotated_projection_direction_max
            ),
            "max_rotated_projection_violations_per_iteration": (
                args.max_rotated_projection_violations_per_iteration
            ),
            "lazy_rotated_projection_cuts": lazy_rotated_projection_cuts,
            "ordered_chain_cuts": args.ordered_chain_cuts,
            "ordered_chain_axis": args.ordered_chain_axis,
            "ordered_chain_tolerance": args.ordered_chain_tolerance,
            "max_ordered_chain_violations_per_iteration": (
                args.max_ordered_chain_violations_per_iteration
            ),
            "lazy_ordered_chain_cuts": lazy_ordered_chain_cuts,
            "side_chain_cuts": args.side_chain_cuts,
            "side_chain_tolerance": args.side_chain_tolerance,
            "max_side_chain_violations_per_iteration": (
                args.max_side_chain_violations_per_iteration
            ),
            "lazy_side_chain_cuts": lazy_side_chain_cuts,
            "center_interval_cuts": args.center_interval_cuts,
            "center_interval_resolution_depth": (
                args.center_interval_resolution_depth
            ),
            "center_interval_max_nodes": args.center_interval_max_nodes,
            "center_interval_period": args.center_interval_period,
            "center_interval_checks": center_interval_checks,
            "lazy_center_interval_cuts": lazy_center_interval_cuts,
            "corner_sat_cuts": args.corner_sat_cuts,
            "corner_grid": args.corner_grid,
            "corner_grid_floor": args.corner_grid_floor,
            "corner_center_subdivisions": args.corner_center_subdivisions,
            "corner_sat_max_corner_cells_per_center": (
                args.corner_sat_max_corner_cells_per_center
            ),
            "corner_sat_max_pair_checks": args.corner_sat_max_pair_checks,
            "corner_sat_minimize": args.corner_sat_minimize,
            "corner_local_search_starts": args.corner_local_search_starts,
            "corner_local_search_tolerance": args.corner_local_search_tolerance,
            "corner_sat_checks": corner_sat_checks,
            "lazy_corner_sat_cuts": lazy_corner_sat_cuts,
            "orientation_cell_cuts": args.orientation_cell_cuts,
            "orientation_cell_cut_mode": args.orientation_cell_cut_mode,
            "orientation_checker": str(args.orientation_checker),
            "orientation_cell_max_nodes": args.orientation_cell_max_nodes,
            "orientation_cell_max_depth": args.orientation_cell_max_depth,
            "orientation_cell_timeout_seconds": (
                args.orientation_cell_timeout_seconds
            ),
            "orientation_cell_period": args.orientation_cell_period,
            "orientation_cell_minimize": args.orientation_cell_minimize,
            "orientation_cell_minimize_mode": args.orientation_cell_minimize_mode,
            "orientation_cell_minimize_min_size": (
                args.orientation_cell_minimize_min_size
            ),
            "orientation_cell_minimize_max_size": (
                args.orientation_cell_minimize_max_size
            ),
            "orientation_cell_max_minimization_checks": (
                args.orientation_cell_max_minimization_checks
            ),
            "orientation_cell_minimization_timeout_seconds": (
                args.orientation_cell_minimization_timeout_seconds
            ),
            "orientation_cell_expansion_timeout_seconds": (
                args.orientation_cell_expansion_timeout_seconds
            ),
            "orientation_cell_position_branch_weight": (
                args.orientation_cell_position_branch_weight
            ),
            "orientation_cell_max_expansion_checks": (
                args.orientation_cell_max_expansion_checks
            ),
            "orientation_cell_checks": orientation_cell_checks,
            "orientation_cell_minimization_checks": (
                orientation_cell_minimization_checks
            ),
            "orientation_cell_expansion_checks": orientation_cell_expansion_checks,
            "lazy_orientation_cell_cuts": lazy_orientation_cell_cuts,
            "cegar_iterations": cegar_iterations,
            "max_iterations": args.max_iterations,
            "pairwise_mode": args.pairwise_mode,
            "lazy_pairwise_cut_mode": args.lazy_pairwise_cut_mode,
            "max_pair_clauses": args.max_pair_clauses,
            "max_pairwise_violations_per_iteration": (
                args.max_pairwise_violations_per_iteration
            ),
            "max_rectangle_checks": args.max_rectangle_checks,
            "initial_rectangle_checks": args.initial_rectangle_checks,
            "rectangle_check_growth_interval": (
                args.rectangle_check_growth_interval
            ),
            "rectangle_check_growth_factor": args.rectangle_check_growth_factor,
            "max_rectangle_check_limit_used": max_rectangle_check_limit_used,
            "rectangle_violation_selection": args.rectangle_violation_selection,
            "rectangle_check_order": args.rectangle_check_order,
            "projection_strip_rectangle_bounds": (
                args.projection_strip_rectangle_bounds
            ),
            "max_exact_rectangle_clauses_per_rule": (
                args.max_exact_rectangle_clauses_per_rule
            ),
            "exact_rectangle_subset_order": args.exact_rectangle_subset_order,
            "last_rectangle_checks": last_rectangle_checks,
            "last_rectangle_check_limit": last_rectangle_check_limit,
            "last_rectangle_checks_truncated": last_rectangle_checks_truncated,
            "total_pairwise_violations": total_pairwise_violations,
            "total_triple_area_violations": total_triple_area_violations,
            "total_distance_squeeze_violations": total_distance_squeeze_violations,
            "total_rotated_projection_violations": (
                total_rotated_projection_violations
            ),
            "total_ordered_chain_violations": total_ordered_chain_violations,
            "total_side_chain_violations": total_side_chain_violations,
            "total_rectangle_violations": total_rectangle_violations,
            "total_rectangle_checks": total_rectangle_checks,
            "cegar_solve_seconds": cegar_solve_seconds,
            "cegar_model_decode_seconds": cegar_model_decode_seconds,
            "cegar_pairwise_scan_seconds": cegar_pairwise_scan_seconds,
            "cegar_triple_area_scan_seconds": cegar_triple_area_scan_seconds,
            "cegar_distance_squeeze_scan_seconds": (
                cegar_distance_squeeze_scan_seconds
            ),
            "cegar_rotated_projection_scan_seconds": (
                cegar_rotated_projection_scan_seconds
            ),
            "cegar_ordered_chain_scan_seconds": cegar_ordered_chain_scan_seconds,
            "cegar_side_chain_scan_seconds": cegar_side_chain_scan_seconds,
            "cegar_rectangle_scan_seconds": cegar_rectangle_scan_seconds,
            "cegar_pairwise_cut_seconds": cegar_pairwise_cut_seconds,
            "cegar_triple_area_cut_seconds": cegar_triple_area_cut_seconds,
            "cegar_distance_squeeze_cut_seconds": (
                cegar_distance_squeeze_cut_seconds
            ),
            "cegar_rotated_projection_cut_seconds": (
                cegar_rotated_projection_cut_seconds
            ),
            "cegar_ordered_chain_cut_seconds": cegar_ordered_chain_cut_seconds,
            "cegar_side_chain_cut_seconds": cegar_side_chain_cut_seconds,
            "cegar_rectangle_cut_seconds": cegar_rectangle_cut_seconds,
            "center_search": args.center_search,
            "center_search_starts": args.center_search_starts,
            "center_search_tolerance": args.center_search_tolerance,
            "center_search_maxiter": args.center_search_maxiter,
            "center_search_seconds": center_search_seconds,
            "square_search": args.square_search,
            "square_search_starts": args.square_search_starts,
            "square_search_tolerance": args.square_search_tolerance,
            "square_search_maxiter": args.square_search_maxiter,
            "square_search_seconds": square_search_seconds,
            "search_on_limit": args.search_on_limit,
            "center_interval_check_seconds": center_interval_check_seconds,
            "corner_sat_check_seconds": corner_sat_check_seconds,
            "orientation_cell_check_seconds": orientation_cell_check_seconds,
            "orientation_cell_minimization_seconds": (
                orientation_cell_minimization_seconds
            ),
            "orientation_cell_expansion_seconds": orientation_cell_expansion_seconds,
            "elapsed_seconds": time.monotonic() - started,
            "solver_stats": solver.accum_stats(),
        }
        if status == "unsat":
            result["certificate_kind"] = "line_sat_unsat_run_v1"
            result["target_upper_bound"] = args.n - 1
        if last_boxes:
            result["center_boxes"] = box_payload(
                last_boxes,
                x_lines=x_lines,
                y_lines=y_lines,
                denominator=denominator,
            )
        if last_center_search_result is not None:
            result["center_search_result"] = center_search_payload(
                last_center_search_result
            )
        if last_square_search_result is not None:
            result["square_search_result"] = square_search_payload(
                last_square_search_result
            )
        if last_center_interval_check is not None:
            result["last_center_interval_check"] = center_interval_check_payload(
                last_center_interval_check
            )
        if last_corner_sat_check is not None:
            result["last_corner_sat_check"] = corner_sat_check_payload(
                last_corner_sat_check
            )
        if last_orientation_cell_check is not None:
            result["last_orientation_cell_check"] = orientation_cell_check_payload(
                last_orientation_cell_check
            )
        if last_orientation_cell_cut_boxes:
            result["last_orientation_cell_cut"] = {
                "base_boxes": box_payload(
                    last_orientation_cell_base_boxes,
                    x_lines=x_lines,
                    y_lines=y_lines,
                    denominator=denominator,
                ),
                "cut_boxes": box_payload(
                    last_orientation_cell_cut_boxes,
                    x_lines=x_lines,
                    y_lines=y_lines,
                    denominator=denominator,
                ),
                "base_coverage": orientation_cell_expansion_coverage(
                    last_orientation_cell_base_boxes
                ),
                "cut_coverage": orientation_cell_expansion_coverage(
                    last_orientation_cell_cut_boxes
                ),
                "cut_count": last_orientation_cell_cut_count,
                "minimization_checks": last_orientation_cell_minimization_checks,
                "minimization_seconds": last_orientation_cell_minimization_seconds,
                "expansion_checks": last_orientation_cell_expansion_checks,
                "expansion_seconds": last_orientation_cell_expansion_seconds,
            }
            if last_orientation_cell_minimized_boxes:
                result["last_orientation_cell_cut"]["minimized_cut_boxes"] = [
                    box_payload(
                        boxes,
                        x_lines=x_lines,
                        y_lines=y_lines,
                        denominator=denominator,
                    )
                    for boxes in last_orientation_cell_minimized_boxes
                ]
            if last_orientation_cell_certified_boxes:
                result["last_orientation_cell_cut"]["certified_cut_boxes"] = [
                    box_payload(
                        boxes,
                        x_lines=x_lines,
                        y_lines=y_lines,
                        denominator=denominator,
                    )
                    for boxes in last_orientation_cell_certified_boxes
                ]
        if last_pairwise_violations:
            result["last_pairwise_violations"] = [
                pairwise_violation_payload(
                    violation,
                    x_lines=x_lines,
                    y_lines=y_lines,
                    denominator=denominator,
                )
                for violation in last_pairwise_violations[: args.report_violations]
            ]
        if last_triple_area_violations:
            result["last_triple_area_violations"] = [
                triple_area_violation_payload(
                    violation,
                    x_lines=x_lines,
                    y_lines=y_lines,
                    denominator=denominator,
                )
                for violation in last_triple_area_violations[: args.report_violations]
            ]
        if last_distance_squeeze_violations:
            result["last_distance_squeeze_violations"] = [
                distance_squeeze_violation_payload(
                    violation,
                    x_lines=x_lines,
                    y_lines=y_lines,
                    denominator=denominator,
                )
                for violation in last_distance_squeeze_violations[
                    : args.report_violations
                ]
            ]
        if last_rotated_projection_violations:
            result["last_rotated_projection_violations"] = [
                rotated_projection_violation_payload(
                    violation,
                    x_lines=x_lines,
                    y_lines=y_lines,
                    denominator=denominator,
                )
                for violation in last_rotated_projection_violations[
                    : args.report_violations
                ]
            ]
        if last_ordered_chain_violations:
            result["last_ordered_chain_violations"] = [
                ordered_chain_violation_payload(
                    violation,
                    x_lines=x_lines,
                    y_lines=y_lines,
                    denominator=denominator,
                )
                for violation in last_ordered_chain_violations[
                    : args.report_violations
                ]
            ]
        if last_side_chain_violations:
            result["last_side_chain_violations"] = [
                side_chain_violation_payload(
                    violation,
                    x_lines=x_lines,
                    y_lines=y_lines,
                    denominator=denominator,
                )
                for violation in last_side_chain_violations[
                    : args.report_violations
                ]
            ]
        if last_violations:
            result["last_violations"] = [
                violation_payload(
                    violation,
                    x_lines=x_lines,
                    y_lines=y_lines,
                    denominator=denominator,
                )
                for violation in last_violations[: args.report_violations]
            ]
        if args.refinement_suggestion_source == "history":
            if last_square_search_result is not None:
                add_square_search_refinement_candidates(
                    refinement_candidate_history,
                    last_boxes,
                    last_square_search_result,
                    x_lines=x_lines,
                    y_lines=y_lines,
                    denominator=denominator,
                )
            suggestions = format_refinement_suggestions(
                refinement_candidate_history,
                limit=args.refinement_suggestions,
            )
        else:
            suggestions = refinement_suggestions(
                last_boxes,
                last_pairwise_violations,
                last_violations,
                last_square_search_result,
                x_lines=x_lines,
                y_lines=y_lines,
                denominator=denominator,
                limit=args.refinement_suggestions,
            )
        if suggestions:
            result["refinement_suggestions"] = suggestions
        return result


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description=(
            "Try to refute an N-center packing with a sparse line-side SAT "
            "abstraction and sound atlas rectangle CEGAR cuts."
        )
    )
    parser.add_argument("--a", required=True, help="rectangle width")
    parser.add_argument("--b", required=True, help="rectangle height")
    parser.add_argument("--n", required=True, type=int, help="target number of centers")
    parser.add_argument("--atlas-path", type=Path, default=Path("atlas/bounds.csv"))
    parser.add_argument(
        "--ignore-full-atlas-upper",
        action="store_true",
        help=(
            "do not short-circuit from the current atlas upper bound for the "
            "full target rectangle; useful when regenerating the proof that "
            "created that atlas row"
        ),
    )
    parser.add_argument("--solver", default="glucose3")
    parser.add_argument("--max-iterations", type=int, default=100)
    parser.add_argument(
        "--break-vertical-reflection",
        action="store_true",
        help=(
            "add the b/2 horizontal line and require the first x-ordered "
            "square center to be on or below it"
        ),
    )
    parser.add_argument(
        "--upfront-order-strip-clauses",
        action="store_true",
        help=(
            "add no-auxiliary binary clauses from full-height atlas strip "
            "bounds and the global x ordering"
        ),
    )
    parser.add_argument(
        "--max-upfront-order-strip-clauses",
        type=int,
        default=250_000,
        help=(
            "maximum number of upfront x-order strip clauses to add; "
            "negative means no limit"
        ),
    )
    parser.add_argument(
        "--upfront-axis-strip-cardinality",
        action="store_true",
        help=(
            "add cardinality constraints for full-width horizontal strips and "
            "full-height vertical strips over the initial line arrangement"
        ),
    )
    parser.add_argument(
        "--max-upfront-axis-strip-cardinality-rules",
        type=int,
        default=5_000,
        help=(
            "maximum number of upfront axis-strip cardinality constraints to "
            "add; negative means no limit"
        ),
    )
    parser.add_argument(
        "--upfront-axis-strip-selection",
        choices=["tight", "balanced"],
        default="tight",
        help=(
            "which axis-strip rules to keep when the upfront rule budget is "
            "hit; tight uses the strongest atlas bounds first, balanced "
            "alternates horizontal and vertical strips"
        ),
    )
    parser.add_argument(
        "--upfront-axis-strip-frontier",
        action="store_true",
        help=(
            "discard upfront axis-strip constraints implied by a containing "
            "strip with an equal or stronger upper bound before applying the "
            "rule budget"
        ),
    )
    parser.add_argument(
        "--pairwise-mode",
        choices=["upfront", "lazy", "none"],
        default="upfront",
        help=(
            "upfront adds all abstract-cell pairwise distance clauses; lazy "
            "adds only violated pairwise box clauses seen in SAT models; none "
            "keeps the relaxation without pairwise distance cuts"
        ),
    )
    parser.add_argument("--max-pair-clauses", type=int, default=5_000_000)
    parser.add_argument("--max-pairwise-violations-per-iteration", type=int, default=256)
    parser.add_argument(
        "--lazy-pairwise-cut-mode",
        choices=["cell", "expanded", "ordered", "expanded-ordered"],
        default="cell",
        help=(
            "cell cuts only the exact pair of current abstract cells; expanded "
            "greedily enlarges that pair while every placement inside the "
            "enlarged boxes is still too close; ordered uses the global x "
            "ordering to cut a wider x slab when the current y-cells still "
            "cannot fit centers at distance 1; expanded-ordered first expands "
            "the pair cells and then tries the ordered x-slab cut"
        ),
    )
    parser.add_argument(
        "--triple-area-cuts",
        action="store_true",
        help=(
            "lazily cut triples of line-cells whose center triangle is too "
            "small for three pairwise-disjoint unit squares"
        ),
    )
    parser.add_argument(
        "--max-triple-area-violations-per-iteration",
        type=int,
        default=32,
        help="maximum triple-area violations extracted from one SAT model",
    )
    parser.add_argument(
        "--distance-squeeze-cuts",
        action="store_true",
        help=(
            "lazily cut triples where two distance-from-pivot requirements "
            "force incompatible x/y bounds on the pivot center"
        ),
    )
    parser.add_argument(
        "--max-distance-squeeze-violations-per-iteration",
        type=int,
        default=32,
        help="maximum distance-squeeze violations extracted from one SAT model",
    )
    parser.add_argument(
        "--rotated-projection-cuts",
        action="store_true",
        help=(
            "lazily cut current line-box subsets whose rotated projection "
            "bounding rectangle has an atlas upper bound below the subset size"
        ),
    )
    parser.add_argument(
        "--rotated-projection-cut-mode",
        choices=["cell", "expanded"],
        default="cell",
        help=(
            "cell cuts the current rotated-projection line boxes; expanded "
            "greedily enlarges those boxes while the same rotated atlas "
            "obstruction remains valid"
        ),
    )
    parser.add_argument(
        "--rotated-projection-direction-max",
        type=int,
        default=2,
        help=(
            "largest integer component used for primitive rotated-projection "
            "directions"
        ),
    )
    parser.add_argument(
        "--max-rotated-projection-violations-per-iteration",
        type=int,
        default=16,
        help="maximum rotated-projection violations extracted from one SAT model",
    )
    parser.add_argument(
        "--ordered-chain-cuts",
        action="store_true",
        help=(
            "lazily cut chains of line-cells whose pairwise center-distance "
            "requirements cannot fit in their forced x/y order"
        ),
    )
    parser.add_argument(
        "--ordered-chain-axis",
        choices=["x", "y", "both"],
        default="both",
        help="axis directions checked by --ordered-chain-cuts",
    )
    parser.add_argument(
        "--max-ordered-chain-violations-per-iteration",
        type=int,
        default=16,
        help="maximum ordered-chain violations extracted from one SAT model",
    )
    parser.add_argument(
        "--ordered-chain-tolerance",
        type=float,
        default=0.0,
        help=(
            "extra real-coordinate slack required before an ordered-chain "
            "violation is cut"
        ),
    )
    parser.add_argument(
        "--side-chain-cuts",
        action="store_true",
        help=(
            "lazily cut vertically ordered left/right edge-strip side chains "
            "using certified alternating-chain thresholds and elementary "
            "center-distance gaps"
        ),
    )
    parser.add_argument(
        "--max-side-chain-violations-per-iteration",
        type=int,
        default=16,
        help="maximum side-chain violations extracted from one SAT model",
    )
    parser.add_argument(
        "--side-chain-tolerance",
        type=float,
        default=0.0,
        help=(
            "extra real-coordinate slack required before a side-chain "
            "violation is cut"
        ),
    )
    parser.add_argument(
        "--center-search",
        action=argparse.BooleanOptionalAction,
        default=False,
        help=(
            "run a diagnostic numerical search for centers at mutual distance "
            "at least 1 inside a surviving SAT model's line boxes"
        ),
    )
    parser.add_argument(
        "--center-search-starts",
        type=int,
        default=4,
        help="number of deterministic starts for --center-search",
    )
    parser.add_argument(
        "--center-search-maxiter",
        type=int,
        default=1000,
        help="SLSQP iteration budget per start for --center-search",
    )
    parser.add_argument(
        "--center-search-tolerance",
        type=float,
        default=1e-9,
        help="negative distance-squared margin tolerated by --center-search",
    )
    parser.add_argument(
        "--square-search",
        action=argparse.BooleanOptionalAction,
        default=False,
        help=(
            "run a diagnostic local search for rotated unit-square orientations "
            "inside a surviving SAT model's line boxes"
        ),
    )
    parser.add_argument(
        "--square-search-starts",
        type=int,
        default=8,
        help="number of deterministic starts for --square-search",
    )
    parser.add_argument(
        "--square-search-maxiter",
        type=int,
        default=1000,
        help="SLSQP iteration budget per start for --square-search",
    )
    parser.add_argument(
        "--square-search-tolerance",
        type=float,
        default=1e-8,
        help="maximum separating-axis overlap tolerated by --square-search",
    )
    parser.add_argument(
        "--search-on-limit",
        action="store_true",
        help=(
            "when the CEGAR loop hits --max-iterations, still run any enabled "
            "diagnostic center/square search on the last SAT model"
        ),
    )
    parser.add_argument(
        "--center-interval-cuts",
        action="store_true",
        help=(
            "when no cheaper CEGAR violation remains, soundly cut a surviving "
            "line-box assignment if interval branching proves its centers "
            "cannot be mutually distance 1 apart"
        ),
    )
    parser.add_argument(
        "--center-interval-resolution-depth",
        type=int,
        default=10,
        help="dyadic refinement depth for --center-interval-cuts",
    )
    parser.add_argument(
        "--center-interval-max-nodes",
        type=int,
        default=50_000,
        help="branch-and-bound node budget for --center-interval-cuts",
    )
    parser.add_argument(
        "--center-interval-period",
        type=int,
        default=0,
        help=(
            "if positive, run --center-interval-cuts every N CEGAR iterations "
            "even when cheaper cuts are also available"
        ),
    )
    parser.add_argument(
        "--corner-sat-cuts",
        action=argparse.BooleanOptionalAction,
        default=False,
        help=(
            "when no cheaper CEGAR violation remains, run a privileged-corner "
            "SAT over-approximation for the current line boxes and cut the "
            "assignment if that abstraction is UNSAT"
        ),
    )
    parser.add_argument(
        "--corner-grid",
        default="0",
        help=(
            "corner-cell grid size for --corner-sat-cuts; zero chooses the "
            "larger of the current center-cell width and --corner-grid-floor"
        ),
    )
    parser.add_argument(
        "--corner-grid-floor",
        type=float,
        default=0.05,
        help="minimum auto corner-cell grid size used when --corner-grid is zero",
    )
    parser.add_argument(
        "--corner-center-subdivisions",
        type=int,
        default=1,
        help="subdivide each center line box per axis before corner SAT",
    )
    parser.add_argument(
        "--corner-sat-max-corner-cells-per-center",
        type=int,
        default=5_000,
        help="maximum privileged-corner options generated for one center",
    )
    parser.add_argument(
        "--corner-sat-max-pair-checks",
        type=int,
        default=5_000_000,
        help="maximum corner-option pair checks in one lazy corner SAT check",
    )
    parser.add_argument(
        "--corner-sat-minimize",
        action=argparse.BooleanOptionalAction,
        default=True,
        help="greedily minimize UNSAT corner-SAT subsets before adding no-goods",
    )
    parser.add_argument(
        "--corner-local-search-starts",
        type=int,
        default=2,
        help="diagnostic local-search starts for SAT corner assignments",
    )
    parser.add_argument(
        "--corner-local-search-tolerance",
        type=float,
        default=1e-9,
        help="diagnostic local-search overlap tolerance for SAT corner assignments",
    )
    parser.add_argument(
        "--orientation-cell-cuts",
        action=argparse.BooleanOptionalAction,
        default=False,
        help=(
            "when no cheaper CEGAR violation remains, call the Rust interval "
            "checker and cut a surviving line-box assignment if it cannot "
            "realize actual rotated unit-square orientations"
        ),
    )
    parser.add_argument(
        "--orientation-cell-cut-mode",
        choices=["exact", "expanded", "expanded-batch", "expanded-neighborhood"],
        default="exact",
        help=(
            "exact cuts only the current orientation-infeasible line boxes; "
            "expanded greedily enlarges those boxes while the Rust checker "
            "still proves orientation infeasibility; expanded-batch also adds "
            "every certified speculative enlargement found during that "
            "expansion budget; expanded-neighborhood instead spends the "
            "budget only on one-step neighboring enlargements"
        ),
    )
    parser.add_argument(
        "--orientation-checker",
        type=Path,
        default=Path("target/release/check-cell-packing"),
        help="path to the check-cell-packing binary used by --orientation-cell-cuts",
    )
    parser.add_argument(
        "--orientation-cell-max-nodes",
        type=int,
        default=500_000,
        help="node budget for each --orientation-cell-cuts interval check",
    )
    parser.add_argument(
        "--orientation-cell-max-depth",
        type=int,
        default=80,
        help="branch depth limit for each --orientation-cell-cuts interval check",
    )
    parser.add_argument(
        "--orientation-cell-timeout-seconds",
        type=float,
        default=10.0,
        help=(
            "wall-clock timeout for each primary Rust orientation check; "
            "zero disables the timeout"
        ),
    )
    parser.add_argument(
        "--orientation-cell-period",
        type=int,
        default=0,
        help=(
            "if positive, run --orientation-cell-cuts every N CEGAR iterations "
            "even when cheaper cuts are also available"
        ),
    )
    parser.add_argument(
        "--orientation-cell-minimize",
        action=argparse.BooleanOptionalAction,
        default=False,
        help=(
            "after an exact orientation-cell infeasibility, try to certify a "
            "smaller subset of the same localized boxes and learn that broader "
            "sound no-good"
        ),
    )
    parser.add_argument(
        "--orientation-cell-minimize-mode",
        choices=["first", "batch"],
        default="first",
        help=(
            "first learns the first certified smaller subset; batch learns all "
            "certified subsets at the first subset size where any are found"
        ),
    )
    parser.add_argument(
        "--orientation-cell-minimize-min-size",
        type=int,
        default=3,
        help="smallest square subset size tried by --orientation-cell-minimize",
    )
    parser.add_argument(
        "--orientation-cell-minimize-max-size",
        type=int,
        default=0,
        help=(
            "largest square subset size tried by --orientation-cell-minimize; "
            "zero means one less than the full checked set"
        ),
    )
    parser.add_argument(
        "--orientation-cell-max-minimization-checks",
        type=int,
        default=32,
        help="maximum Rust checker calls used to minimize one orientation-cell cut",
    )
    parser.add_argument(
        "--orientation-cell-minimization-timeout-seconds",
        type=float,
        default=2.0,
        help=(
            "wall-clock timeout for each speculative minimized-orientation "
            "subset check; zero disables the timeout"
        ),
    )
    parser.add_argument(
        "--orientation-cell-expansion-timeout-seconds",
        type=float,
        default=0.5,
        help=(
            "wall-clock timeout for each speculative expanded-orientation "
            "candidate check; zero disables the timeout"
        ),
    )
    parser.add_argument(
        "--orientation-cell-position-branch-weight",
        type=float,
        default=10.0,
        help=(
            "relative priority for splitting center coordinates rather than "
            "angles in --orientation-cell-cuts"
        ),
    )
    parser.add_argument(
        "--orientation-cell-max-expansion-checks",
        type=int,
        default=100,
        help=(
            "maximum Rust checker calls used to greedily expand one "
            "orientation-cell cut"
        ),
    )
    parser.add_argument("--max-rectangle-checks", type=int, default=2_000_000)
    parser.add_argument(
        "--initial-rectangle-checks",
        type=int,
        default=0,
        help=(
            "if positive, start capped rectangle scans at this many candidate "
            "checks and grow them during CEGAR up to --max-rectangle-checks"
        ),
    )
    parser.add_argument(
        "--rectangle-check-growth-interval",
        type=int,
        default=0,
        help=(
            "number of CEGAR iterations between adaptive rectangle-check "
            "budget increases; zero disables adaptive growth"
        ),
    )
    parser.add_argument(
        "--rectangle-check-growth-factor",
        type=int,
        default=2,
        help="integer multiplier for adaptive rectangle-check budget growth",
    )
    parser.add_argument("--max-violations-per-iteration", type=int, default=8)
    parser.add_argument(
        "--rectangle-violation-selection",
        choices=["best", "first"],
        default="best",
        help=(
            "best scans all candidate rectangles and cuts the strongest "
            "maximal violations; first stops after the first violated "
            "rectangles found, which is still sound but may add weaker cuts"
        ),
    )
    parser.add_argument(
        "--rectangle-check-order",
        choices=["lex", "balanced"],
        default="lex",
        help=(
            "order used for capped rectangle scans; lex preserves the nested "
            "boundary loop, balanced prioritizes x/y intervals containing "
            "many current boxes and interleaves their cross-product by rank"
        ),
    )
    parser.add_argument(
        "--projection-strip-rectangle-bounds",
        action="store_true",
        help=(
            "also treat narrow rectangle projection bounds from mutual center "
            "distance as rectangle upper bounds during CEGAR scans"
        ),
    )
    parser.add_argument(
        "--rectangle-cut-mode",
        choices=[
            "exact",
            "ordered-exact",
            "window-exact",
            "current",
            "ordered-current",
            "promoted-cardinality",
            "strip-cardinality",
            "cardinality",
        ],
        default="exact",
        help=(
            "exact adds no-auxiliary no-good clauses for violated "
            "upper+1-square subsets; ordered-exact strengthens those subset "
            "no-goods using the global x ordering; window-exact cuts only "
            "x-order-contiguous upper+1-square windows from the current "
            "overloaded set; current adds one no-good for the whole currently "
            "overloaded square set; ordered-current uses the global x order "
            "to shorten that current overloaded-set no-good; "
            "promoted-cardinality adds budgeted cardinality cuts for violated "
            "rectangles; "
            "strip-cardinality uses full at-most constraints only for "
            "full-width/full-height strips; cardinality adds full at-most "
            "rectangle constraints with auxiliary variables"
        ),
    )
    parser.add_argument(
        "--max-exact-rectangle-clauses-per-rule",
        type=int,
        default=128,
        help=(
            "maximum exact no-good clauses generated from one violated "
            "rectangle rule in one CEGAR iteration; remaining combinations "
            "are deferred to later iterations. Negative means no per-rule limit"
        ),
    )
    parser.add_argument(
        "--promote-truncated-rectangle-cardinality",
        action="store_true",
        help=(
            "when an exact rectangle no-good rule hits its per-rule clause "
            "cap, also add a full cardinality cut for that rectangle, subject "
            "to the promotion budget"
        ),
    )
    parser.add_argument(
        "--max-cardinality-promotions-per-iteration",
        type=int,
        default=4,
        help=(
            "maximum truncated exact rectangle rules promoted to cardinality "
            "cuts per CEGAR iteration; negative means no limit"
        ),
    )
    parser.add_argument(
        "--cardinality-encoding",
        choices=sorted(CARDINALITY_ENCODINGS),
        default="seqcounter",
        help="PySAT cardinality encoding used for promoted/upfront/cardinality cuts",
    )
    parser.add_argument(
        "--exact-rectangle-subset-order",
        choices=["lex", "window"],
        default="lex",
        help=(
            "order used when exact rectangle no-good generation is capped; "
            "window prioritizes x-order-contiguous subsets before lexicographic "
            "combination order"
        ),
    )
    parser.add_argument(
        "--extra-x-line",
        action="append",
        default=[],
        help="extra vertical line coordinate; may be repeated or comma-separated",
    )
    parser.add_argument(
        "--extra-y-line",
        action="append",
        default=[],
        help="extra horizontal line coordinate; may be repeated or comma-separated",
    )
    parser.add_argument(
        "--extra-lines-from-result",
        type=Path,
        action="append",
        default=[],
        help=(
            "reuse the x_lines and y_lines from a previous line-SAT JSON result; "
            "useful for replaying a refined abstraction with stronger terminal "
            "checks"
        ),
    )
    parser.add_argument("--report-violations", type=int, default=5)
    parser.add_argument("--report-order-bounds", type=int, default=20)
    parser.add_argument(
        "--refinement-suggestions",
        type=int,
        default=12,
        help=(
            "number of diagnostic line-refinement suggestions to report in "
            "SAT/iteration-limit results; these are not added automatically"
        ),
    )
    parser.add_argument(
        "--refinement-suggestion-source",
        choices=["last", "history"],
        default="last",
        help=(
            "last reports suggestions from the final CEGAR model; history "
            "aggregates suggestions across all CEGAR models seen in the run"
        ),
    )
    parser.add_argument(
        "--line-refinement-passes",
        type=int,
        default=0,
        help=(
            "rerun this workbench with newly suggested x/y split lines after "
            "a surviving abstraction; each pass remains a sound refinement of "
            "the same center-side SAT abstraction"
        ),
    )
    parser.add_argument(
        "--refinement-lines-per-pass",
        type=int,
        default=4,
        help="maximum suggested split lines added before each refinement rerun",
    )
    parser.add_argument(
        "--refinement-line-selection",
        choices=["score", "balanced", "search", "overlap", "overlap-balanced"],
        default="score",
        help=(
            "how --line-refinement-passes selects from reported suggestions: "
            "score keeps the existing score order, balanced alternates axes, "
            "search prioritizes square-search-derived lines, and overlap modes "
            "prioritize worst-overlap square-search lines"
        ),
    )
    parser.add_argument("--report-boxes", action="store_true")
    parser.add_argument("--verbose", action="store_true")
    parser.add_argument("--out", type=Path)
    return parser


def main() -> None:
    parser = build_parser()
    args = parser.parse_args()
    if args.line_refinement_passes < 0:
        raise SystemExit("--line-refinement-passes must be nonnegative")
    if args.refinement_lines_per_pass < 0:
        raise SystemExit("--refinement-lines-per-pass must be nonnegative")
    result = solve_with_line_refinement(args)
    print(
        "{status}: lines={x_lines}x{y_lines}, cells={cells}, vars={vars}, "
        "initial_clauses={initial}, pairwise={pairwise}, iterations={iterations}, "
        "pairwise_cuts={pairwise_cuts}, rectangle_rules={rules}, "
        "triple_cuts={triple_cuts}, squeeze_cuts={squeeze_cuts}, "
        "rotated_cuts={rotated_cuts}, chain_cuts={chain_cuts}, "
        "side_chain_cuts={side_chain_cuts}, "
        "center_cuts={center_cuts}, corner_cuts={corner_cuts}, "
        "orientation_cuts={orientation_cuts}, "
        "rectangle_cuts={cuts}, "
        "elapsed={elapsed:.3f}s".format(
            status=result["status"],
            x_lines=result.get("x_line_count", "-"),
            y_lines=result.get("y_line_count", "-"),
            cells=result.get("abstract_cell_count", "-"),
            vars=result.get("variables", "-"),
            initial=result.get("initial_clauses", 0),
            pairwise=result.get("pairwise_clauses", 0),
            iterations=result.get("cegar_iterations", 0),
            pairwise_cuts=result.get("lazy_pairwise_cuts", 0),
            triple_cuts=result.get("lazy_triple_area_cuts", 0),
            squeeze_cuts=result.get("lazy_distance_squeeze_cuts", 0),
            rotated_cuts=result.get("lazy_rotated_projection_cuts", 0),
            chain_cuts=result.get("lazy_ordered_chain_cuts", 0),
            side_chain_cuts=result.get("lazy_side_chain_cuts", 0),
            center_cuts=result.get("lazy_center_interval_cuts", 0),
            corner_cuts=result.get("lazy_corner_sat_cuts", 0),
            orientation_cuts=result.get("lazy_orientation_cell_cuts", 0),
            rules=result.get("lazy_rectangle_rules", 0),
            cuts=result.get("lazy_rectangle_cuts", 0),
            elapsed=float(result["elapsed_seconds"]),
        )
    )
    suggestions = result.get("refinement_suggestions")
    if suggestions and args.verbose:
        print("refinement suggestions:")
        for suggestion in suggestions:
            flag = "--extra-x-line" if suggestion["axis"] == "x" else "--extra-y-line"
            print(
                "  {flag} {coordinate}  score={score} reasons={reasons} squares={squares}".format(
                    flag=flag,
                    coordinate=suggestion["coordinate"],
                    score=suggestion["score"],
                    reasons=",".join(suggestion["reasons"]),
                    squares=",".join(str(square) for square in suggestion["squares"]),
                )
            )
    center_search_result = result.get("center_search_result")
    if isinstance(center_search_result, dict):
        print(
            "center search: {status}, starts={starts}, min_margin={margin}".format(
                status=center_search_result.get("status"),
                starts=center_search_result.get("starts"),
                margin=center_search_result.get("min_margin"),
            )
        )
    square_search_result = result.get("square_search_result")
    if isinstance(square_search_result, dict):
        print(
            "square search: {status}, starts={starts}, max_overlap={overlap}".format(
                status=square_search_result.get("status"),
                starts=square_search_result.get("starts"),
                overlap=square_search_result.get("max_overlap"),
            )
        )
    center_interval_check = result.get("last_center_interval_check")
    if isinstance(center_interval_check, dict):
        print(
            "center interval: {status}, nodes={nodes}, depth={depth}".format(
                status=center_interval_check.get("status"),
                nodes=center_interval_check.get("nodes"),
                depth=center_interval_check.get("resolution_depth"),
            )
        )
    corner_sat_check = result.get("last_corner_sat_check")
    if isinstance(corner_sat_check, dict):
        print(
            "corner SAT: {status}, vars={variables}, pair_checks={pair_checks}, "
            "grid={grid}".format(
                status=corner_sat_check.get("status"),
                variables=corner_sat_check.get("variables"),
                pair_checks=corner_sat_check.get("pair_checks"),
                grid=corner_sat_check.get("corner_grid"),
            )
        )
    orientation_cell_check = result.get("last_orientation_cell_check")
    if isinstance(orientation_cell_check, dict):
        print(
            "orientation cell: {status}, nodes={nodes}, max_nodes={max_nodes}".format(
                status=orientation_cell_check.get("status"),
                nodes=orientation_cell_check.get("nodes"),
                max_nodes=orientation_cell_check.get("max_nodes"),
            )
        )
    if args.out is not None:
        write_result(args.out, result)
        print(f"wrote {args.out}")


if __name__ == "__main__":
    main()
