#!/usr/bin/env python3
"""Targeted SAT workbench for square-packing impossibility experiments.

This is not part of the general atlas update.  It builds a finite abstraction
for one rectangle and one target cardinality:

* one Boolean variable for each grid cell;
* exactly N occupied cells;
* pairwise clauses for cell pairs whose farthest possible centers are still
  less than one unit apart;
* optional edge-strip constraints when the atlas proves a smaller rectangle
  cannot already contain N centers;
* lazy cuts from atlas upper bounds on bounding boxes of selected cells.
* optional lazy cuts from atlas upper bounds on rotated bounding boxes of
  selected cells, using primitive integer directions and conservative rounding.
* lazy cuts from the three-square center-area obstruction applied to triples of
  selected cells.
* lazy distance-squeeze cuts when two distance-from-one-cell requirements force
  incompatible coordinate bounds on a selected triple.
* optional interval branch-and-bound cuts when a full selected SAT model cannot
  contain any mutually unit-separated center choices.

UNSAT is a rigorous obstruction relative to the trusted atlas bounds and the
solver result.  With ``--proof-dir`` it can also emit the final CNF together
with a JSONL clause-provenance trace, and ``--cadical-proof`` can run a
standalone CaDiCaL proof pass on that final CNF.
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
import math
import re
import shutil
import subprocess
import sys
import tempfile
import time
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
from typing import Callable, Iterable, Sequence

try:
    from pysat.card import CardEnc, EncType
    from pysat.formula import IDPool
    from pysat.solvers import Solver
except ImportError as error:  # pragma: no cover - exercised only before setup.
    raise SystemExit(
        "PySAT is not installed. Run 'make python-env' after the dependency "
        "change, or install the project dependencies with uv."
    ) from error


ATLAS_SCALE = 100


def run_with_progress(
    command: list[str],
    *,
    progress: Callable[[], None] | None = None,
) -> subprocess.CompletedProcess[str]:
    if progress is None:
        return subprocess.run(
            command,
            check=False,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )

    process = subprocess.Popen(
        command,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )
    while True:
        try:
            output, _ = process.communicate(timeout=0.5)
            return subprocess.CompletedProcess(
                command,
                process.returncode,
                output,
                None,
            )
        except subprocess.TimeoutExpired:
            progress()


@dataclass(frozen=True)
class Cell:
    ix: int
    iy: int
    left: int
    right: int
    bottom: int
    top: int


@dataclass(frozen=True)
class ScaledBox:
    x_low: int
    x_high: int
    y_low: int
    y_high: int


@dataclass(frozen=True)
class Violation:
    subset: tuple[int, ...]
    width_index: int
    height_index: int
    upper: int
    overage: int


@dataclass(frozen=True)
class RotatedBoxViolation:
    subset: tuple[int, ...]
    direction: tuple[int, int]
    axis_min: int
    axis_max: int
    perp_min: int
    perp_max: int
    width_index: int
    height_index: int
    upper: int
    overage: int


@dataclass(frozen=True)
class TripleAreaViolation:
    subset: tuple[int, int, int]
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
    subset: tuple[int, int, int]
    pivot: int
    axis: str
    lower: SqrtBound
    upper: SqrtBound


@dataclass(frozen=True)
class OrderedChainViolation:
    subset: tuple[int, ...]
    required_span: float
    available_span: float
    excess: float


@dataclass(frozen=True)
class CenterIntervalCheck:
    status: str
    nodes: int
    resolution_depth: int
    max_nodes: int


@dataclass(frozen=True)
class CenterSearchResult:
    status: str
    starts: int
    min_margin: float | None
    message: str
    centers: tuple[tuple[float, float], ...] | None = None


@dataclass(frozen=True)
class OrientationCellCheck:
    status: str
    nodes: int | None
    max_nodes: int
    max_depth: int
    checker: str
    output: str


@dataclass(frozen=True)
class CornerCell:
    ix: int
    iy: int
    x_low: float
    x_high: float
    y_low: float
    y_high: float


@dataclass(frozen=True)
class CornerAssignment:
    center_var: int
    center_cell: Cell
    center_denominator: int
    corner_cell: CornerCell


@dataclass(frozen=True)
class CornerSatCheck:
    status: str
    center_subset: tuple[int, ...]
    minimized_subset: tuple[int, ...]
    corner_grid: float
    center_subdivisions: int
    variables: int
    exactly_clauses: int
    incompatibility_clauses: int
    pair_checks: int
    elapsed_seconds: float
    assignment: tuple[CornerAssignment, ...] = ()
    local_search: dict[str, object] | None = None
    message: str = ""


class NullClauseGroup:
    def __enter__(self) -> None:
        return None

    def __exit__(self, exc_type: object, exc: object, traceback: object) -> None:
        return None


class ClauseGroup:
    def __init__(
        self,
        recorder: "ProofRecorder",
        kind: str,
        payload: dict[str, object] | None,
    ) -> None:
        self.recorder = recorder
        self.kind = kind
        self.payload = payload

    def __enter__(self) -> int:
        return self.recorder.begin_group(self.kind, self.payload)

    def __exit__(self, exc_type: object, exc: object, traceback: object) -> None:
        self.recorder.end_group()
        return None


class ProofRecorder:
    def __init__(self, proof_dir: Path) -> None:
        self.proof_dir = proof_dir
        self.proof_dir.mkdir(parents=True, exist_ok=True)
        self.body_path = self.proof_dir / "final.cnf.body"
        self.cnf_path = self.proof_dir / "final.cnf"
        self.clause_trace_path = self.proof_dir / "clauses.jsonl"
        self.events_path = self.proof_dir / "events.jsonl"
        self.cells_path = self.proof_dir / "cells.json"
        self.summary_path = self.proof_dir / "summary.json"
        self.body_file = self.body_path.open("w")
        self.clause_trace_file = self.clause_trace_path.open("w")
        self.events_file = self.events_path.open("w")
        self.clause_count = 0
        self.max_var = 0
        self.group_count = 0
        self.group_stack: list[dict[str, object]] = []
        self.iteration = 0
        self.finalized = False

    def write_jsonl(self, file: object, payload: dict[str, object]) -> None:
        json.dump(payload, file, sort_keys=True)
        file.write("\n")

    def event(self, kind: str, payload: dict[str, object] | None = None) -> None:
        self.write_jsonl(
            self.events_file,
            {
                "event": kind,
                "iteration": self.iteration,
                "payload": payload or {},
            },
        )

    def write_problem(
        self,
        *,
        a: str,
        b: str,
        n: int,
        grid: str,
        denominator: int,
        cells: list[Cell],
        columns: int,
        rows: int,
    ) -> None:
        with self.cells_path.open("w") as file:
            json.dump(
                {
                    "a": a,
                    "b": b,
                    "n": n,
                    "grid": grid,
                    "denominator": denominator,
                    "columns": columns,
                    "rows": rows,
                    "cells": [
                        {
                            "var": index,
                            "ix": cell.ix,
                            "iy": cell.iy,
                            "x_interval": [
                                str(Fraction(cell.left, denominator)),
                                str(Fraction(cell.right, denominator)),
                            ],
                            "y_interval": [
                                str(Fraction(cell.bottom, denominator)),
                                str(Fraction(cell.top, denominator)),
                            ],
                        }
                        for index, cell in enumerate(cells, start=1)
                    ],
                },
                file,
                indent=2,
                sort_keys=True,
            )
            file.write("\n")

    def begin_group(
        self, kind: str, payload: dict[str, object] | None = None
    ) -> int:
        self.group_count += 1
        group = {
            "id": self.group_count,
            "kind": kind,
            "iteration": self.iteration,
            "start_clause_count": self.clause_count,
        }
        self.group_stack.append(group)
        self.event(
            "clause_group",
            {
                "id": self.group_count,
                "kind": kind,
                **(payload or {}),
            },
        )
        return self.group_count

    def end_group(self) -> None:
        group = self.group_stack.pop()
        start_clause_count = int(group["start_clause_count"])
        self.event(
            "clause_group_end",
            {
                "id": group["id"],
                "kind": group["kind"],
                "clauses": self.clause_count - start_clause_count,
                "first_clause_id": (
                    start_clause_count + 1
                    if self.clause_count > start_clause_count
                    else None
                ),
                "last_clause_id": (
                    self.clause_count
                    if self.clause_count > start_clause_count
                    else None
                ),
            },
        )

    def add_clause(self, clause: Sequence[int]) -> None:
        self.clause_count += 1
        if clause:
            self.max_var = max(self.max_var, max(abs(literal) for literal in clause))
        self.body_file.write(" ".join(str(literal) for literal in clause))
        self.body_file.write(" 0\n")
        group = self.group_stack[-1] if self.group_stack else None
        self.write_jsonl(
            self.clause_trace_file,
            {
                "id": self.clause_count,
                "iteration": self.iteration,
                "group": group["id"] if group is not None else None,
                "kind": group["kind"] if group is not None else "unclassified",
                "literals": list(clause),
            },
        )

    def start_iteration(self, iteration: int) -> None:
        self.iteration = iteration
        self.event("iteration_start", {"iteration": iteration})

    def finalize(self, result: dict[str, object]) -> dict[str, object]:
        summary = {
            "proof_kind": "sat_cegar_proof_trace_v1",
            "proof_dir": str(self.proof_dir),
            "cnf": str(self.cnf_path),
            "clauses_jsonl": str(self.clause_trace_path),
            "events_jsonl": str(self.events_path),
            "cells_json": str(self.cells_path),
            "summary_json": str(self.summary_path),
            "clause_count": self.clause_count,
            "max_var": self.max_var,
            "group_count": self.group_count,
            "result_status": result.get("status"),
            "target_upper_bound": result.get("target_upper_bound"),
        }
        if self.finalized:
            return summary

        self.body_file.close()
        self.clause_trace_file.close()
        self.events_file.close()
        with self.cnf_path.open("w") as cnf_file:
            cnf_file.write(f"p cnf {self.max_var} {self.clause_count}\n")
            with self.body_path.open() as body_file:
                shutil.copyfileobj(body_file, cnf_file)
        with self.summary_path.open("w") as file:
            json.dump(summary, file, indent=2, sort_keys=True)
            file.write("\n")
        self.finalized = True
        return summary


class RecordingSolver:
    def __init__(self, solver: Solver, recorder: ProofRecorder) -> None:
        self.solver = solver
        self.recorder = recorder

    def add_clause(self, clause: Sequence[int]) -> object:
        result = self.solver.add_clause(clause)
        self.recorder.add_clause(clause)
        return result

    def clause_group(
        self, kind: str, payload: dict[str, object] | None = None
    ) -> ClauseGroup:
        return ClauseGroup(self.recorder, kind, payload)

    def __getattr__(self, name: str) -> object:
        return getattr(self.solver, name)


def clause_group(
    solver: object, kind: str, payload: dict[str, object] | None = None
) -> object:
    method = getattr(solver, "clause_group", None)
    if method is None:
        return NullClauseGroup()
    return method(kind, payload)


@dataclass(frozen=True)
class Atlas:
    upper: dict[tuple[int, int], int]
    max_a_index: int
    max_b_index: int

    def upper_bound(self, a_index: int, b_index: int) -> int | None:
        return self.upper.get((a_index, b_index))


def parse_fraction(text: str, name: str) -> Fraction:
    try:
        value = Fraction(text)
    except ValueError as error:
        raise SystemExit(f"{name} must be a decimal or rational number: {text}") from error
    if value < 0:
        raise SystemExit(f"{name} must be nonnegative")
    return value


def parse_fraction_pair(text: str, name: str) -> tuple[Fraction, Fraction]:
    separator = "," if "," in text else "x"
    parts = text.split(separator)
    if len(parts) != 2:
        raise SystemExit(f"{name} must be formatted as a,b or axb")
    return (
        parse_fraction(parts[0].strip(), name),
        parse_fraction(parts[1].strip(), name),
    )


def ceil_div(numerator: int, denominator: int) -> int:
    return -(-numerator // denominator)


def lcm(values: Iterable[int]) -> int:
    result = 1
    for value in values:
        result = result * value // math.gcd(result, value)
    return result


def fraction_to_units(value: Fraction, denominator: int) -> int:
    numerator = value.numerator * (denominator // value.denominator)
    assert Fraction(numerator, denominator) == value
    return numerator


def atlas_index(width_units: int, unit_denominator: int) -> int:
    return ceil_div(width_units * ATLAS_SCALE, unit_denominator)


def read_atlas(path: Path) -> Atlas:
    upper: dict[tuple[int, int], int] = {}
    max_a_index = 0
    max_b_index = 0
    with path.open(newline="") as file:
        reader = csv.DictReader(file)
        for row in reader:
            a_index = int(row["a_index"])
            b_index = int(row["b_index"])
            max_a_index = max(max_a_index, a_index)
            max_b_index = max(max_b_index, b_index)
            upper[(a_index, b_index)] = int(row["upper"])
    return Atlas(upper=upper, max_a_index=max_a_index, max_b_index=max_b_index)


def file_sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as file:
        for chunk in iter(lambda: file.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def build_cells(a_units: int, b_units: int, grid_units: int) -> tuple[list[Cell], int, int]:
    if grid_units <= 0:
        raise SystemExit("--grid must be positive")
    columns = max(1, ceil_div(a_units, grid_units))
    rows = max(1, ceil_div(b_units, grid_units))
    cells: list[Cell] = []
    for iy in range(rows):
        bottom = iy * grid_units
        top = min((iy + 1) * grid_units, b_units)
        for ix in range(columns):
            left = ix * grid_units
            right = min((ix + 1) * grid_units, a_units)
            cells.append(Cell(ix=ix, iy=iy, left=left, right=right, bottom=bottom, top=top))
    return cells, columns, rows


def var_for(ix: int, iy: int, columns: int) -> int:
    return iy * columns + ix + 1


def cell_for_var(var: int, cells: list[Cell]) -> Cell:
    return cells[var - 1]


def interval_max_distance(
    left_a: int, right_a: int, left_b: int, right_b: int
) -> int:
    return max(abs(right_b - left_a), abs(right_a - left_b))


def interval_min_distance(
    left_a: int, right_a: int, left_b: int, right_b: int
) -> int:
    if right_a < left_b:
        return left_b - right_a
    if right_b < left_a:
        return left_a - right_b
    return 0


def cell_pair_incompatible(first: Cell, second: Cell, denominator: int) -> bool:
    dx = interval_max_distance(first.left, first.right, second.left, second.right)
    dy = interval_max_distance(first.bottom, first.top, second.bottom, second.top)
    return dx * dx + dy * dy < denominator * denominator


def cell_corners(cell: Cell) -> tuple[tuple[int, int], ...]:
    return (
        (cell.left, cell.bottom),
        (cell.left, cell.top),
        (cell.right, cell.bottom),
        (cell.right, cell.top),
    )


def max_pair_distance_squared_units(first: Cell, second: Cell) -> int:
    dx = interval_max_distance(first.left, first.right, second.left, second.right)
    dy = interval_max_distance(first.bottom, first.top, second.bottom, second.top)
    return dx * dx + dy * dy


def box_max_pair_distance_squared(first: ScaledBox, second: ScaledBox) -> int:
    dx = interval_max_distance(first.x_low, first.x_high, second.x_low, second.x_high)
    dy = interval_max_distance(first.y_low, first.y_high, second.y_low, second.y_high)
    return dx * dx + dy * dy


def box_min_pair_distance_squared(first: ScaledBox, second: ScaledBox) -> int:
    dx = interval_min_distance(first.x_low, first.x_high, second.x_low, second.x_high)
    dy = interval_min_distance(first.y_low, first.y_high, second.y_low, second.y_high)
    return dx * dx + dy * dy


def max_triangle_double_area_units(first: Cell, second: Cell, third: Cell) -> int:
    # The doubled triangle area is multilinear in the three points.  Maximizing
    # its absolute value over a product of rectangles is therefore attained at
    # rectangle corners, by fixing all but one point at a time.
    best = 0
    for ax, ay in cell_corners(first):
        for bx, by in cell_corners(second):
            for cx, cy in cell_corners(third):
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


def add_exactly_n(solver: Solver, vpool: IDPool, variables: list[int], n: int) -> int:
    cnf = CardEnc.equals(lits=variables, bound=n, encoding=EncType.seqcounter, vpool=vpool)
    for clause in cnf.clauses:
        solver.add_clause(clause)
    return len(cnf.clauses)


def add_pairwise_clauses(
    solver: Solver,
    cells: list[Cell],
    columns: int,
    rows: int,
    denominator: int,
    max_pair_clauses: int,
) -> int:
    clauses = 0
    threshold_squared = denominator * denominator
    for iy1 in range(rows):
        for ix1 in range(columns):
            first_var = var_for(ix1, iy1, columns)
            first = cells[first_var - 1]
            for iy2 in range(iy1, rows):
                sample = cells[var_for(ix1, iy2, columns) - 1]
                dy = interval_max_distance(first.bottom, first.top, sample.bottom, sample.top)
                if dy * dy >= threshold_squared:
                    break
                for ix2 in range(columns):
                    second_var = var_for(ix2, iy2, columns)
                    if second_var <= first_var:
                        continue
                    second = cells[second_var - 1]
                    if cell_pair_incompatible(first, second, denominator):
                        clauses += 1
                        if clauses > max_pair_clauses:
                            raise SystemExit(
                                "pairwise clause budget exceeded "
                                f"({max_pair_clauses}). Try a coarser --grid or raise "
                                "--max-pair-clauses for this targeted run."
                            )
                        solver.add_clause([-first_var, -second_var])
    return clauses


def add_edge_strip_constraints(
    solver: Solver,
    atlas: Atlas,
    n: int,
    a_units: int,
    b_units: int,
    grid_units: int,
    denominator: int,
    columns: int,
    rows: int,
) -> list[str]:
    added: list[str] = []

    def maybe_add(label: str, width_units: int, height_units: int, strip: list[int]) -> None:
        if not strip:
            return
        width_index = atlas_index(max(0, width_units), denominator)
        height_index = atlas_index(max(0, height_units), denominator)
        upper = atlas.upper_bound(width_index, height_index)
        if upper is not None and upper < n:
            solver.add_clause(strip)
            added.append(
                f"{label}: U({width_index},{height_index})={upper} < {n}"
            )

    if columns > 1:
        left_strip = [var_for(0, iy, columns) for iy in range(rows)]
        right_strip = [var_for(columns - 1, iy, columns) for iy in range(rows)]
        maybe_add("left", a_units - min(grid_units, a_units), b_units, left_strip)
        maybe_add("right", (columns - 1) * grid_units, b_units, right_strip)

    if rows > 1:
        bottom_strip = [var_for(ix, 0, columns) for ix in range(columns)]
        top_strip = [var_for(ix, rows - 1, columns) for ix in range(columns)]
        maybe_add("bottom", a_units, b_units - min(grid_units, b_units), bottom_strip)
        maybe_add("top", a_units, (rows - 1) * grid_units, top_strip)

    return added


def selected_variables(model: list[int], variable_count: int) -> list[int]:
    selected = sorted(literal for literal in model if 0 < literal <= variable_count)
    return selected


def subset_box(indices: tuple[int, ...], cells: list[Cell]) -> tuple[int, int, int, int, int, int]:
    chosen = [cell_for_var(index, cells) for index in indices]
    min_ix = min(cell.ix for cell in chosen)
    max_ix = max(cell.ix for cell in chosen)
    min_iy = min(cell.iy for cell in chosen)
    max_iy = max(cell.iy for cell in chosen)
    left = min(cell.left for cell in chosen)
    right = max(cell.right for cell in chosen)
    bottom = min(cell.bottom for cell in chosen)
    top = max(cell.top for cell in chosen)
    return min_ix, max_ix, min_iy, max_iy, right - left, top - bottom


def primitive_rotated_directions(max_component: int) -> list[tuple[int, int]]:
    directions: list[tuple[int, int]] = []
    for u in range(1, max_component + 1):
        for v in range(-u, u + 1):
            if v != 0 and math.gcd(u, abs(v)) == 1:
                directions.append((u, v))
    return directions


def projection_range(cell: Cell, u: int, v: int) -> tuple[int, int]:
    values = [u * x + v * y for x, y in cell_corners(cell)]
    return min(values), max(values)


def subset_projection_box(
    subset: tuple[int, ...],
    cells: list[Cell],
    direction: tuple[int, int],
) -> tuple[int, int, int, int]:
    u, v = direction
    axis_min = math.inf
    axis_max = -math.inf
    perp_min = math.inf
    perp_max = -math.inf
    for variable in subset:
        cell = cell_for_var(variable, cells)
        low, high = projection_range(cell, u, v)
        perp_low, perp_high = projection_range(cell, -v, u)
        axis_min = min(axis_min, low)
        axis_max = max(axis_max, high)
        perp_min = min(perp_min, perp_low)
        perp_max = max(perp_max, perp_high)
    return int(axis_min), int(axis_max), int(perp_min), int(perp_max)


def projection_atlas_index(numerator: int, norm_square: int, denominator: int) -> int:
    if numerator <= 0:
        return 0
    target = (ATLAS_SCALE * numerator) ** 2
    base = denominator * denominator * norm_square
    value = math.isqrt(target // base)
    while value * value * base < target:
        value += 1
    while value > 0 and (value - 1) * (value - 1) * base >= target:
        value -= 1
    return value


def find_rotated_box_violations(
    selected: list[int],
    cells: list[Cell],
    atlas: Atlas,
    denominator: int,
    direction_max: int,
) -> list[RotatedBoxViolation]:
    if direction_max <= 0:
        return []
    directions = primitive_rotated_directions(direction_max)
    violations: list[RotatedBoxViolation] = []
    for size in range(2, len(selected) + 1):
        for subset in combinations(selected, size):
            best: RotatedBoxViolation | None = None
            for direction in directions:
                u, v = direction
                axis_min, axis_max, perp_min, perp_max = subset_projection_box(
                    subset, cells, direction
                )
                norm_square = u * u + v * v
                width_index = projection_atlas_index(
                    axis_max - axis_min, norm_square, denominator
                )
                height_index = projection_atlas_index(
                    perp_max - perp_min, norm_square, denominator
                )
                upper = atlas.upper_bound(width_index, height_index)
                if upper is None or size <= upper:
                    continue
                violation = RotatedBoxViolation(
                    subset=subset,
                    direction=direction,
                    axis_min=axis_min,
                    axis_max=axis_max,
                    perp_min=perp_min,
                    perp_max=perp_max,
                    width_index=width_index,
                    height_index=height_index,
                    upper=upper,
                    overage=size - upper,
                )
                if best is None or (
                    violation.upper,
                    violation.width_index * violation.height_index,
                    violation.width_index + violation.height_index,
                ) < (
                    best.upper,
                    best.width_index * best.height_index,
                    best.width_index + best.height_index,
                ):
                    best = violation
            if best is not None:
                violations.append(best)

    minimal: list[RotatedBoxViolation] = []
    violation_sets = [(set(violation.subset), violation) for violation in violations]
    for subset_set, violation in violation_sets:
        if any(other_set < subset_set for other_set, _ in violation_sets):
            continue
        minimal.append(violation)
    return minimal


def find_violations(
    selected: list[int],
    cells: list[Cell],
    atlas: Atlas,
    denominator: int,
) -> list[Violation]:
    violations: list[Violation] = []
    for size in range(2, len(selected) + 1):
        for subset in combinations(selected, size):
            _, _, _, _, width, height = subset_box(subset, cells)
            width_index = atlas_index(width, denominator)
            height_index = atlas_index(height, denominator)
            upper = atlas.upper_bound(width_index, height_index)
            if upper is not None and size > upper:
                violations.append(
                    Violation(
                        subset=subset,
                        width_index=width_index,
                        height_index=height_index,
                        upper=upper,
                        overage=size - upper,
                    )
                )

    # Keep only inclusion-minimal violations for exact blocking.  This avoids
    # adding a large violated set when one of its smaller subsets is already
    # impossible by the same atlas data.
    minimal: list[Violation] = []
    violation_sets = [(set(violation.subset), violation) for violation in violations]
    for subset_set, violation in violation_sets:
        if any(
            other_set < subset_set
            for other_set, _ in violation_sets
        ):
            continue
        minimal.append(violation)
    return minimal


def add_violation_cuts(
    solver: Solver,
    vpool: IDPool,
    violations: list[Violation],
    cells: list[Cell],
    columns: int,
    cut_mode: str,
) -> int:
    added = 0
    seen_boxes: set[tuple[int, int, int, int, int]] = set()
    for violation in violations:
        min_ix, max_ix, min_iy, max_iy, _, _ = subset_box(violation.subset, cells)
        if cut_mode == "exact":
            solver.add_clause([-literal for literal in violation.subset])
            added += 1
            continue

        key = (min_ix, max_ix, min_iy, max_iy, violation.upper)
        if key in seen_boxes:
            continue
        seen_boxes.add(key)
        box_variables = [
            var_for(ix, iy, columns)
            for iy in range(min_iy, max_iy + 1)
            for ix in range(min_ix, max_ix + 1)
        ]
        cnf = CardEnc.atmost(
            lits=box_variables,
            bound=violation.upper,
            encoding=EncType.seqcounter,
            vpool=vpool,
        )
        for clause in cnf.clauses:
            solver.add_clause(clause)
        added += len(cnf.clauses)
    return added


def cell_inside_rotated_box(cell: Cell, violation: RotatedBoxViolation) -> bool:
    u, v = violation.direction
    low, high = projection_range(cell, u, v)
    perp_low, perp_high = projection_range(cell, -v, u)
    return (
        violation.axis_min <= low
        and high <= violation.axis_max
        and violation.perp_min <= perp_low
        and perp_high <= violation.perp_max
    )


def add_rotated_box_cuts(
    solver: Solver,
    vpool: IDPool,
    violations: list[RotatedBoxViolation],
    cells: list[Cell],
    cut_mode: str,
) -> int:
    added = 0
    seen_boxes: set[tuple[int, int, int, int, int, int, int, int]] = set()
    for violation in violations:
        if cut_mode == "exact":
            solver.add_clause([-literal for literal in violation.subset])
            added += 1
            continue

        key = (
            violation.direction[0],
            violation.direction[1],
            violation.axis_min,
            violation.axis_max,
            violation.perp_min,
            violation.perp_max,
            violation.upper,
            len(violation.subset),
        )
        if key in seen_boxes:
            continue
        seen_boxes.add(key)
        box_variables = [
            index
            for index, cell in enumerate(cells, start=1)
            if cell_inside_rotated_box(cell, violation)
        ]
        cnf = CardEnc.atmost(
            lits=box_variables,
            bound=violation.upper,
            encoding=EncType.seqcounter,
            vpool=vpool,
        )
        for clause in cnf.clauses:
            solver.add_clause(clause)
        added += len(cnf.clauses)
    return added


def find_triple_area_violations(
    selected: list[int],
    cells: list[Cell],
    denominator: int,
) -> list[TripleAreaViolation]:
    violations: list[TripleAreaViolation] = []
    sqrt_two_squared = 2 * denominator * denominator
    half_area_double_threshold = denominator * denominator
    for subset in combinations(selected, 3):
        first, second, third = (cell_for_var(index, cells) for index in subset)
        pair_distances = (
            max_pair_distance_squared_units(first, second),
            max_pair_distance_squared_units(first, third),
            max_pair_distance_squared_units(second, third),
        )
        if any(distance >= sqrt_two_squared for distance in pair_distances):
            continue

        max_double_area = max_triangle_double_area_units(first, second, third)
        if max_double_area >= half_area_double_threshold:
            continue

        violations.append(
            TripleAreaViolation(
                subset=(subset[0], subset[1], subset[2]),
                max_area_numerator=max_double_area,
                max_area_denominator=2 * denominator * denominator,
                max_pair_distance_squared=tuple(
                    Fraction(distance, denominator * denominator)
                    for distance in pair_distances
                ),
            )
        )
    return violations


def add_triple_area_cuts(
    solver: Solver,
    violations: list[TripleAreaViolation],
) -> int:
    for violation in violations:
        solver.add_clause([-literal for literal in violation.subset])
    return len(violations)


def squeeze_bounds_from_pair(
    pivot_var: int,
    other_var: int,
    cells: list[Cell],
    denominator: int,
) -> list[SqrtBound]:
    pivot = cell_for_var(pivot_var, cells)
    other = cell_for_var(other_var, cells)
    bounds: list[SqrtBound] = []
    unit_square = denominator * denominator

    max_dy = interval_max_distance(pivot.bottom, pivot.top, other.bottom, other.top)
    if max_dy < denominator:
        root_square = unit_square - max_dy * max_dy
        if other.left >= pivot.right:
            bounds.append(
                SqrtBound(
                    source=other_var,
                    axis="x",
                    sense="upper",
                    anchor=other.right,
                    root_square=root_square,
                )
            )
        elif other.right <= pivot.left:
            bounds.append(
                SqrtBound(
                    source=other_var,
                    axis="x",
                    sense="lower",
                    anchor=other.left,
                    root_square=root_square,
                )
            )

    max_dx = interval_max_distance(pivot.left, pivot.right, other.left, other.right)
    if max_dx < denominator:
        root_square = unit_square - max_dx * max_dx
        if other.bottom >= pivot.top:
            bounds.append(
                SqrtBound(
                    source=other_var,
                    axis="y",
                    sense="upper",
                    anchor=other.top,
                    root_square=root_square,
                )
            )
        elif other.top <= pivot.bottom:
            bounds.append(
                SqrtBound(
                    source=other_var,
                    axis="y",
                    sense="lower",
                    anchor=other.bottom,
                    root_square=root_square,
                )
            )

    return bounds


def find_distance_squeeze_violations(
    selected: list[int],
    cells: list[Cell],
    denominator: int,
) -> list[DistanceSqueezeViolation]:
    violations: list[DistanceSqueezeViolation] = []
    seen_subsets: set[tuple[int, int, int]] = set()
    for pivot_var in selected:
        bounds_by_axis: dict[str, dict[str, list[SqrtBound]]] = {
            "x": {"lower": [], "upper": []},
            "y": {"lower": [], "upper": []},
        }
        for other_var in selected:
            if other_var == pivot_var:
                continue
            for bound in squeeze_bounds_from_pair(pivot_var, other_var, cells, denominator):
                bounds_by_axis[bound.axis][bound.sense].append(bound)

        for axis, axis_bounds in bounds_by_axis.items():
            for lower in axis_bounds["lower"]:
                for upper in axis_bounds["upper"]:
                    if lower.source == upper.source:
                        continue
                    limit = upper.anchor - lower.anchor
                    if not sum_sqrt_gt(lower.root_square, upper.root_square, limit):
                        continue
                    subset = tuple(sorted((pivot_var, lower.source, upper.source)))
                    if subset in seen_subsets:
                        continue
                    seen_subsets.add(subset)
                    violations.append(
                        DistanceSqueezeViolation(
                            subset=subset,
                            pivot=pivot_var,
                            axis=axis,
                            lower=lower,
                            upper=upper,
                        )
                    )
    return violations


def add_distance_squeeze_cuts(
    solver: Solver,
    violations: list[DistanceSqueezeViolation],
) -> int:
    for violation in violations:
        solver.add_clause([-literal for literal in violation.subset])
    return len(violations)


def vertical_gap_lower_bound(first: Cell, second: Cell, denominator: int) -> float:
    dx = interval_max_distance(first.left, first.right, second.left, second.right)
    if dx >= denominator:
        return 0.0
    ratio = dx / denominator
    return math.sqrt(max(0.0, 1.0 - ratio * ratio))


def find_ordered_chain_violations(
    selected: list[int],
    cells: list[Cell],
    denominator: int,
    tolerance: float,
    max_violations: int,
) -> list[OrderedChainViolation]:
    violations: list[OrderedChainViolation] = []
    if len(selected) < 2:
        return violations

    selected_sorted = sorted(selected, key=lambda variable: cell_for_var(variable, cells).bottom)
    for start_position, start_var in enumerate(selected_sorted):
        start_cell = cell_for_var(start_var, cells)
        best_required: dict[int, float] = {start_var: 0.0}
        predecessor: dict[int, int] = {}
        for current_var in selected_sorted[start_position:]:
            if current_var not in best_required:
                continue
            current_cell = cell_for_var(current_var, cells)
            required = best_required[current_var]
            available = (current_cell.top - start_cell.bottom) / denominator
            excess = required - available
            if excess > tolerance:
                chain = [current_var]
                while chain[-1] != start_var:
                    chain.append(predecessor[chain[-1]])
                chain.reverse()
                violations.append(
                    OrderedChainViolation(
                        subset=tuple(chain),
                        required_span=required,
                        available_span=available,
                        excess=excess,
                    )
                )
                if len(violations) >= max_violations:
                    break

            for next_var in selected_sorted:
                if next_var == current_var:
                    continue
                next_cell = cell_for_var(next_var, cells)
                if current_cell.top > next_cell.bottom:
                    continue
                edge = vertical_gap_lower_bound(current_cell, next_cell, denominator)
                candidate = required + edge
                if candidate > best_required.get(next_var, -1.0):
                    best_required[next_var] = candidate
                    predecessor[next_var] = current_var
        if len(violations) >= max_violations:
            break

    # Keep inclusion-minimal chains.  A smaller impossible chain gives a
    # stronger clause than any larger chain containing it.
    unique: dict[tuple[int, ...], OrderedChainViolation] = {}
    for violation in violations:
        current = unique.get(violation.subset)
        if current is None or violation.excess > current.excess:
            unique[violation.subset] = violation
    ordered = sorted(
        unique.values(),
        key=lambda violation: (len(violation.subset), -violation.excess),
    )
    minimal: list[OrderedChainViolation] = []
    for violation in ordered:
        subset = set(violation.subset)
        if any(set(other.subset) < subset for other in minimal):
            continue
        minimal.append(violation)
        if len(minimal) >= max_violations:
            break
    return minimal


def ordered_chain_violation_for_chain(
    chain: Sequence[int],
    cells: list[Cell],
    denominator: int,
    tolerance: float,
) -> OrderedChainViolation | None:
    if len(chain) < 2:
        return None
    chain_cells = [cell_for_var(variable, cells) for variable in chain]
    for first, second in zip(chain_cells, chain_cells[1:]):
        if first.top > second.bottom:
            return None
    required = sum(
        vertical_gap_lower_bound(first, second, denominator)
        for first, second in zip(chain_cells, chain_cells[1:])
    )
    available = (chain_cells[-1].top - chain_cells[0].bottom) / denominator
    excess = required - available
    if excess <= tolerance:
        return None
    return OrderedChainViolation(
        subset=tuple(chain),
        required_span=required,
        available_span=available,
        excess=excess,
    )


def ordered_chain_batch_ranges(
    chain: tuple[int, ...],
    cells: list[Cell],
    columns: int,
    max_combinations: int,
    radius: int,
) -> list[range] | None:
    chain_cells = [cell_for_var(variable, cells) for variable in chain]
    if radius < 0:
        ranges = [range(columns) for _ in chain_cells]
    else:
        ranges = [
            range(max(0, cell.ix - radius), min(columns, cell.ix + radius + 1))
            for cell in chain_cells
        ]
    product_size = 1
    for values in ranges:
        product_size *= len(values)
        if product_size > max_combinations:
            return None
    return ranges


def add_ordered_chain_cuts(
    solver: Solver,
    violations: list[OrderedChainViolation],
    cells: list[Cell],
    columns: int,
    denominator: int,
    tolerance: float,
    batch_cuts: bool,
    batch_max_clauses: int,
    batch_radius: int,
) -> int:
    seen: set[tuple[int, ...]] = set()
    added = 0
    for violation in violations:
        if violation.subset not in seen:
            solver.add_clause([-literal for literal in violation.subset])
            seen.add(violation.subset)
            added += 1
        if not batch_cuts:
            continue
        chain_cells = [cell_for_var(variable, cells) for variable in violation.subset]
        y_rows = [cell.iy for cell in chain_cells]
        ranges = ordered_chain_batch_ranges(
            violation.subset,
            cells,
            columns,
            max(0, batch_max_clauses - added),
            batch_radius,
        )
        if ranges is None:
            continue
        for x_indices in product(*ranges):
            chain = tuple(
                var_for(ix, iy, columns)
                for ix, iy in zip(x_indices, y_rows)
            )
            if chain in seen:
                continue
            expanded = ordered_chain_violation_for_chain(
                chain, cells, denominator, tolerance
            )
            if expanded is None:
                continue
            solver.add_clause([-literal for literal in chain])
            seen.add(chain)
            added += 1
            if added >= batch_max_clauses:
                return added
    return added


def scaled_boxes_for_selected(
    selected: list[int],
    cells: list[Cell],
    scale_factor: int,
) -> tuple[ScaledBox, ...]:
    boxes = []
    for variable in selected:
        cell = cell_for_var(variable, cells)
        boxes.append(
            ScaledBox(
                x_low=cell.left * scale_factor,
                x_high=cell.right * scale_factor,
                y_low=cell.bottom * scale_factor,
                y_high=cell.top * scale_factor,
            )
        )
    return tuple(boxes)


def classify_center_boxes(
    boxes: tuple[ScaledBox, ...],
    threshold_squared: int,
) -> str:
    all_pairs_forced_apart = True
    for first, second in combinations(boxes, 2):
        if box_max_pair_distance_squared(first, second) < threshold_squared:
            return "infeasible"
        if box_min_pair_distance_squared(first, second) < threshold_squared:
            all_pairs_forced_apart = False
    if all_pairs_forced_apart:
        return "feasible"
    return "unknown"


def choose_center_branch(
    boxes: tuple[ScaledBox, ...],
    threshold_squared: int,
) -> tuple[int, str] | None:
    best: tuple[int, int, str] | None = None
    for first_index, second_index in combinations(range(len(boxes)), 2):
        first = boxes[first_index]
        second = boxes[second_index]
        if box_min_pair_distance_squared(first, second) >= threshold_squared:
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
    selected: list[int],
    cells: list[Cell],
    denominator: int,
    resolution_depth: int,
    max_nodes: int,
) -> CenterIntervalCheck:
    if resolution_depth < 0:
        raise SystemExit("--interval-center-resolution-depth must be nonnegative")
    if max_nodes <= 0:
        raise SystemExit("--interval-center-max-nodes must be positive")

    scale_factor = 1 << resolution_depth
    scaled_denominator = denominator * scale_factor
    threshold_squared = scaled_denominator * scaled_denominator
    initial = scaled_boxes_for_selected(selected, cells, scale_factor)
    stack = [initial]
    nodes = 0
    while stack:
        boxes = stack.pop()
        nodes += 1
        if nodes > max_nodes:
            return CenterIntervalCheck(
                status="unknown",
                nodes=nodes,
                resolution_depth=resolution_depth,
                max_nodes=max_nodes,
            )

        status = classify_center_boxes(boxes, threshold_squared)
        if status == "infeasible":
            continue
        if status == "feasible":
            return CenterIntervalCheck(
                status="feasible",
                nodes=nodes,
                resolution_depth=resolution_depth,
                max_nodes=max_nodes,
            )

        branch = choose_center_branch(boxes, threshold_squared)
        if branch is None:
            return CenterIntervalCheck(
                status="unknown",
                nodes=nodes,
                resolution_depth=resolution_depth,
                max_nodes=max_nodes,
            )
        split = split_center_boxes(boxes, branch[0], branch[1])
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


def add_center_interval_cut(solver: Solver, selected: list[int]) -> int:
    solver.add_clause([-literal for literal in selected])
    return 1


def same_cell_shape(first: Cell, second: Cell) -> bool:
    return (
        first.right - first.left == second.right - second.left
        and first.top - first.bottom == second.top - second.bottom
    )


def add_translated_subset_cuts(
    solver: Solver,
    selected: list[int],
    cells: list[Cell],
    columns: int,
    rows: int,
) -> int:
    selected_cells = [cell_for_var(literal, cells) for literal in selected]
    min_ix = min(cell.ix for cell in selected_cells)
    max_ix = max(cell.ix for cell in selected_cells)
    min_iy = min(cell.iy for cell in selected_cells)
    max_iy = max(cell.iy for cell in selected_cells)
    added = 0
    for dx in range(-min_ix, columns - max_ix):
        for dy in range(-min_iy, rows - max_iy):
            translated: list[int] = []
            valid = True
            for original in selected_cells:
                shifted = cells[var_for(original.ix + dx, original.iy + dy, columns) - 1]
                if not same_cell_shape(original, shifted):
                    valid = False
                    break
                translated.append(var_for(shifted.ix, shifted.iy, columns))
            if valid:
                solver.add_clause([-literal for literal in translated])
                added += 1
    return added


def add_orientation_cell_cut(
    solver: Solver,
    selected: list[int],
    cells: list[Cell],
    columns: int,
    rows: int,
    translate_cuts: bool,
) -> int:
    if translate_cuts:
        return add_translated_subset_cuts(solver, selected, cells, columns, rows)
    solver.add_clause([-literal for literal in selected])
    return 1


def orientation_box_groups(
    selected: list[int],
    cells: list[Cell],
    columns: int,
    denominator: int,
) -> tuple[list[list[int]], list[dict[str, object]]] | None:
    groups: list[list[int]] = []
    payload: list[dict[str, object]] = []
    for literal in selected:
        cell = cell_for_var(literal, cells)
        if cell.ix == 0 or cell.ix == columns - 1:
            min_ix = max_ix = cell.ix
        else:
            min_ix = 0
            max_ix = columns - 1
        group = [var_for(ix, cell.iy, columns) for ix in range(min_ix, max_ix + 1)]
        for first, second in combinations(group, 2):
            if not cell_pair_incompatible(
                cell_for_var(first, cells), cell_for_var(second, cells), denominator
            ):
                return None
        groups.append(group)
        left = cell_for_var(group[0], cells).left
        right = cell_for_var(group[-1], cells).right
        payload.append(
            {
                "x_interval": [
                    str(Fraction(left, denominator)),
                    str(Fraction(right, denominator)),
                ],
                "y_interval": [
                    str(Fraction(cell.bottom, denominator)),
                    str(Fraction(cell.top, denominator)),
                ],
            }
        )

    seen: set[int] = set()
    for group in groups:
        if any(literal in seen for literal in group):
            return None
        seen.update(group)
    return groups, payload


def orientation_side_zigzag_groups(
    selected: list[int],
    cells: list[Cell],
    columns: int,
    rows: int,
    denominator: int,
    x_pad: int,
    y_pad: int,
) -> tuple[list[list[int]], list[dict[str, object]]] | None:
    if x_pad < 0 or y_pad < 0:
        return None
    selected_cells = [cell_for_var(literal, cells) for literal in selected]
    ordered = sorted(selected_cells, key=lambda cell: (cell.iy, cell.ix))
    sides = [0 if cell.ix * 2 < columns else 1 for cell in ordered]
    if any(left == right for left, right in zip(sides, sides[1:])):
        return None

    groups: list[list[int]] = []
    payload: list[dict[str, object]] = []
    for side, cell in zip(sides, ordered):
        y_min = max(0, cell.iy - y_pad)
        y_max = min(rows - 1, cell.iy + y_pad)
        if side == 0:
            x_min = 0
            x_max = min(columns - 1, cell.ix + x_pad)
        else:
            x_min = max(0, cell.ix - x_pad)
            x_max = columns - 1
        group = [
            var_for(ix, iy, columns)
            for iy in range(y_min, y_max + 1)
            for ix in range(x_min, x_max + 1)
        ]
        for first, second in combinations(group, 2):
            if not cell_pair_incompatible(
                cell_for_var(first, cells), cell_for_var(second, cells), denominator
            ):
                return None
        groups.append(group)
        left = cell_for_var(group[0], cells).left
        right = cell_for_var(group[-1], cells).right
        bottom = min(cell_for_var(literal, cells).bottom for literal in group)
        top = max(cell_for_var(literal, cells).top for literal in group)
        payload.append(
            {
                "x_interval": [
                    str(Fraction(left, denominator)),
                    str(Fraction(right, denominator)),
                ],
                "y_interval": [
                    str(Fraction(bottom, denominator)),
                    str(Fraction(top, denominator)),
                ],
            }
        )

    seen: set[int] = set()
    for group in groups:
        if any(literal in seen for literal in group):
            return None
        seen.update(group)
    return groups, payload


def orientation_row_sweep_group_candidates(
    selected: list[int],
    cells: list[Cell],
    columns: int,
    rows: int,
    denominator: int,
    edge_pair_cuts: bool,
) -> list[tuple[list[list[int]], list[dict[str, object]], dict[str, object]]]:
    selected_cells = [cell_for_var(literal, cells) for literal in selected]
    row_counts = Counter(cell.iy for cell in selected_cells)
    candidates = []

    # Edge rows tend to be the repeating SAT survivors in narrow strips.  Try
    # the top row first because the solver often enumerates the top-cell
    # alternatives while keeping the lower chain fixed, then try the bottom
    # edge before spending checker budget on interior rows.
    order = sorted(
        range(len(selected_cells)),
        key=lambda index: (
            min(selected_cells[index].iy, rows - 1 - selected_cells[index].iy),
            0 if selected_cells[index].iy == rows - 1 else 1,
            selected_cells[index].iy,
            selected_cells[index].ix,
        ),
    )

    sweep_specs: list[tuple[tuple[int, ...], str]] = []
    if edge_pair_cuts:
        edge_indices = [
            index
            for index, cell in enumerate(selected_cells)
            if cell.iy in {0, rows - 1} and row_counts[cell.iy] == 1
        ]
        if len(edge_indices) == 2:
            sweep_specs.append((tuple(edge_indices), "edge_pair"))
    for sweep_index in order:
        sweep_specs.append(((sweep_index,), "single"))

    seen_sweep_specs: set[tuple[int, ...]] = set()
    for sweep_indices, sweep_kind in sweep_specs:
        sweep_indices = tuple(sorted(sweep_indices))
        if sweep_indices in seen_sweep_specs:
            continue
        seen_sweep_specs.add(sweep_indices)
        if any(row_counts[selected_cells[index].iy] != 1 for index in sweep_indices):
            continue

        groups: list[list[int]] = []
        payload: list[dict[str, object]] = []
        valid = True
        for index, cell in enumerate(selected_cells):
            if index in sweep_indices:
                group = [var_for(ix, cell.iy, columns) for ix in range(columns)]
            else:
                group = [selected[index]]

            for first, second in combinations(group, 2):
                if not cell_pair_incompatible(
                    cell_for_var(first, cells),
                    cell_for_var(second, cells),
                    denominator,
                ):
                    valid = False
                    break
            if not valid:
                break

            left = min(cell_for_var(literal, cells).left for literal in group)
            right = max(cell_for_var(literal, cells).right for literal in group)
            bottom = min(cell_for_var(literal, cells).bottom for literal in group)
            top = max(cell_for_var(literal, cells).top for literal in group)
            groups.append(group)
            payload.append(
                {
                    "x_interval": [
                        str(Fraction(left, denominator)),
                        str(Fraction(right, denominator)),
                    ],
                    "y_interval": [
                        str(Fraction(bottom, denominator)),
                        str(Fraction(top, denominator)),
                    ],
                }
            )
        if not valid:
            continue

        seen: set[int] = set()
        for group in groups:
            for literal in group:
                if literal in seen:
                    valid = False
                    break
                seen.add(literal)
            if not valid:
                break
        if not valid:
            continue
        info: dict[str, object] = {
            "sweep_kind": sweep_kind,
            "swept_vars": [selected[index] for index in sweep_indices],
            "swept_ixs": [selected_cells[index].ix for index in sweep_indices],
            "swept_iys": [selected_cells[index].iy for index in sweep_indices],
            "swept_row_sizes": [len(groups[index]) for index in sweep_indices],
        }
        if len(sweep_indices) == 1:
            sweep_index = sweep_indices[0]
            swept_cell = selected_cells[sweep_index]
            info.update(
                {
                    "swept_var": selected[sweep_index],
                    "swept_ix": swept_cell.ix,
                    "swept_iy": swept_cell.iy,
                    "swept_row_size": len(groups[sweep_index]),
                }
            )
        candidates.append((groups, payload, info))
    return candidates


def check_orientation_payload_feasibility(
    payload: list[dict[str, object]],
    container: dict[str, object] | None,
    checker: str,
    max_nodes: int,
    max_depth: int,
    position_branch_weight: float,
    progress: Callable[[], None] | None = None,
) -> OrientationCellCheck:
    checker_payload: dict[str, object] = {"selected_cells": payload}
    if container is not None:
        checker_payload["container"] = container
    with tempfile.NamedTemporaryFile(
        "w", suffix=".json", prefix="orientation-boxes-", delete=False
    ) as file:
        json.dump(checker_payload, file)
        file.write("\n")
        temp_path = Path(file.name)

    try:
        result = run_with_progress(
            [
                checker,
                str(temp_path),
                "--max-nodes",
                str(max_nodes),
                "--max-depth",
                str(max_depth),
                "--position-branch-weight",
                str(position_branch_weight),
            ],
            progress=progress,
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
            max_nodes=max_nodes,
            max_depth=max_depth,
            checker=checker,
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
        max_nodes=max_nodes,
        max_depth=max_depth,
        checker=checker,
        output=output,
    )


def add_orientation_box_cut(
    solver: Solver,
    vpool: IDPool,
    groups: list[list[int]],
) -> int:
    union = sorted({literal for group in groups for literal in group})
    cnf = CardEnc.atmost(
        lits=union,
        bound=len(groups) - 1,
        encoding=EncType.seqcounter,
        vpool=vpool,
    )
    for clause in cnf.clauses:
        solver.add_clause(clause)
    return len(cnf.clauses)


def add_corner_sat_cut(solver: Solver, subset: tuple[int, ...]) -> int:
    solver.add_clause([-literal for literal in subset])
    return 1


def center_interval_check_payload(check: CenterIntervalCheck) -> dict[str, object]:
    return {
        "status": check.status,
        "nodes": check.nodes,
        "resolution_depth": check.resolution_depth,
        "max_nodes": check.max_nodes,
    }


def check_orientation_cell_feasibility(
    selected: list[int],
    cells: list[Cell],
    denominator: int,
    container: dict[str, object] | None,
    checker: str,
    max_nodes: int,
    max_depth: int,
    position_branch_weight: float,
    progress: Callable[[], None] | None = None,
) -> OrientationCellCheck:
    if max_nodes <= 0:
        raise SystemExit("--orientation-cell-max-nodes must be positive")
    if max_depth < 0:
        raise SystemExit("--orientation-cell-max-depth must be nonnegative")

    payload: dict[str, object] = {
        "selected_cells": model_payload(selected, cells, denominator)
    }
    if container is not None:
        payload["container"] = container
    with tempfile.NamedTemporaryFile(
        "w", suffix=".json", prefix="orientation-cells-", delete=False
    ) as file:
        json.dump(payload, file)
        file.write("\n")
        temp_path = Path(file.name)

    try:
        result = run_with_progress(
            [
                checker,
                str(temp_path),
                "--max-nodes",
                str(max_nodes),
                "--max-depth",
                str(max_depth),
                "--position-branch-weight",
                str(position_branch_weight),
            ],
            progress=progress,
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
            max_nodes=max_nodes,
            max_depth=max_depth,
            checker=checker,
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
        max_nodes=max_nodes,
        max_depth=max_depth,
        checker=checker,
        output=output,
    )


def orientation_cell_check_payload(check: OrientationCellCheck) -> dict[str, object]:
    return {
        "status": check.status,
        "nodes": check.nodes,
        "max_nodes": check.max_nodes,
        "max_depth": check.max_depth,
        "checker": check.checker,
        "output": check.output,
    }


def center_search_start(
    bounds: Sequence[tuple[float, float]],
    start_index: int,
) -> list[float]:
    if start_index == 0:
        return [(low + high) / 2 for low, high in bounds]
    values: list[float] = []
    pattern = start_index - 1
    for coordinate, (low, high) in enumerate(bounds):
        if (pattern >> (coordinate % 8)) & 1:
            values.append(high)
        else:
            values.append(low)
    return values


def search_center_feasible_model(
    selected: list[int],
    cells: list[Cell],
    denominator: int,
    starts: int,
    tolerance: float,
) -> CenterSearchResult:
    if starts <= 0:
        raise SystemExit("--center-search-starts must be positive")

    intervals: list[tuple[float, float]] = []
    for variable in selected:
        cell = cell_for_var(variable, cells)
        intervals.append((cell.left / denominator, cell.right / denominator))
        intervals.append((cell.bottom / denominator, cell.top / denominator))

    pairs = [(i, j) for i in range(len(selected)) for j in range(i + 1, len(selected))]
    if not pairs:
        centers = tuple(
            (
                (intervals[2 * index][0] + intervals[2 * index][1]) / 2,
                (intervals[2 * index + 1][0] + intervals[2 * index + 1][1]) / 2,
            )
            for index in range(len(selected))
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
            options={"maxiter": 1000, "ftol": 1e-12, "disp": False},
        )
        margin = float(margins(result.x).min())
        if best_margin is None or margin > best_margin:
            best_point = result.x
            best_margin = margin
            best_message = str(result.message)
        if margin >= -tolerance:
            centers = tuple(
                (float(result.x[2 * index]), float(result.x[2 * index + 1]))
                for index in range(len(selected))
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
            for index in range(len(selected))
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
        payload["centers"] = [
            {"x": x, "y": y}
            for x, y in result.centers
        ]
    return payload


def interval_mul(left: tuple[float, float], right: tuple[float, float]) -> tuple[float, float]:
    values = (
        left[0] * right[0],
        left[0] * right[1],
        left[1] * right[0],
        left[1] * right[1],
    )
    return min(values), max(values)


def interval_add(left: tuple[float, float], right: tuple[float, float]) -> tuple[float, float]:
    return left[0] + right[0], left[1] + right[1]


def interval_sub(left: tuple[float, float], right: tuple[float, float]) -> tuple[float, float]:
    return left[0] - right[1], left[1] - right[0]


def interval_neg(value: tuple[float, float]) -> tuple[float, float]:
    return -value[1], -value[0]


def interval_square(value: tuple[float, float]) -> tuple[float, float]:
    low, high = value
    if low <= 0.0 <= high:
        return 0.0, max(low * low, high * high)
    return min(low * low, high * high), max(low * low, high * high)


def interval_abs_sup(value: tuple[float, float]) -> float:
    return max(abs(value[0]), abs(value[1]))


def center_interval_f64(cell: Cell, denominator: int) -> tuple[tuple[float, float], tuple[float, float]]:
    return (
        (cell.left / denominator, cell.right / denominator),
        (cell.bottom / denominator, cell.top / denominator),
    )


def corner_cell_from_indices(ix: int, iy: int, corner_grid: float) -> CornerCell:
    return CornerCell(
        ix=ix,
        iy=iy,
        x_low=ix * corner_grid,
        x_high=(ix + 1) * corner_grid,
        y_low=iy * corner_grid,
        y_high=(iy + 1) * corner_grid,
    )


def corner_vector_intervals(
    center: Cell,
    corner: CornerCell,
    denominator: int,
) -> tuple[tuple[float, float], tuple[float, float]]:
    center_x, center_y = center_interval_f64(center, denominator)
    qx = interval_sub((corner.x_low, corner.x_high), center_x)
    qy = interval_sub((corner.y_low, corner.y_high), center_y)
    return qx, qy


def center_corner_possible(center: Cell, corner: CornerCell, denominator: int) -> bool:
    qx, qy = corner_vector_intervals(center, corner, denominator)
    root_half = math.sqrt(0.5)
    if qx[1] < -root_half - 1.0e-12 or qx[0] > -0.5 + 1.0e-12:
        return False
    if qy[1] < -0.5 - 1.0e-12 or qy[0] > 0.5 + 1.0e-12:
        return False

    # For the privileged corner q = -u/2 + v/2, with
    # u=(cos(theta),sin(theta)) and v=(-sin(theta),cos(theta)).
    # Hence cos(theta)=qy-qx and sin(theta)=-(qx+qy).  These interval checks
    # are only necessary conditions, so accepted cells over-approximate the
    # real corner locus.
    c = interval_sub(qy, qx)
    s = interval_neg(interval_add(qx, qy))
    if c[1] < -1.0e-12 or c[0] > 1.0 + 1.0e-12:
        return False
    if s[1] < -1.0e-12 or s[0] > 1.0 + 1.0e-12:
        return False
    c2 = interval_square(c)
    s2 = interval_square(s)
    norm = interval_add(c2, s2)
    return norm[0] <= 1.0 + 1.0e-12 and norm[1] >= 1.0 - 1.0e-12


def corner_axes_intervals(
    center: Cell,
    corner: CornerCell,
    denominator: int,
) -> tuple[tuple[float, float], tuple[float, float]]:
    qx, qy = corner_vector_intervals(center, corner, denominator)
    c = interval_sub(qy, qx)
    s = interval_neg(interval_add(qx, qy))
    return c, s


def allowed_corner_cells(
    center: Cell,
    denominator: int,
    corner_grid: float,
    max_corner_cells: int,
) -> list[CornerCell]:
    center_x, center_y = center_interval_f64(center, denominator)
    root_half = math.sqrt(0.5)
    x_low = center_x[0] - root_half
    x_high = center_x[1] - 0.5
    y_low = center_y[0] - 0.5
    y_high = center_y[1] + 0.5
    ix_low = math.floor(x_low / corner_grid)
    ix_high = math.ceil(x_high / corner_grid) - 1
    iy_low = math.floor(y_low / corner_grid)
    iy_high = math.ceil(y_high / corner_grid) - 1
    cells = []
    for ix in range(ix_low, ix_high + 1):
        for iy in range(iy_low, iy_high + 1):
            corner = corner_cell_from_indices(ix, iy, corner_grid)
            if center_corner_possible(center, corner, denominator):
                cells.append(corner)
                if len(cells) > max_corner_cells:
                    raise RuntimeError(
                        f"corner SAT cell budget exceeded for center cell {center.ix},{center.iy}"
                    )
    return cells


def refined_center_cells(
    center: Cell,
    denominator: int,
    subdivisions: int,
) -> tuple[list[Cell], int]:
    if subdivisions <= 0:
        raise SystemExit("--corner-center-subdivisions must be positive")
    if subdivisions == 1:
        return [center], denominator

    refined_denominator = denominator * subdivisions
    width = center.right - center.left
    height = center.top - center.bottom
    cells: list[Cell] = []
    for iy_offset in range(subdivisions):
        bottom = center.bottom * subdivisions + iy_offset * height
        top = center.bottom * subdivisions + (iy_offset + 1) * height
        for ix_offset in range(subdivisions):
            left = center.left * subdivisions + ix_offset * width
            right = center.left * subdivisions + (ix_offset + 1) * width
            cells.append(
                Cell(
                    ix=center.ix * subdivisions + ix_offset,
                    iy=center.iy * subdivisions + iy_offset,
                    left=left,
                    right=right,
                    bottom=bottom,
                    top=top,
                )
            )
    return cells, refined_denominator


def allowed_corner_options(
    center_var: int,
    center: Cell,
    denominator: int,
    corner_grid: float,
    max_corner_cells: int,
    center_subdivisions: int,
) -> list[CornerAssignment]:
    options: list[CornerAssignment] = []
    refined_cells, refined_denominator = refined_center_cells(
        center,
        denominator,
        center_subdivisions,
    )
    for refined_center in refined_cells:
        for corner in allowed_corner_cells(
            refined_center,
            refined_denominator,
            corner_grid,
            max_corner_cells,
        ):
            options.append(
                CornerAssignment(
                    center_var=center_var,
                    center_cell=refined_center,
                    center_denominator=refined_denominator,
                    corner_cell=corner,
                )
            )
            if len(options) > max_corner_cells:
                raise RuntimeError(
                    "corner SAT joint center/corner budget exceeded for "
                    f"center cell {center.ix},{center.iy}"
                )
    return options


def dot_interval(
    delta: tuple[tuple[float, float], tuple[float, float]],
    axis: tuple[tuple[float, float], tuple[float, float]],
) -> tuple[float, float]:
    return interval_add(interval_mul(delta[0], axis[0]), interval_mul(delta[1], axis[1]))


def forced_overlap_for_corner_cells(
    first_center: Cell,
    first_corner: CornerCell,
    second_center: Cell,
    second_corner: CornerCell,
    denominator: int,
) -> bool:
    first_x, first_y = center_interval_f64(first_center, denominator)
    second_x, second_y = center_interval_f64(second_center, denominator)
    delta = (interval_sub(second_x, first_x), interval_sub(second_y, first_y))
    first_c, first_s = corner_axes_intervals(first_center, first_corner, denominator)
    second_c, second_s = corner_axes_intervals(second_center, second_corner, denominator)
    axes = (
        (first_c, first_s),
        (interval_neg(first_s), first_c),
        (second_c, second_s),
        (interval_neg(second_s), second_c),
    )
    # If every side axis has projected center separation strictly less than 1,
    # then no separating axis can exist.  This uses the fact that a unit square
    # has projection radius 1/2 on its own side axis, and any unit square has
    # projection radius at least 1/2 on every axis direction.
    return all(interval_abs_sup(dot_interval(delta, axis)) < 1.0 - 1.0e-12 for axis in axes)


def forced_overlap_for_corner_assignments(
    first: CornerAssignment,
    second: CornerAssignment,
) -> bool:
    if first.center_denominator != second.center_denominator:
        raise RuntimeError("corner SAT center refinements used inconsistent denominators")
    return forced_overlap_for_corner_cells(
        first.center_cell,
        first.corner_cell,
        second.center_cell,
        second.corner_cell,
        first.center_denominator,
    )


def corner_cell_payload(cell: CornerCell) -> dict[str, object]:
    return {
        "ix": cell.ix,
        "iy": cell.iy,
        "x_interval": [cell.x_low, cell.x_high],
        "y_interval": [cell.y_low, cell.y_high],
    }


def center_cell_payload(cell: Cell, denominator: int) -> dict[str, object]:
    return {
        "ix": cell.ix,
        "iy": cell.iy,
        "x_interval": [
            str(Fraction(cell.left, denominator)),
            str(Fraction(cell.right, denominator)),
        ],
        "y_interval": [
            str(Fraction(cell.bottom, denominator)),
            str(Fraction(cell.top, denominator)),
        ],
    }


def corner_assignment_to_square(
    assignment: CornerAssignment,
) -> dict[str, float]:
    center_x, center_y = center_interval_f64(
        assignment.center_cell,
        assignment.center_denominator,
    )
    x = 0.5 * (center_x[0] + center_x[1])
    y = 0.5 * (center_y[0] + center_y[1])
    corner = assignment.corner_cell
    corner_x = 0.5 * (corner.x_low + corner.x_high)
    corner_y = 0.5 * (corner.y_low + corner.y_high)
    qx = corner_x - x
    qy = corner_y - y
    c = qy - qx
    s = -(qx + qy)
    norm = math.hypot(c, s)
    if norm <= 1.0e-12:
        theta = 0.0
    else:
        theta = math.atan2(max(0.0, s / norm), max(0.0, c / norm))
    theta = min(max(theta, 0.0), math.pi / 2)
    return {"x": x, "y": y, "theta": theta}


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


def square_overlap_score(squares: Sequence[Sequence[float]]) -> tuple[float, float]:
    max_overlap = 0.0
    sum_overlap_squared = 0.0
    for first, second in combinations(squares, 2):
        margin = square_pair_margin(first, second)
        if margin < 0.0:
            overlap = -margin
            max_overlap = max(max_overlap, overlap)
            sum_overlap_squared += overlap * overlap
    return max_overlap, sum_overlap_squared


def corner_local_search(
    assignments: tuple[CornerAssignment, ...],
    starts: int,
    tolerance: float,
) -> dict[str, object]:
    initial_squares = [
        corner_assignment_to_square(assignment)
        for assignment in assignments
    ]
    initial_array = [
        (square["x"], square["y"], square["theta"])
        for square in initial_squares
    ]
    initial_overlap, initial_sum = square_overlap_score(initial_array)
    payload: dict[str, object] = {
        "initial_max_overlap": initial_overlap,
        "initial_sum_overlap_squared": initial_sum,
        "initial_squares": initial_squares,
    }

    if starts <= 0:
        payload["status"] = "skipped"
        return payload
    try:
        import numpy as np
        from scipy.optimize import minimize
    except ImportError as error:  # pragma: no cover - exercised only before setup.
        payload.update({"status": "unavailable", "message": str(error)})
        return payload

    bounds = []
    initial = []
    for index, assignment in enumerate(assignments):
        center_x, center_y = center_interval_f64(
            assignment.center_cell,
            assignment.center_denominator,
        )
        bounds.extend([center_x, center_y, (0.0, math.pi / 2)])
        initial.extend(
            [
                initial_array[index][0],
                initial_array[index][1],
                initial_array[index][2],
            ]
        )

    def unpack(point: np.ndarray) -> list[tuple[float, float, float]]:
        return [
            (float(point[3 * index]), float(point[3 * index + 1]), float(point[3 * index + 2]))
            for index in range(len(assignments))
        ]

    def objective(point: np.ndarray) -> float:
        _, sum_overlap = square_overlap_score(unpack(point))
        return sum_overlap

    best_point = np.array(initial, dtype=float)
    best_overlap = initial_overlap
    best_sum = initial_sum
    best_message = "initial"
    for start_index in range(max(1, starts)):
        if start_index == 0:
            point0 = np.array(initial, dtype=float)
        else:
            point0 = np.array(
                [
                    low + (high - low) * ((start_index * 1103515245 + i * 12345) % 997) / 996
                    for i, (low, high) in enumerate(bounds)
                ],
                dtype=float,
            )
        result = minimize(
            objective,
            point0,
            bounds=bounds,
            method="SLSQP",
            options={"maxiter": 1000, "ftol": 1e-12, "disp": False},
        )
        overlap, sum_overlap = square_overlap_score(unpack(result.x))
        if sum_overlap < best_sum:
            best_point = result.x
            best_overlap = overlap
            best_sum = sum_overlap
            best_message = str(result.message)
        if overlap <= tolerance:
            payload.update(
                {
                    "status": "feasible",
                    "starts": start_index + 1,
                    "max_overlap": overlap,
                    "sum_overlap_squared": sum_overlap,
                    "message": str(result.message),
                    "squares": [
                        {"x": x, "y": y, "theta": theta}
                        for x, y, theta in unpack(result.x)
                    ],
                }
            )
            return payload

    payload.update(
        {
            "status": "not_found",
            "starts": starts,
            "max_overlap": best_overlap,
            "sum_overlap_squared": best_sum,
            "message": best_message,
            "squares": [
                {"x": x, "y": y, "theta": theta}
                for x, y, theta in unpack(best_point)
            ],
        }
    )
    return payload


def solve_corner_sat_once(
    selected: list[int],
    cells: list[Cell],
    denominator: int,
    args: argparse.Namespace,
    run_local_search: bool,
) -> CornerSatCheck:
    started = time.monotonic()
    center_subset = tuple(selected)
    center_cells = [cell_for_var(variable, cells) for variable in selected]
    center_grid = denominator and max(
        (cell.right - cell.left) / denominator for cell in center_cells
    )
    corner_grid = args.corner_grid_value
    if corner_grid <= 0.0:
        corner_grid = max(float(center_grid), args.corner_grid_floor)

    assignments_by_center: list[list[CornerAssignment]] = []
    try:
        for center_var, center in zip(selected, center_cells):
            assignments_by_center.append(
                allowed_corner_options(
                    center_var,
                    center,
                    denominator,
                    corner_grid,
                    args.corner_sat_max_corner_cells_per_center,
                    args.corner_center_subdivisions,
                )
            )
    except RuntimeError as error:
        return CornerSatCheck(
            status="budget",
            center_subset=center_subset,
            minimized_subset=center_subset,
            corner_grid=corner_grid,
            center_subdivisions=args.corner_center_subdivisions,
            variables=0,
            exactly_clauses=0,
            incompatibility_clauses=0,
            pair_checks=0,
            elapsed_seconds=time.monotonic() - started,
            message=str(error),
        )

    if any(not options for options in assignments_by_center):
        return CornerSatCheck(
            status="unsat",
            center_subset=center_subset,
            minimized_subset=center_subset,
            corner_grid=corner_grid,
            center_subdivisions=args.corner_center_subdivisions,
            variables=sum(len(options) for options in assignments_by_center),
            exactly_clauses=0,
            incompatibility_clauses=0,
            pair_checks=0,
            elapsed_seconds=time.monotonic() - started,
            message="a selected center cell has no possible privileged corner cell",
        )

    with Solver(name=args.solver) as solver:
        variable_for: dict[tuple[int, int], int] = {}
        variable_to_assignment: dict[int, CornerAssignment] = {}
        next_var = 1
        exactly_clauses = 0
        for center_index, options in enumerate(assignments_by_center):
            lits = []
            for option_index, assignment in enumerate(options):
                literal = next_var
                next_var += 1
                variable_for[(center_index, option_index)] = literal
                variable_to_assignment[literal] = assignment
                lits.append(literal)
            cnf = CardEnc.equals(lits=lits, bound=1, encoding=EncType.seqcounter, top_id=next_var)
            next_var = max(next_var, cnf.nv + 1)
            exactly_clauses += len(cnf.clauses)
            for clause in cnf.clauses:
                solver.add_clause(clause)

        incompatibility_clauses = 0
        pair_checks = 0
        min_sqrt2_squared = 2.0
        for first_index, second_index in combinations(range(len(selected)), 2):
            first_center = center_cells[first_index]
            second_center = center_cells[second_index]
            first_x, first_y = center_interval_f64(first_center, denominator)
            second_x, second_y = center_interval_f64(second_center, denominator)
            min_dx = interval_min_distance(
                first_center.left,
                first_center.right,
                second_center.left,
                second_center.right,
            ) / denominator
            min_dy = interval_min_distance(
                first_center.bottom,
                first_center.top,
                second_center.bottom,
                second_center.top,
            ) / denominator
            if min_dx * min_dx + min_dy * min_dy >= min_sqrt2_squared:
                continue
            for first_option_index, first_assignment in enumerate(assignments_by_center[first_index]):
                first_literal = variable_for[(first_index, first_option_index)]
                for second_option_index, second_assignment in enumerate(assignments_by_center[second_index]):
                    pair_checks += 1
                    if pair_checks > args.corner_sat_max_pair_checks:
                        return CornerSatCheck(
                            status="budget",
                            center_subset=center_subset,
                            minimized_subset=center_subset,
                            corner_grid=corner_grid,
                            center_subdivisions=args.corner_center_subdivisions,
                            variables=next_var - 1,
                            exactly_clauses=exactly_clauses,
                            incompatibility_clauses=incompatibility_clauses,
                            pair_checks=pair_checks,
                            elapsed_seconds=time.monotonic() - started,
                            message=(
                                "corner SAT pair-check budget exceeded "
                                f"({args.corner_sat_max_pair_checks})"
                            ),
                        )
                    if forced_overlap_for_corner_assignments(
                        first_assignment,
                        second_assignment,
                    ):
                        second_literal = variable_for[(second_index, second_option_index)]
                        solver.add_clause([-first_literal, -second_literal])
                        incompatibility_clauses += 1

        if not solver.solve():
            return CornerSatCheck(
                status="unsat",
                center_subset=center_subset,
                minimized_subset=center_subset,
                corner_grid=corner_grid,
                center_subdivisions=args.corner_center_subdivisions,
                variables=next_var - 1,
                exactly_clauses=exactly_clauses,
                incompatibility_clauses=incompatibility_clauses,
                pair_checks=pair_checks,
                elapsed_seconds=time.monotonic() - started,
            )

        model = set(solver.get_model())
        chosen: list[CornerAssignment] = []
        for literal in sorted(variable_to_assignment):
            if literal in model:
                chosen.append(variable_to_assignment[literal])
        local_search = (
            corner_local_search(
                tuple(chosen),
                args.corner_local_search_starts,
                args.corner_local_search_tolerance,
            )
            if run_local_search
            else None
        )
        return CornerSatCheck(
            status="sat",
            center_subset=center_subset,
            minimized_subset=center_subset,
            corner_grid=corner_grid,
            center_subdivisions=args.corner_center_subdivisions,
            variables=next_var - 1,
            exactly_clauses=exactly_clauses,
            incompatibility_clauses=incompatibility_clauses,
            pair_checks=pair_checks,
            elapsed_seconds=time.monotonic() - started,
            assignment=tuple(chosen),
            local_search=local_search,
        )


def check_corner_sat_feasibility(
    selected: list[int],
    cells: list[Cell],
    denominator: int,
    args: argparse.Namespace,
) -> CornerSatCheck:
    check = solve_corner_sat_once(
        selected,
        cells,
        denominator,
        args,
        run_local_search=True,
    )
    if check.status != "unsat" or not args.corner_sat_minimize:
        return check

    subset = list(selected)
    changed = True
    while changed and len(subset) > 1:
        changed = False
        for variable in list(subset):
            trial = [candidate for candidate in subset if candidate != variable]
            if len(trial) <= 1:
                continue
            trial_check = solve_corner_sat_once(
                trial,
                cells,
                denominator,
                args,
                run_local_search=False,
            )
            if trial_check.status == "unsat":
                subset = trial
                changed = True
                break

    return CornerSatCheck(
        status=check.status,
        center_subset=check.center_subset,
        minimized_subset=tuple(subset),
        corner_grid=check.corner_grid,
        center_subdivisions=check.center_subdivisions,
        variables=check.variables,
        exactly_clauses=check.exactly_clauses,
        incompatibility_clauses=check.incompatibility_clauses,
        pair_checks=check.pair_checks,
        elapsed_seconds=check.elapsed_seconds,
        assignment=check.assignment,
        local_search=check.local_search,
        message=check.message,
    )


def corner_sat_check_payload(check: CornerSatCheck) -> dict[str, object]:
    payload: dict[str, object] = {
        "status": check.status,
        "center_subset": list(check.center_subset),
        "minimized_subset": list(check.minimized_subset),
        "corner_grid": check.corner_grid,
        "center_subdivisions": check.center_subdivisions,
        "variables": check.variables,
        "exactly_clauses": check.exactly_clauses,
        "incompatibility_clauses": check.incompatibility_clauses,
        "pair_checks": check.pair_checks,
        "elapsed_seconds": check.elapsed_seconds,
    }
    if check.message:
        payload["message"] = check.message
    if check.assignment:
        payload["assignment"] = [
            {
                "center_var": assignment.center_var,
                "center_cell": center_cell_payload(
                    assignment.center_cell,
                    assignment.center_denominator,
                ),
                "corner_cell": corner_cell_payload(assignment.corner_cell),
            }
            for assignment in check.assignment
        ]
    if check.local_search is not None:
        payload["local_search"] = check.local_search
    return payload


def sqrt_bound_payload(bound: SqrtBound, denominator: int) -> dict[str, object]:
    relation = ">=" if bound.sense == "lower" else "<="
    sign = "+" if bound.sense == "lower" else "-"
    anchor = Fraction(bound.anchor, denominator)
    root_square = Fraction(bound.root_square, denominator * denominator)
    return {
        "source": bound.source,
        "axis": bound.axis,
        "sense": bound.sense,
        "anchor": str(anchor),
        "root_square": str(root_square),
        "description": f"{bound.axis} {relation} {anchor} {sign} sqrt({root_square})",
    }


def model_payload(
    selected: list[int],
    cells: list[Cell],
    denominator: int,
) -> list[dict[str, object]]:
    payload = []
    for variable in selected:
        cell = cell_for_var(variable, cells)
        payload.append(
            {
                "var": variable,
                "ix": cell.ix,
                "iy": cell.iy,
                "x_interval": [
                    str(Fraction(cell.left, denominator)),
                    str(Fraction(cell.right, denominator)),
                ],
                "y_interval": [
                    str(Fraction(cell.bottom, denominator)),
                    str(Fraction(cell.top, denominator)),
                ],
            }
        )
    return payload


def solve(args: argparse.Namespace) -> dict[str, object]:
    started = time.monotonic()
    a = parse_fraction(args.a, "--a")
    b = parse_fraction(args.b, "--b")
    grid = parse_fraction(args.grid, "--grid")
    if args.n <= 0:
        raise SystemExit("--n must be positive")
    if grid * grid * 2 >= 1:
        raise SystemExit("--grid must be less than sqrt(1/2), so one cell cannot hold two centers")
    orientation_container: dict[str, object] | None = None
    if args.orientation_container is not None:
        container_a, container_b = parse_fraction_pair(
            args.orientation_container, "--orientation-container"
        )
        offset_x, offset_y = parse_fraction_pair(
            args.orientation_container_offset, "--orientation-container-offset"
        )
        if container_a <= 0 or container_b <= 0:
            raise SystemExit("--orientation-container sides must be positive")
        orientation_container = {
            "a": str(container_a),
            "b": str(container_b),
            "x_offset": str(offset_x),
            "y_offset": str(offset_y),
        }

    denominator = lcm([a.denominator, b.denominator, grid.denominator])
    a_units = fraction_to_units(a, denominator)
    b_units = fraction_to_units(b, denominator)
    grid_units = fraction_to_units(grid, denominator)
    cells, columns, rows = build_cells(a_units, b_units, grid_units)
    variable_count = len(cells)
    variables = list(range(1, variable_count + 1))
    atlas = read_atlas(args.atlas_path)
    atlas_sha256 = file_sha256(args.atlas_path)
    recorder = ProofRecorder(args.proof_dir) if args.proof_dir is not None else None
    if recorder is not None:
        recorder.write_problem(
            a=args.a,
            b=args.b,
            n=args.n,
            grid=args.grid,
            denominator=denominator,
            cells=cells,
            columns=columns,
            rows=rows,
        )

    full_width_index = atlas_index(a_units, denominator)
    full_height_index = atlas_index(b_units, denominator)
    full_upper = atlas.upper_bound(full_width_index, full_height_index)
    if full_upper is not None and full_upper < args.n and not args.ignore_full_atlas_upper:
        result = {
            "status": "unsat",
            "reason": "atlas_full_rectangle",
            "a": args.a,
            "b": args.b,
            "n": args.n,
            "grid": args.grid,
            "columns": columns,
            "rows": rows,
            "variables": variable_count,
            "cut_mode": args.cut_mode,
            "max_iterations": args.max_iterations,
            "max_pair_clauses": args.max_pair_clauses,
            "triple_area_cuts": args.triple_area_cuts,
            "distance_squeeze_cuts": args.distance_squeeze_cuts,
            "ordered_chain_cuts": args.ordered_chain_cuts,
            "interval_center_cuts": args.interval_center_cuts,
            "corner_sat_cuts": args.corner_sat_cuts,
            "corner_grid": args.corner_grid,
            "corner_grid_floor": args.corner_grid_floor,
            "corner_center_subdivisions": args.corner_center_subdivisions,
            "orientation_cell_cuts": args.orientation_cell_cuts,
            "orientation_checker": args.orientation_checker,
            "orientation_cell_max_nodes": args.orientation_cell_max_nodes,
            "orientation_cell_max_depth": args.orientation_cell_max_depth,
            "orientation_cell_position_branch_weight": args.orientation_cell_position_branch_weight,
            "orientation_family_position_branch_weight": args.orientation_family_position_branch_weight,
            "orientation_container": orientation_container,
            "orientation_row_sweep_cuts": args.orientation_row_sweep_cuts,
            "orientation_row_sweep_edge_pair_cuts": args.orientation_row_sweep_edge_pair_cuts,
            "orientation_row_sweep_max_cuts_per_model": args.orientation_row_sweep_max_cuts_per_model,
            "orientation_side_zigzag_cuts": args.orientation_side_zigzag_cuts,
            "orientation_side_zigzag_x_pad": args.orientation_side_zigzag_x_pad,
            "orientation_side_zigzag_y_pad": args.orientation_side_zigzag_y_pad,
            "center_search": args.center_search,
            "atlas_path": str(args.atlas_path),
            "atlas_sha256": atlas_sha256,
            "ignore_full_atlas_upper": args.ignore_full_atlas_upper,
            "atlas_indices": [full_width_index, full_height_index],
            "atlas_upper": full_upper,
            "elapsed_seconds": time.monotonic() - started,
        }
        if recorder is not None:
            result["structured_proof"] = recorder.finalize(result)
        return result
    if args.ignore_full_atlas_upper:
        atlas.upper.pop((full_width_index, full_height_index), None)
        atlas.upper.pop((full_height_index, full_width_index), None)

    vpool = IDPool(start_from=variable_count + 1)
    with Solver(name=args.solver, with_proof=args.pysat_proof) as raw_solver:
        solver = RecordingSolver(raw_solver, recorder) if recorder is not None else raw_solver
        with clause_group(
            solver,
            "initial_exactly_n",
            {
                "n": args.n,
                "encoding": "seqcounter",
                "variables": variable_count,
            },
        ):
            exactly_clauses = add_exactly_n(solver, vpool, variables, args.n)
        with clause_group(
            solver,
            "initial_pairwise_distance",
            {
                "max_pair_clauses": args.max_pair_clauses,
                "threshold_squared": str(Fraction(1, 1)),
            },
        ):
            pairwise_clauses = add_pairwise_clauses(
                solver,
                cells,
                columns,
                rows,
                denominator,
                args.max_pair_clauses,
            )
        edge_constraints: list[str] = []
        if args.edge_strips:
            with clause_group(solver, "initial_edge_strip", {"n": args.n}):
                edge_constraints = add_edge_strip_constraints(
                    solver,
                    atlas,
                    args.n,
                    a_units,
                    b_units,
                    grid_units,
                    denominator,
                    columns,
                    rows,
                )
            if recorder is not None:
                recorder.event("edge_constraints", {"constraints": edge_constraints})

        cegar_iterations = 0
        lazy_atlas_cuts = 0
        lazy_rotated_box_cuts = 0
        lazy_triple_area_cuts = 0
        lazy_distance_squeeze_cuts = 0
        lazy_ordered_chain_cuts = 0
        lazy_interval_center_cuts = 0
        lazy_corner_sat_cuts = 0
        lazy_orientation_cell_cuts = 0
        lazy_orientation_box_cuts = 0
        lazy_orientation_row_sweep_cuts = 0
        lazy_orientation_side_zigzag_cuts = 0
        orientation_family_position_branch_weight = (
            args.orientation_family_position_branch_weight
            if args.orientation_family_position_branch_weight > 0
            else args.orientation_cell_position_branch_weight
        )
        last_model: list[int] | None = None
        last_violations: list[Violation] = []
        last_rotated_box_violations: list[RotatedBoxViolation] = []
        last_triple_area_violations: list[TripleAreaViolation] = []
        last_distance_squeeze_violations: list[DistanceSqueezeViolation] = []
        last_ordered_chain_violations: list[OrderedChainViolation] = []
        last_center_interval_check: CenterIntervalCheck | None = None
        last_corner_sat_check: CornerSatCheck | None = None
        last_orientation_cell_check: OrientationCellCheck | None = None
        last_orientation_box_check: OrientationCellCheck | None = None
        last_center_search_result: CenterSearchResult | None = None
        status = "unknown"
        last_progress_report = started

        def report_progress(phase: str, *, force: bool = False) -> None:
            nonlocal last_progress_report
            if args.progress_interval <= 0:
                return
            now = time.monotonic()
            if not force and now - last_progress_report < args.progress_interval:
                return
            lazy_geometric_cuts = (
                lazy_triple_area_cuts
                + lazy_distance_squeeze_cuts
                + lazy_ordered_chain_cuts
            )
            total_lazy_cuts = (
                lazy_atlas_cuts
                + lazy_rotated_box_cuts
                + lazy_geometric_cuts
                + lazy_interval_center_cuts
                + lazy_corner_sat_cuts
                + lazy_orientation_cell_cuts
                + lazy_orientation_box_cuts
                + lazy_orientation_row_sweep_cuts
                + lazy_orientation_side_zigzag_cuts
            )
            print(
                "[sat-impossible] "
                f"{phase}: elapsed={now - started:.1f}s "
                f"iter={cegar_iterations}/{args.max_iterations} "
                f"cuts={total_lazy_cuts} "
                f"(atlas={lazy_atlas_cuts}, rotated={lazy_rotated_box_cuts}, "
                f"area={lazy_triple_area_cuts}, "
                f"squeeze={lazy_distance_squeeze_cuts}, "
                f"chain={lazy_ordered_chain_cuts}, "
                f"interval={lazy_interval_center_cuts}, "
                f"corner={lazy_corner_sat_cuts}, "
                f"orientation={lazy_orientation_cell_cuts}, "
                f"orientation_box={lazy_orientation_box_cuts}, "
                f"orientation_row={lazy_orientation_row_sweep_cuts}, "
                f"orientation_side={lazy_orientation_side_zigzag_cuts})",
                file=sys.stderr,
                flush=True,
            )
            last_progress_report = now

        report_progress(
            f"initialized grid={columns}x{rows} vars={variable_count} "
            f"pairwise={pairwise_clauses}",
            force=True,
        )
        while cegar_iterations < args.max_iterations:
            cegar_iterations += 1
            if recorder is not None:
                recorder.start_iteration(cegar_iterations)
            report_progress("solving")
            if not solver.solve():
                status = "unsat"
                break

            selected = selected_variables(solver.get_model(), variable_count)
            if len(selected) != args.n:
                raise RuntimeError(
                    f"internal error: exactly-N encoding selected {len(selected)} cells"
                )
            last_model = selected
            if recorder is not None:
                recorder.event(
                    "sat_model",
                    {
                        "selected": selected,
                        "selected_cells": model_payload(selected, cells, denominator),
                    },
                )
            last_center_interval_check = None
            last_corner_sat_check = None
            last_orientation_cell_check = None
            last_orientation_box_check = None
            last_center_search_result = None
            violations = find_violations(selected, cells, atlas, denominator)
            last_violations = violations
            rotated_box_violations = (
                find_rotated_box_violations(
                    selected,
                    cells,
                    atlas,
                    denominator,
                    args.rotated_box_direction_max,
                )
                if args.rotated_box_cuts
                else []
            )
            last_rotated_box_violations = rotated_box_violations
            triple_area_violations = (
                find_triple_area_violations(selected, cells, denominator)
                if args.triple_area_cuts
                else []
            )
            last_triple_area_violations = triple_area_violations
            distance_squeeze_violations = (
                find_distance_squeeze_violations(selected, cells, denominator)
                if args.distance_squeeze_cuts
                else []
            )
            last_distance_squeeze_violations = distance_squeeze_violations
            ordered_chain_violations = (
                find_ordered_chain_violations(
                    selected,
                    cells,
                    denominator,
                    args.ordered_chain_tolerance,
                    args.ordered_chain_max_violations,
                )
                if args.ordered_chain_cuts
                else []
            )
            last_ordered_chain_violations = ordered_chain_violations
            if (
                not violations
                and not rotated_box_violations
                and not triple_area_violations
                and not distance_squeeze_violations
                and not ordered_chain_violations
            ):
                if args.center_search:
                    center_search_result = search_center_feasible_model(
                        selected,
                        cells,
                        denominator,
                        args.center_search_starts,
                        args.center_search_tolerance,
                    )
                    last_center_search_result = center_search_result
                    if recorder is not None:
                        recorder.event(
                            "center_search",
                            {
                                "selected": selected,
                                "result": center_search_payload(center_search_result),
                            },
                        )
                    if (
                        center_search_result.status == "feasible"
                        and not args.corner_sat_cuts
                        and not args.orientation_cell_cuts
                    ):
                        status = "sat"
                        break
                if args.corner_sat_cuts:
                    corner_sat_check = check_corner_sat_feasibility(
                        selected,
                        cells,
                        denominator,
                        args,
                    )
                    last_corner_sat_check = corner_sat_check
                    if corner_sat_check.status == "unsat":
                        with clause_group(
                            solver,
                            "lazy_corner_sat_cut",
                            {
                                "selected": selected,
                                "minimized_subset": list(
                                    corner_sat_check.minimized_subset
                                ),
                            },
                        ):
                            lazy_corner_sat_cuts += add_corner_sat_cut(
                                solver, corner_sat_check.minimized_subset
                            )
                        continue
                if args.orientation_cell_cuts:
                    report_progress("orientation-check-start", force=True)
                    orientation_check = check_orientation_cell_feasibility(
                        selected,
                        cells,
                        denominator,
                        orientation_container,
                        args.orientation_checker,
                        args.orientation_cell_max_nodes,
                        args.orientation_cell_max_depth,
                        args.orientation_cell_position_branch_weight,
                        lambda: report_progress("orientation-check-running"),
                    )
                    last_orientation_cell_check = orientation_check
                    report_progress(
                        "orientation-check-"
                        f"{orientation_check.status}"
                        + (
                            f" nodes={orientation_check.nodes}"
                            if orientation_check.nodes is not None
                            else ""
                        ),
                        force=True,
                    )
                    if recorder is not None:
                        recorder.event(
                            "orientation_cell_check",
                            {
                                "selected": selected,
                                "result": orientation_cell_check_payload(
                                    orientation_check
                                ),
                            },
                        )
                    if orientation_check.status == "infeasible":
                        if args.orientation_box_cuts:
                            box_data = orientation_box_groups(
                                selected, cells, columns, denominator
                            )
                            if box_data is not None:
                                box_groups, box_payload = box_data
                                box_check = check_orientation_payload_feasibility(
                                    box_payload,
                                    orientation_container,
                                    args.orientation_checker,
                                    args.orientation_box_max_nodes,
                                    args.orientation_box_max_depth,
                                    orientation_family_position_branch_weight,
                                    lambda: report_progress(
                                        "orientation-box-check-running"
                                    ),
                                )
                                last_orientation_box_check = box_check
                                if box_check.status == "infeasible":
                                    with clause_group(
                                        solver,
                                        "lazy_orientation_box_cut",
                                        {
                                            "selected": selected,
                                            "groups": box_groups,
                                            "violation_details": orientation_cell_check_payload(
                                                box_check
                                            ),
                                        },
                                    ):
                                        lazy_orientation_box_cuts += add_orientation_box_cut(
                                            solver, vpool, box_groups
                                        )
                                    continue
                                if box_check.status == "error":
                                    status = "orientation_checker_error"
                                    break
                        if args.orientation_row_sweep_cuts:
                            row_cuts_added = 0
                            for row_groups, row_payload, row_info in (
                                orientation_row_sweep_group_candidates(
                                    selected,
                                    cells,
                                    columns,
                                    rows,
                                    denominator,
                                    args.orientation_row_sweep_edge_pair_cuts,
                                )
                            ):
                                row_check = check_orientation_payload_feasibility(
                                    row_payload,
                                    orientation_container,
                                    args.orientation_checker,
                                    args.orientation_box_max_nodes,
                                    args.orientation_box_max_depth,
                                    orientation_family_position_branch_weight,
                                    lambda: report_progress(
                                        "orientation-row-check-running"
                                    ),
                                )
                                last_orientation_box_check = row_check
                                if row_check.status == "infeasible":
                                    with clause_group(
                                        solver,
                                        "lazy_orientation_row_sweep_cut",
                                        {
                                            "selected": selected,
                                            "groups": row_groups,
                                            "sweep": row_info,
                                            "violation_details": orientation_cell_check_payload(
                                                row_check
                                            ),
                                        },
                                    ):
                                        lazy_orientation_row_sweep_cuts += add_orientation_box_cut(
                                            solver, vpool, row_groups
                                        )
                                    row_cuts_added += 1
                                    if (
                                        row_cuts_added
                                        >= args.orientation_row_sweep_max_cuts_per_model
                                    ):
                                        break
                                if row_check.status == "error":
                                    status = "orientation_checker_error"
                                    break
                            if row_cuts_added:
                                continue
                            if status == "orientation_checker_error":
                                break
                        if args.orientation_side_zigzag_cuts:
                            side_data = orientation_side_zigzag_groups(
                                selected,
                                cells,
                                columns,
                                rows,
                                denominator,
                                args.orientation_side_zigzag_x_pad,
                                args.orientation_side_zigzag_y_pad,
                            )
                            if side_data is not None:
                                side_groups, side_payload = side_data
                                side_check = check_orientation_payload_feasibility(
                                    side_payload,
                                    orientation_container,
                                    args.orientation_checker,
                                    args.orientation_box_max_nodes,
                                    args.orientation_box_max_depth,
                                    orientation_family_position_branch_weight,
                                    lambda: report_progress(
                                        "orientation-side-check-running"
                                    ),
                                )
                                last_orientation_box_check = side_check
                                if side_check.status == "infeasible":
                                    with clause_group(
                                        solver,
                                        "lazy_orientation_side_zigzag_cut",
                                        {
                                            "selected": selected,
                                            "groups": side_groups,
                                            "violation_details": orientation_cell_check_payload(
                                                side_check
                                            ),
                                        },
                                    ):
                                        lazy_orientation_side_zigzag_cuts += add_orientation_box_cut(
                                            solver, vpool, side_groups
                                        )
                                    continue
                                if side_check.status == "error":
                                    status = "orientation_checker_error"
                                    break
                        with clause_group(
                            solver,
                            "lazy_orientation_cell_cut",
                            {
                                "selected": selected,
                                "translate_cuts": args.orientation_cell_translate_cuts,
                                "violation_details": orientation_cell_check_payload(
                                    orientation_check
                                ),
                            },
                        ):
                            lazy_orientation_cell_cuts += add_orientation_cell_cut(
                                solver,
                                selected,
                                cells,
                                columns,
                                rows,
                                args.orientation_cell_translate_cuts,
                            )
                        report_progress("orientation-cut-added", force=True)
                        continue
                    if orientation_check.status == "error":
                        status = "orientation_checker_error"
                        break
                if args.interval_center_cuts:
                    center_check = check_center_interval_feasibility(
                        selected,
                        cells,
                        denominator,
                        args.interval_center_resolution_depth,
                        args.interval_center_max_nodes,
                    )
                    last_center_interval_check = center_check
                    if center_check.status == "infeasible":
                        with clause_group(
                            solver,
                            "lazy_interval_center_cut",
                            {"selected": selected},
                        ):
                            lazy_interval_center_cuts += add_center_interval_cut(
                                solver, selected
                            )
                        continue
                status = "sat"
                break
            with clause_group(
                solver,
                "lazy_atlas_cut",
                {
                    "selected": selected,
                    "cut_mode": args.cut_mode,
                    "violations": len(violations),
                    "violation_details": [
                        {
                            "subset": list(violation.subset),
                            "width_index": violation.width_index,
                            "height_index": violation.height_index,
                            "upper": violation.upper,
                            "overage": violation.overage,
                        }
                        for violation in violations
                    ],
                },
            ):
                lazy_atlas_cuts += add_violation_cuts(
                    solver,
                    vpool,
                    violations,
                    cells,
                    columns,
                    args.cut_mode,
                )
            with clause_group(
                solver,
                "lazy_rotated_box_cut",
                {
                    "selected": selected,
                    "cut_mode": args.cut_mode,
                    "violations": len(rotated_box_violations),
                    "violation_details": [
                        {
                            "subset": list(violation.subset),
                            "direction": list(violation.direction),
                            "axis_interval": [
                                violation.axis_min,
                                violation.axis_max,
                            ],
                            "perp_interval": [
                                violation.perp_min,
                                violation.perp_max,
                            ],
                            "width_index": violation.width_index,
                            "height_index": violation.height_index,
                            "upper": violation.upper,
                            "overage": violation.overage,
                        }
                        for violation in rotated_box_violations
                    ],
                },
            ):
                lazy_rotated_box_cuts += add_rotated_box_cuts(
                    solver,
                    vpool,
                    rotated_box_violations,
                    cells,
                    args.cut_mode,
                )
            with clause_group(
                solver,
                "lazy_triple_area_cut",
                {
                    "selected": selected,
                    "violations": len(triple_area_violations),
                    "violation_details": [
                        {
                            "subset": list(violation.subset),
                            "max_area": str(
                                Fraction(
                                    violation.max_area_numerator,
                                    violation.max_area_denominator,
                                )
                            ),
                            "max_pair_distance_squared": [
                                str(distance)
                                for distance in violation.max_pair_distance_squared
                            ],
                        }
                        for violation in triple_area_violations
                    ],
                },
            ):
                lazy_triple_area_cuts += add_triple_area_cuts(
                    solver,
                    triple_area_violations,
                )
            with clause_group(
                solver,
                "lazy_distance_squeeze_cut",
                {
                    "selected": selected,
                    "violations": len(distance_squeeze_violations),
                    "violation_details": [
                        {
                            "subset": list(violation.subset),
                            "pivot": violation.pivot,
                            "axis": violation.axis,
                            "lower": sqrt_bound_payload(
                                violation.lower, denominator
                            ),
                            "upper": sqrt_bound_payload(
                                violation.upper, denominator
                            ),
                        }
                        for violation in distance_squeeze_violations
                    ],
                },
            ):
                lazy_distance_squeeze_cuts += add_distance_squeeze_cuts(
                    solver,
                    distance_squeeze_violations,
                )
            with clause_group(
                solver,
                "lazy_ordered_chain_cut",
                {
                    "selected": selected,
                    "violations": len(ordered_chain_violations),
                    "batch_cuts": args.ordered_chain_batch_cuts,
                    "violation_details": [
                        {
                            "subset": list(violation.subset),
                            "required_span": violation.required_span,
                            "available_span": violation.available_span,
                            "excess": violation.excess,
                        }
                        for violation in ordered_chain_violations
                    ],
                },
            ):
                lazy_ordered_chain_cuts += add_ordered_chain_cuts(
                    solver,
                    ordered_chain_violations,
                    cells,
                    columns,
                    denominator,
                    args.ordered_chain_tolerance,
                    args.ordered_chain_batch_cuts,
                    args.ordered_chain_batch_max_clauses,
                    args.ordered_chain_batch_radius,
                )
            report_progress("cuts-added")
        else:
            status = "iteration_limit"

        lazy_geometric_cuts = (
            lazy_triple_area_cuts
            + lazy_distance_squeeze_cuts
            + lazy_ordered_chain_cuts
            + lazy_interval_center_cuts
            + lazy_corner_sat_cuts
            + lazy_orientation_cell_cuts
            + lazy_orientation_box_cuts
            + lazy_orientation_row_sweep_cuts
            + lazy_orientation_side_zigzag_cuts
        )
        result: dict[str, object] = {
            "status": status,
            "a": args.a,
            "b": args.b,
            "n": args.n,
            "grid": args.grid,
            "columns": columns,
            "rows": rows,
            "variables": variable_count,
            "solver": args.solver,
            "atlas_path": str(args.atlas_path),
            "atlas_sha256": atlas_sha256,
            "ignore_full_atlas_upper": args.ignore_full_atlas_upper,
            "cut_mode": args.cut_mode,
            "max_iterations": args.max_iterations,
            "max_pair_clauses": args.max_pair_clauses,
            "triple_area_cuts": args.triple_area_cuts,
            "distance_squeeze_cuts": args.distance_squeeze_cuts,
            "ordered_chain_cuts": args.ordered_chain_cuts,
            "ordered_chain_tolerance": args.ordered_chain_tolerance,
            "ordered_chain_max_violations": args.ordered_chain_max_violations,
            "ordered_chain_batch_cuts": args.ordered_chain_batch_cuts,
            "ordered_chain_batch_max_clauses": args.ordered_chain_batch_max_clauses,
            "ordered_chain_batch_radius": args.ordered_chain_batch_radius,
            "interval_center_cuts": args.interval_center_cuts,
            "interval_center_resolution_depth": args.interval_center_resolution_depth,
            "interval_center_max_nodes": args.interval_center_max_nodes,
            "corner_sat_cuts": args.corner_sat_cuts,
            "corner_grid": args.corner_grid,
            "corner_grid_floor": args.corner_grid_floor,
            "corner_center_subdivisions": args.corner_center_subdivisions,
            "corner_sat_max_corner_cells_per_center": args.corner_sat_max_corner_cells_per_center,
            "corner_sat_max_pair_checks": args.corner_sat_max_pair_checks,
            "corner_sat_minimize": args.corner_sat_minimize,
            "corner_local_search_starts": args.corner_local_search_starts,
            "corner_local_search_tolerance": args.corner_local_search_tolerance,
            "orientation_cell_cuts": args.orientation_cell_cuts,
            "orientation_checker": args.orientation_checker,
            "orientation_cell_max_nodes": args.orientation_cell_max_nodes,
            "orientation_cell_max_depth": args.orientation_cell_max_depth,
            "orientation_cell_position_branch_weight": args.orientation_cell_position_branch_weight,
            "orientation_family_position_branch_weight": args.orientation_family_position_branch_weight,
            "orientation_cell_translate_cuts": args.orientation_cell_translate_cuts,
            "orientation_container": orientation_container,
            "orientation_box_cuts": args.orientation_box_cuts,
            "orientation_box_max_nodes": args.orientation_box_max_nodes,
            "orientation_box_max_depth": args.orientation_box_max_depth,
            "orientation_row_sweep_cuts": args.orientation_row_sweep_cuts,
            "orientation_row_sweep_edge_pair_cuts": args.orientation_row_sweep_edge_pair_cuts,
            "orientation_row_sweep_max_cuts_per_model": args.orientation_row_sweep_max_cuts_per_model,
            "orientation_side_zigzag_cuts": args.orientation_side_zigzag_cuts,
            "orientation_side_zigzag_x_pad": args.orientation_side_zigzag_x_pad,
            "orientation_side_zigzag_y_pad": args.orientation_side_zigzag_y_pad,
            "center_search": args.center_search,
            "center_search_starts": args.center_search_starts,
            "center_search_tolerance": args.center_search_tolerance,
            "edge_strips": args.edge_strips,
            "edge_constraints": edge_constraints,
            "exactly_clauses": exactly_clauses,
            "pairwise_clauses": pairwise_clauses,
            "lazy_atlas_cuts": lazy_atlas_cuts,
            "rotated_box_cuts": args.rotated_box_cuts,
            "rotated_box_direction_max": args.rotated_box_direction_max,
            "lazy_rotated_box_cuts": lazy_rotated_box_cuts,
            "lazy_triple_area_cuts": lazy_triple_area_cuts,
            "lazy_distance_squeeze_cuts": lazy_distance_squeeze_cuts,
            "lazy_ordered_chain_cuts": lazy_ordered_chain_cuts,
            "lazy_interval_center_cuts": lazy_interval_center_cuts,
            "lazy_corner_sat_cuts": lazy_corner_sat_cuts,
            "lazy_orientation_cell_cuts": lazy_orientation_cell_cuts,
            "lazy_orientation_box_cuts": lazy_orientation_box_cuts,
            "lazy_orientation_row_sweep_cuts": lazy_orientation_row_sweep_cuts,
            "lazy_orientation_side_zigzag_cuts": lazy_orientation_side_zigzag_cuts,
            "lazy_geometric_cuts": lazy_geometric_cuts,
            "lazy_cuts": lazy_atlas_cuts + lazy_rotated_box_cuts + lazy_geometric_cuts,
            "cegar_iterations": cegar_iterations,
            "elapsed_seconds": time.monotonic() - started,
            "solver_stats": solver.accum_stats(),
        }
        if status == "unsat":
            result["certificate_kind"] = "sat_unsat_run_v1"
            result["target_upper_bound"] = args.n - 1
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
        if last_orientation_box_check is not None:
            result["last_orientation_box_check"] = orientation_cell_check_payload(
                last_orientation_box_check
            )
        if last_center_search_result is not None:
            result["center_search_result"] = center_search_payload(last_center_search_result)
        if status in {"sat", "iteration_limit"} and last_model is not None:
            result["selected_cells"] = model_payload(last_model, cells, denominator)
        if last_violations:
            result["last_violations"] = [
                {
                    "subset": list(violation.subset),
                    "width_index": violation.width_index,
                    "height_index": violation.height_index,
                    "upper": violation.upper,
                    "overage": violation.overage,
                }
                for violation in last_violations[: args.report_violations]
            ]
        if last_rotated_box_violations:
            result["last_rotated_box_violations"] = [
                {
                    "subset": list(violation.subset),
                    "direction": list(violation.direction),
                    "axis_interval": [violation.axis_min, violation.axis_max],
                    "perp_interval": [violation.perp_min, violation.perp_max],
                    "width_index": violation.width_index,
                    "height_index": violation.height_index,
                    "upper": violation.upper,
                    "overage": violation.overage,
                }
                for violation in last_rotated_box_violations[: args.report_violations]
            ]
        if last_triple_area_violations:
            result["last_triple_area_violations"] = [
                {
                    "subset": list(violation.subset),
                    "max_area": str(
                        Fraction(
                            violation.max_area_numerator,
                            violation.max_area_denominator,
                        )
                    ),
                    "max_pair_distance_squared": [
                        str(distance)
                        for distance in violation.max_pair_distance_squared
                    ],
                }
                for violation in last_triple_area_violations[: args.report_violations]
            ]
        if last_distance_squeeze_violations:
            result["last_distance_squeeze_violations"] = [
                {
                    "subset": list(violation.subset),
                    "pivot": violation.pivot,
                    "axis": violation.axis,
                    "lower": sqrt_bound_payload(violation.lower, denominator),
                    "upper": sqrt_bound_payload(violation.upper, denominator),
                }
                for violation in last_distance_squeeze_violations[: args.report_violations]
            ]
        if last_ordered_chain_violations:
            result["last_ordered_chain_violations"] = [
                {
                    "subset": list(violation.subset),
                    "required_span": violation.required_span,
                    "available_span": violation.available_span,
                    "excess": violation.excess,
                }
                for violation in last_ordered_chain_violations[: args.report_violations]
            ]
        if recorder is not None:
            proof_summary = recorder.finalize(result)
            result["structured_proof"] = proof_summary
            if args.pysat_proof and status == "unsat":
                proof = raw_solver.get_proof() or []
                pysat_proof_path = recorder.proof_dir / "pysat.drup"
                with pysat_proof_path.open("w") as file:
                    for line in proof:
                        file.write(line)
                        file.write("\n")
                result["pysat_proof"] = {
                    "path": str(pysat_proof_path),
                    "lines": len(proof),
                    "solver": args.solver,
                }
            if args.cadical_proof and status == "unsat":
                result["cadical_proof"] = run_cadical_proof(
                    args.cadical_path,
                    recorder.cnf_path,
                    recorder.proof_dir / "cadical.drat",
                )
        return result


def write_result(path: Path, result: dict[str, object]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp_path = path.with_suffix(path.suffix + ".tmp")
    with tmp_path.open("w") as file:
        json.dump(result, file, indent=2, sort_keys=True)
        file.write("\n")
    tmp_path.replace(path)


def run_cadical_proof(
    cadical_path: str, cnf_path: Path, proof_path: Path
) -> dict[str, object]:
    proof_path.parent.mkdir(parents=True, exist_ok=True)
    started = time.monotonic()
    result = subprocess.run(
        [
            cadical_path,
            "--binary=false",
            "-q",
            str(cnf_path),
            str(proof_path),
        ],
        check=False,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )
    output = result.stdout.strip()
    if result.returncode != 20:
        raise SystemExit(
            "CaDiCaL proof pass did not return UNSAT status 20; "
            f"return code {result.returncode}, output:\n{output}"
        )
    return {
        "path": str(proof_path),
        "format": "text_drat",
        "cadical_path": cadical_path,
        "returncode": result.returncode,
        "bytes": proof_path.stat().st_size,
        "elapsed_seconds": time.monotonic() - started,
        "output": output,
    }


def slug_value(value: object) -> str:
    replacements = {
        ".": "p",
        "/": "over",
        "-": "m",
        "+": "",
    }
    parts: list[str] = []
    for char in str(value).strip():
        if char.isalnum():
            parts.append(char)
        else:
            parts.append(replacements.get(char, "_"))
    return "".join(parts).strip("_")


def classified_result_path(
    result: dict[str, object],
    certificate_dir: Path,
    s_certificate_dir: Path,
    survivor_dir: Path,
) -> Path:
    status = result.get("status")
    orientation_container = result.get("orientation_container")
    if isinstance(orientation_container, dict):
        container_a = orientation_container.get("a")
        container_b = orientation_container.get("b")
        filename = (
            f"{slug_value(container_a)}x{slug_value(container_b)}"
            f"-n{int(result['n'])}-center"
            f"{slug_value(result['a'])}x{slug_value(result['b'])}"
            f"-grid{slug_value(result['grid'])}.json"
        )
    else:
        filename = (
            f"{slug_value(result['a'])}x{slug_value(result['b'])}"
            f"-n{int(result['n'])}-grid{slug_value(result['grid'])}.json"
        )
    if status == "sat":
        return survivor_dir / filename
    if status == "unsat":
        if result.get("reason") == "atlas_full_rectangle":
            raise SystemExit(
                "refusing to save a circular atlas_full_rectangle result as a "
                "SAT certificate"
            )
        if isinstance(orientation_container, dict):
            return s_certificate_dir / filename
        return certificate_dir / filename
    raise SystemExit(
        "--save-classified only supports sat or unsat results; "
        f"got status {status!r}"
    )


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Try to refute an N-square packing via a targeted SAT abstraction."
    )
    parser.add_argument("--a", required=True, help="rectangle width")
    parser.add_argument("--b", required=True, help="rectangle height")
    parser.add_argument("--n", required=True, type=int, help="target number of centers")
    parser.add_argument("--grid", default="0.05", help="cell side length; must be < sqrt(1/2)")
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
    parser.add_argument("--max-iterations", type=int, default=1000)
    parser.add_argument("--max-pair-clauses", type=int, default=5_000_000)
    parser.add_argument(
        "--cut-mode",
        choices=["exact", "box"],
        default="exact",
        help="lazy cut type: exact blocks the selected subset; box adds an at-most atlas cut",
    )
    parser.add_argument(
        "--rotated-box-cuts",
        action=argparse.BooleanOptionalAction,
        default=False,
        help=(
            "also query atlas upper bounds for rotated bounding boxes of "
            "selected subsets"
        ),
    )
    parser.add_argument(
        "--rotated-box-direction-max",
        type=int,
        default=6,
        help=(
            "largest integer component used for primitive rotated-box "
            "directions when --rotated-box-cuts is enabled"
        ),
    )
    parser.add_argument(
        "--edge-strips",
        action=argparse.BooleanOptionalAction,
        default=True,
        help="require occupied edge strips when atlas upper bounds justify minimality",
    )
    parser.add_argument(
        "--triple-area-cuts",
        action=argparse.BooleanOptionalAction,
        default=True,
        help="lazily cut triples ruled out by the center-area lemma",
    )
    parser.add_argument(
        "--distance-squeeze-cuts",
        action=argparse.BooleanOptionalAction,
        default=True,
        help="lazily cut triples whose distance requirements force incompatible coordinate bounds",
    )
    parser.add_argument(
        "--ordered-chain-cuts",
        action=argparse.BooleanOptionalAction,
        default=True,
        help=(
            "lazily cut vertically ordered cell chains whose pairwise distance "
            "requirements force more vertical span than the cells allow"
        ),
    )
    parser.add_argument(
        "--ordered-chain-tolerance",
        type=float,
        default=1e-12,
        help="floating tolerance for ordered-chain cuts",
    )
    parser.add_argument(
        "--ordered-chain-max-violations",
        type=int,
        default=32,
        help="maximum ordered-chain violations extracted from one SAT model",
    )
    parser.add_argument(
        "--ordered-chain-batch-cuts",
        action=argparse.BooleanOptionalAction,
        default=True,
        help=(
            "when an ordered chain is impossible, also cut other chains using "
            "the same y rows and nearby x columns"
        ),
    )
    parser.add_argument(
        "--ordered-chain-batch-max-clauses",
        type=int,
        default=200_000,
        help="maximum ordered-chain clauses added from one SAT model",
    )
    parser.add_argument(
        "--ordered-chain-batch-radius",
        type=int,
        default=-1,
        help=(
            "x-cell radius for batched ordered-chain cuts; negative means all "
            "columns if the clause budget allows it"
        ),
    )
    parser.add_argument(
        "--interval-center-cuts",
        action=argparse.BooleanOptionalAction,
        default=True,
        help="try exact interval branch-and-bound cuts on otherwise surviving center models",
    )
    parser.add_argument(
        "--interval-center-resolution-depth",
        type=int,
        default=8,
        help="binary refinement depth for interval center cuts",
    )
    parser.add_argument(
        "--interval-center-max-nodes",
        type=int,
        default=50_000,
        help="node budget for each interval center cut attempt",
    )
    parser.add_argument(
        "--corner-sat-cuts",
        action=argparse.BooleanOptionalAction,
        default=False,
        help=(
            "lazily run a finite privileged-corner SAT check on otherwise "
            "surviving center-cell models, cutting models whose corner SAT is UNSAT"
        ),
    )
    parser.add_argument(
        "--corner-grid",
        default="0",
        help=(
            "corner-cell side length for --corner-sat-cuts; 0 uses "
            "max(center grid, --corner-grid-floor)"
        ),
    )
    parser.add_argument(
        "--corner-grid-floor",
        type=float,
        default=0.05,
        help="minimum auto corner-cell side length when --corner-grid=0",
    )
    parser.add_argument(
        "--corner-center-subdivisions",
        type=int,
        default=1,
        help=(
            "subdivide each selected SAT center cell this many ways per axis "
            "inside the corner SAT layer"
        ),
    )
    parser.add_argument(
        "--corner-sat-max-corner-cells-per-center",
        type=int,
        default=5_000,
        help="budget for privileged-corner cells generated for one selected center",
    )
    parser.add_argument(
        "--corner-sat-max-pair-checks",
        type=int,
        default=5_000_000,
        help="budget for pairwise corner-cell incompatibility checks per model",
    )
    parser.add_argument(
        "--corner-sat-minimize",
        action=argparse.BooleanOptionalAction,
        default=True,
        help="greedily minimize a corner-SAT-UNSAT selected-center subset before cutting",
    )
    parser.add_argument(
        "--corner-local-search-starts",
        type=int,
        default=2,
        help="SLSQP starts from a corner-SAT survivor; 0 records only the corner seed",
    )
    parser.add_argument(
        "--corner-local-search-tolerance",
        type=float,
        default=1e-9,
        help="overlap tolerance for the diagnostic local search from a corner-SAT survivor",
    )
    parser.add_argument(
        "--orientation-cell-cuts",
        action=argparse.BooleanOptionalAction,
        default=False,
        help=(
            "lazily call the Rust interval checker to cut SAT cell models that "
            "cannot realize actual rotated unit-square orientations"
        ),
    )
    parser.add_argument(
        "--orientation-checker",
        default="target/release/check-cell-packing",
        help="path to the check-cell-packing binary used by --orientation-cell-cuts",
    )
    parser.add_argument(
        "--orientation-cell-max-nodes",
        type=int,
        default=500_000,
        help="node budget for each orientation cell check",
    )
    parser.add_argument(
        "--orientation-cell-max-depth",
        type=int,
        default=80,
        help="branch depth limit for each orientation cell check",
    )
    parser.add_argument(
        "--orientation-cell-position-branch-weight",
        type=float,
        default=10.0,
        help=(
            "position interval weight passed to check-cell-packing when "
            "--orientation-cell-cuts is enabled"
        ),
    )
    parser.add_argument(
        "--orientation-family-position-branch-weight",
        type=float,
        default=0.0,
        help=(
            "position interval weight for broadened orientation family checks; "
            "nonpositive reuses --orientation-cell-position-branch-weight"
        ),
    )
    parser.add_argument(
        "--orientation-container",
        help=(
            "optional containing rectangle A,B for orientation checks; selected "
            "cell centers are interpreted after adding --orientation-container-offset"
        ),
    )
    parser.add_argument(
        "--orientation-container-offset",
        default="0,0",
        help=(
            "x,y offset added to selected center-cell coordinates before "
            "checking containment in --orientation-container"
        ),
    )
    parser.add_argument(
        "--orientation-cell-translate-cuts",
        action=argparse.BooleanOptionalAction,
        default=False,
        help=(
            "when an orientation cell model is infeasible, also cut all uniform "
            "grid translations of that selected cell pattern"
        ),
    )
    parser.add_argument(
        "--orientation-box-cuts",
        action=argparse.BooleanOptionalAction,
        default=False,
        help=(
            "after an exact orientation-cell cut, try a broader row/edge box "
            "orientation check and add a cardinality cut if it is infeasible"
        ),
    )
    parser.add_argument(
        "--orientation-box-max-nodes",
        type=int,
        default=300_000,
        help="node budget for each broadened orientation box check",
    )
    parser.add_argument(
        "--orientation-box-max-depth",
        type=int,
        default=150,
        help="branch depth limit for each broadened orientation box check",
    )
    parser.add_argument(
        "--orientation-row-sweep-cuts",
        action=argparse.BooleanOptionalAction,
        default=False,
        help=(
            "after an exact orientation-cell cut, try broadening one selected "
            "cell to its whole horizontal grid row and add a cardinality cut "
            "if that row-sweep family is infeasible"
        ),
    )
    parser.add_argument(
        "--orientation-row-sweep-max-cuts-per-model",
        type=int,
        default=1,
        help="maximum row-sweep family cuts to add from one exact orientation-infeasible model",
    )
    parser.add_argument(
        "--orientation-row-sweep-edge-pair-cuts",
        action=argparse.BooleanOptionalAction,
        default=False,
        help=(
            "when row-sweep cuts are enabled, first try broadening both selected "
            "edge-row cells together before trying single-row sweep families"
        ),
    )
    parser.add_argument(
        "--orientation-side-zigzag-cuts",
        action=argparse.BooleanOptionalAction,
        default=False,
        help=(
            "after an exact orientation-cell cut on an alternating side pattern, "
            "try a side-band/row-band orientation check and add a cardinality "
            "cut if it is infeasible"
        ),
    )
    parser.add_argument(
        "--orientation-side-zigzag-x-pad",
        type=int,
        default=1,
        help="number of extra grid columns to include inward from each selected side cell",
    )
    parser.add_argument(
        "--orientation-side-zigzag-y-pad",
        type=int,
        default=0,
        help="number of extra grid rows to include around each selected side cell",
    )
    parser.add_argument(
        "--center-search",
        action=argparse.BooleanOptionalAction,
        default=True,
        help="run a numerical center-feasibility search for surviving SAT models",
    )
    parser.add_argument(
        "--center-search-starts",
        type=int,
        default=4,
        help="number of deterministic starts for the numerical center search",
    )
    parser.add_argument(
        "--center-search-tolerance",
        type=float,
        default=1e-9,
        help="negative distance-squared margin tolerated by the diagnostic center search",
    )
    parser.add_argument("--report-violations", type=int, default=20)
    parser.add_argument(
        "--progress-interval",
        type=float,
        default=15.0,
        help=(
            "seconds between progress reports on stderr; set to 0 to disable"
        ),
    )
    parser.add_argument("--out", type=Path)
    parser.add_argument(
        "--proof-dir",
        type=Path,
        help=(
            "write a structured proof workbench directory containing the final "
            "CNF, clause provenance JSONL, events JSONL, and cell map"
        ),
    )
    parser.add_argument(
        "--pysat-proof",
        action="store_true",
        help=(
            "ask the PySAT solver for a DRUP proof and write it under "
            "--proof-dir when the final status is UNSAT"
        ),
    )
    parser.add_argument(
        "--cadical-proof",
        action="store_true",
        help=(
            "after an UNSAT run with --proof-dir, run standalone CaDiCaL on the "
            "final CNF and write a text DRAT proof"
        ),
    )
    parser.add_argument(
        "--cadical-path",
        default="cadical",
        help="standalone CaDiCaL binary used by --cadical-proof",
    )
    parser.add_argument(
        "--save-classified",
        action="store_true",
        help=(
            "also save sat results under the survivor directory and non-circular "
            "unsat results under the certificate directory"
        ),
    )
    parser.add_argument(
        "--certificate-dir",
        type=Path,
        default=Path("sat/certificates"),
        help="directory used by --save-classified for N_max unsat results",
    )
    parser.add_argument(
        "--s-certificate-dir",
        type=Path,
        default=Path("s_witnesses/sat_certificates"),
        help=(
            "directory used by --save-classified for unsat results with "
            "--orientation-container"
        ),
    )
    parser.add_argument(
        "--survivor-dir",
        type=Path,
        default=Path("sat/survivors"),
        help="directory used by --save-classified for sat results",
    )
    args = parser.parse_args()
    corner_grid = parse_fraction(args.corner_grid, "--corner-grid")
    if corner_grid < 0:
        raise SystemExit("--corner-grid must be nonnegative")
    args.corner_grid_value = float(corner_grid)
    if args.corner_grid_floor <= 0.0:
        raise SystemExit("--corner-grid-floor must be positive")
    if args.corner_center_subdivisions <= 0:
        raise SystemExit("--corner-center-subdivisions must be positive")
    if args.ordered_chain_max_violations <= 0:
        raise SystemExit("--ordered-chain-max-violations must be positive")
    if args.ordered_chain_batch_max_clauses <= 0:
        raise SystemExit("--ordered-chain-batch-max-clauses must be positive")
    if args.rotated_box_direction_max < 0:
        raise SystemExit("--rotated-box-direction-max must be nonnegative")
    if args.orientation_row_sweep_max_cuts_per_model <= 0:
        raise SystemExit("--orientation-row-sweep-max-cuts-per-model must be positive")
    if args.orientation_side_zigzag_x_pad < 0:
        raise SystemExit("--orientation-side-zigzag-x-pad must be nonnegative")
    if args.orientation_side_zigzag_y_pad < 0:
        raise SystemExit("--orientation-side-zigzag-y-pad must be nonnegative")
    if args.progress_interval < 0:
        raise SystemExit("--progress-interval must be nonnegative")
    if (args.pysat_proof or args.cadical_proof) and args.proof_dir is None:
        raise SystemExit("--pysat-proof and --cadical-proof require --proof-dir")

    result = solve(args)
    print(
        "{status}: grid={columns}x{rows}, vars={variables}, "
        "pairwise={pairwise}, iterations={iterations}, lazy_cuts={cuts} "
        "(atlas={atlas_cuts}, rotated={rotated_cuts}, "
        "area={area_cuts}, squeeze={squeeze_cuts}, chain={chain_cuts}, "
        "interval={interval_cuts}, corner={corner_cuts}, "
        "orientation={orientation_cuts}, orientation_box={orientation_box_cuts}, "
        "orientation_row={orientation_row_cuts}, "
        "orientation_side={orientation_side_cuts}), "
        "elapsed={elapsed:.3f}s".format(
            status=result["status"],
            columns=result.get("columns", "-"),
            rows=result.get("rows", "-"),
            variables=result.get("variables", "-"),
            pairwise=result.get("pairwise_clauses", 0),
            iterations=result.get("cegar_iterations", 0),
            cuts=result.get("lazy_cuts", 0),
            atlas_cuts=result.get("lazy_atlas_cuts", 0),
            rotated_cuts=result.get("lazy_rotated_box_cuts", 0),
            area_cuts=result.get("lazy_triple_area_cuts", 0),
            squeeze_cuts=result.get("lazy_distance_squeeze_cuts", 0),
            chain_cuts=result.get("lazy_ordered_chain_cuts", 0),
            interval_cuts=result.get("lazy_interval_center_cuts", 0),
            corner_cuts=result.get("lazy_corner_sat_cuts", 0),
            orientation_cuts=result.get("lazy_orientation_cell_cuts", 0),
            orientation_box_cuts=result.get("lazy_orientation_box_cuts", 0),
            orientation_row_cuts=result.get("lazy_orientation_row_sweep_cuts", 0),
            orientation_side_cuts=result.get("lazy_orientation_side_zigzag_cuts", 0),
            elapsed=float(result["elapsed_seconds"]),
        )
    )
    if args.out is not None:
        write_result(args.out, result)
        print(f"wrote {args.out}")
    if args.save_classified:
        classified_path = classified_result_path(
            result,
            args.certificate_dir,
            args.s_certificate_dir,
            args.survivor_dir,
        )
        write_result(classified_path, result)
        print(f"saved {result['status']} result to {classified_path}")


if __name__ == "__main__":
    main()
