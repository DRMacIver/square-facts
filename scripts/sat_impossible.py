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
* lazy cuts from the three-square center-area obstruction applied to triples of
  selected cells.
* lazy distance-squeeze cuts when two distance-from-one-cell requirements force
  incompatible coordinate bounds on a selected triple.

UNSAT is a rigorous obstruction relative to the trusted atlas bounds and the
solver result, but this first tool does not emit an independently checkable SAT
proof log.
"""

from __future__ import annotations

import argparse
import csv
import json
import math
import time
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from typing import Iterable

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


@dataclass(frozen=True)
class Cell:
    ix: int
    iy: int
    left: int
    right: int
    bottom: int
    top: int


@dataclass(frozen=True)
class Violation:
    subset: tuple[int, ...]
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

    denominator = lcm([a.denominator, b.denominator, grid.denominator])
    a_units = fraction_to_units(a, denominator)
    b_units = fraction_to_units(b, denominator)
    grid_units = fraction_to_units(grid, denominator)
    cells, columns, rows = build_cells(a_units, b_units, grid_units)
    variable_count = len(cells)
    variables = list(range(1, variable_count + 1))
    atlas = read_atlas(args.atlas_path)

    full_width_index = atlas_index(a_units, denominator)
    full_height_index = atlas_index(b_units, denominator)
    full_upper = atlas.upper_bound(full_width_index, full_height_index)
    if full_upper is not None and full_upper < args.n:
        return {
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
            "triple_area_cuts": args.triple_area_cuts,
            "distance_squeeze_cuts": args.distance_squeeze_cuts,
            "atlas_indices": [full_width_index, full_height_index],
            "atlas_upper": full_upper,
            "elapsed_seconds": time.monotonic() - started,
        }

    vpool = IDPool(start_from=variable_count + 1)
    with Solver(name=args.solver) as solver:
        exactly_clauses = add_exactly_n(solver, vpool, variables, args.n)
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

        cegar_iterations = 0
        lazy_atlas_cuts = 0
        lazy_triple_area_cuts = 0
        lazy_distance_squeeze_cuts = 0
        last_model: list[int] | None = None
        last_violations: list[Violation] = []
        last_triple_area_violations: list[TripleAreaViolation] = []
        last_distance_squeeze_violations: list[DistanceSqueezeViolation] = []
        status = "unknown"
        while cegar_iterations < args.max_iterations:
            cegar_iterations += 1
            if not solver.solve():
                status = "unsat"
                break

            selected = selected_variables(solver.get_model(), variable_count)
            if len(selected) != args.n:
                raise RuntimeError(
                    f"internal error: exactly-N encoding selected {len(selected)} cells"
                )
            last_model = selected
            violations = find_violations(selected, cells, atlas, denominator)
            last_violations = violations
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
            if not violations and not triple_area_violations and not distance_squeeze_violations:
                status = "sat"
                break
            lazy_atlas_cuts += add_violation_cuts(
                solver,
                vpool,
                violations,
                cells,
                columns,
                args.cut_mode,
            )
            lazy_triple_area_cuts += add_triple_area_cuts(
                solver,
                triple_area_violations,
            )
            lazy_distance_squeeze_cuts += add_distance_squeeze_cuts(
                solver,
                distance_squeeze_violations,
            )
        else:
            status = "iteration_limit"

        lazy_geometric_cuts = lazy_triple_area_cuts + lazy_distance_squeeze_cuts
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
            "cut_mode": args.cut_mode,
            "triple_area_cuts": args.triple_area_cuts,
            "distance_squeeze_cuts": args.distance_squeeze_cuts,
            "edge_strips": args.edge_strips,
            "edge_constraints": edge_constraints,
            "exactly_clauses": exactly_clauses,
            "pairwise_clauses": pairwise_clauses,
            "lazy_atlas_cuts": lazy_atlas_cuts,
            "lazy_triple_area_cuts": lazy_triple_area_cuts,
            "lazy_distance_squeeze_cuts": lazy_distance_squeeze_cuts,
            "lazy_geometric_cuts": lazy_geometric_cuts,
            "lazy_cuts": lazy_atlas_cuts + lazy_geometric_cuts,
            "cegar_iterations": cegar_iterations,
            "elapsed_seconds": time.monotonic() - started,
            "solver_stats": solver.accum_stats(),
        }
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
        return result


def write_result(path: Path, result: dict[str, object]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp_path = path.with_suffix(path.suffix + ".tmp")
    with tmp_path.open("w") as file:
        json.dump(result, file, indent=2, sort_keys=True)
        file.write("\n")
    tmp_path.replace(path)


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Try to refute an N-square packing via a targeted SAT abstraction."
    )
    parser.add_argument("--a", required=True, help="rectangle width")
    parser.add_argument("--b", required=True, help="rectangle height")
    parser.add_argument("--n", required=True, type=int, help="target number of centers")
    parser.add_argument("--grid", default="0.05", help="cell side length; must be < sqrt(1/2)")
    parser.add_argument("--atlas-path", type=Path, default=Path("atlas/bounds.csv"))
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
    parser.add_argument("--report-violations", type=int, default=20)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()

    result = solve(args)
    print(
        "{status}: grid={columns}x{rows}, vars={variables}, "
        "pairwise={pairwise}, iterations={iterations}, lazy_cuts={cuts} "
        "(atlas={atlas_cuts}, area={area_cuts}, squeeze={squeeze_cuts}), "
        "elapsed={elapsed:.3f}s".format(
            status=result["status"],
            columns=result.get("columns", "-"),
            rows=result.get("rows", "-"),
            variables=result.get("variables", "-"),
            pairwise=result.get("pairwise_clauses", 0),
            iterations=result.get("cegar_iterations", 0),
            cuts=result.get("lazy_cuts", 0),
            atlas_cuts=result.get("lazy_atlas_cuts", 0),
            area_cuts=result.get("lazy_triple_area_cuts", 0),
            squeeze_cuts=result.get("lazy_distance_squeeze_cuts", 0),
            elapsed=float(result["elapsed_seconds"]),
        )
    )
    if args.out is not None:
        write_result(args.out, result)
        print(f"wrote {args.out}")


if __name__ == "__main__":
    main()
