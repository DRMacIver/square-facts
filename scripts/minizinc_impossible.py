#!/usr/bin/env python3
"""Targeted MiniZinc workbench for center-cell packing experiments.

This is an opt-in experimental analogue of ``scripts/sat_impossible.py``.  It
keeps the same finite over-approximation idea, but gives the outer cell-choice
problem to a MiniZinc solver:

* one integer variable for each requested square center;
* symmetry breaking by sorting those variables in x-major cell order;
* conservative pairwise center-distance compatibility;
* optional atlas-derived edge-strip and x-order-statistic pruning;
* lazy cuts from the same center/geometric proof-mining checks used by the SAT
  workbench.

UNSAT is meaningful only because every generated MiniZinc constraint is a
necessary condition for any genuine packing represented by the grid cells.
"""

from __future__ import annotations

import argparse
import re
import subprocess
import tempfile
import time
from dataclasses import dataclass, field
from fractions import Fraction
from itertools import product
from pathlib import Path
from typing import Sequence

from sat_impossible import (
    Atlas,
    Cell,
    CenterIntervalCheck,
    CenterSearchResult,
    CornerSatCheck,
    DistanceSqueezeViolation,
    OrientationCellCheck,
    OrderedChainViolation,
    RotatedBoxViolation,
    TripleAreaViolation,
    Violation,
    atlas_index,
    build_cells,
    cell_for_var,
    cell_inside_rotated_box,
    cell_pair_incompatible,
    center_interval_check_payload,
    center_search_payload,
    check_center_interval_feasibility,
    check_corner_sat_feasibility,
    check_orientation_cell_feasibility,
    check_orientation_payload_feasibility,
    classified_result_path,
    corner_sat_check_payload,
    file_sha256,
    find_distance_squeeze_violations,
    find_ordered_chain_violations,
    find_rotated_box_violations,
    find_triple_area_violations,
    find_violations,
    fraction_to_units,
    lcm,
    model_payload,
    ordered_chain_batch_ranges,
    ordered_chain_violation_for_chain,
    orientation_box_groups,
    orientation_cell_check_payload,
    orientation_side_zigzag_groups,
    parse_fraction,
    parse_fraction_pair,
    read_atlas,
    same_cell_shape,
    search_center_feasible_model,
    sqrt_bound_payload,
    subset_box,
    var_for,
    write_result,
)


MINIZINC_MODEL = r"""
int: n;
int: num_cells;

array[1..num_cells] of int: x_order;
array[1..n] of set of int: allowed_cells;
array[1..(num_cells * num_cells)] of bool: compatible;

int: num_required_regions;
array[1..num_required_regions] of set of int: required_regions;

int: num_at_most_cuts;
array[1..num_at_most_cuts] of set of int: at_most_regions;
array[1..num_at_most_cuts] of int: at_most_bounds;

int: num_forbidden_subsets;
array[1..num_forbidden_subsets] of set of int: forbidden_subsets;

array[1..n] of var 1..num_cells: cell;

constraint forall(i in 1..n) (
    cell[i] in allowed_cells[i]
);

constraint forall(i in 1..(n - 1)) (
    x_order[cell[i]] < x_order[cell[i + 1]]
);

constraint forall(i, j in 1..n where i < j) (
    compatible[(cell[i] - 1) * num_cells + cell[j]]
);

constraint forall(r in 1..num_required_regions) (
    exists(i in 1..n) (cell[i] in required_regions[r])
);

constraint forall(c in 1..num_at_most_cuts) (
    sum(i in 1..n) (bool2int(cell[i] in at_most_regions[c]))
        <= at_most_bounds[c]
);

constraint forall(c in 1..num_forbidden_subsets) (
    sum(i in 1..n) (bool2int(cell[i] in forbidden_subsets[c]))
        <= card(forbidden_subsets[c]) - 1
);

solve :: int_search(cell, first_fail, indomain_min, complete) satisfy;

output ["cells=", show(cell), "\n"];
"""


@dataclass(frozen=True)
class RegionCut:
    cells: tuple[int, ...]
    bound: int
    kind: str
    payload: dict[str, object]


@dataclass(frozen=True)
class SubsetCut:
    cells: tuple[int, ...]
    kind: str
    payload: dict[str, object]


@dataclass
class CutState:
    at_most: list[RegionCut] = field(default_factory=list)
    forbidden: list[SubsetCut] = field(default_factory=list)
    at_most_keys: set[tuple[tuple[int, ...], int]] = field(default_factory=set)
    forbidden_keys: set[tuple[int, ...]] = field(default_factory=set)
    counts: dict[str, int] = field(default_factory=dict)

    def add_at_most(
        self,
        cells: Sequence[int],
        bound: int,
        kind: str,
        payload: dict[str, object] | None = None,
    ) -> int:
        region = tuple(sorted(set(cells)))
        if not region or bound >= len(region):
            return 0
        key = (region, bound)
        if key in self.at_most_keys:
            return 0
        self.at_most_keys.add(key)
        self.at_most.append(
            RegionCut(cells=region, bound=bound, kind=kind, payload=payload or {})
        )
        self.counts[kind] = self.counts.get(kind, 0) + 1
        return 1

    def add_forbidden(
        self,
        cells: Sequence[int],
        kind: str,
        payload: dict[str, object] | None = None,
    ) -> int:
        subset = tuple(sorted(set(cells)))
        if not subset:
            return 0
        if subset in self.forbidden_keys:
            return 0
        self.forbidden_keys.add(subset)
        self.forbidden.append(
            SubsetCut(cells=subset, kind=kind, payload=payload or {})
        )
        self.counts[kind] = self.counts.get(kind, 0) + 1
        return 1


@dataclass(frozen=True)
class MiniZincSolveResult:
    status: str
    selected: list[int] | None
    output: str
    returncode: int
    elapsed_seconds: float
    model_path: str | None
    data_path: str | None


def minizinc_set(values: Sequence[int]) -> str:
    unique = sorted(set(values))
    if not unique:
        return "{}"
    return "{" + ", ".join(str(value) for value in unique) + "}"


def minizinc_set_array(values: Sequence[Sequence[int]]) -> str:
    return "[" + ", ".join(minizinc_set(value) for value in values) + "]"


def minizinc_int_array(values: Sequence[int]) -> str:
    return "[" + ", ".join(str(value) for value in values) + "]"


def minizinc_bool_array(values: Sequence[bool]) -> str:
    return "[" + ", ".join("true" if value else "false" for value in values) + "]"


def build_x_order(cells: list[Cell], _columns: int, rows: int) -> list[int]:
    order = [0] * len(cells)
    for variable, cell in enumerate(cells, start=1):
        order[variable - 1] = cell.ix * rows + cell.iy + 1
    return order


def build_pair_compatibility(
    cells: list[Cell],
    denominator: int,
    max_pair_entries: int,
) -> tuple[list[bool], int]:
    entries = len(cells) * len(cells)
    if entries > max_pair_entries:
        raise SystemExit(
            "MiniZinc compatibility matrix budget exceeded "
            f"({entries} > {max_pair_entries}). Try a coarser --grid or raise "
            "--max-pair-entries for this targeted run."
        )
    compatible: list[bool] = []
    incompatible_pairs = 0
    for first_index, first in enumerate(cells, start=1):
        for second_index, second in enumerate(cells, start=1):
            if first_index == second_index:
                compatible.append(False)
                continue
            ok = not cell_pair_incompatible(first, second, denominator)
            compatible.append(ok)
            if first_index < second_index and not ok:
                incompatible_pairs += 1
    return compatible, incompatible_pairs


def allowed_cells_by_position(
    *,
    cells: list[Cell],
    atlas: Atlas,
    n: int,
    a_units: int,
    b_units: int,
    denominator: int,
    enabled: bool,
) -> tuple[list[list[int]], list[dict[str, object]]]:
    if not enabled:
        return [list(range(1, len(cells) + 1)) for _ in range(n)], []

    b_index = atlas_index(b_units, denominator)
    allowed_by_position: list[list[int]] = []
    summaries: list[dict[str, object]] = []
    for position in range(1, n + 1):
        allowed: list[int] = []
        blocked_left = 0
        blocked_right = 0
        right_count = n - position + 1
        for variable, cell in enumerate(cells, start=1):
            left_index = atlas_index(cell.right, denominator)
            left_upper = atlas.upper_bound(left_index, b_index)
            if left_upper is not None and left_upper < position:
                blocked_left += 1
                continue

            right_index = atlas_index(a_units - cell.left, denominator)
            right_upper = atlas.upper_bound(right_index, b_index)
            if right_upper is not None and right_upper < right_count:
                blocked_right += 1
                continue

            allowed.append(variable)

        allowed_by_position.append(allowed)
        summaries.append(
            {
                "position": position,
                "allowed": len(allowed),
                "blocked_left": blocked_left,
                "blocked_right": blocked_right,
                "left_count": position,
                "right_count": right_count,
            }
        )
    return allowed_by_position, summaries


def edge_required_regions(
    *,
    atlas: Atlas,
    n: int,
    a_units: int,
    b_units: int,
    grid_units: int,
    denominator: int,
    columns: int,
    rows: int,
) -> tuple[list[list[int]], list[str]]:
    regions: list[list[int]] = []
    descriptions: list[str] = []

    def maybe_add(
        label: str,
        width_units: int,
        height_units: int,
        region: list[int],
    ) -> None:
        if not region:
            return
        width_index = atlas_index(max(0, width_units), denominator)
        height_index = atlas_index(max(0, height_units), denominator)
        upper = atlas.upper_bound(width_index, height_index)
        if upper is not None and upper < n:
            regions.append(region)
            descriptions.append(f"{label}: U({width_index},{height_index})={upper} < {n}")

    if columns > 1:
        maybe_add(
            "left",
            a_units - min(grid_units, a_units),
            b_units,
            [var_for(0, iy, columns) for iy in range(rows)],
        )
        maybe_add(
            "right",
            (columns - 1) * grid_units,
            b_units,
            [var_for(columns - 1, iy, columns) for iy in range(rows)],
        )

    if rows > 1:
        maybe_add(
            "bottom",
            a_units,
            b_units - min(grid_units, b_units),
            [var_for(ix, 0, columns) for ix in range(columns)],
        )
        maybe_add(
            "top",
            a_units,
            (rows - 1) * grid_units,
            [var_for(ix, rows - 1, columns) for ix in range(columns)],
        )

    return regions, descriptions


def write_minizinc_data(
    path: Path,
    *,
    n: int,
    num_cells: int,
    x_order: list[int],
    allowed_cells: list[list[int]],
    compatible: list[bool],
    required_regions: list[list[int]],
    cut_state: CutState,
) -> None:
    path.write_text(
        "\n".join(
            [
                f"n = {n};",
                f"num_cells = {num_cells};",
                f"x_order = {minizinc_int_array(x_order)};",
                f"allowed_cells = {minizinc_set_array(allowed_cells)};",
                f"compatible = {minizinc_bool_array(compatible)};",
                f"num_required_regions = {len(required_regions)};",
                f"required_regions = {minizinc_set_array(required_regions)};",
                f"num_at_most_cuts = {len(cut_state.at_most)};",
                "at_most_regions = "
                f"{minizinc_set_array([cut.cells for cut in cut_state.at_most])};",
                "at_most_bounds = "
                f"{minizinc_int_array([cut.bound for cut in cut_state.at_most])};",
                f"num_forbidden_subsets = {len(cut_state.forbidden)};",
                "forbidden_subsets = "
                f"{minizinc_set_array([cut.cells for cut in cut_state.forbidden])};",
                "",
            ]
        )
    )


CELL_OUTPUT_RE = re.compile(r"cells=\[([^\]]*)\]")


def parse_minizinc_output(output: str) -> tuple[str, list[int] | None]:
    if "=====UNSATISFIABLE=====" in output:
        return "unsat", None
    if "=====UNKNOWN=====" in output:
        return "unknown", None
    if "=====ERROR=====" in output:
        return "minizinc_error", None
    match = CELL_OUTPUT_RE.search(output)
    if match is None:
        return "minizinc_error", None
    selected = [
        int(part.strip())
        for part in match.group(1).split(",")
        if part.strip()
    ]
    return "sat", selected


def resolve_minizinc_solver(minizinc_path: str, requested: str | None) -> str | None:
    if requested is None or requested == "":
        return None
    if requested != "auto":
        return requested

    try:
        result = subprocess.run(
            [minizinc_path, "--solvers"],
            check=False,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )
    except FileNotFoundError as error:
        raise SystemExit(
            "MiniZinc CLI not found. Install MiniZinc or pass "
            "--minizinc-path /path/to/minizinc."
        ) from error
    output = result.stdout.lower()
    for candidate in ("gecode", "chuffed", "coinbc", "cbc", "highs"):
        if candidate in output:
            return candidate
    return None


def run_minizinc(
    args: argparse.Namespace,
    *,
    n: int,
    num_cells: int,
    x_order: list[int],
    allowed_cells: list[list[int]],
    compatible: list[bool],
    required_regions: list[list[int]],
    cut_state: CutState,
    iteration: int,
) -> MiniZincSolveResult:
    if args.keep_minizinc_dir is not None:
        args.keep_minizinc_dir.mkdir(parents=True, exist_ok=True)
        model_path = args.keep_minizinc_dir / "center_model.mzn"
        data_path = args.keep_minizinc_dir / f"iteration-{iteration:04d}.dzn"
        model_path.write_text(MINIZINC_MODEL)
        write_minizinc_data(
            data_path,
            n=n,
            num_cells=num_cells,
            x_order=x_order,
            allowed_cells=allowed_cells,
            compatible=compatible,
            required_regions=required_regions,
            cut_state=cut_state,
        )
        cleanup = False
    else:
        temp_dir = tempfile.TemporaryDirectory(prefix="square-facts-minizinc-")
        model_path = Path(temp_dir.name) / "center_model.mzn"
        data_path = Path(temp_dir.name) / "data.dzn"
        model_path.write_text(MINIZINC_MODEL)
        write_minizinc_data(
            data_path,
            n=n,
            num_cells=num_cells,
            x_order=x_order,
            allowed_cells=allowed_cells,
            compatible=compatible,
            required_regions=required_regions,
            cut_state=cut_state,
        )
        cleanup = True

    command = [args.minizinc_path]
    if args.minizinc_solver:
        command.extend(["--solver", args.minizinc_solver])
    if args.minizinc_time_limit_ms > 0:
        command.extend(["--time-limit", str(args.minizinc_time_limit_ms)])
    command.extend([str(model_path), str(data_path)])

    started = time.monotonic()
    try:
        try:
            completed = subprocess.run(
                command,
                check=False,
                text=True,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
            )
        except FileNotFoundError as error:
            raise SystemExit(
                "MiniZinc CLI not found. Install MiniZinc or pass "
                "--minizinc-path /path/to/minizinc."
            ) from error
    finally:
        if cleanup:
            temp_dir.cleanup()

    elapsed = time.monotonic() - started
    output = completed.stdout
    status, selected = parse_minizinc_output(output)
    if completed.returncode not in {0, 1} and status != "sat":
        status = "minizinc_error"
    return MiniZincSolveResult(
        status=status,
        selected=selected,
        output=output,
        returncode=completed.returncode,
        elapsed_seconds=elapsed,
        model_path=str(model_path) if not cleanup else None,
        data_path=str(data_path) if not cleanup else None,
    )


def add_atlas_violation_cuts(
    cut_state: CutState,
    *,
    violations: list[Violation],
    cells: list[Cell],
    columns: int,
    cut_mode: str,
) -> int:
    added = 0
    seen_boxes: set[tuple[int, int, int, int, int]] = set()
    for violation in violations:
        if cut_mode == "exact":
            added += cut_state.add_forbidden(
                violation.subset,
                "lazy_atlas_exact",
                {
                    "subset": list(violation.subset),
                    "width_index": violation.width_index,
                    "height_index": violation.height_index,
                    "upper": violation.upper,
                },
            )
            continue

        min_ix, max_ix, min_iy, max_iy, _, _ = subset_box(violation.subset, cells)
        key = (min_ix, max_ix, min_iy, max_iy, violation.upper)
        if key in seen_boxes:
            continue
        seen_boxes.add(key)
        region = [
            var_for(ix, iy, columns)
            for iy in range(min_iy, max_iy + 1)
            for ix in range(min_ix, max_ix + 1)
        ]
        added += cut_state.add_at_most(
            region,
            violation.upper,
            "lazy_atlas_box",
            {
                "subset": list(violation.subset),
                "box": [min_ix, max_ix, min_iy, max_iy],
                "width_index": violation.width_index,
                "height_index": violation.height_index,
                "upper": violation.upper,
            },
        )
    return added


def add_rotated_box_violation_cuts(
    cut_state: CutState,
    *,
    violations: list[RotatedBoxViolation],
    cells: list[Cell],
    cut_mode: str,
) -> int:
    added = 0
    seen_boxes: set[tuple[int, int, int, int, int, int, int, int]] = set()
    for violation in violations:
        if cut_mode == "exact":
            added += cut_state.add_forbidden(
                violation.subset,
                "lazy_rotated_box_exact",
                {
                    "subset": list(violation.subset),
                    "direction": list(violation.direction),
                    "upper": violation.upper,
                },
            )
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
        region = [
            index
            for index, cell in enumerate(cells, start=1)
            if cell_inside_rotated_box(cell, violation)
        ]
        added += cut_state.add_at_most(
            region,
            violation.upper,
            "lazy_rotated_box",
            {
                "subset": list(violation.subset),
                "direction": list(violation.direction),
                "upper": violation.upper,
            },
        )
    return added


def translated_subsets(
    selected: list[int],
    cells: list[Cell],
    columns: int,
    rows: int,
) -> list[tuple[int, ...]]:
    selected_cells = [cell_for_var(literal, cells) for literal in selected]
    min_ix = min(cell.ix for cell in selected_cells)
    max_ix = max(cell.ix for cell in selected_cells)
    min_iy = min(cell.iy for cell in selected_cells)
    max_iy = max(cell.iy for cell in selected_cells)
    subsets: list[tuple[int, ...]] = []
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
                subsets.append(tuple(sorted(translated)))
    return subsets


def add_ordered_chain_cuts(
    cut_state: CutState,
    *,
    violations: list[OrderedChainViolation],
    cells: list[Cell],
    columns: int,
    denominator: int,
    tolerance: float,
    batch_cuts: bool,
    batch_max_cuts: int,
    batch_radius: int,
) -> int:
    added = 0
    seen: set[tuple[int, ...]] = set()
    for violation in violations:
        if violation.subset not in seen:
            added += cut_state.add_forbidden(
                violation.subset,
                "lazy_ordered_chain",
                {
                    "required_span": violation.required_span,
                    "available_span": violation.available_span,
                    "excess": violation.excess,
                },
            )
            seen.add(violation.subset)
        if not batch_cuts:
            continue
        chain_cells = [cell_for_var(variable, cells) for variable in violation.subset]
        y_rows = [cell.iy for cell in chain_cells]
        ranges = ordered_chain_batch_ranges(
            violation.subset,
            cells,
            columns,
            max(0, batch_max_cuts - added),
            batch_radius,
        )
        if ranges is None:
            continue
        for x_indices in product(*ranges):
            chain = tuple(
                var_for(ix, iy, columns)
                for ix, iy in zip(x_indices, y_rows, strict=True)
            )
            if chain in seen:
                continue
            expanded = ordered_chain_violation_for_chain(
                chain, cells, denominator, tolerance
            )
            if expanded is None:
                continue
            added += cut_state.add_forbidden(
                chain,
                "lazy_ordered_chain_batch",
                {
                    "required_span": expanded.required_span,
                    "available_span": expanded.available_span,
                    "excess": expanded.excess,
                },
            )
            seen.add(chain)
            if added >= batch_max_cuts:
                return added
    return added


def add_exact_violation_cuts(
    cut_state: CutState,
    violations: Sequence[TripleAreaViolation | DistanceSqueezeViolation],
    kind: str,
) -> int:
    added = 0
    for violation in violations:
        added += cut_state.add_forbidden(violation.subset, kind)
    return added


def violation_payloads(
    *,
    violations: list[Violation],
    rotated_box_violations: list[RotatedBoxViolation],
    triple_area_violations: list[TripleAreaViolation],
    distance_squeeze_violations: list[DistanceSqueezeViolation],
    ordered_chain_violations: list[OrderedChainViolation],
    denominator: int,
    limit: int,
) -> dict[str, object]:
    payload: dict[str, object] = {}
    if violations:
        payload["last_violations"] = [
            {
                "subset": list(violation.subset),
                "width_index": violation.width_index,
                "height_index": violation.height_index,
                "upper": violation.upper,
                "overage": violation.overage,
            }
            for violation in violations[:limit]
        ]
    if rotated_box_violations:
        payload["last_rotated_box_violations"] = [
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
            for violation in rotated_box_violations[:limit]
        ]
    if triple_area_violations:
        payload["last_triple_area_violations"] = [
            {
                "subset": list(violation.subset),
                "max_area": str(
                    Fraction(
                        violation.max_area_numerator,
                        violation.max_area_denominator,
                    )
                ),
                "max_pair_distance_squared": [
                    str(distance) for distance in violation.max_pair_distance_squared
                ],
            }
            for violation in triple_area_violations[:limit]
        ]
    if distance_squeeze_violations:
        payload["last_distance_squeeze_violations"] = [
            {
                "subset": list(violation.subset),
                "pivot": violation.pivot,
                "axis": violation.axis,
                "lower": sqrt_bound_payload(violation.lower, denominator),
                "upper": sqrt_bound_payload(violation.upper, denominator),
            }
            for violation in distance_squeeze_violations[:limit]
        ]
    if ordered_chain_violations:
        payload["last_ordered_chain_violations"] = [
            {
                "subset": list(violation.subset),
                "required_span": violation.required_span,
                "available_span": violation.available_span,
                "excess": violation.excess,
            }
            for violation in ordered_chain_violations[:limit]
        ]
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
    atlas = read_atlas(args.atlas_path)
    atlas_sha256 = file_sha256(args.atlas_path)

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
            "variables": args.n,
            "cell_domain_size": variable_count,
            "atlas_path": str(args.atlas_path),
            "atlas_sha256": atlas_sha256,
            "ignore_full_atlas_upper": args.ignore_full_atlas_upper,
            "atlas_indices": [full_width_index, full_height_index],
            "atlas_upper": full_upper,
            "elapsed_seconds": time.monotonic() - started,
        }
        result["certificate_kind"] = "minizinc_unsat_run_v1"
        result["target_upper_bound"] = args.n - 1
        return result
    if args.ignore_full_atlas_upper:
        atlas.upper.pop((full_width_index, full_height_index), None)
        atlas.upper.pop((full_height_index, full_width_index), None)

    x_order = build_x_order(cells, columns, rows)
    allowed_cells, order_statistic_summary = allowed_cells_by_position(
        cells=cells,
        atlas=atlas,
        n=args.n,
        a_units=a_units,
        b_units=b_units,
        denominator=denominator,
        enabled=args.order_statistic_bounds,
    )
    required_regions, edge_constraints = (
        edge_required_regions(
            atlas=atlas,
            n=args.n,
            a_units=a_units,
            b_units=b_units,
            grid_units=grid_units,
            denominator=denominator,
            columns=columns,
            rows=rows,
        )
        if args.edge_strips
        else ([], [])
    )
    compatible, incompatible_pairs = build_pair_compatibility(
        cells, denominator, args.max_pair_entries
    )

    cut_state = CutState()
    status = "unknown"
    cegar_iterations = 0
    minizinc_time = 0.0
    last_model: list[int] | None = None
    last_solve: MiniZincSolveResult | None = None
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

    while cegar_iterations < args.max_iterations:
        cegar_iterations += 1
        solve_result = run_minizinc(
            args,
            n=args.n,
            num_cells=variable_count,
            x_order=x_order,
            allowed_cells=allowed_cells,
            compatible=compatible,
            required_regions=required_regions,
            cut_state=cut_state,
            iteration=cegar_iterations,
        )
        last_solve = solve_result
        minizinc_time += solve_result.elapsed_seconds
        if solve_result.status != "sat":
            status = solve_result.status
            break
        if solve_result.selected is None or len(solve_result.selected) != args.n:
            status = "minizinc_error"
            break

        selected = solve_result.selected
        last_model = selected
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
                    added = cut_state.add_forbidden(
                        corner_sat_check.minimized_subset,
                        "lazy_corner_sat",
                        corner_sat_check_payload(corner_sat_check),
                    )
                    if added:
                        continue
            if args.orientation_cell_cuts:
                orientation_check = check_orientation_cell_feasibility(
                    selected,
                    cells,
                    denominator,
                    orientation_container,
                    args.orientation_checker,
                    args.orientation_cell_max_nodes,
                    args.orientation_cell_max_depth,
                    args.orientation_cell_position_branch_weight,
                )
                last_orientation_cell_check = orientation_check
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
                                args.orientation_cell_position_branch_weight,
                            )
                            last_orientation_box_check = box_check
                            if box_check.status == "infeasible":
                                union = sorted(
                                    {literal for group in box_groups for literal in group}
                                )
                                if cut_state.add_at_most(
                                    union,
                                    len(box_groups) - 1,
                                    "lazy_orientation_box",
                                    orientation_cell_check_payload(box_check),
                                ):
                                    continue
                            if box_check.status == "error":
                                status = "orientation_checker_error"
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
                                args.orientation_cell_position_branch_weight,
                            )
                            last_orientation_box_check = side_check
                            if side_check.status == "infeasible":
                                union = sorted(
                                    {literal for group in side_groups for literal in group}
                                )
                                if cut_state.add_at_most(
                                    union,
                                    len(side_groups) - 1,
                                    "lazy_orientation_side_zigzag",
                                    orientation_cell_check_payload(side_check),
                                ):
                                    continue
                            if side_check.status == "error":
                                status = "orientation_checker_error"
                                break
                    if args.orientation_cell_translate_cuts:
                        added = 0
                        for subset in translated_subsets(selected, cells, columns, rows):
                            added += cut_state.add_forbidden(
                                subset,
                                "lazy_orientation_cell_translate",
                                orientation_cell_check_payload(orientation_check),
                            )
                        if added:
                            continue
                    if cut_state.add_forbidden(
                        selected,
                        "lazy_orientation_cell",
                        orientation_cell_check_payload(orientation_check),
                    ):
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
                    if cut_state.add_forbidden(
                        selected,
                        "lazy_interval_center",
                        center_interval_check_payload(center_check),
                    ):
                        continue
            status = "sat"
            break

        added = 0
        added += add_atlas_violation_cuts(
            cut_state,
            violations=violations,
            cells=cells,
            columns=columns,
            cut_mode=args.cut_mode,
        )
        added += add_rotated_box_violation_cuts(
            cut_state,
            violations=rotated_box_violations,
            cells=cells,
            cut_mode=args.cut_mode,
        )
        added += add_exact_violation_cuts(
            cut_state,
            triple_area_violations,
            "lazy_triple_area",
        )
        added += add_exact_violation_cuts(
            cut_state,
            distance_squeeze_violations,
            "lazy_distance_squeeze",
        )
        added += add_ordered_chain_cuts(
            cut_state,
            violations=ordered_chain_violations,
            cells=cells,
            columns=columns,
            denominator=denominator,
            tolerance=args.ordered_chain_tolerance,
            batch_cuts=args.ordered_chain_batch_cuts,
            batch_max_cuts=args.ordered_chain_batch_max_cuts,
            batch_radius=args.ordered_chain_batch_radius,
        )
        if added == 0:
            cut_state.add_forbidden(
                selected,
                "lazy_repeated_model_fallback",
                {"selected": selected},
            )
    else:
        status = "iteration_limit"

    lazy_atlas_cuts = sum(
        cut_state.counts.get(kind, 0)
        for kind in ("lazy_atlas_exact", "lazy_atlas_box")
    )
    lazy_rotated_box_cuts = sum(
        cut_state.counts.get(kind, 0)
        for kind in ("lazy_rotated_box_exact", "lazy_rotated_box")
    )
    lazy_triple_area_cuts = cut_state.counts.get("lazy_triple_area", 0)
    lazy_distance_squeeze_cuts = cut_state.counts.get("lazy_distance_squeeze", 0)
    lazy_ordered_chain_cuts = sum(
        cut_state.counts.get(kind, 0)
        for kind in ("lazy_ordered_chain", "lazy_ordered_chain_batch")
    )
    lazy_interval_center_cuts = cut_state.counts.get("lazy_interval_center", 0)
    lazy_corner_sat_cuts = cut_state.counts.get("lazy_corner_sat", 0)
    lazy_orientation_cell_cuts = sum(
        cut_state.counts.get(kind, 0)
        for kind in ("lazy_orientation_cell", "lazy_orientation_cell_translate")
    )
    lazy_orientation_box_cuts = cut_state.counts.get("lazy_orientation_box", 0)
    lazy_orientation_side_zigzag_cuts = cut_state.counts.get(
        "lazy_orientation_side_zigzag", 0
    )
    lazy_geometric_cuts = (
        lazy_triple_area_cuts
        + lazy_distance_squeeze_cuts
        + lazy_ordered_chain_cuts
        + lazy_interval_center_cuts
        + lazy_corner_sat_cuts
        + lazy_orientation_cell_cuts
        + lazy_orientation_box_cuts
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
        "variables": args.n,
        "cell_domain_size": variable_count,
        "minizinc_path": args.minizinc_path,
        "minizinc_solver": args.minizinc_solver,
        "minizinc_time_limit_ms": args.minizinc_time_limit_ms,
        "minizinc_elapsed_seconds": minizinc_time,
        "atlas_path": str(args.atlas_path),
        "atlas_sha256": atlas_sha256,
        "ignore_full_atlas_upper": args.ignore_full_atlas_upper,
        "cut_mode": args.cut_mode,
        "max_iterations": args.max_iterations,
        "max_pair_entries": args.max_pair_entries,
        "pairwise_incompatibilities": incompatible_pairs,
        "pairwise_matrix_entries": variable_count * variable_count,
        "order_statistic_bounds": args.order_statistic_bounds,
        "order_statistic_summary": order_statistic_summary,
        "edge_strips": args.edge_strips,
        "edge_constraints": edge_constraints,
        "required_region_count": len(required_regions),
        "rotated_box_cuts": args.rotated_box_cuts,
        "rotated_box_direction_max": args.rotated_box_direction_max,
        "triple_area_cuts": args.triple_area_cuts,
        "distance_squeeze_cuts": args.distance_squeeze_cuts,
        "ordered_chain_cuts": args.ordered_chain_cuts,
        "ordered_chain_tolerance": args.ordered_chain_tolerance,
        "ordered_chain_max_violations": args.ordered_chain_max_violations,
        "ordered_chain_batch_cuts": args.ordered_chain_batch_cuts,
        "ordered_chain_batch_max_cuts": args.ordered_chain_batch_max_cuts,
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
        "orientation_cell_translate_cuts": args.orientation_cell_translate_cuts,
        "orientation_container": orientation_container,
        "orientation_box_cuts": args.orientation_box_cuts,
        "orientation_box_max_nodes": args.orientation_box_max_nodes,
        "orientation_box_max_depth": args.orientation_box_max_depth,
        "orientation_side_zigzag_cuts": args.orientation_side_zigzag_cuts,
        "orientation_side_zigzag_x_pad": args.orientation_side_zigzag_x_pad,
        "orientation_side_zigzag_y_pad": args.orientation_side_zigzag_y_pad,
        "center_search": args.center_search,
        "center_search_starts": args.center_search_starts,
        "center_search_tolerance": args.center_search_tolerance,
        "lazy_atlas_cuts": lazy_atlas_cuts,
        "lazy_rotated_box_cuts": lazy_rotated_box_cuts,
        "lazy_triple_area_cuts": lazy_triple_area_cuts,
        "lazy_distance_squeeze_cuts": lazy_distance_squeeze_cuts,
        "lazy_ordered_chain_cuts": lazy_ordered_chain_cuts,
        "lazy_interval_center_cuts": lazy_interval_center_cuts,
        "lazy_corner_sat_cuts": lazy_corner_sat_cuts,
        "lazy_orientation_cell_cuts": lazy_orientation_cell_cuts,
        "lazy_orientation_box_cuts": lazy_orientation_box_cuts,
        "lazy_orientation_side_zigzag_cuts": lazy_orientation_side_zigzag_cuts,
        "lazy_geometric_cuts": lazy_geometric_cuts,
        "lazy_cuts": lazy_atlas_cuts + lazy_rotated_box_cuts + lazy_geometric_cuts,
        "cut_counts": cut_state.counts,
        "at_most_cut_count": len(cut_state.at_most),
        "forbidden_subset_cut_count": len(cut_state.forbidden),
        "cegar_iterations": cegar_iterations,
        "elapsed_seconds": time.monotonic() - started,
    }
    if status == "unsat":
        result["certificate_kind"] = "minizinc_unsat_run_v1"
        result["target_upper_bound"] = args.n - 1
    if last_solve is not None:
        result["last_minizinc"] = {
            "status": last_solve.status,
            "returncode": last_solve.returncode,
            "elapsed_seconds": last_solve.elapsed_seconds,
            "model_path": last_solve.model_path,
            "data_path": last_solve.data_path,
            "output_tail": "\n".join(last_solve.output.strip().splitlines()[-20:]),
        }
    if last_center_interval_check is not None:
        result["last_center_interval_check"] = center_interval_check_payload(
            last_center_interval_check
        )
    if last_corner_sat_check is not None:
        result["last_corner_sat_check"] = corner_sat_check_payload(last_corner_sat_check)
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
    result.update(
        violation_payloads(
            violations=last_violations,
            rotated_box_violations=last_rotated_box_violations,
            triple_area_violations=last_triple_area_violations,
            distance_squeeze_violations=last_distance_squeeze_violations,
            ordered_chain_violations=last_ordered_chain_violations,
            denominator=denominator,
            limit=args.report_violations,
        )
    )
    return result


def main() -> None:
    parser = argparse.ArgumentParser(
        description=(
            "Try to refute an N-square packing via a targeted MiniZinc "
            "center-cell abstraction."
        )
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
    parser.add_argument("--minizinc-path", default="minizinc")
    parser.add_argument(
        "--minizinc-solver",
        default="auto",
        help=(
            "MiniZinc solver name; auto prefers a CP solver but falls back to "
            "available bundled MIP solvers; use an empty string to let MiniZinc choose"
        ),
    )
    parser.add_argument(
        "--minizinc-time-limit-ms",
        type=int,
        default=0,
        help="per-iteration MiniZinc time limit in milliseconds; 0 means no limit",
    )
    parser.add_argument(
        "--keep-minizinc-dir",
        type=Path,
        help="write the generated .mzn/.dzn files here instead of using a temp dir",
    )
    parser.add_argument("--max-iterations", type=int, default=1000)
    parser.add_argument("--max-pair-entries", type=int, default=25_000_000)
    parser.add_argument(
        "--cut-mode",
        choices=["exact", "box"],
        default="exact",
        help="lazy atlas cut type: exact blocks the selected subset; box adds an at-most region cut",
    )
    parser.add_argument(
        "--order-statistic-bounds",
        action=argparse.BooleanOptionalAction,
        default=True,
        help="filter x-ordered center positions using current atlas upper bounds",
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
    parser.add_argument("--ordered-chain-tolerance", type=float, default=1e-12)
    parser.add_argument("--ordered-chain-max-violations", type=int, default=32)
    parser.add_argument(
        "--ordered-chain-batch-cuts",
        action=argparse.BooleanOptionalAction,
        default=True,
    )
    parser.add_argument("--ordered-chain-batch-max-cuts", type=int, default=200_000)
    parser.add_argument(
        "--ordered-chain-batch-radius",
        type=int,
        default=-1,
        help="x-cell radius for batched ordered-chain cuts; negative means all columns if budget allows it",
    )
    parser.add_argument(
        "--interval-center-cuts",
        action=argparse.BooleanOptionalAction,
        default=True,
        help="try exact interval branch-and-bound cuts on otherwise surviving center models",
    )
    parser.add_argument("--interval-center-resolution-depth", type=int, default=8)
    parser.add_argument("--interval-center-max-nodes", type=int, default=50_000)
    parser.add_argument(
        "--corner-sat-cuts",
        action=argparse.BooleanOptionalAction,
        default=False,
        help=(
            "lazily run the finite privileged-corner SAT check on otherwise "
            "surviving center-cell models"
        ),
    )
    parser.add_argument("--corner-grid", default="0")
    parser.add_argument("--corner-grid-floor", type=float, default=0.05)
    parser.add_argument("--corner-center-subdivisions", type=int, default=1)
    parser.add_argument("--corner-sat-max-corner-cells-per-center", type=int, default=5_000)
    parser.add_argument("--corner-sat-max-pair-checks", type=int, default=5_000_000)
    parser.add_argument(
        "--corner-sat-minimize",
        action=argparse.BooleanOptionalAction,
        default=True,
    )
    parser.add_argument("--corner-local-search-starts", type=int, default=2)
    parser.add_argument("--corner-local-search-tolerance", type=float, default=1e-9)
    parser.add_argument(
        "--solver",
        default="glucose3",
        help="PySAT solver used only by --corner-sat-cuts",
    )
    parser.add_argument(
        "--orientation-cell-cuts",
        action=argparse.BooleanOptionalAction,
        default=False,
        help=(
            "lazily call the Rust interval checker to cut cell models that "
            "cannot realize actual rotated unit-square orientations"
        ),
    )
    parser.add_argument("--orientation-checker", default="target/release/check-cell-packing")
    parser.add_argument("--orientation-cell-max-nodes", type=int, default=500_000)
    parser.add_argument("--orientation-cell-max-depth", type=int, default=80)
    parser.add_argument("--orientation-cell-position-branch-weight", type=float, default=10.0)
    parser.add_argument(
        "--orientation-container",
        help=(
            "optional containing rectangle A,B for orientation checks; selected "
            "cell centers are interpreted after adding --orientation-container-offset"
        ),
    )
    parser.add_argument("--orientation-container-offset", default="0,0")
    parser.add_argument(
        "--orientation-cell-translate-cuts",
        action=argparse.BooleanOptionalAction,
        default=False,
    )
    parser.add_argument(
        "--orientation-box-cuts",
        action=argparse.BooleanOptionalAction,
        default=False,
    )
    parser.add_argument("--orientation-box-max-nodes", type=int, default=300_000)
    parser.add_argument("--orientation-box-max-depth", type=int, default=150)
    parser.add_argument(
        "--orientation-side-zigzag-cuts",
        action=argparse.BooleanOptionalAction,
        default=False,
    )
    parser.add_argument("--orientation-side-zigzag-x-pad", type=int, default=1)
    parser.add_argument("--orientation-side-zigzag-y-pad", type=int, default=0)
    parser.add_argument(
        "--center-search",
        action=argparse.BooleanOptionalAction,
        default=True,
        help="run a numerical center-feasibility search for surviving MiniZinc models",
    )
    parser.add_argument("--center-search-starts", type=int, default=4)
    parser.add_argument("--center-search-tolerance", type=float, default=1e-9)
    parser.add_argument("--report-violations", type=int, default=20)
    parser.add_argument("--out", type=Path)
    parser.add_argument(
        "--save-classified",
        action="store_true",
        help="also save sat/unsat results under MiniZinc survivor/certificate directories",
    )
    parser.add_argument("--certificate-dir", type=Path, default=Path("minizinc/certificates"))
    parser.add_argument(
        "--s-certificate-dir",
        type=Path,
        default=Path("s_witnesses/minizinc_certificates"),
    )
    parser.add_argument("--survivor-dir", type=Path, default=Path("minizinc/survivors"))
    args = parser.parse_args()

    args.minizinc_solver = resolve_minizinc_solver(
        args.minizinc_path, args.minizinc_solver
    )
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
    if args.ordered_chain_batch_max_cuts <= 0:
        raise SystemExit("--ordered-chain-batch-max-cuts must be positive")
    if args.rotated_box_direction_max < 0:
        raise SystemExit("--rotated-box-direction-max must be nonnegative")
    if args.orientation_side_zigzag_x_pad < 0:
        raise SystemExit("--orientation-side-zigzag-x-pad must be nonnegative")
    if args.orientation_side_zigzag_y_pad < 0:
        raise SystemExit("--orientation-side-zigzag-y-pad must be nonnegative")
    if args.max_pair_entries <= 0:
        raise SystemExit("--max-pair-entries must be positive")

    result = solve(args)
    print(
        "{status}: grid={columns}x{rows}, vars={variables}, cells={cells}, "
        "pairwise={pairwise}, iterations={iterations}, lazy_cuts={cuts} "
        "(atlas={atlas_cuts}, rotated={rotated_cuts}, "
        "area={area_cuts}, squeeze={squeeze_cuts}, chain={chain_cuts}, "
        "interval={interval_cuts}, corner={corner_cuts}, "
        "orientation={orientation_cuts}, orientation_box={orientation_box_cuts}, "
        "orientation_side={orientation_side_cuts}), "
        "minizinc={minizinc_elapsed:.3f}s, elapsed={elapsed:.3f}s".format(
            status=result["status"],
            columns=result.get("columns", "-"),
            rows=result.get("rows", "-"),
            variables=result.get("variables", "-"),
            cells=result.get("cell_domain_size", "-"),
            pairwise=result.get("pairwise_incompatibilities", 0),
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
            orientation_side_cuts=result.get("lazy_orientation_side_zigzag_cuts", 0),
            minizinc_elapsed=float(result.get("minizinc_elapsed_seconds", 0.0)),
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
