#!/usr/bin/env python3
"""SCIP optimization workbench for center-cell packing upper bounds.

This is an opt-in CEGAR experiment, separate from routine atlas closure.  It
uses one binary variable per grid cell and maximizes the number of occupied
center cells.  All constraints are necessary conditions for pairwise unit
separated centers, so an optimized objective value is an upper bound for any
packing represented by the grid abstraction.
"""

from __future__ import annotations

import argparse
import math
import time
from dataclasses import dataclass, field
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
from typing import Sequence

import numpy as np
from pyscipopt import Model, quicksum

from sat_impossible import (
    Atlas,
    Cell,
    CenterIntervalCheck,
    CenterSearchResult,
    DistanceSqueezeViolation,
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
    file_sha256,
    find_distance_squeeze_violations,
    find_ordered_chain_violations,
    find_rotated_box_violations,
    find_triple_area_violations,
    fraction_to_units,
    interval_max_distance,
    lcm,
    model_payload,
    ordered_chain_batch_ranges,
    ordered_chain_violation_for_chain,
    parse_fraction,
    read_atlas,
    search_center_feasible_model,
    sqrt_bound_payload,
    subset_box,
    var_for,
    write_result,
)


@dataclass(frozen=True)
class CutRecord:
    kind: str
    size: int
    bound: int
    payload: dict[str, object]


@dataclass(frozen=True)
class RectangleCutCandidate:
    ix0: int
    ix1: int
    iy0: int
    iy1: int
    width_index: int
    height_index: int
    upper: int
    size: int


@dataclass(frozen=True)
class RectangleCutStats:
    added: int
    effective_candidates: int
    frontier_candidates: int
    filtered_candidates: int


@dataclass
class CutState:
    records: list[CutRecord] = field(default_factory=list)
    keys: set[tuple[tuple[int, ...], int]] = field(default_factory=set)
    counts: dict[str, int] = field(default_factory=dict)
    total: int = 0

    def add(
        self,
        model: Model,
        variables: Sequence[object],
        cells: Sequence[int],
        bound: int,
        kind: str,
        payload: dict[str, object] | None = None,
        *,
        dedupe: bool = True,
        record: bool = True,
    ) -> int:
        region = tuple(sorted(set(cells))) if dedupe else tuple(cells)
        if not region or bound >= len(region):
            return 0
        if dedupe:
            key = (region, bound)
            if key in self.keys:
                return 0
            self.keys.add(key)
        model.addCons(quicksum(variables[index - 1] for index in region) <= bound)
        self.total += 1
        if record:
            self.records.append(
                CutRecord(
                    kind=kind,
                    size=len(region),
                    bound=bound,
                    payload=payload or {},
                )
            )
        self.counts[kind] = self.counts.get(kind, 0) + 1
        return 1


def pairwise_incompatible_pairs(
    cells: list[Cell],
    columns: int,
    rows: int,
    denominator: int,
    max_pair_constraints: int,
) -> list[tuple[int, int]]:
    threshold_squared = denominator * denominator
    pairs: list[tuple[int, int]] = []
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
                    if not cell_pair_incompatible(first, second, denominator):
                        continue
                    pairs.append((first_var, second_var))
                    if len(pairs) > max_pair_constraints:
                        raise SystemExit(
                            "pairwise constraint budget exceeded "
                            f"({max_pair_constraints}). Try a coarser --grid or "
                            "raise --max-pair-constraints for this targeted run."
                        )
    return pairs


def add_pairwise_constraints(
    model: Model,
    variables: Sequence[object],
    pairs: Sequence[tuple[int, int]],
) -> None:
    for first, second in pairs:
        model.addCons(variables[first - 1] + variables[second - 1] <= 1)


def maybe_add_initial_cut(
    cut_state: CutState,
    model: Model,
    variables: Sequence[object],
    atlas: Atlas,
    cells: list[Cell],
    region: list[int],
    width_units: int,
    height_units: int,
    denominator: int,
    kind: str,
    label: str,
) -> int:
    if not region:
        return 0
    width_index = atlas_index(max(0, width_units), denominator)
    height_index = atlas_index(max(0, height_units), denominator)
    upper = atlas.upper_bound(width_index, height_index)
    if upper is None:
        return 0
    return cut_state.add(
        model,
        variables,
        region,
        upper,
        kind,
        {
            "label": label,
            "width_index": width_index,
            "height_index": height_index,
            "upper": upper,
            "size": len(region),
        },
    )


def add_axis_cardinality_cuts(
    cut_state: CutState,
    model: Model,
    variables: Sequence[object],
    atlas: Atlas,
    cells: list[Cell],
    a_units: int,
    b_units: int,
    grid_units: int,
    denominator: int,
) -> int:
    added = 0
    x_boundaries = sorted(
        set(range(grid_units, a_units, grid_units)) | {cell.left for cell in cells} | {cell.right for cell in cells}
    )
    y_boundaries = sorted(
        set(range(grid_units, b_units, grid_units)) | {cell.bottom for cell in cells} | {cell.top for cell in cells}
    )

    for boundary in x_boundaries:
        if boundary <= 0 or boundary >= a_units:
            continue
        left_region = [
            index for index, cell in enumerate(cells, start=1) if cell.right <= boundary
        ]
        right_region = [
            index for index, cell in enumerate(cells, start=1) if cell.left >= boundary
        ]
        added += maybe_add_initial_cut(
            cut_state,
            model,
            variables,
            atlas,
            cells,
            left_region,
            boundary,
            b_units,
            denominator,
            "initial_x_prefix",
            f"x <= {Fraction(boundary, denominator)}",
        )
        added += maybe_add_initial_cut(
            cut_state,
            model,
            variables,
            atlas,
            cells,
            right_region,
            a_units - boundary,
            b_units,
            denominator,
            "initial_x_suffix",
            f"x >= {Fraction(boundary, denominator)}",
        )

    for boundary in y_boundaries:
        if boundary <= 0 or boundary >= b_units:
            continue
        bottom_region = [
            index for index, cell in enumerate(cells, start=1) if cell.top <= boundary
        ]
        top_region = [
            index for index, cell in enumerate(cells, start=1) if cell.bottom >= boundary
        ]
        added += maybe_add_initial_cut(
            cut_state,
            model,
            variables,
            atlas,
            cells,
            bottom_region,
            a_units,
            boundary,
            denominator,
            "initial_y_prefix",
            f"y <= {Fraction(boundary, denominator)}",
        )
        added += maybe_add_initial_cut(
            cut_state,
            model,
            variables,
            atlas,
            cells,
            top_region,
            a_units,
            b_units - boundary,
            denominator,
            "initial_y_suffix",
            f"y >= {Fraction(boundary, denominator)}",
        )
    return added


def rectangle_region_count(columns: int, rows: int) -> int:
    return columns * (columns + 1) * rows * (rows + 1) // 4


def rectangle_cut_candidates(
    atlas: Atlas,
    cells: list[Cell],
    columns: int,
    rows: int,
    denominator: int,
) -> list[RectangleCutCandidate]:
    x_ranges = []
    for ix0 in range(columns):
        left = cell_for_var(var_for(ix0, 0, columns), cells).left
        for ix1 in range(ix0, columns):
            right = cell_for_var(var_for(ix1, 0, columns), cells).right
            x_ranges.append((ix0, ix1, atlas_index(right - left, denominator)))

    y_ranges = []
    for iy0 in range(rows):
        bottom = cell_for_var(var_for(0, iy0, columns), cells).bottom
        for iy1 in range(iy0, rows):
            top = cell_for_var(var_for(0, iy1, columns), cells).top
            y_ranges.append((iy0, iy1, atlas_index(top - bottom, denominator)))

    candidates: list[RectangleCutCandidate] = []
    for iy0, iy1, height_index in y_ranges:
        height_cells = iy1 - iy0 + 1
        for ix0, ix1, width_index in x_ranges:
            width_cells = ix1 - ix0 + 1
            size = width_cells * height_cells
            upper = atlas.upper_bound(width_index, height_index)
            if upper is None or upper >= size:
                continue
            candidates.append(
                RectangleCutCandidate(
                    ix0=ix0,
                    ix1=ix1,
                    iy0=iy0,
                    iy1=iy1,
                    width_index=width_index,
                    height_index=height_index,
                    upper=upper,
                    size=size,
                )
            )
    return candidates


def pareto_rectangle_candidates(
    candidates: Sequence[RectangleCutCandidate],
    columns: int,
    rows: int,
) -> list[RectangleCutCandidate]:
    if not candidates:
        return []

    infinity = 1_000_000_000
    upper_bounds = np.full((columns, columns, rows, rows), infinity, dtype=np.int32)
    for candidate in candidates:
        upper_bounds[
            candidate.ix0,
            candidate.ix1,
            candidate.iy0,
            candidate.iy1,
        ] = min(
            int(
                upper_bounds[
                    candidate.ix0,
                    candidate.ix1,
                    candidate.iy0,
                    candidate.iy1,
                ]
            ),
            candidate.upper,
        )

    superset_min = upper_bounds.copy()
    superset_min = np.minimum.accumulate(superset_min, axis=0)
    superset_min = np.minimum.accumulate(superset_min[:, ::-1, :, :], axis=1)[
        :, ::-1, :, :
    ]
    superset_min = np.minimum.accumulate(superset_min, axis=2)
    superset_min = np.minimum.accumulate(superset_min[:, :, :, ::-1], axis=3)[
        :, :, :, ::-1
    ]

    frontier: list[RectangleCutCandidate] = []
    for candidate in candidates:
        dominated_bound = infinity
        if candidate.ix0 > 0:
            dominated_bound = min(
                dominated_bound,
                int(
                    superset_min[
                        candidate.ix0 - 1,
                        candidate.ix1,
                        candidate.iy0,
                        candidate.iy1,
                    ]
                ),
            )
        if candidate.ix1 + 1 < columns:
            dominated_bound = min(
                dominated_bound,
                int(
                    superset_min[
                        candidate.ix0,
                        candidate.ix1 + 1,
                        candidate.iy0,
                        candidate.iy1,
                    ]
                ),
            )
        if candidate.iy0 > 0:
            dominated_bound = min(
                dominated_bound,
                int(
                    superset_min[
                        candidate.ix0,
                        candidate.ix1,
                        candidate.iy0 - 1,
                        candidate.iy1,
                    ]
                ),
            )
        if candidate.iy1 + 1 < rows:
            dominated_bound = min(
                dominated_bound,
                int(
                    superset_min[
                        candidate.ix0,
                        candidate.ix1,
                        candidate.iy0,
                        candidate.iy1 + 1,
                    ]
                ),
            )
        if dominated_bound <= candidate.upper:
            continue
        frontier.append(candidate)
    return frontier


def add_rectangle_cardinality_cuts(
    cut_state: CutState,
    model: Model,
    variables: Sequence[object],
    atlas: Atlas,
    cells: list[Cell],
    columns: int,
    rows: int,
    denominator: int,
    max_regions: int,
    cut_mode: str,
    upper_equals: int | None,
) -> RectangleCutStats:
    region_count = rectangle_region_count(columns, rows)
    if max_regions and region_count > max_regions:
        raise SystemExit(
            "rectangle cardinality cut budget exceeded "
            f"({region_count} candidate rectangles > {max_regions}). "
            "Use a coarser --grid, pass --no-rectangle-cardinality-cuts, "
            "or raise --max-rectangle-regions for this targeted run."
        )

    candidates = rectangle_cut_candidates(atlas, cells, columns, rows, denominator)
    filtered_candidates = (
        candidates
        if upper_equals is None
        else [candidate for candidate in candidates if candidate.upper == upper_equals]
    )
    selected_candidates = (
        pareto_rectangle_candidates(filtered_candidates, columns, rows)
        if cut_mode == "frontier"
        else filtered_candidates
    )

    added = 0
    for candidate in selected_candidates:
        region = [
            var_for(ix, iy, columns)
            for iy in range(candidate.iy0, candidate.iy1 + 1)
            for ix in range(candidate.ix0, candidate.ix1 + 1)
        ]
        added += cut_state.add(
            model,
            variables,
            region,
            candidate.upper,
            "initial_rectangle",
            dedupe=False,
            record=False,
        )
    return RectangleCutStats(
        added=added,
        effective_candidates=len(candidates),
        filtered_candidates=len(filtered_candidates),
        frontier_candidates=len(selected_candidates),
    )


def selected_variables(model: Model, variables: Sequence[object]) -> list[int]:
    return [
        index
        for index, variable in enumerate(variables, start=1)
        if model.getVal(variable) > 0.5
    ]


def find_full_box_violation(
    selected: list[int],
    cells: list[Cell],
    atlas: Atlas,
    denominator: int,
) -> list[Violation]:
    if len(selected) < 2:
        return []
    _, _, _, _, width, height = subset_box(tuple(selected), cells)
    width_index = atlas_index(width, denominator)
    height_index = atlas_index(height, denominator)
    upper = atlas.upper_bound(width_index, height_index)
    if upper is None or len(selected) <= upper:
        return []
    return [
        Violation(
            subset=tuple(selected),
            width_index=width_index,
            height_index=height_index,
            upper=upper,
            overage=len(selected) - upper,
        )
    ]


def find_limited_atlas_violations(
    selected: list[int],
    cells: list[Cell],
    atlas: Atlas,
    denominator: int,
    max_subset_size: int,
) -> list[Violation]:
    violations = find_full_box_violation(selected, cells, atlas, denominator)
    if max_subset_size < 2:
        return violations
    for size in range(2, min(len(selected), max_subset_size) + 1):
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

    minimal: list[Violation] = []
    violation_sets = [(set(violation.subset), violation) for violation in violations]
    for subset_set, violation in violation_sets:
        if any(other_set < subset_set for other_set, _ in violation_sets):
            continue
        minimal.append(violation)
    return minimal


def add_atlas_violation_cuts(
    cut_state: CutState,
    model: Model,
    variables: Sequence[object],
    violations: list[Violation],
    cells: list[Cell],
    columns: int,
    cut_mode: str,
) -> int:
    added = 0
    seen_boxes: set[tuple[int, int, int, int, int]] = set()
    for violation in violations:
        if cut_mode == "exact":
            added += cut_state.add(
                model,
                variables,
                violation.subset,
                len(violation.subset) - 1,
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
        added += cut_state.add(
            model,
            variables,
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
    model: Model,
    variables: Sequence[object],
    violations: list[RotatedBoxViolation],
    cells: list[Cell],
    cut_mode: str,
) -> int:
    added = 0
    seen_boxes: set[tuple[int, int, int, int, int, int, int, int]] = set()
    for violation in violations:
        if cut_mode == "exact":
            added += cut_state.add(
                model,
                variables,
                violation.subset,
                len(violation.subset) - 1,
                "lazy_rotated_box_exact",
                {"subset": list(violation.subset), "direction": list(violation.direction)},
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
        added += cut_state.add(
            model,
            variables,
            region,
            violation.upper,
            "lazy_rotated_box",
            {"subset": list(violation.subset), "direction": list(violation.direction)},
        )
    return added


def add_exact_subset_cuts(
    cut_state: CutState,
    model: Model,
    variables: Sequence[object],
    violations: Sequence[TripleAreaViolation | DistanceSqueezeViolation],
    kind: str,
) -> int:
    added = 0
    for violation in violations:
        added += cut_state.add(
            model,
            variables,
            violation.subset,
            len(violation.subset) - 1,
            kind,
        )
    return added


def add_ordered_chain_cuts(
    cut_state: CutState,
    model: Model,
    variables: Sequence[object],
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
            added += cut_state.add(
                model,
                variables,
                violation.subset,
                len(violation.subset) - 1,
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
            added += cut_state.add(
                model,
                variables,
                chain,
                len(chain) - 1,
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


def violation_payloads(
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


def finite_floor(value: float | None) -> int | None:
    if value is None or not math.isfinite(value):
        return None
    return math.floor(value + 1.0e-7)


def solve(args: argparse.Namespace) -> dict[str, object]:
    started = time.monotonic()
    a = parse_fraction(args.a, "--a")
    b = parse_fraction(args.b, "--b")
    grid = parse_fraction(args.grid, "--grid")
    if grid <= 0:
        raise SystemExit("--grid must be positive")
    if grid * grid * 2 >= 1:
        raise SystemExit("--grid must be less than sqrt(1/2), so one cell cannot hold two centers")

    denominator = lcm([a.denominator, b.denominator, grid.denominator])
    a_units = fraction_to_units(a, denominator)
    b_units = fraction_to_units(b, denominator)
    grid_units = fraction_to_units(grid, denominator)
    cells, columns, rows = build_cells(a_units, b_units, grid_units)
    atlas = read_atlas(args.atlas_path)
    atlas_sha256 = file_sha256(args.atlas_path)

    full_width_index = atlas_index(a_units, denominator)
    full_height_index = atlas_index(b_units, denominator)
    full_upper = atlas.upper_bound(full_width_index, full_height_index)
    if args.ignore_full_atlas_upper:
        atlas.upper.pop((full_width_index, full_height_index), None)
        atlas.upper.pop((full_height_index, full_width_index), None)

    model = Model("square-facts-center-cell-opt")
    if args.quiet:
        model.hideOutput()
    if args.scip_time_limit > 0:
        model.setParam("limits/time", args.scip_time_limit)
    if args.scip_node_limit > 0:
        model.setParam("limits/nodes", args.scip_node_limit)
    if args.scip_gap_limit > 0:
        model.setParam("limits/gap", args.scip_gap_limit)

    variables = [
        model.addVar(vtype="B", name=f"x_{index}")
        for index in range(1, len(cells) + 1)
    ]
    model.setObjective(quicksum(variables), "maximize")

    pairwise_pairs = pairwise_incompatible_pairs(
        cells,
        columns,
        rows,
        denominator,
        args.max_pair_constraints,
    )
    add_pairwise_constraints(model, variables, pairwise_pairs)

    cut_state = CutState()
    rectangle_cut_stats = RectangleCutStats(
        added=0,
        effective_candidates=0,
        frontier_candidates=0,
        filtered_candidates=0,
    )
    if args.rectangle_cardinality_cuts:
        rectangle_cut_stats = add_rectangle_cardinality_cuts(
            cut_state,
            model,
            variables,
            atlas,
            cells,
            columns,
            rows,
            denominator,
            args.max_rectangle_regions,
            args.rectangle_cut_mode,
            args.rectangle_upper_equals,
        )

    initial_axis_cuts = 0
    if args.axis_cardinality_cuts:
        initial_axis_cuts = add_axis_cardinality_cuts(
            cut_state,
            model,
            variables,
            atlas,
            cells,
            a_units,
            b_units,
            grid_units,
            denominator,
        )

    status = "unknown"
    scip_status = "unknown"
    cegar_iterations = 0
    last_model: list[int] = []
    last_violations: list[Violation] = []
    last_rotated_box_violations: list[RotatedBoxViolation] = []
    last_triple_area_violations: list[TripleAreaViolation] = []
    last_distance_squeeze_violations: list[DistanceSqueezeViolation] = []
    last_ordered_chain_violations: list[OrderedChainViolation] = []
    last_center_interval_check: CenterIntervalCheck | None = None
    last_center_search_result: CenterSearchResult | None = None
    last_objective_value: float | None = None
    last_primal_bound: float | None = None
    last_dual_bound: float | None = None
    last_gap: float | None = None
    last_scip_solving_time = 0.0
    last_scip_nodes = 0

    for cegar_iterations in range(1, args.max_iterations + 1):
        model.optimize()
        scip_status = str(model.getStatus())
        last_scip_solving_time = model.getSolvingTime()
        last_scip_nodes = model.getNNodes()
        if model.getNSols() == 0:
            status = scip_status
            break

        last_objective_value = model.getObjVal()
        last_primal_bound = model.getPrimalbound()
        last_dual_bound = model.getDualbound()
        last_gap = model.getGap()
        selected = selected_variables(model, variables)
        last_model = selected
        last_center_interval_check = None
        last_center_search_result = None

        last_violations = find_limited_atlas_violations(
            selected,
            cells,
            atlas,
            denominator,
            args.atlas_cut_max_subset_size,
        )
        last_rotated_box_violations = (
            find_rotated_box_violations(
                selected,
                cells,
                atlas,
                denominator,
                args.rotated_box_direction_max,
            )
            if args.rotated_box_cuts and len(selected) <= args.rotated_box_max_selected
            else []
        )
        last_triple_area_violations = (
            find_triple_area_violations(selected, cells, denominator)
            if args.triple_area_cuts
            else []
        )
        last_distance_squeeze_violations = (
            find_distance_squeeze_violations(selected, cells, denominator)
            if args.distance_squeeze_cuts
            else []
        )
        last_ordered_chain_violations = (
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

        if (
            not last_violations
            and not last_rotated_box_violations
            and not last_triple_area_violations
            and not last_distance_squeeze_violations
            and not last_ordered_chain_violations
        ):
            if args.center_search:
                last_center_search_result = search_center_feasible_model(
                    selected,
                    cells,
                    denominator,
                    args.center_search_starts,
                    args.center_search_tolerance,
                )
            if args.interval_center_cuts:
                last_center_interval_check = check_center_interval_feasibility(
                    selected,
                    cells,
                    denominator,
                    args.interval_center_resolution_depth,
                    args.interval_center_max_nodes,
                )
                if last_center_interval_check.status == "infeasible":
                    model.freeTransform()
                    if cut_state.add(
                        model,
                        variables,
                        selected,
                        len(selected) - 1,
                        "lazy_interval_center",
                        center_interval_check_payload(last_center_interval_check),
                    ):
                        continue
            status = "optimal" if scip_status == "optimal" else scip_status
            break

        model.freeTransform()
        added = 0
        added += add_atlas_violation_cuts(
            cut_state,
            model,
            variables,
            last_violations,
            cells,
            columns,
            args.cut_mode,
        )
        added += add_rotated_box_violation_cuts(
            cut_state,
            model,
            variables,
            last_rotated_box_violations,
            cells,
            args.cut_mode,
        )
        added += add_exact_subset_cuts(
            cut_state,
            model,
            variables,
            last_triple_area_violations,
            "lazy_triple_area",
        )
        added += add_exact_subset_cuts(
            cut_state,
            model,
            variables,
            last_distance_squeeze_violations,
            "lazy_distance_squeeze",
        )
        added += add_ordered_chain_cuts(
            cut_state,
            model,
            variables,
            last_ordered_chain_violations,
            cells,
            columns,
            denominator,
            args.ordered_chain_tolerance,
            args.ordered_chain_batch_cuts,
            args.ordered_chain_batch_max_cuts,
            args.ordered_chain_batch_radius,
        )
        if added == 0 and selected:
            cut_state.add(
                model,
                variables,
                selected,
                len(selected) - 1,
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
    lazy_geometric_cuts = (
        lazy_triple_area_cuts
        + lazy_distance_squeeze_cuts
        + lazy_ordered_chain_cuts
        + lazy_interval_center_cuts
    )

    result: dict[str, object] = {
        "status": status,
        "scip_status": scip_status,
        "a": args.a,
        "b": args.b,
        "grid": args.grid,
        "columns": columns,
        "rows": rows,
        "variables": len(cells),
        "atlas_path": str(args.atlas_path),
        "atlas_sha256": atlas_sha256,
        "atlas_indices": [full_width_index, full_height_index],
        "atlas_upper": full_upper,
        "ignore_full_atlas_upper": args.ignore_full_atlas_upper,
        "cut_mode": args.cut_mode,
        "objective_value": last_objective_value,
        "primal_bound": last_primal_bound,
        "dual_bound": last_dual_bound,
        "integer_dual_bound": finite_floor(last_dual_bound),
        "gap": last_gap,
        "selected_count": len(last_model),
        "pairwise_constraints": len(pairwise_pairs),
        "initial_rectangle_cuts": rectangle_cut_stats.added,
        "rectangle_cardinality_cuts": args.rectangle_cardinality_cuts,
        "rectangle_cut_mode": args.rectangle_cut_mode,
        "rectangle_upper_equals": args.rectangle_upper_equals,
        "effective_rectangle_cut_candidates": rectangle_cut_stats.effective_candidates,
        "filtered_rectangle_cut_candidates": rectangle_cut_stats.filtered_candidates,
        "frontier_rectangle_cut_candidates": rectangle_cut_stats.frontier_candidates,
        "max_rectangle_regions": args.max_rectangle_regions,
        "rectangle_regions": rectangle_region_count(columns, rows),
        "initial_axis_cuts": initial_axis_cuts,
        "axis_cardinality_cuts": args.axis_cardinality_cuts,
        "max_iterations": args.max_iterations,
        "cegar_iterations": cegar_iterations,
        "max_pair_constraints": args.max_pair_constraints,
        "atlas_cut_max_subset_size": args.atlas_cut_max_subset_size,
        "rotated_box_cuts": args.rotated_box_cuts,
        "rotated_box_direction_max": args.rotated_box_direction_max,
        "rotated_box_max_selected": args.rotated_box_max_selected,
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
        "center_search": args.center_search,
        "center_search_starts": args.center_search_starts,
        "center_search_tolerance": args.center_search_tolerance,
        "lazy_atlas_cuts": lazy_atlas_cuts,
        "lazy_rotated_box_cuts": lazy_rotated_box_cuts,
        "lazy_triple_area_cuts": lazy_triple_area_cuts,
        "lazy_distance_squeeze_cuts": lazy_distance_squeeze_cuts,
        "lazy_ordered_chain_cuts": lazy_ordered_chain_cuts,
        "lazy_interval_center_cuts": lazy_interval_center_cuts,
        "lazy_geometric_cuts": lazy_geometric_cuts,
        "lazy_cuts": lazy_atlas_cuts + lazy_rotated_box_cuts + lazy_geometric_cuts,
        "cut_counts": cut_state.counts,
        "cut_count": cut_state.total,
        "recorded_cut_count": len(cut_state.records),
        "elapsed_seconds": time.monotonic() - started,
        "scip_solving_time": last_scip_solving_time,
        "scip_nodes": last_scip_nodes,
    }
    if status == "optimal" and last_dual_bound is not None:
        result["certificate_kind"] = "scip_center_opt_upper_bound_v1"
        result["target_upper_bound"] = finite_floor(last_dual_bound)
    if last_center_interval_check is not None:
        result["last_center_interval_check"] = center_interval_check_payload(
            last_center_interval_check
        )
    if last_center_search_result is not None:
        result["center_search_result"] = center_search_payload(last_center_search_result)
    if last_model:
        result["selected_cells"] = model_payload(last_model, cells, denominator)
    result.update(
        violation_payloads(
            last_violations,
            last_rotated_box_violations,
            last_triple_area_violations,
            last_distance_squeeze_violations,
            last_ordered_chain_violations,
            denominator,
            args.report_violations,
        )
    )
    return result


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Optimize a center-cell packing upper bound with PySCIPOpt."
    )
    parser.add_argument("--a", required=True, help="rectangle width")
    parser.add_argument("--b", required=True, help="rectangle height")
    parser.add_argument("--grid", default="0.10", help="cell side length")
    parser.add_argument("--atlas-path", type=Path, default=Path("atlas/bounds.csv"))
    parser.add_argument(
        "--ignore-full-atlas-upper",
        action=argparse.BooleanOptionalAction,
        default=True,
        help=(
            "remove the current atlas row for the full target rectangle before "
            "adding atlas cuts, avoiding circular rediscovery by default"
        ),
    )
    parser.add_argument(
        "--cut-mode",
        choices=["exact", "box"],
        default="box",
        help="lazy atlas cut type: exact blocks a subset; box adds an at-most region cut",
    )
    parser.add_argument(
        "--axis-cardinality-cuts",
        action=argparse.BooleanOptionalAction,
        default=True,
        help="add atlas upper-bound cuts for grid-aligned prefixes and suffixes",
    )
    parser.add_argument(
        "--rectangle-cardinality-cuts",
        action=argparse.BooleanOptionalAction,
        default=True,
        help="add atlas upper-bound cuts for every contiguous grid-cell rectangle",
    )
    parser.add_argument(
        "--rectangle-cut-mode",
        choices=["frontier", "all"],
        default="frontier",
        help=(
            "frontier keeps only rectangle cuts not implied by a containing "
            "rectangle with the same or a stronger upper bound"
        ),
    )
    parser.add_argument(
        "--rectangle-upper-equals",
        type=int,
        help=(
            "only add initial rectangle cuts with this atlas upper bound; "
            "for example, 2 keeps the N_max <= 2 rectangles that block three centers"
        ),
    )
    parser.add_argument(
        "--max-rectangle-regions",
        type=int,
        default=1_000_000,
        help=(
            "maximum number of candidate grid-cell rectangles considered for "
            "initial rectangle cardinality cuts; 0 means no limit"
        ),
    )
    parser.add_argument("--max-iterations", type=int, default=100)
    parser.add_argument("--max-pair-constraints", type=int, default=5_000_000)
    parser.add_argument(
        "--atlas-cut-max-subset-size",
        type=int,
        default=8,
        help="largest selected subset size searched exhaustively for atlas box cuts",
    )
    parser.add_argument(
        "--rotated-box-cuts",
        action=argparse.BooleanOptionalAction,
        default=False,
    )
    parser.add_argument("--rotated-box-direction-max", type=int, default=6)
    parser.add_argument("--rotated-box-max-selected", type=int, default=10)
    parser.add_argument(
        "--triple-area-cuts",
        action=argparse.BooleanOptionalAction,
        default=True,
    )
    parser.add_argument(
        "--distance-squeeze-cuts",
        action=argparse.BooleanOptionalAction,
        default=True,
    )
    parser.add_argument(
        "--ordered-chain-cuts",
        action=argparse.BooleanOptionalAction,
        default=True,
    )
    parser.add_argument("--ordered-chain-tolerance", type=float, default=1e-12)
    parser.add_argument("--ordered-chain-max-violations", type=int, default=32)
    parser.add_argument(
        "--ordered-chain-batch-cuts",
        action=argparse.BooleanOptionalAction,
        default=True,
    )
    parser.add_argument("--ordered-chain-batch-max-cuts", type=int, default=200_000)
    parser.add_argument("--ordered-chain-batch-radius", type=int, default=-1)
    parser.add_argument(
        "--interval-center-cuts",
        action=argparse.BooleanOptionalAction,
        default=True,
    )
    parser.add_argument("--interval-center-resolution-depth", type=int, default=8)
    parser.add_argument("--interval-center-max-nodes", type=int, default=50_000)
    parser.add_argument(
        "--center-search",
        action=argparse.BooleanOptionalAction,
        default=True,
    )
    parser.add_argument("--center-search-starts", type=int, default=4)
    parser.add_argument("--center-search-tolerance", type=float, default=1e-9)
    parser.add_argument("--scip-time-limit", type=float, default=0.0)
    parser.add_argument("--scip-node-limit", type=int, default=0)
    parser.add_argument("--scip-gap-limit", type=float, default=0.0)
    parser.add_argument("--quiet", action=argparse.BooleanOptionalAction, default=True)
    parser.add_argument("--report-violations", type=int, default=20)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()

    if args.max_iterations <= 0:
        raise SystemExit("--max-iterations must be positive")
    if args.max_pair_constraints <= 0:
        raise SystemExit("--max-pair-constraints must be positive")
    if args.max_rectangle_regions < 0:
        raise SystemExit("--max-rectangle-regions must be nonnegative")
    if args.rectangle_upper_equals is not None and args.rectangle_upper_equals < 0:
        raise SystemExit("--rectangle-upper-equals must be nonnegative")
    if args.atlas_cut_max_subset_size < 0:
        raise SystemExit("--atlas-cut-max-subset-size must be nonnegative")
    if args.rotated_box_direction_max < 0:
        raise SystemExit("--rotated-box-direction-max must be nonnegative")
    if args.rotated_box_max_selected < 0:
        raise SystemExit("--rotated-box-max-selected must be nonnegative")
    if args.ordered_chain_max_violations <= 0:
        raise SystemExit("--ordered-chain-max-violations must be positive")
    if args.ordered_chain_batch_max_cuts <= 0:
        raise SystemExit("--ordered-chain-batch-max-cuts must be positive")

    result = solve(args)
    print(
        "{status}: grid={columns}x{rows}, vars={variables}, selected={selected}, "
        "dual={dual}, iterations={iterations}, initial_rect={initial_rect}, "
        "lazy_cuts={cuts} (atlas={atlas_cuts}, rotated={rotated_cuts}, "
        "area={area_cuts}, squeeze={squeeze_cuts}, chain={chain_cuts}, "
        "interval={interval_cuts}), "
        "elapsed={elapsed:.3f}s".format(
            status=result["status"],
            columns=result.get("columns", "-"),
            rows=result.get("rows", "-"),
            variables=result.get("variables", "-"),
            selected=result.get("selected_count", "-"),
            dual=result.get("integer_dual_bound"),
            iterations=result.get("cegar_iterations", 0),
            initial_rect=result.get("initial_rectangle_cuts", 0),
            cuts=result.get("lazy_cuts", 0),
            atlas_cuts=result.get("lazy_atlas_cuts", 0),
            rotated_cuts=result.get("lazy_rotated_box_cuts", 0),
            area_cuts=result.get("lazy_triple_area_cuts", 0),
            squeeze_cuts=result.get("lazy_distance_squeeze_cuts", 0),
            chain_cuts=result.get("lazy_ordered_chain_cuts", 0),
            interval_cuts=result.get("lazy_interval_center_cuts", 0),
            elapsed=float(result["elapsed_seconds"]),
        )
    )
    if args.out is not None:
        write_result(args.out, result)
        print(f"wrote {args.out}")


if __name__ == "__main__":
    main()
