#!/usr/bin/env python3
"""Audit empirical lower-bound jumps for continuous known-packing families.

The input is the batch classification CSV produced by
``classify_atlas_jump_candidates.py``.  For each jump, this script tries a
small menu of conservative deformation tests:

* source-specific analytic sheared-grid branches;
* source-specific analytic diagonal-chain branches;
* source-specific layered-end row-offset branches;
* generic same-angle row-offset branches for row-like formula witnesses;
* rigid rotation of the selected formula witness;
* already-known local tilted-boundary-stack squeezes;
* height-relaxed width-tightener bridge probes;
* chained-tightener evidence from ``chain_squeeze_jump_candidates.py``.

The output is a status table.  It is intentionally an exploratory audit, not an
atlas update, certificate import, or closure step.
"""

from __future__ import annotations

import argparse
import csv
import json
import math
import re
import sys
import warnings
from dataclasses import dataclass
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from cell_squeeze_common import WitnessRecord, read_atlas
from cell_squeeze_formulas import formula_record_for_cell

try:
    from scipy.optimize import linprog, minimize_scalar
except ImportError:  # pragma: no cover - optional exploratory dependency.
    linprog = None
    minimize_scalar = None


@dataclass(frozen=True)
class Jump:
    rank: int
    k: int
    a_left: float
    a_right: float
    t_left: float
    t_right: float
    source: str
    classification: str
    selected: str
    lp_status: str


@dataclass(frozen=True)
class Audit:
    rank: int
    k: int
    source: str
    status: str
    method: str
    max_height: float | None
    right_height: float | None
    crossing_a: float | None
    note: str


def read_jumps(path: Path) -> list[Jump]:
    jumps: list[Jump] = []
    with path.open(newline="") as stream:
        for raw in csv.DictReader(stream):
            jumps.append(
                Jump(
                    rank=int(raw["rank"]),
                    k=int(raw["k"]),
                    a_left=float(raw["a_left"]),
                    a_right=float(raw["a_right"]),
                    t_left=float(raw["t_left"]),
                    t_right=float(raw["t_right"]),
                    source=raw["source"],
                    classification=raw["classification"],
                    selected=raw["selected"],
                    lp_status=raw["lp_status"],
                )
            )
    return jumps


def sampled_max(values: list[float]) -> float:
    return max(values) if values else float("nan")


def bridge_status(
    jump: Jump,
    heights: list[tuple[float, float]],
    method: str,
    *,
    endpoint_tolerance: float,
) -> Audit:
    max_height = max(height for _, height in heights)
    right_height = heights[-1][1]
    if max_height <= jump.t_left + endpoint_tolerance and right_height <= jump.t_right + endpoint_tolerance:
        return Audit(
            jump.rank,
            jump.k,
            jump.source,
            "continuous-bridge",
            method,
            max_height,
            right_height,
            None,
            "sampled family stays under left threshold and reaches right threshold",
        )

    crossing_a = None
    for a, height in heights:
        if (
            a < jump.a_right - 1.0e-10
            and height <= jump.t_left + endpoint_tolerance
        ):
            crossing_a = a
            break
    if crossing_a is not None and right_height <= jump.t_right + endpoint_tolerance:
        return Audit(
            jump.rank,
            jump.k,
            jump.source,
            "partial-open-bridge",
            method,
            max_height,
            right_height,
            crossing_a,
            "family crosses below the left threshold inside the interval but not at the left endpoint",
        )

    return Audit(
        jump.rank,
        jump.k,
        jump.source,
        "not-bridged-by-tested-family",
        method,
        max_height,
        right_height,
        crossing_a,
        "tested family does not stay below the left threshold on the sampled interval",
    )


def sheared_grid_audit(jump: Jump, samples: int, endpoint_tolerance: float) -> Audit | None:
    match = re.fullmatch(r"sheared_grid:(\d+)x(\d+)", jump.source)
    if match is None:
        return None
    rows = int(match.group(1))
    columns = int(match.group(2))
    row_span = rows - 1
    column_span = columns - 1
    if not 0.0 < jump.a_left < jump.a_right < row_span:
        return None
    heights = []
    for index in range(samples):
        fraction = index / (samples - 1)
        a = jump.a_left + fraction * (jump.a_right - jump.a_left)
        height = math.sqrt(max(0.0, row_span * row_span - a * a))
        height += row_span * column_span / a
        heights.append((a, height))
    return bridge_status(
        jump,
        heights,
        "analytic-swapped-sheared-grid",
        endpoint_tolerance=endpoint_tolerance,
    )


def diagonal_chain_audit(jump: Jump, samples: int, endpoint_tolerance: float) -> Audit | None:
    if jump.source != "diagonal_chain":
        return None
    length = jump.k - 1
    if not 0.0 < jump.a_left < jump.a_right < length:
        return None
    heights = []
    for index in range(samples):
        fraction = index / (samples - 1)
        a = jump.a_left + fraction * (jump.a_right - jump.a_left)
        heights.append((a, math.sqrt(max(0.0, length * length - a * a))))
    return bridge_status(
        jump,
        heights,
        "analytic-diagonal-chain",
        endpoint_tolerance=endpoint_tolerance,
    )


def layered_ends_lengths(jump: Jump) -> list[int] | None:
    match = re.fullmatch(
        r"layered_ends:m=(\d+),e0=(\d+),e1=(\d+),rows=(\d+),D=(\d+),"
        r"w=\((\d+),(\d+)\)",
        jump.source,
    )
    if match is None:
        return None
    interior_length = int(match.group(1))
    first_length = int(match.group(2))
    last_length = int(match.group(3))
    rows = int(match.group(4))
    if rows < 2:
        return None
    return [first_length] + [interior_length] * (rows - 2) + [last_length]


def layered_end_lp_height(
    lengths: list[int], width_cap: float, theta: float
) -> float | None:
    if linprog is None:
        return None

    rows = len(lengths)
    alpha_offset = 0
    xmin_index = rows
    xmax_index = rows + 1
    ymin_index = rows + 2
    ymax_index = rows + 3
    variable_count = rows + 4

    cos_theta = math.cos(theta)
    sin_theta = math.sin(theta)

    objective = [0.0] * variable_count
    objective[ymin_index] = -1.0
    objective[ymax_index] = 1.0

    constraints: list[list[float]] = []
    bounds: list[float] = []

    for row, length in enumerate(lengths):
        for column in (0, length - 1):
            x_constant = cos_theta * column - sin_theta * row
            y_constant = sin_theta * column + cos_theta * row

            # x <= xmax
            constraint = [0.0] * variable_count
            constraint[alpha_offset + row] = cos_theta
            constraint[xmax_index] = -1.0
            constraints.append(constraint)
            bounds.append(-x_constant)

            # xmin <= x
            constraint = [0.0] * variable_count
            constraint[alpha_offset + row] = -cos_theta
            constraint[xmin_index] = 1.0
            constraints.append(constraint)
            bounds.append(x_constant)

            # y <= ymax
            constraint = [0.0] * variable_count
            constraint[alpha_offset + row] = sin_theta
            constraint[ymax_index] = -1.0
            constraints.append(constraint)
            bounds.append(-y_constant)

            # ymin <= y
            constraint = [0.0] * variable_count
            constraint[alpha_offset + row] = -sin_theta
            constraint[ymin_index] = 1.0
            constraints.append(constraint)
            bounds.append(y_constant)

    constraint = [0.0] * variable_count
    constraint[xmax_index] = 1.0
    constraint[xmin_index] = -1.0
    constraints.append(constraint)
    bounds.append(width_cap)

    variable_bounds = [(None, None)] * variable_count
    variable_bounds[0] = (0.0, 0.0)

    result = linprog(
        objective,
        A_ub=constraints,
        b_ub=bounds,
        bounds=variable_bounds,
        method="highs",
    )
    if not result.success:
        return None
    return float(result.fun)


def layered_end_min_height(
    lengths: list[int], width_cap: float, angle_samples: int
) -> float | None:
    if linprog is None or minimize_scalar is None:
        return None

    lower = 1.0e-6
    upper = math.pi / 2.0 - 1.0e-6
    best: tuple[float, float] | None = None
    for index in range(angle_samples):
        theta = lower + index * (upper - lower) / (angle_samples - 1)
        height = layered_end_lp_height(lengths, width_cap, theta)
        if height is not None and math.isfinite(height):
            if best is None or height < best[0]:
                best = (height, theta)
    if best is None:
        return None

    _, theta = best
    step = (upper - lower) / (angle_samples - 1)
    bracket_low = max(lower, theta - 2.0 * step)
    bracket_high = min(upper, theta + 2.0 * step)

    def objective(candidate_theta: float) -> float:
        height = layered_end_lp_height(lengths, width_cap, candidate_theta)
        if height is None:
            return float("inf")
        return height

    with warnings.catch_warnings():
        warnings.simplefilter("ignore", RuntimeWarning)
        refined = minimize_scalar(
            objective,
            bounds=(bracket_low, bracket_high),
            method="bounded",
            options={"xatol": 1.0e-12},
        )
    if refined.success and math.isfinite(float(refined.fun)):
        return float(refined.fun)
    return best[0]


def layered_ends_audit(
    jump: Jump, samples: int, angle_samples: int, endpoint_tolerance: float
) -> Audit | None:
    lengths = layered_ends_lengths(jump)
    if lengths is None:
        return None
    if linprog is None or minimize_scalar is None:
        return Audit(
            jump.rank,
            jump.k,
            jump.source,
            "unresolved",
            "lp-layered-end-offsets",
            None,
            None,
            None,
            "scipy is unavailable, so the layered-end row-offset LP was skipped",
        )

    heights = []
    for index in range(samples):
        fraction = index / (samples - 1)
        a = jump.a_left + fraction * (jump.a_right - jump.a_left)
        height = layered_end_min_height(lengths, a, angle_samples)
        if height is None:
            return Audit(
                jump.rank,
                jump.k,
                jump.source,
                "not-bridged-by-tested-family",
                "lp-layered-end-offsets",
                None,
                None,
                None,
                "no sampled row-offset layered-end placement fits the sampled width",
            )
        heights.append((a, height))
    return bridge_status(
        jump,
        heights,
        "lp-layered-end-offsets",
        endpoint_tolerance=endpoint_tolerance,
    )


def row_offset_groups_from_record(
    record: WitnessRecord, coordinate_tolerance: float = 1.0e-7
) -> list[tuple[float, list[float]]] | None:
    thetas = [
        float(record.raw_squares[index]["theta"]) for index in record.square_indices
    ]
    if max(thetas) - min(thetas) > coordinate_tolerance:
        return None

    theta = sum(thetas) / len(thetas)
    cos_theta = math.cos(theta)
    sin_theta = math.sin(theta)
    square_coordinates: list[tuple[float, float]] = []
    for index in record.square_indices:
        square = record.raw_squares[index]
        x = float(square["x"])
        y = float(square["y"])
        square_coordinates.append(
            (
                x * cos_theta + y * sin_theta,
                -x * sin_theta + y * cos_theta,
            )
        )

    rows: list[float] = []
    for _, v in square_coordinates:
        if not any(abs(v - row) <= coordinate_tolerance for row in rows):
            rows.append(v)
    rows.sort()
    if any(
        rows[index + 1] - rows[index] < 1.0 - coordinate_tolerance
        for index in range(len(rows) - 1)
    ):
        return None

    groups: list[tuple[float, list[float]]] = []
    for row in rows:
        us = sorted(
            u for u, v in square_coordinates if abs(v - row) <= coordinate_tolerance
        )
        if any(
            us[index + 1] - us[index] < 1.0 - coordinate_tolerance
            for index in range(len(us) - 1)
        ):
            return None
        groups.append((row, us))
    return groups


def row_offset_lp_height(
    groups: list[tuple[float, list[float]]], width_cap: float, theta: float
) -> float | None:
    if linprog is None:
        return None

    rows = len(groups)
    xmin_index = rows
    xmax_index = rows + 1
    ymin_index = rows + 2
    ymax_index = rows + 3
    variable_count = rows + 4

    cos_theta = math.cos(theta)
    sin_theta = math.sin(theta)

    objective = [0.0] * variable_count
    objective[ymin_index] = -1.0
    objective[ymax_index] = 1.0

    constraints: list[list[float]] = []
    bounds: list[float] = []

    for row_index, (v, us) in enumerate(groups):
        for u in us:
            x_constant = cos_theta * u - sin_theta * v
            y_constant = sin_theta * u + cos_theta * v

            constraint = [0.0] * variable_count
            constraint[row_index] = cos_theta
            constraint[xmax_index] = -1.0
            constraints.append(constraint)
            bounds.append(-x_constant)

            constraint = [0.0] * variable_count
            constraint[row_index] = -cos_theta
            constraint[xmin_index] = 1.0
            constraints.append(constraint)
            bounds.append(x_constant)

            constraint = [0.0] * variable_count
            constraint[row_index] = sin_theta
            constraint[ymax_index] = -1.0
            constraints.append(constraint)
            bounds.append(-y_constant)

            constraint = [0.0] * variable_count
            constraint[row_index] = -sin_theta
            constraint[ymin_index] = 1.0
            constraints.append(constraint)
            bounds.append(y_constant)

    constraint = [0.0] * variable_count
    constraint[xmax_index] = 1.0
    constraint[xmin_index] = -1.0
    constraints.append(constraint)
    bounds.append(width_cap)

    variable_bounds = [(None, None)] * variable_count
    variable_bounds[0] = (0.0, 0.0)

    result = linprog(
        objective,
        A_ub=constraints,
        b_ub=bounds,
        bounds=variable_bounds,
        method="highs",
    )
    if not result.success:
        return None
    return float(result.fun)


def row_offset_min_height(
    groups: list[tuple[float, list[float]]], width_cap: float, angle_samples: int
) -> float | None:
    if linprog is None or minimize_scalar is None:
        return None

    lower = 1.0e-6
    upper = math.pi / 2.0 - 1.0e-6
    best: tuple[float, float] | None = None
    for index in range(angle_samples):
        theta = lower + index * (upper - lower) / (angle_samples - 1)
        height = row_offset_lp_height(groups, width_cap, theta)
        if height is not None and math.isfinite(height):
            if best is None or height < best[0]:
                best = (height, theta)
    if best is None:
        return None

    _, theta = best
    step = (upper - lower) / (angle_samples - 1)
    bracket_low = max(lower, theta - 2.0 * step)
    bracket_high = min(upper, theta + 2.0 * step)

    def objective(candidate_theta: float) -> float:
        height = row_offset_lp_height(groups, width_cap, candidate_theta)
        if height is None:
            return float("inf")
        return height

    with warnings.catch_warnings():
        warnings.simplefilter("ignore", RuntimeWarning)
        refined = minimize_scalar(
            objective,
            bounds=(bracket_low, bracket_high),
            method="bounded",
            options={"xatol": 1.0e-12},
        )
    if refined.success and math.isfinite(float(refined.fun)):
        return float(refined.fun)
    return best[0]


def row_offset_record_audit(
    jump: Jump,
    record: WitnessRecord | None,
    samples: int,
    angle_samples: int,
    endpoint_tolerance: float,
) -> Audit | None:
    if record is None or not record.lp_supported:
        return None
    groups = row_offset_groups_from_record(record)
    if groups is None:
        return None
    if linprog is None or minimize_scalar is None:
        return Audit(
            jump.rank,
            jump.k,
            jump.source,
            "unresolved",
            "lp-same-angle-row-offsets",
            None,
            None,
            None,
            "scipy is unavailable, so the same-angle row-offset LP was skipped",
        )

    heights = []
    for index in range(samples):
        fraction = index / (samples - 1)
        a = jump.a_left + fraction * (jump.a_right - jump.a_left)
        height = row_offset_min_height(groups, a, angle_samples)
        if height is None:
            return Audit(
                jump.rank,
                jump.k,
                jump.source,
                "not-bridged-by-tested-family",
                "lp-same-angle-row-offsets",
                None,
                None,
                None,
                "no sampled same-angle row-offset placement fits the sampled width",
            )
        heights.append((a, height))
    return bridge_status(
        jump,
        heights,
        "lp-same-angle-row-offsets",
        endpoint_tolerance=endpoint_tolerance,
    )


def rotate_span(points: list[tuple[float, float]], angle: float) -> tuple[float, float]:
    cos_angle = math.cos(angle)
    sin_angle = math.sin(angle)
    xs = [x * cos_angle - y * sin_angle for x, y in points]
    ys = [x * sin_angle + y * cos_angle for x, y in points]
    return max(xs) - min(xs), max(ys) - min(ys)


def rigid_rotation_min_height(
    points: list[tuple[float, float]], width_cap: float, angle_samples: int
) -> float | None:
    best: tuple[float, float] | None = None
    for index in range(angle_samples):
        angle = math.pi * index / angle_samples
        width, height = rotate_span(points, angle)
        if width <= width_cap + 1.0e-10 and (best is None or height < best[0]):
            best = (height, angle)
    if best is None:
        return None

    height, angle = best
    step = math.pi / angle_samples
    low = angle - 2.0 * step
    high = angle + 2.0 * step

    def objective(theta: float) -> float:
        width, candidate_height = rotate_span(points, theta)
        penalty = max(0.0, width - width_cap) * 1.0e6
        return candidate_height + penalty

    golden = (math.sqrt(5.0) - 1.0) / 2.0
    x1 = high - golden * (high - low)
    x2 = low + golden * (high - low)
    f1 = objective(x1)
    f2 = objective(x2)
    for _ in range(80):
        if f1 > f2:
            low = x1
            x1 = x2
            f1 = f2
            x2 = low + golden * (high - low)
            f2 = objective(x2)
        else:
            high = x2
            x2 = x1
            f2 = f1
            x1 = high - golden * (high - low)
            f1 = objective(x1)
    angle = (low + high) / 2.0
    width, height = rotate_span(points, angle)
    if width <= width_cap + 1.0e-7:
        return height
    return best[0]


def points_from_selected_subset(jump: Jump) -> list[tuple[float, float]] | None:
    match = re.fullmatch(
        r"([^#]+)#subset:x=\(([-+0-9.eE]+),([-+0-9.eE]+)\),"
        r"y=\(([-+0-9.eE]+),([-+0-9.eE]+)\)",
        jump.selected,
    )
    if match is None:
        return None
    path = Path(match.group(1))
    if not path.exists():
        return None
    x_low, x_high, y_low, y_high = (float(match.group(i)) for i in range(2, 6))
    raw = json.loads(path.read_text())
    selected = [
        square
        for square in raw.get("squares", [])
        if x_low - 1.0e-4 <= float(square["x"]) <= x_high + 1.0e-4
        and y_low - 1.0e-4 <= float(square["y"]) <= y_high + 1.0e-4
    ]
    if len(selected) != jump.k:
        return None
    points = [(float(square["x"]), float(square["y"])) for square in selected]
    xs = [x for x, _ in points]
    ys = [y for _, y in points]
    width = max(xs) - min(xs)
    height = max(ys) - min(ys)
    if width <= jump.a_right + 1.0e-6 and height <= jump.t_right + 1.0e-6:
        return points
    if height <= jump.a_right + 1.0e-6 and width <= jump.t_right + 1.0e-6:
        return [(y, x) for x, y in points]
    return None


def rigid_rotation_points_audit(
    jump: Jump,
    points: list[tuple[float, float]] | None,
    samples: int,
    angle_samples: int,
    endpoint_tolerance: float,
    method: str,
) -> Audit | None:
    if points is None:
        return None
    heights: list[tuple[float, float]] = []
    for index in range(samples):
        fraction = index / (samples - 1)
        a = jump.a_left + fraction * (jump.a_right - jump.a_left)
        height = rigid_rotation_min_height(points, a, angle_samples)
        if height is None:
            return Audit(
                jump.rank,
                jump.k,
                jump.source,
                "rigid-rotation-impossible",
                method,
                None,
                None,
                None,
                "no sampled rigid rotation fits the left end of the interval",
            )
        heights.append((a, height))
    return bridge_status(
        jump,
        heights,
        method,
        endpoint_tolerance=endpoint_tolerance,
    )


def rigid_rotation_audit(
    jump: Jump,
    record: WitnessRecord | None,
    samples: int,
    angle_samples: int,
    endpoint_tolerance: float,
) -> Audit | None:
    if record is None or not record.lp_supported:
        return None
    points = [
        (
            float(record.raw_squares[index]["x"]),
            float(record.raw_squares[index]["y"]),
        )
        for index in record.square_indices
    ]
    return rigid_rotation_points_audit(
        jump,
        points,
        samples,
        angle_samples,
        endpoint_tolerance,
        "numeric-rigid-rotation",
    )


def load_chained_status(path: Path) -> dict[int, tuple[bool, float]]:
    if not path.exists():
        return {}
    by_rank: dict[int, tuple[bool, float]] = {}
    with path.open(newline="") as stream:
        for raw in csv.DictReader(stream):
            rank = int(raw["rank"])
            crossed = raw["crossed_left_grid"] == "true"
            width = float(raw["width"])
            previous = by_rank.get(rank)
            if previous is None:
                by_rank[rank] = (crossed, width)
            else:
                by_rank[rank] = (previous[0] or crossed, min(previous[1], width))
    return by_rank


def load_height_relaxed_status(path: Path) -> dict[int, tuple[bool, float, float]]:
    if not path.exists():
        return {}
    by_rank: dict[int, tuple[bool, float, float]] = {}
    with path.open(newline="") as stream:
        for raw in csv.DictReader(stream):
            if raw["status"] != "tightened" or not raw["width"]:
                continue
            rank = int(raw["rank"])
            crossed = raw["crossed_left_grid"] == "true"
            width = float(raw["width"])
            height = float(raw["height"])
            previous = by_rank.get(rank)
            if previous is None:
                by_rank[rank] = (crossed, width, height)
            elif crossed and (not previous[0] or width < previous[1]):
                by_rank[rank] = (True, width, height)
            elif not previous[0] and width < previous[1]:
                by_rank[rank] = (False, width, height)
    return by_rank


def load_path_audit_status(paths: list[Path]) -> dict[int, tuple[float, float, float]]:
    by_rank: dict[int, tuple[float, float, float]] = {}
    for path in paths:
        if not path.exists():
            continue
        with path.open(newline="") as stream:
            for raw in csv.DictReader(stream):
                if raw["status"] != "sampled-path-valid":
                    continue
                rank = int(raw["rank"])
                worst_margin = float(raw["worst_margin"])
                max_width = float(raw["max_width"])
                max_height = float(raw["max_height"])
                previous = by_rank.get(rank)
                if previous is None or worst_margin > previous[0]:
                    by_rank[rank] = (worst_margin, max_width, max_height)
    return by_rank


def load_coupled_boundary_stack_status(path: Path) -> dict[int, tuple[float, float, float]]:
    if not path.exists():
        return {}
    by_rank: dict[int, tuple[float, float, float]] = {}
    with path.open(newline="") as stream:
        for raw in csv.DictReader(stream):
            if raw["status"] != "path-bridge":
                continue
            by_rank[int(raw["rank"])] = (
                float(raw["width"]),
                float(raw["height"]),
                float(raw["path_min_margin"]),
            )
    return by_rank


def load_fixed_orientation_endpoint_status(
    path: Path,
) -> dict[int, tuple[float, float, float, float]]:
    if not path.exists():
        return {}
    by_rank: dict[int, tuple[float, float, float, float]] = {}
    with path.open(newline="") as stream:
        for raw in csv.DictReader(stream):
            if raw["status"] != "lp-endpoint-fit":
                continue
            by_rank[int(raw["rank"])] = (
                float(raw["width"]),
                float(raw["height"]),
                float(raw["min_margin"]),
                float(raw["linear_path_min_margin"]),
            )
    return by_rank


def load_residual_angle_endpoint_status(
    path: Path,
) -> dict[int, tuple[float, float, float, float, float]]:
    if not path.exists():
        return {}
    by_rank: dict[int, tuple[float, float, float, float, float]] = {}
    with path.open(newline="") as stream:
        for raw in csv.DictReader(stream):
            if raw["status"] != "residual-angle-endpoint-fit":
                continue
            by_rank[int(raw["rank"])] = (
                float(raw["angle_delta"]),
                float(raw["width"]),
                float(raw["height"]),
                float(raw["min_margin"]),
                float(raw["linear_path_min_margin"]),
            )
    return by_rank


def fallback_audit(jump: Jump, chained: dict[int, tuple[bool, float]]) -> Audit:
    if jump.classification == "squeezable-tilted-boundary":
        return Audit(
            jump.rank,
            jump.k,
            jump.source,
            "local-left-family",
            "tilted-boundary-stack",
            None,
            None,
            None,
            "explicit tilted boundary construction squeezes left locally but not across a 0.01 grid step",
        )
    if jump.rank in chained:
        crossed, min_width = chained[jump.rank]
        if crossed:
            return Audit(
                jump.rank,
                jump.k,
                jump.source,
                "tightener-crossed-left-grid",
                "chained-width-tightener",
                None,
                None,
                None,
                f"chained tightener crossed the left grid; min width {min_width:.12g}",
            )
        return Audit(
            jump.rank,
            jump.k,
            jump.source,
            "no-crossing-in-chained-tightener",
            "chained-width-tightener",
            None,
            None,
            None,
            f"chained tightener did not cross the left grid; min width {min_width:.12g}",
        )
    return Audit(
        jump.rank,
        jump.k,
        jump.source,
        "unresolved",
        "none",
        None,
        None,
        None,
        "no source-specific bridge or deformation obstruction has been recorded yet",
    )


def with_chained_note(audit: Audit, chained: dict[int, tuple[bool, float]]) -> Audit:
    if audit.rank not in chained:
        return audit
    crossed, min_width = chained[audit.rank]
    suffix = (
        f"; chained tightener {'crossed' if crossed else 'did not cross'} "
        f"the left grid, min width {min_width:.12g}"
    )
    return Audit(
        audit.rank,
        audit.k,
        audit.source,
        audit.status,
        audit.method,
        audit.max_height,
        audit.right_height,
        audit.crossing_a,
        audit.note + suffix,
    )


def height_relaxed_audit(
    jump: Jump, height_relaxed: dict[int, tuple[bool, float, float]]
) -> Audit | None:
    status = height_relaxed.get(jump.rank)
    if status is None:
        return None
    crossed, width, height = status
    if not crossed:
        return None
    return Audit(
        jump.rank,
        jump.k,
        jump.source,
        "height-relaxed-numeric-bridge",
        "height-relaxed-width-tightener",
        None,
        height,
        None,
        f"height-relaxed tightening crosses the left grid; best crossed width {width:.12g}, height {height:.12g}",
    )


def path_audit(jump: Jump, path_audits: dict[int, tuple[float, float, float]]) -> Audit | None:
    status = path_audits.get(jump.rank)
    if status is None:
        return None
    worst_margin, max_width, max_height = status
    return Audit(
        jump.rank,
        jump.k,
        jump.source,
        "height-relaxed-sampled-path-bridge",
        "height-relaxed-sampled-path",
        max_height,
        max_height,
        None,
        f"sampled labelled path through height-relaxed outputs stays valid; worst margin {worst_margin:.12g}, max width {max_width:.12g}, max height {max_height:.12g}",
    )


def coupled_boundary_stack_audit(
    jump: Jump, coupled_paths: dict[int, tuple[float, float, float]]
) -> Audit | None:
    status = coupled_paths.get(jump.rank)
    if status is None:
        return None
    width, height, min_margin = status
    return Audit(
        jump.rank,
        jump.k,
        jump.source,
        "coupled-residual-sampled-path-bridge",
        "boundary-stack-coupled-residual-path",
        height,
        None,
        None,
        f"sampled coupled boundary/residual path reaches width {width:.12g}, height {height:.12g}; worst margin {min_margin:.12g}",
    )


def fixed_orientation_endpoint_audit(
    jump: Jump, fixed_orientation_endpoints: dict[int, tuple[float, float, float, float]]
) -> Audit | None:
    status = fixed_orientation_endpoints.get(jump.rank)
    if status is None:
        return None
    width, height, min_margin, path_min_margin = status
    return Audit(
        jump.rank,
        jump.k,
        jump.source,
        "fixed-orientation-endpoint-fit",
        "boundary-stack-fixed-orientation-lp",
        height,
        None,
        None,
        f"fixed-orientation residual LP reaches width {width:.12g}, height {height:.12g}; endpoint margin {min_margin:.12g}; straight-line path margin {path_min_margin:.12g}",
    )


def residual_angle_endpoint_audit(
    jump: Jump,
    residual_angle_endpoints: dict[int, tuple[float, float, float, float, float]],
) -> Audit | None:
    status = residual_angle_endpoints.get(jump.rank)
    if status is None:
        return None
    angle_delta, width, height, min_margin, path_min_margin = status
    return Audit(
        jump.rank,
        jump.k,
        jump.source,
        "residual-angle-endpoint-fit",
        "boundary-stack-residual-angle-lp",
        height,
        None,
        None,
        f"residual-angle LP reaches width {width:.12g}, height {height:.12g}, angle delta {angle_delta:.12g}; endpoint margin {min_margin:.12g}; straight-line path margin {path_min_margin:.12g}",
    )


def audit_jump(
    jump: Jump,
    atlas,
    chained: dict[int, tuple[bool, float]],
    height_relaxed: dict[int, tuple[bool, float, float]],
    path_audits: dict[int, tuple[float, float, float]],
    coupled_boundary_paths: dict[int, tuple[float, float, float]],
    fixed_orientation_endpoints: dict[int, tuple[float, float, float, float]],
    residual_angle_endpoints: dict[int, tuple[float, float, float, float, float]],
    args: argparse.Namespace,
) -> Audit:
    for source_audit in (
        sheared_grid_audit(jump, args.samples, args.endpoint_tolerance),
        diagonal_chain_audit(jump, args.samples, args.endpoint_tolerance),
        layered_ends_audit(
            jump,
            args.samples,
            args.lp_angle_samples,
            args.endpoint_tolerance,
        ),
    ):
        if source_audit is not None and source_audit.status in {
            "continuous-bridge",
            "partial-open-bridge",
        }:
            return source_audit

    record = None
    if jump.selected.startswith("formula:"):
        cell = atlas.cell(
            int(round(jump.a_right * atlas.scale)),
            int(round(jump.t_right * atlas.scale)),
        )
        record = formula_record_for_cell(cell, atlas)

    row_offsets = row_offset_record_audit(
        jump,
        record,
        args.samples,
        args.lp_angle_samples,
        args.endpoint_tolerance,
    )
    if row_offsets is not None and row_offsets.status in {
        "continuous-bridge",
        "partial-open-bridge",
    }:
        return row_offsets

    rotation = rigid_rotation_audit(
        jump,
        record,
        args.samples,
        args.angle_samples,
        args.endpoint_tolerance,
    )
    if rotation is not None and rotation.status in {
        "continuous-bridge",
        "partial-open-bridge",
    }:
        return rotation

    subset_rotation = rigid_rotation_points_audit(
        jump,
        points_from_selected_subset(jump),
        args.samples,
        args.angle_samples,
        args.endpoint_tolerance,
        "numeric-rigid-rotation-selected-subset",
    )
    if subset_rotation is not None and subset_rotation.status in {
        "continuous-bridge",
        "partial-open-bridge",
    }:
        return subset_rotation

    sampled_path = path_audit(jump, path_audits)
    if sampled_path is not None:
        return sampled_path

    coupled_path = coupled_boundary_stack_audit(jump, coupled_boundary_paths)
    if coupled_path is not None:
        return coupled_path

    fixed_orientation_endpoint = fixed_orientation_endpoint_audit(
        jump, fixed_orientation_endpoints
    )
    if fixed_orientation_endpoint is not None:
        return fixed_orientation_endpoint

    residual_angle_endpoint = residual_angle_endpoint_audit(
        jump, residual_angle_endpoints
    )
    if residual_angle_endpoint is not None:
        return residual_angle_endpoint

    relaxed = height_relaxed_audit(jump, height_relaxed)
    if relaxed is not None:
        return relaxed

    analytic = sheared_grid_audit(jump, args.samples, args.endpoint_tolerance)
    if analytic is not None:
        return analytic
    analytic = diagonal_chain_audit(jump, args.samples, args.endpoint_tolerance)
    if analytic is not None:
        return analytic
    analytic = layered_ends_audit(
        jump,
        args.samples,
        args.lp_angle_samples,
        args.endpoint_tolerance,
    )
    if analytic is not None:
        return analytic
    if row_offsets is not None:
        return row_offsets
    if jump.classification == "squeezable-tilted-boundary":
        return fallback_audit(jump, chained)
    if rotation is not None and rotation.status == "not-bridged-by-tested-family":
        return with_chained_note(
            Audit(
                rotation.rank,
                rotation.k,
                rotation.source,
                "no-bridge-in-rigid-rotation",
                rotation.method,
                rotation.max_height,
                rotation.right_height,
                rotation.crossing_a,
                "selected formula witness does not bridge under rigid rotation",
            ),
            chained,
        )
    if rotation is not None and rotation.status == "rigid-rotation-impossible":
        # A failed rigid-rotation test is useful for fixed-pattern sources, but
        # local tilted boundary stacks have stronger positive evidence.
        fallback = fallback_audit(jump, chained)
        if fallback.status == "local-left-family":
            return fallback
        return with_chained_note(rotation, chained)
    if subset_rotation is not None:
        return subset_rotation
    return fallback_audit(jump, chained)


def write_audits(path: Path, audits: list[Audit]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", newline="") as stream:
        writer = csv.DictWriter(
            stream,
            fieldnames=[
                "rank",
                "k",
                "source",
                "status",
                "method",
                "max_height",
                "right_height",
                "crossing_a",
                "note",
            ],
            lineterminator="\n",
        )
        writer.writeheader()
        for audit in audits:
            writer.writerow(
                {
                    "rank": audit.rank,
                    "k": audit.k,
                    "source": audit.source,
                    "status": audit.status,
                    "method": audit.method,
                    "max_height": (
                        "" if audit.max_height is None else f"{audit.max_height:.12g}"
                    ),
                    "right_height": (
                        "" if audit.right_height is None else f"{audit.right_height:.12g}"
                    ),
                    "crossing_a": (
                        "" if audit.crossing_a is None else f"{audit.crossing_a:.12g}"
                    ),
                    "note": audit.note,
                }
            )


def parser() -> argparse.Namespace:
    argument_parser = argparse.ArgumentParser(description=__doc__)
    argument_parser.add_argument("--atlas-path", type=Path, default=Path("atlas/bounds.csv"))
    argument_parser.add_argument(
        "--classification-csv",
        type=Path,
        default=Path("build/continuity-work/atlas-jump-candidate-classification.csv"),
    )
    argument_parser.add_argument(
        "--chained-csv",
        type=Path,
        default=Path("build/continuity-work/chained-jump-squeezes-top44.csv"),
    )
    argument_parser.add_argument(
        "--height-relaxed-csv",
        type=Path,
        default=Path("build/continuity-work/height-relaxed-negative-cases.csv"),
    )
    argument_parser.add_argument(
        "--path-audit-csv",
        type=Path,
        action="append",
        default=[
            Path("build/continuity-work/height-relaxed-path-audit.csv"),
            Path("build/continuity-work/height-relaxed-path-rank41-waypoint-audit.csv"),
        ],
    )
    argument_parser.add_argument(
        "--coupled-boundary-stack-csv",
        type=Path,
        default=Path("build/continuity-work/boundary-stack-coupled-residual.csv"),
    )
    argument_parser.add_argument(
        "--fixed-orientation-lp-csv",
        type=Path,
        default=Path("build/continuity-work/boundary-stack-fixed-orientation-lp.csv"),
    )
    argument_parser.add_argument(
        "--residual-angle-lp-csv",
        type=Path,
        default=Path("build/continuity-work/boundary-stack-residual-angle-lp.csv"),
    )
    argument_parser.add_argument(
        "--output",
        type=Path,
        default=Path("build/continuity-work/jump-continuity-audit.csv"),
    )
    argument_parser.add_argument("--samples", type=int, default=21)
    argument_parser.add_argument("--angle-samples", type=int, default=6000)
    argument_parser.add_argument("--lp-angle-samples", type=int, default=161)
    argument_parser.add_argument("--endpoint-tolerance", type=float, default=1.0e-9)
    args = argument_parser.parse_args()
    if args.samples < 2:
        argument_parser.error("--samples must be at least 2")
    if args.angle_samples < 100:
        argument_parser.error("--angle-samples must be at least 100")
    if args.lp_angle_samples < 10:
        argument_parser.error("--lp-angle-samples must be at least 10")
    return args


def main() -> None:
    args = parser()
    atlas = read_atlas(args.atlas_path)
    chained = load_chained_status(args.chained_csv)
    height_relaxed = load_height_relaxed_status(args.height_relaxed_csv)
    path_audits = load_path_audit_status(args.path_audit_csv)
    coupled_boundary_paths = load_coupled_boundary_stack_status(
        args.coupled_boundary_stack_csv
    )
    fixed_orientation_endpoints = load_fixed_orientation_endpoint_status(
        args.fixed_orientation_lp_csv
    )
    residual_angle_endpoints = load_residual_angle_endpoint_status(
        args.residual_angle_lp_csv
    )
    audits = [
        audit_jump(
            jump,
            atlas,
            chained,
            height_relaxed,
            path_audits,
            coupled_boundary_paths,
            fixed_orientation_endpoints,
            residual_angle_endpoints,
            args,
        )
        for jump in read_jumps(args.classification_csv)
    ]
    write_audits(args.output, audits)
    counts: dict[str, int] = {}
    for audit in audits:
        counts[audit.status] = counts.get(audit.status, 0) + 1
    summary = " ".join(f"{status}={count}" for status, count in sorted(counts.items()))
    print(f"audited={len(audits)} {summary} output={args.output}")


if __name__ == "__main__":
    main()
