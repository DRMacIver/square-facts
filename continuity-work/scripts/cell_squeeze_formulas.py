"""Formula-family virtual witnesses for atlas cell squeeze diagnostics."""

from __future__ import annotations

import math
import re

from cell_squeeze_common import (
    AtlasCell,
    AtlasData,
    WitnessRecord,
    make_dimension_record,
    make_virtual_record,
)


def axis_grid_record(cell: AtlasCell, scale: int) -> WitnessRecord | None:
    columns = cell.a_index // scale + 1
    rows = cell.b_index // scale + 1
    centers = [
        (float(column), float(row), 0.0)
        for row in range(rows)
        for column in range(columns)
    ]
    return make_virtual_record("formula:axis_grid", "axis_grid", centers, scale)


def diagonal_chain_record(cell: AtlasCell, scale: int) -> WitnessRecord | None:
    count = math.isqrt(cell.a_index * cell.a_index + cell.b_index * cell.b_index)
    count = count // scale + 1
    if count <= 0:
        return None
    angle = math.atan2(cell.b, cell.a) if cell.a or cell.b else 0.0
    centers = [
        (index * math.cos(angle), index * math.sin(angle), angle)
        for index in range(count)
    ]
    return make_virtual_record(
        f"formula:diagonal_chain:{cell.a_index},{cell.b_index}",
        "diagonal_chain",
        centers,
        scale,
    )


def sheared_grid_dimensions(
    width: float,
    height: float,
    rows: int,
    columns: int,
) -> tuple[float, float] | None:
    row_span = rows - 1
    column_span = columns - 1
    if rows < 2 or columns < 2:
        return None
    if height >= column_span and width >= row_span:
        return float(row_span), float(column_span)
    if height <= 0 or height >= row_span:
        return None
    required_width = (
        row_span * column_span
        + height * math.sqrt(max(0.0, row_span * row_span - height * height))
    ) / height
    if required_width <= width + 1.0e-9:
        return required_width, height
    return None


def sheared_grid_record(
    cell: AtlasCell, rows: int, columns: int, scale: int
) -> WitnessRecord | None:
    dimensions = sheared_grid_dimensions(cell.a, cell.b, rows, columns)
    swapped = False
    if dimensions is None:
        dimensions = sheared_grid_dimensions(cell.b, cell.a, rows, columns)
        swapped = True
    if dimensions is None:
        return None
    span_width, span_height = dimensions
    if swapped:
        span_width, span_height = span_height, span_width
    return make_dimension_record(
        f"formula:sheared_grid:{rows}x{columns}",
        f"sheared_grid:{rows}x{columns}",
        rows * columns,
        span_width,
        span_height,
        scale,
    )


def floor_scaled_sqrt_index(index: int, d: int, scale: int) -> int:
    return math.isqrt(index * index * d) // scale


def lattice_record(
    cell: AtlasCell,
    kind: str,
    d: int,
    p: int,
    q: int,
    scale: int,
) -> WitnessRecord | None:
    m = floor_scaled_sqrt_index(cell.a_index, d, scale)
    n = floor_scaled_sqrt_index(cell.b_index, d, scale)
    by_color: dict[tuple[int, int], list[tuple[int, int]]] = {}
    for x in range(m + 1):
        for y in range(n + 1):
            color = ((p * x + q * y) % d, (-q * x + p * y) % d)
            by_color.setdefault(color, []).append((x, y))
    if not by_color:
        return None
    points = max(by_color.values(), key=len)
    if len(points) < cell.lower:
        return None

    theta = math.atan2(q, p)
    root_d = math.sqrt(d)
    centers = [
        (x / root_d, y / root_d, theta)
        for x, y in sorted(points, key=lambda point: (point[0], point[1]))
    ]
    return make_virtual_record(
        f"formula:lattice_{kind}:D={d},w=({p},{q})",
        f"lattice_{kind}:D={d},w=({p},{q})",
        centers,
        scale,
        count=cell.lower,
    )


LAYERED_45_ROW_BOUNDS: dict[str, tuple[int, int, int]] = {
    "1-3-2": (6, 5, 5),
    "1-3-4-2": (10, 7, 7),
    "1-3-5-6-4-2": (21, 11, 11),
    "1-3-5-7-6-4-2": (28, 13, 13),
}


def layered_45_record(cell: AtlasCell, pattern: str, scale: int) -> WitnessRecord | None:
    data = LAYERED_45_ROW_BOUNDS.get(pattern)
    if data is None:
        return None
    count, width_numerator, height_numerator = data
    span_width = width_numerator / math.sqrt(8.0)
    span_height = height_numerator / math.sqrt(8.0)
    if count < cell.lower:
        return None
    if span_width <= cell.a + 1.0e-9 and span_height <= cell.b + 1.0e-9:
        pass
    elif span_height <= cell.a + 1.0e-9 and span_width <= cell.b + 1.0e-9:
        span_width, span_height = span_height, span_width
    else:
        return None
    return make_dimension_record(
        f"formula:layered_45_rows:{pattern}",
        f"layered_45_rows:{pattern}",
        cell.lower,
        span_width,
        span_height,
        scale,
    )


def layered_ends_record(
    cell: AtlasCell,
    interior_length: int,
    first_length: int,
    last_length: int,
    rows: int,
    norm_square: int,
    p: int,
    q: int,
    scale: int,
) -> WitnessRecord | None:
    lengths = (first_length,) + (interior_length,) * (rows - 2) + (last_length,)
    if sum(lengths) < cell.lower or p * p + q * q != norm_square:
        return None
    offset_shift = interior_length - first_length
    offsets = (0,) + tuple(row * q - offset_shift * p for row in range(1, rows))
    root_norm = math.sqrt(norm_square)
    theta = math.atan2(q, p)
    centers: list[tuple[float, float, float]] = []
    for row, length in enumerate(lengths):
        offset = offsets[row]
        for column in range(length):
            t_numerator = offset + column * p
            centers.append(
                (
                    (p * t_numerator - q * row * p) / (p * root_norm),
                    (q * t_numerator + p * row * p) / (p * root_norm),
                    theta,
                )
            )
    record = make_virtual_record(
        (
            "formula:layered_ends:"
            f"m={interior_length},e0={first_length},e1={last_length},"
            f"rows={rows},D={norm_square},w=({p},{q})"
        ),
        (
            "layered_ends:"
            f"m={interior_length},e0={first_length},e1={last_length},"
            f"rows={rows},D={norm_square},w=({p},{q})"
        ),
        centers,
        scale,
        count=cell.lower,
    )
    if record is not None and record.fits_either(cell.a_index, cell.b_index):
        return record
    return None


def boundary_stack_record(
    cell: AtlasCell,
    axis: str,
    rows: int,
    clearance: int,
    atlas: AtlasData,
    seen: set[tuple[int, int]],
) -> WitnessRecord | None:
    if axis == "y":
        horizontal_count = cell.a_index // atlas.scale + 1
        margin = rows * atlas.scale + clearance
        residual_index = (cell.a_index, cell.b_index - margin)
        if residual_index[1] < 0:
            return None
        residual_cell = atlas.cell(*residual_index)
        residual = formula_record_for_cell(residual_cell, atlas, seen)
        boundary_count = rows * horizontal_count
        residual_count = max(0, cell.lower - boundary_count)
        residual_width = residual.span_width if residual is not None else residual_cell.a
        residual_height = (
            residual.span_height if residual is not None else residual_cell.b
        )
        span_width = max(float(horizontal_count - 1), residual_width)
        span_height = (
            float(rows - 1)
            if residual_count == 0
            else rows + clearance / atlas.scale + residual_height
        )
    else:
        vertical_count = cell.b_index // atlas.scale + 1
        margin = rows * atlas.scale + clearance
        residual_index = (cell.a_index - margin, cell.b_index)
        if residual_index[0] < 0:
            return None
        residual_cell = atlas.cell(*residual_index)
        residual = formula_record_for_cell(residual_cell, atlas, seen)
        boundary_count = rows * vertical_count
        residual_count = max(0, cell.lower - boundary_count)
        residual_width = residual.span_width if residual is not None else residual_cell.a
        residual_height = (
            residual.span_height if residual is not None else residual_cell.b
        )
        span_width = (
            float(rows - 1)
            if residual_count == 0
            else rows + clearance / atlas.scale + residual_width
        )
        span_height = max(float(vertical_count - 1), residual_height)
    return make_dimension_record(
        f"formula:n_boundary_stack_{axis}:rows={rows},clearance={clearance}",
        f"n_boundary_stack_{axis}:rows={rows},clearance={clearance}",
        cell.lower,
        span_width,
        span_height,
        atlas.scale,
    )


def formula_record_for_cell(
    cell: AtlasCell, atlas: AtlasData, seen: set[tuple[int, int]] | None = None
) -> WitnessRecord | None:
    if seen is None:
        seen = set()
    key = (cell.a_index, cell.b_index)
    if key in seen:
        return None
    seen = set(seen)
    seen.add(key)
    source = cell.lower_source

    if source == "axis_grid":
        return axis_grid_record(cell, atlas.scale)
    if source == "diagonal_chain":
        return diagonal_chain_record(cell, atlas.scale)

    match = re.fullmatch(r"sheared_grid:(\d+)x(\d+)", source)
    if match is not None:
        rows, columns = (int(match.group(1)), int(match.group(2)))
        return sheared_grid_record(cell, rows, columns, atlas.scale)

    match = re.fullmatch(r"lattice_(average|exact):D=(\d+),w=\((\d+),(\d+)\)", source)
    if match is not None:
        kind = match.group(1)
        d, p, q = (int(match.group(2)), int(match.group(3)), int(match.group(4)))
        return lattice_record(cell, kind, d, p, q, atlas.scale)

    match = re.fullmatch(r"layered_45_rows:([0-9-]+)", source)
    if match is not None:
        return layered_45_record(cell, match.group(1), atlas.scale)

    match = re.fullmatch(
        r"layered_ends:m=(\d+),e0=(\d+),e1=(\d+),"
        r"rows=(\d+),D=(\d+),w=\((\d+),(\d+)\)",
        source,
    )
    if match is not None:
        return layered_ends_record(
            cell,
            int(match.group(1)),
            int(match.group(2)),
            int(match.group(3)),
            int(match.group(4)),
            int(match.group(5)),
            int(match.group(6)),
            int(match.group(7)),
            atlas.scale,
        )

    match = re.fullmatch(r"n_boundary_stack_([xy]):rows=(\d+),clearance=(\d+)", source)
    if match is not None:
        axis = match.group(1)
        rows = int(match.group(2))
        clearance = int(match.group(3))
        return boundary_stack_record(cell, axis, rows, clearance, atlas, seen)

    match = re.fullmatch(r"symmetry:(\d+),(\d+)", source)
    if match is not None:
        swapped_cell = atlas.cell(int(match.group(1)), int(match.group(2)))
        record = formula_record_for_cell(swapped_cell, atlas, seen)
        if record is None:
            return None
        centers = [
            (
                float(record.raw_squares[index]["y"]),
                float(record.raw_squares[index]["x"]),
                float(record.raw_squares[index]["theta"]) + math.pi / 2.0,
            )
            for index in record.square_indices
        ]
        return make_virtual_record(
            f"formula:symmetry:{swapped_cell.a_index},{swapped_cell.b_index}",
            source,
            centers,
            atlas.scale,
            count=cell.lower,
            lp_supported=record.lp_supported,
        )

    return None
