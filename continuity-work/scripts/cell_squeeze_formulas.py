"""Formula-family virtual witnesses for atlas cell squeeze diagnostics."""

from __future__ import annotations

import itertools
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


def sheared_grid_centers(
    width: float,
    height: float,
    rows: int,
    columns: int,
) -> list[tuple[float, float, float]] | None:
    dimensions = sheared_grid_dimensions(width, height, rows, columns)
    if dimensions is None:
        return None
    span_width, span_height = dimensions
    row_span = rows - 1
    column_span = columns - 1
    if span_width == float(row_span) and span_height == float(column_span):
        return [
            (float(row), float(column), 0.0)
            for row in range(rows)
            for column in range(columns)
        ]

    s = span_height / row_span
    if not 0.0 < s <= 1.0:
        return None
    gamma = math.sqrt(max(0.0, 1.0 - s * s))
    theta = math.atan2(s, gamma)
    return [
        (row * gamma + column / s, row * s, theta)
        for row in range(rows)
        for column in range(columns)
    ]


def sheared_grid_record(
    cell: AtlasCell, rows: int, columns: int, scale: int
) -> WitnessRecord | None:
    centers = sheared_grid_centers(cell.a, cell.b, rows, columns)
    lp_supported = True
    if centers is None:
        centers = sheared_grid_centers(cell.b, cell.a, rows, columns)
        if centers is not None:
            centers = [(y, x, math.pi / 2.0 - theta) for x, y, theta in centers]
    if centers is None:
        return None
    return make_virtual_record(
        f"formula:sheared_grid:{rows}x{columns}",
        f"sheared_grid:{rows}x{columns}",
        centers,
        scale,
        lp_supported=lp_supported,
    )


def tiled_corner_center_centers(
    width: float,
    height: float,
    x_cells: int,
    y_cells: int,
) -> list[tuple[float, float, float]] | None:
    if x_cells <= 0 or y_cells <= 0:
        return None
    tile_width = width / x_cells
    tile_height = height / y_cells
    if tile_width <= 0.0 or tile_height <= 0.0:
        return None
    reciprocal_norm = math.hypot(1.0 / tile_width, 1.0 / tile_height)
    if reciprocal_norm > 1.0 + 1.0e-9:
        return None
    theta = math.atan2(1.0 / tile_height, 1.0 / tile_width)
    centers: list[tuple[float, float, float]] = []
    for y_index in range(y_cells + 1):
        for x_index in range(x_cells + 1):
            centers.append((x_index * tile_width, y_index * tile_height, theta))
    for y_index in range(y_cells):
        for x_index in range(x_cells):
            centers.append(
                (
                    (x_index + 0.5) * tile_width,
                    (y_index + 0.5) * tile_height,
                    theta,
                )
            )
    return centers


def tiled_corner_center_record(
    cell: AtlasCell, x_cells: int, y_cells: int, scale: int
) -> WitnessRecord | None:
    centers = tiled_corner_center_centers(cell.a, cell.b, x_cells, y_cells)
    if centers is None:
        centers = tiled_corner_center_centers(cell.b, cell.a, x_cells, y_cells)
        if centers is not None:
            centers = [(y, x, math.pi / 2.0 - theta) for x, y, theta in centers]
    if centers is None:
        return None
    return make_virtual_record(
        f"formula:tiled_corner_center:{x_cells}x{y_cells}",
        f"tiled_corner_center:{x_cells}x{y_cells}",
        centers,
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


def layered_45_centers(pattern: str) -> list[tuple[float, float, float]] | None:
    try:
        lengths = tuple(int(part) for part in pattern.split("-"))
    except ValueError:
        return None
    if not lengths or any(length <= 0 for length in lengths):
        return None
    max_length = max(lengths)
    root_two = math.sqrt(2.0)
    theta = math.pi / 4.0
    centers: list[tuple[float, float, float]] = []
    for row, length in enumerate(lengths):
        alpha = (max_length - length) / 2.0
        for column in range(length):
            square_axis_x = alpha + column
            x = (square_axis_x - row) / root_two
            y = (square_axis_x + row) / root_two
            centers.append((x, y, theta))
    return centers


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
    centers = layered_45_centers(pattern)
    if centers is None or len(centers) != count:
        return None
    record = make_virtual_record(
        f"formula:layered_45_rows:{pattern}",
        f"layered_45_rows:{pattern}",
        centers,
        scale,
        count=cell.lower,
    )
    if record is None:
        return None
    if record.fits_either(cell.a_index, cell.b_index):
        return record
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


def alternating_45_chain_record(cell: AtlasCell, scale: int) -> WitnessRecord | None:
    def centers_for(width: float, height: float) -> list[tuple[float, float, float]]:
        tau = max(1.0 / math.sqrt(2.0), math.sqrt(2.0) - width)
        if tau <= 0.0:
            return []
        count = int(math.floor(height / tau + 1.0e-9)) + 1
        return [
            (0.0 if index % 2 == 0 else width, index * tau, math.pi / 4.0)
            for index in range(count)
        ]

    centers = centers_for(cell.a, cell.b)
    if len(centers) < cell.lower:
        swapped_centers = centers_for(cell.b, cell.a)
        if len(swapped_centers) >= cell.lower:
            centers = [
                (y, x, math.pi / 2.0 - theta) for x, y, theta in swapped_centers
            ]
    if len(centers) < cell.lower:
        return None
    record = make_virtual_record(
        "formula:alternating_45_chain",
        "alternating_45_chain",
        centers,
        scale,
        count=cell.lower,
    )
    if record is not None and record.fits_either(cell.a_index, cell.b_index):
        return record
    return None


def record_from_subset(
    label: str,
    source: str,
    witness: WitnessRecord,
    indices: tuple[int, ...],
    scale: int,
) -> WitnessRecord | None:
    centers = [
        (
            float(witness.raw_squares[index]["x"]),
            float(witness.raw_squares[index]["y"]),
            float(witness.raw_squares[index]["theta"]),
        )
        for index in indices
    ]
    return make_virtual_record(label, source, centers, scale)


def oriented_centers_for_cell(
    witness: WitnessRecord, cell: AtlasCell
) -> tuple[list[tuple[float, float, float]], float, float] | None:
    centers = [
        (
            float(witness.raw_squares[index]["x"]),
            float(witness.raw_squares[index]["y"]),
            float(witness.raw_squares[index]["theta"]),
        )
        for index in witness.square_indices
    ]
    if witness.fits_direct(cell.a_index, cell.b_index):
        return centers, witness.span_width, witness.span_height
    if witness.fits_swapped(cell.a_index, cell.b_index):
        return (
            [(y, x, math.pi / 2.0 - theta) for x, y, theta in centers],
            witness.span_height,
            witness.span_width,
        )
    return None


def subadditive_lower_record(
    cell: AtlasCell,
    axis: str,
    split: int,
    atlas: AtlasData,
    seen: set[tuple[int, int]],
    extra_records: dict[tuple[int, int], WitnessRecord] | None = None,
) -> WitnessRecord | None:
    if axis == "x":
        extended_index = (cell.a_index + split, cell.b_index)
    else:
        extended_index = (cell.a_index, cell.b_index + split)
    if extended_index not in atlas.cells:
        return None
    extended = atlas.cell(*extended_index)
    witness = formula_record_for_cell(extended, atlas, seen, extra_records)
    if witness is None or not witness.lp_supported or witness.n < cell.lower:
        return None

    if witness.n <= 22:
        for indices in itertools.combinations(witness.square_indices, cell.lower):
            record = record_from_subset(
                (
                    "formula:"
                    f"subadditive_{axis}_lower:*-{split}"
                    f"#subset:{extended.a_index},{extended.b_index}"
                ),
                f"subadditive_{axis}_lower:*-{split}",
                witness,
                indices,
                atlas.scale,
            )
            if record is not None and record.fits_either(cell.a_index, cell.b_index):
                return record

    coordinate = "x" if axis == "x" else "y"
    threshold = split / atlas.scale
    kept = tuple(
        index
        for index in witness.square_indices
        if float(witness.raw_squares[index][coordinate]) >= threshold - 1.0e-9
    )
    if len(kept) >= cell.lower:
        record = record_from_subset(
            (
                "formula:"
                f"subadditive_{axis}_lower:*-{split}"
                f"#right:{extended.a_index},{extended.b_index}"
            ),
            f"subadditive_{axis}_lower:*-{split}",
            witness,
            kept[: cell.lower],
            atlas.scale,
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
    extra_records: dict[tuple[int, int], WitnessRecord] | None = None,
) -> WitnessRecord | None:
    if axis == "y":
        horizontal_count = cell.a_index // atlas.scale + 1
        margin = rows * atlas.scale + clearance
        residual_index = (cell.a_index, cell.b_index - margin)
        if residual_index[1] < 0:
            return None
        residual_cell = atlas.cell(*residual_index)
        residual = formula_record_for_cell(residual_cell, atlas, seen, extra_records)
        residual_oriented = (
            None if residual is None else oriented_centers_for_cell(residual, residual_cell)
        )
        boundary_count = rows * horizontal_count
        residual_count = max(0, cell.lower - boundary_count)
        residual_width = (
            residual_oriented[1] if residual_oriented is not None else residual_cell.a
        )
        residual_height = (
            residual_oriented[2] if residual_oriented is not None else residual_cell.b
        )
        span_width = max(float(horizontal_count - 1), residual_width)
        span_height = (
            float(rows - 1)
            if residual_count == 0
            else rows + clearance / atlas.scale + residual_height
        )
        centers = [
            (float(column), float(row), 0.0)
            for row in range(rows)
            for column in range(horizontal_count)
        ]
        if residual_count > 0:
            if (
                residual is None
                or not residual.lp_supported
                or residual_oriented is None
                or len(residual_oriented[0]) < residual_count
            ):
                return make_dimension_record(
                    f"formula:n_boundary_stack_{axis}:rows={rows},clearance={clearance}",
                    f"n_boundary_stack_{axis}:rows={rows},clearance={clearance}",
                    cell.lower,
                    span_width,
                    span_height,
                    atlas.scale,
                )
            residual_centers = residual_oriented[0]
            centers.extend(
                (
                    x,
                    rows
                    + clearance / atlas.scale
                    + y,
                    theta,
                )
                for x, y, theta in residual_centers[:residual_count]
            )
    else:
        vertical_count = cell.b_index // atlas.scale + 1
        margin = rows * atlas.scale + clearance
        residual_index = (cell.a_index - margin, cell.b_index)
        if residual_index[0] < 0:
            return None
        residual_cell = atlas.cell(*residual_index)
        residual = formula_record_for_cell(residual_cell, atlas, seen, extra_records)
        residual_oriented = (
            None if residual is None else oriented_centers_for_cell(residual, residual_cell)
        )
        boundary_count = rows * vertical_count
        residual_count = max(0, cell.lower - boundary_count)
        residual_width = (
            residual_oriented[1] if residual_oriented is not None else residual_cell.a
        )
        residual_height = (
            residual_oriented[2] if residual_oriented is not None else residual_cell.b
        )
        span_width = (
            float(rows - 1)
            if residual_count == 0
            else rows + clearance / atlas.scale + residual_width
        )
        span_height = max(float(vertical_count - 1), residual_height)
        centers = [
            (float(row), float(column), 0.0)
            for row in range(rows)
            for column in range(vertical_count)
        ]
        if residual_count > 0:
            if (
                residual is None
                or not residual.lp_supported
                or residual_oriented is None
                or len(residual_oriented[0]) < residual_count
            ):
                return make_dimension_record(
                    f"formula:n_boundary_stack_{axis}:rows={rows},clearance={clearance}",
                    f"n_boundary_stack_{axis}:rows={rows},clearance={clearance}",
                    cell.lower,
                    span_width,
                    span_height,
                    atlas.scale,
                )
            residual_centers = residual_oriented[0]
            centers.extend(
                (
                    rows
                    + clearance / atlas.scale
                    + x,
                    y,
                    theta,
                )
                for x, y, theta in residual_centers[:residual_count]
            )

    record = make_virtual_record(
        f"formula:n_boundary_stack_{axis}:rows={rows},clearance={clearance}",
        f"n_boundary_stack_{axis}:rows={rows},clearance={clearance}",
        centers,
        atlas.scale,
        count=cell.lower,
    )
    if record is not None and record.fits_either(cell.a_index, cell.b_index):
        return record
    return make_dimension_record(
        f"formula:n_boundary_stack_{axis}:rows={rows},clearance={clearance}",
        f"n_boundary_stack_{axis}:rows={rows},clearance={clearance}",
        cell.lower,
        span_width,
        span_height,
        atlas.scale,
    )


def formula_record_for_cell(
    cell: AtlasCell,
    atlas: AtlasData,
    seen: set[tuple[int, int]] | None = None,
    extra_records: dict[tuple[int, int], WitnessRecord] | None = None,
) -> WitnessRecord | None:
    if seen is None:
        seen = set()
    key = (cell.a_index, cell.b_index)
    if extra_records is not None:
        record = extra_records.get(key)
        if (
            record is not None
            and record.valid
            and record.n >= cell.lower
            and record.fits_either(cell.a_index, cell.b_index)
        ):
            return record
    if key in seen:
        return None
    seen = set(seen)
    seen.add(key)
    source = cell.lower_source

    if source == "axis_grid":
        return axis_grid_record(cell, atlas.scale)
    if source == "diagonal_chain":
        return diagonal_chain_record(cell, atlas.scale)
    if source == "alternating_45_chain":
        return alternating_45_chain_record(cell, atlas.scale)

    match = re.fullmatch(r"sheared_grid:(\d+)x(\d+)", source)
    if match is not None:
        rows, columns = (int(match.group(1)), int(match.group(2)))
        return sheared_grid_record(cell, rows, columns, atlas.scale)

    match = re.fullmatch(r"tiled_corner_center:(\d+)x(\d+)", source)
    if match is not None:
        x_cells, y_cells = (int(match.group(1)), int(match.group(2)))
        return tiled_corner_center_record(cell, x_cells, y_cells, atlas.scale)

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

    match = re.fullmatch(
        r"layered_end:m=(\d+),e=(\d+),rows=(\d+),D=(\d+),w=\((\d+),(\d+)\)",
        source,
    )
    if match is not None:
        end_length = int(match.group(2))
        return layered_ends_record(
            cell,
            int(match.group(1)),
            end_length,
            end_length,
            int(match.group(3)),
            int(match.group(4)),
            int(match.group(5)),
            int(match.group(6)),
            atlas.scale,
        )

    match = re.fullmatch(r"n_boundary_stack_([xy]):rows=(\d+),clearance=(\d+)", source)
    if match is not None:
        axis = match.group(1)
        rows = int(match.group(2))
        clearance = int(match.group(3))
        return boundary_stack_record(
            cell, axis, rows, clearance, atlas, seen, extra_records
        )

    match = re.fullmatch(r"subadditive_([xy])_lower:\*-(\d+)", source)
    if match is not None:
        return subadditive_lower_record(
            cell, match.group(1), int(match.group(2)), atlas, seen, extra_records
        )

    match = re.fullmatch(r"symmetry:(\d+),(\d+)", source)
    if match is not None:
        swapped_cell = atlas.cell(int(match.group(1)), int(match.group(2)))
        record = formula_record_for_cell(swapped_cell, atlas, seen, extra_records)
        if record is None:
            return None
        centers = [
            (
                float(record.raw_squares[index]["y"]),
                float(record.raw_squares[index]["x"]),
                math.pi / 2.0 - float(record.raw_squares[index]["theta"]),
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
