#!/usr/bin/env python3
"""Probe alternative residual formula sources for the rank 19 boundary stack.

Rank 19 is the remaining boundary-stack jump with only a local left family.
The inherited recursive residual has exactly 14 centers, so there is no subset
choice inside it.  The left endpoint does, however, trade a little width for
extra residual height.  This script scans nearby residual cells, reconstructs
any formula witness with at least 14 centers, substitutes its first 14 centers
under the tilted left boundary stack, and runs the same endpoint LP charts used
by ``boundary_stack_rank19_row_angle_probe.py``.

The output is exploratory negative/positive evidence only.  It writes under
``build/`` and does not update atlas data.
"""

from __future__ import annotations

import argparse
import csv
import math
import sys
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from boundary_stack_coupled_residual_probe import read_jump_endpoints
from boundary_stack_rank19_row_angle_probe import Rank19Model, solve_offsets
from cell_squeeze_common import read_atlas
from cell_squeeze_formulas import formula_record_for_cell, oriented_centers_for_cell
from construct_boundary_stack_squeezes import read_candidates, shifted_to_origin, span


def parse_values(raw: str) -> tuple[float, ...]:
    return tuple(float(part) for part in raw.split(",") if part.strip())


def row_for_residual(squares: list[dict[str, float]]) -> tuple[int, ...]:
    row_keys: list[float] = []
    row_for: list[int] = []
    for square in squares:
        for index, key in enumerate(row_keys):
            if abs(square["y"] - key) <= 1.0e-8:
                row_for.append(index)
                break
        else:
            row_for.append(len(row_keys))
            row_keys.append(square["y"])
    ordering = {
        old: new for new, old in enumerate(sorted(range(len(row_keys)), key=row_keys.__getitem__))
    }
    return tuple(ordering[row] for row in row_for)


def build_boundary(atlas_path: Path, classification_csv: Path) -> tuple[
    int,
    float,
    float,
    tuple[dict[str, float], ...],
]:
    atlas = read_atlas(atlas_path)
    endpoints = read_jump_endpoints(classification_csv)[19]
    candidates = {
        candidate.rank: candidate
        for candidate in read_candidates(classification_csv, atlas.scale)
    }
    candidate = candidates[19]
    cell = atlas.cell(candidate.a_index, candidate.b_index)
    columns = round(cell.a) + 1
    boundary_count = candidate.rows * columns
    boundary_theta = math.acos(endpoints.a_left / endpoints.a_right)
    cos_theta = math.cos(boundary_theta)
    sin_theta = math.sin(boundary_theta)
    boundary = tuple(
        {
            "x": column * cos_theta,
            "y": row / cos_theta + column * sin_theta,
            "theta": boundary_theta,
        }
        for row in range(candidate.rows)
        for column in range(columns)
    )
    return boundary_count, endpoints.a_left, endpoints.t_left, boundary


def candidate_models(
    atlas_path: Path,
    classification_csv: Path,
    a_min: int,
    a_max: int,
    b_min: int,
    b_max: int,
) -> list[tuple[tuple[int, int], str, tuple[float, float], Rank19Model]]:
    atlas = read_atlas(atlas_path)
    boundary_count, endpoint_a, endpoint_b, boundary = build_boundary(
        atlas_path, classification_csv
    )
    seen: set[tuple[str, int, int]] = set()
    models: list[tuple[tuple[int, int], str, tuple[float, float], Rank19Model]] = []
    for a_index in range(a_min, a_max + 1):
        for b_index in range(b_min, b_max + 1):
            if (a_index, b_index) not in atlas.cells:
                continue
            cell = atlas.cell(a_index, b_index)
            if cell.lower < 14:
                continue
            record = formula_record_for_cell(cell, atlas)
            if record is None or record.n < 14:
                continue
            oriented = oriented_centers_for_cell(record, cell)
            if oriented is None or len(oriented[0]) < 14:
                continue
            source_key = (record.source, record.width_index, record.height_index)
            if source_key in seen:
                continue
            seen.add(source_key)
            centers = oriented[0][:14]
            residual = shifted_to_origin(
                [
                    {"x": x, "y": y, "theta": theta}
                    for x, y, theta in centers
                ]
            )
            residual_width, residual_height = span(residual)
            residual_shift_y = endpoint_b - residual_height
            rows = row_for_residual(residual)
            theta0 = residual[0]["theta"]
            models.append(
                (
                    (a_index, b_index),
                    record.source,
                    (residual_width, residual_height),
                    Rank19Model(
                        boundary_count=boundary_count,
                        endpoint_a=endpoint_a,
                        endpoint_b=endpoint_b,
                        boundary=boundary,
                        residual_template=tuple(
                            {
                                "x": square["x"],
                                "y": square["y"] + residual_shift_y,
                                "theta": theta0,
                            }
                            for square in residual
                        ),
                        row_for_residual=rows,
                        theta0=theta0,
                    ),
                )
            )
    return models


def offset_candidates(row_count: int, values: tuple[float, ...]) -> list[tuple[str, tuple[float, ...]]]:
    candidates: list[tuple[str, tuple[float, ...]]] = [
        ("common", tuple([value] * row_count)) for value in values
    ]
    for first in values:
        for second in values:
            for third in values:
                if row_count == 3:
                    candidates.append(("row", (first, second, third)))
    return candidates


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--atlas-path", type=Path, default=Path("atlas/bounds.csv"))
    parser.add_argument(
        "--classification-csv",
        type=Path,
        default=Path("build/continuity-work/atlas-jump-candidate-classification.csv"),
    )
    parser.add_argument("--a-min", type=int, default=490)
    parser.add_argument("--a-max", type=int, default=500)
    parser.add_argument("--b-min", type=int, default=150)
    parser.add_argument("--b-max", type=int, default=174)
    parser.add_argument("--angle-values", default="-0.4,-0.325,-0.2,0,0.2,0.4")
    parser.add_argument(
        "--summary-csv",
        type=Path,
        default=Path("build/continuity-work/boundary-stack-rank19-residual-source.csv"),
    )
    return parser.parse_args()


def main() -> None:
    args = parse_args()
    values = parse_values(args.angle_values)
    rows: list[dict[str, object]] = []
    for (a_index, b_index), source, residual_span, model in candidate_models(
        args.atlas_path,
        args.classification_csv,
        args.a_min,
        args.a_max,
        args.b_min,
        args.b_max,
    ):
        row_count = max(model.row_for_residual) + 1
        best_relaxed = None
        exact_fit = None
        best_mode = ""
        best_offsets: tuple[float, ...] = ()
        samples = offset_candidates(row_count, values)
        for mode, offsets in samples:
            exact = solve_offsets(model, offsets, relaxed=False)
            if exact is not None:
                exact_fit = exact
                best_mode = mode
                best_offsets = offsets
                break
            relaxed = solve_offsets(model, offsets, relaxed=True)
            if relaxed is not None and (
                best_relaxed is None or relaxed[0] < best_relaxed[0]
            ):
                best_relaxed = relaxed
                best_mode = mode
                best_offsets = offsets
        if exact_fit is not None:
            _, width, height, margin, pair = exact_fit
            status = "endpoint-fit"
            relaxed_overlap = ""
        elif best_relaxed is not None:
            overlap, width, height, margin, pair = best_relaxed
            status = "no-endpoint-fit"
            relaxed_overlap = f"{overlap:.12g}"
        else:
            width = height = margin = float("nan")
            pair = (-1, -1)
            status = "no-lp-chart"
            relaxed_overlap = ""
        rows.append(
            {
                "status": status,
                "residual_cell": f"{a_index},{b_index}",
                "source": source,
                "residual_width": f"{residual_span[0]:.12g}",
                "residual_height": f"{residual_span[1]:.12g}",
                "samples": len(samples),
                "best_relaxed_overlap": relaxed_overlap,
                "width": f"{width:.12g}",
                "height": f"{height:.12g}",
                "margin": f"{margin:.12g}",
                "pair": f"{pair[0]}-{pair[1]}",
                "mode": best_mode,
                "offsets": ",".join(f"{offset:.12g}" for offset in best_offsets),
            }
        )

    args.summary_csv.parent.mkdir(parents=True, exist_ok=True)
    fieldnames = [
        "status",
        "residual_cell",
        "source",
        "residual_width",
        "residual_height",
        "samples",
        "best_relaxed_overlap",
        "width",
        "height",
        "margin",
        "pair",
        "mode",
        "offsets",
    ]
    with args.summary_csv.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=fieldnames, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    print(f"rows={len(rows)} output={args.summary_csv}")


if __name__ == "__main__":
    main()
