#!/usr/bin/env python3
"""Scan two-parameter residual-angle detours through boundary-stack gaps.

The residual-angle waypoint chart for ranks 4 and 5 has left endpoint fits but
becomes infeasible along the linear residual-angle schedule.  This diagnostic
keeps the same boundary tilt parameter but lets the common residual angle vary
independently.  It samples the resulting grid and reports whether the right
witness and left endpoint lie in the same sampled feasible component.

This is exploratory chart evidence only.  It writes summaries under ``build/``
and does not update atlas data.
"""

from __future__ import annotations

import argparse
import csv
import sys
from collections import deque
from dataclasses import replace
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from boundary_stack_residual_angle_waypoint_path_probe import (
    audit_path,
    build_model,
    load_angle_deltas,
    parse_int_set,
    solve_waypoint,
)
from cell_squeeze_common import read_atlas
from construct_boundary_stack_squeezes import read_candidates


def trial_model_for(model, fraction: float, angle_delta: float):
    if abs(fraction) <= 1.0e-12:
        return model
    return replace(model, residual_angle_delta=angle_delta / fraction)


def sampled_values(
    low: float, high: float, samples: int, extra_values: list[float]
) -> list[float]:
    values = [
        low + (high - low) * index / (samples - 1) for index in range(samples)
    ]
    values.extend(value for value in extra_values if low <= value <= high)
    values.sort()
    result: list[float] = []
    for value in values:
        if not result or abs(value - result[-1]) > 1.0e-12:
            result.append(value)
    return result


def solve_fraction_angle(
    model,
    fraction: float,
    angle_delta: float,
) -> tuple[bool, str]:
    if abs(fraction) <= 1.0e-12:
        if abs(angle_delta) > 1.0e-12:
            return False, "nonzero residual angle at zero boundary tilt"
    trial_model = trial_model_for(model, fraction, angle_delta)
    width_cap = model.endpoint_a if fraction >= 1.0 - 1.0e-12 else model.right_a
    try:
        solve_waypoint(trial_model, fraction, list(model.right_squares), width_cap)
        return True, ""
    except ValueError as exc:
        return False, str(exc)


def packing_for_node(
    model,
    fraction: float,
    angle_delta: float,
    previous: list[dict[str, float]] | None,
) -> list[dict[str, float]]:
    if abs(fraction) <= 1.0e-12:
        if abs(angle_delta) > 1.0e-12:
            raise ValueError("nonzero residual angle at zero boundary tilt")
        return list(model.right_squares)
    trial_model = trial_model_for(model, fraction, angle_delta)
    width_cap = model.endpoint_a if fraction >= 1.0 - 1.0e-12 else model.right_a
    return solve_waypoint(
        trial_model,
        fraction,
        list(model.right_squares) if previous is None else previous,
        width_cap,
    )


def audit_node_path(
    model,
    path: list[tuple[int, int]],
    fractions: list[float],
    angle_deltas: list[float],
    samples: int,
    *,
    sequential: bool,
) -> tuple[str, tuple[float, int, float, tuple[int, int], float, float] | None, str]:
    packings: list[list[dict[str, float]]] = []
    previous: list[dict[str, float]] | None = None
    try:
        for row, column in path:
            previous = packing_for_node(
                model,
                fractions[row],
                angle_deltas[column],
                previous if sequential else None,
            )
            packings.append(previous)
    except ValueError as exc:
        return "lp-failed", None, str(exc)
    return "ok", audit_path(packings, samples), ""


def components(feasible: list[list[bool]]) -> list[list[tuple[int, int]]]:
    if not feasible:
        return []
    rows = len(feasible)
    columns = len(feasible[0])
    seen = [[False] * columns for _ in range(rows)]
    result: list[list[tuple[int, int]]] = []
    for row in range(rows):
        for column in range(columns):
            if seen[row][column] or not feasible[row][column]:
                continue
            queue = deque([(row, column)])
            seen[row][column] = True
            component: list[tuple[int, int]] = []
            while queue:
                current_row, current_column = queue.popleft()
                component.append((current_row, current_column))
                for row_step in (-1, 0, 1):
                    for column_step in (-1, 0, 1):
                        if row_step == 0 and column_step == 0:
                            continue
                        next_row = current_row + row_step
                        next_column = current_column + column_step
                        if not (0 <= next_row < rows and 0 <= next_column < columns):
                            continue
                        if seen[next_row][next_column] or not feasible[next_row][next_column]:
                            continue
                        seen[next_row][next_column] = True
                        queue.append((next_row, next_column))
            result.append(component)
    return result


def component_lookup(
    comps: list[list[tuple[int, int]]]
) -> dict[tuple[int, int], int]:
    lookup: dict[tuple[int, int], int] = {}
    for index, component in enumerate(comps):
        for node in component:
            lookup[node] = index
    return lookup


def path_between(
    feasible: list[list[bool]],
    start: tuple[int, int],
    end: tuple[int, int],
) -> list[tuple[int, int]]:
    if not feasible[start[0]][start[1]] or not feasible[end[0]][end[1]]:
        return []
    rows = len(feasible)
    columns = len(feasible[0])
    queue = deque([start])
    parents: dict[tuple[int, int], tuple[int, int] | None] = {start: None}
    while queue:
        node = queue.popleft()
        if node == end:
            break
        row, column = node
        for row_step in (-1, 0, 1):
            for column_step in (-1, 0, 1):
                if row_step == 0 and column_step == 0:
                    continue
                next_node = (row + row_step, column + column_step)
                next_row, next_column = next_node
                if not (0 <= next_row < rows and 0 <= next_column < columns):
                    continue
                if next_node in parents or not feasible[next_row][next_column]:
                    continue
                parents[next_node] = node
                queue.append(next_node)
    if end not in parents:
        return []
    path = [end]
    while path[-1] != start:
        parent = parents[path[-1]]
        assert parent is not None
        path.append(parent)
    path.reverse()
    return path


def range_for_component(
    component: list[tuple[int, int]],
    fractions: list[float],
    angle_deltas: list[float],
) -> tuple[float, float, float, float]:
    fraction_values = [fractions[row] for row, _ in component]
    angle_values = [angle_deltas[column] for _, column in component]
    return (
        min(fraction_values),
        max(fraction_values),
        min(angle_values),
        max(angle_values),
    )


def nearest_index(values: list[float], target: float) -> int:
    return min(range(len(values)), key=lambda index: abs(values[index] - target))


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--atlas-path", type=Path, default=Path("atlas/bounds.csv"))
    parser.add_argument(
        "--classification-csv",
        type=Path,
        default=Path("build/continuity-work/atlas-jump-candidate-classification.csv"),
    )
    parser.add_argument(
        "--residual-angle-csv",
        type=Path,
        default=Path("build/continuity-work/boundary-stack-residual-angle-lp.csv"),
    )
    parser.add_argument("--ranks", default="4,5")
    parser.add_argument("--fraction-samples", type=int, default=51)
    parser.add_argument("--angle-min", type=float, default=-0.45)
    parser.add_argument("--angle-max", type=float, default=0.15)
    parser.add_argument("--angle-samples", type=int, default=61)
    parser.add_argument("--path-samples", type=int, default=51)
    parser.add_argument(
        "--summary-csv",
        type=Path,
        default=Path("build/continuity-work/boundary-stack-residual-angle-detour.csv"),
    )
    parser.add_argument(
        "--grid-csv",
        type=Path,
        default=Path("build/continuity-work/boundary-stack-residual-angle-detour-grid.csv"),
    )
    args = parser.parse_args()
    if args.fraction_samples < 2:
        parser.error("--fraction-samples must be at least 2")
    if args.angle_samples < 2:
        parser.error("--angle-samples must be at least 2")
    if args.path_samples < 2:
        parser.error("--path-samples must be at least 2")
    return args


def main() -> None:
    args = parse_args()
    atlas = read_atlas(args.atlas_path)
    angle_deltas_by_rank = load_angle_deltas(args.residual_angle_csv)
    rank_filter = parse_int_set(args.ranks)
    candidates = [
        candidate
        for candidate in read_candidates(args.classification_csv, atlas.scale)
        if candidate.rank in angle_deltas_by_rank
        and (rank_filter is None or candidate.rank in rank_filter)
    ]
    args.summary_csv.parent.mkdir(parents=True, exist_ok=True)
    args.grid_csv.parent.mkdir(parents=True, exist_ok=True)

    summary_rows: list[dict[str, object]] = []
    grid_rows: list[dict[str, object]] = []
    for candidate in candidates:
        endpoint_delta = angle_deltas_by_rank[candidate.rank]
        fractions = sampled_values(0.0, 1.0, args.fraction_samples, [0.0, 1.0])
        angle_deltas = sampled_values(
            args.angle_min,
            args.angle_max,
            args.angle_samples,
            [0.0, endpoint_delta],
        )
        model = build_model(atlas, args.classification_csv, angle_deltas_by_rank, candidate)
        feasible = [[False] * len(angle_deltas) for _ in fractions]
        first_failure = ""
        for row, fraction in enumerate(fractions):
            for column, angle_delta in enumerate(angle_deltas):
                ok, message = solve_fraction_angle(model, fraction, angle_delta)
                feasible[row][column] = ok
                if ok:
                    grid_rows.append(
                        {
                            "rank": candidate.rank,
                            "k": candidate.k,
                            "fraction": f"{fraction:.12g}",
                            "angle_delta": f"{angle_delta:.12g}",
                            "linear_angle_delta": f"{fraction * endpoint_delta:.12g}",
                            "source": candidate.source,
                        }
                    )
                elif not first_failure:
                    first_failure = message
        comps = components(feasible)
        lookup = component_lookup(comps)
        start = (nearest_index(fractions, 0.0), nearest_index(angle_deltas, 0.0))
        end = (nearest_index(fractions, 1.0), nearest_index(angle_deltas, endpoint_delta))
        start_component = lookup.get(start)
        end_component = lookup.get(end)
        same_component = (
            start_component is not None
            and end_component is not None
            and start_component == end_component
        )
        start_range = ("", "", "", "")
        end_range = ("", "", "", "")
        if start_component is not None:
            start_range = tuple(
                f"{value:.12g}"
                for value in range_for_component(
                    comps[start_component], fractions, angle_deltas
                )
            )
        if end_component is not None:
            end_range = tuple(
                f"{value:.12g}"
                for value in range_for_component(
                    comps[end_component], fractions, angle_deltas
                )
            )
        path = path_between(feasible, start, end) if same_component else []
        path_preview = ";".join(
            f"{fractions[row]:.6g}:{angle_deltas[column]:.6g}"
            for row, column in path[:25]
        )
        if len(path) > 25:
            path_preview += ";..."
        direct_status = ""
        direct_metrics = None
        direct_failure = ""
        sequential_status = ""
        sequential_metrics = None
        sequential_failure = ""
        if path:
            direct_status, direct_metrics, direct_failure = audit_node_path(
                model, path, fractions, angle_deltas, args.path_samples, sequential=False
            )
            sequential_status, sequential_metrics, sequential_failure = audit_node_path(
                model, path, fractions, angle_deltas, args.path_samples, sequential=True
            )
        feasible_count = sum(sum(1 for value in row if value) for row in feasible)
        summary_rows.append(
            {
                "rank": candidate.rank,
                "k": candidate.k,
                "fraction_samples": len(fractions),
                "angle_samples": len(angle_deltas),
                "feasible_count": feasible_count,
                "components": len(comps),
                "start_feasible": str(start_component is not None).lower(),
                "endpoint_feasible": str(end_component is not None).lower(),
                "same_component": str(same_component).lower(),
                "start_component": "" if start_component is None else start_component,
                "endpoint_component": "" if end_component is None else end_component,
                "start_fraction_min": start_range[0],
                "start_fraction_max": start_range[1],
                "start_angle_min": start_range[2],
                "start_angle_max": start_range[3],
                "endpoint_fraction_min": end_range[0],
                "endpoint_fraction_max": end_range[1],
                "endpoint_angle_min": end_range[2],
                "endpoint_angle_max": end_range[3],
                "path_length": len(path),
                "path_preview": path_preview,
                "path_audit_samples": args.path_samples,
                "direct_path_status": direct_status,
                "direct_path_margin": (
                    "" if direct_metrics is None else f"{direct_metrics[0]:.12g}"
                ),
                "direct_path_worst_segment": (
                    "" if direct_metrics is None else direct_metrics[1]
                ),
                "direct_path_worst_fraction": (
                    "" if direct_metrics is None else f"{direct_metrics[2]:.12g}"
                ),
                "direct_path_worst_pair": (
                    ""
                    if direct_metrics is None
                    else f"{direct_metrics[3][0]}-{direct_metrics[3][1]}"
                ),
                "direct_path_max_width": (
                    "" if direct_metrics is None else f"{direct_metrics[4]:.12g}"
                ),
                "direct_path_max_height": (
                    "" if direct_metrics is None else f"{direct_metrics[5]:.12g}"
                ),
                "direct_path_failure": direct_failure,
                "sequential_path_status": sequential_status,
                "sequential_path_margin": (
                    "" if sequential_metrics is None else f"{sequential_metrics[0]:.12g}"
                ),
                "sequential_path_worst_segment": (
                    "" if sequential_metrics is None else sequential_metrics[1]
                ),
                "sequential_path_worst_fraction": (
                    "" if sequential_metrics is None else f"{sequential_metrics[2]:.12g}"
                ),
                "sequential_path_worst_pair": (
                    ""
                    if sequential_metrics is None
                    else f"{sequential_metrics[3][0]}-{sequential_metrics[3][1]}"
                ),
                "sequential_path_max_width": (
                    "" if sequential_metrics is None else f"{sequential_metrics[4]:.12g}"
                ),
                "sequential_path_max_height": (
                    "" if sequential_metrics is None else f"{sequential_metrics[5]:.12g}"
                ),
                "sequential_path_failure": sequential_failure,
                "first_failure": first_failure,
                "source": candidate.source,
            }
        )
        print(
            " ".join(
                [
                    f"rank={candidate.rank}",
                    f"feasible={feasible_count}/{len(fractions) * len(angle_deltas)}",
                    f"components={len(comps)}",
                    f"same_component={same_component}",
                    f"path_length={len(path)}",
                    f"direct_path={direct_status or 'not-tested'}",
                    f"sequential_path={sequential_status or 'not-tested'}",
                ]
            ),
            flush=True,
        )

    summary_fieldnames = [
        "rank",
        "k",
        "fraction_samples",
        "angle_samples",
        "feasible_count",
        "components",
        "start_feasible",
        "endpoint_feasible",
        "same_component",
        "start_component",
        "endpoint_component",
        "start_fraction_min",
        "start_fraction_max",
        "start_angle_min",
        "start_angle_max",
        "endpoint_fraction_min",
        "endpoint_fraction_max",
        "endpoint_angle_min",
        "endpoint_angle_max",
        "path_length",
        "path_preview",
        "path_audit_samples",
        "direct_path_status",
        "direct_path_margin",
        "direct_path_worst_segment",
        "direct_path_worst_fraction",
        "direct_path_worst_pair",
        "direct_path_max_width",
        "direct_path_max_height",
        "direct_path_failure",
        "sequential_path_status",
        "sequential_path_margin",
        "sequential_path_worst_segment",
        "sequential_path_worst_fraction",
        "sequential_path_worst_pair",
        "sequential_path_max_width",
        "sequential_path_max_height",
        "sequential_path_failure",
        "first_failure",
        "source",
    ]
    with args.summary_csv.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=summary_fieldnames, lineterminator="\n")
        writer.writeheader()
        writer.writerows(summary_rows)

    grid_fieldnames = [
        "rank",
        "k",
        "fraction",
        "angle_delta",
        "linear_angle_delta",
        "source",
    ]
    with args.grid_csv.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=grid_fieldnames, lineterminator="\n")
        writer.writeheader()
        writer.writerows(grid_rows)
    print(f"rows={len(summary_rows)} output={args.summary_csv} grid={args.grid_csv}")


if __name__ == "__main__":
    main()
