#!/usr/bin/env python3
"""Search residual-angle detour grids using sequential LP branch selection.

The residual-angle detour grid can be connected as a set of individually
feasible LP nodes, while direct interpolation between independently chosen LP
optima still collides.  This diagnostic treats the actual LP branch as part of
the state: when moving to a neighbouring grid node, it solves the waypoint LP
using the previous node's packing as the seed.

This is a bounded numerical search.  It writes under ``build/`` and does not
update atlas data.
"""

from __future__ import annotations

import argparse
import csv
import heapq
import json
import sys
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from boundary_stack_residual_angle_detour_probe import (
    packing_for_node,
    sampled_values,
)
from boundary_stack_residual_angle_edge_path_probe import neighbours
from boundary_stack_residual_angle_waypoint_path_probe import (
    audit_path,
    build_model,
    load_angle_deltas,
    parse_int_set,
)
from cell_squeeze_common import read_atlas
from construct_boundary_stack_squeezes import read_candidates
from probe_height_relaxed_paths import min_pair_margin, span


Node = tuple[int, int]
Packing = list[dict[str, float]]


def nearest_index(values: list[float], target: float) -> int:
    return min(range(len(values)), key=lambda index: abs(values[index] - target))


def reconstruct_path(parent: dict[Node, Node | None], end: Node) -> list[Node]:
    path = [end]
    while parent[path[-1]] is not None:
        previous = parent[path[-1]]
        assert previous is not None
        path.append(previous)
    path.reverse()
    return path


def search_branch_path(
    model,
    fractions: list[float],
    angle_deltas: list[float],
    *,
    max_expansions: int,
) -> tuple[str, list[Node], dict[Node, Packing], int, str]:
    start = (nearest_index(fractions, 0.0), nearest_index(angle_deltas, 0.0))
    end = (
        nearest_index(fractions, 1.0),
        nearest_index(angle_deltas, model.residual_angle_delta),
    )
    rows = len(fractions)
    columns = len(angle_deltas)
    packings: dict[Node, Packing] = {start: list(model.right_squares)}
    parent: dict[Node, Node | None] = {start: None}
    seen = {start}
    heap: list[tuple[float, int, Node]] = []

    def priority(node: Node) -> float:
        row, column = node
        return abs(row - end[0]) + 0.35 * abs(column - end[1])

    heapq.heappush(heap, (priority(start), 0, start))
    expansions = 0
    first_failure = ""
    while heap and expansions < max_expansions:
        _, steps, node = heapq.heappop(heap)
        if node == end:
            return "path-found", reconstruct_path(parent, end), packings, expansions, first_failure
        expansions += 1
        adjacent_nodes = neighbours(node, rows, columns)
        adjacent_nodes.sort(key=priority)
        for adjacent in adjacent_nodes:
            if adjacent in seen:
                continue
            row, column = adjacent
            try:
                packing = packing_for_node(
                    model,
                    fractions[row],
                    angle_deltas[column],
                    packings[node],
                )
            except ValueError as exc:
                if not first_failure:
                    first_failure = str(exc)
                continue
            seen.add(adjacent)
            packings[adjacent] = packing
            parent[adjacent] = node
            heapq.heappush(heap, (priority(adjacent), steps + 1, adjacent))
    status = "expansion-limit" if heap else "search-exhausted"
    return status, [], packings, expansions, first_failure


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
    parser.add_argument("--path-samples", type=int, default=31)
    parser.add_argument("--max-expansions", type=int, default=1500)
    parser.add_argument(
        "--summary-csv",
        type=Path,
        default=Path("build/continuity-work/boundary-stack-residual-angle-sequential-detour.csv"),
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=Path("build/continuity-work/boundary-stack-residual-angle-sequential-detour"),
    )
    parser.add_argument("--write-path", action="store_true")
    args = parser.parse_args()
    if args.fraction_samples < 2:
        parser.error("--fraction-samples must be at least 2")
    if args.angle_samples < 2:
        parser.error("--angle-samples must be at least 2")
    if args.path_samples < 2:
        parser.error("--path-samples must be at least 2")
    if args.max_expansions < 1:
        parser.error("--max-expansions must be positive")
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
    if args.write_path:
        args.out_dir.mkdir(parents=True, exist_ok=True)

    rows: list[dict[str, object]] = []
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
        status, path, packings, expansions, first_failure = search_branch_path(
            model,
            fractions,
            angle_deltas,
            max_expansions=args.max_expansions,
        )
        path_margin = ""
        worst_segment = ""
        worst_fraction = ""
        worst_pair = ""
        max_width = ""
        max_height = ""
        endpoint_margin = ""
        endpoint_span = ""
        path_output = ""
        if path:
            path_packings = [packings[node] for node in path]
            margin, segment, fraction, pair, width, height = audit_path(
                path_packings, args.path_samples
            )
            path_margin = f"{margin:.12g}"
            worst_segment = segment
            worst_fraction = f"{fraction:.12g}"
            worst_pair = f"{pair[0]}-{pair[1]}"
            max_width = f"{width:.12g}"
            max_height = f"{height:.12g}"
            end_margin, end_pair = min_pair_margin(path_packings[-1])
            end_width, end_height = span(path_packings[-1])
            endpoint_margin = f"{end_margin:.12g} at {end_pair[0]}-{end_pair[1]}"
            endpoint_span = f"{end_width:.12g}x{end_height:.12g}"
            if args.write_path:
                path_file = args.out_dir / f"rank{candidate.rank:02d}-sequential-detour.json"
                path_file.write_text(
                    json.dumps(
                        {
                            "rank": candidate.rank,
                            "k": candidate.k,
                            "path_samples": args.path_samples,
                            "path_margin": margin,
                            "worst_segment": segment,
                            "worst_fraction": fraction,
                            "worst_pair": list(pair),
                            "max_width": width,
                            "max_height": height,
                            "nodes": [
                                {
                                    "fraction": fractions[row],
                                    "angle_delta": angle_deltas[column],
                                    "packing": packings[(row, column)],
                                }
                                for row, column in path
                            ],
                        },
                        indent=2,
                        sort_keys=True,
                    )
                    + "\n"
                )
                path_output = str(path_file)
        rows.append(
            {
                "rank": candidate.rank,
                "k": candidate.k,
                "status": status,
                "fraction_samples": len(fractions),
                "angle_samples": len(angle_deltas),
                "path_length": len(path),
                "expanded": expansions,
                "reached_nodes": len(packings),
                "path_margin": path_margin,
                "worst_segment": worst_segment,
                "worst_fraction": worst_fraction,
                "worst_pair": worst_pair,
                "max_width": max_width,
                "max_height": max_height,
                "endpoint_margin": endpoint_margin,
                "endpoint_span": endpoint_span,
                "first_failure": first_failure,
                "path_output": path_output,
                "source": candidate.source,
            }
        )
        print(
            " ".join(
                [
                    f"rank={candidate.rank}",
                    f"status={status}",
                    f"path_length={len(path)}",
                    f"expanded={expansions}",
                    f"reached={len(packings)}",
                    f"path_margin={path_margin or 'n/a'}",
                ]
            ),
            flush=True,
        )

    fieldnames = [
        "rank",
        "k",
        "status",
        "fraction_samples",
        "angle_samples",
        "path_length",
        "expanded",
        "reached_nodes",
        "path_margin",
        "worst_segment",
        "worst_fraction",
        "worst_pair",
        "max_width",
        "max_height",
        "endpoint_margin",
        "endpoint_span",
        "first_failure",
        "path_output",
        "source",
    ]
    with args.summary_csv.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=fieldnames, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    print(f"rows={len(rows)} output={args.summary_csv}")


if __name__ == "__main__":
    main()
