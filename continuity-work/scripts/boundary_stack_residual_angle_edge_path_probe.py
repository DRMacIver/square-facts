#!/usr/bin/env python3
"""Search for low-overlap paths through residual-angle detour grids.

The two-parameter detour scan can show that feasible LP nodes form a connected
component, but that does not by itself give a continuous packing path: adjacent
LP optima may lie on different branches.  This diagnostic solves the feasible
nodes directly, audits straight-line edges between neighbouring nodes, and
finds the path whose worst sampled edge clearance is as large as possible.

The result is still heuristic path evidence.  It writes only under ``build/``
and does not update atlas data.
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
    nearest_index,
    packing_for_node,
    sampled_values,
)
from boundary_stack_residual_angle_waypoint_path_probe import (
    build_model,
    load_angle_deltas,
    parse_int_set,
)
from cell_squeeze_common import read_atlas
from construct_boundary_stack_squeezes import read_candidates
from probe_height_relaxed_paths import interpolate_squares, min_pair_margin, span


Node = tuple[int, int]
Packing = list[dict[str, float]]


def edge_metrics(
    start: Packing, end: Packing, samples: int
) -> tuple[float, tuple[int, int], float, float]:
    worst_margin = float("inf")
    worst_pair = (-1, -1)
    max_width = 0.0
    max_height = 0.0
    for sample in range(samples):
        fraction = sample / (samples - 1)
        candidate = interpolate_squares(start, end, fraction)
        margin, pair = min_pair_margin(candidate)
        width, height = span(candidate)
        max_width = max(max_width, width)
        max_height = max(max_height, height)
        if margin < worst_margin:
            worst_margin = margin
            worst_pair = pair
    return worst_margin, worst_pair, max_width, max_height


def neighbours(node: Node, rows: int, columns: int) -> list[Node]:
    row, column = node
    result: list[Node] = []
    for row_step in (-1, 0, 1):
        for column_step in (-1, 0, 1):
            if row_step == 0 and column_step == 0:
                continue
            next_row = row + row_step
            next_column = column + column_step
            if 0 <= next_row < rows and 0 <= next_column < columns:
                result.append((next_row, next_column))
    return result


def widest_path(
    packings: dict[Node, Packing],
    rows: int,
    columns: int,
    start: Node,
    end: Node,
    samples: int,
) -> tuple[list[Node], float, tuple[int, int], float, float, int]:
    if start not in packings or end not in packings:
        return [], float("-inf"), (-1, -1), 0.0, 0.0, 0

    best: dict[Node, float] = {start: float("inf")}
    parent: dict[Node, Node | None] = {start: None}
    edge_info: dict[Node, tuple[float, tuple[int, int], float, float]] = {}
    edge_cache: dict[tuple[Node, Node], tuple[float, tuple[int, int], float, float]] = {}
    heap: list[tuple[float, Node]] = [(-float("inf"), start)]
    edge_audits = 0
    while heap:
        negative_score, node = heapq.heappop(heap)
        score = -negative_score
        if score < best[node]:
            continue
        if node == end:
            break
        for adjacent in neighbours(node, rows, columns):
            if adjacent not in packings:
                continue
            edge_key = (node, adjacent) if node < adjacent else (adjacent, node)
            if edge_key in edge_cache:
                margin, pair, width, height = edge_cache[edge_key]
            else:
                margin, pair, width, height = edge_metrics(
                    packings[node], packings[adjacent], samples
                )
                edge_cache[edge_key] = (margin, pair, width, height)
                edge_audits += 1
            candidate_score = min(score, margin)
            if candidate_score > best.get(adjacent, float("-inf")):
                best[adjacent] = candidate_score
                parent[adjacent] = node
                edge_info[adjacent] = (margin, pair, width, height)
                heapq.heappush(heap, (-candidate_score, adjacent))

    if end not in parent:
        return [], float("-inf"), (-1, -1), 0.0, 0.0, edge_audits

    path = [end]
    while path[-1] != start:
        previous = parent[path[-1]]
        assert previous is not None
        path.append(previous)
    path.reverse()

    bottleneck = float("inf")
    bottleneck_pair = (-1, -1)
    max_width = 0.0
    max_height = 0.0
    for node in path[1:]:
        margin, pair, width, height = edge_info[node]
        if margin < bottleneck:
            bottleneck = margin
            bottleneck_pair = pair
        max_width = max(max_width, width)
        max_height = max(max_height, height)
    return path, bottleneck, bottleneck_pair, max_width, max_height, edge_audits


def format_path(
    path: list[Node], fractions: list[float], angle_deltas: list[float]
) -> str:
    preview = ";".join(
        f"{fractions[row]:.6g}:{angle_deltas[column]:.6g}"
        for row, column in path[:25]
    )
    if len(path) > 25:
        preview += ";..."
    return preview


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
    parser.add_argument("--edge-samples", type=int, default=21)
    parser.add_argument(
        "--summary-csv",
        type=Path,
        default=Path("build/continuity-work/boundary-stack-residual-angle-edge-path.csv"),
    )
    parser.add_argument(
        "--path-dir",
        type=Path,
        default=Path("build/continuity-work/boundary-stack-residual-angle-edge-path"),
    )
    parser.add_argument("--write-path", action="store_true")
    args = parser.parse_args()
    if args.fraction_samples < 2:
        parser.error("--fraction-samples must be at least 2")
    if args.angle_samples < 2:
        parser.error("--angle-samples must be at least 2")
    if args.edge_samples < 2:
        parser.error("--edge-samples must be at least 2")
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
        args.path_dir.mkdir(parents=True, exist_ok=True)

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
        packings: dict[Node, Packing] = {}
        first_failure = ""
        for row, fraction in enumerate(fractions):
            for column, angle_delta in enumerate(angle_deltas):
                try:
                    packings[(row, column)] = packing_for_node(
                        model, fraction, angle_delta, None
                    )
                except ValueError as exc:
                    if not first_failure:
                        first_failure = str(exc)
        start = (nearest_index(fractions, 0.0), nearest_index(angle_deltas, 0.0))
        end = (nearest_index(fractions, 1.0), nearest_index(angle_deltas, endpoint_delta))
        path, bottleneck, pair, max_width, max_height, edge_audits = widest_path(
            packings,
            len(fractions),
            len(angle_deltas),
            start,
            end,
            args.edge_samples,
        )
        path_output = ""
        if path and args.write_path:
            output = args.path_dir / f"rank{candidate.rank:02d}-edge-path.json"
            output.write_text(
                json.dumps(
                    {
                        "rank": candidate.rank,
                        "k": candidate.k,
                        "edge_samples": args.edge_samples,
                        "bottleneck_margin": bottleneck,
                        "bottleneck_pair": list(pair),
                        "max_width": max_width,
                        "max_height": max_height,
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
            path_output = str(output)
        rows.append(
            {
                "rank": candidate.rank,
                "k": candidate.k,
                "fraction_samples": len(fractions),
                "angle_samples": len(angle_deltas),
                "edge_samples": args.edge_samples,
                "feasible_nodes": len(packings),
                "edge_audits": edge_audits,
                "path_found": str(bool(path)).lower(),
                "path_length": len(path),
                "bottleneck_margin": "" if not path else f"{bottleneck:.12g}",
                "bottleneck_pair": "" if not path else f"{pair[0]}-{pair[1]}",
                "path_max_width": "" if not path else f"{max_width:.12g}",
                "path_max_height": "" if not path else f"{max_height:.12g}",
                "path_preview": format_path(path, fractions, angle_deltas),
                "path_output": path_output,
                "first_failure": first_failure,
                "source": candidate.source,
            }
        )
        print(
            " ".join(
                [
                    f"rank={candidate.rank}",
                    f"nodes={len(packings)}",
                    f"path_found={bool(path)}",
                    f"path_length={len(path)}",
                    f"bottleneck={bottleneck:.12g}" if path else "bottleneck=",
                    f"edge_audits={edge_audits}",
                ]
            ),
            flush=True,
        )

    fieldnames = [
        "rank",
        "k",
        "fraction_samples",
        "angle_samples",
        "edge_samples",
        "feasible_nodes",
        "edge_audits",
        "path_found",
        "path_length",
        "bottleneck_margin",
        "bottleneck_pair",
        "path_max_width",
        "path_max_height",
        "path_preview",
        "path_output",
        "first_failure",
        "source",
    ]
    with args.summary_csv.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=fieldnames, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    print(f"rows={len(rows)} output={args.summary_csv}")


if __name__ == "__main__":
    main()
