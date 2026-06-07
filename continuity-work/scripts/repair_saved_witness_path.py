#!/usr/bin/env python3
"""Repair a saved witness path by inserting projected midpoint waypoints.

The path auditors check straight-line interpolation between saved labelled
packings.  When a segment overlaps, this diagnostic projects the worst sampled
point of the worst segment onto the box and non-overlap constraints, inserts
that projected packing as a new waypoint, and repeats.

This is numerical path evidence only.  It writes under ``build/`` and does not
update atlas data.
"""

from __future__ import annotations

import argparse
import csv
import json
import math
import sys
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from partial_open_bidirectional_continuation import project_from_seed
from probe_height_relaxed_paths import (
    interpolate_squares,
    min_pair_margin,
    read_squares,
    span,
)
from repair_worst_waypoint_chord import segment_metrics


def rank_paths(input_dir: Path, rank: int) -> list[Path]:
    paths = sorted(input_dir.glob(f"rank{rank:02d}-step*.json"))
    if len(paths) < 2:
        raise FileNotFoundError(f"expected at least two saved paths for rank {rank}")
    return paths


def read_metadata(path: Path) -> dict[str, object]:
    return json.loads(path.read_text())


def write_witness(
    path: Path,
    *,
    rank: int,
    squares: list[dict[str, float]],
    source: str,
    step: int,
) -> None:
    width, height = span(squares)
    path.write_text(
        json.dumps(
            {
                "a": width,
                "b": height,
                "n": len(squares),
                "valid": True,
                "rank": rank,
                "step": step,
                "source": source,
                "squares": squares,
            },
            indent=2,
            sort_keys=True,
        )
        + "\n"
    )


def path_metrics(
    packings: list[list[dict[str, float]]], samples: int
) -> tuple[float, int, float, tuple[int, int], float, float]:
    worst_margin = math.inf
    worst_segment = -1
    worst_fraction = 0.0
    worst_pair = (-1, -1)
    max_width = 0.0
    max_height = 0.0
    for index, (start, end) in enumerate(zip(packings, packings[1:])):
        margin, _, fraction, pair, width, height = segment_metrics(start, end, samples)
        max_width = max(max_width, width)
        max_height = max(max_height, height)
        if margin < worst_margin:
            worst_margin = margin
            worst_segment = index
            worst_fraction = fraction
            worst_pair = pair
    return worst_margin, worst_segment, worst_fraction, worst_pair, max_width, max_height


def valid_packing(
    squares: list[dict[str, float]],
    width_cap: float,
    height_cap: float,
    tolerance: float,
) -> tuple[bool, float, tuple[int, int], float, float]:
    margin, pair = min_pair_margin(squares)
    width, height = span(squares)
    return (
        margin >= -tolerance
        and width <= width_cap + tolerance
        and height <= height_cap + tolerance,
        margin,
        pair,
        width,
        height,
    )


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--input-dir",
        type=Path,
        required=True,
        help="directory containing rankNN-step*.json witnesses",
    )
    parser.add_argument("--rank", type=int, required=True)
    parser.add_argument("--samples", type=int, default=41)
    parser.add_argument("--insertions", type=int, default=4)
    parser.add_argument("--maxiter", type=int, default=800)
    parser.add_argument("--contact-tolerance", type=float, default=-1.0e-7)
    parser.add_argument("--accept-tolerance", type=float, default=2.0e-6)
    parser.add_argument("--width-cap", type=float)
    parser.add_argument("--height-cap", type=float)
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=Path("build/continuity-work/repaired-saved-witness-path"),
    )
    parser.add_argument(
        "--summary-csv",
        type=Path,
        default=Path("build/continuity-work/repaired-saved-witness-path.csv"),
    )
    args = parser.parse_args()
    if args.samples < 2:
        parser.error("--samples must be at least 2")
    if args.insertions < 1:
        parser.error("--insertions must be positive")
    if args.maxiter < 1:
        parser.error("--maxiter must be positive")
    return args


def main() -> None:
    args = parse_args()
    paths = rank_paths(args.input_dir, args.rank)
    metadata = read_metadata(paths[0])
    source = str(metadata.get("source", "repair_saved_witness_path"))
    packings = [read_squares(path) for path in paths]
    width_cap = args.width_cap
    height_cap = args.height_cap
    if width_cap is None or height_cap is None:
        widths, heights = zip(*(span(packing) for packing in packings), strict=True)
        width_cap = max(widths) if width_cap is None else width_cap
        height_cap = max(heights) if height_cap is None else height_cap

    rows: list[dict[str, object]] = []
    status = "max-insertions-reached"
    for insertion in range(args.insertions + 1):
        (
            path_margin,
            segment,
            fraction,
            path_pair,
            max_width,
            max_height,
        ) = path_metrics(packings, args.samples)
        path_valid = (
            path_margin >= -args.accept_tolerance
            and max_width <= width_cap + args.accept_tolerance
            and max_height <= height_cap + args.accept_tolerance
        )
        rows.append(
            {
                "rank": args.rank,
                "iteration": insertion,
                "status": "path-valid" if path_valid else "path-overlap",
                "waypoints": len(packings),
                "segments": len(packings) - 1,
                "worst_segment": segment,
                "worst_fraction": f"{fraction:.12g}",
                "worst_margin": f"{path_margin:.12g}",
                "worst_pair": f"{path_pair[0]}-{path_pair[1]}",
                "max_width": f"{max_width:.12g}",
                "max_height": f"{max_height:.12g}",
                "inserted_margin": "",
                "inserted_pair": "",
                "inserted_width": "",
                "inserted_height": "",
                "optimizer_success": "",
                "message": "",
                "input_dir": str(args.input_dir),
            }
        )
        print(
            " ".join(
                [
                    f"iteration={insertion}",
                    f"status={'path-valid' if path_valid else 'path-overlap'}",
                    f"segment={segment}",
                    f"fraction={fraction:.12g}",
                    f"margin={path_margin:.12g}",
                    f"pair={path_pair[0]}-{path_pair[1]}",
                ]
            ),
            flush=True,
        )
        if path_valid:
            status = "path-valid"
            break
        if insertion == args.insertions:
            break

        target = interpolate_squares(packings[segment], packings[segment + 1], fraction)
        result, projected, margin, pair, width, height = project_from_seed(
            target,
            target,
            width_cap,
            height_cap,
            contact_tolerance=args.contact_tolerance,
            maxiter=args.maxiter,
        )
        packing_valid, _, _, _, _ = valid_packing(
            projected,
            width_cap,
            height_cap,
            args.accept_tolerance,
        )
        rows[-1].update(
            {
                "inserted_margin": f"{margin:.12g}",
                "inserted_pair": f"{pair[0]}-{pair[1]}",
                "inserted_width": f"{width:.12g}",
                "inserted_height": f"{height:.12g}",
                "optimizer_success": str(result.success).lower(),
                "message": str(result.message),
            }
        )
        print(
            " ".join(
                [
                    f"insert segment={segment}",
                    f"valid={packing_valid}",
                    f"margin={margin:.12g}",
                    f"pair={pair[0]}-{pair[1]}",
                    f"span={width:.12g}x{height:.12g}",
                    f"success={result.success}",
                ]
            ),
            flush=True,
        )
        if not packing_valid:
            status = "projection-invalid"
            break
        packings.insert(segment + 1, projected)

    args.out_dir.mkdir(parents=True, exist_ok=True)
    for index, packing in enumerate(packings):
        write_witness(
            args.out_dir / f"rank{args.rank:02d}-step{index:03d}.json",
            rank=args.rank,
            squares=packing,
            source=f"{source}:repair_saved_witness_path:{status}",
            step=index,
        )

    args.summary_csv.parent.mkdir(parents=True, exist_ok=True)
    fieldnames = [
        "rank",
        "iteration",
        "status",
        "waypoints",
        "segments",
        "worst_segment",
        "worst_fraction",
        "worst_margin",
        "worst_pair",
        "max_width",
        "max_height",
        "inserted_margin",
        "inserted_pair",
        "inserted_width",
        "inserted_height",
        "optimizer_success",
        "message",
        "input_dir",
    ]
    with args.summary_csv.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=fieldnames, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    print(f"status={status} rows={len(rows)} output={args.summary_csv} out_dir={args.out_dir}")


if __name__ == "__main__":
    main()
