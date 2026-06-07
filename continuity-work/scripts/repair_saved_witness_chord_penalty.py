#!/usr/bin/env python3
"""Penalty-repair the worst chord in a saved witness path.

Unlike ``repair_saved_witness_path.py``, which projects the bad chord point to
a feasible packing, this diagnostic optimizes the inserted waypoint against
the two half-chords themselves.  It is useful when a valid midpoint still gives
overlapping straight-line interpolation to one of the endpoints.

This is numerical path evidence only.  It writes under ``build/`` and does not
update atlas data.
"""

from __future__ import annotations

import argparse
import csv
import sys
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from probe_height_relaxed_paths import min_pair_margin, read_squares, span
from repair_worst_waypoint_chord import (
    contact_neighborhood,
    midpoint,
    path_metrics as half_path_metrics,
    repair_segment,
    segment_metrics,
    worst_segment,
)


def rank_paths(input_dir: Path, rank: int) -> list[Path]:
    paths = sorted(input_dir.glob(f"rank{rank:02d}-step*.json"))
    if len(paths) < 2:
        raise FileNotFoundError(f"expected at least two saved paths for rank {rank}")
    return paths


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input-dir", type=Path, required=True)
    parser.add_argument("--rank", type=int, required=True)
    parser.add_argument("--samples", type=int, default=41)
    parser.add_argument("--maxiter", type=int, default=1000)
    parser.add_argument("--displacement-weight", type=float, default=1.0e-2)
    parser.add_argument("--width-cap", type=float)
    parser.add_argument("--height-cap", type=float)
    parser.add_argument(
        "--moving-mode",
        choices=["all", "contact-neighborhood", "worst-pair"],
        default="contact-neighborhood",
    )
    parser.add_argument("--contact-tolerance", type=float, default=5.0e-2)
    parser.add_argument(
        "--summary-csv",
        type=Path,
        default=Path("build/continuity-work/saved-witness-chord-penalty-repair.csv"),
    )
    args = parser.parse_args()
    if args.samples < 2:
        parser.error("--samples must be at least 2")
    if args.maxiter < 1:
        parser.error("--maxiter must be positive")
    return args


def main() -> None:
    args = parse_args()
    packings = [read_squares(path) for path in rank_paths(args.input_dir, args.rank)]
    width_cap = args.width_cap
    height_cap = args.height_cap
    if width_cap is None or height_cap is None:
        widths, heights = zip(*(span(packing) for packing in packings), strict=True)
        width_cap = max(widths) if width_cap is None else width_cap
        height_cap = max(heights) if height_cap is None else height_cap

    index, before = worst_segment(packings, args.samples)
    start = packings[index]
    end = packings[index + 1]
    target = midpoint(start, end)
    if args.moving_mode == "all":
        moving_indices = list(range(len(target)))
    elif args.moving_mode == "contact-neighborhood":
        moving_indices = contact_neighborhood(
            start,
            target,
            end,
            before[3],
            args.contact_tolerance,
        )
    else:
        moving_indices = sorted(before[3])

    print(
        " ".join(
            [
                f"rank={args.rank}",
                f"segment={index}",
                f"before={before[0]:.12g}",
                f"pair={before[3][0]}-{before[3][1]}",
                f"fraction={before[2]:.12g}",
                f"moving={','.join(str(i) for i in moving_indices)}",
            ]
        ),
        flush=True,
    )
    result, middle, after = repair_segment(
        start,
        end,
        moving_indices,
        width_cap,
        height_cap,
        args.samples,
        args.maxiter,
        args.displacement_weight,
    )
    mid_margin, mid_pair = min_pair_margin(middle)
    mid_width, mid_height = span(middle)
    first = segment_metrics(start, middle, args.samples)
    second = segment_metrics(middle, end, args.samples)
    half_margin, half_pair, half_width, half_height = half_path_metrics(
        start,
        middle,
        end,
        args.samples,
    )
    status = "repaired" if half_margin >= -1.0e-9 else "not-repaired"
    row = {
        "rank": args.rank,
        "segments": len(packings) - 1,
        "segment": index,
        "samples": args.samples,
        "moving_mode": args.moving_mode,
        "moving_indices": ",".join(str(i) for i in moving_indices),
        "contact_tolerance": f"{args.contact_tolerance:.12g}",
        "displacement_weight": f"{args.displacement_weight:.12g}",
        "before_margin": f"{before[0]:.12g}",
        "before_pair": f"{before[3][0]}-{before[3][1]}",
        "status": status,
        "after_margin": f"{after[0]:.12g}",
        "after_pair": f"{after[1][0]}-{after[1][1]}",
        "half_path_margin": f"{half_margin:.12g}",
        "half_path_pair": f"{half_pair[0]}-{half_pair[1]}",
        "first_half_margin": f"{first[0]:.12g}",
        "first_half_pair": f"{first[3][0]}-{first[3][1]}",
        "second_half_margin": f"{second[0]:.12g}",
        "second_half_pair": f"{second[3][0]}-{second[3][1]}",
        "max_width": f"{half_width:.12g}",
        "max_height": f"{half_height:.12g}",
        "midpoint_margin": f"{mid_margin:.12g}",
        "midpoint_pair": f"{mid_pair[0]}-{mid_pair[1]}",
        "midpoint_width": f"{mid_width:.12g}",
        "midpoint_height": f"{mid_height:.12g}",
        "optimizer_success": str(result.success).lower(),
        "objective": f"{float(result.fun):.12g}",
        "message": str(result.message),
        "input_dir": str(args.input_dir),
    }
    print(
        " ".join(
            [
                f"status={status}",
                f"after={after[0]:.12g}",
                f"first={first[0]:.12g}",
                f"second={second[0]:.12g}",
                f"midpoint={mid_margin:.12g}",
                f"success={result.success}",
            ]
        ),
        flush=True,
    )

    args.summary_csv.parent.mkdir(parents=True, exist_ok=True)
    with args.summary_csv.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(row), lineterminator="\n")
        writer.writeheader()
        writer.writerow(row)
    print(f"rows=1 output={args.summary_csv}")


if __name__ == "__main__":
    main()
