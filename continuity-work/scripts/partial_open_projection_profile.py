#!/usr/bin/env python3
"""Profile independent partial-open projections by interpolation fraction.

This is a diagnostic companion to ``partial_open_independent_projection_probe``.
That script summarizes a whole run into one row per jump; this one writes one
row per sampled fraction so near-misses can be inspected locally.

It is numerical path evidence only.  It writes under ``build/`` and does not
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

from partial_open_independent_projection_probe import (
    fast_project,
    parse_ranks,
)
from construct_boundary_stack_squeezes import span
from partial_open_relabelled_path_probe import left_packing, read_jumps, right_packing
from partial_open_tighten_waypoint_probe import best_relabelled_target
from probe_height_relaxed_paths import interpolate_squares, min_pair_margin


def parse_fractions(raw: str) -> list[float]:
    fractions = []
    for part in raw.split(","):
        part = part.strip()
        if not part:
            continue
        fraction = float(part)
        if not 0.0 <= fraction <= 1.0:
            raise argparse.ArgumentTypeError("fractions must lie in [0, 1]")
        fractions.append(fraction)
    if not fractions:
        raise argparse.ArgumentTypeError("at least one fraction is required")
    return fractions


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--atlas-path", type=Path, default=Path("atlas/bounds.csv"))
    parser.add_argument(
        "--partial-envelope-csv",
        type=Path,
        default=Path("build/continuity-work/partial-open-bridge-envelopes.csv"),
    )
    parser.add_argument("--ranks", default="36")
    parser.add_argument(
        "--fractions",
        type=parse_fractions,
        default=parse_fractions("0.35,0.4,0.45,0.48,0.5,0.52,0.55,0.6"),
    )
    parser.add_argument("--path-samples", type=int, default=51)
    parser.add_argument("--maxiter", type=int, default=1000)
    parser.add_argument("--contact-tolerance", type=float, default=-1.0e-7)
    parser.add_argument("--accept-tolerance", type=float, default=2.0e-6)
    parser.add_argument(
        "--summary-csv",
        type=Path,
        default=Path("build/continuity-work/partial-open-projection-profile.csv"),
    )
    args = parser.parse_args()
    if args.path_samples < 2:
        parser.error("--path-samples must be at least 2")
    if args.maxiter < 1:
        parser.error("--maxiter must be positive")
    return args


def main() -> None:
    args = parse_args()
    rank_filter = parse_ranks(args.ranks)
    rows: list[dict[str, object]] = []

    for jump in read_jumps(args.partial_envelope_csv):
        if rank_filter is not None and jump.rank not in rank_filter:
            continue
        left_error, left = left_packing(jump, args.atlas_path)
        right_error, right = right_packing(jump)
        if left is None or right is None:
            rows.append(
                {
                    "rank": jump.rank,
                    "k": jump.k,
                    "fraction": "",
                    "status": "skipped",
                    "margin": "",
                    "worst_pair": "",
                    "width": "",
                    "height": "",
                    "success": "",
                    "message": left_error or right_error,
                    "transform": "",
                    "direct_path_margin": "",
                    "source": jump.source,
                }
            )
            continue

        transform, target, direct_metrics = best_relabelled_target(
            left, right, jump.crossing_a, jump.t_left, args.path_samples
        )
        for fraction in args.fractions:
            if fraction == 0.0:
                margin, pair = min_pair_margin(left)
                width, height = span(left)
                success = True
                message = "left endpoint"
                status = "valid"
            elif fraction == 1.0:
                margin, pair = min_pair_margin(target)
                width, height = span(target)
                success = True
                message = "right target"
                status = "valid"
            else:
                chord_target = interpolate_squares(left, target, fraction)
                result, projected, margin, pair, width, height = fast_project(
                    chord_target,
                    jump.crossing_a,
                    jump.t_left,
                    contact_tolerance=args.contact_tolerance,
                    maxiter=args.maxiter,
                )
                success = bool(result.success)
                message = str(result.message)
                valid = (
                    margin >= -args.accept_tolerance
                    and width <= jump.crossing_a + args.accept_tolerance
                    and height <= jump.t_left + args.accept_tolerance
                )
                status = "valid" if valid else "invalid"

            print(
                " ".join(
                    [
                        f"rank={jump.rank}",
                        f"fraction={fraction:.12g}",
                        f"status={status}",
                        f"success={success}",
                        f"margin={margin:.12g}",
                        f"pair={pair[0]}-{pair[1]}",
                        f"span={width:.12g}x{height:.12g}",
                    ]
                ),
                flush=True,
            )
            rows.append(
                {
                    "rank": jump.rank,
                    "k": jump.k,
                    "fraction": f"{fraction:.12g}",
                    "status": status,
                    "margin": f"{margin:.12g}",
                    "worst_pair": f"{pair[0]}-{pair[1]}",
                    "width": f"{width:.12g}",
                    "height": f"{height:.12g}",
                    "success": str(success),
                    "message": message,
                    "transform": transform,
                    "direct_path_margin": f"{float(direct_metrics['min_margin']):.12g}",
                    "source": jump.source,
                }
            )

    args.summary_csv.parent.mkdir(parents=True, exist_ok=True)
    fieldnames = [
        "rank",
        "k",
        "fraction",
        "status",
        "margin",
        "worst_pair",
        "width",
        "height",
        "success",
        "message",
        "transform",
        "direct_path_margin",
        "source",
    ]
    with args.summary_csv.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=fieldnames, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    print(f"rows={len(rows)} output={args.summary_csv}")


if __name__ == "__main__":
    main()
