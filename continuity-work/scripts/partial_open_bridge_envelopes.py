#!/usr/bin/env python3
"""Refine partial-open jump bridges into continuous threshold envelopes.

For a partial-open bridge, the right-hand source family does not fit below the
left grid threshold at the left endpoint, but it crosses below that threshold
inside the adjacent-width interval.  The left endpoint itself already has a
known construction at the left threshold, and that same packing continues to
fit for all larger widths at that fixed height.  Thus the two known families
give a continuous upper envelope for the empirical threshold:

    constant left construction up to the crossing,
    right-hand source family after the crossing.

This is not a configuration-space path connecting the two constructions.  It
is a more precise account of why the empirical lower-bound jump is not, by
itself, evidence for a threshold discontinuity.
"""

from __future__ import annotations

import argparse
import csv
import math
import re
import sys
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from audit_jump_continuity_families import layered_end_min_height, layered_ends_lengths
from cell_squeeze_common import read_atlas


@dataclass(frozen=True)
class Jump:
    rank: int
    k: int
    a_left: float
    a_right: float
    t_left: float
    t_right: float
    source: str


def read_jumps(classification_csv: Path, audit_csv: Path) -> list[Jump]:
    partial_ranks = {
        int(raw["rank"])
        for raw in csv.DictReader(audit_csv.open(newline=""))
        if raw["status"] == "partial-open-bridge"
    }
    jumps: list[Jump] = []
    with classification_csv.open(newline="") as stream:
        for raw in csv.DictReader(stream):
            rank = int(raw["rank"])
            if rank not in partial_ranks:
                continue
            jumps.append(
                Jump(
                    rank=rank,
                    k=int(raw["k"]),
                    a_left=float(raw["a_left"]),
                    a_right=float(raw["a_right"]),
                    t_left=float(raw["t_left"]),
                    t_right=float(raw["t_right"]),
                    source=raw["source"],
                )
            )
    return jumps


def height_function(
    jump: Jump, angle_samples: int
) -> tuple[str, Callable[[float], float]] | None:
    if jump.source == "diagonal_chain":
        length = jump.k - 1
        return (
            "analytic-diagonal-chain",
            lambda a: math.sqrt(max(0.0, length * length - a * a)),
        )

    match = re.fullmatch(r"sheared_grid:(\d+)x(\d+)", jump.source)
    if match is not None:
        rows = int(match.group(1))
        columns = int(match.group(2))
        row_span = rows - 1
        column_span = columns - 1
        return (
            "analytic-swapped-sheared-grid",
            lambda a: math.sqrt(max(0.0, row_span * row_span - a * a))
            + row_span * column_span / a,
        )

    lengths = layered_ends_lengths(jump)
    if lengths is not None:
        return (
            "lp-layered-end-offsets",
            lambda a: layered_end_min_height(lengths, a, angle_samples)
            or float("inf"),
        )

    return None


def crossing(
    family_height: Callable[[float], float],
    target: float,
    low: float,
    high: float,
    iterations: int,
) -> float:
    low_value = family_height(low) - target
    high_value = family_height(high) - target
    if low_value <= 0.0:
        return low
    if high_value > 0.0:
        return float("nan")
    for _ in range(iterations):
        mid = 0.5 * (low + high)
        if family_height(mid) - target <= 0.0:
            high = mid
        else:
            low = mid
    return high


def parser() -> argparse.Namespace:
    argument_parser = argparse.ArgumentParser(description=__doc__)
    argument_parser.add_argument("--atlas-path", type=Path, default=Path("atlas/bounds.csv"))
    argument_parser.add_argument(
        "--classification-csv",
        type=Path,
        default=Path("build/continuity-work/atlas-jump-candidate-classification.csv"),
    )
    argument_parser.add_argument(
        "--audit-csv",
        type=Path,
        default=Path("build/continuity-work/jump-continuity-audit.csv"),
    )
    argument_parser.add_argument(
        "--output",
        type=Path,
        default=Path("build/continuity-work/partial-open-bridge-envelopes.csv"),
    )
    argument_parser.add_argument("--angle-samples", type=int, default=161)
    argument_parser.add_argument("--iterations", type=int, default=48)
    args = argument_parser.parse_args()
    if args.angle_samples < 10:
        argument_parser.error("--angle-samples must be at least 10")
    if args.iterations < 1:
        argument_parser.error("--iterations must be positive")
    return args


def main() -> None:
    args = parser()
    atlas = read_atlas(args.atlas_path)
    rows: list[dict[str, object]] = []
    for jump in read_jumps(args.classification_csv, args.audit_csv):
        family = height_function(jump, args.angle_samples)
        if family is None:
            continue
        method, family_height = family
        left_cell = atlas.cell(
            int(round(jump.a_left * atlas.scale)),
            int(round(jump.t_left * atlas.scale)),
        )
        h_left = family_height(jump.a_left)
        h_right = family_height(jump.a_right)
        crossing_a = crossing(
            family_height,
            jump.t_left,
            jump.a_left,
            jump.a_right,
            args.iterations,
        )
        rows.append(
            {
                "rank": jump.rank,
                "k": jump.k,
                "source": jump.source,
                "method": method,
                "a_left": f"{jump.a_left:.12g}",
                "a_right": f"{jump.a_right:.12g}",
                "t_left": f"{jump.t_left:.12g}",
                "t_right": f"{jump.t_right:.12g}",
                "left_source": left_cell.lower_source,
                "family_height_left": f"{h_left:.12g}",
                "family_height_right": f"{h_right:.12g}",
                "left_endpoint_gap": f"{h_left - jump.t_left:.12g}",
                "crossing_a": f"{crossing_a:.12g}",
                "crossing_offset": f"{crossing_a - jump.a_left:.12g}",
            }
        )

    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open("w", newline="") as stream:
        fieldnames = [
            "rank",
            "k",
            "source",
            "method",
            "a_left",
            "a_right",
            "t_left",
            "t_right",
            "left_source",
            "family_height_left",
            "family_height_right",
            "left_endpoint_gap",
            "crossing_a",
            "crossing_offset",
        ]
        writer = csv.DictWriter(stream, fieldnames=fieldnames, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    print(f"rows={len(rows)} output={args.output}")


if __name__ == "__main__":
    main()
