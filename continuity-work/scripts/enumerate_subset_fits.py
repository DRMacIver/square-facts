#!/usr/bin/env python3
"""Enumerate same-witness subsets that fit jump-candidate rectangles.

This is a small diagnostic for witness-subset jump candidates.  Given a rank
from the empirical jump classification CSV, it parses the selected witness
subset, enumerates all subsets of the same size from the same parent witness,
and reports which subsets fit the right-hand jump rectangle.

The intended use is to check whether a problematic selected subset is forced
by the source witness, or whether there are alternative same-witness subsets
worth trying.
"""

from __future__ import annotations

import argparse
import csv
import itertools
import json
import math
import re
from dataclasses import dataclass
from pathlib import Path


@dataclass(frozen=True)
class Jump:
    rank: int
    k: int
    a_right: float
    t_right: float
    selected: str
    source: str


def parse_ranks(text: str | None) -> set[int] | None:
    if not text:
        return None
    return {int(part) for part in text.split(",") if part}


def read_jumps(path: Path, ranks: set[int] | None) -> list[Jump]:
    jumps: list[Jump] = []
    with path.open(newline="") as stream:
        for raw in csv.DictReader(stream):
            rank = int(raw["rank"])
            if ranks is not None and rank not in ranks:
                continue
            jumps.append(
                Jump(
                    rank=rank,
                    k=int(raw["k"]),
                    a_right=float(raw["a_right"]),
                    t_right=float(raw["t_right"]),
                    selected=raw["selected"],
                    source=raw["source"],
                )
            )
    return jumps


def selected_witness_path(selected: str) -> Path | None:
    match = re.fullmatch(
        r"([^#]+)#subset:x=\(([-+0-9.eE]+),([-+0-9.eE]+)\),"
        r"y=\(([-+0-9.eE]+),([-+0-9.eE]+)\)",
        selected,
    )
    if match is None:
        return None
    return Path(match.group(1))


def span(squares: list[dict[str, float]], indices: tuple[int, ...]) -> tuple[float, float]:
    xs = [squares[index]["x"] for index in indices]
    ys = [squares[index]["y"] for index in indices]
    return max(xs) - min(xs), max(ys) - min(ys)


def angle_range(
    squares: list[dict[str, float]], indices: tuple[int, ...]
) -> float:
    angles = [squares[index]["theta"] for index in indices]
    return max(angles) - min(angles)


def selected_indices(
    squares: list[dict[str, float]], selected: str
) -> tuple[int, ...] | None:
    match = re.fullmatch(
        r"([^#]+)#subset:x=\(([-+0-9.eE]+),([-+0-9.eE]+)\),"
        r"y=\(([-+0-9.eE]+),([-+0-9.eE]+)\)",
        selected,
    )
    if match is None:
        return None
    x_low, x_high, y_low, y_high = (float(match.group(index)) for index in range(2, 6))
    return tuple(
        index
        for index, square in enumerate(squares)
        if x_low - 1.0e-4 <= square["x"] <= x_high + 1.0e-4
        and y_low - 1.0e-4 <= square["y"] <= y_high + 1.0e-4
    )


def audit_jump(jump: Jump, max_combinations: int) -> dict[str, object]:
    path = selected_witness_path(jump.selected)
    if path is None or not path.exists():
        return {
            "rank": jump.rank,
            "status": "no-selected-witness",
            "parent_count": "",
            "combination_count": "",
            "fit_count": "",
            "selected_fits": "",
            "best_angle_range": "",
            "best_span": "",
            "best_removed": "",
            "source": jump.source,
        }

    raw = json.loads(path.read_text())
    squares = [
        {
            "x": float(square["x"]),
            "y": float(square["y"]),
            "theta": float(square["theta"]),
        }
        for square in raw["squares"]
    ]
    parent_count = len(squares)
    combination_count = math.comb(parent_count, jump.k)
    if combination_count > max_combinations:
        return {
            "rank": jump.rank,
            "status": "too-many-combinations",
            "parent_count": parent_count,
            "combination_count": combination_count,
            "fit_count": "",
            "selected_fits": "",
            "best_angle_range": "",
            "best_span": "",
            "best_removed": "",
            "source": jump.source,
        }

    selected = selected_indices(squares, jump.selected)
    fits: list[tuple[float, float, float, tuple[int, ...]]] = []
    for indices in itertools.combinations(range(parent_count), jump.k):
        width, height = span(squares, indices)
        if width <= jump.a_right + 1.0e-9 and height <= jump.t_right + 1.0e-9:
            fits.append((angle_range(squares, indices), width, height, indices))
        elif height <= jump.a_right + 1.0e-9 and width <= jump.t_right + 1.0e-9:
            fits.append((angle_range(squares, indices), height, width, indices))

    fits.sort()
    best = fits[0] if fits else None
    selected_fits = selected in {indices for _, _, _, indices in fits}
    return {
        "rank": jump.rank,
        "status": "enumerated",
        "parent_count": parent_count,
        "combination_count": combination_count,
        "fit_count": len(fits),
        "selected_fits": str(selected_fits).lower(),
        "best_angle_range": "" if best is None else f"{best[0]:.12g}",
        "best_span": "" if best is None else f"{best[1]:.12g}x{best[2]:.12g}",
        "best_removed": ""
        if best is None
        else " ".join(str(index) for index in range(parent_count) if index not in best[3]),
        "source": jump.source,
    }


def parser() -> argparse.Namespace:
    argument_parser = argparse.ArgumentParser(description=__doc__)
    argument_parser.add_argument(
        "--classification-csv",
        type=Path,
        default=Path("build/continuity-work/atlas-jump-candidate-classification.csv"),
    )
    argument_parser.add_argument(
        "--output",
        type=Path,
        default=Path("build/continuity-work/subset-fit-enumeration.csv"),
    )
    argument_parser.add_argument("--ranks")
    argument_parser.add_argument("--max-combinations", type=int, default=5_000_000)
    args = argument_parser.parse_args()
    if args.max_combinations < 1:
        argument_parser.error("--max-combinations must be positive")
    return args


def main() -> None:
    args = parser()
    ranks = parse_ranks(args.ranks)
    rows = [
        audit_jump(jump, args.max_combinations)
        for jump in read_jumps(args.classification_csv, ranks)
    ]
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open("w", newline="") as stream:
        fieldnames = [
            "rank",
            "status",
            "parent_count",
            "combination_count",
            "fit_count",
            "selected_fits",
            "best_angle_range",
            "best_span",
            "best_removed",
            "source",
        ]
        writer = csv.DictWriter(stream, fieldnames=fieldnames, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    print(f"audited={len(rows)} output={args.output}")


if __name__ == "__main__":
    main()
