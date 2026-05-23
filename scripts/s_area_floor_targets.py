#!/usr/bin/env python3
"""Report S_max atlas cells where the area floor is not yet classified.

This is an opt-in analysis helper.  It only reads the persisted S atlas and
writes derived reports; it does not update atlas inputs or run closure.
"""

from __future__ import annotations

import argparse
import csv
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path


@dataclass(frozen=True)
class Row:
    a_index: int
    b_index: int
    lower: int
    upper: int
    lower_source: str
    upper_source: str

    def area_floor(self, scale: int) -> int:
        return (self.a_index * self.b_index) // (scale * scale)

    def a_text(self, scale: int) -> str:
        return decimal(self.a_index, scale)

    def b_text(self, scale: int) -> str:
        return decimal(self.b_index, scale)


def decimal(index: int, scale: int) -> str:
    whole, frac = divmod(index, scale)
    width = len(str(scale - 1))
    return f"{whole}.{frac:0{width}d}"


def read_rows(path: Path) -> list[Row]:
    rows: list[Row] = []
    with path.open(newline="") as file:
        for raw in csv.DictReader(file):
            rows.append(
                Row(
                    a_index=int(raw["a_index"]),
                    b_index=int(raw["b_index"]),
                    lower=int(raw["lower"]),
                    upper=int(raw["upper"]),
                    lower_source=raw["lower_source"],
                    upper_source=raw["upper_source"],
                )
            )
    return rows


def classification(row: Row, scale: int) -> str:
    floor = row.area_floor(scale)
    if floor == 0:
        return "zero_floor"
    if row.upper < floor:
        return "ruled_out"
    if row.lower >= floor:
        return "reachable"
    return "open"


def symmetry_key(row: Row) -> tuple[int, int]:
    return (min(row.a_index, row.b_index), max(row.a_index, row.b_index))


def symmetry_rows(rows: list[Row]) -> list[Row]:
    by_key: dict[tuple[int, int], Row] = {}
    for row in rows:
        key = symmetry_key(row)
        if key not in by_key:
            if row.a_index <= row.b_index:
                by_key[key] = row
            else:
                by_key[key] = Row(
                    a_index=row.b_index,
                    b_index=row.a_index,
                    lower=row.lower,
                    upper=row.upper,
                    lower_source=row.lower_source,
                    upper_source=row.upper_source,
                )
    return [by_key[key] for key in sorted(by_key)]


def is_pareto_maximal(row: Row, peers: list[Row]) -> bool:
    for other in peers:
        if other is row:
            continue
        if other.a_index >= row.a_index and other.b_index >= row.b_index:
            return False
    return True


def write_open_csv(path: Path, rows: list[Row], scale: int) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    fieldnames = [
        "a",
        "b",
        "a_index",
        "b_index",
        "area_floor",
        "lower",
        "upper",
        "needed_upper",
        "lower_gap_to_floor",
        "center_a",
        "center_b",
        "center_a_index",
        "center_b_index",
        "sat_target_n",
        "lower_source",
        "upper_source",
    ]
    with path.open("w", newline="") as file:
        writer = csv.DictWriter(file, fieldnames=fieldnames)
        writer.writeheader()
        for row in rows:
            floor = row.area_floor(scale)
            writer.writerow(
                {
                    "a": row.a_text(scale),
                    "b": row.b_text(scale),
                    "a_index": row.a_index,
                    "b_index": row.b_index,
                    "area_floor": floor,
                    "lower": row.lower,
                    "upper": row.upper,
                    "needed_upper": floor - 1,
                    "lower_gap_to_floor": floor - row.lower,
                    "center_a": decimal(max(0, row.a_index - scale), scale),
                    "center_b": decimal(max(0, row.b_index - scale), scale),
                    "center_a_index": max(0, row.a_index - scale),
                    "center_b_index": max(0, row.b_index - scale),
                    "sat_target_n": floor,
                    "lower_source": row.lower_source,
                    "upper_source": row.upper_source,
                }
            )


def print_summary(rows: list[Row], scale: int, *, symmetry_reduced: bool) -> None:
    label = "symmetry-reduced" if symmetry_reduced else "ordered"
    positive = [row for row in rows if row.area_floor(scale) > 0]
    zero_floor = [row for row in rows if row.area_floor(scale) == 0]
    counts = Counter(classification(row, scale) for row in positive)
    zero_bad = [
        row for row in zero_floor if row.lower != 0 or row.upper != 0
    ]
    print(f"{label}: rows={len(rows)}")
    print(f"  zero_floor_reachable: {len(zero_floor)}")
    if zero_bad:
        print(f"  zero_floor_inconsistent: {len(zero_bad)}")
    print(f"  positive_floor_rows: {len(positive)}")
    for key in ("ruled_out", "reachable", "open"):
        print(f"  {key}: {counts[key]}")

    open_rows = [row for row in positive if classification(row, scale) == "open"]
    if not open_rows:
        return

    print("  open by area_floor:")
    by_floor: dict[int, list[Row]] = defaultdict(list)
    for row in open_rows:
        by_floor[row.area_floor(scale)].append(row)
    for floor, group in sorted(by_floor.items()):
        gaps = [row.area_floor(scale) - row.lower for row in group]
        print(
            "    "
            f"{floor}: count={len(group)}, "
            f"a={decimal(min(row.a_index for row in group), scale)}"
            f"..{decimal(max(row.a_index for row in group), scale)}, "
            f"b={decimal(min(row.b_index for row in group), scale)}"
            f"..{decimal(max(row.b_index for row in group), scale)}, "
            f"gap={min(gaps)}..{max(gaps)}"
        )


def print_frontier_summary(frontier: list[Row], scale: int) -> None:
    print(f"frontier: count={len(frontier)}")
    if not frontier:
        return
    by_floor = Counter(row.area_floor(scale) for row in frontier)
    print("  by area_floor:")
    for floor in sorted(by_floor):
        print(f"    {floor}: count={by_floor[floor]}")
    by_gap = Counter(row.area_floor(scale) - row.lower for row in frontier)
    print("  by lower_gap_to_floor:")
    for gap in sorted(by_gap):
        print(f"    {gap}: count={by_gap[gap]}")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--s-atlas-path", type=Path, default=Path("atlas/s_bounds.csv"))
    parser.add_argument("--scale", type=int, default=100)
    parser.add_argument("--out-dir", type=Path, default=Path("build/s_area_floor"))
    args = parser.parse_args()

    rows = read_rows(args.s_atlas_path)
    sym_rows = symmetry_rows(rows)
    print_summary(rows, args.scale, symmetry_reduced=False)
    print_summary(sym_rows, args.scale, symmetry_reduced=True)

    open_sym = [
        row
        for row in sym_rows
        if row.area_floor(args.scale) > 0 and classification(row, args.scale) == "open"
    ]
    by_floor: dict[int, list[Row]] = defaultdict(list)
    for row in open_sym:
        by_floor[row.area_floor(args.scale)].append(row)
    frontier = [
        row
        for floor in sorted(by_floor)
        for row in by_floor[floor]
        if is_pareto_maximal(row, by_floor[floor])
    ]
    frontier.sort(key=lambda row: (row.area_floor(args.scale), row.a_index, row.b_index))

    write_open_csv(args.out_dir / "open_symmetry_reduced.csv", open_sym, args.scale)
    write_open_csv(args.out_dir / "pareto_frontier_by_floor.csv", frontier, args.scale)
    print_frontier_summary(frontier, args.scale)
    print(f"wrote {args.out_dir / 'open_symmetry_reduced.csv'}")
    print(f"wrote {args.out_dir / 'pareto_frontier_by_floor.csv'}")


if __name__ == "__main__":
    main()
