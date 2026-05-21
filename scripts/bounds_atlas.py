#!/usr/bin/env python3
"""Generate a grid of currently known bounds for N_max(a,b).

The generated atlas is a snapshot of rigorous bounds, not a claim of
optimality.  Upper bounds come from the center-bound theorem, the diameter
obstruction for two centers, and the thin-rectangle theorem.  Lower bounds come
from explicit constructions: the integer grid, two opposite-corner centers, and
the finite set of rotated lattice average bounds with D <= d_max.
"""

from __future__ import annotations

import argparse
import csv
from collections import Counter
from dataclasses import dataclass
from math import isqrt
from pathlib import Path


@dataclass(frozen=True)
class AtlasConfig:
    scale: int
    max_index: int
    d_max: int
    out_dir: Path


def ceil_div(numerator: int, denominator: int) -> int:
    return -(-numerator // denominator)


def decimal(index: int, scale: int) -> str:
    whole, frac = divmod(index, scale)
    width = len(str(scale - 1))
    return f"{whole}.{frac:0{width}d}"


def sum_of_two_squares(max_d: int) -> dict[int, tuple[int, int]]:
    reps: dict[int, tuple[int, int]] = {}
    limit = isqrt(max_d)
    for p in range(limit + 1):
        for q in range(limit + 1):
            if p == 0 and q == 0:
                continue
            d = p * p + q * q
            if d <= max_d and d not in reps:
                reps[d] = (p, q)
    return dict(sorted(reps.items()))


def floor_scaled_sqrt(index: int, d: int, scale: int) -> int:
    return isqrt(index * index * d) // scale


def center_bound_upper(i: int, j: int, scale: int) -> int:
    return ((i + scale) * (j + scale)) // (scale * scale)


def upper_bound(i: int, j: int, scale: int) -> tuple[int, str]:
    upper = center_bound_upper(i, j, scale)
    source = "center_bound"

    if i * i + j * j < scale * scale and upper > 1:
        upper = 1
        source = "diameter_lt_one"

    if min(i, j) < scale and max(i, j) <= scale and upper > 2:
        upper = 2
        source = "thin_rectangle"

    return upper, source


def initial_lower_bound(i: int, j: int, scale: int) -> tuple[int, str]:
    lower = (i // scale + 1) * (j // scale + 1)
    source = "axis_grid"

    if i * i + j * j >= scale * scale and lower < 2:
        lower = 2
        source = "two_corners"

    return lower, source


def source_name(source: int, reps: dict[int, tuple[int, int]]) -> str:
    if source == 0:
        return "axis_grid"
    if source == -1:
        return "two_corners"
    p, q = reps[source]
    return f"lattice_average:D={source},w=({p},{q})"


def build_lower_tables(
    config: AtlasConfig, reps: dict[int, tuple[int, int]]
) -> tuple[list[list[int]], list[list[int]]]:
    size = config.max_index + 1
    lower = [[0] * size for _ in range(size)]
    lower_source = [[0] * size for _ in range(size)]

    for i in range(size):
        for j in range(i, size):
            value, source = initial_lower_bound(i, j, config.scale)
            source_code = -1 if source == "two_corners" else 0
            lower[i][j] = lower[j][i] = value
            lower_source[i][j] = lower_source[j][i] = source_code

    for d in reps:
        values = [
            floor_scaled_sqrt(index, d, config.scale) + 1
            for index in range(size)
        ]
        for i in range(size):
            vi = values[i]
            for j in range(i, size):
                candidate = ceil_div(vi * values[j], d)
                if candidate > lower[i][j]:
                    lower[i][j] = lower[j][i] = candidate
                    lower_source[i][j] = lower_source[j][i] = d

    return lower, lower_source


def write_atlas(config: AtlasConfig) -> None:
    config.out_dir.mkdir(parents=True, exist_ok=True)
    reps = sum_of_two_squares(config.d_max)
    lower, lower_source = build_lower_tables(config, reps)

    grid_path = config.out_dir / "grid_bounds.csv"
    unresolved_path = config.out_dir / "unresolved.csv"
    summary_path = config.out_dir / "summary.txt"

    total = 0
    resolved = 0
    contradictions: list[tuple[int, int, int, int]] = []
    gap_counter: Counter[int] = Counter()
    upper_counter: Counter[int] = Counter()
    lower_counter: Counter[int] = Counter()
    lower_source_counter: Counter[str] = Counter()
    upper_source_counter: Counter[str] = Counter()
    unresolved_rows: list[dict[str, str | int]] = []

    with grid_path.open("w", newline="") as grid_file:
        fieldnames = [
            "a",
            "b",
            "a_index",
            "b_index",
            "lower",
            "upper",
            "gap",
            "lower_source",
            "upper_source",
        ]
        writer = csv.DictWriter(grid_file, fieldnames=fieldnames)
        writer.writeheader()

        for i in range(config.max_index + 1):
            for j in range(config.max_index + 1):
                lo = lower[i][j]
                lo_source = source_name(lower_source[i][j], reps)
                hi, hi_source = upper_bound(i, j, config.scale)
                gap = hi - lo
                if gap < 0:
                    contradictions.append((i, j, lo, hi))

                row: dict[str, str | int] = {
                    "a": decimal(i, config.scale),
                    "b": decimal(j, config.scale),
                    "a_index": i,
                    "b_index": j,
                    "lower": lo,
                    "upper": hi,
                    "gap": gap,
                    "lower_source": lo_source,
                    "upper_source": hi_source,
                }
                writer.writerow(row)

                total += 1
                if gap == 0:
                    resolved += 1
                else:
                    unresolved_rows.append(row)
                gap_counter[gap] += 1
                upper_counter[hi] += 1
                lower_counter[lo] += 1
                lower_source_counter[lo_source] += 1
                upper_source_counter[hi_source] += 1

    unresolved_rows.sort(
        key=lambda row: (
            -int(row["gap"]),
            int(row["upper"]),
            int(row["a_index"]) + int(row["b_index"]),
            int(row["a_index"]),
            int(row["b_index"]),
        )
    )

    with unresolved_path.open("w", newline="") as unresolved_file:
        fieldnames = [
            "a",
            "b",
            "a_index",
            "b_index",
            "lower",
            "upper",
            "gap",
            "lower_source",
            "upper_source",
        ]
        writer = csv.DictWriter(unresolved_file, fieldnames=fieldnames)
        writer.writeheader()
        writer.writerows(unresolved_rows)

    max_gap = max(gap_counter) if gap_counter else 0
    with summary_path.open("w") as summary_file:
        summary_file.write("Square packing bounds atlas\n")
        summary_file.write("===========================\n\n")
        summary_file.write(f"grid: 0 <= a,b <= {decimal(config.max_index, config.scale)}\n")
        summary_file.write(f"scale: {config.scale} points per unit\n")
        summary_file.write(f"points: {total}\n")
        summary_file.write(f"sum-of-two-squares D cutoff: {config.d_max}\n")
        summary_file.write(f"lattice D values used: {len(reps)}\n\n")

        summary_file.write(f"resolved points: {resolved}\n")
        summary_file.write(f"unresolved points: {total - resolved}\n")
        summary_file.write(f"max gap: {max_gap}\n")
        summary_file.write(f"contradictions: {len(contradictions)}\n\n")

        summary_file.write("gap distribution:\n")
        for gap, count in sorted(gap_counter.items()):
            summary_file.write(f"  {gap}: {count}\n")

        summary_file.write("\nlower bound values:\n")
        for value, count in sorted(lower_counter.items()):
            summary_file.write(f"  {value}: {count}\n")

        summary_file.write("\nupper bound values:\n")
        for value, count in sorted(upper_counter.items()):
            summary_file.write(f"  {value}: {count}\n")

        summary_file.write("\nlower bound sources:\n")
        for source, count in lower_source_counter.most_common():
            summary_file.write(f"  {source}: {count}\n")

        summary_file.write("\nupper bound sources:\n")
        for source, count in upper_source_counter.most_common():
            summary_file.write(f"  {source}: {count}\n")

        summary_file.write("\nlargest unresolved examples:\n")
        for row in unresolved_rows[:25]:
            summary_file.write(
                "  "
                f"a={row['a']}, b={row['b']}: "
                f"{row['lower']} <= N_max <= {row['upper']} "
                f"(gap {row['gap']}; lower {row['lower_source']}; "
                f"upper {row['upper_source']})\n"
            )

        if contradictions:
            summary_file.write("\ncontradictions:\n")
            for i, j, lo, hi in contradictions[:25]:
                summary_file.write(
                    f"  a={decimal(i, config.scale)}, b={decimal(j, config.scale)}: "
                    f"lower {lo} > upper {hi}\n"
                )

    if contradictions:
        raise SystemExit(
            f"found {len(contradictions)} lower/upper contradictions; "
            f"see {summary_path}"
        )

    print(f"Wrote {grid_path}")
    print(f"Wrote {unresolved_path}")
    print(f"Wrote {summary_path}")
    print(f"Resolved {resolved}/{total} grid points; max gap {max_gap}.")


def parse_args() -> AtlasConfig:
    parser = argparse.ArgumentParser()
    parser.add_argument("--out-dir", type=Path, default=Path("build/atlas"))
    parser.add_argument("--scale", type=int, default=100)
    parser.add_argument("--max-index", type=int, default=500)
    parser.add_argument("--d-max", type=int, default=500)
    args = parser.parse_args()

    if args.scale <= 0:
        raise SystemExit("--scale must be positive")
    if args.max_index < 0:
        raise SystemExit("--max-index must be nonnegative")
    if args.d_max < 1:
        raise SystemExit("--d-max must be positive")

    return AtlasConfig(
        scale=args.scale,
        max_index=args.max_index,
        d_max=args.d_max,
        out_dir=args.out_dir,
    )


if __name__ == "__main__":
    write_atlas(parse_args())
