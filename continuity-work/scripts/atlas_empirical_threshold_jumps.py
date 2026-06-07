#!/usr/bin/env python3
"""Rank candidate threshold jumps from persisted atlas lower bounds.

For each count ``k`` and atlas width column ``a``, define the empirical lower
bound threshold

    T_lower[k](a) = min { b : atlas_lower(a, b) >= k }.

This is an upper estimate for the true threshold ``T_k(a)`` using only known
lower-bound witnesses and their monotone consequences.  Large downward drops in
``T_lower[k]`` as ``a`` increases are not evidence of a real discontinuity by
themselves: they may simply mark imported witnesses or missing squeezed
variants.  They are useful search targets because each such drop suggests one
of three possibilities:

* a nearby witness should squeeze left and improve the atlas;
* the region contains a genuine unsqueezable wall;
* the true threshold has a very steep transition there.

The script only reads ``atlas/bounds.csv`` and writes optional derived reports.
It does not update atlas inputs, run closure, import witnesses, certify bounds,
or belong on the routine atlas build path.
"""

from __future__ import annotations

import argparse
import csv
import math
from collections import Counter
from dataclasses import dataclass
from decimal import Decimal, InvalidOperation
from pathlib import Path
from typing import Iterable


@dataclass(frozen=True)
class AtlasRow:
    a_index: int
    b_index: int
    a: float
    b: float
    lower: int
    upper: int
    lower_source: str
    upper_source: str


@dataclass(frozen=True)
class ThresholdPoint:
    k: int
    a_index: int
    b_index: int
    a: float
    b: float
    lower: int
    lower_source: str
    below_lower: int | None
    below_source: str


@dataclass(frozen=True)
class JumpCandidate:
    k: int
    left: ThresholdPoint
    right: ThresholdPoint
    left_at_right_lower: int
    left_at_right_source: str
    drop_steps: int
    width_steps: int
    scale: int

    @property
    def drop(self) -> float:
        return self.drop_steps / self.scale

    @property
    def width_delta(self) -> float:
        return self.width_steps / self.scale

    @property
    def slope(self) -> float:
        return self.drop_steps / self.width_steps

    @property
    def missing_count_at_right_height(self) -> int:
        return max(0, self.k - self.left_at_right_lower)


class Atlas:
    def __init__(self, rows: Iterable[AtlasRow], scale: int) -> None:
        self.scale = scale
        self.rows: dict[tuple[int, int], AtlasRow] = {
            (row.a_index, row.b_index): row for row in rows
        }
        self.a_indices = sorted({row.a_index for row in self.rows.values()})
        self.b_indices = sorted({row.b_index for row in self.rows.values()})
        if not self.a_indices or not self.b_indices:
            raise ValueError("atlas is empty")
        self.max_lower = max(row.lower for row in self.rows.values())

    def row(self, a_index: int, b_index: int) -> AtlasRow | None:
        return self.rows.get((a_index, b_index))

    def lower_at(self, a_index: int, b_index: int) -> tuple[int, str]:
        row = self.row(a_index, b_index)
        if row is None:
            return 0, "missing"
        return row.lower, row.lower_source

    def threshold_point(self, k: int, a_index: int) -> ThresholdPoint | None:
        for b_index in self.b_indices:
            row = self.row(a_index, b_index)
            if row is not None and row.lower >= k:
                below_lower: int | None = None
                below_source = ""
                previous = self.row(a_index, b_index - 1)
                if previous is not None:
                    below_lower = previous.lower
                    below_source = previous.lower_source
                return ThresholdPoint(
                    k=k,
                    a_index=a_index,
                    b_index=b_index,
                    a=row.a,
                    b=row.b,
                    lower=row.lower,
                    lower_source=row.lower_source,
                    below_lower=below_lower,
                    below_source=below_source,
                )
        return None


def parse_decimal(value: str) -> Decimal | None:
    try:
        return Decimal(value)
    except InvalidOperation:
        return None


def infer_scale(raw_rows: list[dict[str, str]], default: int = 100) -> int:
    candidates: Counter[int] = Counter()
    for raw in raw_rows:
        for value_key, index_key in (("a", "a_index"), ("b", "b_index")):
            value = parse_decimal(raw[value_key])
            if value is None or value == 0:
                continue
            index = int(raw[index_key])
            scale = Decimal(index) / value
            if scale == scale.to_integral_value():
                candidates[int(scale)] += 1
    if not candidates:
        return default
    return candidates.most_common(1)[0][0]


def read_atlas(path: Path) -> Atlas:
    with path.open(newline="") as stream:
        raw_rows = list(csv.DictReader(stream))
    scale = infer_scale(raw_rows)
    rows = [
        AtlasRow(
            a_index=int(raw["a_index"]),
            b_index=int(raw["b_index"]),
            a=float(raw["a"]),
            b=float(raw["b"]),
            lower=int(raw["lower"]),
            upper=int(raw["upper"]),
            lower_source=raw["lower_source"],
            upper_source=raw["upper_source"],
        )
        for raw in raw_rows
    ]
    return Atlas(rows, scale)


def index_floor(value: float | None, scale: int, default: int) -> int:
    if value is None:
        return default
    return math.floor(value * scale + 1.0e-9)


def index_ceil(value: float | None, scale: int, default: int) -> int:
    if value is None:
        return default
    return math.ceil(value * scale - 1.0e-9)


def interval_intersects(
    low_a: float,
    high_a: float,
    low_b: float | None,
    high_b: float | None,
) -> bool:
    if low_b is not None and high_a < low_b:
        return False
    if high_b is not None and low_a > high_b:
        return False
    return True


def source_label(source: str, limit: int) -> str:
    if limit <= 0 or len(source) <= limit:
        return source
    if limit <= 3:
        return source[:limit]
    return source[: limit - 3] + "..."


def source_is_excluded(source: str, excluded_substrings: tuple[str, ...]) -> bool:
    return any(substring in source for substring in excluded_substrings)


def find_candidates(args: argparse.Namespace, atlas: Atlas) -> list[JumpCandidate]:
    min_a = min(atlas.a_indices)
    max_a = max(atlas.a_indices)
    min_drop_steps = index_ceil(args.min_drop, atlas.scale, 1)
    right_min = index_ceil(args.a_min, atlas.scale, min_a)
    right_max = index_floor(args.a_max, atlas.scale, max_a)
    k_min = args.k_min
    k_max = args.k_max if args.k_max is not None else atlas.max_lower

    thresholds: dict[tuple[int, int], ThresholdPoint] = {}
    for k in range(k_min, k_max + 1):
        for a_index in atlas.a_indices:
            point = atlas.threshold_point(k, a_index)
            if point is not None:
                thresholds[(k, a_index)] = point

    candidates: list[JumpCandidate] = []
    for k in range(k_min, k_max + 1):
        for right_index in atlas.a_indices:
            if right_index < right_min or right_index > right_max:
                continue
            right = thresholds.get((k, right_index))
            if right is None:
                continue
            if source_is_excluded(right.lower_source, args.exclude_right_source):
                continue
            for width_steps in range(1, args.lookback_steps + 1):
                left_index = right_index - width_steps
                left = thresholds.get((k, left_index))
                if left is None:
                    continue
                drop_steps = left.b_index - right.b_index
                if drop_steps < min_drop_steps:
                    continue
                if not interval_intersects(
                    min(left.b, right.b),
                    max(left.b, right.b),
                    args.height_min,
                    args.height_max,
                ):
                    continue
                left_at_right_lower, left_at_right_source = atlas.lower_at(
                    left_index, right.b_index
                )
                candidates.append(
                    JumpCandidate(
                        k=k,
                        left=left,
                        right=right,
                        left_at_right_lower=left_at_right_lower,
                        left_at_right_source=left_at_right_source,
                        drop_steps=drop_steps,
                        width_steps=width_steps,
                        scale=atlas.scale,
                    )
                )

    candidates.sort(
        key=lambda candidate: (
            -candidate.drop_steps,
            -candidate.slope,
            -candidate.missing_count_at_right_height,
            candidate.k,
            candidate.right.a_index,
        )
    )
    return candidates


def candidate_row(candidate: JumpCandidate) -> dict[str, object]:
    return {
        "k": candidate.k,
        "a_left": f"{candidate.left.a:.2f}",
        "a_right": f"{candidate.right.a:.2f}",
        "t_left": f"{candidate.left.b:.2f}",
        "t_right": f"{candidate.right.b:.2f}",
        "drop": f"{candidate.drop:.2f}",
        "dx": f"{candidate.width_delta:.2f}",
        "grid_slope": f"{candidate.slope:.1f}",
        "left_lower_at_right_height": candidate.left_at_right_lower,
        "missing_count_at_right_height": candidate.missing_count_at_right_height,
        "right_lower_at_right_height": candidate.right.lower,
        "right_below_lower": (
            "" if candidate.right.below_lower is None else candidate.right.below_lower
        ),
        "left_threshold_source": candidate.left.lower_source,
        "right_threshold_source": candidate.right.lower_source,
        "left_at_right_source": candidate.left_at_right_source,
    }


def print_table(candidates: list[JumpCandidate], limit: int, source_width: int) -> None:
    headers = [
        "rank",
        "k",
        "a_left",
        "a_right",
        "T_left",
        "T_right",
        "drop",
        "dx",
        "slope",
        "left@T_right",
        "miss",
        "right_source",
    ]
    widths = [5, 4, 7, 7, 7, 7, 6, 5, 7, 12, 5, source_width]
    print(" ".join(header.rjust(width) for header, width in zip(headers, widths)))
    print(" ".join("-" * width for width in widths))
    for rank, candidate in enumerate(candidates[:limit], start=1):
        fields = [
            str(rank),
            str(candidate.k),
            f"{candidate.left.a:.2f}",
            f"{candidate.right.a:.2f}",
            f"{candidate.left.b:.2f}",
            f"{candidate.right.b:.2f}",
            f"{candidate.drop:.2f}",
            f"{candidate.width_delta:.2f}",
            f"{candidate.slope:.1f}",
            str(candidate.left_at_right_lower),
            str(candidate.missing_count_at_right_height),
            source_label(candidate.right.lower_source, source_width),
        ]
        print(" ".join(field.rjust(width) for field, width in zip(fields, widths)))


def write_csv(path: Path, candidates: list[JumpCandidate]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    fieldnames = list(candidate_row(candidates[0]).keys()) if candidates else [
        "k",
        "a_left",
        "a_right",
        "t_left",
        "t_right",
        "drop",
        "dx",
        "grid_slope",
        "left_lower_at_right_height",
        "missing_count_at_right_height",
        "right_lower_at_right_height",
        "right_below_lower",
        "left_threshold_source",
        "right_threshold_source",
        "left_at_right_source",
    ]
    with path.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=fieldnames)
        writer.writeheader()
        for candidate in candidates:
            writer.writerow(candidate_row(candidate))


def print_source_summary(candidates: list[JumpCandidate], limit: int) -> None:
    counter = Counter(candidate.right.lower_source for candidate in candidates)
    if not counter:
        return
    print()
    print("right-threshold source summary")
    for source, count in counter.most_common(limit):
        print(f"{count:5d}  {source}")


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--atlas-path", type=Path, default=Path("atlas/bounds.csv"))
    parser.add_argument("--k-min", type=int, default=2)
    parser.add_argument("--k-max", type=int)
    parser.add_argument(
        "--a-min",
        type=float,
        help="Only report candidates whose right-hand width is at least this.",
    )
    parser.add_argument(
        "--a-max",
        type=float,
        help="Only report candidates whose right-hand width is at most this.",
    )
    parser.add_argument(
        "--height-min",
        type=float,
        help="Only report candidates whose vertical threshold segment intersects this height.",
    )
    parser.add_argument(
        "--height-max",
        type=float,
        help="Only report candidates whose vertical threshold segment intersects this height.",
    )
    parser.add_argument(
        "--min-drop",
        type=float,
        default=0.10,
        help="Minimum empirical threshold drop, in atlas coordinate units.",
    )
    parser.add_argument(
        "--lookback-steps",
        type=int,
        default=1,
        help="Compare each right width with this many previous width columns.",
    )
    parser.add_argument("--top", type=int, default=50)
    parser.add_argument("--source-width", type=int, default=42)
    parser.add_argument("--csv-output", type=Path)
    parser.add_argument("--source-summary", type=int, default=10)
    parser.add_argument(
        "--exclude-right-source",
        action="append",
        default=[],
        help=(
            "Skip candidates whose right-hand threshold source contains this "
            "substring. May be passed more than once, e.g. axis_grid."
        ),
    )
    args = parser.parse_args()
    args.exclude_right_source = tuple(args.exclude_right_source)
    if args.k_min < 1:
        parser.error("--k-min must be positive")
    if args.k_max is not None and args.k_max < args.k_min:
        parser.error("--k-max must be at least --k-min")
    if args.min_drop <= 0:
        parser.error("--min-drop must be positive")
    if args.lookback_steps <= 0:
        parser.error("--lookback-steps must be positive")
    if args.top < 0:
        parser.error("--top must be nonnegative")
    return args


def main() -> None:
    args = parse_args()
    atlas = read_atlas(args.atlas_path)
    candidates = find_candidates(args, atlas)

    print(
        f"atlas={args.atlas_path} scale={atlas.scale} "
        f"max_lower={atlas.max_lower} candidates={len(candidates)}"
    )
    print_table(candidates, args.top, args.source_width)
    print_source_summary(candidates, args.source_summary)
    if args.csv_output is not None:
        write_csv(args.csv_output, candidates)
        print()
        print(f"wrote {args.csv_output}")


if __name__ == "__main__":
    main()
