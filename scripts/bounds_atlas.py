#!/usr/bin/env python3
"""Propagate persistent grids of known bounds for N_max(a,b) and S_max(a,b).

Hard boundary: this command is only the atlas closure pass.  It must not grow
explicit bound sources, certificate/witness imports, SAT/search/certification
work, literature processing, or expensive direct-bound scans.

The boundary is semantic rather than performance-based.  A fast direct bound,
cheap source import, or convenient certificate scan is still not consistency
propagation and belongs in an explicit one-off update tool instead.

The atlas is a snapshot of rigorous bounds, not a claim of optimality.  The
default update loads the persistent CSV rows, closes them under consistency
rules, and preserves any stronger lower or upper bounds already present.
It does not import certificates, recompute theorem/formula bounds, or run
expensive direct bound families.  Those are handled by separate one-off update
tools, after which this script can be run to close the atlases under the
consistency rules.

The rows may have been seeded from center bounds, explicit witnesses,
literature facts, SAT certificates, or analytic theorems.  This script treats
those rows as the trusted input and only applies same-atlas and cross-atlas
consistency propagation.
"""

from __future__ import annotations

import argparse
import csv
from collections import Counter
from dataclasses import dataclass
from math import isqrt
from pathlib import Path

import numpy as np


@dataclass(frozen=True)
class AtlasConfig:
    scale: int
    max_index: int
    atlas_path: Path
    s_atlas_path: Path
    report_dir: Path
    s_report_dir: Path


@dataclass
class AtlasRow:
    a_index: int
    b_index: int
    lower: int
    upper: int
    lower_source: str
    upper_source: str

    def key(self) -> tuple[int, int]:
        return (self.a_index, self.b_index)

    def gap(self) -> int:
        return self.upper - self.lower


@dataclass
class PropagationStats:
    symmetry_lower: int = 0
    symmetry_upper: int = 0
    monotone_lower: int = 0
    monotone_upper: int = 0
    subadditive_upper: int = 0
    top_strip_upper: int = 0
    subadditive_lower: int = 0
    passes: int = 0

    def total_lower(self) -> int:
        return self.symmetry_lower + self.monotone_lower + self.subadditive_lower

    def total_upper(self) -> int:
        return (
            self.symmetry_upper
            + self.monotone_upper
            + self.subadditive_upper
            + self.top_strip_upper
        )

    def add(self, other: "PropagationStats") -> None:
        self.symmetry_lower += other.symmetry_lower
        self.symmetry_upper += other.symmetry_upper
        self.monotone_lower += other.monotone_lower
        self.monotone_upper += other.monotone_upper
        self.subadditive_upper += other.subadditive_upper
        self.top_strip_upper += other.top_strip_upper
        self.subadditive_lower += other.subadditive_lower
        self.passes += other.passes


@dataclass
class SPropagationStats:
    symmetry_lower: int = 0
    symmetry_upper: int = 0
    monotone_lower: int = 0
    monotone_upper: int = 0
    superadditive_lower: int = 0
    superadditive_upper: int = 0
    passes: int = 0

    def total_lower(self) -> int:
        return self.symmetry_lower + self.monotone_lower + self.superadditive_lower

    def total_upper(self) -> int:
        return self.symmetry_upper + self.monotone_upper + self.superadditive_upper

    def add(self, other: "SPropagationStats") -> None:
        self.symmetry_lower += other.symmetry_lower
        self.symmetry_upper += other.symmetry_upper
        self.monotone_lower += other.monotone_lower
        self.monotone_upper += other.monotone_upper
        self.superadditive_lower += other.superadditive_lower
        self.superadditive_upper += other.superadditive_upper
        self.passes += other.passes


@dataclass
class CrossPropagationStats:
    n_from_s_lower: int = 0
    n_boundary_from_s_lower: int = 0
    n_from_s_sqrt2_upper: int = 0
    s_from_n_lower: int = 0
    s_from_n_upper: int = 0
    s_from_same_n_upper: int = 0

    def total_lower(self) -> int:
        return (
            self.n_from_s_lower
            + self.n_boundary_from_s_lower
            + self.s_from_n_lower
        )

    def total_upper(self) -> int:
        return (
            self.n_from_s_sqrt2_upper
            + self.s_from_n_upper
            + self.s_from_same_n_upper
        )

    def total(self) -> int:
        return self.total_lower() + self.total_upper()

    def add(self, other: "CrossPropagationStats") -> None:
        self.n_from_s_lower += other.n_from_s_lower
        self.n_boundary_from_s_lower += other.n_boundary_from_s_lower
        self.n_from_s_sqrt2_upper += other.n_from_s_sqrt2_upper
        self.s_from_n_lower += other.s_from_n_lower
        self.s_from_n_upper += other.s_from_n_upper
        self.s_from_same_n_upper += other.s_from_same_n_upper


@dataclass
class JointPropagationStats:
    n: PropagationStats
    s: SPropagationStats
    cross: CrossPropagationStats
    passes: int = 0


def decimal(index: int, scale: int) -> str:
    whole, frac = divmod(index, scale)
    width = len(str(scale - 1))
    return f"{whole}.{frac:0{width}d}"


FIELDNAMES = [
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


def read_existing_atlas(path: Path) -> dict[tuple[int, int], AtlasRow]:
    if not path.exists():
        return {}

    rows: dict[tuple[int, int], AtlasRow] = {}
    with path.open(newline="") as file:
        reader = csv.DictReader(file)
        for raw in reader:
            row = AtlasRow(
                a_index=int(raw["a_index"]),
                b_index=int(raw["b_index"]),
                lower=int(raw["lower"]),
                upper=int(raw["upper"]),
                lower_source=raw["lower_source"],
                upper_source=raw["upper_source"],
            )
            rows[row.key()] = row
    return rows


def sqrt2_margin_units(scale: int) -> int:
    square = 2 * scale * scale
    root = isqrt(square)
    if root * root == square:
        return root
    return root + 1


def merge_row(existing: AtlasRow | None, candidate: AtlasRow) -> tuple[AtlasRow, bool, bool]:
    if existing is None:
        return candidate, True, True

    row = AtlasRow(
        a_index=candidate.a_index,
        b_index=candidate.b_index,
        lower=existing.lower,
        upper=existing.upper,
        lower_source=existing.lower_source,
        upper_source=existing.upper_source,
    )
    lower_updated = False
    upper_updated = False

    if candidate.lower > row.lower:
        row.lower = candidate.lower
        row.lower_source = candidate.lower_source
        lower_updated = True
    elif candidate.lower == row.lower and not row.lower_source:
        row.lower_source = candidate.lower_source

    if candidate.upper < row.upper:
        row.upper = candidate.upper
        row.upper_source = candidate.upper_source
        upper_updated = True
    elif candidate.upper == row.upper and not row.upper_source:
        row.upper_source = candidate.upper_source

    return row, lower_updated, upper_updated


def row_dict(row: AtlasRow, scale: int) -> dict[str, str | int]:
    return {
        "a": decimal(row.a_index, scale),
        "b": decimal(row.b_index, scale),
        "a_index": row.a_index,
        "b_index": row.b_index,
        "lower": row.lower,
        "upper": row.upper,
        "gap": row.gap(),
        "lower_source": row.lower_source,
        "upper_source": row.upper_source,
    }


def write_rows(path: Path, rows: list[AtlasRow], scale: int) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp_path = path.with_suffix(path.suffix + ".tmp")
    with tmp_path.open("w", newline="") as file:
        writer = csv.DictWriter(file, fieldnames=FIELDNAMES, lineterminator="\n")
        writer.writeheader()
        for row in rows:
            writer.writerow(row_dict(row, scale))
    tmp_path.replace(path)


def set_source_mask(
    source: list[list[str]],
    mask: np.ndarray,
    label: str,
    row_offset: int = 0,
    col_offset: int = 0,
) -> None:
    for row, col in np.argwhere(mask):
        source[int(row) + row_offset][int(col) + col_offset] = label


def set_symmetry_source_mask(
    source: list[list[str]], mask: np.ndarray, label: str
) -> None:
    for row, col in np.argwhere(mask):
        source[int(row)][int(col)] = f"{label}:{int(col)},{int(row)}"


def propagate_consistency(
    lower: list[list[int]],
    lower_source: list[list[str]],
    upper: list[list[int]],
    upper_source: list[list[str]],
    scale: int,
) -> PropagationStats:
    stats = PropagationStats()
    lower_array = np.array(lower, dtype=np.int16)
    upper_array = np.array(upper, dtype=np.int16)
    size = lower_array.shape[0]
    max_passes = 20

    for _ in range(max_passes):
        stats.passes += 1
        before = (stats.total_lower(), stats.total_upper())

        transposed_lower = lower_array.T
        mask = transposed_lower > lower_array
        if mask.any():
            lower_array[mask] = transposed_lower[mask]
            stats.symmetry_lower += int(mask.sum())
            set_symmetry_source_mask(lower_source, mask, "symmetry")

        transposed_upper = upper_array.T
        mask = transposed_upper < upper_array
        if mask.any():
            upper_array[mask] = transposed_upper[mask]
            stats.symmetry_upper += int(mask.sum())
            set_symmetry_source_mask(upper_source, mask, "symmetry")

        prefix_lower = np.maximum.accumulate(
            np.maximum.accumulate(lower_array, axis=0), axis=1
        )
        mask = prefix_lower > lower_array
        if mask.any():
            lower_array[mask] = prefix_lower[mask]
            stats.monotone_lower += int(mask.sum())
            set_source_mask(lower_source, mask, "monotone_lower")

        suffix_upper = np.flip(
            np.minimum.accumulate(
                np.minimum.accumulate(np.flip(upper_array, axis=(0, 1)), axis=0),
                axis=1,
            ),
            axis=(0, 1),
        )
        mask = suffix_upper < upper_array
        if mask.any():
            upper_array[mask] = suffix_upper[mask]
            stats.monotone_upper += int(mask.sum())
            set_source_mask(upper_source, mask, "monotone_upper")

        for split in range(1, size):
            candidate = upper_array[:, [split]] + upper_array[:, : size - split]
            target = upper_array[:, split:]
            mask = candidate < target
            if mask.any():
                target[mask] = candidate[mask]
                stats.subadditive_upper += int(mask.sum())
                set_source_mask(
                    upper_source,
                    mask,
                    f"subadditive_y:{split}+*",
                    col_offset=split,
                )

        for split in range(1, size):
            candidate = upper_array[[split], :] + upper_array[: size - split, :]
            target = upper_array[split:, :]
            mask = candidate < target
            if mask.any():
                target[mask] = candidate[mask]
                stats.subadditive_upper += int(mask.sum())
                set_source_mask(
                    upper_source,
                    mask,
                    f"subadditive_x:{split}+*",
                    row_offset=split,
                )

        # If a width-<1 rectangle gains a point in its top grid strip, all
        # other centers must lie at least sqrt(1-width^2) below it.
        for narrow in range(1, min(size, scale)):
            drop = isqrt(scale * scale - narrow * narrow)
            if drop <= 0:
                continue
            for height in range(1, size):
                lower_height = max(0, height - drop)
                candidate = max(
                    int(upper_array[narrow, height - 1]),
                    1 + int(upper_array[narrow, lower_height]),
                )
                if candidate < upper_array[narrow, height]:
                    upper_array[narrow, height] = candidate
                    stats.top_strip_upper += 1
                    upper_source[narrow][height] = f"top_strip_y:{drop}"

        for split in range(size):
            candidate = lower_array[:, split:] - upper_array[:, [split]]
            target = lower_array[:, : size - split]
            mask = candidate > target
            if mask.any():
                target[mask] = candidate[mask]
                stats.subadditive_lower += int(mask.sum())
                set_source_mask(lower_source, mask, f"subadditive_y_lower:*-{split}")

        for split in range(size):
            candidate = lower_array[split:, :] - upper_array[[split], :]
            target = lower_array[: size - split, :]
            mask = candidate > target
            if mask.any():
                target[mask] = candidate[mask]
                stats.subadditive_lower += int(mask.sum())
                set_source_mask(lower_source, mask, f"subadditive_x_lower:*-{split}")

        transposed_lower = lower_array.T
        mask = transposed_lower > lower_array
        if mask.any():
            lower_array[mask] = transposed_lower[mask]
            stats.symmetry_lower += int(mask.sum())
            set_symmetry_source_mask(lower_source, mask, "symmetry")

        transposed_upper = upper_array.T
        mask = transposed_upper < upper_array
        if mask.any():
            upper_array[mask] = transposed_upper[mask]
            stats.symmetry_upper += int(mask.sum())
            set_symmetry_source_mask(upper_source, mask, "symmetry")

        if before == (stats.total_lower(), stats.total_upper()):
            break
    else:
        raise SystemExit("consistency propagation did not converge")

    for index in range(size):
        lower[index][:] = [int(value) for value in lower_array[index]]
        upper[index][:] = [int(value) for value in upper_array[index]]

    return stats


def propagate_s_consistency(
    lower: list[list[int]],
    lower_source: list[list[str]],
    upper: list[list[int]],
    upper_source: list[list[str]],
) -> SPropagationStats:
    stats = SPropagationStats()
    lower_array = np.array(lower, dtype=np.int16)
    upper_array = np.array(upper, dtype=np.int16)
    size = lower_array.shape[0]
    max_passes = 20

    for _ in range(max_passes):
        stats.passes += 1
        before = (stats.total_lower(), stats.total_upper())

        transposed_lower = lower_array.T
        mask = transposed_lower > lower_array
        if mask.any():
            lower_array[mask] = transposed_lower[mask]
            stats.symmetry_lower += int(mask.sum())
            set_symmetry_source_mask(lower_source, mask, "s_symmetry")

        transposed_upper = upper_array.T
        mask = transposed_upper < upper_array
        if mask.any():
            upper_array[mask] = transposed_upper[mask]
            stats.symmetry_upper += int(mask.sum())
            set_symmetry_source_mask(upper_source, mask, "s_symmetry")

        prefix_lower = np.maximum.accumulate(
            np.maximum.accumulate(lower_array, axis=0), axis=1
        )
        mask = prefix_lower > lower_array
        if mask.any():
            lower_array[mask] = prefix_lower[mask]
            stats.monotone_lower += int(mask.sum())
            set_source_mask(lower_source, mask, "s_monotone_lower")

        suffix_upper = np.flip(
            np.minimum.accumulate(
                np.minimum.accumulate(np.flip(upper_array, axis=(0, 1)), axis=0),
                axis=1,
            ),
            axis=(0, 1),
        )
        mask = suffix_upper < upper_array
        if mask.any():
            upper_array[mask] = suffix_upper[mask]
            stats.monotone_upper += int(mask.sum())
            set_source_mask(upper_source, mask, "s_monotone_upper")

        for split in range(1, size):
            candidate = lower_array[:, [split]] + lower_array[:, : size - split]
            target = lower_array[:, split:]
            mask = candidate > target
            if mask.any():
                target[mask] = candidate[mask]
                stats.superadditive_lower += int(mask.sum())
                set_source_mask(
                    lower_source,
                    mask,
                    f"s_superadditive_y:{split}+*",
                    col_offset=split,
                )

        for split in range(1, size):
            candidate = lower_array[[split], :] + lower_array[: size - split, :]
            target = lower_array[split:, :]
            mask = candidate > target
            if mask.any():
                target[mask] = candidate[mask]
                stats.superadditive_lower += int(mask.sum())
                set_source_mask(
                    lower_source,
                    mask,
                    f"s_superadditive_x:{split}+*",
                    row_offset=split,
                )

        for split in range(size):
            candidate = upper_array[:, split:] - lower_array[:, [split]]
            target = upper_array[:, : size - split]
            mask = candidate < target
            if mask.any():
                target[mask] = candidate[mask]
                stats.superadditive_upper += int(mask.sum())
                set_source_mask(
                    upper_source,
                    mask,
                    f"s_superadditive_y_upper:*-{split}",
                )

        for split in range(size):
            candidate = upper_array[split:, :] - lower_array[[split], :]
            target = upper_array[: size - split, :]
            mask = candidate < target
            if mask.any():
                target[mask] = candidate[mask]
                stats.superadditive_upper += int(mask.sum())
                set_source_mask(
                    upper_source,
                    mask,
                    f"s_superadditive_x_upper:*-{split}",
                )

        transposed_lower = lower_array.T
        mask = transposed_lower > lower_array
        if mask.any():
            lower_array[mask] = transposed_lower[mask]
            stats.symmetry_lower += int(mask.sum())
            set_symmetry_source_mask(lower_source, mask, "s_symmetry")

        transposed_upper = upper_array.T
        mask = transposed_upper < upper_array
        if mask.any():
            upper_array[mask] = transposed_upper[mask]
            stats.symmetry_upper += int(mask.sum())
            set_symmetry_source_mask(upper_source, mask, "s_symmetry")

        if before == (stats.total_lower(), stats.total_upper()):
            break
    else:
        raise SystemExit("S_max consistency propagation did not converge")

    for index in range(size):
        lower[index][:] = [int(value) for value in lower_array[index]]
        upper[index][:] = [int(value) for value in upper_array[index]]

    return stats


def propagate_cross_consistency(
    n_lower: list[list[int]],
    n_lower_source: list[list[str]],
    n_upper: list[list[int]],
    n_upper_source: list[list[str]],
    s_lower: list[list[int]],
    s_lower_source: list[list[str]],
    s_upper: list[list[int]],
    s_upper_source: list[list[str]],
    scale: int,
) -> CrossPropagationStats:
    stats = CrossPropagationStats()
    n_lower_array = np.array(n_lower, dtype=np.int16)
    n_upper_array = np.array(n_upper, dtype=np.int16)
    s_lower_array = np.array(s_lower, dtype=np.int16)
    s_upper_array = np.array(s_upper, dtype=np.int16)
    size = n_lower_array.shape[0]

    mask = s_lower_array > n_lower_array
    if mask.any():
        n_lower_array[mask] = s_lower_array[mask]
        stats.n_from_s_lower += int(mask.sum())
        set_source_mask(n_lower_source, mask, "from_s_lower")

    margin = sqrt2_margin_units(scale)
    if margin < size:
        candidate = s_upper_array[margin:, margin:]
        target = n_upper_array[: size - margin, : size - margin]
        mask = candidate < target
        if mask.any():
            target[mask] = candidate[mask]
            stats.n_from_s_sqrt2_upper += int(mask.sum())
            set_source_mask(
                n_upper_source,
                mask,
                f"from_s_sqrt2_margin:{margin}",
            )

    mask = n_upper_array < s_upper_array
    if mask.any():
        s_upper_array[mask] = n_upper_array[mask]
        stats.s_from_same_n_upper += int(mask.sum())
        set_source_mask(s_upper_source, mask, "from_n_same_upper")

    if margin < size:
        candidate = n_lower_array[: size - margin, : size - margin]
        target = s_lower_array[margin:, margin:]
        mask = candidate > target
        if mask.any():
            target[mask] = candidate[mask]
            stats.s_from_n_lower += int(mask.sum())
            set_source_mask(
                s_lower_source,
                mask,
                f"from_n_sqrt2_margin:{margin}",
                row_offset=margin,
                col_offset=margin,
            )

    if scale < size:
        candidate = n_upper_array[: size - scale, : size - scale]
        target = s_upper_array[scale:, scale:]
        mask = candidate < target
        if mask.any():
            target[mask] = candidate[mask]
            stats.s_from_n_upper += int(mask.sum())
            set_source_mask(
                s_upper_source,
                mask,
                f"from_n_unit_margin:{scale}",
                row_offset=scale,
                col_offset=scale,
            )

        boundary = np.zeros((size - scale, size - scale), dtype=np.int16)
        for i in range(scale, size):
            for j in range(scale, size):
                boundary[i - scale, j - scale] = 2 * (
                    i // scale + j // scale
                )
        candidate = boundary + s_lower_array[: size - scale, : size - scale]
        target = n_lower_array[scale:, scale:]
        mask = candidate > target
        if mask.any():
            target[mask] = candidate[mask]
            stats.n_boundary_from_s_lower += int(mask.sum())
            set_source_mask(
                n_lower_source,
                mask,
                "boundary_plus_s",
                row_offset=scale,
                col_offset=scale,
            )

    for index in range(size):
        n_lower[index][:] = [int(value) for value in n_lower_array[index]]
        n_upper[index][:] = [int(value) for value in n_upper_array[index]]
        s_lower[index][:] = [int(value) for value in s_lower_array[index]]
        s_upper[index][:] = [int(value) for value in s_upper_array[index]]

    return stats


def propagate_joint_consistency(
    n_lower: list[list[int]],
    n_lower_source: list[list[str]],
    n_upper: list[list[int]],
    n_upper_source: list[list[str]],
    s_lower: list[list[int]],
    s_lower_source: list[list[str]],
    s_upper: list[list[int]],
    s_upper_source: list[list[str]],
    scale: int,
) -> JointPropagationStats:
    stats = JointPropagationStats(
        n=PropagationStats(),
        s=SPropagationStats(),
        cross=CrossPropagationStats(),
    )
    max_passes = 20

    def totals() -> tuple[int, int, int, int]:
        return (
            sum(sum(row) for row in n_lower),
            sum(sum(row) for row in n_upper),
            sum(sum(row) for row in s_lower),
            sum(sum(row) for row in s_upper),
        )

    for _ in range(max_passes):
        stats.passes += 1
        before = totals()
        stats.n.add(
            propagate_consistency(
                n_lower, n_lower_source, n_upper, n_upper_source, scale
            )
        )
        stats.s.add(
            propagate_s_consistency(
                s_lower, s_lower_source, s_upper, s_upper_source
            )
        )
        stats.cross.add(
            propagate_cross_consistency(
                n_lower,
                n_lower_source,
                n_upper,
                n_upper_source,
                s_lower,
                s_lower_source,
                s_upper,
                s_upper_source,
                scale,
            )
        )
        if before == totals():
            break
    else:
        raise SystemExit("joint N_max/S_max propagation did not converge")

    return stats


def write_atlas(config: AtlasConfig) -> None:
    config.report_dir.mkdir(parents=True, exist_ok=True)
    config.s_report_dir.mkdir(parents=True, exist_ok=True)
    existing_rows = read_existing_atlas(config.atlas_path)
    existing_s_rows = read_existing_atlas(config.s_atlas_path)
    expected_rows = (config.max_index + 1) * (config.max_index + 1)
    if not existing_rows:
        raise SystemExit(
            f"{config.atlas_path} is missing or empty; run with "
            "scripts/update_atlas_bounds.py --direct-bounds to seed "
            "the N_max atlas"
        )
    if len(existing_rows) != expected_rows:
        raise SystemExit(
            f"{config.atlas_path} has {len(existing_rows)} rows; expected "
            f"{expected_rows}. Seed missing rows before pure propagation."
        )
    if len(existing_s_rows) != expected_rows:
        raise SystemExit(
            f"{config.s_atlas_path} has {len(existing_s_rows)} rows; expected "
            f"{expected_rows}. Seed missing rows before pure propagation."
        )
    size = config.max_index + 1
    lower = [[0] * size for _ in range(size)]
    upper = [[0] * size for _ in range(size)]
    lower_source = [[""] * size for _ in range(size)]
    upper_source = [[""] * size for _ in range(size)]
    s_lower = [[0] * size for _ in range(size)]
    s_upper = [[0] * size for _ in range(size)]
    s_lower_source = [[""] * size for _ in range(size)]
    s_upper_source = [[""] * size for _ in range(size)]

    unresolved_path = config.report_dir / "unresolved.csv"
    summary_path = config.report_dir / "summary.txt"
    s_unresolved_path = config.s_report_dir / "unresolved.csv"
    s_summary_path = config.s_report_dir / "summary.txt"

    total = 0
    resolved = 0
    contradictions: list[tuple[int, int, int, int]] = []
    s_total = 0
    s_resolved = 0
    s_contradictions: list[tuple[int, int, int, int]] = []
    gap_counter: Counter[int] = Counter()
    upper_counter: Counter[int] = Counter()
    lower_counter: Counter[int] = Counter()
    lower_source_counter: Counter[str] = Counter()
    upper_source_counter: Counter[str] = Counter()
    unresolved_rows: list[AtlasRow] = []
    merged_rows: list[AtlasRow] = []
    s_gap_counter: Counter[int] = Counter()
    s_upper_counter: Counter[int] = Counter()
    s_lower_counter: Counter[int] = Counter()
    s_lower_source_counter: Counter[str] = Counter()
    s_upper_source_counter: Counter[str] = Counter()
    s_unresolved_rows: list[AtlasRow] = []
    s_merged_rows: list[AtlasRow] = []

    for i in range(config.max_index + 1):
        for j in range(config.max_index + 1):
            row = existing_rows[(i, j)]
            lower[i][j] = row.lower
            upper[i][j] = row.upper
            lower_source[i][j] = row.lower_source
            upper_source[i][j] = row.upper_source

            s_row = existing_s_rows[(i, j)]
            s_lower[i][j] = s_row.lower
            s_upper[i][j] = s_row.upper
            s_lower_source[i][j] = s_row.lower_source
            s_upper_source[i][j] = s_row.upper_source

    propagation_stats = propagate_joint_consistency(
        lower,
        lower_source,
        upper,
        upper_source,
        s_lower,
        s_lower_source,
        s_upper,
        s_upper_source,
        config.scale,
    )

    lower_updates = 0
    upper_updates = 0
    s_lower_updates = 0
    s_upper_updates = 0
    for i in range(config.max_index + 1):
        for j in range(config.max_index + 1):
            existing = existing_rows.get((i, j))
            if existing is None or lower[i][j] > existing.lower:
                lower_updates += 1
            if existing is None or upper[i][j] < existing.upper:
                upper_updates += 1
            row = AtlasRow(
                a_index=i,
                b_index=j,
                lower=lower[i][j],
                upper=upper[i][j],
                lower_source=lower_source[i][j],
                upper_source=upper_source[i][j],
            )
            gap = row.gap()
            if gap < 0:
                contradictions.append((i, j, row.lower, row.upper))

            total += 1
            if gap == 0:
                resolved += 1
            else:
                unresolved_rows.append(row)
            gap_counter[gap] += 1
            upper_counter[row.upper] += 1
            lower_counter[row.lower] += 1
            lower_source_counter[row.lower_source] += 1
            upper_source_counter[row.upper_source] += 1
            merged_rows.append(row)

            existing_s = existing_s_rows.get((i, j))
            if existing_s is None or s_lower[i][j] > existing_s.lower:
                s_lower_updates += 1
            if existing_s is None or s_upper[i][j] < existing_s.upper:
                s_upper_updates += 1
            s_row = AtlasRow(
                a_index=i,
                b_index=j,
                lower=s_lower[i][j],
                upper=s_upper[i][j],
                lower_source=s_lower_source[i][j],
                upper_source=s_upper_source[i][j],
            )
            s_gap = s_row.gap()
            if s_gap < 0:
                s_contradictions.append((i, j, s_row.lower, s_row.upper))

            s_total += 1
            if s_gap == 0:
                s_resolved += 1
            else:
                s_unresolved_rows.append(s_row)
            s_gap_counter[s_gap] += 1
            s_upper_counter[s_row.upper] += 1
            s_lower_counter[s_row.lower] += 1
            s_lower_source_counter[s_row.lower_source] += 1
            s_upper_source_counter[s_row.upper_source] += 1
            s_merged_rows.append(s_row)

    merged_rows.sort(key=lambda row: row.key())
    write_rows(config.atlas_path, merged_rows, config.scale)
    s_merged_rows.sort(key=lambda row: row.key())
    write_rows(config.s_atlas_path, s_merged_rows, config.scale)

    unresolved_rows.sort(
        key=lambda row: (
            -row.gap(),
            row.upper,
            row.a_index + row.b_index,
            row.a_index,
            row.b_index,
        )
    )

    with unresolved_path.open("w", newline="") as unresolved_file:
        writer = csv.DictWriter(
            unresolved_file, fieldnames=FIELDNAMES, lineterminator="\n"
        )
        writer.writeheader()
        for row in unresolved_rows:
            writer.writerow(row_dict(row, config.scale))

    s_unresolved_rows.sort(
        key=lambda row: (
            -row.gap(),
            row.upper,
            row.a_index + row.b_index,
            row.a_index,
            row.b_index,
        )
    )

    with s_unresolved_path.open("w", newline="") as unresolved_file:
        writer = csv.DictWriter(
            unresolved_file, fieldnames=FIELDNAMES, lineterminator="\n"
        )
        writer.writeheader()
        for row in s_unresolved_rows:
            writer.writerow(row_dict(row, config.scale))

    max_gap = max(gap_counter) if gap_counter else 0
    s_max_gap = max(s_gap_counter) if s_gap_counter else 0
    with summary_path.open("w") as summary_file:
        summary_file.write("Square packing bounds atlas\n")
        summary_file.write("===========================\n\n")
        summary_file.write(f"grid: 0 <= a,b <= {decimal(config.max_index, config.scale)}\n")
        summary_file.write(f"scale: {config.scale} points per unit\n")
        summary_file.write(f"points: {total}\n")
        summary_file.write(f"atlas file: {config.atlas_path}\n")
        summary_file.write("mode: pure consistency propagation\n\n")

        summary_file.write(f"lower-bound updates this run: {lower_updates}\n")
        summary_file.write(f"upper-bound updates this run: {upper_updates}\n")
        summary_file.write(f"joint consistency propagation passes: {propagation_stats.passes}\n")
        summary_file.write(
            "N propagation lower updates: "
            f"{propagation_stats.n.total_lower()} "
            f"(symmetry {propagation_stats.n.symmetry_lower}, "
            f"monotone {propagation_stats.n.monotone_lower}, "
            f"subadditive {propagation_stats.n.subadditive_lower})\n"
        )
        summary_file.write(
            "N propagation upper updates: "
            f"{propagation_stats.n.total_upper()} "
            f"(symmetry {propagation_stats.n.symmetry_upper}, "
            f"monotone {propagation_stats.n.monotone_upper}, "
            f"subadditive {propagation_stats.n.subadditive_upper}, "
            f"top-strip {propagation_stats.n.top_strip_upper})\n"
        )
        summary_file.write(
            "cross propagation updates affecting N: "
            f"lower {propagation_stats.cross.n_from_s_lower}, "
            f"boundary lower {propagation_stats.cross.n_boundary_from_s_lower}, "
            f"upper from sqrt2 S margin "
            f"{propagation_stats.cross.n_from_s_sqrt2_upper}\n"
        )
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
                f"a={decimal(row.a_index, config.scale)}, "
                f"b={decimal(row.b_index, config.scale)}: "
                f"{row.lower} <= N_max <= {row.upper} "
                f"(gap {row.gap()}; lower {row.lower_source}; "
                f"upper {row.upper_source})\n"
            )

        if contradictions:
            summary_file.write("\ncontradictions:\n")
            for i, j, lo, hi in contradictions[:25]:
                summary_file.write(
                    f"  a={decimal(i, config.scale)}, b={decimal(j, config.scale)}: "
                    f"lower {lo} > upper {hi}\n"
                )

    with s_summary_path.open("w") as summary_file:
        summary_file.write("Contained square packing bounds atlas\n")
        summary_file.write("=====================================\n\n")
        summary_file.write(f"grid: 0 <= a,b <= {decimal(config.max_index, config.scale)}\n")
        summary_file.write(f"scale: {config.scale} points per unit\n")
        summary_file.write(f"points: {s_total}\n")
        summary_file.write(f"S atlas file: {config.s_atlas_path}\n")
        summary_file.write(f"N atlas file: {config.atlas_path}\n")
        summary_file.write("mode: pure consistency propagation\n\n")

        summary_file.write(f"lower-bound updates this run: {s_lower_updates}\n")
        summary_file.write(f"upper-bound updates this run: {s_upper_updates}\n")
        summary_file.write(f"joint consistency propagation passes: {propagation_stats.passes}\n")
        summary_file.write(
            "S propagation lower updates: "
            f"{propagation_stats.s.total_lower()} "
            f"(symmetry {propagation_stats.s.symmetry_lower}, "
            f"monotone {propagation_stats.s.monotone_lower}, "
            f"superadditive {propagation_stats.s.superadditive_lower})\n"
        )
        summary_file.write(
            "S propagation upper updates: "
            f"{propagation_stats.s.total_upper()} "
            f"(symmetry {propagation_stats.s.symmetry_upper}, "
            f"monotone {propagation_stats.s.monotone_upper}, "
            f"superadditive {propagation_stats.s.superadditive_upper})\n"
        )
        summary_file.write(
            "cross propagation updates affecting S: "
            f"lower from sqrt2 margin {propagation_stats.cross.s_from_n_lower}, "
            f"upper from unit margin {propagation_stats.cross.s_from_n_upper}, "
            f"upper from N >= S {propagation_stats.cross.s_from_same_n_upper}\n"
        )
        summary_file.write(f"resolved points: {s_resolved}\n")
        summary_file.write(f"unresolved points: {s_total - s_resolved}\n")
        summary_file.write(f"max gap: {s_max_gap}\n")
        summary_file.write(f"contradictions: {len(s_contradictions)}\n\n")

        summary_file.write("gap distribution:\n")
        for gap, count in sorted(s_gap_counter.items()):
            summary_file.write(f"  {gap}: {count}\n")

        summary_file.write("\nlower bound values:\n")
        for value, count in sorted(s_lower_counter.items()):
            summary_file.write(f"  {value}: {count}\n")

        summary_file.write("\nupper bound values:\n")
        for value, count in sorted(s_upper_counter.items()):
            summary_file.write(f"  {value}: {count}\n")

        summary_file.write("\nlower bound sources:\n")
        for source, count in s_lower_source_counter.most_common():
            summary_file.write(f"  {source}: {count}\n")

        summary_file.write("\nupper bound sources:\n")
        for source, count in s_upper_source_counter.most_common():
            summary_file.write(f"  {source}: {count}\n")

        summary_file.write("\nlargest unresolved examples:\n")
        for row in s_unresolved_rows[:25]:
            summary_file.write(
                "  "
                f"a={decimal(row.a_index, config.scale)}, "
                f"b={decimal(row.b_index, config.scale)}: "
                f"{row.lower} <= S_max <= {row.upper} "
                f"(gap {row.gap()}; lower {row.lower_source}; "
                f"upper {row.upper_source})\n"
            )

        if s_contradictions:
            summary_file.write("\ncontradictions:\n")
            for i, j, lo, hi in s_contradictions[:25]:
                summary_file.write(
                    f"  a={decimal(i, config.scale)}, b={decimal(j, config.scale)}: "
                    f"lower {lo} > upper {hi}\n"
                )

    if contradictions or s_contradictions:
        raise SystemExit(
            f"found {len(contradictions)} N contradictions and "
            f"{len(s_contradictions)} S contradictions; see {summary_path} "
            f"and {s_summary_path}"
        )

    print(f"Updated {config.atlas_path}")
    print(f"Updated {config.s_atlas_path}")
    print(f"Wrote {unresolved_path}")
    print(f"Wrote {summary_path}")
    print(f"Wrote {s_unresolved_path}")
    print(f"Wrote {s_summary_path}")
    print(f"Resolved {resolved}/{total} grid points; max gap {max_gap}.")
    print(f"Resolved {s_resolved}/{s_total} S grid points; max gap {s_max_gap}.")


def parse_args() -> AtlasConfig:
    parser = argparse.ArgumentParser()
    parser.add_argument("--atlas-path", type=Path, default=Path("atlas/bounds.csv"))
    parser.add_argument("--s-atlas-path", type=Path, default=Path("atlas/s_bounds.csv"))
    parser.add_argument("--report-dir", type=Path, default=Path("build/atlas"))
    parser.add_argument("--s-report-dir", type=Path, default=Path("build/s_atlas"))
    parser.add_argument(
        "--out-dir",
        type=Path,
        help="deprecated alias for --report-dir",
    )
    parser.add_argument("--scale", type=int, default=100)
    parser.add_argument("--max-index", type=int, default=500)
    args = parser.parse_args()
    report_dir = args.out_dir if args.out_dir is not None else args.report_dir

    if args.scale <= 0:
        raise SystemExit("--scale must be positive")
    if args.max_index < 0:
        raise SystemExit("--max-index must be nonnegative")

    return AtlasConfig(
        scale=args.scale,
        max_index=args.max_index,
        atlas_path=args.atlas_path,
        s_atlas_path=args.s_atlas_path,
        report_dir=report_dir,
        s_report_dir=args.s_report_dir,
    )


if __name__ == "__main__":
    write_atlas(parse_args())
