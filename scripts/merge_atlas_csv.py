#!/usr/bin/env python3
"""Merge persisted atlas CSV rows by keeping the strongest known bounds.

This script is intended for Git's custom merge-driver interface:

    python3 scripts/merge_atlas_csv.py %O %A %B

It may also be run on an already-conflicted atlas path:

    python3 scripts/merge_atlas_csv.py atlas/s_bounds.csv

The script only combines bounds already present in the three merge inputs.  It
does not import witnesses, run searches, recompute formulas, or perform atlas
consistency propagation.
"""

from __future__ import annotations

import csv
import subprocess
import sys
from io import StringIO
from pathlib import Path
from typing import TextIO


Row = dict[str, str]
Key = tuple[int, int]

REQUIRED_FIELDS = [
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


def read_csv(stream: TextIO, label: str) -> tuple[list[str], dict[Key, Row]]:
    reader = csv.DictReader(stream)
    if reader.fieldnames is None:
        raise ValueError(f"{label} has no CSV header")
    missing = [field for field in REQUIRED_FIELDS if field not in reader.fieldnames]
    if missing:
        raise ValueError(f"{label} is missing required fields: {', '.join(missing)}")

    rows: dict[Key, Row] = {}
    for line_number, row in enumerate(reader, start=2):
        try:
            key = (int(row["a_index"]), int(row["b_index"]))
            lower = int(row["lower"])
            upper = int(row["upper"])
            gap = int(row["gap"])
        except ValueError as exc:
            raise ValueError(f"{label}:{line_number}: non-integer atlas field") from exc
        if key in rows:
            raise ValueError(f"{label}:{line_number}: duplicate atlas key {key}")
        if lower > upper:
            raise ValueError(f"{label}:{line_number}: lower {lower} exceeds upper {upper}")
        if gap != upper - lower:
            raise ValueError(
                f"{label}:{line_number}: gap {gap} does not equal upper-lower"
            )
        rows[key] = row
    return reader.fieldnames, rows


def read_path(path: str) -> tuple[list[str], dict[Key, Row]]:
    with open(path, newline="") as handle:
        return read_csv(handle, path)


def read_stage(stage: int, path: str) -> tuple[list[str], dict[Key, Row]]:
    text = subprocess.check_output(["git", "show", f":{stage}:{path}"], text=True)
    return read_csv(StringIO(text), f":{stage}:{path}")


def chosen_source(
    field: str,
    value: int,
    ancestor: Row | None,
    current: Row | None,
    other: Row | None,
) -> str:
    source_field = f"{field}_source"
    for row in (other, current, ancestor):
        if row is not None and int(row[field]) == value:
            return row[source_field]
    raise ValueError(f"no source found for {field}={value}")


def merge_row(ancestor: Row | None, current: Row | None, other: Row | None) -> Row:
    candidates = [row for row in (ancestor, current, other) if row is not None]
    if not candidates:
        raise ValueError("cannot merge an empty atlas key")

    lower = max(int(row["lower"]) for row in candidates)
    upper = min(int(row["upper"]) for row in candidates)
    template = other or current or ancestor
    assert template is not None
    key = (template["a_index"], template["b_index"])
    if lower > upper:
        raise ValueError(f"merged bounds are inconsistent at {key}: {lower} > {upper}")

    result = dict(template)
    result["lower"] = str(lower)
    result["upper"] = str(upper)
    result["gap"] = str(upper - lower)
    result["lower_source"] = chosen_source("lower", lower, ancestor, current, other)
    result["upper_source"] = chosen_source("upper", upper, ancestor, current, other)
    return result


def merge_tables(
    header: list[str],
    ancestor: dict[Key, Row],
    current: dict[Key, Row],
    other: dict[Key, Row],
) -> str:
    output = StringIO()
    writer = csv.DictWriter(output, fieldnames=header, lineterminator="\n")
    writer.writeheader()
    for key in sorted(set(ancestor) | set(current) | set(other)):
        writer.writerow(merge_row(ancestor.get(key), current.get(key), other.get(key)))
    return output.getvalue()


def run_driver(ancestor_path: str, current_path: str, other_path: str) -> None:
    ancestor_header, ancestor = read_path(ancestor_path)
    current_header, current = read_path(current_path)
    other_header, other = read_path(other_path)
    if current_header != ancestor_header or other_header != ancestor_header:
        raise ValueError("atlas CSV headers differ across merge inputs")
    Path(current_path).write_text(merge_tables(ancestor_header, ancestor, current, other))


def run_staged(path: str) -> None:
    ancestor_header, ancestor = read_stage(1, path)
    current_header, current = read_stage(2, path)
    other_header, other = read_stage(3, path)
    if current_header != ancestor_header or other_header != ancestor_header:
        raise ValueError("atlas CSV headers differ across merge stages")
    Path(path).write_text(merge_tables(ancestor_header, ancestor, current, other))


def main(argv: list[str]) -> int:
    try:
        if len(argv) == 2:
            run_staged(argv[1])
        elif len(argv) == 4:
            run_driver(argv[1], argv[2], argv[3])
        else:
            print(
                "usage: merge_atlas_csv.py PATH | ANCESTOR CURRENT OTHER",
                file=sys.stderr,
            )
            return 2
    except (OSError, subprocess.CalledProcessError, ValueError) as exc:
        print(f"merge_atlas_csv.py: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
