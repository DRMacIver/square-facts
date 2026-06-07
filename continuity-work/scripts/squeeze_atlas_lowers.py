#!/usr/bin/env python3
"""One-off atlas lower-bound updater from squeezed current placements.

This is deliberately not part of routine atlas closure.  It reads the persisted
``N_max`` atlas, reconstructs known placements for cells where it can, records
their actual grid spans, and proposes stronger lower rows for any smaller
neighbouring cells reached by those spans.  Newly improved cells are tracked in
a dirty queue so dependent formula rows are revisited until the queue reaches a
fixed point.

By default the script writes a candidate CSV under ``build/continuity-work``.
Use ``--in-place`` only when you intentionally want to update
``atlas/bounds.csv``; run ``make atlas`` afterwards to close the result under
the ordinary consistency rules.
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
import math
import re
import subprocess
import sys
from collections import defaultdict, deque
from collections.abc import Iterable
from dataclasses import dataclass
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parents[1]
for path in (REPO_ROOT / "scripts", SCRIPT_DIR):
    path_text = str(path)
    if path_text not in sys.path:
        sys.path.insert(0, path_text)

from bounds_atlas import AtlasRow, merge_row, read_existing_atlas, write_rows
from cell_squeeze_common import (
    AtlasCell,
    AtlasData,
    WitnessRecord,
    center_span,
    infer_scale,
    make_virtual_record,
)
from cell_squeeze_formulas import formula_record_for_cell
from check_cell_squeezable import (
    load_certificates,
    load_witnesses,
    oriented_indices,
    orientation_for_cell,
    source_certificate_name,
)


DEFAULT_OUTPUT = Path("build/continuity-work/squeezed-bounds.csv")
DEFAULT_UPDATES_CSV = Path("build/continuity-work/squeeze-updates.csv")
DEFAULT_TIGHTEN_DIR = Path("build/continuity-work/squeeze-atlas-tighten")


@dataclass(frozen=True)
class UpdateRecord:
    source_key: tuple[int, int]
    target_key: tuple[int, int]
    count: int
    old_lower: int
    source: str
    record_label: str
    orientation: str


def row_to_cell(row: AtlasRow, scale: int, path: Path) -> AtlasCell:
    return AtlasCell(
        a_index=row.a_index,
        b_index=row.b_index,
        a=row.a_index / scale,
        b=row.b_index / scale,
        lower=row.lower,
        upper=row.upper,
        lower_source=row.lower_source,
        upper_source=row.upper_source,
    )


def make_cell_atlas(
    rows: dict[tuple[int, int], AtlasRow], scale: int, path: Path
) -> AtlasData:
    return AtlasData(
        path=path,
        scale=scale,
        cells={key: row_to_cell(row, scale, path) for key, row in rows.items()},
    )


def update_cell_view(
    atlas: AtlasData, key: tuple[int, int], row: AtlasRow, scale: int
) -> None:
    atlas.cells[key] = row_to_cell(row, scale, atlas.path)


def parse_source_dependencies(cell: AtlasCell, scale: int) -> list[tuple[int, int]]:
    source = cell.lower_source
    deps: list[tuple[int, int]] = []

    match = re.fullmatch(r"symmetry:(\d+),(\d+)", source)
    if match is not None:
        deps.append((int(match.group(1)), int(match.group(2))))
        return deps

    match = re.fullmatch(r"n_boundary_stack_([xy]):rows=(\d+),clearance=(\d+)", source)
    if match is not None:
        axis = match.group(1)
        rows = int(match.group(2))
        clearance = int(match.group(3))
        margin = rows * scale + clearance
        if axis == "y":
            deps.append((cell.a_index, cell.b_index - margin))
        else:
            deps.append((cell.a_index - margin, cell.b_index))
        return [dep for dep in deps if dep[0] >= 0 and dep[1] >= 0]

    match = re.fullmatch(r"subadditive_([xy])_lower:\*-(\d+)", source)
    if match is not None:
        axis = match.group(1)
        split = int(match.group(2))
        if axis == "y":
            deps.append((cell.a_index, cell.b_index + split))
        else:
            deps.append((cell.a_index + split, cell.b_index))
        return deps

    match = re.fullmatch(r"squeezed_lower:(\d+),(\d+):.*", source)
    if match is not None:
        deps.append((int(match.group(1)), int(match.group(2))))

    return deps


def build_dependents(atlas: AtlasData) -> dict[tuple[int, int], set[tuple[int, int]]]:
    dependents: dict[tuple[int, int], set[tuple[int, int]]] = defaultdict(set)
    for key, cell in atlas.cells.items():
        for dep in parse_source_dependencies(cell, atlas.scale):
            if dep in atlas.cells:
                dependents[dep].add(key)
    return dependents


def source_grid_filter(
    keys: Iterable[tuple[int, int]], args: argparse.Namespace
) -> list[tuple[int, int]]:
    result = []
    for a_index, b_index in keys:
        if args.a_min is not None and a_index < args.a_min:
            continue
        if args.a_max is not None and a_index > args.a_max:
            continue
        if args.b_min is not None and b_index < args.b_min:
            continue
        if args.b_max is not None and b_index > args.b_max:
            continue
        result.append((a_index, b_index))
    return sorted(result)


def oriented_record(
    record: WitnessRecord,
    orientation: str,
    scale: int,
    source: str,
) -> WitnessRecord | None:
    centers = [
        (
            float(record.raw_squares[index]["x"]),
            float(record.raw_squares[index]["y"]),
            float(record.raw_squares[index]["theta"]),
        )
        for index in record.square_indices
    ]
    if orientation == "swapped":
        centers = [(y, x, 1.5707963267948966 - theta) for x, y, theta in centers]
    return make_virtual_record(
        f"{record.label}#{orientation}",
        source,
        centers,
        scale,
        count=record.n,
        lp_supported=record.lp_supported,
    )


def witness_json(record: WitnessRecord, cell: AtlasCell, source: str) -> dict[str, object]:
    squares = [
        {
            "x": float(record.raw_squares[index]["x"]),
            "y": float(record.raw_squares[index]["y"]),
            "theta": float(record.raw_squares[index]["theta"]),
        }
        for index in record.square_indices
    ]
    return {
        "a": cell.a,
        "b": cell.b,
        "n": len(squares),
        "valid": True,
        "source": source,
        "squares": squares,
    }


def load_witness_record(path: Path, source: str, scale: int) -> WitnessRecord | None:
    if not path.exists():
        return None
    raw = json.loads(path.read_text())
    squares = raw.get("squares", [])
    if not squares:
        return None
    span_width, span_height = center_span(squares)
    return WitnessRecord(
        label=str(path),
        path=path,
        n=int(raw["n"]),
        declared_a=float(raw["a"]),
        declared_b=float(raw["b"]),
        span_width=span_width,
        span_height=span_height,
        width_index=math.ceil(span_width * scale - 1.0e-9),
        height_index=math.ceil(span_height * scale - 1.0e-9),
        source=source,
        valid=bool(raw.get("valid", False)),
        square_indices=tuple(range(len(squares))),
        raw_squares=tuple(squares),
        lp_supported=True,
        certificate=None,
    )


def tighten_record_for_cell(
    args: argparse.Namespace,
    cell: AtlasCell,
    record: WitnessRecord,
    scale: int,
) -> WitnessRecord | None:
    if not record.lp_supported:
        return None
    orientation = orientation_for_cell(record, cell.a_index, cell.b_index)
    if orientation is None:
        return None
    oriented = oriented_record(
        record,
        orientation,
        scale,
        f"tighten_input:{record.source}",
    )
    if oriented is None:
        return None

    width_index, height_index = oriented_indices(oriented, "direct")
    digest = hashlib.sha1(record.label.encode("utf-8")).hexdigest()[:10]
    stem = (
        f"a{cell.a_index}-b{cell.b_index}-n{record.n}-"
        f"w{width_index}-h{height_index}-{digest}"
    )
    input_path = args.tighten_dir / f"{stem}-input.json"
    output_path = args.tighten_dir / f"{stem}-tightened.json"
    input_path.parent.mkdir(parents=True, exist_ok=True)
    input_path.write_text(
        json.dumps(
            witness_json(
                oriented,
                cell,
                f"squeeze_atlas_tighten:{cell.a_index},{cell.b_index}:{record.source}",
            ),
            indent=2,
            sort_keys=True,
        )
        + "\n"
    )
    command = [
        str(args.tightener),
        str(input_path),
        "--objective",
        "width",
        "--max-b",
        f"{cell.b:.17g}",
        "--seconds",
        f"{args.tighten_seconds:.17g}",
        "--seed",
        str(args.tighten_seed + cell.a_index * 1009 + cell.b_index),
        "--scale",
        str(args.tighten_scale),
        "--out",
        str(output_path),
    ]
    if args.require_tighten_improvement:
        command.append("--require-improvement")
    completed = subprocess.run(
        command,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        check=False,
    )
    if completed.returncode != 0:
        return None
    tightened = load_witness_record(
        output_path,
        f"tightened_lower:{cell.a_index},{cell.b_index}:{record.source}",
        scale,
    )
    if tightened is None or not tightened.valid:
        return None
    if tightened.width_index >= oriented.width_index:
        return None
    return tightened


def candidate_records(
    cell: AtlasCell,
    atlas: AtlasData,
    extra_records: dict[tuple[int, int], WitnessRecord],
    witnesses_by_certificate: dict[str, WitnessRecord],
) -> list[WitnessRecord]:
    records: list[WitnessRecord] = []
    key = (cell.a_index, cell.b_index)
    if key in extra_records:
        records.append(extra_records[key])
    else:
        try:
            formula_record = formula_record_for_cell(
                cell, atlas, extra_records=extra_records
            )
        except SystemExit:
            formula_record = None
        if formula_record is not None:
            records.append(formula_record)

    certificate_name = source_certificate_name(cell.lower_source)
    if certificate_name is not None:
        witness = witnesses_by_certificate.get(certificate_name)
        if (
            witness is not None
            and witness.valid
            and witness.n == cell.lower
            and witness.fits_either(cell.a_index, cell.b_index)
        ):
            records.append(witness)

    return records


def target_candidates(record: WitnessRecord) -> Iterable[tuple[str, tuple[int, int]]]:
    yield "direct", (record.width_index, record.height_index)
    if record.width_index != record.height_index:
        yield "swapped", (record.height_index, record.width_index)


def enqueue_dirty(
    queue: deque[tuple[int, int]],
    queued: set[tuple[int, int]],
    key: tuple[int, int],
    rows: dict[tuple[int, int], AtlasRow],
) -> None:
    if key not in rows or key in queued:
        return
    queued.add(key)
    queue.append(key)


def dirty_neighbours(key: tuple[int, int]) -> Iterable[tuple[int, int]]:
    a_index, b_index = key
    yield key
    yield (b_index, a_index)
    yield (a_index + 1, b_index)
    yield (a_index, b_index + 1)
    yield (a_index + 1, b_index + 1)


def apply_update(
    *,
    rows: dict[tuple[int, int], AtlasRow],
    atlas: AtlasData,
    dependents: dict[tuple[int, int], set[tuple[int, int]]],
    extra_records: dict[tuple[int, int], WitnessRecord],
    queue: deque[tuple[int, int]],
    queued: set[tuple[int, int]],
    source_key: tuple[int, int],
    target_key: tuple[int, int],
    record: WitnessRecord,
    orientation: str,
    scale: int,
    updates: list[UpdateRecord],
) -> bool:
    existing = rows.get(target_key)
    if existing is None or record.n <= existing.lower:
        return False

    source = f"squeezed_lower:{source_key[0]},{source_key[1]}:{record.source}"
    oriented = oriented_record(record, orientation, scale, source)
    if oriented is None:
        return False
    if oriented.width_index != target_key[0] or oriented.height_index != target_key[1]:
        return False

    candidate = AtlasRow(
        a_index=target_key[0],
        b_index=target_key[1],
        lower=record.n,
        upper=existing.upper,
        lower_source=source,
        upper_source=existing.upper_source,
    )
    merged, lower_updated, _ = merge_row(existing, candidate)
    if not lower_updated:
        return False

    rows[target_key] = merged
    update_cell_view(atlas, target_key, merged, scale)
    extra_records[target_key] = oriented
    dependents[source_key].add(target_key)
    updates.append(
        UpdateRecord(
            source_key=source_key,
            target_key=target_key,
            count=record.n,
            old_lower=existing.lower,
            source=source,
            record_label=record.label,
            orientation=orientation,
        )
    )

    for dirty in dirty_neighbours(target_key):
        enqueue_dirty(queue, queued, dirty, rows)
    for dirty in dependents.get(target_key, ()):
        enqueue_dirty(queue, queued, dirty, rows)
    return True


def write_updates(path: Path, updates: list[UpdateRecord]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", newline="") as stream:
        writer = csv.DictWriter(
            stream,
            fieldnames=[
                "source_a_index",
                "source_b_index",
                "target_a_index",
                "target_b_index",
                "old_lower",
                "new_lower",
                "orientation",
                "record",
                "source",
            ],
            lineterminator="\n",
        )
        writer.writeheader()
        for update in updates:
            writer.writerow(
                {
                    "source_a_index": update.source_key[0],
                    "source_b_index": update.source_key[1],
                    "target_a_index": update.target_key[0],
                    "target_b_index": update.target_key[1],
                    "old_lower": update.old_lower,
                    "new_lower": update.count,
                    "orientation": update.orientation,
                    "record": update.record_label,
                    "source": update.source,
                }
            )


def parser() -> argparse.ArgumentParser:
    argument_parser = argparse.ArgumentParser(description=__doc__)
    argument_parser.add_argument("--atlas-path", type=Path, default=Path("atlas/bounds.csv"))
    argument_parser.add_argument("--output", type=Path, default=DEFAULT_OUTPUT)
    argument_parser.add_argument("--updates-csv", type=Path, default=DEFAULT_UPDATES_CSV)
    argument_parser.add_argument("--witness-dir", type=Path, default=Path("witnesses/candidates"))
    argument_parser.add_argument(
        "--certificate-dir", type=Path, default=Path("witnesses/certificates")
    )
    argument_parser.add_argument("--a-min", type=int)
    argument_parser.add_argument("--a-max", type=int)
    argument_parser.add_argument("--b-min", type=int)
    argument_parser.add_argument("--b-max", type=int)
    argument_parser.add_argument("--max-updates", type=int)
    argument_parser.add_argument("--max-processed", type=int)
    argument_parser.add_argument(
        "--no-witnesses",
        action="store_true",
        help="use formula-source reconstruction only, not committed witnesses",
    )
    argument_parser.add_argument(
        "--tighten",
        action="store_true",
        help="run the local tighten-packing binary on reconstructible placements",
    )
    argument_parser.add_argument(
        "--tightener",
        type=Path,
        default=Path("target/release/tighten-packing"),
    )
    argument_parser.add_argument("--tighten-dir", type=Path, default=DEFAULT_TIGHTEN_DIR)
    argument_parser.add_argument("--tighten-seconds", type=float, default=1.0)
    argument_parser.add_argument("--tighten-scale", type=int, default=1_000_000)
    argument_parser.add_argument("--tighten-seed", type=int, default=20260608)
    argument_parser.add_argument("--max-tighten", type=int)
    argument_parser.add_argument("--require-tighten-improvement", action="store_true")
    argument_parser.add_argument(
        "--in-place",
        action="store_true",
        help="write updates back to --atlas-path instead of the default build output",
    )
    return argument_parser


def main() -> None:
    args = parser().parse_args()
    scale = infer_scale(args.atlas_path)
    rows = read_existing_atlas(args.atlas_path)
    atlas = make_cell_atlas(rows, scale, args.atlas_path)
    dependents = build_dependents(atlas)
    extra_records: dict[tuple[int, int], WitnessRecord] = {}

    witnesses_by_certificate: dict[str, WitnessRecord] = {}
    if not args.no_witnesses:
        certificates = load_certificates(args.certificate_dir)
        for witness in load_witnesses(args.witness_dir, certificates, scale):
            if witness.certificate is None:
                continue
            witnesses_by_certificate[witness.certificate.path.name] = witness

    initial = source_grid_filter(rows.keys(), args)
    queue: deque[tuple[int, int]] = deque(initial)
    queued = set(initial)
    updates: list[UpdateRecord] = []
    processed = 0
    tighten_attempts = 0
    tightened_cache: dict[tuple[tuple[int, int], str], WitnessRecord | None] = {}

    while queue:
        key = queue.popleft()
        queued.discard(key)
        row = rows.get(key)
        if row is None or row.lower <= 0:
            continue
        if args.max_processed is not None and processed >= args.max_processed:
            break
        processed += 1
        cell = atlas.cell(*key)
        records = candidate_records(
            cell, atlas, extra_records, witnesses_by_certificate
        )
        if args.tighten:
            for record in list(records):
                cache_key = (key, record.label)
                if cache_key in tightened_cache:
                    tightened = tightened_cache[cache_key]
                elif (
                    args.max_tighten is not None
                    and tighten_attempts >= args.max_tighten
                ):
                    tightened = None
                else:
                    tighten_attempts += 1
                    tightened = tighten_record_for_cell(args, cell, record, scale)
                    tightened_cache[cache_key] = tightened
                if tightened is not None:
                    records.append(tightened)

        for record in records:
            if not record.valid or record.n < cell.lower:
                continue
            for orientation, target_key in target_candidates(record):
                apply_update(
                    rows=rows,
                    atlas=atlas,
                    dependents=dependents,
                    extra_records=extra_records,
                    queue=queue,
                    queued=queued,
                    source_key=key,
                    target_key=target_key,
                    record=record,
                    orientation=orientation,
                    scale=scale,
                    updates=updates,
                )
                if args.max_updates is not None and len(updates) >= args.max_updates:
                    queue.clear()
                    break
            if args.max_updates is not None and len(updates) >= args.max_updates:
                break

    output = args.atlas_path if args.in_place else args.output
    write_rows(output, sorted(rows.values(), key=lambda row: row.key()), scale)
    write_updates(args.updates_csv, updates)
    print(
        f"processed={processed} updates={len(updates)} "
        f"tighten_attempts={tighten_attempts} "
        f"output={output} updates_csv={args.updates_csv}"
    )
    if updates and not args.in_place:
        print("candidate atlas written under build; use --in-place to update atlas/bounds.csv")


if __name__ == "__main__":
    main()
