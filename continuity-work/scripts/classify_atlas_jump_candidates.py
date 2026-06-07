#!/usr/bin/env python3
"""Classify empirical atlas threshold-jump candidates.

This is a read-only batch wrapper around ``atlas_empirical_threshold_jumps.py``
and ``check_cell_squeezable.py``.  It computes the current empirical lower-bound
threshold jumps, runs the cell-squeeze checker logic in process, and writes one
classification per candidate:

* ``squeezable-fast``: a committed/virtual packing has strict width slack or
  passes the existing first-order squeeze diagnostic;
* ``squeezable-committed-left-fit``: a same-count committed witness already
  fits strictly to the left at the same height;
* ``squeezable-tilted-boundary``: a recursive integer-width boundary stack has
  the explicit tilted-boundary squeeze from
  ``construct_boundary_stack_squeezes.py``;
* ``needs-concrete-placement``: the atlas source was instantiated only as a
  span-level formula, so a concrete placement or family derivative is still
  needed before local squeezability has really been tested.  This is a fallback
  state for unsupported future sources, not an expected current large-jump
  classification;
* ``needs-witness-search``: no committed witness or supported formula was found;
* ``plausible-unsqueezable-target``: a concrete LP-supported placement was
  found but this fast checker did not find squeeze evidence.

The script writes optional derived CSV reports under ``build/``.  It does not
update atlas inputs, import bounds, run closure, certify witnesses, or run
packing search.
"""

from __future__ import annotations

import argparse
import csv
import re
from collections import Counter
from pathlib import Path

from atlas_empirical_threshold_jumps import find_candidates
from atlas_empirical_threshold_jumps import read_atlas as read_jump_atlas
from cell_squeeze_common import read_atlas as read_cell_atlas
from cell_squeeze_formulas import formula_record_for_cell
from check_cell_squeezable import (
    classification_label,
    left_fit_witnesses,
    load_certificates,
    load_witnesses,
    lp_diagnostic,
    select_witness,
    squeezed_descendants,
    squeeze_status_is_positive,
    subset_records_for_cell,
)
from construct_boundary_stack_squeezes import Candidate as TiltCandidate
from construct_boundary_stack_squeezes import minimum_margin
from construct_boundary_stack_squeezes import span
from construct_boundary_stack_squeezes import tilted_squeeze


def source_label(source: str, width: int) -> str:
    if len(source) <= width:
        return source
    if width <= 3:
        return source[:width]
    return source[: width - 3] + "..."


def tilted_boundary_squeeze(
    source: str,
    cell,
    cell_atlas,
    *,
    theta: float,
    margin_tolerance: float,
) -> tuple[bool, float, float]:
    match = re.fullmatch(r"n_boundary_stack_y:rows=(\d+),clearance=(\d+)", source)
    if match is None:
        return False, 0.0, 0.0
    record = formula_record_for_cell(cell, cell_atlas)
    if record is None:
        return False, 0.0, 0.0
    candidate = TiltCandidate(
        rank=0,
        k=cell.lower,
        a_index=cell.a_index,
        b_index=cell.b_index,
        rows=int(match.group(1)),
        source=source,
    )
    squares = tilted_squeeze(cell, record, candidate, theta)
    width, height = span(squares)
    margin, _ = minimum_margin(squares)
    ok = (
        width < cell.a
        and height <= cell.b + margin_tolerance
        and margin >= -margin_tolerance
    )
    return ok, cell.a - width, margin


def classify_candidate(
    candidate,
    cell_atlas,
    full_witnesses,
    args: argparse.Namespace,
) -> dict[str, object]:
    cell = cell_atlas.cell(candidate.right.a_index, candidate.right.b_index)
    subset_witnesses = subset_records_for_cell(full_witnesses, cell, cell_atlas.scale)
    formula_witness = formula_record_for_cell(cell, cell_atlas)
    formula_witnesses = [] if formula_witness is None else [formula_witness]
    witnesses = full_witnesses + subset_witnesses + formula_witnesses

    selected = select_witness(witnesses, cell)
    descendants = []
    lp_status = "skipped"
    lp_positive: bool | None = None
    selected_label = ""
    selected_span = ""
    selected_grid = ""
    lp_supported = ""

    if selected is not None:
        selected_label = selected.witness.label
        selected_span = f"{selected.witness.span_width:.6g}x{selected.witness.span_height:.6g}"
        selected_grid = f"{selected.witness.width_index}x{selected.witness.height_index}"
        lp_supported = str(selected.witness.lp_supported).lower()
        descendants = squeezed_descendants(
            selected.witness,
            witnesses,
            min_width_delta_steps=args.min_width_delta_steps,
            height_slack_steps=args.height_slack_steps,
        )
        if not args.no_lp:
            status, contacts, checked, error = lp_diagnostic(selected, cell, args)
            lp_status = status if not error else f"{status}:{error}"
            if contacts or checked:
                lp_status = f"{lp_status} contacts={contacts} choices={checked}"
            lp_positive = squeeze_status_is_positive(status)

    left_fits = left_fit_witnesses(
        witnesses, cell, cell.lower, strict_left_of_cell=True
    )
    classification = classification_label(selected, descendants, left_fits, lp_positive)
    tilted_ok, tilted_width_delta, tilted_min_margin = tilted_boundary_squeeze(
        candidate.right.lower_source,
        cell,
        cell_atlas,
        theta=args.tilted_boundary_theta,
        margin_tolerance=args.tilted_boundary_margin_tolerance,
    )
    if classification == "plausible-unsqueezable-target" and tilted_ok:
        classification = "squeezable-tilted-boundary"
    return {
        "k": candidate.k,
        "a_left": f"{candidate.left.a:.2f}",
        "a_right": f"{candidate.right.a:.2f}",
        "t_left": f"{candidate.left.b:.2f}",
        "t_right": f"{candidate.right.b:.2f}",
        "drop": f"{candidate.drop:.2f}",
        "source": candidate.right.lower_source,
        "classification": classification,
        "selected": selected_label,
        "selected_span": selected_span,
        "selected_grid": selected_grid,
        "lp_supported": lp_supported,
        "lp_status": lp_status,
        "left_fits": len(left_fits),
        "descendants": len(descendants),
        "virtual_subsets": len(subset_witnesses),
        "formula_witnesses": len(formula_witnesses),
        "tilted_width_delta": f"{tilted_width_delta:.12g}" if tilted_ok else "",
        "tilted_min_margin": f"{tilted_min_margin:.12g}" if tilted_ok else "",
    }


def write_csv(path: Path, rows: list[dict[str, object]]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    fieldnames = [
        "rank",
        "k",
        "a_left",
        "a_right",
        "t_left",
        "t_right",
        "drop",
        "source",
        "classification",
        "selected",
        "selected_span",
        "selected_grid",
        "lp_supported",
        "lp_status",
        "left_fits",
        "descendants",
        "virtual_subsets",
        "formula_witnesses",
        "tilted_width_delta",
        "tilted_min_margin",
    ]
    with path.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=fieldnames)
        writer.writeheader()
        for rank, row in enumerate(rows, start=1):
            writer.writerow({"rank": rank, **row})


def print_table(rows: list[dict[str, object]], limit: int, source_width: int) -> None:
    headers = ["rank", "k", "a", "T", "drop", "classification", "source"]
    widths = [5, 4, 6, 6, 6, 31, source_width]
    print(" ".join(header.rjust(width) for header, width in zip(headers, widths)))
    print(" ".join("-" * width for width in widths))
    for rank, row in enumerate(rows[:limit], start=1):
        fields = [
            str(rank),
            str(row["k"]),
            str(row["a_right"]),
            str(row["t_right"]),
            str(row["drop"]),
            str(row["classification"]),
            source_label(str(row["source"]), source_width),
        ]
        print(" ".join(field.rjust(width) for field, width in zip(fields, widths)))


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--atlas-path", type=Path, default=Path("atlas/bounds.csv"))
    parser.add_argument("--witness-dir", type=Path, default=Path("witnesses/candidates"))
    parser.add_argument(
        "--certificate-dir", type=Path, default=Path("witnesses/certificates")
    )
    parser.add_argument("--k-min", type=int, default=2)
    parser.add_argument("--k-max", type=int)
    parser.add_argument("--a-min", type=float)
    parser.add_argument("--a-max", type=float)
    parser.add_argument("--height-min", type=float)
    parser.add_argument("--height-max", type=float)
    parser.add_argument("--min-drop", type=float, default=0.10)
    parser.add_argument("--lookback-steps", type=int, default=1)
    parser.add_argument(
        "--exclude-right-source",
        action="append",
        default=["axis_grid"],
        help="Skip candidates whose right-hand threshold source contains this substring.",
    )
    parser.add_argument("--top", type=int, default=60)
    parser.add_argument("--source-width", type=int, default=44)
    parser.add_argument("--csv-output", type=Path)
    parser.add_argument("--min-width-delta-steps", type=int, default=1)
    parser.add_argument("--height-slack-steps", type=int, default=0)
    parser.add_argument("--no-lp", action="store_true")
    parser.add_argument("--contact-tolerance", type=float, default=2e-3)
    parser.add_argument("--slack-tolerance", type=float, default=2e-4)
    parser.add_argument("--max-axis-choices", type=int, default=10000)
    parser.add_argument("--no-all-active", action="store_true")
    parser.add_argument("--tilted-boundary-theta", type=float, default=1.0e-4)
    parser.add_argument(
        "--tilted-boundary-margin-tolerance", type=float, default=1.0e-9
    )
    args = parser.parse_args()
    args.exclude_right_source = tuple(args.exclude_right_source)
    return args


def main() -> None:
    args = parse_args()
    jump_atlas = read_jump_atlas(args.atlas_path)
    cell_atlas = read_cell_atlas(args.atlas_path)
    certificates = load_certificates(args.certificate_dir)
    full_witnesses = load_witnesses(args.witness_dir, certificates, cell_atlas.scale)
    candidates = find_candidates(args, jump_atlas)

    rows = [
        classify_candidate(candidate, cell_atlas, full_witnesses, args)
        for candidate in candidates
    ]
    counts = Counter(str(row["classification"]) for row in rows)
    print(
        f"atlas={args.atlas_path} candidates={len(rows)} "
        f"min_drop={args.min_drop:g} excluded={','.join(args.exclude_right_source)}"
    )
    for classification, count in counts.most_common():
        print(f"{classification}: {count}")
    print()
    print_table(rows, args.top, args.source_width)
    if args.csv_output is not None:
        write_csv(args.csv_output, rows)
        print()
        print(f"wrote {args.csv_output}")


if __name__ == "__main__":
    main()
