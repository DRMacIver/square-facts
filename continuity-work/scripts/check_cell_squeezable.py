#!/usr/bin/env python3
"""Fast read-only squeeze check for one atlas grid cell.

Given a grid cell ``(a,b)``, this script reads the persisted ``N_max`` atlas,
finds the current best-known lower count ``n`` at that cell, and looks through
committed witness candidates/certificates for quick evidence that this count is
already squeezable leftward.

This initial version is deliberately cheap:

* it scans committed ``witnesses/candidates/*.json`` and valid certificates;
* it selects a best available same-``n`` witness fitting the cell;
* it reports any committed same-``n`` witnesses that fit the same height but a
  strictly smaller width;
* it reports same-``n`` descendants whose source string says they were
  tightened from the selected witness;
* it optionally runs the existing first-order/LP squeeze diagnostic on the
  selected witness, interpreted inside the requested cell.

The script only reads atlas and witness files.  It does not run search,
tighten, certify, update atlas CSVs, or participate in atlas closure.
"""

from __future__ import annotations

import argparse
import csv
import json
import math
import sys
from dataclasses import dataclass
from pathlib import Path


@dataclass(frozen=True)
class AtlasCell:
    a_index: int
    b_index: int
    a: float
    b: float
    lower: int
    upper: int
    lower_source: str
    upper_source: str


@dataclass(frozen=True)
class CertificateInfo:
    path: Path
    valid: bool
    witness_path: Path
    a_index: int
    b_index: int
    n: int


@dataclass(frozen=True)
class WitnessRecord:
    label: str
    path: Path
    n: int
    declared_a: float
    declared_b: float
    span_width: float
    span_height: float
    width_index: int
    height_index: int
    source: str
    valid: bool
    square_indices: tuple[int, ...]
    raw_squares: tuple[dict[str, object], ...]
    certificate: CertificateInfo | None = None

    def fits_direct(self, a_index: int, b_index: int) -> bool:
        return self.width_index <= a_index and self.height_index <= b_index

    def fits_swapped(self, a_index: int, b_index: int) -> bool:
        return self.height_index <= a_index and self.width_index <= b_index

    def fits_either(self, a_index: int, b_index: int) -> bool:
        return self.fits_direct(a_index, b_index) or self.fits_swapped(
            a_index, b_index
        )


@dataclass(frozen=True)
class SelectedWitness:
    witness: WitnessRecord
    orientation: str
    reason: str


def ceil_index(value: float, scale: int) -> int:
    return math.ceil(value * scale - 1.0e-9)


def coordinate_to_index(value: float, scale: int) -> int:
    return int(round(value * scale))


def read_atlas_cell(path: Path, a_index: int, b_index: int) -> AtlasCell:
    with path.open(newline="") as stream:
        for raw in csv.DictReader(stream):
            if int(raw["a_index"]) == a_index and int(raw["b_index"]) == b_index:
                return AtlasCell(
                    a_index=a_index,
                    b_index=b_index,
                    a=float(raw["a"]),
                    b=float(raw["b"]),
                    lower=int(raw["lower"]),
                    upper=int(raw["upper"]),
                    lower_source=raw["lower_source"],
                    upper_source=raw["upper_source"],
                )
    raise SystemExit(f"atlas cell ({a_index},{b_index}) not found in {path}")


def infer_scale(path: Path) -> int:
    with path.open(newline="") as stream:
        for raw in csv.DictReader(stream):
            a_index = int(raw["a_index"])
            a = float(raw["a"])
            if a_index > 0 and a > 0:
                return int(round(a_index / a))
    return 100


def load_certificates(certificate_dir: Path) -> dict[Path, CertificateInfo]:
    by_witness: dict[Path, CertificateInfo] = {}
    if not certificate_dir.exists():
        return by_witness
    for path in sorted(certificate_dir.glob("*.json")):
        with path.open() as stream:
            raw = json.load(stream)
        if not raw.get("valid", False):
            continue
        witness_path = Path(str(raw["witness"]))
        info = CertificateInfo(
            path=path,
            valid=True,
            witness_path=witness_path,
            a_index=int(raw["a_index"]),
            b_index=int(raw["b_index"]),
            n=int(raw["n"]),
        )
        by_witness[witness_path] = info
    return by_witness


def center_span(squares: list[dict[str, object]]) -> tuple[float, float]:
    xs = [float(square["x"]) for square in squares]
    ys = [float(square["y"]) for square in squares]
    return max(xs) - min(xs), max(ys) - min(ys)


def load_witnesses(
    witness_dir: Path,
    certificates_by_witness: dict[Path, CertificateInfo],
    scale: int,
) -> list[WitnessRecord]:
    records: list[WitnessRecord] = []
    if not witness_dir.exists():
        return records
    for path in sorted(witness_dir.glob("*.json")):
        with path.open() as stream:
            raw = json.load(stream)
        squares = raw.get("squares", [])
        if not squares:
            continue
        span_width, span_height = center_span(squares)
        records.append(
            WitnessRecord(
                label=str(path),
                path=path,
                n=int(raw["n"]),
                declared_a=float(raw["a"]),
                declared_b=float(raw["b"]),
                span_width=span_width,
                span_height=span_height,
                width_index=ceil_index(span_width, scale),
                height_index=ceil_index(span_height, scale),
                source=str(raw.get("source", "")),
                valid=bool(raw.get("valid", False)),
                square_indices=tuple(range(len(squares))),
                raw_squares=tuple(squares),
                certificate=certificates_by_witness.get(path),
            )
        )
    return records


def subset_records_for_cell(
    witnesses: list[WitnessRecord],
    cell: AtlasCell,
    scale: int,
) -> list[WitnessRecord]:
    """Return virtual certificate-backed subsets that realize ``cell.lower``."""

    records: list[WitnessRecord] = []
    seen: set[tuple[Path, tuple[int, ...]]] = set()
    for witness in witnesses:
        if witness.certificate is None or witness.n <= cell.lower:
            continue
        points = [
            (
                index,
                float(witness.raw_squares[index]["x"]),
                float(witness.raw_squares[index]["y"]),
            )
            for index in witness.square_indices
        ]
        xs = sorted({x for _, x, _ in points})
        ys = sorted({y for _, _, y in points})
        for left in xs:
            for right in xs:
                if right < left:
                    continue
                x_filtered = [
                    (index, x, y) for index, x, y in points if left <= x <= right
                ]
                if len(x_filtered) < cell.lower:
                    continue
                for bottom in ys:
                    for top in ys:
                        if top < bottom:
                            continue
                        chosen = tuple(
                            sorted(
                                index
                                for index, _, y in x_filtered
                                if bottom <= y <= top
                            )
                        )
                        if len(chosen) != cell.lower:
                            continue
                        key = (witness.path, chosen)
                        if key in seen:
                            continue
                        seen.add(key)
                        subset_squares = [witness.raw_squares[index] for index in chosen]
                        span_width, span_height = center_span(subset_squares)
                        width_index = ceil_index(span_width, scale)
                        height_index = ceil_index(span_height, scale)
                        record = WitnessRecord(
                            label=(
                                f"{witness.path}#subset:"
                                f"x=({left:.6g},{right:.6g}),"
                                f"y=({bottom:.6g},{top:.6g})"
                            ),
                            path=witness.path,
                            n=cell.lower,
                            declared_a=span_width,
                            declared_b=span_height,
                            span_width=span_width,
                            span_height=span_height,
                            width_index=width_index,
                            height_index=height_index,
                            source=f"witness_subset:{witness.certificate.path.name}",
                            valid=True,
                            square_indices=chosen,
                            raw_squares=witness.raw_squares,
                            certificate=witness.certificate,
                        )
                        if record.fits_either(cell.a_index, cell.b_index):
                            records.append(record)
    return records


def source_mentions_path(source: str, path: Path) -> bool:
    path_text = str(path)
    return path_text in source or path.name in source


def source_certificate_name(source: str) -> str | None:
    for prefix in ("certified_witness:", "witness_subset:"):
        if source.startswith(prefix):
            rest = source.removeprefix(prefix)
            return rest.split(":", 1)[0]
    return None


def source_matched_witnesses(
    witnesses: list[WitnessRecord], atlas_source: str
) -> list[WitnessRecord]:
    certificate_name = source_certificate_name(atlas_source)
    if certificate_name is None:
        return []
    return [
        witness
        for witness in witnesses
        if witness.certificate is not None
        and witness.certificate.path.name == certificate_name
    ]


def oriented_indices(witness: WitnessRecord, orientation: str) -> tuple[int, int]:
    if orientation == "swapped":
        return witness.height_index, witness.width_index
    return witness.width_index, witness.height_index


def orientation_for_cell(
    witness: WitnessRecord, a_index: int, b_index: int
) -> str | None:
    if witness.fits_direct(a_index, b_index):
        return "direct"
    if witness.fits_swapped(a_index, b_index):
        return "swapped"
    return None


def select_witness(
    witnesses: list[WitnessRecord], cell: AtlasCell
) -> SelectedWitness | None:
    same_count = [
        witness
        for witness in witnesses
        if witness.valid and witness.n == cell.lower and witness.fits_either(
            cell.a_index, cell.b_index
        )
    ]
    if not same_count:
        return None

    matched = [
        witness for witness in source_matched_witnesses(same_count, cell.lower_source)
    ]
    pool = matched if matched else same_count
    reason = "atlas-source certificate match" if matched else "tightest same-count fit"

    def key(witness: WitnessRecord) -> tuple[int, int, int, str]:
        orientation = orientation_for_cell(witness, cell.a_index, cell.b_index)
        if orientation is None:
            return (-1, -1, 0, str(witness.path))
        width_index, height_index = oriented_indices(witness, orientation)
        certified = 1 if witness.certificate is not None else 0
        return (width_index, height_index, certified, witness.label)

    witness = max(pool, key=key)
    orientation = orientation_for_cell(witness, cell.a_index, cell.b_index)
    if orientation is None:
        return None
    return SelectedWitness(witness, orientation, reason)


def left_fit_witnesses(
    witnesses: list[WitnessRecord],
    cell: AtlasCell,
    count: int,
    *,
    strict_left_of_cell: bool,
) -> list[tuple[WitnessRecord, str]]:
    result: list[tuple[WitnessRecord, str]] = []
    for witness in witnesses:
        if not witness.valid or witness.n != count:
            continue
        for orientation in ("direct", "swapped"):
            width_index, height_index = oriented_indices(witness, orientation)
            if height_index > cell.b_index:
                continue
            if strict_left_of_cell and width_index >= cell.a_index:
                continue
            if not strict_left_of_cell and width_index > cell.a_index:
                continue
            result.append((witness, orientation))
            break
    result.sort(key=lambda item: (oriented_indices(item[0], item[1])[0], item[0].label))
    return result


def squeezed_descendants(
    selected: WitnessRecord,
    witnesses: list[WitnessRecord],
    *,
    min_width_delta_steps: int,
    height_slack_steps: int,
) -> list[WitnessRecord]:
    result = []
    for witness in witnesses:
        if witness.label == selected.label or not witness.valid or witness.n != selected.n:
            continue
        if not source_mentions_path(witness.source, selected.path):
            continue
        if witness.width_index > selected.width_index - min_width_delta_steps:
            continue
        if witness.height_index > selected.height_index + height_slack_steps:
            continue
        result.append(witness)
    return sorted(result, key=lambda witness: (witness.width_index, witness.height_index))


def squeeze_status_is_positive(status: str) -> bool:
    return status == "slack-width" or "squeezable" in status


def lp_diagnostic(
    selected: SelectedWitness,
    cell: AtlasCell,
    args: argparse.Namespace,
) -> tuple[str, int, int, str]:
    scripts_dir = Path("scripts").resolve()
    if str(scripts_dir) not in sys.path:
        sys.path.insert(0, str(scripts_dir))
    try:
        from threshold_squeeze_lp import (  # type: ignore import-not-found
            Packing,
            Square,
            analyze_packing,
        )
    except Exception as exc:  # pragma: no cover - diagnostic fallback
        return ("unavailable", 0, 0, f"{type(exc).__name__}: {exc}")

    squares = [
        Square(
            float(selected.witness.raw_squares[index]["x"]),
            float(selected.witness.raw_squares[index]["y"]),
            float(selected.witness.raw_squares[index]["theta"]),
        )
        for index in selected.witness.square_indices
    ]
    if selected.orientation == "swapped":
        squares = [
            Square(square.y, square.x, square.theta + math.pi / 2.0)
            for square in squares
        ]

    packing = Packing(cell.a, cell.b, tuple(squares), selected.witness.path)
    result = analyze_packing(
        packing,
        contact_tolerance=args.contact_tolerance,
        slack_tolerance=args.slack_tolerance,
        max_axis_choices=args.max_axis_choices,
        try_all_active=not args.no_all_active,
    )
    return (result.status, result.contacts, result.choices_checked, "")


def format_witness(witness: WitnessRecord, orientation: str = "direct") -> str:
    width_index, height_index = oriented_indices(witness, orientation)
    return (
        f"{witness.label} n={witness.n} "
        f"span=({witness.span_width:.6g},{witness.span_height:.6g}) "
        f"grid=({width_index},{height_index}) orientation={orientation}"
    )


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("a", help="Atlas grid width coordinate, or index with --indices.")
    parser.add_argument(
        "b", help="Atlas grid height coordinate, or index with --indices."
    )
    parser.add_argument("--indices", action="store_true")
    parser.add_argument("--atlas-path", type=Path, default=Path("atlas/bounds.csv"))
    parser.add_argument("--witness-dir", type=Path, default=Path("witnesses/candidates"))
    parser.add_argument(
        "--certificate-dir", type=Path, default=Path("witnesses/certificates")
    )
    parser.add_argument("--min-width-delta-steps", type=int, default=1)
    parser.add_argument("--height-slack-steps", type=int, default=0)
    parser.add_argument("--limit", type=int, default=8)
    parser.add_argument("--no-lp", action="store_true")
    parser.add_argument("--contact-tolerance", type=float, default=2e-3)
    parser.add_argument("--slack-tolerance", type=float, default=2e-4)
    parser.add_argument("--max-axis-choices", type=int, default=10000)
    parser.add_argument("--no-all-active", action="store_true")
    args = parser.parse_args()
    if args.min_width_delta_steps <= 0:
        parser.error("--min-width-delta-steps must be positive")
    if args.height_slack_steps < 0:
        parser.error("--height-slack-steps must be nonnegative")
    if args.limit < 0:
        parser.error("--limit must be nonnegative")
    return args


def main() -> None:
    args = parse_args()
    scale = infer_scale(args.atlas_path)
    if args.indices:
        a_index = int(args.a)
        b_index = int(args.b)
    else:
        a_index = coordinate_to_index(float(args.a), scale)
        b_index = coordinate_to_index(float(args.b), scale)

    cell = read_atlas_cell(args.atlas_path, a_index, b_index)
    certificates = load_certificates(args.certificate_dir)
    full_witnesses = load_witnesses(args.witness_dir, certificates, scale)
    subset_witnesses = subset_records_for_cell(full_witnesses, cell, scale)
    witnesses = full_witnesses + subset_witnesses

    print(
        f"cell=({cell.a:.2f},{cell.b:.2f}) indices=({cell.a_index},{cell.b_index}) "
        f"atlas_lower={cell.lower} atlas_upper={cell.upper}"
    )
    print(f"lower_source={cell.lower_source}")
    print(f"upper_source={cell.upper_source}")
    print(
        f"witnesses_loaded={len(full_witnesses)} "
        f"virtual_subsets={len(subset_witnesses)} certified={len(certificates)}"
    )

    selected = select_witness(witnesses, cell)
    descendants: list[WitnessRecord] = []
    lp_positive: bool | None = None
    if selected is None:
        print()
        print(
            "selected_witness=none "
            f"(no committed valid candidate with n={cell.lower} fits this cell)"
        )
    else:
        print()
        print(f"selected_reason={selected.reason}")
        print(f"selected_witness={format_witness(selected.witness, selected.orientation)}")
        if selected.witness.certificate is not None:
            cert = selected.witness.certificate
            print(
                f"selected_certificate={cert.path} "
                f"cert_grid=({cert.a_index},{cert.b_index})"
            )

        descendants = squeezed_descendants(
            selected.witness,
            witnesses,
            min_width_delta_steps=args.min_width_delta_steps,
            height_slack_steps=args.height_slack_steps,
        )
        print()
        print(f"known_squeezed_descendants={len(descendants)}")
        for witness in descendants[: args.limit]:
            print(f"  {format_witness(witness)}")

        if not args.no_lp:
            status, contacts, checked, error = lp_diagnostic(selected, cell, args)
            lp_positive = squeeze_status_is_positive(status)
            print()
            print(
                "lp_diagnostic="
                f"{status} contacts={contacts} axis_choices_checked={checked}"
            )
            if error:
                print(f"lp_error={error}")
            print(f"lp_positive={str(lp_positive).lower()}")

    left_fits = left_fit_witnesses(
        witnesses, cell, cell.lower, strict_left_of_cell=True
    )
    print()
    print(f"same_count_known_left_fits={len(left_fits)}")
    for witness, orientation in left_fits[: args.limit]:
        print(f"  {format_witness(witness, orientation)}")

    direct_fits = left_fit_witnesses(
        witnesses, cell, cell.lower, strict_left_of_cell=False
    )
    print(f"same_count_known_fits_in_cell={len(direct_fits)}")

    committed_witness_positive = bool(left_fits) or bool(descendants)
    has_fast_positive = committed_witness_positive or bool(lp_positive)
    print()
    if lp_positive is None:
        print("selected_lp_positive=skipped")
    else:
        print(f"selected_lp_positive={str(lp_positive).lower()}")
    print(
        "known_squeezable_by_committed_witnesses="
        f"{str(committed_witness_positive).lower()}"
    )
    print(f"overall_fast_positive={str(has_fast_positive).lower()}")


if __name__ == "__main__":
    main()
