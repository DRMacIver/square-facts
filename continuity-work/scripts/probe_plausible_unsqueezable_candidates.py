#!/usr/bin/env python3
"""Probe current plausible jump candidates for explicit left squeezes.

The input candidates are derived from the read-only batch classifier.  For each
candidate classified as ``plausible-unsqueezable-target``, this script
materializes the selected virtual formula witness under ``build/`` and, unless
``--export-only`` is passed, runs ``target/release/tighten-packing`` with
``--objective width`` and a height cap equal to the candidate cell height.

This is exploratory tooling.  It does not update atlas CSVs, import bounds,
certify witnesses, or participate in atlas closure.
"""

from __future__ import annotations

import argparse
import csv
import json
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path

from cell_squeeze_common import WitnessRecord
from cell_squeeze_common import read_atlas as read_cell_atlas
from cell_squeeze_formulas import formula_record_for_cell


@dataclass(frozen=True)
class ProbeCandidate:
    rank: int
    k: int
    a_index: int
    b_index: int
    source: str

    @property
    def stem(self) -> str:
        return f"rank{self.rank:02d}-k{self.k}-a{self.a_index}-b{self.b_index}"


def read_candidates(path: Path, scale: int) -> list[ProbeCandidate]:
    candidates: list[ProbeCandidate] = []
    with path.open(newline="") as stream:
        for raw in csv.DictReader(stream):
            if raw["classification"] not in {
                "plausible-unsqueezable-target",
                "squeezable-tilted-boundary",
            }:
                continue
            candidates.append(
                ProbeCandidate(
                    rank=int(raw["rank"]),
                    k=int(raw["k"]),
                    a_index=int(round(float(raw["a_right"]) * scale)),
                    b_index=int(round(float(raw["t_right"]) * scale)),
                    source=raw["source"],
                )
            )
    return candidates


def witness_json(record: WitnessRecord, a: float, b: float, source: str) -> dict[str, object]:
    squares = [
        {
            "x": float(record.raw_squares[index]["x"]),
            "y": float(record.raw_squares[index]["y"]),
            "theta": float(record.raw_squares[index]["theta"]),
        }
        for index in record.square_indices
    ]
    return {
        "a": a,
        "b": b,
        "n": len(squares),
        "valid": True,
        "source": source,
        "squares": squares,
    }


def center_span(path: Path) -> tuple[float, float] | None:
    if not path.exists():
        return None
    raw = json.loads(path.read_text())
    squares = raw.get("squares", [])
    if not squares:
        return None
    xs = [float(square["x"]) for square in squares]
    ys = [float(square["y"]) for square in squares]
    return max(xs) - min(xs), max(ys) - min(ys)


def run_tightener(
    args: argparse.Namespace,
    candidate: ProbeCandidate,
    witness_path: Path,
    output_path: Path,
    height: float,
) -> tuple[str, str, float | None, float | None, float | None]:
    command = [
        str(args.tightener),
        str(witness_path),
        "--objective",
        "width",
        "--max-b",
        f"{height:.17g}",
        "--seconds",
        f"{args.seconds:.17g}",
        "--seed",
        str(args.seed + candidate.rank),
        "--scale",
        str(args.scale),
        "--out",
        str(output_path),
    ]
    if args.require_improvement:
        command.append("--require-improvement")
    completed = subprocess.run(
        command,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        check=False,
    )
    if completed.returncode != 0:
        message = completed.stdout.strip().splitlines()[-1] if completed.stdout else ""
        return "tightener-error", message, None, None, None
    span = center_span(output_path)
    if span is None:
        return "no-output", "", None, None, None
    output_width, output_height = span
    input_width, _ = center_span(witness_path) or (None, None)
    if input_width is None:
        return "bad-input", "", output_width, output_height, None
    width_delta = input_width - output_width
    status = "squeezed" if width_delta > args.min_width_delta else "not-squeezed"
    return status, "", output_width, output_height, width_delta


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--atlas-path", type=Path, default=Path("atlas/bounds.csv"))
    parser.add_argument(
        "--classification-csv",
        type=Path,
        default=Path("build/continuity-work/atlas-jump-candidate-classification.csv"),
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=Path("build/continuity-work/plausible-unsqueezable-probes"),
    )
    parser.add_argument(
        "--tightener",
        type=Path,
        default=Path("target/release/tighten-packing"),
    )
    parser.add_argument("--seconds", type=float, default=10.0)
    parser.add_argument("--seed", type=int, default=20260608)
    parser.add_argument("--scale", type=int, default=1_000_000)
    parser.add_argument("--min-width-delta", type=float, default=1.0e-7)
    parser.add_argument("--require-improvement", action="store_true")
    parser.add_argument("--export-only", action="store_true")
    args = parser.parse_args()
    if args.seconds <= 0:
        parser.error("--seconds must be positive")
    if args.scale <= 0:
        parser.error("--scale must be positive")
    return args


def main() -> None:
    args = parse_args()
    atlas = read_cell_atlas(args.atlas_path)
    candidates = read_candidates(args.classification_csv, atlas.scale)
    args.out_dir.mkdir(parents=True, exist_ok=True)
    print(f"candidates={len(candidates)}")
    for candidate in candidates:
        cell = atlas.cell(candidate.a_index, candidate.b_index)
        record = formula_record_for_cell(cell, atlas)
        if record is None or not record.lp_supported or record.n != candidate.k:
            print(
                f"rank={candidate.rank} status=no-concrete-witness "
                f"source={candidate.source}"
            )
            continue
        witness_path = args.out_dir / f"{candidate.stem}-virtual.json"
        witness_path.write_text(
            json.dumps(
                witness_json(
                    record,
                    cell.a,
                    cell.b,
                    f"continuity_probe:{candidate.source}",
                ),
                indent=2,
                sort_keys=True,
            )
            + "\n"
        )
        if args.export_only:
            print(
                f"rank={candidate.rank} k={candidate.k} status=exported "
                f"witness={witness_path}"
            )
            continue
        output_path = args.out_dir / f"{candidate.stem}-tightened.json"
        status, message, output_width, output_height, width_delta = run_tightener(
            args, candidate, witness_path, output_path, cell.b
        )
        pieces = [
            f"rank={candidate.rank}",
            f"k={candidate.k}",
            f"cell=({cell.a:.2f},{cell.b:.2f})",
            f"status={status}",
        ]
        if output_width is not None and output_height is not None:
            pieces.append(f"output=({output_width:.9g},{output_height:.9g})")
        if width_delta is not None:
            pieces.append(f"width_delta={width_delta:.9g}")
        if message:
            pieces.append(f"message={message}")
        pieces.append(f"witness={witness_path}")
        pieces.append(f"output_path={output_path}")
        print(" ".join(pieces))


if __name__ == "__main__":
    main()
