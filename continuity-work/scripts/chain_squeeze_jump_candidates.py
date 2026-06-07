#!/usr/bin/env python3
"""Repeatedly run local width tightening toward atlas threshold jumps.

For each selected empirical jump candidate, this script reconstructs the
formula witness at the right-hand cell, writes it as a packing, then repeatedly
runs ``tighten-packing --objective width --max-b <right height>`` using each
output as the next input.  The output CSV records whether the chain crosses the
left grid column associated with the jump.

This is exploratory continuity tooling.  It writes only under ``build/`` and
does not update atlas rows or certify witnesses.
"""

from __future__ import annotations

import argparse
import csv
import json
import math
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from cell_squeeze_common import WitnessRecord, read_atlas
from cell_squeeze_formulas import formula_record_for_cell


@dataclass(frozen=True)
class JumpCandidate:
    rank: int
    k: int
    a_left: float
    a_right: float
    t_left: float
    t_right: float
    source: str
    classification: str
    selected: str
    lp_status: str

    @property
    def stem(self) -> str:
        return f"rank{self.rank:02d}-k{self.k}-a{self.a_right:.2f}-b{self.t_right:.2f}"


def read_candidates(path: Path, ranks: set[int] | None, top: int) -> list[JumpCandidate]:
    candidates: list[JumpCandidate] = []
    with path.open(newline="") as stream:
        for raw in csv.DictReader(stream):
            rank = int(raw["rank"])
            if ranks is not None and rank not in ranks:
                continue
            if not raw["selected"].startswith("formula:"):
                continue
            candidates.append(
                JumpCandidate(
                    rank=rank,
                    k=int(raw["k"]),
                    a_left=float(raw["a_left"]),
                    a_right=float(raw["a_right"]),
                    t_left=float(raw["t_left"]),
                    t_right=float(raw["t_right"]),
                    source=raw["source"],
                    classification=raw["classification"],
                    selected=raw["selected"],
                    lp_status=raw["lp_status"],
                )
            )
            if ranks is None and len(candidates) >= top:
                break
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


def span(path: Path) -> tuple[float, float]:
    raw = json.loads(path.read_text())
    squares = raw.get("squares", [])
    if not squares:
        raise ValueError(f"{path} has no squares")
    xs = [float(square["x"]) for square in squares]
    ys = [float(square["y"]) for square in squares]
    return max(xs) - min(xs), max(ys) - min(ys)


def grid_index(value: float, scale: int) -> int:
    return math.ceil(value * scale - 1.0e-9)


def run_tighten(
    args: argparse.Namespace,
    candidate: JumpCandidate,
    input_path: Path,
    output_path: Path,
    pass_index: int,
) -> tuple[bool, str]:
    command = [
        str(args.tightener),
        str(input_path),
        "--objective",
        "width",
        "--max-b",
        f"{candidate.t_right:.17g}",
        "--seconds",
        f"{args.seconds:.17g}",
        "--seed",
        str(args.seed + candidate.rank * 1000 + pass_index),
        "--scale",
        str(args.tighten_scale),
        "--out",
        str(output_path),
    ]
    completed = subprocess.run(
        command,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        check=False,
    )
    if completed.returncode != 0:
        message = completed.stdout.strip().splitlines()[-1] if completed.stdout else ""
        return False, message
    return True, ""


def append_row(
    rows: list[dict[str, object]],
    candidate: JumpCandidate,
    pass_index: int,
    path: Path,
    status: str,
    message: str,
    scale: int,
) -> None:
    width, height = span(path)
    width_index = grid_index(width, scale)
    height_index = grid_index(height, scale)
    left_index = int(round(candidate.a_left * scale))
    rows.append(
        {
            "rank": candidate.rank,
            "k": candidate.k,
            "pass": pass_index,
            "status": status,
            "a_left": f"{candidate.a_left:.2f}",
            "a_right": f"{candidate.a_right:.2f}",
            "t_right": f"{candidate.t_right:.2f}",
            "width": f"{width:.12g}",
            "height": f"{height:.12g}",
            "width_index": width_index,
            "height_index": height_index,
            "left_index": left_index,
            "crossed_left_grid": str(width_index <= left_index).lower(),
            "classification": candidate.classification,
            "source": candidate.source,
            "lp_status": candidate.lp_status,
            "path": str(path),
            "message": message,
        }
    )


def write_rows(path: Path, rows: list[dict[str, object]]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    fieldnames = [
        "rank",
        "k",
        "pass",
        "status",
        "a_left",
        "a_right",
        "t_right",
        "width",
        "height",
        "width_index",
        "height_index",
        "left_index",
        "crossed_left_grid",
        "classification",
        "source",
        "lp_status",
        "path",
        "message",
    ]
    with path.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=fieldnames, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def parser() -> argparse.ArgumentParser:
    argument_parser = argparse.ArgumentParser(description=__doc__)
    argument_parser.add_argument("--atlas-path", type=Path, default=Path("atlas/bounds.csv"))
    argument_parser.add_argument(
        "--classification-csv",
        type=Path,
        default=Path("build/continuity-work/atlas-jump-candidate-classification.csv"),
    )
    argument_parser.add_argument(
        "--out-dir",
        type=Path,
        default=Path("build/continuity-work/chained-jump-squeezes"),
    )
    argument_parser.add_argument(
        "--summary-csv",
        type=Path,
        default=Path("build/continuity-work/chained-jump-squeezes.csv"),
    )
    argument_parser.add_argument(
        "--tightener", type=Path, default=Path("target/release/tighten-packing")
    )
    argument_parser.add_argument("--ranks", type=str)
    argument_parser.add_argument("--top", type=int, default=12)
    argument_parser.add_argument("--passes", type=int, default=5)
    argument_parser.add_argument("--seconds", type=float, default=2.0)
    argument_parser.add_argument("--seed", type=int, default=20260608)
    argument_parser.add_argument("--tighten-scale", type=int, default=1_000_000)
    args = argument_parser.parse_args()
    if args.top <= 0:
        argument_parser.error("--top must be positive")
    if args.passes < 0:
        argument_parser.error("--passes must be nonnegative")
    if args.seconds <= 0:
        argument_parser.error("--seconds must be positive")
    return args


def main() -> None:
    args = parser()
    ranks = None
    if args.ranks:
        ranks = {int(part) for part in args.ranks.split(",") if part}
    atlas = read_atlas(args.atlas_path)
    candidates = read_candidates(args.classification_csv, ranks, args.top)
    args.out_dir.mkdir(parents=True, exist_ok=True)

    rows: list[dict[str, object]] = []
    for candidate in candidates:
        a_index = int(round(candidate.a_right * atlas.scale))
        b_index = int(round(candidate.t_right * atlas.scale))
        cell = atlas.cell(a_index, b_index)
        record = formula_record_for_cell(cell, atlas)
        if record is None or record.n != candidate.k:
            continue

        current = args.out_dir / f"{candidate.stem}-pass00.json"
        current.write_text(
            json.dumps(
                witness_json(
                    record,
                    cell.a,
                    cell.b,
                    f"chained_jump_squeeze:{candidate.rank}:{candidate.source}",
                ),
                indent=2,
                sort_keys=True,
            )
            + "\n"
        )
        append_row(rows, candidate, 0, current, "initial", "", atlas.scale)

        for pass_index in range(1, args.passes + 1):
            output = args.out_dir / f"{candidate.stem}-pass{pass_index:02d}.json"
            ok, message = run_tighten(args, candidate, current, output, pass_index)
            if not ok:
                append_row(rows, candidate, pass_index - 1, current, "error", message, atlas.scale)
                break
            append_row(rows, candidate, pass_index, output, "tightened", "", atlas.scale)
            current = output

    write_rows(args.summary_csv, rows)
    crossed = sum(1 for row in rows if row["crossed_left_grid"] == "true")
    print(
        f"candidates={len(candidates)} rows={len(rows)} crossed_rows={crossed} "
        f"summary={args.summary_csv}"
    )


if __name__ == "__main__":
    main()
