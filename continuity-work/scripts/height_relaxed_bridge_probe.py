#!/usr/bin/env python3
"""Probe jump candidates by tightening with interpolated height caps.

Unlike ``chain_squeeze_jump_candidates.py``, this script allows the height cap
to increase from the right-hand empirical threshold to the left-hand empirical
threshold.  That is the relevant numerical test for whether the selected
right-hand packing can move through the high-slope region and cross the left
grid column.

The script writes only under ``build/``.  Its output is heuristic witness
evidence, not a certificate or atlas update.
"""

from __future__ import annotations

import argparse
import csv
import json
import math
import re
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
class Jump:
    rank: int
    k: int
    a_left: float
    a_right: float
    t_left: float
    t_right: float
    source: str
    selected: str


def read_jumps(path: Path, ranks: set[int] | None) -> list[Jump]:
    jumps: list[Jump] = []
    with path.open(newline="") as stream:
        for raw in csv.DictReader(stream):
            rank = int(raw["rank"])
            if ranks is not None and rank not in ranks:
                continue
            jumps.append(
                Jump(
                    rank=rank,
                    k=int(raw["k"]),
                    a_left=float(raw["a_left"]),
                    a_right=float(raw["a_right"]),
                    t_left=float(raw["t_left"]),
                    t_right=float(raw["t_right"]),
                    source=raw["source"],
                    selected=raw["selected"],
                )
            )
    return jumps


def record_json(record: WitnessRecord, a: float, b: float, source: str) -> dict[str, object]:
    return {
        "a": a,
        "b": b,
        "n": len(record.square_indices),
        "valid": True,
        "source": source,
        "squares": [
            {
                "x": float(record.raw_squares[index]["x"]),
                "y": float(record.raw_squares[index]["y"]),
                "theta": float(record.raw_squares[index]["theta"]),
            }
            for index in record.square_indices
        ],
    }


def subset_json(jump: Jump) -> dict[str, object] | None:
    match = re.fullmatch(
        r"([^#]+)#subset:x=\(([-+0-9.eE]+),([-+0-9.eE]+)\),"
        r"y=\(([-+0-9.eE]+),([-+0-9.eE]+)\)",
        jump.selected,
    )
    if match is None:
        return None
    path = Path(match.group(1))
    if not path.exists():
        return None
    x_low, x_high, y_low, y_high = (float(match.group(i)) for i in range(2, 6))
    raw = json.loads(path.read_text())
    selected = [
        square
        for square in raw.get("squares", [])
        if x_low - 1.0e-4 <= float(square["x"]) <= x_high + 1.0e-4
        and y_low - 1.0e-4 <= float(square["y"]) <= y_high + 1.0e-4
    ]
    if len(selected) != jump.k:
        return None
    xs = [float(square["x"]) for square in selected]
    ys = [float(square["y"]) for square in selected]
    width = max(xs) - min(xs)
    height = max(ys) - min(ys)
    if height <= jump.a_right + 1.0e-6 and width <= jump.t_right + 1.0e-6:
        selected = [
            {
                "x": float(square["y"]),
                "y": float(square["x"]),
                "theta": math.pi / 2.0 - float(square["theta"]),
            }
            for square in selected
        ]
        width, height = height, width
    min_x = min(float(square["x"]) for square in selected)
    min_y = min(float(square["y"]) for square in selected)
    selected = [
        {
            "x": float(square["x"]) - min_x,
            "y": float(square["y"]) - min_y,
            "theta": float(square["theta"]),
        }
        for square in selected
    ]
    return {
        "a": width,
        "b": height,
        "n": len(selected),
        "valid": True,
        "source": f"height_relaxed_subset:{jump.source}",
        "squares": selected,
    }


def initial_json(jump: Jump, atlas) -> dict[str, object] | None:
    if jump.selected.startswith("formula:"):
        cell = atlas.cell(
            int(round(jump.a_right * atlas.scale)),
            int(round(jump.t_right * atlas.scale)),
        )
        record = formula_record_for_cell(cell, atlas)
        if record is None:
            return None
        return record_json(record, cell.a, cell.b, f"height_relaxed:{jump.source}")
    return subset_json(jump)


def span(path: Path) -> tuple[float, float]:
    raw = json.loads(path.read_text())
    squares = raw.get("squares", [])
    xs = [float(square["x"]) for square in squares]
    ys = [float(square["y"]) for square in squares]
    return max(xs) - min(xs), max(ys) - min(ys)


def grid_index(value: float, scale: int) -> int:
    return math.ceil(value * scale - 1.0e-9)


def run_tightener(
    args: argparse.Namespace,
    jump: Jump,
    input_path: Path,
    output_path: Path,
    height_cap: float,
    step: int,
) -> tuple[bool, str]:
    command = [
        str(args.tightener),
        str(input_path),
        "--objective",
        "width",
        "--max-b",
        f"{height_cap:.17g}",
        "--seconds",
        f"{args.seconds:.17g}",
        "--seed",
        str(args.seed + jump.rank * 1000 + step),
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


def parser() -> argparse.Namespace:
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
        default=Path("build/continuity-work/height-relaxed-bridge-probes"),
    )
    argument_parser.add_argument(
        "--summary-csv",
        type=Path,
        default=Path("build/continuity-work/height-relaxed-bridge-probes.csv"),
    )
    argument_parser.add_argument(
        "--tightener", type=Path, default=Path("target/release/tighten-packing")
    )
    argument_parser.add_argument("--ranks", type=str)
    argument_parser.add_argument("--steps", type=int, default=5)
    argument_parser.add_argument("--seconds", type=float, default=5.0)
    argument_parser.add_argument("--seed", type=int, default=20260609)
    argument_parser.add_argument("--tighten-scale", type=int, default=1_000_000)
    args = argument_parser.parse_args()
    if args.steps < 1:
        argument_parser.error("--steps must be at least 1")
    if args.seconds <= 0:
        argument_parser.error("--seconds must be positive")
    return args


def main() -> None:
    args = parser()
    ranks = None if not args.ranks else {int(part) for part in args.ranks.split(",") if part}
    atlas = read_atlas(args.atlas_path)
    args.out_dir.mkdir(parents=True, exist_ok=True)
    rows: list[dict[str, object]] = []
    for jump in read_jumps(args.classification_csv, ranks):
        initial = initial_json(jump, atlas)
        if initial is None:
            continue
        current = args.out_dir / f"rank{jump.rank:02d}-step00.json"
        current.write_text(json.dumps(initial, indent=2, sort_keys=True) + "\n")
        for step in range(1, args.steps + 1):
            fraction = step / args.steps
            height_cap = jump.t_right + fraction * (jump.t_left - jump.t_right)
            output = args.out_dir / f"rank{jump.rank:02d}-step{step:02d}.json"
            ok, message = run_tightener(args, jump, current, output, height_cap, step)
            if not ok:
                rows.append(
                    {
                        "rank": jump.rank,
                        "k": jump.k,
                        "step": step,
                        "height_cap": f"{height_cap:.12g}",
                        "status": "tightener-error",
                        "width": "",
                        "height": "",
                        "width_index": "",
                        "height_index": "",
                        "crossed_left_grid": "false",
                        "source": jump.source,
                        "path": str(current),
                        "message": message,
                    }
                )
                break
            width, height = span(output)
            rows.append(
                {
                    "rank": jump.rank,
                    "k": jump.k,
                    "step": step,
                    "height_cap": f"{height_cap:.12g}",
                    "status": "tightened",
                    "width": f"{width:.12g}",
                    "height": f"{height:.12g}",
                    "width_index": grid_index(width, atlas.scale),
                    "height_index": grid_index(height, atlas.scale),
                    "crossed_left_grid": str(width <= jump.a_left + 1.0e-9).lower(),
                    "source": jump.source,
                    "path": str(output),
                    "message": "",
                }
            )
            current = output

    args.summary_csv.parent.mkdir(parents=True, exist_ok=True)
    with args.summary_csv.open("w", newline="") as stream:
        fieldnames = [
            "rank",
            "k",
            "step",
            "height_cap",
            "status",
            "width",
            "height",
            "width_index",
            "height_index",
            "crossed_left_grid",
            "source",
            "path",
            "message",
        ]
        writer = csv.DictWriter(stream, fieldnames=fieldnames, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    crossed = sum(1 for row in rows if row["crossed_left_grid"] == "true")
    print(f"rows={len(rows)} crossed_rows={crossed} summary={args.summary_csv}")


if __name__ == "__main__":
    main()
