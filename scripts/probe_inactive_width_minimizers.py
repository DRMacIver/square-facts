#!/usr/bin/env python3
"""Probe saved witnesses for the inactive-width-minimizer obstruction.

This is an exploratory companion to the threshold-continuity chapter.  For each
saved ``N_max`` witness, it runs ``target/release/tighten-packing`` with
``--objective width`` and a height cap equal to the witness's actual vertical
center span plus a small epsilon.  A successful width decrease under such a cap
is evidence that the witness is not close to a positive-width inactive width
minimizer.

The script writes temporary tightened candidates under ``build/`` by default.
It does not certify witnesses, import bounds, update atlas CSV files, or
participate in atlas closure.
"""

from __future__ import annotations

import argparse
import json
import math
import subprocess
from collections import Counter
from collections.abc import Iterable
from dataclasses import dataclass
from pathlib import Path


@dataclass(frozen=True)
class Witness:
    path: Path
    width: float
    height: float
    declared_width: float
    declared_height: float
    n: int


@dataclass(frozen=True)
class ProbeResult:
    path: Path
    epsilon: float
    status: str
    initial_width: float
    initial_height: float
    output_width: float | None = None
    output_height: float | None = None
    width_delta: float | None = None
    output_path: Path | None = None
    message: str = ""


def load_witness(path: Path) -> Witness:
    data = json.loads(path.read_text())
    squares = data["squares"]
    xs = [float(square["x"]) for square in squares]
    ys = [float(square["y"]) for square in squares]
    return Witness(
        path=path,
        width=max(xs) - min(xs),
        height=max(ys) - min(ys),
        declared_width=float(data["a"]),
        declared_height=float(data["b"]),
        n=int(data["n"]),
    )


def expand_inputs(inputs: Iterable[Path]) -> list[Path]:
    paths: list[Path] = []
    for path in inputs:
        if path.is_dir():
            paths.extend(sorted(path.glob("*.json")))
        else:
            paths.append(path)
    return paths


def epsilon_label(epsilon: float) -> str:
    label = f"{epsilon:.0e}" if epsilon < 0.001 else f"{epsilon:g}"
    return label.replace("+", "").replace("-", "m").replace(".", "p")


def center_span(path: Path) -> tuple[float, float] | None:
    if not path.exists():
        return None
    data = json.loads(path.read_text())
    squares = data.get("squares", [])
    if not squares:
        return None
    xs = [float(square["x"]) for square in squares]
    ys = [float(square["y"]) for square in squares]
    return max(xs) - min(xs), max(ys) - min(ys)


def probe_witness(args: argparse.Namespace, witness: Witness, epsilon: float) -> ProbeResult:
    cap = witness.height + epsilon
    output_path = (
        args.out_dir
        / f"{witness.path.stem}-width-cap-{epsilon_label(epsilon)}-s{args.seed}.json"
    )
    command = [
        str(args.tightener),
        str(witness.path),
        "--objective",
        "width",
        "--max-b",
        f"{cap:.17g}",
        "--scale",
        str(args.scale),
        "--seconds",
        f"{args.seconds:.17g}",
        "--seed",
        str(args.seed),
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
        return ProbeResult(
            path=witness.path,
            epsilon=epsilon,
            status="tightener-error",
            initial_width=witness.width,
            initial_height=witness.height,
            output_path=output_path,
            message=completed.stdout.strip().splitlines()[-1] if completed.stdout else "",
        )

    span = center_span(output_path)
    if span is None:
        return ProbeResult(
            path=witness.path,
            epsilon=epsilon,
            status="no-output",
            initial_width=witness.width,
            initial_height=witness.height,
            output_path=output_path,
        )

    output_width, output_height = span
    width_delta = witness.width - output_width
    data = json.loads(output_path.read_text())
    if not data.get("valid", False):
        status = "invalid-output"
    elif output_height > cap + args.height_tolerance:
        status = "cap-violated"
    elif width_delta > args.min_width_delta:
        status = "squeezed"
    else:
        status = "not-squeezed"

    return ProbeResult(
        path=witness.path,
        epsilon=epsilon,
        status=status,
        initial_width=witness.width,
        initial_height=witness.height,
        output_width=output_width,
        output_height=output_height,
        width_delta=width_delta,
        output_path=output_path,
    )


def print_result(result: ProbeResult) -> None:
    pieces = [
        f"{result.path}",
        f"eps={result.epsilon:g}",
        result.status,
        f"initial=({result.initial_width:.9g},{result.initial_height:.9g})",
    ]
    if result.output_width is not None and result.output_height is not None:
        pieces.append(f"output=({result.output_width:.9g},{result.output_height:.9g})")
    if result.width_delta is not None:
        pieces.append(f"width_delta={result.width_delta:.9g}")
    if result.message:
        pieces.append(f"message={result.message}")
    print("  ".join(pieces))


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "inputs",
        nargs="*",
        type=Path,
        default=[Path("witnesses/candidates")],
        help="Witness JSON files or directories. Directories expand to *.json.",
    )
    parser.add_argument(
        "--epsilon",
        type=float,
        nargs="+",
        default=[1.0e-5],
        help="Height allowances above the actual vertical center span.",
    )
    parser.add_argument("--seconds", type=float, default=4.0)
    parser.add_argument("--seed", type=int, default=20260608)
    parser.add_argument("--scale", type=int, default=1_000_000)
    parser.add_argument(
        "--tightener",
        type=Path,
        default=Path("target/release/tighten-packing"),
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=Path("build/inactive_width_probe"),
    )
    parser.add_argument("--limit", type=int, default=0, help="Maximum witnesses to test.")
    parser.add_argument("--min-width-delta", type=float, default=1.0e-7)
    parser.add_argument("--height-tolerance", type=float, default=1.0e-9)
    parser.add_argument("--summary-only", action="store_true")
    args = parser.parse_args()
    if args.seconds <= 0:
        parser.error("--seconds must be positive")
    if args.scale <= 0:
        parser.error("--scale must be positive")
    if any(not math.isfinite(eps) or eps < 0 for eps in args.epsilon):
        parser.error("--epsilon values must be finite and nonnegative")
    return args


def main() -> None:
    args = parse_args()
    args.out_dir.mkdir(parents=True, exist_ok=True)
    paths = expand_inputs(args.inputs)
    if args.limit > 0:
        paths = paths[: args.limit]

    results: list[ProbeResult] = []
    for path in paths:
        witness = load_witness(path)
        for epsilon in args.epsilon:
            result = probe_witness(args, witness, epsilon)
            results.append(result)
            if not args.summary_only:
                print_result(result)

    counts = Counter(result.status for result in results)
    print("summary:")
    print(f"  probes: {len(results)}")
    for status, count in sorted(counts.items()):
        print(f"  {status}: {count}")
    squeezed = [result for result in results if result.status == "squeezed"]
    if squeezed:
        deltas = [result.width_delta for result in squeezed if result.width_delta is not None]
        print(f"  min_width_delta: {min(deltas):.9g}")
        print(f"  max_width_delta: {max(deltas):.9g}")


if __name__ == "__main__":
    main()
