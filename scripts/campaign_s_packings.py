#!/usr/bin/env python3
"""Run an ordered constructive campaign for unresolved S_max atlas cells.

This is deliberately an opt-in campaign script.  It constructs contained
packing candidates from already known smaller contained packings and simple
Kingbird SVG seeds, optionally gives promising candidates a short tightening
pass, certifies successes, and can close the atlas after each max-side bucket.
The routine ``make atlas`` target remains pure consistency propagation.
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
import math
import random
import subprocess
from dataclasses import dataclass
from pathlib import Path

from explore_s_packings import (
    Square,
    SourcePacking,
    ceil_scaled,
    grid_text,
    parse_kingbird_svg,
    read_certified_sources,
    square_box,
    valid_certificate,
    write_json,
)


OVERLAP_TOLERANCE = 1.0e-9
CONTAINMENT_TOLERANCE = 1.0e-9


@dataclass(frozen=True)
class AtlasRow:
    a_index: int
    b_index: int
    lower: int
    upper: int

    def key(self) -> tuple[int, int]:
        return (self.a_index, self.b_index)

    def max_side(self) -> int:
        return max(self.a_index, self.b_index)


@dataclass(frozen=True)
class SourceInfo:
    packing: SourcePacking
    width: float
    height: float
    width_index: int
    height_index: int
    count: int

    def max_side(self) -> int:
        return max(self.width_index, self.height_index)

    def density(self) -> float:
        area = max(self.width * self.height, 1.0e-12)
        return self.count / area


@dataclass(frozen=True)
class PlacedSource:
    squares: tuple[Square, ...]
    box: tuple[float, float, float, float]
    label: str

    def count(self) -> int:
        return len(self.squares)


@dataclass(frozen=True)
class Score:
    min_pair_margin: float
    min_containment_margin: float
    max_overlap: float
    max_containment_violation: float

    def usable(self) -> bool:
        return (
            self.max_overlap <= OVERLAP_TOLERANCE
            and self.max_containment_violation <= CONTAINMENT_TOLERANCE
        )

    def promising(self) -> bool:
        return self.max_overlap <= 0.12 and self.max_containment_violation <= 0.12


def parser() -> argparse.ArgumentParser:
    argument_parser = argparse.ArgumentParser(
        description="Constructively try unresolved S_max cells in increasing max side."
    )
    argument_parser.add_argument(
        "--s-atlas-path", type=Path, default=Path("atlas/s_bounds.csv")
    )
    argument_parser.add_argument(
        "--s-cert-dir", type=Path, default=Path("s_witnesses/certificates")
    )
    argument_parser.add_argument(
        "--s-candidate-dir", type=Path, default=Path("s_witnesses/candidates")
    )
    argument_parser.add_argument(
        "--kingbird-dir", type=Path, default=Path("s_witnesses/kingbird/svg")
    )
    argument_parser.add_argument(
        "--tmp-dir", type=Path, default=Path("build/s_campaign/tmp")
    )
    argument_parser.add_argument(
        "--report", type=Path, default=Path("build/s_campaign/report.csv")
    )
    argument_parser.add_argument(
        "--certifier", type=Path, default=Path("target/release/certify-packing")
    )
    argument_parser.add_argument(
        "--tightener", type=Path, default=Path("target/release/tighten-packing")
    )
    argument_parser.add_argument("--python", type=Path, default=Path(".venv/bin/python"))
    argument_parser.add_argument("--scale", type=int, default=100)
    argument_parser.add_argument("--max-index", type=int, default=500)
    argument_parser.add_argument("--seed", type=int, default=1)
    argument_parser.add_argument("--attempts-per-cell", type=int, default=200)
    argument_parser.add_argument("--max-cells", type=int, default=0)
    argument_parser.add_argument("--start-max-side", type=int, default=0)
    argument_parser.add_argument("--stop-max-side", type=int, default=500)
    argument_parser.add_argument("--tighten-seconds", type=float, default=0.0)
    argument_parser.add_argument("--max-tighten-per-cell", type=int, default=3)
    argument_parser.add_argument("--close-each-side", action="store_true")
    argument_parser.add_argument("--progress-every", type=int, default=250)
    return argument_parser


def read_s_rows(path: Path) -> list[AtlasRow]:
    rows: list[AtlasRow] = []
    with path.open(newline="") as file:
        for raw in csv.DictReader(file):
            row = AtlasRow(
                a_index=int(raw["a_index"]),
                b_index=int(raw["b_index"]),
                lower=int(raw["lower"]),
                upper=int(raw["upper"]),
            )
            if row.upper > row.lower and row.a_index <= row.b_index:
                rows.append(row)
    rows.sort(key=lambda row: (row.max_side(), row.a_index + row.b_index, row.a_index))
    return rows


def source_dimensions(source: SourcePacking, scale: int) -> SourceInfo:
    boxes = [square_box(square) for square in source.squares]
    min_x = min(box[0] for box in boxes)
    max_x = max(box[1] for box in boxes)
    min_y = min(box[2] for box in boxes)
    max_y = max(box[3] for box in boxes)
    width = max_x - min_x
    height = max_y - min_y
    return SourceInfo(
        packing=SourcePacking(
            label=source.label,
            source=source.source,
            squares=tuple(
                Square(square.x - min_x, square.y - min_y, square.theta)
                for square in source.squares
            ),
        ),
        width=width,
        height=height,
        width_index=ceil_scaled(width, scale),
        height_index=ceil_scaled(height, scale),
        count=len(source.squares),
    )


def load_sources(args: argparse.Namespace) -> list[SourceInfo]:
    sources = [source_dimensions(source, args.scale) for source in read_certified_sources(args.s_cert_dir)]
    if args.kingbird_dir.exists():
        for path in sorted(args.kingbird_dir.glob("*.svg")):
            try:
                source = parse_kingbird_svg(path)
            except Exception as error:  # noqa: BLE001 - keep campaign robust.
                print(f"skipping {path}: {error}")
                continue
            if source.squares:
                sources.append(source_dimensions(source, args.scale))

    deduped: dict[tuple[str, int], SourceInfo] = {}
    for source in sources:
        deduped[(source.packing.label, source.count)] = source
    return sorted(
        deduped.values(),
        key=lambda source: (source.max_side(), -source.count, -source.density()),
    )


def rotate_point(x: float, y: float, angle: float) -> tuple[float, float]:
    cosine = math.cos(angle)
    sine = math.sin(angle)
    return cosine * x - sine * y, sine * x + cosine * y


def placed_box(squares: list[Square]) -> tuple[float, float, float, float]:
    boxes = [square_box(square) for square in squares]
    return (
        min(box[0] for box in boxes),
        max(box[1] for box in boxes),
        min(box[2] for box in boxes),
        max(box[3] for box in boxes),
    )


def place_source(
    source: SourceInfo,
    angle: float,
    left: float,
    bottom: float,
) -> PlacedSource:
    rotated: list[Square] = []
    for square in source.packing.squares:
        x, y = rotate_point(square.x, square.y, angle)
        rotated.append(Square(x, y, (square.theta + angle) % (math.pi / 2)))
    min_x, max_x, min_y, max_y = placed_box(rotated)
    shifted = tuple(
        Square(square.x - min_x + left, square.y - min_y + bottom, square.theta)
        for square in rotated
    )
    return PlacedSource(
        squares=shifted,
        box=(left, left + max_x - min_x, bottom, bottom + max_y - min_y),
        label=source.packing.label,
    )


def source_angles(rng: random.Random) -> tuple[float, ...]:
    base = (
        0.0,
        math.pi / 2,
        math.pi / 4,
        math.atan(1 / 2),
        math.atan(2),
        math.atan(1 / 3),
        math.atan(3),
    )
    jitter = rng.uniform(-0.035, 0.035)
    return base + (max(0.0, min(math.pi / 2, math.pi / 4 + jitter)),)


def transformed_size(source: SourceInfo, angle: float) -> tuple[float, float]:
    placed = place_source(source, angle, 0.0, 0.0)
    left, right, bottom, top = placed.box
    return right - left, top - bottom


def candidate_source_only(
    row: AtlasRow,
    sources: list[SourceInfo],
    rng: random.Random,
    scale: int,
) -> tuple[list[Square], str] | None:
    width = row.a_index / scale
    height = row.b_index / scale
    eligible = [
        source
        for source in sources
        if row.lower < source.count <= row.upper
        and source.max_side() <= row.max_side() + 2
    ]
    if not eligible:
        return None

    source = weighted_source(rng, eligible)
    angles = list(source_angles(rng))
    rng.shuffle(angles)
    for angle in angles:
        placed = place_source(source, angle, 0.0, 0.0)
        left, right, bottom, top = placed.box
        placed_width = right - left
        placed_height = top - bottom
        if placed_width <= width + 0.08 and placed_height <= height + 0.08:
            shift_x = max(0.0, width - placed_width) * rng.random()
            shift_y = max(0.0, height - placed_height) * rng.random()
            return (
                [
                    Square(square.x + shift_x, square.y + shift_y, square.theta)
                    for square in placed.squares
                ],
                f"source_only:{source.packing.label}:angle={angle:.6f}",
            )
    return None


def weighted_source(rng: random.Random, sources: list[SourceInfo]) -> SourceInfo:
    weights = [max(0.1, source.density()) * max(1, source.count) for source in sources]
    return rng.choices(sources, weights=weights, k=1)[0]


def candidate_shelf(
    row: AtlasRow,
    sources: list[SourceInfo],
    rng: random.Random,
    scale: int,
) -> tuple[list[Square], str] | None:
    width = row.a_index / scale
    height = row.b_index / scale
    y = 0.0
    placed: list[PlacedSource] = []
    labels: list[str] = []
    attempts = 0

    while y + 1.0 <= height and attempts < 24:
        attempts += 1
        x = 0.0
        row_height = 0.0
        row_count_before = len(placed)
        while x + 1.0 <= width and attempts < 48:
            attempts += 1
            eligible = [
                source
                for source in sources
                if source.count <= row.upper
                and source.max_side() <= row.max_side()
            ]
            if not eligible:
                break
            source = weighted_source(rng, eligible)
            angle = rng.choice(source_angles(rng))
            source_width, source_height = transformed_size(source, angle)
            if x + source_width <= width + 1.0e-9 and y + source_height <= height + 1.0e-9:
                component = place_source(source, angle, x, y)
                placed.append(component)
                labels.append(f"{source.packing.label}@{angle:.4f}")
                x += source_width
                row_height = max(row_height, source_height)
                continue

            if rng.random() < 0.4:
                break

        if len(placed) == row_count_before:
            break
        y += max(row_height, 1.0e-9)
        if sum(component.count() for component in placed) > row.upper:
            break

    squares = [square for component in placed for square in component.squares]
    if len(squares) <= row.lower or len(squares) > row.upper:
        return None
    return squares, "shelf:" + ",".join(labels[:8])


def candidate_axis_grid(row: AtlasRow, scale: int) -> tuple[list[Square], str] | None:
    width = row.a_index / scale
    height = row.b_index / scale
    squares = [
        Square(x + 0.5, y + 0.5, 0.0)
        for x in range(math.floor(width))
        for y in range(math.floor(height))
    ]
    if len(squares) <= row.lower:
        return None
    return squares, "axis_grid"


def pair_margin(left: Square, right: Square) -> float:
    def axes(square: Square) -> tuple[tuple[float, float], tuple[float, float]]:
        cosine = math.cos(square.theta)
        sine = math.sin(square.theta)
        return (cosine, sine), (-sine, cosine)

    def dot(u: tuple[float, float], v: tuple[float, float]) -> float:
        return u[0] * v[0] + u[1] * v[1]

    left_axes = axes(left)
    right_axes = axes(right)
    delta = (right.x - left.x, right.y - left.y)
    best = -math.inf
    for axis in (*left_axes, *right_axes):
        projected = abs(dot(delta, axis))
        left_radius = 0.5 * (abs(dot(left_axes[0], axis)) + abs(dot(left_axes[1], axis)))
        right_radius = 0.5 * (abs(dot(right_axes[0], axis)) + abs(dot(right_axes[1], axis)))
        best = max(best, projected - left_radius - right_radius)
    return best


def containment_margin(square: Square, width: float, height: float) -> float:
    radius = 0.5 * (abs(math.cos(square.theta)) + abs(math.sin(square.theta)))
    return min(square.x - radius, width - square.x - radius, square.y - radius, height - square.y - radius)


def score(squares: list[Square], width: float, height: float) -> Score:
    min_pair = math.inf
    max_overlap = 0.0
    for i, left in enumerate(squares):
        for right in squares[i + 1 :]:
            margin = pair_margin(left, right)
            min_pair = min(min_pair, margin)
            max_overlap = max(max_overlap, -margin)
    min_containment = math.inf
    max_containment = 0.0
    for square in squares:
        margin = containment_margin(square, width, height)
        min_containment = min(min_containment, margin)
        max_containment = max(max_containment, -margin)
    return Score(min_pair, min_containment, max_overlap, max_containment)


def candidate_payload(row: AtlasRow, squares: list[Square], source: str, scale: int) -> dict[str, object]:
    return {
        "a": row.a_index / scale,
        "b": row.b_index / scale,
        "n": len(squares),
        "source": f"s_packing_campaign:{source}",
        "squares": [
            {"x": square.x, "y": square.y, "theta": square.theta}
            for square in squares
        ],
    }


def stem_for(row: AtlasRow, count: int, seed: int, attempt: int, source: str, scale: int) -> str:
    digest = hashlib.sha1(f"{row.key()}:{count}:{seed}:{attempt}:{source}".encode()).hexdigest()[:10]
    return (
        f"campaign-s-{grid_text(row.a_index, scale).replace('.', 'p')}x"
        f"{grid_text(row.b_index, scale).replace('.', 'p')}-"
        f"n{count}-s{seed}-a{attempt}-{digest}"
    )


def run_command(command: list[str]) -> subprocess.CompletedProcess[str]:
    return subprocess.run(command, text=True, capture_output=True, check=False)


def certify(
    args: argparse.Namespace,
    candidate_path: Path,
    cert_path: Path,
) -> bool:
    if valid_certificate(cert_path):
        return True
    result = run_command(
        [str(args.certifier), str(candidate_path), "--contained", "--cert-out", str(cert_path)]
    )
    if result.returncode == 0:
        return True
    cert_path.unlink(missing_ok=True)
    return False


def tighten_and_certify(
    args: argparse.Namespace,
    raw_path: Path,
    final_path: Path,
    cert_path: Path,
    row: AtlasRow,
) -> bool:
    result = run_command(
        [
            str(args.tightener),
            str(raw_path),
            "--contained",
            "--seconds",
            str(args.tighten_seconds),
            "--seed",
            str(args.seed + row.a_index * 1009 + row.b_index * 9173),
            "--max-a",
            str(row.a_index / args.scale),
            "--max-b",
            str(row.b_index / args.scale),
            "--out",
            str(final_path),
        ]
    )
    if result.returncode != 0:
        final_path.unlink(missing_ok=True)
        return False
    if certify(args, final_path, cert_path):
        return True
    final_path.unlink(missing_ok=True)
    return False


def append_report(path: Path, row: dict[str, object]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    fields = [
        "a",
        "b",
        "lower_before",
        "upper",
        "attempt",
        "count",
        "status",
        "candidate",
        "certificate",
        "source",
        "min_pair_margin",
        "min_containment_margin",
        "max_overlap",
        "max_containment_violation",
    ]
    exists = path.exists()
    with path.open("a", newline="") as file:
        writer = csv.DictWriter(file, fieldnames=fields, lineterminator="\n")
        if not exists:
            writer.writeheader()
        writer.writerow({field: row.get(field, "") for field in fields})


def close_atlas(args: argparse.Namespace) -> None:
    update = run_command(
        [
            str(args.python),
            "scripts/update_atlas_bounds.py",
            "--s-atlas-path",
            str(args.s_atlas_path),
            "--s-cert-dir",
            str(args.s_cert_dir),
            "--source-bounds",
        ]
    )
    if update.returncode != 0:
        raise SystemExit(update.stderr or update.stdout)
    close = run_command(
        [
            str(args.python),
            "scripts/bounds_atlas.py",
            "--s-atlas-path",
            str(args.s_atlas_path),
        ]
    )
    if close.returncode != 0:
        raise SystemExit(close.stderr or close.stdout)


def main() -> None:
    args = parser().parse_args()
    if args.attempts_per_cell <= 0:
        raise SystemExit("--attempts-per-cell must be positive")
    rng = random.Random(args.seed)
    rows = [
        row
        for row in read_s_rows(args.s_atlas_path)
        if args.start_max_side <= row.max_side() <= args.stop_max_side
    ]
    if args.max_cells:
        rows = rows[: args.max_cells]
    sources = load_sources(args)
    print(
        f"campaign rows={len(rows)}, sources={len(sources)}, "
        f"attempts_per_cell={args.attempts_per_cell}",
        flush=True,
    )

    processed = successes = 0
    current_side = None
    side_successes = 0
    lower_updates: dict[tuple[int, int], int] = {}

    for row in rows:
        if current_side is None:
            current_side = row.max_side()
        if row.max_side() != current_side:
            print(
                f"finished max_side={current_side / args.scale:.2f}; "
                f"processed={processed}; certified={successes}",
                flush=True,
            )
            if args.close_each_side and side_successes:
                close_atlas(args)
                sources = load_sources(args)
            current_side = row.max_side()
            side_successes = 0

        lower = max(row.lower, lower_updates.get(row.key(), row.lower))
        if lower >= row.upper:
            continue
        processed += 1
        if args.progress_every and processed % args.progress_every == 0:
            print(
                f"progress processed={processed}/{len(rows)} "
                f"at {grid_text(row.a_index, args.scale)}x"
                f"{grid_text(row.b_index, args.scale)}; certified={successes}",
                flush=True,
            )
        tightened = 0
        for attempt in range(args.attempts_per_cell):
            strategy = rng.random()
            candidate = None
            if strategy < 0.58:
                candidate = candidate_source_only(row, sources, rng, args.scale)
            elif strategy < 0.94:
                candidate = candidate_shelf(row, sources, rng, args.scale)
            else:
                candidate = candidate_axis_grid(row, args.scale)
            if candidate is None:
                continue
            squares, source_label = candidate
            count = len(squares)
            if count <= lower or count > row.upper:
                continue

            width = row.a_index / args.scale
            height = row.b_index / args.scale
            candidate_score = score(squares, width, height)
            if not candidate_score.usable() and (
                args.tighten_seconds <= 0.0
                or tightened >= args.max_tighten_per_cell
                or not candidate_score.promising()
            ):
                continue

            stem = stem_for(row, count, args.seed, attempt, source_label, args.scale)
            candidate_path = args.s_candidate_dir / f"{stem}.json"
            cert_path = args.s_cert_dir / f"{stem}.cert.json"
            payload = candidate_payload(row, squares, source_label, args.scale)
            status = "failed"
            if candidate_score.usable():
                write_json(candidate_path, payload)
                ok = certify(args, candidate_path, cert_path)
                if not ok:
                    candidate_path.unlink(missing_ok=True)
            else:
                tightened += 1
                args.tmp_dir.mkdir(parents=True, exist_ok=True)
                raw_path = args.tmp_dir / f"{stem}.raw.json"
                write_json(raw_path, payload)
                ok = tighten_and_certify(args, raw_path, candidate_path, cert_path, row)
                raw_path.unlink(missing_ok=True)

            if ok:
                status = "certified"
                lower_updates[row.key()] = count
                lower = count
                successes += 1
                side_successes += 1
                sources.append(source_dimensions(SourcePacking(
                    label=stem,
                    source=f"campaign certified target {grid_text(row.a_index, args.scale)}x{grid_text(row.b_index, args.scale)}",
                    squares=tuple(Square(**square) for square in payload["squares"]),
                ), args.scale))

            append_report(
                args.report,
                {
                    "a": grid_text(row.a_index, args.scale),
                    "b": grid_text(row.b_index, args.scale),
                    "lower_before": row.lower,
                    "upper": row.upper,
                    "attempt": attempt,
                    "count": count,
                    "status": status,
                    "candidate": candidate_path,
                    "certificate": cert_path if status == "certified" else "",
                    "source": source_label,
                    "min_pair_margin": candidate_score.min_pair_margin,
                    "min_containment_margin": candidate_score.min_containment_margin,
                    "max_overlap": candidate_score.max_overlap,
                    "max_containment_violation": candidate_score.max_containment_violation,
                },
            )

            if lower >= row.upper:
                break

    if args.close_each_side and side_successes:
        close_atlas(args)
    print(f"processed {processed} cells; certified {successes} new candidates", flush=True)


if __name__ == "__main__":
    main()
