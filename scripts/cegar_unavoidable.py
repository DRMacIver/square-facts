#!/usr/bin/env python3
"""CEGAR-style search for small unavoidable point sets.

This is a proof-mining workbench for S_max upper bounds.  It keeps a finite
set of sampled contained unit squares, generates candidate points from their
overlap geometry, solves the resulting finite hitting-set problem with SAT,
then looks for missed squares by fresh sampling and by the interval certifier.

The output is still only a candidate until `certify-unavoidable` accepts it.
"""

from __future__ import annotations

import argparse
import csv
import json
import math
import subprocess
from dataclasses import dataclass
from pathlib import Path

import numpy as np

try:
    from pysat.card import CardEnc, EncType
    from pysat.solvers import Solver
except ImportError as error:  # pragma: no cover - exercised only before setup.
    raise SystemExit(
        "PySAT is not installed. Run 'make python-env' or `uv sync`."
    ) from error

from greedy_unavoidable import (
    contains_any_point,
    feasible_thetas,
    parse_rect,
    point_in_squares,
    read_s_atlas,
    sample_squares,
    strict_below_index,
)


DEFAULT_RECTS = ((2.0, 2.0), (1.62, 2.76), (1.8, 2.54), (2.0, 3.0))


@dataclass
class TrialReport:
    a: float
    b: float
    trial: int
    seed: int
    iterations: int
    danger_squares: int
    candidates: int
    points: int
    validation_uncovered: int
    certified: bool
    certifier_status: str
    atlas_upper: int | None
    strict_a_index: int
    strict_b_index: int


def sample_challenge_squares(
    a: float,
    b: float,
    count: int,
    rng: np.random.Generator,
    boundary_fraction: float,
) -> np.ndarray:
    boundary_count = int(round(count * boundary_fraction))
    random_count = max(0, count - boundary_count)
    samples = []
    if random_count:
        samples.append(sample_squares(a, b, random_count, rng))
    if boundary_count:
        theta = feasible_thetas(rng, boundary_count, min(a, b))
        if theta.size:
            c = np.cos(theta)
            s = np.sin(theta)
            radius = 0.5 * (c + s)
            width = np.maximum(0.0, a - 2.0 * radius)
            height = np.maximum(0.0, b - 2.0 * radius)
            x = radius + rng.random(theta.size) * width
            y = radius + rng.random(theta.size) * height
            x_choice = rng.random(theta.size)
            y_choice = rng.random(theta.size)
            x = np.where(x_choice < 0.3, radius, x)
            x = np.where(x_choice > 0.7, a - radius, x)
            y = np.where(y_choice < 0.3, radius, y)
            y = np.where(y_choice > 0.7, b - radius, y)
            samples.append(np.column_stack([x, y, theta]))
    if not samples:
        return np.empty((0, 3), dtype=np.float64)
    return np.concatenate(samples, axis=0)


def square_vertices(square: np.ndarray) -> np.ndarray:
    x, y, theta = square
    axis = np.array([math.cos(theta), math.sin(theta)], dtype=np.float64)
    cross = np.array([-math.sin(theta), math.cos(theta)], dtype=np.float64)
    center = np.array([x, y], dtype=np.float64)
    return np.array(
        [
            center + 0.5 * axis + 0.5 * cross,
            center + 0.5 * axis - 0.5 * cross,
            center - 0.5 * axis - 0.5 * cross,
            center - 0.5 * axis + 0.5 * cross,
        ],
        dtype=np.float64,
    )


def square_edges(square: np.ndarray) -> list[tuple[np.ndarray, np.ndarray]]:
    vertices = square_vertices(square)
    return [
        (vertices[index], vertices[(index + 1) % 4]) for index in range(len(vertices))
    ]


def cross2(left: np.ndarray, right: np.ndarray) -> float:
    return float(left[0] * right[1] - left[1] * right[0])


def segment_intersection(
    p: np.ndarray, p2: np.ndarray, q: np.ndarray, q2: np.ndarray
) -> np.ndarray | None:
    r = p2 - p
    s = q2 - q
    denominator = cross2(r, s)
    if abs(denominator) <= 1.0e-12:
        return None
    qp = q - p
    t = cross2(qp, s) / denominator
    u = cross2(qp, r) / denominator
    if -1.0e-10 <= t <= 1.0 + 1.0e-10 and -1.0e-10 <= u <= 1.0 + 1.0e-10:
        return p + t * r
    return None


def anchor_points(a: float, b: float, grid_size: int) -> np.ndarray:
    if grid_size <= 0:
        return np.empty((0, 2), dtype=np.float64)
    xs = np.linspace(a / (grid_size + 1), a * grid_size / (grid_size + 1), grid_size)
    ys = np.linspace(b / (grid_size + 1), b * grid_size / (grid_size + 1), grid_size)
    return np.array([(x, y) for x in xs for y in ys], dtype=np.float64)


def random_point_in_square(square: np.ndarray, rng: np.random.Generator) -> np.ndarray:
    x, y, theta = square
    axis = np.array([math.cos(theta), math.sin(theta)], dtype=np.float64)
    cross = np.array([-math.sin(theta), math.cos(theta)], dtype=np.float64)
    along, across = rng.uniform(-0.5, 0.5, size=2)
    return np.array([x, y], dtype=np.float64) + along * axis + across * cross


def dedupe_points(points: list[np.ndarray], a: float, b: float, digits: int) -> np.ndarray:
    seen: set[tuple[float, float]] = set()
    kept: list[np.ndarray] = []
    for point in points:
        x = float(point[0])
        y = float(point[1])
        if not (-1.0e-9 <= x <= a + 1.0e-9 and -1.0e-9 <= y <= b + 1.0e-9):
            continue
        x = min(max(x, 0.0), a)
        y = min(max(y, 0.0), b)
        key = (round(x, digits), round(y, digits))
        if key in seen:
            continue
        seen.add(key)
        kept.append(np.array([x, y], dtype=np.float64))
    if not kept:
        return np.empty((0, 2), dtype=np.float64)
    return np.vstack(kept)


def build_candidate_points(
    a: float,
    b: float,
    squares: np.ndarray,
    rng: np.random.Generator,
    args: argparse.Namespace,
) -> np.ndarray:
    points: list[np.ndarray] = []
    points.extend(anchor_points(a, b, args.anchor_grid))
    for square in squares:
        points.append(square[:2].copy())
        if args.include_vertices:
            points.extend(square_vertices(square))
        for _ in range(args.random_points_per_square):
            points.append(random_point_in_square(square, rng))

    if args.pair_intersections and squares.shape[0] >= 2:
        if squares.shape[0] > args.intersection_square_limit:
            indices = rng.choice(
                squares.shape[0], size=args.intersection_square_limit, replace=False
            )
            intersection_squares = squares[indices]
        else:
            intersection_squares = squares
        edges = [square_edges(square) for square in intersection_squares]
        for left in range(len(edges)):
            for right in range(left + 1, len(edges)):
                for p, p2 in edges[left]:
                    for q, q2 in edges[right]:
                        point = segment_intersection(p, p2, q, q2)
                        if point is not None:
                            points.append(point)

    candidates = dedupe_points(points, a, b, args.dedupe_digits)
    if candidates.shape[0] <= args.max_candidates:
        return candidates

    scores = coverage_scores(squares, candidates, args.coverage_chunk)
    chosen = np.argpartition(scores, -args.max_candidates)[-args.max_candidates :]
    selected = candidates[np.sort(chosen)]
    # Keep every finite constraint coverable after pruning.
    missing = squares[~contains_any_point(squares, selected)]
    if missing.size:
        extra = [square[:2].copy() for square in missing]
        selected = dedupe_points(
            [*selected, *extra], a, b, args.dedupe_digits
        )
    return selected


def coverage_scores(
    squares: np.ndarray, candidates: np.ndarray, chunk_size: int
) -> np.ndarray:
    scores = np.zeros(candidates.shape[0], dtype=np.int32)
    for start in range(0, candidates.shape[0], chunk_size):
        chunk = candidates[start : start + chunk_size]
        scores[start : start + chunk.shape[0]] = coverage_matrix(
            squares, chunk
        ).sum(axis=1)
    return scores


def coverage_matrix(squares: np.ndarray, candidates: np.ndarray) -> np.ndarray:
    if candidates.size == 0:
        return np.zeros((0, squares.shape[0]), dtype=bool)
    if squares.size == 0:
        return np.zeros((candidates.shape[0], 0), dtype=bool)
    c = np.cos(squares[:, 2])[None, :]
    s = np.sin(squares[:, 2])[None, :]
    dx = candidates[:, 0][:, None] - squares[:, 0][None, :]
    dy = candidates[:, 1][:, None] - squares[:, 1][None, :]
    along = dx * c + dy * s
    across = -dx * s + dy * c
    return (np.abs(along) <= 0.5 + 1.0e-12) & (np.abs(across) <= 0.5 + 1.0e-12)


def solve_hitting_set(
    squares: np.ndarray, candidates: np.ndarray, args: argparse.Namespace
) -> tuple[np.ndarray, np.ndarray]:
    coverage = coverage_matrix(squares, candidates)
    uncovered_constraints = np.flatnonzero(coverage.sum(axis=0) == 0)
    if uncovered_constraints.size:
        raise RuntimeError(
            f"{uncovered_constraints.size} square constraints have no candidate point"
        )

    clauses = []
    for square_index in range(squares.shape[0]):
        hits = np.flatnonzero(coverage[:, square_index]) + 1
        clauses.append([int(hit) for hit in hits])

    candidate_count = candidates.shape[0]
    max_hits = int(coverage.sum(axis=1).max(initial=1))
    lower = max(1, math.ceil(squares.shape[0] / max_hits))
    upper = min(candidate_count, args.target_points or candidate_count)
    if args.max_solution_points:
        upper = min(upper, args.max_solution_points)

    vars_ = list(range(1, candidate_count + 1))
    for bound in range(lower, upper + 1):
        atmost = []
        if bound < candidate_count:
            atmost = CardEnc.atmost(
                lits=vars_,
                bound=bound,
                top_id=candidate_count,
                encoding=EncType.seqcounter,
            ).clauses
        bootstrap = clauses + atmost
        if args.solver:
            solver = Solver(name=args.solver, bootstrap_with=bootstrap)
        else:
            solver = Solver(bootstrap_with=bootstrap)
        with solver:
            if solver.solve():
                model = set(solver.get_model())
                indices = np.array(
                    [var - 1 for var in vars_ if var in model], dtype=np.int32
                )
                return candidates[indices], coverage[indices]
    raise RuntimeError(f"no finite hitting set found up to {upper} points")


def add_uncovered_samples(
    a: float,
    b: float,
    points: np.ndarray,
    rng: np.random.Generator,
    args: argparse.Namespace,
) -> np.ndarray:
    found: list[np.ndarray] = []
    remaining = args.max_new_squares
    for _ in range(args.validation_batches):
        samples = sample_challenge_squares(
            a, b, args.validation_squares, rng, args.boundary_fraction
        )
        if samples.size == 0:
            continue
        uncovered = samples[~contains_any_point(samples, points)]
        if uncovered.size:
            take = min(remaining, uncovered.shape[0])
            if uncovered.shape[0] > take:
                indices = rng.choice(uncovered.shape[0], size=take, replace=False)
                uncovered = uncovered[indices]
            found.append(uncovered)
            remaining -= take
            if remaining <= 0:
                break
    if not found:
        return np.empty((0, 3), dtype=np.float64)
    return np.concatenate(found, axis=0)


def write_candidate(path: Path, a: float, b: float, points: np.ndarray, source: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    payload = {
        "a": a,
        "b": b,
        "source": source,
        "points": [
            {"x": float(point[0]), "y": float(point[1])} for point in points
        ],
    }
    path.write_text(json.dumps(payload, indent=2) + "\n")


def square_from_failure(path: Path) -> np.ndarray | None:
    if not path.exists():
        return None
    payload = json.loads(path.read_text())
    square = payload.get("midpoint_square", {})
    if not square.get("feasible") or square.get("covered_by_any_point"):
        return None
    return np.array(
        [[float(square["x"]), float(square["y"]), float(square["theta"])]],
        dtype=np.float64,
    )


def run_certifier(
    candidate_path: Path, cert_path: Path, failure_path: Path, args: argparse.Namespace
) -> tuple[bool, str]:
    command = [
        args.cargo,
        "run",
        "--release",
        "--package",
        "square-packing-tools",
        "--bin",
        "certify-unavoidable",
        "--",
        str(candidate_path),
        "--cert-out",
        str(cert_path),
        "--failure-out",
        str(failure_path),
        "--max-nodes",
        str(args.certifier_max_nodes),
        "--max-depth",
        str(args.certifier_max_depth),
    ]
    completed = subprocess.run(command, text=True, capture_output=True, check=False)
    if completed.returncode == 0:
        return True, completed.stdout.strip()
    message = completed.stderr.strip() or completed.stdout.strip()
    return False, message.splitlines()[-1] if message else "certifier failed"


def run_trial(
    a: float,
    b: float,
    trial: int,
    seed: int,
    atlas_upper: int | None,
    strict_indices: tuple[int, int],
    args: argparse.Namespace,
) -> TrialReport:
    rng = np.random.default_rng(seed)
    danger = sample_challenge_squares(
        a, b, args.initial_squares, rng, args.boundary_fraction
    )
    best_points = np.empty((0, 2), dtype=np.float64)
    best_candidates = 0
    validation_uncovered = -1
    certified = False
    certifier_status = ""
    stem = f"{a:g}x{b:g}-trial{trial}-seed{seed}".replace(".", "p")
    candidate_path = args.out_dir / f"{stem}.json"
    cert_path = args.out_dir / f"{stem}.cert.json"
    failure_path = args.out_dir / f"{stem}.failure.json"

    for iteration in range(1, args.iterations + 1):
        candidates = build_candidate_points(a, b, danger, rng, args)
        points, _ = solve_hitting_set(danger, candidates, args)
        best_points = points
        best_candidates = candidates.shape[0]
        uncovered = add_uncovered_samples(a, b, points, rng, args)
        validation_uncovered = int(uncovered.shape[0])
        if uncovered.size:
            danger = np.concatenate([danger, uncovered], axis=0)
            continue

        if args.certify_each or (args.certify_final and iteration == args.iterations):
            write_candidate(
                candidate_path,
                a,
                b,
                points,
                f"cegar unavoidable candidate; seed={seed}; trial={trial}",
            )
            certified, certifier_status = run_certifier(
                candidate_path, cert_path, failure_path, args
            )
            if certified:
                break
            square = square_from_failure(failure_path)
            if square is not None:
                danger = np.concatenate([danger, square], axis=0)
                validation_uncovered = 1
                continue
        else:
            break
    else:
        iteration = args.iterations

    should_write_candidate = bool(
        best_points.size and (args.write_candidates or (args.certify_final and not certified))
    )
    if should_write_candidate:
        write_candidate(
            candidate_path,
            a,
            b,
            best_points,
            f"cegar unavoidable candidate; seed={seed}; trial={trial}",
        )
        if args.certify_final and not certified:
            certified, certifier_status = run_certifier(
                candidate_path, cert_path, failure_path, args
            )

    return TrialReport(
        a=a,
        b=b,
        trial=trial,
        seed=seed,
        iterations=iteration,
        danger_squares=danger.shape[0],
        candidates=best_candidates,
        points=best_points.shape[0],
        validation_uncovered=validation_uncovered,
        certified=certified,
        certifier_status=certifier_status,
        atlas_upper=atlas_upper,
        strict_a_index=strict_indices[0],
        strict_b_index=strict_indices[1],
    )


def report_row(report: TrialReport) -> dict[str, object]:
    improvement = ""
    if report.certified and report.atlas_upper is not None:
        improvement = report.atlas_upper - report.points
    return {
        "a": f"{report.a:.6g}",
        "b": f"{report.b:.6g}",
        "trial": report.trial,
        "seed": report.seed,
        "iterations": report.iterations,
        "danger_squares": report.danger_squares,
        "candidates": report.candidates,
        "points": report.points,
        "validation_uncovered": report.validation_uncovered,
        "certified": report.certified,
        "atlas_upper": "" if report.atlas_upper is None else report.atlas_upper,
        "upper_improvement_if_certified": improvement,
        "strict_a_index": report.strict_a_index,
        "strict_b_index": report.strict_b_index,
        "certifier_status": report.certifier_status,
    }


def summarize(reports: list[TrialReport]) -> None:
    groups: dict[tuple[float, float], list[TrialReport]] = {}
    for report in reports:
        groups.setdefault((report.a, report.b), []).append(report)
    print("rectangle,certified,best,median,atlas_upper,improvement_if_certified")
    for (a, b), group in sorted(groups.items()):
        sizes = [report.points for report in group if report.points]
        certified = [report for report in group if report.certified]
        best = min(sizes) if sizes else ""
        median = float(np.median(sizes)) if sizes else ""
        atlas_upper = group[0].atlas_upper
        improvement = ""
        if certified and atlas_upper is not None:
            improvement = atlas_upper - min(report.points for report in certified)
        print(
            f"{a:.6g}x{b:.6g},{len(certified)}/{len(group)},"
            f"{best},{median},{atlas_upper if atlas_upper is not None else ''},{improvement}"
        )


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--rect",
        action="append",
        type=parse_rect,
        help="rectangle as a,b or axb; may be passed repeatedly",
    )
    parser.add_argument("--trials", type=int, default=3)
    parser.add_argument("--iterations", type=int, default=8)
    parser.add_argument("--initial-squares", type=int, default=300)
    parser.add_argument("--validation-squares", type=int, default=20_000)
    parser.add_argument("--validation-batches", type=int, default=2)
    parser.add_argument("--max-new-squares", type=int, default=150)
    parser.add_argument("--boundary-fraction", type=float, default=0.35)
    parser.add_argument("--anchor-grid", type=int, default=1)
    parser.add_argument("--include-vertices", action=argparse.BooleanOptionalAction, default=True)
    parser.add_argument("--random-points-per-square", type=int, default=1)
    parser.add_argument("--pair-intersections", action=argparse.BooleanOptionalAction, default=True)
    parser.add_argument("--intersection-square-limit", type=int, default=120)
    parser.add_argument("--max-candidates", type=int, default=1_500)
    parser.add_argument("--coverage-chunk", type=int, default=512)
    parser.add_argument("--target-points", type=int, default=0)
    parser.add_argument("--max-solution-points", type=int, default=0)
    parser.add_argument("--dedupe-digits", type=int, default=7)
    parser.add_argument("--solver", default="")
    parser.add_argument("--certify-each", action="store_true")
    parser.add_argument("--certify-final", action=argparse.BooleanOptionalAction, default=True)
    parser.add_argument("--certifier-max-nodes", type=int, default=1_000_000)
    parser.add_argument("--certifier-max-depth", type=int, default=64)
    parser.add_argument("--cargo", default="cargo")
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--scale", type=int, default=100)
    parser.add_argument("--s-atlas-path", type=Path, default=Path("atlas/s_bounds.csv"))
    parser.add_argument("--out-dir", type=Path, default=Path("build/cegar_unavoidable"))
    parser.add_argument("--write-candidates", action="store_true")
    return parser.parse_args()


def main() -> None:
    args = parse_args()
    args.out_dir.mkdir(parents=True, exist_ok=True)
    rects = args.rect if args.rect else list(DEFAULT_RECTS)
    s_atlas = read_s_atlas(args.s_atlas_path)
    reports: list[TrialReport] = []
    for a, b in rects:
        strict_indices = (
            strict_below_index(a, args.scale),
            strict_below_index(b, args.scale),
        )
        atlas_bounds = s_atlas.get(strict_indices)
        atlas_upper = atlas_bounds[1] if atlas_bounds is not None else None
        for trial in range(args.trials):
            seed = args.seed + 1_000_003 * trial + 10_007 * len(reports)
            report = run_trial(a, b, trial, seed, atlas_upper, strict_indices, args)
            reports.append(report)

    summary_path = args.out_dir / "summary.csv"
    with summary_path.open("w", newline="") as file:
        writer = csv.DictWriter(file, fieldnames=list(report_row(reports[0]).keys()))
        writer.writeheader()
        for report in reports:
            writer.writerow(report_row(report))
    summarize(reports)
    print(f"\nwrote {summary_path}")


if __name__ == "__main__":
    main()
