#!/usr/bin/env python3
"""Random greedy search for candidate unavoidable point sets for S_max.

This is an exploratory workbench.  It does not certify the generated point
sets; it only tries to find random contained unit squares avoiding the current
point set.  A run that stops is a candidate for the separate
`certify-unavoidable` tool or for hand proof mining.

There are two families of heuristic here:

* ``center``, ``random``, and ``cover`` construct a set by repeatedly finding a
  sampled square not hit by the current points, then adding a point in it.
* ``delete`` samples many points up front, checks that they hit a large fixed
  pool of sampled squares, then greedily deletes redundant points from a random
  order.  This is a sampled proxy for deletion using an exact unavoidability
  oracle.
"""

from __future__ import annotations

import argparse
import csv
import json
import math
from dataclasses import dataclass
from pathlib import Path
from statistics import median

import numpy as np


DEFAULT_RECTS = (
    (2.0, 2.0),
    (2.71, 2.71),
    (3.0, 3.0),
    (3.79, 3.79),
    (2.5, 3.5),
)


@dataclass
class TrialResult:
    a: float
    b: float
    mode: str
    trial: int
    seed: int
    stopped: bool
    points: np.ndarray
    steps: int
    final_uncovered: int
    atlas_lower: int | None
    atlas_upper: int | None
    strict_a_index: int
    strict_b_index: int
    initial_points: int = 0
    initial_attempts: int = 0
    removal_checks: int = 0
    removed_points: int = 0


def strict_below_index(value: float, scale: int) -> int:
    index = math.floor(value * scale)
    while index >= 0 and index / scale >= value:
        index -= 1
    return index


def read_s_atlas(path: Path) -> dict[tuple[int, int], tuple[int, int]]:
    rows: dict[tuple[int, int], tuple[int, int]] = {}
    if not path.exists():
        return rows
    with path.open(newline="") as file:
        for raw in csv.DictReader(file):
            rows[(int(raw["a_index"]), int(raw["b_index"]))] = (
                int(raw["lower"]),
                int(raw["upper"]),
            )
    return rows


def feasible_thetas(rng: np.random.Generator, count: int, min_side: float) -> np.ndarray:
    if min_side < 1.0:
        return np.empty(0, dtype=np.float64)
    if min_side >= math.sqrt(2):
        return rng.uniform(0.0, math.pi / 2.0, size=count)

    alpha = math.pi / 4.0 - math.acos(min(1.0, min_side / math.sqrt(2)))
    if alpha <= 1.0e-15:
        return np.zeros(count, dtype=np.float64)

    choose_left = rng.random(count) < 0.5
    offsets = rng.uniform(0.0, alpha, size=count)
    return np.where(choose_left, offsets, math.pi / 2.0 - offsets)


def sample_squares(
    a: float, b: float, count: int, rng: np.random.Generator
) -> np.ndarray:
    theta = feasible_thetas(rng, count, min(a, b))
    if theta.size == 0:
        return np.empty((0, 3), dtype=np.float64)
    c = np.cos(theta)
    s = np.sin(theta)
    radius = 0.5 * (c + s)
    width = a - 2.0 * radius
    height = b - 2.0 * radius
    feasible = (width >= -1.0e-12) & (height >= -1.0e-12)
    if not np.any(feasible):
        return np.empty((0, 3), dtype=np.float64)
    theta = theta[feasible]
    radius = radius[feasible]
    width = np.maximum(0.0, width[feasible])
    height = np.maximum(0.0, height[feasible])
    x = radius + rng.random(theta.size) * width
    y = radius + rng.random(theta.size) * height
    return np.column_stack([x, y, theta])


def contains_any_point(squares: np.ndarray, points: np.ndarray) -> np.ndarray:
    if squares.size == 0:
        return np.zeros(0, dtype=bool)
    if points.size == 0:
        return np.zeros(squares.shape[0], dtype=bool)
    c = np.cos(squares[:, 2])[:, None]
    s = np.sin(squares[:, 2])[:, None]
    dx = points[:, 0][None, :] - squares[:, 0][:, None]
    dy = points[:, 1][None, :] - squares[:, 1][:, None]
    along = dx * c + dy * s
    across = -dx * s + dy * c
    inside = (np.abs(along) <= 0.5) & (np.abs(across) <= 0.5)
    return np.any(inside, axis=1)


def count_uncovered_samples(
    a: float,
    b: float,
    points: np.ndarray,
    rng: np.random.Generator,
    sample_size: int,
    batches: int,
    stop_on_first: bool = False,
) -> int:
    total = 0
    for _ in range(batches):
        squares = sample_squares(a, b, sample_size, rng)
        if squares.size == 0:
            continue
        uncovered = int((~contains_any_point(squares, points)).sum())
        total += uncovered
        if stop_on_first and uncovered:
            break
    return total


def point_in_squares(squares: np.ndarray, point: np.ndarray) -> np.ndarray:
    return contains_any_point(squares, point.reshape(1, 2))


def uncovered_pool(
    a: float,
    b: float,
    points: np.ndarray,
    rng: np.random.Generator,
    pool_size: int,
    pool_batches: int,
) -> np.ndarray:
    pools: list[np.ndarray] = []
    for _ in range(pool_batches):
        squares = sample_squares(a, b, pool_size, rng)
        if squares.size == 0:
            continue
        uncovered = squares[~contains_any_point(squares, points)]
        if uncovered.size:
            pools.append(uncovered)
    if not pools:
        return np.empty((0, 3), dtype=np.float64)
    return np.concatenate(pools, axis=0)


def random_point_in_square(square: np.ndarray, rng: np.random.Generator) -> np.ndarray:
    c = math.cos(float(square[2]))
    s = math.sin(float(square[2]))
    along, across = rng.uniform(-0.5, 0.5, size=2)
    return np.array(
        [
            square[0] + along * c - across * s,
            square[1] + along * s + across * c,
        ],
        dtype=np.float64,
    )


def choose_covering_point(
    selected: np.ndarray,
    uncovered: np.ndarray,
    a: float,
    b: float,
    rng: np.random.Generator,
    point_candidates: int,
) -> np.ndarray:
    candidates = [selected[:2].copy()]
    center = np.array([a / 2.0, b / 2.0], dtype=np.float64)
    if point_in_squares(selected.reshape(1, 3), center)[0]:
        candidates.append(center)
    for _ in range(max(0, point_candidates - len(candidates))):
        candidates.append(random_point_in_square(selected, rng))

    candidate_array = np.vstack(candidates)
    best_score = -1
    best = candidate_array[0]
    for candidate in candidate_array:
        score = int(point_in_squares(uncovered, candidate).sum())
        if score > best_score:
            best_score = score
            best = candidate
    return best


def choose_point(
    mode: str,
    selected: np.ndarray,
    uncovered: np.ndarray,
    a: float,
    b: float,
    rng: np.random.Generator,
    point_candidates: int,
) -> np.ndarray:
    if mode == "center":
        return selected[:2].copy()
    if mode == "random":
        return random_point_in_square(selected, rng)
    if mode == "cover":
        return choose_covering_point(selected, uncovered, a, b, rng, point_candidates)
    raise ValueError(f"unknown point mode {mode!r}")


def run_trial(
    a: float,
    b: float,
    mode: str,
    trial: int,
    seed: int,
    atlas_bounds: tuple[int, int] | None,
    strict_indices: tuple[int, int],
    args: argparse.Namespace,
) -> TrialResult:
    rng = np.random.default_rng(seed)
    points = np.empty((0, 2), dtype=np.float64)
    stopped = False
    final_uncovered = -1

    for _ in range(args.max_points):
        uncovered = uncovered_pool(
            a, b, points, rng, args.pool_size, args.pool_batches
        )
        if uncovered.size == 0:
            final = uncovered_pool(
                a, b, points, rng, args.final_probe, args.final_probe_batches
            )
            final_uncovered = int(final.shape[0])
            stopped = final_uncovered == 0
            break
        selected = uncovered[rng.integers(0, uncovered.shape[0])]
        point = choose_point(
            mode, selected, uncovered, a, b, rng, args.point_candidates
        )
        points = np.vstack([points, point])
    else:
        final = uncovered_pool(a, b, points, rng, args.final_probe, 1)
        final_uncovered = int(final.shape[0])

    atlas_lower, atlas_upper = atlas_bounds if atlas_bounds is not None else (None, None)
    return TrialResult(
        a=a,
        b=b,
        mode=mode,
        trial=trial,
        seed=seed,
        stopped=stopped,
        points=points,
        steps=points.shape[0],
        final_uncovered=final_uncovered,
        atlas_lower=atlas_lower,
        atlas_upper=atlas_upper,
        strict_a_index=strict_indices[0],
        strict_b_index=strict_indices[1],
    )


def random_points(
    a: float, b: float, count: int, rng: np.random.Generator
) -> np.ndarray:
    return np.column_stack([rng.random(count) * a, rng.random(count) * b])


def anchor_points(a: float, b: float, grid_size: int) -> np.ndarray:
    if grid_size <= 0:
        return np.empty((0, 2), dtype=np.float64)
    xs = np.linspace(a / (grid_size + 1), a * grid_size / (grid_size + 1), grid_size)
    ys = np.linspace(b / (grid_size + 1), b * grid_size / (grid_size + 1), grid_size)
    return np.array([(x, y) for x in xs for y in ys], dtype=np.float64)


def point_coverage_matrix(squares: np.ndarray, points: np.ndarray) -> np.ndarray:
    if squares.size == 0:
        return np.ones((points.shape[0], 0), dtype=bool)
    return np.vstack([point_in_squares(squares, point) for point in points])


def delete_initial_point_count(
    a: float, b: float, args: argparse.Namespace
) -> int:
    if args.delete_initial_points > 0:
        return args.delete_initial_points
    return max(1, math.ceil(args.delete_density * a * b))


def run_delete_trial(
    a: float,
    b: float,
    trial: int,
    seed: int,
    atlas_bounds: tuple[int, int] | None,
    strict_indices: tuple[int, int],
    args: argparse.Namespace,
) -> TrialResult:
    rng = np.random.default_rng(seed)
    initial_count = delete_initial_point_count(a, b, args)
    attempts = 0
    best_points = np.empty((0, 2), dtype=np.float64)
    best_uncovered = math.inf
    hit_pool = np.empty((0, 3), dtype=np.float64)
    anchors = anchor_points(a, b, args.delete_anchor_grid)
    anchor_count = anchors.shape[0]

    for attempts in range(1, args.delete_initial_attempts + 1):
        hit_pool = sample_squares(a, b, args.delete_square_samples, rng)
        random = random_points(a, b, initial_count, rng)
        points = np.vstack([anchors, random]) if anchors.size else random
        coverage = point_coverage_matrix(hit_pool, points)
        uncovered = int((coverage.sum(axis=0) == 0).sum())
        if uncovered < best_uncovered:
            best_uncovered = uncovered
            best_points = points
        if uncovered == 0:
            break
        if attempts % args.delete_growth_attempts == 0:
            initial_count = min(
                args.delete_max_initial_points,
                max(initial_count + 1, math.ceil(initial_count * args.delete_growth)),
            )
    else:
        final_uncovered = count_uncovered_samples(
            a,
            b,
            best_points,
            rng,
            args.final_probe,
            args.final_probe_batches,
        )
        atlas_lower, atlas_upper = (
            atlas_bounds if atlas_bounds is not None else (None, None)
        )
        return TrialResult(
            a=a,
            b=b,
            mode="delete",
            trial=trial,
            seed=seed,
            stopped=False,
            points=best_points,
            steps=best_points.shape[0],
            final_uncovered=final_uncovered,
            atlas_lower=atlas_lower,
            atlas_upper=atlas_upper,
            strict_a_index=strict_indices[0],
            strict_b_index=strict_indices[1],
            initial_points=best_points.shape[0],
            initial_attempts=attempts,
        )

    points = points.copy()
    coverage = coverage.astype(bool, copy=False)
    cover_counts = coverage.sum(axis=0).astype(np.int32, copy=False)
    keep = np.ones(points.shape[0], dtype=bool)
    removal_checks = 0
    removed_points = 0

    if args.delete_anchor_last and anchor_count:
        random_indices = np.arange(anchor_count, points.shape[0])
        anchor_indices = np.arange(anchor_count)
        order = np.concatenate(
            [rng.permutation(random_indices), rng.permutation(anchor_indices)]
        )
    else:
        order = rng.permutation(points.shape[0])

    for index in order:
        if not keep[index]:
            continue
        covered_by_point = coverage[index]
        removal_checks += 1
        if np.all(cover_counts[covered_by_point] >= 2):
            keep[index] = False
            cover_counts[covered_by_point] -= 1
            removed_points += 1

    points = points[keep]
    final_uncovered = count_uncovered_samples(
        a,
        b,
        points,
        rng,
        args.final_probe,
        args.final_probe_batches,
    )
    stopped = final_uncovered == 0
    atlas_lower, atlas_upper = atlas_bounds if atlas_bounds is not None else (None, None)
    return TrialResult(
        a=a,
        b=b,
        mode="delete",
        trial=trial,
        seed=seed,
        stopped=stopped,
        points=points,
        steps=points.shape[0],
        final_uncovered=final_uncovered,
        atlas_lower=atlas_lower,
        atlas_upper=atlas_upper,
        strict_a_index=strict_indices[0],
        strict_b_index=strict_indices[1],
        initial_points=points.shape[0] + removed_points,
        initial_attempts=attempts,
        removal_checks=removal_checks,
        removed_points=removed_points,
    )


def parse_rect(text: str) -> tuple[float, float]:
    if "x" in text:
        left, right = text.split("x", 1)
    elif "," in text:
        left, right = text.split(",", 1)
    else:
        raise argparse.ArgumentTypeError("rectangles must be formatted as a,b or axb")
    return float(left), float(right)


def result_row(result: TrialResult) -> dict[str, object]:
    improvement = ""
    if result.stopped and result.atlas_upper is not None:
        improvement = result.atlas_upper - result.steps
    return {
        "a": f"{result.a:.6g}",
        "b": f"{result.b:.6g}",
        "mode": result.mode,
        "trial": result.trial,
        "seed": result.seed,
        "stopped": result.stopped,
        "points": result.steps,
        "final_uncovered": result.final_uncovered,
        "strict_a_index": result.strict_a_index,
        "strict_b_index": result.strict_b_index,
        "atlas_lower": "" if result.atlas_lower is None else result.atlas_lower,
        "atlas_upper": "" if result.atlas_upper is None else result.atlas_upper,
        "upper_improvement_if_certified": improvement,
        "initial_points": result.initial_points,
        "initial_attempts": result.initial_attempts,
        "removal_checks": result.removal_checks,
        "removed_points": result.removed_points,
    }


def write_candidate(path: Path, result: TrialResult) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    payload = {
        "a": result.a,
        "b": result.b,
        "source": (
            "heuristic greedy unavoidable set; not certified; "
            f"mode={result.mode}; seed={result.seed}; trial={result.trial}"
        ),
        "points": [
            {"x": float(point[0]), "y": float(point[1])} for point in result.points
        ],
    }
    path.write_text(json.dumps(payload, indent=2) + "\n")


def summarize(results: list[TrialResult]) -> None:
    groups: dict[tuple[float, float, str], list[TrialResult]] = {}
    for result in results:
        groups.setdefault((result.a, result.b, result.mode), []).append(result)

    print("rectangle,mode,stopped,best,median,atlas_upper,improvement_if_certified")
    for (a, b, mode), group in sorted(groups.items()):
        stopped = [result for result in group if result.stopped]
        sizes = [result.steps for result in stopped]
        best = min(sizes) if sizes else ""
        med = median(sizes) if sizes else ""
        atlas_upper = group[0].atlas_upper
        improvement = ""
        if sizes and atlas_upper is not None:
            improvement = atlas_upper - min(sizes)
        print(
            f"{a:.6g}x{b:.6g},{mode},{len(stopped)}/{len(group)},"
            f"{best},{med},{atlas_upper if atlas_upper is not None else ''},{improvement}"
        )


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--rect",
        action="append",
        type=parse_rect,
        help="rectangle as a,b or axb; may be passed repeatedly",
    )
    parser.add_argument(
        "--mode",
        choices=["center", "random", "cover", "delete", "all", "construct"],
        default="cover",
        help=(
            "heuristic to run: center/random/cover construct points; delete "
            "starts dense and removes redundant points; all runs every mode"
        ),
    )
    parser.add_argument("--trials", type=int, default=20)
    parser.add_argument("--max-points", type=int, default=40)
    parser.add_argument("--pool-size", type=int, default=20_000)
    parser.add_argument("--pool-batches", type=int, default=1)
    parser.add_argument("--final-probe", type=int, default=100_000)
    parser.add_argument("--final-probe-batches", type=int, default=1)
    parser.add_argument("--point-candidates", type=int, default=200)
    parser.add_argument(
        "--delete-initial-points",
        type=int,
        default=0,
        help="initial random point count for delete mode; 0 uses delete-density",
    )
    parser.add_argument("--delete-density", type=float, default=12.0)
    parser.add_argument(
        "--delete-anchor-grid",
        type=int,
        default=1,
        help="include this interior grid of deterministic anchor points in delete mode; 1 adds the center",
    )
    parser.add_argument(
        "--delete-anchor-last",
        action=argparse.BooleanOptionalAction,
        default=True,
        help="try deleting random points before deterministic anchors",
    )
    parser.add_argument("--delete-square-samples", type=int, default=100_000)
    parser.add_argument("--delete-initial-attempts", type=int, default=12)
    parser.add_argument("--delete-growth", type=float, default=1.4)
    parser.add_argument("--delete-growth-attempts", type=int, default=3)
    parser.add_argument("--delete-max-initial-points", type=int, default=1_000)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--scale", type=int, default=100)
    parser.add_argument("--s-atlas-path", type=Path, default=Path("atlas/s_bounds.csv"))
    parser.add_argument("--out-dir", type=Path, default=Path("build/greedy_unavoidable"))
    parser.add_argument(
        "--write-candidates",
        action="store_true",
        help="write best stopped candidate for each rectangle/mode under out-dir",
    )
    return parser.parse_args()


def main() -> None:
    args = parse_args()
    rects = args.rect if args.rect else list(DEFAULT_RECTS)
    if args.mode == "all":
        modes = ["center", "random", "cover", "delete"]
    elif args.mode == "construct":
        modes = ["center", "random", "cover"]
    else:
        modes = [args.mode]
    s_atlas = read_s_atlas(args.s_atlas_path)
    args.out_dir.mkdir(parents=True, exist_ok=True)

    results: list[TrialResult] = []
    for a, b in rects:
        strict_indices = (
            strict_below_index(a, args.scale),
            strict_below_index(b, args.scale),
        )
        atlas_bounds = s_atlas.get(strict_indices)
        for mode in modes:
            for trial in range(args.trials):
                seed = args.seed + 1_000_003 * trial + 10_007 * len(results)
                if mode == "delete":
                    result = run_delete_trial(
                        a, b, trial, seed, atlas_bounds, strict_indices, args
                    )
                else:
                    result = run_trial(
                        a, b, mode, trial, seed, atlas_bounds, strict_indices, args
                    )
                results.append(result)

    summary_path = args.out_dir / "summary.csv"
    with summary_path.open("w", newline="") as file:
        writer = csv.DictWriter(file, fieldnames=list(result_row(results[0]).keys()))
        writer.writeheader()
        for result in results:
            writer.writerow(result_row(result))

    if args.write_candidates:
        for (a, b, mode) in sorted({(r.a, r.b, r.mode) for r in results}):
            stopped = [
                result
                for result in results
                if result.a == a and result.b == b and result.mode == mode and result.stopped
            ]
            if not stopped:
                continue
            best = min(stopped, key=lambda result: result.steps)
            stem = f"{a:g}x{b:g}-{mode}-{best.steps}-points".replace(".", "p")
            write_candidate(args.out_dir / f"{stem}.json", best)

    summarize(results)
    print(f"\nwrote {summary_path}")


if __name__ == "__main__":
    main()
