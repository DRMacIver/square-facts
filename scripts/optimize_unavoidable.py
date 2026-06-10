#!/usr/bin/env python3
"""Adversarial optimizer for unavoidable point sets for contained unit squares.

A point set P is unavoidable for the rectangle [0,a] x [0,b] when every unit
square contained in the rectangle contains at least one point of P.  In
center-angle coordinates this is a covering condition: for every angle theta,
the unit squares at angle theta centered at the points of P must cover the
feasible center region

    K(theta) = [r(theta), a - r(theta)] x [r(theta), b - r(theta)],
    r(theta) = (cos theta + sin theta) / 2.

This script searches for point sets minimizing the worst coverage gap

    F(P) = max_{theta, c in K(theta)} min_i ( Linf(R(-theta) (p_i - c)) - 1/2 )

by subgradient descent against an adaptively grown adversarial pool of hard
(c, theta) samples.  A solution with F(P) < 0 is a candidate input for the
separate interval-arithmetic `certify-unavoidable` tool; this script does not
certify anything by itself.
"""

from __future__ import annotations

import argparse
import json
import math
from pathlib import Path

import numpy as np


def feasible_radius(theta: np.ndarray) -> np.ndarray:
    return 0.5 * (np.cos(theta) + np.sin(theta))


def coverage_gaps(
    points: np.ndarray, cx: np.ndarray, cy: np.ndarray, theta: np.ndarray
) -> tuple[np.ndarray, np.ndarray]:
    """Return (gap, nearest_index) for each sample.

    gap > 0 means the square at (cx, cy, theta) avoids every point by that
    Linf margin in its own frame; gap < 0 means it is covered with margin.
    """

    cos = np.cos(theta)[:, None]
    sin = np.sin(theta)[:, None]
    dx = points[None, :, 0] - cx[:, None]
    dy = points[None, :, 1] - cy[:, None]
    along = dx * cos + dy * sin
    across = -dx * sin + dy * cos
    linf = np.maximum(np.abs(along), np.abs(across))
    nearest = np.argmin(linf, axis=1)
    gap = linf[np.arange(linf.shape[0]), nearest] - 0.5
    return gap, nearest


def sweep_violations(
    points: np.ndarray,
    a: float,
    b: float,
    theta_count: int,
    center_step: float,
    keep_gap: float,
) -> tuple[np.ndarray, float]:
    """Scan a (theta, center) grid; return samples with gap > keep_gap and the max gap."""

    worst = -math.inf
    kept: list[np.ndarray] = []
    thetas = (np.arange(theta_count) + 0.5) * (0.5 * math.pi / theta_count)
    for theta in thetas:
        r = float(feasible_radius(np.array([theta]))[0])
        x_low, x_high = r, a - r
        y_low, y_high = r, b - r
        if x_low > x_high or y_low > y_high:
            continue
        nx = max(2, int(math.ceil((x_high - x_low) / center_step)) + 1)
        ny = max(2, int(math.ceil((y_high - y_low) / center_step)) + 1)
        xs = np.linspace(x_low, x_high, nx)
        ys = np.linspace(y_low, y_high, ny)
        grid_x, grid_y = np.meshgrid(xs, ys, indexing="ij")
        cx = grid_x.ravel()
        cy = grid_y.ravel()
        gap, _ = coverage_gaps(points, cx, cy, np.full(cx.shape, theta))
        worst = max(worst, float(gap.max()))
        mask = gap > keep_gap
        if mask.any():
            kept.append(
                np.column_stack(
                    [cx[mask], cy[mask], np.full(int(mask.sum()), theta), gap[mask]]
                )
            )
    if kept:
        samples = np.concatenate(kept, axis=0)
    else:
        samples = np.empty((0, 4))
    return samples, worst


def refine_sample(
    points: np.ndarray, a: float, b: float, sample: np.ndarray, steps: int = 40
) -> np.ndarray:
    """Locally maximize the gap from one (cx, cy, theta) sample by coordinate search."""

    cx, cy, theta = float(sample[0]), float(sample[1]), float(sample[2])
    scale = 0.04
    for _ in range(steps):
        best = None
        for ddx, ddy, ddt in (
            (1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1),
            (1, 1, 0), (1, -1, 0), (-1, 1, 0), (-1, -1, 0),
        ):
            nt = min(max(theta + ddt * scale, 1.0e-9), 0.5 * math.pi - 1.0e-9)
            r = 0.5 * (math.cos(nt) + math.sin(nt))
            nxc = min(max(cx + ddx * scale, r), a - r)
            nyc = min(max(cy + ddy * scale, r), b - r)
            gap, _ = coverage_gaps(
                points, np.array([nxc]), np.array([nyc]), np.array([nt])
            )
            value = float(gap[0])
            if best is None or value > best[0]:
                best = (value, nxc, nyc, nt)
        gap_here, _ = coverage_gaps(
            points, np.array([cx]), np.array([cy]), np.array([theta])
        )
        if best[0] > float(gap_here[0]) + 1.0e-12:
            _, cx, cy, theta = best
        else:
            scale *= 0.5
            if scale < 1.0e-5:
                break
    gap, _ = coverage_gaps(points, np.array([cx]), np.array([cy]), np.array([theta]))
    return np.array([cx, cy, theta, float(gap[0])])


def subgradient_step(
    points: np.ndarray,
    pool: np.ndarray,
    step: float,
    target_gap: float,
) -> np.ndarray:
    """Pull, for each active pool sample, the nearest point toward covering it."""

    active = pool[pool[:, 3] > target_gap] if pool.size else pool
    if not active.size:
        return points
    cx, cy, theta = active[:, 0], active[:, 1], active[:, 2]
    gap, nearest = coverage_gaps(points, cx, cy, theta)
    weights = np.maximum(gap - target_gap, 0.0)
    if weights.max() <= 0.0:
        return points
    cos = np.cos(theta)
    sin = np.sin(theta)
    dx = points[nearest, 0] - cx
    dy = points[nearest, 1] - cy
    along = dx * cos + dy * sin
    across = -dx * sin + dy * cos
    # Subgradient of Linf in the rotated frame: step against the max coordinate.
    use_along = np.abs(along) >= np.abs(across)
    sign_along = np.where(use_along, np.sign(along), 0.0)
    sign_across = np.where(use_along, 0.0, np.sign(across))
    grad_x = sign_along * cos - sign_across * sin
    grad_y = sign_along * sin + sign_across * cos
    moved = points.copy()
    pull = np.zeros_like(points)
    count = np.zeros(points.shape[0])
    np.add.at(pull, nearest, -np.column_stack([grad_x, grad_y]) * weights[:, None])
    np.add.at(count, nearest, weights)
    mask = count > 0
    moved[mask] += step * pull[mask] / count[mask, None]
    return moved


def staggered_rows(n: int, a: float, b: float, rng: np.random.Generator) -> np.ndarray:
    rows = []
    counts = []
    total = 0
    row_count = max(2, int(round(math.sqrt(n))))
    base = n // row_count
    extra = n - base * row_count
    for i in range(row_count):
        count = base + (1 if i < extra else 0)
        counts.append(count)
        total += count
    assert total == n
    points = []
    for i, count in enumerate(counts):
        y = (i + 0.5) * b / row_count
        offset = 0.5 if i % 2 else 0.0
        for j in range(count):
            x = (j + 0.5 + offset * rng.uniform(0.5, 1.0)) * a / (count + 0.5)
            points.append((min(x, a - 1.0e-6), y))
    return np.array(points)


def initial_points(
    mode: str, n: int, a: float, b: float, rng: np.random.Generator
) -> np.ndarray:
    if mode == "grid_plus":
        side = int(math.floor(math.sqrt(n)))
        base = []
        for i in range(side):
            for j in range(side):
                base.append(
                    (
                        a * (i + 0.5 + 0.18 * (j % 2)) / side,
                        b * (j + 0.5) / side,
                    )
                )
        base = base[: min(n, len(base))]
        while len(base) < n:
            base.append((a * rng.uniform(0.3, 0.7), b * rng.uniform(0.3, 0.7)))
        points = np.array(base)
    elif mode == "staggered":
        points = staggered_rows(n, a, b, rng)
    else:
        points = np.column_stack(
            [rng.uniform(0.4, a - 0.4, n), rng.uniform(0.4, b - 0.4, n)]
        )
    points += rng.normal(scale=0.03, size=points.shape)
    return np.clip(points, 0.0, [a, b])


def optimize(
    n: int,
    a: float,
    b: float,
    seed: int,
    iterations: int,
    mode: str,
    target_gap: float,
    log_every: int,
) -> tuple[np.ndarray, float]:
    rng = np.random.default_rng(seed)
    points = initial_points(mode, n, a, b, rng)
    pool = np.empty((0, 4))
    best_points = points.copy()
    best_worst = math.inf
    step = 0.08
    coarse = 0.05

    for iteration in range(iterations):
        samples, worst = sweep_violations(
            points, a, b, theta_count=48, center_step=coarse, keep_gap=target_gap
        )
        if samples.shape[0] > 0:
            order = np.argsort(samples[:, 3])[::-1]
            samples = samples[order[:200]]
            refined = [refine_sample(points, a, b, s, steps=12) for s in samples[:12]]
            samples = np.concatenate([samples, np.array(refined)], axis=0)
            worst = max(worst, float(np.array(refined)[:, 3].max()))
        if pool.size:
            gap, _ = coverage_gaps(points, pool[:, 0], pool[:, 1], pool[:, 2])
            pool[:, 3] = gap
            worst = max(worst, float(gap.max()))
        pool = np.concatenate([pool, samples], axis=0) if samples.size else pool
        if pool.shape[0] > 4000:
            order = np.argsort(pool[:, 3])[::-1]
            pool = pool[order[:2500]]

        if worst < best_worst:
            best_worst = worst
            best_points = points.copy()

        if log_every and iteration % log_every == 0:
            print(
                f"iter={iteration} worst={worst:.5f} best={best_worst:.5f} "
                f"pool={pool.shape[0]} step={step:.4f}",
                flush=True,
            )
        if worst <= target_gap:
            break

        points = subgradient_step(points, pool, step, target_gap)
        points = np.clip(points, 0.0, [a, b])
        step = max(step * 0.997, 0.004)

    return best_points, best_worst


def final_check(points: np.ndarray, a: float, b: float) -> float:
    samples, worst = sweep_violations(
        points, a, b, theta_count=720, center_step=0.008, keep_gap=-1.0
    )
    if samples.shape[0] > 0:
        order = np.argsort(samples[:, 3])[::-1]
        for sample in samples[order[:40]]:
            refined = refine_sample(points, a, b, sample, steps=60)
            worst = max(worst, float(refined[3]))
    return worst


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--a", type=float, default=4.61)
    parser.add_argument("--b", type=float, default=4.61)
    parser.add_argument("--n", type=int, required=True)
    parser.add_argument("--restarts", type=int, default=6)
    parser.add_argument("--iterations", type=int, default=400)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--target-gap", type=float, default=-0.01)
    parser.add_argument("--log-every", type=int, default=50)
    parser.add_argument("--out", type=Path, default=None)
    args = parser.parse_args()

    modes = ["staggered", "grid_plus", "random"]
    best: tuple[np.ndarray, float] | None = None
    for restart in range(args.restarts):
        mode = modes[restart % len(modes)]
        seed = args.seed * 1000 + restart
        points, worst = optimize(
            args.n,
            args.a,
            args.b,
            seed,
            args.iterations,
            mode,
            args.target_gap,
            args.log_every,
        )
        checked = final_check(points, args.a, args.b)
        print(
            f"restart={restart} mode={mode} optimized_worst={worst:.5f} "
            f"fine_check_worst={checked:.5f}",
            flush=True,
        )
        if best is None or checked < best[1]:
            best = (points, checked)
        if checked < args.target_gap:
            break

    points, worst = best
    print(f"final worst gap {worst:.6f} for n={args.n}")
    if args.out is not None:
        payload = {
            "a": args.a,
            "b": args.b,
            "source": (
                f"optimize_unavoidable:n={args.n},seed={args.seed},"
                f"fine_check_worst={worst:.6f}"
            ),
            "points": [
                {"x": round(float(x), 6), "y": round(float(y), 6)}
                for x, y in points
            ],
        }
        args.out.parent.mkdir(parents=True, exist_ok=True)
        with args.out.open("w") as file:
            json.dump(payload, file, indent=2)
        print(f"wrote {args.out}")


if __name__ == "__main__":
    main()
