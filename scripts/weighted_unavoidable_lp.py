#!/usr/bin/env python3
"""Cutting-plane LP search for weighted unavoidable point sets.

Fix a finite candidate point grid.  Repeatedly:

* solve the LP minimizing total point weight subject to every square in the
  current cut pool containing total weight at least ``--coverage`` (counting
  a point only when it lies inside the square with Linf margin ``--inset``
  in the square frame, so a later interval certifier has room), then
* sweep (theta, center) space for contained squares whose margin-inset
  coverage falls below the requirement, and add them as new cuts.

Terminates when the sweep finds no square below ``--coverage`` minus a small
tolerance.  The result is a weighted point set whose total weight bounds
S_max(a', b') for a' < a, b' < b from above by floor(total weight), subject
to separate rigorous certification.
"""

from __future__ import annotations

import argparse
import json
import math
from pathlib import Path

import numpy as np
from scipy import sparse
from scipy.optimize import linprog


def coverage_of(
    points: np.ndarray,
    weights: np.ndarray,
    cx: np.ndarray,
    cy: np.ndarray,
    theta: np.ndarray,
    inset: float,
    block: int = 20000,
) -> np.ndarray:
    out = np.empty(cx.shape[0])
    for start in range(0, cx.shape[0], block):
        end = start + block
        cos = np.cos(theta[start:end])[:, None]
        sin = np.sin(theta[start:end])[:, None]
        dx = points[None, :, 0] - cx[start:end, None]
        dy = points[None, :, 1] - cy[start:end, None]
        along = dx * cos + dy * sin
        across = -dx * sin + dy * cos
        inside = (np.abs(along) <= 0.5 - inset) & (np.abs(across) <= 0.5 - inset)
        out[start:end] = inside @ weights
    return out


def sweep_low_coverage(
    points: np.ndarray,
    weights: np.ndarray,
    a: float,
    b: float,
    inset: float,
    requirement: float,
    theta_count: int,
    center_step: float,
    cap: int,
    local_minima_only: bool = False,
    random_per_slice: int = 0,
    rng: np.random.Generator | None = None,
) -> tuple[np.ndarray, float]:
    kept = []
    worst = math.inf
    thetas = (np.arange(theta_count) + 0.5) * (0.5 * math.pi / theta_count)
    for theta in thetas:
        r = 0.5 * (math.cos(theta) + math.sin(theta))
        x_low, x_high = r, a - r
        y_low, y_high = r, b - r
        if x_low > x_high or y_low > y_high:
            continue
        nx = max(2, int(math.ceil((x_high - x_low) / center_step)) + 1)
        ny = max(2, int(math.ceil((y_high - y_low) / center_step)) + 1)
        xs = np.linspace(x_low, x_high, nx)
        ys = np.linspace(y_low, y_high, ny)
        gx, gy = np.meshgrid(xs, ys, indexing="ij")
        cx = gx.ravel()
        cy = gy.ravel()
        cover = coverage_of(
            points, weights, cx, cy, np.full(cx.shape, theta), inset
        )
        worst = min(worst, float(cover.min()))
        mask = cover < requirement
        if local_minima_only and mask.any():
            # Keep samples that are weak local minima of coverage within the
            # slice grid (padding with +inf at the boundary), so each violated
            # valley contributes a representative cut, plus a few random
            # violated samples per slice so flat plateaus of equal coverage
            # still accumulate diverse constraints across rounds.
            grid = cover.reshape(nx, ny)
            padded = np.full((nx + 2, ny + 2), np.inf)
            padded[1:-1, 1:-1] = grid
            is_min = np.ones((nx, ny), dtype=bool)
            for dx in (-1, 0, 1):
                for dy in (-1, 0, 1):
                    if dx == 0 and dy == 0:
                        continue
                    is_min &= grid <= padded[1 + dx : nx + 1 + dx, 1 + dy : ny + 1 + dy]
            minima_mask = mask & is_min.ravel()
            if random_per_slice > 0 and rng is not None:
                violated = np.flatnonzero(mask)
                chosen = rng.choice(
                    violated,
                    size=min(random_per_slice, violated.size),
                    replace=False,
                )
                minima_mask[chosen] = True
            mask = minima_mask
        if mask.any():
            kept.append(
                np.column_stack(
                    [cx[mask], cy[mask], np.full(int(mask.sum()), theta), cover[mask]]
                )
            )
    if kept:
        cuts = np.concatenate(kept, axis=0)
        if cuts.shape[0] > cap:
            order = np.argsort(cuts[:, 3])
            cuts = cuts[order[:cap]]
    else:
        cuts = np.empty((0, 4))
    return cuts, worst


def refine_low_coverage(
    points: np.ndarray,
    weights: np.ndarray,
    a: float,
    b: float,
    inset: float,
    sample: np.ndarray,
    steps: int = 50,
) -> np.ndarray:
    cx, cy, theta = float(sample[0]), float(sample[1]), float(sample[2])
    scale = 0.03
    def value(x, y, t):
        return float(
            coverage_of(points, weights, np.array([x]), np.array([y]), np.array([t]), inset)[0]
        )
    current = value(cx, cy, theta)
    for _ in range(steps):
        best = None
        for ddx, ddy, ddt in (
            (1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1),
            (1, 1, 0), (1, -1, 0), (-1, 1, 0), (-1, -1, 0),
        ):
            nt = min(max(theta + ddt * scale, 1.0e-9), 0.5 * math.pi - 1.0e-9)
            r = 0.5 * (math.cos(nt) + math.sin(nt))
            nx = min(max(cx + ddx * scale, r), a - r)
            ny = min(max(cy + ddy * scale, r), b - r)
            v = value(nx, ny, nt)
            if best is None or v < best[0]:
                best = (v, nx, ny, nt)
        if best[0] < current - 1.0e-12:
            current, cx, cy, theta = best
        else:
            scale *= 0.5
            if scale < 1.0e-5:
                break
    return np.array([cx, cy, theta, current])


def candidate_points(a: float, b: float, step: float, margin: float) -> np.ndarray:
    xs = np.arange(margin, a - margin + 1e-9, step)
    ys = np.arange(margin, b - margin + 1e-9, step)
    gx, gy = np.meshgrid(xs, ys, indexing="ij")
    return np.column_stack([gx.ravel(), gy.ravel()])


def cut_matrix(
    points: np.ndarray, cuts: np.ndarray, inset: float
) -> sparse.csr_matrix:
    cos = np.cos(cuts[:, 2])[:, None]
    sin = np.sin(cuts[:, 2])[:, None]
    dx = points[None, :, 0] - cuts[:, None, 0]
    dy = points[None, :, 1] - cuts[:, None, 1]
    along = dx * cos + dy * sin
    across = -dx * sin + dy * cos
    inside = (np.abs(along) <= 0.5 - inset) & (np.abs(across) <= 0.5 - inset)
    return sparse.csr_matrix(inside.astype(np.float64))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--a", type=float, default=4.61)
    parser.add_argument("--b", type=float, default=4.61)
    parser.add_argument("--grid-step", type=float, default=0.1)
    parser.add_argument("--grid-margin", type=float, default=0.3)
    parser.add_argument("--inset", type=float, default=0.004)
    parser.add_argument("--coverage", type=float, default=1.01)
    parser.add_argument("--rounds", type=int, default=60)
    parser.add_argument("--theta-count", type=int, default=180)
    parser.add_argument("--center-step", type=float, default=0.02)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--extra-support", type=Path, default=None,
                        help="JSON with additional candidate points")
    parser.add_argument("--extra-cuts", type=Path, default=None,
                        help="JSON list of [cx, cy, theta] squares to add as cuts")
    parser.add_argument("--load-cuts", type=Path, default=None,
                        help="npz cut pool from a previous run")
    parser.add_argument("--save-cuts", type=Path, default=None,
                        help="write the final cut pool to this npz path")
    args = parser.parse_args()

    rng = np.random.default_rng(0)
    points = candidate_points(args.a, args.b, args.grid_step, args.grid_margin)
    if args.extra_support is not None:
        with args.extra_support.open() as file:
            extra = json.load(file)
        more = np.array([[p["x"], p["y"]] for p in extra["points"]])
        points = np.concatenate([points, more], axis=0)
    print(f"candidate points: {points.shape[0]}", flush=True)

    # Seed cuts from a coarse sweep against uniform tiny weights.
    weights = np.full(points.shape[0], 1.0e-6)
    cuts, _ = sweep_low_coverage(
        points, weights, args.a, args.b, args.inset,
        requirement=math.inf, theta_count=24, center_step=0.12, cap=4000,
    )
    if args.load_cuts is not None:
        loaded = np.load(args.load_cuts)["cuts"]
        cuts = np.concatenate([cuts, loaded], axis=0)
        print(f"loaded {loaded.shape[0]} cuts from {args.load_cuts}", flush=True)
    if args.extra_cuts is not None:
        with args.extra_cuts.open() as file:
            rows = json.load(file)
        extra = np.array([[row[0], row[1], row[2], 0.0] for row in rows])
        if extra.size:
            cuts = np.concatenate([cuts, extra], axis=0)
        print(f"added {extra.shape[0]} extra cuts", flush=True)
    print(f"seed cuts: {cuts.shape[0]}", flush=True)

    total = math.inf
    for round_index in range(args.rounds):
        matrix = cut_matrix(points, cuts, args.inset)
        result = linprog(
            c=np.ones(points.shape[0]),
            A_ub=-matrix,
            b_ub=-np.full(cuts.shape[0], args.coverage),
            bounds=(0, None),
            method="highs",
        )
        if not result.success:
            raise SystemExit(f"LP failed in round {round_index}: {result.message}")
        weights = result.x
        total = float(weights.sum())

        new_cuts, worst = sweep_low_coverage(
            points, weights, args.a, args.b, args.inset,
            requirement=args.coverage - 1.0e-6,
            theta_count=args.theta_count,
            center_step=args.center_step,
            cap=3000,
            local_minima_only=True,
            random_per_slice=4,
            rng=rng,
        )
        if new_cuts.shape[0] > 0:
            refined = [
                refine_low_coverage(points, weights, args.a, args.b, args.inset, s)
                for s in new_cuts[np.argsort(new_cuts[:, 3])[:16]]
            ]
            refined = np.array(refined)
            worst = min(worst, float(refined[:, 3].min()))
            new_cuts = np.concatenate([new_cuts, refined], axis=0)
        support = int((weights > 1e-8).sum())
        print(
            f"round={round_index} total_weight={total:.4f} support={support} "
            f"cuts={cuts.shape[0]} new={new_cuts.shape[0]} sweep_min={worst:.5f}",
            flush=True,
        )
        if new_cuts.shape[0] == 0:
            print("no violated cuts; converged")
            break
        cuts = np.concatenate([cuts, new_cuts], axis=0)
        # Deduplicate cuts that coincide at sweep resolution so repeated
        # plateau samples do not bloat the LP without constraining it.
        keys = np.round(cuts[:, :3] / 1.0e-6).astype(np.int64)
        _, unique_index = np.unique(keys, axis=0, return_index=True)
        cuts = cuts[np.sort(unique_index)]

    if args.save_cuts is not None:
        args.save_cuts.parent.mkdir(parents=True, exist_ok=True)
        np.savez_compressed(args.save_cuts, cuts=cuts)
        print(f"saved {cuts.shape[0]} cuts to {args.save_cuts}", flush=True)

    support_mask = weights > 1e-8
    payload = {
        "a": args.a,
        "b": args.b,
        "source": (
            f"weighted_unavoidable_lp:grid={args.grid_step},inset={args.inset},"
            f"coverage={args.coverage},total={total:.4f}"
        ),
        "total_weight": total,
        "coverage_requirement": args.coverage,
        "inset": args.inset,
        "points": [
            {"x": float(x), "y": float(y), "w": float(w)}
            for (x, y), w in zip(points[support_mask], weights[support_mask])
        ],
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    with args.out.open("w") as file:
        json.dump(payload, file, indent=2)
    print(f"wrote {args.out} (total weight {total:.4f}, support {support_mask.sum()})")


if __name__ == "__main__":
    main()
