#!/usr/bin/env python3
"""Polish a candidate unavoidable point set with smoothed minimax descent.

Reads a candidate JSON (same shape as `s_witnesses/unavoidable_inputs/*.json`),
then repeats:

* sweep a (theta, center) grid and keep every sample whose coverage gap is
  above a watermark (so the active surface *and* the nearly-active surface
  both constrain the step), and
* take a proximally regularized L-BFGS-B step on a soft maximum of soft
  minimum Linf margins over those samples, with analytic gradients.

The smoothing exponents increase on a schedule, so late rounds approach the
true minimax objective, while the proximal term keeps each step from tearing
open holes far from the sampled surface.  Success means the fine-sweep worst
gap drops below ``--target-gap`` (negative).  The result still needs the
separate interval `certify-unavoidable` tool.
"""

from __future__ import annotations

import argparse
import json
import math
from pathlib import Path

import numpy as np
from scipy.optimize import minimize

from optimize_unavoidable import coverage_gaps, refine_sample, sweep_violations


def smoothed_objective(
    params: np.ndarray,
    pool: np.ndarray,
    anchor: np.ndarray,
    proximal: float,
    beta_min: float,
    beta_max: float,
) -> tuple[float, np.ndarray]:
    points = params.reshape(-1, 2)
    cx, cy, theta = pool[:, 0], pool[:, 1], pool[:, 2]
    cos = np.cos(theta)[:, None]
    sin = np.sin(theta)[:, None]
    dx = points[None, :, 0] - cx[:, None]
    dy = points[None, :, 1] - cy[:, None]
    along = dx * cos + dy * sin
    across = -dx * sin + dy * cos
    abs_along = np.abs(along)
    abs_across = np.abs(across)
    linf = np.maximum(abs_along, abs_across)

    # Soft minimum over points for each pool sample.
    scaled = -beta_min * linf
    shift = scaled.max(axis=1, keepdims=True)
    weights = np.exp(scaled - shift)
    weight_sum = weights.sum(axis=1, keepdims=True)
    weights /= weight_sum
    softmin = -(shift[:, 0] + np.log(weight_sum[:, 0])) / beta_min
    gaps = softmin - 0.5

    # Soft maximum over pool samples.
    scaled_max = beta_max * gaps
    shift_max = scaled_max.max()
    sample_weights = np.exp(scaled_max - shift_max)
    sample_sum = sample_weights.sum()
    value = (shift_max + math.log(sample_sum)) / beta_max
    sample_weights /= sample_sum

    # Gradient: dvalue/dm_ij = sample_weights[j] * weights[j, i] on the active
    # branch of the Linf maximum.
    coefficient = sample_weights[:, None] * weights
    use_along = abs_along >= abs_across
    sign_along = np.where(use_along, np.sign(along), 0.0)
    sign_across = np.where(use_along, 0.0, np.sign(across))
    grad_x = coefficient * (sign_along * cos - sign_across * sin)
    grad_y = coefficient * (sign_along * sin + sign_across * cos)
    gradient = np.column_stack([grad_x.sum(axis=0), grad_y.sum(axis=0)]).reshape(-1)

    drift = params - anchor.reshape(-1)
    value += proximal * float(drift @ drift)
    gradient += 2.0 * proximal * drift
    return value, gradient


def collect_pool(
    points: np.ndarray,
    a: float,
    b: float,
    theta_count: int,
    center_step: float,
    watermark: float,
    cap: int,
    refine_top: int,
    rng: np.random.Generator,
) -> tuple[np.ndarray, float]:
    samples, worst = sweep_violations(
        points, a, b, theta_count=theta_count, center_step=center_step,
        keep_gap=watermark,
    )
    refined_rows = []
    if samples.shape[0] > 0:
        order = np.argsort(samples[:, 3])[::-1]
        samples = samples[order]
        for sample in samples[:refine_top]:
            refined = refine_sample(points, a, b, sample, steps=40)
            refined_rows.append(refined)
            worst = max(worst, float(refined[3]))
        if samples.shape[0] > cap:
            keep = np.concatenate(
                [
                    np.arange(cap // 2),
                    rng.choice(
                        np.arange(cap // 2, samples.shape[0]),
                        size=cap - cap // 2,
                        replace=False,
                    ),
                ]
            )
            samples = samples[keep]
    if refined_rows:
        samples = np.concatenate([samples, np.array(refined_rows)], axis=0)
    return samples, worst


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--rounds", type=int, default=60)
    parser.add_argument("--target-gap", type=float, default=-0.01)
    parser.add_argument("--theta-count", type=int, default=96)
    parser.add_argument("--center-step", type=float, default=0.03)
    parser.add_argument("--watermark", type=float, default=-0.2)
    parser.add_argument("--pool-cap", type=int, default=40000)
    parser.add_argument("--proximal", type=float, default=3.0)
    parser.add_argument("--seed", type=int, default=0)
    args = parser.parse_args()

    with args.input.open() as file:
        payload = json.load(file)
    a = float(payload["a"])
    b = float(payload["b"])
    points = np.array([[p["x"], p["y"]] for p in payload["points"]], dtype=np.float64)
    rng = np.random.default_rng(args.seed)

    best_points = points.copy()
    best_worst = math.inf
    beta_min, beta_max = 80.0, 160.0
    stall = 0

    for round_index in range(args.rounds):
        pool, worst = collect_pool(
            points,
            a,
            b,
            theta_count=args.theta_count,
            center_step=args.center_step,
            watermark=args.watermark,
            cap=args.pool_cap,
            refine_top=24,
            rng=rng,
        )
        if worst < best_worst:
            best_worst = worst
            best_points = points.copy()
            stall = 0
        else:
            stall += 1
        print(
            f"round={round_index} worst={worst:.6f} best={best_worst:.6f} "
            f"pool={pool.shape[0]} beta=({beta_min:.0f},{beta_max:.0f}) stall={stall}",
            flush=True,
        )
        if worst <= args.target_gap:
            break
        if stall >= 12:
            # Restart the descent from the best configuration seen so far.
            points = best_points + rng.normal(scale=0.01, size=best_points.shape)
            stall = 0
            continue

        result = minimize(
            smoothed_objective,
            points.reshape(-1),
            args=(pool, points.copy(), args.proximal, beta_min, beta_max),
            jac=True,
            method="L-BFGS-B",
            bounds=[(0.0, a if i % 2 == 0 else b) for i in range(points.size)],
            options={"maxiter": 80},
        )
        points = result.x.reshape(-1, 2)
        beta_min = min(beta_min * 1.06, 600.0)
        beta_max = min(beta_max * 1.06, 1200.0)

    samples, worst = sweep_violations(
        best_points, a, b, theta_count=360, center_step=0.01, keep_gap=-1.0
    )
    if samples.shape[0] > 0:
        order = np.argsort(samples[:, 3])[::-1]
        for sample in samples[order[:60]]:
            refined = refine_sample(best_points, a, b, sample, steps=60)
            worst = max(worst, float(refined[3]))
    print(f"final fine-check worst gap {worst:.6f}")

    payload = {
        "a": a,
        "b": b,
        "source": f"polish_unavoidable:{args.input.name},fine_check_worst={worst:.6f}",
        "points": [
            {"x": round(float(x), 6), "y": round(float(y), 6)} for x, y in best_points
        ],
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    with args.out.open("w") as file:
        json.dump(payload, file, indent=2)
    print(f"wrote {args.out}")


if __name__ == "__main__":
    main()
