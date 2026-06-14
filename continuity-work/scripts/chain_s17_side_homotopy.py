#!/usr/bin/env python3
"""Fixed-side homotopy shrink probe for S17 contained packings.

This is a constructive diagnostic for ``S_max(4.6, 4.6) >= 17``.  Starting
from a valid 17-square packing at a larger side, it repeatedly lowers the side
length, rescales the centers, and polishes the true fixed-side max-min
violation objective.  Unlike the linearized side-continuation scratch script,
this does not preserve a chosen contact chart; it is meant to detect whether a
nearby contact-changing path exists.

The output is numerical search evidence, not a certificate.
"""

from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
from typing import Any

import numpy as np
from scipy.optimize import minimize


N = 17
PI2 = 0.5 * math.pi


def wrap_theta(theta: np.ndarray) -> np.ndarray:
    return np.mod(theta, PI2)


def axes(theta: float) -> tuple[np.ndarray, np.ndarray]:
    c = math.cos(theta)
    s = math.sin(theta)
    return np.array([c, s]), np.array([-s, c])


def unpack(values: np.ndarray) -> np.ndarray:
    squares = values.reshape(N, 3).copy()
    squares[:, 2] = wrap_theta(squares[:, 2])
    return squares


def pair_margin(left: np.ndarray, right: np.ndarray) -> float:
    lu, lv = axes(float(left[2]))
    ru, rv = axes(float(right[2]))
    delta = right[:2] - left[:2]
    return max(
        abs(float(delta @ axis))
        - 0.5 * (abs(float(lu @ axis)) + abs(float(lv @ axis)))
        - 0.5 * (abs(float(ru @ axis)) + abs(float(rv @ axis)))
        for axis in (lu, lv, ru, rv)
    )


def margins(values: np.ndarray, side: float) -> np.ndarray:
    squares = unpack(values)
    rows: list[float] = []
    for i in range(N):
        for j in range(i + 1, N):
            rows.append(pair_margin(squares[i], squares[j]))
    theta = squares[:, 2]
    radius = 0.5 * (np.cos(theta) + np.sin(theta))
    rows.extend(squares[:, 0] - radius)
    rows.extend(side - radius - squares[:, 0])
    rows.extend(squares[:, 1] - radius)
    rows.extend(side - radius - squares[:, 1])
    return np.array(rows, dtype=float)


def objective(values: np.ndarray, side: float) -> float:
    rows = margins(values, side)
    violations = np.maximum(-rows, 0.0)
    return float(
        1000.0 * violations.max(initial=0.0)
        + 150.0 * float(violations @ violations)
        - 0.02 * rows.min(initial=0.0)
    )


def load(path: Path) -> tuple[float, np.ndarray]:
    payload = json.loads(path.read_text())
    squares = np.array(
        [[float(row["x"]), float(row["y"]), float(row["theta"])] for row in payload["squares"]],
        dtype=float,
    )
    if len(squares) != N:
        raise ValueError(f"{path} has {len(squares)} squares, expected {N}")
    squares[:, 2] = wrap_theta(squares[:, 2])
    return float(payload.get("a", payload.get("side", 4.6))), squares.reshape(-1)


def scale_centers(values: np.ndarray, old_side: float, new_side: float) -> np.ndarray:
    squares = unpack(values)
    if old_side <= 0:
        return squares.reshape(-1)
    scale = new_side / old_side
    squares[:, 0] *= scale
    squares[:, 1] *= scale
    return squares.reshape(-1)


def polish(
    start: np.ndarray,
    side: float,
    maxiter: int,
    jitter_count: int,
    jitter_scale: float,
    seed: int,
) -> tuple[np.ndarray, float, float]:
    bounds = [(0.0, side), (0.0, side), (0.0, PI2)] * N
    rng = np.random.default_rng(seed)
    starts = [start]
    for _ in range(jitter_count):
        perturbed = unpack(start)
        noise = rng.normal(scale=jitter_scale, size=perturbed.shape)
        noise[:, 2] *= 0.35
        perturbed += noise
        perturbed[:, 0] = np.clip(perturbed[:, 0], 0.0, side)
        perturbed[:, 1] = np.clip(perturbed[:, 1], 0.0, side)
        perturbed[:, 2] = wrap_theta(perturbed[:, 2])
        starts.append(perturbed.reshape(-1))

    best = start.copy()
    best_objective = objective(best, side)
    best_margin = float(margins(best, side).min(initial=0.0))
    for index, candidate in enumerate(starts):
        current = candidate.copy()
        for method, options in (
            ("L-BFGS-B", {"maxiter": maxiter, "ftol": 1.0e-12, "maxls": 50}),
            ("Powell", {"maxiter": max(100, maxiter // 3), "ftol": 1.0e-12}),
        ):
            result = minimize(
                lambda x, side=side: objective(x, side),
                current,
                method=method,
                bounds=bounds,
                options=options,
            )
            current = np.asarray(result.x, dtype=float)
        score = objective(current, side)
        margin = float(margins(current, side).min(initial=0.0))
        if score < best_objective or margin > best_margin:
            best = current
            best_objective = float(score)
            best_margin = margin
            print(
                f"  polish start={index} side={side:.12g} margin={best_margin:.12g} "
                f"objective={best_objective:.12g}",
                flush=True,
            )
    return best, best_margin, best_objective


def write_witness(path: Path, side: float, values: np.ndarray, source: str) -> None:
    rows = margins(values, side)
    pair_count = N * (N - 1) // 2
    pair = rows[:pair_count]
    containment = rows[pair_count:]
    squares = unpack(values)
    payload = {
        "a": side,
        "b": side,
        "n": N,
        "source": source,
        "contained": True,
        "min_pair_margin": float(pair.min(initial=0.0)),
        "min_containment_margin": float(containment.min(initial=0.0)),
        "max_overlap": float(np.maximum(-pair, 0.0).max(initial=0.0)),
        "max_containment_violation": float(np.maximum(-containment, 0.0).max(initial=0.0)),
        "valid": bool(rows.min(initial=0.0) >= -1.0e-8),
        "squares": [
            {"x": float(x), "y": float(y), "theta": float(theta)}
            for x, y, theta in squares
        ],
    }
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(payload, indent=2) + "\n")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--start", type=Path, required=True)
    parser.add_argument("--target", type=float, default=4.6)
    parser.add_argument("--initial-step", type=float, default=0.01)
    parser.add_argument("--min-step", type=float, default=0.001)
    parser.add_argument("--accept-tol", type=float, default=1.0e-7)
    parser.add_argument("--maxiter", type=int, default=900)
    parser.add_argument("--jitter-count", type=int, default=3)
    parser.add_argument("--jitter-scale", type=float, default=0.01)
    parser.add_argument("--seed", type=int, default=20260614)
    parser.add_argument("--out-prefix", type=Path, default=Path("build/search/s17-side-homotopy"))
    parser.add_argument("--summary-out", type=Path, required=True)
    args = parser.parse_args()

    side, values = load(args.start)
    current_margin = float(margins(values, side).min(initial=0.0))
    if current_margin < -args.accept_tol:
        raise SystemExit(f"start is not feasible enough: margin={current_margin:.12g}")
    step = args.initial_step
    rows: list[dict[str, Any]] = []
    accepted = 0
    best_side = side
    best_values = values.copy()
    print(f"start side={side:.12g} margin={current_margin:.12g}", flush=True)
    while side > args.target + 1.0e-12 and step >= args.min_step:
        trial_side = max(args.target, side - step)
        scaled = scale_centers(values, side, trial_side)
        polished, trial_margin, trial_objective = polish(
            scaled,
            trial_side,
            args.maxiter,
            args.jitter_count,
            args.jitter_scale,
            args.seed + accepted * 1009 + len(rows),
        )
        accepted_trial = trial_margin >= -args.accept_tol
        row = {
            "trial_side": trial_side,
            "step": step,
            "accepted": accepted_trial,
            "min_margin": trial_margin,
            "objective": trial_objective,
        }
        rows.append(row)
        print(
            f"trial side={trial_side:.12g} step={step:.12g} "
            f"margin={trial_margin:.12g} accepted={accepted_trial}",
            flush=True,
        )
        if accepted_trial:
            side = trial_side
            values = polished
            best_side = side
            best_values = polished.copy()
            accepted += 1
            write_witness(
                args.out_prefix.with_name(f"{args.out_prefix.name}-accepted-{accepted:03d}.json"),
                side,
                values,
                f"side homotopy from {args.start}",
            )
            step = min(args.initial_step, step * 1.25)
        else:
            step *= 0.5

    write_witness(
        args.out_prefix.with_name(f"{args.out_prefix.name}-best.json"),
        best_side,
        best_values,
        f"side homotopy best from {args.start}",
    )
    summary = {
        "start": str(args.start),
        "target": args.target,
        "initial_step": args.initial_step,
        "min_step": args.min_step,
        "accept_tolerance": args.accept_tol,
        "maxiter": args.maxiter,
        "jitter_count": args.jitter_count,
        "jitter_scale": args.jitter_scale,
        "accepted_count": accepted,
        "final_side": best_side,
        "target_reached": best_side <= args.target + 1.0e-12,
        "rows": rows,
        "best_witness": str(args.out_prefix.with_name(f"{args.out_prefix.name}-best.json")),
    }
    args.summary_out.parent.mkdir(parents=True, exist_ok=True)
    args.summary_out.write_text(json.dumps(summary, indent=2) + "\n")
    print(
        f"wrote {args.summary_out} accepted={accepted} final_side={best_side:.12g} "
        f"target_reached={summary['target_reached']}",
        flush=True,
    )


if __name__ == "__main__":
    main()
