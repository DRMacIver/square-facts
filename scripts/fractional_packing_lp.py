#!/usr/bin/env python3
"""Estimate the fractional packing/piercing LP for contained unit squares.

Primal (packing): maximize the total weight of contained unit squares,
sampled on a (theta, center) grid, subject to total square-weight coverage
at every sampled point being at most 1.

Dual (piercing): minimize total point weight so that every sampled square
has total contained point weight at least 1.

The common optimum estimates nu*(a, b) = tau*(a, b).  If this value is
below 17, a rounded weighted unavoidable set could certify
S_max(4.60, 4.60) <= 16; below 18, <= 17.  Sampling makes this an estimate
only: square sampling lowers the packing value, point sampling weakens the
piercing constraints, so the printed value is a guide, not a bound.
"""

from __future__ import annotations

import argparse
import math

import numpy as np
from scipy import sparse
from scipy.optimize import linprog


def build_squares(a: float, b: float, theta_count: int, center_step: float) -> np.ndarray:
    rows = []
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
        rows.append(
            np.column_stack(
                [gx.ravel(), gy.ravel(), np.full(gx.size, theta)]
            )
        )
    return np.concatenate(rows, axis=0)


def coverage_matrix(
    squares: np.ndarray, points: np.ndarray, block: int = 2000
) -> sparse.csr_matrix:
    blocks = []
    for start in range(0, squares.shape[0], block):
        chunk = squares[start : start + block]
        cos = np.cos(chunk[:, 2])[:, None]
        sin = np.sin(chunk[:, 2])[:, None]
        dx = points[None, :, 0] - chunk[:, None, 0]
        dy = points[None, :, 1] - chunk[:, None, 1]
        along = dx * cos + dy * sin
        across = -dx * sin + dy * cos
        inside = (np.abs(along) <= 0.5) & (np.abs(across) <= 0.5)
        blocks.append(sparse.csr_matrix(inside))
    return sparse.vstack(blocks, format="csr")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--a", type=float, default=4.61)
    parser.add_argument("--b", type=float, default=4.61)
    parser.add_argument("--theta-count", type=int, default=24)
    parser.add_argument("--square-step", type=float, default=0.10)
    parser.add_argument("--point-step", type=float, default=0.07)
    parser.add_argument("--dual-out", type=str, default=None)
    args = parser.parse_args()

    squares = build_squares(args.a, args.b, args.theta_count, args.square_step)
    margin = 0.0
    xs = np.arange(margin, args.a - margin + 1e-9, args.point_step)
    ys = np.arange(margin, args.b - margin + 1e-9, args.point_step)
    gx, gy = np.meshgrid(xs, ys, indexing="ij")
    points = np.column_stack([gx.ravel(), gy.ravel()])

    print(f"squares={squares.shape[0]} points={points.shape[0]}", flush=True)
    matrix = coverage_matrix(squares, points)
    print(f"coverage nonzeros={matrix.nnz}", flush=True)

    # Primal packing LP: max 1.lam  s.t.  matrix.T @ lam <= 1, lam >= 0.
    result = linprog(
        c=-np.ones(squares.shape[0]),
        A_ub=matrix.T,
        b_ub=np.ones(points.shape[0]),
        bounds=(0, None),
        method="highs",
    )
    if not result.success:
        raise SystemExit(f"LP failed: {result.message}")
    value = -result.fun
    print(f"sampled fractional packing value ~= {value:.4f}")

    dual = result.ineqlin.marginals
    weights = -dual
    support = weights > 1e-9
    print(
        f"dual support={int(support.sum())} total weight={weights.sum():.4f} "
        f"max weight={weights.max():.4f}"
    )
    if args.dual_out:
        payload_points = [
            {"x": float(x), "y": float(y), "w": float(w)}
            for (x, y), w in zip(points[support], weights[support])
        ]
        import json

        with open(args.dual_out, "w") as file:
            json.dump(
                {
                    "a": args.a,
                    "b": args.b,
                    "source": "fractional_packing_lp dual",
                    "value": value,
                    "points": payload_points,
                },
                file,
                indent=2,
            )
        print(f"wrote {args.dual_out}")


if __name__ == "__main__":
    main()
