#!/usr/bin/env python3
"""Audit finite-pool extension capacity of S17 MILP cell skeletons.

The weighted-cell MILP can leave a locally feasible low-coverage skeleton with
some outside mass.  This diagnostic asks whether sampled placements from a
finite pool can extend the locally polished skeleton.  It is not a continuum
certificate, but it distinguishes two cases:

* the skeleton is a plausible partial packing that needs a real extension
  argument;
* the skeleton is already isolated from the sampled pool, suggesting a
  completion-capacity cut rather than more weighted-cell cuts.
"""

from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
from typing import Any

import numpy as np


DEFAULT_POOL = Path("build/search/combined-probeholes-cutpool1000-pool-s17.json")
DEFAULT_WEIGHTS = Path(
    "build/unavoidable/weighted-lp-4p6001-fullgrid-probe13-ipm-inset0-cover1-solve.json"
)


def axes(theta: float) -> tuple[np.ndarray, np.ndarray]:
    c = math.cos(theta)
    s = math.sin(theta)
    return np.array([c, s]), np.array([-s, c])


def pair_margin(left: dict[str, float], right: dict[str, float]) -> float:
    lu, lv = axes(left["theta"])
    ru, rv = axes(right["theta"])
    delta = np.array([right["x"] - left["x"], right["y"] - left["y"]])
    return max(
        abs(float(delta @ axis))
        - 0.5 * (abs(float(lu @ axis)) + abs(float(lv @ axis)))
        - 0.5 * (abs(float(ru @ axis)) + abs(float(rv @ axis)))
        for axis in (lu, lv, ru, rv)
    )


def load_pool(path: Path) -> list[dict[str, float]]:
    payload = json.loads(path.read_text())
    return [
        {
            "x": float(row["x"]),
            "y": float(row["y"]),
            "theta": float(row["theta"]) % (0.5 * math.pi),
        }
        for row in payload["squares"]
    ]


def load_weights(path: Path) -> tuple[np.ndarray, np.ndarray]:
    payload = json.loads(path.read_text())
    denominator = float(payload.get("denominator", 1.0))
    points = []
    weights = []
    for point in payload["points"]:
        points.append([float(point["x"]), float(point["y"])])
        if "w" in point:
            weights.append(float(point["w"]))
        else:
            weights.append(float(point["weight_num"]) / denominator)
    return np.array(points, dtype=float), np.array(weights, dtype=float)


def coverage(points: np.ndarray, weights: np.ndarray, row: dict[str, float]) -> float:
    theta = row["theta"]
    c = math.cos(theta)
    s = math.sin(theta)
    dx = points[:, 0] - row["x"]
    dy = points[:, 1] - row["y"]
    inside = (np.abs(dx * c + dy * s) <= 0.5) & (np.abs(-dx * s + dy * c) <= 0.5)
    return float(weights @ inside)


def max_clique(vertices: list[int], adj: list[int]) -> list[int]:
    best: list[int] = []

    def greedy_color(candidates: list[int]) -> tuple[list[int], list[int]]:
        order: list[int] = []
        colors: list[int] = []
        uncolored = candidates[:]
        color = 0
        while uncolored:
            color += 1
            available = uncolored[:]
            used: list[int] = []
            while available:
                v = available.pop()
                used.append(v)
                order.append(v)
                colors.append(color)
                available = [u for u in available if not ((adj[v] >> u) & 1)]
            used_set = set(used)
            uncolored = [v for v in uncolored if v not in used_set]
        return order, colors

    def expand(clique: list[int], candidates: list[int]) -> None:
        nonlocal best
        if not candidates:
            if len(clique) > len(best):
                best = clique[:]
            return
        order, colors = greedy_color(candidates)
        for idx in range(len(order) - 1, -1, -1):
            if len(clique) + colors[idx] <= len(best):
                return
            v = order[idx]
            expand(clique + [v], [u for u in order[:idx] if (adj[v] >> u) & 1])

    expand([], vertices)
    return best


def extension_rows(
    placed: list[dict[str, float]],
    pool: list[dict[str, float]],
    points: np.ndarray,
    weights: np.ndarray,
    tol: float,
) -> list[dict[str, float]]:
    rows = []
    for index, row in enumerate(pool):
        if all(pair_margin(square, row) >= -tol for square in placed):
            copy = dict(row)
            copy["pool_index"] = index
            copy["coverage"] = coverage(points, weights, row)
            rows.append(copy)
    rows.sort(key=lambda row: row["coverage"])
    return rows


def extension_clique(rows: list[dict[str, float]], tol: float) -> list[dict[str, float]]:
    adj = [0] * len(rows)
    for i, left in enumerate(rows):
        for j in range(i + 1, len(rows)):
            if pair_margin(left, rows[j]) >= -tol:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    clique = max_clique(list(range(len(rows))), adj)
    return [rows[i] for i in clique]


def placed_from_solution(solution: list[list[float]]) -> list[dict[str, float]]:
    return [
        {"x": float(x), "y": float(y), "theta": float(theta) % (0.5 * math.pi)}
        for x, y, theta in solution
    ]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("milp_skeletons", type=Path)
    parser.add_argument("--pool", type=Path, default=DEFAULT_POOL)
    parser.add_argument("--weights", type=Path, default=DEFAULT_WEIGHTS)
    parser.add_argument("--tol", type=float, default=1.0e-9)
    parser.add_argument("--keep", type=int, default=20)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    payload = json.loads(args.milp_skeletons.read_text())
    pool = load_pool(args.pool)
    points, weights = load_weights(args.weights)
    rows = []
    for iteration in payload["milp_skeleton_cutting"]["iterations"]:
        feasibility = iteration.get("feasibility")
        if not feasibility or "solution" not in feasibility:
            continue
        placed = placed_from_solution(feasibility["solution"])
        compatible = extension_rows(placed, pool, points, weights, args.tol)
        clique = extension_clique(compatible, args.tol) if compatible else []
        rows.append(
            {
                "iteration": iteration["iteration"],
                "milp_objective": iteration["milp"]["objective"],
                "gap_to_total_weight": iteration["milp"].get("gap_to_total_weight"),
                "selected_indices": iteration.get("selected_indices"),
                "skeleton_min_margin": feasibility.get("min_margin"),
                "compatible_pool_count": len(compatible),
                "min_compatible_coverage": (
                    None if not compatible else compatible[0]["coverage"]
                ),
                "max_extension_clique_size": len(clique),
                "lowest_compatible": compatible[: args.keep],
                "extension_clique": clique,
            }
        )
    result = {
        "milp_skeletons": str(args.milp_skeletons),
        "pool": str(args.pool),
        "weights": str(args.weights),
        "tol": args.tol,
        "pool_count": len(pool),
        "rows": rows,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(result, indent=2) + "\n")
    last = rows[-1] if rows else {}
    print(
        f"wrote {args.out} rows={len(rows)} last_compatible="
        f"{last.get('compatible_pool_count')} last_clique="
        f"{last.get('max_extension_clique_size')}",
        flush=True,
    )


if __name__ == "__main__":
    main()
