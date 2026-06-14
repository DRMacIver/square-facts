#!/usr/bin/env python3
"""Cut spurious S17 adaptive-cell LP skeletons.

``lp_s17_adaptive_cell_cover.py`` shows that incompatible-family cuts are much
stronger than pairwise cuts, but the selected low-coverage cells can still be a
spurious skeleton: pairwise padded compatibility does not imply that the cell
boxes contain a single jointly compatible placement choice.

This diagnostic iterates:

1. solve the family-cut LP at a fixed outside coverage floor;
2. take the integral selected cell skeleton;
3. use a local SLSQP feasibility polish inside the selected cell boxes;
4. if the skeleton still has a negative separating margin, add the no-good cut
   ``sum selected_cells <= len(selected_cells) - 1`` and resolve.

The local polish is not a proof.  The point is to identify whether the weighted
cell route is blocked by real low-coverage motifs or by spurious interval-cell
cliques that should later be replaced by rigorous joint-realizability cuts.
"""

from __future__ import annotations

import argparse
import json
import random
from pathlib import Path
from typing import Any

import numpy as np
from scipy.optimize import minimize

from lp_s17_adaptive_cell_cover import (
    DEFAULT_WEIGHTS,
    axes,
    load_total_weight,
    maximal_cliques,
    payload_incompatibility,
    rows_from_family_cuts,
    rows_from_joint_cuts,
    solve_floor_lp,
)


def pair_margin_values(left: np.ndarray, right: np.ndarray) -> np.ndarray:
    lu, lv = axes(float(left[2]))
    ru, rv = axes(float(right[2]))
    delta = np.array([right[0] - left[0], right[1] - left[1]])
    margins = []
    for axis in (lu, lv, ru, rv):
        dist = abs(float(delta @ axis))
        lr = 0.5 * (abs(float(lu @ axis)) + abs(float(lv @ axis)))
        rr = 0.5 * (abs(float(ru @ axis)) + abs(float(rv @ axis)))
        margins.append(dist - lr - rr)
    return np.array(margins)


def skeleton_margins(z: np.ndarray, count: int) -> np.ndarray:
    arr = z.reshape((count, 3))
    margins = []
    for i in range(count):
        for j in range(i + 1, count):
            margins.append(float(np.max(pair_margin_values(arr[i], arr[j]))))
    return np.array(margins)


def check_skeleton(
    cells: list[dict[str, Any]],
    indices: list[int],
    starts: int,
    seed: int,
) -> dict[str, Any]:
    selected = [cells[i] for i in indices]
    count = len(selected)
    center = np.array(
        [[cell["x"], cell["y"], cell["theta"]] for cell in selected], dtype=float
    ).reshape(-1)
    bounds = []
    for cell in selected:
        bounds.extend(
            [
                (cell["x"] - cell["xy_radius"], cell["x"] + cell["xy_radius"]),
                (cell["y"] - cell["xy_radius"], cell["y"] + cell["xy_radius"]),
                (
                    cell["theta"] - cell["theta_radius"],
                    cell["theta"] + cell["theta_radius"],
                ),
            ]
        )

    def objective(z: np.ndarray) -> float:
        margins = skeleton_margins(z, count)
        return float(np.sum(np.maximum(0.0, -margins + 1.0e-6) ** 2))

    rng = random.Random(seed)
    start_points = [center]
    for _ in range(starts):
        start_points.append(np.array([rng.uniform(lo, hi) for lo, hi in bounds]))

    best: dict[str, Any] | None = None
    for start_index, start in enumerate(start_points):
        result = minimize(
            objective,
            start,
            method="SLSQP",
            bounds=bounds,
            options={"maxiter": 2000, "ftol": 1.0e-12, "disp": False},
        )
        margins = skeleton_margins(result.x, count)
        row = {
            "start_index": start_index,
            "success": bool(result.success),
            "message": result.message,
            "objective": float(result.fun),
            "min_margin": float(np.min(margins)),
            "negative_pair_count": int(np.sum(margins < 0.0)),
            "solution": result.x.reshape((count, 3)).tolist(),
        }
        if best is None or row["min_margin"] > best["min_margin"]:
            best = row
    assert best is not None
    return best


def no_good_row(indices: list[int], variable_count: int) -> np.ndarray:
    row = np.zeros(variable_count + 1)
    for index in indices:
        row[index] = 1.0
    return row


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compatibility", type=Path)
    parser.add_argument("--weights", type=Path, default=DEFAULT_WEIGHTS)
    parser.add_argument("--outside-floor", type=float, default=1.267)
    parser.add_argument("--target", type=int, default=17)
    parser.add_argument("--max-iterations", type=int, default=12)
    parser.add_argument("--starts", type=int, default=8)
    parser.add_argument("--seed", type=int, default=12345)
    parser.add_argument("--feasible-tol", type=float, default=1.0e-5)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    payload = json.loads(args.compatibility.read_text())
    cells = payload["cells"]
    total_weight = load_total_weight(args.weights)
    incompat = payload_incompatibility(payload, cells)
    family_cliques = maximal_cliques(incompat)
    rows, rhs = rows_from_family_cuts(family_cliques, len(cells))
    joint_rows, joint_rhs = rows_from_joint_cuts(payload, len(cells))
    rows.extend(joint_rows)
    rhs.extend(joint_rhs)

    iterations = []
    status = "max_iterations"
    for iteration in range(args.max_iterations):
        lp_row = solve_floor_lp(cells, rows, rhs, args.outside_floor, args.target)
        if not lp_row.get("success"):
            status = "lp_failed"
            iterations.append({"iteration": iteration, "lp": lp_row})
            break
        lp_row["gap_to_total_weight"] = float(lp_row["objective"] - total_weight)
        lp_row["beats_total_weight"] = bool(lp_row["objective"] > total_weight)
        selected = [
            int(row["cell_index"])
            for row in lp_row["selected"]
            if row["mass"] > 1.0 - 1.0e-7
        ]
        record: dict[str, Any] = {"iteration": iteration, "lp": lp_row}
        if lp_row["objective"] > total_weight:
            status = "lp_beats_total_weight"
            iterations.append(record)
            break
        if lp_row["fractional_cell_count"] != 0:
            status = "fractional_solution"
            iterations.append(record)
            break
        feasibility = check_skeleton(
            cells,
            selected,
            starts=args.starts,
            seed=args.seed + iteration,
        )
        record["selected_indices"] = selected
        record["feasibility"] = feasibility
        iterations.append(record)
        if feasibility["min_margin"] >= -args.feasible_tol:
            status = "locally_feasible_skeleton"
            break
        rows.append(no_good_row(selected, len(cells)))
        rhs.append(float(len(selected) - 1))

    result = {
        "compatibility": str(args.compatibility),
        "weights": str(args.weights),
        "target": args.target,
        "outside_floor": args.outside_floor,
        "total_weight": total_weight,
        "initial_family_cut_count": len(family_cliques),
        "initial_family_cut_sizes": sorted(clique.bit_count() for clique in family_cliques),
        "initial_joint_cut_count": len(joint_rows),
        "status": status,
        "iterations": iterations,
        "no_good_cut_count": max(0, len(rows) - len(family_cliques) - len(joint_rows)),
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(result, indent=2) + "\n")
    last = iterations[-1]["lp"] if iterations else {}
    print(
        f"wrote {args.out} status={status} iterations={len(iterations)} "
        f"last_gap={last.get('gap_to_total_weight')}",
        flush=True,
    )


if __name__ == "__main__":
    main()
