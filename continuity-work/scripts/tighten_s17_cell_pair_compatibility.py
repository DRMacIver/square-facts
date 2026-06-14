#!/usr/bin/env python3
"""Tighten pair compatibility for S17 adaptive cells.

The adaptive-cell compatibility graph uses a conservative padding rule: if two
cell centers overlap by less than a Lipschitz pad, the pair is treated as
potentially compatible.  This can create spurious cliques.  This diagnostic
keeps all definitely incompatible padded pairs and locally optimizes the
borderline padded-compatible pairs to see whether the two cell boxes actually
contain a compatible placement pair.

The optimization is proof-mining only, not a certificate.  Its output is a
compatibility JSON with an explicit ``incompatibility_pairs`` list that
``lp_s17_adaptive_cell_cover.py`` and ``cut_s17_cell_skeleton_lp.py`` can use.
"""

from __future__ import annotations

import argparse
import json
import random
from pathlib import Path
from typing import Any

import numpy as np
from scipy.optimize import minimize

from lp_s17_adaptive_cell_cover import compatibility_pad, pair_margin
from cut_s17_cell_skeleton_lp import pair_margin_values


def pair_bounds(left: dict[str, Any], right: dict[str, Any]) -> list[tuple[float, float]]:
    bounds = []
    for cell in (left, right):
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
    return bounds


def maximize_pair_margin(
    left: dict[str, Any],
    right: dict[str, Any],
    starts: int,
    seed: int,
) -> dict[str, Any]:
    center = np.array(
        [left["x"], left["y"], left["theta"], right["x"], right["y"], right["theta"]],
        dtype=float,
    )
    bounds = pair_bounds(left, right)
    rng = random.Random(seed)
    start_points = [center]
    for _ in range(starts):
        start_points.append(np.array([rng.uniform(lo, hi) for lo, hi in bounds]))

    def objective(z: np.ndarray) -> float:
        return -float(np.max(pair_margin_values(z[:3], z[3:])))

    best: dict[str, Any] | None = None
    for start_index, start in enumerate(start_points):
        result = minimize(
            objective,
            start,
            method="SLSQP",
            bounds=bounds,
            options={"maxiter": 800, "ftol": 1.0e-12, "disp": False},
        )
        margin = -float(result.fun)
        row = {
            "start_index": start_index,
            "success": bool(result.success),
            "message": result.message,
            "max_margin": margin,
            "solution": result.x.tolist(),
        }
        if best is None or row["max_margin"] > best["max_margin"]:
            best = row
    assert best is not None
    return best


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compatibility", type=Path)
    parser.add_argument("--starts", type=int, default=4)
    parser.add_argument("--seed", type=int, default=24680)
    parser.add_argument(
        "--check-center-margin-below",
        type=float,
        default=0.02,
        help="Only optimize padded-compatible pairs whose center margin is below this.",
    )
    parser.add_argument("--compatible-tol", type=float, default=1.0e-6)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    payload = json.loads(args.compatibility.read_text())
    cells = payload["cells"]
    incompatibility_pairs: list[list[int]] = []
    checked_pairs = []
    padded_incompatible = 0
    optimized_incompatible = 0
    optimized_compatible = 0
    skipped_padded_compatible = 0

    for i, left in enumerate(cells):
        for j in range(i + 1, len(cells)):
            right = cells[j]
            center_margin = pair_margin(left, right)
            if center_margin < -compatibility_pad(left, right):
                incompatibility_pairs.append([i, j])
                padded_incompatible += 1
                continue
            if center_margin >= args.check_center_margin_below:
                skipped_padded_compatible += 1
                continue
            check = maximize_pair_margin(
                left,
                right,
                starts=args.starts,
                seed=args.seed + 1009 * i + j,
            )
            record = {
                "left": i,
                "right": j,
                "center_margin": center_margin,
                "pad": compatibility_pad(left, right),
                "max_margin": check["max_margin"],
                "success": check["success"],
            }
            checked_pairs.append(record)
            if check["max_margin"] < -args.compatible_tol:
                incompatibility_pairs.append([i, j])
                optimized_incompatible += 1
            else:
                optimized_compatible += 1

    result = dict(payload)
    result["incompatibility_pairs"] = incompatibility_pairs
    result["pair_tightening"] = {
        "source": str(args.compatibility),
        "starts": args.starts,
        "seed": args.seed,
        "check_center_margin_below": args.check_center_margin_below,
        "compatible_tol": args.compatible_tol,
        "padded_incompatible": padded_incompatible,
        "optimized_incompatible": optimized_incompatible,
        "optimized_compatible": optimized_compatible,
        "skipped_padded_compatible": skipped_padded_compatible,
        "checked_pairs": checked_pairs,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(result, indent=2) + "\n")
    print(
        f"wrote {args.out} incompat={len(incompatibility_pairs)} "
        f"optimized_incompat={optimized_incompatible} "
        f"optimized_compat={optimized_compatible}",
        flush=True,
    )


if __name__ == "__main__":
    main()
