#!/usr/bin/env python3
"""Audit fragile S17 local cores by fixed signed-axis center LPs.

For a locally infeasible core, the optimizer often finds two barely negative
pair contacts sharing one square.  This diagnostic freezes the best signed
separating axes at the local-polish solution, then solves a linear max-min
problem over the cell center boxes for those signed margin inequalities.

If the optimum is negative, the fixed signed-axis chart is already infeasible
at the center-coordinate level.  This is not a final certificate, because the
axis directions and support constants still need interval treatment over the
angle boxes, but it identifies a small Farkas-style certificate target for the
joint local-core cut.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Any

import numpy as np
from scipy.optimize import linprog

from cut_s17_cell_skeleton_lp import check_skeleton
from lp_s17_adaptive_cell_cover import axes


AXIS_LABELS = ("L.u", "L.v", "R.u", "R.v")


def parse_cores(text: str) -> list[list[int]]:
    cores = []
    for chunk in text.split(";"):
        if not chunk.strip():
            continue
        cores.append([int(part) for part in chunk.split(",") if part.strip()])
    return cores


def axis_for(label: str, left_theta: float, right_theta: float) -> np.ndarray:
    lu, lv = axes(left_theta)
    ru, rv = axes(right_theta)
    return {
        "L.u": lu,
        "L.v": lv,
        "R.u": ru,
        "R.v": rv,
    }[label]


def support_for(label: str, left_theta: float, right_theta: float) -> float:
    lu, lv = axes(left_theta)
    ru, rv = axes(right_theta)
    axis = axis_for(label, left_theta, right_theta)
    return 0.5 * (
        abs(float(lu @ axis))
        + abs(float(lv @ axis))
        + abs(float(ru @ axis))
        + abs(float(rv @ axis))
    )


def signed_axis_margins(left: list[float], right: list[float]) -> list[dict[str, Any]]:
    out = []
    delta = np.array([right[0] - left[0], right[1] - left[1]])
    for label in AXIS_LABELS:
        axis = axis_for(label, float(left[2]), float(right[2]))
        projection = float(delta @ axis)
        support = support_for(label, float(left[2]), float(right[2]))
        out.append(
            {
                "label": label,
                "projection": projection,
                "sign": 1 if projection >= 0.0 else -1,
                "support": support,
                "margin": abs(projection) - support,
                "axis": axis.tolist(),
            }
        )
    out.sort(key=lambda row: row["margin"], reverse=True)
    return out


def active_contacts(
    solution: list[list[float]],
    indices: list[int],
    margin_threshold: float,
) -> list[dict[str, Any]]:
    contacts = []
    for left_pos in range(len(indices)):
        for right_pos in range(left_pos + 1, len(indices)):
            margins = signed_axis_margins(solution[left_pos], solution[right_pos])
            best = margins[0]
            if float(best["margin"]) <= margin_threshold:
                contacts.append(
                    {
                        "left_pos": left_pos,
                        "right_pos": right_pos,
                        "left": indices[left_pos],
                        "right": indices[right_pos],
                        **best,
                    }
                )
    contacts.sort(key=lambda row: row["margin"])
    return contacts


def solve_signed_center_lp(
    cells: list[dict[str, Any]],
    indices: list[int],
    contacts: list[dict[str, Any]],
) -> dict[str, Any]:
    variable_count = 2 * len(indices) + 1
    t_index = variable_count - 1
    objective = np.zeros(variable_count)
    objective[t_index] = -1.0
    rows = []
    rhs = []
    for contact in contacts:
        row = np.zeros(variable_count)
        axis = np.array(contact["axis"], dtype=float)
        sign = int(contact["sign"])
        left_pos = int(contact["left_pos"])
        right_pos = int(contact["right_pos"])
        # t <= sign * ((right-left) dot axis) - support
        # t - sign * ((right-left) dot axis) <= -support
        row[t_index] = 1.0
        row[2 * right_pos] += -sign * axis[0]
        row[2 * right_pos + 1] += -sign * axis[1]
        row[2 * left_pos] += sign * axis[0]
        row[2 * left_pos + 1] += sign * axis[1]
        rows.append(row)
        rhs.append(-float(contact["support"]))
    bounds = []
    for index in indices:
        cell = cells[index]
        bounds.extend(
            [
                (
                    float(cell["x"]) - float(cell["xy_radius"]),
                    float(cell["x"]) + float(cell["xy_radius"]),
                ),
                (
                    float(cell["y"]) - float(cell["xy_radius"]),
                    float(cell["y"]) + float(cell["xy_radius"]),
                ),
            ]
        )
    bounds.append((None, None))
    result = linprog(
        objective,
        A_ub=np.array(rows) if rows else None,
        b_ub=np.array(rhs) if rhs else None,
        bounds=bounds,
        method="highs",
    )
    if not result.success:
        return {
            "success": False,
            "message": result.message,
            "status": int(result.status),
        }
    centers = result.x[: 2 * len(indices)].reshape((len(indices), 2)).tolist()
    return {
        "success": True,
        "message": result.message,
        "status": int(result.status),
        "max_min_signed_margin": float(result.x[t_index]),
        "centers": centers,
    }


def audit_core(
    cells: list[dict[str, Any]],
    indices: list[int],
    starts: int,
    seed: int,
    margin_threshold: float,
) -> dict[str, Any]:
    feasibility = check_skeleton(cells, indices, starts=starts, seed=seed)
    contacts = active_contacts(
        feasibility["solution"],
        indices,
        margin_threshold=margin_threshold,
    )
    lp = solve_signed_center_lp(cells, indices, contacts)
    return {
        "indices": indices,
        "local_min_margin": feasibility["min_margin"],
        "local_negative_pair_count": feasibility["negative_pair_count"],
        "active_contact_count": len(contacts),
        "active_contacts": contacts,
        "signed_center_lp": lp,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compatibility", type=Path)
    parser.add_argument(
        "--cores",
        required=True,
        help="semicolon-separated cell-index cores, e.g. '16,118,295;237,596,600'",
    )
    parser.add_argument("--starts", type=int, default=40)
    parser.add_argument("--seed", type=int, default=4242)
    parser.add_argument("--margin-threshold", type=float, default=0.02)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    payload = json.loads(args.compatibility.read_text())
    cells = payload["cells"]
    cores = parse_cores(args.cores)
    rows = [
        audit_core(
            cells,
            core,
            starts=args.starts,
            seed=args.seed + 1009 * index,
            margin_threshold=args.margin_threshold,
        )
        for index, core in enumerate(cores)
    ]
    infeasible = [
        row
        for row in rows
        if row["signed_center_lp"].get("success")
        and row["signed_center_lp"]["max_min_signed_margin"] < 0.0
    ]
    result = {
        "compatibility": str(args.compatibility),
        "cores": cores,
        "starts": args.starts,
        "seed": args.seed,
        "margin_threshold": args.margin_threshold,
        "row_count": len(rows),
        "fixed_axis_center_infeasible_count": len(infeasible),
        "rows": rows,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(result, indent=2) + "\n")
    worst = min(
        (
            row["signed_center_lp"]["max_min_signed_margin"]
            for row in rows
            if row["signed_center_lp"].get("success")
        ),
        default=None,
    )
    print(
        f"wrote {args.out} fixed_axis_center_infeasible={len(infeasible)}/{len(rows)} "
        f"worst_max_min={worst}",
        flush=True,
    )


if __name__ == "__main__":
    main()
