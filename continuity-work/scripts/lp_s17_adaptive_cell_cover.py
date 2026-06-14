#!/usr/bin/env python3
"""LP relaxation for the S17 adaptive low-coverage cell cover.

This consumes the JSON written by ``analyze_s17_adaptive_cell_compatibility.py``.
It asks a deliberately narrower question than a full continuum certificate:

* suppose the chosen adaptive cells cover all placements below some outside
  coverage floor;
* suppose each chosen cell has the recorded robust coverage lower bound;
* suppose incompatible cells cannot both be used.

Under those assumptions, minimize the total weighted coverage of 17 selected
placements.  If the LP lower bound exceeds the total point weight of the
weighted unavoidable candidate, the assumptions would rule out a 17-packing.

The raw pairwise relaxation is often too weak.  The script also enumerates the
maximal cliques in the incompatibility graph and adds the corresponding family
cuts ``sum x_i <= 1``.  On the current S17 adaptive-cell graphs these cuts are
small and expose the real remaining gap: the outside coverage floor is not yet
high enough.
"""

from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
from typing import Any

import numpy as np
from scipy.optimize import linprog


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
    margins = []
    for axis in (lu, lv, ru, rv):
        dist = abs(float(delta @ axis))
        lr = 0.5 * (abs(float(lu @ axis)) + abs(float(lv @ axis)))
        rr = 0.5 * (abs(float(ru @ axis)) + abs(float(rv @ axis)))
        margins.append(dist - lr - rr)
    return max(margins)


def compatibility_pad(left: dict[str, float], right: dict[str, float]) -> float:
    center_pad = math.sqrt(2.0) * (left["xy_radius"] + right["xy_radius"])
    angle_pad = 2.0 * (left["theta_radius"] + right["theta_radius"])
    return center_pad + angle_pad


def load_total_weight(path: Path) -> float:
    payload = json.loads(path.read_text())
    denominator = float(payload.get("denominator", 1.0))
    total = 0.0
    for point in payload["points"]:
        if "w" in point:
            total += float(point["w"])
        else:
            total += float(point["weight_num"]) / denominator
    return total


def build_incompatibility(cells: list[dict[str, float]]) -> list[int]:
    adj = [0] * len(cells)
    for i, left in enumerate(cells):
        for j in range(i + 1, len(cells)):
            right = cells[j]
            if pair_margin(left, right) < -compatibility_pad(left, right):
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    return adj


def payload_incompatibility(payload: dict[str, Any], cells: list[dict[str, float]]) -> list[int]:
    if "incompatibility_pairs" not in payload:
        return build_incompatibility(cells)
    adj = [0] * len(cells)
    for left, right in payload["incompatibility_pairs"]:
        i = int(left)
        j = int(right)
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    return adj


def bit_indices(bits: int) -> list[int]:
    indices = []
    while bits:
        bit = bits & -bits
        indices.append(bit.bit_length() - 1)
        bits &= ~bit
    return indices


def maximal_cliques(adj: list[int]) -> list[int]:
    """Return maximal cliques of a graph represented by bitset adjacency."""
    n = len(adj)
    cliques: list[int] = []

    def bron_kerbosch(r: int, p: int, x: int) -> None:
        if p == 0 and x == 0:
            cliques.append(r)
            return
        union = p | x
        if union:
            pivot = max(bit_indices(union), key=lambda v: (p & adj[v]).bit_count())
            todo = p & ~adj[pivot]
        else:
            todo = p
        while todo:
            bit = todo & -todo
            v = bit.bit_length() - 1
            bron_kerbosch(r | bit, p & adj[v], x & adj[v])
            p &= ~bit
            x |= bit
            todo &= ~bit

    bron_kerbosch(0, (1 << n) - 1, 0)
    return cliques


def rows_from_pair_cuts(adj: list[int]) -> tuple[list[np.ndarray], list[float]]:
    n = len(adj)
    rows: list[np.ndarray] = []
    rhs: list[float] = []
    for i in range(n):
        for j in range(i + 1, n):
            if (adj[i] >> j) & 1:
                row = np.zeros(n + 1)
                row[i] = 1.0
                row[j] = 1.0
                rows.append(row)
                rhs.append(1.0)
    return rows, rhs


def rows_from_family_cuts(cliques: list[int], n: int) -> tuple[list[np.ndarray], list[float]]:
    rows: list[np.ndarray] = []
    rhs: list[float] = []
    for clique in cliques:
        row = np.zeros(n + 1)
        for i in bit_indices(clique):
            row[i] = 1.0
        rows.append(row)
        rhs.append(1.0)
    return rows, rhs


def rows_from_joint_cuts(payload: dict[str, Any], n: int) -> tuple[list[np.ndarray], list[float]]:
    rows: list[np.ndarray] = []
    rhs: list[float] = []
    for cut in payload.get("joint_incompatibility_cuts", []):
        indices = [int(index) for index in cut["indices"]]
        row = np.zeros(n + 1)
        for index in indices:
            row[index] = 1.0
        rows.append(row)
        rhs.append(float(cut.get("rhs", len(indices) - 1)))
    return rows, rhs


def solve_floor_lp(
    cells: list[dict[str, float]],
    rows: list[np.ndarray],
    rhs: list[float],
    outside_floor: float,
    target: int,
) -> dict[str, Any]:
    n = len(cells)
    costs = np.array([cell["robust_lower"] for cell in cells] + [outside_floor])
    result = linprog(
        costs,
        A_ub=np.array(rows) if rows else None,
        b_ub=np.array(rhs) if rhs else None,
        A_eq=np.ones((1, n + 1)),
        b_eq=np.array([float(target)]),
        bounds=[(0.0, 1.0)] * n + [(0.0, float(target))],
        method="highs",
    )
    if not result.success:
        return {
            "outside_floor": outside_floor,
            "success": False,
            "message": result.message,
        }
    selected = [
        {
            "cell_index": int(i),
            "mass": float(value),
            "robust_lower": float(cells[i]["robust_lower"]),
            "x": float(cells[i]["x"]),
            "y": float(cells[i]["y"]),
            "theta": float(cells[i]["theta"]),
            "source_kind": cells[i].get("source_kind"),
        }
        for i, value in enumerate(result.x[:n])
        if value > 1.0e-8
    ]
    selected.sort(key=lambda row: (row["robust_lower"], row["cell_index"]))
    fractional = [
        row
        for row in selected
        if 1.0e-7 < row["mass"] < 1.0 - 1.0e-7
    ]
    return {
        "outside_floor": outside_floor,
        "success": True,
        "objective": float(result.fun),
        "outside_mass": float(result.x[-1]),
        "cell_mass": float(np.sum(result.x[:n])),
        "selected_cell_count": len(selected),
        "fractional_cell_count": len(fractional),
        "selected": selected,
    }


def parse_float_list(text: str) -> list[float]:
    return [float(part) for part in text.split(",") if part]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compatibility", type=Path)
    parser.add_argument("--weights", type=Path, default=DEFAULT_WEIGHTS)
    parser.add_argument("--target", type=int, default=17)
    parser.add_argument(
        "--outside-floors",
        default="0.8,0.9,1.0,1.05,1.1,1.2,1.3,1.5",
    )
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    payload = json.loads(args.compatibility.read_text())
    cells = payload["cells"]
    total_weight = load_total_weight(args.weights)
    incompat = payload_incompatibility(payload, cells)
    pair_rows, pair_rhs = rows_from_pair_cuts(incompat)
    family_cliques = maximal_cliques(incompat)
    family_rows, family_rhs = rows_from_family_cuts(family_cliques, len(cells))
    joint_rows, joint_rhs = rows_from_joint_cuts(payload, len(cells))
    family_joint_rows = family_rows + joint_rows
    family_joint_rhs = family_rhs + joint_rhs
    floors = parse_float_list(args.outside_floors)

    pair_results = [
        solve_floor_lp(cells, pair_rows, pair_rhs, floor, args.target) for floor in floors
    ]
    family_results = [
        solve_floor_lp(cells, family_joint_rows, family_joint_rhs, floor, args.target)
        for floor in floors
    ]
    for section in (pair_results, family_results):
        for row in section:
            if row.get("success"):
                row["beats_total_weight"] = bool(row["objective"] > total_weight)
                row["gap_to_total_weight"] = float(row["objective"] - total_weight)

    result = {
        "compatibility": str(args.compatibility),
        "weights": str(args.weights),
        "target": args.target,
        "total_weight": total_weight,
        "cell_count": len(cells),
        "incompatibility_edge_count": sum(mask.bit_count() for mask in incompat) // 2,
        "family_cut_count": len(family_cliques),
        "family_cut_sizes": sorted(clique.bit_count() for clique in family_cliques),
        "joint_cut_count": len(joint_rows),
        "pair_cut_results": pair_results,
        "family_cut_results": family_results,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(result, indent=2) + "\n")
    best = max(
        (row for row in family_results if row.get("success")),
        key=lambda row: row["outside_floor"],
        default=None,
    )
    print(
        f"wrote {args.out} cells={len(cells)} family_cuts={len(family_cliques)} "
        f"last_floor={None if best is None else best['outside_floor']} "
        f"last_gap={None if best is None else best['gap_to_total_weight']:.12g}",
        flush=True,
    )


if __name__ == "__main__":
    main()
