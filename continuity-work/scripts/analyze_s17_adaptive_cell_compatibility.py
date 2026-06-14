#!/usr/bin/env python3
"""Analyze compatibility among adaptive low-coverage S17 placement cells.

Input is the JSON written by ``probe_s17_adaptive_low_coverage_cells.py``.
For each sampled placement, choose a conservative cell radius from the probe
data, build a potential-compatibility graph with padded separating margins,
and report maximum compatible clique sizes.

This is still exploratory: it only covers the sampled low-coverage cells, not
the whole continuum.  The goal is to calibrate whether adaptive cells around
known holes retain enough weighted coverage while keeping compatibility graph
structure small.
"""

from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
from typing import Any

import numpy as np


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


def choose_probe(row: dict[str, Any], choice: str, max_loss: float) -> dict[str, Any] | None:
    if choice == "no-loss":
        return row.get("largest_no_loss_nonzero_probe")
    if choice == "positive":
        return row.get("largest_positive_probe")
    if choice == "near-loss":
        candidates = [
            probe
            for probe in row.get("probes", [])
            if (probe["xy_radius"] > 0.0 or probe["theta_radius"] > 0.0)
            and probe["lost_weight"] <= max_loss
        ]
        return max(
            candidates,
            key=lambda probe: (
                min(probe["xy_radius"], probe["theta_radius"]),
                probe["xy_radius"] + probe["theta_radius"],
            ),
            default=None,
        )
    raise ValueError(choice)


def build_cells(
    rows: list[dict[str, Any]], choice: str, max_loss: float
) -> list[dict[str, float]]:
    cells = []
    for index, row in enumerate(rows):
        probe = choose_probe(row, choice, max_loss)
        if probe is None:
            continue
        cells.append(
            {
                "index": index,
                "x": float(row["x"]),
                "y": float(row["y"]),
                "theta": float(row["theta"]),
                "center_coverage": float(row["center_coverage"]),
                "robust_lower": float(probe["robust_lower"]),
                "xy_radius": float(probe["xy_radius"]),
                "theta_radius": float(probe["theta_radius"]),
                "source_kind": str(row["source_kind"]),
            }
        )
    return cells


def build_adj(cells: list[dict[str, float]]) -> list[int]:
    adj = [0] * len(cells)
    for i, left in enumerate(cells):
        for j in range(i + 1, len(cells)):
            right = cells[j]
            if pair_margin(left, right) >= -compatibility_pad(left, right):
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    return adj


def greedy_color(vertices: list[int], adj: list[int]) -> tuple[list[int], list[int]]:
    order: list[int] = []
    colors: list[int] = []
    uncolored = vertices[:]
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


def max_clique(vertices: list[int], adj: list[int]) -> list[int]:
    best: list[int] = []

    def expand(clique: list[int], candidates: list[int]) -> None:
        nonlocal best
        if not candidates:
            if len(clique) > len(best):
                best = clique[:]
            return
        order, colors = greedy_color(candidates, adj)
        for idx in range(len(order) - 1, -1, -1):
            if len(clique) + colors[idx] <= len(best):
                return
            v = order[idx]
            expand(clique + [v], [u for u in order[:idx] if (adj[v] >> u) & 1])

    expand([], vertices[:])
    return best


def threshold_rows(cells: list[dict[str, float]], adj: list[int], thresholds: list[float]) -> list[dict]:
    rows = []
    for threshold in thresholds:
        vertices = [i for i, cell in enumerate(cells) if cell["robust_lower"] <= threshold]
        clique = max_clique(vertices, adj) if vertices else []
        rows.append(
            {
                "threshold": threshold,
                "cell_count": len(vertices),
                "compatible_max": len(clique),
                "clique_weight": float(sum(cells[i]["robust_lower"] for i in clique)),
            }
        )
    return rows


def parse_float_list(text: str) -> list[float]:
    return [float(part) for part in text.split(",") if part]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("probe", type=Path)
    parser.add_argument(
        "--choice", choices=["no-loss", "near-loss", "positive"], default="no-loss"
    )
    parser.add_argument("--max-loss", type=float, default=0.08)
    parser.add_argument(
        "--thresholds",
        default="0.56,0.7,0.8,0.9,1.0,1.1,1.25",
    )
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    payload = json.loads(args.probe.read_text())
    cells = build_cells(payload["rows"], args.choice, args.max_loss)
    adj = build_adj(cells)
    clique = max_clique(list(range(len(cells))), adj)
    thresholds = parse_float_list(args.thresholds)
    result = {
        "probe": str(args.probe),
        "choice": args.choice,
        "max_loss": args.max_loss,
        "cell_count": len(cells),
        "max_clique_size": len(clique),
        "max_clique_weight": float(sum(cells[i]["robust_lower"] for i in clique)),
        "thresholds": threshold_rows(cells, adj, thresholds),
        "clique": [cells[i] for i in clique],
        "cells": cells,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(result, indent=2) + "\n")
    print(
        f"wrote {args.out} cells={len(cells)} "
        f"max_clique={len(clique)} weight={result['max_clique_weight']:.12g}",
        flush=True,
    )


if __name__ == "__main__":
    main()
