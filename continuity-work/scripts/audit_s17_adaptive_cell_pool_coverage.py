#!/usr/bin/env python3
"""Audit how sampled low-coverage placements are covered by adaptive cells.

This consumes the output of ``probe_s17_adaptive_low_coverage_cells.py`` and a
pool of sampled square placements.  It chooses one robust cell per probe row,
then reports how many low-coverage pool placements fall into those cells.

The diagnostic is intentionally modest: it does not prove a continuum cover.
It measures whether the current adaptive-cell anchors cover the existing
finite low-coverage pool, and identifies uncovered placements for the next
refinement round.
"""

from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
from typing import Any

import numpy as np


DEFAULT_WEIGHTS = Path(
    "build/unavoidable/weighted-lp-4p6001-fullgrid-probe13-ipm-inset0-cover1-solve.json"
)
DEFAULT_POOL = Path("build/search/combined-probeholes-cutpool1000-pool-s17.json")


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


def load_pool(path: Path) -> list[dict[str, Any]]:
    payload = json.loads(path.read_text())
    return [
        {
            "x": float(row["x"]),
            "y": float(row["y"]),
            "theta": float(row["theta"]) % (0.5 * math.pi),
            "source": row.get("node_source", payload.get("source", str(path))),
        }
        for row in payload["squares"]
    ]


def coverage(points: np.ndarray, weights: np.ndarray, row: dict[str, Any]) -> float:
    theta = float(row["theta"])
    c = math.cos(theta)
    s = math.sin(theta)
    dx = points[:, 0] - float(row["x"])
    dy = points[:, 1] - float(row["y"])
    along = dx * c + dy * s
    across = -dx * s + dy * c
    inside = (np.abs(along) <= 0.5) & (np.abs(across) <= 0.5)
    return float(weights @ inside)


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


def load_cells(path: Path, choice: str, max_loss: float) -> list[dict[str, Any]]:
    payload = json.loads(path.read_text())
    cells = []
    for index, row in enumerate(payload["rows"]):
        probe = choose_probe(row, choice, max_loss)
        if probe is None:
            continue
        cells.append(
            {
                "index": index,
                "x": float(row["x"]),
                "y": float(row["y"]),
                "theta": float(row["theta"]) % (0.5 * math.pi),
                "xy_radius": float(probe["xy_radius"]),
                "theta_radius": float(probe["theta_radius"]),
                "robust_lower": float(probe["robust_lower"]),
                "center_coverage": float(row["center_coverage"]),
                "source_kind": row["source_kind"],
            }
        )
    return cells


def angle_distance(left: float, right: float) -> float:
    period = 0.5 * math.pi
    diff = abs((left - right) % period)
    return min(diff, period - diff)


def contains(cell: dict[str, Any], row: dict[str, Any]) -> bool:
    return (
        abs(float(row["x"]) - float(cell["x"])) <= float(cell["xy_radius"]) + 1.0e-12
        and abs(float(row["y"]) - float(cell["y"])) <= float(cell["xy_radius"]) + 1.0e-12
        and angle_distance(float(row["theta"]), float(cell["theta"]))
        <= float(cell["theta_radius"]) + 1.0e-12
    )


def normalized_distance(cell: dict[str, Any], row: dict[str, Any]) -> float:
    xy_radius = max(float(cell["xy_radius"]), 1.0e-12)
    theta_radius = max(float(cell["theta_radius"]), 1.0e-12)
    return max(
        abs(float(row["x"]) - float(cell["x"])) / xy_radius,
        abs(float(row["y"]) - float(cell["y"])) / xy_radius,
        angle_distance(float(row["theta"]), float(cell["theta"])) / theta_radius,
    )


def threshold_summary(
    rows: list[dict[str, Any]], cells: list[dict[str, Any]], threshold: float, keep: int
) -> dict[str, Any]:
    eligible = [row for row in rows if row["coverage"] <= threshold]
    covered = []
    uncovered = []
    for row in eligible:
        hits = [cell for cell in cells if contains(cell, row)]
        if hits:
            best_hit = max(hits, key=lambda cell: cell["robust_lower"])
            covered.append((row, best_hit))
        else:
            nearest = min(
                (normalized_distance(cell, row), int(cell["index"]), cell) for cell in cells
            ) if cells else (math.inf, None)
            copy = dict(row)
            copy["nearest_cell_distance"] = float(nearest[0])
            copy["nearest_cell_index"] = None if nearest[-1] is None else nearest[-1]["index"]
            uncovered.append(copy)
    uncovered.sort(key=lambda row: (row["coverage"], row["nearest_cell_distance"]))
    return {
        "threshold": threshold,
        "eligible_count": len(eligible),
        "covered_count": len(covered),
        "uncovered_count": len(uncovered),
        "covered_fraction": 0.0 if not eligible else len(covered) / len(eligible),
        "min_uncovered_coverage": min((row["coverage"] for row in uncovered), default=None),
        "uncovered": uncovered[:keep],
    }


def parse_float_list(text: str) -> list[float]:
    return [float(part) for part in text.split(",") if part]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("probe", type=Path)
    parser.add_argument("--pool", type=Path, default=DEFAULT_POOL)
    parser.add_argument("--weights", type=Path, default=DEFAULT_WEIGHTS)
    parser.add_argument(
        "--choice", choices=["no-loss", "near-loss", "positive"], default="no-loss"
    )
    parser.add_argument("--max-loss", type=float, default=0.08)
    parser.add_argument("--thresholds", default="0.56,0.8,0.9,1.0,1.1")
    parser.add_argument("--keep", type=int, default=20)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    points, weights = load_weights(args.weights)
    cells = load_cells(args.probe, args.choice, args.max_loss)
    rows = load_pool(args.pool)
    for row in rows:
        row["coverage"] = coverage(points, weights, row)
    rows.sort(key=lambda row: row["coverage"])
    thresholds = parse_float_list(args.thresholds)
    payload = {
        "probe": str(args.probe),
        "pool": str(args.pool),
        "weights": str(args.weights),
        "choice": args.choice,
        "max_loss": args.max_loss,
        "cell_count": len(cells),
        "pool_count": len(rows),
        "thresholds": [
            threshold_summary(rows, cells, threshold, args.keep) for threshold in thresholds
        ],
        "lowest_pool_rows": rows[: args.keep],
        "cells": cells,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(payload, indent=2) + "\n")
    headline = payload["thresholds"][0] if payload["thresholds"] else {}
    print(
        f"wrote {args.out} cells={len(cells)} pool={len(rows)} "
        f"first_threshold={headline.get('threshold')} "
        f"covered={headline.get('covered_count')}/{headline.get('eligible_count')}",
        flush=True,
    )


if __name__ == "__main__":
    main()
