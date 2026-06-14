#!/usr/bin/env python3
"""Probe robust weighted coverage on small cells around low-coverage squares.

This is a proof-mining diagnostic for the S17 weighted necessary-point route.
The coarse robust cell cover in ``build/search/coarse_cell_weighted_clique_s17.py``
loses too much coverage on large cells.  This script asks a narrower question:
around known low-coverage square placements, how small must an axis-aligned
cell in ``(x, y, theta)`` be before the conservative coverage lower bound
recovers the center coverage?

The output is not a certificate.  It is meant to calibrate an adaptive
continuum cover that refines near low-coverage holes.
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
DEFAULT_SAMPLES = [
    Path("build/unavoidable/probe-fullgrid-probe13-ipm-inset0-cover1-exact.json"),
    Path("build/search/probe-hole-compatible-s17-medium.json"),
]


def load_weights(path: Path) -> tuple[float, float, np.ndarray, np.ndarray]:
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
    return (
        float(payload["a"]),
        float(payload["b"]),
        np.array(points, dtype=float),
        np.array(weights, dtype=float),
    )


def load_sample_rows(path: Path) -> list[dict[str, Any]]:
    payload = json.loads(path.read_text())
    rows: list[dict[str, Any]] = []

    def append_row(row: dict[str, Any], source_kind: str) -> None:
        rows.append(
            {
                "x": float(row["x"]),
                "y": float(row["y"]),
                "theta": float(row["theta"]),
                "source": str(path),
                "source_kind": source_kind,
                "source_coverage": (
                    None if row.get("coverage") is None else float(row["coverage"])
                ),
            }
        )

    if isinstance(payload.get("worst_samples"), list):
        for row in payload["worst_samples"]:
            append_row(row, "worst_sample")
    if isinstance(payload.get("squares"), list):
        for row in payload["squares"]:
            append_row(row, "square")
    if isinstance(payload.get("thresholds"), list):
        for threshold in payload["thresholds"]:
            if not isinstance(threshold.get("uncovered"), list):
                continue
            label = f"uncovered_le_{threshold.get('threshold')}"
            for row in threshold["uncovered"]:
                append_row(row, label)
    if isinstance(payload.get("lowest_pool_rows"), list):
        for row in payload["lowest_pool_rows"]:
            append_row(row, "lowest_pool_row")
    return rows


def coverage(
    points: np.ndarray,
    weights: np.ndarray,
    x: float,
    y: float,
    theta: float,
) -> tuple[float, np.ndarray]:
    c = math.cos(theta)
    s = math.sin(theta)
    dx = points[:, 0] - x
    dy = points[:, 1] - y
    along = dx * c + dy * s
    across = -dx * s + dy * c
    inside = (np.abs(along) <= 0.5) & (np.abs(across) <= 0.5)
    return float(weights @ inside), inside


def robust_coverage(
    points: np.ndarray,
    weights: np.ndarray,
    x: float,
    y: float,
    theta: float,
    xy_radius: float,
    theta_radius: float,
) -> tuple[float, np.ndarray]:
    c = math.cos(theta)
    s = math.sin(theta)
    dx = points[:, 0] - x
    dy = points[:, 1] - y
    along = dx * c + dy * s
    across = -dx * s + dy * c
    # If the center moves in an L-infinity square of radius xy_radius, its
    # Euclidean displacement is at most sqrt(2)*xy_radius.  Rotating by
    # theta_radius changes either local coordinate at speed at most distance
    # from the center, with center displacement included in that distance bound.
    pos_pad = math.sqrt(2.0) * xy_radius
    dist = np.sqrt(dx * dx + dy * dy) + pos_pad
    pad = pos_pad + theta_radius * dist
    inside = (np.abs(along) + pad <= 0.5) & (np.abs(across) + pad <= 0.5)
    return float(weights @ inside), inside


def parse_float_list(text: str) -> list[float]:
    return [float(part) for part in text.split(",") if part]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weights", type=Path, default=DEFAULT_WEIGHTS)
    parser.add_argument("--samples", action="append", type=Path, default=[])
    parser.add_argument("--keep", type=int, default=24)
    parser.add_argument("--xy-radii", default="0,0.0005,0.001,0.002,0.005,0.01,0.02")
    parser.add_argument("--theta-radii", default="0,0.0005,0.001,0.002,0.005,0.01,0.02")
    parser.add_argument("--round-digits", type=int, default=9)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    _, _, points, weights = load_weights(args.weights)
    sample_paths = args.samples or DEFAULT_SAMPLES
    seen: set[tuple[float, float, float]] = set()
    rows = []
    for path in sample_paths:
        for row in load_sample_rows(path):
            key = (
                round(row["x"], args.round_digits),
                round(row["y"], args.round_digits),
                round(row["theta"], args.round_digits),
            )
            if key in seen:
                continue
            seen.add(key)
            center_cover, center_inside = coverage(
                points, weights, row["x"], row["y"], row["theta"]
            )
            row["center_coverage"] = center_cover
            row["center_point_count"] = int(center_inside.sum())
            rows.append(row)
    rows.sort(key=lambda row: row["center_coverage"])
    rows = rows[: args.keep]

    xy_radii = parse_float_list(args.xy_radii)
    theta_radii = parse_float_list(args.theta_radii)
    for row in rows:
        center_cover = float(row["center_coverage"])
        probes = []
        best_equal = None
        for xy_radius in xy_radii:
            for theta_radius in theta_radii:
                lower, robust_inside = robust_coverage(
                    points,
                    weights,
                    row["x"],
                    row["y"],
                    row["theta"],
                    xy_radius,
                    theta_radius,
                )
                lost = center_cover - lower
                probe = {
                    "xy_radius": xy_radius,
                    "theta_radius": theta_radius,
                    "robust_lower": lower,
                    "lost_weight": lost,
                    "robust_point_count": int(robust_inside.sum()),
                }
                probes.append(probe)
                if best_equal is None and abs(lost) <= 1.0e-12:
                    best_equal = probe
        row["probes"] = probes
        row["first_no_loss_probe"] = best_equal
        nonzero_radius = [
            probe
            for probe in probes
            if probe["xy_radius"] > 0.0 or probe["theta_radius"] > 0.0
        ]
        no_loss = [probe for probe in nonzero_radius if abs(probe["lost_weight"]) <= 1.0e-12]
        positive = [probe for probe in nonzero_radius if probe["robust_lower"] > 0.0]
        row["largest_no_loss_nonzero_probe"] = max(
            no_loss,
            key=lambda probe: (
                min(probe["xy_radius"], probe["theta_radius"]),
                probe["xy_radius"] + probe["theta_radius"],
            ),
            default=None,
        )
        row["largest_positive_probe"] = max(
            positive,
            key=lambda probe: (
                min(probe["xy_radius"], probe["theta_radius"]),
                probe["xy_radius"] + probe["theta_radius"],
            ),
            default=None,
        )

    payload = {
        "weights": str(args.weights),
        "samples": [str(path) for path in sample_paths],
        "keep": args.keep,
        "xy_radii": xy_radii,
        "theta_radii": theta_radii,
        "sample_count": len(rows),
        "rows": rows,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(payload, indent=2) + "\n")
    nonzero = sum(row["largest_positive_probe"] is not None for row in rows)
    no_loss = sum(row["largest_no_loss_nonzero_probe"] is not None for row in rows)
    print(
        f"wrote {args.out} rows={len(rows)} robust_positive={nonzero} "
        f"nonzero_no_loss={no_loss}",
        flush=True,
    )


if __name__ == "__main__":
    main()
