#!/usr/bin/env python3
"""Scan how far residual-angle waypoint charts can be continued.

The residual-angle endpoint LP gives left endpoint fits for ranks 4, 5, and
16.  The sequential waypoint path succeeds for rank 16 up to the endpoint, but
for ranks 4 and 5 it becomes infeasible partway through the scalar deformation.
This script makes that barrier explicit by adaptively advancing the existing
waypoint LP chart and recording the largest fraction reached.

This is a diagnostic for the current chart, not a new search or atlas update.
It writes only under ``build/``.
"""

from __future__ import annotations

import argparse
import csv
import sys
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from boundary_stack_residual_angle_waypoint_path_probe import (
    build_model,
    load_angle_deltas,
    parse_int_set,
    solve_waypoint,
)
from cell_squeeze_common import read_atlas
from construct_boundary_stack_squeezes import read_candidates, span
from probe_height_relaxed_paths import min_pair_margin


def can_solve(
    model,
    fraction: float,
    previous: list[dict[str, float]],
    width_cap: float,
) -> tuple[bool, list[dict[str, float]] | None, str]:
    try:
        return True, solve_waypoint(model, fraction, previous, width_cap), ""
    except ValueError as exc:
        return False, None, str(exc)


def direct_feasible_ranges(
    model, samples: int
) -> tuple[str, int, str]:
    feasible: list[float] = []
    first_failure = ""
    previous = list(model.right_squares)
    for index in range(samples):
        fraction = index / (samples - 1)
        width_cap = model.endpoint_a if index == samples - 1 else model.right_a
        ok, _, message = can_solve(model, fraction, previous, width_cap)
        if ok:
            feasible.append(fraction)
        elif not first_failure:
            first_failure = message
    if not feasible:
        return "", 0, first_failure

    ranges: list[tuple[float, float]] = []
    start = feasible[0]
    previous_fraction = feasible[0]
    step = 1.0 / (samples - 1)
    for fraction in feasible[1:]:
        if fraction - previous_fraction > 1.5 * step:
            ranges.append((start, previous_fraction))
            start = fraction
        previous_fraction = fraction
    ranges.append((start, previous_fraction))
    return (
        ";".join(f"{low:.6g}-{high:.6g}" for low, high in ranges),
        len(feasible),
        first_failure,
    )


def greedy_limit(model, initial_step: float, min_step: float) -> dict[str, object]:
    fraction = 0.0
    step = initial_step
    previous = list(model.right_squares)
    waypoints = 0
    last_failure = ""
    while fraction < 1.0 - min_step:
        target = min(1.0, fraction + step)
        width_cap = model.endpoint_a if target >= 1.0 else model.right_a
        ok, waypoint, message = can_solve(model, target, previous, width_cap)
        if ok and waypoint is not None:
            fraction = target
            previous = waypoint
            waypoints += 1
            if fraction >= 1.0:
                break
        else:
            last_failure = message
            step *= 0.5
            if step < min_step:
                break
    width, height = span(previous)
    margin, pair = min_pair_margin(previous)
    endpoint_ok = False
    endpoint_message = ""
    if fraction >= 1.0 - min_step:
        endpoint_ok, endpoint, endpoint_message = can_solve(
            model, 1.0, previous, model.endpoint_a
        )
        if endpoint is not None:
            width, height = span(endpoint)
            margin, pair = min_pair_margin(endpoint)
    return {
        "fraction": fraction,
        "step": step,
        "waypoints": waypoints,
        "width": width,
        "height": height,
        "margin": margin,
        "pair": pair,
        "endpoint_ok": endpoint_ok,
        "last_failure": endpoint_message or last_failure,
    }


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--atlas-path", type=Path, default=Path("atlas/bounds.csv"))
    parser.add_argument(
        "--classification-csv",
        type=Path,
        default=Path("build/continuity-work/atlas-jump-candidate-classification.csv"),
    )
    parser.add_argument(
        "--residual-angle-csv",
        type=Path,
        default=Path("build/continuity-work/boundary-stack-residual-angle-lp.csv"),
    )
    parser.add_argument("--ranks", default="4,5,16")
    parser.add_argument("--direct-samples", type=int, default=101)
    parser.add_argument("--initial-step", type=float, default=0.05)
    parser.add_argument("--min-step", type=float, default=1.0e-4)
    parser.add_argument(
        "--summary-csv",
        type=Path,
        default=Path("build/continuity-work/boundary-stack-residual-angle-reachability.csv"),
    )
    args = parser.parse_args()
    if args.direct_samples < 2:
        parser.error("--direct-samples must be at least 2")
    return args


def main() -> None:
    args = parse_args()
    atlas = read_atlas(args.atlas_path)
    angle_deltas = load_angle_deltas(args.residual_angle_csv)
    rank_filter = parse_int_set(args.ranks)
    candidates = [
        candidate
        for candidate in read_candidates(args.classification_csv, atlas.scale)
        if candidate.rank in angle_deltas
        and (rank_filter is None or candidate.rank in rank_filter)
    ]
    rows: list[dict[str, object]] = []
    for candidate in candidates:
        model = build_model(atlas, args.classification_csv, angle_deltas, candidate)
        direct_ranges, direct_count, direct_failure = direct_feasible_ranges(
            model, args.direct_samples
        )
        greedy = greedy_limit(model, args.initial_step, args.min_step)
        pair = greedy["pair"]
        rows.append(
            {
                "rank": candidate.rank,
                "k": candidate.k,
                "source": candidate.source,
                "direct_samples": args.direct_samples,
                "direct_feasible_count": direct_count,
                "direct_feasible_ranges": direct_ranges,
                "greedy_fraction": f"{float(greedy['fraction']):.12g}",
                "greedy_waypoints": greedy["waypoints"],
                "final_step": f"{float(greedy['step']):.12g}",
                "endpoint_ok": str(greedy["endpoint_ok"]).lower(),
                "last_width": f"{float(greedy['width']):.12g}",
                "last_height": f"{float(greedy['height']):.12g}",
                "last_margin": f"{float(greedy['margin']):.12g}",
                "last_pair": f"{pair[0]}-{pair[1]}",
                "direct_failure": direct_failure,
                "last_failure": greedy["last_failure"],
            }
        )
        print(
            " ".join(
                [
                    f"rank={candidate.rank}",
                    f"direct_ranges={direct_ranges or 'none'}",
                    f"greedy={float(greedy['fraction']):.6f}",
                    f"endpoint_ok={greedy['endpoint_ok']}",
                    f"last_margin={float(greedy['margin']):.12g}",
                ]
            ),
            flush=True,
        )

    args.summary_csv.parent.mkdir(parents=True, exist_ok=True)
    fieldnames = [
        "rank",
        "k",
        "source",
        "direct_samples",
        "direct_feasible_count",
        "direct_feasible_ranges",
        "greedy_fraction",
        "greedy_waypoints",
        "final_step",
        "endpoint_ok",
        "last_width",
        "last_height",
        "last_margin",
        "last_pair",
        "direct_failure",
        "last_failure",
    ]
    with args.summary_csv.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=fieldnames, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    print(f"rows={len(rows)} output={args.summary_csv}")


if __name__ == "__main__":
    main()
