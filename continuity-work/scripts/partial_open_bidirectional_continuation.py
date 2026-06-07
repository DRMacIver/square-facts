#!/usr/bin/env python3
"""Bidirectional continuation probe for partial-open handoff gaps.

For each sampled interpolation fraction, project toward the relabelled chord
target from several seeds: the chord target, the previous accepted state from
the current direction, and simple blends/extrapolations of those states.  The
same fractions are traversed left-to-right and right-to-left, which helps
distinguish a true middle gap from a one-sided continuation failure.

This is numerical path evidence only.  It writes under ``build/`` and does not
update atlas data.
"""

from __future__ import annotations

import argparse
import csv
import json
import math
import sys
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, minimize

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from construct_boundary_stack_squeezes import span
from partial_open_independent_projection_probe import (
    flatten,
    parse_ranks,
    projection_constraints,
    projection_objective,
    unflatten,
)
from partial_open_projection_profile import parse_fractions
from partial_open_relabelled_path_probe import left_packing, read_jumps, right_packing
from partial_open_tighten_waypoint_probe import best_relabelled_target
from probe_height_relaxed_paths import interpolate_squares, min_pair_margin, read_squares


def interpolate_values(start: np.ndarray, end: np.ndarray, fraction: float) -> np.ndarray:
    return (1.0 - fraction) * start + fraction * end


def project_from_seed(
    seed: list[dict[str, float]],
    target: list[dict[str, float]],
    width_cap: float,
    height_cap: float,
    *,
    contact_tolerance: float,
    maxiter: int,
) -> tuple[object, list[dict[str, float]], float, tuple[int, int], float, float]:
    count = len(target)
    lower = []
    upper = []
    for _ in range(count):
        lower.extend([0.0, 0.0, -math.inf])
        upper.extend([width_cap, height_cap, math.inf])
    result = minimize(
        lambda values: projection_objective(values, target),
        flatten(seed),
        method="SLSQP",
        bounds=Bounds(lower, upper),
        constraints=[
            {
                "type": "ineq",
                "fun": lambda values: projection_constraints(
                    values, count, contact_tolerance
                ),
            }
        ],
        options={"maxiter": maxiter, "ftol": 1.0e-10, "disp": False},
    )
    squares = unflatten(result.x, count)
    margin, pair = min_pair_margin(squares)
    width, height = span(squares)
    return result, squares, margin, pair, width, height


def seed_candidates(
    chord_target: list[dict[str, float]],
    previous: list[dict[str, float]],
    before_previous: list[dict[str, float]] | None,
) -> list[tuple[str, list[dict[str, float]]]]:
    candidates = [("chord", chord_target), ("previous", previous)]
    chord_values = flatten(chord_target)
    previous_values = flatten(previous)
    candidates.append(
        ("blend-25", unflatten(interpolate_values(previous_values, chord_values, 0.25), len(previous)))
    )
    candidates.append(
        ("blend-50", unflatten(interpolate_values(previous_values, chord_values, 0.50), len(previous)))
    )
    candidates.append(
        ("blend-75", unflatten(interpolate_values(previous_values, chord_values, 0.75), len(previous)))
    )
    if before_previous is not None:
        before_values = flatten(before_previous)
        extrapolated = previous_values + (previous_values - before_values)
        candidates.append(("extrapolated", unflatten(extrapolated, len(previous))))
    return candidates


def valid_projection(
    margin: float,
    width: float,
    height: float,
    width_cap: float,
    height_cap: float,
    accept_tolerance: float,
) -> bool:
    return (
        margin >= -accept_tolerance
        and width <= width_cap + accept_tolerance
        and height <= height_cap + accept_tolerance
    )


def write_witness(
    path: Path,
    *,
    rank: int,
    k: int,
    direction: str,
    fraction: float,
    squares: list[dict[str, float]],
    source: str,
) -> None:
    width, height = span(squares)
    path.write_text(
        json.dumps(
            {
                "a": width,
                "b": height,
                "n": len(squares),
                "valid": True,
                "rank": rank,
                "k": k,
                "direction": direction,
                "fraction": fraction,
                "source": source,
                "squares": squares,
            },
            indent=2,
            sort_keys=True,
        )
        + "\n"
    )


def run_direction(
    *,
    rank: int,
    k: int,
    direction: str,
    fractions: list[float],
    left: list[dict[str, float]],
    target: list[dict[str, float]],
    width_cap: float,
    height_cap: float,
    contact_tolerance: float,
    accept_tolerance: float,
    maxiter: int,
    seed_order: list[str],
    verbose_attempts: bool,
    stop_after_first_valid: bool,
    witness_dir: Path | None,
    source: str,
    restart: tuple[float, list[dict[str, float]]] | None = None,
) -> list[dict[str, object]]:
    rows: list[dict[str, object]] = []
    ordered = sorted(fractions) if direction == "forward" else sorted(fractions, reverse=True)
    if restart is not None:
        previous_fraction, previous = restart
    else:
        previous = left if direction == "forward" else target
        previous_fraction = 0.0 if direction == "forward" else 1.0
    before_previous: list[dict[str, float]] | None = None
    step_index = 0
    if witness_dir is not None:
        witness_dir.mkdir(parents=True, exist_ok=True)
        write_witness(
            witness_dir / f"rank{rank:02d}-step{step_index:03d}.json",
            rank=rank,
            k=k,
            direction=direction,
            fraction=previous_fraction,
            squares=previous,
            source=source,
        )

    for fraction in ordered:
        chord_target = interpolate_squares(left, target, fraction)
        attempts = []
        seeds_by_name = dict(seed_candidates(chord_target, previous, before_previous))
        for seed_name in seed_order:
            if seed_name not in seeds_by_name:
                continue
            seed = seeds_by_name[seed_name]
            if verbose_attempts:
                print(
                    " ".join(
                        [
                            f"direction={direction}",
                            f"fraction={fraction:.12g}",
                            f"attempt={seed_name}",
                        ]
                    ),
                    flush=True,
                )
            result, projected, margin, pair, width, height = project_from_seed(
                seed,
                chord_target,
                width_cap,
                height_cap,
                contact_tolerance=contact_tolerance,
                maxiter=maxiter,
            )
            attempts.append(
                {
                    "seed": seed_name,
                    "success": bool(result.success),
                    "message": str(result.message),
                    "projected": projected,
                    "margin": margin,
                    "pair": pair,
                    "width": width,
                    "height": height,
                    "valid": valid_projection(
                        margin,
                        width,
                        height,
                        width_cap,
                        height_cap,
                        accept_tolerance,
                    ),
                }
            )
            if attempts[-1]["valid"] and stop_after_first_valid:
                break
        if not attempts:
            rows.append(
                {
                    "direction": direction,
                    "fraction": f"{fraction:.12g}",
                    "status": "no-seed",
                    "seed": "",
                    "margin": "",
                    "worst_pair": "",
                    "width": "",
                    "height": "",
                    "success": "",
                    "message": "no selected seed available",
                    "previous_fraction": f"{previous_fraction:.12g}",
                    "valid_attempts": "0",
                    "best_attempt_count": "0",
                }
            )
            continue
        attempts.sort(
            key=lambda attempt: (
                bool(attempt["valid"]),
                float(attempt["margin"]),
                bool(attempt["success"]),
            ),
            reverse=True,
        )
        best = attempts[0]
        status = "valid" if best["valid"] else "invalid"
        if best["valid"]:
            before_previous = previous
            previous = best["projected"]  # type: ignore[assignment]
            previous_fraction = fraction
            if witness_dir is not None:
                step_index += 1
                write_witness(
                    witness_dir / f"rank{rank:02d}-step{step_index:03d}.json",
                    rank=rank,
                    k=k,
                    direction=direction,
                    fraction=fraction,
                    squares=previous,
                    source=source,
                )
        print(
            " ".join(
                [
                    f"direction={direction}",
                    f"fraction={fraction:.12g}",
                    f"status={status}",
                    f"seed={best['seed']}",
                    f"margin={float(best['margin']):.12g}",
                    f"pair={best['pair'][0]}-{best['pair'][1]}",
                    f"span={float(best['width']):.12g}x{float(best['height']):.12g}",
                ]
            ),
            flush=True,
        )
        rows.append(
            {
                "direction": direction,
                "fraction": f"{fraction:.12g}",
                "status": status,
                "seed": best["seed"],
                "margin": f"{float(best['margin']):.12g}",
                "worst_pair": f"{best['pair'][0]}-{best['pair'][1]}",
                "width": f"{float(best['width']):.12g}",
                "height": f"{float(best['height']):.12g}",
                "success": str(best["success"]),
                "message": best["message"],
                "previous_fraction": f"{previous_fraction:.12g}",
                "valid_attempts": str(sum(1 for attempt in attempts if attempt["valid"])),
                "best_attempt_count": str(len(attempts)),
            }
        )
    return rows


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--atlas-path", type=Path, default=Path("atlas/bounds.csv"))
    parser.add_argument(
        "--partial-envelope-csv",
        type=Path,
        default=Path("build/continuity-work/partial-open-bridge-envelopes.csv"),
    )
    parser.add_argument("--ranks", default="36")
    parser.add_argument(
        "--fractions",
        type=parse_fractions,
        default=parse_fractions("0.35,0.4,0.45,0.48,0.5,0.52,0.55,0.6,0.65"),
    )
    parser.add_argument("--path-samples", type=int, default=51)
    parser.add_argument("--directions", default="forward,reverse")
    parser.add_argument(
        "--seeds",
        default="chord,previous,blend-25,blend-50,blend-75,extrapolated",
    )
    parser.add_argument("--verbose-attempts", action="store_true")
    parser.add_argument("--stop-after-first-valid", action="store_true")
    parser.add_argument("--write-witnesses", action="store_true")
    parser.add_argument(
        "--restart-witness",
        type=Path,
        help="start continuation from this saved witness instead of the endpoint",
    )
    parser.add_argument(
        "--restart-fraction",
        type=float,
        help="interpolation fraction represented by --restart-witness",
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=Path("build/continuity-work/partial-open-bidirectional-continuation"),
    )
    parser.add_argument("--maxiter", type=int, default=800)
    parser.add_argument("--contact-tolerance", type=float, default=-1.0e-7)
    parser.add_argument("--accept-tolerance", type=float, default=2.0e-6)
    parser.add_argument(
        "--summary-csv",
        type=Path,
        default=Path("build/continuity-work/partial-open-bidirectional-continuation.csv"),
    )
    args = parser.parse_args()
    if args.path_samples < 2:
        parser.error("--path-samples must be at least 2")
    if args.maxiter < 1:
        parser.error("--maxiter must be positive")
    if (args.restart_witness is None) != (args.restart_fraction is None):
        parser.error("--restart-witness and --restart-fraction must be provided together")
    if args.restart_fraction is not None and not 0.0 <= args.restart_fraction <= 1.0:
        parser.error("--restart-fraction must lie in [0, 1]")
    directions = {part.strip() for part in args.directions.split(",") if part.strip()}
    if not directions or not directions <= {"forward", "reverse"}:
        parser.error("--directions must be a comma-separated subset of forward,reverse")
    args.directions = sorted(directions)
    seed_names = [part.strip() for part in args.seeds.split(",") if part.strip()]
    valid_seeds = {"chord", "previous", "blend-25", "blend-50", "blend-75", "extrapolated"}
    if not seed_names or not set(seed_names) <= valid_seeds:
        parser.error(
            "--seeds must be a comma-separated subset of "
            + ",".join(sorted(valid_seeds))
        )
    args.seeds = seed_names
    return args


def main() -> None:
    args = parse_args()
    rank_filter = parse_ranks(args.ranks)
    output_rows: list[dict[str, object]] = []

    for jump in read_jumps(args.partial_envelope_csv):
        if rank_filter is not None and jump.rank not in rank_filter:
            continue
        left_error, left = left_packing(jump, args.atlas_path)
        right_error, right = right_packing(jump)
        if left is None or right is None:
            output_rows.append(
                {
                    "rank": jump.rank,
                    "k": jump.k,
                    "direction": "skipped",
                    "fraction": "",
                    "status": "skipped",
                    "seed": "",
                    "margin": "",
                    "worst_pair": "",
                    "width": "",
                    "height": "",
                    "success": "",
                    "message": left_error or right_error,
                    "previous_fraction": "",
                    "valid_attempts": "",
                    "best_attempt_count": "",
                    "transform": "",
                    "direct_path_margin": "",
                    "source": jump.source,
                }
            )
            continue

        transform, target, direct_metrics = best_relabelled_target(
            left, right, jump.crossing_a, jump.t_left, args.path_samples
        )
        restart = None
        if args.restart_witness is not None:
            restart = (args.restart_fraction, read_squares(args.restart_witness))
        for direction in args.directions:
            for row in run_direction(
                rank=jump.rank,
                k=jump.k,
                direction=direction,
                fractions=args.fractions,
                left=left,
                target=target,
                width_cap=jump.crossing_a,
                height_cap=jump.t_left,
                contact_tolerance=args.contact_tolerance,
                accept_tolerance=args.accept_tolerance,
                maxiter=args.maxiter,
                seed_order=args.seeds,
                verbose_attempts=args.verbose_attempts,
                stop_after_first_valid=args.stop_after_first_valid,
                witness_dir=(
                    args.out_dir / f"rank{jump.rank:02d}-{direction}"
                    if args.write_witnesses
                    else None
                ),
                source=jump.source,
                restart=restart,
            ):
                row.update(
                    {
                        "rank": jump.rank,
                        "k": jump.k,
                        "transform": transform,
                        "direct_path_margin": f"{float(direct_metrics['min_margin']):.12g}",
                        "source": jump.source,
                    }
                )
                output_rows.append(row)

    args.summary_csv.parent.mkdir(parents=True, exist_ok=True)
    fieldnames = [
        "rank",
        "k",
        "direction",
        "fraction",
        "status",
        "seed",
        "margin",
        "worst_pair",
        "width",
        "height",
        "success",
        "message",
        "previous_fraction",
        "valid_attempts",
        "best_attempt_count",
        "transform",
        "direct_path_margin",
        "source",
    ]
    with args.summary_csv.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=fieldnames, lineterminator="\n")
        writer.writeheader()
        writer.writerows(output_rows)
    print(f"rows={len(output_rows)} output={args.summary_csv}")


if __name__ == "__main__":
    main()
