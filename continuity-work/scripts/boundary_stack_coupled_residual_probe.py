#!/usr/bin/env python3
"""Probe coupled residual deformations for boundary-stack jumps.

The simple tilted-boundary-stack squeeze only proves local left squeezability:
tilting the boundary rows reduces the integer width, but the fixed residual
packing collides before a full ``0.01`` atlas step.  This exploratory script
keeps the same tilted boundary rows and allows the recursive residual packing
to move coherently:

* residual rows may slide in their own square-axis direction;
* the residual block may rotate as a single common-angle row family;
* the residual block may translate.

For each boundary-stack jump, the script tries to fit the left endpoint
rectangle.  It also samples the straight-line parameter path from the original
right endpoint to the optimized left endpoint.  A path success means that this
sampled path stays inside the right width and the left height, and its endpoint
reaches the left width; by continuity of the span this is numerical evidence
for a continuous bridge over the whole adjacent width interval.

This is exploratory continuity work.  It does not update atlas CSVs, import
bounds, certify witnesses, or participate in atlas closure.
"""

from __future__ import annotations

import argparse
import csv
import json
import math
import random
import sys
import time
from dataclasses import dataclass
from pathlib import Path

import numpy as np
from scipy.optimize import minimize

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from cell_squeeze_common import read_atlas
from cell_squeeze_formulas import formula_record_for_cell
from construct_boundary_stack_squeezes import (
    Candidate,
    minimum_margin,
    read_candidates,
    shifted_to_origin,
    span,
)


@dataclass(frozen=True)
class JumpEndpoints:
    a_left: float
    a_right: float
    t_left: float
    t_right: float


@dataclass(frozen=True)
class ResidualModel:
    local_uv: tuple[tuple[float, float], ...]
    row_for_point: tuple[int, ...]
    row_count: int
    theta0: float
    initial_y_shift: float

    @property
    def variable_count(self) -> int:
        return max(0, self.row_count - 1) + 3


def read_jump_endpoints(path: Path) -> dict[int, JumpEndpoints]:
    endpoints: dict[int, JumpEndpoints] = {}
    with path.open(newline="") as stream:
        for raw in csv.DictReader(stream):
            endpoints[int(raw["rank"])] = JumpEndpoints(
                a_left=float(raw["a_left"]),
                a_right=float(raw["a_right"]),
                t_left=float(raw["t_left"]),
                t_right=float(raw["t_right"]),
            )
    return endpoints


def parse_rank_filter(raw: str | None) -> set[int] | None:
    if raw is None:
        return None
    result: set[int] = set()
    for part in raw.split(","):
        part = part.strip()
        if not part:
            continue
        result.add(int(part))
    return result


def angle_mean(angles: list[float]) -> float:
    return math.atan2(
        sum(math.sin(angle) for angle in angles),
        sum(math.cos(angle) for angle in angles),
    )


def build_residual_model(cell, record, candidate: Candidate) -> ResidualModel:
    integer_width = round(cell.a)
    boundary_count = candidate.rows * (integer_width + 1)
    residual = [
        {
            "x": float(record.raw_squares[index]["x"]),
            "y": float(record.raw_squares[index]["y"]),
            "theta": float(record.raw_squares[index]["theta"]),
        }
        for index in record.square_indices[boundary_count:]
    ]
    if not residual:
        raise ValueError("boundary-stack candidate has no residual component")
    residual = shifted_to_origin(residual)
    _, residual_height = span(residual)
    theta0 = angle_mean([square["theta"] for square in residual])
    cos0 = math.cos(theta0)
    sin0 = math.sin(theta0)
    local: list[tuple[float, float]] = []
    for square in residual:
        x = square["x"]
        y = square["y"]
        local.append((cos0 * x + sin0 * y, -sin0 * x + cos0 * y))

    row_keys: list[float] = []
    row_for_point: list[int] = []
    for _, v in local:
        for index, key in enumerate(row_keys):
            if abs(v - key) <= 1.0e-8:
                row_for_point.append(index)
                break
        else:
            row_for_point.append(len(row_keys))
            row_keys.append(v)

    ordering = {old: new for new, old in enumerate(sorted(range(len(row_keys)), key=row_keys.__getitem__))}
    remapped = tuple(ordering[index] for index in row_for_point)
    return ResidualModel(
        local_uv=tuple(local),
        row_for_point=remapped,
        row_count=len(row_keys),
        theta0=theta0,
        initial_y_shift=cell.b - residual_height,
    )


def initial_variables(model: ResidualModel) -> np.ndarray:
    z = np.zeros(model.variable_count)
    z[model.row_count - 1] = model.theta0
    z[model.row_count + 1] = model.initial_y_shift
    return z


def unpack_variables(model: ResidualModel, z: np.ndarray) -> tuple[list[float], float, float, float]:
    offsets = [0.0] * model.row_count
    for index in range(1, model.row_count):
        offsets[index] = float(z[index - 1])
    phi = float(z[model.row_count - 1])
    x_shift = float(z[model.row_count])
    y_shift = float(z[model.row_count + 1])
    return offsets, phi, x_shift, y_shift


def placement(
    *,
    cell,
    candidate: Candidate,
    model: ResidualModel,
    boundary_theta: float,
    z: np.ndarray,
) -> list[dict[str, float]]:
    integer_width = round(cell.a)
    columns = integer_width + 1
    cos_boundary = math.cos(boundary_theta)
    sin_boundary = math.sin(boundary_theta)
    squares = [
        {
            "x": column * cos_boundary,
            "y": row / cos_boundary + column * sin_boundary,
            "theta": boundary_theta,
        }
        for row in range(candidate.rows)
        for column in range(columns)
    ]

    offsets, phi, x_shift, y_shift = unpack_variables(model, z)
    cos_phi = math.cos(phi)
    sin_phi = math.sin(phi)
    for (u, v), row in zip(model.local_uv, model.row_for_point, strict=True):
        shifted_u = u + offsets[row]
        squares.append(
            {
                "x": cos_phi * shifted_u - sin_phi * v + x_shift,
                "y": sin_phi * shifted_u + cos_phi * v + y_shift,
                "theta": phi,
            }
        )
    return shifted_to_origin(squares)


def placement_metrics(squares: list[dict[str, float]]) -> tuple[float, float, float, tuple[int, int]]:
    width, height = span(squares)
    margin, pair = minimum_margin(squares)
    return width, height, margin, pair


def constraint_violations(
    squares: list[dict[str, float]],
    width_cap: float,
    height_cap: float,
    margin_target: float,
) -> tuple[float, float, float, float, tuple[int, int]]:
    width, height, margin, pair = placement_metrics(squares)
    width_excess = max(0.0, width - width_cap)
    height_excess = max(0.0, height - height_cap)
    margin_deficit = max(0.0, margin_target - margin)
    return width_excess, height_excess, margin_deficit, margin, pair


def path_metrics(
    *,
    cell,
    candidate: Candidate,
    model: ResidualModel,
    endpoints: JumpEndpoints,
    theta_target: float,
    z0: np.ndarray,
    z1: np.ndarray,
    samples: int,
    margin_target: float,
    fit_tolerance: float,
) -> dict[str, object]:
    max_width_excess = 0.0
    max_height_excess = 0.0
    min_margin = math.inf
    min_pair = (-1, -1)
    max_width = -math.inf
    max_height = -math.inf
    for index in range(samples):
        fraction = index / (samples - 1) if samples > 1 else 1.0
        squares = placement(
            cell=cell,
            candidate=candidate,
            model=model,
            boundary_theta=fraction * theta_target,
            z=(1.0 - fraction) * z0 + fraction * z1,
        )
        width, height, margin, pair = placement_metrics(squares)
        max_width = max(max_width, width)
        max_height = max(max_height, height)
        max_width_excess = max(max_width_excess, width - endpoints.a_right)
        max_height_excess = max(max_height_excess, height - endpoints.t_left)
        if margin < min_margin:
            min_margin = margin
            min_pair = pair
    return {
        "max_width": max_width,
        "max_height": max_height,
        "max_width_excess": max_width_excess,
        "max_height_excess": max_height_excess,
        "min_margin": min_margin,
        "min_pair": min_pair,
        "ok": (
            max_width_excess <= fit_tolerance
            and max_height_excess <= fit_tolerance
            and min_margin >= margin_target - fit_tolerance
        ),
    }


def objective_factory(
    *,
    cell,
    candidate: Candidate,
    model: ResidualModel,
    endpoints: JumpEndpoints,
    theta_target: float,
    z0: np.ndarray,
    path_samples: int,
    margin_target: float,
):
    def objective(z: np.ndarray) -> float:
        squares = placement(
            cell=cell,
            candidate=candidate,
            model=model,
            boundary_theta=theta_target,
            z=z,
        )
        width_excess, height_excess, margin_deficit, _, _ = constraint_violations(
            squares,
            endpoints.a_left,
            endpoints.t_left,
            margin_target,
        )
        score = 1.0e6 * width_excess * width_excess
        score += 1.0e6 * height_excess * height_excess
        score += 1.0e5 * margin_deficit * margin_deficit
        if path_samples >= 2:
            path = path_metrics(
                cell=cell,
                candidate=candidate,
                model=model,
                endpoints=endpoints,
                theta_target=theta_target,
                z0=z0,
                z1=z,
                samples=path_samples,
                margin_target=margin_target,
                fit_tolerance=0.0,
            )
            score += 1.0e5 * max(0.0, float(path["max_width_excess"])) ** 2
            score += 1.0e5 * max(0.0, float(path["max_height_excess"])) ** 2
            score += 1.0e4 * max(0.0, margin_target - float(path["min_margin"])) ** 2

        offsets, phi, x_shift, y_shift = unpack_variables(model, z)
        score += 1.0e-5 * sum(offset * offset for offset in offsets)
        score += 1.0e-6 * (phi - model.theta0) * (phi - model.theta0)
        score += 1.0e-7 * (x_shift * x_shift + y_shift * y_shift)
        return score

    return objective


def random_start(rng: random.Random, model: ResidualModel, z0: np.ndarray, spread: float) -> np.ndarray:
    z = z0.copy()
    for index in range(model.row_count - 1):
        z[index] += rng.uniform(-spread, spread)
    z[model.row_count - 1] += rng.uniform(-1.0, 1.0)
    z[model.row_count] += rng.uniform(-spread, spread)
    z[model.row_count + 1] += rng.uniform(-spread, spread)
    return z


def seed_starts(model: ResidualModel, z0: np.ndarray, rng: random.Random, tries: int) -> list[np.ndarray]:
    starts = [z0.copy()]
    for phi in (
        model.theta0,
        -model.theta0,
        model.theta0 - math.pi / 2.0,
        model.theta0 + math.pi / 2.0,
        math.pi / 4.0,
        -math.pi / 4.0,
    ):
        z = z0.copy()
        z[model.row_count - 1] = phi
        starts.append(z)
    while len(starts) < tries:
        starts.append(random_start(rng, model, z0, 0.35))
    return starts[:tries]


def witness_json(
    *,
    candidate: Candidate,
    endpoints: JumpEndpoints,
    theta_target: float,
    z: np.ndarray,
    squares: list[dict[str, float]],
    metrics: tuple[float, float, float, tuple[int, int]],
    path: dict[str, object],
) -> dict[str, object]:
    width, height, margin, pair = metrics
    return {
        "a": width,
        "b": height,
        "n": len(squares),
        "valid": margin >= -1.0e-8,
        "source": f"coupled_boundary_stack_residual_probe:{candidate.source}",
        "squares": squares,
        "probe": {
            "rank": candidate.rank,
            "k": candidate.k,
            "target_a": endpoints.a_left,
            "target_b": endpoints.t_left,
            "right_a": endpoints.a_right,
            "right_b": endpoints.t_right,
            "boundary_theta": theta_target,
            "variables": [float(value) for value in z],
            "min_margin": margin,
            "margin_pair": list(pair),
            "path": {
                key: (list(value) if isinstance(value, tuple) else value)
                for key, value in path.items()
            },
        },
    }


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--atlas-path", type=Path, default=Path("atlas/bounds.csv"))
    parser.add_argument(
        "--classification-csv",
        type=Path,
        default=Path("build/continuity-work/atlas-jump-candidate-classification.csv"),
    )
    parser.add_argument("--ranks", default=None, help="comma-separated rank filter")
    parser.add_argument("--tries", type=int, default=24)
    parser.add_argument("--maxiter", type=int, default=900)
    parser.add_argument("--seed", type=int, default=20260607)
    parser.add_argument("--path-samples", type=int, default=9)
    parser.add_argument("--audit-path-samples", type=int, default=41)
    parser.add_argument("--margin-target", type=float, default=0.0)
    parser.add_argument("--fit-tolerance", type=float, default=1.0e-9)
    parser.add_argument(
        "--summary-csv",
        type=Path,
        default=Path("build/continuity-work/boundary-stack-coupled-residual.csv"),
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=Path("build/continuity-work/boundary-stack-coupled-residual"),
    )
    parser.add_argument("--write-witnesses", action="store_true")
    return parser.parse_args()


def main() -> None:
    args = parse_args()
    atlas = read_atlas(args.atlas_path)
    endpoints_by_rank = read_jump_endpoints(args.classification_csv)
    rank_filter = parse_rank_filter(args.ranks)
    candidates = [
        candidate
        for candidate in read_candidates(args.classification_csv, atlas.scale)
        if rank_filter is None or candidate.rank in rank_filter
    ]
    rng = random.Random(args.seed)
    if args.write_witnesses:
        args.out_dir.mkdir(parents=True, exist_ok=True)
    args.summary_csv.parent.mkdir(parents=True, exist_ok=True)

    fieldnames = [
        "rank",
        "k",
        "status",
        "objective",
        "width",
        "height",
        "min_margin",
        "margin_pair",
        "path_ok",
        "path_max_width",
        "path_max_height",
        "path_max_width_excess",
        "path_max_height_excess",
        "path_min_margin",
        "boundary_theta",
        "elapsed_seconds",
        "witness",
        "source",
    ]
    with args.summary_csv.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=fieldnames)
        writer.writeheader()
        for candidate in candidates:
            started = time.monotonic()
            cell = atlas.cell(candidate.a_index, candidate.b_index)
            endpoints = endpoints_by_rank[candidate.rank]
            record = formula_record_for_cell(cell, atlas)
            if record is None:
                writer.writerow(
                    {
                        "rank": candidate.rank,
                        "k": candidate.k,
                        "status": "no-formula",
                        "source": candidate.source,
                    }
                )
                continue
            model = build_residual_model(cell, record, candidate)
            z0 = initial_variables(model)
            theta_target = math.acos(endpoints.a_left / endpoints.a_right)
            objective = objective_factory(
                cell=cell,
                candidate=candidate,
                model=model,
                endpoints=endpoints,
                theta_target=theta_target,
                z0=z0,
                path_samples=args.path_samples,
                margin_target=args.margin_target,
            )
            best_value = math.inf
            best_z = z0.copy()
            for start_index, start in enumerate(seed_starts(model, z0, rng, args.tries), start=1):
                result = minimize(
                    objective,
                    start,
                    method="Powell",
                    options={"maxiter": args.maxiter, "xtol": 1.0e-11, "ftol": 1.0e-11},
                )
                if float(result.fun) < best_value:
                    best_value = float(result.fun)
                    best_z = np.asarray(result.x, dtype=float)
                    squares = placement(
                        cell=cell,
                        candidate=candidate,
                        model=model,
                        boundary_theta=theta_target,
                        z=best_z,
                    )
                    width, height, margin, pair = placement_metrics(squares)
                    print(
                        " ".join(
                            [
                                f"rank={candidate.rank}",
                                f"start={start_index}/{args.tries}",
                                f"objective={best_value:.12g}",
                                f"width={width:.12g}",
                                f"height={height:.12g}",
                                f"margin={margin:.12g}",
                                f"pair={pair[0]}-{pair[1]}",
                            ]
                        ),
                        flush=True,
                    )

            squares = placement(
                cell=cell,
                candidate=candidate,
                model=model,
                boundary_theta=theta_target,
                z=best_z,
            )
            metrics = placement_metrics(squares)
            width, height, margin, pair = metrics
            path = path_metrics(
                cell=cell,
                candidate=candidate,
                model=model,
                endpoints=endpoints,
                theta_target=theta_target,
                z0=z0,
                z1=best_z,
                samples=args.audit_path_samples,
                margin_target=args.margin_target,
                fit_tolerance=args.fit_tolerance,
            )
            endpoint_ok = (
                width <= endpoints.a_left + args.fit_tolerance
                and height <= endpoints.t_left + args.fit_tolerance
                and margin >= args.margin_target - args.fit_tolerance
            )
            status = (
                "path-bridge"
                if endpoint_ok and path["ok"]
                else "endpoint-fit"
                if endpoint_ok
                else "not-fit"
            )
            witness_path = ""
            if args.write_witnesses and endpoint_ok:
                witness_path = str(
                    args.out_dir / f"{candidate.stem}-coupled-left-endpoint.json"
                )
                Path(witness_path).write_text(
                    json.dumps(
                        witness_json(
                            candidate=candidate,
                            endpoints=endpoints,
                            theta_target=theta_target,
                            z=best_z,
                            squares=squares,
                            metrics=metrics,
                            path=path,
                        ),
                        indent=2,
                        sort_keys=True,
                    )
                    + "\n"
                )
            elapsed = time.monotonic() - started
            writer.writerow(
                {
                    "rank": candidate.rank,
                    "k": candidate.k,
                    "status": status,
                    "objective": f"{best_value:.12g}",
                    "width": f"{width:.12g}",
                    "height": f"{height:.12g}",
                    "min_margin": f"{margin:.12g}",
                    "margin_pair": f"{pair[0]}-{pair[1]}",
                    "path_ok": path["ok"],
                    "path_max_width": f"{float(path['max_width']):.12g}",
                    "path_max_height": f"{float(path['max_height']):.12g}",
                    "path_max_width_excess": f"{float(path['max_width_excess']):.12g}",
                    "path_max_height_excess": f"{float(path['max_height_excess']):.12g}",
                    "path_min_margin": f"{float(path['min_margin']):.12g}",
                    "boundary_theta": f"{theta_target:.12g}",
                    "elapsed_seconds": f"{elapsed:.3f}",
                    "witness": witness_path,
                    "source": candidate.source,
                }
            )
            print(
                " ".join(
                    [
                        f"rank={candidate.rank}",
                        f"status={status}",
                        f"objective={best_value:.12g}",
                        f"path_ok={path['ok']}",
                        f"elapsed={elapsed:.1f}s",
                    ]
                ),
                flush=True,
            )


if __name__ == "__main__":
    main()
