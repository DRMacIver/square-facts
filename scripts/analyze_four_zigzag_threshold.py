#!/usr/bin/env python3
"""Numerically mine the four-square alternating-edge threshold.

This is a diagnostic/proof-mining script, not an atlas source.  It studies the
finite-dimensional relaxation behind the extracted LRLR/RLRL alternating-side
pattern: four centers with consecutive horizontal displacements +w,-w,+w, and
arbitrary square orientations.

For fixed orientations alpha,beta and horizontal displacement dx, pair_gap is
the exact minimum vertical displacement y >= 0 for which the two unit squares
can be separated by one of their four side axes.  Thus any four-square
alternating-edge packing has vertical span at least

    g_+(a0,a1) + g_-(a1,a2) + g_+(a2,a3).

The experiments so far suggest that this four-angle minimum is always attained
with a0=a1=a2=a3, where it reduces to the minimum of a small number of
closed-form same-orientation branches.  Proving that common-orientation
reduction is the current hand-proof target.

The endpoint orientations a0 and a3 each occur in only one adjacent pair.  They
can therefore be minimized out exactly, reducing the proof target to a
two-angle inequality

    L_+(a1) + g_-(a1,a2) + L_+(a2),

where L_+(beta) = min_alpha g_+(alpha,beta).  This script can run both the
original four-angle diagnostic and this endpoint-reduced diagnostic.
"""

from __future__ import annotations

import argparse
import math
from collections.abc import Iterable
from dataclasses import dataclass


def pair_gap(dx: float, alpha: float, beta: float) -> float:
    """Minimum vertical gap forced by one adjacent pair.

    The two unit squares have orientations alpha and beta, and center
    displacement (dx, y).  We minimize y >= 0 subject to existence of a
    separating axis among the two side axes of either square.
    """

    return active_pair_gap(dx, alpha, beta).value


def four_angle_value(width: float, angles: Iterable[float]) -> float:
    a0, a1, a2, a3 = angles
    return (
        pair_gap(width, a0, a1)
        + pair_gap(-width, a1, a2)
        + pair_gap(width, a2, a3)
    )


def same_orientation_branches(width: float, theta: float) -> dict[str, float]:
    c = math.cos(theta)
    s = math.sin(theta)
    if abs(c) < 1e-12 or abs(s) < 1e-12:
        return {
            "PPR": math.inf,
            "PPS": math.inf,
            "QQR": math.inf,
            "QQS": math.inf,
        }
    # For consecutive displacements +w,-w,+w and common orientation theta:
    # P separates a +w step along the theta-axis.
    # Q separates a +w step along the perpendicular axis.
    # R separates a -w step along the theta-axis.
    # S separates a -w step along the perpendicular axis.
    p = (1.0 - width * c) / s
    q = (1.0 + width * s) / c
    r = (1.0 + width * c) / s
    s_branch = (1.0 - width * s) / c
    return {
        "PPR": 2.0 * p + r,
        "PPS": 2.0 * p + s_branch,
        "QQR": 2.0 * q + r,
        "QQS": 2.0 * q + s_branch,
    }


@dataclass(frozen=True)
class ScalarMinimum:
    value: float
    theta: float
    branch: str


@dataclass(frozen=True)
class GapCandidate:
    value: float
    branch: str


def pair_gap_candidates(dx: float, alpha: float, beta: float) -> list[GapCandidate]:
    """All positive separating-axis gap candidates for one adjacent pair."""

    candidates: list[GapCandidate] = []
    for branch, phi, other in (
        ("left_axis", alpha, beta),
        ("left_perp", alpha + math.pi / 2, beta),
        ("right_axis", beta, alpha),
        ("right_perp", beta + math.pi / 2, alpha),
    ):
        radius = 0.5 + 0.5 * (
            abs(math.cos(phi - other)) + abs(math.sin(phi - other))
        )
        vertical = math.sin(phi)
        horizontal = dx * math.cos(phi)
        if abs(vertical) < 1e-12:
            if abs(horizontal) >= radius:
                candidates.append(GapCandidate(0.0, branch))
            continue
        # In the atlas strip regime |dx| < 1, while the projection-radius sum
        # is at least 1.  Hence the negative absolute-value branch cannot give
        # a nonnegative y.  The positive branch is the only relevant one.
        y = (radius - horizontal) / vertical
        if y >= -1e-12:
            candidates.append(GapCandidate(max(0.0, y), branch))
    return sorted(candidates, key=lambda candidate: candidate.value)


def active_pair_gap(dx: float, alpha: float, beta: float) -> GapCandidate:
    candidates = pair_gap_candidates(dx, alpha, beta)
    return candidates[0] if candidates else GapCandidate(math.inf, "none")


def minimize_same_orientation(width: float, samples: int) -> ScalarMinimum:
    best = ScalarMinimum(math.inf, math.nan, "")
    for index in range(1, samples):
        theta = (math.pi / 2) * index / samples
        for branch, value in same_orientation_branches(width, theta).items():
            if value < best.value:
                best = ScalarMinimum(value, theta, branch)

    try:
        from scipy.optimize import minimize_scalar
    except ImportError:
        return best

    for branch in ("PPR", "PPS", "QQR", "QQS"):
        result = minimize_scalar(
            lambda theta, branch=branch: same_orientation_branches(width, theta)[
                branch
            ],
            bounds=(1e-9, math.pi / 2 - 1e-9),
            method="bounded",
            options={"xatol": 1e-14},
        )
        if result.fun < best.value:
            best = ScalarMinimum(float(result.fun), float(result.x), branch)
    return best


@dataclass(frozen=True)
class FourAngleMinimum:
    value: float
    angles: tuple[float, float, float, float]


def minimize_left_endpoint_numerically(width: float, beta: float) -> tuple[float, float]:
    try:
        from scipy.optimize import minimize_scalar
    except ImportError as exc:
        raise SystemExit("scipy is required for endpoint reduction") from exc

    result = minimize_scalar(
        lambda alpha: pair_gap(width, alpha, beta),
        bounds=(0.0, math.pi / 2),
        method="bounded",
        options={"xatol": 1e-13},
    )
    same = pair_gap(width, beta, beta)
    if same <= result.fun:
        return same, beta
    return float(result.fun), float(result.x)


def minimize_left_endpoint(width: float, beta: float) -> tuple[float, float]:
    candidate = endpoint_formula_minimum(width, beta)
    return candidate.value, candidate.alpha


def endpoint_branch(width: float, beta: float) -> EndpointCandidate:
    return endpoint_formula_minimum(width, beta)


@dataclass(frozen=True)
class EndpointCandidate:
    value: float
    alpha: float
    branch: str
    source: str


def endpoint_formula_candidates(width: float, beta: float) -> list[EndpointCandidate]:
    """Finite endpoint candidates from the branch stationary equations.

    The derivative equations simplify to elementary trig constraints.  For
    left_axis with alpha >= beta:

        cos(alpha) = 2w - cos(beta) + sin(beta).

    For left_axis with alpha <= beta:

        cos(alpha) = 2w - cos(beta) - sin(beta).

    For left_perp with alpha <= beta:

        sin(alpha) = cos(beta) - sin(beta) - 2w.

    The left_perp alpha >= beta stationary equation has no solution in the
    nonnegative strip regime.  Boundaries and the common-orientation candidate
    complete the finite candidate set.
    """

    raw: list[tuple[float, str]] = [
        (0.0, "boundary_0"),
        (math.pi / 2, "boundary_pi_over_2"),
        (beta, "same_orientation"),
    ]
    cos_beta = math.cos(beta)
    sin_beta = math.sin(beta)
    for value, source, lower, upper in (
        (
            2.0 * width - cos_beta + sin_beta,
            "left_axis_alpha_ge_beta",
            beta,
            math.pi / 2,
        ),
        (
            2.0 * width - cos_beta - sin_beta,
            "left_axis_alpha_le_beta",
            0.0,
            beta,
        ),
    ):
        if -1.0 <= value <= 1.0:
            alpha = math.acos(value)
            if lower - 1e-10 <= alpha <= upper + 1e-10:
                raw.append((alpha, source))
    value = cos_beta - sin_beta - 2.0 * width
    if 0.0 <= value <= 1.0:
        alpha = math.asin(value)
        if alpha <= beta + 1e-10:
            raw.append((alpha, "left_perp_alpha_le_beta"))

    candidates: list[EndpointCandidate] = []
    seen: set[tuple[int, str]] = set()
    for alpha, source in raw:
        alpha = min(math.pi / 2, max(0.0, alpha))
        key = (round(alpha / 1e-12), source)
        if key in seen:
            continue
        seen.add(key)
        active = active_pair_gap(width, alpha, beta)
        candidates.append(
            EndpointCandidate(active.value, alpha, active.branch, source)
        )
    return sorted(candidates, key=lambda candidate: candidate.value)


def endpoint_formula_minimum(width: float, beta: float) -> EndpointCandidate:
    return endpoint_formula_candidates(width, beta)[0]


def endpoint_reduced_value(width: float, angles: Iterable[float]) -> float:
    beta, gamma = angles
    left, _ = minimize_left_endpoint(width, beta)
    right, _ = minimize_left_endpoint(width, gamma)
    return left + pair_gap(-width, beta, gamma) + right


@dataclass(frozen=True)
class EndpointReducedMinimum:
    value: float
    angles: tuple[float, float]
    endpoints: tuple[float, float]


def minimize_endpoint_reduction(
    width: float, maxiter: int, popsize: int, incumbent: ScalarMinimum
) -> EndpointReducedMinimum:
    try:
        from scipy.optimize import differential_evolution
    except ImportError as exc:
        raise SystemExit("scipy is required for --endpoint-reduction-check") from exc

    result = differential_evolution(
        lambda angles: endpoint_reduced_value(width, angles),
        [(0.0, math.pi / 2)] * 2,
        seed=20260524,
        maxiter=maxiter,
        popsize=popsize,
        tol=1e-10,
        polish=True,
        workers=1,
    )
    beta, gamma = (float(result.x[0]), float(result.x[1]))
    left_alpha = minimize_left_endpoint(width, beta)[1]
    right_alpha = minimize_left_endpoint(width, gamma)[1]
    best = EndpointReducedMinimum(
        float(result.fun), (beta, gamma), (left_alpha, right_alpha)
    )
    common = EndpointReducedMinimum(
        incumbent.value,
        (incumbent.theta, incumbent.theta),
        (incumbent.theta, incumbent.theta),
    )
    return min((best, common), key=lambda item: item.value)


def minimize_four_angles(
    width: float, maxiter: int, popsize: int, incumbent: ScalarMinimum
) -> FourAngleMinimum:
    try:
        from scipy.optimize import differential_evolution
    except ImportError as exc:
        raise SystemExit("scipy is required for --global-check") from exc

    result = differential_evolution(
        lambda angles: four_angle_value(width, angles),
        [(0.0, math.pi / 2)] * 4,
        seed=20260523,
        maxiter=maxiter,
        popsize=popsize,
        tol=1e-10,
        polish=True,
        workers=1,
    )
    best = FourAngleMinimum(float(result.fun), tuple(float(x) for x in result.x))
    common = FourAngleMinimum(incumbent.value, (incumbent.theta,) * 4)
    return min((best, common), key=lambda item: item.value)


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Analyze the four-square alternating-edge threshold"
    )
    parser.add_argument(
        "--width",
        type=float,
        action="append",
        default=[],
        help="strip width to analyze; may be passed more than once",
    )
    parser.add_argument(
        "--samples",
        type=int,
        default=20_000,
        help="grid samples for the same-orientation fallback scan",
    )
    parser.add_argument(
        "--global-check",
        action="store_true",
        help="also run a four-angle differential-evolution check",
    )
    parser.add_argument(
        "--endpoint-reduction-check",
        action="store_true",
        help="also run the exact endpoint-reduced two-angle check",
    )
    parser.add_argument(
        "--endpoint-branch-scan",
        action="store_true",
        help="print active L_+(beta) branch ranges from a coarse beta scan",
    )
    parser.add_argument(
        "--endpoint-formula-check",
        action="store_true",
        help=(
            "compare finite endpoint formulas against the direct scalar "
            "optimizer; nonzero discrepancies identify nonsmooth optimizer misses"
        ),
    )
    parser.add_argument("--maxiter", type=int, default=250)
    parser.add_argument("--popsize", type=int, default=18)
    args = parser.parse_args()

    widths = args.width or [0.21, 0.4164567566674945, 0.42, 0.51, 0.52]
    for width in widths:
        same = minimize_same_orientation(width, args.samples)
        print(
            f"w={width:.12g} same={same.value:.12f} "
            f"theta={same.theta:.12f} branch={same.branch}"
        )
        if args.global_check:
            global_min = minimize_four_angles(width, args.maxiter, args.popsize, same)
            angles = ", ".join(f"{angle:.12f}" for angle in global_min.angles)
            print(
                f"  four-angle={global_min.value:.12f} "
                f"delta={global_min.value - same.value:.3g} angles=({angles})"
            )
        if args.endpoint_reduction_check:
            reduced = minimize_endpoint_reduction(
                width, args.maxiter, args.popsize, same
            )
            angles = ", ".join(f"{angle:.12f}" for angle in reduced.angles)
            endpoints = ", ".join(f"{angle:.12f}" for angle in reduced.endpoints)
            print(
                f"  endpoint-reduced={reduced.value:.12f} "
                f"delta={reduced.value - same.value:.3g} "
                f"middle=({angles}) endpoints=({endpoints})"
            )
        if args.endpoint_branch_scan:
            last_key: tuple[str, str, bool] | None = None
            start = 0
            for index in range(args.samples + 1):
                beta = (math.pi / 2) * index / args.samples
                candidate = endpoint_branch(width, beta)
                key = (
                    candidate.branch,
                    candidate.source,
                    abs(candidate.alpha - beta) <= 1e-5,
                )
                if last_key is None:
                    last_key = key
                    start = index
                elif key != last_key:
                    print(
                        f"  endpoint beta-index {start}..{index - 1}: "
                        f"branch={last_key[0]} source={last_key[1]} "
                        f"same={last_key[2]}"
                    )
                    start = index
                    last_key = key
            assert last_key is not None
            print(
                f"  endpoint beta-index {start}..{args.samples}: "
                f"branch={last_key[0]} source={last_key[1]} same={last_key[2]}"
            )
        if args.endpoint_formula_check:
            worst_error = 0.0
            worst_beta = 0.0
            worst_source = ""
            for index in range(args.samples + 1):
                beta = (math.pi / 2) * index / args.samples
                numeric, _ = minimize_left_endpoint_numerically(width, beta)
                formula = endpoint_formula_minimum(width, beta)
                error = abs(numeric - formula.value)
                if error > worst_error:
                    worst_error = error
                    worst_beta = beta
                    worst_source = formula.source
            print(
                f"  endpoint formula max-error={worst_error:.3g} "
                f"at beta={worst_beta:.12f} source={worst_source}"
            )


if __name__ == "__main__":
    main()
