#!/usr/bin/env python3
"""Numerically mine alternating-edge strip chain thresholds.

This is a diagnostic/proof-mining script, not an atlas source.  It generalizes
``analyze_four_zigzag_threshold.py`` from four centers to longer alternating
chains.  The model is:

* centers are vertically ordered;
* consecutive horizontal displacements alternate in sign and have magnitude at
  most ``w``;
* square orientations are arbitrary.

For one adjacent pair, ``pair_gap`` is the exact minimum nonnegative vertical
gap certified by one of the four square side axes.  The current proof-mining
target is that an alternating chain with ``gaps`` adjacent gaps is minimized
by a common square orientation.  If the first horizontal displacement is
``+w``, the common-orientation value is

    plus_count  * (1 - w cos(theta)) / sin(theta)
  + minus_count * (1 - w sin(theta)) / cos(theta),

where ``plus_count`` is the number of positive steps and ``minus_count`` is the
number of negative steps.  The companion Rust certifier can check the resulting
dual inequalities uniformly over all displacement magnitudes in ``[0, w]``.
"""

from __future__ import annotations

import argparse
import math
import re
from collections.abc import Iterable
from dataclasses import dataclass


@dataclass(frozen=True)
class ScalarMinimum:
    value: float
    theta: float


@dataclass(frozen=True)
class ChainMinimum:
    value: float
    angles: tuple[float, ...]


@dataclass(frozen=True)
class Case:
    width: float
    height: float | None


def pair_gap_candidates(dx: float, alpha: float, beta: float) -> list[float]:
    """Return all nonnegative separating-axis gaps for an adjacent pair."""

    candidates: list[float] = []
    for phi, other in (
        (alpha, beta),
        (alpha + math.pi / 2, beta),
        (beta, alpha),
        (beta + math.pi / 2, alpha),
    ):
        radius = 0.5 + 0.5 * (
            abs(math.cos(phi - other)) + abs(math.sin(phi - other))
        )
        vertical = math.sin(phi)
        horizontal = dx * math.cos(phi)
        if abs(vertical) < 1e-12:
            if abs(horizontal) >= radius:
                candidates.append(0.0)
            continue
        y = (radius - horizontal) / vertical
        if y >= -1e-12:
            candidates.append(max(0.0, y))
    return candidates


def pair_gap(dx: float, alpha: float, beta: float) -> float:
    return min(pair_gap_candidates(dx, alpha, beta), default=math.inf)


def common_value(width: float, gaps: int, theta: float) -> float:
    plus_count = (gaps + 1) // 2
    minus_count = gaps // 2
    sine = math.sin(theta)
    cosine = math.cos(theta)
    if sine <= 0.0 or cosine <= 0.0:
        return math.inf
    plus = (1.0 - width * cosine) / sine
    minus = (1.0 - width * sine) / cosine
    return plus_count * plus + minus_count * minus


def plus_derivative(width: float, theta: float) -> float:
    sine = math.sin(theta)
    cosine = math.cos(theta)
    return (width - cosine) / (sine * sine)


def minus_derivative(width: float, theta: float) -> float:
    sine = math.sin(theta)
    cosine = math.cos(theta)
    return (sine - width) / (cosine * cosine)


def common_derivative(width: float, gaps: int, theta: float) -> float:
    plus_count = (gaps + 1) // 2
    minus_count = gaps // 2
    return plus_count * plus_derivative(
        width, theta
    ) + minus_count * minus_derivative(width, theta)


def stationary_common_angle(width: float, gaps: int, fallback: float) -> float:
    low = 1e-12
    high = math.pi / 2 - 1e-12
    low_value = common_derivative(width, gaps, low)
    high_value = common_derivative(width, gaps, high)
    if low_value * high_value > 0.0:
        return fallback
    for _ in range(120):
        midpoint = 0.5 * (low + high)
        value = common_derivative(width, gaps, midpoint)
        if low_value * value <= 0.0:
            high = midpoint
            high_value = value
        else:
            low = midpoint
            low_value = value
    return 0.5 * (low + high)


def dual_lambdas(width: float, gaps: int, theta: float) -> list[float]:
    lambdas = [0.0]
    for index in range(gaps - 1):
        derivative = (
            plus_derivative(width, theta)
            if index % 2 == 0
            else minus_derivative(width, theta)
        )
        lambdas.append(lambdas[-1] - derivative)
    lambdas.append(0.0)
    return lambdas


def minimize_common(width: float, gaps: int, samples: int) -> ScalarMinimum:
    best = ScalarMinimum(math.inf, math.nan)
    for index in range(1, samples):
        theta = (math.pi / 2) * index / samples
        value = common_value(width, gaps, theta)
        if value < best.value:
            best = ScalarMinimum(value, theta)

    try:
        from scipy.optimize import minimize_scalar
    except ImportError:
        return best

    result = minimize_scalar(
        lambda theta: common_value(width, gaps, theta),
        bounds=(1e-12, math.pi / 2 - 1e-12),
        method="bounded",
        options={"xatol": 1e-14},
    )
    if result.fun < best.value:
        best = ScalarMinimum(float(result.fun), float(result.x))
    return best


def chain_value(width: float, angles: Iterable[float]) -> float:
    values = tuple(angles)
    return sum(
        pair_gap(width if index % 2 == 0 else -width, values[index], values[index + 1])
        for index in range(len(values) - 1)
    )


def minimize_chain(
    width: float, gaps: int, incumbent: ScalarMinimum, maxiter: int, popsize: int
) -> ChainMinimum:
    try:
        from scipy.optimize import differential_evolution, minimize
    except ImportError as exc:
        raise SystemExit("scipy is required for --global-check") from exc

    common_angles = (incumbent.theta,) * (gaps + 1)
    common = ChainMinimum(incumbent.value, common_angles)

    local = minimize(
        lambda angles: chain_value(width, angles),
        common_angles,
        bounds=[(0.0, math.pi / 2)] * (gaps + 1),
        method="Nelder-Mead",
        options={"maxiter": 20_000, "xatol": 1e-12, "fatol": 1e-12},
    )
    local_minimum = ChainMinimum(
        float(local.fun), tuple(float(angle) for angle in local.x)
    )

    global_result = differential_evolution(
        lambda angles: chain_value(width, angles),
        [(0.0, math.pi / 2)] * (gaps + 1),
        seed=20260524 + gaps,
        maxiter=maxiter,
        popsize=popsize,
        tol=1e-10,
        polish=True,
        workers=1,
    )
    global_minimum = ChainMinimum(
        float(global_result.fun), tuple(float(angle) for angle in global_result.x)
    )
    return min((common, local_minimum, global_minimum), key=lambda item: item.value)


def parse_case(text: str) -> Case:
    match = re.fullmatch(
        r"\s*([0-9]+(?:\.[0-9]+)?)(?:x([0-9]+(?:\.[0-9]+)?))?\s*", text
    )
    if match is None:
        raise argparse.ArgumentTypeError(
            "case must have form WIDTH or WIDTHxHEIGHT, e.g. 0.67x3.72"
        )
    width = float(match.group(1))
    height = None if match.group(2) is None else float(match.group(2))
    return Case(width, height)


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Analyze alternating-edge strip chain thresholds"
    )
    parser.add_argument(
        "--case",
        type=parse_case,
        action="append",
        default=[],
        help="width or widthxheight case to analyze; may be repeated",
    )
    parser.add_argument(
        "--gaps",
        type=int,
        default=5,
        help="number of adjacent gaps in the alternating chain",
    )
    parser.add_argument(
        "--samples",
        type=int,
        default=20_000,
        help="common-orientation fallback scan resolution",
    )
    parser.add_argument(
        "--global-check",
        action="store_true",
        help="also optimize over independent orientations",
    )
    parser.add_argument("--maxiter", type=int, default=400)
    parser.add_argument("--popsize", type=int, default=20)
    parser.add_argument(
        "--dual-data",
        action="store_true",
        help="print theta/lambda data for the Rust dual certificate mode",
    )
    args = parser.parse_args()

    if args.gaps <= 0:
        raise SystemExit("--gaps must be positive")

    cases = args.case or [Case(0.67, 3.72), Case(0.66, 3.77), Case(0.65, 3.82)]
    plus_count = (args.gaps + 1) // 2
    minus_count = args.gaps // 2
    print(
        f"gaps={args.gaps} plus_steps={plus_count} minus_steps={minus_count}"
    )
    branch_pattern = ",".join("LA" if index % 2 == 0 else "LP" for index in range(args.gaps))
    for case in cases:
        common = minimize_common(case.width, args.gaps, args.samples)
        theta = stationary_common_angle(case.width, args.gaps, common.theta)
        common = ScalarMinimum(common_value(case.width, args.gaps, theta), theta)
        pieces = [
            f"w={case.width:.12g}",
            f"common={common.value:.12f}",
            f"theta={common.theta:.12f}",
        ]
        if case.height is not None:
            pieces.append(f"height={case.height:.12f}")
            pieces.append(f"margin={common.value - case.height:.12g}")
        print(" ".join(pieces))

        if args.global_check:
            chain = minimize_chain(
                case.width, args.gaps, common, args.maxiter, args.popsize
            )
            angles = ", ".join(f"{angle:.12f}" for angle in chain.angles)
            print(
                f"  independent={chain.value:.12f} "
                f"delta={chain.value - common.value:.3g} angles=({angles})"
            )
        if args.dual_data:
            lambdas = dual_lambdas(case.width, args.gaps, common.theta)
            lambda_text = ",".join(f"{value:.17g}" for value in lambdas)
            print(
                "  dual "
                f"branch_pattern={branch_pattern} "
                f"theta={common.theta:.17g} "
                f"lambdas={lambda_text}"
            )


if __name__ == "__main__":
    main()
