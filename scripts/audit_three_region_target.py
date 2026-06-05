#!/usr/bin/env python3
"""Audit the candidate complete N_max=3 region against exact atlas rows.

This is a diagnostic script only.  It reads persisted atlas rows and compares
the current continuous target

    N_max(w,h) = 3  iff  w < 1 and T_3(w) <= h < T_4(w)

against rows whose stored lower and upper bounds already agree.  It does not
modify atlas inputs or participate in atlas closure.
"""

from __future__ import annotations

import argparse
import csv
import math
from dataclasses import dataclass
from pathlib import Path
from typing import Callable


XI = (4.0 * math.sqrt(2.0) - 2.0 * math.sqrt(3.0)) / 5.0
TAU = (math.sqrt(2.0) - 1.0) / 2.0
INV_SQRT2 = 1.0 / math.sqrt(2.0)


def t3(width: float) -> float:
    if width <= XI:
        return math.sqrt(4.0 - width * width)
    if width <= INV_SQRT2:
        return 2.0 * math.sqrt(2.0) - 2.0 * width
    return 1.0 / width


def branch_b(width: float, theta: float) -> float:
    c = math.cos(theta)
    s = math.sin(theta)
    return 2.0 * (1.0 - width * c) / s + (1.0 - width * s) / c


def golden_minimum(
    func: Callable[[float], float], low: float, high: float, iterations: int = 100
) -> float:
    inv_phi = (math.sqrt(5.0) - 1.0) / 2.0
    left = high - inv_phi * (high - low)
    right = low + inv_phi * (high - low)
    f_left = func(left)
    f_right = func(right)
    for _ in range(iterations):
        if f_left <= f_right:
            high = right
            right = left
            f_right = f_left
            left = high - inv_phi * (high - low)
            f_left = func(left)
        else:
            low = left
            left = right
            f_left = f_right
            right = low + inv_phi * (high - low)
            f_right = func(right)
    return min(f_left, f_right)


def min_branch_b(width: float, samples: int) -> float:
    eps = 1e-10
    values = [math.inf]
    for index in range(1, samples):
        theta = (math.pi / 2.0) * index / samples
        values.append(branch_b(width, theta))
    values.append(math.inf)

    best = min(values)
    for index in range(1, samples):
        if values[index] <= values[index - 1] and values[index] <= values[index + 1]:
            low_index = max(1, index - 1)
            high_index = min(samples - 1, index + 1)
            low = max(eps, (math.pi / 2.0) * low_index / samples)
            high = min(math.pi / 2.0 - eps, (math.pi / 2.0) * high_index / samples)
            best = min(
                best,
                golden_minimum(lambda theta: branch_b(width, theta), low, high),
            )
    return best


def z4(width: float, samples: int) -> float:
    first = math.sqrt(9.0 - width * width)
    second = min_branch_b(width, samples)
    return min(first, second)


def t4(width: float, samples: int) -> float:
    if width <= TAU:
        return math.sqrt(9.0 - width * width)
    if width < INV_SQRT2:
        return z4(width, samples)
    return 1.0 / width + math.sqrt(1.0 - width * width)


@dataclass(frozen=True)
class Mismatch:
    a: float
    b: float
    value: int
    predicted: bool
    lower_threshold: float | None
    upper_threshold: float | None


def predicted_three(
    width: float,
    height: float,
    lower: float | None,
    upper: float | None,
    tolerance: float,
) -> tuple[bool, bool]:
    if width >= 1.0:
        return False, abs(width - 1.0) <= tolerance
    assert lower is not None and upper is not None
    ambiguous = abs(height - lower) <= tolerance or abs(height - upper) <= tolerance
    return lower <= height < upper, ambiguous


def audit(atlas_path: Path, samples: int, tolerance: float) -> tuple[int, int, list[Mismatch]]:
    exact_rows = 0
    ambiguous_rows = 0
    mismatches: list[Mismatch] = []
    threshold_cache: dict[float, tuple[float, float] | tuple[None, None]] = {}

    with atlas_path.open(newline="") as stream:
        for row in csv.DictReader(stream):
            lower_bound = int(row["lower"])
            upper_bound = int(row["upper"])
            if lower_bound != upper_bound:
                continue
            exact_rows += 1
            a = float(row["a"])
            b = float(row["b"])
            width = min(a, b)
            height = max(a, b)
            if width not in threshold_cache:
                threshold_cache[width] = (
                    (None, None)
                    if width >= 1.0
                    else (t3(width), t4(width, samples))
                )
            lower_threshold, upper_threshold = threshold_cache[width]
            predicted, ambiguous = predicted_three(
                width, height, lower_threshold, upper_threshold, tolerance
            )
            if ambiguous:
                ambiguous_rows += 1
                continue
            actual = lower_bound == 3
            if predicted != actual:
                mismatches.append(
                    Mismatch(
                        a=a,
                        b=b,
                        value=lower_bound,
                        predicted=predicted,
                        lower_threshold=lower_threshold,
                        upper_threshold=upper_threshold,
                    )
                )
    return exact_rows, ambiguous_rows, mismatches


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Audit the candidate complete N_max=3 region against exact atlas rows"
    )
    parser.add_argument(
        "--atlas-path", type=Path, default=Path("atlas/bounds.csv")
    )
    parser.add_argument(
        "--samples",
        type=int,
        default=2000,
        help="coarse theta samples used before golden refinement of the B branch",
    )
    parser.add_argument("--tolerance", type=float, default=1e-8)
    parser.add_argument("--max-examples", type=int, default=20)
    args = parser.parse_args()

    exact_rows, ambiguous_rows, mismatches = audit(
        args.atlas_path, args.samples, args.tolerance
    )
    print(f"exact rows checked: {exact_rows}")
    print(f"boundary-ambiguous rows skipped: {ambiguous_rows}")
    print(f"mismatches: {len(mismatches)}")
    for mismatch in mismatches[: args.max_examples]:
        print(
            "  "
            f"{mismatch.a:.2f} x {mismatch.b:.2f}: "
            f"atlas={mismatch.value}, predicted_three={mismatch.predicted}, "
            f"T3={mismatch.lower_threshold}, T4={mismatch.upper_threshold}"
        )
    if mismatches:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
