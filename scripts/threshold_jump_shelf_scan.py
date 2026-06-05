#!/usr/bin/env python3
"""Scan scalar necessary conditions for threshold jump shelves.

This is an exploratory companion to the threshold-continuity chapter.  It
samples possible pairs ``(a, c)``, where ``c`` is the left limit of
``T_k`` at a hypothetical jump, and rejects points that violate the scalar
obstructions proved in the book:

* exact strip ranges;
* the diagonal position forced by the symmetric shelf;
* the need for some threshold height ``b < c`` not already removed by the
  center-bound/grid-capacity no-jump criterion;
* integer-grid, rotated-lattice, and exact sampled-coset lower-left capacity;
* diagonal-chain, alternating-chain, odd two-column, tiled corner-center, and
  rectangular sheared-grid construction envelopes.
* catalogued finite layered-row construction points.

The script is deliberately not an atlas source step.  It does not import
witnesses, update CSVs, certify bounds, or participate in atlas closure.
Surviving sampled points are not candidate jumps; they are only places where
the current scalar obstructions do not yet explain continuity.
"""

from __future__ import annotations

import argparse
import math
import random
from collections import Counter
from collections.abc import Iterable
from dataclasses import dataclass
from functools import lru_cache


TAU = (math.sqrt(2.0) - 1.0) / 2.0
WIDE_STRIP_START = 1.0 / math.sqrt(2.0)


@dataclass(frozen=True)
class ShelfPoint:
    a: float
    c: float


@dataclass(frozen=True)
class ConstructionPoint:
    width: float
    height: float
    count: int
    source: str


@dataclass(frozen=True)
class LatticeVector:
    p: int
    q: int
    d: int


def explicit_construction_points() -> list[ConstructionPoint]:
    """Catalogued finite lower-bound points from lattice_constructions.tex."""

    root2 = math.sqrt(2.0)
    root5 = math.sqrt(5.0)
    points = [
        ConstructionPoint(4.0 / root5, root5, 7, "seven-square-layered-rows"),
        ConstructionPoint(5.0 / (2.0 * root2), 5.0 / (2.0 * root2), 6, "small-45-layered-square"),
        ConstructionPoint(7.0 / (2.0 * root2), 7.0 / (2.0 * root2), 10, "small-45-layered-square"),
        ConstructionPoint(11.0 / (2.0 * root2), 11.0 / (2.0 * root2), 21, "small-45-layered-square"),
        ConstructionPoint(13.0 / (2.0 * root2), 13.0 / (2.0 * root2), 28, "small-45-layered-square"),
        ConstructionPoint(6.0 / math.sqrt(10.0), 20.0 / (3.0 * math.sqrt(10.0)), 7, "rational-offset-layered-rows"),
        ConstructionPoint(10.0 / math.sqrt(29.0), 58.0 / (5.0 * math.sqrt(29.0)), 7, "rational-offset-layered-rows"),
        ConstructionPoint(6.0 / math.sqrt(13.0), 26.0 / (3.0 * math.sqrt(13.0)), 7, "rational-offset-layered-rows"),
        ConstructionPoint(10.0 / math.sqrt(34.0), 68.0 / (5.0 * math.sqrt(34.0)), 7, "rational-offset-layered-rows"),
        ConstructionPoint(10.0 / math.sqrt(26.0), 57.0 / (5.0 * math.sqrt(26.0)), 8, "rational-offset-layered-rows"),
        ConstructionPoint(8.0 / math.sqrt(17.0), 19.0 / (2.0 * math.sqrt(17.0)), 8, "rational-offset-layered-rows"),
        ConstructionPoint(6.0 / math.sqrt(10.0), math.sqrt(10.0), 10, "rational-offset-layered-rows"),
        ConstructionPoint(10.0 / math.sqrt(29.0), 87.0 / (5.0 * math.sqrt(29.0)), 10, "rational-offset-layered-rows"),
        ConstructionPoint(4.0 / root5, 15.0 / (2.0 * root5), 10, "rational-offset-layered-rows"),
        ConstructionPoint(10.0 / math.sqrt(34.0), 102.0 / (5.0 * math.sqrt(34.0)), 10, "rational-offset-layered-rows"),
        ConstructionPoint(6.0 / math.sqrt(13.0), math.sqrt(13.0), 10, "rational-offset-layered-rows"),
        ConstructionPoint(10.0 / math.sqrt(41.0), 123.0 / (5.0 * math.sqrt(41.0)), 10, "rational-offset-layered-rows"),
        ConstructionPoint(8.0 / 5.0, 15.0 / 4.0, 10, "rational-offset-layered-rows"),
        ConstructionPoint(6.0 / root5, 13.0 / (2.0 * root5), 12, "rational-offset-layered-rows"),
        ConstructionPoint(15.0 / math.sqrt(29.0), 77.0 / (5.0 * math.sqrt(29.0)), 12, "rational-offset-layered-rows"),
        ConstructionPoint(79.0 / (16.0 * root2), 41.0 / (8.0 * root2), 17, "rational-offset-layered-rows"),
    ]
    return points


def lattice_vectors(max_d: int) -> list[LatticeVector]:
    limit = math.isqrt(max_d) + 1
    vectors: list[LatticeVector] = []
    for p in range(0, limit + 1):
        for q in range(0, limit + 1):
            d = p * p + q * q
            if d == 0 or d > max_d:
                continue
            vectors.append(LatticeVector(p, q, d))
    return vectors


def represented_square_sums(max_d: int) -> list[int]:
    limit = math.isqrt(max_d) + 1
    values: set[int] = set()
    for p in range(-limit, limit + 1):
        for q in range(-limit, limit + 1):
            d = p * p + q * q
            if 0 < d <= max_d:
                values.add(d)
    return sorted(values)


def in_fixed_side_exact_range(a: float, tolerance: float) -> bool:
    return a <= TAU + tolerance or (
        WIDE_STRIP_START - tolerance <= a <= 1.0 + tolerance
    )


def possible_shelf_height_interval(
    c: float, tolerance: float
) -> tuple[float, float] | None:
    """Return the possible range for b, given the exact-strip shelf exclusion."""

    if c <= TAU + tolerance:
        return None
    if c <= WIDE_STRIP_START + tolerance:
        return (TAU, c)
    if c <= 1.0 + tolerance:
        return None
    return (1.0, c)


def has_possible_threshold_height(
    a: float, c: float, k: int, tolerance: float
) -> bool:
    """Check whether some b<c survives the threshold-point no-jump tests."""

    interval = possible_shelf_height_interval(c, tolerance)
    if interval is None:
        return False

    low, high = interval
    if c > a + tolerance:
        low = max(low, a)
    if low >= high - tolerance:
        return False

    q = math.floor(a)
    alpha = a - q

    # Try each possible value r=floor(b).  The tests are monotone in b on a
    # fixed floor interval, so it is enough to look at the supremum below the
    # right endpoint.
    for r in range(0, max(1, math.ceil(high + tolerance)) + 1):
        if k <= (q + 1) * (r + 1):
            continue

        lower = max(low, float(r), k / (a + 1.0) - 1.0)
        upper = min(high, float(r + 1))
        if lower >= upper - tolerance:
            continue

        beta_sup = upper - r
        fractional_excess_sup = (
            alpha * (r + 1) + beta_sup * (q + 1) + alpha * beta_sup
        )
        if fractional_excess_sup >= 1.0 - tolerance:
            return True

    return False


def violates_rotated_lattice(
    a: float, c: float, k: int, square_sums: Iterable[int], tolerance: float
) -> bool:
    for d in square_sums:
        root = math.sqrt(d)
        if (
            math.ceil(a * root - tolerance)
            * math.ceil(c * root - tolerance)
            > d * (k - 1)
        ):
            return True
    return False


@lru_cache(maxsize=None)
def max_sampled_coset_count(p: int, q: int, m: int, n: int) -> int:
    d = p * p + q * q
    counts: Counter[tuple[int, int]] = Counter()
    for x in range(m + 1):
        for y in range(n + 1):
            # A difference lies in L_w exactly when both coordinates of
            # A^{-1}(x,y) have numerator divisible by d.
            key = ((p * x + q * y) % d, (-q * x + p * y) % d)
            counts[key] += 1
    return max(counts.values(), default=0)


def violates_exact_sampled_lattice(
    a: float,
    c: float,
    k: int,
    vectors: Iterable[LatticeVector],
    tolerance: float,
) -> bool:
    for vector in vectors:
        root = math.sqrt(vector.d)
        m = math.ceil(a * root - tolerance) - 1
        n = math.ceil(c * root - tolerance) - 1
        if m < 0 or n < 0:
            continue
        if max_sampled_coset_count(vector.p, vector.q, m, n) >= k:
            return True
    return False


def violates_tiled_corner_center(
    a: float, c: float, k: int, tolerance: float
) -> bool:
    limit = math.isqrt(k) + 4
    for m in range(1, limit + 1):
        a_term = (m * m) / (a * a)
        for n in range(1, limit + 1):
            if (m + 1) * (n + 1) + m * n < k:
                continue
            if a_term + (n * n) / (c * c) < 1.0 - tolerance:
                return True
    return False


def violates_sheared_grid(a: float, c: float, k: int, tolerance: float) -> bool:
    for rows in range(2, k + 2):
        row_span = rows - 1
        for columns in range(2, k + 2):
            if rows * columns < k:
                continue

            column_span = columns - 1
            if c <= row_span + tolerance:
                bound = column_span * row_span / c + math.sqrt(
                    max(0.0, row_span * row_span - c * c)
                )
                if a > bound + tolerance:
                    return True
            elif a > column_span + tolerance:
                return True

            if a <= row_span + tolerance:
                bound = column_span * row_span / a + math.sqrt(
                    max(0.0, row_span * row_span - a * a)
                )
                if c > bound + tolerance:
                    return True
            elif c > column_span + tolerance:
                return True

    return False


def violates_explicit_construction_point(
    a: float,
    c: float,
    k: int,
    construction_points: Iterable[ConstructionPoint],
    tolerance: float,
) -> bool:
    for point in construction_points:
        if point.count < k:
            continue
        if point.width < a - tolerance and point.height < c - tolerance:
            return True
        if point.height < a - tolerance and point.width < c - tolerance:
            return True
    return False


def rejection_reason(
    point: ShelfPoint,
    k: int,
    square_sums: list[int],
    exact_lattice_vectors: list[LatticeVector],
    construction_points: list[ConstructionPoint],
    tolerance: float,
) -> str:
    a = point.a
    c = point.c

    if k <= 4:
        return "known-continuous-k<=4"
    if in_fixed_side_exact_range(a, tolerance):
        return "fixed-side-exact-strip-range"
    if possible_shelf_height_interval(c, tolerance) is None:
        return "shelf-height-exact-strip-range"
    if not has_possible_threshold_height(a, c, k, tolerance):
        return "no-threshold-b-survives-center-tests"
    if (a + 1.0) * (c + 1.0) <= k + tolerance:
        return "center-bound-below-left-limit"
    if math.ceil(a - tolerance) * math.ceil(c - tolerance) > k - 1:
        return "integer-grid-lower-left"
    if a * a + c * c > (k - 1) * (k - 1) + tolerance:
        return "diagonal-chain-envelope"

    alternating_bound = (k - 1) * max(1.0 / math.sqrt(2.0), math.sqrt(2.0) - a)
    if c > alternating_bound + tolerance:
        return "alternating-chain-envelope"

    if k % 2 == 1 and a <= 1.0 + tolerance:
        if c > ((k - 1) // 2) / a + tolerance:
            return "odd-two-column-envelope"

    if violates_rotated_lattice(a, c, k, square_sums, tolerance):
        return "rotated-lattice-lower-left"
    if violates_exact_sampled_lattice(a, c, k, exact_lattice_vectors, tolerance):
        return "exact-sampled-lattice-lower-left"
    if violates_tiled_corner_center(a, c, k, tolerance):
        return "tiled-corner-center-envelope"
    if violates_sheared_grid(a, c, k, tolerance):
        return "rectangular-sheared-grid-envelope"
    if violates_explicit_construction_point(a, c, k, construction_points, tolerance):
        return "explicit-construction-point"

    return "survives"


def band_samples(low: float, high: float, samples: int) -> Iterable[float]:
    if high <= low:
        return
    for index in range(samples):
        yield low + (high - low) * (index + 0.5) / samples


def deterministic_points(k: int, samples: int, max_side: float) -> Iterable[ShelfPoint]:
    side_limit = min(float(k - 1), max_side)
    a_bands = [(TAU, WIDE_STRIP_START)]
    c_bands = [(TAU, WIDE_STRIP_START)]
    if side_limit > 1.0:
        a_bands.append((1.0, side_limit))
        c_bands.append((1.0, side_limit))

    for a_low, a_high in a_bands:
        for c_low, c_high in c_bands:
            for a in band_samples(a_low, a_high, samples):
                for c in band_samples(c_low, c_high, samples):
                    yield ShelfPoint(a, c)


def random_points(
    k: int, count: int, max_side: float, rng: random.Random
) -> Iterable[ShelfPoint]:
    side_limit = min(float(k - 1), max_side)
    a_bands = [(TAU, WIDE_STRIP_START)]
    c_bands = [(TAU, WIDE_STRIP_START)]
    if side_limit > 1.0:
        a_bands.append((1.0, side_limit))
        c_bands.append((1.0, side_limit))

    for _ in range(count):
        a_low, a_high = rng.choice(a_bands)
        c_low, c_high = rng.choice(c_bands)
        yield ShelfPoint(
            rng.uniform(a_low, a_high),
            rng.uniform(c_low, c_high),
        )


def summarize_survivors(survivors: list[ShelfPoint]) -> str:
    if not survivors:
        return ""
    a_values = [point.a for point in survivors]
    c_values = [point.c for point in survivors]
    return (
        f" a=[{min(a_values):.6g},{max(a_values):.6g}]"
        f" c=[{min(c_values):.6g},{max(c_values):.6g}]"
    )


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--k-min", type=int, default=5)
    parser.add_argument("--k-max", type=int, default=16)
    parser.add_argument(
        "--samples",
        type=int,
        default=80,
        help="Deterministic midpoint samples per side band.",
    )
    parser.add_argument(
        "--random-samples",
        type=int,
        default=0,
        help="Use this many random points per k instead of the deterministic grid.",
    )
    parser.add_argument("--seed", type=int, default=20260613)
    parser.add_argument(
        "--max-side",
        type=float,
        default=8.0,
        help="Largest a or c value sampled in the broad bands.",
    )
    parser.add_argument(
        "--rotated-d-max",
        type=int,
        default=80,
        help="Check rotated-lattice obstructions for D up to this value.",
    )
    parser.add_argument(
        "--exact-coset-d-max",
        type=int,
        default=40,
        help="Check exact sampled-coset obstructions for vectors with D up to this value; use 0 to disable.",
    )
    parser.add_argument(
        "--max-examples",
        type=int,
        default=4,
        help="Number of surviving sampled points to print for each k.",
    )
    parser.add_argument("--tolerance", type=float, default=1.0e-12)
    return parser.parse_args()


def main() -> None:
    args = parse_args()
    square_sums = represented_square_sums(args.rotated_d_max)
    exact_lattice_vectors = (
        lattice_vectors(args.exact_coset_d_max)
        if args.exact_coset_d_max > 0
        else []
    )
    construction_points = explicit_construction_points()
    rng = random.Random(args.seed)

    for k in range(args.k_min, args.k_max + 1):
        reasons: Counter[str] = Counter()
        survivors: list[ShelfPoint] = []
        if args.random_samples:
            points = random_points(k, args.random_samples, args.max_side, rng)
        else:
            points = deterministic_points(k, args.samples, args.max_side)

        for point in points:
            reason = rejection_reason(
                point,
                k,
                square_sums,
                exact_lattice_vectors,
                construction_points,
                args.tolerance,
            )
            reasons[reason] += 1
            if reason == "survives":
                survivors.append(point)

        tested = sum(reasons.values())
        print(
            f"k={k}: tested={tested} survivors={len(survivors)}"
            f"{summarize_survivors(survivors)}"
        )
        if survivors and args.max_examples > 0:
            for point in survivors[: args.max_examples]:
                print(f"  example a={point.a:.9g} c={point.c:.9g}")
        for reason, count in reasons.most_common(5):
            if reason == "survives":
                continue
            print(f"  {reason}: {count}")


if __name__ == "__main__":
    main()
