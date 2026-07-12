#!/usr/bin/env python3
"""Exact robust countermodel to the center-only Delaunay-kite question.

Put ``sigma = 101/100`` and take the even-parity points ``(i,j)`` in
``{0,...,5}^2``, deleting ``(0,0)``.  Map the remaining seventeen points to

    z_ij = (c,c) + sigma/sqrt(2) * (i,j),
    c = (18/5 - 5*sigma/sqrt(2))/2.

They lie strictly inside a side-``18/5`` square.  In the common orthonormal
frame

    u = (1,1)/sqrt(2),   v = (-1,1)/sqrt(2),

their coordinates are a subset of ``sigma * Z^2``.  Hence unit squares with
this common frame and these centers have pairwise disjoint interiors, with
strict separating reserve ``sigma-1 = 1/100``.

The same center set has all pair distances greater than one and every triple
perimeter greater than ``1+sqrt(5)``.  It therefore falsifies the center-only
Delaunay-kite forcing question: if any four centers satisfied the shared-base
kite theorem, the explicit four squares at those centers could not be
pairwise disjoint.  This excludes every four-subset, independently of which
diagonals are chosen in degenerate Delaunay faces.

All assertions use exact integer or rational arithmetic.  The elementary
strict radical comparisons are recorded as squared integer inequalities.
The final perturbation audit gives a nonempty open ball of countermodels, so
generic-position examples exist as well.
"""

from fractions import Fraction as F
from itertools import combinations


if not __debug__:
    raise RuntimeError("countermodel assertions require Python without -O")


SIDE = F(18, 5)
SIGMA = F(101, 100)
PERTURBATION_RADIUS = F(1, 1000)

ALL_PARITY_POINTS = tuple(
    (i, j)
    for i in range(6)
    for j in range(6)
    if (i + j) % 2 == 0
)
POINTS = tuple(point for point in ALL_PARITY_POINTS if point != (0, 0))


def frame_coordinates(point):
    """Integer coordinates along the common 45-degree frame."""

    i, j = point
    assert (i + j) % 2 == 0
    return (i + j) // 2, (-i + j) // 2


FRAME_POINTS = tuple(map(frame_coordinates, POINTS))


def squared_frame_distance(left, right):
    dm = left[0] - right[0]
    dn = left[1] - right[1]
    return dm * dm + dn * dn


def separator_margin(left, right):
    dm = abs(left[0] - right[0])
    dn = abs(left[1] - right[1])
    return SIGMA * max(dm, dn) - 1


def main():
    assert len(ALL_PARITY_POINTS) == 18
    assert len(POINTS) == len(set(POINTS)) == 17
    assert len(FRAME_POINTS) == len(set(FRAME_POINTS)) == 17

    # Since 140/99 < sqrt(2), the global coordinate span satisfies
    #
    #   5 sigma / sqrt(2) < 5 sigma * 99/140 = 9999/2800 < 18/5.
    #
    # Centering the construction leaves more than 81/5600 at every wall.
    sqrt2_lower = F(140, 99)
    assert sqrt2_lower * sqrt2_lower < 2  # 19600 < 19602.
    span_upper = 5 * SIGMA / sqrt2_lower
    assert span_upper == F(9999, 2800)
    assert span_upper < SIDE
    wall_margin_lower = (SIDE - span_upper) / 2
    assert wall_margin_lower == F(81, 5600)

    pair_squared_distances = []
    separator_margins = []
    for left, right in combinations(FRAME_POINTS, 2):
        pair_squared_distances.append(
            SIGMA * SIGMA * squared_frame_distance(left, right)
        )
        separator_margins.append(separator_margin(left, right))

    # Euclidean distance is at least sigma, and one common frame axis gives
    # a unit-square separating gap of at least sigma-1.
    assert min(pair_squared_distances) == SIGMA * SIGMA
    assert min(separator_margins) == SIGMA - 1 == F(1, 100)

    triple_distance_patterns = []
    for first, second, third in combinations(FRAME_POINTS, 3):
        squared_distances = tuple(
            sorted(
                (
                    squared_frame_distance(first, second),
                    squared_frame_distance(first, third),
                    squared_frame_distance(second, third),
                )
            )
        )
        triple_distance_patterns.append(squared_distances)

    # The shortest integer-lattice triangle has side lengths 1,1,sqrt(2).
    assert min(triple_distance_patterns) == (1, 1, 2)

    # Exact rational bracketing gives a convenient strict perimeter reserve:
    # sqrt(2)>7/5 and sqrt(5)<9/4, so
    #
    #   sigma(2+sqrt(2)) - (1+sqrt(5)) > 23/125.
    assert 7 * 7 < 2 * 5 * 5
    assert 5 * 4 * 4 < 9 * 9
    triple_perimeter_lower = SIGMA * (2 + F(7, 5))
    triple_target_upper = 1 + F(9, 4)
    triple_reserve_lower = triple_perimeter_lower - triple_target_upper
    assert triple_reserve_lower == F(23, 125)

    # If every center is perturbed by a vector of Euclidean norm at most
    # 1/1000, each relative frame projection and pair distance changes by at
    # most 2/1000, while each triangle perimeter changes by at most 6/1000.
    # Thus the construction has an explicit open robustness neighborhood.
    robust_wall = wall_margin_lower - PERTURBATION_RADIUS
    robust_separator = SIGMA - 1 - 2 * PERTURBATION_RADIUS
    robust_triple = triple_reserve_lower - 6 * PERTURBATION_RADIUS
    assert robust_wall > 0
    assert robust_separator == F(1, 125) > 0
    assert robust_triple == F(89, 500) > 0

    print("17-point parity-lattice Delaunay-kite countermodel")
    print(f"integer parity points: {POINTS}")
    print(f"certified wall margin greater than: {wall_margin_lower}")
    print(f"minimum pair-distance reserve: {SIGMA - 1}")
    print(f"minimum common-frame separator reserve: {min(separator_margins)}")
    print(f"certified triple-perimeter reserve greater than: {triple_reserve_lower}")
    print(f"robust perturbation radius: {PERTURBATION_RADIUS}")
    print(f"post-perturbation wall reserve greater than: {robust_wall}")
    print(f"post-perturbation separator reserve: {robust_separator}")
    print(f"post-perturbation triple reserve greater than: {robust_triple}")
    print("no four-subset can satisfy the shared-base kite obstruction")


if __name__ == "__main__":
    main()
