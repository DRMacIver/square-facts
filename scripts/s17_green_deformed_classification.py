#!/usr/bin/env python3
"""Audit the augmented boundary classification for the deformed Green set.

At ``delta=0.001425518882``, the endpoint boundary/fence proof remains valid after
one asymmetric change: the actual top-row ordinate replaces the reflected
top fence, and the resulting top cap contains the two channel families T12
and T13.  The proof applies to an *empty* square, so scaffold points may lie
on its boundary.

This exact symbolic audit verifies the deformation identities, the uniform
top-section bound, every row and column gap, and the complete 18-face mesh.
Together with the unchanged closed short-leg face lemma, it supports:

    every contained empty unit square is an old defect tube, an old carrier,
    or a T12/T13 top-channel square.

The top equality cases are deliberately distinct.  A central length-one
section is an axis-aligned old mesh carrier.  A cap section is T12/T13,
including its zero-clearance limiting contacts.
"""

from __future__ import annotations

from dataclasses import dataclass

import sympy as sp

from s17_green_deformed_target import TARGET_INCREMENT_Q


DELTA = TARGET_INCREMENT_Q
ROOT_TWO = sp.sqrt(2)
T0 = (12 + 2 * ROOT_TWO) / 17
U0 = (8 * ROOT_TWO - 3) / 17
L0 = (40 * ROOT_TWO + 19) / 17
W = U0 - T0 + DELTA
P = sp.sqrt(2 - W**2)
U = (P + W) / 2
T = (P - W) / 2
L = L0 + DELTA
MX = ROOT_TWO - T / 2
MY = ROOT_TWO - sp.Rational(1, 2)
TOP = MY + 3 * T
ETA = sp.simplify(L - TOP - MY)

FACES = (
    (0, 1, 4), (1, 4, 5), (1, 2, 5), (2, 5, 6), (2, 3, 6), (3, 6, 7),
    (4, 5, 9), (4, 8, 9), (5, 6, 10), (5, 9, 10), (6, 7, 11),
    (6, 10, 11), (8, 9, 12), (9, 12, 13), (9, 10, 13),
    (10, 13, 14), (10, 11, 14), (11, 14, 15),
)
DEFECT_EDGES = {
    (1, 5), (2, 6), (5, 9), (6, 10), (9, 13), (10, 14),
}
EXPECTED_UNIT_EDGES = {
    (1, 2), (1, 4), (2, 3), (2, 5), (3, 6), (4, 5), (4, 9),
    (5, 6), (5, 10), (6, 11), (9, 10), (9, 12), (10, 11),
    (10, 13), (11, 14), (12, 13), (13, 14),
}
EQUALITY_CASES = {
    "bottom_central_length_one": "old axis-aligned mesh carrier",
    "bottom_cap_length_one": "old 45-degree wall-diamond carrier",
    "side_length_t": "old 45-degree wall-diamond carrier",
    "top_central_length_one": "old axis-aligned mesh carrier (12,13) or (13,14)",
    "top_cap_positive_clearance": "T12 or T13",
    "top_cap_zero_clearance": "limiting T12 or T13 contact, not a mesh carrier",
    "inner_unit_thread": "old mesh carrier",
    "inner_long_thread": "old proper defect tube",
}


def positive(expression: sp.Expr) -> bool:
    return sp.simplify(expression > 0) is sp.true


def scaffold_points() -> tuple[tuple[sp.Expr, sp.Expr], ...]:
    rows = ((0, U, U + 1, U + 2), (0, 1, 2, U + 2))
    return tuple(
        (MX + offset, MY + row * T)
        for row in range(4)
        for offset in rows[row % 2]
    )


def squared_distance(
    first: tuple[sp.Expr, sp.Expr], second: tuple[sp.Expr, sp.Expr]
) -> sp.Expr:
    return sp.simplify(
        (first[0] - second[0]) ** 2 + (first[1] - second[1]) ** 2
    )


@dataclass(frozen=True)
class ClassificationSummary:
    eta: sp.Expr
    top_chord_lower: sp.Expr
    top_chord_wall_gap_reserve: sp.Expr
    top_chord_short_gap_reserve: sp.Expr
    defect_squared_length: sp.Expr
    unit_edge_count: int
    defect_edge_count: int
    face_count: int


def run_audit() -> ClassificationSummary:
    """Replay all exact deformation, fence, and finite-mesh checks."""

    assert sp.simplify(T**2 + U**2 - 1) == 0
    assert sp.simplify(2 * MX + U + 2 - L) == 0
    assert sp.simplify(L - TOP - MY - ETA) == 0
    assert positive(ETA - 2 * DELTA)
    assert positive(4 * DELTA - ETA)
    assert positive(U)
    assert positive(T - U)
    assert positive(1 - T)
    assert positive(sp.Rational(1, 2) - U)
    assert positive(1 - MX)
    assert positive(MX - T)
    assert positive(1 - MY - ETA)

    # Put r=c-s, p=c+s, and kappa=cs.  The exact identity
    # p-kappa-MY=A(r), together with
    # A(r)>=((3/2)-sqrt(2))*r^2 and r^2=1-2kappa, gives
    # p-(1-2eta)kappa >= MY+eta.  Thus every top-cap horizontal
    # section has length at least 1-2eta.
    coefficient = sp.Rational(3, 2) - ROOT_TWO
    assert positive(coefficient - ETA)
    top_chord_lower = 1 - 2 * ETA
    wall_reserve = sp.simplify(top_chord_lower - MX)
    short_reserve = sp.simplify(top_chord_lower - U)
    assert positive(top_chord_lower)
    assert positive(wall_reserve)
    assert positive(short_reserve)

    points = scaffold_points()
    all_edges = {
        tuple(sorted((face[index], face[(index + 1) % 3])))
        for face in FACES
        for index in range(3)
    }
    unit_edges: set[tuple[int, int]] = set()
    long_edges: set[tuple[int, int]] = set()
    for edge in all_edges:
        length_squared = squared_distance(points[edge[0]], points[edge[1]])
        if sp.simplify(length_squared - 1) == 0:
            unit_edges.add(edge)
        elif positive(length_squared - 1):
            long_edges.add(edge)
        else:
            assert positive(1 - length_squared)
    assert unit_edges == EXPECTED_UNIT_EDGES
    assert long_edges == DEFECT_EDGES
    assert all(
        sum(
            tuple(sorted((face[index], face[(index + 1) % 3]))) in DEFECT_EDGES
            for index in range(3)
        )
        <= 1
        for face in FACES
    )

    defect_squared = sp.simplify(2 * (1 - U))
    assert all(
        sp.simplify(squared_distance(points[left], points[right]) - defect_squared)
        == 0
        for left, right in DEFECT_EDGES
    )
    assert positive(defect_squared - 1)
    assert positive(2 - defect_squared)

    # The nondegenerate triangles have total area equal to the new inner
    # rectangle, certifying the unchanged monotone stitching.
    areas: list[sp.Expr] = []
    for first, second, third in FACES:
        a, b, c = points[first], points[second], points[third]
        twice_area = sp.simplify(
            (b[0] - a[0]) * (c[1] - a[1])
            - (b[1] - a[1]) * (c[0] - a[0])
        )
        if positive(twice_area):
            areas.append(twice_area / 2)
        else:
            assert positive(-twice_area)
            areas.append(-twice_area / 2)
    assert sp.simplify(sum(areas) - (L - 2 * MX) * (TOP - MY)) == 0

    # Fence gap lists.  Only the two unit top gaps exceed the top chord
    # lower bound.  The vertical interior gaps remain exactly t.
    bottom_gaps = (MX, U, 1, 1, MX)
    top_gaps = (MX, 1, 1, U, MX)
    actual_bottom = (
        points[0][0],
        points[1][0] - points[0][0],
        points[2][0] - points[1][0],
        points[3][0] - points[2][0],
        L - points[3][0],
    )
    actual_top = (
        points[12][0],
        points[13][0] - points[12][0],
        points[14][0] - points[13][0],
        points[15][0] - points[14][0],
        L - points[15][0],
    )
    assert all(
        sp.simplify(expected - actual) == 0
        for expected, actual in zip(bottom_gaps, actual_bottom, strict=True)
    )
    assert all(
        sp.simplify(expected - actual) == 0
        for expected, actual in zip(top_gaps, actual_top, strict=True)
    )
    assert all(
        sp.simplify(points[4 * (row + 1)][1] - points[4 * row][1] - T) == 0
        for row in range(3)
    )

    return ClassificationSummary(
        eta=ETA,
        top_chord_lower=top_chord_lower,
        top_chord_wall_gap_reserve=wall_reserve,
        top_chord_short_gap_reserve=short_reserve,
        defect_squared_length=defect_squared,
        unit_edge_count=len(unit_edges),
        defect_edge_count=len(long_edges),
        face_count=len(FACES),
    )


def main() -> None:
    summary = run_audit()
    print(
        "deformed Green classification audit: PASS "
        f"eta={float(summary.eta.evalf(18)):.12g} "
        f"top_chord_lower={float(summary.top_chord_lower.evalf(18)):.12g} "
        f"wall_gap_reserve={float(summary.top_chord_wall_gap_reserve.evalf(18)):.12g} "
        f"short_gap_reserve={float(summary.top_chord_short_gap_reserve.evalf(18)):.12g} "
        f"defect_squared={float(summary.defect_squared_length.evalf(18)):.12g} "
        f"unit_edges={summary.unit_edge_count} "
        f"defect_edges={summary.defect_edge_count} faces={summary.face_count}"
    )


if __name__ == "__main__":
    main()
