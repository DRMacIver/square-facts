#!/usr/bin/env python3
"""Audit the augmented boundary classification for the deformed Green set.

At ``delta=9/2000``, the endpoint boundary/fence proof remains valid after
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

SIDE_WALL_SECTION_DEPTH_SQUARED = (5 * sp.sqrt(5) - 11) / 2
SIDE_WALL_SECTION_DEPTH = sp.sqrt(SIDE_WALL_SECTION_DEPTH_SQUARED)
SIDE_WALL_DELTA_CEILING = (
    -11 * ROOT_TWO / 17
    + sp.Rational(15, 34)
    + 3 * sp.sqrt(51 - 12 * ROOT_TWO) / 34
)
SIDE_WALL_MX_CEILING = (
    -40 * ROOT_TWO / 17
    + sp.sqrt(-11 + 8 * ROOT_TWO)
    + sp.Rational(49, 17)
)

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


def _side_wall_quantities(
    increment: sp.Expr,
) -> tuple[sp.Expr, sp.Expr, sp.Expr]:
    """Return ``(eta, top-row depth, mx)`` at one exact increment."""

    delta = sp.sympify(increment)
    w = U0 - T0 + delta
    p = sp.sqrt(2 - w**2)
    t = (p - w) / 2
    eta = sp.simplify(delta + 3 * (T0 - t))
    return eta, sp.simplify(MY + eta), sp.simplify(ROOT_TWO - t / 2)


@dataclass(frozen=True)
class SideWallSectionLemmaAudit:
    sharp_depth_threshold: sp.Expr
    proposed_lower_counterexample: sp.Expr
    depth_ceiling_increment: sp.Expr
    mx_ceiling_increment: sp.Expr
    mx_at_depth_ceiling: sp.Expr


def audit_side_wall_section_lemma() -> SideWallSectionLemmaAudit:
    """Audit the exact piecewise horizontal-section lemma.

    Put a leftmost top-tangent unit square at the vertices

    ``(a,0), (a+b,a), (b,a+b), (0,b)``, where ``a^2+b^2=1``.
    At depth ``g`` its right endpoint is ``a+b*g/a`` for ``g<=a``
    and ``a+b-a*(g-a)/b`` for ``g>=a``.  The second expression is at
    least its value at ``g=1``, which exceeds one.  The first exceeds
    one exactly when ``g>=a*(1-a)/b``.  The squared threshold has the
    unique interior maximum audited below.
    """

    a, g = sp.symbols("side_wall_a side_wall_g", real=True)
    b = sp.sqrt(1 - a**2)
    upper_endpoint = a + b * g / a
    lower_endpoint = a + b - a * (g - a) / b
    threshold = a * (1 - a) / b
    assert sp.simplify(
        upper_endpoint - 1 - b * (g - threshold) / a
    ) == 0
    assert sp.simplify(
        lower_endpoint.subs(g, 1)
        - 1
        - (1 - a) * (1 - b) / b
    ) == 0

    threshold_squared = sp.factor(a**2 * (1 - a) / (1 + a))
    assert sp.factor(sp.diff(threshold_squared, a)) == (
        -2 * a * (a**2 + a - 1) / (a + 1) ** 2
    )
    maximizer = (sp.sqrt(5) - 1) / 2
    assert sp.simplify(maximizer**2 + maximizer - 1) == 0
    assert positive(maximizer) and positive(1 - maximizer)
    assert sp.simplify(
        threshold_squared.subs(a, maximizer)
        - SIDE_WALL_SECTION_DEPTH_SQUARED
    ) == 0

    # The tempting lower endpoint 1-1/sqrt(2) is slightly too small.
    proposed_lower = 1 - 1 / ROOT_TWO
    counterexample = sp.simplify(
        sp.Rational(3, 5) + sp.Rational(4, 3) * proposed_lower
    )
    assert positive(1 - counterexample)
    assert positive(SIDE_WALL_SECTION_DEPTH - proposed_lower)
    assert positive(MY - SIDE_WALL_SECTION_DEPTH)

    _, depth_at_ceiling, mx_at_ceiling = _side_wall_quantities(
        SIDE_WALL_DELTA_CEILING
    )
    assert sp.simplify(depth_at_ceiling - 1) == 0
    expected_mx_at_ceiling = (
        -sp.Rational(3, 17)
        - sp.sqrt(51 - 12 * ROOT_TWO) / 68
        + 15 * ROOT_TWO / 17
    )
    assert sp.simplify(mx_at_ceiling - expected_mx_at_ceiling) == 0
    assert positive(1 - mx_at_ceiling)
    _, _, mx_at_mx_ceiling = _side_wall_quantities(SIDE_WALL_MX_CEILING)
    assert sp.simplify(mx_at_mx_ceiling - 1) == 0
    assert positive(SIDE_WALL_MX_CEILING - SIDE_WALL_DELTA_CEILING)

    return SideWallSectionLemmaAudit(
        sharp_depth_threshold=SIDE_WALL_SECTION_DEPTH,
        proposed_lower_counterexample=counterexample,
        depth_ceiling_increment=SIDE_WALL_DELTA_CEILING,
        mx_ceiling_increment=SIDE_WALL_MX_CEILING,
        mx_at_depth_ceiling=mx_at_ceiling,
    )


@dataclass(frozen=True)
class TopSideWallAudit:
    delta: sp.Rational
    top_row_depth: sp.Expr
    side_wall_reach_reserve: sp.Expr
    old_independent_wall_reserve: sp.Expr


def audit_top_side_wall(increment: sp.Rational) -> TopSideWallAudit:
    """Apply the section lemma uniformly from zero through ``increment``."""

    delta = sp.Rational(increment)
    if delta < 0:
        raise ValueError(delta)
    lemma = audit_side_wall_section_lemma()
    eta, top_row_depth, mx = _side_wall_quantities(delta)

    # For this whole range w stays in (-1,0), while
    # p=sqrt(2-w^2)>abs(w).  Consequently
    #
    #   d(top_row_depth)/d(delta)=1+3*(1+w/p)/2 > 0,
    #   d(mx)/d(delta)=(1+w/p)/4 > 0.
    #
    # It is therefore enough to check the lower depth at delta=0 and the
    # upper depth and side reach at the requested endpoint.
    w0 = U0 - T0
    w1 = w0 + delta
    assert positive(w0 + 1) and positive(-w0)
    assert positive(w1 + 1) and positive(-w1)
    assert positive(1 - w0**2) and positive(1 - w1**2)
    symbolic_delta = sp.symbols("side_wall_delta", real=True)
    symbolic_w = w0 + symbolic_delta
    symbolic_p = sp.sqrt(2 - symbolic_w**2)
    symbolic_t = (symbolic_p - symbolic_w) / 2
    symbolic_depth = MY + symbolic_delta + 3 * (T0 - symbolic_t)
    symbolic_mx = ROOT_TWO - symbolic_t / 2
    assert sp.simplify(
        symbolic_p**2 - symbolic_w**2 - 2 * (1 - symbolic_w**2)
    ) == 0
    assert sp.simplify(
        sp.diff(symbolic_depth, symbolic_delta)
        - (1 + sp.Rational(3, 2) * (1 + symbolic_w / symbolic_p))
    ) == 0
    assert sp.simplify(
        sp.diff(symbolic_mx, symbolic_delta)
        - (1 + symbolic_w / symbolic_p) / 4
    ) == 0
    assert positive(MY - lemma.sharp_depth_threshold)
    assert positive(top_row_depth - lemma.sharp_depth_threshold)
    assert positive(1 - top_row_depth)
    side_wall_reach_reserve = sp.simplify(1 - mx)
    assert positive(side_wall_reach_reserve)

    return TopSideWallAudit(
        delta=delta,
        top_row_depth=top_row_depth,
        side_wall_reach_reserve=side_wall_reach_reserve,
        old_independent_wall_reserve=sp.simplify(1 - 2 * eta - mx),
    )


@dataclass(frozen=True)
class ClassificationSummary:
    eta: sp.Expr
    top_row_depth: sp.Expr
    side_wall_reach_reserve: sp.Expr
    top_chord_lower: sp.Expr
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
    # section has length at least 1-2eta.  This chord bound closes the
    # short U gap.  The outer MX gaps instead retain their correlation with
    # the containing side wall: the exact piecewise audit proves that any
    # section entering such a gap reaches x=1>MX.
    coefficient = sp.Rational(3, 2) - ROOT_TWO
    side_wall = audit_top_side_wall(DELTA)
    assert sp.simplify(side_wall.top_row_depth - (MY + ETA)) == 0
    assert sp.simplify(side_wall.side_wall_reach_reserve - (1 - MX)) == 0
    assert sp.simplify(
        coefficient - ETA - (1 - side_wall.top_row_depth)
    ) == 0
    assert positive(coefficient - ETA)
    top_chord_lower = 1 - 2 * ETA
    short_reserve = sp.simplify(top_chord_lower - U)
    assert positive(top_chord_lower)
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

    # Fence gap lists.  The two unit top gaps give the new channels.  The U
    # gap is shorter than the chord bound, while the two outer MX gaps are
    # closed by the correlated side-wall audit above.  The vertical interior
    # gaps remain exactly t.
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
        top_row_depth=side_wall.top_row_depth,
        side_wall_reach_reserve=side_wall.side_wall_reach_reserve,
        top_chord_lower=top_chord_lower,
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
        f"top_row_depth={float(summary.top_row_depth.evalf(18)):.12g} "
        f"side_wall_reach_reserve="
        f"{float(summary.side_wall_reach_reserve.evalf(18)):.12g} "
        f"top_chord_lower={float(summary.top_chord_lower.evalf(18)):.12g} "
        f"short_gap_reserve={float(summary.top_chord_short_gap_reserve.evalf(18)):.12g} "
        f"defect_squared={float(summary.defect_squared_length.evalf(18)):.12g} "
        f"unit_edges={summary.unit_edge_count} "
        f"defect_edges={summary.defect_edge_count} faces={summary.face_count}"
    )


if __name__ == "__main__":
    main()
