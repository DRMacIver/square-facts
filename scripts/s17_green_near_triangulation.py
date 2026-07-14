#!/usr/bin/env python3
"""Exactly replay the Green endpoint near-triangulation audit.

The sixteen scaffold points and all identities in this file live in
``Q(sqrt(2))``, apart from the two positive square roots used for the defect
length and the doubleton constant ``K``.  SymPy therefore decides every
comparison exactly; no floating-point tolerance enters the audit.
"""

from __future__ import annotations

from dataclasses import dataclass

import sympy as sp


Point = tuple[sp.Expr, sp.Expr]
Edge = tuple[int, int]
Face = tuple[int, int, int]

SQRT2 = sp.sqrt(2)
SIDE_LENGTH = (40 * SQRT2 + 19) / 17
ROW_STEP = (12 + 2 * SQRT2) / 17
SHEAR = (8 * SQRT2 - 3) / 17
X_MARGIN = SQRT2 - ROW_STEP / 2
Y_MARGIN = SQRT2 - sp.Rational(1, 2)


def green_points() -> tuple[Point, ...]:
    """Return the sixteen natural Green endpoint scaffold points."""

    points: list[Point] = []
    for row in range(4):
        offsets = (
            (0, SHEAR, SHEAR + 1, SHEAR + 2) if row % 2 == 0 else (0, 1, 2, SHEAR + 2)
        )
        points.extend(
            (sp.simplify(X_MARGIN + offset), sp.simplify(Y_MARGIN + row * ROW_STEP))
            for offset in offsets
        )
    return tuple(points)


POINTS = green_points()

FACES: tuple[Face, ...] = (
    (0, 1, 4),
    (1, 4, 5),
    (1, 2, 5),
    (2, 5, 6),
    (2, 3, 6),
    (3, 6, 7),
    (4, 5, 9),
    (4, 8, 9),
    (5, 6, 10),
    (5, 9, 10),
    (6, 7, 11),
    (6, 10, 11),
    (8, 9, 12),
    (9, 12, 13),
    (9, 10, 13),
    (10, 13, 14),
    (10, 11, 14),
    (11, 14, 15),
)

EXPECTED_DEFECT_EDGES: frozenset[Edge] = frozenset(
    {(1, 5), (2, 6), (5, 9), (6, 10), (9, 13), (10, 14)}
)
DEFECT_SQUARED_LENGTH = sp.simplify((40 - 16 * SQRT2) / 17)

DEFECT_LENGTH = sp.sqrt(DEFECT_SQUARED_LENGTH)
Y0 = Y_MARGIN
DELTA = DEFECT_LENGTH - 1
K = sp.sqrt(1 - Y0**2)
G = sp.simplify(1 - (SHEAR + ROW_STEP) / SQRT2)


@dataclass(frozen=True)
class AuditSummary:
    """Exact quantities pinned by a successful replay."""

    face_count: int
    edge_count: int
    defect_edges: tuple[Edge, ...]
    defect_squared_length: sp.Expr
    stitched_area: sp.Expr


def _positive(value: sp.Expr) -> bool:
    """Decide strict positivity for one of the exact algebraic expressions."""

    return bool(sp.simplify(value) > 0)


def squared_distance(edge: Edge) -> sp.Expr:
    left, right = (POINTS[index] for index in edge)
    return sp.simplify((left[0] - right[0]) ** 2 + (left[1] - right[1]) ** 2)


def twice_signed_area(face: Face) -> sp.Expr:
    a, b, c = (POINTS[index] for index in face)
    return sp.simplify((b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]))


def triangulation_edges() -> frozenset[Edge]:
    return frozenset(
        tuple(sorted((face[index], face[(index + 1) % 3])))
        for face in FACES
        for index in range(3)
    )


def verify_scaffold_identities() -> None:
    """Check the unit step and exact inner-rectangle dimensions."""

    assert len(POINTS) == 16
    assert sp.simplify(ROW_STEP**2 + SHEAR**2 - 1) == 0
    assert sp.simplify(SIDE_LENGTH - 2 * X_MARGIN - (SHEAR + 2)) == 0
    assert sp.simplify(SIDE_LENGTH - 2 * Y_MARGIN - 3 * ROW_STEP) == 0
    assert all(
        _positive(value) and _positive(1 - value)
        for value in (X_MARGIN, Y_MARGIN, SHEAR, ROW_STEP)
    )


def verify_triangulation() -> tuple[frozenset[Edge], sp.Expr]:
    """Check the 18-face stitching and identify precisely six long edges."""

    assert len(FACES) == 18
    assert len(set(FACES)) == 18

    edges = triangulation_edges()
    assert len(edges) == 33

    defect_edges = frozenset(
        edge for edge in edges if _positive(squared_distance(edge) - 1)
    )
    assert defect_edges == EXPECTED_DEFECT_EDGES
    assert _positive(DEFECT_SQUARED_LENGTH - 1)
    assert all(
        sp.simplify(squared_distance(edge) - DEFECT_SQUARED_LENGTH) == 0
        for edge in defect_edges
    )
    assert all(
        sum(
            tuple(sorted((face[index], face[(index + 1) % 3]))) in defect_edges
            for index in range(3)
        )
        <= 1
        for face in FACES
    )

    # Absolute areas are used because the face list has mixed orientations.
    stitched_area = sp.simplify(
        sum(sp.Abs(twice_signed_area(face)) for face in FACES) / 2
    )
    inner_rectangle_area = sp.simplify((SHEAR + 2) * 3 * ROW_STEP)
    assert all(twice_signed_area(face) != 0 for face in FACES)
    assert sp.simplify(stitched_area - inner_rectangle_area) == 0
    return defect_edges, stitched_area


def verify_section_endpoints() -> None:
    """Check the four endpoint equalities in the section-fence argument."""

    parameter = sp.symbols("p", real=True)
    horizontal = sp.simplify(parameter - (parameter**2 - 1) / 2)
    vertical = sp.simplify(parameter - ROW_STEP * (parameter**2 - 1) / 2)

    assert sp.simplify(horizontal.subs(parameter, SQRT2) - Y_MARGIN) == 0
    assert sp.simplify(horizontal.subs(parameter, 1) - 1) == 0
    assert sp.simplify(vertical.subs(parameter, SQRT2) - X_MARGIN) == 0
    assert sp.simplify(vertical.subs(parameter, 1) - 1) == 0


def verify_doubleton_constants() -> None:
    """Check the exact rational margins used by the doubleton theorem."""

    assert sp.simplify(G - (14 - 9 * SQRT2) / 34) == 0
    assert all(_positive(value) for value in (Y0, 1 - Y0, K, G, DELTA))

    # These identities expose the four rational comparisons used in the
    # written proof.  Their signs reduce to the integer-square checks below.
    assert (
        sp.simplify(
            sp.Rational(253, 250) ** 2
            - DEFECT_SQUARED_LENGTH
            - sp.Rational(16, 17) * (SQRT2 - sp.Rational(1_411_847, 1_000_000))
        )
        == 0
    )
    assert (
        sp.simplify(49 * K**2 - 9 * Y0**2 - 58 * (SQRT2 - sp.Rational(163, 116))) == 0
    )
    assert (
        sp.simplify(
            G
            - sp.Rational(3, 100)
            - sp.Rational(9, 34) * (sp.Rational(649, 450) - SQRT2)
        )
        == 0
    )
    assert (
        sp.simplify(1 - Y0 - sp.Rational(3, 250) - (sp.Rational(186, 125) - SQRT2)) == 0
    )

    assert 1_411_847**2 < 2 * 1_000_000**2
    assert 163**2 < 2 * 116**2
    assert 649**2 > 2 * 450**2
    assert 186**2 > 2 * 125**2

    assert _positive(sp.Rational(3, 250) - DELTA)
    assert _positive(sp.Rational(7, 3) - Y0 / K)
    assert _positive(G - sp.Rational(3, 100))
    assert _positive(1 - Y0 - sp.Rational(3, 250))

    assert _positive(1 - Y0 - DELTA)
    assert _positive(G - DELTA * Y0 / K)
    assert _positive(K - (1 - Y0))

    # Exact margins used by the lower-left outer-loss theorem.
    assert _positive((1 - Y0) / 3 - sp.Rational(3, 250))
    assert _positive(G - sp.Rational(9, 250))
    assert _positive(1 - 2 * SQRT2 / 3 - sp.Rational(3, 250))
    assert _positive(2 * SQRT2 * (1 - SHEAR) - ROW_STEP)
    assert _positive(1 - (28 + 16 * SQRT2) / 51)
    assert _positive(2 / (1 + SQRT2) - SHEAR)


def run_audit() -> AuditSummary:
    """Replay every exact check and return the pinned combinatorial summary."""

    verify_scaffold_identities()
    defect_edges, stitched_area = verify_triangulation()
    verify_section_endpoints()
    verify_doubleton_constants()
    return AuditSummary(
        face_count=len(FACES),
        edge_count=len(triangulation_edges()),
        defect_edges=tuple(sorted(defect_edges)),
        defect_squared_length=DEFECT_SQUARED_LENGTH,
        stitched_area=stitched_area,
    )


def main() -> None:
    summary = run_audit()
    print("exact Green near-triangulation audit: PASS")
    print(
        f"faces={summary.face_count} edges={summary.edge_count} "
        f"defect_edges={summary.defect_edges}"
    )
    print(f"defect_squared_length={summary.defect_squared_length}")


if __name__ == "__main__":
    main()
