#!/usr/bin/env python3
"""Exactly replay the Green boundary-carrier tangent audit.

The boundary classification has 17 mesh-carrier realizations and ten
45-degree wall-diamond realizations.  This script works symbolically in
``Q(sqrt(2))``.  It checks every shared-endpoint pair of realizations and
finds exactly the four horizontal mesh adjacencies and two cross-wall
diamond adjacencies used by the boundary charge ledger.

This is a proof-document replay, not an atlas bound source.
"""

from __future__ import annotations

import itertools
from dataclasses import dataclass

import sympy as sp

import s17_green_near_triangulation as green


Point = tuple[sp.Expr, sp.Expr]
Vector = tuple[sp.Expr, sp.Expr]
Carrier = tuple[int, int]
RealizationKey = tuple[str, Carrier]

SQRT2 = sp.sqrt(2)
HALF = sp.Rational(1, 2)
DIAMOND_E: Vector = (SQRT2 / 2, SQRT2 / 2)
DIAMOND_N: Vector = (-SQRT2 / 2, SQRT2 / 2)

MESH_CARRIERS: tuple[Carrier, ...] = tuple(
    edge
    for edge in sorted(green.triangulation_edges())
    if sp.simplify(green.squared_distance(edge) - 1) == 0
)

BOTTOM_DIAMONDS: tuple[Carrier, ...] = ((1, 2), (2, 3))
TOP_DIAMONDS: tuple[Carrier, ...] = ((12, 13), (13, 14))
LEFT_DIAMONDS: tuple[Carrier, ...] = ((0, 4), (4, 8), (8, 12))
RIGHT_DIAMONDS: tuple[Carrier, ...] = ((3, 7), (7, 11), (11, 15))
WALL_DIAMONDS: tuple[Carrier, ...] = (
    *BOTTOM_DIAMONDS,
    *TOP_DIAMONDS,
    *LEFT_DIAMONDS,
    *RIGHT_DIAMONDS,
)

EXPECTED_COMPATIBLE_PAIRS: tuple[tuple[RealizationKey, RealizationKey], ...] = (
    (("mesh", (1, 2)), ("mesh", (2, 3))),
    (("mesh", (4, 5)), ("mesh", (5, 6))),
    (("mesh", (9, 10)), ("mesh", (10, 11))),
    (("mesh", (12, 13)), ("mesh", (13, 14))),
    (("wall", (2, 3)), ("wall", (3, 7))),
    (("wall", (8, 12)), ("wall", (12, 13))),
)

CROSS_WALL_PAIRS: tuple[tuple[Carrier, Carrier], ...] = (
    ((2, 3), (3, 7)),
    ((8, 12), (12, 13)),
)
CROSS_TANGENTIAL_PROJECTION = sp.simplify(sp.Rational(2, 17) - 5 * SQRT2 / 34)
EXPECTED_CROSS_PROJECTION: Vector = (sp.Integer(1), CROSS_TANGENTIAL_PROJECTION)


def _positive(value: sp.Expr) -> bool:
    return bool(sp.simplify(value) > 0)


def add(left: Point, right: Vector) -> Point:
    return sp.simplify(left[0] + right[0]), sp.simplify(left[1] + right[1])


def subtract(left: Point, right: Point) -> Vector:
    return sp.simplify(left[0] - right[0]), sp.simplify(left[1] - right[1])


def scale(factor: sp.Expr, vector: Vector) -> Vector:
    return sp.simplify(factor * vector[0]), sp.simplify(factor * vector[1])


def dot(left: Vector, right: Vector) -> sp.Expr:
    return sp.simplify(left[0] * right[0] + left[1] * right[1])


def cross(left: Vector, right: Vector) -> sp.Expr:
    return sp.simplify(left[0] * right[1] - left[1] * right[0])


def midpoint(left: Point, right: Point) -> Point:
    return scale(HALF, add(left, right))


@dataclass(frozen=True)
class CarrierRealization:
    """One mesh or wall realization and its inward contact normals."""

    kind: str
    carrier: Carrier
    inward_normals: tuple[Vector, Vector]
    center: Point | None = None

    @property
    def key(self) -> RealizationKey:
        return self.kind, self.carrier

    def inward_at(self, point_index: int) -> Vector:
        if point_index == self.carrier[0]:
            return self.inward_normals[0]
        if point_index == self.carrier[1]:
            return self.inward_normals[1]
        raise ValueError(f"p{point_index} is not an endpoint of {self.carrier}")


@dataclass(frozen=True)
class AuditSummary:
    mesh_realization_count: int
    wall_realization_count: int
    shared_endpoint_pair_count: int
    compatible_pair_count: int
    compatible_pairs: tuple[tuple[RealizationKey, RealizationKey], ...]
    cross_wall_projections: tuple[Vector, Vector]


def mesh_realization(carrier: Carrier) -> CarrierRealization:
    """Build the unique tangent data for one unit mesh carrier."""

    left, right = (green.POINTS[index] for index in carrier)
    toward_right = subtract(right, left)
    assert sp.simplify(dot(toward_right, toward_right) - 1) == 0
    return CarrierRealization(
        kind="mesh",
        carrier=carrier,
        inward_normals=(toward_right, scale(-1, toward_right)),
    )


def wall_center(carrier: Carrier) -> Point:
    """Return the exact centre of one 45-degree wall diamond."""

    left, right = (green.POINTS[index] for index in carrier)
    pair_midpoint = midpoint(left, right)
    wall_radius = SQRT2 / 2
    if carrier in BOTTOM_DIAMONDS:
        return pair_midpoint[0], wall_radius
    if carrier in TOP_DIAMONDS:
        return pair_midpoint[0], sp.simplify(green.SIDE_LENGTH - wall_radius)
    if carrier in LEFT_DIAMONDS:
        return wall_radius, pair_midpoint[1]
    if carrier in RIGHT_DIAMONDS:
        return sp.simplify(green.SIDE_LENGTH - wall_radius), pair_midpoint[1]
    raise ValueError(f"unknown wall-diamond carrier {carrier}")


def wall_inward_normal(center: Point, point: Point) -> Vector:
    """Recover the exact inward normal at a relative-interior contact."""

    displacement = subtract(point, center)
    coordinates = (dot(displacement, DIAMOND_E), dot(displacement, DIAMOND_N))
    axes = (DIAMOND_E, DIAMOND_N)
    active: list[Vector] = []
    for coordinate, axis in zip(coordinates, axes, strict=True):
        if sp.simplify(coordinate - HALF) == 0:
            active.append(scale(-1, axis))
        elif sp.simplify(coordinate + HALF) == 0:
            active.append(axis)
    assert len(active) == 1
    inactive_coordinate = next(
        coordinate
        for coordinate in coordinates
        if sp.simplify(abs(coordinate) - HALF) != 0
    )
    assert _positive(HALF - abs(inactive_coordinate))
    return active[0]


def wall_realization(carrier: Carrier) -> CarrierRealization:
    center = wall_center(carrier)
    endpoints = tuple(green.POINTS[index] for index in carrier)
    inward = tuple(wall_inward_normal(center, point) for point in endpoints)
    return CarrierRealization(
        kind="wall",
        carrier=carrier,
        inward_normals=(inward[0], inward[1]),
        center=center,
    )


def realizations() -> tuple[CarrierRealization, ...]:
    return tuple(mesh_realization(edge) for edge in MESH_CARRIERS) + tuple(
        wall_realization(edge) for edge in WALL_DIAMONDS
    )


def compatible_at_shared_endpoint(
    left: CarrierRealization, right: CarrierRealization
) -> bool:
    """Test the exact opposite-half-plane condition at a shared contact."""

    if left.carrier == right.carrier:
        return False
    shared = set(left.carrier) & set(right.carrier)
    if len(shared) != 1:
        return False
    point_index = shared.pop()
    left_inward = left.inward_at(point_index)
    right_inward = right.inward_at(point_index)
    return cross(left_inward, right_inward) == 0 and _positive(
        -dot(left_inward, right_inward)
    )


def compatible_shared_pairs(
    rows: tuple[CarrierRealization, ...] | None = None,
) -> tuple[tuple[RealizationKey, RealizationKey], ...]:
    chosen = realizations() if rows is None else rows
    pairs = (
        tuple(sorted((left.key, right.key), key=_realization_key))
        for left, right in itertools.combinations(chosen, 2)
        if compatible_at_shared_endpoint(left, right)
    )
    return tuple(sorted(pairs, key=lambda pair: tuple(map(_realization_key, pair))))


def _realization_key(key: RealizationKey) -> tuple[int, Carrier]:
    kind, carrier = key
    return (0 if kind == "mesh" else 1), carrier


def diamond_frame_projection(displacement: Vector) -> Vector:
    return dot(displacement, DIAMOND_E), dot(displacement, DIAMOND_N)


def cross_wall_projections(
    rows: tuple[CarrierRealization, ...] | None = None,
) -> tuple[Vector, Vector]:
    chosen = realizations() if rows is None else rows
    wall_by_carrier = {row.carrier: row for row in chosen if row.kind == "wall"}
    projections = []
    for left_carrier, right_carrier in CROSS_WALL_PAIRS:
        left = wall_by_carrier[left_carrier]
        right = wall_by_carrier[right_carrier]
        assert left.center is not None and right.center is not None
        projections.append(
            diamond_frame_projection(subtract(right.center, left.center))
        )
    return projections[0], projections[1]


def run_audit() -> AuditSummary:
    rows = realizations()
    mesh_count = sum(row.kind == "mesh" for row in rows)
    wall_count = sum(row.kind == "wall" for row in rows)
    shared_count = sum(
        bool(set(left.carrier) & set(right.carrier)) and left.carrier != right.carrier
        for left, right in itertools.combinations(rows, 2)
    )
    compatible = compatible_shared_pairs(rows)
    projections = cross_wall_projections(rows)

    assert mesh_count == 17
    assert wall_count == 10
    assert compatible == EXPECTED_COMPATIBLE_PAIRS
    assert all(
        all(
            sp.simplify(value - expected) == 0
            for value, expected in zip(row, EXPECTED_CROSS_PROJECTION, strict=True)
        )
        for row in projections
    )
    assert _positive(1 - abs(CROSS_TANGENTIAL_PROJECTION))

    return AuditSummary(
        mesh_realization_count=mesh_count,
        wall_realization_count=wall_count,
        shared_endpoint_pair_count=shared_count,
        compatible_pair_count=len(compatible),
        compatible_pairs=compatible,
        cross_wall_projections=projections,
    )


def main() -> None:
    summary = run_audit()
    print("exact Green boundary-carrier tangent audit: PASS")
    print(
        f"mesh={summary.mesh_realization_count} "
        f"wall={summary.wall_realization_count} "
        f"shared_pairs={summary.shared_endpoint_pair_count} "
        f"compatible={summary.compatible_pair_count}"
    )
    print(f"cross_projection=(1, {sp.sstr(CROSS_TANGENTIAL_PROJECTION)})")


if __name__ == "__main__":
    main()
