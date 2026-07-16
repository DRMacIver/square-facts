#!/usr/bin/env python3
"""Certify carrier sharing for the bottom-anchored deformed Green scaffold.

At ``delta=0.001425518882`` the augmented classification retains all 23 old carrier
*labels*, represented by 17 mesh tangent types, two bottom-wall-diamond
types, and six side-wall-diamond types.  A mesh carrier square may slide in
the direction tangent to its two carrier sides; this module records only its
slide-independent inward normals, not a purported unique square centre.  A
top wall diamond cuts the displaced top row in length ``1-2*eta < 1`` and
hence cannot carry either unit top gap.  Those non-axis top-cap equality
cases are T12/T13 channels, including at zero clearance.

This exact symbolic replay checks the resulting 25 tangent types and every
type pair sharing a scaffold point.  The necessary opposite-half-plane test
leaves five label pairs, a subset of the old six-pair graph.  The sole
now-spurious edge is ``(8,12)-(12,13)``.  Retaining it is therefore a
conservative over-relaxation.  Exhaustive replay of all 10,339 carrier sets
in that old graph also verifies that every nonempty selected carrier graph
is a forest of paths and consequently has at least ``K+1`` distinct
endpoints.

The two non-computational local deductions are deformation-independent.  All
assigned squares of one label contain the same open carrier segment in their
interiors, by the augmented classification, so a label cannot repeat in an
interior-disjoint packing.  Also, if another packed square used a carrier
endpoint in its interior, a small ball at that endpoint would meet the
carrier square's inward open half-plane.  Thus all endpoints counted by the
forest remain unused by packed-square interiors.  Neither deduction chooses
or constrains the mesh square's tangential slide.

This is a proof-document replay, not an atlas bound source.
"""

from __future__ import annotations

import functools
import itertools
from collections import Counter, defaultdict
from dataclasses import dataclass

import sympy as sp

import s17_green_boundary_charge_ledger as boundary
import s17_green_deformed_classification as deformed


Point = tuple[sp.Expr, sp.Expr]
Vector = tuple[sp.Expr, sp.Expr]
Carrier = tuple[int, int]
CarrierTypeKey = tuple[str, Carrier]

SQRT2 = sp.sqrt(2)
HALF = sp.Rational(1, 2)
DIAMOND_E: Vector = (SQRT2 / 2, SQRT2 / 2)
DIAMOND_N: Vector = (-SQRT2 / 2, SQRT2 / 2)

MESH_CARRIERS: tuple[Carrier, ...] = tuple(sorted(deformed.EXPECTED_UNIT_EDGES))
BOTTOM_WALL_DIAMONDS: tuple[Carrier, ...] = ((1, 2), (2, 3))
LEFT_WALL_DIAMONDS: tuple[Carrier, ...] = ((0, 4), (4, 8), (8, 12))
RIGHT_WALL_DIAMONDS: tuple[Carrier, ...] = ((3, 7), (7, 11), (11, 15))
WALL_DIAMONDS: tuple[Carrier, ...] = (
    *BOTTOM_WALL_DIAMONDS,
    *LEFT_WALL_DIAMONDS,
    *RIGHT_WALL_DIAMONDS,
)
EXCLUDED_TOP_WALL_DIAMONDS: tuple[Carrier, ...] = ((12, 13), (13, 14))

EXPECTED_TANGENT_COMPATIBLE_TYPE_PAIRS: tuple[
    tuple[CarrierTypeKey, CarrierTypeKey], ...
] = (
    (("mesh", (1, 2)), ("mesh", (2, 3))),
    (("mesh", (4, 5)), ("mesh", (5, 6))),
    (("mesh", (9, 10)), ("mesh", (10, 11))),
    (("mesh", (12, 13)), ("mesh", (13, 14))),
    (("wall", (2, 3)), ("wall", (3, 7))),
)
EXPECTED_NECESSARY_LABEL_PAIRS: tuple[tuple[Carrier, Carrier], ...] = (
    ((1, 2), (2, 3)),
    ((4, 5), (5, 6)),
    ((9, 10), (10, 11)),
    ((12, 13), (13, 14)),
    ((2, 3), (3, 7)),
)
EXPECTED_CONSERVATIVE_EXTRA: tuple[tuple[Carrier, Carrier], ...] = (
    ((8, 12), (12, 13)),
)


def positive(value: sp.Expr) -> bool:
    """Return an exact strict-sign decision for the algebraic expressions here."""

    return sp.simplify(value > 0) is sp.true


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
class CarrierType:
    """One slide-independent carrier tangent type."""

    kind: str
    carrier: Carrier
    inward_normals: tuple[Vector, Vector]

    @property
    def key(self) -> CarrierTypeKey:
        return self.kind, self.carrier

    def inward_at(self, point_index: int) -> Vector:
        if point_index == self.carrier[0]:
            return self.inward_normals[0]
        if point_index == self.carrier[1]:
            return self.inward_normals[1]
        raise ValueError(f"p{point_index} is not an endpoint of {self.carrier}")


@dataclass(frozen=True)
class AuditSummary:
    mesh_type_count: int
    wall_type_count: int
    carrier_label_count: int
    multiply_typed_label_count: int
    shared_endpoint_type_pair_count: int
    tangent_compatible_type_pair_count: int
    necessary_label_pair_count: int
    conservative_label_pair_count: int
    conservative_extra_pair_count: int
    conservative_carrier_set_count: int
    necessary_pairwise_carrier_set_count: int
    maximum_conservative_carrier_count: int
    minimum_nonempty_endpoint_surplus: int
    top_wall_chord_deficit: sp.Expr
    cross_wall_projection: Vector
    tangent_compatible_type_pairs: tuple[
        tuple[CarrierTypeKey, CarrierTypeKey], ...
    ]
    conservative_extra_pairs: tuple[tuple[Carrier, Carrier], ...]


def points() -> tuple[Point, ...]:
    return deformed.scaffold_points()


def mesh_carrier_type(carrier: Carrier) -> CarrierType:
    """Recover the two slide-independent inward normals of a mesh carrier."""

    first, second = (points()[index] for index in carrier)
    axis = subtract(second, first)
    assert sp.simplify(dot(axis, axis) - 1) == 0
    return CarrierType(
        kind="mesh",
        carrier=carrier,
        inward_normals=(axis, scale(-1, axis)),
    )


def wall_center(carrier: Carrier) -> Point:
    first, second = (points()[index] for index in carrier)
    pair_midpoint = midpoint(first, second)
    radius = SQRT2 / 2
    if carrier in BOTTOM_WALL_DIAMONDS:
        return pair_midpoint[0], radius
    if carrier in LEFT_WALL_DIAMONDS:
        return radius, pair_midpoint[1]
    if carrier in RIGHT_WALL_DIAMONDS:
        return sp.simplify(deformed.L - radius), pair_midpoint[1]
    raise ValueError(f"not a retained wall-diamond carrier: {carrier}")


def wall_inward_normal(center: Point, point: Point) -> Vector:
    displacement = subtract(point, center)
    coordinates = (dot(displacement, DIAMOND_E), dot(displacement, DIAMOND_N))
    active: list[Vector] = []
    for coordinate, axis in zip(coordinates, (DIAMOND_E, DIAMOND_N), strict=True):
        if sp.simplify(coordinate - HALF) == 0:
            active.append(scale(-1, axis))
        elif sp.simplify(coordinate + HALF) == 0:
            active.append(axis)
    assert len(active) == 1
    inactive = next(
        coordinate
        for coordinate in coordinates
        if sp.simplify(abs(coordinate) - HALF) != 0
    )
    assert positive(HALF - abs(inactive))
    return active[0]


def wall_carrier_type(carrier: Carrier) -> CarrierType:
    center = wall_center(carrier)
    endpoints = tuple(points()[index] for index in carrier)
    inward = tuple(wall_inward_normal(center, point) for point in endpoints)
    return CarrierType(
        kind="wall",
        carrier=carrier,
        inward_normals=(inward[0], inward[1]),
    )


def carrier_types() -> tuple[CarrierType, ...]:
    return tuple(mesh_carrier_type(carrier) for carrier in MESH_CARRIERS) + tuple(
        wall_carrier_type(carrier) for carrier in WALL_DIAMONDS
    )


def tangent_compatible_at_shared_endpoint(
    left: CarrierType, right: CarrierType
) -> bool:
    """Apply the slide-independent necessary local half-plane condition."""

    if left.carrier == right.carrier:
        return False
    shared = set(left.carrier) & set(right.carrier)
    if len(shared) != 1:
        return False
    point_index = shared.pop()
    left_inward = left.inward_at(point_index)
    right_inward = right.inward_at(point_index)
    return cross(left_inward, right_inward) == 0 and positive(
        -dot(left_inward, right_inward)
    )


def _carrier_type_key(key: CarrierTypeKey) -> tuple[int, Carrier]:
    kind, carrier = key
    return (0 if kind == "mesh" else 1), carrier


def tangent_compatible_type_pairs(
    rows: tuple[CarrierType, ...] | None = None,
) -> tuple[tuple[CarrierTypeKey, CarrierTypeKey], ...]:
    selected = carrier_types() if rows is None else rows
    pairs = (
        tuple(sorted((left.key, right.key), key=_carrier_type_key))
        for left, right in itertools.combinations(selected, 2)
        if tangent_compatible_at_shared_endpoint(left, right)
    )
    return tuple(sorted(pairs, key=lambda pair: tuple(map(_carrier_type_key, pair))))


def necessary_label_pairs(
    pairs: tuple[tuple[CarrierTypeKey, CarrierTypeKey], ...] | None = None,
) -> tuple[tuple[Carrier, Carrier], ...]:
    selected = tangent_compatible_type_pairs() if pairs is None else pairs
    labels = {
        tuple(sorted((left[1], right[1])))
        for left, right in selected
    }
    return tuple(sorted(labels))


def diamond_frame_projection(displacement: Vector) -> Vector:
    return dot(displacement, DIAMOND_E), dot(displacement, DIAMOND_N)


def bottom_right_cross_wall_projection() -> Vector:
    bottom = wall_center((2, 3))
    right = wall_center((3, 7))
    return diamond_frame_projection(subtract(right, bottom))


def top_wall_chord_length() -> sp.Expr:
    """Horizontal chord of a hypothetical top-tangent 45-degree diamond."""

    top_center_y = deformed.L - SQRT2 / 2
    distance = sp.simplify(top_center_y - deformed.TOP)
    assert positive(distance)
    assert positive(SQRT2 / 2 - distance)
    return sp.simplify(2 * (SQRT2 / 2 - distance))


def endpoint_forest_data(edges: tuple[Carrier, ...]) -> tuple[bool, int]:
    if not edges:
        return True, 0
    adjacency: dict[int, set[int]] = defaultdict(set)
    for first, second in edges:
        adjacency[first].add(second)
        adjacency[second].add(first)
    if max(map(len, adjacency.values())) > 2:
        return False, len(adjacency) - len(edges)

    unseen = set(adjacency)
    components = 0
    while unseen:
        components += 1
        stack = [unseen.pop()]
        while stack:
            vertex = stack.pop()
            for neighbour in adjacency[vertex]:
                if neighbour in unseen:
                    unseen.remove(neighbour)
                    stack.append(neighbour)
    surplus = len(adjacency) - len(edges)
    return surplus == components, surplus


@functools.cache
def run_audit() -> AuditSummary:
    rows = carrier_types()
    mesh_count = sum(row.kind == "mesh" for row in rows)
    wall_count = sum(row.kind == "wall" for row in rows)

    assert MESH_CARRIERS == tuple(boundary.CARRIER_EDGES[:17])
    assert tuple((*MESH_CARRIERS, *LEFT_WALL_DIAMONDS, *RIGHT_WALL_DIAMONDS)) == (
        boundary.CARRIER_EDGES
    )
    assert set(EXCLUDED_TOP_WALL_DIAMONDS).issubset(MESH_CARRIERS)
    assert set(EXCLUDED_TOP_WALL_DIAMONDS).isdisjoint(WALL_DIAMONDS)
    assert deformed.EQUALITY_CASES["bottom_central_length_one"].startswith(
        "old axis-aligned mesh carrier"
    )
    assert deformed.EQUALITY_CASES["side_length_t"].endswith(
        "wall-diamond carrier"
    )
    assert deformed.EQUALITY_CASES["top_central_length_one"].startswith(
        "old axis-aligned mesh carrier"
    )
    assert deformed.EQUALITY_CASES["inner_unit_thread"] == "old mesh carrier"
    assert deformed.EQUALITY_CASES["top_cap_zero_clearance"].endswith(
        "not a mesh carrier"
    )

    chord = top_wall_chord_length()
    chord_deficit = sp.simplify(1 - chord)
    assert sp.simplify(chord - (1 - 2 * deformed.ETA)) == 0
    assert sp.simplify(chord_deficit - 2 * deformed.ETA) == 0
    assert positive(chord_deficit)

    assert mesh_count == 17
    assert wall_count == 8
    allowed_mesh_axes = (
        (sp.Integer(1), sp.Integer(0)),
        (deformed.U, deformed.T),
        (-deformed.U, deformed.T),
    )
    assert positive(deformed.T - deformed.U)
    assert all(
        any(
            all(
                sp.simplify(value - expected) == 0
                for value, expected in zip(
                    row.inward_normals[0], allowed, strict=True
                )
            )
            for allowed in allowed_mesh_axes
        )
        for row in rows
        if row.kind == "mesh"
    )
    assert all(
        all(
            sp.simplify(abs(coordinate) - SQRT2 / 2) == 0
            for coordinate in inward
        )
        for row in rows
        if row.kind == "wall"
        for inward in row.inward_normals
    )
    assert all(
        row.inward_normals
        == tuple(
            wall_inward_normal(wall_center(row.carrier), points()[point_index])
            for point_index in row.carrier
        )
        for row in rows
        if row.kind == "wall"
    )

    label_counts = Counter(row.carrier for row in rows)
    assert {label for label, count in label_counts.items() if count == 2} == {
        (1, 2),
        (2, 3),
    }
    assert all(count in (1, 2) for count in label_counts.values())
    assert tuple(sorted(label_counts)) == tuple(sorted(boundary.CARRIER_EDGES))

    shared_count = sum(
        bool(set(left.carrier) & set(right.carrier)) and left.carrier != right.carrier
        for left, right in itertools.combinations(rows, 2)
    )
    tangent_pairs = tangent_compatible_type_pairs(rows)
    necessary_labels = necessary_label_pairs(tangent_pairs)
    conservative_labels = tuple(sorted(boundary.SHARING_PAIRS))
    conservative_extra = tuple(
        pair for pair in conservative_labels if pair not in set(necessary_labels)
    )
    assert tangent_pairs == EXPECTED_TANGENT_COMPATIBLE_TYPE_PAIRS
    assert necessary_labels == tuple(sorted(EXPECTED_NECESSARY_LABEL_PAIRS))
    assert set(necessary_labels).issubset(conservative_labels)
    assert conservative_extra == EXPECTED_CONSERVATIVE_EXTRA

    projection = bottom_right_cross_wall_projection()
    expected_projection = (sp.Integer(1), (deformed.T - 1) / SQRT2)
    assert all(
        sp.simplify(value - expected) == 0
        for value, expected in zip(projection, expected_projection, strict=True)
    )
    assert positive(1 - abs(projection[1]))

    cases = boundary.carrier_cases()
    minimum_surplus = 17
    for case in cases:
        is_forest_of_paths, surplus = endpoint_forest_data(case.edges)
        assert is_forest_of_paths
        if case.edges:
            minimum_surplus = min(minimum_surplus, surplus)
    assert minimum_surplus == 1

    removed_pair = frozenset(EXPECTED_CONSERVATIVE_EXTRA[0])
    necessary_pairwise_case_count = sum(
        not removed_pair.issubset(case.edges) for case in cases
    )

    return AuditSummary(
        mesh_type_count=mesh_count,
        wall_type_count=wall_count,
        carrier_label_count=len(label_counts),
        multiply_typed_label_count=sum(count > 1 for count in label_counts.values()),
        shared_endpoint_type_pair_count=shared_count,
        tangent_compatible_type_pair_count=len(tangent_pairs),
        necessary_label_pair_count=len(necessary_labels),
        conservative_label_pair_count=len(conservative_labels),
        conservative_extra_pair_count=len(conservative_extra),
        conservative_carrier_set_count=len(cases),
        necessary_pairwise_carrier_set_count=necessary_pairwise_case_count,
        maximum_conservative_carrier_count=max(len(case.edges) for case in cases),
        minimum_nonempty_endpoint_surplus=minimum_surplus,
        top_wall_chord_deficit=chord_deficit,
        cross_wall_projection=projection,
        tangent_compatible_type_pairs=tangent_pairs,
        conservative_extra_pairs=conservative_extra,
    )


def main() -> None:
    summary = run_audit()
    print("deformed Green carrier-sharing audit: PASS")
    print(
        f"types={summary.mesh_type_count}"
        f"+{summary.wall_type_count} "
        f"labels={summary.carrier_label_count} "
        f"multiply_typed_labels={summary.multiply_typed_label_count} "
        f"shared_type_pairs={summary.shared_endpoint_type_pair_count}"
    )
    print(
        f"necessary_sharing={summary.necessary_label_pair_count} "
        f"conservative_sharing={summary.conservative_label_pair_count} "
        f"conservative_extra={summary.conservative_extra_pair_count}"
    )
    print(
        f"carrier_sets={summary.conservative_carrier_set_count} "
        f"necessary_pairwise_sets={summary.necessary_pairwise_carrier_set_count} "
        f"max_K={summary.maximum_conservative_carrier_count} "
        f"min_endpoint_surplus={summary.minimum_nonempty_endpoint_surplus}"
    )
    print(
        "top_wall_chord=1-2*eta "
        f"eta={float(deformed.ETA.evalf(18)):.12g} "
        "cross_projection=(1,(t-1)/sqrt(2)) "
        f"tangential={float(summary.cross_wall_projection[1].evalf(18)):.12g}"
    )


if __name__ == "__main__":
    main()
