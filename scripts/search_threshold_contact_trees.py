#!/usr/bin/env python3
"""Search random contact-component packings for threshold-jump obstructions.

This is a diagnostic companion to ``threshold_squeeze_lp.py``.  It generates
random square packings whose contact graph is built as a tree, optionally adds
some double-contact placements to create cycles, rotates each packing to
support directions where multiple centers can be exposed, filters for the
jump-wall shape from Chapter ``threshold_continuity``, and applies both the
linear rotating-squeeze test, the fixed-orientation affine and vertical-stretch
tests, and the horizontal-lock potential-cycle test.

It also has targeted exact, mixed, cyclic, and branching horizontal-lock probe
modes for testing the spanning-lock obstruction branch, plus a unicyclic
nonlocked-cycle probe mode for the complementary potential-cycle branch.
Their random branch attachments can be restricted to preserve the initial
locked component's horizontal support where applicable.  The summary also
reports the topology of any horizontal-lock components, the signed-path
coefficient test for simple spanning lock paths, the support-linear
locked-graph squeeze test, ordinary left-right and bottom-top contact
bracing, the directed-potential graph shape behind potential squeezes, and
the basic floored-grid capacity necessary condition for a threshold jump.

The script is exploratory only: it does not import witnesses, update atlas
CSVs, or participate in atlas closure.  When the support-linear locked-graph
test fails on an isolated component, the summary prints a small Farkas
certificate for the normalized support-linear LP.
"""

from __future__ import annotations

import argparse
import itertools
import math
import random
from collections import Counter
from dataclasses import dataclass

import numpy as np

from threshold_squeeze_lp import (
    LinearSystem,
    Packing,
    PotentialCycleResult,
    Square,
    affine_squeeze_result,
    analyze_packing,
    contact_choice_lists,
    find_positive_cycle,
    obstruction_certificate_reports,
    pair_axis_choices,
    potential_cycle_result,
    support_radius,
    vertical_stretch_result,
)


@dataclass(frozen=True)
class Candidate:
    packing: Packing
    contacts: int
    axis_choices: int


@dataclass(frozen=True)
class LockTopology:
    status: str
    locked_contacts: int
    spanning_components: int
    spanning_sizes: tuple[int, ...] = ()
    spanning_edges: tuple[int, ...] = ()
    spanning_tilted_squares: tuple[int, ...] = ()


@dataclass(frozen=True)
class LockPathCoefficient:
    status: str
    path: tuple[int, ...] = ()
    coefficients: tuple[int, ...] = ()
    support_radii: tuple[float, ...] = ()


@dataclass(frozen=True)
class SupportLinearLock:
    status: str
    vertices: tuple[int, ...] = ()
    locked_edges: tuple[tuple[int, int], ...] = ()
    support_radii: tuple[float, ...] = ()
    certificate_terms: tuple[tuple[str, float], ...] = ()
    certificate_balance_residual: float | None = None
    certificate_bound_pairing: float | None = None


@dataclass(frozen=True)
class SupportLinearComponentResult:
    feasible: bool
    certificate_terms: tuple[tuple[str, float], ...] = ()
    certificate_balance_residual: float | None = None
    certificate_bound_pairing: float | None = None


@dataclass(frozen=True)
class ContactBrace:
    status: str
    horizontal_components: int
    vertical_components: int
    two_direction_components: int


@dataclass(frozen=True)
class PotentialGraphShape:
    status: str
    choices_checked: int
    axis_choice_labels: tuple[str, ...] = ()


@dataclass(frozen=True)
class PotentialChoiceProfile:
    status: str
    choices_checked: int
    acyclic_choices: int = 0
    nonpositive_cycle_choices: int = 0
    positive_cycle_choices: int = 0
    first_acyclic_labels: tuple[str, ...] = ()
    first_nonpositive_cycle_labels: tuple[str, ...] = ()
    first_positive_cycle_labels: tuple[str, ...] = ()


def diagnostic_status(prefix: str, status: str) -> str:
    if status.startswith(f"{prefix}-"):
        return status
    too_many_prefix = f"too-many-{prefix}-"
    if status.startswith(too_many_prefix):
        return f"{prefix}-too-many-{status.removeprefix(too_many_prefix)}"
    return f"{prefix}-{status}"


def normalize(specs: list[tuple[float, float, float]]) -> Packing:
    min_x = min(x for x, _, _ in specs)
    min_y = min(y for _, y, _ in specs)
    shifted = [(x - min_x, y - min_y, theta) for x, y, theta in specs]
    width = max(x for x, _, _ in shifted)
    height = max(y for _, y, _ in shifted)
    return Packing(
        width,
        height,
        tuple(Square(x, y, theta) for x, y, theta in shifted),
    )


def best_margin(packing: Packing, i: int, j: int) -> float:
    return max(choice.margin for choice in pair_axis_choices(packing, i, j))


def is_valid_packing(packing: Packing, tolerance: float) -> bool:
    for i in range(len(packing.squares)):
        for j in range(i + 1, len(packing.squares)):
            if best_margin(packing, i, j) < -tolerance:
                return False
    return True


def random_contact_tree(square_count: int, rng: random.Random) -> Packing:
    specs = [(0.0, 0.0, rng.uniform(0.0, math.pi / 2.0))]
    for index in range(1, square_count):
        parent = rng.randrange(index)
        parent_square = Square(*specs[parent])
        theta = rng.uniform(0.0, math.pi / 2.0)
        child_square = Square(0.0, 0.0, theta)

        transported = parent_square if rng.random() < 0.5 else child_square
        axis = transported.axes[rng.randrange(2)]
        if rng.random() < 0.5:
            axis = -axis
        tangent = (-axis[1], axis[0])

        distance = support_radius(parent_square, axis) + support_radius(
            child_square, axis
        )
        tangential_offset = rng.uniform(-0.05, 0.05)
        parent_x, parent_y, _ = specs[parent]
        specs.append(
            (
                parent_x + distance * axis[0] + tangential_offset * tangent[0],
                parent_y + distance * axis[1] + tangential_offset * tangent[1],
                theta,
            )
        )
    return normalize(specs)


def side_directions(
    parent_square: Square, child_square: Square
) -> list[tuple[float, float]]:
    directions: list[tuple[float, float]] = []
    for transported in (parent_square, child_square):
        for axis in transported.axes:
            directions.append((float(axis[0]), float(axis[1])))
            directions.append((float(-axis[0]), float(-axis[1])))
    return directions


def solve_two_by_two(
    n1: tuple[float, float], b1: float, n2: tuple[float, float], b2: float
) -> tuple[float, float] | None:
    determinant = n1[0] * n2[1] - n1[1] * n2[0]
    if abs(determinant) < 1e-4:
        return None
    return (
        (b1 * n2[1] - n1[1] * b2) / determinant,
        (n1[0] * b2 - b1 * n2[0]) / determinant,
    )


def one_contact_square(
    specs: list[tuple[float, float, float]],
    rng: random.Random,
    tangential_limit: float,
) -> tuple[float, float, float]:
    parent = rng.randrange(len(specs))
    parent_square = Square(*specs[parent])
    theta = rng.uniform(0.0, math.pi / 2.0)
    child_square = Square(0.0, 0.0, theta)

    transported = parent_square if rng.random() < 0.5 else child_square
    axis = transported.axes[rng.randrange(2)]
    if rng.random() < 0.5:
        axis = -axis
    tangent = (-axis[1], axis[0])

    distance = support_radius(parent_square, axis) + support_radius(
        child_square, axis
    )
    tangential_offset = rng.uniform(-tangential_limit, tangential_limit)
    parent_x, parent_y, _ = specs[parent]
    return (
        parent_x + distance * axis[0] + tangential_offset * tangent[0],
        parent_y + distance * axis[1] + tangential_offset * tangent[1],
        theta,
    )


def two_contact_square(
    specs: list[tuple[float, float, float]],
    rng: random.Random,
    attempts: int,
    validity_tolerance: float,
) -> tuple[float, float, float] | None:
    if len(specs) < 2:
        return None

    for _ in range(attempts):
        i, j = rng.sample(range(len(specs)), 2)
        first = Square(*specs[i])
        second = Square(*specs[j])
        theta = rng.uniform(0.0, math.pi / 2.0)
        child = Square(0.0, 0.0, theta)

        n1 = rng.choice(side_directions(first, child))
        n2 = rng.choice(side_directions(second, child))
        for sign1 in (-1.0, 1.0):
            for sign2 in (-1.0, 1.0):
                b1 = (
                    first.x * n1[0]
                    + first.y * n1[1]
                    + sign1 * (support_radius(first, n1) + support_radius(child, n1))
                )
                b2 = (
                    second.x * n2[0]
                    + second.y * n2[1]
                    + sign2
                    * (support_radius(second, n2) + support_radius(child, n2))
                )
                solution = solve_two_by_two(n1, b1, n2, b2)
                if solution is None:
                    continue
                candidate = (solution[0], solution[1], theta)
                if is_valid_packing(normalize([*specs, candidate]), validity_tolerance):
                    return candidate
    return None


def random_contact_component(
    square_count: int,
    rng: random.Random,
    double_contact_probability: float,
    double_contact_attempts: int,
    tangential_limit: float,
    validity_tolerance: float = 1e-6,
) -> Packing | None:
    specs: list[tuple[float, float, float]] = [
        (0.0, 0.0, rng.uniform(0.0, math.pi / 2.0))
    ]
    for _ in range(1, square_count):
        candidate: tuple[float, float, float] | None = None
        if (
            double_contact_probability > 0.0
            and rng.random() < double_contact_probability
        ):
            candidate = two_contact_square(
                specs, rng, double_contact_attempts, validity_tolerance
            )
        if candidate is None:
            candidate = one_contact_square(specs, rng, tangential_limit)
        specs.append(candidate)
        if not is_valid_packing(normalize(specs), validity_tolerance):
            return None
    return normalize(specs)


def random_horizontal_lock_probe(
    square_count: int,
    rng: random.Random,
    row_length: int | None,
    row_max: int,
    tangential_limit: float,
    validity_tolerance: float,
    attachment_attempts: int,
    preserve_row_support: bool = False,
) -> Packing | None:
    if square_count < 5:
        return None

    if row_length is None:
        row_length = rng.randint(2, max(2, min(row_max, square_count - 2)))
    if not 2 <= row_length <= square_count - 2:
        return None
    row_end = float(row_length - 1)
    specs: list[tuple[float, float, float]] = [
        (float(index), 0.0, 0.0) for index in range(row_length)
    ]

    # Two vertical endpoint attachments force the exposed vertical ranges to
    # overlap, while the horizontal row gives an exact horizontal-lock span.
    specs.extend([(0.0, 1.0, 0.0), (0.0, -1.0, 0.0)])
    if len(specs) + 2 <= square_count:
        specs.extend([(row_end, 1.0, 0.0), (row_end, -1.0, 0.0)])

    if len(specs) > square_count:
        specs = specs[:square_count]

    while len(specs) < square_count:
        for _ in range(attachment_attempts):
            candidate = one_contact_square(specs, rng, tangential_limit)
            if preserve_row_support and not 0.0 <= candidate[0] <= row_end:
                continue
            if is_valid_packing(
                normalize([*specs, candidate]), validity_tolerance
            ):
                specs.append(candidate)
                break
        else:
            return None

    packing = normalize(specs)
    if not is_valid_packing(packing, validity_tolerance):
        return None
    return packing


def bounding_half_width(theta: float) -> float:
    return 0.5 * (abs(math.cos(theta)) + abs(math.sin(theta)))


def random_mixed_horizontal_lock_probe(
    square_count: int,
    rng: random.Random,
    row_length: int | None,
    row_max: int,
    tilt_min: float,
    tilt_max: float,
    vertical_jitter: float,
    tangential_limit: float,
    validity_tolerance: float,
    attachment_attempts: int,
    preserve_row_support: bool = False,
) -> Packing | None:
    if square_count < 5:
        return None

    if row_length is None:
        row_limit = max(3, min(row_max, square_count - 2))
        odd_lengths = [length for length in range(3, row_limit + 1) if length % 2 == 1]
        if not odd_lengths:
            return None
        row_length = rng.choice(odd_lengths)
    if not 3 <= row_length <= square_count - 2 or row_length % 2 == 0:
        return None

    specs: list[tuple[float, float, float]] = [(0.0, 0.0, 0.0)]
    x = 0.0
    y = 0.0
    previous_theta = 0.0
    for index in range(1, row_length):
        theta = 0.0
        if index % 2 == 1:
            theta = rng.uniform(tilt_min, tilt_max)
        x += bounding_half_width(previous_theta) + bounding_half_width(theta)
        y += rng.uniform(-vertical_jitter, vertical_jitter)
        specs.append((x, y, theta))
        previous_theta = theta

    # Left endpoint attachments force exposed vertical overlap with the row.
    specs.extend([(0.0, 1.0, 0.0), (0.0, -1.0, 0.0)])
    if len(specs) + 2 <= square_count:
        row_end_x, row_end_y, _ = specs[row_length - 1]
        specs.extend(
            [
                (row_end_x, row_end_y + 1.0, 0.0),
                (row_end_x, row_end_y - 1.0, 0.0),
            ]
        )

    if len(specs) > square_count:
        specs = specs[:square_count]

    while len(specs) < square_count:
        for _ in range(attachment_attempts):
            candidate = one_contact_square(specs, rng, tangential_limit)
            if (
                preserve_row_support
                and not 0.0 <= candidate[0] <= specs[row_length - 1][0]
            ):
                continue
            if is_valid_packing(
                normalize([*specs, candidate]), validity_tolerance
            ):
                specs.append(candidate)
                break
        else:
            return None

    packing = normalize(specs)
    if not is_valid_packing(packing, validity_tolerance):
        return None
    return packing


def random_cyclic_horizontal_lock_probe(
    square_count: int,
    rng: random.Random,
    vertical_step: float,
    tangential_limit: float,
    validity_tolerance: float,
    attachment_attempts: int,
    preserve_cycle_support: bool = False,
) -> Packing | None:
    if square_count < 4:
        return None
    if not 0.5 <= vertical_step < 1.0:
        return None

    left_x = -1.0
    right_x = 1.0
    specs: list[tuple[float, float, float]] = [
        (0.0, 0.0, 0.0),
        (right_x, vertical_step, 0.0),
        (0.0, 2.0 * vertical_step, 0.0),
        (left_x, vertical_step, 0.0),
    ]
    if square_count >= 6:
        specs.extend(
            [
                (left_x, vertical_step + 1.0, 0.0),
                (left_x, vertical_step - 1.0, 0.0),
            ]
        )

    while len(specs) < square_count:
        for _ in range(attachment_attempts):
            candidate = one_contact_square(specs, rng, tangential_limit)
            if preserve_cycle_support and not left_x <= candidate[0] <= right_x:
                continue
            if is_valid_packing(
                normalize([*specs, candidate]), validity_tolerance
            ):
                specs.append(candidate)
                break
        else:
            return None

    packing = normalize(specs)
    if not is_valid_packing(packing, validity_tolerance):
        return None
    return packing


def random_branching_horizontal_lock_probe(
    square_count: int,
    rng: random.Random,
    tangential_limit: float,
    validity_tolerance: float,
    attachment_attempts: int,
    preserve_branch_support: bool = False,
) -> Packing | None:
    if square_count < 4:
        return None

    # The central square is horizontally locked to one left neighbour and two
    # right neighbours.  The right contacts are vertically separated, so the
    # locked component is an isolated branching tree rather than a path.
    left_x = -1.0
    right_x = 1.0
    specs: list[tuple[float, float, float]] = [
        (0.0, 0.0, 0.0),
        (left_x, 0.0, 0.0),
        (right_x, 0.6, 0.0),
        (right_x, -0.6, 0.0),
    ]

    while len(specs) < square_count:
        for _ in range(attachment_attempts):
            candidate = one_contact_square(specs, rng, tangential_limit)
            if preserve_branch_support and not left_x <= candidate[0] <= right_x:
                continue
            if is_valid_packing(
                normalize([*specs, candidate]), validity_tolerance
            ):
                specs.append(candidate)
                break
        else:
            return None

    packing = normalize(specs)
    if not is_valid_packing(packing, validity_tolerance):
        return None
    return packing


def contact_pairs(
    packing: Packing,
    contact_tolerance: float,
) -> list[tuple[int, int]]:
    return [
        choices[0].pair
        for choices in contact_choice_lists(packing, contact_tolerance)
    ]


def contact_cycle_core_size(
    packing: Packing,
    contact_tolerance: float,
) -> int:
    pairs = contact_pairs(packing, contact_tolerance)
    adjacency: list[set[int]] = [set() for _ in packing.squares]
    for i, j in pairs:
        adjacency[i].add(j)
        adjacency[j].add(i)

    core = set(range(len(packing.squares)))
    changed = True
    while changed:
        changed = False
        for index in list(core):
            degree = sum(1 for neighbor in adjacency[index] if neighbor in core)
            if degree <= 1:
                core.remove(index)
                changed = True
    return len(core)


def random_nonlocked_cycle_probe(
    square_count: int,
    cycle_size: int,
    rng: random.Random,
    tangential_limit: float,
    validity_tolerance: float,
    contact_tolerance: float,
    cycle_attempts: int,
    attachment_attempts: int,
) -> Packing | None:
    if cycle_size < 3 or square_count < cycle_size:
        return None

    specs: list[tuple[float, float, float]] | None = None
    double_contact_probability = 1.0 if cycle_size == 3 else 0.5
    for _ in range(cycle_attempts):
        base = random_contact_component(
            cycle_size,
            rng,
            double_contact_probability,
            cycle_attempts,
            tangential_limit,
            validity_tolerance,
        )
        if base is None:
            continue
        contact_count = len(contact_choice_lists(base, contact_tolerance))
        lock_count = horizontal_lock_topology(
            base, contact_tolerance
        ).locked_contacts
        core_size = contact_cycle_core_size(base, contact_tolerance)
        if (
            contact_count == cycle_size
            and lock_count == 0
            and core_size == cycle_size
        ):
            specs = [
                (square.x, square.y, square.theta)
                for square in base.squares
            ]
            break
    if specs is None:
        return None

    while len(specs) < square_count:
        for _ in range(attachment_attempts):
            candidate = one_contact_square(specs, rng, tangential_limit)
            if is_valid_packing(
                normalize([*specs, candidate]), validity_tolerance
            ):
                specs.append(candidate)
                break
        else:
            return None

    packing = normalize(specs)
    if not is_valid_packing(packing, validity_tolerance):
        return None
    return packing


def rotate_packing(packing: Packing, angle: float) -> Packing:
    cosine = math.cos(angle)
    sine = math.sin(angle)
    specs: list[tuple[float, float, float]] = []
    for square in packing.squares:
        specs.append(
            (
                cosine * square.x - sine * square.y,
                sine * square.x + cosine * square.y,
                (square.theta + angle) % (math.pi / 2.0),
            )
        )
    return normalize(specs)


def support_angles(packing: Packing) -> list[float]:
    """Angles at which at least two centers have the same horizontal coordinate."""

    angles: set[float] = set()
    for i in range(len(packing.squares)):
        for j in range(i + 1, len(packing.squares)):
            dx = packing.squares[j].x - packing.squares[i].x
            dy = packing.squares[j].y - packing.squares[i].y
            if abs(dx) + abs(dy) <= 1e-12:
                continue
            angle = math.atan2(dx, dy)
            angles.add(round(angle % (2.0 * math.pi), 12))
            angles.add(round((angle + math.pi) % (2.0 * math.pi), 12))
    return sorted(angles)


def exposed_ranges_overlap(packing: Packing) -> bool:
    left = [packing.squares[index].y for index in packing.exposed_left]
    right = [packing.squares[index].y for index in packing.exposed_right]
    return bool(
        left
        and right
        and max(left) > min(right) + 1e-8
        and max(right) > min(left) + 1e-8
    )


def contact_component_spans(
    packing: Packing, contact_tolerance: float
) -> tuple[bool, int, int]:
    parent = list(range(len(packing.squares)))

    def find(index: int) -> int:
        while parent[index] != index:
            parent[index] = parent[parent[index]]
            index = parent[index]
        return index

    def union(i: int, j: int) -> None:
        root_i = find(i)
        root_j = find(j)
        if root_i != root_j:
            parent[root_j] = root_i

    contact_lists = contact_choice_lists(packing, contact_tolerance)
    for choices in contact_lists:
        i, j = choices[0].pair
        union(i, j)

    left_roots = {find(index) for index in packing.exposed_left}
    right_roots = {find(index) for index in packing.exposed_right}
    axis_choices = math.prod(len(choices) for choices in contact_lists)
    return bool(left_roots & right_roots), len(contact_lists), axis_choices


def axis_choice_count_allowed(axis_choices: int, limit: int) -> bool:
    return limit <= 0 or axis_choices <= limit


def has_horizontal_axis(square: Square, axis_tolerance: float) -> bool:
    return any(abs(float(axis[1])) <= axis_tolerance for axis in square.axes)


def horizontal_support_radius(square: Square) -> float:
    return 0.5 * (abs(float(square.axes[0][0])) + abs(float(square.axes[1][0])))


def horizontal_locked_edges(
    packing: Packing,
    contact_tolerance: float,
    axis_tolerance: float,
) -> list[tuple[int, int]]:
    locked_edges: list[tuple[int, int]] = []
    for choices in contact_choice_lists(packing, contact_tolerance):
        if all(
            abs(float(choice.direction[1])) <= axis_tolerance
            for choice in choices
        ):
            locked_edges.append(choices[0].pair)
    return locked_edges


def contact_component_brace(
    packing: Packing,
    contact_tolerance: float,
) -> ContactBrace:
    square_count = len(packing.squares)
    parent = list(range(square_count))

    def find(index: int) -> int:
        while parent[index] != index:
            parent[index] = parent[parent[index]]
            index = parent[index]
        return index

    def union(i: int, j: int) -> None:
        root_i = find(i)
        root_j = find(j)
        if root_i != root_j:
            parent[root_j] = root_i

    for choices in contact_choice_lists(packing, contact_tolerance):
        union(*choices[0].pair)

    left_roots = {find(index) for index in packing.exposed_left}
    right_roots = {find(index) for index in packing.exposed_right}
    bottom_roots = {find(index) for index in packing.exposed_bottom}
    top_roots = {find(index) for index in packing.exposed_top}
    horizontal_roots = left_roots & right_roots
    vertical_roots = bottom_roots & top_roots
    two_direction_roots = horizontal_roots & vertical_roots

    if not horizontal_roots and not vertical_roots:
        status = "unbraced"
    elif not horizontal_roots:
        status = "vertical-only"
    elif not vertical_roots:
        status = "horizontal-only"
    elif two_direction_roots:
        status = "same-component-two-direction"
    else:
        status = "separate-horizontal-vertical"

    return ContactBrace(
        status,
        len(horizontal_roots),
        len(vertical_roots),
        len(two_direction_roots),
    )


def directed_cycle_exists(
    vertex_count: int,
    edges: list[tuple[int, int, float]],
) -> bool:
    outgoing: list[list[int]] = [[] for _ in range(vertex_count)]
    indegree = [0] * vertex_count
    for source, target, _ in edges:
        outgoing[source].append(target)
        indegree[target] += 1

    stack = [index for index, degree in enumerate(indegree) if degree == 0]
    seen = 0
    while stack:
        vertex = stack.pop()
        seen += 1
        for target in outgoing[vertex]:
            indegree[target] -= 1
            if indegree[target] == 0:
                stack.append(target)
    return seen < vertex_count


def potential_graph_shape(
    packing: Packing,
    contact_tolerance: float,
    max_axis_choices: int,
    axis_tolerance: float = 1e-9,
    cycle_tolerance: float = 1e-9,
) -> PotentialGraphShape:
    contact_lists = contact_choice_lists(packing, contact_tolerance)
    if not contact_lists:
        return PotentialGraphShape("no-near-contacts", 0)

    square_count = len(packing.squares)
    parent = list(range(square_count))

    def find(index: int) -> int:
        while parent[index] != index:
            parent[index] = parent[parent[index]]
            index = parent[index]
        return index

    def union(i: int, j: int) -> None:
        root_i = find(i)
        root_j = find(j)
        if root_i != root_j:
            parent[root_j] = root_i

    nonlocked_contacts = []
    for choices in contact_lists:
        i, j = choices[0].pair
        if all(abs(choice.direction[1]) <= axis_tolerance for choice in choices):
            union(i, j)
        else:
            active_nonhorizontal = [
                choice
                for choice in choices
                if abs(choice.direction[1]) > axis_tolerance
            ]
            nonlocked_contacts.append(active_nonhorizontal)

    left_roots = {find(index) for index in packing.exposed_left}
    right_roots = {find(index) for index in packing.exposed_right}
    if left_roots & right_roots:
        return PotentialGraphShape("horizontal-lock-span", 0)

    if not nonlocked_contacts:
        return PotentialGraphShape("no-nonlocked-contacts-squeeze", 0)

    choice_count = math.prod(len(choices) for choices in nonlocked_contacts)
    if choice_count > max_axis_choices:
        return PotentialGraphShape("too-many-axis-choices", 0)

    horizontal_velocity = [0.0] * square_count
    for index in range(square_count):
        root = find(index)
        if root in left_roots:
            horizontal_velocity[index] = 1.0
        elif root in right_roots:
            horizontal_velocity[index] = -1.0

    checked = 0
    for choices in itertools.product(*nonlocked_contacts):
        checked += 1
        edges: list[tuple[int, int, float]] = []
        for choice in choices:
            i, j = choice.pair
            nx = float(choice.direction[0])
            ny = float(choice.direction[1])
            delta_u = horizontal_velocity[j] - horizontal_velocity[i]
            weight = -(delta_u * nx) / abs(ny)
            if ny > 0:
                edges.append((i, j, weight))
            else:
                edges.append((j, i, weight))
        if find_positive_cycle(square_count, edges, cycle_tolerance) is None:
            status = (
                "nonpositive-cycle-squeeze"
                if directed_cycle_exists(square_count, edges)
                else "acyclic-squeeze"
            )
            return PotentialGraphShape(
                status,
                checked,
                tuple(choice.label for choice in choices),
            )

    return PotentialGraphShape("positive-cycle-obstruction", checked)


def potential_choice_profile(
    packing: Packing,
    contact_tolerance: float,
    max_axis_choices: int,
    axis_tolerance: float = 1e-9,
    cycle_tolerance: float = 1e-9,
) -> PotentialChoiceProfile:
    contact_lists = contact_choice_lists(packing, contact_tolerance)
    if not contact_lists:
        return PotentialChoiceProfile("no-near-contacts", 0)

    square_count = len(packing.squares)
    parent = list(range(square_count))

    def find(index: int) -> int:
        while parent[index] != index:
            parent[index] = parent[parent[index]]
            index = parent[index]
        return index

    def union(i: int, j: int) -> None:
        root_i = find(i)
        root_j = find(j)
        if root_i != root_j:
            parent[root_j] = root_i

    nonlocked_contacts = []
    for choices in contact_lists:
        i, j = choices[0].pair
        if all(abs(choice.direction[1]) <= axis_tolerance for choice in choices):
            union(i, j)
        else:
            active_nonhorizontal = [
                choice
                for choice in choices
                if abs(choice.direction[1]) > axis_tolerance
            ]
            nonlocked_contacts.append(active_nonhorizontal)

    left_roots = {find(index) for index in packing.exposed_left}
    right_roots = {find(index) for index in packing.exposed_right}
    if left_roots & right_roots:
        return PotentialChoiceProfile("horizontal-lock-span", 0)

    if not nonlocked_contacts:
        return PotentialChoiceProfile("no-nonlocked-contacts-squeeze", 0)

    choice_count = math.prod(len(choices) for choices in nonlocked_contacts)
    if choice_count > max_axis_choices:
        return PotentialChoiceProfile("too-many-axis-choices", 0)

    horizontal_velocity = [0.0] * square_count
    for index in range(square_count):
        root = find(index)
        if root in left_roots:
            horizontal_velocity[index] = 1.0
        elif root in right_roots:
            horizontal_velocity[index] = -1.0

    acyclic_choices = 0
    nonpositive_cycle_choices = 0
    positive_cycle_choices = 0
    first_acyclic_labels: tuple[str, ...] = ()
    first_nonpositive_cycle_labels: tuple[str, ...] = ()
    first_positive_cycle_labels: tuple[str, ...] = ()
    for choices in itertools.product(*nonlocked_contacts):
        edges: list[tuple[int, int, float]] = []
        for choice in choices:
            i, j = choice.pair
            nx = float(choice.direction[0])
            ny = float(choice.direction[1])
            delta_u = horizontal_velocity[j] - horizontal_velocity[i]
            weight = -(delta_u * nx) / abs(ny)
            if ny > 0:
                edges.append((i, j, weight))
            else:
                edges.append((j, i, weight))

        labels = tuple(choice.label for choice in choices)
        if not directed_cycle_exists(square_count, edges):
            acyclic_choices += 1
            if not first_acyclic_labels:
                first_acyclic_labels = labels
            continue
        if find_positive_cycle(square_count, edges, cycle_tolerance) is None:
            nonpositive_cycle_choices += 1
            if not first_nonpositive_cycle_labels:
                first_nonpositive_cycle_labels = labels
        else:
            positive_cycle_choices += 1
            if not first_positive_cycle_labels:
                first_positive_cycle_labels = labels

    if acyclic_choices:
        status = "some-acyclic-squeeze"
    elif nonpositive_cycle_choices:
        status = "some-nonpositive-cycle-squeeze"
    else:
        status = "positive-cycle-obstruction"

    return PotentialChoiceProfile(
        status,
        choice_count,
        acyclic_choices,
        nonpositive_cycle_choices,
        positive_cycle_choices,
        first_acyclic_labels,
        first_nonpositive_cycle_labels,
        first_positive_cycle_labels,
    )


def threshold_corner_profile(
    grid_status: str,
    contact_brace: ContactBrace,
    potential: PotentialCycleResult,
    support_linear: SupportLinearLock,
    vertical: str,
    rotating: str,
) -> str:
    if grid_status == "grid-capacity-no-jump":
        return "grid-capacity-no-jump"
    if (
        contact_brace.horizontal_components == 0
        or contact_brace.vertical_components == 0
    ):
        return f"not-two-direction-braced-{contact_brace.status}"
    if support_linear.status == "squeezable":
        return "support-linear-lock-squeezable"
    if vertical == "vertical-stretch-squeezable":
        return "vertical-stretch-squeezable"
    if potential.status == "squeezable":
        return "potential-cycle-squeezable"
    if rotating != "lp-obstruction":
        return rotating
    return "survives-current-filters"


def horizontal_lock_topology(
    packing: Packing,
    contact_tolerance: float,
    axis_tolerance: float = 1e-9,
) -> LockTopology:
    square_count = len(packing.squares)
    parent = list(range(square_count))

    def find(index: int) -> int:
        while parent[index] != index:
            parent[index] = parent[parent[index]]
            index = parent[index]
        return index

    def union(i: int, j: int) -> None:
        root_i = find(i)
        root_j = find(j)
        if root_i != root_j:
            parent[root_j] = root_i

    locked_edges = horizontal_locked_edges(
        packing, contact_tolerance, axis_tolerance
    )
    for i, j in locked_edges:
        union(i, j)

    if not locked_edges:
        return LockTopology("no-locks", 0, 0)

    vertices_by_root: dict[int, set[int]] = {}
    for index in range(square_count):
        vertices_by_root.setdefault(find(index), set()).add(index)

    edge_count_by_root: Counter[int] = Counter()
    degrees_by_root: dict[int, Counter[int]] = {}
    for i, j in locked_edges:
        root = find(i)
        edge_count_by_root[root] += 1
        degrees = degrees_by_root.setdefault(root, Counter())
        degrees[i] += 1
        degrees[j] += 1

    left_roots = {find(index) for index in packing.exposed_left}
    right_roots = {find(index) for index in packing.exposed_right}
    spanning_roots = sorted(left_roots & right_roots)
    if not spanning_roots:
        return LockTopology("no-spanning-lock", len(locked_edges), 0)

    sizes: list[int] = []
    edges: list[int] = []
    tilted_counts: list[int] = []
    has_cycle = False
    has_branch = False
    has_tilted = False
    for root in spanning_roots:
        vertices = vertices_by_root[root]
        edge_count = edge_count_by_root[root]
        cycle_rank = edge_count - len(vertices) + 1
        degrees = degrees_by_root.get(root, Counter())
        tilted_count = sum(
            not has_horizontal_axis(packing.squares[index], axis_tolerance)
            for index in vertices
        )
        sizes.append(len(vertices))
        edges.append(edge_count)
        tilted_counts.append(tilted_count)
        has_cycle = has_cycle or cycle_rank > 0
        has_branch = has_branch or any(degree > 2 for degree in degrees.values())
        has_tilted = has_tilted or tilted_count > 0

    if has_cycle:
        status = "spanning-lock-cyclic"
    elif has_branch:
        status = "spanning-lock-branching-tree"
    elif has_tilted:
        status = "spanning-lock-mixed-path"
    else:
        status = "spanning-lock-axis-path"
    if len(spanning_roots) > 1:
        status = f"multiple-{status}"

    return LockTopology(
        status,
        len(locked_edges),
        len(spanning_roots),
        tuple(sizes),
        tuple(edges),
        tuple(tilted_counts),
    )


def spanning_lock_path_coefficient(
    packing: Packing,
    contact_tolerance: float,
    axis_tolerance: float = 1e-9,
) -> LockPathCoefficient:
    locked_edges = horizontal_locked_edges(
        packing, contact_tolerance, axis_tolerance
    )
    if not locked_edges:
        return LockPathCoefficient("no-locks")

    square_count = len(packing.squares)
    parent = list(range(square_count))

    def find(index: int) -> int:
        while parent[index] != index:
            parent[index] = parent[parent[index]]
            index = parent[index]
        return index

    def union(i: int, j: int) -> None:
        root_i = find(i)
        root_j = find(j)
        if root_i != root_j:
            parent[root_j] = root_i

    for i, j in locked_edges:
        union(i, j)

    left_roots = {find(index) for index in packing.exposed_left}
    right_roots = {find(index) for index in packing.exposed_right}
    spanning_roots = sorted(left_roots & right_roots)
    if not spanning_roots:
        return LockPathCoefficient("no-spanning-lock")
    if len(spanning_roots) > 1:
        return LockPathCoefficient("multiple-spanning-locks")

    root = spanning_roots[0]
    vertices = [index for index in range(square_count) if find(index) == root]
    adjacency: dict[int, list[int]] = {index: [] for index in vertices}
    edge_count = 0
    for i, j in locked_edges:
        if find(i) != root:
            continue
        adjacency[i].append(j)
        adjacency[j].append(i)
        edge_count += 1

    if edge_count != len(vertices) - 1:
        return LockPathCoefficient("not-simple-path")
    if any(len(neighbors) > 2 for neighbors in adjacency.values()):
        return LockPathCoefficient("not-simple-path")

    left_vertices = [index for index in vertices if index in packing.exposed_left]
    right_vertices = [index for index in vertices if index in packing.exposed_right]
    if len(left_vertices) != 1 or len(right_vertices) != 1:
        return LockPathCoefficient("nonunique-exposed-path")
    start = left_vertices[0]
    end = right_vertices[0]
    if start == end:
        return LockPathCoefficient("degenerate-path")

    path = [start]
    previous: int | None = None
    current = start
    while current != end:
        candidates = [
            neighbor for neighbor in adjacency[current] if neighbor != previous
        ]
        if len(candidates) != 1:
            return LockPathCoefficient("path-reconstruction-failed")
        previous = current
        current = candidates[0]
        path.append(current)
        if len(path) > len(vertices):
            return LockPathCoefficient("path-reconstruction-failed")

    if len(path) != len(vertices):
        return LockPathCoefficient("not-simple-path")

    epsilons: list[int] = []
    for i, j in zip(path, path[1:]):
        dx = packing.squares[j].x - packing.squares[i].x
        if abs(dx) <= axis_tolerance:
            return LockPathCoefficient("zero-horizontal-step", tuple(path))
        epsilons.append(1 if dx > 0 else -1)

    coefficients = [epsilons[0]]
    for left, right in zip(epsilons, epsilons[1:]):
        coefficients.append(left + right)
    coefficients.append(epsilons[-1])
    support_radii = [
        horizontal_support_radius(packing.squares[index]) for index in path
    ]

    root2_support = 1.0 / math.sqrt(2.0)
    for coefficient, support in zip(coefficients, support_radii, strict=True):
        if coefficient > 0 and support > 0.5 + axis_tolerance:
            return LockPathCoefficient(
                "coefficient-squeezable",
                tuple(path),
                tuple(coefficients),
                tuple(support_radii),
            )
        if coefficient < 0 and support < root2_support - axis_tolerance:
            return LockPathCoefficient(
                "coefficient-squeezable",
                tuple(path),
                tuple(coefficients),
                tuple(support_radii),
            )

    return LockPathCoefficient(
        "coefficient-extreme",
        tuple(path),
        tuple(coefficients),
        tuple(support_radii),
    )


def support_linear_lock_result(
    packing: Packing,
    contact_tolerance: float,
    axis_tolerance: float = 1e-9,
) -> SupportLinearLock:
    locked_edges = horizontal_locked_edges(
        packing, contact_tolerance, axis_tolerance
    )
    if not locked_edges:
        return SupportLinearLock("no-locks")

    square_count = len(packing.squares)
    parent = list(range(square_count))

    def find(index: int) -> int:
        while parent[index] != index:
            parent[index] = parent[parent[index]]
            index = parent[index]
        return index

    def union(i: int, j: int) -> None:
        root_i = find(i)
        root_j = find(j)
        if root_i != root_j:
            parent[root_j] = root_i

    for i, j in locked_edges:
        union(i, j)

    left_roots = {find(index) for index in packing.exposed_left}
    right_roots = {find(index) for index in packing.exposed_right}
    spanning_roots = sorted(left_roots & right_roots)
    if not spanning_roots:
        return SupportLinearLock("no-spanning-lock")

    saw_nonisolated = False
    first_obstruction: SupportLinearLock | None = None
    for root in spanning_roots:
        vertices = tuple(index for index in range(square_count) if find(index) == root)
        vertex_set = set(vertices)
        component_edges = tuple(
            (i, j) for i, j in locked_edges if i in vertex_set and j in vertex_set
        )
        edge_set = {frozenset(edge) for edge in component_edges}
        isolated = True
        for offset, i in enumerate(vertices):
            for j in vertices[offset + 1 :]:
                if frozenset((i, j)) in edge_set:
                    continue
                if max(choice.margin for choice in pair_axis_choices(packing, i, j)) <= (
                    contact_tolerance
                ):
                    isolated = False
                    break
            if not isolated:
                break
        if not isolated:
            saw_nonisolated = True
            continue

        component_result = support_linear_component_result(
            packing, vertices, component_edges, axis_tolerance
        )
        if component_result.feasible:
            return SupportLinearLock(
                "squeezable",
                vertices,
                component_edges,
                tuple(horizontal_support_radius(packing.squares[i]) for i in vertices),
            )
        if first_obstruction is None:
            first_obstruction = SupportLinearLock(
                "obstruction",
                vertices,
                component_edges,
                tuple(horizontal_support_radius(packing.squares[i]) for i in vertices),
                component_result.certificate_terms,
                component_result.certificate_balance_residual,
                component_result.certificate_bound_pairing,
            )

    if saw_nonisolated:
        return SupportLinearLock("nonisolated")
    if first_obstruction is not None:
        return first_obstruction
    return SupportLinearLock("obstruction")


def support_linear_component_feasible(
    packing: Packing,
    vertices: tuple[int, ...],
    locked_edges: tuple[tuple[int, int], ...],
    axis_tolerance: float,
) -> bool:
    return support_linear_component_result(
        packing, vertices, locked_edges, axis_tolerance
    ).feasible


def support_linear_component_result(
    packing: Packing,
    vertices: tuple[int, ...],
    locked_edges: tuple[tuple[int, int], ...],
    axis_tolerance: float,
) -> SupportLinearComponentResult:
    system = support_linear_component_system(
        packing, vertices, locked_edges, axis_tolerance
    )
    if system.feasible():
        return SupportLinearComponentResult(True)

    certificate = system.farkas_certificate()
    if certificate is None:
        return SupportLinearComponentResult(False)
    rows = np.array(system.rows)
    bounds = np.array(system.bounds)
    terms = tuple(
        sorted(
            (
                (label, float(weight))
                for label, weight in zip(system.labels, certificate, strict=True)
                if abs(weight) > 1e-8
            ),
            key=lambda term: (-abs(term[1]), term[0]),
        )
    )
    balance_residual = (
        0.0 if not len(rows) else float(np.max(np.abs(certificate @ rows)))
    )
    bound_pairing = float(certificate @ bounds)
    return SupportLinearComponentResult(
        False,
        terms,
        balance_residual,
        bound_pairing,
    )


def support_linear_certificate_signature(
    terms: tuple[tuple[str, float], ...],
) -> str:
    """Return an index-free profile of a support-linear Farkas certificate."""
    if not terms:
        return "none"
    counts: Counter[str] = Counter()
    for label, _weight in terms:
        pieces = label.split()
        if not pieces:
            category = "unknown"
        elif pieces[0] in {"axis-fixed", "edge"} and len(pieces) >= 3:
            direction = {"<=": "le", ">=": "ge"}.get(pieces[2], pieces[2])
            category = f"{pieces[0]}-{direction}"
        else:
            category = pieces[0]
        counts[category] += 1
    return ",".join(f"{category}:{counts[category]}" for category in sorted(counts))


def support_linear_component_system(
    packing: Packing,
    vertices: tuple[int, ...],
    locked_edges: tuple[tuple[int, int], ...],
    axis_tolerance: float,
) -> LinearSystem:
    vertex_index = {vertex: index for index, vertex in enumerate(vertices)}
    count = len(vertices)
    eta_offset = 0
    xi_offset = count
    variable_count = 2 * count

    system = LinearSystem(variable_count)
    root2_support = 1.0 / math.sqrt(2.0)

    def row() -> np.ndarray:
        return np.zeros(variable_count)

    def add_equality(coefficients: np.ndarray, label: str) -> None:
        system.add_le(coefficients, 0.0, f"{label} <=")
        system.add_le(-coefficients, 0.0, f"{label} >=")

    for local, vertex in enumerate(vertices):
        square = packing.squares[vertex]
        support = horizontal_support_radius(square)
        if has_horizontal_axis(square, axis_tolerance):
            equation = row()
            equation[eta_offset + local] = 1.0
            add_equality(equation, f"axis-fixed {vertex}")
        elif support <= 0.5 + axis_tolerance:
            inequality = row()
            inequality[eta_offset + local] = -1.0
            system.add_le(inequality, 0.0, f"eta-min {vertex}")
        elif support >= root2_support - axis_tolerance:
            inequality = row()
            inequality[eta_offset + local] = 1.0
            system.add_le(inequality, 0.0, f"eta-max {vertex}")

    for i, j in locked_edges:
        if packing.squares[i].x <= packing.squares[j].x:
            left, right = i, j
        else:
            left, right = j, i
        left_local = vertex_index[left]
        right_local = vertex_index[right]
        equation = row()
        equation[xi_offset + right_local] = 1.0
        equation[xi_offset + left_local] = -1.0
        equation[eta_offset + left_local] = -1.0
        equation[eta_offset + right_local] = -1.0
        add_equality(equation, f"edge {left}->{right}")

    xs = [packing.squares[vertex].x for vertex in vertices]
    min_x = min(xs)
    max_x = max(xs)
    left_vertices = [
        vertex for vertex in vertices if abs(packing.squares[vertex].x - min_x) <= 1e-9
    ]
    right_vertices = [
        vertex for vertex in vertices if abs(packing.squares[vertex].x - max_x) <= 1e-9
    ]
    for left in left_vertices:
        for right in right_vertices:
            inequality = row()
            inequality[xi_offset + vertex_index[right]] = 1.0
            inequality[xi_offset + vertex_index[left]] = -1.0
            system.add_le(inequality, -1.0, f"contract {left}->{right}")

    return system


def grid_capacity_status(square_count: int, packing: Packing) -> str:
    capacity = (math.floor(packing.width) + 1) * (math.floor(packing.height) + 1)
    if square_count <= capacity:
        return "grid-capacity-no-jump"
    return "grid-capacity-excess"


def jump_wall_candidates(
    packing: Packing, contact_tolerance: float, max_axis_choices: int
) -> list[Candidate]:
    candidates: list[Candidate] = []
    for angle in support_angles(packing):
        rotated = rotate_packing(packing, angle)
        if not exposed_ranges_overlap(rotated):
            continue
        spans, contacts, axis_choices = contact_component_spans(
            rotated, contact_tolerance
        )
        if spans and axis_choice_count_allowed(axis_choices, max_axis_choices):
            candidates.append(Candidate(rotated, contacts, axis_choices))
    return candidates


def horizontal_lock_candidates(
    packing: Packing, contact_tolerance: float, max_axis_choices: int
) -> list[Candidate]:
    if not exposed_ranges_overlap(packing):
        return []
    spans, contacts, axis_choices = contact_component_spans(
        packing, contact_tolerance
    )
    if spans and axis_choice_count_allowed(axis_choices, max_axis_choices):
        return [Candidate(packing, contacts, axis_choices)]
    return []


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=20260606)
    parser.add_argument("--trials", type=int, default=1000)
    parser.add_argument("--k-min", type=int, default=5)
    parser.add_argument("--k-max", type=int, default=9)
    parser.add_argument("--contact-tolerance", type=float, default=1e-7)
    parser.add_argument("--validity-tolerance", type=float, default=1e-7)
    parser.add_argument(
        "--double-contact-probability",
        type=float,
        default=0.0,
        help=(
            "Probability of trying to place a new square tangent to two existing "
            "squares before falling back to a tree edge."
        ),
    )
    parser.add_argument("--double-contact-attempts", type=int, default=30)
    parser.add_argument("--tangential-offset", type=float, default=0.05)
    parser.add_argument(
        "--horizontal-lock-probes",
        action="store_true",
        help=(
            "Generate exact horizontal-lock row probes instead of generic "
            "contact components."
        ),
    )
    parser.add_argument(
        "--mixed-horizontal-lock-probes",
        action="store_true",
        help=(
            "Generate horizontal-lock row probes whose spanning row alternates "
            "axis-parallel and tilted squares."
        ),
    )
    parser.add_argument(
        "--cyclic-horizontal-lock-probes",
        action="store_true",
        help=(
            "Generate probes from a four-square cyclic horizontal-lock "
            "component."
        ),
    )
    parser.add_argument(
        "--branching-horizontal-lock-probes",
        action="store_true",
        help=(
            "Generate probes from a four-square branching horizontal-lock "
            "component."
        ),
    )
    parser.add_argument(
        "--nonlocked-cycle-probes",
        action="store_true",
        help=(
            "Generate probes from a non-horizontally locked unicyclic "
            "contact component."
        ),
    )
    parser.add_argument(
        "--nonlocked-cycle-size",
        type=int,
        default=3,
        help="Number of squares in the initial nonlocked contact cycle.",
    )
    parser.add_argument(
        "--horizontal-lock-row-max",
        type=int,
        default=5,
        help="Maximum initial row length for --horizontal-lock-probes.",
    )
    parser.add_argument(
        "--horizontal-lock-row-length",
        type=int,
        default=0,
        help=(
            "Use a fixed initial row length for --horizontal-lock-probes; "
            "0 chooses one randomly up to --horizontal-lock-row-max."
        ),
    )
    parser.add_argument(
        "--mixed-lock-tilt-min",
        type=float,
        default=0.15,
        help="Minimum tilt angle in radians for mixed horizontal-lock row probes.",
    )
    parser.add_argument(
        "--mixed-lock-tilt-max",
        type=float,
        default=0.75,
        help="Maximum tilt angle in radians for mixed horizontal-lock row probes.",
    )
    parser.add_argument(
        "--mixed-lock-vertical-jitter",
        type=float,
        default=0.03,
        help="Maximum stepwise vertical jitter for mixed horizontal-lock rows.",
    )
    parser.add_argument(
        "--cyclic-lock-vertical-step",
        type=float,
        default=0.6,
        help=(
            "Vertical offset between consecutive contacts in cyclic "
            "horizontal-lock probes; must lie in [0.5, 1)."
        ),
    )
    parser.add_argument(
        "--horizontal-lock-attachment-attempts",
        type=int,
        default=100,
        help="Attempts per random branch attachment for horizontal-lock probes.",
    )
    parser.add_argument(
        "--preserve-lock-row-support",
        action="store_true",
        help=(
            "For horizontal-lock probe modes, reject random attachments whose "
            "center would extend the initial locked row's horizontal support."
        ),
    )
    parser.add_argument("--slack-tolerance", type=float, default=1e-8)
    parser.add_argument("--max-axis-choices", type=int, default=50_000)
    parser.add_argument(
        "--candidate-axis-choice-limit",
        type=int,
        default=-1,
        help=(
            "Maximum active-axis combinations allowed for collecting a "
            "jump-wall candidate before diagnostics; negative uses "
            "--max-axis-choices and 0 means no collection limit."
        ),
    )
    parser.add_argument(
        "--max-obstructions",
        type=int,
        default=3,
        help="Maximum LP obstructions to print in detail; use 0 for summaries only.",
    )
    parser.add_argument(
        "--candidate-limit",
        type=int,
        default=0,
        help=(
            "Stop after this many jump-wall candidates have been diagnosed; "
            "0 means no limit."
        ),
    )
    parser.add_argument("--certificate-limit", type=int, default=1)
    return parser.parse_args()


def main() -> None:
    args = parse_args()
    probe_modes = sum(
        int(enabled)
        for enabled in (
            args.horizontal_lock_probes,
            args.mixed_horizontal_lock_probes,
            args.cyclic_horizontal_lock_probes,
            args.branching_horizontal_lock_probes,
            args.nonlocked_cycle_probes,
        )
    )
    if probe_modes > 1:
        raise SystemExit("Choose at most one targeted probe mode.")
    if args.nonlocked_cycle_probes and args.nonlocked_cycle_size < 3:
        raise SystemExit("--nonlocked-cycle-size must be at least 3.")
    if not (
        0.0 <= args.mixed_lock_tilt_min <= args.mixed_lock_tilt_max <= math.pi / 2.0
    ):
        raise SystemExit("Mixed horizontal-lock tilt bounds must lie in [0, pi/2].")
    if not 0.5 <= args.cyclic_lock_vertical_step < 1.0:
        raise SystemExit("--cyclic-lock-vertical-step must lie in [0.5, 1).")
    rng = random.Random(args.seed)
    summary: Counter[str] = Counter()
    potential_summary: Counter[str] = Counter()
    potential_graph_summary: Counter[str] = Counter()
    potential_choice_summary: Counter[str] = Counter()
    vertical_summary: Counter[str] = Counter()
    affine_summary: Counter[str] = Counter()
    lock_topology_summary: Counter[str] = Counter()
    lock_path_summary: Counter[str] = Counter()
    support_linear_summary: Counter[str] = Counter()
    support_linear_certificate_summary: Counter[str] = Counter()
    contact_brace_summary: Counter[str] = Counter()
    threshold_profile_summary: Counter[str] = Counter()
    grid_capacity_summary: Counter[str] = Counter()
    examples: dict[str, tuple[int, Candidate]] = {}
    potential_examples: dict[str, tuple[int, Candidate, PotentialCycleResult]] = {}
    potential_graph_examples: dict[
        str, tuple[int, Candidate, PotentialGraphShape]
    ] = {}
    potential_choice_examples: dict[
        str, tuple[int, Candidate, PotentialChoiceProfile]
    ] = {}
    vertical_examples: dict[str, tuple[int, Candidate]] = {}
    affine_examples: dict[str, tuple[int, Candidate]] = {}
    lock_topology_examples: dict[str, tuple[int, Candidate, LockTopology]] = {}
    lock_path_examples: dict[str, tuple[int, Candidate, LockPathCoefficient]] = {}
    support_linear_examples: dict[str, tuple[int, Candidate, SupportLinearLock]] = {}
    contact_brace_examples: dict[str, tuple[int, Candidate, ContactBrace]] = {}
    threshold_profile_examples: dict[str, tuple[int, Candidate]] = {}
    grid_capacity_examples: dict[str, tuple[int, Candidate]] = {}
    obstruction_count = 0
    valid_count = 0
    candidate_count = 0

    def reached_obstruction_limit() -> bool:
        return args.max_obstructions > 0 and obstruction_count >= args.max_obstructions

    def reached_candidate_limit() -> bool:
        return args.candidate_limit > 0 and candidate_count >= args.candidate_limit

    candidate_axis_choice_limit = (
        args.max_axis_choices
        if args.candidate_axis_choice_limit < 0
        else args.candidate_axis_choice_limit
    )

    for square_count in range(args.k_min, args.k_max + 1):
        for _ in range(args.trials):
            if args.cyclic_horizontal_lock_probes:
                packing = random_cyclic_horizontal_lock_probe(
                    square_count,
                    rng,
                    args.cyclic_lock_vertical_step,
                    args.tangential_offset,
                    args.validity_tolerance,
                    args.horizontal_lock_attachment_attempts,
                    args.preserve_lock_row_support,
                )
                if packing is None:
                    continue
            elif args.branching_horizontal_lock_probes:
                packing = random_branching_horizontal_lock_probe(
                    square_count,
                    rng,
                    args.tangential_offset,
                    args.validity_tolerance,
                    args.horizontal_lock_attachment_attempts,
                    args.preserve_lock_row_support,
                )
                if packing is None:
                    continue
            elif args.nonlocked_cycle_probes:
                packing = random_nonlocked_cycle_probe(
                    square_count,
                    args.nonlocked_cycle_size,
                    rng,
                    args.tangential_offset,
                    args.validity_tolerance,
                    args.contact_tolerance,
                    args.double_contact_attempts,
                    args.horizontal_lock_attachment_attempts,
                )
                if packing is None:
                    continue
            elif args.mixed_horizontal_lock_probes:
                packing = random_mixed_horizontal_lock_probe(
                    square_count,
                    rng,
                    args.horizontal_lock_row_length or None,
                    args.horizontal_lock_row_max,
                    args.mixed_lock_tilt_min,
                    args.mixed_lock_tilt_max,
                    args.mixed_lock_vertical_jitter,
                    args.tangential_offset,
                    args.validity_tolerance,
                    args.horizontal_lock_attachment_attempts,
                    args.preserve_lock_row_support,
                )
                if packing is None:
                    continue
            elif args.horizontal_lock_probes:
                packing = random_horizontal_lock_probe(
                    square_count,
                    rng,
                    args.horizontal_lock_row_length or None,
                    args.horizontal_lock_row_max,
                    args.tangential_offset,
                    args.validity_tolerance,
                    args.horizontal_lock_attachment_attempts,
                    args.preserve_lock_row_support,
                )
                if packing is None:
                    continue
            elif args.double_contact_probability <= 0.0:
                packing = random_contact_tree(square_count, rng)
                if not is_valid_packing(packing, args.validity_tolerance):
                    continue
            else:
                packing = random_contact_component(
                    square_count,
                    rng,
                    args.double_contact_probability,
                    args.double_contact_attempts,
                    args.tangential_offset,
                    args.validity_tolerance,
                )
                if packing is None:
                    continue
            valid_count += 1
            if (
                args.horizontal_lock_probes
                or args.mixed_horizontal_lock_probes
                or args.cyclic_horizontal_lock_probes
                or args.branching_horizontal_lock_probes
            ):
                candidates = horizontal_lock_candidates(
                    packing, args.contact_tolerance, candidate_axis_choice_limit
                )
            else:
                candidates = jump_wall_candidates(
                    packing, args.contact_tolerance, candidate_axis_choice_limit
                )
            for candidate in candidates:
                candidate_count += 1
                grid_status = grid_capacity_status(square_count, candidate.packing)
                grid_capacity_summary[grid_status] += 1
                grid_capacity_examples.setdefault(
                    grid_status, (square_count, candidate)
                )
                lock_topology = horizontal_lock_topology(
                    candidate.packing,
                    args.contact_tolerance,
                )
                lock_topology_summary[lock_topology.status] += 1
                lock_topology_examples.setdefault(
                    lock_topology.status, (square_count, candidate, lock_topology)
                )
                lock_path = spanning_lock_path_coefficient(
                    candidate.packing,
                    args.contact_tolerance,
                )
                lock_path_summary[lock_path.status] += 1
                lock_path_examples.setdefault(
                    lock_path.status, (square_count, candidate, lock_path)
                )
                support_linear = support_linear_lock_result(
                    candidate.packing,
                    args.contact_tolerance,
                )
                support_linear_summary[support_linear.status] += 1
                if support_linear.certificate_terms:
                    support_linear_certificate_summary[
                        support_linear_certificate_signature(
                            support_linear.certificate_terms
                        )
                    ] += 1
                support_linear_examples.setdefault(
                    support_linear.status,
                    (square_count, candidate, support_linear),
                )
                contact_brace = contact_component_brace(
                    candidate.packing,
                    args.contact_tolerance,
                )
                contact_brace_summary[contact_brace.status] += 1
                contact_brace_examples.setdefault(
                    contact_brace.status, (square_count, candidate, contact_brace)
                )
                potential = potential_cycle_result(
                    candidate.packing,
                    args.contact_tolerance,
                    args.max_axis_choices,
                )
                potential_summary[potential.status] += 1
                potential_examples.setdefault(
                    potential.status, (square_count, candidate, potential)
                )
                potential_shape = potential_graph_shape(
                    candidate.packing,
                    args.contact_tolerance,
                    args.max_axis_choices,
                )
                potential_graph_summary[potential_shape.status] += 1
                potential_graph_examples.setdefault(
                    potential_shape.status,
                    (square_count, candidate, potential_shape),
                )
                potential_profile = potential_choice_profile(
                    candidate.packing,
                    args.contact_tolerance,
                    args.max_axis_choices,
                )
                potential_choice_summary[potential_profile.status] += 1
                potential_choice_examples.setdefault(
                    potential_profile.status,
                    (square_count, candidate, potential_profile),
                )
                vertical = vertical_stretch_result(
                    candidate.packing,
                    args.contact_tolerance,
                    args.slack_tolerance,
                )
                vertical_summary[vertical.status] += 1
                vertical_examples.setdefault(
                    vertical.status, (square_count, candidate)
                )
                affine = affine_squeeze_result(
                    candidate.packing,
                    args.contact_tolerance,
                    args.slack_tolerance,
                    args.max_axis_choices,
                )
                affine_summary[affine.status] += 1
                affine_examples.setdefault(affine.status, (square_count, candidate))
                result = analyze_packing(
                    candidate.packing,
                    args.contact_tolerance,
                    args.slack_tolerance,
                    args.max_axis_choices,
                )
                summary[result.status] += 1
                examples.setdefault(result.status, (square_count, candidate))
                threshold_profile = threshold_corner_profile(
                    grid_status,
                    contact_brace,
                    potential,
                    support_linear,
                    vertical.status,
                    result.status,
                )
                threshold_profile_summary[threshold_profile] += 1
                threshold_profile_examples.setdefault(
                    threshold_profile, (square_count, candidate)
                )
                if result.status != "lp-obstruction" or args.max_obstructions == 0:
                    if reached_candidate_limit():
                        break
                    continue

                obstruction_count += 1
                print(
                    f"obstruction k={square_count} "
                    f"width={candidate.packing.width:.12g} "
                    f"height={candidate.packing.height:.12g} "
                    f"contacts={candidate.contacts} "
                    f"axis_choices={candidate.axis_choices}"
                )
                for index, square in enumerate(candidate.packing.squares):
                    print(
                        f"  square {index}: "
                        f"x={square.x:.12g} y={square.y:.12g} "
                        f"theta={square.theta:.12g}"
                    )
                reports = obstruction_certificate_reports(
                    candidate.packing,
                    args.contact_tolerance,
                    args.max_axis_choices,
                    args.certificate_limit,
                )
                for report in reports:
                    print(
                        f"  certificate residual={report.balance_residual:.3g} "
                        f"pairing={report.bound_pairing:.3g}"
                    )
                    for label, weight in report.active_terms[:20]:
                        print(f"    {weight:9.5f} {label}")
                if reached_obstruction_limit() or reached_candidate_limit():
                    break
            if reached_obstruction_limit() or reached_candidate_limit():
                break
        if reached_obstruction_limit() or reached_candidate_limit():
            break

    print("summary:")
    print(f"  valid_contact_components: {valid_count}")
    print(f"  jump_wall_candidates: {candidate_count}")
    for status, count in sorted(summary.items()):
        print(f"  {status}: {count}")
    for status, count in sorted(potential_summary.items()):
        print(f"  {diagnostic_status('potential-cycle', status)}: {count}")
    for status, count in sorted(potential_graph_summary.items()):
        print(f"  potential-graph-{status}: {count}")
    for status, count in sorted(potential_choice_summary.items()):
        print(f"  potential-choice-{status}: {count}")
    for status, count in sorted(vertical_summary.items()):
        print(f"  {diagnostic_status('vertical-stretch', status)}: {count}")
    for status, count in sorted(affine_summary.items()):
        print(f"  {diagnostic_status('affine', status)}: {count}")
    for status, count in sorted(lock_topology_summary.items()):
        print(f"  lock-topology-{status}: {count}")
    for status, count in sorted(lock_path_summary.items()):
        print(f"  lock-path-{status}: {count}")
    for status, count in sorted(support_linear_summary.items()):
        print(f"  support-linear-lock-{status}: {count}")
    for signature, count in sorted(support_linear_certificate_summary.items()):
        print(f"  support-linear-certificate-profile-{signature}: {count}")
    for status, count in sorted(contact_brace_summary.items()):
        print(f"  contact-brace-{status}: {count}")
    for status, count in sorted(threshold_profile_summary.items()):
        print(f"  threshold-profile-{status}: {count}")
    for status, count in sorted(grid_capacity_summary.items()):
        print(f"  scalar-{status}: {count}")
    for status, (square_count, candidate) in sorted(examples.items()):
        print(
            f"  example {status}: k={square_count} "
            f"width={candidate.packing.width:.6g} "
            f"height={candidate.packing.height:.6g} "
            f"left={candidate.packing.exposed_left} "
            f"right={candidate.packing.exposed_right} "
            f"contacts={candidate.contacts} "
            f"axis_choices={candidate.axis_choices}"
        )
    for status, (
        square_count,
        candidate,
        potential,
    ) in sorted(potential_examples.items()):
        print(
            f"  example {diagnostic_status('potential-cycle', status)}: "
            f"k={square_count} "
            f"width={candidate.packing.width:.6g} "
            f"height={candidate.packing.height:.6g} "
            f"left={candidate.packing.exposed_left} "
            f"right={candidate.packing.exposed_right} "
            f"contacts={candidate.contacts} "
            f"axis_choices={candidate.axis_choices}"
        )
        if potential.axis_choice_labels:
            labels = ", ".join(potential.axis_choice_labels)
            print(f"    potential axis choices: {labels}")
            if potential.positive_cycle:
                cycle = " -> ".join(map(str, potential.positive_cycle))
                print(
                    "    positive potential cycle: "
                    f"{cycle} weight={potential.positive_cycle_weight:.12g}"
                )
            else:
                print("    potential squeeze axis choices have no positive cycle")
    for status, (
        square_count,
        candidate,
        potential_shape,
    ) in sorted(potential_graph_examples.items()):
        print(
            f"  example potential-graph-{status}: "
            f"k={square_count} "
            f"width={candidate.packing.width:.6g} "
            f"height={candidate.packing.height:.6g} "
            f"left={candidate.packing.exposed_left} "
            f"right={candidate.packing.exposed_right} "
            f"contacts={candidate.contacts} "
            f"axis_choices={candidate.axis_choices} "
            f"choices_checked={potential_shape.choices_checked}"
        )
        if potential_shape.axis_choice_labels:
            labels = ", ".join(potential_shape.axis_choice_labels)
            print(f"    potential graph axis choices: {labels}")
    for status, (
        square_count,
        candidate,
        potential_profile,
    ) in sorted(potential_choice_examples.items()):
        print(
            f"  example potential-choice-{status}: "
            f"k={square_count} "
            f"width={candidate.packing.width:.6g} "
            f"height={candidate.packing.height:.6g} "
            f"left={candidate.packing.exposed_left} "
            f"right={candidate.packing.exposed_right} "
            f"contacts={candidate.contacts} "
            f"axis_choices={candidate.axis_choices} "
            f"choices_checked={potential_profile.choices_checked} "
            f"acyclic={potential_profile.acyclic_choices} "
            "nonpositive_cycles="
            f"{potential_profile.nonpositive_cycle_choices} "
            f"positive_cycles={potential_profile.positive_cycle_choices}"
        )
        if potential_profile.first_acyclic_labels:
            labels = ", ".join(potential_profile.first_acyclic_labels)
            print(f"    first acyclic axis choices: {labels}")
        if potential_profile.first_nonpositive_cycle_labels:
            labels = ", ".join(
                potential_profile.first_nonpositive_cycle_labels
            )
            print(f"    first nonpositive-cycle axis choices: {labels}")
        if potential_profile.first_positive_cycle_labels:
            labels = ", ".join(potential_profile.first_positive_cycle_labels)
            print(f"    first positive-cycle axis choices: {labels}")
    for status, (square_count, candidate) in sorted(vertical_examples.items()):
        print(
            f"  example {diagnostic_status('vertical-stretch', status)}: "
            f"k={square_count} "
            f"width={candidate.packing.width:.6g} "
            f"height={candidate.packing.height:.6g} "
            f"left={candidate.packing.exposed_left} "
            f"right={candidate.packing.exposed_right} "
            f"contacts={candidate.contacts} "
            f"axis_choices={candidate.axis_choices}"
        )
    for status, (square_count, candidate) in sorted(affine_examples.items()):
        print(
            f"  example {diagnostic_status('affine', status)}: "
            f"k={square_count} "
            f"width={candidate.packing.width:.6g} "
            f"height={candidate.packing.height:.6g} "
            f"left={candidate.packing.exposed_left} "
            f"right={candidate.packing.exposed_right} "
            f"contacts={candidate.contacts} "
            f"axis_choices={candidate.axis_choices}"
        )
    for status, (
        square_count,
        candidate,
        lock_topology,
    ) in sorted(lock_topology_examples.items()):
        print(
            f"  example lock-topology-{status}: "
            f"k={square_count} "
            f"width={candidate.packing.width:.6g} "
            f"height={candidate.packing.height:.6g} "
            f"left={candidate.packing.exposed_left} "
            f"right={candidate.packing.exposed_right} "
            f"contacts={candidate.contacts} "
            f"axis_choices={candidate.axis_choices} "
            f"locked_contacts={lock_topology.locked_contacts} "
            f"spanning_components={lock_topology.spanning_components} "
            f"spanning_sizes={lock_topology.spanning_sizes} "
            f"spanning_edges={lock_topology.spanning_edges} "
            f"spanning_tilted_squares={lock_topology.spanning_tilted_squares}"
        )
    for status, (
        square_count,
        candidate,
        lock_path,
    ) in sorted(lock_path_examples.items()):
        print(
            f"  example lock-path-{status}: "
            f"k={square_count} "
            f"width={candidate.packing.width:.6g} "
            f"height={candidate.packing.height:.6g} "
            f"left={candidate.packing.exposed_left} "
            f"right={candidate.packing.exposed_right} "
            f"contacts={candidate.contacts} "
            f"axis_choices={candidate.axis_choices} "
            f"path={lock_path.path} "
            f"coefficients={lock_path.coefficients} "
            f"support_radii={tuple(round(value, 6) for value in lock_path.support_radii)}"
        )
    for status, (
        square_count,
        candidate,
        support_linear,
    ) in sorted(support_linear_examples.items()):
        certificate_details = ""
        if support_linear.certificate_bound_pairing is not None:
            rounded_terms = tuple(
                (label, round(weight, 6))
                for label, weight in support_linear.certificate_terms[:8]
            )
            certificate_details = (
                f" certificate_bound_pairing="
                f"{support_linear.certificate_bound_pairing:.6g}"
                f" certificate_residual="
                f"{support_linear.certificate_balance_residual:.3g}"
                f" certificate_terms={rounded_terms}"
            )
        print(
            f"  example support-linear-lock-{status}: "
            f"k={square_count} "
            f"width={candidate.packing.width:.6g} "
            f"height={candidate.packing.height:.6g} "
            f"left={candidate.packing.exposed_left} "
            f"right={candidate.packing.exposed_right} "
            f"contacts={candidate.contacts} "
            f"axis_choices={candidate.axis_choices} "
            f"vertices={support_linear.vertices} "
            f"locked_edges={support_linear.locked_edges} "
            f"support_radii={tuple(round(value, 6) for value in support_linear.support_radii)}"
            f"{certificate_details}"
        )
    for status, (
        square_count,
        candidate,
        contact_brace,
    ) in sorted(contact_brace_examples.items()):
        print(
            f"  example contact-brace-{status}: "
            f"k={square_count} "
            f"width={candidate.packing.width:.6g} "
            f"height={candidate.packing.height:.6g} "
            f"left={candidate.packing.exposed_left} "
            f"right={candidate.packing.exposed_right} "
            f"bottom={candidate.packing.exposed_bottom} "
            f"top={candidate.packing.exposed_top} "
            f"horizontal_components={contact_brace.horizontal_components} "
            f"vertical_components={contact_brace.vertical_components} "
            f"two_direction_components={contact_brace.two_direction_components}"
        )
    for status, (square_count, candidate) in sorted(threshold_profile_examples.items()):
        print(
            f"  example threshold-profile-{status}: "
            f"k={square_count} "
            f"width={candidate.packing.width:.6g} "
            f"height={candidate.packing.height:.6g} "
            f"left={candidate.packing.exposed_left} "
            f"right={candidate.packing.exposed_right} "
            f"bottom={candidate.packing.exposed_bottom} "
            f"top={candidate.packing.exposed_top} "
            f"contacts={candidate.contacts} "
            f"axis_choices={candidate.axis_choices}"
        )
    for status, (square_count, candidate) in sorted(grid_capacity_examples.items()):
        capacity = (math.floor(candidate.packing.width) + 1) * (
            math.floor(candidate.packing.height) + 1
        )
        print(
            f"  example scalar-{status}: "
            f"k={square_count} "
            f"width={candidate.packing.width:.6g} "
            f"height={candidate.packing.height:.6g} "
            f"floor_capacity={capacity} "
            f"left={candidate.packing.exposed_left} "
            f"right={candidate.packing.exposed_right} "
            f"contacts={candidate.contacts} "
            f"axis_choices={candidate.axis_choices}"
        )


if __name__ == "__main__":
    main()
