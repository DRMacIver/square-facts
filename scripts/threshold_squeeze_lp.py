#!/usr/bin/env python3
"""Linear-programming checks for threshold-squeeze tests.

This is a diagnostic tool for Chapter ``threshold_continuity``.  It checks the
finite LP obstruction from Proposition ``rotating-squeeze-linear-program`` for
one saved ``N_max`` witness, or for a directory of witnesses.  It can also
report the fixed-orientation affine and vertical-stretch squeeze tests, and the
horizontal-lock potential-cycle diagnostic.  It does not import bounds, update
atlas CSV files, or participate in atlas closure.
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
from collections import Counter
from collections.abc import Iterable, Sequence
from dataclasses import dataclass
from pathlib import Path

import numpy as np
from scipy.optimize import linprog


ZERO_TOLERANCE = 1e-9


@dataclass(frozen=True)
class Square:
    x: float
    y: float
    theta: float

    @property
    def point(self) -> np.ndarray:
        return np.array([self.x, self.y], dtype=float)

    @property
    def axes(self) -> tuple[np.ndarray, np.ndarray]:
        c = math.cos(self.theta)
        s = math.sin(self.theta)
        return (
            np.array([c, s], dtype=float),
            np.array([-s, c], dtype=float),
        )


@dataclass(frozen=True)
class Packing:
    width: float
    height: float
    squares: tuple[Square, ...]
    path: Path | None = None

    @property
    def horizontal_span(self) -> float:
        xs = [square.x for square in self.squares]
        return max(xs) - min(xs)

    @property
    def vertical_span(self) -> float:
        ys = [square.y for square in self.squares]
        return max(ys) - min(ys)

    @property
    def exposed_left(self) -> list[int]:
        min_x = min(square.x for square in self.squares)
        return [
            index
            for index, square in enumerate(self.squares)
            if abs(square.x - min_x) <= ZERO_TOLERANCE
        ]

    @property
    def exposed_right(self) -> list[int]:
        max_x = max(square.x for square in self.squares)
        return [
            index
            for index, square in enumerate(self.squares)
            if abs(square.x - max_x) <= ZERO_TOLERANCE
        ]

    @property
    def exposed_bottom(self) -> list[int]:
        min_y = min(square.y for square in self.squares)
        return [
            index
            for index, square in enumerate(self.squares)
            if abs(square.y - min_y) <= ZERO_TOLERANCE
        ]

    @property
    def exposed_top(self) -> list[int]:
        max_y = max(square.y for square in self.squares)
        return [
            index
            for index, square in enumerate(self.squares)
            if abs(square.y - max_y) <= ZERO_TOLERANCE
        ]


@dataclass(frozen=True)
class AxisChoice:
    pair: tuple[int, int]
    transported_square: int
    axis_index: int
    direction: np.ndarray
    margin: float

    @property
    def label(self) -> str:
        i, j = self.pair
        axis = "u" if self.axis_index == 0 else "v"
        return f"{i}-{j}:{self.transported_square}{axis}"


@dataclass(frozen=True)
class SqueezeResult:
    status: str
    contacts: int
    choices_checked: int
    path: Path | None = None


@dataclass(frozen=True)
class PotentialCycleResult:
    status: str
    locked_contacts: int
    nonlocked_contacts: int
    choices_checked: int
    axis_choice_labels: tuple[str, ...] = ()
    positive_cycle: tuple[int, ...] = ()
    positive_cycle_weight: float | None = None


@dataclass(frozen=True)
class VerticalStretchResult:
    status: str
    contacts: int
    failing_contacts: int


@dataclass(frozen=True)
class AffineResult:
    status: str
    contacts: int
    choices_checked: int


@dataclass(frozen=True)
class CertificateReport:
    choices: tuple[AxisChoice, ...]
    system: LinearSystem
    certificate: np.ndarray

    @property
    def active_terms(self) -> list[tuple[str, float]]:
        terms = [
            (label, float(weight))
            for label, weight in zip(self.system.labels, self.certificate, strict=True)
            if abs(weight) > 1e-8
        ]
        return sorted(terms, key=lambda term: (-abs(term[1]), term[0]))

    @property
    def balance_residual(self) -> float:
        if not self.system.rows:
            return 0.0
        return float(np.max(np.abs(self.certificate @ np.array(self.system.rows))))

    @property
    def bound_pairing(self) -> float:
        return float(self.certificate @ np.array(self.system.bounds))


class LinearSystem:
    def __init__(self, variable_count: int) -> None:
        self.variable_count = variable_count
        self.rows: list[np.ndarray] = []
        self.bounds: list[float] = []
        self.labels: list[str] = []
        self.variable_bounds: list[tuple[float | None, float | None]] = [
            (None, None)
        ] * variable_count

    def add_variable(self, lower: float | None = None) -> int:
        index = self.variable_count
        self.variable_count += 1
        self.variable_bounds.append((lower, None))
        for row in self.rows:
            row.resize(self.variable_count, refcheck=False)
        return index

    def add_le(self, coefficients: np.ndarray, bound: float, label: str = "") -> None:
        if coefficients.shape != (self.variable_count,):
            raise ValueError("coefficient vector has the wrong size")
        self.rows.append(coefficients.copy())
        self.bounds.append(bound)
        self.labels.append(label)

    def feasible(self) -> bool:
        objective = np.zeros(self.variable_count)
        result = linprog(
            objective,
            A_ub=np.array(self.rows) if self.rows else None,
            b_ub=np.array(self.bounds) if self.bounds else None,
            bounds=self.variable_bounds,
            method="highs",
        )
        return bool(result.success)

    def farkas_certificate(self) -> np.ndarray | None:
        """Return multipliers certifying infeasibility, if one is found.

        The stored system is ``A x <= b``.  A Farkas certificate is a vector
        ``lambda >= 0`` with ``lambda^T A = 0`` and ``lambda^T b < 0``.  We
        normalize the last inequality to ``lambda^T b <= -1``.
        """

        if not self.rows:
            return None
        rows = np.array(self.rows)
        bounds = np.array(self.bounds)
        objective = np.zeros(len(self.rows))
        result = linprog(
            objective,
            A_ub=np.array([bounds]),
            b_ub=np.array([-1.0]),
            A_eq=rows.T,
            b_eq=np.zeros(self.variable_count),
            bounds=[(0.0, None)] * len(self.rows),
            method="highs",
        )
        if not result.success:
            return None
        return np.array(result.x, dtype=float)


def load_packing(path: Path) -> Packing:
    with path.open() as file:
        raw = json.load(file)
    squares = tuple(
        Square(float(square["x"]), float(square["y"]), float(square["theta"]))
        for square in raw["squares"]
    )
    return Packing(float(raw["a"]), float(raw["b"]), squares, path)


def support_radius(square: Square, direction: np.ndarray) -> float:
    u, v = square.axes
    return 0.5 * (abs(float(u @ direction)) + abs(float(v @ direction)))


def oriented_axis_margin(
    packing: Packing, i: int, j: int, transported_square: int, axis_index: int
) -> AxisChoice:
    square = packing.squares[transported_square]
    direction = square.axes[axis_index].copy()
    delta = packing.squares[j].point - packing.squares[i].point
    if float(delta @ direction) < 0:
        direction = -direction
    margin = (
        float(delta @ direction)
        - support_radius(packing.squares[i], direction)
        - support_radius(packing.squares[j], direction)
    )
    return AxisChoice((i, j), transported_square, axis_index, direction, margin)


def pair_axis_choices(packing: Packing, i: int, j: int) -> list[AxisChoice]:
    return [
        oriented_axis_margin(packing, i, j, transported_square, axis_index)
        for transported_square in (i, j)
        for axis_index in (0, 1)
    ]


def active_contact_choices(
    packing: Packing, i: int, j: int, contact_tolerance: float
) -> list[AxisChoice]:
    choices = pair_axis_choices(packing, i, j)
    best_margin = max(choice.margin for choice in choices)
    if best_margin > contact_tolerance:
        return []
    return [
        choice
        for choice in choices
        if choice.margin >= best_margin - contact_tolerance
    ]


def contact_choice_lists(
    packing: Packing, contact_tolerance: float
) -> list[list[AxisChoice]]:
    contacts: list[list[AxisChoice]] = []
    for i, j in itertools.combinations(range(len(packing.squares)), 2):
        choices = active_contact_choices(packing, i, j, contact_tolerance)
        if choices:
            contacts.append(choices)
    return contacts


def has_positive_cycle(
    vertex_count: int, edges: Sequence[tuple[int, int, float]], tolerance: float
) -> bool:
    return find_positive_cycle(vertex_count, edges, tolerance) is not None


def find_positive_cycle(
    vertex_count: int, edges: Sequence[tuple[int, int, float]], tolerance: float
) -> tuple[tuple[int, ...], float] | None:
    distance = [0.0] * vertex_count
    predecessor: list[tuple[int, int] | None] = [None] * vertex_count
    updated_vertex: int | None = None
    for _ in range(vertex_count):
        updated_vertex = None
        for edge_index, (source, target, weight) in enumerate(edges):
            candidate = distance[source] + weight
            if candidate > distance[target] + tolerance:
                distance[target] = candidate
                predecessor[target] = (source, edge_index)
                updated_vertex = target
        if updated_vertex is None:
            return None

    cycle_vertex = updated_vertex
    for _ in range(vertex_count):
        previous = predecessor[cycle_vertex]
        if previous is None:
            return None
        cycle_vertex = previous[0]

    edge_indices_reversed: list[int] = []
    current = cycle_vertex
    for _ in range(vertex_count + 1):
        previous = predecessor[current]
        if previous is None:
            return None
        source, edge_index = previous
        edge_indices_reversed.append(edge_index)
        current = source
        if current == cycle_vertex:
            break
    else:
        return None

    edge_indices = tuple(reversed(edge_indices_reversed))
    if not edge_indices:
        return None
    vertices = [edges[edge_indices[0]][0]]
    total_weight = 0.0
    for edge_index in edge_indices:
        source, target, weight = edges[edge_index]
        if vertices[-1] != source:
            return None
        vertices.append(target)
        total_weight += weight
    if vertices[0] != vertices[-1]:
        return None
    return tuple(vertices), total_weight


def potential_cycle_result(
    packing: Packing,
    contact_tolerance: float,
    max_axis_choices: int,
    axis_tolerance: float = 1e-9,
    cycle_tolerance: float = 1e-9,
) -> PotentialCycleResult:
    contact_lists = contact_choice_lists(packing, contact_tolerance)
    if not contact_lists:
        return PotentialCycleResult("no-near-contacts", 0, 0, 0)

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

    locked_contacts = 0
    nonlocked_contacts: list[list[AxisChoice]] = []
    for choices in contact_lists:
        i, j = choices[0].pair
        if all(abs(choice.direction[1]) <= axis_tolerance for choice in choices):
            locked_contacts += 1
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
        return PotentialCycleResult(
            "horizontal-lock-span", locked_contacts, len(nonlocked_contacts), 0
        )

    root_touches_left = {find(index) for index in packing.exposed_left}
    root_touches_right = {find(index) for index in packing.exposed_right}
    horizontal_velocity = [0.0] * square_count
    for index in range(square_count):
        root = find(index)
        if root in root_touches_left:
            horizontal_velocity[index] = 1.0
        elif root in root_touches_right:
            horizontal_velocity[index] = -1.0

    if not nonlocked_contacts:
        return PotentialCycleResult(
            "squeezable", locked_contacts, len(nonlocked_contacts), 0
        )

    choice_count = math.prod(len(choices) for choices in nonlocked_contacts)
    if choice_count > max_axis_choices:
        return PotentialCycleResult(
            "too-many-potential-axis-choices",
            locked_contacts,
            len(nonlocked_contacts),
            0,
        )

    checked = 0
    first_positive_labels: tuple[str, ...] = ()
    first_positive_cycle: tuple[int, ...] = ()
    first_positive_weight: float | None = None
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
        positive_cycle = find_positive_cycle(square_count, edges, cycle_tolerance)
        if positive_cycle is None:
            return PotentialCycleResult(
                "squeezable",
                locked_contacts,
                len(nonlocked_contacts),
                checked,
                tuple(choice.label for choice in choices),
            )
        if not first_positive_labels:
            first_positive_labels = tuple(choice.label for choice in choices)
            first_positive_cycle, first_positive_weight = positive_cycle

    return PotentialCycleResult(
        "positive-cycle-obstruction",
        locked_contacts,
        len(nonlocked_contacts),
        checked,
        first_positive_labels,
        first_positive_cycle,
        first_positive_weight,
    )


def vertical_stretch_result(
    packing: Packing,
    contact_tolerance: float,
    slack_tolerance: float,
    axis_tolerance: float = 1e-9,
) -> VerticalStretchResult:
    if packing.horizontal_span < packing.width - slack_tolerance:
        return VerticalStretchResult("slack-width", 0, 0)

    contact_lists = contact_choice_lists(packing, contact_tolerance)
    if not contact_lists:
        return VerticalStretchResult("no-near-contacts", 0, 0)

    failing_contacts = 0
    for choices in contact_lists:
        i, j = choices[0].pair
        dy = packing.squares[j].y - packing.squares[i].y
        if not any(
            dy * float(choice.direction[1]) > axis_tolerance for choice in choices
        ):
            failing_contacts += 1

    if failing_contacts == 0:
        status = "vertical-stretch-squeezable"
    else:
        status = "non-rising-contact"
    return VerticalStretchResult(status, len(contact_lists), failing_contacts)


def affine_choice_feasible(
    packing: Packing,
    choices: Sequence[AxisChoice],
    exposure_tolerance: float,
) -> bool:
    # Variables are alpha, beta, gamma.  Here gamma is the exposed-span
    # contraction margin, so a positive optimum gives the strict exposed
    # inequality in the affine-squeezing proposition.
    rows: list[list[float]] = []
    bounds: list[float] = []

    for left in packing.exposed_left:
        left_square = packing.squares[left]
        for right in packing.exposed_right:
            if left == right:
                continue
            right_square = packing.squares[right]
            rows.append([0.0, right_square.y - left_square.y, 1.0])
            bounds.append(right_square.x - left_square.x)

    for choice in choices:
        i, j = choice.pair
        delta = packing.squares[j].point - packing.squares[i].point
        dx = float(delta[0])
        dy = float(delta[1])
        nx = float(choice.direction[0])
        ny = float(choice.direction[1])
        rows.append([-dy * ny, -dy * nx, 0.0])
        bounds.append(-dx * nx)

    result = linprog(
        np.array([0.0, 0.0, -1.0]),
        A_ub=np.array(rows) if rows else None,
        b_ub=np.array(bounds) if bounds else None,
        bounds=[(0.0, None), (None, None), (0.0, None)],
        method="highs",
    )
    if result.status == 3:
        return True
    if not result.success:
        return False
    return bool(result.x[2] > exposure_tolerance)


def affine_squeeze_result(
    packing: Packing,
    contact_tolerance: float,
    slack_tolerance: float,
    max_axis_choices: int,
    axis_tolerance: float = 1e-9,
    exposure_tolerance: float = 1e-9,
    try_all_active: bool = True,
) -> AffineResult:
    if packing.horizontal_span < packing.width - slack_tolerance:
        return AffineResult("slack-width", 0, 0)

    contact_lists = contact_choice_lists(packing, contact_tolerance)
    if not contact_lists:
        return AffineResult("no-near-contacts", 0, 0)

    vertical_stretch_contacts = 0
    for choices in contact_lists:
        i, j = choices[0].pair
        dy = packing.squares[j].y - packing.squares[i].y
        if any(
            dy * float(choice.direction[1]) > axis_tolerance for choice in choices
        ):
            vertical_stretch_contacts += 1
    if vertical_stretch_contacts == len(contact_lists):
        return AffineResult(
            "affine-vertical-stretch-squeezable", len(contact_lists), 0
        )

    if try_all_active:
        all_choices = [choice for choices in contact_lists for choice in choices]
        if affine_choice_feasible(packing, all_choices, exposure_tolerance):
            return AffineResult(
                "affine-all-active-squeezable", len(contact_lists), 0
            )

    choice_count = math.prod(len(choices) for choices in contact_lists)
    if choice_count > max_axis_choices:
        return AffineResult("too-many-affine-axis-choices", len(contact_lists), 0)

    checked = 0
    for choices in itertools.product(*contact_lists):
        checked += 1
        if affine_choice_feasible(packing, choices, exposure_tolerance):
            return AffineResult("affine-squeezable", len(contact_lists), checked)
    return AffineResult("affine-obstruction", len(contact_lists), checked)


def vx(index: int) -> int:
    return 3 * index


def vy(index: int) -> int:
    return 3 * index + 1


def omega(index: int) -> int:
    return 3 * index + 2


def vector_coeff(index: int, direction: np.ndarray, square_count: int) -> np.ndarray:
    coefficients = np.zeros(3 * square_count)
    coefficients[vx(index)] = direction[0]
    coefficients[vy(index)] = direction[1]
    return coefficients


def angular_coeff(index: int, coefficient: float, square_count: int) -> np.ndarray:
    coefficients = np.zeros(3 * square_count)
    coefficients[omega(index)] = coefficient
    return coefficients


def j_turn(vector: np.ndarray) -> np.ndarray:
    return np.array([-vector[1], vector[0]], dtype=float)


def zeta_coefficients(
    square_count: int,
    square_index: int,
    transported_square: int,
    side_axis: np.ndarray,
    direction: np.ndarray,
) -> np.ndarray:
    coefficients = np.zeros(3 * square_count)
    coefficients[omega(square_index)] += float(j_turn(side_axis) @ direction)
    coefficients[omega(transported_square)] += float(side_axis @ j_turn(direction))
    return coefficients


def rho_coefficients(
    system: LinearSystem,
    z_value: float,
    zeta: np.ndarray,
    label: str,
) -> np.ndarray:
    coefficients = np.zeros(system.variable_count)
    coefficients[: zeta.shape[0]] = zeta
    if abs(z_value) > ZERO_TOLERANCE:
        return math.copysign(1.0, z_value) * coefficients

    aux = system.add_variable(lower=0.0)
    padded_zeta = np.zeros(system.variable_count)
    padded_zeta[: zeta.shape[0]] = zeta

    positive = padded_zeta.copy()
    positive[aux] = -1.0
    system.add_le(positive, 0.0, f"abs:{label}:t>=zeta")

    negative = -padded_zeta
    negative[aux] = -1.0
    system.add_le(negative, 0.0, f"abs:{label}:t>=-zeta")

    absolute_value = np.zeros(system.variable_count)
    absolute_value[aux] = 1.0
    return absolute_value


def support_derivative_coefficients(
    system: LinearSystem,
    packing: Packing,
    square_index: int,
    transported_square: int,
    direction: np.ndarray,
    label: str,
) -> np.ndarray:
    result = np.zeros(system.variable_count)
    for side_label, side_axis in zip(
        ("u", "v"), packing.squares[square_index].axes, strict=True
    ):
        z_value = float(side_axis @ direction)
        zeta = zeta_coefficients(
            len(packing.squares),
            square_index,
            transported_square,
            side_axis,
            direction,
        )
        rho = rho_coefficients(
            system, z_value, zeta, f"{label}:square{square_index}{side_label}"
        )
        if rho.shape[0] < system.variable_count:
            rho = np.pad(rho, (0, system.variable_count - rho.shape[0]))
        if result.shape[0] < system.variable_count:
            result = np.pad(result, (0, system.variable_count - result.shape[0]))
        result += 0.5 * rho
    return result


def add_rotating_margin_constraint(
    system: LinearSystem, packing: Packing, choice: AxisChoice
) -> None:
    i, j = choice.pair
    square_count = len(packing.squares)
    direction = choice.direction
    transported_square = choice.transported_square
    delta = packing.squares[j].point - packing.squares[i].point

    margin = (
        vector_coeff(j, direction, square_count)
        - vector_coeff(i, direction, square_count)
        + angular_coeff(
            transported_square, float(delta @ j_turn(direction)), square_count
        )
    )
    if margin.shape[0] < system.variable_count:
        margin = np.pad(margin, (0, system.variable_count - margin.shape[0]))

    for square_index in (i, j):
        derivative = support_derivative_coefficients(
            system, packing, square_index, transported_square, direction, choice.label
        )
        if margin.shape[0] < system.variable_count:
            margin = np.pad(margin, (0, system.variable_count - margin.shape[0]))
        margin -= derivative

    system.add_le(-margin, -1.0, f"open:{choice.label}")


def linear_rotating_choice_system(
    packing: Packing, choices: Sequence[AxisChoice]
) -> LinearSystem:
    square_count = len(packing.squares)
    system = LinearSystem(3 * square_count)

    for left in packing.exposed_left:
        for right in packing.exposed_right:
            if left == right:
                continue
            row = np.zeros(system.variable_count)
            row[vx(right)] = 1.0
            row[vx(left)] = -1.0
            system.add_le(row, -1.0, f"span:{left}>{right}")

    for choice in choices:
        add_rotating_margin_constraint(system, packing, choice)

    return system


def linear_rotating_choice_feasible(
    packing: Packing, choices: Sequence[AxisChoice]
) -> bool:
    system = linear_rotating_choice_system(packing, choices)
    return system.feasible()


def linear_rotating_choice_certificate(
    packing: Packing, choices: Sequence[AxisChoice]
) -> np.ndarray | None:
    system = linear_rotating_choice_system(packing, choices)
    if system.feasible():
        return None
    return system.farkas_certificate()


def has_linear_rotating_squeeze(
    packing: Packing,
    contact_tolerance: float,
    max_axis_choices: int,
    try_all_active: bool = True,
) -> tuple[str, int, int]:
    contact_lists = contact_choice_lists(packing, contact_tolerance)
    if not contact_lists:
        return ("no-near-contacts", 0, 0)

    if try_all_active:
        all_choices = [choice for choices in contact_lists for choice in choices]
        if linear_rotating_choice_feasible(packing, all_choices):
            return ("rotating-all-active-squeezable", len(contact_lists), 0)

    choice_count = math.prod(len(choices) for choices in contact_lists)
    if choice_count > max_axis_choices:
        return ("too-many-axis-choices", len(contact_lists), 0)

    checked = 0
    for choices in itertools.product(*contact_lists):
        checked += 1
        if linear_rotating_choice_feasible(packing, choices):
            return ("rotating-squeezable", len(contact_lists), checked)
    return ("lp-obstruction", len(contact_lists), checked)


def obstruction_certificate_reports(
    packing: Packing,
    contact_tolerance: float,
    max_axis_choices: int,
    limit: int,
) -> list[CertificateReport]:
    contact_lists = contact_choice_lists(packing, contact_tolerance)
    if not contact_lists:
        return []

    choice_count = math.prod(len(choices) for choices in contact_lists)
    if choice_count > max_axis_choices:
        return []

    reports: list[CertificateReport] = []
    for choices in itertools.product(*contact_lists):
        system = linear_rotating_choice_system(packing, choices)
        if system.feasible():
            return []
        certificate = system.farkas_certificate()
        if certificate is None:
            continue
        reports.append(CertificateReport(tuple(choices), system, certificate))
        if len(reports) >= limit:
            break
    return reports


def analyze_packing(
    packing: Packing,
    contact_tolerance: float,
    slack_tolerance: float,
    max_axis_choices: int,
    try_all_active: bool = True,
) -> SqueezeResult:
    if packing.horizontal_span < packing.width - slack_tolerance:
        return SqueezeResult("slack-width", 0, 0, packing.path)

    status, contacts, checked = has_linear_rotating_squeeze(
        packing, contact_tolerance, max_axis_choices, try_all_active
    )
    return SqueezeResult(status, contacts, checked, packing.path)


def input_paths(paths: Iterable[Path]) -> list[Path]:
    result: list[Path] = []
    for path in paths:
        if path.is_dir():
            result.extend(sorted(path.glob("*.json")))
        else:
            result.append(path)
    return result


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "paths",
        nargs="+",
        type=Path,
        help="Witness JSON files or directories of witness JSON files.",
    )
    parser.add_argument(
        "--contact-tolerance",
        type=float,
        default=2e-3,
        help="Treat pairs with best separating margin at most this value as contacts.",
    )
    parser.add_argument(
        "--slack-tolerance",
        type=float,
        default=2e-4,
        help="Treat a packing as trivially squeezable if its span misses the recorded width by this much.",
    )
    parser.add_argument(
        "--max-axis-choices",
        type=int,
        default=10000,
        help="Maximum number of transported-axis combinations to enumerate for one witness.",
    )
    parser.add_argument(
        "--summary-only",
        action="store_true",
        help="Only print the final status counts.",
    )
    parser.add_argument(
        "--no-all-active",
        action="store_true",
        help="Skip the sufficient check that opens every near-active axis at once.",
    )
    parser.add_argument(
        "--show-certificates",
        action="store_true",
        help="For lp-obstruction witnesses, print numerical Farkas certificate terms.",
    )
    parser.add_argument(
        "--show-potential-cycle",
        action="store_true",
        help="Also print the horizontal-lock potential-cycle diagnostic status.",
    )
    parser.add_argument(
        "--show-potential-cycle-details",
        action="store_true",
        help=(
            "With the potential-cycle diagnostic, print one concrete "
            "transported-axis choice and positive directed cycle when available."
        ),
    )
    parser.add_argument(
        "--show-vertical-stretch",
        action="store_true",
        help="Also print the fixed-orientation vertical-stretch diagnostic status.",
    )
    parser.add_argument(
        "--show-affine",
        action="store_true",
        help="Also print the fixed-orientation affine-squeeze diagnostic status.",
    )
    parser.add_argument(
        "--certificate-limit",
        type=int,
        default=1,
        help="Maximum number of fixed-axis obstruction certificates to print per witness.",
    )
    parser.add_argument(
        "--certificate-term-limit",
        type=int,
        default=12,
        help="Maximum number of nonzero certificate terms to print for each certificate.",
    )
    return parser.parse_args()


def main() -> None:
    args = parse_args()
    results: list[SqueezeResult] = []
    potential_results: list[PotentialCycleResult] = []
    vertical_results: list[VerticalStretchResult] = []
    affine_results: list[AffineResult] = []
    for path in input_paths(args.paths):
        packing = load_packing(path)
        result = analyze_packing(
            packing,
            contact_tolerance=args.contact_tolerance,
            slack_tolerance=args.slack_tolerance,
            max_axis_choices=args.max_axis_choices,
            try_all_active=not args.no_all_active,
        )
        results.append(result)
        potential = None
        if args.show_potential_cycle or args.show_potential_cycle_details:
            potential = potential_cycle_result(
                packing,
                contact_tolerance=args.contact_tolerance,
                max_axis_choices=args.max_axis_choices,
            )
            potential_results.append(potential)
        vertical = None
        if args.show_vertical_stretch:
            vertical = vertical_stretch_result(
                packing,
                contact_tolerance=args.contact_tolerance,
                slack_tolerance=args.slack_tolerance,
            )
            vertical_results.append(vertical)
        affine = None
        if args.show_affine:
            affine = affine_squeeze_result(
                packing,
                contact_tolerance=args.contact_tolerance,
                slack_tolerance=args.slack_tolerance,
                max_axis_choices=args.max_axis_choices,
                try_all_active=not args.no_all_active,
            )
            affine_results.append(affine)
        if not args.summary_only:
            potential_suffix = ""
            if potential is not None:
                potential_suffix = (
                    f" potential_cycle={potential.status}"
                    f" potential_choices_checked={potential.choices_checked}"
                )
            vertical_suffix = ""
            if vertical is not None:
                vertical_suffix = (
                    f" vertical_stretch={vertical.status}"
                    f" vertical_failing_contacts={vertical.failing_contacts}"
                )
            affine_suffix = ""
            if affine is not None:
                affine_suffix = (
                    f" affine={affine.status}"
                    f" affine_choices_checked={affine.choices_checked}"
                )
            print(
                f"{path}: {result.status} "
                f"contacts={result.contacts} choices_checked={result.choices_checked}"
                f"{potential_suffix}{vertical_suffix}{affine_suffix}"
            )
            if (
                args.show_potential_cycle_details
                and potential is not None
                and potential.axis_choice_labels
            ):
                labels = ", ".join(potential.axis_choice_labels)
                print(f"  potential axis choices: {labels}")
                if potential.positive_cycle:
                    cycle = " -> ".join(map(str, potential.positive_cycle))
                    print(
                        "  positive potential cycle: "
                        f"{cycle} weight={potential.positive_cycle_weight:.12g}"
                    )
                else:
                    print("  potential squeeze axis choices have no positive cycle")
        if args.show_certificates and result.status == "lp-obstruction":
            reports = obstruction_certificate_reports(
                packing,
                contact_tolerance=args.contact_tolerance,
                max_axis_choices=args.max_axis_choices,
                limit=args.certificate_limit,
            )
            for index, report in enumerate(reports, start=1):
                labels = ", ".join(choice.label for choice in report.choices)
                print(f"  certificate {index}: choices={labels}")
                print(
                    f"    residual={report.balance_residual:.3g} "
                    f"bound_pairing={report.bound_pairing:.12g}"
                )
                for label, weight in report.active_terms[
                    : args.certificate_term_limit
                ]:
                    print(f"    {weight:.12g}  {label}")

    counts = Counter(result.status for result in results)
    print("summary:")
    for status, count in sorted(counts.items()):
        print(f"  {status}: {count}")
    if potential_results:
        potential_counts = Counter(result.status for result in potential_results)
        print("potential-cycle summary:")
        for status, count in sorted(potential_counts.items()):
            print(f"  {status}: {count}")
    if vertical_results:
        vertical_counts = Counter(result.status for result in vertical_results)
        print("vertical-stretch summary:")
        for status, count in sorted(vertical_counts.items()):
            print(f"  {status}: {count}")
    if affine_results:
        affine_counts = Counter(result.status for result in affine_results)
        print("affine summary:")
        for status, count in sorted(affine_counts.items()):
            print(f"  {status}: {count}")


if __name__ == "__main__":
    main()
