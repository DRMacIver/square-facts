#!/usr/bin/env python3
"""Exact certificate for the remaining low-angle common-frame window.

The certificate proves that equality in the phase-line bound is impossible
for

    P = cos(theta) + sin(theta) in [P_alpha, P_beta].

It uses only the Python standard library.  All decisions are made with
``Fraction`` interval arithmetic.  The only square roots occur when
recovering cos(theta) and sin(theta) from P; they receive outward dyadic
bounds.  Floating point is used only for the margins printed at the end.

There are three fixed integer Farkas rays.  Recursive interval verification
splits their three parameter ranges into fifteen leaves.  On every leaf, any
slot pair having a positive ray coefficient is proved disjoint from the
rotated allowed-center square by one of its four defining halfplanes.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
from math import isqrt
from typing import Callable


Q = Fraction
L = Q(23, 5)


@dataclass(frozen=True)
class Interval:
    lower: Q
    upper: Q

    def __post_init__(self) -> None:
        assert self.lower <= self.upper

    @staticmethod
    def point(value: Q | int) -> "Interval":
        return Interval(Q(value), Q(value))

    @staticmethod
    def coerce(value: "Interval | Q | int") -> "Interval":
        return value if isinstance(value, Interval) else Interval.point(value)

    def __add__(self, other: "Interval | Q | int") -> "Interval":
        other = Interval.coerce(other)
        return Interval(self.lower + other.lower, self.upper + other.upper)

    __radd__ = __add__

    def __neg__(self) -> "Interval":
        return Interval(-self.upper, -self.lower)

    def __sub__(self, other: "Interval | Q | int") -> "Interval":
        return self + (-Interval.coerce(other))

    def __rsub__(self, other: "Interval | Q | int") -> "Interval":
        return Interval.coerce(other) - self

    def __mul__(self, other: "Interval | Q | int") -> "Interval":
        other = Interval.coerce(other)
        products = (
            self.lower * other.lower,
            self.lower * other.upper,
            self.upper * other.lower,
            self.upper * other.upper,
        )
        return Interval(min(products), max(products))

    __rmul__ = __mul__

    def __truediv__(self, denominator: int) -> "Interval":
        assert denominator > 0
        return self * Q(1, denominator)


def sqrt_bounds(value: Q, bits: int = 120) -> tuple[Q, Q]:
    """Return rigorous dyadic lower and upper bounds for sqrt(value)."""

    assert value >= 0
    scale = 1 << bits
    root_floor = isqrt((value.numerator * scale * scale) // value.denominator)
    lower = Q(root_floor, scale)
    if root_floor * root_floor * value.denominator == value.numerator * scale * scale:
        return lower, lower
    return lower, Q(root_floor + 1, scale)


def frame_intervals(parameter: Interval) -> tuple[Interval, Interval, Interval]:
    """Outward bounds for c, s, W from P=c+s.

    On the angular interval in question, c decreases and s increases with P.
    The formulas c=(P+sqrt(2-P^2))/2 and
    s=(P-sqrt(2-P^2))/2 therefore give the sharper endpoint bounds below.
    """

    d0_lower, d0_upper = sqrt_bounds(2 - parameter.lower * parameter.lower)
    d1_lower, d1_upper = sqrt_bounds(2 - parameter.upper * parameter.upper)
    cosine = Interval(
        (parameter.upper + d1_lower) / 2,
        (parameter.lower + d0_upper) / 2,
    )
    sine = Interval(
        (parameter.lower - d0_upper) / 2,
        (parameter.upper - d1_lower) / 2,
    )
    width = Interval(L - parameter.upper, L - parameter.lower)
    return cosine, sine, width


def a_value(parameter: Q, level: int) -> Q:
    return L * parameter - level * (parameter * parameter - 1)


def a_interval(parameter: Interval, level: int) -> Interval:
    # A_1 increases, while A_2,A_3,A_4 decrease, throughout this window.
    if level == 1:
        return Interval(a_value(parameter.lower, level), a_value(parameter.upper, level))
    return Interval(a_value(parameter.upper, level), a_value(parameter.lower, level))


@dataclass(frozen=True)
class Slot:
    name: str
    lower: Interval
    upper: Interval
    multiplicity: int
    assignments: tuple[int, ...]


def make_slots(parameter: Interval, family: int) -> list[Slot]:
    """Construct the two-cell or four-cell lifted edge-phase slots."""

    values = [None] + [a_interval(parameter, k) for k in range(1, 5)]
    assert all(value is not None for value in values[1:])
    a1 = values[1] / 2 - 2  # type: ignore[operator]
    b1 = 1 - a1
    a2 = values[2] / 2 - 2  # type: ignore[operator]
    b2 = 1 - a2
    a3 = values[3] / 2 - 2  # type: ignore[operator]
    b3 = 1 - a3
    a4 = values[4] / 2 - 1  # type: ignore[operator]
    b4 = 1 - a4

    slots: list[Slot] = []

    def add_gap(
        gap: int,
        lower: Interval,
        upper: Interval,
        indices: range,
        multiplicity: int,
        assignments: Callable[[int], tuple[int, ...]],
    ) -> None:
        for index in indices:
            slots.append(
                Slot(
                    f"g{gap}j{index}",
                    lower + Q(1, 2) + index,
                    upper + Q(1, 2) + index,
                    multiplicity,
                    assignments(index),
                )
            )

    if family == 2:
        # Selected minimizing cells: (a_2,b_1) and (a_1,b_2).
        add_gap(0, b1, a1, range(-3, 2), 1, lambda j: (j + 1, j))
        add_gap(1, b2, a2 + 1, range(-3, 1), 3, lambda j: (j + 1, j + 1))
    elif family == 4:
        # All minimizing cells: (a_3,b_4), (a_2,b_1),
        # (a_1,b_2), and (a_4,b_3).
        add_gap(0, b4, a2, range(-2, 2), 1, lambda j: (j + 1, j, j, j))
        add_gap(1, b1, a1, range(-3, 2), 1, lambda j: (j + 1, j + 1, j, j))
        add_gap(2, b2, a4, range(-3, 1), 1, lambda j: (j + 1, j + 1, j + 1, j))
        add_gap(3, b3, a3 + 1, range(-3, 1), 1, lambda j: (j + 1,) * 4)
    else:
        raise AssertionError(f"unsupported phase family {family}")
    return slots


CellKey = tuple[int, int, int, int]


@dataclass(frozen=True)
class Ray:
    name: str
    family: int
    x_weights: dict[str, int]
    y_weights: dict[str, int]
    cell_weights: dict[CellKey, int]


def cell_key(a: int, b: int, p: int, q: int) -> CellKey:
    return a, b, p, q


def all_x_weights(family: int) -> dict[str, int]:
    sample = Interval.point(Q(6, 5) if family == 2 else Q(5, 4))
    return {slot.name: 1 for slot in make_slots(sample, family)}


RAY_TWO = Ray(
    "R2",
    2,
    all_x_weights(2),
    {},
    {
        **{cell_key(0, 0, 1, q): -1 for q in (-2, -1, 0)},
        **{
            cell_key(0, 1, p, q): -1
            for p in (-2, -1, 0)
            for q in (-2, -1, 0)
        },
        **{cell_key(1, 0, p, 1): -1 for p in (0, 1)},
        **{cell_key(1, 1, p, 1): -1 for p in (-2, -1)},
    },
)

RAY_MIDDLE = Ray(
    "R4",
    4,
    all_x_weights(4),
    {},
    {
        cell_key(0, 1, 0, 1): -1,
        cell_key(0, 2, -1, 1): -1,
        cell_key(0, 3, -1, -2): -1,
        cell_key(1, 0, 1, 0): -1,
        cell_key(1, 3, -2, -2): -1,
        cell_key(2, 0, 0, -1): -1,
        cell_key(2, 0, 0, 0): -1,
        cell_key(2, 0, 0, 1): -1,
        cell_key(2, 0, 1, -1): -1,
        cell_key(2, 0, 1, 1): -1,
        cell_key(2, 2, -1, -1): -1,
        cell_key(2, 2, -1, 0): -1,
        cell_key(2, 3, -2, -1): -1,
        cell_key(2, 3, -2, 0): -1,
        cell_key(3, 0, 0, -2): -1,
        cell_key(3, 2, -1, -2): -1,
    },
)

RAY_HIGH = Ray(
    "R10",
    4,
    {
        "g0j-2": 1,
        "g0j1": 1,
        "g1j-3": 2,
        "g1j1": 2,
        "g2j-3": 1,
        "g2j0": 1,
        "g3j-3": 1,
        "g3j0": 1,
    },
    {"g1j-3": 1, "g1j-1": -1, "g1j1": 1},
    {
        cell_key(0, 2, -1, 1): -2,
        cell_key(1, 0, -2, -1): -1,
        cell_key(1, 1, -2, -1): -1,
        cell_key(1, 1, 1, -1): -1,
        cell_key(1, 2, -2, 0): -1,
        cell_key(2, 2, 1, 0): -1,
        cell_key(2, 3, 1, 0): -2,
        cell_key(3, 1, 0, -2): -1,
    },
)


def ray_coefficient(ray: Ray, x_slot: Slot, y_slot: Slot) -> int:
    coefficient = ray.x_weights.get(x_slot.name, 0)
    coefficient += ray.y_weights.get(y_slot.name, 0)
    for a in range(ray.family):
        for b in range(ray.family):
            coefficient += ray.cell_weights.get(
                cell_key(a, b, x_slot.assignments[a], y_slot.assignments[b]),
                0,
            )
    return coefficient


def separated_from_center_square(
    parameter: Interval, x_slot: Slot, y_slot: Slot
) -> tuple[bool, Q]:
    """Certify separation by one defining halfplane of the center square."""

    cosine, sine, width = frame_intervals(parameter)
    tests = (
        cosine * x_slot.lower - sine * y_slot.upper - width / 2,
        -width / 2 - cosine * x_slot.upper + sine * y_slot.lower,
        sine * x_slot.lower + cosine * y_slot.lower - width / 2,
        -width / 2 - sine * x_slot.upper - cosine * y_slot.upper,
    )
    best_margin = max(test.lower for test in tests)
    return best_margin > 0, best_margin


def verify_ray_box(parameter: Interval, ray: Ray) -> tuple[bool, Q, list[tuple[str, str]]]:
    slots = make_slots(parameter, ray.family)
    slot_names = {slot.name for slot in slots}
    assert set(ray.x_weights) <= slot_names
    assert set(ray.y_weights) <= slot_names
    assert all(weight <= 0 for weight in ray.cell_weights.values())

    right_side = sum(
        (ray.x_weights.get(slot.name, 0) + ray.y_weights.get(slot.name, 0))
        * slot.multiplicity
        for slot in slots
    ) + sum(ray.cell_weights.values())
    assert right_side == 1

    failed: list[tuple[str, str]] = []
    worst_margin: Q | None = None
    for x_slot in slots:
        for y_slot in slots:
            if ray_coefficient(ray, x_slot, y_slot) <= 0:
                continue
            separated, margin = separated_from_center_square(parameter, x_slot, y_slot)
            if not separated:
                failed.append((x_slot.name, y_slot.name))
            if worst_margin is None or margin < worst_margin:
                worst_margin = margin
    assert worst_margin is not None
    return not failed, worst_margin, failed


def interval_cover(
    lower: Q, upper: Q, ray: Ray, depth: int = 0
) -> list[tuple[Q, Q, Q]]:
    parameter = Interval(lower, upper)
    verified, margin, failed = verify_ray_box(parameter, ray)
    if verified:
        return [(lower, upper, margin)]
    assert depth < 30, (lower, upper, failed[:5])
    midpoint = (lower + upper) / 2
    return interval_cover(lower, midpoint, ray, depth + 1) + interval_cover(
        midpoint, upper, ray, depth + 1
    )


def ceil_fraction(value: Q) -> int:
    return -((-value.numerator) // value.denominator)


def exact_phase_data(parameter: Q, family: int) -> tuple[list[Q], list[dict[int, int]]]:
    """Regenerate phase representatives and their exact line capacities."""

    values = [None] + [a_value(parameter, k) for k in range(1, 5)]
    a1 = values[1] / 2 - 2  # type: ignore[operator]
    b1 = 1 - a1
    a2 = values[2] / 2 - 2  # type: ignore[operator]
    b2 = 1 - a2
    if family == 2:
        cells = ((a2, b1), (a1, b2))
    else:
        a3 = values[3] / 2 - 2  # type: ignore[operator]
        b3 = 1 - a3
        a4 = values[4] / 2 - 1  # type: ignore[operator]
        b4 = 1 - a4
        cells = ((a3, b4), (a2, b1), (a1, b2), (a4, b3))

    phases = [(lower + upper) / 2 for lower, upper in cells]
    capacities: list[dict[int, int]] = []
    for phase in phases:
        vector: dict[int, int] = {}
        for index in range(-7, 8):
            capacity = sum(
                1
                for level in range(1, 5)
                if 2 * abs(phase + index) < values[level]  # type: ignore[operator]
            )
            if capacity:
                vector[index] = capacity
        assert sum(vector.values()) == 17
        capacities.append(vector)
    return phases, capacities


def recovered_jump_counts(
    before: dict[int, int], after: dict[int, int], wrap: bool
) -> dict[int, int]:
    previous = 0
    result: dict[int, int] = {}
    for index in range(-8, 9):
        after_value = after.get(index + 1, 0) if wrap else after.get(index, 0)
        current = previous + after_value - before.get(index, 0)
        assert current >= 0
        if current:
            result[index] = current
        previous = current
    assert previous == 0
    return result


def verify_slot_tables() -> None:
    for parameter, family, expected in (
        (
            Q(6, 5),
            2,
            (
                {index: 1 for index in range(-3, 2)},
                {index: 3 for index in range(-3, 1)},
            ),
        ),
        (
            Q(5, 4),
            4,
            (
                {index: 1 for index in range(-2, 2)},
                {index: 1 for index in range(-3, 2)},
                {index: 1 for index in range(-3, 1)},
                {index: 1 for index in range(-3, 1)},
            ),
        ),
    ):
        phases, capacities = exact_phase_data(parameter, family)
        recovered = []
        for cell in range(family):
            recovered.append(
                recovered_jump_counts(
                    capacities[cell],
                    capacities[(cell + 1) % family],
                    cell == family - 1,
                )
            )
        assert tuple(recovered) == expected

        sample_slots = make_slots(Interval.point(parameter), family)
        by_gap: dict[int, list[Slot]] = {}
        for slot in sample_slots:
            gap = int(slot.name[1])
            by_gap.setdefault(gap, []).append(slot)
        for gap, counts in enumerate(expected):
            assert {int(slot.name.split("j")[1]): slot.multiplicity for slot in by_gap[gap]} == counts
            for slot in by_gap[gap]:
                left_edge = (slot.lower.lower + slot.upper.upper) / 2 - Q(1, 2)
                regenerated = tuple(ceil_fraction(left_edge - phase) for phase in phases)
                assert regenerated == slot.assignments


def polynomial(coefficients: tuple[int, int, int], parameter: Q) -> Q:
    a, b, c = coefficients
    return a * parameter * parameter + b * parameter + c


def verify_endpoint_order() -> tuple[Q, Q, Q, Q]:
    scale = 10_000_000_000
    alpha_lower = Q(11_642_183_308, scale)
    alpha_upper = Q(11_642_183_309, scale)
    beta_lower = Q(12_710_915_316, scale)
    beta_upper = Q(12_710_915_317, scale)

    alpha_polynomial = (5, -23, 20)
    beta_polynomial = (15, -23, 5)
    assert polynomial(alpha_polynomial, alpha_lower) > 0
    assert polynomial(alpha_polynomial, alpha_upper) < 0
    assert polynomial(beta_polynomial, beta_lower) < 0
    assert polynomial(beta_polynomial, beta_upper) > 0

    # A_3+A_4=8 is the only phase-order transition used here.
    transition_lower = Q(1_194_711_077, 1_000_000_000)
    transition_upper = Q(1_194_711_079, 1_000_000_000)
    transition_polynomial = (35, -46, 5)
    assert polynomial(transition_polynomial, transition_lower) < 0
    assert polynomial(transition_polynomial, transition_upper) > 0
    assert transition_upper < Q(121, 100)

    # Derivative signs isolate the intended roots uniquely on this range.
    assert 10 * alpha_lower - 23 < 0
    assert 30 * beta_lower - 23 > 0
    assert 70 * transition_lower - 46 > 0
    assert L - 2 * beta_upper > 0  # A_1 is increasing.
    assert L - 4 * alpha_lower < 0  # A_2,A_3,A_4 are decreasing.
    assert alpha_lower > 1  # c decreases and s increases as functions of P.
    assert alpha_upper < Q(121, 100) < Q(1243, 1000) < beta_lower

    # Endpoint degeneracies are exactly:
    # alpha: A_1=5, so gap 0 of the two-cell family is a point;
    # beta: A_3=4, and hence the four-cell gaps 0,2,3 are points.
    # The polynomial identities are
    #   5(A_1-5) = -(5P^2-23P+20),
    #   5(A_3-4) = -(15P^2-23P+5),
    #   5(A_3+A_4-8) = -(35P^2-46P+5).
    # The identities are quadratic, so three exact evaluations audit their
    # coefficient expansions.
    for parameter in (Q(6, 5), Q(5, 4), Q(13, 10)):
        assert 5 * (a_value(parameter, 1) - 5) == -polynomial(
            alpha_polynomial, parameter
        )
        assert 5 * (a_value(parameter, 3) - 4) == -polynomial(
            beta_polynomial, parameter
        )
        assert 5 * (a_value(parameter, 3) + a_value(parameter, 4) - 8) == -polynomial(
            transition_polynomial, parameter
        )
    return alpha_lower, alpha_upper, beta_lower, beta_upper


def verify_phase_order(
    alpha_lower: Q, alpha_upper: Q, beta_lower: Q, beta_upper: Q
) -> None:
    """Check every phase ordering used to form the two slot tables.

    The selected two-cell order follows from

        A_3 <= A_2,  A_2+A_4=2A_3 >= 8,
        A_1 >= 5,    A_1+A_2 < 10.

    Above the isolated transition, the additional comparisons are precisely
    A_3+A_4<8 and their reflections under phase -> 1-phase.  Endpoint
    inequalities A_1>=5 and A_3>=4 follow from the isolated alpha/beta roots
    and the monotonicities already checked in ``verify_endpoint_order``.
    """

    whole = Interval(alpha_lower, beta_upper)
    a1, a2, a3, a4 = (a_interval(whole, level) for level in range(1, 5))
    assert (a1 + a2).upper < 10
    assert (a2 - a3).lower > 0
    # The exact identity A_2+A_4=2A_3 reduces both outer comparisons at beta
    # to A_3>=4, already certified by the beta root and monotonicity.
    # Both sides are quadratic, so these three exact evaluations also audit
    # the displayed identity coefficientwise.
    for parameter in (Q(6, 5), Q(5, 4), Q(13, 10)):
        assert a_value(parameter, 2) + a_value(parameter, 4) == 2 * a_value(
            parameter, 3
        )

    four_cell = Interval(Q(121, 100), beta_upper)
    f1, f2, f3, f4 = (
        a_interval(four_cell, level) for level in range(1, 5)
    )
    assert f1.lower > 5
    assert (f1 + f2).upper < 10
    assert (f3 + f4).upper < 8
    assert (f2 - f3).lower > 0

    # The rational root brackets lie on the correct sides of the two ranges.
    assert alpha_upper < Q(121, 100)
    assert Q(1243, 1000) < beta_lower


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--verbose",
        action="store_true",
        help="print every exact rational interval leaf",
    )
    args = parser.parse_args()

    alpha_outer, alpha_inner, beta_inner, beta_outer = verify_endpoint_order()
    verify_phase_order(alpha_outer, alpha_inner, beta_inner, beta_outer)
    verify_slot_tables()

    pieces = (
        (alpha_outer, Q(121, 100), RAY_TWO),
        (Q(121, 100), Q(1243, 1000), RAY_MIDDLE),
        (Q(1243, 1000), beta_outer, RAY_HIGH),
    )
    total_leaves = 0
    for lower, upper, ray in pieces:
        leaves = interval_cover(lower, upper, ray)
        total_leaves += len(leaves)
        worst_margin = min(margin for _lo, _hi, margin in leaves)
        print(
            f"{ray.name}: leaves={len(leaves)} "
            f"P=[{float(lower):.12f},{float(upper):.12f}] "
            f"worst_margin={float(worst_margin):.12g}"
        )
        if args.verbose:
            for index, (leaf_lower, leaf_upper, margin) in enumerate(leaves, 1):
                print(
                    f"  {ray.name}.{index}: "
                    f"[{leaf_lower},{leaf_upper}] "
                    f"margin={margin} ({float(margin):.12g})"
                )
    assert total_leaves == 15
    print(f"PASS common-frame phase-slot certificate ({total_leaves} leaves)")


if __name__ == "__main__":
    main()
