#!/usr/bin/env python3
"""Exact audit of the two-phase Ferrers collision.

This checker supports the common-frame exclusion on the closed angular
interval [theta_0, gamma].  It uses rational polynomial identities and finite
combinatorics only.  Floating point is used solely for the final display.
"""

from __future__ import annotations

from fractions import Fraction
from itertools import combinations, permutations


Q = Fraction
L = Q(23, 5)
P_LO = Q(13, 10)
P_HI = Q(7, 5)

# Polynomials are stored in increasing order: c_0+c_1 P+c_2 P^2.
Poly = tuple[Q, ...]


def trim(poly: Poly) -> Poly:
    values = list(poly)
    while len(values) > 1 and values[-1] == 0:
        values.pop()
    return tuple(values)


def add(left: Poly, right: Poly) -> Poly:
    size = max(len(left), len(right))
    return trim(
        tuple(
            (left[index] if index < len(left) else 0)
            + (right[index] if index < len(right) else 0)
            for index in range(size)
        )
    )


def scale(value: Q | int, poly: Poly) -> Poly:
    return trim(tuple(Q(value) * coefficient for coefficient in poly))


def subtract(left: Poly, right: Poly) -> Poly:
    return add(left, scale(-1, right))


def multiply(left: Poly, right: Poly) -> Poly:
    result = [Q(0)] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i + j] += a * b
    return trim(tuple(result))


def evaluate(poly: Poly, parameter: Q) -> Q:
    result = Q(0)
    for coefficient in reversed(poly):
        result = result * parameter + coefficient
    return result


P: Poly = (Q(0), Q(1))
D: Poly = (Q(-1), Q(0), Q(1))


def a_poly(level: int) -> Poly:
    return (Q(level), L, Q(-level))


def verify_parameter_box() -> None:
    # At theta_0, P=(23+4 sqrt(6))/25 > 13/10 is equivalent to
    # 8 sqrt(6)>19.
    assert 64 * 6 > 19 * 19

    # At gamma, s=(23-sqrt(321))/10 obeys 1/2<s<13/25.
    assert 321 < 18 * 18
    assert 89 * 89 < 25 * 321

    # Thus c^2=1-s^2>456/625>(23/30)^2, so c>23/30.
    assert Q(456, 625) > Q(529, 900)

    # The lower sine bound gives c<sqrt(3)/2<7/8.  Hence
    # P^2=1+2sc<1+91/100<49/25 and P<7/5.
    assert 48 < 49
    assert 1 + Q(91, 100) < Q(49, 25)

    # On the interval, c lies in (23/30,23/25], so 5<=L/c<6 and m=5.
    assert L / Q(23, 25) == 5
    assert L / Q(23, 30) == 6


def verify_phase_inequalities() -> None:
    a1, a2, a3, a4, a5 = (a_poly(level) for level in range(1, 6))

    # D>2/3 on the open rational box.
    assert evaluate(D, P_LO) > Q(2, 3)

    # A_1 increases and A_2 decreases on this box.
    assert L - 2 * P_HI > 0
    assert L - 4 * P_LO < 0
    assert evaluate(a1, P_LO) > 5
    assert evaluate(a1, P_HI) < 6
    assert evaluate(a2, P_HI) > 4
    assert evaluate(a2, P_LO) < 5

    # The central phase cells are nonempty because
    # 10-(A_1+A_2)=3(P-7/5)(P-5/3)>0.
    factorization = scale(
        3,
        multiply(subtract(P, (P_HI,)), subtract(P, (Q(5, 3),))),
    )
    assert subtract((Q(10),), add(a1, a2)) == factorization
    assert P_LO < P_HI < Q(5, 3)

    # For every P in the open box, these comparisons say exactly
    #   0 < ell=A_2/2-2 < u=3-A_1/2 < 1/2.
    # The strict middle comparison follows from the factorization above:
    # both factors are negative for P<P_HI<5/3.  Hence every
    # a in T_A=(ell,u) and b in T_B=(1-u,1-ell) obeys 0<b-a<1.
    assert evaluate(subtract(a2, (Q(4),)), P_HI) > 0
    assert evaluate(subtract((Q(6),), a1), P_HI) > 0
    assert evaluate(subtract(a1, (Q(5),)), P_LO) > 0
    assert evaluate(subtract((Q(5),), a2), P_LO) > 0

    # All remaining strict comparisons used in the line-capacity audit.
    assert add(a2, a3) == add(a1, a4)
    assert 2 * L - 10 * P_LO < 0
    assert 2 * L - 14 * P_LO < 0
    assert evaluate(add(a2, a3), P_HI) > 8
    assert evaluate(add(a2, a5), P_HI) > 6
    assert subtract(a1, a2) == D
    assert evaluate(add(a2, a3), P_HI) - 8 == Q(2, 25)
    assert evaluate(add(a2, a5), P_HI) - 6 == Q(4, 25)
    assert subtract(subtract(a1, (Q(2),)), a4) == subtract(scale(3, D), (Q(2),))
    assert subtract(subtract(a2, (Q(2),)), a5) == subtract(scale(3, D), (Q(2),))

    # Reconstruct the two capacity vectors at one exact interior parameter.
    # The inequalities above prove that no threshold crossing occurs anywhere
    # in the full parameter box.
    parameter = Q(27, 20)
    values = [evaluate(a_poly(level), parameter) for level in range(1, 6)]
    ell = values[1] / 2 - 2
    upper = 3 - values[0] / 2
    assert 0 < ell < upper < Q(1, 2)
    phase_a = (ell + upper) / 2
    phase_b = 1 - phase_a

    def capacity(phase: Q) -> dict[int, int]:
        result: dict[int, int] = {}
        for index in range(-7, 8):
            count = sum(2 * abs(phase + index) < value for value in values)
            if count:
                result[index] = count
        return result

    assert capacity(phase_a) == {-2: 3, -1: 5, 0: 5, 1: 4, 2: 1}
    assert capacity(phase_b) == {-3: 1, -2: 4, -1: 5, 0: 5, 1: 3}


def gale_ryser(rows: tuple[int, ...], columns: tuple[int, ...]) -> bool:
    rows = tuple(sorted(rows, reverse=True))
    columns = tuple(sorted(columns, reverse=True))
    if sum(rows) != sum(columns):
        return False
    for count in range(1, len(rows) + 1):
        if sum(rows[:count]) > sum(min(count, degree) for degree in columns):
            return False
    return True


def vacancy_sequence(capacities: tuple[int, ...], vacancy: int) -> tuple[int, ...]:
    loads = list(capacities)
    loads[vacancy] -= 1
    return tuple(loads)


def matrices_with_degrees(degrees: tuple[int, ...]) -> list[tuple[tuple[int, ...], ...]]:
    matrices: list[tuple[tuple[int, ...], ...]] = []

    def search(
        row: int, column_loads: tuple[int, ...], chosen: tuple[tuple[int, ...], ...]
    ) -> None:
        if row == len(degrees):
            if column_loads == degrees:
                matrices.append(chosen)
            return
        for neighbors in combinations(range(len(degrees)), degrees[row]):
            updated = list(column_loads)
            possible = True
            for column in neighbors:
                updated[column] += 1
                if updated[column] > degrees[column]:
                    possible = False
            if possible:
                search(row + 1, tuple(updated), chosen + (neighbors,))

    search(0, (0,) * len(degrees), ())
    return matrices


def admissible_transports(
    source: tuple[int, ...], target: tuple[int, ...]
) -> list[tuple[int, ...]]:
    return [
        candidate
        for candidate in permutations(target)
        if all(image in (value - 1, value) for value, image in zip(source, candidate))
    ]


def verify_ferrers_collision() -> None:
    capacities = (5, 5, 4, 3, 1)
    graphical_vacancies = []
    for row_vacancy in range(5):
        for column_vacancy in range(5):
            rows = vacancy_sequence(capacities, row_vacancy)
            columns = vacancy_sequence(capacities, column_vacancy)
            if gale_ryser(rows, columns):
                graphical_vacancies.append((row_vacancy, column_vacancy))
    assert graphical_vacancies == [(0, 0), (0, 1), (1, 0), (1, 1)]

    degrees = (5, 4, 4, 3, 1)
    matrices = matrices_with_degrees(degrees)
    assert matrices == [
        (
            (0, 1, 2, 3, 4),
            (0, 1, 2, 3),
            (0, 1, 2, 3),
            (0, 1, 2),
            (0,),
        )
    ]

    load_four = (-2, -1, 0, 1)
    load_five_a = (-2, -1, 0, 1, 2)
    load_five_b = (-3, -2, -1, 0, 1)
    assert admissible_transports(load_four, load_four) == [load_four]
    assert admissible_transports(load_five_a, load_five_b) == [
        tuple(value - 1 for value in load_five_a)
    ]

    # For every possible pair of load-five line labels at phase A, the two
    # Ferrers-forced squares collide after the forced transports.
    for load_five_x in (-1, 0):
        for load_five_y in (-1, 0):
            square_s = (load_five_x, load_five_y + 1)
            square_t = (load_five_x + 1, load_five_y)
            assert square_s != square_t
            image_s = (square_s[0], square_s[1] - 1)
            image_t = (square_t[0] - 1, square_t[1])
            assert image_s == image_t == (load_five_x, load_five_y)


def main() -> None:
    verify_parameter_box()
    verify_phase_inequalities()
    verify_ferrers_collision()
    print(
        "PASS common-frame Ferrers collision "
        f"({float(P_LO):.3f} < P < {float(P_HI):.3f})"
    )


if __name__ == "__main__":
    main()
