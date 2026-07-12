#!/usr/bin/env python3
"""Exact audit for the three-shift incidence-persistence proposition.

The proposition in ``doc/s17_4p6_lattice_defect.tex`` uses three fine-grid
shifts separated by ``d/3``, an explicit 17-of-18 linked-cell model, and one
finite calculation on the displayed seventeen-domino template.  This script
checks all three pieces using only integer and rational arithmetic.
"""

from fractions import Fraction as F


d = F(23, 30)
a = d / 2
rho = F(23, 600)

# Integer-grid endpoints of the displayed owner dimers.
GRID_EDGES = {
    0: ((0, 1), (0, 2)),
    1: ((4, 2), (4, 3)),
    2: ((3, 1), (3, 2)),
    3: ((4, 0), (4, 1)),
    4: ((5, 1), (5, 2)),
    5: ((0, 5), (1, 5)),
    6: ((1, 1), (2, 1)),
    7: ((0, 0), (1, 0)),
    8: ((1, 4), (2, 4)),
    9: ((3, 4), (4, 4)),
    10: ((5, 3), (5, 4)),
    11: ((2, 3), (3, 3)),
    12: ((0, 3), (0, 4)),
    13: ((4, 5), (5, 5)),
    14: ((2, 5), (3, 5)),
    15: ((1, 2), (1, 3)),
    16: ((2, 0), (3, 0)),
}


def squared_distance(p, q):
    return (p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2


def shifted_union_diameter_squared(left_label, right_label):
    points = list(GRID_EDGES[left_label])
    points += [(F(x) + F(1, 3), F(y)) for x, y in GRID_EDGES[right_label]]
    return max(squared_distance(p, q) for p in points for q in points)


# The array consists of seventeen disjoint adjacent edges and two holes.
assert set(GRID_EDGES) == set(range(17))
all_endpoints = [point for edge in GRID_EDGES.values() for point in edge]
assert len(all_endpoints) == 34 == len(set(all_endpoints))
assert all(
    abs(p[0] - q[0]) + abs(p[1] - q[1]) == 1
    for p, q in GRID_EDGES.values()
)
assert set((x, y) for x in range(6) for y in range(6)) - set(all_endpoints) == {
    (2, 2),
    (5, 0),
}

distinct_diameters = {
    (i, j): shifted_union_diameter_squared(i, j)
    for i in range(17)
    for j in range(17)
    if i != j
}
minimum_diameter = min(distinct_diameters.values())
minimizing_pairs = {
    pair for pair, diameter in distinct_diameters.items()
    if diameter == minimum_diameter
}
assert minimum_diameter == F(34, 9)
assert minimizing_pairs == {
    (1, 11),
    (2, 6),
    (3, 16),
    (4, 2),
    (6, 0),
    (6, 7),
    (8, 5),
    (8, 12),
    (9, 11),
    (9, 14),
    (10, 9),
    (11, 8),
    (11, 15),
    (13, 9),
    (14, 8),
    (16, 6),
}
physical_minimum = d * d * minimum_diameter
assert physical_minimum == F(8993, 4050) > 2

# Fine shifts and their chosen coarse parity classes.
fine_shifts = {F(0), a / 3, 2 * a / 3}
prescribed_mod_a = {(j * d / 3) % a for j in range(3)}
assert prescribed_mod_a == fine_shifts
coarse_shifts = {F(0), 2 * a / 3, a + a / 3}
assert coarse_shifts == {F(0), d / 3, 2 * d / 3}
assert d / 3 == F(23, 90) < F(3, 10)

# The 17-of-18 three-board cell model.  Coordinates are in physical units.
slots = [(i, j) for i in range(6) for j in range(3)]
selected_slots = [slot for slot in slots if slot != (5, 2)]
assert len(slots) == 18
assert len(selected_slots) == 17


def interval_gap(left, right):
    if left[1] < right[0]:
        return right[0] - left[1]
    if right[1] < left[0]:
        return left[0] - right[1]
    return F(0)


def cell_intervals(slot, board):
    i, j = slot
    x0 = 2 * i * a + board * a / 3
    y0 = 2 * j * a
    return (x0, x0 + a), (y0, y0 + a)


separating_gaps = []
for first_index, first_slot in enumerate(slots):
    for second_slot in slots[first_index + 1:]:
        for first_board in range(3):
            for second_board in range(3):
                first_x, first_y = cell_intervals(first_slot, first_board)
                second_x, second_y = cell_intervals(second_slot, second_board)
                x_gap = interval_gap(first_x, second_x)
                y_gap = interval_gap(first_y, second_y)
                assert x_gap > 0 or y_gap > 0
                separating_gaps.append(max(x_gap, y_gap))

assert min(separating_gaps) == a / 3
assert 5 * a / 3 == F(23, 36) < 1
assert a < 1
assert 34 * a * a == F(8993, 1800) < 9

# A small positive base phase keeps every selected cell inside [0,12a]^2.
z = a / 6
assert z + 2 * a / 3 + 11 * a < 12 * a
assert z + 5 * a < 12 * a

# Persistent horizontal dimers force nine high owners.
horizontal_labels = {
    label
    for label, ((x0, y0), (x1, y1)) in GRID_EDGES.items()
    if y0 == y1
}
assert horizontal_labels == {5, 6, 7, 8, 9, 11, 13, 14, 16}
horizontal_span = 5 * d / 3
assert horizontal_span == F(23, 18)
assert F(21, 20) < horizontal_span
assert 399 < 20 * 20  # sqrt(399) < 20
assert 1 - 2 * rho == F(277, 300)

print("three-shift incidence-persistence audit passed")
print(f"distinct-label scaled diameter floor: {minimum_diameter}")
print(f"physical squared diameter floor: {physical_minimum}")
print(f"minimizing ordered pairs: {len(minimizing_pairs)}")
print(f"minimum cross-owner cell gap: {min(separating_gaps)}")
print(f"persistent horizontal labels: {len(horizontal_labels)}")
