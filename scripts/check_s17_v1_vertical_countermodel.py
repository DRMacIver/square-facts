#!/usr/bin/env python3
"""Check an exact local countermodel for the S(17) ``V_1`` branch.

The displayed 17-domino incidence board in
``doc/s17_4p6_lattice_defect.tex`` leaves exact-six branches whose vertical
high set is ``V_1 = {6, 8, 9}``.  This certificate realizes the eight owners

    Q7, Q6, Q15, Q8, Q5, Q14, Q9, Q13

with precisely Q6, Q8, and Q9 above the low-angle threshold.  In particular,
Q15 is low.  The checker verifies, using only exact rational arithmetic,

* containment in the square of side ``23/5``;
* depth at least ``rho = 23/600`` at both assigned grid points;
* strict exclusion of every other point of the 6-by-6 grid; and
* pairwise interior disjointness by a strict separating-axis inequality.

This is a local eight-owner countermodel, not a packing of all 17 squares.
It shows that these common vertical-chain and top-zigzag owners alone cannot
force Q15 to be high; any such argument must use an owner depending on the
horizontal high triple.

The frames are rationalized with the half-angle parametrization

    u = ((1-t^2)/(1+t^2), 2t/(1+t^2)),  v = (-u_y, u_x).

Only Python's standard library is used.  A failed assertion invalidates the
certificate.
"""

from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import combinations, product


L = F(23, 5)
d = F(23, 30)
rho = F(23, 600)
h = F(1, 2) - rho
low_sine = F(1, 20)
claimed_uniform_margin = F(9, 100000)

q = (F("0.29549190"), F("0.30193940"))

# Each terminating decimal is an exact rational number.
CENTERS = {
    7: (F("0.59859768"), F("0.50537904")),
    6: (F("1.67831747"), F("1.28345660")),
    15: (F("0.79642144"), F("2.14109167")),
    8: (F("1.49832138"), F("3.16752237")),
    5: (F("0.63123668"), F("4.08670927")),
    14: (F("2.28338927"), F("4.09988905")),
    9: (F("3.03757244"), F("3.15225559")),
    13: (F("3.82372606"), F("4.08977291")),
}

HALF_ANGLE_TANGENTS = {
    7: F("0.0049993368"),
    6: F("-0.2289862857"),
    15: F("-0.0013532652"),
    8: F("0.3793060504"),
    5: F("0.0024682650"),
    14: F("-0.0000109465"),
    9: F("0.3969301425"),
    13: F("0.0000091006"),
}

OWNED_GRID_POINTS = {
    7: ((0, 0), (1, 0)),
    6: ((1, 1), (2, 1)),
    15: ((1, 2), (1, 3)),
    8: ((1, 4), (2, 4)),
    5: ((0, 5), (1, 5)),
    14: ((2, 5), (3, 5)),
    9: ((3, 4), (4, 4)),
    13: ((4, 5), (5, 5)),
}

EXPECTED_LOW = {5, 7, 13, 14, 15}
EXPECTED_HIGH = {6, 8, 9}


def dot(left, right):
    return left[0] * right[0] + left[1] * right[1]


def vector_sub(left, right):
    return left[0] - right[0], left[1] - right[1]


def grid_point(index):
    i, j = index
    return q[0] + d * i, q[1] + d * j


def half_angle_frame(tangent):
    denominator = 1 + tangent * tangent
    cosine = (1 - tangent * tangent) / denominator
    sine = 2 * tangent / denominator
    return (cosine, sine), (-sine, cosine)


FRAMES = {
    label: half_angle_frame(HALF_ANGLE_TANGENTS[label]) for label in CENTERS
}


def directional_support(label, direction):
    """The support radius of ``Q_label`` in a rational direction."""

    return sum(abs(dot(direction, axis)) for axis in FRAMES[label]) / 2


def decimal_string(value, places=16):
    with localcontext() as context:
        context.prec = places + 12
        decimal = Decimal(value.numerator) / Decimal(value.denominator)
    return f"{decimal:.{places}f}"


def minimum_report(title, rows):
    margin, witness = min(rows)
    assert margin > claimed_uniform_margin, (title, margin, witness)
    print(f"{title}: {decimal_string(margin)}  [{witness}]")
    return margin


def check_frames_and_classification():
    low = set()
    high = set()
    for label, (u_axis, v_axis) in FRAMES.items():
        assert dot(u_axis, u_axis) == 1
        assert dot(v_axis, v_axis) == 1
        assert dot(u_axis, v_axis) == 0

        cosine, sine = u_axis
        assert cosine > 0
        assert abs(sine) <= cosine
        (low if abs(sine) <= low_sine else high).add(label)

    assert low == EXPECTED_LOW
    assert high == EXPECTED_HIGH
    return low, high


def wall_margins():
    rows = []
    coordinate_directions = ((F(1), F(0)), (F(0), F(1)))
    coordinate_names = ("x", "y")
    for label, center in CENTERS.items():
        for coordinate, (direction, name) in enumerate(
            zip(coordinate_directions, coordinate_names)
        ):
            support = directional_support(label, direction)
            rows.append(
                (center[coordinate] - support, f"Q{label} lower {name}-wall")
            )
            rows.append(
                (L - center[coordinate] - support, f"Q{label} upper {name}-wall")
            )
    return rows


def hit_margins():
    rows = []
    for label, owned_points in OWNED_GRID_POINTS.items():
        center = CENTERS[label]
        for index in owned_points:
            displacement = vector_sub(grid_point(index), center)
            for axis_index, axis in enumerate(FRAMES[label]):
                rows.append(
                    (
                        h - abs(dot(displacement, axis)),
                        f"Q{label}, P{index}, frame axis {axis_index}",
                    )
                )
    return rows


def miss_margins():
    rows = []
    grid = tuple(product(range(6), repeat=2))
    for label, owned_points in OWNED_GRID_POINTS.items():
        center = CENTERS[label]
        for index in grid:
            if index in owned_points:
                continue
            displacement = vector_sub(grid_point(index), center)
            frame_distance = max(
                abs(dot(displacement, axis)) for axis in FRAMES[label]
            )
            rows.append(
                (frame_distance - F(1, 2), f"Q{label} excludes P{index}")
            )
    return rows


def separation_margins():
    rows = []
    for left, right in combinations(CENTERS, 2):
        displacement = vector_sub(CENTERS[right], CENTERS[left])
        candidates = []
        for supplier in (left, right):
            for axis_index, axis in enumerate(FRAMES[supplier]):
                margin = (
                    abs(dot(displacement, axis))
                    - directional_support(left, axis)
                    - directional_support(right, axis)
                )
                candidates.append(
                    (margin, f"Q{supplier} frame axis {axis_index}")
                )
        margin, supplier = max(candidates)
        rows.append((margin, f"Q{left}--Q{right} via {supplier}"))
    return rows


def main():
    assert 0 < q[0] < d and 0 < q[1] < d
    low, high = check_frames_and_classification()

    print("exact V1/Q15-low eight-owner countermodel certified")
    minimum_report("minimum wall margin", wall_margins())
    minimum_report("minimum assigned-depth surplus", hit_margins())
    minimum_report("minimum nonowner-point miss margin", miss_margins())
    minimum_report("minimum pair separation margin", separation_margins())
    print(f"low labels (|sin(theta)| <= 1/20): {sorted(low)}")
    print(f"high labels (|sin(theta)| > 1/20): {sorted(high)}")
    print(f"all four margins exceed {claimed_uniform_margin}")


if __name__ == "__main__":
    main()
