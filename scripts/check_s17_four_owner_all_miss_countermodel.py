#!/usr/bin/env python3
"""Exact alternative-frame countermodel to four-owner chart localization.

Use the side-``23/5`` container, grid spacing ``d = 23/30``, ordinary phase
``q``, and depth target ``rho = 23/600``.  This checker gives four contained,
pairwise interior-disjoint unit squares Q1,Q2,Q10,Q12 such that

* Q1 owns P42,P43 to depth greater than rho;
* Q2 owns P31,P32 to depth greater than rho;
* Q10 owns P53,P54 to depth greater than rho;
* Q12 owns P03,P04 to depth greater than rho; and
* each square strictly misses all other 34 points of the displayed 6x6 grid.

Nevertheless Q1, Q10, and Q12 are axis-parallel, while Q2 has the rational
frame

    u2 = (165/173, 52/173),   v2 = (-52/173, 165/173).

Thus the all-nonowner-miss four-square subsystem has a distant open chart,
not a localization to the previously certified
``30 degrees / asin(1/10) / -21.057... degrees`` chart.  Every calculation
below is exact rational arithmetic.  A failed assertion invalidates the
countermodel.
"""

from decimal import Decimal, localcontext
from fractions import Fraction as F


if not __debug__:
    raise RuntimeError("countermodel assertions require Python without -O")


L = F(23, 5)
d = F(23, 30)
rho = F(23, 600)
h = F(1, 2) - rho

LABELS = (1, 2, 10, 12)
EDGES = {
    1: ((4, 2), (4, 3)),
    2: ((3, 1), (3, 2)),
    10: ((5, 3), (5, 4)),
    12: ((0, 3), (0, 4)),
}
q = (F(2373, 10000), F(23, 60))
CENTERS = {
    1: (F(3096011, 1000000), F(2375674, 1000000)),
    2: (F(2182583, 1000000), F(1515218, 1000000)),
    10: (F(4098670, 1000000), F(3142086, 1000000)),
    12: (F(501330, 1000000), F(3142076, 1000000)),
}

EX = (F(1), F(0))
EY = (F(0), F(1))
FRAMES = {
    1: (EX, EY),
    2: ((F(165, 173), F(52, 173)), (F(-52, 173), F(165, 173))),
    10: (EX, EY),
    12: (EX, EY),
}


def dot(left, right):
    return left[0] * right[0] + left[1] * right[1]


def add(left, right):
    return left[0] + right[0], left[1] + right[1]


def subtract(left, right):
    return left[0] - right[0], left[1] - right[1]


def point(i, j):
    return add(q, (d * i, d * j))


def support(label, direction):
    u, v = FRAMES[label]
    return (abs(dot(u, direction)) + abs(dot(v, direction))) / 2


def wall_margins():
    result = []
    for label in LABELS:
        x, y = CENTERS[label]
        radius_x = support(label, EX)
        radius_y = support(label, EY)
        result.extend(
            (x - radius_x, L - x - radius_x, y - radius_y, L - y - radius_y)
        )
    return result


def owned_depth_margins():
    result = []
    for label in LABELS:
        center = CENTERS[label]
        for i, j in EDGES[label]:
            offset = subtract(point(i, j), center)
            for axis in FRAMES[label]:
                result.append(h - abs(dot(offset, axis)))
    return result


def nonowner_miss_margins():
    result = []
    for label in LABELS:
        center = CENTERS[label]
        owned = set(EDGES[label])
        count = 0
        for i in range(6):
            for j in range(6):
                if (i, j) in owned:
                    continue
                offset = subtract(point(i, j), center)
                result.append(
                    max(abs(dot(offset, axis)) for axis in FRAMES[label])
                    - F(1, 2)
                )
                count += 1
        assert count == 34
    assert len(result) == 4 * 34
    return result


def pairwise_separation_margins():
    result = []
    for left_index, left in enumerate(LABELS):
        for right in LABELS[left_index + 1 :]:
            delta = subtract(CENTERS[right], CENTERS[left])
            axes = FRAMES[left] + FRAMES[right]
            result.append(
                max(
                    abs(dot(delta, axis))
                    - support(left, axis)
                    - support(right, axis)
                    for axis in axes
                )
            )
    assert len(result) == 6
    return result


def decimal_string(value, places=15):
    with localcontext() as context:
        context.prec = places + 30
        decimal = Decimal(value.numerator) / Decimal(value.denominator)
    return f"{decimal:.{places}f}"


def report_minimum(name, margins):
    minimum = min(margins)
    assert minimum > 0, (name, minimum)
    print(f"{name}: {minimum} = {decimal_string(minimum)}")
    return minimum


def main():
    assert 0 < q[0] < d and 0 < q[1] < d
    assert 165 * 165 + 52 * 52 == 173 * 173
    for label, (u, v) in FRAMES.items():
        assert dot(u, u) == 1, label
        assert dot(v, v) == 1, label
        assert dot(u, v) == 0, label

    minima = (
        report_minimum("container-wall margin", wall_margins()),
        report_minimum("owned-depth reserve beyond rho", owned_depth_margins()),
        report_minimum("nonowner-grid miss margin", nonowner_miss_margins()),
        report_minimum(
            "pairwise separating-axis margin", pairwise_separation_margins()
        ),
    )
    print(f"overall strict margin: {decimal_string(min(minima))}")
    print("exact four-owner all-miss alternative chart certified")


if __name__ == "__main__":
    main()
