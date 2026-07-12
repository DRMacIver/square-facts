#!/usr/bin/env python3
"""Certify the exact six-owner shallow-core model for the S(17) board.

The model consists of the balanced active core ``Q2,Q5,Q12`` and the three
outside owners ``Q7,Q13,Q10`` recruited by the adaptive pressure blocks.  It
is a local countermodel: it realizes six mutually interior-disjoint unit
squares, not a packing of all seventeen squares.

Every equality is verified in the exact field
``Q(sqrt(2),sqrt(3),sqrt(11))``; outward rational intervals certify the strict
inequalities.  The checker verifies containment, the owned-dimer depths,
strict exclusion of every other *assigned* grid point, all fifteen
separating-axis tests, the tilt charges, and the exact positive balance of the
three active core faces.  The two unassigned holes P22 and P50 are tested and
reported separately.

Only Python's standard library is used.  A failed assertion invalidates the
certificate.
"""

from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import combinations
from math import isqrt


L = F(23, 5)
d = F(23, 30)
rho = F(23, 600)
h = F(1, 2) - rho
q0 = (d / 2, d / 2)
eta_sine = F(1, 20)
strong_sine = F(1, 10)
claimed_strict_margin = F(1, 3000)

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

OWNED = {label: GRID_EDGES[label] for label in (2, 5, 7, 10, 12, 13)}
HOLES = {(2, 2), (5, 0)}
ASSIGNED = {point for edge in GRID_EDGES.values() for point in edge}
assert ASSIGNED == {
    (i, j) for i in range(6) for j in range(6)
} - HOLES


class MQ:
    """An exact element of Q(sqrt(2), sqrt(3), sqrt(11)).

    Coefficients are indexed by a three-bit mask.  A set bit contributes
    one factor of the corresponding square root.  This small exact shadow
    algebra is used for every equality in the certificate; intervals are
    reserved for strict inequalities.
    """

    RADICANDS = (2, 3, 11)

    def __init__(self, value=0, coefficients=None):
        if coefficients is None:
            self.coefficients = (F(value),) + (F(0),) * 7
        else:
            assert len(coefficients) == 8
            self.coefficients = tuple(map(F, coefficients))

    @classmethod
    def root(cls, index):
        coefficients = [F(0)] * 8
        coefficients[1 << index] = F(1)
        return cls(coefficients=coefficients)

    def __add__(self, other):
        other = as_mq(other)
        return MQ(
            coefficients=tuple(
                left + right
                for left, right in zip(self.coefficients, other.coefficients)
            )
        )

    __radd__ = __add__

    def __neg__(self):
        return MQ(coefficients=tuple(-value for value in self.coefficients))

    def __sub__(self, other):
        return self + (-as_mq(other))

    def __rsub__(self, other):
        return as_mq(other) - self

    def __mul__(self, other):
        other = as_mq(other)
        result = [F(0)] * 8
        for left_mask, left in enumerate(self.coefficients):
            if left == 0:
                continue
            for right_mask, right in enumerate(other.coefficients):
                if right == 0:
                    continue
                common = left_mask & right_mask
                rational_factor = 1
                for index, radicand in enumerate(self.RADICANDS):
                    if common & (1 << index):
                        rational_factor *= radicand
                result[left_mask ^ right_mask] += (
                    left * right * rational_factor
                )
        return MQ(coefficients=result)

    __rmul__ = __mul__

    def __truediv__(self, denominator):
        denominator = F(denominator)
        return MQ(
            coefficients=tuple(
                coefficient / denominator for coefficient in self.coefficients
            )
        )

    def __eq__(self, other):
        return self.coefficients == as_mq(other).coefficients


def as_mq(value):
    return value if isinstance(value, MQ) else MQ(value)


class IV:
    """Closed rational interval with outward arithmetic."""

    def __init__(self, lo, hi=None):
        self.lo = F(lo)
        self.hi = F(lo if hi is None else hi)
        assert self.lo <= self.hi

    def __add__(self, other):
        other = as_iv(other)
        return IV(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return IV(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-as_iv(other))

    def __rsub__(self, other):
        return as_iv(other) - self

    def __mul__(self, other):
        other = as_iv(other)
        values = (
            self.lo * other.lo,
            self.lo * other.hi,
            self.hi * other.lo,
            self.hi * other.hi,
        )
        return IV(min(values), max(values))

    __rmul__ = __mul__

    def __truediv__(self, denominator):
        return self * F(1, denominator)

    def abs(self):
        if self.lo >= 0:
            return self
        if self.hi <= 0:
            return -self
        return IV(0, max(-self.lo, self.hi))

    def contains(self, value):
        return self.lo <= value <= self.hi


def as_iv(value):
    return value if isinstance(value, IV) else IV(value)


def sqrt_iv(integer):
    """A certified width-1e-18 enclosure of ``sqrt(integer)``."""

    scale = 10**18
    lower_integer = isqrt(integer * scale * scale)
    lower = F(lower_integer, scale)
    upper = F(lower_integer + 1, scale)
    assert lower * lower <= integer <= upper * upper
    return IV(lower, upper)


def dot(left, right):
    return left[0] * right[0] + left[1] * right[1]


def sub(left, right):
    return left[0] - right[0], left[1] - right[1]


def scale(scalar, vector):
    return scalar * vector[0], scalar * vector[1]


def perp(vector):
    return -vector[1], vector[0]


def rotate_210(vector):
    """Rotate by 210 degrees, using cos=-sqrt(3)/2 and sin=-1/2."""

    x, y = vector
    cosine, sine = -root3 / 2, IV(-F(1, 2))
    return cosine * x - sine * y, sine * x + cosine * y


def grid_point(index):
    i, j = index
    return q0[0] + d * i, q0[1] + d * j


def decimal_string(value, places=16):
    with localcontext() as context:
        context.prec = places + 12
        result = Decimal(value.numerator) / Decimal(value.denominator)
    return f"{result:.{places}f}"


root2 = sqrt_iv(2)
root3 = sqrt_iv(3)
root6 = sqrt_iv(6)
root99 = sqrt_iv(99)
exact_root2 = MQ.root(0)
exact_root3 = MQ.root(1)
exact_root11 = MQ.root(2)
exact_root6 = exact_root2 * exact_root3
exact_root99 = 3 * exact_root11

# The exact unit-vector identities behind the interval frames.
assert F(3, 4) + F(1, 4) == 1
assert F(7, 9) ** 2 + F(32, 81) == 1
assert F(99, 100) + F(1, 100) == 1

c_epsilon = F(7, 9)
s_epsilon = 4 * root2 / 9

NORMALS = {
    2: rotate_210((IV(1), IV(0))),
    5: rotate_210((-c_epsilon, s_epsilon)),
    12: rotate_210((-c_epsilon, -s_epsilon)),
}

ACTIVE = {2: (3, 1), 5: (1, 5), 12: (0, 4)}
BETA = {2: F(21, 100), 5: F(27, 100), 12: F(23, 50)}

FRAMES = {}
CENTERS = {}
for label in (2, 5, 12):
    normal = NORMALS[label]
    tangent = perp(normal)
    FRAMES[label] = (normal, tangent)
    active = grid_point(ACTIVE[label])
    CENTERS[label] = sub(
        sub(active, scale(h, normal)), scale(BETA[label], tangent)
    )

# The three recruits have tilt exactly asin(1/10).
recruit_u = (root99 / 10, IV(F(1, 10)))
recruit_v = perp(recruit_u)
recruit_support = (root99 + 1) / 20
FRAMES.update({label: (recruit_u, recruit_v) for label in (7, 10, 13)})
CENTERS.update(
    {
        7: (IV(d), recruit_support),
        13: (IV(5 * d), IV(L) - recruit_support),
        10: (IV(L) - recruit_support, IV(4 * d)),
    }
)

LABELS = tuple(CENTERS)
assert set(LABELS) == {2, 5, 7, 10, 12, 13}


def rotate_210_exact(vector):
    x, y = vector
    cosine, sine = -exact_root3 / 2, MQ(-F(1, 2))
    return cosine * x - sine * y, sine * x + cosine * y


exact_s_epsilon = 4 * exact_root2 / 9
EXACT_NORMALS = {
    2: rotate_210_exact((MQ(1), MQ(0))),
    5: rotate_210_exact((-c_epsilon, exact_s_epsilon)),
    12: rotate_210_exact((-c_epsilon, -exact_s_epsilon)),
}
EXACT_FRAMES = {}
EXACT_CENTERS = {}
for label in (2, 5, 12):
    normal = EXACT_NORMALS[label]
    tangent = perp(normal)
    EXACT_FRAMES[label] = (normal, tangent)
    active = grid_point(ACTIVE[label])
    EXACT_CENTERS[label] = sub(
        sub(active, scale(h, normal)), scale(BETA[label], tangent)
    )

exact_recruit_u = (exact_root99 / 10, MQ(F(1, 10)))
exact_recruit_v = perp(exact_recruit_u)
exact_recruit_support = (exact_root99 + 1) / 20
EXACT_FRAMES.update(
    {label: (exact_recruit_u, exact_recruit_v) for label in (7, 10, 13)}
)
EXACT_CENTERS.update(
    {
        7: (MQ(d), exact_recruit_support),
        13: (MQ(5 * d), MQ(L) - exact_recruit_support),
        10: (MQ(L) - exact_recruit_support, MQ(4 * d)),
    }
)
assert set(EXACT_CENTERS) == set(CENTERS)


def support(label, direction):
    """Interval support radius of a unit square in ``direction``."""

    return sum((dot(direction, axis).abs() for axis in FRAMES[label]), IV(0)) / 2


def frame_coordinates(label, point):
    displacement = sub(point, CENTERS[label])
    return tuple(dot(displacement, axis) for axis in FRAMES[label])


def check_frames():
    for label, (exact_first, exact_second) in EXACT_FRAMES.items():
        assert dot(exact_first, exact_first) == 1, label
        assert dot(exact_second, exact_second) == 1, label
        assert dot(exact_first, exact_second) == 0, label

        first, second = FRAMES[label]
        assert dot(first, first).contains(1), label
        assert dot(second, second).contains(1), label
        assert dot(first, second).contains(0), label


def check_active_faces():
    """Check the intended exact h-face and beta-tangent equations."""

    for label in (2, 5, 12):
        exact_displacement = sub(
            grid_point(ACTIVE[label]), EXACT_CENTERS[label]
        )
        exact_coordinates = tuple(
            dot(exact_displacement, axis) for axis in EXACT_FRAMES[label]
        )
        assert exact_coordinates == (MQ(h), MQ(BETA[label])), (
            label,
            exact_coordinates,
        )

        coordinates = frame_coordinates(label, grid_point(ACTIVE[label]))
        assert coordinates[0].contains(h), (label, coordinates[0].lo, coordinates[0].hi)
        assert coordinates[1].contains(BETA[label]), (
            label,
            coordinates[1].lo,
            coordinates[1].hi,
        )


def wall_rows():
    strict = []
    equalities = {(7, "lower-y"), (13, "upper-y"), (10, "upper-x")}
    # Since 3 < sqrt(11) < 4, the coordinate support of the recruit frame is
    # exactly (3 sqrt(11) + 1)/20.  The centers were defined with precisely
    # this algebraic support, so these are exact wall contacts.
    assert 3 * 3 < 11 < 4 * 4
    assert (
        exact_recruit_u[0] - exact_recruit_v[0]
    ) / 2 == exact_recruit_support
    assert (
        exact_recruit_u[1] + exact_recruit_v[1]
    ) / 2 == exact_recruit_support
    assert EXACT_CENTERS[7][1] == exact_recruit_support
    assert MQ(L) - EXACT_CENTERS[13][1] == exact_recruit_support
    assert MQ(L) - EXACT_CENTERS[10][0] == exact_recruit_support
    directions = ((IV(1), IV(0)), (IV(0), IV(1)))
    for label in LABELS:
        for coordinate, (direction, name) in enumerate(zip(directions, ("x", "y"))):
            radius = support(label, direction)
            candidates = (
                (CENTERS[label][coordinate] - radius, f"Q{label} lower-{name}"),
                (IV(L) - CENTERS[label][coordinate] - radius, f"Q{label} upper-{name}"),
            )
            for interval, witness in candidates:
                side = witness.split()[-1]
                if (label, side) in equalities:
                    assert interval.contains(0), (witness, interval.lo, interval.hi)
                else:
                    assert interval.lo > 0, (witness, interval.lo, interval.hi)
                    strict.append((interval.lo, witness))
    return strict


def owned_depth_rows():
    strict = []
    for label, endpoints in OWNED.items():
        for endpoint in endpoints:
            coordinates = frame_coordinates(label, grid_point(endpoint))
            for axis_index, coordinate in enumerate(coordinates):
                margin = IV(h) - coordinate.abs()
                intended_equality = (
                    label in ACTIVE
                    and endpoint == ACTIVE[label]
                    and axis_index == 0
                )
                witness = f"Q{label} P{endpoint[0]}{endpoint[1]} depth-axis-{axis_index}"
                if intended_equality:
                    assert margin.contains(0), (witness, margin.lo, margin.hi)
                else:
                    assert margin.lo > 0, (witness, margin.lo, margin.hi)
                    strict.append((margin.lo, witness))
    return strict


def assigned_miss_rows():
    strict = []
    for label, endpoints in OWNED.items():
        for index in sorted(ASSIGNED - set(endpoints)):
            coordinates = frame_coordinates(label, grid_point(index))
            frame_distance_lower = max(coordinate.abs().lo for coordinate in coordinates)
            margin = frame_distance_lower - F(1, 2)
            witness = f"Q{label} excludes assigned P{index[0]}{index[1]}"
            assert margin > 0, (witness, margin)
            strict.append((margin, witness))
    return strict


def hole_report():
    reports = []
    strict = []
    for index in sorted(HOLES):
        classifications = []
        for label in LABELS:
            coordinates = tuple(
                coordinate.abs()
                for coordinate in frame_coordinates(label, grid_point(index))
            )
            if all(coordinate.hi < F(1, 2) for coordinate in coordinates):
                status = "interior"
            elif any(coordinate.lo > F(1, 2) for coordinate in coordinates):
                status = "outside"
            else:
                status = "boundary-or-unresolved"
            assert status != "boundary-or-unresolved", (index, label, coordinates)
            classifications.append((label, status))
            if status == "outside":
                margin = max(coordinate.lo for coordinate in coordinates) - F(1, 2)
                strict.append((margin, f"Q{label} excludes hole P{index[0]}{index[1]}"))
        reports.append((index, classifications))
    return reports, strict


def separation_rows():
    strict = []
    for left, right in combinations(LABELS, 2):
        displacement = sub(CENTERS[right], CENTERS[left])
        candidates = []
        for supplier in (left, right):
            for axis_index, axis in enumerate(FRAMES[supplier]):
                projected_lower = dot(displacement, axis).abs().lo
                margin = (
                    projected_lower
                    - support(left, axis).hi
                    - support(right, axis).hi
                )
                candidates.append(
                    (margin, f"Q{supplier} frame-axis-{axis_index}")
                )
        margin, supplier = max(candidates)
        witness = f"Q{left}--Q{right} via {supplier}"
        assert margin > 0, (witness, margin)
        strict.append((margin, witness))
    assert len(strict) == 15
    return strict


def tilt_and_charge_rows():
    strict = []
    tilt_lower = {}
    for label, (axis, _) in FRAMES.items():
        tilt_lower[label] = min(axis[0].abs().lo, axis[1].abs().lo)
        assert tilt_lower[label] >= strong_sine, (label, tilt_lower[label])
        assert tilt_lower[label] > eta_sine, (label, tilt_lower[label])
        strict.append((tilt_lower[label] - eta_sine, f"Q{label} above H1 threshold"))
        if label in (2, 5, 12):
            strict.append(
                (tilt_lower[label] - strong_sine, f"Q{label} above H2 threshold")
            )

    # Check the three exact core tilt formulae used in the prose argument.
    assert tilt_lower[2] == F(1, 2)
    q5_formula = (4 * root6 - 7) / 18
    q12_formula = (7 * root3 - 4 * root2) / 18
    assert q5_formula.lo > strong_sine
    assert q12_formula.lo > strong_sine

    high = set(LABELS)
    complete_lines = {
        "C1": {7, 6, 15, 8, 5},
        "R1": {0, 6, 2, 3, 4},
        "C3": {16, 2, 11, 9, 14},
        "R3": {12, 15, 11, 1, 10},
    }
    pressure_blocks = {
        "E1": {16, 6, 9, 13},
        "E2": {7, 8, 11, 14},
        "E3": {0, 15, 1, 10},
        "E4": {12, 2, 3, 4},
    }
    complete_hits = {
        name: tuple(sorted(labels & high))
        for name, labels in complete_lines.items()
    }
    pressure_hits = {
        name: tuple(sorted(labels & high))
        for name, labels in pressure_blocks.items()
    }
    assert all(complete_hits.values())
    assert all(pressure_hits.values())
    return strict, complete_hits, pressure_hits


def check_exact_balance():
    """Verify the exact positive balance before applying the common rotation."""

    raw_weights = (F(14, 9), F(1), F(1))
    # In the unrotated frame the normals are
    # (1,0), (-7/9,+4sqrt(2)/9), (-7/9,-4sqrt(2)/9).
    assert raw_weights[0] - F(7, 9) - F(7, 9) == 0
    # The two radical y-components cancel identically by opposite signs.

    normalized = {2: F(7, 16), 5: F(9, 32), 12: F(9, 32)}
    assert sum(normalized.values()) == 1
    assert normalized[2] / normalized[5] == F(14, 9)
    exact_balance = tuple(
        sum(
            (
                normalized[label] * EXACT_NORMALS[label][coordinate]
                for label in normalized
            ),
            MQ(0),
        )
        for coordinate in (0, 1)
    )
    assert exact_balance == (MQ(0), MQ(0))
    interval_balance = tuple(
        sum((normalized[label] * NORMALS[label][coordinate] for label in normalized), IV(0))
        for coordinate in (0, 1)
    )
    assert all(component.contains(0) for component in interval_balance)
    return normalized


def minimum_report(title, rows):
    margin, witness = min(rows)
    print(f"{title}: {decimal_string(margin)}  [{witness}]")
    return margin, witness


def main():
    check_frames()
    check_active_faces()
    balance = check_exact_balance()

    categories = {
        "strict wall margin": wall_rows(),
        "nonactive owned-depth margin": owned_depth_rows(),
        "assigned nonowner miss margin": assigned_miss_rows(),
        "pairwise SAT margin": separation_rows(),
    }
    tilt_rows, complete_hits, pressure_hits = tilt_and_charge_rows()
    categories["strict tilt-threshold margin"] = tilt_rows

    holes, hole_rows = hole_report()
    categories["hole exclusion margin"] = hole_rows
    all_strict = []
    for title, rows in categories.items():
        minimum_report(title, rows)
        all_strict.extend(rows)
    overall_margin, overall_witness = minimum_report(
        "minimum certified strict margin", all_strict
    )
    assert overall_margin > claimed_strict_margin, (
        overall_margin,
        overall_witness,
        claimed_strict_margin,
    )

    print("holes (unassigned, explicitly tested):")
    for index, classifications in holes:
        inside = [label for label, status in classifications if status == "interior"]
        outside = [label for label, status in classifications if status == "outside"]
        print(f"  P{index[0]}{index[1]}: interior={inside}; outside={outside}")
    print(f"exact normalized balance weights: {balance}")
    print(f"complete-line H2 hits: {complete_hits}")
    print(f"pressure-block H1 hits: {pressure_hits}")
    print("six-owner shallow-core model certified")


if __name__ == "__main__":
    main()
