#!/usr/bin/env python3
"""Exact certificate check for all local three-owner S(17) core models.

The displayed 17-domino board in ``doc/s17_4p6_lattice_defect.tex`` has
``binom(17, 3) = 680`` label triples.  This script proves the finite part of
the theorem that every one of them has a local, minimally positive-spanning
three-face model, uniformly for ``0 < r <= 23/600``.

There are two certificate families.

* A purely rational one-versus-two axis template certifies 653 triples with
  uniform wall, inset, and coordinate-separation margins of ``1/100``.
* The remaining 27 triples use fixed algebraic normals.  Rational outward
  intervals for square roots certify endpoint depth, walls, and one fixed
  signed separating axis for every pair at both endpoint depths.  All these
  inequalities are affine in ``h = 1/2-r``, so the endpoint checks cover the
  full interval.

Only Python's standard library is used.  A failed assertion invalidates the
certificate; successful output ends with ``all triples certified: 680``.
"""

from fractions import Fraction as F
from itertools import combinations, product
from math import comb, isqrt


L = F(23, 5)
d = F(23, 30)
rho = F(23, 600)
h0 = F(1, 2) - rho
h1 = F(1, 2)
q0 = d / 2

# The two grid endpoints of each label in the displayed owner array.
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

PHYSICAL_EDGES = {
    label: [(q0 + d * x, q0 + d * y) for x, y in endpoints]
    for label, endpoints in GRID_EDGES.items()
}


def axis_certificate(triple, axis, distinguished, sign):
    """Return a rational uniform axis certificate, or ``None``.

    The distinguished owner has active normal ``sign * e_axis`` and the
    other two have the antipodal normal.  The raw normals are perturbed
    symmetrically in the prose proof to obtain a minimal positive span.
    """

    wall = F(1, 2)
    inset_margin = F(1, 100)
    separation_margin = F(1, 100)
    hs = (h0, h1)

    active_centers = {}
    transverse_intervals = {}
    for label in triple:
        owner_sign = sign if label == distinguished else -sign
        values = [point[axis] for point in PHYSICAL_EDGES[label]]
        active_coordinate = max(values) if owner_sign > 0 else min(values)
        active_centers[label] = tuple(
            active_coordinate - owner_sign * h for h in hs
        )

        transverse_axis = 1 - axis
        interval = (
            max(
                wall,
                max(point[transverse_axis] for point in PHYSICAL_EDGES[label])
                - h0,
            )
            + inset_margin,
            min(
                L - wall,
                min(point[transverse_axis] for point in PHYSICAL_EDGES[label])
                + h0,
            )
            - inset_margin,
        )
        transverse_intervals[label] = interval

        if any(
            not wall + inset_margin <= value <= L - wall - inset_margin
            for value in active_centers[label]
        ):
            return None
        if interval[0] > interval[1]:
            return None

    transverse_requirements = []
    for left, right in combinations(triple, 2):
        separated_on_active_axis = any(
            min(
                direction
                * (active_centers[right][endpoint] - active_centers[left][endpoint])
                for endpoint in (0, 1)
            )
            >= 1 + separation_margin
            for direction in (1, -1)
        )
        if not separated_on_active_axis:
            transverse_requirements.append((left, right))

    # Orient each required transverse separation, then solve the resulting
    # difference constraints by longest-path relaxation.
    for bits in product((0, 1), repeat=len(transverse_requirements)):
        edges = [
            pair if bit == 0 else (pair[1], pair[0])
            for pair, bit in zip(transverse_requirements, bits)
        ]
        transverse_centers = {
            label: transverse_intervals[label][0] for label in triple
        }
        for _ in range(4):
            for left, right in edges:
                transverse_centers[right] = max(
                    transverse_centers[right],
                    transverse_centers[left] + 1 + separation_margin,
                )
        if all(
            transverse_centers[label] <= transverse_intervals[label][1]
            for label in triple
        ):
            return (
                axis,
                distinguished,
                sign,
                edges,
                transverse_centers,
            )
    return None


def check_axis_certificates():
    certificates = {}
    exceptions = []
    for triple in combinations(range(17), 3):
        certificate = next(
            (
                candidate
                for axis in (0, 1)
                for distinguished in triple
                for sign in (1, -1)
                if (
                    candidate := axis_certificate(
                        triple, axis, distinguished, sign
                    )
                )
                is not None
            ),
            None,
        )
        if certificate is None:
            exceptions.append(triple)
        else:
            certificates[triple] = certificate
    return certificates, exceptions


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


def vector_sub(left, right):
    return left[0] - right[0], left[1] - right[1]


def vector_scale(scalar, vector):
    return scalar * vector[0], scalar * vector[1]


root2, root3, root6, root99, root391, root399 = map(
    sqrt_iv, (2, 3, 6, 99, 391, 399)
)
cos15 = (root6 + root2) / 4
sin15 = (root6 - root2) / 4


def rotate_15_multiple(steps):
    cosine, sine = IV(1), IV(0)
    for _ in range(steps % 24):
        cosine, sine = (
            cosine * cos15 - sine * sin15,
            sine * cos15 + cosine * sin15,
        )
    return cosine, sine


SHAPE_CODES = {
    "a": (root399 / 20, IV(F(1, 20))),
    "b": (cos15, sin15),
    "c": (root3 / 2, IV(F(1, 2))),
    "d": (root2 / 2, root2 / 2),
    "e": (IV(F(3, 20)), root391 / 20),
    "f": (IV(F(1, 10)), root99 / 10),
    "g": (IV(F(1, 20)), root399 / 20),
}

# (unordered triple, ordered owners, theta in degrees, shape code,
#  tangent coordinates beta scaled by 10^6)
EXCEPTION_ROWS = [
    ((0, 6, 7), (0, 7, 6), 270, "g", (-150848, -183448, 435249)),
    ((0, 6, 16), (0, 6, 16), 90, "g", (171174, 413296, -132801)),
    ((0, 7, 15), (0, 7, 15), 270, "f", (-128381, -225800, -337643)),
    ((0, 11, 15), (0, 11, 15), 75, "a", (417180, -399182, 244213)),
    ((1, 2, 4), (1, 2, 4), 195, "a", (422320, 329744, 419993)),
    ((1, 2, 10), (1, 2, 10), 75, "a", (397755, 391528, 399103)),
    ((1, 4, 11), (1, 4, 11), 15, "g", (368424, -441145, 425896)),
    ((1, 9, 13), (1, 9, 13), 195, "f", (300074, 448815, 446835)),
    ((1, 9, 14), (1, 9, 14), 75, "g", (347497, 32948, 441143)),
    ((1, 10, 11), (1, 10, 11), 15, "g", (459009, -422155, 313997)),
    ((1, 10, 13), (10, 13, 1), 90, "f", (-128381, -225800, -337643)),
    ((2, 3, 4), (2, 3, 4), 0, "e", (-445361, -428987, 344475)),
    ((3, 4, 16), (3, 4, 16), 75, "a", (71624, 441122, -318292)),
    ((5, 8, 11), (5, 8, 11), 0, "d", (142666, 334872, -436994)),
    ((5, 8, 12), (8, 5, 12), 225, "d", (-449241, 130183, 135135)),
    ((5, 8, 15), (5, 8, 15), 0, "d", (143419, 440167, 266959)),
    ((5, 12, 15), (5, 12, 15), 0, "g", (161301, 136465, -401468)),
    ((6, 7, 15), (6, 7, 15), 105, "a", (435903, 433378, -54064)),
    ((6, 15, 16), (6, 15, 16), 45, "c", (-422491, 425771, -422622)),
    ((8, 11, 14), (8, 11, 14), 15, "a", (-275549, -152729, -441134)),
    ((8, 12, 14), (12, 8, 14), 90, "g", (183720, -456974, 192569)),
    ((8, 14, 15), (8, 14, 15), 15, "a", (-319615, -393270, 388440)),
    ((9, 10, 13), (9, 10, 13), 285, "f", (436267, 431002, -289467)),
    ((9, 10, 14), (10, 9, 14), 270, "g", (171174, 413296, -132801)),
    ((9, 11, 13), (9, 11, 13), 285, "a", (447525, 389539, 370884)),
    ((9, 11, 14), (9, 11, 14), 150, "b", (117307, 435917, 398754)),
    ((11, 12, 15), (11, 12, 15), 105, "f", (292609, 446729, 449773)),
]


def interval_point(grid_point):
    x, y = grid_point
    return IV(q0 + d * x), IV(q0 + d * y)


def check_exception_rows():
    endpoint_hs = (h0, h1)
    global_margin = F(99)

    for triple, ordered, theta, code, beta_integers in EXCEPTION_ROWS:
        assert tuple(sorted(triple)) == tuple(sorted(ordered))
        theta_cos, theta_sin = rotate_15_multiple(theta // 15)
        shape_cos, shape_sin = SHAPE_CODES[code]

        normals = [
            (theta_cos, theta_sin),
            (
                -shape_cos * theta_cos - shape_sin * theta_sin,
                -shape_cos * theta_sin + shape_sin * theta_cos,
            ),
            (
                -shape_cos * theta_cos + shape_sin * theta_sin,
                -shape_cos * theta_sin - shape_sin * theta_cos,
            ),
        ]
        tangents = [(-normal[1], normal[0]) for normal in normals]

        owner_data = []
        for index, (label, beta_integer) in enumerate(
            zip(ordered, beta_integers)
        ):
            first, second = map(interval_point, GRID_EDGES[label])
            projected_difference = dot(
                vector_sub(second, first), normals[index]
            )
            if projected_difference.lo > 0:
                active = second
                mate_vector = vector_sub(first, second)
            elif projected_difference.hi < 0:
                active = first
                mate_vector = vector_sub(second, first)
            else:
                assert triple == (2, 3, 4) and index == 0
                active = first  # The exact perpendicular tie uses P_31.
                mate_vector = vector_sub(second, first)

            mate_normal = dot(mate_vector, normals[index])
            if not (triple == (2, 3, 4) and index == 0):
                assert mate_normal.hi <= 0
            assert mate_normal.lo >= -2 * h0
            owner_data.append(
                (active, mate_vector, IV(F(beta_integer, 10**6)))
            )

        centers_at_endpoints = []
        row_margin = F(99)
        for h in endpoint_hs:
            centers = []
            for index, (active, mate_vector, beta) in enumerate(owner_data):
                row_margin = min(
                    row_margin,
                    h - beta.abs().hi,
                    h
                    - (
                        beta + dot(mate_vector, tangents[index])
                    ).abs().hi,
                )
                center = vector_sub(
                    vector_sub(
                        active, vector_scale(IV(h), normals[index])
                    ),
                    vector_scale(beta, tangents[index]),
                )
                centers.append(center)

                support = (
                    normals[index][0].abs() + normals[index][1].abs()
                ) / 2
                row_margin = min(
                    row_margin,
                    center[0].lo - support.hi,
                    L - support.hi - center[0].hi,
                    center[1].lo - support.hi,
                    L - support.hi - center[1].hi,
                )
            centers_at_endpoints.append(centers)

        for left, right in ((0, 1), (0, 2), (1, 2)):
            best_fixed_axis_margin = F(-99)
            for axis in (
                normals[left],
                tangents[left],
                normals[right],
                tangents[right],
            ):
                radius = (
                    dot(axis, normals[left]).abs()
                    + dot(axis, tangents[left]).abs()
                    + dot(axis, normals[right]).abs()
                    + dot(axis, tangents[right]).abs()
                ) / 2
                for direction in (-1, 1):
                    endpoint_margins = []
                    for centers in centers_at_endpoints:
                        separation = direction * dot(
                            vector_sub(centers[right], centers[left]), axis
                        )
                        endpoint_margins.append(separation.lo - radius.hi)
                    # The same signed frame axis must work at both h endpoints.
                    best_fixed_axis_margin = max(
                        best_fixed_axis_margin, min(endpoint_margins)
                    )
            row_margin = min(row_margin, best_fixed_axis_margin)

        assert row_margin > F(1, 500), (triple, float(row_margin))
        global_margin = min(global_margin, row_margin)

    return global_margin


def main():
    axis_certificates, axis_exceptions = check_axis_certificates()
    expected_exceptions = [row[0] for row in EXCEPTION_ROWS]

    assert len(axis_certificates) == 653
    assert axis_exceptions == expected_exceptions
    assert len(EXCEPTION_ROWS) == len(set(expected_exceptions)) == 27

    exceptional_margin = check_exception_rows()
    total = len(axis_certificates) + len(EXCEPTION_ROWS)
    assert total == comb(17, 3) == 680

    print(f"axis certificates: {len(axis_certificates)}")
    print(f"axis exceptions: {len(axis_exceptions)}")
    print(f"exceptional rows certified: {len(EXCEPTION_ROWS)}")
    print(f"exceptional global margin > 1/500: {exceptional_margin > F(1, 500)}")
    print(f"all triples certified: {total}")


if __name__ == "__main__":
    main()
