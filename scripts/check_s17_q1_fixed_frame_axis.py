#!/usr/bin/env python3
"""Exact Farkas check for the fixed-frame Q1 obstruction.

Fix the four square frames

* Q1 axis-parallel;
* Q2 at 30 degrees;
* Q10 at ``asin(1/10)``; and
* Q12 at ``acos(7/9) - pi/3``.

Suppose each square owns its displayed dimer to depth ``rho = 23/600``
inside the side-``23/5`` container.  This checker proves that Q1 cannot be
interior-disjoint from both Q2 and Q10.  No grid-point misses, active-core
face equalities, or other pairwise separations are used.

For each of the two relevant square pairs, the separating-axis theorem has
four unoriented frame-axis choices.  The owned dimer midpoints are interior
points, so their strict projection order fixes the sign of each axis.  This
leaves sixteen branches.  Each branch has a rationalized nonnegative Farkas
certificate.  Radical frame coefficients are enclosed by outward rational
intervals.  Rounding means the weighted variable coefficients need not
cancel literally; their exact worst-case contribution over

    q_x,q_y in [0,23/30],   every center coordinate in [0,23/5]

is added explicitly.  The resulting upper bound is strictly negative in
all sixteen branches.

Here ``q`` is the ordinary displayed-lattice phase, chosen in the standard
fundamental square ``[0,d]^2``.

Only Python's standard library is used.  A failed assertion invalidates the
certificate.
"""

from decimal import Decimal, localcontext
from fractions import Fraction as F
from math import isqrt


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

# qx,qy,z1x,z1y,z2x,z2y,z10x,z10y,z12x,z12y.
VARIABLES = (
    "qx", "qy", "z1x", "z1y", "z2x", "z2y",
    "z10x", "z10y", "z12x", "z12y",
)
INDEX = {name: index for index, name in enumerate(VARIABLES)}
UPPER_BOUNDS = (d, d) + (L,) * 8
# The q-box is the standard phase convention.  A contained square has its
# center in the container, so [0,L] is a valid (deliberately coarse) box for
# every center coordinate used in the residual correction.
ZERO_VECTOR = (F(0),) * len(VARIABLES)


class MQ:
    """An exact element of Q(sqrt(2), sqrt(3), sqrt(11))."""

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
                coefficient / denominator
                for coefficient in self.coefficients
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
        products = (
            self.lo * other.lo,
            self.lo * other.hi,
            self.hi * other.lo,
            self.hi * other.hi,
        )
        return IV(min(products), max(products))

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
    """A certified width-1e-20 enclosure of ``sqrt(integer)``."""

    scale = 10**20
    lower_integer = isqrt(integer * scale * scale)
    lower = F(lower_integer, scale)
    upper = F(lower_integer + 1, scale)
    assert lower * lower <= integer <= upper * upper
    return IV(lower, upper)


def dot(left, right):
    return left[0] * right[0] + left[1] * right[1]


def add_vectors(left, right):
    return tuple(as_iv(a) + b for a, b in zip(left, right))


def scale_vector(scalar, vector):
    return tuple(scalar * coordinate for coordinate in vector)


def vector(**entries):
    result = [IV(0) for _ in VARIABLES]
    for name, value in entries.items():
        result[INDEX[name]] = as_iv(value)
    return tuple(result)


def decimal_string(value, places=14):
    with localcontext() as context:
        context.prec = places + 20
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

a12 = (7 * root3 - 4 * root2) / 18
c12 = (7 + 4 * root6) / 18
assert a12.lo > 0
assert c12.lo > 0
exact_a12 = (7 * exact_root3 - 4 * exact_root2) / 18
exact_c12 = (7 + 4 * exact_root6) / 18

FRAMES = {
    1: ((IV(1), IV(0)), (IV(0), IV(1))),
    2: ((root3 / 2, IV(F(1, 2))), (IV(-F(1, 2)), root3 / 2)),
    10: ((root99 / 10, IV(F(1, 10))), (IV(-F(1, 10)), root99 / 10)),
    12: ((c12, -a12), (a12, c12)),
}

EXACT_FRAMES = {
    1: ((MQ(1), MQ(0)), (MQ(0), MQ(1))),
    2: (
        (exact_root3 / 2, MQ(F(1, 2))),
        (MQ(-F(1, 2)), exact_root3 / 2),
    ),
    10: (
        (exact_root99 / 10, MQ(F(1, 10))),
        (MQ(-F(1, 10)), exact_root99 / 10),
    ),
    12: (
        (exact_c12, -exact_a12),
        (exact_a12, exact_c12),
    ),
}

# In particular this audits the non-obvious identity
# ((7 sqrt(3)-4 sqrt(2))/18)^2
# + ((7+4 sqrt(6))/18)^2 = 1 exactly.
assert exact_a12 * exact_a12 + exact_c12 * exact_c12 == MQ(1)
for label, (first, second) in EXACT_FRAMES.items():
    assert dot(first, first) == MQ(1), label
    assert dot(second, second) == MQ(1), label
    assert dot(first, second) == MQ(0), label


def center_names(label):
    return f"z{label}x", f"z{label}y"


def support(label, direction):
    return sum((dot(axis, direction).abs() for axis in FRAMES[label]), IV(0)) / 2


class Row:
    """An affine margin ``constant + coefficients dot variables``."""

    def __init__(self, constant, coefficients):
        self.constant = as_iv(constant)
        self.coefficients = tuple(as_iv(value) for value in coefficients)
        assert len(self.coefficients) == len(VARIABLES)


ROWS = {}


def add_row(name, constant, coefficients):
    assert name not in ROWS
    ROWS[name] = Row(constant, coefficients)


def wall_and_depth_rows():
    ex = (IV(1), IV(0))
    ey = (IV(0), IV(1))
    for label in LABELS:
        zx, zy = center_names(label)
        radius_x = support(label, ex)
        radius_y = support(label, ey)
        add_row(f"wall[{label}].L", -radius_x, vector(**{zx: 1}))
        add_row(f"wall[{label}].R", IV(L) - radius_x, vector(**{zx: -1}))
        add_row(f"wall[{label}].B", -radius_y, vector(**{zy: 1}))
        add_row(f"wall[{label}].T", IV(L) - radius_y, vector(**{zy: -1}))

        for i, j in EDGES[label]:
            for axis_index, axis in enumerate(FRAMES[label]):
                point_projection = d * (i * axis[0] + j * axis[1])
                # '+' is h + axis dot (z - q - d(i,j)).
                plus = vector(
                    qx=-axis[0], qy=-axis[1],
                    **{zx: axis[0], zy: axis[1]},
                )
                add_row(
                    f"hit[{label},P{i}{j},a{axis_index}]+",
                    IV(h) - point_projection,
                    plus,
                )
                # '-' is h + axis dot (q + d(i,j) - z).
                minus = scale_vector(-1, plus)
                add_row(
                    f"hit[{label},P{i}{j},a{axis_index}]-",
                    IV(h) + point_projection,
                    minus,
                )


wall_and_depth_rows()


def midpoint(label):
    endpoints = EDGES[label]
    return tuple(
        d * F(endpoints[0][coordinate] + endpoints[1][coordinate], 2)
        for coordinate in (0, 1)
    )


def signed_pair_axes(left, right):
    """Return the four SAT axes, signed by interior midpoint order."""

    delta = tuple(b - a for a, b in zip(midpoint(left), midpoint(right)))
    result = []
    for owner in (left, right):
        for axis_index, base in enumerate(FRAMES[owner]):
            projection = dot(delta, base)
            assert projection.lo > 0 or projection.hi < 0
            axis = base if projection.lo > 0 else tuple(-x for x in base)
            assert dot(delta, axis).lo > 0
            result.append((owner, axis_index, axis))
    return tuple(result)


PAIR_AXES = {
    (1, 2): signed_pair_axes(1, 2),
    (1, 10): signed_pair_axes(1, 10),
}
assert all(len(axes) == 4 for axes in PAIR_AXES.values())


def separation_row(left, right, choice):
    _, _, axis = PAIR_AXES[(left, right)][choice]
    left_x, left_y = center_names(left)
    right_x, right_y = center_names(right)
    coefficients = vector(
        **{
            left_x: -axis[0],
            left_y: -axis[1],
            right_x: axis[0],
            right_y: axis[1],
        }
    )
    radius = support(left, axis) + support(right, axis)
    return Row(-radius, coefficients)


def branch_description(branch):
    descriptions = []
    for pair, choice in zip(((1, 2), (1, 10)), branch):
        owner, axis_index, _ = PAIR_AXES[pair][choice]
        descriptions.append(f"Q{owner}:a{axis_index}")
    return " / ".join(descriptions)


# Rationalized HiGHS duals.  Decimal strings are exact Fractions here; the
# verifier does not assume that their weighted coefficients cancel.
CERTIFICATES = {
    (0, 0): {
        "wall[10].R": "0.15018282550975065",
        "wall[12].L": "0.15018282550975065",
        "sep12": "0.15018282550975065",
        "sep110": "0.15018282550975065",
        "hit[12,P04,a0]-": "0.14015360783786526",
        "hit[2,P32,a0]+": "0.13006214210356970",
        "hit[2,P31,a1]-": "0.075091412754875311",
        "hit[12,P03,a1]-": "0.053961535264687215",
    },
    (0, 1): {
        "hit[10,P53,a1]-": "0.30127492632905600",
        "hit[1,P43,a1]+": "0.29976476681263320",
        "sep110": "0.29976476681263320",
        "wall[10].R": "0.030127492632905602",
        "wall[12].L": "0.030127492632905602",
        "hit[12,P04,a0]-": "0.028115576952813963",
        "hit[12,P03,a1]-": "0.010824977827052464",
    },
    (0, 2): {
        "wall[10].R": "0.14642624263203335",
        "wall[12].L": "0.14642624263203335",
        "sep110": "0.14569227188159894",
        "sep12": "0.14496198020571302",
        "hit[12,P04,a0]-": "0.13664788977944556",
        "hit[2,P32,a0]+": "0.12554075744104443",
        "hit[2,P31,a1]-": "0.072480990102856496",
        "hit[12,P03,a1]-": "0.052611773873911541",
        "hit[10,P53,a1]-": "0.014642624263203334",
        "hit[1,P43,a1]+": "0.014569227188159894",
    },
    (0, 3): {
        "hit[10,P53,a1]-": "0.32310308856531583",
        "sep110": "0.32310308856531583",
        "hit[1,P43,a1]+": "0.32148351401283687",
        "hit[1,P42,a0]-": "0.032310308856531585",
    },
    (1, 0): {
        "hit[1,P42,a1]-": "0.29708629022101113",
        "sep12": "0.29708629022101113",
        "hit[2,P32,a1]+": "0.25728427444747209",
        "hit[2,P32,a0]+": "0.14854314511050554",
    },
    (1, 1): {
        "hit[10,P53,a1]-": "0.21374803656325927",
        "sep12": "0.21267661108664943",
        "sep110": "0.21267661108664943",
        "hit[2,P32,a1]+": "0.18418334799182159",
        "hit[2,P32,a0]+": "0.10633830554332468",
        "wall[10].R": "0.021374803656325929",
        "wall[12].L": "0.021374803656325908",
        "hit[12,P04,a0]-": "0.019947393046387783",
        "hit[12,P03,a1]-": "0.0076800873692558806",
    },
    (1, 2): {
        "hit[1,P42,a1]-": "0.29708629022101113",
        "sep12": "0.29708629022101113",
        "hit[2,P32,a1]+": "0.25728427444747209",
        "hit[2,P32,a0]+": "0.14854314511050554",
    },
    (1, 3): {
        "hit[10,P53,a1]-": "0.22450894296175275",
        "sep110": "0.22450894296175275",
        "sep12": "0.22338357776503071",
        "hit[2,P32,a1]+": "0.19345585313277325",
        "hit[2,P32,a0]+": "0.11169178888251531",
        "hit[1,P42,a0]-": "0.022450894296175278",
    },
    (2, 0): {
        "hit[2,P32,a0]+": "0.16083799954699946",
        "sep12": "0.16083799954699943",
        "wall[12].L": "0.13928979350157158",
        "wall[10].R": "0.13928979350157156",
        "sep110": "0.13928979350157156",
        "hit[12,P04,a0]-": "0.12998801312983041",
        "hit[1,P42,a1]-": "0.08041899977349970",
        "hit[12,P03,a1]-": "0.050047607497956274",
    },
    (2, 1): {
        "hit[10,P53,a1]-": "0.30127492632905600",
        "hit[1,P43,a1]+": "0.29976476681263320",
        "sep110": "0.29976476681263320",
        "wall[10].R": "0.030127492632905602",
        "wall[12].L": "0.030127492632905602",
        "hit[12,P04,a0]-": "0.028115576952813963",
        "hit[12,P03,a1]-": "0.010824977827052464",
    },
    (2, 2): {
        "sep12": "0.15997338845835427",
        "hit[2,P32,a0]+": "0.15997338845835424",
        "wall[10].R": "0.13994042256001124",
        "wall[12].L": "0.13994042256001121",
        "sep110": "0.13923896239060299",
        "hit[12,P04,a0]-": "0.13059519314255794",
        "hit[1,P42,a1]-": "0.066062797990116814",
        "hit[12,P03,a1]-": "0.050281382183990135",
        "hit[10,P53,a1]-": "0.013994042256001123",
    },
    (2, 3): {
        "hit[10,P53,a1]-": "0.32310308856531583",
        "sep110": "0.32310308856531583",
        "hit[1,P43,a1]+": "0.32148351401283687",
        "hit[1,P42,a0]-": "0.032310308856531585",
    },
    (3, 0): {
        "sep12": "0.29708629022101118",
        "hit[2,P32,a1]+": "0.29708629022101102",
        "hit[1,P42,a1]-": "0.25728427444747215",
        "hit[1,P42,a0]+": "0.14854314511050556",
    },
    (3, 1): {
        "hit[2,P32,a1]+": "0.23129663095192032",
        "sep12": "0.23129663095192030",
        "hit[10,P53,a1]-": "0.20131787673280199",
        "sep110": "0.20030875821411709",
        "hit[1,P42,a0]+": "0.11564831547596013",
        "wall[10].R": "0.020131787673280201",
    },
    (3, 2): {
        "sep12": "0.29708629022101118",
        "hit[2,P32,a1]+": "0.29708629022101102",
        "hit[1,P42,a1]-": "0.25728427444747215",
        "hit[1,P42,a0]+": "0.14854314511050556",
    },
    (3, 3): {
        "hit[2,P32,a1]+": "0.24074702463697178",
        "sep12": "0.24074702463697176",
        "hit[10,P53,a1]-": "0.20954338863556340",
        "sep110": "0.20954338863556340",
        "hit[1,P42,a0]+": "0.099419173454929524",
    },
}

assert set(CERTIFICATES) == {(left, right) for left in range(4) for right in range(4)}


def verify_branch(branch, certificate):
    local_rows = dict(ROWS)
    local_rows["sep12"] = separation_row(1, 2, branch[0])
    local_rows["sep110"] = separation_row(1, 10, branch[1])

    constant = IV(0)
    coefficients = tuple(IV(0) for _ in VARIABLES)
    total_weight = F(0)
    for name, weight_text in certificate.items():
        weight = F(weight_text)
        assert weight > 0
        row = local_rows[name]
        total_weight += weight
        constant += weight * row.constant
        coefficients = add_vectors(
            coefficients, scale_vector(weight, row.coefficients)
        )

    # All variables have lower bound zero.  This is the exact maximum of the
    # residual affine variable term over the stated coordinate box, using
    # interval upper coefficients conservatively.
    residual_correction = sum(
        max(F(0), coefficient.hi) * upper
        for coefficient, upper in zip(coefficients, UPPER_BOUNDS)
    )
    weighted_upper = constant.hi + residual_correction
    assert weighted_upper < 0, (
        branch,
        weighted_upper,
        constant.lo,
        constant.hi,
        residual_correction,
    )
    uniform_margin_upper = weighted_upper / total_weight
    return uniform_margin_upper, residual_correction


def main():
    results = []
    print("fixed-frame Q1: 16 exact Farkas branches")
    for branch in sorted(CERTIFICATES):
        margin, correction = verify_branch(branch, CERTIFICATES[branch])
        results.append((margin, branch))
        print(
            f"branch {branch} ({branch_description(branch)}): "
            f"uniform-margin upper "
            f"{decimal_string(margin)}; exact residual correction "
            f"{correction}"
        )

    weakest_margin, weakest_branch = max(results)
    assert weakest_margin < -F(1, 100)
    print(
        f"weakest branch {weakest_branch} "
        f"({branch_description(weakest_branch)}): "
        f"{decimal_string(weakest_margin)}"
    )
    print("all 16 fixed-frame branches certified infeasible")


if __name__ == "__main__":
    main()
