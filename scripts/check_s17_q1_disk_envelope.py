#!/usr/bin/env python3
"""Certify the robust Q1-versus-(Q2,Q10) disk-envelope obstruction.

Put ``d = 23/30``, ``rho = d/20``, and let the displayed phase be
``q0 = (d/2,d/2)``.  The exact six-owner shallow model has the two centers

    z2  = ((3094 + 277 sqrt(3))/1200,
           (1657 + 126 sqrt(3))/1200),
    z10 = ((91 - sqrt(99))/20, 46/15).

If Q1 owns P42 and P43 to depth rho and its reduced tilt has
``|sin(theta)| <= 1/20``, its center, after translating the phase back to
q0, lies in the union of two trapezoids described below.  This checker clips
those trapezoids by the exact rational line

    5 x + 7 y = 1689/50

and certifies that the lower part lies in the radius-19/20 disk about z2,
while the upper part lies in the radius-19/20 disk about z10.  Consequently
the obstruction survives any perturbations satisfying

    |q-q0|_2 + max(|z2-z2_exact|_2, |z10-z10_exact|_2) <= 1/20.

Only the standard library is used.  Radical values are represented by
closed outward rational intervals.  The clipping combinatorics and the
line-equality branches are fixed symbolically; intervals are used only to
certify the strict radical inequalities and strict disk bounds.
"""

from __future__ import annotations

from decimal import Decimal, localcontext
from fractions import Fraction as F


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

    def __truediv__(self, other):
        other = as_iv(other)
        assert other.lo > 0 or other.hi < 0
        return self * IV(F(1, other.hi), F(1, other.lo))

    def __rtruediv__(self, other):
        return as_iv(other) / self

    def square(self):
        if self.lo >= 0:
            return IV(self.lo * self.lo, self.hi * self.hi)
        if self.hi <= 0:
            return IV(self.hi * self.hi, self.lo * self.lo)
        return IV(0, max(self.lo * self.lo, self.hi * self.hi))


def as_iv(value):
    return value if isinstance(value, IV) else IV(value)


def sqrt_enclosure(integer, lower, upper):
    """Certify and return a strict rational enclosure of sqrt(integer)."""

    lower, upper = F(lower), F(upper)
    assert lower * lower < integer < upper * upper
    return IV(lower, upper)


def decimal_string(value, places=12):
    with localcontext() as context:
        context.prec = places + 20
        result = Decimal(value.numerator) / Decimal(value.denominator)
    return f"{result:.{places}f}"


def squared_distance(point, center):
    return (point[0] - center[0]).square() + (point[1] - center[1]).square()


# Coarse intervals suffice; their strictness follows by one integer square.
root3 = sqrt_enclosure(3, F(433, 250), F(1733, 1000))
root99 = sqrt_enclosure(99, F(9949, 1000), F(199, 20))
root399 = sqrt_enclosure(399, F(1997, 100), F(799, 40))

d = F(23, 30)
rho = F(23, 600)
assert rho == d / 20
h = F(1, 2) - rho
mx, my = F(69, 20), F(23, 10)

# For |sin(theta)| <= 1/20, tan(theta) <= 1/sqrt(399).  If X,Y
# are center coordinates relative to the dimer midpoint M=(mx,my), the
# two-endpoint depth inequalities imply
#
#   |X| <= h,
#   |Y| <= tau |X| + band.
#
# The first bound follows because
# h(c+s)-dcs is decreasing from h on 0 <= theta <= pi/4; its derivative is
# (c-s)(h-d(c+s)) <= 0.  The second follows from
# |Y-tan(theta)X| <= h/c-d/2.
tau = IV(1) / root399
band = F(277, 30) / root399 - F(23, 60)

split_constant = F(1689, 50)
disk_squared_target = F(887, 1000)
disk_radius_squared = F(361, 400)  # (19/20)^2
perturbation_radius = F(1, 20)

z2 = (
    IV(F(3094, 1200)) + F(277, 1200) * root3,
    IV(F(1657, 1200)) + F(126, 1200) * root3,
)
z10 = (
    IV(F(91, 20)) - root99 / 20,
    IV(F(46, 15)),
)


def envelope_point(relative_x, upper):
    """A vertex on Y = +/- (band + tau |X|)."""

    relative_x = F(relative_x)
    width = band + tau * abs(relative_x)
    return IV(mx + relative_x), IV(my) + (width if upper else -width)


left_lower = envelope_point(-h, False)
middle_lower = envelope_point(0, False)
middle_upper = envelope_point(0, True)
left_upper = envelope_point(-h, True)
right_lower = envelope_point(h, False)
right_upper = envelope_point(h, True)


def split_value(point):
    return 5 * point[0] + 7 * point[1] - split_constant


def assert_strict_side(name, point, side):
    value = split_value(point)
    if side == "lower":
        assert value.hi < 0, (name, value.lo, value.hi)
    elif side == "upper":
        assert value.lo > 0, (name, value.lo, value.hi)
    else:
        raise ValueError(side)


# These strict signs determine the clipping combinatorics exactly.  No
# interval-straddling branch is accepted.
assert_strict_side("left_lower", left_lower, "lower")
assert_strict_side("middle_lower", middle_lower, "lower")
assert_strict_side("middle_upper", middle_upper, "upper")
assert_strict_side("left_upper", left_upper, "lower")
assert_strict_side("right_lower", right_lower, "upper")
assert_strict_side("right_upper", right_upper, "upper")

# The vertical middle-edge intersection is rational.
middle_split = (
    IV(mx),
    IV((split_constant - 5 * mx) / 7),
)

# The remaining two intersections are defined by exact solutions of the
# line equation on the indicated envelope edges.  Their y-coordinates are
# then defined from the rational split line itself, so these are equality
# branches by construction rather than interval sign decisions.
split_denominator = IV(5) - 7 * tau
assert split_denominator.lo > 0

left_upper_relative_x = (
    split_constant - 5 * mx - 7 * my - 7 * band
) / split_denominator
assert -h < left_upper_relative_x.lo
assert left_upper_relative_x.hi < 0
left_upper_split_x = IV(mx) + left_upper_relative_x
left_upper_split = (
    left_upper_split_x,
    (IV(split_constant) - 5 * left_upper_split_x) / 7,
)

right_lower_relative_x = (
    split_constant - 5 * mx - 7 * my + 7 * band
) / split_denominator
assert 0 < right_lower_relative_x.lo
assert right_lower_relative_x.hi < h
right_lower_split_x = IV(mx) + right_lower_relative_x
right_lower_split = (
    right_lower_split_x,
    (IV(split_constant) - 5 * right_lower_split_x) / 7,
)

# Explicit clipped vertex lists.  Each original trapezoid is convex, and its
# intersection with a half-plane is convex.  Squared distance to a fixed
# center is convex, so its maximum on each clipped polygon occurs at one of
# these vertices.
z2_clipped_polygons = {
    "left trapezoid, lower half": (
        ("left_lower", left_lower),
        ("middle_lower", middle_lower),
        ("middle_split", middle_split),
        ("left_upper_split", left_upper_split),
        ("left_upper", left_upper),
    ),
    "right trapezoid, lower half": (
        ("middle_lower", middle_lower),
        ("right_lower_split", right_lower_split),
        ("middle_split", middle_split),
    ),
}

z10_clipped_polygons = {
    "left trapezoid, upper half": (
        ("middle_split", middle_split),
        ("middle_upper", middle_upper),
        ("left_upper_split", left_upper_split),
    ),
    "right trapezoid, upper half": (
        ("right_lower_split", right_lower_split),
        ("right_lower", right_lower),
        ("right_upper", right_upper),
        ("middle_upper", middle_upper),
        ("middle_split", middle_split),
    ),
}


def verify_clipped_polygons(title, polygons, center):
    upper_bounds = []
    print(title)
    for polygon_name, vertices in polygons.items():
        print(f"  {polygon_name}")
        for vertex_name, vertex in vertices:
            distance = squared_distance(vertex, center)
            assert distance.hi < disk_squared_target, (
                title,
                polygon_name,
                vertex_name,
                distance.lo,
                distance.hi,
            )
            upper_bounds.append(distance.hi)
            print(
                f"    {vertex_name:24s} squared-distance upper "
                f"{distance.hi} = {decimal_string(distance.hi)}"
            )
    maximum = max(upper_bounds)
    print(
        f"  maximum upper bound: {maximum} = {decimal_string(maximum)}"
    )
    print(
        f"  exact gap to 887/1000: "
        f"{disk_squared_target - maximum}"
    )
    return maximum


def main():
    print("strict radical enclosures certified")
    print("explicit clipping signs certified")
    z2_maximum = verify_clipped_polygons(
        "lower half -> z2", z2_clipped_polygons, z2
    )
    z10_maximum = verify_clipped_polygons(
        "upper half -> z10", z10_clipped_polygons, z10
    )

    assert z2_maximum < disk_squared_target
    assert z10_maximum < disk_squared_target
    assert disk_squared_target < disk_radius_squared
    assert F(19, 20) + perturbation_radius == 1

    print(
        "certified: each low-Q1 center is within 19/20 of exact z2 or z10"
    )
    print(
        "certified robust radius: |phase error|_2 + max center error <= 1/20"
    )
    print("Q1 disk-envelope obstruction certified")


if __name__ == "__main__":
    main()
