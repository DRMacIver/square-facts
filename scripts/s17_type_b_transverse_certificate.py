#!/usr/bin/env python3
"""Exact rational certificate for the loaded type-B transverse bounds.

This checker uses only the standard library.  Its three integer coefficient
lists are the numerators (constant term first) in the identities recorded in
``main``.  Positivity is certified by converting each numerator exactly to
the Bernstein basis on [2/7, 1].
"""

from fractions import Fraction
from math import comb


Q = Fraction


# If x=a/(1+v), a^2+v^2=1, and A=a^3+v-1, put
#
#   P = -av(a-v) + A(2-v/a) + A^3(v/a-1),
#   R = ((a+v)/a) A^2,
#   C = sqrt(1-A^2).
#
# The q-owns-hq transverse displacement is t_B=P-RC.  Direct substitution
# a=2x/(1+x^2), v=(1-x^2)/(1+x^2) gives
#
#   P                 = P_NUM / (1+x^2)^9,
#   1/7-P             = U_NUM / (7(1+x^2)^9),
#   P^2-R^2(1-A^2)    = D_NUM / (1+x^2)^16.
#
# Coefficients are in increasing order of degree.
P_NUM = [
    0, 3, -12, 31, -72, 120, -128, -48, 568, -810,
    488, -186, 296, -96, -96, -56, -24, 15, 4, 3,
]

U_NUM = [
    1, -21, 93, -217, 540, -840, 980, 336, -3850, 5670,
    -3290, 1302, -1988, 672, 708, 392, 177, -105, -27, -21,
]

D_NUM = [
    0, 0, 9, -72, 312, -1032, 2772, -5928, 9360, -7592,
    -9312, 51480, -121464, 188120, -168284, -16968, 318656,
    -559688, 680826, -745688, 716744, -562456, 413244,
    -305528, 177872, -99832, 62280, -25080, 12408, -6072,
    1484, -792, 224, -24, 21,
]


def bernstein_coefficients(power, left=Q(2, 7), right=Q(1)):
    """Return exact degree-n Bernstein coefficients on [left, right]."""
    n = len(power) - 1

    # First substitute x=left+(right-left)y into the power basis.
    shifted = [Q(0) for _ in range(n + 1)]
    for i, coefficient in enumerate(power):
        coefficient = Q(coefficient)
        for k in range(i + 1):
            shifted[k] += (
                coefficient
                * comb(i, k)
                * left ** (i - k)
                * (right - left) ** k
            )

    # y^k = sum_{j=k}^n C(j,k)/C(n,k) B_{j,n}(y).
    return [
        sum(
            shifted[k] * Q(comb(j, k), comb(n, k))
            for k in range(j + 1)
        )
        for j in range(n + 1)
    ]


def assert_bernstein_nonnegative(name, power):
    coefficients = bernstein_coefficients(power)
    assert all(value >= 0 for value in coefficients), name
    return coefficients


def evaluate(power, x):
    result = Q(0)
    for coefficient in reversed(power):
        result = result * x + coefficient
    return result


def main():
    certificates = {
        "P": assert_bernstein_nonnegative("P", P_NUM),
        "1/7-P": assert_bernstein_nonnegative("1/7-P", U_NUM),
        "P^2-R^2(1-A^2)": assert_bernstein_nonnegative("discriminant", D_NUM),
    }

    # A>=0 is equivalent, for 0<x<1, to
    # g(x)=x^3+x^2+3x-1 >= 0.  Since g'>0 and g(2/7)<0, its
    # unique positive root rho satisfies rho>2/7.  Thus every feasible x
    # belongs to the certified interval [2/7,1].
    x = Q(2, 7)
    assert x**3 + x**2 + 3 * x - 1 < 0

    # The G13 endpoint constant delta is <1/7.  If a0 is the root of
    # a^4-2a+1=0 in (1/2,1), monotonicity on [543/1000,11/20] and these
    # two signs give 543/1000<a0<11/20.  With v=1-a0^3 this implies
    # v<21/25 and v-a0<3/10, hence
    # delta=a0*v*(v-a0)<(11/20)(21/25)(3/10)<1/7.
    lo, hi = Q(543, 1000), Q(11, 20)
    quartic = lambda z: z**4 - 2 * z + 1
    assert quartic(lo) > 0 > quartic(hi)
    assert Q(11, 20) * Q(21, 25) * Q(3, 10) < Q(1, 7)

    for name, coefficients in certificates.items():
        print(
            f"{name}: degree {len(coefficients) - 1}, "
            f"{sum(value == 0 for value in coefficients)} zero and "
            f"{sum(value > 0 for value in coefficients)} positive "
            "Bernstein coefficients"
        )


if __name__ == "__main__":
    main()
