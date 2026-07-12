#!/usr/bin/env python3
"""Audit the exact 70-chart V1 local phase theorem.

The theorem in ``doc/s17_4p6_lattice_defect.tex`` concerns

    A = Q12(P03,P04), B = Q15(P12,P13), R = Q8(P14,P24)

under the phase premise ``q_x <= 3/10``.  The signed separating-axis
enumeration has 70 branches.  This checker verifies, with exact rational
polynomial arithmetic,

* every center and phase-vector cancellation used by the four dual
  families;
* every displayed simplification of their weighted right sides;
* the reflected ``g-a`` identities extending the positive ordered dual;
* every rational and quadratic-radical endpoint comparison; and
* the disjoint 29+29+5+3+2+2 branch count.

It imports the quotient-ring implementation and the already-audited ``G,Q``
identities from ``check_s17_v1_positive_phase_dual.py``.  Both files use only
the Python standard library, and no floating-point value is used to accept a
claim.
"""

from __future__ import annotations

from fractions import Fraction as F
from itertools import product

import check_s17_v1_positive_phase_dual as base


Poly = base.Poly
as_poly = base.as_poly
assert_poly_equal = base.assert_poly_equal
vector_add = base.vector_add
vector_scale = base.vector_scale
assert_vector_zero = base.assert_vector_zero

s, c, y, C, p, r = base.GENERATORS
one = Poly.constant(1)
zero = Poly.constant(0)
e_x = (one, zero)

d = base.d
rho = base.rho
h = base.h

u_b = (C, y)
v_b = (-y, C)

# ``s`` denotes sin(|a|).  The two signed A frames are kept separately.
u_a_positive = (c, s)
v_a_positive = (-s, c)
u_a_negative = (c, -s)
v_a_negative = (s, c)

S = s * C - c * y  # sin(a-b), a > 0
D_positive = c * C + s * y
T = s * C + c * y  # sin(|a|+b), a < 0
D_negative = c * C - s * y


def phase_vector(*vectors):
    result = (zero, zero)
    for vector in vectors:
        result = vector_add(result, vector)
    return result


def check_u_b_cancellation(name, D, v_a):
    # Multiply the normalized weights by D.  The signed coefficient of the
    # selected A endpoint face is -y v_a; its actual multiplier is |y|.
    assert_vector_zero(
        phase_vector(
            vector_scale(-D, e_x),
            vector_scale(c, u_b),
            vector_scale(-y, v_a),
        ),
        f"{name}: A center",
    )
    # Separator and miss have equal weights, so the B center cancels.
    assert_vector_zero(
        phase_vector(vector_scale(-c, u_b), vector_scale(c, u_b)),
        f"{name}: B center",
    )
    # The q coefficient is the negative of the A-center identity.
    assert_vector_zero(
        phase_vector(
            vector_scale(y, v_a),
            vector_scale(-c, u_b),
            vector_scale(D, e_x),
        ),
        f"{name}: phase coefficient",
    )


check_u_b_cancellation("u_b supplier, positive a", D_positive, v_a_positive)
check_u_b_cancellation("u_b supplier, negative a", D_negative, v_a_negative)


def check_u_a_positive_cancellation():
    assert_vector_zero(
        phase_vector(
            vector_scale(-1, e_x),
            vector_scale(c, u_a_positive),
            vector_scale(-s, v_a_positive),
        ),
        "u_a supplier, positive a: A center",
    )
    assert_vector_zero(
        phase_vector(
            vector_scale(-c, u_a_positive),
            vector_scale(c * D_positive, u_b),
            vector_scale(c * S, v_b),
        ),
        "u_a supplier, positive a: B center",
    )
    assert_vector_zero(
        phase_vector(
            vector_scale(s, v_a_positive),
            vector_scale(-c * D_positive, u_b),
            vector_scale(-c * S, v_b),
            e_x,
        ),
        "u_a supplier, positive a: phase coefficient",
    )


def check_u_a_negative_cancellation():
    assert_vector_zero(
        phase_vector(
            vector_scale(-1, e_x),
            vector_scale(c, u_a_negative),
            vector_scale(s, v_a_negative),
        ),
        "u_a supplier, negative a: A center",
    )
    assert_vector_zero(
        phase_vector(
            vector_scale(-c, u_a_negative),
            vector_scale(c * D_negative, u_b),
            vector_scale(-c * T, v_b),
        ),
        "u_a supplier, negative a: B center",
    )
    assert_vector_zero(
        phase_vector(
            vector_scale(-s, v_a_negative),
            vector_scale(-c * D_negative, u_b),
            vector_scale(c * T, v_b),
            e_x,
        ),
        "u_a supplier, negative a: phase coefficient",
    )


check_u_a_positive_cancellation()
check_u_a_negative_cancellation()


wall = (c + s) / 2
miss = 2 * d * (C + y) - F(1, 2)

# AB supplied by u_b.  The same formulas work for either sign of a after
# choosing D and the corresponding A frame.  These are D times the phase
# lower bounds, avoiding a symbolic denominator.
def check_u_b_right_side(name, D, difference_sine):
    support_ab = (1 + D + difference_sine) / 2
    D_F_y_positive = (
        D * wall + c * (support_ab - miss) + y * (4 * d * c - h)
    )
    D_F_y_negative = (
        D * wall + c * (support_ab - miss) + y * (h + 3 * d * c)
    )

    weighted_rhs_y_positive = (
        -D * wall
        - c * support_ab
        + c * miss
        + y * (h - 4 * d * c)
    )
    weighted_rhs_y_negative = (
        -D * wall
        - c * support_ab
        + c * miss
        - y * (h + 3 * d * c)
    )
    assert_poly_equal(
        weighted_rhs_y_positive,
        -D_F_y_positive,
        f"{name}: y >= 0 weighted right side",
    )
    assert_poly_equal(
        weighted_rhs_y_negative,
        -D_F_y_negative,
        f"{name}: y <= 0 weighted right side",
    )


check_u_b_right_side("u_b supplier, positive a", D_positive, S)
check_u_b_right_side("u_b supplier, negative a", D_negative, T)

# AB supplied by u_a, positive a.
support_ab_positive = (1 + D_positive + S) / 2
depth_a_positive = h - 4 * d * c
depth_b_positive = h + d * (-y + 2 * C)
F_u_a_positive = (
    wall
    + c * support_ab_positive
    - s * depth_a_positive
    - c * D_positive * miss
    - c * S * depth_b_positive
)
F_u_a_positive_simplified = (
    c * (1 + D_positive)
    + rho * (s + c * S)
    + d * c * (2 * (s - c) - y * S)
)
assert_poly_equal(
    F_u_a_positive,
    F_u_a_positive_simplified,
    "u_a supplier, positive a: right-side simplification",
)

# AB supplied by u_a, negative a.
support_ab_negative = (1 + D_negative + T) / 2
depth_a_negative = h + 3 * d * c
depth_b_negative = h - d * (-y + 3 * C)
F_u_a_negative = (
    wall
    + c * support_ab_negative
    - s * depth_a_negative
    - c * D_negative * miss
    - c * T * depth_b_negative
)
B_negative = c * (2 - y * y - C * y) + s * (y * y - C * y)
F_u_a_negative_simplified = (
    c * (1 + D_negative) + rho * (s + c * T) - d * c * B_negative
)
assert_poly_equal(
    F_u_a_negative,
    F_u_a_negative_simplified,
    "u_a supplier, negative a: right-side simplification",
)


# The transverse AB supplier -v_a occurs only for a > 0.  The first family
# is Proposition 4.66 with the R v-face reflected when g-a changes sign.
support_ab_transverse = (1 + S + D_positive) / 2
depth_b_transverse = h - d * (-y + 3 * C)
A_chain = support_ab_transverse - S * miss - D_positive * depth_b_transverse
assert_poly_equal(
    A_chain,
    h + 3 * d * c - base.G,
    "transverse chain identity A_chain=h+3dc-G",
)


def rotation_frame(sign):
    """Frame at g=a+sign*t, with p=sin(t), r=cos(t)."""

    if sign > 0:
        sine_g = s * r + c * p
        cosine_g = c * r - s * p
    else:
        sine_g = s * r - c * p
        cosine_g = c * r + s * p
    return (cosine_g, sine_g), (-sine_g, cosine_g)


for sign, label in ((1, "g-a >= 0"), (-1, "g-a <= 0")):
    u_g, v_g = rotation_frame(sign)
    signed_p = p if sign > 0 else -p

    # C-center cancellation; the selected v row changes with sign.
    assert_vector_zero(
        phase_vector(
            vector_scale(-c, u_a_positive),
            vector_scale(c * r, u_g),
            vector_scale(-c * signed_p, v_g),
        ),
        f"AC via u_a, {label}: R center",
    )
    assert_vector_zero(
        phase_vector(
            vector_scale(s, v_a_positive),
            vector_scale(-c * r, u_g),
            vector_scale(c * signed_p, v_g),
            e_x,
        ),
        f"AC via u_a, {label}: phase coefficient",
    )

    support_ac = (1 + r + p) / 2
    depth_c_u = h + d * (u_g[0] + 4 * u_g[1])
    if sign > 0:
        depth_c_v = h + d * (u_g[1] - 4 * u_g[0])
    else:
        depth_c_v = h + d * (-u_g[1] + 4 * u_g[0])
    F_u_a_transverse = (
        wall
        + s * support_ab_transverse
        + c * support_ac
        - s * S * miss
        - s * D_positive * depth_b_transverse
        - c * r * depth_c_u
        - c * p * depth_c_v
    )
    assert_poly_equal(
        F_u_a_transverse - base.Q,
        rho * c * (r + p - 1),
        f"AC via u_a, {label}: reflected F-Q identity",
    )


# AC supplied by u_R with g >= 0.  Work after multiplication by r.
K = h + d * (s - c) - base.G
for sign, label in ((1, "g >= a"), (-1, "0 <= g <= a")):
    u_g, _ = rotation_frame(sign)
    sine_g = u_g[1]
    support_ac = (1 + r + p) / 2
    depth_c_u = h + d * (u_g[0] + 4 * u_g[1])
    r_F = r * wall + sine_g * A_chain + c * (support_ac - depth_c_u)
    signed_p = p if sign > 0 else -p
    assert_vector_zero(
        phase_vector(
            vector_scale(-r, e_x),
            vector_scale(sine_g, vector_scale(-1, v_a_positive)),
            vector_scale(c, u_g),
        ),
        f"AC via u_R, {label}: A center",
    )
    assert_vector_zero(
        phase_vector(
            vector_scale(sine_g, v_a_positive),
            vector_scale(sine_g * S, u_b),
            vector_scale(-sine_g * D_positive, v_b),
        ),
        f"AC via u_R, {label}: B center",
    )
    assert_vector_zero(
        phase_vector(
            vector_scale(-c, u_g),
            vector_scale(c, u_g),
        ),
        f"AC via u_R, {label}: R center",
    )
    assert_vector_zero(
        phase_vector(
            vector_scale(-sine_g * S, u_b),
            vector_scale(sine_g * D_positive, v_b),
            vector_scale(-c, u_g),
            vector_scale(r, e_x),
        ),
        f"AC via u_R, {label}: phase coefficient",
    )
    assert_poly_equal(
        r_F - r * base.Q,
        c * (rho * (1 - r) + signed_p * K + p / 2),
        f"AC via u_R, {label}: r(F-Q) identity",
    )


# The two g<0 supplier families use t=-g, so p=sin(t), r=cos(t).
u_g_negative = (r, -p)
v_g_negative = (p, r)
cosine_sum = c * r - s * p
sine_sum = s * r + c * p

# AC supplied by u_R, g<0: four-row wall/depth/separator dual.
assert_vector_zero(
    phase_vector(
        vector_scale(-cosine_sum, e_x),
        vector_scale(p, v_a_positive),
        vector_scale(c, u_g_negative),
    ),
    "AC via u_R, g<0: A center",
)
assert_vector_zero(
    phase_vector(
        vector_scale(-c, u_g_negative),
        vector_scale(c, u_g_negative),
    ),
    "AC via u_R, g<0: R center",
)
assert_vector_zero(
    phase_vector(
        vector_scale(-p, v_a_positive),
        vector_scale(-c, u_g_negative),
        vector_scale(cosine_sum, e_x),
    ),
    "AC via u_R, g<0: phase coefficient",
)
F_u_R_negative_numerator = (
    cosine_sum * wall
    - p * (h + 3 * d * c)
    + c * ((1 + cosine_sum + sine_sum) / 2)
    - c * (h + d * (r - 4 * p))
)
H_base = c + s + rho - d
assert_poly_equal(
    F_u_R_negative_numerator - cosine_sum * H_base,
    rho * c * (1 - r) + p * (rho * (1 + s) + d * (c - s)),
    "AC via u_R, g<0: base comparison",
)

# AC supplied by v_R, g<0.
assert_vector_zero(
    phase_vector(
        vector_scale(-sine_sum, e_x),
        vector_scale(r, vector_scale(-1, v_a_positive)),
        vector_scale(c, v_g_negative),
    ),
    "AC via v_R, g<0: A center",
)
assert_vector_zero(
    phase_vector(
        vector_scale(r, v_a_positive),
        vector_scale(r * S, u_b),
        vector_scale(-r * D_positive, v_b),
    ),
    "AC via v_R, g<0: B center",
)
assert_vector_zero(
    phase_vector(
        vector_scale(-c, v_g_negative),
        vector_scale(c, v_g_negative),
    ),
    "AC via v_R, g<0: R center",
)
assert_vector_zero(
    phase_vector(
        vector_scale(-r * S, u_b),
        vector_scale(r * D_positive, v_b),
        vector_scale(-c, v_g_negative),
        vector_scale(sine_sum, e_x),
    ),
    "AC via v_R, g<0: phase coefficient",
)
F_v_R_negative_numerator = (
    sine_sum * wall
    + r * A_chain
    + c * ((1 + sine_sum + cosine_sum) / 2)
    - c * (h + d * (p + 4 * r))
)
assert_poly_equal(
    F_v_R_negative_numerator,
    r * (1 - rho + s * c - d * c - base.G)
    + p * c * (c - d)
    + c * rho,
    "AC via v_R, g<0: numerator identity",
)


# Exact rational/radical range checks.
root399_lower = base.sqrt_lower(399, F(1997, 100))
root399_upper = base.sqrt_upper(399, F(1999, 100))
root73_lower = base.sqrt_lower(73, F(17, 2))
root73_upper = base.sqrt_upper(73, F(43, 5))

# q_x <= 3/10 and the wall bound give |a| < atan(3/8).  The endpoint
# comparisons used below are audited here.
cosine_a_lower = F(8) / root73_upper
assert cosine_a_lower > F(9, 10)
assert F(3) / root73_lower < F(3, 8)

# D >= cos(atan(3/8)+eta) > 9/10.
difference_cosine_lower = (
    8 * root399_lower - 3
) / (20 * root73_upper)
assert difference_cosine_lower > F(9, 10)

# Support and miss bounds.
assert 2 * d * F(21, 20) - F(1, 2) == F(111, 100)
assert 2 * d - F(1, 2) == F(31, 30)
assert h + 3 * d == F(1657, 600)

# u_b supplier, y >= 0 and y <= 0.
u_b_positive_y_floor = F(1, 2) - F(10, 9) * F(11, 100)
assert u_b_positive_y_floor == F(17, 45) > F(3, 10)
u_b_negative_y_floor = (
    F(1, 2)
    - F(1, 27)
    - F(1, 20) * F(10, 9) * F(1657, 600)
)
assert u_b_negative_y_floor == F(3343, 10800) > F(3, 10)

# u_a supplier, positive a.
u_a_positive_floor = F(9, 10) * (F(19, 10) - 2 * d)
assert u_a_positive_floor == F(33, 100) > F(3, 10)

# u_a supplier, negative a.  The lower quadratic is concave, so its
# endpoint values are the only candidates on [9/10,1].
def negative_u_a_quadratic(cosine):
    return (
        F(19, 10) * cosine
        - d * cosine * (F(41, 20) * cosine + F(63, 3200))
    )


negative_u_a_left = negative_u_a_quadratic(F(9, 10))
negative_u_a_right = negative_u_a_quadratic(F(1))
assert negative_u_a_left == F(135477, 320000) > F(3, 10)
assert negative_u_a_right == F(30071, 96000) > F(3, 10)

# AC via u_R, g>=0: -11/24 < K < 1/2.
G_upper = d * F(3, 8) - rho
assert G_upper == F(299, 1200)
K_lower = h - F(7, 8) * d - G_upper
assert K_lower == -F(11, 24) > -F(1, 2)
assert h < F(1, 2)

# AC via u_R, g<0: the base H(a) is increasing.
H_eta_gap_lower = (30 * root399_lower - 587) / 600
assert H_eta_gap_lower == F(121, 6000) > 0

# AC via v_R, g<0: B is increasing and B>7/25.
sin_difference_upper = (3 * root399_upper + 8) / (20 * root73_lower)
assert sin_difference_upper < F(2, 5)
B_derivative_lower = (
    F(3, 4) - d * F(19, 20) - rho * F(2, 5)
)
assert B_derivative_lower == F(19, 3000) > 0
B_endpoint_lower = (
    1 + F(19, 400) - d * F(21, 20) + rho * F(199, 200)
)
assert B_endpoint_lower == F(33677, 120000) > F(7, 25)
v_R_bracket_lower = F(7, 25) - F(9, 80) - F(1, 6)
assert v_R_bracket_lower == F(1, 1200) > 0


# Reproduce the finite signed supplier enumeration without scipy/numpy.
def separator_branches(a_sign, g_sign):
    ab = ("u_a", "u_b") + (("-v_a",) if a_sign > 0 else ())
    ac = ["u_a", "u_R"]
    if a_sign < 0:
        ac.append("v_a")
    if g_sign < 0:
        ac.append("v_R")
    bc = ["v_b", "v_R"]
    if g_sign > 0:
        bc.append("u_R")
    return tuple(product(ab, ac, bc))


global_number = 0
families = {
    "AB u_a": [],
    "AB u_b": [],
    "AC u_a transverse": [],
    "AC u_R g>=0 transverse": [],
    "AC u_R g<0 transverse": [],
    "AC v_R g<0 transverse": [],
}
for a_sign in (1, -1):
    for g_sign in (1, -1):
        for ab, ac, _bc in separator_branches(a_sign, g_sign):
            if ab == "u_a":
                family = "AB u_a"
            elif ab == "u_b":
                family = "AB u_b"
            elif ac == "u_a":
                family = "AC u_a transverse"
            elif ac == "u_R" and g_sign > 0:
                family = "AC u_R g>=0 transverse"
            elif ac == "u_R":
                family = "AC u_R g<0 transverse"
            else:
                assert ac == "v_R" and g_sign < 0
                family = "AC v_R g<0 transverse"
            families[family].append(global_number)
            global_number += 1

assert global_number == 70
assert [len(families[name]) for name in families] == [29, 29, 5, 3, 2, 2]
assert families["AC u_a transverse"] == [12, 13, 14, 30, 31]
assert families["AC u_R g>=0 transverse"] == [15, 16, 17]
assert families["AC u_R g<0 transverse"] == [32, 33]
assert families["AC v_R g<0 transverse"] == [34, 35]
assert sorted(number for members in families.values() for number in members) == list(range(70))


if __name__ == "__main__":
    print("all 70 signed V1 local phase charts certified")
    for name, members in families.items():
        print(f"{name}: {len(members)} charts")
    print(f"D lower enclosure: {difference_cosine_lower}")
    print(f"largest-family floor: {u_b_negative_y_floor}")
    print(f"negative-u_a endpoint floor: {negative_u_a_right}")
