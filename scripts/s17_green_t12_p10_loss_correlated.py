#!/usr/bin/env python3
"""Certify the conditional candidate-B alternative at ``delta=1/200``.

The endpoint disjunction leaves two canonical p13-owner branches on the
right T12 slab: p10 leaves D through e-, p14 through e+, and Q--D separates
either on -f_D or on +q_e.  If p10 had a singleton owner S, S would exclude
p5, p9, and p6.

Four D-only roots first confine the residual p13-owner orientation to
[-27/100,-17/100], and one canonical-face root sharpens its working upper
endpoint to -867/5000.  The widened lower endpoint matches the negative of
the shared channel-radius guard and avoids the genuine zero-margin tail at
-6/25.  The first D--S stage then support-eliminates the
entire S translation: five of eight SAT branches close for each Q--D choice.
The three survivors are refined by the four p5 and four p9 faces together.
One former p5+p9 leaf is refined by the four p6 faces.  Three close on the
low channel interval directly, while the fourth uses the same exact low-r
cutoff.  Every residual p10-loss root is certified through r=21/100; above
that cutoff the full singleton-owner alternative is handed to the separate
L1-exclusion theorem.  There are 114
discrete roots.  Orientation-sensitive norm, endpoint, and
monotonicity reductions remove the otherwise singular residual families;
the remaining leaves use coordinate-eliminated dual support.  Generation
uses SciPy only to propose weights.  Replay uses outward binary64 intervals
and imports no optimizer.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
import time
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any

import s17_green_t12_endpoint_disjunction_correlated as endpoint


m = endpoint.m
Interval = m.Interval
ZERO, HALF, ONE, TWO = m.ZERO, m.HALF, m.ONE, m.TWO
ROOT = Path(__file__).resolve().parents[1]
KIND = "s17_green_t12_p10_loss_correlated_farkas_v2"
DEFAULT_CERTIFICATE = (
    ROOT / "doc" / "certificates"
    / "s17-green-t12-p10-loss-correlated.cert.json"
)
DELTA_EXACT = endpoint.DELTA
DELTA = DELTA_EXACT
CUT = Fraction(57, 400)
CHANNEL_RADIUS = Fraction(27, 100)
# A short rational upper guard beyond the numerical channel endpoint.  The
# interval check in validate_domain proves that the remaining channel height
# is already comfortably negative there, so no feasible T12 channel is lost.
R_UPPER = Fraction(27, 100)
R_RANGE = Interval(m.lower_float(CUT), m.upper_float(R_UPPER))
TAIL_CUT = Fraction(21, 100)
LOW_R_RANGE = Interval(m.lower_float(CUT), m.upper_float(TAIL_CUT))
TAIL_R_RANGE = Interval(m.lower_float(TAIL_CUT), m.upper_float(R_UPPER))
FULL_A_RANGE = Interval(-1.0, 1.0)
HANDOFF_A_EXACT = (Fraction(-27, 100), Fraction(-17, 100))
# The upper endpoint -867/5000 strengthens the four-QD-guard handoff.  The
# short intervening interval up to -17/100 is excluded by one separate,
# one-dimensional canonical-face check.
OWNER_A_EXACT = (Fraction(-27, 100), Fraction(-867, 5000))
A_RANGE = Interval(m.lower_float(OWNER_A_EXACT[0]),
                   m.upper_float(OWNER_A_EXACT[1]))
B_RANGE = Interval(-1.0, 1.0)
FACES = ("e+", "e-", "f+", "f-")
DS_AXES = ("d_e", "d_f", "s_e", "s_f")
QD_CHOICES = tuple(
    (branch[2], branch[3]) for branch in endpoint.P13_RESIDUAL_BRANCHES
)
GUARD_RANGES = {
    "low": Interval(-1.0, m.upper_float(HANDOFF_A_EXACT[0])),
    "high": Interval(m.lower_float(HANDOFF_A_EXACT[1]), 1.0),
}
CANONICAL_GUARD_RANGE = Interval(m.lower_float(OWNER_A_EXACT[1]),
                                 m.upper_float(HANDOFF_A_EXACT[1]))
DS_CHOICES = tuple(itertools.product(DS_AXES, (-1, 1)))
DS_SURVIVORS = (("d_e", -1), ("s_e", -1), ("s_f", -1))
P5_SURVIVORS = {
    choice: tuple((*ds_choice, face)
                  for ds_choice in DS_SURVIVORS for face in FACES)
    for choice in QD_CHOICES
}
P6_REFINEMENT_ROOT = ("owner_f", -1, "d_e", -1, "e-", "f+")
P6_FMINUS_BRANCH = (*P6_REFINEMENT_ROOT, "f-")


def branch_manifest():
    result = [
        ("guard", qd_axis, qd_sign, side)
        for qd_axis, qd_sign in QD_CHOICES
        for side in ("low", "high")
    ]
    result.append(("canonical_guard", "high"))
    for qd_axis, qd_sign in QD_CHOICES:
        for ds_axis, ds_sign in DS_CHOICES:
            if (ds_axis, ds_sign) not in DS_SURVIVORS:
                result.append((qd_axis, qd_sign, ds_axis, ds_sign))
        survivors = P5_SURVIVORS[(qd_axis, qd_sign)]
        for ds_axis, ds_sign in DS_SURVIVORS:
            for p5_face in FACES:
                if (ds_axis, ds_sign, p5_face) not in survivors:
                    result.append((qd_axis, qd_sign, ds_axis, ds_sign, p5_face))
        for ds_axis, ds_sign, p5_face in survivors:
            for p9_face in FACES:
                branch = (
                    qd_axis, qd_sign, ds_axis, ds_sign, p5_face, p9_face
                )
                if branch == P6_REFINEMENT_ROOT:
                    result.extend((*branch, p6_face) for p6_face in FACES)
                else:
                    result.append(branch)
    return tuple(result)


BRANCHES = branch_manifest()
assert len(BRANCHES) == 114 and P6_FMINUS_BRANCH in BRANCHES
MAX_DEPTH = 56
DUAL_Y_BRANCH = ("owner_f", -1, "s_e", -1, "e-", "f+")
BMINUS_BRANCH = ("owner_f", -1, "s_e", -1, "f+", "e+")
FPLUS_FPLUS_BRANCH = ("owner_f", -1, "s_e", -1, "f+", "f+")
Q_E_HARD_BRANCH = ("q_e", 1, "s_e", -1, "e-", "f+")
Q_E_FPLUS_BRANCH = ("q_e", 1, "s_e", -1, "f+", "f+")


def is_owner_f_s_f_minus(branch):
    """Whether this is an owner_f/- QD, s_f/- D--S residual root."""
    return is_residual_branch(branch) and tuple(branch[:4]) == (
        "owner_f", -1, "s_f", -1
    )


def is_q_e_s_f_minus(branch):
    """Whether this is a q_e/+ QD, s_f/- D--S residual root."""
    return is_residual_branch(branch) and tuple(branch[:4]) == (
        "q_e", 1, "s_f", -1
    )


def interval_hex(value):
    return [value.lo.hex(), value.hi.hex()]


def validate_domain():
    """Certify that every feasible positive-channel branch lies in R_RANGE."""
    # Monotonicity must cover the whole channel chart inherited from the
    # endpoint disjunction, including the tail beyond the shorter R_UPPER
    # cutoff used below.
    x = Interval(0.0, m.upper_float(CHANNEL_RADIUS * CHANNEL_RADIUS))
    p = m.sqrt_interval(TWO - x)
    denominator = m.SQRT2 + p
    derivative = HALF - ONE / denominator - x / (
        TWO * p * denominator * denominator
    )
    if derivative.lo <= 0.0:
        raise ArithmeticError(("angular cost not increasing", derivative))
    boundary = m.channel_terms(m.rational_interval(R_UPPER)).remaining
    if boundary.hi >= 0.0:
        raise ArithmeticError(("upper guard remains feasible", boundary))
    return {
        "argument": "angular cost A(r^2) increases for r>0; remaining(R_UPPER)<0",
        "angular_cost_derivative": interval_hex(derivative),
        "derivative_radius": str(CHANNEL_RADIUS),
        "upper_remaining": interval_hex(boundary),
        "r_upper": str(R_UPPER),
    }


def add(rows, coefficients, rhs):
    converted = tuple(
        value if isinstance(value, Interval) else m.exact(float(value))
        for value in (*coefficients, rhs)
    )
    rows.append(converted)


def frame(reduced):
    c, s = m.orientation(reduced)
    return (c, s), (-s, c)


def relative_frame(first_reduced, second_reduced):
    """Return exact cross-frame cosine/sine enclosures.

    Expanding global coordinates and then dotting loses the pointwise
    orthonormal-frame identities.  In reduced coordinates x=c-s and
    p=c+s=sqrt(2-x^2), the relative frame is determined directly by

        C=(p1*p2+x1*x2)/2,
        S=(x1*p2-p1*x2)/2.

    Thus de.se=C, df.se=S, de.sf=-S, and df.sf=C.
    """

    first_total = m.sqrt_interval(TWO - m.square_interval(first_reduced))
    second_total = m.sqrt_interval(TWO - m.square_interval(second_reduced))
    cosine = (
        first_total * second_total + first_reduced * second_reduced
    ) / TWO
    sine = (
        first_reduced * second_total - first_total * second_reduced
    ) / TWO
    return cosine, sine


def face_row(rows, displacement, e, f, face, owner_offset):
    de, df = m.dot(displacement, e), m.dot(displacement, f)
    coefficients = [ZERO, ZERO, ZERO, ZERO]
    if face == "e+":
        coefficients[owner_offset] = -ONE
        rhs = de - HALF
    elif face == "e-":
        coefficients[owner_offset] = ONE
        rhs = -HALF - de
    elif face == "f+":
        coefficients[owner_offset + 1] = -ONE
        rhs = df - HALF
    elif face == "f-":
        coefficients[owner_offset + 1] = ONE
        rhs = -HALF - df
    else:
        raise ValueError(face)
    add(rows, coefficients, rhs)


def interval_min(left, right):
    """Pointwise-min enclosure for two interval-valued expressions."""
    return Interval(min(left.lo, right.lo), min(left.hi, right.hi))


def interval_max(left, right):
    """Pointwise-max enclosure for two interval-valued expressions."""
    return Interval(max(left.lo, right.lo), max(left.hi, right.hi))


def tighten_face(lowers, uppers, displacement, e, f, face, offset):
    """Tighten one owner coordinate by a selected point-escape face."""
    de, df = m.dot(displacement, e), m.dot(displacement, f)
    if face == "e+":
        lowers[offset] = interval_max(lowers[offset], HALF - de)
    elif face == "e-":
        uppers[offset] = interval_min(uppers[offset], -HALF - de)
    elif face == "f+":
        lowers[offset + 1] = interval_max(lowers[offset + 1], HALF - df)
    elif face == "f-":
        uppers[offset + 1] = interval_min(uppers[offset + 1], -HALF - df)
    else:
        raise ValueError(face)


def residual_coordinate_bounds(a, b, p5_face, p9_face, p6_face=None):
    """Return the four independently tightened owner-coordinate intervals."""
    de, df = frame(a)
    se, sf = frame(b)
    lowers = [-HALF, -HALF, -HALF, -HALF]
    uppers = [HALF, HALF, HALF, HALF]
    p10 = (m.U, -m.T)
    tighten_face(lowers, uppers, p10, de, df, "e-", 0)
    tighten_face(lowers, uppers, (ONE, ZERO), de, df, "e+", 0)
    tighten_face(lowers, uppers, (-m.U, -m.T), se, sf, p5_face, 2)
    tighten_face(lowers, uppers, (-ONE, ZERO), se, sf, p9_face, 2)
    if p6_face is not None:
        # p6-p10=(1-u,-t).
        tighten_face(lowers, uppers, (ONE - m.U, -m.T),
                     se, sf, p6_face, 2)
    return lowers, uppers, de, df, se, sf


def residual_components(a, b, branch):
    """Return coordinate intervals and the D--S row for a p5+p9 root."""
    ds_axis_name, ds_sign, p5_face, p9_face, *extra_faces = branch
    p6_face = extra_faces[0] if extra_faces else None
    if len(extra_faces) > 1:
        raise ValueError(branch)
    lowers, uppers, de, df, se, sf = residual_coordinate_bounds(
        a, b, p5_face, p9_face, p6_face
    )
    p10 = (m.U, -m.T)
    relative_cosine, relative_sine = relative_frame(a, b)

    # If one coordinate interval is uniformly empty, the whole parameter box
    # is already certified.  Otherwise retain its outward endpoint enclosure;
    # the scalar gap below is used only at parameter values where all intervals
    # are nonempty.
    if any(lower.lo > upper.hi for lower, upper in zip(lowers, uppers)):
        return None

    if ds_axis_name == "d_e":
        axis = de
        projections = (ONE, ZERO, relative_cosine, -relative_sine)
    elif ds_axis_name == "d_f":
        axis = df
        projections = (ZERO, ONE, relative_sine, relative_cosine)
    elif ds_axis_name == "s_e":
        axis = se
        projections = (relative_cosine, relative_sine, ONE, ZERO)
    elif ds_axis_name == "s_f":
        axis = sf
        projections = (-relative_sine, relative_cosine, ZERO, ONE)
    else:
        raise ValueError(ds_axis_name)
    d_e_projection, d_f_projection, s_e_projection, s_f_projection = projections
    d_radius = (d_e_projection.abs() + d_f_projection.abs()) / TWO
    s_radius = (s_e_projection.abs() + s_f_projection.abs()) / TWO
    sigma = ds_sign
    coefficients = (
        -sigma * d_e_projection,
        -sigma * d_f_projection,
        sigma * s_e_projection,
        sigma * s_f_projection,
    )
    rhs = sigma * m.dot(p10, axis) - d_radius - s_radius
    return lowers, uppers, coefficients, rhs, de, df


def point_empty_coordinates(a, b, branch):
    """Identify which orientation controls a midpoint-empty coordinate box."""
    _, _, p5_face, p9_face, *extra_faces = branch
    p6_face = extra_faces[0] if extra_faces else None
    lowers, uppers, _, _, _, _ = residual_coordinate_bounds(
        a, b, p5_face, p9_face, p6_face
    )
    empty = [index for index, (lower, upper) in enumerate(zip(lowers, uppers))
             if lower.lo > upper.hi]
    coordinates = []
    if any(index < 2 for index in empty):
        coordinates.append("a")
    if any(index >= 2 for index in empty):
        coordinates.append("b")
    return tuple(coordinates)


def canonical_face_gap(a):
    """Gap between the canonical p14 lower and p10 upper alpha bounds."""
    de, _ = frame(a)
    lower = interval_max(-HALF, HALF - de[0])
    upper = interval_min(HALF, -HALF - m.dot((m.U, -m.T), de))
    return lower - upper


def residual_gap(a, b, branch):
    """Eliminate all four owner coordinates, dropping the Q--D half-plane."""
    components = residual_components(a, b, branch)
    if components is None:
        return None
    lowers, uppers, coefficients, rhs, _, _ = components
    minimum = ZERO
    for coefficient, lower, upper in zip(coefficients, lowers, uppers):
        minimum = minimum + interval_min(coefficient * lower, coefficient * upper)
    return minimum - rhs


def qd_halfplane(r, de, df, qd_choice):
    """Return q,h for the support-eliminated Q--D inequality q.(a,b)<=h."""
    terms = m.channel_terms(r)
    if terms.remaining.hi < 0.0:
        return None, terms.remaining
    qd_axis_name, qd_sign = qd_choice
    sigma = qd_sign
    if qd_axis_name == "owner_f":
        axis = df
        d_e_projection, d_f_projection = ZERO, ONE
        radius = HALF + (
            m.dot(terms.q_e, axis).abs() + m.dot(terms.q_f, axis).abs()
        ) / TWO
    elif qd_axis_name == "q_e":
        axis = terms.q_e
        d_e_projection = m.dot(de, axis)
        d_f_projection = m.dot(df, axis)
        radius = HALF + (
            d_e_projection.abs() + d_f_projection.abs()
        ) / TWO
    else:
        raise ValueError(qd_axis_name)
    w_constant = (ONE - terms.qx0) * axis[0] - terms.d0 * axis[1]
    rhs = sigma * w_constant - radius + m.channel_bonus(terms, axis, sigma)
    return (sigma * d_e_projection, sigma * d_f_projection, rhs), terms.remaining


def residual_dual_gap(r, a, b, qd_choice, branch, multiplier):
    """Lower-bound the residual D--S row using a Q--D Lagrange multiplier.

    For q.x <= h and mu>=0,

        c.x >= min_box (c+mu*q).x - mu*h.

    The S coordinates are minimized directly.  Thus a positive returned gap
    excludes the whole parameter box with no fixed coordinate multipliers.
    """
    components = residual_components(a, b, branch)
    if components is None:
        return None, None
    lowers, uppers, coefficients, rhs, de, df = components
    halfplane, remaining = qd_halfplane(r, de, df, qd_choice)
    if halfplane is None:
        return None, remaining
    q_alpha, q_beta, q_rhs = halfplane
    mu = multiplier if isinstance(multiplier, Interval) else m.exact(multiplier)
    if mu.lo < 0.0:
        raise AssertionError(("negative multiplier", mu))
    minimum = -mu * q_rhs
    dual_coefficients = (
        coefficients[0] + mu * q_alpha,
        coefficients[1] + mu * q_beta,
        coefficients[2],
        coefficients[3],
    )
    for coefficient, lower, upper in zip(
        dual_coefficients, lowers, uppers
    ):
        minimum = minimum + interval_min(coefficient * lower,
                                          coefficient * upper)
    return minimum - rhs, remaining


def residual_dual_y_gap(r, a, b, branch):
    """Parameter-dependent dual for the hard owner_f/s_e branch.

    Here Q--D is ``-beta <= q_rhs`` and the D part of the D--S row is
    ``x*alpha + y*beta`` with ``y=df.s_e``.  On y>=0, choosing the valid
    pointwise multiplier mu=y cancels beta identically.  We encode that
    coefficient as exact ZERO rather than interval-evaluating y-y.
    """
    if tuple(branch) != DUAL_Y_BRANCH[2:]:
        raise ValueError(branch)
    de, df = frame(a)
    se, _ = frame(b)
    x = m.dot(de, se)
    y = m.dot(df, se)
    if x.lo < 0.0:
        return None, y
    halfplane, remaining = qd_halfplane(r, de, df, ("owner_f", -1))
    if halfplane is None:
        return None, remaining
    q_alpha, q_beta, q_rhs = halfplane
    if not q_alpha.lo <= 0.0 <= q_alpha.hi:
        raise AssertionError(("owner_f q_alpha", q_alpha))
    if not q_beta.lo <= -1.0 <= q_beta.hi:
        raise AssertionError(("owner_f q_beta", q_beta))
    # After substituting the selected p14 and p5 face bounds, the D support
    # radius cancels symbolically.  This is F_neg + y*(1/2-q_rhs).
    base = x * (ONE - de[0]) + ONE - TWO * m.T * se[1]
    return base + y * (HALF - q_rhs), y


def qd_beta_empty_gap(r, a):
    """Return the owner_f Q--D contradiction gap ``-1/2-q_rhs``."""
    de, df = frame(a)
    halfplane, remaining = qd_halfplane(r, de, df, ("owner_f", -1))
    if halfplane is None:
        return None, remaining
    q_alpha, q_beta, q_rhs = halfplane
    if (not q_alpha.lo <= 0.0 <= q_alpha.hi
            or not q_beta.lo <= -1.0 <= q_beta.hi):
        raise AssertionError((q_alpha, q_beta))
    return -HALF - q_rhs, remaining


def residual_y_negative_gap(a, b):
    """Symbolic lower gap for the hard branch on y=df.s_e<=0.

    With x=de.s_e>=0, the chosen p14 and p5 bounds and beta<=1/2 give

        x*(1-c_a) + 1 - 2*t*s_b.

    Expanding the D--S row shows that its y*beta term cancels the ``-y/2``
    in the D support radius.  This deliberately avoids interval-evaluating
    two copies of y.
    """
    de, df = frame(a)
    se, _ = frame(b)
    x = m.dot(de, se)
    y = m.dot(df, se)
    gap = x * (ONE - de[0]) + ONE - TWO * m.T * se[1]
    return gap, x, y


def hard_branch_global_bounds(r, a):
    """Eliminate the p10-owner orientation from the hard residual branch.

    Write ``d=psi-phi``, ``x=cos(d)``, ``y=sin(d)``, and
    ``A=1-c-2*t*s``.  For y<=0 the symbolic gap is at least ``1+A`` because
    A<0.  For y>=0 it is ``1+A*cos(d)+B*sin(d)``, where
    ``B=1/2-h-2*t*c`` and h is the owner_f Q--D right side, hence it is at
    least ``1-sqrt(A^2+B^2)``.  The returned intervals certify these two
    lower bounds without retaining the S angle b.
    """
    de, df = frame(a)
    c, s = de
    halfplane, remaining = qd_halfplane(r, de, df, ("owner_f", -1))
    if halfplane is None:
        return None, remaining
    _, _, h = halfplane
    A = ONE - c - TWO * m.T * s
    E = ONE + A
    B = HALF - h - TWO * m.T * c
    norm_square = m.square_interval(A) + m.square_interval(B)
    return (h, A, E, B, norm_square), remaining


def bminus_boundary_bounds(r, a):
    """Close the p5=f+, p9=e+ branch at its only possible b=-1 endpoint.

    For every b>-1, p9 e+ requires gamma>1/2 and the S coordinate box is
    empty.  At b=-1, gamma=1/2 and the D--S row, p14 lower alpha bound, and
    Q--D lower beta bound reduce to

        s*(1-c) + c*(1/2-h) - t > 0.
    """
    de, df = frame(a)
    c, s = de
    halfplane, remaining = qd_halfplane(r, de, df, ("owner_f", -1))
    if halfplane is None:
        return None, remaining
    _, _, h = halfplane
    gap = s * (ONE - c) + c * (HALF - h) - m.T
    return (h, gap), remaining


def fplus_fplus_boundary_bounds(r, a):
    """Eliminate S orientation when both p5 and p9 leave through f+.

    Write ``e_S=(C,S)`` and ``e_D=(c,s)``.  Feasibility of the p5 f+ face
    requires ``u*S-t*C >= 0``.  As ``(u,t)`` and ``(C,S)`` are first-quadrant
    unit vectors, the S angle therefore starts at ``e_S=(u,t)``.

    Using the pointwise Q--D multiplier ``mu=df.e_S > 0``, the D--S gap is

        F(C,S) = P*C + Q*S,

    where the returned P is negative and Q positive on the whole domain.
    Hence F increases with the S angle and is minimized at ``(C,S)=(u,t)``.
    The p9 f+ bound is always coordinate-feasible and does not alter the gap.
    """
    de, df = frame(a)
    c, s = de
    halfplane, remaining = qd_halfplane(r, de, df, ("owner_f", -1))
    if halfplane is None:
        return None, remaining
    _, _, h = halfplane
    P = m.U + c * (ONE - c) - s * (HALF - h)
    Q = -m.T + s * (ONE - c) + c * (HALF - h)
    x = c * m.U + s * m.T
    y = -s * m.U + c * m.T
    gap = (m.U * m.U - m.T * m.T
           + x * (ONE - c) + y * (HALF - h))
    return (h, P, Q, x, y, gap), remaining


def owner_f_s_f_minus_global_bounds(r, a):
    """Eliminate S orientation for every owner_f/- and s_f/- residual.

    Let ``d=psi-phi``, where phi and psi are the D and S angles.  The selected
    p5/p9 faces only tighten S coordinates which disappear after taking the
    universal ``theta <= 1/2`` bound, so this applies to all 16 face pairs.

    Put ``P=1/2-h-u*s-t*c``.  For ``d>=0`` the Q--D/D--S gap is exactly
    ``P*cos(d)+sin(d)``.  For ``d<=0``, writing ``q=-d in [0,phi]``, it is
    ``P*cos(q)+C*sin(q)``, with ``C=1-(1-u)c-t*s``.  The latter has no interior
    minimum (an interior critical point is a maximum), so its endpoint lower
    bounds are P and ``P*c+C*s``.
    """
    de, df = frame(a)
    c, s = de
    halfplane, remaining = qd_halfplane(r, de, df, ("owner_f", -1))
    if halfplane is None:
        return None, remaining
    _, _, h = halfplane
    P = HALF - h - m.U * s - m.T * c
    C = ONE - (ONE - m.U) * c - m.T * s
    endpoint_gap = P * c + C * s
    return (h, P, C, endpoint_gap), remaining


def q_e_common_bounds(r, a):
    """Return q_e Q--D data and the canonical D-alpha interval."""
    de, df = frame(a)
    c, s = de
    halfplane, remaining = qd_halfplane(r, de, df, ("q_e", 1))
    if halfplane is None:
        return None, remaining
    qa, qb, h = halfplane
    v = -qb
    if v.lo <= 0.0:
        raise ArithmeticError(("nonpositive q_e beta magnitude", v))
    qratio = qa / v
    lower = interval_max(-HALF, HALF - c)
    upper = interval_min(HALF, -HALF - m.U * c + m.T * s)
    # Minimum of qa*alpha-v*beta-h over the canonical alpha interval and
    # beta<=1/2.  A positive value means the Q--D half-plane is empty.
    qd_minimum = interval_min(qa * lower, qa * upper) - v * HALF
    empty_gap = qd_minimum - h
    # On d in [-phi, pi/2-phi], the minimum of
    # cos(d)-|qratio|*|sin(d)| occurs at an endpoint.  This verifies the
    # post-dual alpha coefficient for every first-quadrant S orientation.
    qratio_abs = qratio.abs()
    coefficient_floor = interval_min(
        c - qratio_abs * s,
        s - qratio_abs * c,
    )
    return (h, v, qratio, lower, upper, empty_gap,
            coefficient_floor, c, s), remaining


def q_e_hard_global_bounds(r, a):
    """Eliminate S orientation in the q_e analog of the hard s_e branch."""
    common, remaining = q_e_common_bounds(r, a)
    if common is None:
        return None, remaining
    h, v, qratio, lower, _, empty_gap, coefficient_floor, c, s = common
    A = ONE - c - TWO * m.T * s
    E = ONE + A
    B = (-TWO * m.T * c + qratio * (HALF - c)
         + HALF - h / v)
    norm_square = m.square_interval(A) + m.square_interval(B)
    return (empty_gap, coefficient_floor, A, E, B, norm_square), remaining


def q_e_fplus_global_bounds(r, a):
    """Eliminate S orientation in the q_e s_e/f+/f+ branch."""
    common, remaining = q_e_common_bounds(r, a)
    if common is None:
        return None, remaining
    h, v, qratio, _, _, empty_gap, coefficient_floor, c, s = common
    G = m.U * s - m.T * c
    H = m.U * c + m.T * s
    C = ONE - (ONE - m.U) * c - m.T * s
    D = (-m.U * s - m.T * c + qratio * (HALF - c)
         + HALF - h / v)
    K = C * H - D * G
    return (empty_gap, coefficient_floor, G, H, C, D, K), remaining


def q_e_s_f_minus_global_bounds(r, a):
    """Eliminate S orientation for every q_e/+ and s_f/- residual root."""
    common, remaining = q_e_common_bounds(r, a)
    if common is None:
        return None, remaining
    h, v, qratio, lower, upper, empty_gap, _, c, s = common
    base_p = HALF - h / v - m.U * s - m.T * c
    p_min = interval_min(qratio * lower, qratio * upper) + base_p
    # For d>=0 the second coefficient is minimized at alpha=upper.
    q_min = -upper + HALF - m.U * c + m.T * s
    endpoint_alpha_coefficient = qratio * c + s
    p_lower = qratio * lower + base_p
    r_lower = lower + HALF + m.U * c - m.T * s
    endpoint_gap = p_lower * c + r_lower * s
    return (empty_gap, p_min, q_min, endpoint_alpha_coefficient,
            endpoint_gap), remaining


def build_rows(r, a, b, branch):
    terms = m.channel_terms(r)
    if terms.remaining.hi < 0.0:
        return None, terms.remaining
    qd_axis_name, qd_sign, ds_axis_name, ds_sign, *faces = branch
    p5_face = faces[0] if faces else None
    p9_face = faces[1] if len(faces) >= 2 else None
    p6_face = faces[2] if len(faces) >= 3 else None
    if len(faces) > 3:
        raise ValueError(branch)
    de, df = frame(a)
    se, sf = frame(b)
    rows = []

    # D contains p13.  S-coordinate bounds are needed only after the first
    # stage; before then its translation is support-eliminated exactly.
    for index in range(2):
        unit = [ZERO, ZERO, ZERO, ZERO]
        unit[index] = ONE
        add(rows, unit, HALF)
        add(rows, [-value for value in unit], HALF)
    if p5_face is not None:
        for index in range(2, 4):
            unit = [ZERO, ZERO, ZERO, ZERO]
            unit[index] = ONE
            add(rows, unit, HALF)
            add(rows, [-value for value in unit], HALF)

    # Canonical p13-singleton escape: p10 beyond e-, p14 beyond e+.
    p10 = (m.U, -m.T)
    face_row(rows, p10, de, df, "e-", 0)
    face_row(rows, (ONE, ZERO), de, df, "e+", 0)

    if p5_face is not None:
        # A singleton p10-owner must exclude p5.
        face_row(rows, (-m.U, -m.T), se, sf, p5_face, 2)

    # Q--D, exact support of the channel triangle.  Candidate A leaves two
    # production-axis choices on the right slab.
    halfplane, _ = qd_halfplane(r, de, df, (qd_axis_name, qd_sign))
    if halfplane is None:
        raise AssertionError("feasible channel unexpectedly pruned")
    q_alpha, q_beta, q_rhs = halfplane
    add(rows, (q_alpha, q_beta, ZERO, ZERO), q_rhs)

    # D--S, sigma*(cS-cD).v >= R_D(v)+R_S(v).
    # Use exact orthonormal-frame identities on the selected owner axis.
    # Recomputing e.e and e.f by interval dot products creates enormous
    # dependency blow-up despite their exact values 1 and 0.
    if ds_axis_name == "d_e":
        axis = de
        projections = (ONE, ZERO, m.dot(se, axis), m.dot(sf, axis))
    elif ds_axis_name == "d_f":
        axis = df
        projections = (ZERO, ONE, m.dot(se, axis), m.dot(sf, axis))
    elif ds_axis_name == "s_e":
        axis = se
        projections = (m.dot(de, axis), m.dot(df, axis), ONE, ZERO)
    elif ds_axis_name == "s_f":
        axis = sf
        projections = (m.dot(de, axis), m.dot(df, axis), ZERO, ONE)
    else:
        raise ValueError(ds_axis_name)
    d_e_projection, d_f_projection, s_e_projection, s_f_projection = projections
    d_radius = (d_e_projection.abs() + d_f_projection.abs()) / TWO
    s_radius = (s_e_projection.abs() + s_f_projection.abs()) / TWO
    sigma = ds_sign
    if p5_face is None:
        # Existentially minimize the S-coordinate part over [-1/2,1/2]^2.
        # Its support is exactly s_radius and cancels the same projection
        # radius on the right.  This is a necessary two-owner condition.
        add(rows, (
            -sigma * d_e_projection,
            -sigma * d_f_projection,
            ZERO,
            ZERO,
        ), sigma * m.dot(p10, axis) - d_radius)
    else:
        add(rows, (
            -sigma * d_e_projection,
            -sigma * d_f_projection,
            sigma * s_e_projection,
            sigma * s_f_projection,
        ), sigma * m.dot(p10, axis) - d_radius - s_radius)

    if p9_face is not None:
        face_row(rows, (-ONE, ZERO), se, sf, p9_face, 2)
    if p6_face is not None:
        # A singleton p10-owner must also exclude p6, with
        # p6-p10=(1-u,-t).
        face_row(rows, (ONE - m.U, -m.T), se, sf, p6_face, 2)
    expected = (
        8 if p5_face is None else
        13 if p9_face is None else
        14 if p6_face is None else
        15
    )
    if len(rows) != expected:
        raise AssertionError((len(rows), expected))
    return rows, terms.remaining


def build_guard_rows(r, a, branch):
    """D-only LP excluding an orientation guard for one residual Q--D axis."""
    tag, qd_axis_name, qd_sign, side = branch
    if tag != "guard" or side not in GUARD_RANGES:
        raise ValueError(branch)
    terms = m.channel_terms(r)
    if terms.remaining.hi < 0.0:
        return None, terms.remaining
    de, df = frame(a)
    rows = []
    for index in range(2):
        unit = [ZERO, ZERO, ZERO, ZERO]
        unit[index] = ONE
        add(rows, unit, HALF)
        add(rows, [-value for value in unit], HALF)
    p10 = (m.U, -m.T)
    face_row(rows, p10, de, df, "e-", 0)
    face_row(rows, (ONE, ZERO), de, df, "e+", 0)
    halfplane, _ = qd_halfplane(r, de, df, (qd_axis_name, qd_sign))
    if halfplane is None:
        raise AssertionError("feasible guard channel unexpectedly pruned")
    q_alpha, q_beta, q_rhs = halfplane
    add(rows, (q_alpha, q_beta, ZERO, ZERO), q_rhs)
    if len(rows) != 7:
        raise AssertionError(len(rows))
    return rows, terms.remaining


def certificate_rows(r, a, b, branch):
    return (build_guard_rows(r, a, branch) if branch[0] == "guard"
            else build_rows(r, a, b, branch))


@dataclass(frozen=True)
class Box:
    r: Interval
    a: Interval
    b: Interval
    depth: int = 0


def midpoint(value):
    return value.lo / 2.0 + value.hi / 2.0


def discover(box, branch):
    try:
        import numpy as np
        from scipy.optimize import linprog
    except ImportError as error:  # pragma: no cover - generation-only failure
        raise RuntimeError("certificate generation requires numpy and scipy") from error

    rows, _ = certificate_rows(
        m.exact(m.feasible_channel_sample(box.r)),
        m.exact(midpoint(box.a)),
        m.exact(midpoint(box.b)),
        branch,
    )
    if rows is None:
        return None
    matrix = np.asarray([[midpoint(value) for value in row[:4]] for row in rows])
    rhs = np.asarray([midpoint(row[4]) for row in rows])
    equality = np.vstack((matrix.T, np.ones(len(rows))))
    result = linprog(
        rhs,
        A_eq=equality,
        b_eq=np.asarray((0.0, 0.0, 0.0, 0.0, 1.0)),
        bounds=(0.0, None),
        method="highs",
    )
    if not result.success or result.fun >= -1e-12:
        return None
    return [0.0 if value < 1e-14 else max(float(value), 0.0)
            for value in result.x]


def replay_weights(rows, sparse):
    residual = [ZERO, ZERO, ZERO, ZERO]
    rhs_sum = ZERO
    seen = set()
    for entry in sparse:
        if not isinstance(entry, list) or len(entry) != 2:
            raise AssertionError(entry)
        index, encoded = entry
        if not isinstance(index, int) or index in seen or not 0 <= index < len(rows):
            raise AssertionError(index)
        weight = float.fromhex(encoded)
        if not math.isfinite(weight) or weight <= 0.0 or weight.hex() != encoded:
            raise AssertionError(encoded)
        seen.add(index)
        lam = m.exact(weight)
        for coordinate in range(4):
            residual[coordinate] = residual[coordinate] + lam * rows[index][coordinate]
        rhs_sum = rhs_sum + lam * rows[index][4]
    defect = rhs_sum + sum((value.abs() for value in residual), ZERO) / TWO
    if defect.hi >= 0.0:
        raise AssertionError(("nonnegative defect", defect))
    return -defect.hi


def certify(box, branch):
    weights = discover(box, branch)
    if weights is None:
        return None
    sparse = [[index, value.hex()] for index, value in enumerate(weights) if value]
    rows, _ = certificate_rows(box.r, box.a, box.b, branch)
    if rows is None:
        return None
    try:
        margin = replay_weights(rows, sparse)
    except AssertionError:
        return None
    return margin, sparse


def is_residual_branch(branch):
    return branch[0] not in ("guard", "canonical_guard") and len(branch) >= 6


def local_residual_branch(branch):
    if not is_residual_branch(branch):
        raise ValueError(branch)
    return tuple(branch[2:])


def endpoint_owner_orientation(branch):
    """Return the only S orientation compatible with the selected p9 face.

    Write ``e_S=(c,s)`` with ``c,s >= 0`` and reduced orientation
    ``b=c-s``.  Since the owner coordinates lie in ``[-1/2,1/2]``:

    * p9=e+ gives ``gamma >= 1/2+c``, hence ``c=0`` and ``b=-1``;
    * p9=f- gives ``theta <= -1/2-s``, hence ``s=0`` and ``b=+1``.

    Thus every nonendpoint orientation is coordinate-empty.  The returned
    endpoint is the sole closed case which still needs a D--S/Q--D proof.
    """
    if not is_residual_branch(branch):
        return None
    p9_face = branch[5]
    if p9_face == "e+":
        return -1.0
    if p9_face == "f-":
        return 1.0
    return None


def replay_endpoint_topology(branch, encoded_endpoint):
    """Replay the exact p9-face fact used by endpoint-only leaves.

    This is deliberately a symbolic check rather than an interval check near
    ``b=+/-1``: outward evaluation of ``sqrt(2-b^2)`` contains a tiny interval
    around its exact endpoint value.  The identities in
    :func:`endpoint_owner_orientation` establish that the selected coordinate
    interval is empty off the endpoint.
    """
    endpoint = endpoint_owner_orientation(branch)
    if endpoint is None or encoded_endpoint != endpoint.hex():
        raise AssertionError(("bad endpoint topology", branch,
                              encoded_endpoint))
    p9_face = branch[5]
    expected = {"e+": -1.0, "f-": 1.0}
    if (p9_face not in expected or expected[p9_face] != endpoint
            or B_RANGE.lo != -1.0 or B_RANGE.hi != 1.0):
        raise AssertionError(("unsupported endpoint topology", branch))
    return endpoint


def discover_multiplier(box, branch):
    """Choose a dyadic Q--D multiplier at the parameter-box midpoint."""
    qd_choice = branch[:2]
    residual_branch = local_residual_branch(branch)
    r = m.exact(m.feasible_channel_sample(box.r))
    a = m.exact(midpoint(box.a))
    b = m.exact(midpoint(box.b))
    components = residual_components(a, b, residual_branch)
    if components is None:
        return 0.0
    lowers, uppers, coefficients, rhs, de, df = components
    halfplane, _ = qd_halfplane(r, de, df, qd_choice)
    if halfplane is None:
        return 0.0
    q_alpha, q_beta, q_rhs = halfplane
    candidates = {0.0, 32.0}
    for coefficient, q_coefficient in zip(coefficients[:2],
                                          (q_alpha, q_beta)):
        c_value = midpoint(coefficient)
        q_value = midpoint(q_coefficient)
        if abs(q_value) > 1e-14:
            breakpoint = -c_value / q_value
            if math.isfinite(breakpoint) and breakpoint > 0.0:
                candidates.add(float(breakpoint))
    # Evaluate the point LP dual directly.  Rebuilding interval geometry once
    # per candidate dominated the former generator on near-boundary boxes.
    point_lowers = [midpoint(value) for value in lowers]
    point_uppers = [midpoint(value) for value in uppers]
    point_coefficients = [midpoint(value) for value in coefficients]
    point_q = (midpoint(q_alpha), midpoint(q_beta), 0.0, 0.0)
    point_q_rhs = midpoint(q_rhs)
    point_rhs = midpoint(rhs)
    best = None
    for candidate in candidates:
        value = -candidate * point_q_rhs - point_rhs
        for coefficient, q_coefficient, lower, upper in zip(
            point_coefficients, point_q, point_lowers, point_uppers
        ):
            dual_coefficient = coefficient + candidate * q_coefficient
            value += min(dual_coefficient * lower,
                         dual_coefficient * upper)
        if best is None or value > best[0]:
            best = (value, candidate)
    return 0.0 if best is None else best[1]


def certify_dual(box, branch):
    qd_choice = branch[:2]
    residual_branch = local_residual_branch(branch)
    if tuple(branch) == P6_FMINUS_BRANCH:
        empty_gap, _ = qd_beta_empty_gap(box.r, box.a)
        if empty_gap is not None and empty_gap.lo > 0.0:
            return ["p6_qd_empty", empty_gap.lo.hex()]
    if tuple(branch) == DUAL_Y_BRANCH:
        bounds, _ = hard_branch_global_bounds(box.r, box.a)
        if bounds is None:
            return None
        h, A, E, B, norm_square = bounds
        empty_gap = -HALF - h
        if empty_gap.lo > 0.0:
            return ["hard_qd_empty", empty_gap.lo.hex()]
        norm_gap = ONE - norm_square
        if A.hi < 0.0 and E.lo > 0.0 and norm_gap.lo > 0.0:
            return ["hard_global", E.lo.hex(), norm_gap.lo.hex()]
        return None
    if tuple(branch) == BMINUS_BRANCH:
        bounds, _ = bminus_boundary_bounds(box.r, box.a)
        if bounds is None:
            return None
        h, gap = bounds
        empty_gap = -HALF - h
        if empty_gap.lo > 0.0:
            return ["bminus_qd_empty", empty_gap.lo.hex()]
        if gap.lo > 0.0:
            return ["bminus_union", gap.lo.hex()]
        return None
    if tuple(branch) == FPLUS_FPLUS_BRANCH:
        bounds, _ = fplus_fplus_boundary_bounds(box.r, box.a)
        if bounds is None:
            return None
        h, P, Q, x, y, gap = bounds
        empty_gap = -HALF - h
        if empty_gap.lo > 0.0:
            return ["fplus_qd_empty", empty_gap.lo.hex()]
        if (P.hi < 0.0 and Q.lo > 0.0 and x.lo > 0.0 and y.lo > 0.0
                and gap.lo > 0.0):
            return ["fplus_boundary", (-P.hi).hex(), Q.lo.hex(),
                    x.lo.hex(), y.lo.hex(), gap.lo.hex()]
        return None
    if is_owner_f_s_f_minus(branch):
        bounds, _ = owner_f_s_f_minus_global_bounds(box.r, box.a)
        if bounds is None:
            return None
        h, P, C, endpoint_gap = bounds
        empty_gap = -HALF - h
        if empty_gap.lo > 0.0:
            return ["sfminus_qd_empty", empty_gap.lo.hex()]
        if P.lo > 0.0 and endpoint_gap.lo > 0.0:
            return ["sfminus_global", P.lo.hex(),
                    endpoint_gap.lo.hex()]
        return None
    if tuple(branch) == Q_E_HARD_BRANCH:
        bounds, _ = q_e_hard_global_bounds(box.r, box.a)
        if bounds is None:
            return None
        empty_gap, coefficient_floor, A, E, B, norm_square = bounds
        if empty_gap.lo > 0.0:
            return ["qehard_qd_empty", empty_gap.lo.hex()]
        norm_gap = ONE - norm_square
        if (coefficient_floor.lo > 0.0 and A.hi < 0.0 and E.lo > 0.0
                and norm_gap.lo > 0.0):
            return ["qehard_global", coefficient_floor.lo.hex(), E.lo.hex(),
                    norm_gap.lo.hex()]
        return None
    if tuple(branch) == Q_E_FPLUS_BRANCH:
        bounds, _ = q_e_fplus_global_bounds(box.r, box.a)
        if bounds is None:
            return None
        empty_gap, coefficient_floor, G, H, C, D, K = bounds
        if empty_gap.lo > 0.0:
            return ["qefplus_qd_empty", empty_gap.lo.hex()]
        if (coefficient_floor.lo > 0.0 and G.hi < 0.0 and H.lo > 0.0
                and D.lo > 0.0 and K.lo > 0.0):
            return ["qefplus_global", coefficient_floor.lo.hex(),
                    (-G.hi).hex(), H.lo.hex(), D.lo.hex(), K.lo.hex()]
        return None
    if is_q_e_s_f_minus(branch):
        bounds, _ = q_e_s_f_minus_global_bounds(box.r, box.a)
        if bounds is None:
            return None
        empty_gap, P, Q, alpha_coefficient, endpoint_gap = bounds
        if empty_gap.lo > 0.0:
            return ["qesf_qd_empty", empty_gap.lo.hex()]
        if (P.lo > 0.0 and Q.lo > 0.0 and alpha_coefficient.lo > 0.0
                and endpoint_gap.lo > 0.0):
            return ["qesf_global", P.lo.hex(), Q.lo.hex(),
                    alpha_coefficient.lo.hex(), endpoint_gap.lo.hex()]
        return None
    endpoint = endpoint_owner_orientation(branch)
    if endpoint is not None:
        # The selected p9 face makes every nonendpoint S orientation
        # coordinate-empty.  At the sole closed endpoint, a q_e/+ Q--D
        # branch can already be impossible on the canonical D-coordinate
        # box.  Check that two-coordinate obstruction before constructing a
        # residual D--S dual: it is independent of the endpoint S frame and
        # remains well conditioned when the latter changes topology.
        if qd_choice == ("q_e", 1):
            common, _ = q_e_common_bounds(box.r, box.a)
            if common is not None:
                empty_gap = common[5]
                if empty_gap.lo > 0.0:
                    return ["endpoint_qe_qd_empty", endpoint.hex(),
                            empty_gap.lo.hex()]
        endpoint_b = m.exact(endpoint)
        endpoint_gap = residual_gap(
            box.a, endpoint_b, local_residual_branch(branch)
        )
        if endpoint_gap is None:
            return ["endpoint_empty", endpoint.hex()]
        if endpoint_gap.lo > 0.0:
            return ["endpoint_direct", endpoint.hex(), endpoint_gap.lo.hex()]
        endpoint_box = Box(box.r, box.a, endpoint_b, box.depth)
        multiplier = discover_multiplier(endpoint_box, branch)
        dual_gap, _ = residual_dual_gap(
            box.r, box.a, endpoint_b, branch[:2],
            local_residual_branch(branch), multiplier,
        )
        if dual_gap is not None and dual_gap.lo > 0.0:
            return ["endpoint_dual", endpoint.hex(), multiplier.hex(),
                    dual_gap.lo.hex()]
        return None
    gap_without_qd = residual_gap(box.a, box.b, residual_branch)
    if gap_without_qd is None:
        return ["empty"]
    if gap_without_qd.lo > 0.0:
        return ["direct", gap_without_qd.lo.hex()]
    multiplier = discover_multiplier(box, branch)
    gap, _ = residual_dual_gap(
        box.r, box.a, box.b, qd_choice, residual_branch, multiplier
    )
    if gap is not None and gap.lo > 0.0:
        return ["dual", multiplier.hex(), gap.lo.hex()]
    return None


def active_coordinates(branch):
    """Return the nonlinear coordinates on which this staged root depends."""
    if branch[0] == "guard":
        return ("r", "a")
    if branch[0] == "canonical_guard":
        return ("a",)
    if tuple(branch) == P6_FMINUS_BRANCH:
        # Q--D is the owner_f row (beta only), while the d_e D--S row has
        # identically zero beta coefficient.  Once the independent Q--D
        # coordinate interval is known nonempty, the residual contradiction
        # depends only on the two owner orientations.  Splitting r here merely
        # duplicates the same exact proof tree.
        return ("a", "b")
    if (tuple(branch) in (DUAL_Y_BRANCH, BMINUS_BRANCH,
                          FPLUS_FPLUS_BRANCH, Q_E_HARD_BRANCH,
                          Q_E_FPLUS_BRANCH)
            or is_owner_f_s_f_minus(branch)
            or is_q_e_s_f_minus(branch)
            or endpoint_owner_orientation(branch) is not None):
        return ("r", "a")
    if len(branch) == 4 and branch[2] in ("d_e", "d_f"):
        return ("r", "a")
    if (is_residual_branch(branch)
            and tuple(branch) not in (DUAL_Y_BRANCH, BMINUS_BRANCH)):
        residual_branch = local_residual_branch(branch)
        point_gap = residual_gap(
            m.exact(midpoint(A_RANGE)), m.exact(midpoint(B_RANGE)),
            residual_branch,
        )
        # This default is overridden box-locally in split_box below.
        if point_gap is not None and point_gap.lo > 0.0:
            return ("a", "b")
    return ("r", "a", "b")


def split_box(box, branch, force_r=False):
    eliminates_b = (tuple(branch) in (DUAL_Y_BRANCH, BMINUS_BRANCH,
                                      FPLUS_FPLUS_BRANCH, Q_E_HARD_BRANCH,
                                      Q_E_FPLUS_BRANCH)
                    or is_owner_f_s_f_minus(branch)
                    or is_q_e_s_f_minus(branch)
                    or endpoint_owner_orientation(branch) is not None)
    a_scale = (
        A_RANGE.hi - A_RANGE.lo
        if eliminates_b or tuple(branch) == P6_FMINUS_BRANCH else 2.0
    )
    widths = {
        "r": (box.r.hi - box.r.lo) / (R_RANGE.hi - R_RANGE.lo),
        "a": (box.a.hi - box.a.lo) / a_scale,
        "b": (box.b.hi - box.b.lo) / 2.0,
    }
    coordinates = active_coordinates(branch)
    if tuple(branch) == P6_FMINUS_BRANCH:
        residual_branch = local_residual_branch(branch)
        point_gap = residual_gap(
            m.exact(midpoint(box.a)), m.exact(midpoint(box.b)),
            residual_branch,
        )
        # Most of this root closes without Q--D and is genuinely independent
        # of r.  Retain r only beside the narrow direct-feasibility locus,
        # where the orthogonal Q--D beta interval supplies the contradiction.
        coordinates = (
            ("r", "a", "b")
            if point_gap is not None and point_gap.lo <= 1.0e-4
            else ("a", "b")
        )
    elif is_residual_branch(branch) and not eliminates_b:
        residual_branch = local_residual_branch(branch)
        point_gap = residual_gap(
            m.exact(midpoint(box.a)), m.exact(midpoint(box.b)),
            residual_branch,
        )
        if point_gap is None:
            empty_coordinates = point_empty_coordinates(
                m.exact(midpoint(box.a)), m.exact(midpoint(box.b)),
                residual_branch,
            )
            if ("b" in empty_coordinates
                    and (box.b.lo == B_RANGE.lo or box.b.hi == B_RANGE.hi)):
                # A selected face can be feasible only at b=+/-1 while every
                # nearby midpoint is coordinate-empty.  Keep subdividing the
                # other parameters as well so the closed endpoint is proved
                # by the D--S/Q--D gap instead of chasing an open empty side.
                coordinates = ("r", "a", "b")
            else:
                coordinates = empty_coordinates or ("a", "b")
        elif point_gap.lo > 0.0:
            coordinates = ("r", "a", "b")
        else:
            coordinates = ("r", "a", "b")
    coordinate = "r" if force_r else max(coordinates, key=widths.get)
    value = getattr(box, coordinate)
    split = midpoint(value)
    lo_value, hi_value = Interval(value.lo, split), Interval(split, value.hi)
    values = {"r": box.r, "a": box.a, "b": box.b}
    lo_values, hi_values = dict(values), dict(values)
    lo_values[coordinate], hi_values[coordinate] = lo_value, hi_value
    return (
        coordinate,
        split,
        Box(**lo_values, depth=box.depth + 1),
        Box(**hi_values, depth=box.depth + 1),
    )


def generate_tree(box, branch):
    if branch[0] == "canonical_guard":
        gap = canonical_face_gap(box.a)
        if gap.lo > 0.0:
            return ["canonical_empty", gap.lo.hex()]
        if box.depth >= MAX_DEPTH:
            raise AssertionError(("maximum canonical depth", branch, box))
        coordinate, split, lo, hi = split_box(box, branch, False)
        return ["split", coordinate, split.hex(),
                generate_tree(lo, branch), generate_tree(hi, branch)]
    terms = m.channel_terms(box.r)
    remaining = terms.remaining
    if remaining.hi < 0.0:
        return ["prune", remaining.hi.hex()]
    if is_residual_branch(branch):
        certified = certify_dual(box, branch)
        if certified is not None:
            return certified
    else:
        certified = certify(box, branch)
        if certified is not None:
            margin, sparse = certified
            return ["leaf", margin.hex(), sparse]
    if box.depth >= MAX_DEPTH:
        raise AssertionError(("maximum depth", branch, box))
    normalized_r = (box.r.hi - box.r.lo) / (R_RANGE.hi - R_RANGE.lo)
    force_r = remaining.lo < 0.0 <= remaining.hi and normalized_r > 2**-14
    if (tuple(branch) in (DUAL_Y_BRANCH, BMINUS_BRANCH,
                          FPLUS_FPLUS_BRANCH, Q_E_HARD_BRANCH,
                          Q_E_FPLUS_BRANCH)
            or is_owner_f_s_f_minus(branch)
            or is_q_e_s_f_minus(branch)
            or endpoint_owner_orientation(branch) is not None):
        # The b-eliminated inequalities themselves close the short infeasible
        # channel tail, so no special endpoint resolution is needed here.
        force_r = False
    if (is_residual_branch(branch)
            and endpoint_owner_orientation(branch) is None
            and not is_owner_f_s_f_minus(branch)
            and not is_q_e_s_f_minus(branch)
            and tuple(branch) not in (DUAL_Y_BRANCH, BMINUS_BRANCH,
                                      FPLUS_FPLUS_BRANCH, Q_E_HARD_BRANCH,
                                      Q_E_FPLUS_BRANCH)):
        residual_branch = local_residual_branch(branch)
        point_gap = residual_gap(
            m.exact(midpoint(box.a)), m.exact(midpoint(box.b)),
            residual_branch,
        )
        if point_gap is None or point_gap.lo > 0.0:
            force_r = False
    coordinate, split, lo, hi = split_box(box, branch, force_r)
    return ["split", coordinate, split.hex(),
            generate_tree(lo, branch), generate_tree(hi, branch)]


def replay_tree(tree, box, branch, stats):
    stats["nodes"] += 1
    stats["maximum_depth"] = max(stats["maximum_depth"], box.depth)
    tag = tree[0]
    if tag == "prune":
        remaining = m.channel_terms(box.r).remaining
        if remaining.hi >= 0.0 or tree[1] != remaining.hi.hex():
            raise AssertionError(("bad prune", branch, box))
        stats["prunes"] += 1
        return
    if tag == "canonical_empty":
        if branch[0] != "canonical_guard" or len(tree) != 2:
            raise AssertionError(tree)
        gap = canonical_face_gap(box.a)
        if gap.lo <= 0.0 or gap.lo.hex() != tree[1]:
            raise AssertionError(("bad canonical leaf", box, gap))
        stats["leaves"] += 1
        stats["minimum_margin"] = min(stats["minimum_margin"], gap.lo)
        return
    if tag == "empty":
        if not is_residual_branch(branch):
            raise AssertionError(("empty non-residual branch", branch))
        residual_branch = local_residual_branch(branch)
        if residual_components(box.a, box.b, residual_branch) is not None:
            raise AssertionError(("bad empty leaf", branch, box))
        stats["leaves"] += 1
        return
    if tag == "direct":
        if len(tree) != 2 or not is_residual_branch(branch):
            raise AssertionError(tree)
        residual_branch = local_residual_branch(branch)
        gap = residual_gap(box.a, box.b, residual_branch)
        if gap is None or gap.lo <= 0.0 or gap.lo.hex() != tree[1]:
            raise AssertionError(("bad direct leaf", branch, box, gap))
        stats["leaves"] += 1
        stats["minimum_margin"] = min(stats["minimum_margin"], gap.lo)
        return
    if tag == "p6_qd_empty":
        if len(tree) != 2 or tuple(branch) != P6_FMINUS_BRANCH:
            raise AssertionError(tree)
        gap, _ = qd_beta_empty_gap(box.r, box.a)
        if gap is None or gap.lo <= 0.0 or gap.lo.hex() != tree[1]:
            raise AssertionError(("bad p6 QD leaf", box, gap))
        stats["leaves"] += 1
        stats["minimum_margin"] = min(stats["minimum_margin"], gap.lo)
        return
    if tag == "hard_qd_empty":
        if len(tree) != 2 or tuple(branch) != DUAL_Y_BRANCH:
            raise AssertionError(tree)
        bounds, _ = hard_branch_global_bounds(box.r, box.a)
        if bounds is None:
            raise AssertionError(("missing hard bounds", box))
        gap = -HALF - bounds[0]
        if gap.lo <= 0.0 or gap.lo.hex() != tree[1]:
            raise AssertionError(("bad hard QD leaf", box, gap))
        stats["leaves"] += 1
        stats["minimum_margin"] = min(stats["minimum_margin"], gap.lo)
        return
    if tag == "hard_global":
        if len(tree) != 3 or tuple(branch) != DUAL_Y_BRANCH:
            raise AssertionError(tree)
        bounds, _ = hard_branch_global_bounds(box.r, box.a)
        if bounds is None:
            raise AssertionError(("missing hard bounds", box))
        _, A, E, _, norm_square = bounds
        norm_gap = ONE - norm_square
        if (A.hi >= 0.0 or E.lo <= 0.0 or norm_gap.lo <= 0.0
                or E.lo.hex() != tree[1]
                or norm_gap.lo.hex() != tree[2]):
            raise AssertionError(("bad hard global leaf", box, bounds))
        stats["leaves"] += 1
        stats["minimum_margin"] = min(
            stats["minimum_margin"], E.lo, norm_gap.lo
        )
        return
    if tag in ("bminus_qd_empty", "bminus_union"):
        if len(tree) != 2 or tuple(branch) != BMINUS_BRANCH:
            raise AssertionError(tree)
        bounds, _ = bminus_boundary_bounds(box.r, box.a)
        if bounds is None:
            raise AssertionError(("missing bminus bounds", box))
        h, endpoint_gap = bounds
        gap = -HALF - h if tag == "bminus_qd_empty" else endpoint_gap
        if gap.lo <= 0.0 or gap.lo.hex() != tree[1]:
            raise AssertionError(("bad bminus leaf", box, bounds))
        stats["leaves"] += 1
        stats["minimum_margin"] = min(stats["minimum_margin"], gap.lo)
        return
    if tag in ("fplus_qd_empty", "fplus_boundary"):
        expected_length = 2 if tag == "fplus_qd_empty" else 6
        if (len(tree) != expected_length
                or tuple(branch) != FPLUS_FPLUS_BRANCH):
            raise AssertionError(tree)
        bounds, _ = fplus_fplus_boundary_bounds(box.r, box.a)
        if bounds is None:
            raise AssertionError(("missing fplus bounds", box))
        h, P, Q, x, y, boundary_gap = bounds
        if tag == "fplus_qd_empty":
            gap = -HALF - h
            if gap.lo <= 0.0 or gap.lo.hex() != tree[1]:
                raise AssertionError(("bad fplus QD leaf", box, bounds))
        else:
            # p5=f+ is coordinate-empty below its exact first-quadrant
            # boundary u*S-t*C=0.  Above it, P<0<Q makes the displayed gap
            # strictly increase with the S angle; y>0 validates mu=y.
            if (branch[4:] != ("f+", "f+") or P.hi >= 0.0
                    or Q.lo <= 0.0 or x.lo <= 0.0 or y.lo <= 0.0
                    or boundary_gap.lo <= 0.0
                    or (-P.hi).hex() != tree[1]
                    or Q.lo.hex() != tree[2]
                    or x.lo.hex() != tree[3]
                    or y.lo.hex() != tree[4]
                    or boundary_gap.lo.hex() != tree[5]):
                raise AssertionError(("bad fplus boundary leaf", box, bounds))
            gap = boundary_gap
        stats["leaves"] += 1
        stats["minimum_margin"] = min(stats["minimum_margin"], gap.lo)
        return
    if tag in ("sfminus_qd_empty", "sfminus_global"):
        expected_length = 2 if tag == "sfminus_qd_empty" else 3
        if len(tree) != expected_length or not is_owner_f_s_f_minus(branch):
            raise AssertionError(tree)
        bounds, _ = owner_f_s_f_minus_global_bounds(box.r, box.a)
        if bounds is None:
            raise AssertionError(("missing s_f/- bounds", box))
        h, P, _, endpoint_gap = bounds
        if tag == "sfminus_qd_empty":
            gap = -HALF - h
            if gap.lo <= 0.0 or gap.lo.hex() != tree[1]:
                raise AssertionError(("bad s_f/- QD leaf", box, bounds))
        else:
            if (P.lo <= 0.0 or endpoint_gap.lo <= 0.0
                    or P.lo.hex() != tree[1]
                    or endpoint_gap.lo.hex() != tree[2]):
                raise AssertionError(("bad s_f/- global leaf", box, bounds))
            gap = endpoint_gap
        stats["leaves"] += 1
        stats["minimum_margin"] = min(stats["minimum_margin"], gap.lo)
        return
    if tag in ("qehard_qd_empty", "qehard_global"):
        expected_length = 2 if tag == "qehard_qd_empty" else 4
        if len(tree) != expected_length or tuple(branch) != Q_E_HARD_BRANCH:
            raise AssertionError(tree)
        bounds, _ = q_e_hard_global_bounds(box.r, box.a)
        if bounds is None:
            raise AssertionError(("missing q_e hard bounds", box))
        empty_gap, coefficient_floor, A, E, _, norm_square = bounds
        if tag == "qehard_qd_empty":
            gap = empty_gap
            if gap.lo <= 0.0 or gap.lo.hex() != tree[1]:
                raise AssertionError(("bad q_e hard QD leaf", box, bounds))
        else:
            norm_gap = ONE - norm_square
            if (coefficient_floor.lo <= 0.0 or A.hi >= 0.0 or E.lo <= 0.0
                    or norm_gap.lo <= 0.0
                    or coefficient_floor.lo.hex() != tree[1]
                    or E.lo.hex() != tree[2]
                    or norm_gap.lo.hex() != tree[3]):
                raise AssertionError(("bad q_e hard global leaf", box,
                                      bounds))
            gap = norm_gap
        stats["leaves"] += 1
        stats["minimum_margin"] = min(stats["minimum_margin"], gap.lo)
        return
    if tag in ("qefplus_qd_empty", "qefplus_global"):
        expected_length = 2 if tag == "qefplus_qd_empty" else 6
        if len(tree) != expected_length or tuple(branch) != Q_E_FPLUS_BRANCH:
            raise AssertionError(tree)
        bounds, _ = q_e_fplus_global_bounds(box.r, box.a)
        if bounds is None:
            raise AssertionError(("missing q_e fplus bounds", box))
        empty_gap, coefficient_floor, G, H, _, D, K = bounds
        if tag == "qefplus_qd_empty":
            gap = empty_gap
            if gap.lo <= 0.0 or gap.lo.hex() != tree[1]:
                raise AssertionError(("bad q_e fplus QD leaf", box, bounds))
        else:
            if (coefficient_floor.lo <= 0.0 or G.hi >= 0.0 or H.lo <= 0.0
                    or D.lo <= 0.0 or K.lo <= 0.0
                    or coefficient_floor.lo.hex() != tree[1]
                    or (-G.hi).hex() != tree[2]
                    or H.lo.hex() != tree[3]
                    or D.lo.hex() != tree[4]
                    or K.lo.hex() != tree[5]):
                raise AssertionError(("bad q_e fplus global leaf", box,
                                      bounds))
            gap = K
        stats["leaves"] += 1
        stats["minimum_margin"] = min(stats["minimum_margin"], gap.lo)
        return
    if tag in ("qesf_qd_empty", "qesf_global"):
        expected_length = 2 if tag == "qesf_qd_empty" else 5
        if len(tree) != expected_length or not is_q_e_s_f_minus(branch):
            raise AssertionError(tree)
        bounds, _ = q_e_s_f_minus_global_bounds(box.r, box.a)
        if bounds is None:
            raise AssertionError(("missing q_e s_f bounds", box))
        empty_gap, P, Q, alpha_coefficient, endpoint_gap = bounds
        if tag == "qesf_qd_empty":
            gap = empty_gap
            if gap.lo <= 0.0 or gap.lo.hex() != tree[1]:
                raise AssertionError(("bad q_e s_f QD leaf", box, bounds))
        else:
            if (P.lo <= 0.0 or Q.lo <= 0.0
                    or alpha_coefficient.lo <= 0.0
                    or endpoint_gap.lo <= 0.0
                    or P.lo.hex() != tree[1]
                    or Q.lo.hex() != tree[2]
                    or alpha_coefficient.lo.hex() != tree[3]
                    or endpoint_gap.lo.hex() != tree[4]):
                raise AssertionError(("bad q_e s_f global leaf", box,
                                      bounds))
            gap = endpoint_gap
        stats["leaves"] += 1
        stats["minimum_margin"] = min(stats["minimum_margin"], gap.lo)
        return
    if tag in ("endpoint_qe_qd_empty", "endpoint_empty", "endpoint_direct",
               "endpoint_dual"):
        if not is_residual_branch(branch):
            raise AssertionError(tree)
        expected_length = {
            "endpoint_qe_qd_empty": 3,
            "endpoint_empty": 2,
            "endpoint_direct": 3,
            "endpoint_dual": 4,
        }[tag]
        if len(tree) != expected_length:
            raise AssertionError(tree)
        endpoint = replay_endpoint_topology(branch, tree[1])
        if tag == "endpoint_qe_qd_empty":
            if tuple(branch[:2]) != ("q_e", 1):
                raise AssertionError(("bad endpoint q_e branch", branch))
            common, _ = q_e_common_bounds(box.r, box.a)
            if common is None:
                raise AssertionError(("missing endpoint q_e bounds", box))
            gap = common[5]
            if gap.lo <= 0.0 or gap.lo.hex() != tree[2]:
                raise AssertionError(("bad endpoint q_e QD leaf", branch,
                                      box, gap))
            stats["leaves"] += 1
            stats["minimum_margin"] = min(stats["minimum_margin"], gap.lo)
            return
        endpoint_b = m.exact(endpoint)
        residual_branch = local_residual_branch(branch)
        if tag == "endpoint_empty":
            if residual_components(box.a, endpoint_b,
                                   residual_branch) is not None:
                raise AssertionError(("bad endpoint-empty leaf", branch, box))
            stats["leaves"] += 1
            return
        if tag == "endpoint_direct":
            gap = residual_gap(box.a, endpoint_b, residual_branch)
            if gap is None or gap.lo <= 0.0 or gap.lo.hex() != tree[2]:
                raise AssertionError(("bad endpoint-direct leaf", branch,
                                      box, gap))
        else:
            multiplier = float.fromhex(tree[2])
            if (not math.isfinite(multiplier) or multiplier < 0.0
                    or multiplier.hex() != tree[2]):
                raise AssertionError(("bad endpoint multiplier", tree[2]))
            gap, _ = residual_dual_gap(
                box.r, box.a, endpoint_b, branch[:2], residual_branch,
                multiplier,
            )
            if gap is None or gap.lo <= 0.0 or gap.lo.hex() != tree[3]:
                raise AssertionError(("bad endpoint-dual leaf", branch,
                                      box, gap))
        stats["leaves"] += 1
        stats["minimum_margin"] = min(stats["minimum_margin"], gap.lo)
        return
    if tag == "dual_y":
        if len(tree) != 2 or tuple(branch) != DUAL_Y_BRANCH:
            raise AssertionError(tree)
        gap, y = residual_dual_y_gap(
            box.r, box.a, box.b, local_residual_branch(branch)
        )
        if (gap is None or y.lo < 0.0 or gap.lo <= 0.0
                or gap.lo.hex() != tree[1]):
            raise AssertionError(("bad dual_y leaf", branch, box, gap, y))
        stats["leaves"] += 1
        stats["minimum_margin"] = min(stats["minimum_margin"], gap.lo)
        return
    if tag == "direct_y_negative":
        if len(tree) != 2 or tuple(branch) != DUAL_Y_BRANCH:
            raise AssertionError(tree)
        gap, x, y = residual_y_negative_gap(box.a, box.b)
        if (gap is None or x.lo < 0.0 or y.hi > 0.0 or gap.lo <= 0.0
                or gap.lo.hex() != tree[1]):
            raise AssertionError(("bad negative-y leaf", branch, box, gap, x, y))
        stats["leaves"] += 1
        stats["minimum_margin"] = min(stats["minimum_margin"], gap.lo)
        return
    if tag == "dual_y_union":
        if len(tree) != 3 or tuple(branch) != DUAL_Y_BRANCH:
            raise AssertionError(tree)
        negative_gap, x, y_negative = residual_y_negative_gap(box.a, box.b)
        dual_gap, y = residual_dual_y_gap(
            box.r, box.a, box.b, local_residual_branch(branch)
        )
        if (negative_gap is None or dual_gap is None or x.lo < 0.0
                or not y_negative.lo <= 0.0 <= y_negative.hi
                or negative_gap.lo <= 0.0 or dual_gap.lo <= 0.0
                or negative_gap.lo.hex() != tree[1]
                or dual_gap.lo.hex() != tree[2]):
            raise AssertionError(("bad dual-y union", box, negative_gap,
                                  dual_gap, x, y_negative, y))
        stats["leaves"] += 1
        stats["minimum_margin"] = min(
            stats["minimum_margin"], negative_gap.lo, dual_gap.lo
        )
        return
    if tag == "qd_beta_empty":
        if len(tree) != 2 or tuple(branch) != DUAL_Y_BRANCH:
            raise AssertionError(tree)
        gap, _ = qd_beta_empty_gap(box.r, box.a)
        if gap is None or gap.lo <= 0.0 or gap.lo.hex() != tree[1]:
            raise AssertionError(("bad qd-beta leaf", branch, box, gap))
        stats["leaves"] += 1
        stats["minimum_margin"] = min(stats["minimum_margin"], gap.lo)
        return
    if tag == "dual":
        if len(tree) != 3 or not is_residual_branch(branch):
            raise AssertionError(tree)
        multiplier = float.fromhex(tree[1])
        if (not math.isfinite(multiplier) or multiplier < 0.0
                or multiplier.hex() != tree[1]):
            raise AssertionError(("bad multiplier", tree[1]))
        qd_choice = branch[:2]
        residual_branch = local_residual_branch(branch)
        gap, _ = residual_dual_gap(
            box.r, box.a, box.b, qd_choice, residual_branch, multiplier
        )
        if gap is None or gap.lo <= 0.0 or gap.lo.hex() != tree[2]:
            raise AssertionError(("bad dual leaf", branch, box, gap))
        stats["leaves"] += 1
        stats["minimum_margin"] = min(stats["minimum_margin"], gap.lo)
        return
    if tag == "leaf":
        rows, _ = certificate_rows(box.r, box.a, box.b, branch)
        if rows is None:
            raise AssertionError("leaf on pruned box")
        margin = replay_weights(rows, tree[2])
        if tree[1] != margin.hex():
            raise AssertionError((tree[1], margin.hex()))
        stats["leaves"] += 1
        stats["minimum_margin"] = min(stats["minimum_margin"], margin)
        return
    if tag != "split" or len(tree) != 5:
        raise AssertionError(tree[:2])
    coordinate, encoded = tree[1], tree[2]
    value = getattr(box, coordinate)
    split = float.fromhex(encoded)
    if not value.lo < split < value.hi or split.hex() != encoded:
        raise AssertionError((coordinate, encoded))
    values = {"r": box.r, "a": box.a, "b": box.b}
    lo_values, hi_values = dict(values), dict(values)
    lo_values[coordinate] = Interval(value.lo, split)
    hi_values[coordinate] = Interval(split, value.hi)
    stats["splits"] += 1
    replay_tree(tree[3], Box(**lo_values, depth=box.depth + 1), branch, stats)
    replay_tree(tree[4], Box(**hi_values, depth=box.depth + 1), branch, stats)


def root_for_branch(branch):
    if branch[0] == "guard":
        a_range = GUARD_RANGES[branch[3]]
        r_range = R_RANGE
    elif branch[0] == "canonical_guard":
        a_range = CANONICAL_GUARD_RANGE
        r_range = R_RANGE
    else:
        a_range = A_RANGE
        r_range = LOW_R_RANGE
    return Box(r_range, a_range, B_RANGE)


def validate_identities() -> dict[str, Any]:
    """Audit the exact handoff from the endpoint-disjunction certificate."""
    def overlaps(first: Interval, second: Interval) -> bool:
        return max(first.lo, second.lo) <= min(first.hi, second.hi)

    expected_residual = (
        ("e-", "e+", "owner_f", -1),
        ("e-", "e+", "q_e", 1),
    )
    if endpoint.P13_RESIDUAL_BRANCHES != expected_residual:
        raise AssertionError(endpoint.P13_RESIDUAL_BRANCHES)
    if (DELTA_EXACT != Fraction(1, 200)
            or m.DELTA_EXACT != DELTA_EXACT
            or m.CHANNEL_RADIUS_EXACT != CHANNEL_RADIUS):
        raise AssertionError("injected T12 geometry parameters changed")
    sample_r, sample_a = m.exact(0.18), m.exact(-0.19)
    checked = 0
    for residual, qd_choice in zip(expected_residual, QD_CHOICES):
        base_rows, base_remaining = m.build_rows(sample_r, sample_a, *residual)
        guard_rows, guard_remaining = build_guard_rows(
            sample_r, sample_a, ("guard", *qd_choice, "low")
        )
        if base_rows is None or guard_rows is None:
            raise AssertionError("sample handoff unexpectedly pruned")
        if guard_remaining != base_remaining:
            raise AssertionError("channel remaining mismatch")
        expected_indices = (0, 1, 2, 3, 8, 9, 10)
        for guard_row, index in zip(guard_rows, expected_indices):
            if not all(overlaps(left, right) for left, right in zip(
                (guard_row[0], guard_row[1], guard_row[4]), base_rows[index]
            )):
                raise AssertionError((qd_choice, index))
        checked += 1
    return {
        "endpoint_kind": endpoint.KIND,
        "endpoint_delta": str(endpoint.DELTA),
        "endpoint_residual_branches": [list(branch) for branch in expected_residual],
        "derived_qd_choices": [list(choice) for choice in QD_CHOICES],
        "source_delta": str(m.DELTA_EXACT),
        "source_channel_radius": str(m.CHANNEL_RADIUS_EXACT),
        "sample_reduced_parameters": ["0.18", "-0.19"],
        "matched_guard_row_sets": checked,
        "matched_source_row_indices": [0, 1, 2, 3, 8, 9, 10],
    }


def expected_guard_statement():
    return {
        "conditional_on": [
            "T12 channel geometry",
            "p13 has a canonical singleton owner D",
            "p10 leaves D through e- and p14 leaves D through e+",
            "the Q--D SAT branch is one of residual_qd_choices",
        ],
        "residual_qd_choices": [list(choice) for choice in QD_CHOICES],
        "conclusion": "the reduced orientation of D lies in the closed window",
        "orientation_window": [str(value) for value in HANDOFF_A_EXACT],
        "guard_roots": [
            list(branch) for branch in BRANCHES if branch[0] == "guard"
        ],
    }


def expected_canonical_refinement_statement():
    return {
        "conditional_on": expected_guard_statement()["conclusion"],
        "argument": "the canonical p10 e- and p14 e+ alpha bounds conflict",
        "excluded_interval": [str(OWNER_A_EXACT[1]),
                              str(HANDOFF_A_EXACT[1])],
        "working_orientation_window": [str(value) for value in OWNER_A_EXACT],
        "guard_root": ["canonical_guard", "high"],
    }


def expected_statement() -> dict[str, Any]:
    return {
        "delta": str(DELTA_EXACT),
        "channel_reduced_interval": [str(CUT), str(R_UPPER)],
        "inherited_channel_radius": str(CHANNEL_RADIUS),
        "guard_owner_reduced_interval": [
            str(value) for value in HANDOFF_A_EXACT
        ],
        "working_owner_reduced_interval": [
            str(value) for value in OWNER_A_EXACT
        ],
        "endpoint_residual_branches": [
            list(branch) for branch in endpoint.P13_RESIDUAL_BRANCHES
        ],
        "residual_qd_choices": [list(choice) for choice in QD_CHOICES],
        "conditional_on": [
            "T12 channel geometry",
            "p13 has a canonical singleton owner D",
            "p10 leaves D through e- and p14 leaves D through e+",
            "the Q--D separating SAT axis is one of residual_qd_choices",
        ],
        "conclusion_cases": ["p10_lost", "high_r_singleton_handoff"],
        "p10_lost_on_low_r_interval": [str(CUT), str(TAIL_CUT)],
        "high_r_singleton_handoff": {
            "channel_reduced_interval": [str(TAIL_CUT), str(R_UPPER)],
            "owner_reduced_interval": [str(value) for value in OWNER_A_EXACT],
            "meaning": (
                "p10 may have a singleton owner; all D--S axes and p5/p9 "
                "escape faces are handed to the L1-exclusion theorem"
            ),
        },
        "singleton_exclusions_used": ["p5", "p9", "p6"],
        "deliberately_omitted": [
            "wall constraints", "Q--S separation", "all other point exclusions",
        ],
    }


def expected_stages() -> dict[str, int]:
    return {
        "D-only orientation guard roots": sum(
            branch[0] == "guard" for branch in BRANCHES
        ),
        "canonical orientation refinement roots": sum(
            branch[0] == "canonical_guard" for branch in BRANCHES
        ),
        "D--S support roots": sum(
            len(branch) == 4 and branch[0] != "guard" for branch in BRANCHES
        ),
        "p5 refinement roots": sum(len(branch) == 5 for branch in BRANCHES),
        "p9 refinement roots": sum(len(branch) == 6 for branch in BRANCHES),
        "p6 refinement roots": sum(len(branch) == 7 for branch in BRANCHES),
    }


def expected_p5_survivors() -> dict[str, list[list[Any]]]:
    return {
        f"{choice[0]},{choice[1]}": [list(branch) for branch in survivors]
        for choice, survivors in P5_SURVIVORS.items()
    }


def payload():
    branches = []
    manifest = BRANCHES
    for index, branch in enumerate(manifest):
        print(f"generate {index + 1}/{len(manifest)} {branch}", flush=True)
        started = time.monotonic()
        root = root_for_branch(branch)
        tree = generate_tree(root, branch)
        stack, nodes, leaves = [tree], 0, 0
        while stack:
            node = stack.pop()
            nodes += 1
            if node[0] not in ("split", "prune"):
                leaves += 1
            elif node[0] == "split":
                stack.extend((node[3], node[4]))
        print(f"done {branch}: nodes={nodes} leaves={leaves} "
              f"seconds={time.monotonic() - started:.3f}", flush=True)
        branches.append([list(branch), tree])
    result = {
        "kind": KIND,
        "status": "certified",
        "delta": str(DELTA_EXACT),
        "r_range": [R_RANGE.lo.hex(), R_RANGE.hi.hex()],
        "owner_orientation_window": [str(value) for value in OWNER_A_EXACT],
        "domain_audit": validate_domain(),
        "identity_audit": validate_identities(),
        "orientation_guard_statement": expected_guard_statement(),
        "canonical_guard_refinement": expected_canonical_refinement_statement(),
        "statement": expected_statement(),
        "stages": expected_stages(),
        "D--S_survivors": [list(choice) for choice in DS_SURVIVORS],
        "p5_survivors": expected_p5_survivors(),
        "branches": branches,
    }
    result["transcript_sha256"] = hashlib.sha256(
        canonical_bytes(branches)
    ).hexdigest()
    return result


def canonical_bytes(data):
    return (
        json.dumps(data, sort_keys=True, separators=(",", ":")) + "\n"
    ).encode("utf-8")


def replay(data):
    if data.get("kind") != KIND or data.get("status") != "certified":
        raise AssertionError(data.get("kind"))
    expected = [list(branch) for branch in BRANCHES]
    if data.get("delta") != str(DELTA_EXACT):
        raise AssertionError("delta mismatch")
    if data.get("r_range") != [R_RANGE.lo.hex(), R_RANGE.hi.hex()]:
        raise AssertionError("r range mismatch")
    if data.get("owner_orientation_window") != [
        str(value) for value in OWNER_A_EXACT
    ]:
        raise AssertionError("owner orientation window mismatch")
    if data.get("domain_audit") != validate_domain():
        raise AssertionError("domain audit mismatch")
    if data.get("identity_audit") != validate_identities():
        raise AssertionError("identity audit mismatch")
    if data.get("orientation_guard_statement") != expected_guard_statement():
        raise AssertionError("orientation guard statement mismatch")
    if (data.get("canonical_guard_refinement")
            != expected_canonical_refinement_statement()):
        raise AssertionError("canonical guard refinement mismatch")
    if data.get("statement") != expected_statement():
        raise AssertionError("statement mismatch")
    if data.get("stages") != expected_stages():
        raise AssertionError("stages mismatch")
    if data.get("D--S_survivors") != [list(choice) for choice in DS_SURVIVORS]:
        raise AssertionError("D--S survivors mismatch")
    if data.get("p5_survivors") != expected_p5_survivors():
        raise AssertionError("p5 survivors mismatch")
    if [entry[0] for entry in data["branches"]] != expected:
        raise AssertionError("branch manifest mismatch")
    stats = {
        "roots": len(expected),
        "nodes": 0,
        "leaves": 0,
        "prunes": 0,
        "splits": 0,
        "maximum_depth": 0,
        "minimum_margin": math.inf,
    }
    for encoded_branch, tree in data["branches"]:
        branch = tuple(encoded_branch)
        root = root_for_branch(branch)
        replay_tree(tree, root, branch, stats)
    expected_transcript = hashlib.sha256(
        canonical_bytes(data["branches"])
    ).hexdigest()
    if data.get("transcript_sha256") != expected_transcript:
        raise AssertionError("transcript hash mismatch")
    stats["sha256"] = hashlib.sha256(canonical_bytes(data)).hexdigest()
    return stats


def replay_certificate(path: Path = DEFAULT_CERTIFICATE) -> dict[str, Any]:
    data = json.loads(path.read_text(encoding="utf-8"))
    return replay(data)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--certificate", type=Path, default=DEFAULT_CERTIFICATE)
    parser.add_argument("--generate", action="store_true")
    args = parser.parse_args()
    if args.generate:
        data = payload()
        args.certificate.write_bytes(canonical_bytes(data))
    print(json.dumps(replay_certificate(args.certificate), indent=2))


if __name__ == "__main__":
    main()
