#!/usr/bin/env python3
"""Replay the final 32 lower Green ``L1`` branches by interval Farkas trees.

The exact F--A pruning theorem leaves 64 structural branches.  This module
first constructs those branches as finite tuples and checks their elimination
by five proved theorem families (plus one explicitly overlapping elementary
lemma).  Their exact union has size 32.  The 32 residual branches partition
into eleven deliberately relaxed translation LPs:

* five ``FA=e, p1=0`` rows, each dropping both the D-neighbour and p6 rows and
  therefore representing four exact branches;
* six ``p1=3, p6=2`` rows, each dropping the D-neighbour row and therefore
  representing two exact branches.

For each relaxation a committed certificate is a closed binary tree over the
threaded beta-sine and two carrier sines.  A split record stores only its
coordinate: the checker reconstructs the exact binary64 bisection, verifies
the two closed children cover their parent, and changes no other coordinate.
A leaf stores nonnegative reduced dyadic row weights.  The checker rebuilds
every angle-dependent inequality with outward-rounded interval arithmetic.
The weighted variable coefficients need not cancel: all six residuals are
bounded against explicit intervals for ``U,V,X,Y,Z,W``.  A leaf is accepted
only if the resulting outward upper endpoint for the common slack is finite
and strictly negative.

SciPy/HiGHS is not imported during normal replay.  The opt-in ``--emit`` mode
uses it only to propose midpoint multipliers and adaptive splits.  Every
persisted multiplier and every emitted leaf is then checked by the same
optimizer-independent replay path.  This is a local branch certificate, not
an atlas source and not by itself a complete middle-domino proof.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any, Iterable

try:
    import s17_green_l1_branch_pruning as pruning
    import s17_green_l1_escape_a_fminus as escape_a_fminus
    import s17_green_l1_escape_a_gminus as escape_a_gminus
    import s17_green_l1_hard_global as hard_global
    from s17_green_adjacent_threading import (
        DEFECT_LENGTH,
        HORIZONTAL_STEP,
        ROW_STEP,
        SIN_BETA_MAX_EXACT_FORM,
        SQRT2,
        Interval,
        down,
        exact_float,
        square_interval,
        sqrt_interval,
        up,
        validate_geometry,
    )
except ModuleNotFoundError:  # pragma: no cover - package-style import
    from scripts import s17_green_l1_branch_pruning as pruning
    from scripts import s17_green_l1_escape_a_fminus as escape_a_fminus
    from scripts import s17_green_l1_escape_a_gminus as escape_a_gminus
    from scripts import s17_green_l1_hard_global as hard_global
    from scripts.s17_green_adjacent_threading import (
        DEFECT_LENGTH,
        HORIZONTAL_STEP,
        ROW_STEP,
        SIN_BETA_MAX_EXACT_FORM,
        SQRT2,
        Interval,
        down,
        exact_float,
        square_interval,
        sqrt_interval,
        up,
        validate_geometry,
    )


KIND = "s17_green_l1_lower_residual_v1"
ROOT = Path(__file__).resolve().parents[1]
DEFAULT_CERTIFICATE = (
    ROOT / "doc" / "certificates" / "s17-green-l1-lower-residual.cert.json"
)
THEOREM_SCOPE = (
    "lower Green L1 branch only; exact 64-to-32 theorem ledger and "
    "eleven relaxed residual interval-Farkas rows"
)

PointI = tuple[Interval, Interval]
ZERO = Interval(0.0, 0.0)
ONE = Interval(1.0, 1.0)
Y0 = SQRT2 - 0.5
SHEAR = 4.0 * ROW_STEP - 3.0
ANGLE_BOUND = SIN_BETA_MAX_EXACT_FORM.hi
WEIGHT_BITS = 30


@dataclass(frozen=True, order=True, slots=True)
class Branch:
    """One canonical branch after exact F--A pruning."""

    fa_kind: str
    p1: int
    p6: int
    d_escape: str
    ad_axis: str
    ad_sign: int

    def name(self) -> str:
        return (
            f"fa={self.fa_kind},p1={self.p1},p6={self.p6},"
            f"d={self.d_escape},ad={self.ad_axis}{self.ad_sign:+d}"
        )


def structural_survivors() -> frozenset[Branch]:
    """Return the canonical 64 branches, not the original 192 product."""

    outside = tuple(
        ("e", p1, p6) for p1, p6 in pruning.FA_E_SURVIVORS
    ) + tuple(("f", p1, p6) for p1, p6 in pruning.FA_F_SURVIVORS)
    result = frozenset(
        Branch(fa_kind, p1, p6, d_escape, ad_axis, ad_sign)
        for fa_kind, p1, p6 in outside
        for d_escape in ("A", "B")
        for ad_axis in ("f", "m", "g", "h")
        for ad_sign in (-1, 1)
    )
    assert len(result) == 64
    return result


@dataclass(frozen=True, slots=True)
class Relaxation:
    name: str
    fa_kind: str
    ad_axis: str
    ad_sign: int
    p1: int
    keep_p6: bool
    exact_multiplicity: int

    def exact_cases(self, universe: Iterable[Branch]) -> frozenset[Branch]:
        return frozenset(
            branch
            for branch in universe
            if branch.fa_kind == self.fa_kind
            and branch.p1 == self.p1
            and branch.ad_axis == self.ad_axis
            and branch.ad_sign == self.ad_sign
            and (not self.keep_p6 or branch.p6 == 2)
        )


RELAXATIONS = (
    Relaxation("e-p1=0-m-", "e", "m", -1, 0, False, 4),
    Relaxation("e-p1=0-m+", "e", "m", +1, 0, False, 4),
    Relaxation("e-p1=0-g-", "e", "g", -1, 0, False, 4),
    Relaxation("e-p1=0-h-", "e", "h", -1, 0, False, 4),
    Relaxation("e-p1=0-h+", "e", "h", +1, 0, False, 4),
    Relaxation("e-p1=3-m-", "e", "m", -1, 3, True, 2),
    Relaxation("e-p1=3-h-", "e", "h", -1, 3, True, 2),
    Relaxation("e-p1=3-h+", "e", "h", +1, 3, True, 2),
    Relaxation("f-p1=3-m-", "f", "m", -1, 3, True, 2),
    Relaxation("f-p1=3-h-", "f", "h", -1, 3, True, 2),
    Relaxation("f-p1=3-h+", "f", "h", +1, 3, True, 2),
)

EXPECTED_CERTIFICATE_BYTES = 8_402_208
EXPECTED_CERTIFICATE_SHA256 = (
    "12a464636539c6f9c7b181324a077c19aa64592d620e3c15320afc63ad780c14"
)
EXPECTED_TREE_SUMMARIES = (
    ("e-p1=0-m-", 4597, 2299, 0, 16, "-0x1.5264daeadfffcp-18"),
    ("e-p1=0-m+", 1, 1, 0, 0, "-0x1.059c5452de597p-1"),
    ("e-p1=0-g-", 10459, 5230, 0, 18, "-0x1.d9f717099fffbp-17"),
    ("e-p1=0-h-", 4961, 2481, 0, 14, "-0x1.3439488117ffcp-16"),
    ("e-p1=0-h+", 653, 327, 0, 12, "-0x1.38cc06e755ffcp-13"),
    ("e-p1=3-m-", 12139, 6070, 0, 23, "-0x1.3c321eb8ffffcp-19"),
    ("e-p1=3-h-", 41553, 20777, 0, 21, "-0x1.0644f387ffffcp-21"),
    ("e-p1=3-h+", 8935, 4468, 0, 24, "-0x1.662e7787ffffcp-22"),
    ("f-p1=3-m-", 11633, 5817, 0, 21, "-0x1.d1e28cadbfffbp-20"),
    ("f-p1=3-h-", 69895, 34948, 0, 23, "-0x1.259658cfffffcp-24"),
    ("f-p1=3-h+", 13539, 6770, 0, 24, "-0x1.2362df2b0fffcp-18"),
)


@dataclass(frozen=True, slots=True)
class CoverageLedgerSummary:
    structural_count: int
    elimination_counts: tuple[tuple[str, int], ...]
    aligned_hard_overlap: int
    aligned_escape_a_f_overlap: int
    eliminated_union_count: int
    residual_count: int
    group_multiplicities: tuple[tuple[str, int], ...]


def coverage_ledger() -> CoverageLedgerSummary:
    """Check the exact theorem union and residual partition as finite sets."""

    universe = structural_survivors()
    # Bind the finite-set scopes to the promoted theorem manifests.  Their raw
    # scopes are intentionally not subtracted: only intersections with this
    # canonical 64-case universe enter the union below.
    assert hard_global.FAMILIES == ("ff", "ef", "fg", "eg")
    assert hard_global.OUTSIDE_BRANCH_MULTIPLICITIES == {
        "ff": 6,
        "ef": 6,
        "fg": 1,
        "eg": 1,
    }
    assert hard_global.OUTSIDE_BRANCH_CHOICES_COVERED == 14
    assert escape_a_fminus.RAW_OUTSIDE_BRANCH_CHOICES_COVERED == 12
    assert escape_a_fminus.PRUNED_BRANCH_CHOICES_REMOVED == 4
    assert escape_a_gminus.OUTSIDE_BRANCH_PAIR == (3, 2)
    assert escape_a_gminus.PRUNED_BRANCH_CHOICES_REMOVED == 2
    owner_fplus_gplus = frozenset(
        branch
        for branch in universe
        if branch.ad_axis in ("f", "g") and branch.ad_sign == 1
    )
    p1_three_mplus = frozenset(
        branch
        for branch in universe
        if branch.p1 == 3 and branch.ad_axis == "m" and branch.ad_sign == 1
    )
    hard_global_cases = frozenset(
        branch
        for branch in universe
        if branch.d_escape == "B"
        and branch.ad_sign == -1
        and (
            branch.ad_axis == "f"
            or (branch.ad_axis == "g" and branch.p1 == 3)
        )
    )
    escape_a_fminus_cases = frozenset(
        branch
        for branch in universe
        if branch.d_escape == "A"
        and branch.ad_axis == "f"
        and branch.ad_sign == -1
    )
    escape_a_gminus_hard_cases = frozenset(
        branch
        for branch in universe
        if branch.d_escape == "A"
        and branch.p1 == 3
        and branch.ad_axis == "g"
        and branch.ad_sign == -1
    )
    aligned_p1_zero_fminus = frozenset(
        branch
        for branch in universe
        if branch.p1 == 0
        and branch.ad_axis == "f"
        and branch.ad_sign == -1
    )

    primary = (
        ("owner-f+/g+", owner_fplus_gplus),
        ("p1=3,m+", p1_three_mplus),
        ("hard-global", hard_global_cases),
        ("escape-A-f-", escape_a_fminus_cases),
        ("escape-A-g--hard", escape_a_gminus_hard_cases),
    )
    expected_counts = (16, 4, 6, 4, 2)
    assert tuple(len(cases) for _, cases in primary) == expected_counts
    for index, (_, left) in enumerate(primary):
        for _, right in primary[index + 1 :]:
            assert left.isdisjoint(right)
    primary_union = frozenset().union(*(cases for _, cases in primary))
    assert len(primary_union) == sum(expected_counts) == 32

    aligned_hard = aligned_p1_zero_fminus & hard_global_cases
    aligned_escape = aligned_p1_zero_fminus & escape_a_fminus_cases
    assert len(aligned_p1_zero_fminus) == 4
    assert len(aligned_hard) == len(aligned_escape) == 2
    assert aligned_hard.isdisjoint(aligned_escape)
    assert aligned_p1_zero_fminus == aligned_hard | aligned_escape
    eliminated = primary_union | aligned_p1_zero_fminus
    assert eliminated == primary_union
    residual = universe - eliminated
    assert len(residual) == 32

    groups = tuple(
        (relaxation, relaxation.exact_cases(universe))
        for relaxation in RELAXATIONS
    )
    for relaxation, cases in groups:
        assert len(cases) == relaxation.exact_multiplicity
    for index, (_, left) in enumerate(groups):
        for _, right in groups[index + 1 :]:
            assert left.isdisjoint(right)
    assert frozenset().union(*(cases for _, cases in groups)) == residual
    assert sum(len(cases) for _, cases in groups) == 32

    return CoverageLedgerSummary(
        len(universe),
        tuple((name, len(cases)) for name, cases in primary)
        + (("aligned-p1=0-f-", len(aligned_p1_zero_fminus)),),
        len(aligned_hard),
        len(aligned_escape),
        len(eliminated),
        len(residual),
        tuple((relaxation.name, len(cases)) for relaxation, cases in groups),
    )


@dataclass(frozen=True, slots=True)
class OwnerDomainSummary:
    exact_threshold_lower_sign: int
    exact_threshold_upper_sign: int
    unit_identity: bool
    equality_projection: pruning.QuadraticCoefficient
    root_domains: tuple[tuple[str, tuple[float, float], tuple[float, float]], ...]


@dataclass(frozen=True, slots=True)
class ElementaryLemmaSummary:
    u_positive: bool
    t_positive: bool
    a_plus_u: Fraction
    p1_minus_q: tuple[pruning.QuadraticCoefficient, pruning.QuadraticCoefficient]
    p1_minus_q_f_projection: Fraction
    owner_positive_axes_excluded: tuple[str, str]
    aligned_lemmas: tuple[str, str]


def validate_elementary_lemmas() -> ElementaryLemmaSummary:
    """Replay the exact constant identities behind the elementary pruning.

    The owner-axis sign lemma says a positive signed separator requires a
    positive owner offset on its axis.  Since q.f and q.g have coefficients
    ``-u,-t`` against nonnegative cosine/sine, f+ and g+ are impossible.  The
    two aligned escape lemmas then reduce respectively to ``1<sin(phi)`` and
    ``1<cos(phi)``.  This function checks all non-order-theoretic constants in
    those reductions exactly in ``Q(sqrt(2))``.
    """

    u = pruning.QuadraticCoefficient(Fraction(-3, 17), Fraction(8, 17))
    t = pruning.QuadraticCoefficient(Fraction(12, 17), Fraction(2, 17))
    assert u.sign() > 0 and t.sign() > 0
    # Derive a=1-u coefficientwise, rather than inserting the resulting one.
    a = pruning.QuadraticCoefficient(1 - u.rational, -u.radical)
    a_plus_u_pair = pruning.QuadraticCoefficient(
        a.rational + u.rational,
        a.radical + u.radical,
    )
    assert a_plus_u_pair == pruning.QuadraticCoefficient(Fraction(1), Fraction())
    a_plus_u = a_plus_u_pair.rational

    # The exact reflected coordinates are p1=(a,-t), q=(-u,-t).
    p1 = (a, pruning.QuadraticCoefficient(-t.rational, -t.radical))
    q = (
        pruning.QuadraticCoefficient(-u.rational, -u.radical),
        pruning.QuadraticCoefficient(-t.rational, -t.radical),
    )
    p1_minus_q = (
        p1[0] - q[0],
        p1[1] - q[1],
    )
    assert p1_minus_q == (
        pruning.QuadraticCoefficient(Fraction(1), Fraction()),
        pruning.QuadraticCoefficient(Fraction(), Fraction()),
    )
    # Thus (p1-q).f is exactly cos(phi), with unit coefficient.
    p1_minus_q_f_projection = p1_minus_q[0].rational
    return ElementaryLemmaSummary(
        True,
        True,
        a_plus_u,
        p1_minus_q,
        p1_minus_q_f_projection,
        ("f+", "g+"),
        ("p1=3,m+ gives 1<sin(phi)", "p1=0,f- gives 1<cos(phi)"),
    )


def _row_step_difference_sign(endpoint: float) -> int:
    """Return the exact sign of endpoint - (12+2 sqrt(2))/17."""

    split = pruning.QuadraticCoefficient(
        exact_float(endpoint) - Fraction(12, 17),
        -Fraction(2, 17),
    )
    return split.sign()


def validate_owner_domains() -> OwnerDomainSummary:
    """Check the exact owner-sign cuts used by the eleven root boxes."""

    assert _row_step_difference_sign(ROW_STEP.lo) < 0
    assert _row_step_difference_sign(ROW_STEP.hi) > 0
    # U^2+T^2=1 is checked exactly in Q(sqrt(2)) by direct expansion of the
    # two coefficient pairs.
    u = (Fraction(-3, 17), Fraction(8, 17))
    t = (Fraction(12, 17), Fraction(2, 17))
    rational_square_sum = u[0] ** 2 + 2 * u[1] ** 2 + t[0] ** 2 + 2 * t[1] ** 2
    radical_square_sum = 2 * u[0] * u[1] + 2 * t[0] * t[1]
    assert rational_square_sum == 1 and radical_square_sum == 0
    unit_identity = True
    equality_projection = pruning.QuadraticCoefficient(Fraction(), Fraction())

    roots = tuple(
        (
            relaxation.name,
            (root_box(relaxation).a_lower, root_box(relaxation).a_upper),
            (root_box(relaxation).d_lower, root_box(relaxation).d_upper),
        )
        for relaxation in RELAXATIONS
    )
    for relaxation, (_, a_domain, d_domain) in zip(RELAXATIONS, roots, strict=True):
        if relaxation.ad_axis == "m":
            expected = (
                (0.0, ROW_STEP.hi)
                if relaxation.ad_sign < 0
                else (ROW_STEP.lo, 1.0)
            )
            assert a_domain == expected
        elif relaxation.ad_axis == "h":
            expected = (
                (0.0, ROW_STEP.hi)
                if relaxation.ad_sign < 0
                else (ROW_STEP.lo, 1.0)
            )
            assert d_domain == expected
        else:
            assert a_domain == d_domain == (0.0, 1.0)
    return OwnerDomainSummary(-1, 1, unit_identity, equality_projection, roots)


@dataclass(frozen=True, slots=True)
class ParameterBox:
    """One closed binary64 box in the three sine parameters."""

    beta_lower: float
    beta_upper: float
    a_lower: float
    a_upper: float
    d_lower: float
    d_upper: float
    depth: int = 0

    def midpoint(self) -> tuple[float, float, float]:
        return (
            (self.beta_lower + self.beta_upper) / 2.0,
            (self.a_lower + self.a_upper) / 2.0,
            (self.d_lower + self.d_upper) / 2.0,
        )

    def intervals(self) -> tuple[Interval, Interval, Interval]:
        return (
            Interval(self.beta_lower, self.beta_upper),
            Interval(self.a_lower, self.a_upper),
            Interval(self.d_lower, self.d_upper),
        )

    def split_on(self, coordinate: int) -> tuple[ParameterBox, ParameterBox]:
        if type(coordinate) is not int or not 0 <= coordinate < 3:
            raise ValueError("split coordinate must be 0, 1, or 2")
        values = [
            self.beta_lower,
            self.beta_upper,
            self.a_lower,
            self.a_upper,
            self.d_lower,
            self.d_upper,
        ]
        lower_index, upper_index = ((0, 1), (2, 3), (4, 5))[coordinate]
        midpoint = (values[lower_index] + values[upper_index]) / 2.0
        if not values[lower_index] < midpoint < values[upper_index]:
            raise ArithmeticError("parameter bisection did not shrink its parent")
        left_values = values.copy()
        right_values = values.copy()
        left_values[upper_index] = midpoint
        right_values[lower_index] = midpoint
        return (
            ParameterBox(*left_values, self.depth + 1),
            ParameterBox(*right_values, self.depth + 1),
        )


def root_box(relaxation: Relaxation) -> ParameterBox:
    """Return an outward root box after the exact owner-sign cut."""

    a_lower, a_upper = 0.0, 1.0
    d_lower, d_upper = 0.0, 1.0
    if relaxation.ad_axis == "m":
        if relaxation.ad_sign < 0:
            a_upper = ROW_STEP.hi
        else:
            a_lower = ROW_STEP.lo
    elif relaxation.ad_axis == "h":
        if relaxation.ad_sign < 0:
            d_upper = ROW_STEP.hi
        else:
            d_lower = ROW_STEP.lo
    return ParameterBox(
        -ANGLE_BOUND,
        ANGLE_BOUND,
        a_lower,
        a_upper,
        d_lower,
        d_upper,
    )


def fraction_interval(value: Fraction) -> Interval:
    """Return an outward binary64 enclosure of one exact rational."""

    approximation = float(value)
    lower = approximation
    upper = approximation
    while exact_float(lower) > value:
        lower = down(lower)
    while exact_float(upper) < value:
        upper = up(upper)
    result = Interval(down(lower), up(upper))
    if exact_float(result.lo) > value or exact_float(result.hi) < value:
        raise ArithmeticError("rational endpoint is not outward")
    return result


def scale_rational(value: Fraction, interval: Interval) -> Interval:
    return fraction_interval(value) * interval


def sqrt_nonnegative(value: Interval) -> Interval:
    """Enclose sqrt(value) when exact parameter geometry gives value>=0."""

    if value.hi < 0.0:
        raise ValueError(value)
    if value.lo > 0.0:
        return sqrt_interval(value)
    high = math.sqrt(value.hi)
    while exact_float(high) ** 2 < exact_float(value.hi):
        high = up(high)
    return Interval(0.0, up(high))


def add_points(left: PointI, right: PointI) -> PointI:
    return left[0] + right[0], left[1] + right[1]


def scale_point(value: Interval, point: PointI) -> PointI:
    return value * point[0], value * point[1]


def dot(left: PointI, right: PointI) -> Interval:
    return left[0] * right[0] + left[1] * right[1]


def rotate(point: PointI) -> PointI:
    return -point[1], point[0]


def carrier_axes(sine: Interval) -> tuple[PointI, PointI]:
    cosine = sqrt_nonnegative(ONE - square_interval(sine))
    first = (cosine, sine)
    return first, rotate(first)


def threaded_axes(beta_sine: Interval) -> tuple[PointI, PointI]:
    beta_cosine = sqrt_interval(ONE - square_interval(beta_sine))
    edge = (HORIZONTAL_STEP / DEFECT_LENGTH, ROW_STEP / DEFECT_LENGTH)
    transverse = rotate(edge)
    first = add_points(
        scale_point(beta_cosine, edge),
        scale_point(beta_sine, transverse),
    )
    return first, rotate(first)


@dataclass(frozen=True, slots=True)
class Geometry:
    e: PointI
    n: PointI
    f: PointI
    m: PointI
    g: PointI
    h: PointI


def geometry(box: ParameterBox) -> Geometry:
    beta_sine, a_sine, d_sine = box.intervals()
    e, n = threaded_axes(beta_sine)
    f, m = carrier_axes(a_sine)
    g, h = carrier_axes(d_sine)
    return Geometry(e, n, f, m, g, h)


def zero_row() -> list[Interval]:
    return [ZERO] * 6


def row_subtract(left: list[Interval], right: list[Interval]) -> list[Interval]:
    return [left[index] - right[index] for index in range(6)]


def row_scale(value: int, row: list[Interval]) -> list[Interval]:
    return [value * entry for entry in row]


def centre_form(owner: str, axis: PointI, geom: Geometry) -> list[Interval]:
    result = zero_row()
    if owner == "F":
        result[0], result[1] = dot(geom.e, axis), dot(geom.n, axis)
    elif owner == "A":
        result[2], result[3] = dot(geom.f, axis), dot(geom.m, axis)
    elif owner == "D":
        result[4], result[5] = dot(geom.g, axis), dot(geom.h, axis)
    else:
        raise ValueError(owner)
    return result


def projected_halfwidth(first: PointI, second: PointI, axis: PointI) -> Interval:
    return (dot(first, axis).abs() + dot(second, axis).abs()) * 0.5


def outside_row(
    first: PointI,
    second: PointI,
    point: PointI,
    branch: int,
) -> tuple[Interval, Interval, Interval]:
    first_projection = dot(point, first)
    second_projection = dot(point, second)
    if branch == 0:
        return ONE, ZERO, first_projection - 0.5
    if branch == 1:
        return -ONE, ZERO, -first_projection - 0.5
    if branch == 2:
        return ZERO, ONE, second_projection - 0.5
    if branch == 3:
        return ZERO, -ONE, -second_projection - 0.5
    raise ValueError(branch)


@dataclass(frozen=True, slots=True)
class InequalityRow:
    coefficients: tuple[Interval, ...]
    bound: Interval
    name: str


def interval_rows(
    box: ParameterBox, relaxation: Relaxation
) -> tuple[InequalityRow, ...]:
    """Build ``a_i z + E <= b_i`` for one relaxed residual LP."""

    geom = geometry(box)
    rows: list[InequalityRow] = []

    fa_axis = geom.e if relaxation.fa_kind == "e" else geom.f
    cf = centre_form("F", fa_axis, geom)
    ca = centre_form("A", fa_axis, geom)
    rows.append(
        InequalityRow(
            tuple(row_subtract(ca, cf)),
            -(
                projected_halfwidth(geom.e, geom.n, fa_axis)
                + projected_halfwidth(geom.f, geom.m, fa_axis)
            ),
            f"F-A:{relaxation.fa_kind}",
        )
    )

    ad_axis = {
        "f": geom.f,
        "m": geom.m,
        "g": geom.g,
        "h": geom.h,
    }[relaxation.ad_axis]
    ca = centre_form("A", ad_axis, geom)
    cd = centre_form("D", ad_axis, geom)
    rows.append(
        InequalityRow(
            tuple(row_scale(relaxation.ad_sign, row_subtract(ca, cd))),
            relaxation.ad_sign * dot((-SHEAR, -ROW_STEP), ad_axis)
            - projected_halfwidth(geom.f, geom.m, ad_axis)
            - projected_halfwidth(geom.g, geom.h, ad_axis),
            f"A-D:{relaxation.ad_axis}:{relaxation.ad_sign:+d}",
        )
    )

    bottom = zero_row()
    bottom[4], bottom[5] = -geom.g[1], -geom.h[1]
    rows.append(
        InequalityRow(
            tuple(bottom),
            Y0 - projected_halfwidth(geom.g, geom.h, (ZERO, ONE)),
            "D-bottom",
        )
    )

    coefficient_x, coefficient_y, bound = outside_row(
        geom.f,
        geom.m,
        (HORIZONTAL_STEP, -ROW_STEP),
        relaxation.p1,
    )
    p1_row = zero_row()
    p1_row[2], p1_row[3] = coefficient_x, coefficient_y
    rows.append(InequalityRow(tuple(p1_row), bound, f"A-p1:{relaxation.p1}"))

    if relaxation.keep_p6:
        coefficient_x, coefficient_y, bound = outside_row(
            geom.f, geom.m, (-ONE, ZERO), 2
        )
        p6_row = zero_row()
        p6_row[2], p6_row[3] = coefficient_x, coefficient_y
        rows.append(InequalityRow(tuple(p6_row), bound, "A-p6:2"))

    expected_count = 5 if relaxation.keep_p6 else 4
    assert len(rows) == expected_count
    return tuple(rows)


def variable_bounds(box: ParameterBox) -> tuple[Interval, ...]:
    """Return explicit supports for all six translation coordinates."""

    geom = geometry(box)
    defect_projection = HORIZONTAL_STEP * geom.e[0] + ROW_STEP * geom.e[1]
    upper_u = defect_projection - 0.5
    lower_v = 0.5 - geom.e[1]
    upper_v = SHEAR * geom.e[1] + ROW_STEP * geom.e[0] - 0.5
    if upper_u.hi < 0.5 or upper_v.hi < lower_v.lo:
        raise ValueError("threaded centre chart is empty on this box")
    return (
        Interval(0.5, upper_u.hi),
        Interval(lower_v.lo, upper_v.hi),
        Interval(-0.5, 0.5),
        Interval(-0.5, 0.5),
        Interval(-0.5, 0.5),
        Interval(-0.5, 0.5),
    )


@dataclass(frozen=True, slots=True)
class DualBound:
    upper: float
    sigma: Fraction


def dual_upper_bound(
    box: ParameterBox,
    relaxation: Relaxation,
    weights: tuple[Fraction, ...],
) -> DualBound:
    """Replay one outward Farkas bound, retaining all six residuals."""

    rows = interval_rows(box, relaxation)
    if len(weights) != len(rows):
        raise ValueError("dual weight count does not match row count")
    if any(weight < 0 for weight in weights):
        raise ValueError("dual multiplier is negative")
    sigma = sum(weights, start=Fraction())
    if sigma <= 0:
        raise ValueError("dual has nonpositive common-slack weight")

    combined_bound = ZERO
    combined_row = [ZERO] * 6
    for weight, row in zip(weights, rows, strict=True):
        combined_bound += scale_rational(weight, row.bound)
        for index, coefficient in enumerate(row.coefficients):
            combined_row[index] += scale_rational(weight, coefficient)

    residual = ZERO
    for coefficient, coordinate in zip(
        combined_row, variable_bounds(box), strict=True
    ):
        residual += coefficient * coordinate
    quotient = (combined_bound - residual) / fraction_interval(sigma)
    return DualBound(quotient.hi, sigma)


@dataclass(slots=True)
class TreeCounts:
    visited: int = 0
    leaves: int = 0
    empty: int = 0
    maximum_depth: int = 0
    worst_upper: float = -math.inf
    solves: int = 0

    def structural_record(self) -> dict[str, int]:
        return {
            "visited": self.visited,
            "leaves": self.leaves,
            "empty": self.empty,
            "depth": self.maximum_depth,
        }


@dataclass(frozen=True, slots=True)
class RelaxationReplaySummary:
    name: str
    exact_multiplicity: int
    visited: int
    leaves: int
    empty: int
    maximum_depth: int
    worst_upper: float


@dataclass(frozen=True, slots=True)
class ResidualReplaySummary:
    theorem_scope: str
    certificate: Path
    certificate_bytes: int
    certificate_sha256: str
    coverage: CoverageLedgerSummary
    relaxations: tuple[RelaxationReplaySummary, ...]


def replay_weights(records: object, row_count: int) -> tuple[Fraction, ...]:
    """Parse reduced positive dyadic records into a full exact vector."""

    if not isinstance(records, list):
        raise ValueError("dual weights must be a list")
    weights = [Fraction()] * row_count
    previous_index = -1
    for record in records:
        if not (
            isinstance(record, list)
            and len(record) == 3
            and all(type(value) is int for value in record)
        ):
            raise ValueError("malformed dual weight record")
        index, numerator, denominator = record
        if not previous_index < index < row_count:
            raise ValueError("dual row indices must be unique and increasing")
        if numerator <= 0 or denominator <= 0:
            raise ValueError("stored dual multiplier is not positive")
        value = Fraction(numerator, denominator)
        if value.numerator != numerator or value.denominator != denominator:
            raise ValueError("stored dual multiplier is not reduced")
        if denominator & (denominator - 1):
            raise ValueError("stored dual multiplier is not dyadic")
        weights[index] = value
        previous_index = index
    if not any(weights):
        raise ValueError("dual leaf has no positive multiplier")
    return tuple(weights)


def _validate_closed_split(
    parent: ParameterBox,
    coordinate: int,
    left: ParameterBox,
    right: ParameterBox,
) -> None:
    """Check exact closed child coverage and unchanged other coordinates."""

    pairs = (
        ("beta_lower", "beta_upper"),
        ("a_lower", "a_upper"),
        ("d_lower", "d_upper"),
    )
    lower_name, upper_name = pairs[coordinate]
    assert getattr(left, lower_name) == getattr(parent, lower_name)
    assert getattr(right, upper_name) == getattr(parent, upper_name)
    assert getattr(left, upper_name) == getattr(right, lower_name)
    assert (
        getattr(parent, lower_name)
        < getattr(left, upper_name)
        < getattr(parent, upper_name)
    )
    for index, names in enumerate(pairs):
        if index == coordinate:
            continue
        for name in names:
            assert getattr(left, name) == getattr(parent, name)
            assert getattr(right, name) == getattr(parent, name)
    assert left.depth == right.depth == parent.depth + 1


def replay_node(
    node: object,
    box: ParameterBox,
    relaxation: Relaxation,
    counts: TreeCounts,
) -> None:
    """Replay one tree recursively without importing an optimizer."""

    if not isinstance(node, dict) or type(node.get("t")) is not str:
        raise ValueError("malformed certificate node")
    counts.visited += 1
    kind = node["t"]
    if kind == "e":
        if set(node) != {"t"}:
            raise ValueError("malformed empty leaf")
        try:
            variable_bounds(box)
        except ValueError:
            counts.leaves += 1
            counts.empty += 1
            counts.maximum_depth = max(counts.maximum_depth, box.depth)
            return
        raise ValueError("claimed empty leaf has a nonempty threaded chart")

    if kind == "d":
        if set(node) != {"t", "w"}:
            raise ValueError("malformed dual leaf")
        row_count = 5 if relaxation.keep_p6 else 4
        weights = replay_weights(node["w"], row_count)
        bound = dual_upper_bound(box, relaxation, weights)
        if not math.isfinite(bound.upper) or bound.upper >= 0.0:
            raise ValueError(
                f"{relaxation.name}: dual leaf does not prove negativity: "
                f"{bound.upper}"
            )
        counts.leaves += 1
        counts.maximum_depth = max(counts.maximum_depth, box.depth)
        counts.worst_upper = max(counts.worst_upper, bound.upper)
        return

    if kind != "s" or set(node) != {"t", "c", "l", "r"}:
        raise ValueError("malformed split node")
    coordinate = node["c"]
    if type(coordinate) is not int or not 0 <= coordinate < 3:
        raise ValueError("invalid split coordinate")
    left, right = box.split_on(coordinate)
    _validate_closed_split(box, coordinate, left, right)
    replay_node(node["l"], left, relaxation, counts)
    replay_node(node["r"], right, relaxation, counts)


def _validate_structural_record(record: object, counts: TreeCounts) -> None:
    expected = counts.structural_record()
    if not isinstance(record, dict) or set(record) != set(expected):
        raise ValueError("malformed tree summary")
    if any(type(value) is not int or value < 0 for value in record.values()):
        raise ValueError("tree summary values must be nonnegative integers")
    if record != expected:
        raise ValueError(f"tree summary mismatch: stored={record}, replayed={expected}")


def replay_certificate(source: Path = DEFAULT_CERTIFICATE) -> ResidualReplaySummary:
    """Replay the complete committed certificate and exact coverage ledger."""

    coverage = coverage_ledger()
    validate_elementary_lemmas()
    validate_geometry()
    validate_owner_domains()
    raw = source.read_bytes()
    document = json.loads(raw)
    if not isinstance(document, dict) or set(document) != {"kind", "relaxations"}:
        raise ValueError("malformed certificate document")
    if document["kind"] != KIND:
        raise ValueError("wrong certificate kind")
    records = document["relaxations"]
    if not isinstance(records, list) or len(records) != len(RELAXATIONS):
        raise ValueError("certificate relaxation count mismatch")

    summaries = []
    for record, relaxation in zip(records, RELAXATIONS, strict=True):
        if not isinstance(record, dict) or set(record) != {
            "name",
            "summary",
            "tree",
        }:
            raise ValueError("malformed relaxation record")
        if record["name"] != relaxation.name:
            raise ValueError("certificate relaxation order/name mismatch")
        counts = TreeCounts()
        replay_node(record["tree"], root_box(relaxation), relaxation, counts)
        _validate_structural_record(record["summary"], counts)
        summaries.append(
            RelaxationReplaySummary(
                relaxation.name,
                relaxation.exact_multiplicity,
                counts.visited,
                counts.leaves,
                counts.empty,
                counts.maximum_depth,
                counts.worst_upper,
            )
        )
    if sum(summary.exact_multiplicity for summary in summaries) != 32:
        raise AssertionError("residual multiplicity changed")
    return ResidualReplaySummary(
        THEOREM_SCOPE,
        source,
        len(raw),
        hashlib.sha256(raw).hexdigest(),
        coverage,
        tuple(summaries),
    )


def _point_box(box: ParameterBox) -> ParameterBox:
    beta, a_sine, d_sine = box.midpoint()
    return ParameterBox(beta, beta, a_sine, a_sine, d_sine, d_sine, box.depth)


def _midpoint(interval: Interval) -> float:
    return (interval.lo + interval.hi) / 2.0


def propose_weights(
    box: ParameterBox,
    relaxation: Relaxation,
    bits: int = WEIGHT_BITS,
) -> tuple[Fraction, ...]:
    """Use HiGHS only to propose a normalized dyadic multiplier vector."""

    try:
        from scipy.optimize import linprog
    except ModuleNotFoundError as error:  # pragma: no cover - generator only
        raise RuntimeError("--emit requires SciPy") from error

    point = _point_box(box)
    rows = interval_rows(point, relaxation)
    try:
        coordinates = variable_bounds(point)
    except ValueError as error:
        raise RuntimeError("midpoint threaded chart is empty") from error
    matrix = [
        [_midpoint(value) for value in row.coefficients] + [1.0]
        for row in rows
    ]
    right_hand_side = [_midpoint(row.bound) for row in rows]
    bounds = [(value.lo, value.hi) for value in coordinates] + [(None, None)]
    result = linprog(
        [0.0] * 6 + [-1.0],
        A_ub=matrix,
        b_ub=right_hand_side,
        bounds=bounds,
        method="highs",
    )
    if not result.success:
        raise RuntimeError(result.message)
    raw = [max(0.0, -float(value)) for value in result.ineqlin.marginals]
    total = sum(raw)
    if not math.isfinite(total) or total <= 0.0:
        raise RuntimeError("optimizer proposed no positive dual multiplier")
    scale = 1 << bits
    weights = tuple(
        Fraction(max(0, round(value / total * scale)), scale) for value in raw
    )
    if not any(weights):
        raise RuntimeError("dyadic quantization erased every multiplier")
    return weights


def _choose_split(
    box: ParameterBox,
    relaxation: Relaxation,
    weights: tuple[Fraction, ...] | None,
    force_thread_split: bool,
) -> tuple[int, ParameterBox, ParameterBox]:
    if force_thread_split or weights is None:
        left, right = box.split_on(0)
        return 0, left, right

    root = root_box(relaxation)
    root_widths = (
        root.beta_upper - root.beta_lower,
        root.a_upper - root.a_lower,
        root.d_upper - root.d_lower,
    )
    current_widths = (
        box.beta_upper - box.beta_lower,
        box.a_upper - box.a_lower,
        box.d_upper - box.d_lower,
    )
    best = None
    for coordinate in range(3):
        left, right = box.split_on(coordinate)
        child_uppers = []
        for child in (left, right):
            try:
                child_uppers.append(
                    dual_upper_bound(child, relaxation, weights).upper
                )
            except ValueError:
                child_uppers.append(-math.inf)
        normalized_width = current_widths[coordinate] / root_widths[coordinate]
        score = (max(child_uppers), -normalized_width, coordinate)
        if best is None or score < best[0]:
            best = score, coordinate, left, right
    assert best is not None
    return best[1], best[2], best[3]


def _weight_record(weights: tuple[Fraction, ...]) -> list[list[int]]:
    return [
        [index, weight.numerator, weight.denominator]
        for index, weight in enumerate(weights)
        if weight > 0
    ]


def generate_node(
    box: ParameterBox,
    relaxation: Relaxation,
    inherited_weights: tuple[Fraction, ...] | None,
    counts: TreeCounts,
    max_nodes: int,
    max_depth: int,
) -> dict[str, Any]:
    """Generate one tree; every accepted leaf uses the trusted replay bound."""

    counts.visited += 1
    if counts.visited > max_nodes or box.depth > max_depth:
        raise RuntimeError(
            f"cover limit for {relaxation.name}: visited={counts.visited}, "
            f"depth={box.depth}"
        )
    try:
        bound = (
            dual_upper_bound(box, relaxation, inherited_weights)
            if inherited_weights is not None
            else None
        )
    except ValueError:
        counts.leaves += 1
        counts.empty += 1
        counts.maximum_depth = max(counts.maximum_depth, box.depth)
        return {"t": "e"}

    force_thread_split = False
    if bound is None or bound.upper >= 0.0:
        try:
            weights = propose_weights(box, relaxation)
            counts.solves += 1
            bound = dual_upper_bound(box, relaxation, weights)
        except RuntimeError:
            weights = None
            bound = None
            force_thread_split = True
    else:
        weights = inherited_weights

    if bound is not None and bound.upper < 0.0:
        assert weights is not None
        counts.leaves += 1
        counts.maximum_depth = max(counts.maximum_depth, box.depth)
        counts.worst_upper = max(counts.worst_upper, bound.upper)
        return {"t": "d", "w": _weight_record(weights)}

    coordinate, left, right = _choose_split(
        box, relaxation, weights, force_thread_split
    )
    _validate_closed_split(box, coordinate, left, right)
    if counts.visited % 5000 == 0:
        print(
            f"progress {relaxation.name}: visited={counts.visited} "
            f"leaves={counts.leaves} depth={box.depth}",
            flush=True,
        )
    return {
        "t": "s",
        "c": coordinate,
        "l": generate_node(
            left,
            relaxation,
            weights,
            counts,
            max_nodes,
            max_depth,
        ),
        "r": generate_node(
            right,
            relaxation,
            weights,
            counts,
            max_nodes,
            max_depth,
        ),
    }


def emit_certificate(
    destination: Path,
    max_nodes: int = 100_000,
    max_depth: int = 50,
) -> ResidualReplaySummary:
    """Opt-in generator; persist canonical JSON then replay it from scratch."""

    coverage_ledger()
    validate_elementary_lemmas()
    validate_geometry()
    validate_owner_domains()
    records = []
    for relaxation in RELAXATIONS:
        counts = TreeCounts()
        tree = generate_node(
            root_box(relaxation),
            relaxation,
            None,
            counts,
            max_nodes,
            max_depth,
        )
        records.append(
            {
                "name": relaxation.name,
                "summary": counts.structural_record(),
                "tree": tree,
            }
        )
        print(
            f"generated {relaxation.name}: visited={counts.visited} "
            f"leaves={counts.leaves} depth={counts.maximum_depth} "
            f"solves={counts.solves}",
            flush=True,
        )
    document = {"kind": KIND, "relaxations": records}
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_text(
        json.dumps(document, sort_keys=True, separators=(",", ":")) + "\n",
        encoding="utf-8",
    )
    return replay_certificate(destination)


def print_summary(summary: ResidualReplaySummary) -> None:
    for relaxation in summary.relaxations:
        print(
            f"{relaxation.name}: PASS exact={relaxation.exact_multiplicity} "
            f"visited={relaxation.visited} leaves={relaxation.leaves} "
            f"empty={relaxation.empty} depth={relaxation.maximum_depth} "
            f"worst={relaxation.worst_upper:.12g}"
        )
    print(
        "Green lower-L1 residual Farkas replay: PASS "
        f"exact_cases={summary.coverage.residual_count} "
        f"bytes={summary.certificate_bytes} "
        f"sha256={summary.certificate_sha256}"
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", type=Path, default=DEFAULT_CERTIFICATE)
    parser.add_argument("--emit", type=Path)
    parser.add_argument("--max-nodes", type=int, default=100_000)
    parser.add_argument("--max-depth", type=int, default=50)
    arguments = parser.parse_args()
    if arguments.emit is not None:
        if arguments.certificate != DEFAULT_CERTIFICATE:
            parser.error("--emit and an explicit --certificate are mutually exclusive")
        summary = emit_certificate(
            arguments.emit,
            max_nodes=arguments.max_nodes,
            max_depth=arguments.max_depth,
        )
    else:
        summary = replay_certificate(arguments.certificate)
    print_summary(summary)


if __name__ == "__main__":
    main()
