#!/usr/bin/env python3
"""Replay a historical conditional top-channel ledger and the deformation audit.

This checker proves only a finite implication.  It does **not** prove that the
deformed scaffold classifies every empty square, nor any of the perturbative
geometric loss, co-hit, or incompatibility packages listed below.  With the
pairwise packages that survive geometric audit, the exact ledger has 69
deficient rows.  They all close if one genuinely conditional triple statement
is supplied: in the simultaneous presence of an L1 tube and a T12 channel,
no third packed square may contain both p9 and p13 in its closed set.  The
stronger assertion that T12 alone forbids that closed co-hit is false and is
deliberately not used here.  The companion T12/L1 co-hit certificate proves
the triple statement; this finite checker consumes it as a geometric input.

The deformation makes the horizontal fence fill ``L0 + DELTA`` exactly and
leaves slack only above the top row.  Consequently the conditional ledger has
only the two new top channels ``T12`` and ``T13``.  It deliberately permits
both channels at once; their mutual incompatibility is not an input.

At the current shared target ``DELTA=9/2000``, this 69-row repair is retained
only as a historical finite diagnostic: its singleton ``R0`` and ``L2`` loss
clauses cease to be geometrically valid beyond the old outer scalar ceiling.
The current theorem imports :func:`run_deformation_audit` from this module but
uses :mod:`s17_green_post_outer_conditional_ledger` for its finite bridge.
"""

from __future__ import annotations

import functools
import itertools
from dataclasses import dataclass, replace
from fractions import Fraction

import sympy as sp

import s17_green_boundary_charge_ledger as boundary
import s17_green_deformed_classification as deformed
import s17_green_defect_charge_ledger as tube
from s17_green_deformed_target import (
    CHANNEL_RADIUS_Q,
    TARGET_INCREMENT_Q,
    channel_radius_cover_reserve,
)


DELTA = TARGET_INCREMENT_Q
CHANNEL_RADIUS = CHANNEL_RADIUS_Q
SQRT_TWO = sp.sqrt(2)
T0 = (12 + 2 * SQRT_TWO) / 17
U0 = (8 * SQRT_TWO - 3) / 17
L0 = (40 * SQRT_TWO + 19) / 17
K0 = U0 - T0
K_DELTA = K0 + DELTA
T_DELTA = (sp.sqrt(2 - K_DELTA**2) - K_DELTA) / 2
U_DELTA = (sp.sqrt(2 - K_DELTA**2) + K_DELTA) / 2
EPSILON = T0 - T_DELTA
TOP_SLACK = DELTA + 3 * EPSILON


# These are the endpoint-style loss clauses used by the historical finite
# diagnostic.  R0 and L2 are not current geometric inputs at DELTA=9/2000.
# The expensive L1 lower-middle clause (5 or 2) and its half-turn (10 or 13)
# are not assumptions.
OLD_CLAUSES: dict[str, tuple[tuple[int, ...], ...]] = {
    "L0": ((1,),),
    "L1": ((9, 12),),
    "L2": ((13,),),
    "R0": ((2,),),
    "R1": ((6, 3),),
    "R2": ((14,),),
}


@dataclass(frozen=True)
class TopChannelPackage:
    """Proposed geometric inputs for one new top-wall channel."""

    lost_point: int | None
    closed_cohit_deletions: tuple[tuple[int, int], ...]
    excluded_tubes: tuple[str, ...]


TOP_PACKAGES: dict[str, TopChannelPackage] = {
    "T12": TopChannelPackage(
        lost_point=13,
        closed_cohit_deletions=((12, 13),),
        excluded_tubes=("L2",),
    ),
    "T13": TopChannelPackage(
        lost_point=14,
        closed_cohit_deletions=((13, 14),),
        excluded_tubes=("R2",),
    ),
}
TOP_CHANNEL_CASES = ((), ("T12",), ("T13",), ("T12", "T13"))


EXPECTED_CHECKED_ROW_COUNT = 366_084
EXPECTED_BASELINE_FAILURE_COUNT = 69
EXPECTED_BASELINE_MINIMUM_RESERVE = -1
EXPECTED_CONDITIONAL_FAILURE_COUNT = 0
EXPECTED_CONDITIONAL_MINIMUM_RESERVE = 0


@dataclass(frozen=True)
class DeformationSummary:
    delta: sp.Rational
    t0: sp.Expr
    u0: sp.Expr
    t: sp.Expr
    u: sp.Expr
    epsilon: sp.Expr
    top_slack: sp.Expr
    cohit_nonedge_margin: Fraction
    squared_distance_perturbation_bound: sp.Rational
    direct_deformed_nonedge_count: int
    direct_deformed_nonedge_minimum_margin: sp.Expr
    direct_deformed_nonedge_minimum_pairs: tuple[tuple[int, int], ...]
    channel_r_bound: sp.Expr
    channel_angular_cost_reserve: sp.Expr
    channel_clearance_upper: sp.Expr
    top_row_depth: sp.Expr
    side_wall_reach_reserve: sp.Expr


@dataclass(frozen=True)
class ConditionalLedgerSummary:
    tube_case_count: int
    carrier_set_count: int
    top_channel_case_count: int
    permits_both_top_channels: bool
    uses_l1_t12_triple_exclusion: bool
    checked_row_count: int
    failure_count: int
    minimum_reserve: int


@dataclass(frozen=True)
class SensitivityWitness:
    component: str
    tubes: tuple[str, ...]
    channels: tuple[str, ...]
    reserve_without_component: int


@dataclass(frozen=True)
class DeformedCohitNonedgeAudit:
    """Exact old-nonedge audit at one specified deformation increment.

    This is a pointwise certificate at ``delta``.  In particular, it does not
    claim that the same inequalities hold throughout an interval of
    increments; such a claim would require a separate monotonicity argument.
    The ``coarse_*`` fields retain the historical ``24 delta`` comparison only
    as a diagnostic.  The direct exact minimum is the proof input.
    """

    delta: sp.Rational
    nonedge_count: int
    minimum_margin: sp.Expr
    minimum_pairs: tuple[tuple[int, int], ...]
    coarse_perturbation_bound: sp.Expr
    coarse_reserve: sp.Expr


def _strictly_positive(expression: sp.Expr) -> bool:
    return sp.simplify(expression > 0) is sp.true


def _deformed_scaffold_points(
    increment: Fraction | sp.Rational,
) -> tuple[tuple[sp.Expr, sp.Expr], ...]:
    """Return the exact 16-point scaffold at one nonnegative increment."""

    delta = sp.sympify(increment)
    if delta.is_Rational is not True:
        raise TypeError("the deformation increment must be exact and rational")
    if delta < 0:
        raise ValueError("the deformation increment must be nonnegative")

    w = K0 + delta
    p = sp.sqrt(2 - w**2)
    u = (p + w) / 2
    t = (p - w) / 2
    mx = SQRT_TWO - t / 2
    my = SQRT_TWO - sp.Rational(1, 2)
    rows = ((0, u, u + 1, u + 2), (0, 1, 2, u + 2))
    return tuple(
        (mx + offset, my + row * t)
        for row in range(4)
        for offset in rows[row % 2]
    )


def audit_deformed_cohit_nonedges(
    increment: Fraction | sp.Rational,
) -> DeformedCohitNonedgeAudit:
    """Audit all 81 old co-hit nonedges exactly at ``increment``.

    The returned margin is ``min(d(p_i,p_j)^2 - 2)`` over the fixed
    nonedges of the old co-hit graph.  Positivity is proved separately at the
    requested exact target; no uniformity in the deformation parameter is
    inferred from this calculation.
    """

    delta = sp.sympify(increment)
    points = _deformed_scaffold_points(delta)
    adjacency = tube.cohit_graph()
    nonedge_count = 0
    minimum_margin: sp.Expr | None = None
    minimum_pairs: list[tuple[int, int]] = []

    for left in range(16):
        for right in range(left):
            if adjacency[left] & (1 << right):
                continue
            dx = points[left][0] - points[right][0]
            dy = points[left][1] - points[right][1]
            margin = sp.simplify(dx**2 + dy**2 - 2)
            assert _strictly_positive(margin)
            nonedge_count += 1

            pair = (right, left)
            if minimum_margin is None:
                minimum_margin = margin
                minimum_pairs = [pair]
                continue

            difference = sp.simplify(margin - minimum_margin)
            if difference == 0:
                minimum_pairs.append(pair)
            elif _strictly_positive(-difference):
                minimum_margin = margin
                minimum_pairs = [pair]
            else:
                assert _strictly_positive(difference)

    assert nonedge_count == 81
    assert minimum_margin is not None
    coarse_perturbation_bound = 24 * delta
    return DeformedCohitNonedgeAudit(
        delta=delta,
        nonedge_count=nonedge_count,
        minimum_margin=minimum_margin,
        minimum_pairs=tuple(minimum_pairs),
        coarse_perturbation_bound=coarse_perturbation_bound,
        coarse_reserve=sp.Rational(1, 5) - coarse_perturbation_bound,
    )


def run_deformation_audit() -> DeformationSummary:
    """Check the exact deformation identities and conservative size bounds."""

    horizontal_span = 2 * SQRT_TWO + 2 - T_DELTA + U_DELTA
    vertical_span = 2 * SQRT_TWO - 1 + 3 * T_DELTA
    assert sp.simplify(T_DELTA**2 + U_DELTA**2 - 1) == 0
    assert sp.simplify(U_DELTA - T_DELTA - K_DELTA) == 0
    assert sp.simplify(horizontal_span - (L0 + DELTA)) == 0
    assert sp.simplify((L0 + DELTA - vertical_span) - TOP_SLACK) == 0

    # If epsilon=t0-t, then delta=epsilon+(u-u0).  The unit-circle identity
    # gives (u-u0)/epsilon=(t0+t)/(u0+u)<t0/u0<2, hence
    # delta/3 < epsilon < delta and 2 delta < top_slack < 4 delta.
    assert sp.simplify(DELTA - (EPSILON + U_DELTA - U0)) == 0
    assert _strictly_positive(EPSILON - DELTA / 3)
    assert _strictly_positive(DELTA - EPSILON)
    assert _strictly_positive(TOP_SLACK - 2 * DELTA)
    assert _strictly_positive(4 * DELTA - TOP_SLACK)

    # The long face edges stay genuinely long: d^2=2(1-u)>1.  The top
    # channel chart has angular cost
    #
    #   A(r)=sqrt(2-r^2)+r^2/2-sqrt(2).
    #
    # As a function of x=r^2 its derivative is
    # 1/2-1/(2*sqrt(2-x))>0 for 0<=x<1.  The exact endpoint comparison below
    # therefore proves that every feasible channel has |r|<CHANNEL_RADIUS.
    # Its direct chord lower bound closes the short U gap.  The correlated
    # side-wall section lemma closes the outer MX gaps, so only the two unit
    # gaps can host a new top channel.
    assert _strictly_positive(sp.Rational(1, 2) - U_DELTA)
    assert _strictly_positive(2 * (1 - U_DELTA) - 1)
    angular_x = sp.symbols("angular_x", real=True)
    angular_p = sp.sqrt(2 - angular_x)
    angular_cost = angular_p + angular_x / 2 - SQRT_TWO
    assert sp.simplify(
        sp.diff(angular_cost, angular_x)
        - (angular_p - 1) / (2 * angular_p)
    ) == 0
    channel_angular_cost_reserve = channel_radius_cover_reserve(
        DELTA, CHANNEL_RADIUS
    )
    assert _strictly_positive(channel_angular_cost_reserve)
    channel_root_term = (SQRT_TWO - 1) ** 2 - 2 * TOP_SLACK
    assert _strictly_positive(channel_root_term)
    channel_root_p = 1 + sp.sqrt(channel_root_term)
    channel_r_squared = 2 - channel_root_p**2
    assert sp.simplify(
        channel_root_p + channel_r_squared / 2 - SQRT_TWO - TOP_SLACK
    ) == 0
    assert _strictly_positive(channel_r_squared)
    assert _strictly_positive(CHANNEL_RADIUS**2 - channel_r_squared)
    channel_kappa_lower = (1 - CHANNEL_RADIUS**2) / 2
    # The older 19/40 floor was only a convenient decimal reserve.  Positive
    # channel curvature follows from the first comparison below.  For the
    # chord advantage, retain the correlation discarded by the tempting
    # bound epsilon <= eta/kappa_min.  If x=r^2, then
    #
    #   A(r) = x (1/2 - 1/(sqrt(2) + sqrt(2-x)))
    #        >= (3/2-sqrt(2)) x >= eta x.
    #
    # Hence the exact channel chart gives
    #
    #   epsilon = (eta-tau-A(r))/((1-x)/2) <= 2 eta.
    #
    # The numerator is largest at r=0 while kappa is smallest at the angular
    # cutoff, so replacing both by independent extrema creates a false scalar
    # ceiling.  The correlated bound is also the uniform top-chord estimate
    # used for the short U gap in the deformed classification.  The outer MX
    # gaps use the separate correlated side-wall section lemma.
    assert _strictly_positive(channel_kappa_lower - sp.Rational(9, 20))
    channel_cost_coefficient_lower = sp.Rational(3, 2) - SQRT_TWO
    assert _strictly_positive(channel_cost_coefficient_lower - TOP_SLACK)
    channel_clearance_upper = 2 * TOP_SLACK
    mx = SQRT_TWO - T_DELTA / 2
    top_row_depth = deformed.MY + TOP_SLACK
    side_wall = deformed.audit_top_side_wall(DELTA)
    side_wall_reach_reserve = 1 - mx
    assert sp.simplify(
        channel_cost_coefficient_lower
        - TOP_SLACK
        - (1 - top_row_depth)
    ) == 0
    assert sp.simplify(side_wall.top_row_depth - top_row_depth) == 0
    assert sp.simplify(
        side_wall.side_wall_reach_reserve - side_wall_reach_reserve
    ) == 0
    assert _strictly_positive(side_wall_reach_reserve)

    # The old exact co-hit graph has every nonedge at squared distance >11/5.
    # Under the deformation, a pairwise x difference changes by <delta and a
    # pairwise y difference by <3 delta, giving the historical coarse change
    # bound 24 delta.  Retain that bound as a diagnostic, but do not use it as
    # the theorem gate: it already fails before the exact nonedge geometry
    # does.
    adjacency = tube.cohit_graph()
    points = tube.exact_green_points()
    eleven_fifths = (Fraction(11, 5), Fraction(0))
    for left in range(16):
        for right in range(left):
            if adjacency[left] & (1 << right):
                continue
            dx = tube.q2_sub(points[left][0], points[right][0])
            dy = tube.q2_sub(points[left][1], points[right][1])
            distance_squared = tube.q2_add(tube.q2_mul(dx, dx), tube.q2_mul(dy, dy))
            assert tube.q2_nonnegative(tube.q2_sub(distance_squared, eleven_fifths))
            assert distance_squared != eleven_fifths
    squared_distance_perturbation_bound = 24 * DELTA

    # The live proof is instead an exact, pointwise replay at the requested
    # target.  This establishes no interval claim without an additional
    # monotonicity proof.  Check that the parameterized construction is the
    # same scaffold consumed by the current classification before importing
    # its 81 direct inequalities.
    target_points = _deformed_scaffold_points(DELTA)
    classification_points = deformed.scaffold_points()
    assert len(target_points) == len(classification_points) == 16
    assert all(
        sp.simplify(target_coordinate - classification_coordinate) == 0
        for target_point, classification_point in zip(
            target_points, classification_points, strict=True
        )
        for target_coordinate, classification_coordinate in zip(
            target_point, classification_point, strict=True
        )
    )
    direct_nonedge_audit = audit_deformed_cohit_nonedges(DELTA)

    return DeformationSummary(
        delta=DELTA,
        t0=T0,
        u0=U0,
        t=T_DELTA,
        u=U_DELTA,
        epsilon=EPSILON,
        top_slack=TOP_SLACK,
        cohit_nonedge_margin=Fraction(1, 5),
        squared_distance_perturbation_bound=squared_distance_perturbation_bound,
        direct_deformed_nonedge_count=direct_nonedge_audit.nonedge_count,
        direct_deformed_nonedge_minimum_margin=direct_nonedge_audit.minimum_margin,
        direct_deformed_nonedge_minimum_pairs=direct_nonedge_audit.minimum_pairs,
        channel_r_bound=sp.sqrt(channel_r_squared),
        channel_angular_cost_reserve=channel_angular_cost_reserve,
        channel_clearance_upper=channel_clearance_upper,
        top_row_depth=top_row_depth,
        side_wall_reach_reserve=side_wall_reach_reserve,
    )


def _normalized_edges(edges: itertools.chain[tuple[int, int]]) -> tuple[tuple[int, int], ...]:
    return tuple(sorted({tuple(sorted(edge)) for edge in edges}))


@functools.cache
def _matching_for_edges(edges: tuple[tuple[int, int], ...]):
    return tube.matching_solver(tube.adjacency_without(edges))


def _choice_masks(
    tubes: tuple[str, ...],
    channels: tuple[str, ...],
    clauses: dict[str, tuple[tuple[int, ...], ...]],
    packages: dict[str, TopChannelPackage],
) -> tuple[int, ...]:
    required = [clause for name in tubes for clause in clauses[name]]
    required.extend(
        (packages[name].lost_point,)
        for name in channels
        if packages[name].lost_point is not None
    )
    if not required:
        return (0,)
    return tuple(
        sorted(
            {
                sum(1 << point for point in set(choice))
                for choice in itertools.product(*required)
            }
        )
    )


def _removed_edges(
    tubes: tuple[str, ...],
    channels: tuple[str, ...],
    packages: dict[str, TopChannelPackage],
    *,
    retain_l0_doubleton: bool,
    retain_r2_doubleton: bool,
    use_l1_t12_triple_exclusion: bool,
) -> tuple[tuple[int, int], ...]:
    old_edges = tuple(
        edge
        for edge in tube.removed_collision_edges(tubes)
        if (retain_l0_doubleton or edge != (1, 2))
        and (retain_r2_doubleton or edge != (13, 14))
    )
    return _normalized_edges(
        itertools.chain(
            old_edges,
            *(packages[name].closed_cohit_deletions for name in channels),
            (
                ((9, 13),)
                if use_l1_t12_triple_exclusion
                and "L1" in tubes
                and "T12" in channels
                else ()
            ),
        )
    )


def _row_reserve(
    tubes: tuple[str, ...],
    channels: tuple[str, ...],
    carrier: boundary.CarrierCase,
    clauses: dict[str, tuple[tuple[int, ...], ...]],
    packages: dict[str, TopChannelPackage],
    *,
    retain_l0_doubleton: bool = True,
    retain_r2_doubleton: bool = True,
    use_l1_t12_triple_exclusion: bool = True,
) -> int:
    matching = _matching_for_edges(
        _removed_edges(
            tubes,
            channels,
            packages,
            retain_l0_doubleton=retain_l0_doubleton,
            retain_r2_doubleton=retain_r2_doubleton,
            use_l1_t12_triple_exclusion=use_l1_t12_triple_exclusion,
        )
    )
    best_cost = 17
    for choice in _choice_masks(tubes, channels, clauses, packages):
        additional = choice & ~carrier.unused_mask
        cost = (
            carrier.unused_mask.bit_count()
            + additional.bit_count()
            - matching(additional)
        )
        best_cost = min(best_cost, cost)
    empty_count = len(tubes) + len(channels) + len(carrier.edges)
    return best_cost - empty_count


def _tube_channel_compatible(
    tubes: tuple[str, ...],
    channels: tuple[str, ...],
    packages: dict[str, TopChannelPackage],
) -> bool:
    selected_tubes = set(tubes)
    return all(
        not selected_tubes.intersection(packages[name].excluded_tubes)
        for name in channels
    )


def _carrier_compatible_with_closed_exclusions(
    tubes: tuple[str, ...],
    channels: tuple[str, ...],
    carrier: boundary.CarrierCase,
    packages: dict[str, TopChannelPackage],
    *,
    retain_l0_doubleton: bool,
    retain_r2_doubleton: bool,
    use_l1_t12_triple_exclusion: bool,
) -> bool:
    left_conflict, right_conflict = boundary.closed_doubleton_conflicts(
        tubes, carrier.edges
    )
    if retain_l0_doubleton and left_conflict:
        return False
    if retain_r2_doubleton and right_conflict:
        return False
    channel_edges = {
        tuple(sorted(edge))
        for name in channels
        for edge in packages[name].closed_cohit_deletions
    }
    if (
        use_l1_t12_triple_exclusion
        and "L1" in tubes
        and "T12" in channels
    ):
        channel_edges.add((9, 13))
    return all(tuple(sorted(edge)) not in channel_edges for edge in carrier.edges)


@functools.cache
def run_conditional_ledger_audit(
    use_l1_t12_triple_exclusion: bool = True,
) -> ConditionalLedgerSummary:
    """Enumerate the complete over-relaxed conditional top-channel ledger."""

    checked_rows = 0
    failure_count = 0
    minimum_reserve = 17
    for tubes in boundary.all_tube_cases():
        for channels in TOP_CHANNEL_CASES:
            if not _tube_channel_compatible(tubes, channels, TOP_PACKAGES):
                continue
            for carrier in boundary.carrier_cases():
                if not _carrier_compatible_with_closed_exclusions(
                    tubes,
                    channels,
                    carrier,
                    TOP_PACKAGES,
                    retain_l0_doubleton=True,
                    retain_r2_doubleton=True,
                    use_l1_t12_triple_exclusion=(
                        use_l1_t12_triple_exclusion
                    ),
                ):
                    continue
                checked_rows += 1
                reserve = _row_reserve(
                    tubes,
                    channels,
                    carrier,
                    OLD_CLAUSES,
                    TOP_PACKAGES,
                    use_l1_t12_triple_exclusion=(
                        use_l1_t12_triple_exclusion
                    ),
                )
                minimum_reserve = min(minimum_reserve, reserve)
                failure_count += reserve < 0

    summary = ConditionalLedgerSummary(
        tube_case_count=len(boundary.all_tube_cases()),
        carrier_set_count=len(boundary.carrier_cases()),
        top_channel_case_count=len(TOP_CHANNEL_CASES),
        permits_both_top_channels=("T12", "T13") in TOP_CHANNEL_CASES,
        uses_l1_t12_triple_exclusion=use_l1_t12_triple_exclusion,
        checked_row_count=checked_rows,
        failure_count=failure_count,
        minimum_reserve=minimum_reserve,
    )
    expected_failures = (
        EXPECTED_CONDITIONAL_FAILURE_COUNT
        if use_l1_t12_triple_exclusion
        else EXPECTED_BASELINE_FAILURE_COUNT
    )
    expected_minimum = (
        EXPECTED_CONDITIONAL_MINIMUM_RESERVE
        if use_l1_t12_triple_exclusion
        else EXPECTED_BASELINE_MINIMUM_RESERVE
    )
    assert summary == ConditionalLedgerSummary(
        tube_case_count=25,
        carrier_set_count=10_339,
        top_channel_case_count=4,
        permits_both_top_channels=True,
        uses_l1_t12_triple_exclusion=use_l1_t12_triple_exclusion,
        checked_row_count=EXPECTED_CHECKED_ROW_COUNT,
        failure_count=expected_failures,
        minimum_reserve=expected_minimum,
    )
    return summary


def run_sensitivity_audit() -> tuple[SensitivityWitness, ...]:
    """Exhibit a deficient row after deleting each retained ledger input."""

    empty_carrier = boundary.CarrierCase(edges=(), unused_mask=0)
    witnesses: list[SensitivityWitness] = []

    # Every retained old loss clause is individually necessary: without it,
    # the singleton tube row has no charge at all.
    for name in ("L0", "L1", "L2", "R0", "R1", "R2"):
        clauses = dict(OLD_CLAUSES)
        clauses[name] = ()
        reserve = _row_reserve((name,), (), empty_carrier, clauses, TOP_PACKAGES)
        witnesses.append(
            SensitivityWitness(f"old_loss_{name}", (name,), (), reserve)
        )

    # The two old closed-doubleton deletions are also necessary.
    reserve = _row_reserve(
        ("L0", "R0"),
        (),
        empty_carrier,
        OLD_CLAUSES,
        TOP_PACKAGES,
        retain_l0_doubleton=False,
    )
    witnesses.append(
        SensitivityWitness("old_doubleton_L0", ("L0", "R0"), (), reserve)
    )
    reserve = _row_reserve(
        ("R2",),
        ("T12",),
        empty_carrier,
        OLD_CLAUSES,
        TOP_PACKAGES,
        retain_r2_doubleton=False,
    )
    witnesses.append(
        SensitivityWitness("old_doubleton_R2", ("R2",), ("T12",), reserve)
    )

    # Channel-loss sensitivity.
    for name in ("T12", "T13"):
        packages = dict(TOP_PACKAGES)
        packages[name] = replace(packages[name], lost_point=None)
        reserve = _row_reserve((), (name,), empty_carrier, OLD_CLAUSES, packages)
        witnesses.append(
            SensitivityWitness(f"{name}_loss", (), (name,), reserve)
        )

    # Each closed co-hit deletion has a two-empty-square witness.
    edge_witnesses = (
        ("T12_edge_12_13", "T12", (12, 13), ("L1",), ("T12",)),
        ("T13_edge_13_14", "T13", (13, 14), (), ("T12", "T13")),
    )
    for component, name, deleted_edge, tubes, channels in edge_witnesses:
        packages = dict(TOP_PACKAGES)
        packages[name] = replace(
            packages[name],
            closed_cohit_deletions=tuple(
                edge
                for edge in packages[name].closed_cohit_deletions
                if edge != deleted_edge
            ),
        )
        reserve = _row_reserve(
            tubes, channels, empty_carrier, OLD_CLAUSES, packages
        )
        witnesses.append(SensitivityWitness(component, tubes, channels, reserve))

    # The remaining co-hit deletion is conditional on the simultaneous
    # L1+T12 configuration.  T12 alone does not exclude a (p9,p13)-owner.
    reserve = _row_reserve(
        ("L1",),
        ("T12",),
        empty_carrier,
        OLD_CLAUSES,
        TOP_PACKAGES,
        use_l1_t12_triple_exclusion=False,
    )
    witnesses.append(
        SensitivityWitness(
            "L1_T12_edge_9_13", ("L1",), ("T12",), reserve
        )
    )

    # Dropping either tube/channel incompatibility permits two empty squares
    # whose two loss clauses name the same scaffold point.
    for name, old_tube in (("T12", "L2"), ("T13", "R2")):
        packages = dict(TOP_PACKAGES)
        packages[name] = replace(packages[name], excluded_tubes=())
        reserve = _row_reserve(
            (old_tube,), (name,), empty_carrier, OLD_CLAUSES, packages
        )
        witnesses.append(
            SensitivityWitness(
                f"{name}_tube_exclusion", (old_tube,), (name,), reserve
            )
        )

    assert len(witnesses) == 15
    assert all(witness.reserve_without_component == -1 for witness in witnesses)
    return tuple(witnesses)


def main() -> None:
    deformation = run_deformation_audit()
    baseline = run_conditional_ledger_audit(False)
    ledger = run_conditional_ledger_audit(True)
    sensitivity = run_sensitivity_audit()
    print("historical conditional deformed Green top-channel audit: PASS")
    print(
        f"delta={deformation.delta} epsilon={sp.N(deformation.epsilon, 16)} "
        f"top_slack={sp.N(deformation.top_slack, 16)}"
    )
    print(
        f"valid-pairwise-baseline rows={baseline.checked_row_count} "
        f"failures={baseline.failure_count} "
        f"minimum_reserve={baseline.minimum_reserve}"
    )
    print(
        "conditional L1+T12 cohit repair: "
        f"rows={ledger.checked_row_count} failures={ledger.failure_count} "
        f"minimum_reserve={ledger.minimum_reserve}"
    )
    print(f"necessary_component_witnesses={len(sensitivity)}")
    print(
        "HISTORICAL FINITE DIAGNOSTIC ONLY: R0 and L2 singleton losses are "
        "not valid at the current target; the unconditional theorem uses "
        "s17_green_post_outer_conditional_ledger.py"
    )


if __name__ == "__main__":
    main()
