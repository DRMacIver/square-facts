#!/usr/bin/env python3
"""Assemble the unconditional deformed-Green lower bound for ``s(17)``.

The local checkers prove geometric statements.  This theorem-level wiring
audit replays every certificate used at ``delta=481/250000``, verifies that its
statement agrees exactly with the labels and clauses consumed by the finite
charge ledger, and checks that the repaired ledger has no deficient row.

For a hypothetical packing of seventeen squares, let ``E`` be the number
whose interiors avoid the sixteen scaffold points, ``U`` the number of
unused scaffold points, and ``R`` the excess point incidence in the other
squares.  Incidence counting gives ``E=U+R+1``.  The classification and local
packages make the matching ledger force ``U+R>=E``, a contradiction.

This is an opt-in proof replay.  It neither reads nor writes an atlas.
"""

from __future__ import annotations

import argparse
import json
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any

import sympy as sp

import s17_green_adjacent_threading_perturbation as adjacent
import s17_green_boundary_charge_ledger as boundary
import s17_green_deformed_carrier_graph as carriers
import s17_green_deformed_classification as classification
import s17_green_deformed_outer_retained as outer
import s17_green_deformed_top_conditional_ledger as deformation
import s17_green_l0_r0_p2_unused_correlated as two_tube
import s17_green_post_outer_conditional_ledger as post_ledger
import s17_green_r0_disjunctive_loss_correlated as disjunctive
import s17_green_t12_l1_cohit_correlated_range as t12_l1
import s17_green_t12_loss as t12
import s17_green_t13_p13_loss_correlated as t13_p13
import s17_green_t13_loss as t13_box
import s17_green_t13_loss_correlated as t13
import s17_green_top_channel_midpoint as midpoint
import s17_green_top_channel_tube_direct as channel_tube
import s17_green_upper_middle_correlated_range as upper_middle
from s17_green_deformed_target import (
    CHANNEL_RADIUS,
    CHANNEL_RADIUS_Q,
    TARGET_INCREMENT,
    TARGET_INCREMENT_Q,
)


SQRT2 = sp.sqrt(2)
LAMBDA = (40 * SQRT2 + 19) / 17
TARGET_SIDE = LAMBDA + TARGET_INCREMENT_Q


@dataclass(frozen=True)
class BoundSummary:
    """Headline evidence returned by a successful theorem assembly."""

    increment: Fraction
    target_side: sp.Expr
    classification_face_count: int
    classification_defect_count: int
    tube_case_count: int
    carrier_type_count: int
    carrier_set_count: int
    top_channel_case_count: int
    ledger_row_count: int
    baseline_failure_count: int
    final_failure_count: int
    final_minimum_reserve: int
    post_outer_failure_counts: tuple[int, ...]
    post_outer_failure_pattern_counts: tuple[int, ...]
    post_outer_minimum_reserves: tuple[int, ...]
    certified_post_outer_lemma_count: int
    minimum_farkas_margin: float
    disjunctive_loss_margin: float
    two_tube_unused_margin: float
    t13_extra_loss_margin: float
    channel_tube_overlap_lower: float
    adjacent_axis_gap_upper: float
    retained_outer_minimum_uniform_margin: float
    retained_outer_minimum_l0_margin: float
    retained_outer_minimum_doubleton_margin: float
    carrier_minimum_endpoint_surplus: int


def _load_certificate(path: Path, kind: str) -> dict[str, Any]:
    certificate = json.loads(path.read_text(encoding="utf-8"))
    assert certificate.get("kind") == kind
    assert certificate.get("status") == "certified"
    return certificate


def audit_increment_alignment() -> None:
    """Check that every exact and interval package covers the same target."""

    assert classification.DELTA == TARGET_INCREMENT_Q
    assert deformation.DELTA == TARGET_INCREMENT_Q
    assert TARGET_INCREMENT <= channel_tube.DELTA_EXACT
    assert CHANNEL_RADIUS <= channel_tube.CHANNEL_R_CAP_EXACT
    assert deformation.CHANNEL_RADIUS == CHANNEL_RADIUS_Q
    assert adjacent.DELTA_EXACT == TARGET_INCREMENT
    assert TARGET_INCREMENT <= outer.MAX_INCREMENT
    assert TARGET_INCREMENT <= upper_middle.MAX_INCREMENT
    assert TARGET_INCREMENT <= t12_l1.DEFAULT_PARAMETERS.maximum_increment
    assert CHANNEL_RADIUS <= t12_l1.DEFAULT_PARAMETERS.channel_radius
    assert disjunctive.DEFAULT_INCREMENT == TARGET_INCREMENT
    assert two_tube.DELTA_EXACT == TARGET_INCREMENT
    assert t13_p13.DELTA_EXACT == TARGET_INCREMENT
    assert t13_p13.CHANNEL_RADIUS_EXACT == CHANNEL_RADIUS

    # The Farkas packages use outward binary64 intervals.  The exact decimal
    # target, rather than just the nearest float, must lie inside them.
    assert t13_box.exact_float(t13_box.DELTA_I.lo) <= TARGET_INCREMENT
    assert TARGET_INCREMENT <= t13_box.exact_float(t13_box.DELTA_I.hi)
    assert CHANNEL_RADIUS <= t13_box.exact_float(t13_box.R_Q)
    assert t13.DELTA_EXACT == TARGET_INCREMENT
    assert t13.CHANNEL_RADIUS_EXACT == CHANNEL_RADIUS
    assert t12.DELTA_EXACT == TARGET_INCREMENT
    assert t12.CHANNEL_RADIUS_EXACT == CHANNEL_RADIUS

    assert sp.simplify(classification.L - TARGET_SIDE) == 0
    assert sp.simplify(deformation.L0 - LAMBDA) == 0
    assert sp.simplify(deformation.L0 + deformation.DELTA - TARGET_SIDE) == 0


def audit_certificate_manifest_alignment() -> tuple[dict[str, Any], ...]:
    """Match committed certificate statements to the finite ledger inputs."""

    t13_certificate = _load_certificate(t13.DEFAULT_CERTIFICATE, t13.KIND)
    t12_certificate = _load_certificate(t12.DEFAULT_CERTIFICATE, t12.KIND)
    t12_l1_certificate = _load_certificate(t12_l1.DEFAULT_CERTIFICATE, t12_l1.KIND)
    adjacent_certificate = _load_certificate(
        adjacent.DEFAULT_CERTIFICATE, adjacent.KIND
    )
    outer_certificate = _load_certificate(outer.DEFAULT_CERTIFICATE, outer.KIND)
    channel_tube_certificate = _load_certificate(
        channel_tube.DEFAULT_CERTIFICATE, channel_tube.KIND
    )
    upper_middle_certificate = _load_certificate(
        upper_middle.DEFAULT_CERTIFICATE, upper_middle.KIND
    )
    disjunctive_certificate = _load_certificate(
        disjunctive.DEFAULT_CERTIFICATE, disjunctive.KIND
    )
    two_tube_certificate = _load_certificate(
        two_tube.DEFAULT_CERTIFICATE, two_tube.KIND
    )
    t13_p13_certificate = _load_certificate(t13_p13.DEFAULT_CERTIFICATE, t13_p13.KIND)

    t13_statement = t13_certificate["statement"]
    assert t13_statement["container_increment"] == str(TARGET_INCREMENT)
    assert t13_statement["channel"] == "T13=(p13,p14)"
    assert t13_statement["forced_lost_point"] == "p14"

    t12_statement = t12_certificate["statement"]
    assert t12_statement["container_increment"] == str(TARGET_INCREMENT)
    assert t12_statement["channel"] == "T12=(p12,p13)"
    assert t12_statement["forced_lost_point"] == "p13"

    conditional_statement = t12_l1_certificate["statement"]
    conditional_interval = conditional_statement["container_increment_interval"]
    assert Fraction(conditional_interval[0]) == 0
    assert Fraction(conditional_interval[1]) >= TARGET_INCREMENT
    assert conditional_statement["channel"] == "T12=(p12,p13)"
    assert conditional_statement["conditional_on_tube"] == "L1=(p5,p9)"
    assert conditional_statement["forbidden_closed_cohit"] == ["p9", "p13"]
    conditional_parameters = t12_l1_certificate["proof_parameters"]
    assert Fraction(conditional_parameters["maximum_increment"]) >= TARGET_INCREMENT
    assert Fraction(conditional_parameters["channel_radius"]) >= CHANNEL_RADIUS

    adjacent_statement = adjacent_certificate["statement"]
    assert adjacent_statement["delta_interval"] == ["0", str(TARGET_INCREMENT)]
    assert adjacent_statement["same_tube_labels"] == [
        "L0",
        "L1",
        "L2",
        "R0",
        "R1",
        "R2",
    ]
    assert adjacent_statement["incompatible_adjacent_pairs"] == [
        ["L0", "L1"],
        ["L1", "L2"],
        ["R0", "R1"],
        ["R1", "R2"],
    ]

    outer_statement = outer_certificate["statement"]
    outer_interval = outer_statement["deformation_interval"]
    assert Fraction(outer_interval[0]) == 0
    assert Fraction(outer_interval[1]) >= TARGET_INCREMENT
    assert outer_statement["claims"] == list(outer.CLAIMS)
    assert outer.CLAIMS == (
        "L0 hole implies p1 lost",
        "R2 hole implies p14 lost",
        "L0 hole excludes a closed co-hit square containing p1 and p2",
        "R2 hole excludes a closed co-hit square containing p13 and p14",
    )
    dependency_boundary = outer_certificate["dependency_boundary"]
    assert dependency_boundary["projection_tree_used"] is False
    assert dependency_boundary["boundary_scalar_used"] is False
    assert dependency_boundary["scalar_ceiling_used"] is False

    direct_statement = channel_tube_certificate["statement"]
    assert direct_statement == channel_tube.expected_statement()
    assert Fraction(direct_statement["delta_interval"][1]) >= TARGET_INCREMENT
    assert direct_statement["local_chart"] == "T13 versus R2"
    assert direct_statement["isometric_image"] == "T12 versus L2"

    upper_middle_interval = upper_middle_certificate["delta_interval"]
    assert Fraction(upper_middle_interval[0]) == 0
    assert Fraction(upper_middle_interval[1]) >= TARGET_INCREMENT
    assert upper_middle_certificate["claims"] == [
        "L1 hole implies p9 lost or p12 lost",
        "R1 hole implies p6 lost or p3 lost",
    ]

    disjunctive_statement = disjunctive_certificate["statement"]
    assert disjunctive_statement == disjunctive.expected_statement(TARGET_INCREMENT)
    assert disjunctive_statement["conclusion"] == (
        "R0 forces p2 lost or p1 lost; scaffold inversion gives L2 forces "
        "p13 lost or p14 lost"
    )

    two_tube_statement = two_tube_certificate["statement"]
    assert two_tube_statement == two_tube.expected_statement()
    assert two_tube_statement["bottom_tubes"] == [
        "L0=(p1,p5)",
        "R0=(p2,p6)",
    ]
    assert two_tube_statement["top_tubes"] == [
        "L2=(p9,p13)",
        "R2=(p10,p14)",
    ]
    assert two_tube_statement["conclusions"] == [
        "L0 and R0 threaded implies p2 unused",
        "L2 and R2 threaded implies p13 unused",
    ]

    t13_p13_statement = t13_p13_certificate["statement"]
    assert t13_p13_statement == t13_p13.expected_statement()
    assert t13_p13_statement["channel"] == "T13=(p13,p14)"
    assert t13_p13_statement["forced_lost_point"] == "p13"

    assert post_ledger.CLAUSES == {
        "L0": ((1,),),
        "L1": ((9, 12),),
        "L2": ((13, 14),),
        "R0": ((2, 1),),
        "R1": ((6, 3),),
        "R2": ((14,),),
    }
    assert post_ledger.TOP_PACKAGES == {
        "T12": post_ledger.TopChannelPackage(13, ((12, 13),), ("L2",)),
        "T13": post_ledger.TopChannelPackage(14, ((13, 14),), ("R2",)),
    }
    assert post_ledger.TOP_CHANNEL_CASES == (
        (),
        ("T12",),
        ("T13",),
        ("T12", "T13"),
    )
    assert tuple(
        (assumption.key, assumption.statement)
        for assumption in post_ledger.POST_OUTER_GEOMETRIC_ASSUMPTIONS
    ) == (
        (
            "L0_R0_UNUSED_P2",
            "L0 and R0 together force p2 to be unused",
        ),
        (
            "L2_R2_UNUSED_P13",
            "L2 and R2 together force p13 to be unused",
        ),
        (
            "T13_EXTRA_P13_LOSS",
            "T13 loses p13 in addition to its inherited p14 loss",
        ),
    )
    assert all(
        not assumption.certified_by_this_script
        for assumption in post_ledger.POST_OUTER_GEOMETRIC_ASSUMPTIONS
    )
    assert post_ledger.FINITE_INPUT_MANIFEST == {
        "same_side_incompatible_tube_pairs": (
            ("L0", "L1"),
            ("L1", "L2"),
            ("R0", "R1"),
            ("R1", "R2"),
        ),
        "closed_doubleton_deletions": {
            "L0": (1, 2),
            "R2": (13, 14),
        },
        "conditional_closed_cohit_deletion": {
            "tubes": ("L1",),
            "channels": ("T12",),
            "edge": (9, 13),
        },
        "top_tube_exclusions": {
            "T12": ("L2",),
            "T13": ("R2",),
        },
        "extra_unused_triggers": (
            (("L0", "R0"), 2),
            (("L2", "R2"), 13),
        ),
        "extra_loss_trigger": {
            "channel": "T13",
            "point": 13,
        },
    }
    assert midpoint.CHANNEL_ENDPOINTS == {
        "T12": (12, 13),
        "T13": (13, 14),
    }
    assert midpoint.CLAIMS == (
        "at most one interior-disjoint empty square occupies each of T12 and T13",
        "T12 excludes a closed co-hit square containing p12 and p13",
        "T13 excludes a closed co-hit square containing p13 and p14",
    )
    return (
        t13_certificate,
        t12_certificate,
        t12_l1_certificate,
        adjacent_certificate,
        outer_certificate,
        channel_tube_certificate,
        upper_middle_certificate,
        disjunctive_certificate,
        two_tube_certificate,
        t13_p13_certificate,
    )


def audit_incidence_identity() -> None:
    """Replay the one-line combinatorial identity at the theorem boundary."""

    e, u, r = sp.symbols("E U R", integer=True, nonnegative=True)
    incidence_equation = sp.Eq((17 - e) + r, 16 - u)
    assert sp.solve(incidence_equation, e) == [u + r + 1]


def run_audit(*, replay_certificates: bool = True) -> BoundSummary:
    """Replay the complete dependency chain and return the certified bound."""

    audit_increment_alignment()
    audit_certificate_manifest_alignment()
    audit_incidence_identity()

    classification_summary = classification.run_audit()
    deformation_summary = deformation.run_deformation_audit()
    midpoint_summary = midpoint.run_audit()
    channel_tube.validate_exact_identities()
    channel_tube.validate_domain()
    carrier_summary = carriers.run_audit()
    post_outer = post_ledger.run_audit()
    baseline = post_outer.stages[0]
    final = post_outer.stages[-1]

    assert deformation_summary.delta == TARGET_INCREMENT_Q
    assert deformation_summary.direct_deformed_nonedge_count == 81
    assert classification_summary.face_count == 18
    assert classification_summary.defect_edge_count == 6
    assert classification_summary.unit_edge_count == 17
    assert midpoint_summary.midpoint_longitudinal_reserve > 0.0
    assert carrier_summary.mesh_type_count + carrier_summary.wall_type_count == 25
    assert carrier_summary.carrier_label_count == len(boundary.CARRIER_EDGES) == 23
    assert carrier_summary.conservative_carrier_set_count == 10_339
    assert carrier_summary.minimum_nonempty_endpoint_surplus == 1
    assert post_outer.failure_counts == (291, 123, 85, 0)
    assert post_outer.failure_pattern_counts == (17, 10, 6, 0)
    assert post_outer.minimum_reserves == (-2, -1, -1, 0)
    assert len(post_ledger.POST_OUTER_GEOMETRIC_ASSUMPTIONS) == 3
    assert final.failure_count == 0
    assert final.minimum_reserve == 0

    minimum_farkas_margin = float("nan")
    disjunctive_loss_margin = float("nan")
    two_tube_unused_margin = float("nan")
    t13_extra_loss_margin = float("nan")
    adjacent_axis_gap = float("nan")
    retained_outer_uniform_margin = float("nan")
    retained_outer_l0_margin = float("nan")
    retained_outer_doubleton_margin = float("nan")
    channel_tube_overlap_lower = float("nan")
    if replay_certificates:
        t13_summary = t13.replay_certificate()
        t12_summary = t12.replay_certificate()
        t12_l1_summary = t12_l1.replay_certificate()
        adjacent_summary = adjacent.replay_certificate()
        outer_summary = outer.replay_certificate()
        channel_tube_summary = channel_tube.replay_certificate()
        upper_middle_summary = upper_middle.replay_certificate()
        disjunctive_summary = disjunctive.replay_certificate()
        two_tube_summary = two_tube.replay_certificate()
        t13_p13_summary = t13_p13.replay_certificate()
        disjunctive_loss_margin = disjunctive_summary.minimum_margin
        two_tube_unused_margin = two_tube_summary.minimum_margin
        t13_extra_loss_margin = t13_p13_summary.minimum_margin
        minimum_farkas_margin = min(
            t13_summary.minimum_margin,
            t12_summary.minimum_margin,
            t12_l1_summary.minimum_margin,
            disjunctive_loss_margin,
            two_tube_unused_margin,
            t13_extra_loss_margin,
        )
        adjacent_axis_gap = adjacent_summary.maximum_axis_gap
        retained_outer_uniform_margin = outer_summary.minimum_uniform_margin
        retained_outer_l0_margin = outer_summary.minimum_l0_margin
        retained_outer_doubleton_margin = outer_summary.minimum_doubleton_margin
        channel_tube_overlap_lower = channel_tube_summary.global_lower_bound
        assert minimum_farkas_margin > 0.0
        assert adjacent_axis_gap < 0.0
        assert adjacent_summary.same_tube_length_reserve > 0.0
        assert retained_outer_uniform_margin > 0.0
        assert retained_outer_l0_margin > 0.0
        assert retained_outer_doubleton_margin > 0.0
        assert channel_tube_overlap_lower > float(channel_tube.TARGET_MARGIN_EXACT)
        assert upper_middle_summary.minimum_strict_margin > 0.0

    return BoundSummary(
        increment=TARGET_INCREMENT,
        target_side=TARGET_SIDE,
        classification_face_count=classification_summary.face_count,
        classification_defect_count=classification_summary.defect_edge_count,
        tube_case_count=post_outer.tube_case_count,
        carrier_type_count=(
            carrier_summary.mesh_type_count + carrier_summary.wall_type_count
        ),
        carrier_set_count=post_outer.carrier_set_count,
        top_channel_case_count=post_outer.top_channel_case_count,
        ledger_row_count=final.checked_row_count,
        baseline_failure_count=baseline.failure_count,
        final_failure_count=final.failure_count,
        final_minimum_reserve=final.minimum_reserve,
        post_outer_failure_counts=post_outer.failure_counts,
        post_outer_failure_pattern_counts=post_outer.failure_pattern_counts,
        post_outer_minimum_reserves=post_outer.minimum_reserves,
        certified_post_outer_lemma_count=len(
            post_ledger.POST_OUTER_GEOMETRIC_ASSUMPTIONS
        ),
        minimum_farkas_margin=minimum_farkas_margin,
        disjunctive_loss_margin=disjunctive_loss_margin,
        two_tube_unused_margin=two_tube_unused_margin,
        t13_extra_loss_margin=t13_extra_loss_margin,
        channel_tube_overlap_lower=channel_tube_overlap_lower,
        adjacent_axis_gap_upper=adjacent_axis_gap,
        retained_outer_minimum_uniform_margin=retained_outer_uniform_margin,
        retained_outer_minimum_l0_margin=retained_outer_l0_margin,
        retained_outer_minimum_doubleton_margin=(retained_outer_doubleton_margin),
        carrier_minimum_endpoint_surplus=(
            carrier_summary.minimum_nonempty_endpoint_surplus
        ),
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--assembly-only",
        action="store_true",
        help="check theorem wiring without replaying the ten committed certificates",
    )
    args = parser.parse_args()
    summary = run_audit(replay_certificates=not args.assembly_only)
    if args.assembly_only:
        print("deformed Green theorem assembly: PASS")
    else:
        print("unconditional deformed Green bound: PASS")
    print(f"increment={summary.increment} target_side={sp.N(summary.target_side, 18)}")
    print(
        f"classification={summary.classification_face_count}_faces/"
        f"{summary.classification_defect_count}_defects "
        f"tube_cases={summary.tube_case_count} "
        f"carrier_types={summary.carrier_type_count} "
        f"carrier_sets={summary.carrier_set_count} "
        f"top_cases={summary.top_channel_case_count}"
    )
    print(
        f"ledger_rows={summary.ledger_row_count} "
        "post_outer_failures="
        f"{'->'.join(str(value) for value in summary.post_outer_failure_counts)} "
        f"final_failures={summary.final_failure_count} "
        f"minimum_reserve={summary.final_minimum_reserve}"
    )
    if not args.assembly_only:
        print(
            f"minimum_farkas_margin={summary.minimum_farkas_margin:.12g} "
            f"channel_tube_overlap_lower={summary.channel_tube_overlap_lower:.12g} "
            f"adjacent_axis_gap_upper={summary.adjacent_axis_gap_upper:.12g} "
            "retained_outer_uniform_margin="
            f"{summary.retained_outer_minimum_uniform_margin:.12g} "
            "retained_outer_L0_margin="
            f"{summary.retained_outer_minimum_l0_margin:.12g} "
            "retained_outer_doubleton_margin="
            f"{summary.retained_outer_minimum_doubleton_margin:.12g}"
        )
    if args.assembly_only:
        print(
            "assembly-only conclusion: theorem manifests and exact wiring "
            "align; rerun without --assembly-only to replay the committed trees"
        )
    else:
        print(
            "conclusion: no packing at the target side; by compact attainment, "
            f"s(17) > (40*sqrt(2)+19)/17 + {TARGET_INCREMENT}"
        )


if __name__ == "__main__":
    main()
