#!/usr/bin/env python3
"""Assemble the unconditional deformed-Green lower bound for ``s(17)``.

The local checkers prove geometric statements.  This theorem-level wiring
audit pins those statements to the exact target ``delta=1/200`` and to the
finite escape ledger.  In the exceptional T12 branch it retains the endpoint
certificate's canonical singleton p13-owner, uses candidate B to lose p10
through the low-radius slab, and confines the owner's orientation.  In the
high-radius singleton tail, a separate exhaustive theorem excludes L1.  The
midpoint certificate deletes the p10--p14 closed co-hit edge throughout.  If
p12 also retains its canonical owner, its residual endpoint slab lies wholly
below the tail cutoff and the L1 interaction additionally loses p8.

For a hypothetical packing of seventeen squares, let ``E`` be the number
whose interiors avoid the sixteen scaffold points, ``U`` the number of unused
scaffold points, and ``R`` the excess point incidence in the other squares.
Incidence counting gives ``E=U+R+1``.  The classification and local packages
make the exact matching ledger force ``U+R>=E``, a contradiction.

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
import s17_green_defect_midpoint_cohits as defect_midpoint
import s17_green_l0_r0_p2_unused_correlated as two_tube
import s17_green_l2_t13_p13_unused_correlated as l2_t13
import s17_green_r0_disjunctive_loss_correlated as disjunctive
import s17_green_t12_endpoint_disjunction_correlated as t12_endpoint
import s17_green_t12_escape_conditional_ledger as escape_ledger
import s17_green_t12_l1_cohit_correlated_range as t12_l1
import s17_green_t12_l1_p8_loss_correlated as t12_l1_p8
import s17_green_t12_p10_loss_correlated as t12_p10
import s17_green_t12_p10_l1_tail_correlated as t12_tail
import s17_green_t12_p13_midpoint_cohit_correlated as escape_midpoint
import s17_green_t13_loss as t13_box
import s17_green_t13_loss_correlated as t13
import s17_green_top_channel_midpoint as top_midpoint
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
EXPECTED_LEDGER_BRANCH_ROWS = (
    ("none", 263_483),
    (escape_ledger.T12_DOUBLE, 102_601),
    (escape_ledger.T12_STANDARD, 102_601),
    (escape_ledger.T12_L1_EXCLUDED_TAIL, 63_276),
    (escape_ledger.T12_ESCAPE, 102_601),
)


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
    ledger_branch_rows: tuple[tuple[str, int], ...]
    final_failure_count: int
    final_minimum_reserve: int
    certificate_count: int
    minimum_farkas_margin: float
    channel_tube_overlap_lower: float
    adjacent_axis_gap_upper: float
    retained_outer_minimum_uniform_margin: float
    retained_outer_minimum_l0_margin: float
    retained_outer_minimum_doubleton_margin: float
    top_channel_midpoint_reserve: float
    defect_midpoint_reserve_lower: sp.Rational
    carrier_minimum_endpoint_surplus: int


def _load_certificate(path: Path, kind: str) -> dict[str, Any]:
    certificate = json.loads(path.read_text(encoding="utf-8"))
    assert certificate.get("kind") == kind
    assert certificate.get("status") == "certified"
    return certificate


def _minimum_margin(summary: Any) -> float:
    """Read the common positive Farkas margin from dict or dataclass replay."""

    if isinstance(summary, dict):
        return float(summary["minimum_margin"])
    return float(summary.minimum_margin)


def audit_increment_alignment() -> None:
    """Check that every exact and interval package covers the target."""

    assert TARGET_INCREMENT == Fraction(1, 200)
    assert CHANNEL_RADIUS == Fraction(27, 100)
    assert classification.DELTA == TARGET_INCREMENT_Q
    assert deformation.DELTA == TARGET_INCREMENT_Q
    assert deformation.CHANNEL_RADIUS == CHANNEL_RADIUS_Q
    assert TARGET_INCREMENT <= adjacent.MAX_INCREMENT

    # These modules explicitly certify all increments from zero through a
    # recorded endpoint (and, for T12+L1, all radii through a recorded cap).
    assert TARGET_INCREMENT <= outer.MAX_INCREMENT
    assert TARGET_INCREMENT <= upper_middle.MAX_INCREMENT
    assert TARGET_INCREMENT <= t12_l1.DEFAULT_PARAMETERS.maximum_increment
    assert CHANNEL_RADIUS <= t12_l1.DEFAULT_PARAMETERS.channel_radius
    assert disjunctive.DEFAULT_INCREMENT == TARGET_INCREMENT
    assert two_tube.DELTA_EXACT == TARGET_INCREMENT

    # These packages are target-specific: accepting a proof at a different
    # increment or channel radius would silently change the theorem.
    assert l2_t13.DELTA_EXACT == TARGET_INCREMENT
    assert l2_t13.CHANNEL_RADIUS_EXACT == CHANNEL_RADIUS
    assert l2_t13.PROOF_PARAMETERS == l2_t13.ProofParameters(
        delta=TARGET_INCREMENT,
        channel_radius=CHANNEL_RADIUS,
    )
    assert l2_t13.require_exact_parameters(
        TARGET_INCREMENT, CHANNEL_RADIUS
    ) == l2_t13.PROOF_PARAMETERS
    assert t13.DELTA_EXACT == TARGET_INCREMENT
    assert t13.CHANNEL_RADIUS_EXACT == CHANNEL_RADIUS
    # These inequalities only verify outward binary64 enclosures of the exact
    # T13 constants asserted immediately above; they are not theorem ranges.
    assert t13_box.exact_float(t13_box.DELTA_I.lo) <= TARGET_INCREMENT
    assert TARGET_INCREMENT <= t13_box.exact_float(t13_box.DELTA_I.hi)
    assert CHANNEL_RADIUS <= t13_box.exact_float(t13_box.R_Q)

    # These three statements are deliberately uniform range theorems.  Their
    # public manifests record an interval/cap rather than one exact target.
    assert TARGET_INCREMENT <= channel_tube.DELTA_EXACT
    assert CHANNEL_RADIUS <= channel_tube.CHANNEL_R_CAP_EXACT
    assert TARGET_INCREMENT <= defect_midpoint.MAX_INCREMENT

    # The endpoint proof independently proves that every feasible T12 angle
    # lies strictly inside the shared exact channel radius.
    assert t12_endpoint.DELTA == TARGET_INCREMENT
    assert t12_endpoint.RADIUS == Fraction(27, 100)
    assert t12_endpoint.RADIUS == CHANNEL_RADIUS
    assert t12_endpoint.validate_channel_domain()["radius"] == "27/100"
    assert t12_p10.DELTA_EXACT == TARGET_INCREMENT
    assert t12_p10.CHANNEL_RADIUS == t12_endpoint.RADIUS
    assert t12_p10.CUT == t12_endpoint.CUT_LEFT
    assert escape_midpoint.CUT == t12_endpoint.CUT_LEFT == Fraction(57, 400)
    assert t12_p10.R_UPPER == escape_midpoint.R_UPPER
    assert escape_midpoint.R_UPPER == Fraction(27, 100)
    assert escape_midpoint.R_UPPER == t12_endpoint.RADIUS
    assert t12_p10.HANDOFF_A_EXACT == escape_midpoint.OWNER_A_EXACT
    assert t12_p10.QD_CHOICES == tuple(
        (branch[2], branch[3])
        for branch in t12_endpoint.P13_RESIDUAL_BRANCHES
    )
    assert escape_midpoint.validate_domain()["r_upper"] == "27/100"

    # The endpoint p12-singleton slab ends before Candidate B's high-radius
    # cutoff.  Hence only the p12-lost alternative enters the L1-excluded
    # singleton tail, with exactly Candidate B's surviving owner domain.
    assert t12_endpoint.CUT_RIGHT == Fraction(41, 200)
    assert t12_endpoint.CUT_RIGHT < t12_p10.TAIL_CUT == Fraction(21, 100)
    assert t12_tail.DELTA == TARGET_INCREMENT
    assert t12_tail.R_RANGE == t12_p10.TAIL_R_RANGE
    assert t12_tail.A_RANGE == t12_p10.A_RANGE
    assert t12_tail.B_RANGE == t12_p10.B_RANGE
    assert t12_tail.GEOMETRY.parameters.increment == TARGET_INCREMENT
    assert t12_tail.GEOMETRY.parameters.channel_radius == CHANNEL_RADIUS

    # The third endpoint alternative is tied to the exact middle residual box
    # and to the conditional L1+p8-loss theorem that closes it in the ledger.
    assert t12_l1_p8.DELTA_EXACT == TARGET_INCREMENT
    assert t12_l1_p8.CHANNEL_RADIUS_EXACT == CHANNEL_RADIUS
    assert t12_l1_p8.R_WINDOW_EXACT == (
        t12_endpoint.CUT_LEFT,
        t12_endpoint.CUT_RIGHT,
    )
    assert t12_l1_p8.A12_WINDOW_EXACT == t12_endpoint.A12_WINDOW_EXACT
    assert t12_l1_p8.QD_CHOICES == tuple(
        (branch[2], branch[3]) for branch in t12_endpoint.P12_GROUPED
    )

    assert sp.simplify(classification.L - TARGET_SIDE) == 0
    assert sp.simplify(deformation.L0 - LAMBDA) == 0
    assert sp.simplify(deformation.L0 + deformation.DELTA - TARGET_SIDE) == 0


def audit_certificate_manifest_alignment() -> tuple[dict[str, Any], ...]:
    """Match every committed theorem statement to a finite-ledger input."""

    t13_certificate = _load_certificate(t13.DEFAULT_CERTIFICATE, t13.KIND)
    endpoint_certificate = _load_certificate(
        t12_endpoint.DEFAULT_CERTIFICATE, t12_endpoint.KIND
    )
    p10_certificate = _load_certificate(
        t12_p10.DEFAULT_CERTIFICATE, t12_p10.KIND
    )
    tail_certificate, _ = t12_tail.read_certificate(t12_tail.DEFAULT_CERTIFICATE)
    assert tail_certificate.get("kind") == t12_tail.KIND
    assert tail_certificate.get("status") == "certified"
    escape_midpoint_certificate = _load_certificate(
        escape_midpoint.DEFAULT_CERTIFICATE, escape_midpoint.KIND
    )
    t12_l1_certificate = _load_certificate(t12_l1.DEFAULT_CERTIFICATE, t12_l1.KIND)
    t12_l1_p8_certificate = _load_certificate(
        t12_l1_p8.DEFAULT_CERTIFICATE, t12_l1_p8.KIND
    )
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
    l2_t13_certificate = _load_certificate(l2_t13.DEFAULT_CERTIFICATE, l2_t13.KIND)

    t13_statement = t13_certificate["statement"]
    assert t13_statement == t13.expected_statement()
    assert t13_statement["channel"] == "T13=(p13,p14)"
    assert t13_statement["forced_lost_point"] == "p14"

    endpoint_statement = endpoint_certificate["statement"]
    assert endpoint_statement == t12_endpoint.expected_statement()
    assert endpoint_statement["delta"] == str(TARGET_INCREMENT)
    assert endpoint_statement["trigger"] == "T12"
    assert endpoint_statement["conclusion_cases"] == [
        "p13_lost",
        "p13_singleton_handoff",
    ]
    handoff = endpoint_statement["p13_singleton_handoff"]
    assert handoff["channel_reduced_interval"] == ["57/400", "27/100"]
    assert handoff["residual_owner_branches"] == [
        list(branch) for branch in t12_endpoint.P13_RESIDUAL_BRANCHES
    ]
    assert handoff["conditional_p12_cases"] == [
        "p12_lost",
        "p12_singleton_handoff",
    ]
    p12_handoff = endpoint_statement["p12_singleton_handoff"]
    assert p12_handoff == {
        "channel_reduced_interval": ["57/400", "41/200"],
        "owner_reduced_interval": ["-41/200", "-17/200"],
        "p8_escape_face": "f-",
        "residual_qd_choices": [
            [branch[2], branch[3]] for branch in t12_endpoint.P12_GROUPED
        ],
    }

    p10_statement = p10_certificate["statement"]
    p10_guard_statement = p10_certificate["orientation_guard_statement"]
    p10_refinement_statement = p10_certificate["canonical_guard_refinement"]
    assert p10_statement == t12_p10.expected_statement()
    assert p10_guard_statement == t12_p10.expected_guard_statement()
    assert p10_refinement_statement == (
        t12_p10.expected_canonical_refinement_statement()
    )
    assert p10_statement["delta"] == str(TARGET_INCREMENT)
    assert p10_statement["channel_reduced_interval"] == [
        "57/400",
        "27/100",
    ]
    assert p10_statement["inherited_channel_radius"] == "27/100"
    assert p10_statement["endpoint_residual_branches"] == handoff[
        "residual_owner_branches"
    ]
    assert p10_statement["guard_owner_reduced_interval"] == (
        p10_guard_statement["orientation_window"]
    )
    assert p10_guard_statement["orientation_window"] == [
        "-27/100",
        "-17/100",
    ]
    assert p10_statement["working_owner_reduced_interval"] == (
        p10_refinement_statement["working_orientation_window"]
    )
    assert p10_refinement_statement["working_orientation_window"] == [
        "-27/100",
        "-867/5000",
    ]
    residual_qd_choices = [
        list(branch[2:]) for branch in t12_endpoint.P13_RESIDUAL_BRANCHES
    ]
    assert p10_statement["residual_qd_choices"] == residual_qd_choices
    assert p10_guard_statement["residual_qd_choices"] == residual_qd_choices
    assert p10_statement["conditional_on"] == [
        "T12 channel geometry",
        "p13 has a canonical singleton owner D",
        "p10 leaves D through e- and p14 leaves D through e+",
        "the Q--D separating SAT axis is one of residual_qd_choices",
    ]
    assert p10_statement["conclusion_cases"] == [
        "p10_lost",
        "high_r_singleton_handoff",
    ]
    assert p10_statement["p10_lost_on_low_r_interval"] == [
        "57/400",
        "21/100",
    ]
    high_r_handoff = p10_statement["high_r_singleton_handoff"]
    assert high_r_handoff["channel_reduced_interval"] == ["21/100", "27/100"]
    assert high_r_handoff["owner_reduced_interval"] == [
        "-27/100",
        "-867/5000",
    ]
    assert p10_statement["singleton_exclusions_used"] == ["p5", "p9", "p6"]
    assert p10_statement["deliberately_omitted"] == [
        "wall constraints",
        "Q--S separation",
        "all other point exclusions",
    ]
    assert p10_guard_statement["conditional_on"] == [
        "T12 channel geometry",
        "p13 has a canonical singleton owner D",
        "p10 leaves D through e- and p14 leaves D through e+",
        "the Q--D SAT branch is one of residual_qd_choices",
    ]
    assert p10_guard_statement["conclusion"] == (
        "the reduced orientation of D lies in the closed window"
    )

    tail_statement = tail_certificate["statement"]
    assert tail_statement == t12_tail.expected_statement()
    assert tail_statement["delta"] == str(TARGET_INCREMENT)
    assert tail_statement["channel_reduced_interval"] == high_r_handoff[
        "channel_reduced_interval"
    ]
    assert tail_statement["conditional_on"][0] == (
        "the Candidate-B high-r singleton handoff"
    )
    assert tail_statement["conclusion"] == "L1_excluded"
    assert tail_certificate["domain_audit"]["owner_D_reduced_interval"] == (
        high_r_handoff["owner_reduced_interval"]
    )
    assert tail_certificate["identity_audit"]["candidate_kind"] == t12_p10.KIND
    exhaustive_cover = tail_statement["exhaustive_cover"]
    assert exhaustive_cover == {
        "Q--D_choices": 2,
        "D--S_choices": 8,
        "p5_escape_faces": 4,
        "p9_escape_faces": 4,
        "F--S_choices": 8,
        "original_cells": 2_048,
        "generic_roots": len(t12_tail.GENERIC_BRANCHES),
        "p6_refined_cells": 21,
        "p6_refined_roots": len(t12_tail.REFINED_BRANCHES),
        "total_roots": len(t12_tail.BRANCHES),
    }

    midpoint_statement = escape_midpoint_certificate["statement"]
    assert midpoint_statement == escape_midpoint.expected_statement()
    assert midpoint_statement["delta"] == str(TARGET_INCREMENT)
    assert midpoint_statement["residual_qd_branches"] == handoff[
        "residual_owner_branches"
    ]
    assert midpoint_statement["owner_reduced_interval"] == [
        "-27/100",
        "-17/100",
    ]
    assert midpoint_statement["owner_reduced_interval"] == p10_guard_statement[
        "orientation_window"
    ]
    assert midpoint_statement["cohit_consequence"] == (
        "no unit square interior-disjoint from D can have both p10 and p14 "
        "in its closed set"
    )

    conditional_statement = t12_l1_certificate["statement"]
    assert conditional_statement == t12_l1.expected_statement(
        t12_l1.DEFAULT_PARAMETERS
    )
    conditional_interval = conditional_statement["container_increment_interval"]
    assert Fraction(conditional_interval[0]) == 0
    assert Fraction(conditional_interval[1]) >= TARGET_INCREMENT
    assert conditional_statement["conditional_on_tube"] == "L1=(p5,p9)"
    assert conditional_statement["forbidden_closed_cohit"] == ["p9", "p13"]
    conditional_parameters = t12_l1_certificate["proof_parameters"]
    assert Fraction(conditional_parameters["maximum_increment"]) >= TARGET_INCREMENT
    assert Fraction(conditional_parameters["channel_radius"]) >= CHANNEL_RADIUS

    p8_statement = t12_l1_p8_certificate["statement"]
    assert p8_statement == t12_l1_p8.expected_statement()
    assert Fraction(p8_statement["container_increment"]) == TARGET_INCREMENT
    assert Fraction(p8_statement["channel_radius"]) == CHANNEL_RADIUS
    assert p8_statement["channel"] == "closed T12=(p12,p13) channel"
    assert p8_statement["conclusion"] == "p8 has no singleton owner S"
    assert p8_statement["residual_qd_choices"] == p12_handoff[
        "residual_qd_choices"
    ]
    assert p8_statement["hypotheses"][3] == "F is an L1=(p5,p9)-threaded square"
    p8_audit = t12_l1_p8_certificate["domain_audit"]
    assert p8_audit["r_reduced_interval"] == p12_handoff[
        "channel_reduced_interval"
    ]
    assert p8_audit["a12_reduced_interval"] == p12_handoff[
        "owner_reduced_interval"
    ]
    assert t12_l1_p8_certificate["domain"]["proof_parameters"] == {
        "channel_radius": str(CHANNEL_RADIUS),
        "delta": str(TARGET_INCREMENT),
        "reuse_policy": "exact target only",
    }

    adjacent_statement = adjacent_certificate["statement"]
    assert TARGET_INCREMENT <= adjacent.MAX_INCREMENT
    assert adjacent_statement == {
        "delta_interval": ["0", str(adjacent.MAX_INCREMENT)],
        "hypotheses": (
            "two empty unit squares with disjoint interiors, properly "
            "threaded by labelled deformed Green defect edges"
        ),
        "same_tube_labels": list(defect_midpoint.TUBE_ENDPOINTS),
        "incompatible_adjacent_pairs": [
            ["L0", "L1"],
            ["L1", "L2"],
            ["R0", "R1"],
            ["R1", "R2"],
        ],
        "boundary_scaffold_contacts_allowed": True,
    }

    outer_statement = outer_certificate["statement"]
    outer_interval = outer_statement["deformation_interval"]
    assert Fraction(outer_interval[0]) == 0
    assert Fraction(outer_interval[1]) >= TARGET_INCREMENT
    assert outer.CLAIMS == (
        "L0 hole implies p1 lost",
        "R2 hole implies p14 lost",
        "L0 hole excludes a closed co-hit square containing p1 and p2",
        "R2 hole excludes a closed co-hit square containing p13 and p14",
    )
    assert outer_statement == {
        "deformation_interval": ["0", str(outer.MAX_INCREMENT)],
        "hypotheses": (
            "F is a contained unit square, its interior avoids all 16 "
            "scaffold points, and F properly threads the named defect; "
            "every comparison square D is contained and interior-disjoint "
            "from F"
        ),
        "claims": list(outer.CLAIMS),
    }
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
    assert upper_middle_certificate["theorem_scope"] == upper_middle.THEOREM_SCOPE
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
    assert two_tube_statement["conclusions"] == [
        "L0 and R0 threaded implies p2 unused",
        "L2 and R2 threaded implies p13 unused",
    ]

    l2_t13_statement = l2_t13_certificate["statement"]
    assert l2_t13_statement == l2_t13.expected_statement()
    assert Fraction(l2_t13_statement["container_increment"]) == TARGET_INCREMENT
    assert Fraction(l2_t13_statement["channel_radius"]) == CHANNEL_RADIUS
    assert l2_t13_statement["channel"] == "closed T13=(p13,p14) channel"
    assert l2_t13_statement["conclusion"] == (
        "no contained packed unit square has p13 in its interior"
    )
    l2_t13_channel_audit = l2_t13_certificate["domain_audit"]["channel"]
    assert l2_t13_channel_audit["delta"] == str(TARGET_INCREMENT)
    assert l2_t13_channel_audit["channel_reduced_interval"] == [
        str(-CHANNEL_RADIUS),
        str(CHANNEL_RADIUS),
    ]
    assert l2_t13_certificate["domain"]["channel_reduced_interval"] == [
        l2_t13.R_RANGE.lo.hex(),
        l2_t13.R_RANGE.hi.hex(),
    ]
    assert l2_t13_certificate["domain"]["proof_parameters"] == {
        "channel_radius": str(CHANNEL_RADIUS),
        "delta": str(TARGET_INCREMENT),
        "reuse_policy": "exact equality required",
    }

    # Pin the exact finite theorem interface.  Each entry is connected above
    # to the local geometric package that proves it.
    assert escape_ledger.CLAUSES == {
        "L0": ((1,),),
        "L1": ((9, 12),),
        "L2": ((13, 14),),
        "R0": ((2, 1),),
        "R1": ((6, 3),),
        "R2": ((14,),),
    }
    assert escape_ledger.TOP_PACKAGES == {
        "T12": escape_ledger.TopChannelPackage(13, (12, 13), "L2"),
        "T13": escape_ledger.TopChannelPackage(14, (13, 14), "R2"),
    }
    assert escape_ledger.TOP_CHANNEL_CASES == (
        (),
        ("T12",),
        ("T13",),
        ("T12", "T13"),
    )
    assert escape_ledger.FINITE_INPUT_MANIFEST == {
        "same_side_incompatible_tube_pairs": (
            ("L0", "L1"),
            ("L1", "L2"),
            ("R0", "R1"),
            ("R1", "R2"),
        ),
        "outer_closed_doubleton_edges": {"L0": (1, 2), "R2": (13, 14)},
        "defect_midpoint_edges": defect_midpoint.TUBE_ENDPOINTS,
        "conditional_l1_t12_edge": (9, 13),
        "top_channel_edges": {"T12": (12, 13), "T13": (13, 14)},
        "top_channel_tube_exclusions": {"T12": "L2", "T13": "R2"},
        "unconditional_unused_triggers": (
            (("L0", "R0"), (), 2),
            (("L2", "R2"), (), 13),
        ),
        "conditional_l2_t13_unused_trigger": (("L2",), ("T13",), 13),
        "t12_endpoint_disjunction": {
            escape_ledger.T12_STANDARD: ((13,),),
            escape_ledger.T12_ESCAPE: ((12,), (10,)),
            escape_ledger.T12_DOUBLE: ((10,),),
            escape_ledger.T12_L1_EXCLUDED_TAIL: ((12,),),
        },
        "t12_escape_closed_cohit_edge": (10, 14),
        "conditional_l1_t12_double_lost_point": 8,
        "t12_tail_excluded_tube": "L1",
    }
    assert defect_midpoint.TUBE_ENDPOINTS == escape_ledger.TUBE_ENDPOINT_EDGES
    assert top_midpoint.CHANNEL_ENDPOINTS == {
        name: package.closed_cohit_edge
        for name, package in escape_ledger.TOP_PACKAGES.items()
    }
    assert top_midpoint.CLAIMS == (
        "at most one interior-disjoint empty square occupies each of T12 and T13",
        "T12 excludes a closed co-hit square containing p12 and p13",
        "T13 excludes a closed co-hit square containing p13 and p14",
    )
    assert tuple(boundary.CARRIER_EDGES) == tuple(carriers.boundary.CARRIER_EDGES)

    return (
        t13_certificate,
        endpoint_certificate,
        p10_certificate,
        tail_certificate,
        escape_midpoint_certificate,
        t12_l1_certificate,
        t12_l1_p8_certificate,
        adjacent_certificate,
        outer_certificate,
        channel_tube_certificate,
        upper_middle_certificate,
        disjunctive_certificate,
        two_tube_certificate,
        l2_t13_certificate,
    )


def audit_incidence_identity() -> None:
    """Replay the one-line combinatorial identity at the theorem boundary."""

    e, u, r = sp.symbols("E U R", integer=True, nonnegative=True)
    incidence_equation = sp.Eq((17 - e) + r, 16 - u)
    assert sp.solve(incidence_equation, e) == [u + r + 1]


def run_audit(*, replay_certificates: bool = True) -> BoundSummary:
    """Replay the complete dependency chain and return the certified bound."""

    audit_increment_alignment()
    certificates = audit_certificate_manifest_alignment()
    certificate_count = len(certificates)
    # The large tree payloads are loaded again one at a time by their replay
    # checkers; do not retain all fourteen decoded manifests during that pass.
    del certificates
    audit_incidence_identity()

    classification_summary = classification.run_audit()
    deformation_summary = deformation.run_deformation_audit()
    top_midpoint_summary = top_midpoint.run_audit()
    defect_midpoint_summary = defect_midpoint.run_audit()
    channel_tube.validate_exact_identities()
    channel_tube.validate_domain()
    carrier_summary = carriers.run_audit()
    ledger = escape_ledger.run_audit()

    assert deformation_summary.delta == TARGET_INCREMENT_Q
    assert deformation_summary.direct_deformed_nonedge_count == 81
    assert deformation_summary.direct_deformed_nonedge_minimum_pairs == (
        (0, 2),
        (5, 7),
        (8, 10),
        (13, 15),
    )
    assert deformation_summary.direct_deformed_nonedge_minimum_margin > 0
    assert classification_summary.face_count == 18
    assert classification_summary.defect_edge_count == 6
    assert classification_summary.unit_edge_count == 17
    assert top_midpoint_summary.midpoint_longitudinal_reserve > 0.0
    assert defect_midpoint_summary.maximum_increment >= TARGET_INCREMENT_Q
    assert defect_midpoint_summary.midpoint_reserve_lower > 0
    assert defect_midpoint_summary.deleted_edges == tuple(
        escape_ledger.TUBE_ENDPOINT_EDGES.values()
    )
    assert carrier_summary.mesh_type_count + carrier_summary.wall_type_count == 25
    assert carrier_summary.carrier_label_count == len(boundary.CARRIER_EDGES) == 23
    assert carrier_summary.conservative_carrier_set_count == 10_339
    assert carrier_summary.minimum_nonempty_endpoint_surplus == 1

    assert ledger.tube_case_count == 25
    assert ledger.carrier_set_count == 10_339
    assert ledger.top_channel_case_count == 4
    assert ledger.checked_row_count == 634_562
    assert ledger.branch_row_counts == EXPECTED_LEDGER_BRANCH_ROWS
    assert ledger.failure_count == 0
    assert ledger.minimum_reserve == 0
    assert ledger.failure_patterns == ()

    minimum_farkas_margin = float("nan")
    adjacent_axis_gap = float("nan")
    retained_outer_uniform_margin = float("nan")
    retained_outer_l0_margin = float("nan")
    retained_outer_doubleton_margin = float("nan")
    channel_tube_overlap_lower = float("nan")
    if replay_certificates:
        t13_summary = t13.replay_certificate()
        endpoint_summary = t12_endpoint.replay_certificate()
        p10_summary = t12_p10.replay_certificate()
        tail_summary = t12_tail.replay_certificate()
        escape_midpoint_summary = escape_midpoint.replay_certificate()
        t12_l1_summary = t12_l1.replay_certificate()
        t12_l1_p8_summary = t12_l1_p8.replay_certificate()
        adjacent_summary = adjacent.replay_certificate()
        outer_summary = outer.replay_certificate()
        channel_tube_summary = channel_tube.replay_certificate()
        upper_middle_summary = upper_middle.replay_certificate()
        disjunctive_summary = disjunctive.replay_certificate()
        two_tube_summary = two_tube.replay_certificate()
        l2_t13_summary = l2_t13.replay_certificate()
        farkas_margins = tuple(
            _minimum_margin(summary)
            for summary in (
                t13_summary,
                endpoint_summary,
                p10_summary,
                tail_summary,
                escape_midpoint_summary,
                t12_l1_summary,
                t12_l1_p8_summary,
                disjunctive_summary,
                two_tube_summary,
                l2_t13_summary,
            )
        )
        assert all(margin > 0.0 for margin in farkas_margins)
        minimum_farkas_margin = min(farkas_margins)
        adjacent_axis_gap = adjacent_summary.maximum_axis_gap
        retained_outer_uniform_margin = outer_summary.minimum_uniform_margin
        retained_outer_l0_margin = outer_summary.minimum_l0_margin
        retained_outer_doubleton_margin = outer_summary.minimum_doubleton_margin
        channel_tube_overlap_lower = channel_tube_summary.global_lower_bound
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
        tube_case_count=ledger.tube_case_count,
        carrier_type_count=(
            carrier_summary.mesh_type_count + carrier_summary.wall_type_count
        ),
        carrier_set_count=ledger.carrier_set_count,
        top_channel_case_count=ledger.top_channel_case_count,
        ledger_row_count=ledger.checked_row_count,
        ledger_branch_rows=ledger.branch_row_counts,
        final_failure_count=ledger.failure_count,
        final_minimum_reserve=ledger.minimum_reserve,
        certificate_count=certificate_count,
        minimum_farkas_margin=minimum_farkas_margin,
        channel_tube_overlap_lower=channel_tube_overlap_lower,
        adjacent_axis_gap_upper=adjacent_axis_gap,
        retained_outer_minimum_uniform_margin=retained_outer_uniform_margin,
        retained_outer_minimum_l0_margin=retained_outer_l0_margin,
        retained_outer_minimum_doubleton_margin=retained_outer_doubleton_margin,
        top_channel_midpoint_reserve=(
            top_midpoint_summary.midpoint_longitudinal_reserve
        ),
        defect_midpoint_reserve_lower=(
            defect_midpoint_summary.midpoint_reserve_lower
        ),
        carrier_minimum_endpoint_surplus=(
            carrier_summary.minimum_nonempty_endpoint_surplus
        ),
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--assembly-only",
        action="store_true",
        help="check theorem wiring without replaying the fourteen certificates",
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
        f"branch_rows={dict(summary.ledger_branch_rows)} "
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
