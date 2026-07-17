from __future__ import annotations

import math
import sys
from fractions import Fraction
from pathlib import Path

import pytest
import sympy as sp


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_deformed_bound as bound  # noqa: E402


def test_all_packages_are_aligned_to_the_exact_target() -> None:
    bound.audit_increment_alignment()
    certificates = bound.audit_certificate_manifest_alignment()

    assert len(certificates) == 14
    assert all(certificate["status"] == "certified" for certificate in certificates)
    assert bound.TARGET_INCREMENT == Fraction(9, 2000)
    assert bound.CHANNEL_RADIUS == Fraction(32, 125)
    assert bound.t12_endpoint.RADIUS == Fraction(32, 125)
    assert bound.l2_t13.DELTA_EXACT == bound.TARGET_INCREMENT
    assert bound.l2_t13.CHANNEL_RADIUS_EXACT == bound.CHANNEL_RADIUS
    assert (
        sp.simplify(
            bound.TARGET_SIDE
            - ((40 * sp.sqrt(2) + 19) / 17 + sp.Rational(9, 2000))
        )
        == 0
    )


def test_l2_t13_certificate_is_pinned_to_the_exact_theorem_target() -> None:
    certificates = bound.audit_certificate_manifest_alignment()
    certificate = certificates[-1]

    assert bound.l2_t13.KIND == "s17_green_l2_t13_p13_unused_full_farkas_v3"
    assert certificate["kind"] == bound.l2_t13.KIND
    assert certificate["statement"]["container_increment"] == "9/2000"
    assert certificate["statement"]["channel_radius"] == "32/125"
    assert certificate["domain_audit"]["channel"]["delta"] == "9/2000"
    assert certificate["domain_audit"]["channel"][
        "channel_reduced_interval"
    ] == ["-32/125", "32/125"]
    assert certificate["domain"]["proof_parameters"] == {
        "channel_radius": "32/125",
        "delta": "9/2000",
        "reuse_policy": "exact equality required",
    }
    assert bound.l2_t13.require_exact_parameters(
        bound.TARGET_INCREMENT, bound.CHANNEL_RADIUS
    ) == bound.l2_t13.PROOF_PARAMETERS
    with pytest.raises(AssertionError, match="do not equal"):
        bound.l2_t13.require_exact_parameters(Fraction(1, 200), Fraction(7, 20))


def test_escape_handoffs_match_the_exact_finite_manifest() -> None:
    certificates = bound.audit_certificate_manifest_alignment()
    tail_certificate = certificates[3]

    assert bound.t12_p10.HANDOFF_A_EXACT == (
        Fraction(-32, 125),
        Fraction(-17, 100),
    )
    assert bound.t12_p10.OWNER_A_EXACT == (
        Fraction(-32, 125),
        Fraction(-867, 5000),
    )
    assert bound.t12_p10.R_UPPER == Fraction(32, 125)
    assert tail_certificate["kind"] == bound.t12_tail.KIND
    assert tail_certificate["statement"]["channel_reduced_interval"] == [
        "1/5",
        "32/125",
    ]
    assert tail_certificate["statement"]["conclusion"] == "L1_excluded"
    assert tail_certificate["statement"]["exhaustive_cover"] == {
        "Q--D_choices": 2,
        "D--S_choices": 8,
        "p5_escape_faces": 4,
        "p9_escape_faces": 4,
        "F--S_choices": 8,
        "original_cells": 2_048,
        "generic_roots": 2_027,
        "p6_refined_cells": 21,
        "p6_refined_roots": 84,
        "total_roots": 2_111,
    }
    assert bound.escape_ledger.FINITE_INPUT_MANIFEST[
        "t12_endpoint_disjunction"
    ] == {
        "p13_lost": ((13,),),
        "p13_singleton_escape": ((12,), (10,)),
        "p12_p13_double_singleton_escape": ((10,),),
        "p13_p10_double_singleton_l1_excluded_tail": ((12,),),
    }
    assert bound.escape_ledger.FINITE_INPUT_MANIFEST[
        "t12_escape_closed_cohit_edge"
    ] == (10, 14)
    assert bound.escape_ledger.FINITE_INPUT_MANIFEST[
        "conditional_l1_t12_double_lost_point"
    ] == 8
    assert bound.escape_ledger.FINITE_INPUT_MANIFEST[
        "t12_tail_excluded_tube"
    ] == "L1"
    assert bound.t12_l1_p8.R_WINDOW_EXACT == (
        Fraction(73, 500),
        Fraction(39, 200),
    )
    assert bound.defect_midpoint.TUBE_ENDPOINTS == {
        "L0": (1, 5),
        "L1": (5, 9),
        "L2": (9, 13),
        "R0": (2, 6),
        "R1": (6, 10),
        "R2": (10, 14),
    }


def test_incidence_identity_is_the_exact_final_contradiction() -> None:
    bound.audit_incidence_identity()


def test_unconditional_assembly_closes_every_escape_ledger_row() -> None:
    summary = bound.run_audit(replay_certificates=False)

    assert summary.increment == Fraction(9, 2000)
    assert summary.classification_face_count == 18
    assert summary.classification_defect_count == 6
    assert summary.tube_case_count == 25
    assert summary.carrier_type_count == 25
    assert summary.carrier_set_count == 10_339
    assert summary.top_channel_case_count == 4
    assert summary.ledger_row_count == 634_562
    assert summary.ledger_branch_rows == (
        ("none", 263_483),
        ("p12_p13_double_singleton_escape", 102_601),
        ("p13_lost", 102_601),
        ("p13_p10_double_singleton_l1_excluded_tail", 63_276),
        ("p13_singleton_escape", 102_601),
    )
    assert summary.final_failure_count == 0
    assert summary.final_minimum_reserve == 0
    assert summary.certificate_count == 14
    assert summary.carrier_minimum_endpoint_surplus == 1
    assert summary.top_channel_midpoint_reserve > 0.0
    assert summary.defect_midpoint_reserve_lower == sp.Rational(49, 100)
    assert math.isnan(summary.minimum_farkas_margin)
    assert math.isnan(summary.channel_tube_overlap_lower)
    assert math.isnan(summary.adjacent_axis_gap_upper)
    assert math.isnan(summary.retained_outer_minimum_uniform_margin)
    assert math.isnan(summary.retained_outer_minimum_l0_margin)
    assert math.isnan(summary.retained_outer_minimum_doubleton_margin)
    assert float(sp.N(summary.target_side, 18)) > 4.44970838
