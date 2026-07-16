from __future__ import annotations

import math
import sys
from fractions import Fraction
from pathlib import Path

import sympy as sp


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_deformed_bound as bound  # noqa: E402


def test_all_packages_are_aligned_to_the_exact_target() -> None:
    bound.audit_increment_alignment()
    certificates = bound.audit_certificate_manifest_alignment()

    assert len(certificates) == 10
    assert all(certificate["status"] == "certified" for certificate in certificates)
    assert bound.TARGET_INCREMENT == Fraction(481, 250_000)
    assert (
        sp.simplify(
            bound.TARGET_SIDE
            - (
                (40 * sp.sqrt(2) + 19) / 17
                + sp.Rational(481, 250_000)
            )
        )
        == 0
    )


def test_incidence_identity_is_the_exact_final_contradiction() -> None:
    bound.audit_incidence_identity()


def test_unconditional_assembly_closes_every_ledger_row() -> None:
    summary = bound.run_audit(replay_certificates=False)

    assert summary.increment == Fraction(481, 250_000)
    assert summary.classification_face_count == 18
    assert summary.classification_defect_count == 6
    assert summary.tube_case_count == 25
    assert summary.carrier_type_count == 25
    assert summary.carrier_set_count == 10_339
    assert summary.top_channel_case_count == 4
    assert summary.ledger_row_count == 366_084
    assert summary.baseline_failure_count == 291
    assert summary.final_failure_count == 0
    assert summary.final_minimum_reserve == 0
    assert summary.post_outer_failure_counts == (291, 123, 85, 0)
    assert summary.post_outer_failure_pattern_counts == (17, 10, 6, 0)
    assert summary.post_outer_minimum_reserves == (-2, -1, -1, 0)
    assert summary.certified_post_outer_lemma_count == 3
    assert summary.carrier_minimum_endpoint_surplus == 1
    assert math.isnan(summary.minimum_farkas_margin)
    assert math.isnan(summary.disjunctive_loss_margin)
    assert math.isnan(summary.two_tube_unused_margin)
    assert math.isnan(summary.t13_extra_loss_margin)
    assert math.isnan(summary.channel_tube_overlap_lower)
    assert math.isnan(summary.retained_outer_minimum_uniform_margin)
    assert math.isnan(summary.retained_outer_minimum_l0_margin)
    assert math.isnan(summary.retained_outer_minimum_doubleton_margin)
    assert float(sp.N(summary.target_side, 18)) > 4.44713238
