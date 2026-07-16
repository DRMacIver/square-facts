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

    assert len(certificates) == 7
    assert all(certificate["status"] == "certified" for certificate in certificates)
    assert bound.TARGET_INCREMENT == Fraction(712_759_441, 500_000_000_000)
    assert sp.simplify(
        bound.TARGET_SIDE
        - (
            (40 * sp.sqrt(2) + 19) / 17
            + sp.Rational(712_759_441, 500_000_000_000)
        )
    ) == 0


def test_incidence_identity_is_the_exact_final_contradiction() -> None:
    bound.audit_incidence_identity()


def test_unconditional_assembly_closes_every_ledger_row() -> None:
    summary = bound.run_audit(replay_certificates=False)

    assert summary.increment == Fraction(712_759_441, 500_000_000_000)
    assert summary.classification_face_count == 18
    assert summary.classification_defect_count == 6
    assert summary.tube_case_count == 25
    assert summary.carrier_type_count == 25
    assert summary.carrier_set_count == 10_339
    assert summary.top_channel_case_count == 4
    assert summary.ledger_row_count == 366_084
    assert summary.baseline_failure_count == 69
    assert summary.final_failure_count == 0
    assert summary.final_minimum_reserve == 0
    assert summary.sensitivity_witness_count == 15
    assert summary.carrier_minimum_endpoint_surplus == 1
    assert math.isnan(summary.minimum_farkas_margin)
    assert math.isnan(summary.channel_tube_overlap_lower)
    assert math.isnan(summary.outer_minimum_projection_margin)
    assert math.isnan(summary.outer_boundary_scalar_margin)
    assert math.isnan(summary.outer_minimum_exact_margin)
    assert float(sp.N(summary.target_side, 18)) > 4.44663390
