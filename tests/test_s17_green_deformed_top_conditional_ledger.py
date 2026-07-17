from __future__ import annotations

import sys
from fractions import Fraction
from pathlib import Path

import sympy as sp


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_deformed_classification as classification  # noqa: E402
import s17_green_deformed_top_conditional_ledger as conditional  # noqa: E402


def test_exact_deformation_audit() -> None:
    summary = conditional.run_deformation_audit()

    assert conditional.DELTA == Fraction(9, 2000)
    assert conditional.CHANNEL_RADIUS == Fraction(32, 125)
    assert summary.delta == conditional.DELTA
    assert summary.t == conditional.T_DELTA
    assert summary.u == conditional.U_DELTA
    assert summary.epsilon == conditional.EPSILON
    assert summary.top_slack == conditional.TOP_SLACK
    assert summary.cohit_nonedge_margin == Fraction(1, 5)
    assert summary.squared_distance_perturbation_bound == 24 * conditional.DELTA
    assert summary.direct_deformed_nonedge_count == 81
    assert summary.direct_deformed_nonedge_minimum_pairs == (
        (0, 2),
        (5, 7),
        (8, 10),
        (13, 15),
    )
    assert 0.22582 < float(summary.direct_deformed_nonedge_minimum_margin) < 0.22584
    assert 0.25540 < float(summary.channel_r_bound) < 0.25541
    assert summary.channel_r_bound < conditional.CHANNEL_RADIUS
    assert summary.channel_angular_cost_reserve > 0
    assert summary.channel_clearance_upper == 2 * conditional.TOP_SLACK
    assert summary.top_row_depth < 1
    assert summary.side_wall_reach_reserve > 0
    classification_summary = classification.run_audit()
    assert sp.simplify(
        summary.top_row_depth - classification_summary.top_row_depth
    ) == 0
    assert sp.simplify(
        summary.side_wall_reach_reserve
        - classification_summary.side_wall_reach_reserve
    ) == 0


def test_direct_nonedge_audit_outlives_coarse_24_delta_bound() -> None:
    audit = conditional.audit_deformed_cohit_nonedges(Fraction(1, 100))
    expected_minimum_margin = (
        -2
        + (
            600 * sp.sqrt(2)
            + 1917
            + sp.sqrt(5_780_000 - (1483 - 600 * sp.sqrt(2)) ** 2)
        )
        ** 2
        / 11_560_000
    )

    assert audit.delta == sp.Rational(1, 100)
    assert audit.nonedge_count == 81
    assert audit.minimum_pairs == ((0, 2), (5, 7), (8, 10), (13, 15))
    assert sp.simplify(audit.minimum_margin - expected_minimum_margin) == 0
    assert 0.23630 < float(audit.minimum_margin) < 0.23632
    assert audit.minimum_margin > 0
    assert audit.coarse_perturbation_bound == sp.Rational(6, 25)
    assert audit.coarse_reserve == -sp.Rational(1, 25)


def test_conditional_top_channel_ledger() -> None:
    summary = conditional.run_conditional_ledger_audit()

    assert summary.tube_case_count == 25
    assert summary.carrier_set_count == 10_339
    assert summary.top_channel_case_count == 4
    assert summary.permits_both_top_channels
    assert summary.uses_l1_t12_triple_exclusion
    assert summary.checked_row_count == 366_084
    assert summary.failure_count == 0
    assert summary.minimum_reserve == 0


def test_pairwise_packages_alone_leave_exactly_69_deficits() -> None:
    summary = conditional.run_conditional_ledger_audit(False)

    assert not summary.uses_l1_t12_triple_exclusion
    assert summary.checked_row_count == 366_084
    assert summary.failure_count == 69
    assert summary.minimum_reserve == -1


def test_every_retained_component_has_a_deficient_witness() -> None:
    witnesses = conditional.run_sensitivity_audit()

    assert len(witnesses) == 15
    assert len({witness.component for witness in witnesses}) == 15
    assert all(witness.reserve_without_component == -1 for witness in witnesses)
