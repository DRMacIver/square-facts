from __future__ import annotations

import sys
from fractions import Fraction
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_deformed_top_conditional_ledger as conditional  # noqa: E402


def test_exact_deformation_audit() -> None:
    summary = conditional.run_deformation_audit()

    assert conditional.DELTA == Fraction(19, 5_000)
    assert conditional.CHANNEL_RADIUS == Fraction(47, 200)
    assert summary.delta == conditional.DELTA
    assert summary.t == conditional.T_DELTA
    assert summary.u == conditional.U_DELTA
    assert summary.epsilon == conditional.EPSILON
    assert summary.top_slack == conditional.TOP_SLACK
    assert summary.cohit_nonedge_margin == Fraction(1, 5)
    assert summary.squared_distance_perturbation_bound == 24 * conditional.DELTA
    assert summary.direct_deformed_nonedge_count == 81
    assert 0.23429 < float(summary.channel_r_bound) < 0.23430
    assert summary.channel_r_bound < conditional.CHANNEL_RADIUS
    assert summary.channel_angular_cost_reserve > 0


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
