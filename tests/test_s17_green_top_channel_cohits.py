from __future__ import annotations

import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_t12_cohit_counterexample as counterexample  # noqa: E402
import s17_green_top_channel_midpoint as midpoint  # noqa: E402


def test_unconditional_t12_p9_p13_cohit_deletion_has_a_robust_counterexample() -> None:
    summary = counterexample.run_audit()

    assert summary.root_reserve > 1.25e-9
    assert summary.p9_minimum_face_reserve > 0.0218
    assert summary.containment_minimum_reserve > 0.91


def test_every_top_channel_contains_its_gap_midpoint_with_large_reserve() -> None:
    summary = midpoint.run_audit()

    assert summary.clearance_upper < 4.16e-10
    assert summary.chord_length_lower > 0.9999999995
    assert summary.midpoint_longitudinal_reserve > 0.4999999995
