from __future__ import annotations

import sys
from fractions import Fraction
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_t12_cohit_counterexample as counterexample  # noqa: E402
import s17_green_top_channel_midpoint as midpoint  # noqa: E402


def test_unconditional_t12_p9_p13_cohit_deletion_has_a_robust_counterexample() -> None:
    summary = counterexample.run_audit()

    assert Fraction(0) < summary.root_lower < summary.root_upper
    assert summary.root_upper <= counterexample.base.CHANNEL_RADIUS
    assert (
        summary.root_upper - summary.root_lower
        <= counterexample.base.CHANNEL_RADIUS / 2**counterexample.ROOT_BISECTIONS
    )
    assert summary.root_reserve > 0.0
    assert summary.p9_minimum_face_reserve > 0.02
    assert summary.containment_minimum_reserve > 0.91


def test_every_top_channel_contains_its_gap_midpoint_with_large_reserve() -> None:
    assert midpoint.CHANNEL_ENDPOINTS == {
        "T12": (12, 13),
        "T13": (13, 14),
    }
    assert midpoint.CLAIMS == (
        "at most one interior-disjoint empty square occupies each of T12 and T13",
        "T12 excludes a closed co-hit square containing p12 and p13",
        "T13 excludes a closed co-hit square containing p13 and p14",
    )
    summary = midpoint.run_audit()

    assert summary.clearance_upper < 0.0085
    assert summary.chord_length_lower > 0.9915
    assert summary.midpoint_longitudinal_reserve > 0.4915
