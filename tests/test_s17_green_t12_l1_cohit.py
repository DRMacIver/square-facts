from __future__ import annotations

import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_t12_l1_cohit as compatibility  # noqa: E402
import s17_green_t12_l1_cohit_correlated_range as correlated_range  # noqa: E402


def test_historical_cohit_entry_point_delegates_to_range_checker() -> None:
    assert compatibility.KIND == correlated_range.KIND
    assert compatibility.DEFAULT_CERTIFICATE == correlated_range.DEFAULT_CERTIFICATE
    summary = compatibility.replay_certificate()

    assert summary.parameters == correlated_range.DEFAULT_PARAMETERS
    assert summary.branches == 64
