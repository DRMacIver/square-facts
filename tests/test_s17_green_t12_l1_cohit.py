from __future__ import annotations

import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_t12_l1_cohit as compatibility  # noqa: E402
import s17_green_t12_l1_cohit_correlated as correlated  # noqa: E402


def test_historical_cohit_entry_point_delegates_to_exact_checker() -> None:
    assert compatibility.KIND == correlated.KIND
    assert compatibility.DEFAULT_CERTIFICATE == correlated.DEFAULT_CERTIFICATE
    assert compatibility.replay_certificate().branches == 64
