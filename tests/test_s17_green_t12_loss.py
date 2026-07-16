from __future__ import annotations

import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_t12_loss as compatibility  # noqa: E402
import s17_green_t12_loss_correlated as correlated  # noqa: E402


def test_historical_module_is_the_correlated_checker_compatibility_entrypoint() -> None:
    assert compatibility.KIND == correlated.KIND
    assert compatibility.DEFAULT_CERTIFICATE == correlated.DEFAULT_CERTIFICATE
    assert compatibility.generate_certificate is correlated.generate_certificate
    assert compatibility.replay_certificate is correlated.replay_certificate
    assert compatibility.DELTA_EXACT == correlated.DELTA_EXACT


def test_historical_module_replays_the_correlated_certificate() -> None:
    summary = compatibility.replay_certificate()

    assert summary.branches == 128
    assert summary.leaves == summary.accepted_leaves == 12_144
    assert summary.pruned_leaves == 1_200
    assert summary.minimum_margin > 0.0
