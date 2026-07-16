from __future__ import annotations

import builtins
import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path

import pytest


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_t13_loss_correlated as correlated  # noqa: E402
import s17_green_deformed_target as target  # noqa: E402


EXPECTED_CERTIFICATE_SHA256 = (
    "b81fc9f4a6e33ce4f867b56318ee4d249d5697b576375ce1f8e4de12e2c09441"
)
EXPECTED_TRANSCRIPT_SHA256 = (
    "fe512cefc0140d43dae9192276b6e73a5a7d4dc3029dfe7e3d8284bf514617b7"
)


def test_correlated_t13_certificate_has_pinned_summary_and_replays() -> None:
    summary = correlated.replay_certificate()

    assert correlated.DELTA_EXACT == target.TARGET_INCREMENT == Fraction(1, 1_000)
    assert correlated.CHANNEL_RADIUS_EXACT == target.CHANNEL_RADIUS == Fraction(4, 25)
    assert summary.branches == 128
    assert summary.accepted_leaves == 7_319
    assert summary.pruned_leaves == 752
    assert summary.binary_splits == 7_943
    assert summary.visited_nodes == 16_014
    assert summary.maximum_depth == 19
    assert summary.minimum_margin == float.fromhex("0x1.4533f5ebeb87fp-15")
    assert summary.transcript_sha256 == EXPECTED_TRANSCRIPT_SHA256
    assert summary.certificate_sha256 == EXPECTED_CERTIFICATE_SHA256
    assert (
        hashlib.sha256(correlated.DEFAULT_CERTIFICATE.read_bytes()).hexdigest()
        == EXPECTED_CERTIFICATE_SHA256
    )


def test_correlated_t13_certificate_records_exact_triangle_elimination() -> None:
    recorded = json.loads(correlated.DEFAULT_CERTIFICATE.read_text())

    assert recorded["statement"] == {
        "channel": "T13=(p13,p14)",
        "container_increment": "1/1000",
        "forced_lost_point": "p14",
        "local_conclusion": "p14-owner contains p11 or p15",
        "method": "exact channel triangle eliminated before owner Farkas LP",
    }
    assert recorded["domain"]["channel_elimination"] == (
        "h*max(0,cy+abs(cz)/kappa)"
    )
    assert recorded["identities"]["global_channel_frame"] == (
        "q_e=(C,-S), q_f=(S,C)"
    )
    assert recorded["domain_audit"]["angle_bound_reserve"] > 0.0


def test_t13_boundary_straddling_box_samples_the_feasible_side() -> None:
    boundary_box = correlated.Interval(-0.121, -0.118)
    assert correlated.channel_terms(
        correlated.exact(correlated.midpoint(boundary_box))
    ).remaining.hi < 0.0

    sample = correlated.feasible_channel_sample(boundary_box)

    assert sample == boundary_box.hi
    assert correlated.channel_terms(correlated.exact(sample)).remaining.hi >= 0.0


def test_correlated_t13_normal_replay_never_imports_an_optimizer(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    original_import = builtins.__import__

    def guarded_import(name: str, *args: object, **kwargs: object) -> object:
        if name == "numpy" or name.startswith("scipy"):
            raise AssertionError(f"optimizer import during replay: {name}")
        return original_import(name, *args, **kwargs)

    monkeypatch.setattr(builtins, "__import__", guarded_import)
    assert correlated.replay_certificate().branches == 128


def test_correlated_t13_replay_rejects_a_tampered_weight(tmp_path: Path) -> None:
    recorded = json.loads(correlated.DEFAULT_CERTIFICATE.read_text())

    def first_leaf(node: list[object]) -> list[object] | None:
        if node[0] == "leaf":
            return node
        if node[0] == "prune":
            return None
        return first_leaf(node[3]) or first_leaf(node[4])  # type: ignore[arg-type]

    leaf = first_leaf(recorded["branches"][0][4])
    assert leaf is not None
    leaf[2][0][1] = "0x0.0p+0"  # type: ignore[index]
    tampered = tmp_path / "tampered-t13-correlated.cert.json"
    tampered.write_text(correlated.render_certificate(recorded))

    with pytest.raises(AssertionError, match="invalid dyadic Farkas weight"):
        correlated.replay_certificate(tampered)
