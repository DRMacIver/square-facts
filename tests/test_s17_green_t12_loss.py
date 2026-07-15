from __future__ import annotations

import builtins
import hashlib
import json
import sys
from pathlib import Path

import pytest


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_t12_loss as t12_loss  # noqa: E402


EXPECTED_CERTIFICATE_SHA256 = (
    "00682e6a112430620d1d9e1be33c5f2ddcc44b2c70a270c86e516a7d57ae2c3c"
)
EXPECTED_TRANSCRIPT_SHA256 = (
    "129e98fea7425714abcbe0dcd10d78dd5cdba43b2fb63448a24977516027febd"
)


def test_t12_loss_certificate_has_pinned_summary_and_replays() -> None:
    summary = t12_loss.replay_certificate()

    assert summary.branches == 128
    assert summary.leaves == 521
    assert summary.visited_nodes == 914
    assert summary.maximum_depth == 7
    assert summary.minimum_margin == float.fromhex("0x1.25a736bd9635fp-12")
    assert summary.transcript_sha256 == EXPECTED_TRANSCRIPT_SHA256
    assert summary.certificate_sha256 == EXPECTED_CERTIFICATE_SHA256
    assert (
        hashlib.sha256(t12_loss.DEFAULT_CERTIFICATE.read_bytes()).hexdigest()
        == EXPECTED_CERTIFICATE_SHA256
    )


def test_t12_loss_certificate_records_the_geometric_alternative() -> None:
    recorded = json.loads(t12_loss.DEFAULT_CERTIFICATE.read_text())

    assert recorded["statement"] == {
        "channel": "T12=(p12,p13)",
        "container_increment": "1/10000000000",
        "forced_lost_point": "p13",
        "local_conclusion": "p13-owner contains p10 or p14",
        "scaffold": "top-only deformation w=(u0-t0)+delta",
    }


def test_t12_loss_normal_replay_never_imports_an_optimizer(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    original_import = builtins.__import__

    def guarded_import(name: str, *args: object, **kwargs: object) -> object:
        if name == "numpy" or name.startswith("scipy"):
            raise AssertionError(f"optimizer import during replay: {name}")
        return original_import(name, *args, **kwargs)

    monkeypatch.setattr(builtins, "__import__", guarded_import)
    assert t12_loss.replay_certificate().branches == 128


def test_t12_loss_replay_rejects_a_tampered_weight(tmp_path: Path) -> None:
    recorded = json.loads(t12_loss.DEFAULT_CERTIFICATE.read_text())
    node = recorded["branches"][0][4]
    while node[0] == "split":
        node = node[2]
    node[2][0][1] = "0x0.0p+0"
    tampered = tmp_path / "tampered-t12-loss.cert.json"
    tampered.write_text(t12_loss.render_certificate(recorded))

    with pytest.raises(AssertionError, match="invalid dyadic Farkas weight"):
        t12_loss.replay_certificate(tampered)
