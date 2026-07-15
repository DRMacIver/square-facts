import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path

import pytest


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_t13_loss as t13_loss  # noqa: E402


EXPECTED_CERTIFICATE_SHA256 = (
    "dc45919eeabd02ff20cb0126687d7e94d6b786afc0bb787b0d8491a18d721041"
)
EXPECTED_TRANSCRIPT_SHA256 = (
    "91cc683b9e08e60338986a04de0558d570a0835b41466d4a57c6e19224f9688a"
)


def test_top_only_channel_domain_has_the_claimed_exact_slack_bounds() -> None:
    assert t13_loss.exact_float(t13_loss.ETA.lo) > 0
    assert t13_loss.exact_float(t13_loss.ETA.hi) < Fraction(
        4, 10_000_000_000
    )
    assert t13_loss.exact_float(t13_loss.R_Q) ** 2 > (
        6 + 4 * t13_loss.exact_float(t13_loss.SQRT2.hi)
    ) * t13_loss.exact_float(t13_loss.ETA.hi)
    assert t13_loss.ETA.lo > 2.0775e-10
    assert t13_loss.ETA.hi < 2.0780e-10


def test_committed_certificate_has_pinned_summary_and_replays() -> None:
    path = t13_loss.DEFAULT_CERTIFICATE
    summary = t13_loss.replay_certificate(path)

    assert summary.branches == 128
    assert summary.leaves == 404
    assert summary.visited_nodes == 680
    assert summary.maximum_depth == 6
    assert summary.minimum_margin == float.fromhex("0x1.289746a68b87ep-9")
    assert summary.transcript_sha256 == EXPECTED_TRANSCRIPT_SHA256
    assert summary.certificate_sha256 == EXPECTED_CERTIFICATE_SHA256
    assert hashlib.sha256(path.read_bytes()).hexdigest() == EXPECTED_CERTIFICATE_SHA256


def test_certificate_records_the_local_loss_clause() -> None:
    recorded = json.loads(t13_loss.DEFAULT_CERTIFICATE.read_text())

    assert recorded["statement"] == {
        "channel": "T13=(p13,p14)",
        "container_increment": "1/10000000000",
        "forced_lost_point": "p14",
        "local_conclusion": "p14-owner contains p11 or p15",
        "scaffold": "top-only deformation w=(u0-t0)+delta",
    }


def test_replay_rejects_a_tampered_farkas_weight(tmp_path: Path) -> None:
    recorded = json.loads(t13_loss.DEFAULT_CERTIFICATE.read_text())
    recorded["branches"][0][4][0][4][0][1] = "0x0.0p+0"
    tampered = tmp_path / "tampered-t13.cert.json"
    tampered.write_text(t13_loss.render_certificate(recorded))

    with pytest.raises(AssertionError, match="invalid dyadic Farkas weight"):
        t13_loss.replay_certificate(tampered)
