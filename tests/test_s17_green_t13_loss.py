import hashlib
import json
import sys
from pathlib import Path

import pytest


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_t13_loss as t13_loss  # noqa: E402


EXPECTED_CERTIFICATE_SHA256 = (
    "22430c0fae09b763a5009b34bd07e82e498958599a6dbf8ec5b7c3a3897de12b"
)
EXPECTED_TRANSCRIPT_SHA256 = (
    "a84daf362ec298443c653623b785019349054ad5a0359320c15529c3ac10067b"
)


def test_top_only_channel_domain_has_the_claimed_exact_slack_bounds() -> None:
    assert t13_loss.exact_float(t13_loss.ETA.lo) > 0
    assert t13_loss.exact_float(t13_loss.ETA.hi) < 4 * t13_loss.DELTA_EXACT
    assert t13_loss.exact_float(t13_loss.R_Q) ** 2 > (
        6 + 4 * t13_loss.exact_float(t13_loss.SQRT2.hi)
    ) * t13_loss.exact_float(t13_loss.ETA.hi)
    assert t13_loss.ETA.lo > 8.3109e-7
    assert t13_loss.ETA.hi < 8.3110e-7


def test_committed_certificate_has_pinned_summary_and_replays() -> None:
    path = t13_loss.DEFAULT_CERTIFICATE
    summary = t13_loss.replay_certificate(path)

    assert summary.branches == 128
    assert summary.leaves == 406
    assert summary.visited_nodes == 684
    assert summary.maximum_depth == 6
    assert summary.minimum_margin == float.fromhex("0x1.806248a2a247fp-14")
    assert summary.transcript_sha256 == EXPECTED_TRANSCRIPT_SHA256
    assert summary.certificate_sha256 == EXPECTED_CERTIFICATE_SHA256
    assert hashlib.sha256(path.read_bytes()).hexdigest() == EXPECTED_CERTIFICATE_SHA256


def test_certificate_records_the_local_loss_clause() -> None:
    recorded = json.loads(t13_loss.DEFAULT_CERTIFICATE.read_text())

    assert recorded["statement"] == {
        "channel": "T13=(p13,p14)",
        "container_increment": "1/2500000",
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
