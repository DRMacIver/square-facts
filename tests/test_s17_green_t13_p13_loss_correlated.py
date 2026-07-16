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

import s17_green_t13_p13_loss_correlated as p13_loss  # noqa: E402


EXPECTED_CERTIFICATE_SHA256 = (
    "77bc22bacb270db78328622a25547f2d8656eb59577c762a5cc3cb3b8f76a25e"
)
EXPECTED_TRANSCRIPT_SHA256 = (
    "e049ff359ae0d01dfd8c3bbc890bc252de37436fc68a93aa8cf40c0e7e74d4f8"
)


def test_fixed_target_radius_and_exact_chart_are_pinned() -> None:
    audit = p13_loss.validate_domain()
    identities = p13_loss.exact_identities()

    assert p13_loss.DELTA_EXACT == Fraction(481, 250_000)
    assert p13_loss.CHANNEL_RADIUS_EXACT == Fraction(27, 125)
    assert p13_loss.exact_float(p13_loss.DELTA_I.lo) <= Fraction(481, 250_000)
    assert Fraction(481, 250_000) <= p13_loss.exact_float(p13_loss.DELTA_I.hi)
    assert p13_loss.exact_float(p13_loss.R_RANGE.lo) <= Fraction(-27, 125)
    assert Fraction(27, 125) <= p13_loss.exact_float(p13_loss.R_RANGE.hi)
    assert audit == {
        "delta": "481/250000",
        "channel_reduced_interval": ["-27/125", "27/125"],
        "owner_reduced_interval": ["-1", "1"],
        "eta_interval": [
            "0x1.0620ed5a053ffp-8",
            "0x1.0620ed5a0d801p-8",
        ],
        "angle_bound_reserve": 3.131833215545739e-05,
        "kappa_lower": 0.476672,
    }
    assert identities["p13_neighbours"] == (
        "p9-p13=(-(1-u),-t), p12-p13=(-1,0)"
    )
    assert identities["p13_channel_vector"] == "p13-cQ=(-qx,-d)"


def test_certificate_states_the_new_local_loss_lemma() -> None:
    recorded = json.loads(p13_loss.DEFAULT_CERTIFICATE.read_text())

    assert recorded["kind"] == p13_loss.KIND
    assert recorded["status"] == "certified"
    assert recorded["statement"] == {
        "channel": "T13=(p13,p14)",
        "container_increment": "481/250000",
        "forced_lost_point": "p13",
        "local_conclusion": "p13-owner contains p9 or p12",
        "method": "exact channel triangle eliminated before owner Farkas LP",
    }
    assert recorded["domain"]["closed_relaxation"] == (
        "p13 may lie on owner boundary"
    )
    assert recorded["domain"]["excluded_neighbours"] == ["p9", "p12"]
    assert recorded["domain"]["channel_elimination"] == (
        "h*max(0,cy+abs(cz)/kappa)"
    )


def test_certificate_replays_and_regenerates_byte_for_byte() -> None:
    path = p13_loss.DEFAULT_CERTIFICATE
    recorded_text = path.read_text(encoding="utf-8")
    summary = p13_loss.replay_certificate(path)

    assert summary.branches == 128
    assert summary.accepted_leaves == 110_048
    assert summary.pruned_leaves == 1_367
    assert summary.binary_splits == 111_287
    assert summary.visited_nodes == 222_702
    assert summary.maximum_depth == 48
    assert summary.minimum_margin == float.fromhex("0x1.0cefe77c31fffp-38")
    assert summary.transcript_sha256 == EXPECTED_TRANSCRIPT_SHA256
    assert summary.certificate_sha256 == EXPECTED_CERTIFICATE_SHA256
    assert hashlib.sha256(path.read_bytes()).hexdigest() == (
        EXPECTED_CERTIFICATE_SHA256
    )

    regenerated = p13_loss.render_certificate(p13_loss.generate_certificate())
    assert regenerated == recorded_text


def test_normal_replay_never_imports_an_optimizer(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    original_import = builtins.__import__

    def guarded_import(name: str, *args: object, **kwargs: object) -> object:
        if name == "numpy" or name.startswith("scipy"):
            raise AssertionError(f"optimizer import during replay: {name}")
        return original_import(name, *args, **kwargs)

    monkeypatch.setattr(builtins, "__import__", guarded_import)
    assert p13_loss.replay_certificate().branches == 128


def _first_leaf(node: list[object]) -> list[object] | None:
    if node[0] == "leaf":
        return node
    if node[0] == "prune":
        return None
    return _first_leaf(node[3]) or _first_leaf(node[4])  # type: ignore[arg-type]


def test_replay_rejects_a_tampered_weight(tmp_path: Path) -> None:
    recorded = json.loads(p13_loss.DEFAULT_CERTIFICATE.read_text())
    leaf = _first_leaf(recorded["branches"][0][4])
    assert leaf is not None
    leaf[2][0][1] = "0x0.0p+0"  # type: ignore[index]
    tampered = tmp_path / "tampered-t13-p13-loss.cert.json"
    tampered.write_text(p13_loss.render_certificate(recorded))

    with pytest.raises(AssertionError, match="invalid dyadic Farkas weight"):
        p13_loss.replay_certificate(tampered)


def test_command_line_replay_reports_the_new_lemma(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    monkeypatch.setattr(sys, "argv", ["s17_green_t13_p13_loss_correlated.py"])
    p13_loss.main()
    output = capsys.readouterr().out

    assert output.startswith("correlated Green T13 p13-loss certificate: PASS ")
    assert "delta=481/250000 radius=27/125" in output
    assert "leaves=110048" in output
    assert EXPECTED_CERTIFICATE_SHA256 in output
