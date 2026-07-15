from __future__ import annotations

import builtins
import hashlib
import json
import sys
from pathlib import Path

import pytest


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_t12_l1_cohit as conditional  # noqa: E402


EXPECTED_CERTIFICATE_SHA256 = (
    "8214ac7a7d4f4514c6b01144b19049924440d0158638d15327046e59ec775be3"
)
EXPECTED_TRANSCRIPT_SHA256 = (
    "042825585a6e8d8f609b4c38e91f8c005ee955bf3fcbccfb746d4fdde5cfddde"
)


def test_deformed_l1_central_chart_prerequisites_are_strict() -> None:
    assert 1.0 < conditional.DEFECT_LENGTH.lo
    assert conditional.DEFECT_LENGTH.hi < 2**0.5
    assert conditional.LONG_DIAGONAL.lo > conditional.DEFECT_LENGTH.hi
    assert conditional.NORMAL_VERTEX_OFFSET.hi < 0.5
    assert conditional.THREADED_FAR_OFFSET.hi < conditional.FAR_BRANCH_START.lo


def test_conditional_cohit_certificate_has_pinned_summary_and_replays() -> None:
    summary = conditional.replay_certificate()

    assert summary.branches == 64
    assert summary.leaves == 5336
    assert summary.visited_nodes == 10608
    assert summary.maximum_depth == 14
    assert summary.minimum_margin == float.fromhex("0x1.74d0dff8a3dffp-19")
    assert summary.transcript_sha256 == EXPECTED_TRANSCRIPT_SHA256
    assert summary.certificate_sha256 == EXPECTED_CERTIFICATE_SHA256
    assert (
        hashlib.sha256(conditional.DEFAULT_CERTIFICATE.read_bytes()).hexdigest()
        == EXPECTED_CERTIFICATE_SHA256
    )


def test_conditional_cohit_certificate_records_its_strong_relaxation() -> None:
    recorded = json.loads(conditional.DEFAULT_CERTIFICATE.read_text())

    assert recorded["statement"]["forbidden_closed_cohit"] == ["p9", "p13"]
    assert recorded["statement"]["conditional_on_tube"] == "L1=(p5,p9)"
    assert recorded["statement"]["container_increment"] == "1/2000000"
    assert recorded["domain"]["dropped_conditions"] == [
        "containment of D",
        "containment of F",
        "disjointness of Q and F",
        "all extra scaffold-point exclusions",
    ]


def test_conditional_cohit_normal_replay_never_imports_an_optimizer(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    original_import = builtins.__import__

    def guarded_import(name: str, *args: object, **kwargs: object) -> object:
        if name == "numpy" or name.startswith("scipy"):
            raise AssertionError(f"optimizer import during replay: {name}")
        return original_import(name, *args, **kwargs)

    monkeypatch.setattr(builtins, "__import__", guarded_import)
    assert conditional.replay_certificate().branches == 64


def test_conditional_cohit_replay_rejects_a_tampered_weight(
    tmp_path: Path,
) -> None:
    recorded = json.loads(conditional.DEFAULT_CERTIFICATE.read_text())
    node = recorded["branches"][0][4]
    while node[0] == "split":
        node = node[3]
    node[2][0][1] = "0x0.0p+0"
    tampered = tmp_path / "tampered-conditional-cohit.cert.json"
    tampered.write_text(conditional.render_certificate(recorded))

    with pytest.raises(AssertionError, match="invalid dyadic weight"):
        conditional.replay_certificate(tampered)
