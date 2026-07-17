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

import s17_green_r1_p6p11_cohit_correlated as r1  # noqa: E402


EXPECTED_CERTIFICATE_SHA256 = (
    "7a0446d7d7dd8f83a2ab6336ed4b9a0c1cec851fe70056bbd32c51438ddb5ff5"
)
EXPECTED_TRANSCRIPT_SHA256 = (
    "78131a34e9634455594ce9b6ef48ccfa69cb859256680dce724502077bcab430"
)


def test_statement_and_independent_premises_are_pinned() -> None:
    statement = r1.expected_statement()
    assert r1.DELTA == Fraction(3, 500)
    assert statement == {
        "delta": "3/500",
        "relative_points": {
            "p5": "A=(-1,0)",
            "p6": "0",
            "p10": "C=(U-1,T)",
            "p11": "D=(U,T)",
        },
        "hypotheses": [
            "F is a unit square threaded by segment p6--p10",
            "p5 is not in the interior of F",
            "O is a unit square whose interior contains p6 and p11",
        ],
        "conclusion": "F and O do not have disjoint interiors",
        "packing_consequence": (
            "a selected empty R1 square deletes co-hit edge (p6,p11)"
        ),
        "deliberately_unused": [
            "top-channel geometry",
            "container walls",
            "all scaffold point exclusions except p5",
        ],
        "relative_sine_domain": [
            "-0x1.e55e8c910ca5dp-4", "0x1.e55e8c910ca5dp-4"
        ],
    }


def test_perpendicular_identity_and_v_sign_partition_are_exhaustive() -> None:
    audit = r1.validate_identities()
    assert audit["unit_relation"] == "U^2+T^2=1"
    assert audit["perpendicular_identity"] == "(A-C/2).C=0"
    assert audit["clockwise_sign_identity"] == (
        "(A-C/2).clockwise(C)=-T<0"
    )
    assert audit["normal_escape_sign"] == (
        "(A-C/2).n has sign -v: normal+ uses v<=0; "
        "normal- uses v>=0"
    )
    assert audit["side_escape_sign"] == (
        "(A-C/2).s<0 on the full v-domain"
    )
    assert audit["sat_signs"] == {
        "normal": 1, "side": -1, "oe": -1, "of": 1
    }
    assert float.fromhex(
        audit["thread_axis_x_signs"]["normal_x"][1]
    ) < 0.0
    assert float.fromhex(
        audit["thread_axis_x_signs"]["side_x"][0]
    ) > 0.0
    assert float.fromhex(
        audit["translation_absolute_upper_bounds"]["x"][1]
    ) < 1.0
    assert float.fromhex(
        audit["translation_absolute_upper_bounds"]["y"][1]
    ) < 1.0
    assert audit["branch_count"] == 12
    assert audit["branch_manifest"] == [
        [escape, axis]
        for escape in ("normal+", "normal-", "side-")
        for axis in ("normal", "side", "oe", "of")
    ]

    positive = r1.root_for(("normal+", "normal")).v
    negative = r1.root_for(("normal-", "normal")).v
    side = r1.root_for(("side-", "normal")).v
    assert positive.lo == side.lo and positive.hi == 0.0
    assert negative.lo == 0.0 and negative.hi == side.hi
    assert positive.hi == negative.lo

    for branch in r1.BRANCHES:
        rows = r1.rows_for(r1.root_for(branch), branch)
        assert rows is not None and len(rows) == 16


def test_p5_avoidance_is_a_genuinely_used_premise() -> None:
    witness = r1.sensitivity_witness()
    assert witness["dropped_premise"] == "F avoids p5"
    assert float.fromhex(witness["minimum_thread_margin"]) > 0.0016
    assert float.fromhex(witness["minimum_owner_margin"]) > 0.0016
    assert float.fromhex(witness["separation_margin"]) > 0.0016
    assert float.fromhex(witness["minimum_p5_interior_depth"]) > 0.12
    assert witness["conclusion"] == (
        "all retained two-square premises are strict, but p5 lies strictly "
        "inside F"
    )


def test_sparse_replay_rejects_duplicate_and_noncanonical_weights() -> None:
    row = ((r1.ZERO,) * r1.NVAR, -r1.ONE)
    weight = (0.5).hex()
    with pytest.raises(AssertionError):
        r1.replay_weights([row], [[0, weight], [0, weight]])
    with pytest.raises(AssertionError):
        r1.replay_weights([row], [[0, "0x1.00000000000000p-1"]])


def test_complete_certificate_replays_without_an_optimizer(monkeypatch) -> None:
    original_import = builtins.__import__

    def guarded_import(name: str, *args: object, **kwargs: object) -> object:
        if name == "numpy" or name.startswith("scipy"):
            raise AssertionError(f"optimizer import during replay: {name}")
        return original_import(name, *args, **kwargs)

    monkeypatch.setattr(builtins, "__import__", guarded_import)
    summary = r1.replay_certificate()
    assert summary == {
        "roots": 12,
        "nodes": 5906,
        "leaves": 2959,
        "prunes": 0,
        "splits": 2947,
        "maximum_depth": 13,
        "minimum_margin": float.fromhex("0x1.5b72811d057ffp-18"),
        "sha256": EXPECTED_CERTIFICATE_SHA256,
    }
    certificate = json.loads(
        r1.DEFAULT_CERTIFICATE.read_text(encoding="utf-8")
    )
    assert certificate["kind"] == r1.KIND
    assert certificate["status"] == "certified"
    assert certificate["transcript_sha256"] == EXPECTED_TRANSCRIPT_SHA256
    assert hashlib.sha256(
        r1.DEFAULT_CERTIFICATE.read_bytes()
    ).hexdigest() == EXPECTED_CERTIFICATE_SHA256
