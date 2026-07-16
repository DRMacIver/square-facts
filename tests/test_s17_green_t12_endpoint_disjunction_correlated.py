from __future__ import annotations

import builtins
import hashlib
import json
import sys
import types
from fractions import Fraction
from pathlib import Path

import pytest


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_t12_endpoint_disjunction_correlated as disjunction  # noqa: E402


EXPECTED_CERTIFICATE_SHA256 = (
    "f4cfcc35a1803cec970743126b35e755f2e453be1018d74986839f7e1cc6bf61"
)
EXPECTED_TRANSCRIPT_SHA256 = (
    "42d40d6d815ce5989c239f2441bac2bee3dbb791758eb25ef3ca84e47ce3a212"
)


def test_statement_domain_and_complete_cover_are_pinned() -> None:
    statement = disjunction.expected_statement()
    domain = disjunction.validate_channel_domain()
    coverage = disjunction.validate_coverage_manifest()

    assert disjunction.DELTA == Fraction(3, 1000)
    assert disjunction.RADIUS == Fraction(27, 125)
    assert statement == {
        "delta": "3/1000",
        "channel_radius": "27/125",
        "trigger": "T12",
        "conclusion_any": ["p12_lost", "p13_lost"],
        "cuts": ["3/20", "17/100"],
        "p12_owner_window": ["-1/5", "-1/10"],
        "p13_owner_window": ["-19/100", "-17/100"],
        "p13_singleton_handoff": {
            "channel_reduced_interval": ["3/20", "27/125"],
            "residual_qd_branches": [
                ["e-", "e+", "owner_f", -1],
                ["e-", "e+", "q_e", 1],
            ],
        },
    }
    assert domain["radius_square"] == "729/15625"
    assert domain["kappa_exact_lower"] == "7448/15625"
    assert float.fromhex(domain["angular_cost_derivative"][0]) > 0.14
    assert float.fromhex(domain["boundary_remaining"][1]) < -0.00049
    assert coverage["p13_noncritical_full"] == 126
    assert coverage["p13_critical_left"] == 2
    assert coverage["p12_noncritical_full"] == 120
    assert coverage["p12_critical_exact_grouped"] == 8
    assert coverage["owner_tree_records"] == 258
    assert coverage["combined_tree_records"] == 4
    assert len(disjunction.owner_specs()) == 258


def test_grouping_and_shared_channel_row_signs_are_audited() -> None:
    expanded_grouped = {
        (first, second, axis, sign)
        for first, _, axis, sign in disjunction.P12_GROUPED
        for second in disjunction.m.FACES
    }
    assert expanded_grouped == disjunction.P12_CRITICAL_EXACT

    audit = disjunction.validate_row_signs()
    assert audit["symbolic_identity"] == (
        "rhs-lhs equals signed SAT separation slack"
    )
    assert audit["triangle"] == [
        "y>=0",
        "y<=h",
        "zeta<=y/kappa",
        "-zeta<=y/kappa",
    ]
    assert audit["checked_residual_branch_pairs"] == 4
    assert audit["combined_rows_per_pair"] == 25
    assert audit["separating_row_indices"] == [9, 20]


def test_parameter_injection_does_not_poison_sys_modules(monkeypatch) -> None:
    target_name = "s17_green_t12_loss_parameters"
    path_before = tuple(sys.path)

    monkeypatch.delitem(sys.modules, target_name, raising=False)
    disjunction.load_module()
    assert target_name not in sys.modules
    assert tuple(sys.path) == path_before

    sentinel = types.ModuleType(target_name)
    monkeypatch.setitem(sys.modules, target_name, sentinel)
    disjunction.load_module()
    assert sys.modules[target_name] is sentinel
    assert tuple(sys.path) == path_before


def test_replay_rejects_noncanonical_hex_and_sparse_duplicates() -> None:
    with pytest.raises(AssertionError):
        disjunction.canonical_hex("0x1.00000000000000p+0")

    row = (
        disjunction.ZERO,
        disjunction.ZERO,
        disjunction.ZERO,
        disjunction.ZERO,
        disjunction.ZERO,
        disjunction.ZERO,
        -disjunction.ONE,
    )
    weight = (0.5).hex()
    with pytest.raises(AssertionError):
        disjunction.replay_weights6(
            [row], [[0, weight], [0, weight]],
            disjunction.ZERO, disjunction.ONE,
        )
    with pytest.raises(AssertionError):
        disjunction.replay_weights6(
            [row], [[1, weight]], disjunction.ZERO, disjunction.ONE,
        )


def test_complete_certificate_replays_without_an_optimizer(monkeypatch) -> None:
    original_import = builtins.__import__

    def guarded_import(name: str, *args: object, **kwargs: object) -> object:
        if name == "numpy" or name.startswith("scipy"):
            raise AssertionError(f"optimizer import during replay: {name}")
        return original_import(name, *args, **kwargs)

    monkeypatch.setattr(builtins, "__import__", guarded_import)
    summary = disjunction.replay_certificate()

    assert summary == {
        "records": 262,
        "leaves": 263_584,
        "prunes": 1_578,
        "splits": 264_900,
        "nodes": 530_062,
        "maximum_depth": 24,
        "minimum_margin": float.fromhex("0x1.257d93dcaf2ffp-30"),
    }
    certificate = json.loads(
        disjunction.DEFAULT_CERTIFICATE.read_text(encoding="utf-8")
    )
    assert certificate["kind"] == disjunction.KIND
    assert certificate["status"] == "certified"
    assert certificate["transcript_sha256"] == EXPECTED_TRANSCRIPT_SHA256
    assert (
        hashlib.sha256(disjunction.DEFAULT_CERTIFICATE.read_bytes()).hexdigest()
        == EXPECTED_CERTIFICATE_SHA256
    )
