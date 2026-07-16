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
    "73cdb75a583123b0af4be28405418f0d0a9671fa5bd43570c5bb4573c3498b20"
)
EXPECTED_TRANSCRIPT_SHA256 = (
    "d4b86c186a7e6c835ae8a81ce9d09c695fa4f5333c522370ccba9c39c70424db"
)


def test_statement_domain_and_complete_cover_are_pinned() -> None:
    statement = disjunction.expected_statement()
    domain = disjunction.validate_channel_domain()
    coverage = disjunction.validate_coverage_manifest()

    assert disjunction.DELTA == Fraction(19, 5000)
    assert disjunction.m.DELTA_EXACT == Fraction(19, 5000)
    assert disjunction.RADIUS == Fraction(47, 200)
    assert statement == {
        "delta": "19/5000",
        "channel_radius": "47/200",
        "trigger": "T12",
        "conclusion_any": ["p12_lost", "p13_lost"],
        "cuts": ["3/20", "183/1000"],
        "p12_owner_window": ["-19/100", "-3/25"],
        "p13_owner_window": ["-41/200", "-7/40"],
        "p13_singleton_handoff": {
            "channel_reduced_interval": ["3/20", "47/200"],
            "residual_qd_branches": [
                ["e-", "e+", "owner_f", -1],
                ["e-", "e+", "q_e", 1],
            ],
        },
    }
    assert domain["radius_square"] == "2209/40000"
    assert domain["kappa_exact_lower"] == "37791/80000"
    assert domain["angular_cost_identity"] == (
        "A'(x)=(sqrt(2-x)-1)/(2*sqrt(2-x))>0 for 0<=x<1"
    )
    assert domain["reduced_channel_chart"] == "x=r^2 with 0<=x<=1"
    assert float.fromhex(domain["angular_cost_derivative"][0]) > 0.14
    assert float.fromhex(domain["boundary_remaining"][1]) < 0.0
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
    path_before = tuple(sys.path)
    target_names = (
        "s17_green_deformed_target",
        "s17_green_t12_loss_parameters",
    )
    for target_name in target_names:
        monkeypatch.delitem(sys.modules, target_name, raising=False)
    disjunction.load_module()
    assert all(target_name not in sys.modules for target_name in target_names)
    assert tuple(sys.path) == path_before

    sentinels = {
        target_name: types.ModuleType(target_name) for target_name in target_names
    }
    for target_name, sentinel in sentinels.items():
        monkeypatch.setitem(sys.modules, target_name, sentinel)
    disjunction.load_module()
    assert all(
        sys.modules[target_name] is sentinel
        for target_name, sentinel in sentinels.items()
    )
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
        "leaves": 1_126_102,
        "prunes": 796,
        "splits": 1_126_636,
        "nodes": 2_253_534,
        "maximum_depth": 35,
        "minimum_margin": float.fromhex("0x1.ac619c19bffffp-39"),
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
