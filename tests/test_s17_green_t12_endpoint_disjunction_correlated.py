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
    "8c853c5e7c321e8d40c3194f269e86c460bd9071e3d6b29ff4bdc16e653cdcd4"
)
EXPECTED_TRANSCRIPT_SHA256 = (
    "6bbaa626ba0676c2ec1733464f5b861b03c5e889e761ddf5636de5e680829af8"
)


def test_statement_domain_and_complete_cover_are_pinned() -> None:
    statement = disjunction.expected_statement()
    domain = disjunction.validate_channel_domain()
    coverage = disjunction.validate_coverage_manifest()

    assert disjunction.DELTA == Fraction(1, 250)
    assert disjunction.m.DELTA_EXACT == Fraction(1, 250)
    assert disjunction.RADIUS == Fraction(241, 1000)
    assert statement == {
        "delta": "1/250",
        "channel_radius": "241/1000",
        "trigger": "T12",
        "conclusion_cases": ["p13_lost", "p13_singleton_handoff"],
        "cuts": ["3/20", "183/1000"],
        "p13_singleton_handoff": {
            "channel_reduced_interval": ["3/20", "241/1000"],
            "residual_owner_branches": [
                ["e-", "e+", "owner_f", -1],
                ["e-", "e+", "q_e", 1],
            ],
            "conditional_p12_cases": [
                "p12_lost",
                "p12_singleton_handoff",
            ],
        },
        "p12_singleton_handoff": {
            "channel_reduced_interval": ["3/20", "183/1000"],
            "owner_reduced_interval": ["-19/100", "-3/25"],
            "p8_escape_face": "f-",
            "residual_qd_choices": [
                ["owner_e", -1],
                ["q_f", -1],
            ],
        },
    }
    assert domain["radius_square"] == "58081/1000000"
    assert domain["kappa_exact_lower"] == "941919/2000000"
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
    assert coverage["owner_tree_records"] == 254
    assert coverage["combined_tree_records"] == 0
    assert coverage["double_singleton_residual_handed_off"] is True
    assert len(disjunction.owner_specs()) == 254


def test_grouping_and_channel_elimination_identities_are_audited() -> None:
    expanded_grouped = {
        (first, second, axis, sign)
        for first, _, axis, sign in disjunction.P12_GROUPED
        for second in disjunction.m.FACES
    }
    assert expanded_grouped == disjunction.P12_CRITICAL_EXACT

    audit = disjunction.m.validate_exact_identities()
    assert audit["channel_depth"] == "d=d0+y with y=eta-A-tau"
    assert audit["triangle_maximum"] == "h*max(0,cy+abs(cz)/kappa)"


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
        -disjunction.ONE,
    )
    weight = (0.5).hex()
    with pytest.raises(AssertionError):
        disjunction.m.replay_weights([row], [[0, weight], [0, weight]])
    with pytest.raises(AssertionError):
        disjunction.m.replay_weights([row], [[1, weight]])


def test_complete_certificate_replays_without_an_optimizer(monkeypatch) -> None:
    original_import = builtins.__import__

    def guarded_import(name: str, *args: object, **kwargs: object) -> object:
        if name == "numpy" or name.startswith("scipy"):
            raise AssertionError(f"optimizer import during replay: {name}")
        return original_import(name, *args, **kwargs)

    monkeypatch.setattr(builtins, "__import__", guarded_import)
    summary = disjunction.replay_certificate()

    assert summary == {
        "records": 254,
        "leaves": 189_011,
        "prunes": 399,
        "splits": 189_156,
        "nodes": 378_566,
        "maximum_depth": 34,
        "minimum_margin": float.fromhex("0x1.a5103bffc7fffp-33"),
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
