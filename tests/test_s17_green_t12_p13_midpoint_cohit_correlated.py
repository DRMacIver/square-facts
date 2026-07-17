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

import s17_green_t12_p13_midpoint_cohit_correlated as cohit  # noqa: E402


EXPECTED_CERTIFICATE_SHA256 = (
    "febff32455de6e15e47d992d8ec94c84fe11fe355f0b20ad1bd96c242d9e261f"
)
EXPECTED_TRANSCRIPT_SHA256 = (
    "5b4554cb6d6a39e8554577925c2b2331dd78ff5a414db3d8dc1458fca5ad0e74"
)


def _middle(value: cohit.Interval) -> float:
    return cohit.midpoint(value)


def test_guard_interface_domain_and_conclusion_are_pinned() -> None:
    statement = cohit.expected_statement()
    domain = cohit.validate_domain()

    assert cohit.CUT == Fraction(3, 20)
    assert cohit.R_UPPER == Fraction(241, 1000)
    assert cohit.OWNER_A_EXACT == (
        Fraction(-241, 1000), Fraction(-17, 100)
    )
    assert cohit.QD_CHOICES == (("owner_f", -1), ("q_e", 1))
    assert statement["delta"] == "1/250"
    assert statement["channel_reduced_interval"] == ["3/20", "241/1000"]
    assert statement["owner_reduced_interval"] == [
        "-241/1000", "-17/100"
    ]
    assert statement["residual_qd_branches"] == [
        ["e-", "e+", "owner_f", -1],
        ["e-", "e+", "q_e", 1],
    ]
    assert statement["strict_local_coordinate_absolute_upper"] == "37/100"
    assert statement["strict_face_depth_lower"] == "13/100"
    assert statement["cohit_consequence"] == (
        "no unit square interior-disjoint from D can have both p10 and p14 "
        "in its closed set"
    )
    assert domain["r_upper"] == "241/1000"
    assert float.fromhex(domain["angular_cost_derivative"][0]) > 0.14
    assert float.fromhex(domain["upper_remaining"][1]) < 0.0


def test_midpoint_and_residual_row_signs_are_audited() -> None:
    audit = cohit.validate_identities()
    assert audit["midpoint_owner_coordinates"] == [
        "alpha+((u+1)c-t*s)/2",
        "beta+(-(u+1)s-t*c)/2",
    ]
    assert audit["residual_rows_match_endpoint_certificate"] is True
    assert audit["generic_r2_endpoints"] == [10, 14]

    r, a = cohit.m.exact(0.18), cohit.m.exact(-0.18)
    de, df = cohit.frame(a)
    displacement = ((cohit.m.U + cohit.ONE) / cohit.m.TWO,
                    -cohit.m.T / cohit.m.TWO)
    projections = {
        "e": _middle(cohit.m.dot(displacement, de)),
        "f": _middle(cohit.m.dot(displacement, df)),
    }
    owner = {"e": 0.11, "f": -0.07}
    for qd_choice in cohit.QD_CHOICES:
        for target_axis, target_sign in cohit.TARGETS:
            rows, _ = cohit.rows_for(
                r, a, (*qd_choice, target_axis, target_sign)
            )
            assert rows is not None and len(rows) == 8
            row = rows[-1]
            left_minus_right = (
                _middle(row[0]) * owner["e"]
                + _middle(row[1]) * owner["f"]
                - _middle(row[2])
            )
            coordinate = owner[target_axis] + projections[target_axis]
            assert left_minus_right == pytest.approx(
                float(cohit.THRESHOLD) - target_sign * coordinate,
                abs=2.0e-15,
            )


def test_parameter_injection_does_not_poison_sys_modules(monkeypatch) -> None:
    path_before = tuple(sys.path)
    target_names = (
        "s17_green_deformed_target",
        "s17_green_t12_loss_parameters",
    )
    for target_name in target_names:
        monkeypatch.delitem(sys.modules, target_name, raising=False)
    cohit.endpoint.load_module()
    assert all(target_name not in sys.modules for target_name in target_names)
    assert tuple(sys.path) == path_before

    sentinels = {
        target_name: types.ModuleType(target_name) for target_name in target_names
    }
    for target_name, sentinel in sentinels.items():
        monkeypatch.setitem(sys.modules, target_name, sentinel)
    cohit.endpoint.load_module()
    assert all(
        sys.modules[target_name] is sentinel
        for target_name, sentinel in sentinels.items()
    )
    assert tuple(sys.path) == path_before


def test_sparse_replay_rejects_duplicate_and_noncanonical_weights() -> None:
    row = (cohit.ZERO, cohit.ZERO, -cohit.ONE)
    weight = (0.5).hex()
    with pytest.raises(AssertionError):
        cohit.replay_weights([row], [[0, weight], [0, weight]])
    with pytest.raises(AssertionError):
        cohit.replay_weights([row], [[0, "0x1.00000000000000p-1"]])


def test_complete_certificate_replays_without_an_optimizer(monkeypatch) -> None:
    original_import = builtins.__import__

    def guarded_import(name: str, *args: object, **kwargs: object) -> object:
        if name == "numpy" or name.startswith("scipy"):
            raise AssertionError(f"optimizer import during replay: {name}")
        return original_import(name, *args, **kwargs)

    monkeypatch.setattr(builtins, "__import__", guarded_import)
    summary = cohit.replay_certificate()
    assert summary == {
        "roots": 8,
        "nodes": 848,
        "leaves": 420,
        "prunes": 8,
        "splits": 420,
        "maximum_depth": 17,
        "minimum_margin": float.fromhex("0x1.f5a9e2f61fffep-20"),
        "sha256": EXPECTED_CERTIFICATE_SHA256,
    }
    certificate = json.loads(
        cohit.DEFAULT_CERTIFICATE.read_text(encoding="utf-8")
    )
    assert certificate["kind"] == cohit.KIND
    assert certificate["status"] == "certified"
    assert certificate["transcript_sha256"] == EXPECTED_TRANSCRIPT_SHA256
    assert (
        hashlib.sha256(cohit.DEFAULT_CERTIFICATE.read_bytes()).hexdigest()
        == EXPECTED_CERTIFICATE_SHA256
    )
