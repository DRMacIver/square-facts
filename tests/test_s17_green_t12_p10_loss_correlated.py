from __future__ import annotations

import builtins
import copy
import hashlib
import json
import math
import sys
import types
from fractions import Fraction
from pathlib import Path

import pytest


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_t12_p10_loss_correlated as loss  # noqa: E402


EXPECTED_CERTIFICATE_SHA256 = (
    "ad72af169d817de2ae34a45b0da457ad80074172b9a3d75f5a6a9f27db2cf0d5"
)
EXPECTED_TRANSCRIPT_SHA256 = (
    "a633b17adcabea6087395b4d4c252d05c8c0fd9a079bea31251e5eb14487a617"
)


def _stats() -> dict[str, int | float]:
    return {
        "nodes": 0,
        "leaves": 0,
        "prunes": 0,
        "splits": 0,
        "maximum_depth": 0,
        "minimum_margin": math.inf,
    }


def _certificate() -> dict[str, object]:
    return json.loads(loss.DEFAULT_CERTIFICATE.read_text(encoding="utf-8"))


def _find_tag(tree: list[object], tag: str) -> list[object] | None:
    if tree[0] == tag:
        return tree
    if tree[0] == "split":
        return _find_tag(tree[3], tag) or _find_tag(tree[4], tag)
    return None


def test_handoff_windows_domain_and_conclusion_are_pinned() -> None:
    guard = loss.expected_guard_statement()
    refinement = loss.expected_canonical_refinement_statement()
    statement = loss.expected_statement()
    domain = loss.validate_domain()

    assert loss.DELTA_EXACT == Fraction(1, 200)
    assert loss.CUT == Fraction(57, 400)
    assert loss.TAIL_CUT == Fraction(21, 100)
    assert loss.R_UPPER == Fraction(27, 100)
    assert loss.CHANNEL_RADIUS == Fraction(27, 100)
    assert loss.HANDOFF_A_EXACT == (
        Fraction(-27, 100), Fraction(-17, 100)
    )
    assert loss.OWNER_A_EXACT == (
        Fraction(-27, 100), Fraction(-867, 5000)
    )
    assert loss.QD_CHOICES == (("owner_f", -1), ("q_e", 1))
    assert guard["orientation_window"] == ["-27/100", "-17/100"]
    assert guard["residual_qd_choices"] == [["owner_f", -1], ["q_e", 1]]
    assert refinement["excluded_interval"] == ["-867/5000", "-17/100"]
    assert refinement["working_orientation_window"] == [
        "-27/100", "-867/5000"
    ]
    assert statement["endpoint_residual_branches"] == [
        ["e-", "e+", "owner_f", -1],
        ["e-", "e+", "q_e", 1],
    ]
    assert statement["conclusion_cases"] == [
        "p10_lost", "high_r_singleton_handoff"
    ]
    assert statement["p10_lost_on_low_r_interval"] == ["57/400", "21/100"]
    assert statement["high_r_singleton_handoff"] == {
        "channel_reduced_interval": ["21/100", "27/100"],
        "owner_reduced_interval": ["-27/100", "-867/5000"],
        "meaning": (
            "p10 may have a singleton owner; all D--S axes and p5/p9 "
            "escape faces are handed to the L1-exclusion theorem"
        ),
    }
    assert statement["singleton_exclusions_used"] == ["p5", "p9", "p6"]
    assert "p6 exclusion" not in statement["deliberately_omitted"]
    assert domain["derivative_radius"] == "27/100"
    assert float.fromhex(domain["angular_cost_derivative"][0]) > 0.13
    assert float.fromhex(domain["upper_remaining"][1]) < 0.0


def test_full_endpoint_residual_handoff_matches_source_rows() -> None:
    audit = loss.validate_identities()
    assert audit["endpoint_kind"] == loss.endpoint.KIND
    assert audit["endpoint_delta"] == "1/200"
    assert audit["source_delta"] == "1/200"
    assert audit["source_channel_radius"] == "27/100"
    assert audit["endpoint_residual_branches"] == [
        ["e-", "e+", "owner_f", -1],
        ["e-", "e+", "q_e", 1],
    ]
    assert audit["derived_qd_choices"] == [["owner_f", -1], ["q_e", 1]]
    assert audit["matched_guard_row_sets"] == 2
    assert audit["matched_source_row_indices"] == [0, 1, 2, 3, 8, 9, 10]


def test_source_parameter_injection_is_isolated(monkeypatch) -> None:
    path_before = tuple(sys.path)
    target_names = (
        "s17_green_deformed_target",
        "s17_green_t12_loss_parameters",
    )
    for target_name in target_names:
        monkeypatch.delitem(sys.modules, target_name, raising=False)
    geometry = loss.endpoint.load_module()
    assert geometry.DELTA_EXACT == Fraction(1, 200)
    assert geometry.CHANNEL_RADIUS_EXACT == Fraction(27, 100)
    assert all(target_name not in sys.modules for target_name in target_names)
    assert tuple(sys.path) == path_before

    sentinels = {
        target_name: types.ModuleType(target_name) for target_name in target_names
    }
    for target_name, sentinel in sentinels.items():
        monkeypatch.setitem(sys.modules, target_name, sentinel)
    loss.endpoint.load_module()
    assert all(
        sys.modules[target_name] is sentinel
        for target_name, sentinel in sentinels.items()
    )
    assert tuple(sys.path) == path_before


def test_owner_f_and_q_e_hard_schema_signs_are_pinned() -> None:
    r, a = loss.m.exact(0.18), loss.m.exact(-0.19)

    owner_bounds, _ = loss.hard_branch_global_bounds(r, a)
    assert owner_bounds is not None
    _, owner_a, owner_e, _, owner_norm = owner_bounds
    assert owner_a.hi < 0.0
    assert owner_e.lo > 0.0
    assert (loss.ONE - owner_norm).lo > 0.0

    q_bounds, _ = loss.q_e_hard_global_bounds(r, a)
    assert q_bounds is not None
    _, coefficient, q_a, q_e, _, q_norm = q_bounds
    assert coefficient.lo > 0.0
    assert q_a.hi < 0.0
    assert q_e.lo > 0.0
    assert (loss.ONE - q_norm).lo > 0.0

    fplus, _ = loss.q_e_fplus_global_bounds(r, a)
    assert fplus is not None
    _, coefficient, g, h, _, d, k = fplus
    assert coefficient.lo > 0.0
    assert g.hi < 0.0 < h.lo
    assert d.lo > 0.0 and k.lo > 0.0

    sfminus, _ = loss.q_e_s_f_minus_global_bounds(r, a)
    assert sfminus is not None
    _, p, q, alpha_coefficient, endpoint_gap = sfminus
    assert p.lo > 0.0 and q.lo > 0.0
    assert alpha_coefficient.lo > 0.0 and endpoint_gap.lo > 0.0


def test_q_e_post_dual_coefficient_floor_covers_both_s_endpoints() -> None:
    r, a = loss.m.exact(0.15), loss.m.exact(-0.21)
    common, _ = loss.q_e_common_bounds(r, a)
    assert common is not None
    _, _, qratio, _, _, _, floor, c, s = common

    # psi=0 gives d=-phi; psi=pi/2 gives d=pi/2-phi.
    at_psi_zero = c - qratio * s
    at_psi_half_pi = s + qratio * c
    old_one_sided_floor = s - qratio.abs() * c
    assert at_psi_zero.lo >= floor.lo
    assert at_psi_half_pi.lo >= floor.lo
    assert floor.lo > 0.55
    # Regression: the former positive-d-only floor does not cover psi=0.
    assert at_psi_zero.hi < old_one_sided_floor.lo


def test_endpoint_topology_is_explicit_and_canonical() -> None:
    eplus = ("q_e", 1, "d_e", -1, "e+", "e+")
    fminus = ("q_e", 1, "d_e", -1, "e+", "f-")
    ordinary = ("q_e", 1, "d_e", -1, "e+", "e-")
    assert loss.endpoint_owner_orientation(eplus) == -1.0
    assert loss.endpoint_owner_orientation(fminus) == 1.0
    assert loss.endpoint_owner_orientation(ordinary) is None
    assert loss.replay_endpoint_topology(eplus, (-1.0).hex()) == -1.0
    assert loss.replay_endpoint_topology(fminus, (1.0).hex()) == 1.0
    with pytest.raises(AssertionError):
        loss.replay_endpoint_topology(eplus, (1.0).hex())


def test_high_r_handoff_and_low_r_certificate_roots_are_pinned() -> None:
    assert loss.P6_REFINEMENT_ROOT == (
        "owner_f", -1, "d_e", -1, "e-", "f+"
    )
    assert loss.P6_FMINUS_BRANCH == (*loss.P6_REFINEMENT_ROOT, "f-")
    assert [
        branch for branch in loss.BRANCHES
        if branch[:6] == loss.P6_REFINEMENT_ROOT
    ] == [(*loss.P6_REFINEMENT_ROOT, face) for face in loss.FACES]

    assert all(
        loss.root_for_branch(branch).r == loss.LOW_R_RANGE
        for branch in loss.BRANCHES
        if branch[0] not in ("guard", "canonical_guard")
    )
    assert all(
        loss.root_for_branch(branch).r == loss.R_RANGE
        for branch in loss.BRANCHES
        if branch[0] in ("guard", "canonical_guard")
    )
    assert loss.expected_stages()["p6 refinement roots"] == 4


def test_q_e_endpoint_qd_empty_fallback_replays_and_rejects_tampering() -> None:
    branch = ("q_e", 1, "s_e", -1, "f+", "e+")
    box = loss.Box(
        loss.m.exact(0.155),
        loss.m.exact(-0.235),
        loss.B_RANGE,
    )
    leaf = loss.certify_dual(box, branch)
    assert leaf is not None
    assert leaf[0] == "endpoint_qe_qd_empty"
    assert leaf[1] == (-1.0).hex()
    assert float.fromhex(leaf[2]) > 0.0

    stats = _stats()
    loss.replay_tree(leaf, box, branch, stats)
    assert stats["leaves"] == 1
    assert stats["minimum_margin"] == float.fromhex(leaf[2])

    damaged_endpoint = copy.deepcopy(leaf)
    damaged_endpoint[1] = (1.0).hex()
    with pytest.raises(AssertionError):
        loss.replay_tree(damaged_endpoint, box, branch, _stats())

    damaged_margin = copy.deepcopy(leaf)
    margin = float.fromhex(damaged_margin[2])
    damaged_margin[2] = math.nextafter(margin, math.inf).hex()
    with pytest.raises(AssertionError):
        loss.replay_tree(damaged_margin, box, branch, _stats())


@pytest.mark.parametrize(
    ("key", "replacement"),
    [
        ("r_range", ["0x0.0p+0", "0x1.0p+0"]),
        ("owner_orientation_window", ["-1/5", "-1/6"]),
        ("statement", {"conclusion": "not_p10_lost"}),
        ("stages", {}),
        ("D--S_survivors", []),
        ("p5_survivors", {}),
    ],
)
def test_replay_rejects_theorem_metadata_tampering(
    key: str, replacement: object
) -> None:
    data = _certificate()
    data[key] = replacement
    with pytest.raises(AssertionError):
        loss.replay(data)


@pytest.mark.parametrize(
    "tag",
    [
        "hard_global",
        "fplus_boundary",
        "sfminus_global",
        "qehard_global",
        "qefplus_global",
        "qesf_global",
        "endpoint_dual",
        "p6_qd_empty",
    ],
)
def test_replay_rejects_analytic_and_endpoint_leaf_tampering(tag: str) -> None:
    data = _certificate()
    for encoded_branch, tree in data["branches"]:
        leaf = _find_tag(tree, tag)
        if leaf is None:
            continue
        branch = tuple(encoded_branch)
        damaged = copy.deepcopy(tree)
        damaged_leaf = _find_tag(damaged, tag)
        assert damaged_leaf is not None
        margin = float.fromhex(damaged_leaf[-1])
        damaged_leaf[-1] = math.nextafter(margin, math.inf).hex()
        with pytest.raises(AssertionError):
            loss.replay_tree(
                damaged, loss.root_for_branch(branch), branch, _stats()
            )
        return
    raise AssertionError(f"certificate has no {tag} leaf")


def test_complete_certificate_replays_without_an_optimizer(monkeypatch) -> None:
    original_import = builtins.__import__

    def guarded_import(name: str, *args: object, **kwargs: object) -> object:
        if name == "numpy" or name.startswith("scipy"):
            raise AssertionError(f"optimizer import during replay: {name}")
        return original_import(name, *args, **kwargs)

    monkeypatch.setattr(builtins, "__import__", guarded_import)
    summary = loss.replay_certificate()
    assert summary == {
        "roots": 114,
        "nodes": 854_336,
        "leaves": 230_605,
        "prunes": 196_620,
        "splits": 427_111,
        "maximum_depth": 32,
        "minimum_margin": float.fromhex("0x1.2932587ffffffp-27"),
        "sha256": EXPECTED_CERTIFICATE_SHA256,
    }
    data = _certificate()
    assert data["kind"] == loss.KIND
    assert data["status"] == "certified"
    assert data["statement"] == loss.expected_statement()
    assert data["transcript_sha256"] == EXPECTED_TRANSCRIPT_SHA256
    assert hashlib.sha256(loss.DEFAULT_CERTIFICATE.read_bytes()).hexdigest() == (
        EXPECTED_CERTIFICATE_SHA256
    )
    assert loss.canonical_bytes(data) == loss.DEFAULT_CERTIFICATE.read_bytes()
