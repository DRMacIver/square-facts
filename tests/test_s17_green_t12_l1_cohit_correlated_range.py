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

import s17_green_t12_l1_cohit_correlated as core  # noqa: E402
import s17_green_t12_l1_cohit_correlated_range as range_proof  # noqa: E402


EXPECTED_CERTIFICATE_SHA256 = (
    "7a5fa7604ef05ac7dca0b95928529a0570e7b08f0ab1011edaac45965ad9893c"
)
EXPECTED_TRANSCRIPT_SHA256 = (
    "eb24830732e2afcb6e014aa6ef564f6e15aa32d064d4c52c665e7ca49499dc3e"
)

MAXIMUM_INCREMENT = Fraction(1, 250)


def test_monotone_range_identities_and_domain_are_pinned() -> None:
    parameters = range_proof.DEFAULT_PARAMETERS
    geometry = range_proof.make_range_geometry(parameters)
    identities = range_proof.validate_range_identities()
    audit = range_proof.validate_range_domain(parameters, geometry)

    assert parameters == range_proof.RangeParameters(
        MAXIMUM_INCREMENT, Fraction(241, 1000), 3
    )
    assert identities["u"] == "du/dw=(1-w/p)/2>0"
    assert identities["t"] == "dt/dw=-(1+w/p)/2<0"
    assert identities["eta"] == (
        "deta/dw=1+3(1+w/p)/2>0 and eta(0)=0"
    )
    assert audit["delta_interval"] == [
        "0",
        "1/250",
    ]
    assert audit["channel_radius"] == "241/1000"
    assert audit["angle_bound_reserve"] == 3.4023890325758637e-05
    assert float.fromhex(audit["channel_angular_cost_derivative"][0]) > 0.14
    assert float.fromhex(audit["channel_boundary_remaining"][1]) < 0.0
    assert audit["kappa_lower"] == 0.4709595
    assert geometry.eta.lo <= 0.0 < geometry.eta.hi


def test_monotone_hulls_contain_fixed_scaffolds_across_the_range() -> None:
    parameters = range_proof.DEFAULT_PARAMETERS
    ranged = range_proof.make_range_geometry(parameters)
    fields = (
        "t",
        "u",
        "defect_a",
        "defect_length",
        "long_diagonal",
        "container_side",
        "my",
        "eta",
        "zmax",
    )
    for increment in (
        Fraction(0),
        MAXIMUM_INCREMENT / 4,
        MAXIMUM_INCREMENT / 2,
        3 * MAXIMUM_INCREMENT / 4,
        MAXIMUM_INCREMENT,
    ):
        fixed = core.make_geometry(
            core.ProofParameters(increment, parameters.channel_radius)
        )
        for field in fields:
            outer = getattr(ranged, field)
            inner = getattr(fixed, field)
            assert outer.lo <= inner.lo <= inner.hi <= outer.hi, (
                increment,
                field,
                outer,
                inner,
            )


def test_range_rows_enclose_fixed_delta_rows() -> None:
    parameters = range_proof.DEFAULT_PARAMETERS
    ranged = range_proof.make_range_geometry(parameters)
    samples = (
        (Fraction(0), 0.0, -0.4, 0.1, ("q_e", 1, "d_e", 1)),
        (Fraction(1, 2_000), 0.01, 0.2, -0.08, ("d_f", -1, "f_s", -1)),
        (MAXIMUM_INCREMENT, -0.05, -0.6, 0.0, ("q_f", 1, "f_n", 1)),
    )
    for increment, reduced, owner, z, branch in samples:
        fixed = core.make_geometry(
            core.ProofParameters(increment, parameters.channel_radius)
        )
        outer_rows, _ = core.build_rows(
            ranged,
            core.exact(reduced),
            core.exact(owner),
            core.exact(z),
            *branch,
        )
        inner_rows, _ = core.build_rows(
            fixed,
            core.exact(reduced),
            core.exact(owner),
            core.exact(z),
            *branch,
        )
        assert outer_rows is not None and inner_rows is not None
        for outer_row, inner_row in zip(outer_rows, inner_rows, strict=True):
            for outer, inner in zip(outer_row, inner_row, strict=True):
                assert outer.lo <= inner.lo <= inner.hi <= outer.hi


def _walk(node: list[object], depth: int = 0):
    yield node, depth
    if node[0] == "split":
        yield from _walk(node[3], depth + 1)
        yield from _walk(node[4], depth + 1)


def _first_leaf(node: list[object]) -> list[object]:
    return next(candidate for candidate, _ in _walk(node) if candidate[0] == "leaf")


def test_certificate_has_eight_initial_r_cells_then_adaptive_splits() -> None:
    recorded = json.loads(range_proof.DEFAULT_CERTIFICATE.read_text())
    domain = recorded["domain"]

    assert domain["r_partition_depth"] == 3
    assert domain["maximum_depth"] == 23
    assert len(domain["r_partition_cells"]) == 8
    assert domain["dropped_conditions"] == [
        "containment of D",
        "containment of F",
        "disjointness of Q and F",
        "all extra scaffold-point exclusions",
    ]
    post_initial_r_splits = 0
    for branch in recorded["branches"]:
        for node, depth in _walk(branch[4]):
            if node[0] != "split":
                assert depth >= 3
            elif depth < 3:
                assert node[1] == "r"
            else:
                assert node[1] in {"r", "a", "z"}
                post_initial_r_splits += node[1] == "r"
    assert post_initial_r_splits == 14_533


def test_range_certificate_replays_and_regenerates_byte_for_byte() -> None:
    path = range_proof.DEFAULT_CERTIFICATE
    recorded_text = path.read_text(encoding="utf-8")
    recorded = json.loads(recorded_text)
    summary = range_proof.replay_certificate(path)

    assert recorded["kind"] == range_proof.KIND
    assert recorded["status"] == "certified"
    assert recorded["proof_parameters"] == {
        "channel_radius": "241/1000",
        "maximum_increment": "1/250",
        "r_partition_depth": 3,
    }
    assert recorded["statement"] == range_proof.expected_statement(
        range_proof.DEFAULT_PARAMETERS
    )
    assert summary.parameters == range_proof.DEFAULT_PARAMETERS
    assert summary.branches == 64
    assert summary.accepted_leaves == 66_951
    assert summary.pruned_leaves == 0
    assert summary.binary_splits == 66_887
    assert summary.visited_nodes == 133_838
    assert summary.maximum_depth == 18
    assert summary.minimum_margin == float.fromhex("0x1.d821dc39e9fffp-19")
    assert summary.transcript_sha256 == EXPECTED_TRANSCRIPT_SHA256
    assert summary.certificate_sha256 == EXPECTED_CERTIFICATE_SHA256
    assert hashlib.sha256(path.read_bytes()).hexdigest() == EXPECTED_CERTIFICATE_SHA256

    regenerated = range_proof.render_certificate(
        range_proof.generate_certificate(summary.parameters)
    )
    assert regenerated == recorded_text


def test_normal_range_replay_never_imports_an_optimizer(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    original_import = builtins.__import__

    def guarded_import(name: str, *args: object, **kwargs: object) -> object:
        if name == "numpy" or name.startswith("scipy"):
            raise AssertionError(f"optimizer import during replay: {name}")
        return original_import(name, *args, **kwargs)

    monkeypatch.setattr(builtins, "__import__", guarded_import)
    assert range_proof.replay_certificate().branches == 64


def test_range_replay_rejects_a_tampered_weight(tmp_path: Path) -> None:
    recorded = json.loads(range_proof.DEFAULT_CERTIFICATE.read_text())
    leaf = _first_leaf(recorded["branches"][0][4])
    leaf[2][0][1] = "0x0.0p+0"
    tampered = tmp_path / "tampered-correlated-cohit-range.cert.json"
    tampered.write_text(range_proof.render_certificate(recorded))

    with pytest.raises(AssertionError, match="invalid dyadic Farkas weight"):
        range_proof.replay_certificate(tampered)


def test_command_line_replay_reports_the_uniform_range(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    monkeypatch.setattr(
        sys,
        "argv",
        ["s17_green_t12_l1_cohit_correlated_range.py"],
    )
    range_proof.main()
    output = capsys.readouterr().out

    assert output.startswith(
        "correlated Green L1+T12 conditional cohit range certificate: PASS "
    )
    assert "delta=[0,1/250]" in output
    assert "leaves=66951" in output
    assert EXPECTED_CERTIFICATE_SHA256 in output
