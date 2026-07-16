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

import s17_green_t12_loss_correlated as correlated  # noqa: E402
import s17_green_t12_loss_parameters as parameters  # noqa: E402


EXPECTED_CERTIFICATE_SHA256 = (
    "f5757d3cf17ade3429d55fb8205a69f4a698a6cb8a199dd7d4e80e46a181d949"
)
EXPECTED_TRANSCRIPT_SHA256 = (
    "56387e948bb4de10b87fdf731b261d803e3fb39540c5b474d954d1050ad7bfcd"
)


def test_exact_chart_identities_and_target_domain_are_pinned() -> None:
    identities = correlated.validate_exact_identities()
    domain = correlated.validate_domain()

    assert (
        correlated.DELTA_EXACT
        == parameters.TARGET_INCREMENT
        == Fraction(481, 250_000)
    )
    assert (
        correlated.CHANNEL_RADIUS_EXACT
        == parameters.CHANNEL_RADIUS
        == Fraction(27, 125)
    )
    assert identities["triangle_maximum"] == "h*max(0,cy+abs(cz)/kappa)"
    assert identities["global_channel_frame"] == "q_e=(C,-S), q_f=(S,C)"
    assert domain["channel_reduced_interval"] == ["-27/125", "27/125"]
    assert domain["angle_bound_reserve"] > 3.13e-5
    assert domain["kappa_lower"] == 0.476672
    assert correlated.ETA.lo > 0.0039997
    assert correlated.ETA.hi < 0.0040000


def test_channel_triangle_is_eliminated_by_its_three_vertices() -> None:
    samples = (
        (0.0, (0.6, -0.8), -1),
        (0.006, (0.3, 0.7), 1),
        (-0.01, (-0.9, 0.2), -1),
    )
    for reduced, vector, sign in samples:
        terms = correlated.channel_terms(correlated.exact(reduced))
        axis = tuple(correlated.exact(value) for value in vector)
        bonus = correlated.channel_bonus(terms, axis, sign)

        h = correlated.midpoint(terms.remaining)
        kappa = correlated.midpoint(terms.kappa)
        qx_y = correlated.midpoint(terms.qx_y)
        cy = sign * (-qx_y * vector[0] - vector[1])
        cz = sign * (-vector[0] / 2.0)
        vertices = ((0.0, 0.0), (h, h / kappa), (h, -h / kappa))
        explicit = max(cy * y + cz * zeta for y, zeta in vertices)

        assert bonus.lo <= explicit <= bonus.hi
        assert bonus.hi - bonus.lo < 1.0e-12


def test_infeasible_channel_boxes_are_pruned_and_split_cover_is_exact() -> None:
    rows, remaining = correlated.build_rows(
        correlated.exact(0.18),
        correlated.exact(0.0),
        "e+",
        "e+",
        "owner_e",
        -1,
    )
    assert rows is None
    assert remaining.hi < 0.0

    root = correlated.Box(correlated.R_RANGE, correlated.A_RANGE)
    _, root_remaining = correlated.build_rows(
        root.r, root.a, "e+", "e+", "owner_e", -1
    )
    assert correlated.force_channel_split(root, root_remaining)
    coordinate, split, lower, upper = correlated.split_box(root, force_r=True)
    assert coordinate == "r"
    assert lower.r.lo == root.r.lo
    assert lower.r.hi == upper.r.lo == split
    assert upper.r.hi == root.r.hi
    assert lower.a == upper.a == root.a


def test_boundary_straddling_box_samples_the_channel_feasible_side() -> None:
    boundary_box = correlated.Interval(-0.175, -0.16)
    assert correlated.channel_terms(
        correlated.exact(correlated.midpoint(boundary_box))
    ).remaining.hi < 0.0

    sample = correlated.feasible_channel_sample(boundary_box)

    assert sample == boundary_box.hi
    assert correlated.channel_terms(correlated.exact(sample)).remaining.hi >= 0.0


def test_correlated_certificate_replays_and_regenerates_byte_for_byte() -> None:
    path = correlated.DEFAULT_CERTIFICATE
    recorded_text = path.read_text(encoding="utf-8")
    recorded = json.loads(recorded_text)
    summary = correlated.replay_certificate(path)

    assert recorded["kind"] == correlated.KIND
    assert recorded["status"] == "certified"
    assert recorded["statement"] == correlated.expected_statement()
    assert summary.branches == 128
    assert summary.accepted_leaves == 32_919
    assert summary.pruned_leaves == 1_267
    assert summary.binary_splits == 34_058
    assert summary.visited_nodes == 68_244
    assert summary.maximum_depth == 50
    assert summary.minimum_margin == float.fromhex("0x1.7f7299eecbfffp-40")
    assert summary.transcript_sha256 == EXPECTED_TRANSCRIPT_SHA256
    assert summary.certificate_sha256 == EXPECTED_CERTIFICATE_SHA256
    assert hashlib.sha256(path.read_bytes()).hexdigest() == EXPECTED_CERTIFICATE_SHA256

    regenerated = correlated.render_certificate(correlated.generate_certificate())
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
    assert correlated.replay_certificate().branches == 128


def _first_leaf(node: list[object]) -> list[object]:
    if node[0] == "leaf":
        return node
    if node[0] == "prune":
        raise LookupError
    for child in (node[3], node[4]):
        try:
            return _first_leaf(child)
        except LookupError:
            pass
    raise LookupError


def test_replay_rejects_a_tampered_weight(tmp_path: Path) -> None:
    recorded = json.loads(correlated.DEFAULT_CERTIFICATE.read_text())
    leaf = _first_leaf(recorded["branches"][0][4])
    assert leaf[2]
    leaf[2][0][1] = 0.0.hex()
    tampered = tmp_path / "tampered-correlated-t12.cert.json"
    tampered.write_text(correlated.render_certificate(recorded))

    with pytest.raises(AssertionError, match="invalid dyadic Farkas weight"):
        correlated.replay_certificate(tampered)


def test_command_line_replay_reports_the_correlated_cover(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    monkeypatch.setattr(sys, "argv", ["s17_green_t12_loss.py"])
    correlated.main()
    output = capsys.readouterr().out

    assert output.startswith("correlated Green T12 loss certificate: PASS ")
    assert "delta=481/250000" in output
    assert "leaves=32919" in output
    assert EXPECTED_CERTIFICATE_SHA256 in output
