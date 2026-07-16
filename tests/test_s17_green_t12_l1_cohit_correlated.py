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

import s17_green_deformed_target as target  # noqa: E402
import s17_green_t12_l1_cohit_correlated as correlated  # noqa: E402


EXPECTED_CERTIFICATE_SHA256 = (
    "f39474986981d192bd85731b5a96c81cf146aeb25bcd29a99db6e33602961884"
)
EXPECTED_TRANSCRIPT_SHA256 = (
    "a556fc0bf0ee77972b1848331cd573669b8506a84f063b6101db6610ade72a23"
)


def proof_geometry() -> correlated.Geometry:
    return correlated.make_geometry(
        correlated.ProofParameters(Fraction(1, 10_000), Fraction(1, 20))
    )


def test_exact_elimination_identities_and_domain_are_pinned() -> None:
    geometry = proof_geometry()
    identities = correlated.validate_exact_identities()
    domain = correlated.validate_domain(geometry)

    assert correlated.DEFAULT_INCREMENT == target.TARGET_INCREMENT
    assert correlated.DEFAULT_CHANNEL_RADIUS == target.CHANNEL_RADIUS
    assert identities["channel_triangle"] == (
        "h*max(0,cy+abs(cz)/kappa)"
    )
    assert identities["l1_centre_rectangle"] == (
        "abs(nv)*X(z)+abs(sv)*Y(z)"
    )
    assert domain["delta"] == "1/10000"
    assert domain["channel_radius"] == "1/20"
    assert domain["angle_bound_reserve"] > 7.7e-5
    assert domain["kappa_lower"] > 0.498


def test_channel_triangle_bonus_matches_its_three_vertices() -> None:
    geometry = proof_geometry()
    samples = (
        (0.0, (0.6, -0.8), -1),
        (0.02, (0.3, 0.7), 1),
        (-0.03, (-0.9, 0.2), -1),
    )
    for reduced, vector, sign in samples:
        terms = correlated.channel_terms(geometry, correlated.exact(reduced))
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


def test_l1_rectangle_bonus_matches_its_four_vertices() -> None:
    geometry = proof_geometry()
    _, _, x_bound, y_bound = correlated.l1_frame(
        geometry, correlated.exact(0.1)
    )
    nv, sv = correlated.exact(-0.37), correlated.exact(0.81)
    bonus = correlated.l1_rectangle_bonus(nv, sv, x_bound, y_bound)

    x = correlated.midpoint(x_bound)
    y = correlated.midpoint(y_bound)
    explicit = max(
        normal_sign * (-0.37) * x + side_sign * 0.81 * y
        for normal_sign in (-1, 1)
        for side_sign in (-1, 1)
    )

    assert bonus.lo <= explicit <= bonus.hi
    assert bonus.hi - bonus.lo < 1.0e-12


def test_boundary_straddling_box_samples_the_feasible_side() -> None:
    geometry = proof_geometry()
    boundary_box = correlated.Interval(-0.05, -0.03)
    assert correlated.channel_terms(
        geometry, correlated.exact(correlated.midpoint(boundary_box))
    ).remaining.hi < 0.0

    sample = correlated.feasible_channel_sample(geometry, boundary_box)

    assert sample == boundary_box.hi
    assert correlated.channel_terms(
        geometry, correlated.exact(sample)
    ).remaining.hi >= 0.0


def _walk(node: list[object]):
    yield node
    if node[0] == "split":
        yield from _walk(node[3])
        yield from _walk(node[4])


def _first_leaf(node: list[object]) -> list[object]:
    return next(candidate for candidate in _walk(node) if candidate[0] == "leaf")


def test_certificate_uses_one_channel_sign_split_then_only_owner_and_l1() -> None:
    recorded = json.loads(correlated.DEFAULT_CERTIFICATE.read_text())

    for branch in recorded["branches"]:
        root = branch[4]
        assert root[:3] == ["split", "r", "0x0.0p+0"]
        descendants = list(_walk(root))[1:]
        assert all(
            node[0] != "split" or node[1] in {"a", "z"}
            for node in descendants
        )
        assert all(node[0] != "prune" for node in descendants)


def test_correlated_certificate_replays_and_regenerates_byte_for_byte() -> None:
    path = correlated.DEFAULT_CERTIFICATE
    recorded_text = path.read_text(encoding="utf-8")
    recorded = json.loads(recorded_text)
    summary = correlated.replay_certificate(path)

    assert recorded["kind"] == correlated.KIND
    assert recorded["status"] == "certified"
    assert summary.parameters == correlated.ProofParameters(
        Fraction(1, 10_000), Fraction(1, 20)
    )
    assert summary.branches == 64
    assert summary.accepted_leaves == 4_224
    assert summary.pruned_leaves == 0
    assert summary.binary_splits == 4_160
    assert summary.visited_nodes == 8_384
    assert summary.maximum_depth == 14
    assert summary.minimum_margin == float.fromhex("0x1.c4f44284fc7fep-14")
    assert summary.transcript_sha256 == EXPECTED_TRANSCRIPT_SHA256
    assert summary.certificate_sha256 == EXPECTED_CERTIFICATE_SHA256
    assert hashlib.sha256(path.read_bytes()).hexdigest() == EXPECTED_CERTIFICATE_SHA256

    regenerated = correlated.render_certificate(
        correlated.generate_certificate(summary.parameters)
    )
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
    assert correlated.replay_certificate().branches == 64


def test_replay_rejects_a_tampered_weight(tmp_path: Path) -> None:
    recorded = json.loads(correlated.DEFAULT_CERTIFICATE.read_text())
    leaf = _first_leaf(recorded["branches"][0][4])
    leaf[2][0][1] = "0x0.0p+0"
    tampered = tmp_path / "tampered-correlated-cohit.cert.json"
    tampered.write_text(correlated.render_certificate(recorded))

    with pytest.raises(AssertionError, match="invalid dyadic Farkas weight"):
        correlated.replay_certificate(tampered)


def test_command_line_replay_reports_the_correlated_cover(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    monkeypatch.setattr(sys, "argv", ["s17_green_t12_l1_cohit_correlated.py"])
    correlated.main()
    output = capsys.readouterr().out

    assert output.startswith(
        "correlated Green L1+T12 conditional cohit certificate: PASS "
    )
    assert "delta=1/10000" in output
    assert "leaves=4224" in output
    assert EXPECTED_CERTIFICATE_SHA256 in output
