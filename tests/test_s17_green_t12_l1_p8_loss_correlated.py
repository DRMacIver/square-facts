from __future__ import annotations

import builtins
import hashlib
import json
import math
import sys
from fractions import Fraction
from pathlib import Path

import pytest


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_t12_l1_p8_loss_correlated as conditional  # noqa: E402


EXPECTED_CERTIFICATE_SHA256 = (
    "a83fc9b154ea28d1c9aa7f8c60d089837835614902028de4f55a7ffa2c4057d9"
)
EXPECTED_TRANSCRIPT_SHA256 = (
    "0686f1987d2c757e5c3dc41df4b5898e7d5e97705e69f9413e61d3c0f5afcdc6"
)


def _middle(value: conditional.Interval) -> float:
    return conditional.midpoint(value)


def _vector_middle(
    vector: tuple[conditional.Interval, conditional.Interval],
) -> tuple[float, float]:
    return _middle(vector[0]), _middle(vector[1])


def _dot(first: tuple[float, float], second: tuple[float, float]) -> float:
    return first[0] * second[0] + first[1] * second[1]


def _subtract(
    first: tuple[float, float], second: tuple[float, float]
) -> tuple[float, float]:
    return first[0] - second[0], first[1] - second[1]


def _centre(
    reference: tuple[float, float],
    owner_e: tuple[float, float],
    owner_f: tuple[float, float],
    first: float,
    second: float,
) -> tuple[float, float]:
    return (
        reference[0] - first * owner_e[0] - second * owner_f[0],
        reference[1] - first * owner_e[1] - second * owner_f[1],
    )


def _row_defect(row: tuple[conditional.Interval, ...], values: list[float]) -> float:
    return sum(
        _middle(coefficient) * value
        for coefficient, value in zip(row[:-1], values, strict=True)
    ) - _middle(row[-1])


def test_exact_target_domain_and_branch_cover_are_pinned() -> None:
    audit = conditional.validate_domain()
    statement = conditional.expected_statement()
    manifest = conditional.branches()

    assert conditional.DELTA_EXACT == Fraction(1, 250)
    # 6/25 leaves a small feasible tail at delta=.004; 241/1000 covers it.
    assert conditional.CHANNEL_RADIUS_EXACT == Fraction(241, 1000)
    assert conditional.R_WINDOW_EXACT == (Fraction(3, 20), Fraction(183, 1000))
    assert conditional.A12_WINDOW_EXACT == (
        Fraction(-19, 100),
        Fraction(-3, 25),
    )
    assert len(manifest) == len(set(manifest)) == 512
    assert set((branch[0], branch[1]) for branch in manifest) == set(
        conditional.QD_CHOICES
    )
    assert len(conditional.EXCEPTIONAL_Z_BRANCHES) == 4
    assert all(
        branch[2:] == (ds_axis, -1, "f_s", 1, "e-")
        for branch in conditional.EXCEPTIONAL_Z_BRANCHES
        for ds_axis in (branch[2],)
    )

    assert float.fromhex(audit["channel_boundary_remaining"][1]) < 0.0
    assert float.fromhex(audit["channel_remaining_on_root"][0]) > 0.0
    assert float.fromhex(audit["channel_angular_cost_derivative"][0]) > 0.0
    assert audit["channel_radius"] == "241/1000"
    assert audit["r_reduced_interval"] == ["3/20", "183/1000"]
    assert statement["residual_qd_choices"] == [
        ["owner_e", -1],
        ["q_f", -1],
    ]
    assert statement["conclusion"] == "p8 has no singleton owner S"


def test_exact_elimination_and_sat_sign_identities_are_audited() -> None:
    identities = conditional.validate_identities()

    assert identities["base_eliminations"]["channel_triangle"] == (
        "h*max(0,cy+abs(cz)/kappa)"
    )
    assert identities["base_eliminations"]["l1_centre_rectangle"] == (
        "abs(nv)*X(z)+abs(sv)*Y(z)"
    )
    assert identities["point_offsets"] == [
        "p8-p12=(0,-t)",
        "p4-p8=(0,-t)",
    ]
    assert identities["l1_offset"] == (
        "p8-midpoint(p5,p9)=(-(1+u)/2,t/2)"
    )
    assert identities["owner_halfwidth"] == (
        "(c+s)/2=sqrt(2-reduced^2)/2"
    )
    assert identities["relative_frame"] == (
        "if C=e1.e2 and S=f1.e2 then e1.f2=-S and f1.f2=C"
    )


def test_rows_match_direct_owner_containment_faces_and_sat_gaps() -> None:
    box = conditional.Box(
        conditional.exact(0.1665),
        conditional.exact(-0.155),
        conditional.exact(0.2),
        conditional.exact(0.03),
    )
    branch = ("q_f", -1, "d_f", -1, "f_s", 1, "e+")
    rows, remaining = conditional.build_rows(box, branch)
    assert rows is not None and len(rows) == conditional.ROW_COUNT == 21
    assert remaining.lo > 0.0

    alpha, beta, gamma, theta = 0.1, -0.2, 0.05, -0.15
    variables = [alpha, beta, gamma, theta]
    d_e_i, d_f_i, d_width_i = conditional.owner_frame(box.a)
    s_e_i, s_f_i, s_width_i = conditional.owner_frame(box.b)
    d_e, d_f = _vector_middle(d_e_i), _vector_middle(d_f_i)
    s_e, s_f = _vector_middle(s_e_i), _vector_middle(s_f_i)
    t = _middle(conditional.GEOMETRY.t)
    mx = _middle(conditional.core.SQRT2 - conditional.GEOMETRY.t / conditional.TWO)
    my = _middle(conditional.GEOMETRY.my)
    side = _middle(conditional.GEOMETRY.container_side)
    p12 = (mx, my + 3.0 * t)
    p8 = (mx, my + 2.0 * t)
    p4 = (mx, my + t)
    c_d = _centre(p12, d_e, d_f, alpha, beta)
    c_s = _centre(p8, s_e, s_f, gamma, theta)

    # D and S each use all four container walls, in x-lower, x-upper,
    # y-lower, y-upper order.
    for start, centre, width in (
        (4, c_d, _middle(d_width_i)),
        (14, c_s, _middle(s_width_i)),
    ):
        expected = (
            width - centre[0],
            centre[0] + width - side,
            width - centre[1],
            centre[1] + width - side,
        )
        assert tuple(_row_defect(rows[start + i], variables) for i in range(4)) == pytest.approx(
            expected, abs=3.0e-12
        )

    # p8 leaves D through f-, while this branch sends p4 through e+ of S.
    p8_f_coordinate = _dot(_subtract(p8, c_d), d_f)
    p4_e_coordinate = _dot(_subtract(p4, c_s), s_e)
    assert _row_defect(rows[8], variables) == pytest.approx(
        p8_f_coordinate + 0.5, abs=3.0e-12
    )
    assert _row_defect(rows[18], variables) == pytest.approx(
        0.5 - p4_e_coordinate, abs=3.0e-12
    )

    # D--S stores sigma*(cS-cD).d_f >= its projected-radius sum.
    ds_axis = d_f
    ds_radius = 0.5 * sum(
        abs(_dot(axis, ds_axis)) for axis in (d_e, d_f, s_e, s_f)
    )
    ds_sigma = -1
    ds_gap = _dot(_subtract(c_s, c_d), ds_axis)
    assert _row_defect(rows[19], variables) == pytest.approx(
        ds_radius - ds_sigma * ds_gap, abs=5.0e-12
    )

    # F--S is the same direct SAT defect, minus the exactly eliminated L1
    # rectangle support.  This branch selects +f_s.
    f_n_i, f_s_i, x_bound_i, y_bound_i = conditional.core.l1_frame(
        conditional.GEOMETRY, box.z
    )
    f_n, f_s = _vector_middle(f_n_i), _vector_middle(f_s_i)
    fs_axis = f_s
    fs_radius = 0.5 * sum(
        abs(_dot(axis, fs_axis)) for axis in (s_e, s_f, f_n, f_s)
    )
    offset = (
        _middle(-(conditional.ONE + conditional.GEOMETRY.u) / conditional.TWO),
        t / 2.0,
    )
    l1_midpoint = (p8[0] - offset[0], p8[1] - offset[1])
    fs_gap = _dot(_subtract(c_s, l1_midpoint), fs_axis)
    support = (
        abs(_dot(f_n, fs_axis)) * _middle(x_bound_i)
        + abs(_dot(f_s, fs_axis)) * _middle(y_bound_i)
    )
    assert _row_defect(rows[20], variables) == pytest.approx(
        fs_radius - fs_gap - support, abs=8.0e-12
    )


def test_certificate_records_only_the_hypotheses_used() -> None:
    recorded = json.loads(conditional.DEFAULT_CERTIFICATE.read_text())

    assert recorded["statement"] == conditional.expected_statement()
    assert recorded["statement"]["container_increment"] == "1/250"
    assert recorded["statement"]["channel_radius"] == "241/1000"
    assert recorded["domain"]["proof_parameters"] == {
        "channel_radius": "241/1000",
        "delta": "1/250",
        "reuse_policy": "exact target only",
    }
    assert recorded["domain"]["row_count"] == 21
    assert recorded["domain"]["dropped_conditions"] == [
        "Q--S disjointness",
        "D--F disjointness",
        "Q--F disjointness",
        "containment of Q and F beyond their exact charts",
        "every S point-exclusion except p4",
    ]
    assert len(recorded["domain"]["exceptional_z_split_branches"]) == 4


def test_certificate_replays_with_pinned_summary_and_hashes() -> None:
    path = conditional.DEFAULT_CERTIFICATE
    summary = conditional.replay_certificate(path)

    assert summary.branches == 512
    assert summary.accepted_leaves == 10_413
    assert summary.pruned_leaves == 0
    assert summary.binary_splits == 9_901
    assert summary.visited_nodes == 20_314
    assert summary.maximum_depth == 12
    assert summary.minimum_margin == float.fromhex("0x1.df7d4ee9fffffp-21")
    assert summary.transcript_sha256 == EXPECTED_TRANSCRIPT_SHA256
    assert summary.certificate_sha256 == EXPECTED_CERTIFICATE_SHA256
    assert hashlib.sha256(path.read_bytes()).hexdigest() == (
        EXPECTED_CERTIFICATE_SHA256
    )
    assert summary.visited_nodes == (
        summary.accepted_leaves + summary.pruned_leaves + summary.binary_splits
    )
    assert math.isfinite(summary.minimum_margin) and summary.minimum_margin > 0.0


def test_selected_records_regenerate_deterministically() -> None:
    recorded = json.loads(conditional.DEFAULT_CERTIFICATE.read_text())
    manifest = conditional.branches()
    indexes = [0, 93, 221, 349, 477, 511]
    selected = [(index, manifest[index]) for index in indexes]
    regenerated = conditional.generate_record_batch(
        selected, recorded["domain"]["maximum_depth"]
    )

    assert regenerated == [recorded["records"][index] for index in indexes]


def test_normal_replay_never_imports_an_optimizer(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    original_import = builtins.__import__

    def guarded_import(name: str, *args: object, **kwargs: object) -> object:
        if name == "numpy" or name.startswith("scipy"):
            raise AssertionError(f"optimizer import during replay: {name}")
        return original_import(name, *args, **kwargs)

    monkeypatch.setattr(builtins, "__import__", guarded_import)
    assert conditional.replay_certificate().branches == 512


def _first_leaf(node: list[object]) -> list[object] | None:
    if node[0] == "leaf":
        return node
    if node[0] == "prune":
        return None
    return _first_leaf(node[3]) or _first_leaf(node[4])  # type: ignore[arg-type]


def test_replay_rejects_tampered_weight_and_metadata(tmp_path: Path) -> None:
    recorded = json.loads(conditional.DEFAULT_CERTIFICATE.read_text())
    leaf = _first_leaf(recorded["records"][0][2])
    assert leaf is not None
    leaf[2][0][1] = "0x0.0p+0"  # type: ignore[index]
    tampered_weight = tmp_path / "tampered-p8-weight.cert.json"
    tampered_weight.write_text(conditional.render_certificate(recorded))
    with pytest.raises(AssertionError, match="invalid dyadic Farkas weight"):
        conditional.replay_certificate(tampered_weight)

    recorded = json.loads(conditional.DEFAULT_CERTIFICATE.read_text())
    recorded["statement"]["channel_radius"] = "6/25"
    tampered_radius = tmp_path / "tampered-p8-radius.cert.json"
    tampered_radius.write_text(conditional.render_certificate(recorded))
    with pytest.raises(AssertionError, match="statement mismatch"):
        conditional.replay_certificate(tampered_radius)

    recorded = json.loads(conditional.DEFAULT_CERTIFICATE.read_text())
    recorded["records"][0][1], recorded["records"][1][1] = (
        recorded["records"][1][1],
        recorded["records"][0][1],
    )
    tampered_branch = tmp_path / "tampered-p8-branch.cert.json"
    tampered_branch.write_text(conditional.render_certificate(recorded))
    with pytest.raises(AssertionError, match="branch order mismatch"):
        conditional.replay_certificate(tampered_branch)
