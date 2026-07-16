from __future__ import annotations

import builtins
import hashlib
import itertools
import json
import sys
from fractions import Fraction
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_r0_disjunctive_loss_correlated as correlated  # noqa: E402


EXPECTED_CERTIFICATE_SHA256 = (
    "89d4613754e87fa2823839257310cc25d7f1faca4c929889f5a75a02f6f27235"
)
EXPECTED_TRANSCRIPT_SHA256 = (
    "c6dc854ce94c226924743794904eb282fa0b6f2f77a6bb8f4573d017b5b7b69f"
)


def test_exact_geometry_and_complete_branch_domain_are_pinned() -> None:
    geometry = correlated.make_geometry()
    identities = correlated.validate_exact_identities()
    domain = correlated.validate_domain(geometry)

    assert correlated.DEFAULT_INCREMENT == Fraction(31, 10_000)
    assert identities["f_rectangle_support"] == (
        "abs(nv)*X(z)+abs(sv)*Y(z)"
    )
    assert identities["scaffold_inversion"].startswith("p_i maps to p_(15-i)")
    assert domain["delta"] == "31/10000"
    assert 1.0 < geometry.defect_length.lo < geometry.defect_length.hi < 1.02
    assert 0.13 < geometry.zmax.lo < geometry.zmax.hi < 0.15
    assert 0.92 < geometry.bottom_distance.lo < geometry.bottom_distance.hi < 0.93
    assert len(correlated.all_branches()) == 1024


def test_threaded_rectangle_bonus_matches_its_four_vertices() -> None:
    geometry = correlated.make_geometry()
    _, _, x_bound, y_bound = correlated.threaded_frame(
        geometry, correlated.exact(0.05)
    )
    nv, sv = correlated.exact(-0.37), correlated.exact(0.81)
    bonus = correlated.rectangle_bonus(nv, sv, x_bound, y_bound)

    x = correlated.midpoint(x_bound)
    y = correlated.midpoint(y_bound)
    explicit = max(
        normal_sign * (-0.37) * x + side_sign * 0.81 * y
        for normal_sign in (-1, 1)
        for side_sign in (-1, 1)
    )

    assert bonus.lo <= explicit <= bonus.hi
    assert bonus.hi - bonus.lo < 1.0e-12


def test_every_branch_builds_the_pinned_four_variable_lp() -> None:
    geometry = correlated.make_geometry()
    for branch in correlated.all_branches():
        rows = correlated.build_rows(
            geometry,
            correlated.exact(0.0),
            correlated.exact(0.0),
            correlated.exact(0.0),
            *branch,
        )
        assert len(rows) == correlated.ROW_COUNT == 13
        assert all(len(row) == 5 for row in rows)


def test_separator_rows_match_direct_projection_algebra() -> None:
    geometry = correlated.make_geometry()
    z, d_reduced, e_reduced = 0.03, 0.2, -0.3
    alpha, beta, gamma, epsilon = 0.17, -0.21, 0.13, 0.09
    d_c, d_s = (
        correlated.midpoint(value)
        for value in correlated.orientation(correlated.exact(d_reduced))
    )
    e_c, e_s = (
        correlated.midpoint(value)
        for value in correlated.orientation(correlated.exact(e_reduced))
    )
    d_e, d_f = (d_c, d_s), (-d_s, d_c)
    e_e, e_f = (e_c, e_s), (-e_s, e_c)
    f_n_i, f_s_i, x_i, y_i = correlated.threaded_frame(
        geometry, correlated.exact(z)
    )
    f_n = tuple(correlated.midpoint(value) for value in f_n_i)
    f_s = tuple(correlated.midpoint(value) for value in f_s_i)
    x_bound, y_bound = correlated.midpoint(x_i), correlated.midpoint(y_i)
    defect_a = correlated.midpoint(geometry.defect_a)
    row_step = correlated.midpoint(geometry.t)

    def dot(first: tuple[float, float], second: tuple[float, float]) -> float:
        return first[0] * second[0] + first[1] * second[1]

    def add(first: tuple[float, float], second: tuple[float, float]):
        return first[0] + second[0], first[1] + second[1]

    def scale(value: float, vector: tuple[float, float]):
        return value * vector[0], value * vector[1]

    def support(
        first: tuple[float, float],
        second: tuple[float, float],
        axis: tuple[float, float],
    ) -> float:
        return (abs(dot(first, axis)) + abs(dot(second, axis))) / 2.0

    c_d_owner = add(scale(-alpha, d_e), scale(-beta, d_f))
    c_e_owner = add(
        (-1.0, 0.0), add(scale(-gamma, e_e), scale(-epsilon, e_f))
    )
    variables = (alpha, beta, gamma, epsilon)

    fd_frames = {"d_e": d_e, "d_f": d_f, "f_n": f_n, "f_s": f_s}
    for axis_name, sign in itertools.product(correlated.FD_AXES, (-1, 1)):
        rows = correlated.build_rows(
            geometry,
            correlated.exact(z),
            correlated.exact(d_reduced),
            correlated.exact(e_reduced),
            axis_name,
            sign,
            "d_e",
            1,
            "e+",
            "e+",
        )
        row = rows[-2]
        row_slack = correlated.midpoint(row[4]) - sum(
            correlated.midpoint(coefficient) * variable
            for coefficient, variable in zip(row[:4], variables, strict=True)
        )
        axis = fd_frames[axis_name]
        radius = support(d_e, d_f, axis) + support(f_n, f_s, axis)
        direct = []
        for x_sign, y_sign in itertools.product((-1, 1), repeat=2):
            c_f = add(
                (defect_a / 2.0, row_step / 2.0),
                add(
                    scale(x_sign * x_bound, f_n),
                    scale(y_sign * y_bound, f_s),
                ),
            )
            difference = add(c_d_owner, scale(-1.0, c_f))
            direct.append(sign * dot(difference, axis) - radius)
        assert abs(row_slack - max(direct)) < 1.0e-12

    de_frames = {"d_e": d_e, "d_f": d_f, "e_e": e_e, "e_f": e_f}
    difference = add(c_e_owner, scale(-1.0, c_d_owner))
    for axis_name, sign in itertools.product(correlated.DE_AXES, (-1, 1)):
        rows = correlated.build_rows(
            geometry,
            correlated.exact(z),
            correlated.exact(d_reduced),
            correlated.exact(e_reduced),
            "d_e",
            1,
            axis_name,
            sign,
            "e+",
            "e+",
        )
        row = rows[-1]
        row_slack = correlated.midpoint(row[4]) - sum(
            correlated.midpoint(coefficient) * variable
            for coefficient, variable in zip(row[:4], variables, strict=True)
        )
        axis = de_frames[axis_name]
        radius = support(d_e, d_f, axis) + support(e_e, e_f, axis)
        assert abs(row_slack - (sign * dot(difference, axis) - radius)) < 1.0e-12


def test_complete_certificate_replays_without_an_optimizer(
    monkeypatch,
) -> None:
    original_import = builtins.__import__

    def guarded_import(name: str, *args: object, **kwargs: object) -> object:
        if name == "numpy" or name.startswith("scipy"):
            raise AssertionError(f"optimizer import during replay: {name}")
        return original_import(name, *args, **kwargs)

    monkeypatch.setattr(builtins, "__import__", guarded_import)
    summary = correlated.replay_certificate()

    assert summary.increment == Fraction(31, 10_000)
    assert summary.branches == 1024
    assert summary.complete_branch_cover is True
    assert summary.accepted_leaves == 113_306
    assert summary.binary_splits == 112_282
    assert summary.visited_nodes == 225_588
    assert summary.maximum_depth == 19
    assert summary.minimum_margin == float.fromhex("0x1.499d0658ffffdp-22")
    assert summary.transcript_sha256 == EXPECTED_TRANSCRIPT_SHA256
    assert summary.certificate_sha256 == EXPECTED_CERTIFICATE_SHA256
    assert (
        hashlib.sha256(correlated.DEFAULT_CERTIFICATE.read_bytes()).hexdigest()
        == EXPECTED_CERTIFICATE_SHA256
    )


def test_first_branch_regenerates_exactly() -> None:
    recorded = json.loads(correlated.DEFAULT_CERTIFICATE.read_text())
    regenerated = correlated.generate_certificate(branch_limit=1)

    assert regenerated["status"] == "certified_partial"
    assert regenerated["summary"]["complete_branch_cover"] is False
    assert regenerated["branches"] == recorded["branches"][:1]


def test_domain_audit_accepts_explicit_legacy_increment() -> None:
    geometry = correlated.make_geometry(Fraction(481, 250_000))
    domain = correlated.validate_domain(geometry)

    assert domain["delta"] == "481/250000"
    assert geometry.increment == Fraction(481, 250_000)
