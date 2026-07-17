from __future__ import annotations

import builtins
import hashlib
import sys
from fractions import Fraction
from pathlib import Path

import pytest


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_t12_p10_l1_tail_correlated as tail  # noqa: E402


EXPECTED_CERTIFICATE_SHA256 = (
    "4a02034353d3a83408c65f97532b29cf35d2c4067f68f4b5f7fa2629f2c1c48f"
)
EXPECTED_TRANSCRIPT_SHA256 = (
    "d6d90c058690b1aaad44933c9c9b0ba46923d273a2e144949c0ac2101a9ab365"
)


def test_domain_candidate_prefix_and_statement_are_pinned() -> None:
    domain = tail.validate_domain()
    identities = tail.validate_identities()
    statement = tail.expected_statement()

    assert tail.DELTA == Fraction(1, 200)
    assert tail.R_RANGE == tail.candidate.TAIL_R_RANGE
    assert tail.candidate.TAIL_CUT == Fraction(21, 100)
    assert tail.candidate.R_UPPER == Fraction(27, 100)
    assert tail.candidate.QD_CHOICES == (("owner_f", -1), ("q_e", 1))
    assert len(tail.candidate.DS_CHOICES) == 8
    assert len(tail.FORCED_GRID_BRANCHES) == 266
    assert len(tail.FORCED_GRID_BASE_BRANCHES) == 96
    assert len(tail.FORCED_GRID_SECOND_FAMILY_BRANCHES) == 30
    assert len(tail.FORCED_GRID_THIRD_FAMILY_BRANCHES) == 32
    assert len(tail.FORCED_GRID_TAIL_P6_SCHEDULES) == 8
    assert len(tail.FORCED_GRID_UPPER_P6_SCHEDULES) == 8
    assert len(tail.FORCED_GRID_UPPER_P6_SECOND_SCHEDULES) == 8
    assert len(tail.FORCED_GRID_MIDDLE_P6_SCHEDULES) == 12
    assert len(tail.FORCED_GRID_MIDDLE_P6_SECOND_SCHEDULES) == 8
    assert len(tail.FORCED_GRID_ISOLATED_SCHEDULES) == 64
    assert len(tail.FORCED_GRID_FALLBACK_BRANCHES) == 11
    assert len(tail.FORCED_GRID_Z_BRANCHES) == 1
    assert domain["channel_reduced_interval"] == ["21/100", "27/100"]
    assert domain["owner_D_reduced_interval"] == [
        "-27/100", "-867/5000"
    ]
    assert identities["candidate_prefix_row_counts"] == [14, 15]
    assert identities["candidate_base_branches"] == 283
    assert identities["checked_discrete_roots"] == 2111
    assert identities["manifest_cover"] == {
        "original_cells": 2048,
        "generic_cells": 2027,
        "p6_refined_cells": 21,
        "p6_refined_roots": 84,
        "expanded_roots": 2111,
    }
    assert identities["forced_grid_refinement"] == {
        "base_family": {
            "Q--D_and_D--S_choice": list(tail.FORCED_GRID_QD_DS),
            "p5_escape_faces": ["e-", "f+", "f-"],
            "branches": 96,
        },
        "second_family": {
            "candidate_prefix": list(
                tail.FORCED_GRID_SECOND_FAMILY_ROOT
            ),
            "generic_branches": 30,
        },
        "third_family": {
            "candidate_prefix": list(
                tail.FORCED_GRID_THIRD_FAMILY_ROOT
            ),
            "generic_branches": 32,
        },
        "tail_p6_family": {
            "candidate_branch": list(tail.TAIL_P6_REFINEMENT_ROOT),
            "F--S_choices": [
                list(choice) for choice in tail.CRITICAL_SF_CHOICES
            ],
            "p6_escape_faces": list(tail.candidate.FACES),
        },
        "upper_p6_family": {
            "candidate_branch": list(tail.UPPER_P6_REFINEMENT_ROOT),
            "F--S_choices": [
                list(choice) for choice in tail.UPPER_P6_SF_CHOICES
            ],
            "p6_escape_faces": list(tail.candidate.FACES),
        },
        "upper_p6_second_family": {
            "candidate_branch": list(tail.UPPER_P6_SECOND_ROOT),
            "F--S_choices": [
                list(choice)
                for choice in tail.UPPER_P6_SECOND_SF_CHOICES
            ],
            "p6_escape_faces": list(tail.candidate.FACES),
        },
        "middle_p6_family": {
            "candidate_branch": list(tail.MIDDLE_P6_REFINEMENT_ROOT),
            "F--S_choices": [
                list(choice) for choice in tail.MIDDLE_P6_SF_CHOICES
            ],
            "p6_escape_faces": list(tail.candidate.FACES),
        },
        "middle_p6_second_family": {
            "candidate_branch": list(tail.MIDDLE_P6_SECOND_ROOT),
            "F--S_choices": [
                list(choice)
                for choice in tail.MIDDLE_P6_SECOND_SF_CHOICES
            ],
            "p6_escape_faces": list(tail.candidate.FACES),
        },
        "isolated_branches": [
            list(branch) for branch in tail.FORCED_GRID_ISOLATED_SCHEDULES
        ],
        "branches": [
            {
                "branch": list(branch),
                "split_schedule": list(tail.FORCED_GRID_SCHEDULES[branch]),
                "forced_leaf_boxes": (
                    2 ** len(tail.FORCED_GRID_SCHEDULES[branch])
                ),
                "terminal_fallback": (
                    branch in tail.FORCED_GRID_FALLBACK_BRANCHES
                ),
            }
            for branch in tail.FORCED_GRID_BRANCHES
        ],
    }
    assert identities["translation_support"] == (
        "abs(nF.v)*X(z)+abs(sF.v)*Y(z)"
    )
    assert statement["exhaustive_cover"] == {
        "Q--D_choices": 2,
        "D--S_choices": 8,
        "p5_escape_faces": 4,
        "p9_escape_faces": 4,
        "F--S_choices": 8,
        "original_cells": 2048,
        "generic_roots": 2027,
        "p6_refined_cells": 21,
        "p6_refined_roots": 84,
        "total_roots": 2111,
    }
    assert statement["p6_refinements"] == [
        {
            "candidate_branch": list(tail.candidate.P6_REFINEMENT_ROOT),
            "F--S_choices": [list(choice) for choice in tail.SF_CHOICES],
            "p6_escape_faces": list(tail.candidate.FACES),
        },
        {
            "candidate_branch": list(tail.candidate.DUAL_Y_BRANCH),
            "F--S_choices": [["f_s", -1], ["s_f", -1]],
            "p6_escape_faces": list(tail.candidate.FACES),
        },
        {
            "candidate_branch": list(tail.TAIL_P6_REFINEMENT_ROOT),
            "F--S_choices": [["f_s", -1], ["s_f", -1]],
            "p6_escape_faces": list(tail.candidate.FACES),
        },
        {
            "candidate_branch": list(tail.UPPER_P6_REFINEMENT_ROOT),
            "F--S_choices": [
                list(choice) for choice in tail.UPPER_P6_SF_CHOICES
            ],
            "p6_escape_faces": list(tail.candidate.FACES),
        },
        {
            "candidate_branch": list(tail.UPPER_P6_SECOND_ROOT),
            "F--S_choices": [
                list(choice)
                for choice in tail.UPPER_P6_SECOND_SF_CHOICES
            ],
            "p6_escape_faces": list(tail.candidate.FACES),
        },
        {
            "candidate_branch": list(tail.MIDDLE_P6_REFINEMENT_ROOT),
            "F--S_choices": [
                list(choice) for choice in tail.MIDDLE_P6_SF_CHOICES
            ],
            "p6_escape_faces": list(tail.candidate.FACES),
        },
        {
            "candidate_branch": list(tail.MIDDLE_P6_SECOND_ROOT),
            "F--S_choices": [
                list(choice)
                for choice in tail.MIDDLE_P6_SECOND_SF_CHOICES
            ],
            "p6_escape_faces": list(tail.candidate.FACES),
        },
    ]
    assert statement["separating_axes"] == ["f_n", "f_s", "s_e", "s_f"]
    assert statement["separating_signs"] == [-1, 1]
    assert statement["conclusion"] == "L1_excluded"


def test_each_axis_row_extends_the_exact_candidate_tail_rows() -> None:
    box = tail.Box(
        tail.m.exact(0.22),
        tail.m.exact(-0.22),
        tail.m.exact(-0.22),
        tail.m.exact(0.0),
    )
    for branch in tail.BRANCHES:
        base, _ = tail.candidate.build_rows(
            box.r, box.a, box.b, branch[:-2]
        )
        assert base is not None and len(base) in (14, 15)
        rows, _ = tail.rows_for(box, branch)
        assert rows is not None
        assert rows[:-1] == base
        assert len(rows) == len(base) + 1


def test_sparse_farkas_replay_rejects_duplicates_and_noncanonical_hex() -> None:
    box = tail.Box(
        tail.m.exact(0.22),
        tail.m.exact(-0.22),
        tail.m.exact(-0.22),
        tail.m.exact(0.0),
    )
    rows, _ = tail.rows_for(box, tail.BRANCHES[0])
    assert rows is not None
    with pytest.raises(AssertionError):
        tail.replay_weights(rows, [[0, (0.5).hex()], [0, (0.5).hex()]])
    with pytest.raises(AssertionError):
        tail.replay_weights(rows, [[0, "0x1.00000000000000p-1"]])


def test_complete_certificate_replays_without_an_optimizer(monkeypatch) -> None:
    original_import = builtins.__import__

    def guarded_import(name: str, *args: object, **kwargs: object) -> object:
        if name == "numpy" or name.startswith("scipy"):
            raise AssertionError(f"optimizer import during replay: {name}")
        return original_import(name, *args, **kwargs)

    monkeypatch.setattr(builtins, "__import__", guarded_import)
    summary = tail.replay_certificate()
    assert summary == {
        "roots": 2111,
        "nodes": 4_519_791,
        "leaves": 2_260_951,
        "prunes": 0,
        "splits": 2_258_840,
        "maximum_depth": 24,
        "minimum_margin": 2.2610757134666756e-08,
        "sha256": EXPECTED_CERTIFICATE_SHA256,
    }
    data, compressed = tail.read_certificate(tail.DEFAULT_CERTIFICATE)
    assert data["kind"] == tail.KIND
    assert data["status"] == "certified"
    assert data["statement"] == tail.expected_statement()
    assert data["transcript_sha256"] == EXPECTED_TRANSCRIPT_SHA256
    assert hashlib.sha256(tail.DEFAULT_CERTIFICATE.read_bytes()).hexdigest() == (
        EXPECTED_CERTIFICATE_SHA256
    )
    assert compressed[:10] == bytes.fromhex("1f8b08000000000002ff")
    assert compressed == tail.compressed_certificate_bytes(data)
