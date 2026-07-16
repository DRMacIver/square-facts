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

import s17_green_l0_r0_p2_unused_correlated as two_tube  # noqa: E402


EXPECTED_CERTIFICATE_SHA256 = (
    "f5bdab072bc9a0da11e49536a87ef9a3006354ea52da5d06962e10ea6b90b5b8"
)
EXPECTED_TRANSCRIPT_SHA256 = (
    "813607c22d1fa4b5e84b2c6ffd1e165877444140c0a0de977889e6c9b13435ef"
)


def test_fixed_target_and_exact_tube_charts_are_pinned() -> None:
    audit = two_tube.validate_domain()
    identities = two_tube.exact_identities()

    assert two_tube.DELTA_EXACT == Fraction(3, 2000)
    assert two_tube.exact_float(two_tube.DELTA_I.lo) <= Fraction(3, 2000)
    assert Fraction(3, 2000) <= two_tube.exact_float(two_tube.DELTA_I.hi)
    assert two_tube.DEFECT_LENGTH.lo > 1.0
    assert two_tube.LONG_DIAGONAL.lo > two_tube.DEFECT_LENGTH.hi
    assert 0.0 < two_tube.ZMAX.lo <= two_tube.ZMAX.hi < 1.0
    assert audit["delta"] == "3/2000"
    assert audit["tube_sine_interval"] == [
        "-0x1.1ebe80a2bebd0p-3",
        "0x1.1ebe80a2bebd0p-3",
    ]
    assert identities["right_offset"] == (
        "p2-midpoint(R0)=(-(1-u)/2,-t/2)"
    )
    assert identities["left_offset"] == (
        "p2-midpoint(L0)=(1-(1-u)/2,-t/2)"
    )
    assert identities["rectangle_elimination"] == (
        "abs(n.v)*X+abs(s.v)*Y"
    )


def test_owner_half_angle_chart_covers_all_unoriented_square_axes() -> None:
    owner_e, owner_f, halfwidth = two_tube.owner_orientation(
        two_tube.H_RANGE
    )

    assert owner_e[0].lo <= 0.0 <= owner_e[0].hi
    assert owner_e[0].hi >= 1.0
    assert owner_e[1].lo <= 0.0 <= owner_e[1].hi
    assert owner_e[1].hi >= 1.0
    assert owner_f[0].lo <= -1.0
    assert owner_f[1].hi >= 1.0
    assert halfwidth.lo <= 0.5
    assert halfwidth.hi >= 2.0**-0.5


def test_certificate_states_the_stronger_two_tube_relaxation() -> None:
    recorded = json.loads(two_tube.DEFAULT_CERTIFICATE.read_text())

    assert recorded["kind"] == two_tube.KIND
    assert recorded["status"] == "certified"
    assert recorded["statement"] == {
        "container_increment": "3/2000",
        "right_tube": "R0=(p2,p6)",
        "left_tube": "L0=(p1,p5)",
        "owner_point": "p2",
        "conclusion": (
            "no contained p2-owner is interior-disjoint from both tubes"
        ),
        "method": (
            "each exact tube translation rectangle eliminated in its own "
            "separation row before owner Farkas LP"
        ),
    }
    assert recorded["domain"]["branch_count"] == 64
    assert recorded["domain"]["row_count"] == 10
    assert recorded["domain"]["retained_condition"] == (
        "containment of the p2-owner square"
    )
    assert recorded["domain"]["dropped_conditions"] == [
        "containment of R0 tube square",
        "containment of L0 tube square",
        "interior-disjointness of the two tube squares",
        "all extra scaffold-point exclusions",
    ]


def test_certificate_replays_and_regenerates_byte_for_byte() -> None:
    path = two_tube.DEFAULT_CERTIFICATE
    recorded_text = path.read_text(encoding="utf-8")
    summary = two_tube.replay_certificate(path)

    assert summary.branches == 64
    assert summary.accepted_leaves == 26_669
    assert summary.binary_splits == 26_605
    assert summary.visited_nodes == 53_274
    assert summary.maximum_depth == 17
    assert summary.minimum_margin == float.fromhex("0x1.087b2d5c1ffffp-23")
    assert summary.transcript_sha256 == EXPECTED_TRANSCRIPT_SHA256
    assert summary.certificate_sha256 == EXPECTED_CERTIFICATE_SHA256
    assert hashlib.sha256(path.read_bytes()).hexdigest() == (
        EXPECTED_CERTIFICATE_SHA256
    )

    regenerated = two_tube.render_certificate(two_tube.generate_certificate())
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
    assert two_tube.replay_certificate().branches == 64


def _first_leaf(node: list[object]) -> list[object]:
    if node[0] == "leaf":
        return node
    return _first_leaf(node[3])  # type: ignore[arg-type]


def test_replay_rejects_a_tampered_weight(tmp_path: Path) -> None:
    recorded = json.loads(two_tube.DEFAULT_CERTIFICATE.read_text())
    leaf = _first_leaf(recorded["branches"][0][4])
    leaf[2][0][1] = "0x0.0p+0"  # type: ignore[index]
    tampered = tmp_path / "tampered-l0-r0-p2-unused.cert.json"
    tampered.write_text(two_tube.render_certificate(recorded))

    with pytest.raises(AssertionError, match="invalid dyadic Farkas weight"):
        two_tube.replay_certificate(tampered)


def test_command_line_replay_reports_the_new_lemma(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    monkeypatch.setattr(
        sys,
        "argv",
        ["s17_green_l0_r0_p2_unused_correlated.py"],
    )
    two_tube.main()
    output = capsys.readouterr().out

    assert output.startswith(
        "correlated Green L0/R0 p2-unused certificate: PASS "
    )
    assert "delta=3/2000 branches=64 leaves=26669" in output
    assert EXPECTED_CERTIFICATE_SHA256 in output
