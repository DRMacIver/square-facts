import builtins
import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_adjacent_threading_perturbation as adjacent  # noqa: E402


EXPECTED_CERTIFICATE_SHA256 = (
    "02d9790d823cb384437d6dcc83e7272dba57fbb2fdd8c424d35f94b4a62d5ddb"
)


def test_exact_family_and_all_label_isometries_are_checked() -> None:
    identities = adjacent.validate_exact_identities()

    assert identities == {
        "circle": "t^2+u^2=1",
        "defect_square": "d^2=(1-u)^2+t^2=2(1-u)",
        "adjacent_midpoint_displacement": "(0,t)",
        "upper_pair_isometry": "(x,y)->(u+1-x,y+t)",
        "right_pair_isometry": "(x,y)->(x+1,y)",
    }
    assert adjacent.PAIR_SIGNS == {
        ("L0", "L1"): (1, -1),
        ("L1", "L2"): (-1, 1),
        ("R0", "R1"): (1, -1),
        ("R1", "R2"): (-1, 1),
    }


def test_uniform_angle_chart_and_far_branch_have_strict_reserve() -> None:
    checks = adjacent.validate_geometry()

    assert adjacent.MAX_INCREMENT == Fraction(31, 10000)
    assert adjacent.exact_float(adjacent.DEFECT_SQUARED_LENGTH.lo) > 1
    assert (
        adjacent.exact_float(adjacent.DEFECT_SQUARED_LENGTH.hi)
        < Fraction(400, 391)
    )
    assert adjacent.ANGLE_CAP_EXACT**2 == Fraction(9, 400)
    assert checks.defect_square_threshold_reserve > 0.0011
    assert adjacent.LONG_DIAGONAL.lo > adjacent.DEFECT_LENGTH.hi
    assert checks.normal_vertex_offset.hi < 0.135
    assert checks.threaded_far_offset.hi < 0.576
    assert checks.far_branch_start.lo > 1.353
    assert checks.threaded_far_offset.hi < checks.far_branch_start.lo


def test_same_tube_uniqueness_is_uniform_with_large_length_reserve() -> None:
    checks = adjacent.validate_geometry()
    certificate = adjacent.generate_certificate()
    argument = certificate["same_tube_argument"]

    assert adjacent.DEFECT_LENGTH.hi < 1.011
    assert checks.same_tube_length_reserve > 0.989
    assert argument["threaded_open_chord_length_lower"] == 1
    assert argument["two_disjoint_open_chords_total_length_lower"] == 2
    assert argument["defect_segment_length_upper"] < 1.011
    assert argument["strict_reserve"] > 0.989
    assert tuple(certificate["statement"]["same_tube_labels"]) == (
        "L0",
        "L1",
        "L2",
        "R0",
        "R1",
        "R2",
    )


def test_eight_by_eight_cover_proves_every_axis_for_every_adjacent_pair() -> None:
    certificate = adjacent.generate_certificate()
    pair_bounds = certificate["adjacent_pair_axis_gap_upper_bounds"]

    assert certificate["status"] == "certified"
    assert certificate["statement"]["delta_interval"] == ["0", "31/10000"]
    assert certificate["boxes_per_adjacent_pair"] == 64
    assert certificate["total_pair_boxes"] == 256
    assert set(pair_bounds) == {"L0-L1", "L1-L2", "R0-R1", "R1-R2"}
    for bounds in pair_bounds.values():
        assert set(bounds) == set(adjacent.AXIS_NAMES)
        assert max(bounds[name]["upper"] for name in ("n0", "n1")) < -0.0193
        assert max(bounds[name]["upper"] for name in ("s0", "s1")) < -0.0641
    assert certificate["maximum_adjacent_axis_gap_upper_bound"] < -0.0193
    assert certificate["statement"]["boundary_scaffold_contacts_allowed"] is True


def test_rational_grid_is_an_exact_closed_cover_and_four_splits_fail() -> None:
    edges = adjacent.exact_grid_edges(8)

    assert edges[0] == Fraction(-3, 20)
    assert edges[-1] == Fraction(3, 20)
    assert all(right - left == Fraction(3, 80) for left, right in zip(edges, edges[1:]))

    coarse = adjacent.generate_certificate(splits=4)
    assert coarse["status"] == "unresolved"
    assert coarse["maximum_adjacent_axis_gap_upper_bound"] > 0


def test_committed_certificate_replays_byte_for_byte_with_pinned_hash() -> None:
    path = adjacent.DEFAULT_CERTIFICATE
    recorded_text = path.read_text(encoding="utf-8")
    recorded = json.loads(recorded_text)
    regenerated_text = adjacent.render_certificate(
        adjacent.generate_certificate(recorded["splits_per_angle_axis"])
    )

    assert recorded_text == regenerated_text
    assert hashlib.sha256(path.read_bytes()).hexdigest() == EXPECTED_CERTIFICATE_SHA256
    summary = adjacent.replay_certificate(path)
    assert summary.pairs == 4
    assert summary.boxes == 256
    assert summary.maximum_axis_gap < -0.0193
    assert summary.same_tube_length_reserve > 0.989
    assert summary.sha256 == EXPECTED_CERTIFICATE_SHA256


def test_committed_replay_never_imports_an_optimizer(monkeypatch) -> None:
    original_import = builtins.__import__

    def guarded_import(name, *args, **kwargs):
        if name == "numpy" or name.startswith("scipy"):
            raise AssertionError(f"optimizer import during replay: {name}")
        return original_import(name, *args, **kwargs)

    monkeypatch.setattr(builtins, "__import__", guarded_import)
    assert adjacent.replay_certificate().pairs == 4


def test_command_line_replay_reports_both_exclusions(monkeypatch, capsys) -> None:
    monkeypatch.setattr(
        sys,
        "argv",
        [
            "s17_green_adjacent_threading_perturbation.py",
            "--certificate",
            str(adjacent.DEFAULT_CERTIFICATE),
        ],
    )
    adjacent.main()
    output = capsys.readouterr().out

    assert output.startswith("deformed Green same/adjacent threading certificate: PASS ")
    assert "pairs=4" in output
    assert "boxes=256" in output
    assert "same_tube_reserve=" in output
    assert EXPECTED_CERTIFICATE_SHA256 in output
