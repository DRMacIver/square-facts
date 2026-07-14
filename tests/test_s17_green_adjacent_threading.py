import hashlib
import json
import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_adjacent_threading as adjacent  # noqa: E402


EXPECTED_CERTIFICATE_SHA256 = (
    "4cd82cc81bd2758872df982100f7bc4bd85419e50729de97b79ddeca479743ea"
)


def test_exact_rhombus_chart_checks_exclude_the_far_centre_branch() -> None:
    checks = adjacent.validate_geometry()

    assert adjacent.DEFECT_SQUARED_LENGTH.hi < 2
    assert adjacent.LONG_DIAGONAL.lo > adjacent.DEFECT_LENGTH.hi
    assert (
        adjacent.SIN_BETA_MAX.lo
        <= adjacent.SIN_BETA_MAX_EXACT_FORM.lo
        <= adjacent.SIN_BETA_MAX_EXACT_FORM.hi
        <= adjacent.SIN_BETA_MAX.hi
    )
    assert checks.normal_vertex_offset.hi < 0.132
    assert checks.threaded_far_offset.hi < 0.575
    assert checks.far_branch_start.lo > 1.353
    assert checks.threaded_far_offset.hi < checks.far_branch_start.lo


def test_default_cover_has_strict_negative_reserve_on_every_axis() -> None:
    certificate = adjacent.generate_certificate()
    bounds = certificate["axis_gap_upper_bounds"]

    assert certificate["status"] == "certified"
    assert certificate["box_count"] == 64
    assert set(bounds) == set(adjacent.AXIS_NAMES)
    assert max(bounds[name]["upper"] for name in ("n0", "n1")) < -0.026
    assert max(bounds[name]["upper"] for name in ("s0", "s1")) < -0.072
    assert certificate["maximum_axis_gap_upper_bound"] < -0.026


def test_four_by_four_cover_is_a_real_negative_control() -> None:
    certificate = adjacent.generate_certificate(splits=4)

    assert certificate["status"] == "unresolved"
    assert certificate["maximum_axis_gap_upper_bound"] > 0


def test_committed_certificate_replays_byte_for_byte_with_pinned_hash() -> None:
    path = adjacent.DEFAULT_CERTIFICATE
    recorded_text = path.read_text()
    recorded = json.loads(recorded_text)
    regenerated_text = adjacent.render_certificate(
        adjacent.generate_certificate(recorded["splits_per_axis"])
    )

    assert recorded_text == regenerated_text
    assert hashlib.sha256(path.read_bytes()).hexdigest() == EXPECTED_CERTIFICATE_SHA256
    summary = adjacent.replay_certificate(path)
    assert summary.boxes == 64
    assert summary.maximum_axis_gap < -0.026
    assert summary.sha256 == EXPECTED_CERTIFICATE_SHA256


def test_certificate_records_the_correct_exact_isometries() -> None:
    statement = adjacent.generate_certificate()["statement"]

    assert statement["upper_pair_isometry"] == ("glide_reflection_(x,y)->(u+1-x,y+t)")
    assert statement["right_pair_isometry"] == "x_translation"
    assert tuple(map(tuple, statement["incompatible_pairs"])) == (
        ("L0", "L1"),
        ("L1", "L2"),
        ("R0", "R1"),
        ("R1", "R2"),
    )


def test_command_line_replay_reports_pass(monkeypatch, capsys) -> None:
    monkeypatch.setattr(
        sys,
        "argv",
        [
            "s17_green_adjacent_threading.py",
            "--certificate",
            str(adjacent.DEFAULT_CERTIFICATE),
        ],
    )
    adjacent.main()
    output = capsys.readouterr().out

    assert output.startswith("Green adjacent-threading certificate: PASS ")
    assert "boxes=64" in output
    assert EXPECTED_CERTIFICATE_SHA256 in output
