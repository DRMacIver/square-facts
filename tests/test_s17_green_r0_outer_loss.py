import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_r0_outer_loss as outer_loss  # noqa: E402


EXPECTED_CERTIFICATE_SHA256 = (
    "fd5ddeaddfdd58ba818215f0e3cc4d6d90fa0a49e12b0ecf871cb1975fd88150"
)
EXPECTED_TRANSCRIPT_SHA256 = {
    "S<=s": "b88f3e3449cd5964c9675f1967a8891f5e1053f581906e0c6aafe1e9f0cbeeb3",
    "S>=s": "f3e553386351312141af0751debf5f3fe610decfc0dd24bb76f3f6b6c492d18b",
}


def test_exact_angle_checks_enclose_every_threaded_orientation() -> None:
    checks = outer_loss.validate_angle_domain()

    assert checks.defect_squared == (Fraction(40, 17), Fraction(-16, 17))
    assert checks.polynomial_at_lower == (
        Fraction(-325, 578),
        Fraction(116, 289),
    )
    assert checks.polynomial_at_upper == (
        Fraction(-763, 9248),
        Fraction(275, 4624),
    )
    assert checks.vertex_above_lower == (
        Fraction(-72, 17),
        Fraction(56, 17),
    )
    assert checks.vertex_below_upper == (Fraction(24), Fraction(-16))
    assert outer_loss.q2_sign(checks.polynomial_at_lower) > 0
    assert outer_loss.q2_sign(checks.polynomial_at_upper) > 0
    assert outer_loss.q2_sign(checks.vertex_above_lower) > 0
    assert outer_loss.q2_sign(checks.vertex_below_upper) > 0


def test_upper_orientation_map_checks_its_endpoints_exactly() -> None:
    sine = outer_loss.parameter_box(0.8125, 0.875)
    interpolation = outer_loss.parameter_box(0.375, 0.625)

    result = outer_loss.upper_orientation_sine(sine, interpolation)
    exact_lower = Fraction(13, 16) + Fraction(3, 8) * Fraction(3, 16)
    exact_upper = Fraction(7, 8) + Fraction(5, 8) * Fraction(1, 8)

    assert outer_loss.exact_float(result.lo) <= exact_lower
    assert exact_upper <= outer_loss.exact_float(result.hi)


def test_adaptive_cover_has_pinned_leaf_counts_depths_and_positive_minima() -> None:
    certificate = outer_loss.generate_certificate()
    lower = certificate["branches"]["S<=s"]
    upper = certificate["branches"]["S>=s"]

    assert certificate["status"] == "certified"
    assert lower["leaf_count"] == 19_047
    assert lower["visited_node_count"] == 38_093
    assert lower["maximum_depth"] == 21
    assert lower["minimum_lower_bounds"] == {
        "eA*C": 0.04821135900021639,
        "eB*S": 1.3002985667122378e-06,
        "fA": 0.05104936309979392,
        "fB*S": 6.267936153263319e-08,
    }
    assert upper["leaf_count"] == 4_439
    assert upper["visited_node_count"] == 8_877
    assert upper["maximum_depth"] == 18
    assert upper["minimum_lower_bounds"] == {
        "eA": 0.34489224787583306,
        "eB*S": 5.09749777327977e-06,
        "fA": 0.34567920896593163,
        "fB*S": 3.1730874515238644e-07,
    }
    assert lower["transcript_sha256"] == EXPECTED_TRANSCRIPT_SHA256["S<=s"]
    assert upper["transcript_sha256"] == EXPECTED_TRANSCRIPT_SHA256["S>=s"]
    assert all(value > 0.0 for value in lower["minimum_lower_bounds"].values())
    assert all(value > 0.0 for value in upper["minimum_lower_bounds"].values())


def test_committed_certificate_replays_byte_for_byte_with_pinned_hash() -> None:
    path = outer_loss.DEFAULT_CERTIFICATE
    recorded_text = path.read_text()
    recorded = json.loads(recorded_text)
    regenerated_text = outer_loss.render_certificate(
        outer_loss.generate_certificate(
            recorded["parameterization"]["maximum_depth_limit"]
        )
    )

    assert recorded_text == regenerated_text
    assert hashlib.sha256(path.read_bytes()).hexdigest() == EXPECTED_CERTIFICATE_SHA256
    summary = outer_loss.replay_certificate(path)
    assert summary.lower_leaves == 19_047
    assert summary.upper_leaves == 4_439
    assert summary.lower_maximum_depth == 21
    assert summary.upper_maximum_depth == 18
    assert summary.minimum_lower_bound == 6.267936153263319e-08
    assert summary.sha256 == EXPECTED_CERTIFICATE_SHA256


def test_certificate_records_the_loss_clause_and_half_turn() -> None:
    statement = outer_loss.generate_certificate()["statement"]

    assert statement == {
        "threaded_tube": "R0=p2p6",
        "forced_lost_point": "p2",
        "half_turn_image": "L2=>p13_lost",
    }


def test_command_line_replay_reports_pass(monkeypatch, capsys) -> None:
    monkeypatch.setattr(
        sys,
        "argv",
        [
            "s17_green_r0_outer_loss.py",
            "--certificate",
            str(outer_loss.DEFAULT_CERTIFICATE),
        ],
    )
    outer_loss.main()
    output = capsys.readouterr().out

    assert output.startswith("Green R0 outer-loss certificate: PASS ")
    assert "leaves=19047+4439" in output
    assert "depths=21,18" in output
    assert EXPECTED_CERTIFICATE_SHA256 in output
