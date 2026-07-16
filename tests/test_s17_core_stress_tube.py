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

import s17_core_stress_tube as tube  # noqa: E402


EXPECTED_CERTIFICATE_SHA256 = (
    "d6e5c31b4e1af6f744631ebd64f3790861e2cc226b243c863afea07316f1b217"
)
EXPECTED_COMPARISON_BERNSTEIN = [
    ["399", "7217/16", "19579/48", "83069/256", "60921/256"],
    ["60921/256", "38773/256", "371/6", "399/64", "63/16"],
    ["63/16", "105/64", "2527/48", "45115/256", "95697/256"],
    ["95697/256", "146279/256", "80927/96", "1190", "1596"],
]


def recorded_certificate() -> dict:
    return json.loads(tube.DEFAULT_CERTIFICATE.read_text(encoding="ascii"))


def test_inherited_stress_is_independently_replayed_and_hash_pinned() -> None:
    audit = tube.audit_base_certificate()
    source = audit["certificate"]
    verifier = audit["original_verifier_provenance"]
    checks = audit["independent_checks"]

    assert source == {
        "path": "continuity-work/certificates/s17-4p6-core-stress.json",
        "sha256": tube.BASE_CERTIFICATE_SHA256,
        "bytes": 6676,
        "schema": "square-facts.s17-core-stress-candidate.v1",
    }
    assert verifier == {
        "path": "continuity-work/scripts/verify_s17_core_stress_certificate.py",
        "sha256": tube.BASE_VERIFIER_SHA256,
        "bytes": 16106,
        "executed_by_this_replay": False,
    }
    assert checks["support_size"] == 13
    assert checks["support_labels"] == tube.EXPECTED_SUPPORT_LABELS
    assert checks["weights_nonnegative"] is True
    assert checks["weight_denominators_positive"] is True
    assert checks["weights_sum_to_one"] is True
    assert checks["normalization_residual"] == ["0"]
    assert checks["coordinate_residual_count"] == 30
    assert checks["all_center_coefficients_cancel"] is True
    assert checks["objective_identity"] is True
    assert checks["objective_residual"] == ["0"]
    assert all(
        Fraction(row["numerator_min"]) >= 0
        and Fraction(row["denominator_min"]) > 0
        for row in checks["weight_sign_checks"]
    )


def test_objective_is_below_minus_one_over_72_on_four_exact_pieces() -> None:
    proof = tube.objective_gap_certificate()

    assert proof["objective"] == {
        "numerator": ["-7", "-14", "126", "-196", "63"],
        "denominator": ["105", "175", "70", "35", "35"],
    }
    assert proof["comparison_identity"] == "P=-72*N-D"
    assert proof["comparison_polynomial"] == [
        "399",
        "833",
        "-9142",
        "14077",
        "-4571",
    ]
    assert proof["piece_count"] == 4
    assert [piece["interval"] for piece in proof["pieces"]] == [
        ["0", "1/4"],
        ["1/4", "1/2"],
        ["1/2", "3/4"],
        ["3/4", "1"],
    ]
    assert [piece["coefficients"] for piece in proof["pieces"]] == (
        EXPECTED_COMPARISON_BERNSTEIN
    )
    assert proof["minimum_comparison_bernstein_coefficient"] == "105/64"
    assert all(
        Fraction(coefficient) > 0
        for coefficients in EXPECTED_COMPARISON_BERNSTEIN
        for coefficient in coefficients
    )
    assert all(
        Fraction(coefficient) > 0
        for coefficient in proof["denominator_bernstein_on_unit_interval"]
    )
    assert proof["conclusion"] == (
        "q(t)=N(t)/D(t)<-1/72 for every 0<=t<=1"
    )


def test_orientation_tube_hypotheses_and_exact_error_budget_are_pinned() -> None:
    certificate = recorded_certificate()
    statement = certificate["statement"]
    hypotheses = statement["hypotheses"]
    perturbation = certificate["orientation_perturbation"]

    assert "arbitrary points" in hypotheses["centers"]
    assert "no anchor-coordinate approximation" in hypotheses["centers"]
    assert hypotheses["structured_frames"] == {
        "horizontal_angle_0": [0, 1, 3, 7],
        "vertical_angle_pi_over_2": [2, 4, 5, 6],
        "common_tilt_angle_theta": [8, 9, 10, 11, 12, 13, 14],
        "tilt_parameter": "t=tan(theta/2)",
        "tilt_parameter_interval": ["0", "1"],
    }
    angular = hypotheses["angular_distance"]
    assert "min_{k in Z}" in angular["definition"]
    assert angular["maximum"] == "1/600"
    assert "|alpha_i-alpha_i_structured|<=1/600" in angular[
        "ordinary_lift_bound"
    ]
    assert "labelled u/v roles" in angular["role_compatible_lift"]
    assert "independent" in angular["independence"]
    assert hypotheses["signed_support_word"] == tube.EXPECTED_SUPPORT_LABELS
    assert hypotheses["role_requirement"].startswith("L/R owner")
    assert "all thirteen" in hypotheses["actual_rows"]
    assert statement["local_not_global"].startswith(
        "this excludes the pinned signed chart"
    )

    constants = perturbation["constants"]
    assert constants == {
        "container_side_L": "23/5",
        "angle_radius_epsilon": "1/600",
        "strict_sqrt2_upper": "10/7",
        "sqrt2_upper_squared_minus_2": "2/49",
        "uniform_row_error_cap": "1/75",
        "base_stress_reserve": "1/72",
        "robust_stress_reserve": "1/1800",
    }
    pair = perturbation["pair_row"]
    assert pair["rational_owner_center_upper_using_sqrt2_lt_10_over_7"] == (
        "23/2100"
    )
    assert pair["rational_other_support_upper_using_sqrt2_lt_10_over_7"] == (
        "1/420"
    )
    assert pair["rational_total_upper"] == "1/75"
    assert pair["owner_support_error"] == "0"
    assert pair["strict_conclusion"] == "|m_actual-m_frozen|<1/75"
    boundary = perturbation["boundary_row"]
    assert boundary["rational_upper_using_sqrt2_lt_10_over_7"] == "1/840"
    assert perturbation["stress_budget"] == {
        "identity": "1/72-1/75=1/1800",
        "weighted_actual_margin_upper": "q+1/75<-1/1800",
        "weighted_actual_margin_lower_if_rows_nonnegative": "0",
        "contradiction": True,
    }


def test_committed_certificate_is_canonical_and_replays_with_pinned_hash() -> None:
    raw = tube.DEFAULT_CERTIFICATE.read_bytes()
    data = json.loads(raw)

    assert raw == tube.canonical_bytes(data)
    assert hashlib.sha256(raw).hexdigest() == EXPECTED_CERTIFICATE_SHA256
    assert tube.EXPECTED_CERTIFICATE_SHA256 == EXPECTED_CERTIFICATE_SHA256
    summary = tube.replay_certificate()
    assert summary == tube.ReplaySummary(
        support_size=13,
        objective_pieces=4,
        minimum_comparison_coefficient=Fraction(105, 64),
        row_error_cap=Fraction(1, 75),
        robust_reserve=Fraction(1, 1800),
        certificate_sha256=EXPECTED_CERTIFICATE_SHA256,
    )


def test_noncanonical_and_payload_tampering_are_rejected(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    raw = tube.DEFAULT_CERTIFICATE.read_bytes()

    noncanonical = tmp_path / "noncanonical.json"
    noncanonical.write_bytes(raw + b" ")
    noncanonical_hash = hashlib.sha256(noncanonical.read_bytes()).hexdigest()
    monkeypatch.setattr(tube, "EXPECTED_CERTIFICATE_SHA256", noncanonical_hash)
    with pytest.raises(AssertionError, match="not canonical"):
        tube.replay_certificate(noncanonical)

    data = json.loads(raw)
    data["orientation_perturbation"]["constants"]["robust_stress_reserve"] = (
        "1/1799"
    )
    tampered = tmp_path / "tampered.json"
    tampered.write_bytes(tube.canonical_bytes(data))
    tampered_hash = hashlib.sha256(tampered.read_bytes()).hexdigest()
    monkeypatch.setattr(tube, "EXPECTED_CERTIFICATE_SHA256", tampered_hash)
    with pytest.raises(AssertionError, match="differs from exact replay"):
        tube.replay_certificate(tampered)


def test_tampered_inherited_source_is_rejected(
    tmp_path: Path,
) -> None:
    base = json.loads(tube.BASE_CERTIFICATE.read_text(encoding="utf-8"))
    base["objective"]["numerator"][0] = "-8"
    tampered_base = tmp_path / "tampered-base.json"
    tampered_base.write_text(json.dumps(base), encoding="utf-8")

    with pytest.raises(AssertionError, match="inherited.*hash mismatch"):
        tube.replay_certificate(base_certificate=tampered_base)


def test_normal_replay_imports_no_optimizer(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    original_import = builtins.__import__
    banned = {"numpy", "scipy", "z3", "ortools", "pulp", "cvxpy"}

    def guarded_import(name: str, *args: object, **kwargs: object) -> object:
        if name.split(".", 1)[0] in banned:
            raise AssertionError(f"optimizer import during replay: {name}")
        return original_import(name, *args, **kwargs)

    monkeypatch.setattr(builtins, "__import__", guarded_import)
    assert tube.replay_certificate().robust_reserve == Fraction(1, 1800)
