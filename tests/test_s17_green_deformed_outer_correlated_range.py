from __future__ import annotations

import builtins
import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path

import pytest
import sympy as sp


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_deformed_outer_correlated_range as correlated  # noqa: E402
import s17_green_deformed_outer_packages as production  # noqa: E402


EXPECTED_CERTIFICATE_SHA256 = (
    "07b7b2a5588191a13ab2097f3d6450e294c4c1e1313a4fd62701b3715fb61128"
)
EXPECTED_TRANSCRIPTS = {
    "boundary_scalar": (
        "5b4891ce5db9f21dde95f7c2a61feade4e5dbc29b29e456495196e0035184d54"
    ),
    "S<=s": "7916c9610d10d41342c68d5dc04967ab43edd0ab583c127a54fc75532afdbba6",
    "S>=s": "9b5e10997cc7601207f7b0a84d263c6d1f060776521176f388c602330e8f16c3",
}


def test_widened_range_reuses_and_restores_the_exact_outer_audits() -> None:
    original_range = (production.MAX_INCREMENT, production.D)

    exact = correlated.audit_exact_transfer()
    inversion = correlated.audit_scaffold_inversion()

    assert (production.MAX_INCREMENT, production.D) == original_range
    assert correlated.MAX_INCREMENT == Fraction(1, 1000)
    widened_delta = sp.Rational(1, 1000)
    assert exact.wall_distance_cap == production.Y0_EXACT + 4 * widened_delta
    assert exact.shear_cap == production.U0_EXACT + widened_delta
    assert exact.row_step_floor == production.T0_EXACT - widened_delta
    assert all(production.positive(value) for value in exact.margins.values())
    assert min(float(sp.N(value, 18)) for value in exact.margins.values()) == (
        0.0003594436783011289
    )

    assert inversion.point_mapping == tuple(reversed(range(16)))
    assert inversion.label_mapping == {"R2": "L0", "L2": "R0"}
    assert inversion.cohit_mapping == ((13, 14), (2, 1))


def test_centred_forms_and_top_support_transfer_are_exactly_audited() -> None:
    assert correlated.audit_gap_coordinates() == {
        "lower": (
            "r=z*s covers 0<=theta-phi<=theta; "
            "(C,S)=(c*q+s*r,s*q-c*r)"
        ),
        "upper": (
            "r=z*c covers 0<=phi-theta<=pi/2-theta; "
            "(C,S)=(c*q-s*r,s*q+c*r)"
        ),
        "stable_h": "q^2+r^2=1 implies 1-q=r^2/(1+q)",
    }
    assert correlated.audit_centered_reformulation() == (
        "lower_eA*C",
        "lower_eB*S",
        "lower_fA",
        "lower_fB*S",
        "upper_eA",
        "upper_eB*S",
        "upper_fA",
        "upper_fB*S",
    )
    assert correlated.audit_wall_monotonicity() == {
        "lower_orientation": {
            "eA*C": "-r",
            "eB*S": "-q",
            "fA": "0",
            "fB*S": "-1",
        },
        "upper_orientation": {
            "eA": "0",
            "eB*S": "-q",
            "fA": "0",
            "fB*S": "-1",
        },
        "signs": {
            "r": "nonnegative orientation-gap sine",
            "q": "nonnegative orientation-gap cosine",
            "conclusion": "top wall y0+eta is pointwise worst",
        },
    }


def test_recorded_certificate_is_compact_and_records_the_correlated_method() -> None:
    path = correlated.DEFAULT_CERTIFICATE
    recorded = json.loads(path.read_text(encoding="utf-8"))

    assert path.stat().st_size < 12_000
    assert recorded["kind"] == correlated.KIND
    assert recorded["status"] == "certified"
    assert recorded["statement"]["deformation_interval"] == ["0", "1/1000"]
    assert recorded["shared_target_changed"] is False
    assert recorded["arithmetic"] == {
        "normal_replay_solver_free": True,
        "optimizer_used": False,
        "projection": (
            "outward-rounded binary64 intervals with exact rational "
            "square-root endpoint checks"
        ),
        "reformulation": "exact symbolic polynomial identities",
    }
    assert recorded["parameterization"]["stable_h"] == (
        "1-q=r^2/(1+q)"
    )
    assert recorded["boundary_scalar"]["box_count"] == 131_072
    assert recorded["boundary_scalar"]["global_lower_bound"] == (
        0.0005002766388057608
    )
    assert recorded["boundary_scalar"]["transcript_sha256"] == (
        EXPECTED_TRANSCRIPTS["boundary_scalar"]
    )


def test_solver_free_replay_regenerates_the_certificate_byte_for_byte(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    original_import = builtins.__import__

    def guarded_import(name: str, *args: object, **kwargs: object) -> object:
        if name == "numpy" or name.startswith("scipy"):
            raise AssertionError(f"optimizer import during replay: {name}")
        return original_import(name, *args, **kwargs)

    correlated.generate_certificate.cache_clear()
    monkeypatch.setattr(builtins, "__import__", guarded_import)
    summary = correlated.replay_certificate()

    assert summary.lower_leaves == 13_590
    assert summary.upper_leaves == 4_494
    assert summary.lower_nodes == 27_179
    assert summary.upper_nodes == 8_987
    assert summary.lower_maximum_depth == 24
    assert summary.upper_maximum_depth == 23
    assert summary.minimum_projection_margin == 3.3250914747290357e-09
    assert summary.boundary_scalar_margin == 0.0005002766388057608
    assert summary.minimum_exact_margin == 0.0003594436783011289
    assert summary.lower_transcript_sha256 == EXPECTED_TRANSCRIPTS["S<=s"]
    assert summary.upper_transcript_sha256 == EXPECTED_TRANSCRIPTS["S>=s"]
    assert summary.certificate_sha256 == EXPECTED_CERTIFICATE_SHA256
    assert (
        hashlib.sha256(correlated.DEFAULT_CERTIFICATE.read_bytes()).hexdigest()
        == EXPECTED_CERTIFICATE_SHA256
    )


def test_replay_rejects_a_tampered_certificate(tmp_path: Path) -> None:
    recorded = json.loads(correlated.DEFAULT_CERTIFICATE.read_text())
    recorded["boundary_scalar"]["global_lower_bound"] = 0.0
    tampered = tmp_path / "tampered-outer-range.cert.json"
    tampered.write_text(correlated.render_certificate(recorded))

    with pytest.raises(AssertionError, match="certificate replay differs"):
        correlated.replay_certificate(tampered)
