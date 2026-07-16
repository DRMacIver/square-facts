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
    "e4a6545c489f1ebef8b1d801e3cb750a9647cdb4b3ef705f0071ee2fb65f5156"
)
EXPECTED_TRANSCRIPTS = {
    "boundary_scalar": (
        "4eb412859a720fcf78b4a535b8bda84a5fdcd748ea45a1a8fda9ee88e64418b7"
    ),
    "S<=s": "ba9c7ec8ade9d2816247f2baa071d0542d6bac712d22ce4dd639a5842e887e01",
    "S>=s": "0b33340bb5fca4c0cf0b69686e8b7d3abfca5b3b940ba1749d2f647a6fc60736",
}


def test_widened_range_reuses_and_restores_the_exact_outer_audits() -> None:
    original_range = (production.MAX_INCREMENT, production.D)

    exact = correlated.audit_exact_transfer()
    inversion = correlated.audit_scaffold_inversion()

    assert (production.MAX_INCREMENT, production.D) == original_range
    assert correlated.MAX_INCREMENT == Fraction(712_759_441, 500_000_000_000)
    widened_delta = sp.Rational(712_759_441, 500_000_000_000)
    assert exact.wall_distance_cap == production.Y0_EXACT + 4 * widened_delta
    assert exact.shear_cap == production.U0_EXACT + widened_delta
    assert exact.row_step_floor == production.T0_EXACT - widened_delta
    assert all(production.positive(value) for value in exact.margins.values())
    assert min(float(sp.N(value, 18)) for value in exact.margins.values()) == (
        0.0005125139161975249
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
    assert correlated.audit_boundary_scalar_identities() == (
        "delta_derivative",
        "decreasing_convexity_factor",
        "sine_derivative",
        "sine_second_derivative",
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
    assert recorded["statement"]["deformation_interval"] == [
        "0",
        "712759441/500000000000",
    ]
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
    assert recorded["boundary_scalar"]["global_lower_bound"] == (
        1.0278276417978725e-12
    )
    assert float.fromhex(
        recorded["boundary_scalar"]["delta_derivative_interval_hex"][1]
    ) < 0.0
    assert float.fromhex(
        recorded["boundary_scalar"]["sine_convexity_interval_hex"][0]
    ) > 0.0
    assert recorded["boundary_scalar"]["transcript_sha256"] == (
        EXPECTED_TRANSCRIPTS["boundary_scalar"]
    )


def test_scalar_ceiling_is_rigorously_bracketed_at_the_clean_decimal_rung() -> None:
    ceiling = correlated.certify_scalar_ceiling()

    lower = Fraction(ceiling["lower"])
    upper = Fraction(ceiling["upper"])
    assert upper - lower == Fraction(1, 10**12)
    assert correlated.MAX_INCREMENT == lower
    assert Fraction(1, 702) < lower < upper < Fraction(1, 701)
    assert lower * 10**12 == 1_425_518_882
    assert upper * 10**12 == 1_425_518_883
    assert ceiling["lower_global_margin"] == 1.0278276417978725e-12
    assert float.fromhex(ceiling["upper_witness_interval_hex"][1]) < 0.0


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

    assert summary.lower_leaves == 30_772
    assert summary.upper_leaves == 888
    assert summary.lower_nodes == 61_543
    assert summary.upper_nodes == 1_775
    assert summary.lower_maximum_depth == 47
    assert summary.upper_maximum_depth == 40
    assert summary.minimum_projection_margin == 1.2621981340154085e-15
    assert summary.boundary_scalar_margin == 1.0278276417978725e-12
    assert summary.minimum_exact_margin == 0.0005125139161975249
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
