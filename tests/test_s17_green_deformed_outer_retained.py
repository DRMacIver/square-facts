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

import s17_green_deformed_outer_packages as production  # noqa: E402
import s17_green_deformed_outer_retained as retained  # noqa: E402


EXPECTED_CERTIFICATE_SHA256 = (
    "353c457c551728195989c1f3631e969fbd21149a17b911e62f0499fe5679bd60"
)


def test_scoped_exact_transfer_restores_the_upstream_range() -> None:
    original = (production.MAX_INCREMENT, production.D)
    audit = retained.run_retained_audit()

    assert (production.MAX_INCREMENT, production.D) == original
    assert retained.MAX_INCREMENT == Fraction(481, 250_000)
    assert set(audit.retained_margins) == {
        "uniform_deformation",
        "l0_loss",
        "closed_doubleton",
    }
    assert sum(map(len, audit.retained_margins.values())) == 21
    assert audit.upstream_auxiliary_count == 7
    assert audit.inversion.label_mapping["R2"] == "L0"
    assert audit.inversion.owner_neighbour_mapping["R2"] == (
        (14, 15),
        (1, 0),
    )
    assert audit.inversion.cohit_mapping == ((13, 14), (2, 1))


def test_manifest_claims_exactly_the_four_retained_inputs() -> None:
    certificate = retained.generate_certificate()

    assert certificate["statement"] == {
        "deformation_interval": ["0", "481/250000"],
        "hypotheses": (
            "F is a contained unit square, its interior avoids all 16 "
            "scaffold points, and F properly threads the named defect; "
            "every comparison square D is contained and interior-disjoint "
            "from F"
        ),
        "claims": list(retained.CLAIMS),
    }
    rendered = retained.render_certificate(certificate)
    assert "R0" not in rendered
    assert "L2" not in rendered
    assert "boundary_scalar" not in certificate
    assert "branches" not in certificate
    assert certificate["dependency_boundary"] == {
        "used": [
            "s17_green_deformed_outer_packages.audit_exact_transfer",
            "s17_green_deformed_outer_packages.audit_scaffold_inversion",
        ],
        "projection_tree_used": False,
        "boundary_scalar_used": False,
        "scalar_ceiling_used": False,
        "upstream_auxiliary_check_count": 7,
        "upstream_auxiliary_checks_are_not_claims": True,
    }
    assert certificate["exact_transfer"]["serialized_margin_count"] == 21
    assert not certificate["exact_transfer"][
        "upstream_auxiliary_margins_serialized"
    ]


def test_solver_free_committed_replay_is_byte_exact(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    original_import = builtins.__import__

    def guarded_import(name: str, *args: object, **kwargs: object) -> object:
        if name == "numpy" or name.startswith("scipy"):
            raise AssertionError(f"optimizer import during replay: {name}")
        return original_import(name, *args, **kwargs)

    retained.generate_certificate.cache_clear()
    monkeypatch.setattr(builtins, "__import__", guarded_import)
    summary = retained.replay_certificate()

    assert summary.retained_margin_count == 21
    assert summary.minimum_uniform_margin == pytest.approx(
        0.0006919217819194138
    )
    assert summary.minimum_l0_margin == pytest.approx(0.0011189309417807714)
    assert summary.minimum_doubleton_margin == pytest.approx(
        0.010117357041185923
    )
    assert summary.upstream_auxiliary_count == 7
    assert summary.certificate_sha256 == EXPECTED_CERTIFICATE_SHA256
    assert (
        hashlib.sha256(retained.DEFAULT_CERTIFICATE.read_bytes()).hexdigest()
        == EXPECTED_CERTIFICATE_SHA256
    )


def test_replay_rejects_a_tampered_claim(tmp_path: Path) -> None:
    recorded = json.loads(retained.DEFAULT_CERTIFICATE.read_text())
    recorded["statement"]["claims"].append("an unproved extra claim")
    tampered = tmp_path / "tampered-retained.cert.json"
    tampered.write_text(retained.render_certificate(recorded))

    with pytest.raises(AssertionError, match="certificate replay differs"):
        retained.replay_certificate(tampered)
