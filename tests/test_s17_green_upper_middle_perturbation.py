import sys
from fractions import Fraction
from pathlib import Path

import pytest


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_upper_middle_perturbation as perturbation  # noqa: E402


def quadratic_from_record(record: dict[str, object]) -> perturbation.Q:
    exact = record["exact"]
    assert isinstance(exact, dict)
    return perturbation.Q(
        Fraction(exact["rational"]),
        Fraction(exact["sqrt2"]),
    )


def test_exact_deformation_and_first_separator_bridges() -> None:
    assert perturbation.DELTA == Fraction(7, 2000)
    audit = perturbation.audit_deformation_and_first_separator()
    w_interval = audit["w_interval"]
    first_separator = audit["first_separator"]
    assert isinstance(w_interval, dict)
    assert isinstance(first_separator, dict)

    lower = quadratic_from_record(w_interval["lower"])
    upper = quadratic_from_record(w_interval["upper"])
    assert (lower + 1).sign() > 0
    assert upper.sign() < 0
    assert audit["calculus_enclosures"] == {
        "t": ["t0-delta", "t0"],
        "u": ["u0", "u0+delta"],
        "mx": ["mx0", "mx0+delta/2"],
        "horizontal_wall_support": ["my", "my+4*delta"],
        "derivative_facts": ["0<du/dw<1", "-1/2<dt/dw<0"],
    }
    assert quadratic_from_record(audit["gamma_lower"]).sign() > 0
    assert first_separator["required_gamma_lower"] == "3/100"
    assert quadratic_from_record(first_separator["r1_nonnegative_margin"]).sign() > 0
    assert Fraction(first_separator["r1_negative_margin"]) == Fraction(1, 25)

    # At the production increment 7/2000 the legacy independent parameter
    # box loses the threaded-boundary tangent correlation.  The correlated
    # range checker proves the actual inequality; pin this failure so the
    # legacy kernel cannot accidentally be mistaken for the theorem driver.
    with pytest.raises(AssertionError, match="threaded lower outside"):
        perturbation.audit_angle_domain()


def test_hplus_stability_uses_exact_identities_and_endpoint_signs() -> None:
    identities = perturbation.audit_hplus_identities()
    endpoint_audit = perturbation.audit_nonstrict_endpoint()

    assert identities == {
        "phi_at_least_psi": (
            "G=-(1-sin(phi))*cos(phi-psi)-sin(phi-psi)*(u*cos(phi)+t*sin(phi))"
        ),
        "phi_at_most_psi": ("G(t)-G(t0)=2*(t-t0)*sin(psi-phi)*sin(theta)"),
    }
    assert endpoint_audit.count == 6
    assert endpoint_audit.negative_count == 4
    assert endpoint_audit.zero_count == 2
    assert endpoint_audit.largest_upper.sign() == 0


def test_owner_axis_ledger_explicitly_maps_80_cases_to_44() -> None:
    ledger = perturbation.audit_owner_pruning_ledger()

    assert ledger["endpoint_checker_kind"] == ("s17_green_l1_upper_owner_pruning_v1")
    assert ledger["endpoint_transcript_sha256"] == (
        "caa94aae6a7298d99c48f2113e464238e198e6a2a9b36a5628e133ad23440bed"
    )
    assert ledger["input_exact_cases"] == 80
    assert ledger["eliminated_exact_cases"] == 36
    assert ledger["remaining_exact_cases"] == 44
    assert ledger["eliminated_families"] == {
        "owner_sign_f_or_g_positive": 20,
        "unit_neighbour_m_positive_p13_3": 8,
        "angle_incompatible_m_positive_p13_0": 2,
        "unit_neighbour_f_negative_p13_0": 2,
        "prior_weak_h_positive_family": 4,
    }
    assert ledger["remaining_families"] == {
        "m_negative": 10,
        "f_negative_p13_3": 8,
        "g_negative": 10,
        "h_negative": 10,
        "h_positive_fa_e": 6,
    }
    angle_interval = ledger["perturbed_angle_fact"]["interval"]
    assert quadratic_from_record(angle_interval["lower"]).sign() > 0
