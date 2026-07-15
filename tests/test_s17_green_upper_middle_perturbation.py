import functools
import sys
from fractions import Fraction
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_upper_middle_perturbation as perturbation  # noqa: E402


EXPECTED_TRANSCRIPT_SHA256 = (
    "fc32bb03e39c47b3cc627b61cda0a7ce73693fed450ab2140988749bf20ab67e"
)


@functools.lru_cache(maxsize=1)
def generated_certificate() -> dict[str, object]:
    return perturbation.generate_certificate()


def quadratic_from_record(record: dict[str, object]) -> perturbation.Q:
    exact = record["exact"]
    assert isinstance(exact, dict)
    return perturbation.Q(
        Fraction(exact["rational"]),
        Fraction(exact["sqrt2"]),
    )


def test_exact_deformation_and_first_separator_bridges() -> None:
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
    assert quadratic_from_record(first_separator["r1_nonnegative_margin"]).sign() > 0
    assert Fraction(first_separator["r1_negative_margin"]) == Fraction(1, 25)

    checks = perturbation.audit_angle_domain()
    assert [name for name, _interval in checks] == [
        "threaded lower outside",
        "threaded interior inside",
        "threaded upper outside",
        "p13 cap negative",
        "1-t",
        "t^2-a*u",
    ]
    assert all(interval.lo.sign() > 0 for _name, interval in checks)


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


def test_exact_interval_bernstein_certificate_closes_all_strict_charts() -> None:
    certificate = generated_certificate()
    strict = certificate["strict_certificates"]
    assert isinstance(strict, dict)

    expected_counts = {
        "structural": 38,
        "weak_p_support": 6,
        "weak_contradiction": 6,
        "projection": 42,
    }
    for family, expected_count in expected_counts.items():
        record = strict[family]
        assert isinstance(record, dict)
        assert record["charts"] == expected_count
        assert quadratic_from_record(record["largest_upper"]).sign() < 0


def test_certificate_records_both_asymmetric_local_clauses_and_provenance() -> None:
    certificate = generated_certificate()

    assert certificate["kind"] == "s17_green_upper_middle_perturbation_v1"
    assert certificate["status"] == "certified"
    assert certificate["delta_interval"] == ["0", "1/10000000000"]
    assert certificate["claims"] == [
        "L1 hole implies p9 lost or p12 lost",
        "R1 hole implies p6 lost or p3 lost",
    ]
    assert certificate["local_wall_charts"] == {
        "L1": "upper support Y0=my+eta with 0<=eta<4*delta",
        "R1": "bottom support Y0=my after reflection through p6",
        "common_interval": "my<=Y0<=my+4*delta",
    }
    assert certificate["arithmetic"] == {
        "decision_arithmetic": (
            "exact Q(sqrt(2)) intervals and rational Bernstein conversion"
        ),
        "floating_point_used_for_decisions": False,
        "optimizer_used": False,
        "display_floats_are_diagnostics_only": True,
    }
    assert certificate["nonstrict_hplus"]["strict_face"] == (
        "closed equality requires W=1/2, but ownership gives W<1/2"
    )
    assert certificate["transcript_sha256"] == EXPECTED_TRANSCRIPT_SHA256
