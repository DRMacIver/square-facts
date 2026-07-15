import functools
import sys
from fractions import Fraction
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_upper_middle_correlated_range as correlated  # noqa: E402
import s17_green_upper_middle_perturbation as base  # noqa: E402


EXPECTED_TRANSCRIPT_SHA256 = (
    "516d190361d57d9f5d8774afc40203b301cd2361cfdad455337fcb6beca73cbd"
)


@functools.lru_cache(maxsize=1)
def generated_certificate() -> dict[str, object]:
    return correlated.generate_certificate()


def quadratic_from_record(record: dict[str, object]) -> correlated.Q:
    exact = record["exact"]
    assert isinstance(exact, dict)
    return correlated.Q(
        Fraction(exact["rational"]),
        Fraction(exact["sqrt2"]),
    )


def interval_lower(record: dict[str, object]) -> correlated.Q:
    lower = record["lower"]
    assert isinstance(lower, dict)
    return quadratic_from_record(lower)


def test_symbolic_threaded_boundary_correlation_repairs_the_box_plateau() -> None:
    identities = correlated.audit_symbolic_correlations()
    assert identities == {
        "scaffold": "p=sqrt(2-w^2), t=(p-w)/2, u=(p+w)/2, a=1-u",
        "boundary": "F_z=(a+1)z^2-2tz+(1-a)",
        "derivative": (
            "dF_z/dw=(1-z^2)(1-w/p)/2+z(1+w/p)>0 "
            "for -1<w<0 and 0<z<1"
        ),
        "owner_identity": "t^2-a*u=a>0",
    }

    production_delta = base.DELTA
    with correlated.installed_range():
        audit = correlated.audit_correlated_angle_domain()
        assert base.DELTA == Fraction(1, 10_000)
    assert base.DELTA == production_delta

    discarded = audit["discarded_independent_box"]
    assert isinstance(discarded, dict)
    # Both old independent interval signs fail at the widened range; the
    # certificate must therefore be using the exact monotonic correlation.
    assert interval_lower(discarded["lower_endpoint"]).sign() < 0
    assert interval_lower(discarded["upper_endpoint"]).sign() < 0

    endpoints = audit["outer_tangent_endpoints"]
    assert isinstance(endpoints, dict)
    assert endpoints["monotonicity"] == "strictly increasing in delta"
    assert quadratic_from_record(endpoints["endpoint_lower_value"]).sign() > 0
    assert quadratic_from_record(endpoints["endpoint_upper_value"]).sign() > 0


def test_correlated_range_certificate_closes_all_upper_middle_families() -> None:
    certificate = generated_certificate()
    assert certificate["kind"] == "s17_green_upper_middle_correlated_range_v1"
    assert certificate["status"] == "certified"
    assert certificate["delta_interval"] == ["0", "1/10000"]
    assert certificate["shared_target_changed"] is False
    assert certificate["claims"] == [
        "L1 hole implies p9 lost or p12 lost",
        "R1 hole implies p6 lost or p3 lost",
    ]

    strict = certificate["strict_certificates"]
    assert isinstance(strict, dict)
    expected_counts = {
        "structural": 38,
        "weak_p_support": 6,
        "weak_contradiction": 6,
        "projection": 42,
    }
    for family, count in expected_counts.items():
        record = strict[family]
        assert isinstance(record, dict)
        assert record["charts"] == count
        assert record["negative_charts"] == count
        assert record["zero_charts"] == 0
        assert quadratic_from_record(record["largest_upper"]).sign() < 0

    assert certificate["transcript_sha256"] == EXPECTED_TRANSCRIPT_SHA256


def test_correlated_range_keeps_exact_decision_provenance() -> None:
    certificate = generated_certificate()
    assert certificate["arithmetic"] == {
        "branch_decisions": (
            "exact Q(sqrt(2)) intervals and rational Bernstein conversion"
        ),
        "correlated_scalar_decisions": "exact symbolic identities",
        "floating_point_used_for_decisions": False,
        "optimizer_used": False,
    }
    assert certificate["nonstrict_hplus"]["strict_face"] == (
        "closed equality requires W=1/2, but ownership gives W<1/2"
    )
