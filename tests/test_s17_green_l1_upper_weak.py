import functools
import sys
from fractions import Fraction
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_l1_upper_weak as upper_weak  # noqa: E402


EXPECTED_TRANSCRIPT_SHA256 = (
    "23078a0eeebfd3a50d76fa7a27f7b287b49afe68ec10f9bbd3825ceef4a833af"
)
EXPECTED_CHAMBERS = {
    "FAD": ((6, 2, 0), 21, (10, 6, 2), 231),
    "FDA": ((6, 2, 2), 63, (10, 6, 4), 385),
    "AFD": ((6, 2, 0), 21, (10, 4, 2), 165),
    "ADF": ((6, 2, 2), 63, (10, 6, 4), 385),
    "DFA": ((6, 0, 2), 21, (10, 2, 4), 165),
    "DAF": ((6, 2, 0), 21, (10, 6, 2), 231),
}


@functools.lru_cache(maxsize=1)
def generated_certificate() -> dict:
    return upper_weak.generate_certificate()


def test_exact_tangent_chart_encloses_both_threaded_roots() -> None:
    checks = upper_weak.validate_angle_domain()

    assert checks.lower_value == upper_weak.Quadratic(
        Fraction(-35313211, 100000000),
        Fraction(3121303, 12500000),
    )
    assert checks.interior_value == upper_weak.Quadratic(
        Fraction(-6, 25),
        Fraction(4, 25),
    )
    assert checks.upper_value == upper_weak.Quadratic(
        Fraction(-233408667, 1700000000),
        Fraction(20631991, 212500000),
    )
    assert checks.lower_value.sign() > 0
    assert checks.interior_value.sign() < 0
    assert checks.upper_value.sign() > 0


def test_all_six_root_bernstein_cubes_are_exactly_negative() -> None:
    certificate = generated_certificate()

    assert certificate["status"] == "certified"
    assert certificate["transcript_sha256"] == EXPECTED_TRANSCRIPT_SHA256
    assert len(certificate["chambers"]) == 6
    for chamber in certificate["chambers"]:
        order = "".join(chamber["order"])
        p_degrees, p_terms, total_degrees, total_terms = EXPECTED_CHAMBERS[order]
        assert tuple(chamber["p"]["degrees"]) == p_degrees
        assert chamber["p"]["power_term_count"] == p_terms
        assert chamber["p"]["bernstein_coefficient_count"] == p_terms
        p_maximum = upper_weak.Quadratic(
            Fraction(chamber["p"]["maximum_coefficient"]["rational"]),
            Fraction(chamber["p"]["maximum_coefficient"]["sqrt2"]),
        )
        assert p_maximum.sign() < 0
        assert tuple(chamber["m1_plus_m2"]["degrees"]) == total_degrees
        assert chamber["m1_plus_m2"]["power_term_count"] == total_terms
        assert chamber["m1_plus_m2"]["bernstein_coefficient_count"] == total_terms
        total_maximum = upper_weak.Quadratic(
            Fraction(chamber["m1_plus_m2"]["maximum_coefficient"]["rational"]),
            Fraction(chamber["m1_plus_m2"]["maximum_coefficient"]["sqrt2"]),
        )
        assert total_maximum.sign() < 0


def test_certificate_records_the_relaxation_and_eight_covered_cases() -> None:
    certificate = generated_certificate()

    assert certificate["kind"] == "s17_green_l1_upper_weak_bernstein_v1"
    assert certificate["theorem_scope"] == (
        "upper L1 middle domino; F-A axis f; A-D axis h with positive sign; "
        "p13 escape branch 3"
    )
    assert certificate["relaxations"] == [
        "drop p8 exclusion",
        "drop p10 exclusion",
        "drop second-carrier neighbour exclusion",
        "drop all wall inequalities",
    ]
    assert certificate["exact_cases_covered"] == 8
