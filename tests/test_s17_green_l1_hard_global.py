import functools
import sys
from fractions import Fraction
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_l1_hard_global as hard_global  # noqa: E402


@functools.lru_cache(maxsize=None)
def audited_case(
    family: str, order: str
) -> hard_global.CaseSummary:
    return hard_global.audit_case(family, order)


def test_manifest_covers_all_24_global_family_order_cases() -> None:
    assert hard_global.FAMILIES == ("ff", "ef", "fg", "eg")
    assert hard_global.ORDERS == ("fad", "fda", "afd", "adf", "dfa", "daf")
    assert set(hard_global.EXPECTED_DEGREES) == set(hard_global.FAMILIES)
    assert all(
        set(by_order) == set(hard_global.ORDERS)
        for by_order in hard_global.EXPECTED_DEGREES.values()
    )
    assert len(hard_global.FAMILIES) * len(hard_global.ORDERS) == 24
    assert hard_global.OUTSIDE_BRANCH_MULTIPLICITIES == {
        "ff": 6,
        "ef": 6,
        "fg": 1,
        "eg": 1,
    }
    assert hard_global.OUTSIDE_BRANCH_CHOICES_COVERED == 14


def test_subdivision_manifest_is_fixed_and_rational() -> None:
    assert set(hard_global.PATCH_BOXES) == {
        ("ff", "adf"),
        ("ff", "daf"),
        ("ef", "adf"),
        ("ef", "daf"),
        ("fg", "dfa"),
        ("fg", "daf"),
        ("eg", "dfa"),
        ("eg", "daf"),
    }
    assert hard_global.PATCH_BOXES[("ef", "adf")] == (
        (
            hard_global.UNIT_INTERVAL,
            (Fraction(0), Fraction(1, 2)),
            hard_global.UNIT_INTERVAL,
        ),
        (
            hard_global.UNIT_INTERVAL,
            (Fraction(1, 2), Fraction(3, 4)),
            hard_global.UNIT_INTERVAL,
        ),
        (
            hard_global.UNIT_INTERVAL,
            (Fraction(3, 4), Fraction(1)),
            hard_global.UNIT_INTERVAL,
        ),
    )


def test_threaded_domain_and_psi_zero_geometry_are_exact() -> None:
    assert hard_global.validate_threaded_domain_bridge() == (
        hard_global.HALF_ANGLE_LOWER,
        hard_global.HALF_ANGLE_UPPER,
    )
    boundary = hard_global.psi_zero_boundary_check()
    assert boundary.d_neighbour_w_upper == -hard_global.sp.Rational(1, 2)
    assert boundary.carrier_w_lower == -hard_global.sp.Rational(1, 2)
    assert boundary.bottom_required_height == 1
    assert boundary.height_slack == hard_global.pruning.QuadraticCoefficient(
        Fraction(-3, 2), Fraction(1)
    )
    assert boundary.height_slack.is_negative()


def test_ff_dfa_has_only_the_exact_impossible_boundary_edge() -> None:
    summary = audited_case("ff", "dfa")

    assert summary.degrees == (10, 4, 2)
    assert summary.patch_count == 1
    assert summary.zero_indices == tuple((index, 0, 2) for index in range(11))
    assert summary.largest_coefficient.sign() == 0
    assert summary.strict_for_positive_psi


def test_ef_adf_three_box_cover_is_strict() -> None:
    summary = audited_case("ef", "adf")

    assert summary.degrees == (10, 8, 4)
    assert summary.patch_count == 3
    assert summary.coefficient_count == 3 * 11 * 9 * 5
    assert summary.zero_indices == ()
    assert summary.largest_coefficient.is_negative()
    assert summary.strict_for_positive_psi
