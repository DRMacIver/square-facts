import functools
import sys
from fractions import Fraction
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_l1_escape_a_fminus as escape_a  # noqa: E402


@functools.lru_cache(maxsize=None)
def audited_case(fa_kind: str, order: str) -> escape_a.CaseSummary:
    return escape_a.audit_case(fa_kind, order)


def test_manifest_covers_both_separator_families_and_all_six_orders() -> None:
    assert escape_a.FA_KINDS == ("e", "f")
    assert escape_a.ORDERS == ("fad", "fda", "afd", "adf", "dfa", "daf")
    assert escape_a.WALL_ORDERS == ("fda", "dfa", "daf")
    assert set(escape_a.EXPECTED_DEGREES) == set(escape_a.FA_KINDS)
    assert all(
        set(by_order) == set(escape_a.ORDERS)
        for by_order in escape_a.EXPECTED_DEGREES.values()
    )
    assert escape_a.RAW_OUTSIDE_BRANCH_CHOICES_COVERED == 12
    assert escape_a.PRUNED_BRANCH_CHOICES_REMOVED == 4


def test_denominator_and_threaded_domain_bridges_are_exact() -> None:
    escape_a.validate_denominator_factors()
    assert escape_a.validate_threaded_domain_bridge() == (
        escape_a.HALF_ANGLE_LOWER,
        escape_a.HALF_ANGLE_UPPER,
    )


def test_both_wall_cases_have_only_the_pinned_cosine_zero_face() -> None:
    e_case = audited_case("e", "fda")
    f_case = audited_case("f", "fda")

    assert e_case.degrees == (10, 8, 4)
    assert f_case.degrees == (10, 6, 2)
    assert e_case.zero_indices == escape_a.WEAK_ZERO_INDICES["e"]
    assert f_case.zero_indices == escape_a.WEAK_ZERO_INDICES["f"]
    assert len(e_case.zero_indices) == 55
    assert len(f_case.zero_indices) == 33
    assert e_case.largest_coefficient.sign() == 0
    assert f_case.largest_coefficient.sign() == 0
    assert e_case.strict_on_geometric_domain
    assert f_case.strict_on_geometric_domain


def test_adjacent_formula_strictly_covers_the_wall_corner() -> None:
    cases = tuple(
        audited_case(fa_kind, order)
        for fa_kind in escape_a.FA_KINDS
        for order in (escape_a.WEAK_ORDER, escape_a.ADJACENT_ORDER)
    )
    handoff = escape_a.boundary_handoff_check(cases)

    assert handoff.weak_order == "fda"
    assert handoff.adjacent_order == "fad"
    assert handoff.weak_cube_axis == 1
    assert handoff.weak_cube_endpoint == Fraction(1)
    assert handoff.carrier_half_angles == (1, 1)
    assert handoff.cosine_psi == 0
    assert handoff.adjacent_support_w == Fraction(1, 2)
    assert handoff.weak_zero_counts == (55, 33)
    assert handoff.adjacent_cases_strict
