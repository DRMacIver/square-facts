import functools
import sys
from pathlib import Path

import sympy as sp


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_l1_escape_a_gminus as escape_a  # noqa: E402


@functools.lru_cache(maxsize=None)
def audited_case(fa_kind: str, order: str) -> escape_a.CaseSummary:
    return escape_a.audit_case(fa_kind, order)


def test_manifest_covers_the_two_hard_escape_a_gminus_cases() -> None:
    assert escape_a.FA_KINDS == ("e", "f")
    assert escape_a.ORDERS == ("fad", "fda", "afd", "adf", "dfa", "daf")
    assert escape_a.OUTSIDE_BRANCH_PAIR == (3, 2)
    assert escape_a.PRUNED_BRANCH_CHOICES_REMOVED == 2
    assert set(escape_a.EXPECTED_DEGREES) == set(escape_a.FA_KINDS)
    assert all(
        set(by_order) == set(escape_a.ORDERS)
        for by_order in escape_a.EXPECTED_DEGREES.values()
    )


def test_both_weak_cases_have_only_the_pinned_owner_boundary_edge() -> None:
    e_case = audited_case("e", "dfa")
    f_case = audited_case("f", "dfa")

    assert e_case.degrees == (8, 2, 4)
    assert f_case.degrees == (10, 2, 4)
    assert e_case.zero_indices == escape_a.WEAK_ZERO_INDICES["e"]
    assert f_case.zero_indices == escape_a.WEAK_ZERO_INDICES["f"]
    assert len(e_case.zero_indices) == 9
    assert len(f_case.zero_indices) == 11
    assert e_case.largest_coefficient.sign() == 0
    assert f_case.largest_coefficient.sign() == 0


def test_strict_owner_interiority_discharge_is_exact() -> None:
    cases = (audited_case("e", "dfa"), audited_case("f", "dfa"))
    boundary = escape_a.strict_owner_boundary_check(cases)

    assert boundary.weak_order == "dfa"
    assert boundary.weak_cube_coordinates == (0, 1)
    assert boundary.carrier_half_angles == (0, 1)
    assert boundary.relaxed_z == -sp.Rational(1, 2)
    assert boundary.actual_z == -sp.Rational(1, 2) + boundary.strict_owner_parameter
    assert boundary.strict_owner_parameter.is_positive is True
    assert boundary.relaxed_gaps == (0, 0)
    assert boundary.threaded_half_angle.is_positive is True
    assert boundary.actual_gaps[0] == (
        -escape_a.pruning.sine(boundary.threaded_half_angle)
        * boundary.strict_owner_parameter
    )
    assert boundary.actual_gaps[1] == -boundary.strict_owner_parameter
    assert all(gap.is_negative is True for gap in boundary.actual_gaps)
    assert boundary.weak_zero_counts == (9, 11)


def test_representative_nonboundary_chamber_is_coefficientwise_strict() -> None:
    summary = audited_case("e", "adf")

    assert summary.degrees == (8, 6, 4)
    assert summary.zero_indices == ()
    assert summary.largest_coefficient.is_negative()
    assert summary.strict_on_geometric_domain
