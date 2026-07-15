import functools
import sys
from fractions import Fraction
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_l1_upper_owner_pruning as owner  # noqa: E402


EXPECTED_TRANSCRIPT_SHA256 = (
    "caa94aae6a7298d99c48f2113e464238e198e6a2a9b36a5628e133ad23440bed"
)
EXPECTED_ELIMINATIONS = {
    "owner_sign_f_or_g_positive": 20,
    "unit_neighbour_m_positive_p13_3": 8,
    "angle_incompatible_m_positive_p13_0": 2,
    "unit_neighbour_f_negative_p13_0": 2,
    "prior_weak_h_positive_family": 4,
}
EXPECTED_REMAINING = {
    "m_negative": 10,
    "f_negative_p13_3": 8,
    "g_negative": 10,
    "h_negative": 10,
    "h_positive_fa_e": 6,
}


@functools.lru_cache(maxsize=1)
def generated_certificate() -> dict:
    return owner.generate_certificate()


def test_exact_angular_incompatibility_has_the_claimed_sign() -> None:
    certificate = generated_certificate()
    fact = certificate["exact_angle_fact"]

    assert fact["name"] == "t^2-a*u"
    assert fact["value"] == {"rational": "20/17", "sqrt2": "-8/17"}
    assert fact["sign"] == 1
    value = owner.exact.Quadratic(Fraction(20, 17), Fraction(-8, 17))
    assert value.sign() > 0


def test_five_disjoint_eliminations_leave_exactly_44_cases() -> None:
    certificate = generated_certificate()

    assert certificate["kind"] == "s17_green_l1_upper_owner_pruning_v1"
    assert certificate["status"] == "certified"
    assert certificate["transcript_sha256"] == EXPECTED_TRANSCRIPT_SHA256
    assert certificate["input_exact_cases"] == 80
    assert {
        name: family["exact_cases"]
        for name, family in certificate["eliminated_families"].items()
    } == EXPECTED_ELIMINATIONS
    assert certificate["eliminated_exact_cases"] == 36
    assert {
        name: family["exact_cases"]
        for name, family in certificate["remaining_families"].items()
    } == EXPECTED_REMAINING
    assert certificate["remaining_exact_cases"] == 44


def test_every_structural_survivor_has_exactly_one_ledger_entry() -> None:
    cases = owner.structural_survivors()

    assert len(cases) == len(set(cases)) == 80
    for case in cases:
        reason = owner.elimination(case)
        if reason is None:
            assert owner.remaining_family(case) in EXPECTED_REMAINING
        else:
            assert reason in EXPECTED_ELIMINATIONS


def test_remaining_families_have_the_pinned_axis_structure() -> None:
    remaining = [
        case for case in owner.structural_survivors() if owner.elimination(case) is None
    ]

    assert all(case.ad_sign == -1 for case in remaining if case.ad_axis != "h")
    assert all(
        case.p13_escape == 3
        for case in remaining
        if case.ad_axis == "f" and case.ad_sign == -1
    )
    assert all(
        case.fa_axis == "e"
        for case in remaining
        if case.ad_axis == "h" and case.ad_sign == 1
    )
