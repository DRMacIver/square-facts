import sys
from pathlib import Path

import pytest
import sympy as sp


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_l1_branch_pruning as pruning  # noqa: E402


@pytest.fixture(scope="module")
def audit() -> pruning.PruningSummary:
    return pruning.run_audit()


def test_exact_pruning_replays_all_ten_bernstein_checks(
    audit: pruning.PruningSummary,
) -> None:
    assert audit.theorem_scope == (
        "lower Green L1 F--A branch pruning only; exact 192-to-64 reduction"
    )
    assert audit.half_angle_box == (
        sp.Rational(47, 100),
        sp.Rational(169, 250),
    )
    assert tuple(check.name for check in audit.check_summaries) == (
        "af:f_p6_1",
        "af:f_p1_1",
        "af:e_p1_1",
        "af:e_p3_p6_1",
        "fa:f_p6_1",
        "fa:f_p1_1",
        "fa:e_p1_1",
        "fa:e_p3_p6_1",
        "f_p1_0_p6_2_phi_low",
        "f_p1_0_p6_2_phi_high",
    )
    assert len(audit.check_summaries) == 10
    assert all(
        check.largest_coefficient.is_negative()
        for check in audit.check_summaries
    )
    patches = {check.name: check.patch_count for check in audit.check_summaries}
    assert patches[pruning.SPECIAL_PATCH_CHECK] == 5
    assert all(
        count == 1
        for name, count in patches.items()
        if name != pruning.SPECIAL_PATCH_CHECK
    )


def test_pruning_leaves_exactly_sixty_four_of_192_branches(
    audit: pruning.PruningSummary,
) -> None:
    assert audit.fa_f_survivors == ((3, 2),)
    assert audit.fa_e_survivors == ((0, 1), (0, 2), (3, 2))
    assert audit.original_branch_count == 192
    assert audit.surviving_branch_count == 64
    assert pruning.survivor_count() == 64
    assert 64 == (1 + 3) * 2 * 4 * 2

