import functools
import sys
from fractions import Fraction
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_l1_upper_pruning as pruning  # noqa: E402
import s17_green_l1_upper_weak as upper_weak  # noqa: E402


EXPECTED_TRANSCRIPT_SHA256 = (
    "94da673e39ef085f53637eebca0d9b1b0de4216c295b4ce35138056de20ecde2"
)
EXPECTED_SURVIVORS = (
    ("e", 0, 0, 2),
    ("e", 3, 0, 2),
    ("e", 3, 3, 2),
    ("f", 3, 0, 2),
    ("f", 3, 3, 2),
)


@functools.lru_cache(maxsize=1)
def generated_certificate() -> dict:
    return pruning.generate_certificate()


def test_structural_chart_uses_the_exact_threaded_angle_bridge() -> None:
    checks = upper_weak.validate_angle_domain()

    assert pruning.exact.TANGENT_LOWER == Fraction(4793, 10000)
    assert pruning.exact.TANGENT_UPPER == Fraction(6753, 10000)
    assert checks.lower_value.sign() > 0
    assert checks.interior_value.sign() < 0
    assert checks.upper_value.sign() > 0


def test_exactly_five_structural_combinations_survive() -> None:
    all_combinations = pruning.all_structural_combinations()

    assert len(all_combinations) == 24
    assert pruning.SURVIVORS == EXPECTED_SURVIVORS
    assert len(set(all_combinations) - set(pruning.SURVIVORS)) == 19


def test_all_38_root_bernstein_squares_are_exactly_negative() -> None:
    certificate = generated_certificate()

    assert certificate["status"] == "certified"
    assert certificate["transcript_sha256"] == EXPECTED_TRANSCRIPT_SHA256
    assert certificate["root_chamber_count"] == 38
    assert len(certificate["chambers"]) == 38
    for chamber in certificate["chambers"]:
        assert set(chamber["margin_weights"]).issubset(
            pruning.necessary_margins(tuple(chamber["combination"]), chamber["order"])
        )
        assert all(weight > 0 for weight in chamber["margin_weights"].values())
        maximum = upper_weak.Quadratic(
            Fraction(chamber["maximum_coefficient"]["rational"]),
            Fraction(chamber["maximum_coefficient"]["sqrt2"]),
        )
        assert maximum.sign() < 0


def test_certificate_records_exact_case_accounting_and_relaxation() -> None:
    certificate = generated_certificate()

    assert certificate["kind"] == "s17_green_l1_upper_structural_pruning_v1"
    assert certificate["theorem_scope"] == (
        "upper L1 middle domino; first carrier and F-A separator only; "
        "exact p13/p10/p8 escape branches"
    )
    assert certificate["total_structural_combinations"] == 24
    assert certificate["continuations_per_combination"] == 16
    assert certificate["total_exact_cases"] == 384
    assert certificate["rejected_structural_combinations"] == 19
    assert certificate["pruned_exact_cases"] == 304
    assert certificate["surviving_combinations"] == [
        list(combination) for combination in EXPECTED_SURVIVORS
    ]
    assert certificate["surviving_exact_cases"] == 80
    assert certificate["weak_theorem_exact_cases"] == 8
    assert certificate["weak_theorem_overlap"] == 4
    assert certificate["remaining_after_both"] == 76
