import sys
from collections import Counter
from dataclasses import replace
from fractions import Fraction
from pathlib import Path

import pytest

sys.path.append(str(Path(__file__).resolve().parents[1] / "scripts"))

from verify_four_center_same_axis import (
    ANGLE_ORDERS,
    EXPECTED_FULL_AGGREGATE,
    EXPECTED_FULL_CASE_COUNT,
    OWNER_WORDS,
    TOUCHING_VERTICES,
    SameAxisCase,
    SameAxisCaseSummary,
    manifest,
    verify_case,
    verify_full_aggregate,
)


def test_same_axis_manifest_has_stable_cardinality_and_order() -> None:
    cases = manifest()

    assert len(cases) == EXPECTED_FULL_CASE_COUNT == 768
    assert cases[0] == SameAxisCase("LLL", (0, 0, 0, 1), (0, 1, 2, 3))
    assert cases[-1] == SameAxisCase("RRR", (0, 1, 1, 1), (3, 2, 1, 0))
    assert tuple(case.order for case in cases[:24]) == ANGLE_ORDERS
    assert Counter(case.owner_word for case in cases) == {
        owner_word: 96 for owner_word in OWNER_WORDS
    }
    assert Counter(case.vertex for case in cases) == {
        vertex: 192 for vertex in TOUCHING_VERTICES
    }
    assert Counter(case.order for case in cases) == {
        order: 32 for order in ANGLE_ORDERS
    }


def test_source_max_unsquared_certificate_is_exact_and_nonnegative() -> None:
    # LA/LA/RA, vertex 0101, order 3021 is not covered by the elementary
    # termwise common-angle criterion.  The summed source-max certificate uses
    # theta_1 and closes it at the exact minimal tensor degree.
    case = SameAxisCase("LLR", (0, 1, 0, 1), (3, 0, 2, 1))

    assert verify_case(case) == SameAxisCaseSummary(
        name="LLR/0101/3021",
        anchor_square=1,
        degrees=(1, 2, 2, 4, 6),
        coefficient_count=630,
        zero_count=17,
        minimum=Fraction(0),
        maximum=Fraction(16),
        digest="418a2d577d227bdbc9ba6b0690b44fb9e08c3f3ab19b81856dacfe4731f1feb8",
    )


def test_full_aggregate_metadata_is_stable_without_replaying_all_cases() -> None:
    assert EXPECTED_FULL_AGGREGATE.case_count == 768
    assert EXPECTED_FULL_AGGREGATE.owner_word_count == 8
    assert EXPECTED_FULL_AGGREGATE.vertex_count == 4
    assert EXPECTED_FULL_AGGREGATE.order_count == 24
    assert EXPECTED_FULL_AGGREGATE.coefficient_count == 1_388_000
    assert EXPECTED_FULL_AGGREGATE.zero_count == 19_388
    assert EXPECTED_FULL_AGGREGATE.minimum == 0
    assert EXPECTED_FULL_AGGREGATE.maximum == 32
    assert EXPECTED_FULL_AGGREGATE.digest == (
        "d972f05436c169c38fbfbb19f0b22802f9d1d934e57a3948001ea5ad5762240f"
    )
    verify_full_aggregate(EXPECTED_FULL_AGGREGATE)

    with pytest.raises(AssertionError, match="aggregate changed"):
        verify_full_aggregate(
            replace(
                EXPECTED_FULL_AGGREGATE,
                coefficient_count=EXPECTED_FULL_AGGREGATE.coefficient_count + 1,
            )
        )
