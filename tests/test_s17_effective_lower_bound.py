from __future__ import annotations

import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_effective_lower_bound as effective  # noqa: E402


def test_effective_lower_bound_encoding() -> None:
    summary = effective.run_audit()

    assert summary.variable_count == 69
    assert summary.equality_count == 17
    assert summary.inequality_count == 255
    assert summary.polynomial_count == 272
    assert summary.pair_count == 136
    assert summary.order_inequality_count == 16
    assert summary.maximum_constraint_degree == 2
    assert summary.maximum_constraint_coefficient == 150
    assert summary.objective_degree == 2
    assert summary.objective_maximum_coefficient == 112
    assert summary.tilde_height == 682
    assert summary.jpt_exponent == 69 * 2**138
    assert summary.jpt_power_of_two_exponent == 5313 * 2**137
    assert summary.root_difference_denominator_bound == 1938
    assert summary.dyadic_increment_exponent == 3312 * 2**138 + 11
