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


def test_wall_normalized_effective_lower_bound_encoding() -> None:
    summary = effective.run_wall_normalized_audit()

    assert summary.variable_count == 66
    assert summary.equality_count == 17
    assert summary.inequality_count == 252
    assert summary.polynomial_count == 269
    assert summary.pair_count == 136
    assert summary.order_inequality_count == 16
    assert summary.maximum_constraint_degree == 2
    assert summary.maximum_constraint_coefficient == 150
    assert summary.objective_degree == 2
    assert summary.objective_maximum_coefficient == 112
    assert summary.tilde_height == 670
    assert summary.jpt_base == 670 * 2**37
    assert summary.jpt_exponent == 66 * 2**132
    assert summary.jpt_power_of_two_exponent == 2442 * 2**132
    assert summary.root_difference_denominator_bound == 1938
    assert summary.dyadic_increment_exponent == 3102 * 2**132 + 11


def test_component_chamber_effective_lower_bound_encoding() -> None:
    summary = effective.run_component_chamber_audit()

    assert summary.variable_count == 66
    assert summary.equality_count == 17
    assert summary.inequality_count == 219
    assert summary.polynomial_count == 236
    assert summary.pair_count == 136
    assert summary.order_inequality_count == 16
    assert summary.maximum_constraint_degree == 2
    assert summary.maximum_constraint_coefficient == 150
    assert summary.objective_degree == 2
    assert summary.objective_maximum_coefficient == 112
    assert summary.tilde_height == 604
    assert summary.jpt_base == 604 * 2**37
    assert summary.jpt_exponent == 66 * 2**132


def test_stationary_effective_lower_bound_encoding() -> None:
    summary = effective.run_stationary_audit()

    assert summary.variable_count == 65
    assert summary.equality_count == 17
    assert summary.inequality_count == 219
    assert summary.polynomial_count == 236
    assert summary.pair_count == 136
    assert summary.order_inequality_count == 16
    assert summary.maximum_constraint_degree == 2
    assert summary.maximum_constraint_coefficient == 150
    assert summary.objective_degree == 2
    assert summary.objective_maximum_coefficient == 112
    assert summary.tilde_height == 602
    assert summary.jpt_base == 602 * 2**36 * effective.sp.sqrt(2)
    assert summary.jpt_exponent == 65 * 2**130
    assert summary.dyadic_increment_exponent == 2990 * 2**130 + 11


def test_stationary_substitution_satisfies_vertex_equality() -> None:
    for left_contact, bottom_contact, top_contact in (
        (0, 1, 2),
        (0, 0, 1),
        (0, 1, 0),
    ):
        substitutions = effective.stationary_contact_substitutions(
            left_contact, bottom_contact, top_contact
        )
        _, xs, _, aa, bb = effective.variables()
        stationary_row = (
            2 * (xs[top_contact] - xs[bottom_contact])
            + 17
            * (
                aa[top_contact]
                - bb[top_contact]
                + aa[bottom_contact]
                - bb[bottom_contact]
            )
        )
        assert effective.sp.expand(stationary_row.subs(substitutions)) == 0
        assert len(substitutions) == 4


def test_multiple_active_alternatives_are_smaller_encodings() -> None:
    fourth_wall = effective.run_four_wall_audit()
    axis_interior, axis_endpoint = effective.run_axis_aligned_audit()

    assert fourth_wall.variable_count == 65
    assert fourth_wall.equality_count == 17
    assert fourth_wall.inequality_count == 218
    assert fourth_wall.polynomial_count == 235
    assert fourth_wall.maximum_constraint_degree == 2
    assert fourth_wall.maximum_constraint_coefficient == 150
    assert fourth_wall.tilde_height == 600

    assert axis_interior.variable_count == 64
    assert axis_interior.equality_count == 16
    assert axis_interior.inequality_count == 219
    assert axis_interior.polynomial_count == 235
    assert axis_interior.maximum_constraint_degree == 2
    assert axis_interior.maximum_constraint_coefficient == 150
    assert axis_interior.tilde_height == 598

    assert axis_endpoint.variable_count == 64
    assert axis_endpoint.equality_count == 16
    assert axis_endpoint.inequality_count == 218
    assert axis_endpoint.polynomial_count == 234
    assert axis_endpoint.maximum_constraint_degree == 2
    assert axis_endpoint.maximum_constraint_coefficient == 150
    assert axis_endpoint.tilde_height == 596


def test_proposition_ten_dyadic_hierarchy() -> None:
    rungs = effective.run_proposition_ten_audit()

    assert tuple(rung.name for rung in rungs) == (
        "generic",
        "three_wall",
        "component_chamber",
        "rigid_rotation",
    )
    assert tuple(rung.maximizing_active_count for rung in rungs) == (
        46,
        44,
        44,
        43,
    )
    assert tuple(rung.objective_gap_exponent for rung in rungs) == (
        176_022_407_908_087_450_858_865_673_245_812_464,
        6_334_404_415_821_882_573_827_901_770_061_149,
        6_292_208_408_982_331_820_914_161_484_136_543,
        2_069_535_262_282_956_258_118_913_926_535_983,
    )
    assert tuple(rung.additive_increment_exponent for rung in rungs) == tuple(
        rung.objective_gap_exponent + 11 for rung in rungs
    )
    assert all(
        rungs[index + 1].additive_increment_exponent
        < rungs[index].additive_increment_exponent
        for index in range(len(rungs) - 1)
    )

    dominated = effective.run_dominated_case_proposition_audit()
    assert tuple(rung.name for rung in dominated) == (
        "fourth_wall",
        "axis_aligned_interior",
        "axis_aligned_endpoint",
    )
    assert tuple(rung.objective_gap_exponent for rung in dominated) == (
        2_069_089_126_257_163_024_134_372_858_562_229,
        682_689_318_248_473_135_768_145_571_947_394,
        682_540_560_219_359_909_930_123_014_549_190,
    )
    assert all(
        rung.additive_increment_exponent
        < rungs[-1].additive_increment_exponent
        for rung in dominated
    )
