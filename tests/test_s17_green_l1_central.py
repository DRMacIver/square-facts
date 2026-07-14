import sys
from pathlib import Path

import sympy as sp


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_l1_central as central  # noqa: E402
import s17_green_l1_eg_central as eg  # noqa: E402


def test_main_audit_pins_the_central_hard_branch_scope_and_grids() -> None:
    summary = central.run_audit()

    assert summary.theorem_scope == (
        "hard lower L1 branch only; central singleton half-angle box; "
        "f/f, e/f, and f/g separator families"
    )
    assert summary.half_angle_box == (
        sp.Rational(47, 100),
        sp.Rational(169, 250),
    )
    assert summary.common_coefficient_count == 10
    assert summary.ff_alignment_grid_shapes == ((4, 4), (4, 4))
    assert summary.ef_grid_shapes == ((9, 3), (9, 7))
    assert summary.fg_grid_shapes == ((9, 5), (9, 5))
    assert (
        sp.simplify(
            summary.largest_noncommon_coefficient
            - central.LARGEST_NONCOMMON_COEFFICIENT
        )
        == 0
    )
    assert central.negative(summary.largest_noncommon_coefficient)


def test_common_angle_quartic_has_the_two_pinned_positive_rows() -> None:
    rows = central.common_angle_check()

    assert rows == central.COMMON_BERNSTEIN_ROWS
    assert all(central.positive(value) for row in rows for value in row)


def test_eg_manifest_covers_all_six_orders_and_three_degree_classes() -> None:
    assert eg.ORDER_NAMES == ("fad", "fda", "afd", "adf", "dfa", "daf")
    assert {value[0] for value in eg.EXPECTED_SUMMARIES.values()} == {
        (10, 8, 4),
        (10, 6, 4),
        (10, 6, 2),
    }
    assert central.negative(eg.LARGEST_A)
    assert central.negative(eg.LARGEST_B)
    assert "hard lower L1 branch only" in eg.THEOREM_SCOPE


def test_one_exact_eg_order_replays_a_trivariate_bernstein_class() -> None:
    summary = eg.audit_order("adf")

    assert summary.theorem_scope == eg.THEOREM_SCOPE
    assert summary.order == "adf"
    assert summary.degrees == (10, 6, 2)
    assert summary.coefficient_count == 231
    assert sp.simplify(summary.largest_coefficient - eg.LARGEST_B) == 0
    assert central.negative(summary.largest_coefficient)
