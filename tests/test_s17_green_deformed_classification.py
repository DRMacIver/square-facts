from __future__ import annotations

import sys
from fractions import Fraction
from pathlib import Path

import pytest
import sympy as sp


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_deformed_classification as classification  # noqa: E402


def test_deformed_classification_exact_audit_has_pinned_reserves() -> None:
    summary = classification.run_audit()

    assert 0.0104035 < float(summary.eta) < 0.0104036
    assert 0.92461 < float(summary.top_row_depth) < 0.92462
    assert float(summary.side_wall_reach_reserve) > 0.0210
    assert float(summary.top_chord_lower) > 0.9791
    assert float(summary.top_chord_short_gap_reserve) > 0.4869
    assert 1.0155 < float(summary.defect_squared_length) < 1.0156
    assert summary.unit_edge_count == 17
    assert summary.defect_edge_count == 6
    assert summary.face_count == 18


def test_piecewise_side_wall_section_lemma_and_ceiling_are_exact() -> None:
    audit = classification.audit_side_wall_section_lemma()

    assert sp.simplify(
        audit.sharp_depth_threshold**2
        - (5 * sp.sqrt(5) - 11) / 2
    ) == 0
    assert 0.30028 < float(audit.sharp_depth_threshold) < 0.30029
    assert audit.proposed_lower_counterexample < 1
    assert sp.simplify(
        audit.depth_ceiling_increment
        - (
            -11 * sp.sqrt(2) / 17
            + sp.Rational(15, 34)
            + 3 * sp.sqrt(51 - 12 * sp.sqrt(2)) / 34
        )
    ) == 0
    assert 0.04081 < float(audit.depth_ceiling_increment) < 0.04082
    assert float(audit.mx_ceiling_increment) > 0.1148
    assert audit.mx_at_depth_ceiling < 1


@pytest.mark.parametrize(
    "delta",
    (Fraction(1, 200), Fraction(1, 100)),
)
def test_correlated_side_wall_audit_outlives_the_independent_chord_bound(
    delta: Fraction,
) -> None:
    audit = classification.audit_top_side_wall(delta)

    assert audit.delta == sp.Rational(delta.numerator, delta.denominator)
    assert audit.top_row_depth > classification.SIDE_WALL_SECTION_DEPTH
    assert audit.top_row_depth < 1
    assert audit.side_wall_reach_reserve > 0
    if delta == Fraction(1, 100):
        assert audit.old_independent_wall_reserve < 0


def test_top_boundary_equality_cases_distinguish_mesh_and_channel_contacts() -> None:
    cases = classification.EQUALITY_CASES

    assert cases["top_central_length_one"].startswith("old axis-aligned mesh")
    assert cases["top_cap_positive_clearance"] == "T12 or T13"
    assert "limiting T12 or T13" in cases["top_cap_zero_clearance"]
    assert "not a mesh carrier" in cases["top_cap_zero_clearance"]


def test_closed_boundary_point_cases_are_all_routed() -> None:
    cases = classification.EQUALITY_CASES

    assert cases["bottom_central_length_one"].startswith("old axis-aligned")
    assert "wall-diamond" in cases["bottom_cap_length_one"]
    assert "wall-diamond" in cases["side_length_t"]
    assert cases["inner_unit_thread"] == "old mesh carrier"
    assert cases["inner_long_thread"] == "old proper defect tube"
