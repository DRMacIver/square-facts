from __future__ import annotations

import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_deformed_classification as classification  # noqa: E402


def test_deformed_classification_exact_audit_has_pinned_reserves() -> None:
    summary = classification.run_audit()

    assert 0.0029630 < float(summary.eta) < 0.0029631
    assert float(summary.top_chord_lower) > 0.9940738
    assert float(summary.top_chord_wall_gap_reserve) > 0.01573
    assert float(summary.top_chord_short_gap_reserve) > 0.50411
    assert 1.0200 < float(summary.defect_squared_length) < 1.0201
    assert summary.unit_edge_count == 17
    assert summary.defect_edge_count == 6
    assert summary.face_count == 18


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
