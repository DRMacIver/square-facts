import json
import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_boundary_charge_ledger as boundary  # noqa: E402
import s17_green_near_triangulation as geometry  # noqa: E402


def test_carrier_list_is_17_unit_mesh_edges_plus_six_wall_pairs() -> None:
    unit_edges = tuple(
        edge
        for edge in sorted(geometry.triangulation_edges())
        if geometry.squared_distance(edge) == 1
    )
    assert len(unit_edges) == 17
    assert boundary.CARRIER_EDGES[:17] == unit_edges
    assert boundary.CARRIER_EDGES[17:] == (
        (0, 4),
        (4, 8),
        (8, 12),
        (3, 7),
        (7, 11),
        (11, 15),
    )


def test_only_six_intersecting_carrier_pairs_are_allowed() -> None:
    assert boundary.SHARING_PAIRS == (
        ((1, 2), (2, 3)),
        ((4, 5), (5, 6)),
        ((9, 10), (10, 11)),
        ((12, 13), (13, 14)),
        ((2, 3), (3, 7)),
        ((8, 12), (12, 13)),
    )
    for left in boundary.CARRIER_EDGES:
        for right in boundary.CARRIER_EDGES:
            if left >= right or set(left).isdisjoint(right):
                continue
            assert boundary.carrier_compatible(left, right) == (
                frozenset((left, right)) in boundary.ALLOWED_INTERSECTIONS
            )


def test_over_permissive_carrier_enumeration_has_pinned_size() -> None:
    cases = boundary.carrier_cases()
    assert len(cases) == boundary.EXPECTED_CARRIER_SET_COUNT == 10_339
    assert max(len(case.edges) for case in cases) == 10
    assert all(case.unused_mask.bit_count() >= len(case.edges) for case in cases)
    assert len({case.edges for case in cases}) == len(cases)
    assert all(
        boundary.carrier_compatible(left, right)
        for case in cases
        for index, left in enumerate(case.edges)
        for right in case.edges[index + 1 :]
    )


def test_closed_doubleton_conflicts_use_one_tube_and_one_carrier() -> None:
    assert boundary.closed_doubleton_conflicts(("L0",), ((1, 2),)) == (
        True,
        False,
    )
    assert boundary.closed_doubleton_conflicts(("R2",), ((13, 14),)) == (
        False,
        True,
    )
    assert boundary.closed_doubleton_conflicts(("L0", "R2"), ((1, 2), (13, 14))) == (
        True,
        True,
    )
    assert boundary.closed_doubleton_conflicts(("R0", "L2"), ((1, 2),)) == (
        False,
        False,
    )


def test_forced_unused_points_receive_no_matching_discount() -> None:
    unused = boundary.endpoint_mask((1, 2))
    assert boundary.minimum_slot_cost((), unused) == 2
    assert boundary.minimum_slot_cost(("L0",), unused) == 2
    assert boundary.minimum_slot_cost(("R0",), unused) == 2


def test_full_boundary_ledger_has_no_unexplained_failure() -> None:
    summary = boundary.run_audit()
    assert summary.combined_row_count == 258_475
    assert summary.invalid_conflict_count == 74_600
    assert summary.valid_row_count == 183_875
    assert summary.raw_failure_count == 286
    assert summary.failure_counts == boundary.FailureCounts(68, 68, 150, 0)
    assert summary.minimum_valid_reserve == 0


def test_text_and_json_reports_are_deterministic(monkeypatch, capsys) -> None:
    text = boundary.render_text()
    assert text == boundary.render_text()
    assert text.startswith("carrier_edges=23 sharing_pairs=6 carrier_sets=10339\n")
    assert (
        "raw_failures=286 left_only=68 right_only=68 both=150 unexplained=0\n" in text
    )
    assert text.endswith("minimum_valid_reserve=0\n")

    data = json.loads(boundary.render_json())
    assert data["kind"] == boundary.KIND
    assert data["failure_counts"]["unexplained"] == 0

    monkeypatch.setattr(sys, "argv", ["s17_green_boundary_charge_ledger.py"])
    boundary.main()
    assert capsys.readouterr().out == text
