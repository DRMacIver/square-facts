import json
import sys
from fractions import Fraction
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_defect_charge_ledger as ledger  # noqa: E402


def test_exact_qsqrt2_graph_has_expected_39_edges() -> None:
    ledger.validate_cohit_graph()
    points = ledger.exact_green_points()
    adjacency = ledger.cohit_graph()
    assert len(points) == 16
    assert ledger.neighbours(adjacency) == ledger.EXPECTED_NEIGHBOURS
    assert sum(mask.bit_count() for mask in adjacency) // 2 == 39
    assert adjacency[1] & (1 << 2)
    assert adjacency[13] & (1 << 14)


def test_exact_radical_sign_comparison_covers_both_mixed_signs() -> None:
    assert ledger.q2_nonnegative((Fraction(-1), Fraction(1)))
    assert not ledger.q2_nonnegative((Fraction(1), Fraction(-1)))
    assert ledger.q2_nonnegative((Fraction(3), Fraction(-2)))
    assert not ledger.q2_nonnegative((Fraction(-3), Fraction(2)))
    assert ledger.q2_nonnegative((Fraction(0), Fraction(0)))


def test_two_p3_chains_have_exactly_24_nonempty_independent_cases() -> None:
    cases = ledger.tube_cases()
    assert len(cases) == 24
    assert len(set(cases)) == 24
    for tubes in cases:
        for side in ("L", "R"):
            indices = sorted(int(tube[1]) for tube in tubes if tube[0] == side)
            assert all(right - left > 1 for left, right in zip(indices, indices[1:]))


def test_raw_matching_ledger_has_exactly_the_seven_expected_failures() -> None:
    results = ledger.case_results()
    assert ledger.raw_failures(results) == ledger.EXPECTED_RAW_FAILURES
    assert sum(row.raw_slot_cost < row.empty_count for row in results) == 7
    by_name = {row.name: row for row in results}
    assert by_name["L0R0"].raw_lost == (1, 2)
    assert by_name["L2R2"].raw_lost == (13, 14)
    assert by_name["L0L2R0R2"].raw_slot_cost == 2


def test_conditional_doubleton_deletions_close_all_24_cases() -> None:
    results = ledger.case_results()
    assert ledger.refined_failures(results) == ()
    assert all(row.refined_slot_cost >= row.empty_count for row in results)
    by_name = {row.name: row for row in results}
    assert by_name["L0R0"].refined_slot_cost == 2
    assert by_name["L2R2"].refined_slot_cost == 2
    assert by_name["L0L2R0R2"].refined_slot_cost == 4


def test_deleting_doubleton_edge_preserves_third_point_pair_options() -> None:
    base = ledger.cohit_graph()
    for tubes, deleted in (
        (("L0",), (1, 2)),
        (("R2",), (13, 14)),
    ):
        edges = ledger.removed_collision_edges(tubes)
        assert edges == (deleted,)
        refined = ledger.adjacency_without(edges)
        left, right = deleted
        assert not refined[left] & (1 << right)
        for third in range(16):
            if third in deleted:
                continue
            if base[left] & (1 << third) and base[right] & (1 << third):
                assert refined[left] & (1 << third)
                assert refined[right] & (1 << third)


def test_doubleton_deletions_need_only_the_proved_one_sided_tube() -> None:
    assert ledger.removed_collision_edges(("L0",)) == ((1, 2),)
    assert ledger.removed_collision_edges(("R2",)) == ((13, 14),)
    assert ledger.removed_collision_edges(("L0", "R2")) == (
        (1, 2),
        (13, 14),
    )
    assert ledger.removed_collision_edges(("R0", "L2")) == ()


def test_text_and_json_reports_are_deterministic_and_complete() -> None:
    text = ledger.render_text()
    assert text == ledger.render_text()
    assert text.startswith("cohit_edges=39 cases=24\n")
    assert ("raw_failures=L0R0,L0R0R2,L2R2,L2R0R2,L0L2R0,L0L2R2,L0L2R0R2\n") in text
    assert text.endswith("refined_failures=none\n")

    rendered_json = ledger.render_json()
    assert rendered_json == ledger.render_json()
    data = json.loads(rendered_json)
    assert data["kind"] == ledger.KIND
    assert data["cohit_edge_count"] == 39
    assert data["case_count"] == 24
    assert data["raw_failures"] == list(ledger.EXPECTED_RAW_FAILURES)
    assert data["refined_failures"] == []
    assert len(data["cases"]) == 24
