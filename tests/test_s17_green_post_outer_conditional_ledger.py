from __future__ import annotations

import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_post_outer_conditional_ledger as ledger  # noqa: E402


def test_post_outer_formulation_and_assumption_status() -> None:
    assert ledger.CLAUSES["R0"] == ((2, 1),)
    assert ledger.CLAUSES["L2"] == ((13, 14),)
    assert tuple(
        assumption.key for assumption in ledger.POST_OUTER_GEOMETRIC_ASSUMPTIONS
    ) == (
        "L0_R0_UNUSED_P2",
        "L2_R2_UNUSED_P13",
        "T13_EXTRA_P13_LOSS",
    )
    assert all(
        not assumption.certified_by_this_script
        for assumption in ledger.POST_OUTER_GEOMETRIC_ASSUMPTIONS
    )
    assert ledger.FINITE_INPUT_MANIFEST == {
        "same_side_incompatible_tube_pairs": (
            ("L0", "L1"),
            ("L1", "L2"),
            ("R0", "R1"),
            ("R1", "R2"),
        ),
        "closed_doubleton_deletions": {
            "L0": (1, 2),
            "R2": (13, 14),
        },
        "conditional_closed_cohit_deletion": {
            "tubes": ("L1",),
            "channels": ("T12",),
            "edge": (9, 13),
        },
        "top_tube_exclusions": {
            "T12": ("L2",),
            "T13": ("R2",),
        },
        "extra_unused_triggers": (
            (("L0", "R0"), 2),
            (("L2", "R2"), 13),
        ),
        "extra_loss_trigger": {
            "channel": "T13",
            "point": 13,
        },
    }


def test_exact_sequential_post_outer_ledger_counts() -> None:
    summary = ledger.run_audit()

    assert summary.tube_case_count == 25
    assert summary.carrier_set_count == 10_339
    assert summary.top_channel_case_count == 4
    assert summary.checked_row_counts == (366_084, 366_084, 366_084, 366_084)
    assert summary.failure_counts == (291, 123, 85, 0)
    assert summary.failure_pattern_counts == (17, 10, 6, 0)
    assert summary.minimum_reserves == (-2, -1, -1, 0)
    assert tuple(len(stage.assumed_lemma_keys) for stage in summary.stages) == (
        0,
        1,
        2,
        3,
    )


def test_command_line_report_keeps_the_conditional_status_visible(capsys) -> None:
    ledger.main()
    output = capsys.readouterr().out

    assert output.count("ASSUMED, NOT CERTIFIED HERE:") == 3
    assert "failures=291 failure_patterns=17 minimum_reserve=-2" in output
    assert "failures=0 failure_patterns=0 minimum_reserve=0" in output
    assert "assumptions until separately certified" in output
