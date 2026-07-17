from __future__ import annotations

import builtins
import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_t12_escape_conditional_ledger as ledger  # noqa: E402


def test_complete_conditional_ledger_closes_all_four_t12_branches() -> None:
    summary = ledger.run_audit()

    assert summary.tube_case_count == 25
    assert summary.carrier_set_count == 10_339
    assert summary.top_channel_case_count == 4
    assert summary.checked_row_count == 634_562
    assert summary.branch_row_counts == (
        ("none", 263_483),
        ("p12_p13_double_singleton_escape", 102_601),
        ("p13_lost", 102_601),
        ("p13_p10_double_singleton_l1_excluded_tail", 63_276),
        ("p13_singleton_escape", 102_601),
    )
    assert summary.failure_count == 0
    assert summary.minimum_reserve == 0
    assert summary.failure_patterns == ()


def test_t12_alternatives_have_the_claimed_loss_masks() -> None:
    standard = ledger._choice_masks((), ("T12",), ledger.T12_STANDARD)
    escape = ledger._choice_masks((), ("T12",), ledger.T12_ESCAPE)
    double = ledger._choice_masks((), ("T12",), ledger.T12_DOUBLE)
    tail = ledger._choice_masks(
        (), ("T12",), ledger.T12_L1_EXCLUDED_TAIL
    )
    double_l1 = ledger._choice_masks(("L1",), ("T12",), ledger.T12_DOUBLE)

    assert standard == (1 << 13,)
    assert escape == ((1 << 12) | (1 << 10),)
    assert double == (1 << 10,)
    assert tail == (1 << 12,)
    assert double_l1 == (
        (1 << 8) | (1 << 9) | (1 << 10),
        (1 << 8) | (1 << 10) | (1 << 12),
    )


def test_escape_and_midpoint_edges_are_consumed_as_closed_exclusions() -> None:
    edges = ledger._removed_edges(
        ("L1", "R1"), ("T12",), ledger.T12_ESCAPE
    )

    assert edges == (
        (5, 9),
        (6, 10),
        (9, 13),
        (10, 14),
        (12, 13),
    )

    assert ledger._removed_edges(
        ("L1", "R1"), ("T12",), ledger.T12_DOUBLE
    ) == edges
    assert ledger._removed_edges(
        ("R1",), ("T12",), ledger.T12_L1_EXCLUDED_TAIL
    ) == ((6, 10), (10, 14), (12, 13))


def test_high_r_tail_excludes_exactly_the_l1_tube_cases() -> None:
    carrier = ledger.boundary.carrier_cases()[0]
    branch = ledger.T12_L1_EXCLUDED_TAIL
    channels = ("T12",)

    assert not ledger._compatible(
        ("L1",), channels, carrier,
        ledger._removed_edges(("L1",), channels, branch),
        branch,
    )
    assert ledger._compatible(
        (), channels, carrier,
        ledger._removed_edges((), channels, branch),
        branch,
    ) == all(
        edge not in carrier.edges
        for edge in ledger._removed_edges((), channels, branch)
    )


def test_l2_t13_trigger_marks_p13_unused() -> None:
    carrier = next(
        case for case in ledger.boundary.carrier_cases() if case.unused_mask == 0
    )

    assert ledger._unused_mask(("L2",), ("T13",), carrier) == 1 << 13
    assert ledger._choice_masks(("L2",), ("T13",), "none") == (
        1 << 14,
        (1 << 13) | (1 << 14),
    )


def test_replay_uses_no_optimizer(monkeypatch) -> None:
    original_import = builtins.__import__

    def guarded_import(name: str, *args: object, **kwargs: object) -> object:
        if name == "numpy" or name.startswith("scipy"):
            raise AssertionError(f"optimizer import during ledger replay: {name}")
        return original_import(name, *args, **kwargs)

    monkeypatch.setattr(builtins, "__import__", guarded_import)
    ledger.run_audit.cache_clear()
    summary = ledger.run_audit()

    assert summary.failure_count == 0
