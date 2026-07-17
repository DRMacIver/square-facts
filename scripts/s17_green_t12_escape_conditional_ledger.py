#!/usr/bin/env python3
"""Audit the exact finite ledger for the repaired T12 endpoint branch.

This script proves only a finite implication.  It assumes the geometric
packages listed in ``FINITE_INPUT_MANIFEST`` and checks every compatible tube,
top-channel, and conservative carrier case.  In the T12 case it checks four
alternatives separately:

* p13 is lost; or
* p13 has a singleton owner, while p12 and p10 are lost and that owner excludes
  a closed co-hit square containing p10 and p14; or
* p12 and p13 both have canonical singleton owners, while p10 is lost and the
  p13 owner excludes a closed co-hit square containing p10 and p14.  If L1 is
  also selected, the double-singleton geometry additionally loses p8; or
* p13 and p10 both have their canonical singleton owners, p12 is lost, and the
  high-angle tail geometry excludes L1.  The p13 owner still excludes a closed
  co-hit square containing p10 and p14.

The generic defect-midpoint theorem deletes the endpoint co-hit edge of every
selected tube.  Only the R1 deletion of (p6,p10) is essential for this ledger,
but the manifest records the complete geometric theorem.  No optimization or
floating-point arithmetic is used here.
"""

from __future__ import annotations

import functools
import itertools
from collections import Counter
from dataclasses import dataclass
from typing import Iterable

import s17_green_boundary_charge_ledger as boundary
import s17_green_defect_charge_ledger as tube


Carrier = tuple[int, int]
FailurePatternKey = tuple[tuple[str, ...], tuple[str, ...], str]


CLAUSES: dict[str, tuple[tuple[int, ...], ...]] = {
    "L0": ((1,),),
    "L1": ((9, 12),),
    "L2": ((13, 14),),
    "R0": ((2, 1),),
    "R1": ((6, 3),),
    "R2": ((14,),),
}


@dataclass(frozen=True)
class TopChannelPackage:
    lost_point: int
    closed_cohit_edge: Carrier
    excluded_tube: str


TOP_PACKAGES = {
    "T12": TopChannelPackage(13, (12, 13), "L2"),
    "T13": TopChannelPackage(14, (13, 14), "R2"),
}
TOP_CHANNEL_CASES = ((), ("T12",), ("T13",), ("T12", "T13"))
T12_STANDARD = "p13_lost"
T12_ESCAPE = "p13_singleton_escape"
T12_DOUBLE = "p12_p13_double_singleton_escape"
T12_L1_EXCLUDED_TAIL = "p13_p10_double_singleton_l1_excluded_tail"

TUBE_ENDPOINT_EDGES: dict[str, Carrier] = {
    "L0": (1, 5),
    "L1": (5, 9),
    "L2": (9, 13),
    "R0": (2, 6),
    "R1": (6, 10),
    "R2": (10, 14),
}

FINITE_INPUT_MANIFEST = {
    "same_side_incompatible_tube_pairs": (
        ("L0", "L1"),
        ("L1", "L2"),
        ("R0", "R1"),
        ("R1", "R2"),
    ),
    "outer_closed_doubleton_edges": {
        "L0": (1, 2),
        "R2": (13, 14),
    },
    "defect_midpoint_edges": TUBE_ENDPOINT_EDGES,
    "conditional_l1_t12_edge": (9, 13),
    "top_channel_edges": {
        name: package.closed_cohit_edge for name, package in TOP_PACKAGES.items()
    },
    "top_channel_tube_exclusions": {
        name: package.excluded_tube for name, package in TOP_PACKAGES.items()
    },
    "unconditional_unused_triggers": (
        (("L0", "R0"), (), 2),
        (("L2", "R2"), (), 13),
    ),
    "conditional_l2_t13_unused_trigger": (("L2",), ("T13",), 13),
    "t12_endpoint_disjunction": {
        T12_STANDARD: ((13,),),
        T12_ESCAPE: ((12,), (10,)),
        T12_DOUBLE: ((10,),),
        T12_L1_EXCLUDED_TAIL: ((12,),),
    },
    "t12_escape_closed_cohit_edge": (10, 14),
    "conditional_l1_t12_double_lost_point": 8,
    "t12_tail_excluded_tube": "L1",
}


@dataclass(frozen=True)
class FailurePattern:
    tubes: tuple[str, ...]
    channels: tuple[str, ...]
    t12_branch: str
    failure_count: int
    minimum_reserve: int


@dataclass(frozen=True)
class AuditSummary:
    tube_case_count: int
    carrier_set_count: int
    top_channel_case_count: int
    checked_row_count: int
    branch_row_counts: tuple[tuple[str, int], ...]
    failure_count: int
    minimum_reserve: int
    failure_patterns: tuple[FailurePattern, ...]


def _normalized_edges(edges: Iterable[Carrier]) -> tuple[Carrier, ...]:
    return tuple(sorted({tuple(sorted(edge)) for edge in edges}))


@functools.cache
def _matching_for_edges(edges: tuple[Carrier, ...]):
    return tube.matching_solver(tube.adjacency_without(edges))


def _t12_branches(channels: tuple[str, ...]) -> tuple[str, ...]:
    return (
        (T12_STANDARD, T12_ESCAPE, T12_DOUBLE, T12_L1_EXCLUDED_TAIL)
        if "T12" in channels
        else ("none",)
    )


@functools.cache
def _choice_masks(
    tubes: tuple[str, ...], channels: tuple[str, ...], t12_branch: str
) -> tuple[int, ...]:
    required = [clause for name in tubes for clause in CLAUSES[name]]
    if "T13" in channels:
        required.append((TOP_PACKAGES["T13"].lost_point,))
    if "T12" in channels:
        required.extend(FINITE_INPUT_MANIFEST["t12_endpoint_disjunction"][t12_branch])
    if "L1" in tubes and t12_branch == T12_DOUBLE:
        required.append(
            (FINITE_INPUT_MANIFEST["conditional_l1_t12_double_lost_point"],)
        )
    if not required:
        return (0,)
    return tuple(
        sorted(
            {
                sum(1 << point for point in set(choice))
                for choice in itertools.product(*required)
            }
        )
    )


def _removed_edges(
    tubes: tuple[str, ...], channels: tuple[str, ...], t12_branch: str
) -> tuple[Carrier, ...]:
    selected = set(tubes)
    edges: list[Carrier] = list(tube.removed_collision_edges(tubes))
    edges.extend(TUBE_ENDPOINT_EDGES[name] for name in tubes)
    edges.extend(TOP_PACKAGES[name].closed_cohit_edge for name in channels)
    if "L1" in selected and "T12" in channels:
        edges.append(FINITE_INPUT_MANIFEST["conditional_l1_t12_edge"])
    if t12_branch in (T12_ESCAPE, T12_DOUBLE, T12_L1_EXCLUDED_TAIL):
        edges.append(FINITE_INPUT_MANIFEST["t12_escape_closed_cohit_edge"])
    return _normalized_edges(edges)


def _compatible(
    tubes: tuple[str, ...],
    channels: tuple[str, ...],
    carrier: boundary.CarrierCase,
    removed_edges: tuple[Carrier, ...],
    t12_branch: str,
) -> bool:
    selected = set(tubes)
    if (
        t12_branch == T12_L1_EXCLUDED_TAIL
        and FINITE_INPUT_MANIFEST["t12_tail_excluded_tube"] in selected
    ):
        return False
    if any(TOP_PACKAGES[name].excluded_tube in selected for name in channels):
        return False
    return all(edge not in carrier.edges for edge in removed_edges)


def _unused_mask(
    tubes: tuple[str, ...],
    channels: tuple[str, ...],
    carrier: boundary.CarrierCase,
) -> int:
    selected_tubes, selected_channels = set(tubes), set(channels)
    result = carrier.unused_mask
    for needed_tubes, needed_channels, point in (
        *FINITE_INPUT_MANIFEST["unconditional_unused_triggers"],
        FINITE_INPUT_MANIFEST["conditional_l2_t13_unused_trigger"],
    ):
        if set(needed_tubes).issubset(selected_tubes) and set(
            needed_channels
        ).issubset(selected_channels):
            result |= 1 << point
    return result


def _reserve(
    tubes: tuple[str, ...],
    channels: tuple[str, ...],
    t12_branch: str,
    carrier: boundary.CarrierCase,
    matching,
) -> int:
    unused = _unused_mask(tubes, channels, carrier)
    best = min(
        unused.bit_count()
        + (choice & ~unused).bit_count()
        - matching(choice & ~unused)
        for choice in _choice_masks(tubes, channels, t12_branch)
    )
    empty_count = len(tubes) + len(channels) + len(carrier.edges)
    return best - empty_count


@functools.cache
def run_audit() -> AuditSummary:
    """Check all T12 alternatives over every compatible exact finite row."""

    tube_cases = boundary.all_tube_cases()
    carriers = boundary.carrier_cases()
    for left, right in FINITE_INPUT_MANIFEST[
        "same_side_incompatible_tube_pairs"
    ]:
        assert all(not {left, right}.issubset(case) for case in tube_cases)
    assert FINITE_INPUT_MANIFEST["outer_closed_doubleton_edges"] == {
        "L0": (1, 2),
        "R2": (13, 14),
    }

    checked = 0
    failures = 0
    minimum_reserve = 17
    branch_rows: Counter[str] = Counter()
    patterns: dict[FailurePatternKey, list[int]] = {}
    for tubes in tube_cases:
        for channels in TOP_CHANNEL_CASES:
            for t12_branch in _t12_branches(channels):
                removed = _removed_edges(tubes, channels, t12_branch)
                matching = _matching_for_edges(removed)
                for carrier in carriers:
                    if not _compatible(
                        tubes, channels, carrier, removed, t12_branch
                    ):
                        continue
                    reserve = _reserve(
                        tubes, channels, t12_branch, carrier, matching
                    )
                    checked += 1
                    branch_rows[t12_branch] += 1
                    minimum_reserve = min(minimum_reserve, reserve)
                    if reserve >= 0:
                        continue
                    failures += 1
                    key = (tubes, channels, t12_branch)
                    record = patterns.setdefault(key, [0, 17])
                    record[0] += 1
                    record[1] = min(record[1], reserve)

    failure_patterns = tuple(
        FailurePattern(*key, count, reserve)
        for key, (count, reserve) in sorted(patterns.items())
    )
    return AuditSummary(
        tube_case_count=len(tube_cases),
        carrier_set_count=len(carriers),
        top_channel_case_count=len(TOP_CHANNEL_CASES),
        checked_row_count=checked,
        branch_row_counts=tuple(sorted(branch_rows.items())),
        failure_count=failures,
        minimum_reserve=minimum_reserve,
        failure_patterns=failure_patterns,
    )


def main() -> None:
    summary = run_audit()
    if summary.failure_count:
        raise AssertionError(f"conditional ledger has {summary.failure_count} failures")
    print(
        "T12 escape conditional ledger: PASS "
        f"tube_cases={summary.tube_case_count} "
        f"carrier_sets={summary.carrier_set_count} "
        f"top_cases={summary.top_channel_case_count} "
        f"rows={summary.checked_row_count} "
        f"branch_rows={dict(summary.branch_row_counts)} "
        f"minimum_reserve={summary.minimum_reserve}"
    )


if __name__ == "__main__":
    main()
