#!/usr/bin/env python3
"""Replay the boundary-carrier extension of the Green defect ledger.

The focused Green endpoint note proves the finite geometric input.  Every
non-tube empty square is assigned one of 23 carrier pairs of Green points on
its boundary.  Those points are unused by every packed-square interior.  Two
carrier pairs may share a point only in six listed local configurations.  We
deliberately allow every pairwise-compatible carrier set, including
combinations whose individual local realizations may be inconsistent, so this
is an over-relaxation.

For forced-unused mask A and any additional forced-lost mask B disjoint from
A, the matching refinement becomes

    U + R >= |A| + |B| - nu(G[B]).

The 23-edge carrier model has 10,339 compatible edge sets.  Combining them
with the empty tube case and all 24 independent tube patterns gives 258,475
rows.  Before geometric tube/carrier incompatibilities, 286 rows miss their
required slot count; every one contains L0 with carrier {1,2}, R2 with carrier
{13,14}, or both.  The proved closed-doubleton theorem excludes those rows,
after which no failure remains.

This is a document-proof replay, not an atlas bound source.
"""

from __future__ import annotations

import argparse
import functools
import itertools
import json
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Sequence

import s17_green_defect_charge_ledger as tube_ledger


KIND = "s17_green_boundary_charge_ledger_v1"
Carrier = tuple[int, int]

# The 17 exact unit edges of the inner triangulation, followed by the six
# short outer-column pairs arising in the wall-fence equality cases.
CARRIER_EDGES: tuple[Carrier, ...] = (
    (1, 2),
    (1, 4),
    (2, 3),
    (2, 5),
    (3, 6),
    (4, 5),
    (4, 9),
    (5, 6),
    (5, 10),
    (6, 11),
    (9, 10),
    (9, 12),
    (10, 11),
    (10, 13),
    (11, 14),
    (12, 13),
    (13, 14),
    (0, 4),
    (4, 8),
    (8, 12),
    (3, 7),
    (7, 11),
    (11, 15),
)

# Four straight horizontal sharing chains and two wall-diamond sharing pairs.
# Allowing these compatibilities without realization flags enlarges the true
# geometric carrier domain and is therefore conservative.
SHARING_PAIRS: tuple[tuple[Carrier, Carrier], ...] = (
    ((1, 2), (2, 3)),
    ((4, 5), (5, 6)),
    ((9, 10), (10, 11)),
    ((12, 13), (13, 14)),
    ((2, 3), (3, 7)),
    ((8, 12), (12, 13)),
)
ALLOWED_INTERSECTIONS = frozenset(frozenset(pair) for pair in SHARING_PAIRS)

EXPECTED_CARRIER_SET_COUNT = 10_339
EXPECTED_COMBINED_ROW_COUNT = 258_475
EXPECTED_INVALID_CONFLICT_COUNT = 74_600
EXPECTED_RAW_FAILURE_COUNT = 286


@dataclass(frozen=True)
class CarrierCase:
    """One over-approximated compatible family of boundary carriers."""

    edges: tuple[Carrier, ...]
    unused_mask: int


@dataclass(frozen=True)
class FailureCounts:
    """Partition raw deficits by the geometric conflict which removes them."""

    left_only: int
    right_only: int
    both: int
    unexplained: int


@dataclass(frozen=True)
class AuditSummary:
    carrier_edge_count: int
    sharing_pair_count: int
    carrier_set_count: int
    maximum_carrier_count: int
    combined_row_count: int
    invalid_conflict_count: int
    valid_row_count: int
    raw_failure_count: int
    failure_counts: FailureCounts
    minimum_valid_reserve: int


def endpoint_mask(edge: Carrier) -> int:
    return (1 << edge[0]) | (1 << edge[1])


def carrier_compatible(left: Carrier, right: Carrier) -> bool:
    """Return the conservative pairwise carrier compatibility relation."""

    if set(left).isdisjoint(right):
        return True
    return frozenset((left, right)) in ALLOWED_INTERSECTIONS


@functools.cache
def carrier_cases() -> tuple[CarrierCase, ...]:
    """Enumerate every clique in the ordered carrier compatibility graph."""

    compatible_after = []
    for index, edge in enumerate(CARRIER_EDGES):
        mask = 0
        for other_index in range(index + 1, len(CARRIER_EDGES)):
            if carrier_compatible(edge, CARRIER_EDGES[other_index]):
                mask |= 1 << other_index
        compatible_after.append(mask)

    cases: list[CarrierCase] = []

    def visit(candidates: int, edges: tuple[Carrier, ...], unused_mask: int) -> None:
        cases.append(CarrierCase(edges=edges, unused_mask=unused_mask))
        while candidates:
            bit = candidates & -candidates
            candidates ^= bit
            index = bit.bit_length() - 1
            edge = CARRIER_EDGES[index]
            visit(
                candidates & compatible_after[index],
                (*edges, edge),
                unused_mask | endpoint_mask(edge),
            )

    visit((1 << len(CARRIER_EDGES)) - 1, (), 0)
    return tuple(cases)


def all_tube_cases() -> tuple[tuple[str, ...], ...]:
    return ((), *tube_ledger.tube_cases())


@functools.cache
def clause_choice_masks(tubes: tuple[str, ...]) -> tuple[int, ...]:
    """Choose one forced lost point from every disjunctive tube clause."""

    clauses = tuple(clause for tube in tubes for clause in tube_ledger.CLAUSES[tube])
    if not clauses:
        return (0,)
    masks = {
        sum(1 << point for point in set(choice))
        for choice in itertools.product(*clauses)
    }
    return tuple(sorted(masks))


def closed_doubleton_conflicts(
    tubes: Sequence[str], carriers: Sequence[Carrier]
) -> tuple[bool, bool]:
    """Return the two proved tube/closed-carrier incompatibility flags."""

    selected_tubes = set(tubes)
    selected_carriers = set(carriers)
    return (
        "L0" in selected_tubes and (1, 2) in selected_carriers,
        "R2" in selected_tubes and (13, 14) in selected_carriers,
    )


def minimum_slot_cost(tubes: tuple[str, ...], unused_mask: int) -> int:
    """Minimize the forced U+R lower bound over all clause witnesses."""

    adjacency = tube_ledger.adjacency_without(
        tube_ledger.removed_collision_edges(tubes)
    )
    matching = tube_ledger.matching_solver(adjacency)
    unused_count = unused_mask.bit_count()
    best = 17
    # The function |B|-nu(G[B]) is monotone under adding vertices: one new
    # vertex raises matching number by at most one.  It is therefore enough to
    # choose one witness from every loss clause; arbitrary additional lost
    # points cannot lower the bound.
    for choice_mask in clause_choice_masks(tubes):
        additional_lost = choice_mask & ~unused_mask
        cost = unused_count + additional_lost.bit_count() - matching(additional_lost)
        best = min(best, cost)
    return best


@functools.cache
def run_audit() -> AuditSummary:
    """Replay all carrier/tube rows and assert the pinned finite result."""

    carriers = carrier_cases()
    raw_failure_count = 0
    left_only = 0
    right_only = 0
    both = 0
    unexplained = 0
    invalid_conflict_count = 0
    valid_row_count = 0
    minimum_valid_reserve = 17

    for tubes in all_tube_cases():
        for carrier_case in carriers:
            left_conflict, right_conflict = closed_doubleton_conflicts(
                tubes, carrier_case.edges
            )
            conflict = left_conflict or right_conflict
            if conflict:
                invalid_conflict_count += 1
            else:
                valid_row_count += 1

            empty_count = len(tubes) + len(carrier_case.edges)
            slot_cost = minimum_slot_cost(tubes, carrier_case.unused_mask)
            reserve = slot_cost - empty_count
            if not conflict:
                minimum_valid_reserve = min(minimum_valid_reserve, reserve)
            if reserve >= 0:
                continue

            raw_failure_count += 1
            if left_conflict and right_conflict:
                both += 1
            elif left_conflict:
                left_only += 1
            elif right_conflict:
                right_only += 1
            else:
                unexplained += 1

    summary = AuditSummary(
        carrier_edge_count=len(CARRIER_EDGES),
        sharing_pair_count=len(SHARING_PAIRS),
        carrier_set_count=len(carriers),
        maximum_carrier_count=max(len(case.edges) for case in carriers),
        combined_row_count=len(all_tube_cases()) * len(carriers),
        invalid_conflict_count=invalid_conflict_count,
        valid_row_count=valid_row_count,
        raw_failure_count=raw_failure_count,
        failure_counts=FailureCounts(
            left_only=left_only,
            right_only=right_only,
            both=both,
            unexplained=unexplained,
        ),
        minimum_valid_reserve=minimum_valid_reserve,
    )
    validate_summary(summary)
    return summary


def validate_summary(summary: AuditSummary) -> None:
    assert summary.carrier_edge_count == 23
    assert summary.sharing_pair_count == 6
    assert summary.carrier_set_count == EXPECTED_CARRIER_SET_COUNT
    assert summary.maximum_carrier_count == 10
    assert summary.combined_row_count == EXPECTED_COMBINED_ROW_COUNT
    assert summary.invalid_conflict_count == EXPECTED_INVALID_CONFLICT_COUNT
    assert summary.valid_row_count == 183_875
    assert summary.raw_failure_count == EXPECTED_RAW_FAILURE_COUNT
    assert summary.failure_counts == FailureCounts(68, 68, 150, 0)
    assert summary.minimum_valid_reserve == 0
    assert all(
        case.unused_mask.bit_count() >= len(case.edges) for case in carrier_cases()
    )


def report_data() -> dict[str, object]:
    return {"kind": KIND, **asdict(run_audit())}


def render_text() -> str:
    summary = run_audit()
    failures = summary.failure_counts
    return (
        f"carrier_edges={summary.carrier_edge_count} "
        f"sharing_pairs={summary.sharing_pair_count} "
        f"carrier_sets={summary.carrier_set_count}\n"
        f"combined_rows={summary.combined_row_count} "
        f"valid_rows={summary.valid_row_count} "
        f"invalid_conflicts={summary.invalid_conflict_count}\n"
        f"raw_failures={summary.raw_failure_count} "
        f"left_only={failures.left_only} right_only={failures.right_only} "
        f"both={failures.both} unexplained={failures.unexplained}\n"
        f"minimum_valid_reserve={summary.minimum_valid_reserve}\n"
    )


def render_json() -> str:
    return json.dumps(report_data(), indent=2, sort_keys=True) + "\n"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--format", choices=("text", "json"), default="text")
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    rendered = render_json() if args.format == "json" else render_text()
    if args.out is None:
        print(rendered, end="")
    else:
        args.out.write_text(rendered, encoding="utf-8")


if __name__ == "__main__":
    main()
