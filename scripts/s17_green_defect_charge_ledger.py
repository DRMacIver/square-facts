#!/usr/bin/env python3
"""Replay the finite Green-defect charge ledger for the s(17) endpoint.

This script contains only exact finite bookkeeping.  It assumes the geometric
input clauses attached to six defect tubes and, in refined mode, the two
half-turn-related exact-doubleton exclusions.  It then checks every possible
lost subset of the sixteen Green points.

For a lost set B, one representative pair can be chosen from each multi-hit
packed square.  These pairs form a matching in the deliberately permissive
co-hit graph whose edges satisfy exact squared distance <= 2.  Hence

    U + R >= |B| - nu(G[B]).

The raw graph leaves seven cases open.  The geometric doubleton theorem says
that tube L0 alone excludes a packed square containing exactly points {1,2};
its half-turn says that R2 alone excludes {13,14}.  Conditional deletion of
those two edges closes all 24 independent tube subsets.  A 3+-point hit set
containing a deleted pair can still contribute a representative pair through
any third point, so the graph deletion is sound even when extra points occur.
"""

from __future__ import annotations

import argparse
import functools
import json
from dataclasses import asdict, dataclass
from fractions import Fraction
from pathlib import Path
from typing import Callable, Sequence


KIND = "s17_green_defect_charge_ledger_v1"
Q2 = tuple[Fraction, Fraction]

CLAUSES: dict[str, tuple[tuple[int, ...], ...]] = {
    "L0": ((1,),),
    "L1": ((5, 2), (9, 12)),
    "L2": ((13,),),
    "R0": ((2,),),
    "R1": ((6, 3), (10, 13)),
    "R2": ((14,),),
}

INDEPENDENT_PATH_SUBSETS = ((), (0,), (1,), (2,), (0, 2))

EXPECTED_NEIGHBOURS = (
    (1, 4, 5),
    (0, 2, 4, 5),
    (1, 3, 5, 6, 7),
    (2, 6, 7),
    (0, 1, 5, 8, 9),
    (0, 1, 2, 4, 6, 8, 9, 10),
    (2, 3, 5, 7, 10, 11),
    (2, 3, 6, 10, 11),
    (4, 5, 9, 12, 13),
    (4, 5, 8, 10, 12, 13),
    (5, 6, 7, 9, 11, 13, 14, 15),
    (6, 7, 10, 14, 15),
    (8, 9, 13),
    (8, 9, 10, 12, 14),
    (10, 11, 13, 15),
    (10, 11, 14),
)

EXPECTED_RAW_FAILURES = (
    "L0R0",
    "L0R0R2",
    "L2R2",
    "L2R0R2",
    "L0L2R0",
    "L0L2R2",
    "L0L2R0R2",
)


@dataclass(frozen=True)
class CaseResult:
    name: str
    tubes: tuple[str, ...]
    empty_count: int
    raw_slot_cost: int
    raw_lost: tuple[int, ...]
    refined_slot_cost: int
    refined_lost: tuple[int, ...]


def q2_add(left: Q2, right: Q2) -> Q2:
    return left[0] + right[0], left[1] + right[1]


def q2_sub(left: Q2, right: Q2) -> Q2:
    return left[0] - right[0], left[1] - right[1]


def q2_mul(left: Q2, right: Q2) -> Q2:
    return (
        left[0] * right[0] + 2 * left[1] * right[1],
        left[0] * right[1] + left[1] * right[0],
    )


def q2_nonnegative(value: Q2) -> bool:
    """Decide ``a + b*sqrt(2) >= 0`` exactly."""

    rational, radical = value
    if radical == 0:
        return rational >= 0
    if rational >= 0 and radical > 0:
        return True
    if rational <= 0 and radical < 0:
        return False
    if rational > 0:  # radical < 0
        return rational * rational >= 2 * radical * radical
    # rational < 0 < radical
    return 2 * radical * radical >= rational * rational


def exact_green_points() -> tuple[tuple[Q2, Q2], ...]:
    """Return the sixteen natural endpoint points in exact Q(sqrt(2))."""

    zero: Q2 = (Fraction(0), Fraction(0))
    one: Q2 = (Fraction(1), Fraction(0))
    two: Q2 = (Fraction(2), Fraction(0))
    t: Q2 = (Fraction(12, 17), Fraction(2, 17))
    u: Q2 = (Fraction(-3, 17), Fraction(8, 17))
    mx: Q2 = (Fraction(-6, 17), Fraction(16, 17))
    my: Q2 = (Fraction(-1, 2), Fraction(1))
    points = []
    for row in range(4):
        offsets = (
            (zero, u, q2_add(u, one), q2_add(u, two))
            if row % 2 == 0
            else (zero, one, two, q2_add(u, two))
        )
        y = q2_add(my, (t[0] * row, t[1] * row))
        points.extend((q2_add(mx, offset), y) for offset in offsets)
    return tuple(points)


@functools.cache
def cohit_graph() -> tuple[int, ...]:
    """Return the exact distance-``sqrt(2)`` relaxation as bit masks."""

    points = exact_green_points()
    adjacency = [0] * len(points)
    for i in range(len(points)):
        for j in range(i):
            dx = q2_sub(points[i][0], points[j][0])
            dy = q2_sub(points[i][1], points[j][1])
            distance_squared = q2_add(q2_mul(dx, dx), q2_mul(dy, dy))
            if q2_nonnegative(q2_sub((Fraction(2), Fraction(0)), distance_squared)):
                adjacency[i] |= 1 << j
                adjacency[j] |= 1 << i
    return tuple(adjacency)


def neighbours(adjacency: Sequence[int]) -> tuple[tuple[int, ...], ...]:
    return tuple(
        tuple(j for j in range(16) if adjacency[i] & (1 << j)) for i in range(16)
    )


def validate_cohit_graph() -> None:
    assert q2_nonnegative((Fraction(-1), Fraction(1)))  # sqrt(2)-1
    assert not q2_nonnegative((Fraction(1), Fraction(-1)))  # 1-sqrt(2)
    assert q2_nonnegative((Fraction(3), Fraction(-2)))  # 3-2sqrt(2)
    adjacency = cohit_graph()
    assert neighbours(adjacency) == EXPECTED_NEIGHBOURS
    assert sum(mask.bit_count() for mask in adjacency) == 2 * 39
    assert all(
        bool(adjacency[i] & (1 << j)) == bool(adjacency[j] & (1 << i))
        for i in range(16)
        for j in range(16)
    )


def matching_solver(adjacency: Sequence[int]) -> Callable[[int], int]:
    @functools.cache
    def solve(vertices: int) -> int:
        if vertices == 0:
            return 0
        first_bit = vertices & -vertices
        first = first_bit.bit_length() - 1
        rest = vertices ^ first_bit
        best = solve(rest)
        partners = adjacency[first] & rest
        while partners:
            partner = partners & -partners
            partners ^= partner
            best = max(best, 1 + solve(rest ^ partner))
        return best

    return solve


def removed_collision_edges(tubes: Sequence[str]) -> tuple[tuple[int, int], ...]:
    """Return co-hit edges excluded by the proved one-sided tube theorems."""

    selected = set(tubes)
    removed = []
    if "L0" in selected:
        removed.append((1, 2))
    if "R2" in selected:
        removed.append((13, 14))
    return tuple(removed)


def adjacency_without(edges: tuple[tuple[int, int], ...]) -> tuple[int, ...]:
    adjacency = list(cohit_graph())
    for left, right in edges:
        adjacency[left] &= ~(1 << right)
        adjacency[right] &= ~(1 << left)
    return tuple(adjacency)


@functools.cache
def slot_costs(edges: tuple[tuple[int, int], ...]) -> tuple[int, ...]:
    maximum_matching = matching_solver(adjacency_without(edges))
    return tuple(mask.bit_count() - maximum_matching(mask) for mask in range(1 << 16))


def satisfies_clauses(mask: int, tubes: Sequence[str]) -> bool:
    return all(
        any(mask & (1 << point) for point in clause)
        for tube in tubes
        for clause in CLAUSES[tube]
    )


def minimum_slot_cost(
    tubes: tuple[str, ...], edges: tuple[tuple[int, int], ...]
) -> tuple[int, tuple[int, ...]]:
    costs = slot_costs(edges)
    best_cost = 17
    best_mask = 0
    for mask, cost in enumerate(costs):
        if cost < best_cost and satisfies_clauses(mask, tubes):
            best_cost = cost
            best_mask = mask
    assert best_cost < 17
    lost = tuple(i for i in range(16) if best_mask & (1 << i))
    return best_cost, lost


def tube_cases() -> tuple[tuple[str, ...], ...]:
    cases = []
    for left in INDEPENDENT_PATH_SUBSETS:
        for right in INDEPENDENT_PATH_SUBSETS:
            tubes = tuple([f"L{i}" for i in left] + [f"R{i}" for i in right])
            if tubes:
                cases.append(tubes)
    return tuple(cases)


@functools.cache
def case_results() -> tuple[CaseResult, ...]:
    validate_cohit_graph()
    results = []
    for tubes in tube_cases():
        raw_cost, raw_lost = minimum_slot_cost(tubes, ())
        refined_cost, refined_lost = minimum_slot_cost(
            tubes, removed_collision_edges(tubes)
        )
        results.append(
            CaseResult(
                name="".join(tubes),
                tubes=tubes,
                empty_count=len(tubes),
                raw_slot_cost=raw_cost,
                raw_lost=raw_lost,
                refined_slot_cost=refined_cost,
                refined_lost=refined_lost,
            )
        )
    return tuple(results)


def raw_failures(results: Sequence[CaseResult] | None = None) -> tuple[str, ...]:
    rows = case_results() if results is None else results
    return tuple(row.name for row in rows if row.raw_slot_cost < row.empty_count)


def refined_failures(results: Sequence[CaseResult] | None = None) -> tuple[str, ...]:
    rows = case_results() if results is None else results
    return tuple(row.name for row in rows if row.refined_slot_cost < row.empty_count)


def validate_results(results: Sequence[CaseResult] | None = None) -> None:
    rows = case_results() if results is None else results
    assert len(rows) == 24
    assert len({row.tubes for row in rows}) == 24
    assert raw_failures(rows) == EXPECTED_RAW_FAILURES
    assert refined_failures(rows) == ()
    assert all(row.refined_slot_cost >= row.empty_count for row in rows)


def report_data() -> dict[str, object]:
    results = case_results()
    validate_results(results)
    return {
        "kind": KIND,
        "point_count": 16,
        "cohit_edge_count": 39,
        "case_count": len(results),
        "raw_failures": list(raw_failures(results)),
        "refined_failures": list(refined_failures(results)),
        "cases": [asdict(row) for row in results],
    }


def render_text() -> str:
    results = case_results()
    validate_results(results)
    lines = [f"cohit_edges=39 cases={len(results)}"]
    for row in results:
        lines.append(
            f"{row.name:<10} E={row.empty_count} "
            f"raw={row.raw_slot_cost} refined={row.refined_slot_cost} "
            f"raw_lost={list(row.raw_lost)} refined_lost={list(row.refined_lost)}"
        )
    lines.append("raw_failures=" + ",".join(raw_failures(results)))
    refined = refined_failures(results)
    lines.append("refined_failures=" + (",".join(refined) if refined else "none"))
    return "\n".join(lines) + "\n"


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
