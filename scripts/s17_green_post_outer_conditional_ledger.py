#!/usr/bin/env python3
"""Audit a conditional future repair of the post-outer Green ledger.

This script proves only an exact finite implication.  It does not certify any
new geometric statement and, by itself, proves no packing lower bound.  The
inherited tube, carrier, and top-channel inputs are the same conservative
inputs used by the deformed Green ledger, except that the two outer loss
clauses are weakened to

    R0: p2 or p1 is lost,       L2: p13 or p14 is lost.

Starting from that weakened ledger, the audit adds these three proposed
geometric lemmas cumulatively:

1. simultaneous L0 and R0 tubes force p2 to be unused by packed interiors;
2. simultaneous L2 and R2 tubes force p13 to be unused;
3. a T13 top channel loses p13 in addition to its inherited loss of p14.

Those three lemmas are assumptions until separately certified.  They are not
proved, numerically checked, or imported from certificates here.  The audit
only establishes that they would repair all rows of the finite charge ledger.
"""

from __future__ import annotations

import functools
import itertools
from collections import defaultdict
from dataclasses import dataclass
from typing import Iterable

import s17_green_boundary_charge_ledger as boundary
import s17_green_defect_charge_ledger as tube


Carrier = tuple[int, int]
FailurePatternKey = tuple[tuple[str, ...], tuple[str, ...]]


# These clauses deliberately omit the expensive lower-middle clauses.  The
# two displayed outer clauses are the weakened post-outer formulation audited
# by this file.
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
    """Inherited top-channel inputs, not geometric claims proved here."""

    lost_point: int
    closed_cohit_deletions: tuple[Carrier, ...]
    excluded_tubes: tuple[str, ...]


TOP_PACKAGES: dict[str, TopChannelPackage] = {
    "T12": TopChannelPackage(
        lost_point=13,
        closed_cohit_deletions=((12, 13),),
        excluded_tubes=("L2",),
    ),
    "T13": TopChannelPackage(
        lost_point=14,
        closed_cohit_deletions=((13, 14),),
        excluded_tubes=("R2",),
    ),
}
TOP_CHANNEL_CASES = ((), ("T12",), ("T13",), ("T12", "T13"))


@dataclass(frozen=True)
class GeometricAssumption:
    key: str
    statement: str
    certified_by_this_script: bool = False


POST_OUTER_GEOMETRIC_ASSUMPTIONS = (
    GeometricAssumption(
        key="L0_R0_UNUSED_P2",
        statement="L0 and R0 together force p2 to be unused",
    ),
    GeometricAssumption(
        key="L2_R2_UNUSED_P13",
        statement="L2 and R2 together force p13 to be unused",
    ),
    GeometricAssumption(
        key="T13_EXTRA_P13_LOSS",
        statement="T13 loses p13 in addition to its inherited p14 loss",
    ),
)

# Exact finite inputs consumed in addition to the displayed loss clauses.
# The theorem assembler pins this manifest to the corresponding geometric
# certificate statements before it accepts the ledger result.
FINITE_INPUT_MANIFEST = {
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


@dataclass(frozen=True)
class StageDefinition:
    key: str
    assumption_count: int


# Each stage includes the first ``assumption_count`` assumptions above.
STAGES = (
    StageDefinition("weakened_outer_baseline", 0),
    StageDefinition("plus_L0_R0_unused_p2", 1),
    StageDefinition("plus_L2_R2_unused_p13", 2),
    StageDefinition("plus_T13_extra_p13_loss", 3),
)


@dataclass(frozen=True)
class FailurePattern:
    tubes: tuple[str, ...]
    channels: tuple[str, ...]
    failure_count: int
    minimum_reserve: int


@dataclass(frozen=True)
class StageSummary:
    key: str
    assumed_lemma_keys: tuple[str, ...]
    checked_row_count: int
    failure_count: int
    minimum_reserve: int
    failure_patterns: tuple[FailurePattern, ...]

    @property
    def failure_pattern_count(self) -> int:
        return len(self.failure_patterns)


@dataclass(frozen=True)
class AuditSummary:
    tube_case_count: int
    carrier_set_count: int
    top_channel_case_count: int
    stages: tuple[StageSummary, ...]

    @property
    def checked_row_counts(self) -> tuple[int, ...]:
        return tuple(stage.checked_row_count for stage in self.stages)

    @property
    def failure_counts(self) -> tuple[int, ...]:
        return tuple(stage.failure_count for stage in self.stages)

    @property
    def failure_pattern_counts(self) -> tuple[int, ...]:
        return tuple(stage.failure_pattern_count for stage in self.stages)

    @property
    def minimum_reserves(self) -> tuple[int, ...]:
        return tuple(stage.minimum_reserve for stage in self.stages)


EXPECTED_CHECKED_ROW_COUNTS = (366_084, 366_084, 366_084, 366_084)
EXPECTED_FAILURE_COUNTS = (291, 123, 85, 0)
EXPECTED_FAILURE_PATTERN_COUNTS = (17, 10, 6, 0)
EXPECTED_MINIMUM_RESERVES = (-2, -1, -1, 0)


def _normalized_edges(edges: Iterable[Carrier]) -> tuple[Carrier, ...]:
    return tuple(sorted({tuple(sorted(edge)) for edge in edges}))


@functools.cache
def _matching_for_edges(edges: tuple[Carrier, ...]):
    return tube.matching_solver(tube.adjacency_without(edges))


@functools.cache
def _choice_masks(
    tubes: tuple[str, ...],
    channels: tuple[str, ...],
    assume_t13_extra_p13_loss: bool,
) -> tuple[int, ...]:
    required = [clause for name in tubes for clause in CLAUSES[name]]
    required.extend((TOP_PACKAGES[name].lost_point,) for name in channels)
    extra_loss = FINITE_INPUT_MANIFEST["extra_loss_trigger"]
    if assume_t13_extra_p13_loss and extra_loss["channel"] in channels:
        required.append((extra_loss["point"],))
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
    tubes: tuple[str, ...], channels: tuple[str, ...]
) -> tuple[Carrier, ...]:
    inherited = tube.removed_collision_edges(tubes)
    channel_edges = (
        edge for name in channels for edge in TOP_PACKAGES[name].closed_cohit_deletions
    )
    # This separately established conditional input is retained from the
    # deformed ledger: L1+T12 excludes a closed (p9,p13) co-hit.
    conditional_input = FINITE_INPUT_MANIFEST["conditional_closed_cohit_deletion"]
    conditional = (
        (conditional_input["edge"],)
        if set(conditional_input["tubes"]).issubset(tubes)
        and set(conditional_input["channels"]).issubset(channels)
        else ()
    )
    return _normalized_edges(itertools.chain(inherited, channel_edges, conditional))


def _row_is_compatible(
    tubes: tuple[str, ...],
    channels: tuple[str, ...],
    carrier: boundary.CarrierCase,
) -> bool:
    selected_tubes = set(tubes)
    if any(
        selected_tubes.intersection(TOP_PACKAGES[name].excluded_tubes)
        for name in channels
    ):
        return False

    left_conflict, right_conflict = boundary.closed_doubleton_conflicts(
        tubes, carrier.edges
    )
    closed_doubletons = FINITE_INPUT_MANIFEST["closed_doubleton_deletions"]
    assert left_conflict == (
        "L0" in selected_tubes and closed_doubletons["L0"] in carrier.edges
    )
    assert right_conflict == (
        "R2" in selected_tubes and closed_doubletons["R2"] in carrier.edges
    )
    if left_conflict or right_conflict:
        return False

    forbidden_edges = {
        tuple(sorted(edge))
        for name in channels
        for edge in TOP_PACKAGES[name].closed_cohit_deletions
    }
    conditional_input = FINITE_INPUT_MANIFEST["conditional_closed_cohit_deletion"]
    if set(conditional_input["tubes"]).issubset(tubes) and set(
        conditional_input["channels"]
    ).issubset(channels):
        forbidden_edges.add(conditional_input["edge"])
    return all(tuple(sorted(edge)) not in forbidden_edges for edge in carrier.edges)


def _extra_unused_mask(tubes: tuple[str, ...], assumption_count: int) -> int:
    selected = set(tubes)
    mask = 0
    triggers = FINITE_INPUT_MANIFEST["extra_unused_triggers"]
    for required_assumptions, (required_tubes, point) in enumerate(triggers, start=1):
        if assumption_count >= required_assumptions and set(required_tubes).issubset(
            selected
        ):
            mask |= 1 << point
    return mask


def _row_reserve(
    tubes: tuple[str, ...],
    channels: tuple[str, ...],
    carrier: boundary.CarrierCase,
    stage: StageDefinition,
    matching,
) -> int:
    unused_mask = carrier.unused_mask | _extra_unused_mask(
        tubes, stage.assumption_count
    )
    choices = _choice_masks(
        tubes,
        channels,
        assume_t13_extra_p13_loss=stage.assumption_count >= 3,
    )
    best_cost = min(
        unused_mask.bit_count()
        + (choice & ~unused_mask).bit_count()
        - matching(choice & ~unused_mask)
        for choice in choices
    )
    empty_count = len(tubes) + len(channels) + len(carrier.edges)
    return best_cost - empty_count


@functools.cache
def run_audit() -> AuditSummary:
    """Replay all four cumulative stages over the identical finite domain."""

    assert {
        name: package.excluded_tubes for name, package in TOP_PACKAGES.items()
    } == FINITE_INPUT_MANIFEST["top_tube_exclusions"]
    tube_cases = boundary.all_tube_cases()
    for left, right in FINITE_INPUT_MANIFEST["same_side_incompatible_tube_pairs"]:
        assert all(not {left, right}.issubset(tubes) for tubes in tube_cases)

    checked_rows = [0 for _ in STAGES]
    failure_counts = [0 for _ in STAGES]
    minimum_reserves = [17 for _ in STAGES]
    pattern_rows: list[dict[FailurePatternKey, list[int]]] = [
        defaultdict(lambda: [0, 17]) for _ in STAGES
    ]

    for tubes in tube_cases:
        for channels in TOP_CHANNEL_CASES:
            edges = _removed_edges(tubes, channels)
            matching = _matching_for_edges(edges)
            for carrier in boundary.carrier_cases():
                if not _row_is_compatible(tubes, channels, carrier):
                    continue
                for index, stage in enumerate(STAGES):
                    reserve = _row_reserve(tubes, channels, carrier, stage, matching)
                    checked_rows[index] += 1
                    minimum_reserves[index] = min(minimum_reserves[index], reserve)
                    if reserve >= 0:
                        continue
                    failure_counts[index] += 1
                    pattern = pattern_rows[index][(tubes, channels)]
                    pattern[0] += 1
                    pattern[1] = min(pattern[1], reserve)

    stage_summaries = tuple(
        StageSummary(
            key=stage.key,
            assumed_lemma_keys=tuple(
                assumption.key
                for assumption in POST_OUTER_GEOMETRIC_ASSUMPTIONS[
                    : stage.assumption_count
                ]
            ),
            checked_row_count=checked_rows[index],
            failure_count=failure_counts[index],
            minimum_reserve=minimum_reserves[index],
            failure_patterns=tuple(
                FailurePattern(tubes, channels, values[0], values[1])
                for (tubes, channels), values in sorted(pattern_rows[index].items())
            ),
        )
        for index, stage in enumerate(STAGES)
    )
    summary = AuditSummary(
        tube_case_count=len(tube_cases),
        carrier_set_count=len(boundary.carrier_cases()),
        top_channel_case_count=len(TOP_CHANNEL_CASES),
        stages=stage_summaries,
    )

    assert summary.tube_case_count == 25
    assert summary.carrier_set_count == 10_339
    assert summary.top_channel_case_count == 4
    assert summary.checked_row_counts == EXPECTED_CHECKED_ROW_COUNTS
    assert summary.failure_counts == EXPECTED_FAILURE_COUNTS
    assert summary.failure_pattern_counts == EXPECTED_FAILURE_PATTERN_COUNTS
    assert summary.minimum_reserves == EXPECTED_MINIMUM_RESERVES
    return summary


def main() -> None:
    summary = run_audit()
    print("post-outer conditional Green ledger: PASS")
    print("outer clauses: R0=((2,1),) L2=((13,14),)")
    for assumption in POST_OUTER_GEOMETRIC_ASSUMPTIONS:
        print(f"ASSUMED, NOT CERTIFIED HERE: {assumption.statement}")
    for stage in summary.stages:
        print(
            f"{stage.key}: rows={stage.checked_row_count} "
            f"failures={stage.failure_count} "
            f"failure_patterns={stage.failure_pattern_count} "
            f"minimum_reserve={stage.minimum_reserve}"
        )
    print(
        "FINITE BRIDGE ONLY: the three post-outer geometric lemmas remain "
        "assumptions until separately certified"
    )


if __name__ == "__main__":
    main()
