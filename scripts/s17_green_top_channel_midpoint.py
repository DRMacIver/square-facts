#!/usr/bin/env python3
"""Audit the common-midpoint consequences of the two Green top channels.

For either unit gap T12 or T13, the exact channel chart cuts the horizontal
gap line in a chord whose left and right clearances have nonnegative sum
``epsilon <= eta/kappa``.  The outward estimate below is much smaller than
one half, so the gap midpoint belongs to the interior of every channel
square.

Two immediate analytic consequences require no branch enumeration:

* at most one interior-disjoint empty square can occupy a fixed top channel;
* a channel square cannot be disjoint from any square whose closed set
  contains both endpoints of that channel gap.

For the second claim, convexity puts the gap midpoint in the closed co-hit
square.  If it lies on that square's boundary, its interior still accumulates
at the midpoint, while the channel contains an open neighbourhood there.
"""

from __future__ import annotations

from dataclasses import dataclass

import s17_green_t13_loss as base


CHANNEL_ENDPOINTS = {
    "T12": (12, 13),
    "T13": (13, 14),
}
CLAIMS = (
    "at most one interior-disjoint empty square occupies each of T12 and T13",
    "T12 excludes a closed co-hit square containing p12 and p13",
    "T13 excludes a closed co-hit square containing p13 and p14",
)


@dataclass(frozen=True)
class MidpointSummary:
    clearance_upper: float
    chord_length_lower: float
    midpoint_longitudinal_reserve: float


def run_audit() -> MidpointSummary:
    """Prove a uniform positive chord around the unit-gap midpoint."""

    reduced = base.Interval(-base.R_Q, base.R_Q)
    kappa = (base.ONE - base.square_interval(reduced)) / base.TWO
    clearance_upper = (base.ETA / kappa).hi
    if clearance_upper >= 0.5:
        raise AssertionError("channel chord need not contain the gap midpoint")
    chord_length_lower = 1.0 - clearance_upper
    midpoint_reserve = 0.5 - clearance_upper
    if chord_length_lower <= 0.0 or midpoint_reserve <= 0.0:
        raise AssertionError("failed to prove a nondegenerate midpoint chord")
    return MidpointSummary(
        clearance_upper=clearance_upper,
        chord_length_lower=chord_length_lower,
        midpoint_longitudinal_reserve=midpoint_reserve,
    )


def main() -> None:
    summary = run_audit()
    print(
        "Green top-channel midpoint audit: PASS "
        f"clearance_upper={summary.clearance_upper:.12g} "
        f"chord_length_lower={summary.chord_length_lower:.12g} "
        "consequences=same_channel_unique,endpoint_pair_closed_cohit_excluded"
    )


if __name__ == "__main__":
    main()
