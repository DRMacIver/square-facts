#!/usr/bin/env python3
"""Audit a counterexample to the unconditional ``T12``/``(p9,p13)`` deletion.

The proposed statement that a T12 channel square excludes every disjoint
closed co-hit square for p9,p13 is false.  Let ``r_* in (0,R)`` solve
``A(r_*)=eta`` and take zero wall slack.  The channel clearance is then
zero.  In the global top-wall frame ``e=(C,S), n=(-S,C)``, its right gap
endpoint p13 lies on the ``n=-1/2`` side.

Put a second square D in the same frame with p13 at its ``(+1/2,+1/2)``
corner.  The line through p13 normal to n separates the interiors of the
channel and D.  A deterministic rational bisection first isolates ``r_*``
inside a short sign-changing interval.  The outward-interval checks then
prove uniformly on that interval that D is contained and p9 is strictly
inside it.  Thus the counterexample is robust except for the intended exact
tangency.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction

import s17_green_t13_loss as base


ROOT_BISECTIONS = 8


@dataclass(frozen=True)
class CounterexampleSummary:
    root_lower: Fraction
    root_upper: Fraction
    root_reserve: float
    p9_minimum_face_reserve: float
    containment_minimum_reserve: float


def positive(label: str, value: base.Interval) -> float:
    if value.lo <= 0.0:
        raise AssertionError(f"{label} is not positive: {value}")
    return value.lo


def rational_interval(
    lower: Fraction, upper: Fraction | None = None
) -> base.Interval:
    """Return an outward binary64 interval for rational endpoints."""

    if upper is None:
        upper = lower
    return base.Interval(
        base.float_interval(lower)[0],
        base.float_interval(upper)[1],
    )


def clearance_at(reduced: Fraction) -> base.Interval:
    """Enclose ``A(reduced)-eta`` at one exact rational argument."""

    radius = rational_interval(reduced)
    p_radius = base.sqrt_interval(base.TWO - radius * radius)
    clearance = radius * radius * (
        base.HALF - base.ONE / (base.SQRT2 + p_radius)
    )
    return clearance - base.ETA


def isolate_root(
    bisections: int = ROOT_BISECTIONS,
) -> tuple[Fraction, Fraction, float]:
    """Isolate a sign-changing interval for ``A(r)-eta`` without a solver."""

    if bisections < 1:
        raise ValueError("root isolation needs at least one bisection")
    lower = Fraction(0)
    upper = base.CHANNEL_RADIUS
    lower_value = clearance_at(lower)
    upper_value = clearance_at(upper)
    if lower_value.hi >= 0.0 or upper_value.lo <= 0.0:
        raise AssertionError(
            "channel-radius interval does not bracket the tangent root"
        )

    for _ in range(bisections):
        midpoint = (lower + upper) / 2
        midpoint_value = clearance_at(midpoint)
        if midpoint_value.hi < 0.0:
            lower = midpoint
            lower_value = midpoint_value
        elif midpoint_value.lo > 0.0:
            upper = midpoint
            upper_value = midpoint_value
        else:
            # The current endpoints still give a strict IVT bracket.  Stop
            # rather than making a sign decision from an interval containing
            # zero at the exact midpoint.
            break

    return lower, upper, min(-lower_value.hi, upper_value.lo)


def run_audit() -> CounterexampleSummary:
    """Check root existence, strict p9 inclusion, and containment of D."""

    # Strict endpoint signs and continuity give r_* in this short interval.
    positive("eta", base.ETA)
    root_lower, root_upper, root_reserve = isolate_root()
    if root_reserve <= 0.0:
        raise AssertionError("root isolation has no strict sign reserve")

    reduced = rational_interval(root_lower, root_upper)
    c, s = base.orientation(reduced)
    p = c + s
    horizontal = base.ONE - base.U

    # c_D=p13-(e+n)/2.  Since p9-p13=(-a,-t), its D coordinates are:
    p9_e = base.HALF - horizontal * c - base.T * s
    p9_n = base.HALF + horizontal * s - base.T * c
    p9_reserves = (
        positive("p9 e lower face", p9_e + base.HALF),
        positive("p9 e upper face", base.HALF - p9_e),
        positive("p9 n lower face", p9_n + base.HALF),
        positive("p9 n upper face", base.HALF - p9_n),
    )

    # The axis-aligned bounding box of D is
    # [x13-C,x13+S] x [y13-p,y13].
    p13_x = base.PX - base.ONE
    p13_y = base.PY
    containment_reserves = (
        positive("left containment", p13_x - c),
        positive("right containment", base.CONTAINER_SIDE - p13_x - s),
        positive("bottom containment", p13_y - p),
        positive("top containment", base.CONTAINER_SIDE - p13_y),
    )
    return CounterexampleSummary(
        root_lower=root_lower,
        root_upper=root_upper,
        root_reserve=root_reserve,
        p9_minimum_face_reserve=min(p9_reserves),
        containment_minimum_reserve=min(containment_reserves),
    )


def main() -> None:
    summary = run_audit()
    print(
        "Green unconditional T12 cohit counterexample audit: PASS "
        f"root_interval=[{summary.root_lower},{summary.root_upper}] "
        f"root_reserve={summary.root_reserve:.12g} "
        f"p9_minimum_face_reserve={summary.p9_minimum_face_reserve:.12g} "
        f"containment_minimum_reserve={summary.containment_minimum_reserve:.12g}"
    )


if __name__ == "__main__":
    main()
