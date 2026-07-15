#!/usr/bin/env python3
"""Audit a counterexample to the unconditional ``T12``/``(p9,p13)`` deletion.

The proposed statement that a T12 channel square excludes every disjoint
closed co-hit square for p9,p13 is false.  Let ``r_* in (0,R)`` solve
``A(r_*)=eta`` and take zero wall slack.  The channel clearance is then
zero.  In the global top-wall frame ``e=(C,S), n=(-S,C)``, its right gap
endpoint p13 lies on the ``n=-1/2`` side.

Put a second square D in the same frame with p13 at its ``(+1/2,+1/2)``
corner.  The line through p13 normal to n separates the interiors of the
channel and D.  The outward-interval checks below prove uniformly for every
``r in [0,R]`` that D is contained and p9 is strictly inside it.  Thus the
counterexample is robust except for the intended exact tangency.
"""

from __future__ import annotations

from dataclasses import dataclass

import s17_green_t13_loss as base


@dataclass(frozen=True)
class CounterexampleSummary:
    root_reserve: float
    p9_minimum_face_reserve: float
    containment_minimum_reserve: float


def positive(label: str, value: base.Interval) -> float:
    if value.lo <= 0.0:
        raise AssertionError(f"{label} is not positive: {value}")
    return value.lo


def run_audit() -> CounterexampleSummary:
    """Check root existence, strict p9 inclusion, and containment of D."""

    # Continuity, A(0)=0<eta<A(R), gives r_* in (0,R).
    radius = base.exact(base.R_Q)
    p_radius = base.sqrt_interval(base.TWO - radius * radius)
    a_radius = radius * radius * (
        base.HALF - base.ONE / (base.SQRT2 + p_radius)
    )
    positive("eta", base.ETA)
    root_reserve = positive("A(R)-eta", a_radius - base.ETA)

    reduced = base.Interval(0.0, base.R_Q)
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
        root_reserve=root_reserve,
        p9_minimum_face_reserve=min(p9_reserves),
        containment_minimum_reserve=min(containment_reserves),
    )


def main() -> None:
    summary = run_audit()
    print(
        "Green unconditional T12 cohit counterexample audit: PASS "
        f"root_reserve={summary.root_reserve:.12g} "
        f"p9_minimum_face_reserve={summary.p9_minimum_face_reserve:.12g} "
        f"containment_minimum_reserve={summary.containment_minimum_reserve:.12g}"
    )


if __name__ == "__main__":
    main()
