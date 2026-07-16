#!/usr/bin/env python3
"""Audit the closed co-hit exclusion intrinsic to every Green defect tube.

For each of the six old defect segments, a properly threaded unit square cuts
the segment in an open chord of length at least one.  The deformed segment has
length less than ``51/50`` throughout ``0 <= delta <= 1/200``.  Consequently
the segment midpoint lies in that open chord, with longitudinal reserve more
than ``49/100``.

Any square whose closed set contains both segment endpoints contains their
midpoint by convexity.  Even if that midpoint is on its boundary, its interior
accumulates there, whereas the threaded square contains a neighbourhood of the
midpoint.  The two square interiors therefore overlap.  Thus selecting a tube
deletes its own endpoint pair from the conservative co-hit graph.

This is an exact geometric audit, not an atlas bound source.
"""

from __future__ import annotations

from dataclasses import dataclass

import sympy as sp


MAX_INCREMENT = sp.Rational(1, 200)
DEFECT_LENGTH_UPPER = sp.Rational(51, 50)
MIDPOINT_RESERVE_LOWER = sp.Rational(49, 100)

TUBE_ENDPOINTS: dict[str, tuple[int, int]] = {
    "L0": (1, 5),
    "L1": (5, 9),
    "L2": (9, 13),
    "R0": (2, 6),
    "R1": (6, 10),
    "R2": (10, 14),
}


@dataclass(frozen=True)
class MidpointAudit:
    maximum_increment: sp.Rational
    defect_length_squared_at_zero: sp.Expr
    defect_length_upper: sp.Rational
    midpoint_reserve_lower: sp.Rational
    tube_count: int
    deleted_edges: tuple[tuple[int, int], ...]


def _positive(expression: sp.Expr) -> bool:
    return sp.simplify(expression > 0) is sp.true


def run_audit() -> MidpointAudit:
    """Check the exact deformation and uniform midpoint reserves."""

    root_two = sp.sqrt(2)
    t0 = (12 + 2 * root_two) / 17
    u0 = (8 * root_two - 3) / 17
    w0 = u0 - t0

    # The deformation uses w=u-t=w0+delta and u^2+t^2=1.  On the whole
    # interval w remains negative, so u(w) is strictly increasing.  Hence the
    # longest old defect segment occurs at delta=0.
    w1 = w0 + MAX_INCREMENT
    assert _positive(-w1)
    assert _positive(1 - w0**2)
    assert _positive(1 - w1**2)
    assert _positive(u0)

    variable_w = sp.symbols("w", real=True)
    variable_u = (sp.sqrt(2 - variable_w**2) + variable_w) / 2
    assert sp.simplify(
        sp.diff(variable_u, variable_w)
        - (1 - variable_w / sp.sqrt(2 - variable_w**2)) / 2
    ) == 0

    p0 = sp.sqrt(2 - w0**2)
    p1 = sp.sqrt(2 - w1**2)
    u_at_zero = (p0 + w0) / 2
    u_at_max = (p1 + w1) / 2
    assert sp.simplify(u_at_zero - u0) == 0
    assert _positive(u_at_max - u_at_zero)

    # Check the six label pairs against the symbolic four-row scaffold rather
    # than merely recording their indices.  Every vector is a sign choice of
    # (1-u,t), so all six lengths have the displayed common square.
    u, t = sp.symbols("u t", real=True)
    rows = (
        (0, u, u + 1, u + 2),
        (0, 1, 2, u + 2),
        (0, u, u + 1, u + 2),
        (0, 1, 2, u + 2),
    )
    points = tuple(
        (x, row_index * t)
        for row_index, row in enumerate(rows)
        for x in row
    )
    common_square = (1 - u) ** 2 + t**2
    for left, right in TUBE_ENDPOINTS.values():
        dx = points[right][0] - points[left][0]
        dy = points[right][1] - points[left][1]
        assert sp.expand(dx**2 + dy**2 - common_square) == 0
    assert sp.simplify(common_square.subs(t**2, 1 - u**2) - 2 * (1 - u)) == 0

    defect_length_squared = sp.simplify(2 * (1 - u_at_zero))
    assert _positive(DEFECT_LENGTH_UPPER**2 - defect_length_squared)
    assert sp.simplify(
        1 - DEFECT_LENGTH_UPPER / 2 - MIDPOINT_RESERVE_LOWER
    ) == 0

    deleted_edges = tuple(TUBE_ENDPOINTS.values())
    assert len(deleted_edges) == len(set(deleted_edges)) == 6
    assert all(left < right for left, right in deleted_edges)

    return MidpointAudit(
        maximum_increment=MAX_INCREMENT,
        defect_length_squared_at_zero=defect_length_squared,
        defect_length_upper=DEFECT_LENGTH_UPPER,
        midpoint_reserve_lower=MIDPOINT_RESERVE_LOWER,
        tube_count=len(TUBE_ENDPOINTS),
        deleted_edges=deleted_edges,
    )


def main() -> None:
    audit = run_audit()
    print("Green defect midpoint co-hit audit: PASS")
    print(
        f"delta=[0,{audit.maximum_increment}] tubes={audit.tube_count} "
        f"defect_length<{audit.defect_length_upper} "
        f"midpoint_reserve>{audit.midpoint_reserve_lower}"
    )
    print(
        "conditional_deleted_edges="
        + ",".join(f"p{left}-p{right}" for left, right in audit.deleted_edges)
    )


if __name__ == "__main__":
    main()
