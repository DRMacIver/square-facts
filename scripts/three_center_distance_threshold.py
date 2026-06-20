#!/usr/bin/env python3
"""Numerically evaluate the three-center square-distance threshold.

This is an opt-in research helper for ``doc/three_center_distances.md``.  It
does not feed the atlas build.  Given side lengths ``a,b,c`` with

    a = |P_2 - P_3|, b = |P_1 - P_3|, c = |P_1 - P_2|,

it computes the normalized shape threshold Lambda(T) from the eight
axis-owner patterns and reports whether ``max(a,b,c)`` clears that threshold.
"""

from __future__ import annotations

import argparse
import itertools
import math
from dataclasses import dataclass

try:
    from scipy.optimize import differential_evolution
except ImportError as exc:  # pragma: no cover - environment guard
    raise SystemExit("scipy is required for this helper script") from exc


EDGE_PAIRS = ((0, 1), (0, 2), (1, 2))
FRAME_PERIOD = math.pi / 2


@dataclass(frozen=True)
class Edge:
    i: int
    j: int
    length: float
    angle: float


def dist4(phi: float, psi: float) -> float:
    """Distance on R / (pi/2)Z, valued in [0, pi/4]."""
    return abs((phi - psi + FRAME_PERIOD / 2) % FRAME_PERIOD - FRAME_PERIOD / 2)


def width_factor(t: float) -> float:
    return math.cos(t) + math.sin(t)


def triangle_points(a: float, b: float, c: float) -> list[tuple[float, float]]:
    """Return P1=(0,0), P2=(c,0), P3=(x,y) for side data a,b,c."""
    x = (b * b + c * c - a * a) / (2 * c)
    y2 = b * b - x * x
    if y2 < -1e-12:
        raise ValueError("side lengths do not satisfy the triangle inequalities")
    return [(0.0, 0.0), (c, 0.0), (x, math.sqrt(max(0.0, y2)))]


def normalized_edges(a: float, b: float, c: float) -> tuple[float, list[Edge]]:
    m = max(a, b, c)
    points = triangle_points(a / m, b / m, c / m)
    edges: list[Edge] = []
    for i, j in EDGE_PAIRS:
        vx = points[j][0] - points[i][0]
        vy = points[j][1] - points[i][1]
        edges.append(Edge(i, j, math.hypot(vx, vy), math.atan2(vy, vx)))
    return m, edges


def owner_dirs(owners: tuple[int, int, int]) -> list[tuple[int, int]]:
    """Convert owner bits for edges 01,02,12 into directed owner edges."""
    dirs = []
    for (i, j), owner in zip(EDGE_PAIRS, owners):
        dirs.append((i, j) if owner == 0 else (j, i))
    return dirs


def pattern_kind(owners: tuple[int, int, int]) -> str:
    outdegree = [0, 0, 0]
    for source, _target in owner_dirs(owners):
        outdegree[source] += 1
    return "cyclic" if outdegree == [1, 1, 1] else "transitive"


def pattern_cost(
    edges: list[Edge],
    owners: tuple[int, int, int],
    *,
    seed: int | None = None,
    maxiter: int = 500,
    popsize: int = 20,
    polish: bool = True,
) -> tuple[float, tuple[float, float, float]]:
    def objective(theta: tuple[float, float, float]) -> float:
        value = 0.0
        for edge, owner_bit in zip(edges, owners):
            owner = edge.i if owner_bit == 0 else edge.j
            other = edge.j if owner_bit == 0 else edge.i
            numerator = 1.0 + width_factor(dist4(theta[owner], theta[other]))
            denominator = 2.0 * edge.length * math.cos(dist4(theta[owner], edge.angle))
            value = max(value, numerator / denominator)
        return value

    result = differential_evolution(
        objective,
        [(0.0, FRAME_PERIOD)] * 3,
        tol=1e-10,
        maxiter=maxiter,
        popsize=popsize,
        polish=polish,
        seed=seed,
    )
    return float(result.fun), tuple(float(x) for x in result.x)


def cyclic_reversal_diagnostics(
    edges: list[Edge],
    owners: tuple[int, int, int],
    theta: tuple[float, float, float],
    *,
    tolerance: float = 1e-8,
) -> list[tuple[int, int, float, float, bool]]:
    """Report whether reversing a cyclic edge is no worse at these frames."""
    rows = []
    for edge, owner_bit in zip(edges, owners):
        owner = edge.i if owner_bit == 0 else edge.j
        other = edge.j if owner_bit == 0 else edge.i
        owner_delta = dist4(theta[owner], edge.angle)
        other_delta = dist4(theta[other], edge.angle)
        rows.append((
            owner,
            other,
            owner_delta,
            other_delta,
            other_delta <= owner_delta + tolerance,
        ))
    return rows


def evaluate(
    a: float,
    b: float,
    c: float,
    *,
    seed: int | None = None,
    maxiter: int = 500,
    popsize: int = 20,
    polish: bool = True,
) -> None:
    if min(a, b, c) <= 0:
        raise ValueError("side lengths must be positive")
    if a > b + c or b > a + c or c > a + b:
        raise ValueError("side lengths must satisfy the triangle inequalities")

    scale, edges = normalized_edges(a, b, c)
    rows = []
    for owners in itertools.product((0, 1), repeat=3):
        cost, theta = pattern_cost(
            edges,
            owners,
            seed=seed,
            maxiter=maxiter,
            popsize=popsize,
            polish=polish,
        )
        rows.append((cost, owners, pattern_kind(owners), theta))
    rows.sort(key=lambda row: row[0])

    threshold, owners, kind, theta = rows[0]
    print(f"scale=max(a,b,c): {scale:.12g}")
    print(f"threshold Lambda(T): {threshold:.12g}")
    print(f"realizable: {scale + 1e-10 >= threshold}")
    print(f"best pattern: {owners} ({kind})")
    print(
        "best frame angles degrees:",
        " ".join(f"{math.degrees(t):.8g}" for t in theta),
    )
    print()
    print("all pattern costs:")
    for cost, pattern, pattern_kind_name, _theta in rows:
        print(f"  {cost:.12g}  {pattern}  {pattern_kind_name}")

    cyclic_rows = [row for row in rows if row[2] == "cyclic"]
    if cyclic_rows:
        print()
        print("cyclic reversal diagnostics:")
        for cost, pattern, _kind, cyclic_theta in cyclic_rows:
            flags = cyclic_reversal_diagnostics(edges, pattern, cyclic_theta)
            status = "dominated-by-one-edge-reversal" if any(flag[-1] for flag in flags) else "strict-cycle"
            print(f"  {cost:.12g}  {pattern}  {status}")
            for owner, other, owner_delta, other_delta, reversible in flags:
                marker = "<= owner" if reversible else "> owner"
                print(
                    f"    {owner + 1}->{other + 1}: "
                    f"owner_delta={math.degrees(owner_delta):.8g}deg "
                    f"other_delta={math.degrees(other_delta):.8g}deg  {marker}"
                )


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("a", type=float)
    parser.add_argument("b", type=float)
    parser.add_argument("c", type=float)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--maxiter", type=int, default=500)
    parser.add_argument("--popsize", type=int, default=20)
    parser.add_argument("--no-polish", action="store_true")
    args = parser.parse_args()
    evaluate(
        args.a,
        args.b,
        args.c,
        seed=args.seed,
        maxiter=args.maxiter,
        popsize=args.popsize,
        polish=not args.no_polish,
    )


if __name__ == "__main__":
    main()
