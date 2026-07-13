#!/usr/bin/env python3
"""Replay the nested-shell pruning of the P6-free component ledger.

This is finite integer bookkeeping, not a packing search.  It starts from
the 27 rows certified by s17_p6_component_ledger.py and applies only:

* the relative-isoperimetric lower bound on the graph distance of a shell;
* the corresponding P6-free edge caps;
* the fact that every nonouter shell can use only the six left/bottom wall
  rows left after the outer component's compulsory two rows.
"""

from itertools import permutations

from s17_p6_component_ledger import EXPECTED, edge_cap, spanning_edge_cap


def unique_permutations(parts: tuple[int, ...]):
    """Yield inner-to-outer component orders without duplicates."""

    yield from sorted(set(permutations(parts)))


def forced_distance(enclosed: int) -> int | None:
    """Conservative integer consequence of m <= 2(d+1)^2/pi.

    The successive capacities for d=0,1,2,3,4 lie below
    1,3,6,11,16.  Thus the returned distance is necessary.  None
    means that a P6-free component (diameter at most four) cannot enclose
    that many unit-square interiors.
    """

    if enclosed == 0:
        return 0
    if enclosed <= 2:
        return 1
    if enclosed <= 5:
        return 2
    if enclosed <= 10:
        return 3
    if enclosed <= 15:
        return 4
    return None


def diameter_four_edge_cap(n: int) -> int:
    """Edge cap for a connected P6-free graph of diameter at least four."""

    return min(spanning_edge_cap(n), 2 * n - 6)


def forced_edge_cap(n: int, distance: int) -> int | None:
    if distance > min(4, n - 1):
        return None
    cap = edge_cap(n)
    if distance >= 3:
        cap = min(cap, spanning_edge_cap(n))
    if distance >= 4:
        cap = min(cap, diameter_four_edge_cap(n))
    return cap


def viable_orders(parts: tuple[int, ...]):
    # The preceding four-component argument first eliminates 7+5+4+1 by
    # its exact anchored K4 and then eliminates 6+5+5+1 isoperimetrically.
    if len(parts) == 4:
        return []
    viable = []
    for order in unique_permutations(parts):
        enclosed = 0
        wall_demands = []
        distances = []
        valid = True
        for n in order:
            distance = forced_distance(enclosed)
            if distance is None:
                valid = False
                break
            cap = forced_edge_cap(n, distance)
            if cap is None:
                valid = False
                break
            wall_demands.append(max(2, 2 * n - cap))
            distances.append(distance)
            enclosed += n

        if not valid:
            continue
        if sum(wall_demands[:-1]) > 6:
            continue
        if sum(wall_demands) > 15:
            continue
        viable.append((order, tuple(wall_demands), tuple(distances)))
    return viable


ELIMINATED = {
    (9, 7, 1),
    (9, 6, 2),
    (8, 8, 1),
    (8, 7, 2),
    (8, 6, 3),
    (7, 7, 3),
    (7, 5, 4, 1),
    (6, 5, 5, 1),
}


if __name__ == "__main__":
    rows = [parts for parts, _baseline, _extra in EXPECTED]
    eliminated = {parts for parts in rows if not viable_orders(parts)}
    assert eliminated == ELIMINATED

    for parts in rows:
        orders = viable_orders(parts)
        if not orders:
            print(f"{'+'.join(map(str, parts)):>10}  eliminated")
            continue
        rendered = ", ".join(
            f"{'-'.join(map(str, order))}"
            f"[w={','.join(map(str, walls))};"
            f"d={','.join(map(str, distances))}]"
            for order, walls, distances in orders
        )
        print(f"{'+'.join(map(str, parts)):>10}  {rendered}")

    print(f"rows={len(rows) - len(eliminated)}")
