#!/usr/bin/env python3
"""Replay the P6-free component-size ledger in the s(17) kite note.

The script uses only the integer consequences proved in
Proposition ``The global P6-free component ledger``.  It deliberately does
not search for packings or contact graphs.
"""

from itertools import product


def partitions(total: int, largest: int | None = None):
    if total == 0:
        yield ()
        return
    largest = min(total, largest if largest is not None else total)
    for first in range(largest, 0, -1):
        for tail in partitions(total - first, first):
            yield (first,) + tail


def edge_cap(n: int) -> int:
    small = {1: 0, 2: 1, 3: 3, 4: 6, 5: 8, 6: 8}
    if n in small:
        return small[n]
    return max(n + 2, 3 * (n - 1) // 2)


def wall_baseline(n: int) -> int:
    return 2 * n - edge_cap(n)


def spanning_edge_cap(n: int) -> int | None:
    if n <= 3:
        return None
    if n == 4:
        return 3
    if n == 5:
        return 6
    if n == 6:
        return 7
    if n <= 14:
        return n + 2
    return n + 1


def spanning_deficiency(n: int) -> int | None:
    cap = spanning_edge_cap(n)
    return None if cap is None else edge_cap(n) - cap


def minimum_extra_deficiency(parts: tuple[int, ...]) -> int | None:
    """Minimize the necessary deficiency over short/long declarations.

    A long component has graph diameter at least three.  A short component
    spends every wall row beyond its compulsory left and bottom rows in the
    global left/bottom excess capacity.  ``long_bits`` is therefore a tiny
    exhaustive check (at most sixteen cases).
    """

    component_count = len(parts)
    left_bottom_excess_capacity = 8 - 2 * component_count
    best = None

    for long_bits in product((False, True), repeat=component_count):
        if not any(long_bits):
            continue

        deficiency = 0
        short_excess = 0
        short_order_fours = 0
        valid = True

        for n, is_long in zip(parts, long_bits):
            if is_long:
                cost = spanning_deficiency(n)
                if cost is None:
                    valid = False
                    break
                deficiency += cost
                continue

            # Equality in the large-component cap has a degree-(n-1) hub,
            # so the physical degree-seven bound costs an edge for n >= 9.
            short_cost = int(n >= 9)
            deficiency += short_cost
            short_excess += wall_baseline(n) + short_cost - 2
            short_order_fours += int(n == 4)

        if not valid or short_excess > left_bottom_excess_capacity:
            continue

        # Four components force a bottom-left corner and exclude every
        # exact anchored K4.  A singleton component is itself that corner
        # and gives the same exclusion.  Otherwise at most one is possible.
        exact_k4_allowance = 0 if component_count == 4 or 1 in parts else 1
        deficient_order_fours = max(0, short_order_fours - exact_k4_allowance)
        deficiency += deficient_order_fours
        short_excess += deficient_order_fours
        if short_excess > left_bottom_excess_capacity:
            continue

        if best is None or deficiency < best:
            best = deficiency

    return best


def candidate_rows():
    rows = []
    for parts in partitions(17):
        if len(parts) > 4 or parts.count(1) > 1:
            continue
        baseline = sum(wall_baseline(n) for n in parts)
        extra = minimum_extra_deficiency(parts)
        if extra is not None and baseline + extra <= 15:
            rows.append((parts, baseline, extra))
    rows.sort(key=lambda row: (len(row[0]), tuple(-n for n in row[0])))
    return rows


EXPECTED = [
    ((14, 3), 12, 3),
    ((13, 4), 10, 3),
    ((12, 5), 10, 2),
    ((11, 6), 11, 2),
    ((10, 7), 12, 1),
    ((9, 8), 12, 1),
    ((12, 4, 1), 12, 3),
    ((11, 5, 1), 11, 2),
    ((11, 4, 2), 12, 2),
    ((11, 3, 3), 13, 2),
    ((10, 6, 1), 13, 1),
    ((10, 5, 2), 12, 1),
    ((10, 4, 3), 12, 1),
    ((9, 7, 1), 13, 1),
    ((9, 6, 2), 13, 2),
    ((9, 5, 3), 11, 1),
    ((9, 4, 4), 10, 2),
    ((8, 8, 1), 14, 0),
    ((8, 7, 2), 14, 0),
    ((8, 6, 3), 13, 1),
    ((8, 5, 4), 10, 0),
    ((7, 7, 3), 13, 0),
    ((7, 6, 4), 11, 0),
    ((7, 5, 5), 9, 0),
    ((6, 6, 5), 10, 1),
    ((7, 5, 4, 1), 11, 3),
    ((6, 5, 5, 1), 10, 1),
]


if __name__ == "__main__":
    rows = candidate_rows()
    assert rows == EXPECTED
    for parts, baseline, extra in rows:
        print(f"{'+'.join(map(str, parts)):>10}  R={baseline:2d}  M={extra}")
    print(f"rows={len(rows)}")
