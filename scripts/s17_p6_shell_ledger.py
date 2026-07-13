#!/usr/bin/env python3
"""Replay the nested-shell pruning of the P6-free component ledger.

This is finite integer bookkeeping, not a packing search.  It starts from
the 27 rows certified by s17_p6_component_ledger.py and applies only:

* the polygonal relative-isoperimetric lower bound on the graph distance of
  a shell;
* the same-wall lower bound obtained from cumulative left/bottom wall rows;
* the corresponding P6-free edge caps;
* the half-lens common-neighbour obstruction in a four-edge geodesic;
* the fact that every nonouter shell can use only the six left/bottom wall
  rows left after the outer component's compulsory two rows;
* the corner-triple obstruction in the forced order 1-4-12;
* the anchored-block wall-follower obstruction in the forced order 4-4-9;
* the two-crosscut page charge in the forced order 4-5-8;
* the six-wall-neighbour obstruction in the exact 3-14 row;
* the equality wall-colouring charge in the forced order 4-13;
* the extremal-wall crosscut charge in the forced order 3-5-9;
* the adjacent-wall fan and saturated-corner charges in the forced outer
  order-eleven equality cases;
* the corner-to-opposite-walls diagonal charge in the forced outer
  order-ten equality cases;
* the exact inner-corner elbow in the forced order 8-9;
* the four-wall-vertex path obstruction in the forced order 5-5-7.
"""

from itertools import permutations

from s17_p6_component_ledger import EXPECTED, edge_cap, spanning_edge_cap


def unique_permutations(parts: tuple[int, ...]):
    """Yield inner-to-outer component orders without duplicates."""

    yield from sorted(set(permutations(parts)))


def forced_distance(enclosed: int) -> int | None:
    """Integer consequence of the polygonal contact-shell inequality.

    For a d-edge crosscut with k=d+1 path squares, the bound is

        m <= k/2 * (cot(pi/(4k)) - 1).

    Its integer capacities for d=0,1,2,3,4 are 0,1,4,8,13.  None means
    that a P6-free component (diameter at most four) cannot enclose that
    many unit-square interiors.
    """

    if enclosed == 0:
        return 0
    if enclosed <= 1:
        return 1
    if enclosed <= 4:
        return 2
    if enclosed <= 8:
        return 3
    if enclosed <= 13:
        return 4
    return None


def coarse_forced_distance(enclosed: int) -> int | None:
    """Integer consequence of the preceding smooth isoperimetric bound."""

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
    """Physical edge cap for a P6-free graph with a four-edge geodesic."""

    if n == 5:
        geodesic_cap = 4
    else:
        outside = n - 5
        geodesic_cap = 4 + max(outside + 1, 3 * outside // 2)
    return min(spanning_edge_cap(n), geodesic_cap)


def forced_edge_cap(n: int, distance: int) -> int | None:
    if distance > min(4, n - 1):
        return None
    cap = edge_cap(n)
    if distance >= 2:
        # The selected wall squares are distinct and nonadjacent.
        cap = min(cap, n * (n - 1) // 2 - 1)
    if distance >= 3:
        cap = min(cap, spanning_edge_cap(n))
    if distance >= 4:
        cap = min(cap, diameter_four_edge_cap(n))
    return cap


def coarse_forced_edge_cap(n: int, distance: int) -> int | None:
    """Edge caps used at the preceding smooth-isoperimetric stage."""

    if distance > min(4, n - 1):
        return None
    cap = edge_cap(n)
    if distance >= 3:
        cap = min(cap, spanning_edge_cap(n))
    if distance >= 4:
        cap = min(cap, diameter_four_edge_cap(n))
    return cap


def wall_count_distance(prefix_walls: int, own_walls: int, outer: bool) -> int:
    """Distance forced by cumulative nested left/bottom wall rows.

    If the relevant components use ``s`` left/bottom rows in total, the
    same-wall gap makes the selected endpoint centers farther than
    ``(s - 2) / sqrt(2)``.  A contact path of ``d`` edges has center length
    at most ``d * sqrt(2)``, so ``d >= floor(s / 2)``.  Every wall row of a
    nonouter component is on the left or bottom; for the outer component we
    count only its two compulsory rows there.
    """

    left_bottom_walls = prefix_walls + (2 if outer else own_walls)
    return left_bottom_walls // 2


def close_wall_distance_feedback(order: tuple[int, ...]):
    """Find the least wall-demand/distance fixed point for one shell order."""

    wall_demands = [max(2, 2 * n - edge_cap(n)) for n in order]

    while True:
        enclosed = 0
        prefix_walls = 0
        next_walls = []
        distances = []

        for index, n in enumerate(order):
            area_distance = forced_distance(enclosed)
            if area_distance is None:
                return None

            if index == 0:
                cumulative_distance = 0
            else:
                cumulative_distance = wall_count_distance(
                    prefix_walls,
                    wall_demands[index],
                    outer=index == len(order) - 1,
                )
            distance = max(area_distance, cumulative_distance)
            cap = forced_edge_cap(n, distance)
            if cap is None:
                return None

            demand = max(wall_demands[index], 2, 2 * n - cap)
            next_walls.append(demand)
            distances.append(distance)
            if index < len(order) - 1:
                prefix_walls += demand
            enclosed += n

        if next_walls == wall_demands:
            return tuple(next_walls), tuple(distances)
        wall_demands = next_walls


def corner_triple_obstruction(
    order: tuple[int, ...],
    wall_demands: tuple[int, ...],
    distances: tuple[int, ...],
) -> bool:
    """Recognize the exact 1-4-12 corner-triple contradiction.

    The singleton is a bottom-left corner square.  Exact total wall demand
    forces the middle four-vertex component to have three distinct
    left/bottom wall squares, split 2+1 between the walls.  Every one of the
    two cross-wall pairs must be a nonedge by the corner-triple lemma, so
    the component has at most four edges.  Rank would then require at least
    four wall rows, contradicting its forced demand three.
    """

    if order != (1, 4, 12):
        return False
    assert wall_demands == (2, 3, 10)
    assert distances == (0, 2, 3)
    assert sum(wall_demands) == 15
    cross_wall_non_edges = 2
    middle_edge_cap = 4 * 3 // 2 - cross_wall_non_edges
    assert 2 * 4 - middle_edge_cap == 4 > wall_demands[1]
    return True


def anchored_block_obstruction(
    order: tuple[int, ...],
    wall_demands: tuple[int, ...],
    distances: tuple[int, ...],
) -> bool:
    """Recognize the exact 4-4-9 anchored-block contradiction.

    Feedback forces wall demands 2,3,7.  The inner four-component is
    therefore a physical K4 and tiles an anchored side-two block.  Its open
    unit incircle prevents every cross-wall contact in the next component.
    Three distinct wall squares split 2+1, so that component misses at least
    two of its six possible edges and cannot have the five edges required by
    rank.
    """

    if order != (4, 4, 9):
        return False
    assert wall_demands == (2, 3, 7)
    assert distances == (0, 2, 3)
    cross_wall_non_edges = 2
    middle_edge_cap = 4 * 3 // 2 - cross_wall_non_edges
    assert 2 * 4 - middle_edge_cap == 4 > wall_demands[1]
    return True


def two_crosscut_page_obstruction(
    order: tuple[int, ...],
    wall_demands: tuple[int, ...],
    distances: tuple[int, ...],
) -> bool:
    """Recognize the exact 4-5-8 two-crosscut contradiction.

    The displayed demands are only the least fixed point.  The geometric
    proof separately audits every possible extra inner wall row.  An exact
    anchored inner K4 is excluded by the common-neighbour strengthening of
    the wall-follower lemma.  Otherwise rank and the six-row inner capacity
    force actual inner demands 3,2.  The middle graph is K5 minus two edges,
    and its two common-neighbour wall routes enclose one another's page in
    addition to the four-square inner shell.  The three-chord shell capacity
    is less than five.
    """

    if order != (4, 5, 8):
        return False
    assert wall_demands == (2, 2, 8)
    assert distances == (0, 2, 4)
    return True


def independent_wall_neighbour_obstruction(
    order: tuple[int, ...],
    wall_demands: tuple[int, ...],
    distances: tuple[int, ...],
) -> bool:
    """Recognize the exact 3-14 independent-neighbour contradiction.

    Equality makes the large graph three triangles at a hub, one bridge,
    and six pendant leaves at its far endpoint.  The leaves are pairwise
    physically nonmeeting, all contact the same square, and all need wall
    rows.  The six-wall-neighbour lemma forbids this in side 23/5.
    """

    if order != (3, 14):
        return False
    assert wall_demands == (3, 12)
    assert distances == (0, 2)
    assert sum(wall_demands) == 15
    return True


def inner_corner_elbow_obstruction(
    order: tuple[int, ...],
    wall_demands: tuple[int, ...],
    distances: tuple[int, ...],
) -> bool:
    """Recognize the exact inner-corner contradiction in order 8-9.

    The inner component saturates its six-row left/bottom capacity and its
    order-eight edge cap.  Its equality graph has a universal vertex.  Four
    contacts on each of the left and bottom walls force a common corner
    square; exact same-wall separation then rigidifies the three-by-three
    corner elbow and exhibits a physical P6 inside the inner component.
    """

    if order != (8, 9):
        return False
    assert wall_demands == (6, 8)
    assert distances == (0, 4)
    return True


def middle_wall_path_obstruction(
    order: tuple[int, ...],
    wall_demands: tuple[int, ...],
    distances: tuple[int, ...],
) -> bool:
    """Recognize the four-wall-vertex contradiction in order 5-5-7.

    The first two components saturate their six-row left/bottom capacity,
    with demands two and four.  Four contacts on each wall force the unique
    bottom-left corner square into the first component, so the middle
    component's four rows lie on four distinct vertices.  Its shell encloses
    five squares, however, so every cross-wall path needs two nonwall
    internal vertices.  An order-five component has only one left.
    """

    if order != (5, 5, 7):
        return False
    assert wall_demands == (2, 4, 7)
    assert distances == (0, 3, 4)
    return True


def extremal_outer_wall_charges(
    order: tuple[int, ...],
    wall_demands: tuple[int, ...],
    distances: tuple[int, ...],
) -> tuple[int, ...]:
    """Apply the orientation-sensitive charges on surviving outer shells.

    In order 4-13, equality in the order-thirteen edge cap gives the
    friendship graph with five leaves.  Opposite-wall type colouring,
    the six-wall-neighbour obstruction, and exact same-wall separation
    rule out all possible 11--13-row realizations, so the outer component
    pays one edge deficiency and demands at least twelve wall rows.

    In order 3-5-9, an exact seven-row outer component is the same
    friendship graph with one leaf.  Its extremal left-to-bottom path has
    one additional same-component wall square on its corner side.  Charging
    that square raises the enclosed area from eight to nine, beyond the
    four-chord polygonal-shell capacity, so the outer demand is at least
    eight.

    In orders 7-10 and 2-5-10, equality at eight outer wall rows gives
    three triangle pages at a hub, a bridge, and two leaves at its other
    endpoint.  The distance-three wall colouring forces a double-labelled
    leaf at the top-left or bottom-right corner and a three-page wall at
    the opposite end.  Projecting the bridge onto the corresponding
    diagonal makes its center displacement exceed the contact bound, so
    the outer demand is at least nine.

    In order 5-12, equality at ten outer wall rows gives three triangle
    pages at a hub, one bridge, and four leaves.  Exact row independence
    removes the 6+4 page--leaf wall split.  In the remaining 5+5 split,
    the two adjacent-wall neighbour fans at the ends of the bridge force
    its diagonal projection beyond the physical-contact bound.  Thus the
    outer demand is at least eleven.

    In orders 6-11 and 1-5-11, equality at nine outer wall rows gives six
    pages in three triangles at a hub, one bridge, and three leaves.  A
    5+4 page--leaf split is excluded by one adjacent-wall fan and the
    opposite corner leaf.  In the 6+3 split, the inner wall distribution
    either exceeds a side capacity or saturates both sides; the resulting
    corner telescope again pushes the bridge beyond its contact bound.
    Thus the outer demand is at least ten.

    All charges concern the outermost component, so they cannot feed back
    into a later shell distance.
    """

    charged = list(wall_demands)
    if order == (4, 13):
        assert wall_demands == (2, 11)
        assert distances == (0, 2)
        charged[-1] = 12
    if order == (3, 5, 9):
        assert wall_demands == (3, 2, 7)
        assert distances == (0, 2, 3)
        charged[-1] = 8
    if order == (7, 10):
        assert wall_demands == (5, 8)
        assert distances == (0, 3)
        charged[-1] = 9
    if order == (2, 5, 10):
        assert wall_demands == (3, 2, 8)
        assert distances == (0, 2, 3)
        charged[-1] = 9
    if order == (5, 12):
        assert wall_demands == (2, 10)
        assert distances == (0, 3)
        charged[-1] = 11
    if order == (6, 11):
        assert wall_demands == (4, 9)
        assert distances == (0, 3)
        charged[-1] = 10
    if order == (1, 5, 11):
        assert wall_demands == (2, 2, 9)
        assert distances == (0, 2, 3)
        charged[-1] = 10
    return tuple(charged)


def viable_orders(
    parts: tuple[int, ...], *, apply_anchored_block: bool = True,
    apply_two_crosscut_page: bool = True,
    apply_independent_neighbours: bool = True,
    apply_inner_corner_elbow: bool = True,
    apply_middle_wall_path: bool = True,
):
    # The preceding four-component argument first eliminates 7+5+4+1 by
    # its exact anchored K4 and then eliminates 6+5+5+1 isoperimetrically.
    if len(parts) == 4:
        return []
    viable = []
    for order in unique_permutations(parts):
        closed = close_wall_distance_feedback(order)
        if closed is None:
            continue
        wall_demands, distances = closed
        wall_demands = extremal_outer_wall_charges(
            order, wall_demands, distances
        )
        if sum(wall_demands[:-1]) > 6:
            continue
        if sum(wall_demands) > 15:
            continue
        if corner_triple_obstruction(order, wall_demands, distances):
            continue
        if apply_anchored_block and anchored_block_obstruction(
            order, wall_demands, distances
        ):
            continue
        if apply_two_crosscut_page and two_crosscut_page_obstruction(
            order, wall_demands, distances
        ):
            continue
        if (
            apply_independent_neighbours
            and independent_wall_neighbour_obstruction(
                order, wall_demands, distances
            )
        ):
            continue
        if (
            apply_inner_corner_elbow
            and inner_corner_elbow_obstruction(
                order, wall_demands, distances
            )
        ):
            continue
        if (
            apply_middle_wall_path
            and middle_wall_path_obstruction(
                order, wall_demands, distances
            )
        ):
            continue
        viable.append((order, tuple(wall_demands), tuple(distances)))
    return viable


def coarse_viable_orders(parts: tuple[int, ...]):
    """Replay the nineteen-row stage before the polygonal sharpening."""

    if len(parts) == 4:
        return []
    viable = []
    for order in unique_permutations(parts):
        enclosed = 0
        wall_demands = []
        distances = []
        for n in order:
            distance = coarse_forced_distance(enclosed)
            if distance is None:
                break
            cap = coarse_forced_edge_cap(n, distance)
            if cap is None:
                break
            wall_demands.append(max(2, 2 * n - cap))
            distances.append(distance)
            enclosed += n
        else:
            if sum(wall_demands[:-1]) <= 6 and sum(wall_demands) <= 15:
                viable.append((order, tuple(wall_demands), tuple(distances)))
    return viable


ELIMINATED = {
    (14, 3),
    (9, 8),
    (12, 4, 1),
    (11, 4, 2),
    (11, 3, 3),
    (10, 6, 1),
    (10, 4, 3),
    (9, 7, 1),
    (9, 6, 2),
    (9, 4, 4),
    (8, 5, 4),
    (8, 8, 1),
    (8, 7, 2),
    (8, 6, 3),
    (7, 7, 3),
    (7, 6, 4),
    (7, 5, 5),
    (6, 6, 5),
    (7, 5, 4, 1),
    (6, 5, 5, 1),
}

CORNER_ELBOW_ELIMINATED = ELIMINATED - {(7, 5, 5)}

INDEPENDENT_ELIMINATED = CORNER_ELBOW_ELIMINATED - {(9, 8)}

PAGE_ELIMINATED = INDEPENDENT_ELIMINATED - {(14, 3)}

ANCHORED_ELIMINATED = PAGE_ELIMINATED - {(8, 5, 4)}

WALL_DISTANCE_ELIMINATED = ANCHORED_ELIMINATED - {(9, 4, 4)}

SHELL_ELIMINATED = {
    (9, 7, 1),
    (9, 6, 2),
    (8, 8, 1),
    (8, 7, 2),
    (8, 6, 3),
    (7, 7, 3),
    (7, 5, 4, 1),
    (6, 5, 5, 1),
}


EXPECTED_SURVIVORS = {
    (13, 4): (((4, 13), (2, 12), (0, 2)),),
    (12, 5): (((5, 12), (2, 11), (0, 3)),),
    (11, 6): (((6, 11), (4, 10), (0, 3)),),
    (10, 7): (((7, 10), (5, 9), (0, 3)),),
    (11, 5, 1): (((1, 5, 11), (2, 2, 10), (0, 2, 3)),),
    (10, 5, 2): (((2, 5, 10), (3, 2, 9), (0, 2, 3)),),
    (9, 5, 3): (((3, 5, 9), (3, 2, 8), (0, 2, 3)),),
}


if __name__ == "__main__":
    assert tuple(diameter_four_edge_cap(n) for n in range(5, 11)) == (
        4, 6, 7, 8, 10, 11
    )
    rows = [parts for parts, _baseline, _extra in EXPECTED]
    shell_eliminated = {
        parts for parts in rows if not coarse_viable_orders(parts)
    }
    assert shell_eliminated == SHELL_ELIMINATED
    assert len(rows) - len(shell_eliminated) == 19

    wall_distance_eliminated = {
        parts
        for parts in rows
        if not viable_orders(
            parts,
            apply_anchored_block=False,
            apply_two_crosscut_page=False,
            apply_independent_neighbours=False,
            apply_inner_corner_elbow=False,
            apply_middle_wall_path=False,
        )
    }
    assert wall_distance_eliminated == WALL_DISTANCE_ELIMINATED
    assert len(rows) - len(wall_distance_eliminated) == 12

    anchored_eliminated = {
        parts
        for parts in rows
        if not viable_orders(
            parts,
            apply_two_crosscut_page=False,
            apply_independent_neighbours=False,
            apply_inner_corner_elbow=False,
            apply_middle_wall_path=False,
        )
    }
    assert anchored_eliminated == ANCHORED_ELIMINATED
    assert len(rows) - len(anchored_eliminated) == 11

    page_eliminated = {
        parts
        for parts in rows
        if not viable_orders(
            parts,
            apply_independent_neighbours=False,
            apply_inner_corner_elbow=False,
            apply_middle_wall_path=False,
        )
    }
    assert page_eliminated == PAGE_ELIMINATED
    assert len(rows) - len(page_eliminated) == 10

    independent_eliminated = {
        parts
        for parts in rows
        if not viable_orders(
            parts,
            apply_inner_corner_elbow=False,
            apply_middle_wall_path=False,
        )
    }
    assert independent_eliminated == INDEPENDENT_ELIMINATED
    assert len(rows) - len(independent_eliminated) == 9

    corner_elbow_eliminated = {
        parts
        for parts in rows
        if not viable_orders(parts, apply_middle_wall_path=False)
    }
    assert corner_elbow_eliminated == CORNER_ELBOW_ELIMINATED
    assert len(rows) - len(corner_elbow_eliminated) == 8

    eliminated = {parts for parts in rows if not viable_orders(parts)}
    assert eliminated == ELIMINATED
    assert len(rows) - len(eliminated) == 7

    survivors = {
        parts: tuple(viable_orders(parts))
        for parts in rows
        if viable_orders(parts)
    }
    assert survivors == EXPECTED_SURVIVORS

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
