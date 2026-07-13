#!/usr/bin/env python3
"""Replay the unconditional n=12, (e,w)=(12,13) unicyclic-shell audit.

Every connected unicyclic graph is a cycle with one rooted tree attached at
each cycle vertex.  The replay generates those graphs canonically, keeps the
P6-free order-twelve graphs of maximum degree at most seven, and applies only
exact graph, wall-order, and metric consequences.  In particular, it first
enumerates wall labels without a smooth wall-sandwich cut.  A rigid sandwich
would create two cycles on four vertices, so unicyclicity removes it without
an angular-smoothness hypothesis.  The two remaining wall-label orbits are
then removed by the exact adjacent-wall endpoint-rank equality case.

No floating-point geometry and no third-party packages are used.
"""

import itertools
from collections import Counter


ORDER = 12
SIDE_PATTERNS = (
    (2, 3, 4, 4),
    (3, 2, 4, 4),
    (3, 3, 3, 4),
    (3, 3, 4, 3),
)


def rooted_tree_codes(n_max):
    """Canonical parenthesis codes for all rooted trees up to ``n_max``."""
    by_size = {1: {"()"}}
    all_codes = [(1, "()")]
    for size in range(2, n_max + 1):
        codes = set()

        def forests(remaining, start, children):
            if remaining == 0:
                codes.add("(" + "".join(code for _, code in children) + ")")
                return
            for j in range(start, len(all_codes)):
                child_size, code = all_codes[j]
                if child_size > remaining:
                    break
                forests(
                    remaining - child_size,
                    j,
                    children + [(child_size, code)],
                )

        forests(size - 1, 0, [])
        by_size[size] = codes
        all_codes.extend((size, code) for code in sorted(codes))
        all_codes.sort()
    return by_size


def canonical_cycle(row):
    """Quotient a cyclic tuple by rotations and reflection."""
    row = tuple(row)
    images = []
    for base in (row, tuple(reversed(row))):
        for shift in range(len(row)):
            images.append(base[shift:] + base[:shift])
    return min(images)


def decode_tree(code, adjacency, root):
    """Attach the nonroot vertices of a rooted-tree code at ``root``."""
    position = 0

    def parse(parent=None, fixed_root=None):
        nonlocal position
        assert code[position] == "("
        position += 1
        if fixed_root is None:
            vertex = len(adjacency)
            adjacency.append(set())
        else:
            vertex = fixed_root
        if parent is not None:
            adjacency[vertex].add(parent)
            adjacency[parent].add(vertex)
        while code[position] == "(":
            parse(vertex)
        assert code[position] == ")"
        position += 1
        return vertex

    parse(fixed_root=root)
    assert position == len(code)


def graph_from_cycle(row):
    cycle_size = len(row)
    adjacency = [set() for _ in range(cycle_size)]
    for vertex in range(cycle_size):
        successor = (vertex + 1) % cycle_size
        adjacency[vertex].add(successor)
        adjacency[successor].add(vertex)
    for vertex, code in enumerate(row):
        decode_tree(code, adjacency, vertex)
    return adjacency


def distances(adjacency):
    order = len(adjacency)
    answer = [[99] * order for _ in range(order)]
    for start in range(order):
        answer[start][start] = 0
        queue = [start]
        for vertex in queue:
            for neighbour in adjacency[vertex]:
                if answer[start][neighbour] == 99:
                    answer[start][neighbour] = answer[start][vertex] + 1
                    queue.append(neighbour)
    return answer


def has_p6(adjacency):
    """Whether the graph contains a simple path on six vertices."""
    def extend(path):
        if len(path) == 6:
            return True
        return any(
            extend(path + [neighbour])
            for neighbour in adjacency[path[-1]]
            if neighbour not in path
        )

    return any(extend([vertex]) for vertex in range(len(adjacency)))


def unicyclic_graphs():
    """Generate the P6-free degree-at-most-seven unicyclic graphs of order 12."""
    trees = rooted_tree_codes(ORDER)
    # These are the classical rooted-tree counts and guard the generator.
    assert [len(trees[n]) for n in range(1, ORDER + 1)] == [
        1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842, 4766
    ]
    choices = [
        (size, code)
        for size in sorted(trees)
        for code in sorted(trees[size])
    ]
    cycle_rows = set()
    # A P6-free cycle has length at most five.
    for cycle_size in range(3, 6):
        def rows(remaining, row):
            slots = cycle_size - len(row)
            if slots == 0:
                if remaining == 0:
                    cycle_rows.add(canonical_cycle(row))
                return
            for tree_size, code in choices:
                if tree_size > remaining - (slots - 1):
                    break
                rows(remaining - tree_size, row + [code])

        rows(ORDER, [])

    answer = []
    for row in sorted(cycle_rows):
        adjacency = graph_from_cycle(row)
        if (
            len(adjacency) == ORDER
            and max(map(len, adjacency)) <= 7
            and not has_p6(adjacency)
        ):
            answer.append((row, adjacency, distances(adjacency)))
    assert len(answer) == 29
    return answer


def side_subsets(vertices, size):
    """All subsets of the requested size; no smoothness cut is made here."""
    return [frozenset(choice) for choice in itertools.combinations(vertices, size)]


def wall_labellings(adjacency, distance):
    """Enumerate all wall colourings surviving the necessary exact cuts."""
    order = len(adjacency)
    leaves = frozenset(
        vertex for vertex in range(order) if len(adjacency[vertex]) == 1
    )
    # All four walls occur.  A vertex of eccentricity at most two therefore
    # cannot touch a wall: the opposite-wall carrier would be too close.
    wallfree = frozenset(
        vertex for vertex in range(order) if max(distance[vertex]) <= 2
    )
    eligible = tuple(vertex for vertex in range(order) if vertex not in wallfree)
    by_size = {
        size: side_subsets(eligible, size) for size in (2, 3, 4)
    }
    answer = []

    for sizes in SIDE_PATTERNS:
        for left in by_size[sizes[0]]:
            for bottom in by_size[sizes[1]]:
                # This shell encloses five squares, so its left and bottom
                # wall sets have contact-graph distance at least three.
                if not all(
                    distance[u][v] >= 3 for u in left for v in bottom
                ):
                    continue
                for right in by_size[sizes[2]]:
                    if not all(
                        distance[u][v] >= 3 for u in left for v in right
                    ):
                        continue
                    if len(bottom & right) > 1:
                        continue
                    for top in by_size[sizes[3]]:
                        if not all(
                            distance[u][v] >= 3 for u in bottom for v in top
                        ):
                            continue
                        if len(right & top) > 1 or len(top & left) > 1:
                            continue

                        sides = (left, bottom, right, top)
                        label_count = [
                            sum(vertex in side for side in sides)
                            for vertex in range(order)
                        ]
                        if max(label_count) > 2:
                            continue
                        if not leaves <= {
                            vertex
                            for vertex, count in enumerate(label_count)
                            if count
                        }:
                            continue
                        # Since w-n=1, the number of double-corner squares is
                        # one more than the number of wallfree squares.
                        if sum(count == 2 for count in label_count) != (
                            sum(count == 0 for count in label_count) + 1
                        ):
                            continue

                        corners = (
                            left & bottom,
                            bottom & right,
                            right & top,
                            top & left,
                        )
                        if any(len(corner) > 1 for corner in corners):
                            continue
                        if corners[0]:
                            continue
                        # The remaining opposite corner pair is BR--LT.
                        if (
                            corners[1]
                            and corners[3]
                            and distance[next(iter(corners[1]))][
                                next(iter(corners[3]))
                            ]
                            < 4
                        ):
                            continue

                        triples = [
                            [
                                len(adjacency[vertex] & side) >= 3
                                for side in sides
                            ]
                            for vertex in range(order)
                        ]
                        # Adjacent common parents of triples on opposite walls
                        # have normal gap greater than sqrt(2).
                        if any(
                            any(
                                triples[u][a] and triples[v][b]
                                for a, b in ((0, 2), (2, 0), (1, 3), (3, 1))
                            )
                            for u in range(order)
                            for v in adjacency[u]
                            if u < v
                        ):
                            continue
                        answer.append(sides)
    return answer


def has_wall_sandwich(adjacency, sides):
    """Whether one parent has three neighbours on one wall.

    The wall-sandwich equality makes those three wall squares a consecutive
    axis-parallel row.  Its two consecutive wall contacts, together with the
    three contacts to the parent, have cycle rank two on four vertices.  Such
    a subgraph is impossible in the unicyclic contact graph.
    """
    return any(
        len(side & adjacency[parent]) >= 3
        for side in sides
        for parent in range(len(adjacency))
    )


def wall_label_tuple(sides):
    """Encode L, B, R, T labels as four bits at each vertex."""
    return tuple(
        sum(1 << side for side, vertices in enumerate(sides) if vertex in vertices)
        for vertex in range(ORDER)
    )


def residual_automorphisms(adjacency):
    """Automorphisms of the residual (1,2,3)-arm triangle graph."""
    answer = []
    for cycle_swap in (False, True):
        for two_arm in itertools.permutations((6, 7)):
            for three_arm in itertools.permutations((9, 10, 11)):
                image = list(range(ORDER))
                if cycle_swap:
                    image[1], image[2] = 2, 1
                image[6], image[7] = two_arm
                image[9], image[10], image[11] = three_arm
                assert all(
                    {image[neighbour] for neighbour in adjacency[vertex]}
                    == adjacency[image[vertex]]
                    for vertex in range(ORDER)
                )
                answer.append(image)
    assert len(answer) == 24
    return answer


def transform_wall_labels(labels, vertex_image, wall_image):
    """Apply one graph automorphism and one container-diagonal reflection."""
    answer = [0] * ORDER
    for vertex, bits in enumerate(labels):
        transformed = sum(
            1 << wall_image[side]
            for side in range(4)
            if bits & (1 << side)
        )
        answer[vertex_image[vertex]] = transformed
    return tuple(answer)


def canonical_residual_labels(adjacency, sides):
    """Canonicalize under graph automorphisms and reflection in x = y."""
    labels = wall_label_tuple(sides)
    wall_images = ((0, 1, 2, 3), (1, 0, 3, 2))
    return min(
        transform_wall_labels(labels, vertex_image, wall_image)
        for vertex_image in residual_automorphisms(adjacency)
        for wall_image in wall_images
    )


def wall_orders(side, sides, adjacency):
    """All possible orders on L or T, with corner and contact constraints."""
    assert side in (0, 3)
    vertices = sides[side]
    # Orders are bottom-to-top on L and left-to-right on T.
    first_corner = sides[0] & sides[1] if side == 0 else sides[0] & sides[3]
    last_corner = sides[0] & sides[3] if side == 0 else sides[2] & sides[3]
    answer = []
    for order in itertools.permutations(vertices):
        if first_corner and order[0] not in first_corner:
            continue
        if last_corner and order[-1] not in last_corner:
            continue
        position = {vertex: index for index, vertex in enumerate(order)}
        # Two physically meeting squares on one wall must be consecutive:
        # an intervening wall row gives tangential center gap at least two.
        if any(
            abs(position[u] - position[v]) != 1
            for u in vertices
            for v in adjacency[u] & vertices
            if u < v
        ):
            continue
        answer.append(order)
    assert answer
    return answer


def endpoint_equality_supported(adjacency, sides, left_order, top_order, parent):
    """Whether the exact rank-two LT elbow's forced contacts already exist."""
    corner = sides[0] & sides[3]
    if len(corner) != 1:
        return False
    corner_vertex = next(iter(corner))
    left_rank_one = left_order[-2]
    top_rank_one = top_order[1]
    required = (
        (parent, corner_vertex),
        (parent, left_rank_one),
        (parent, top_rank_one),
        (corner_vertex, left_rank_one),
        (corner_vertex, top_rank_one),
    )
    return all(v in adjacency[u] for u, v in required)


def endpoint_rank_bad_at_lt(adjacency, sides):
    """Whether every possible L/T order violates the LT endpoint lemma."""
    left_orders = wall_orders(0, sides, adjacency)
    top_orders = wall_orders(3, sides, adjacency)

    def order_is_bad(left_order, top_order):
        # Ranks count same-wall gaps from the top-left corner.
        left_rank = {
            vertex: len(left_order) - 1 - index
            for index, vertex in enumerate(left_order)
        }
        top_rank = {vertex: index for index, vertex in enumerate(top_order)}
        for parent in range(ORDER):
            for left_vertex in adjacency[parent] & sides[0]:
                for top_vertex in adjacency[parent] & sides[3]:
                    p = left_rank[left_vertex]
                    q = top_rank[top_vertex]
                    if p < 2 or q < 2:
                        continue
                    if p != 2 or q != 2:
                        return True
                    if not endpoint_equality_supported(
                        adjacency,
                        sides,
                        left_order,
                        top_order,
                        parent,
                    ):
                        return True
        return False

    return all(
        order_is_bad(left_order, top_order)
        for left_order in left_orders
        for top_order in top_orders
    )


def endpoint_rank_bad(adjacency, sides):
    """Whether LT or, after diagonal reflection, BR gives the contradiction."""
    reflected = (sides[1], sides[0], sides[3], sides[2])
    return endpoint_rank_bad_at_lt(
        adjacency, sides
    ) or endpoint_rank_bad_at_lt(adjacency, reflected)


def main():
    raw_graphs = []
    raw_total = 0
    for row, adjacency, distance in unicyclic_graphs():
        labellings = wall_labellings(adjacency, distance)
        if not labellings:
            continue
        raw_graphs.append((row, adjacency, distance, labellings))
        raw_total += len(labellings)

    assert len(raw_graphs) == 7
    assert Counter(len(labellings) for _, _, _, labellings in raw_graphs) == Counter(
        {2112: 1, 816: 1, 1362: 1, 288: 1, 584: 1, 1224: 1, 612: 1}
    )
    assert raw_total == 6998

    surviving_graphs = []
    sandwich_total = 0
    for row, adjacency, distance, labellings in raw_graphs:
        survivors = [
            sides
            for sides in labellings
            if not has_wall_sandwich(adjacency, sides)
        ]
        sandwich_total += len(survivors)
        if survivors:
            surviving_graphs.append((row, adjacency, distance, survivors))

    assert len(surviving_graphs) == 1
    row, adjacency, distance, labellings = surviving_graphs[0]
    assert sandwich_total == 72
    assert Counter(tuple(len(side) for side in sides) for sides in labellings) == Counter({
        (2, 3, 4, 4): 36,
        (3, 2, 4, 4): 36,
    })
    del distance
    # The residual graph is a triangle with height-two arms of sizes 1,2,3.
    assert len(row) == 3
    assert Counter(map(len, adjacency)) == Counter({1: 6, 2: 3, 3: 1, 4: 1, 5: 1})
    nonleaves = [v for v in range(ORDER) if len(adjacency[v]) > 1]
    graph_distance = distances(adjacency)
    assert all(graph_distance[u][v] <= 2 for u in nonleaves for v in nonleaves)
    assert sorted(
        sum(len(adjacency[v]) == 1 for v in adjacency[parent])
        for parent in nonleaves
        if any(len(adjacency[v]) == 1 for v in adjacency[parent])
    ) == [1, 2, 3]

    orbit_counts = Counter(
        canonical_residual_labels(adjacency, sides) for sides in labellings
    )
    assert orbit_counts == Counter({
        (0, 1, 1, 8, 9, 8, 4, 12, 0, 2, 4, 6): 24,
        (0, 1, 8, 1, 9, 8, 4, 12, 0, 2, 4, 6): 48,
    })

    endpoint_survivors = [
        sides for sides in labellings if not endpoint_rank_bad(adjacency, sides)
    ]
    assert not endpoint_survivors
    print(
        "graphs=29 raw-graphs=7 raw-labellings=6998 "
        "after-sandwich=72 orbits=2 endpoint-survivors=0"
    )


if __name__ == "__main__":
    main()
