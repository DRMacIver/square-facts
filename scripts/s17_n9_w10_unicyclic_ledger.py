#!/usr/bin/env python3
"""Replay the unconditional prefix of the n=9, (e,w)=(9,10) shell audit.

This reuses the canonical rooted-tree generator from the order-twelve replay,
then applies the order-nine side counts.  It enumerates labels before using
the rigid wall-sandwich consequence, quotients the residual labels by graph
automorphisms and diagonal reflection, and applies the exact wall-endpoint
rank obstruction.  The replay records, rather than discards, the residual
nonsmooth corner-cusp and branch-fan escapes, then retains the old smooth
zero-owner-escape check as a separate final branch.  All computations are
finite and exact.
"""

import itertools
from collections import Counter


ORDER = 9
SIDE_PATTERNS = (
    (1, 1, 4, 4),
    (1, 2, 4, 3),
    (1, 2, 3, 4),
    (2, 1, 4, 3),
    (2, 1, 3, 4),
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
    row = tuple(row)
    images = []
    for base in (row, tuple(reversed(row))):
        for shift in range(len(row)):
            images.append(base[shift:] + base[:shift])
    return min(images)


def decode_tree(code, adjacency, root):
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
    trees = rooted_tree_codes(ORDER)
    assert [len(trees[n]) for n in range(1, ORDER + 1)] == [
        1, 1, 2, 4, 9, 20, 48, 115, 286
    ]
    choices = [
        (size, code)
        for size in sorted(trees)
        for code in sorted(trees[size])
    ]
    cycle_rows = set()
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
    assert len(answer) == 19
    return answer


def side_subsets(vertices, size):
    """All subsets of the requested size; no smoothness cut is made here."""
    return [frozenset(choice) for choice in itertools.combinations(vertices, size)]


def wall_labellings(adjacency, distance):
    leaves = frozenset(
        vertex for vertex in range(ORDER) if len(adjacency[vertex]) == 1
    )
    eligible = tuple(
        vertex for vertex in range(ORDER) if max(distance[vertex]) >= 3
    )
    by_size = {
        size: side_subsets(eligible, size)
        for size in (1, 2, 3, 4)
    }
    answer = []

    for sizes in SIDE_PATTERNS:
        for left in by_size[sizes[0]]:
            for bottom in by_size[sizes[1]]:
                # The outer shell encloses the other eight squares, so its
                # left and bottom wall sets have graph distance at least 3.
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
                            for vertex in range(ORDER)
                        ]
                        if max(label_count) > 2:
                            continue
                        if not leaves <= {
                            vertex
                            for vertex, count in enumerate(label_count)
                            if count
                        }:
                            continue
                        # Here w-n=1, so double corners outnumber wallfree
                        # vertices by exactly one.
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
                        if (
                            corners[1]
                            and corners[3]
                            and distance[next(iter(corners[1]))][
                                next(iter(corners[3]))
                            ]
                            < 4
                        ):
                            continue
                        answer.append(sides)
    return answer


def has_wall_sandwich(adjacency, sides):
    """Whether one parent has three neighbours on one wall.

    The rigid sandwich adds the two contacts between consecutive wall
    squares.  Together with the three parent contacts, those five edges have
    cycle rank two on four vertices, impossible in a unicyclic graph.
    """
    return any(
        len(side & adjacency[parent]) >= 3
        for side in sides
        for parent in range(ORDER)
    )


def wall_label_tuple(sides):
    """Encode L, B, R, T labels as four bits at each vertex."""
    return tuple(
        sum(1 << side for side, vertices in enumerate(sides) if v in vertices)
        for v in range(ORDER)
    )


def graph_automorphisms(adjacency):
    """Enumerate graph automorphisms, first respecting vertex degrees."""
    by_degree = {}
    for vertex, neighbours in enumerate(adjacency):
        by_degree.setdefault(len(neighbours), []).append(vertex)
    classes = [by_degree[degree] for degree in sorted(by_degree)]
    answer = []
    for images in itertools.product(
        *(itertools.permutations(vertices) for vertices in classes)
    ):
        image = list(range(ORDER))
        for sources, targets in zip(classes, images):
            for source, target in zip(sources, targets):
                image[source] = target
        if all(
            {image[neighbour] for neighbour in adjacency[vertex]}
            == adjacency[image[vertex]]
            for vertex in range(ORDER)
        ):
            answer.append(tuple(image))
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


def canonical_wall_labels(sides, automorphisms):
    """Canonicalize under graph automorphisms and reflection in x = y."""
    labels = wall_label_tuple(sides)
    wall_images = ((0, 1, 2, 3), (1, 0, 3, 2))
    return min(
        transform_wall_labels(labels, vertex_image, wall_image)
        for vertex_image in automorphisms
        for wall_image in wall_images
    )


def wall_orders(side, sides, adjacency):
    """All wall orders allowed by corner carriers and known wall contacts."""
    vertices = tuple(sorted(sides[side]))
    # L and R run bottom-to-top; B and T run left-to-right.
    start_corner = {
        0: sides[0] & sides[1],
        1: sides[0] & sides[1],
        2: sides[1] & sides[2],
        3: sides[0] & sides[3],
    }[side]
    end_corner = {
        0: sides[0] & sides[3],
        1: sides[1] & sides[2],
        2: sides[2] & sides[3],
        3: sides[2] & sides[3],
    }[side]
    answer = []
    for order in itertools.permutations(vertices):
        if start_corner and order[0] not in start_corner:
            continue
        if end_corner and order[-1] not in end_corner:
            continue
        position = {vertex: index for index, vertex in enumerate(order)}
        # Meeting same-wall squares must be consecutive: one intervening row
        # gives tangential center gap at least two, greater than sqrt(2).
        if any(
            abs(position[u] - position[v]) != 1
            for u in vertices
            for v in adjacency[u] & sides[side]
            if u < v
        ):
            continue
        answer.append(order)
    assert answer
    return answer


# (first wall, its corner endpoint, second wall, its endpoint).  Endpoint 0
# is the beginning of the wall order and -1 is the end.
CORNERS = (
    (0, 0, 1, 0),
    (1, -1, 2, 0),
    (2, -1, 3, -1),
    (3, 0, 0, -1),
)


def endpoint_rank(order, endpoint, vertex):
    """Number of same-wall gaps from ``vertex`` to the chosen endpoint."""
    position = order.index(vertex)
    return position if endpoint == 0 else len(order) - 1 - position


def endpoint_equality_supported(
    adjacency, order_a, endpoint_a, order_b, endpoint_b, parent
):
    """Whether all contacts forced by the rank-(2,2) elbow are present."""
    corner_a = order_a[endpoint_a]
    corner_b = order_b[endpoint_b]
    if corner_a != corner_b:
        return False
    rank_one_a = order_a[1 if endpoint_a == 0 else -2]
    rank_one_b = order_b[1 if endpoint_b == 0 else -2]
    required = (
        (parent, corner_a),
        (parent, rank_one_a),
        (parent, rank_one_b),
        (corner_a, rank_one_a),
        (corner_a, rank_one_b),
    )
    return all(v in adjacency[u] for u, v in required)


def corner_order_pair_bad(adjacency, sides, corner, order_a, order_b):
    """Apply the endpoint-rank obstruction to one ordered wall pair."""
    side_a, endpoint_a, side_b, endpoint_b = corner
    for parent in range(ORDER):
        for vertex_a in adjacency[parent] & sides[side_a]:
            for vertex_b in adjacency[parent] & sides[side_b]:
                if vertex_a == vertex_b:
                    continue
                p = endpoint_rank(order_a, endpoint_a, vertex_a)
                q = endpoint_rank(order_b, endpoint_b, vertex_b)
                if sorted((p, q)) == [1, 3]:
                    return True
                if p >= 2 and q >= 2:
                    if p != 2 or q != 2:
                        return True
                    if not endpoint_equality_supported(
                        adjacency,
                        order_a,
                        endpoint_a,
                        order_b,
                        endpoint_b,
                        parent,
                    ):
                        return True
    return False


def has_endpoint_order(adjacency, sides):
    """Whether some four wall orders survive every adjacent-corner test."""
    orders = [wall_orders(side, sides, adjacency) for side in range(4)]
    return any(
        all(
            not corner_order_pair_bad(
                adjacency,
                sides,
                corner,
                choice[corner[0]],
                choice[corner[2]],
            )
            for corner in CORNERS
        )
        for choice in itertools.product(*orders)
    )


def corner_leaf_cusp_types(adjacency, sides):
    """Classify the nonsmooth escapes among double-corner graph leaves.

    Type A has a parent on an incident wall, so the exact corner-dimer
    argument can escape only at its axis-parallel wall-support cusp.  Type B
    has a wallfree parent; the smooth proof then needs an aligned transmitter
    or a positive sibling, which are precisely the remaining cusp/fan cases.
    """
    labels = wall_label_tuple(sides)
    answer = []
    for leaf, bits in enumerate(labels):
        if bits.bit_count() != 2 or len(adjacency[leaf]) != 1:
            continue
        parent = next(iter(adjacency[leaf]))
        if labels[parent] == 0:
            answer.append("B")
        else:
            assert labels[parent] & bits
            answer.append("A")
    return tuple(sorted(answer))


def has_forbidden_corner_triple(adjacency, sides):
    """Whether the exact corner-triple lemma forces a missing leaf edge.

    Let ``corner`` be a double-corner graph leaf and ``parent`` its sole
    neighbour.  If the parent touches one incident wall and another neighbour
    of the parent touches the other, those two neighbours meet physically.
    The corner-triple obstruction forces that second neighbour to meet the
    corner leaf as well, contradicting its graph degree one.
    """
    labels = wall_label_tuple(sides)
    for corner, corner_bits in enumerate(labels):
        if corner_bits.bit_count() != 2 or len(adjacency[corner]) != 1:
            continue
        parent = next(iter(adjacency[corner]))
        shared_wall = corner_bits & labels[parent]
        if shared_wall.bit_count() != 1:
            continue
        other_wall = corner_bits ^ shared_wall
        if any(
            labels[neighbour] & other_wall
            for neighbour in adjacency[parent]
            if neighbour != corner
        ):
            return True
    return False


def owner_escape(adjacency, sides):
    labels = [
        frozenset(side for side, vertices in enumerate(sides) if v in vertices)
        for v in range(ORDER)
    ]
    double = {vertex for vertex, label in enumerate(labels) if len(label) == 2}
    for corner_leaf in double:
        if len(adjacency[corner_leaf]) != 1:
            continue
        parent = next(iter(adjacency[corner_leaf]))
        # A wall-labelled parent is excluded by the corner-dimer torque lemma.
        if labels[parent]:
            continue
        # A wallfree degree-two support is the aligned-frame cusp.  Escaping
        # in the residual height-two arms requires the root plus a positive
        # sibling, and a positive sibling leaf must itself be double-corner.
        viable_other_edges = sum(
            len(adjacency[neighbour]) > 1 or neighbour in double
            for neighbour in adjacency[parent]
            if neighbour != corner_leaf
        )
        if viable_other_edges >= 2:
            return True
    return False


ROW_TWO_TWO = ("((()())(()()))", "()", "()")
ROW_ONE_THREE = ("((())(()()()))", "()", "()")
ROW_ONE_ONE_ONE = ("((())(())(()))", "()", "()")
ROW_SANDWICH_A = ("(()(())(()()))", "()", "()")
ROW_SANDWICH_B = ("(()()(())(()))", "()", "()")

EXPECTED_RAW_COUNTS = {
    ROW_TWO_TWO: 352,
    ROW_ONE_THREE: 210,
    ROW_ONE_ONE_ONE: 660,
    ROW_SANDWICH_A: 282,
    ROW_SANDWICH_B: 132,
}

EXPECTED_ORBITS = {
    ROW_TWO_TWO: Counter({
        (0, 0, 12, 4, 2, 6, 8, 8, 9): 32,
        (0, 0, 12, 4, 4, 6, 8, 8, 9): 16,
        (0, 4, 8, 4, 2, 6, 8, 8, 9): 32,
        (0, 4, 8, 4, 4, 6, 8, 8, 9): 16,
        (0, 4, 12, 0, 2, 6, 8, 8, 9): 32,
        (0, 4, 12, 0, 4, 6, 8, 1, 9): 32,
        (0, 4, 12, 0, 4, 6, 8, 8, 9): 32,
    }),
    ROW_ONE_THREE: Counter({
        (0, 0, 12, 4, 6, 8, 1, 8, 9): 24,
        (0, 4, 8, 4, 6, 8, 1, 8, 9): 24,
        (0, 4, 12, 0, 6, 8, 1, 8, 9): 24,
        (0, 4, 12, 8, 9, 0, 2, 4, 6): 24,
    }),
    ROW_ONE_ONE_ONE: Counter({
        (0, 0, 4, 4, 6, 8, 9, 8, 12): 24,
        (0, 4, 4, 0, 6, 8, 9, 8, 12): 12,
        (0, 4, 8, 0, 6, 4, 12, 8, 9): 24,
        (0, 4, 8, 0, 12, 4, 6, 8, 9): 12,
    }),
}

EXPECTED_ENDPOINT_ORBITS = {
    ROW_TWO_TWO: Counter({
        (0, 0, 12, 4, 2, 6, 8, 8, 9): 32,
        (0, 4, 8, 4, 2, 6, 8, 8, 9): 32,
        (0, 4, 12, 0, 2, 6, 8, 8, 9): 32,
        (0, 4, 12, 0, 4, 6, 8, 1, 9): 32,
        (0, 4, 12, 0, 4, 6, 8, 8, 9): 32,
    }),
    ROW_ONE_THREE: EXPECTED_ORBITS[ROW_ONE_THREE],
    ROW_ONE_ONE_ONE: Counter(),
}

EXPECTED_CORNER_TRIPLE_ORBITS = {
    ROW_TWO_TWO: Counter({
        (0, 4, 12, 0, 2, 6, 8, 8, 9): 32,
        (0, 4, 12, 0, 4, 6, 8, 8, 9): 32,
    }),
    ROW_ONE_THREE: Counter({
        (0, 4, 12, 8, 9, 0, 2, 4, 6): 24,
    }),
    ROW_ONE_ONE_ONE: Counter(),
}


def main():
    raw_graphs = []
    for row, adjacency, distance in unicyclic_graphs():
        labellings = wall_labellings(adjacency, distance)
        if not labellings:
            continue
        raw_graphs.append((row, adjacency, distance, labellings))

    assert len(raw_graphs) == 5
    assert {
        row: len(labellings)
        for row, _, _, labellings in raw_graphs
    } == EXPECTED_RAW_COUNTS
    assert sum(EXPECTED_RAW_COUNTS.values()) == 1636

    survivors = []
    for row, adjacency, distance, labellings in raw_graphs:
        reduced = [
            sides
            for sides in labellings
            if not has_wall_sandwich(adjacency, sides)
        ]
        if reduced:
            survivors.append((row, adjacency, distance, reduced))

    assert len(survivors) == 3
    # The three survivors are a triangle hub with height-two arm leaf counts
    # (2,2), (1,3), and (1,1,1).
    assert {row for row, _, _, _ in survivors} == {
        ROW_TWO_TWO,
        ROW_ONE_THREE,
        ROW_ONE_ONE_ONE,
    }
    assert {
        row: len(labellings)
        for row, _, _, labellings in survivors
    } == {
        ROW_TWO_TWO: 192,
        ROW_ONE_THREE: 96,
        ROW_ONE_ONE_ONE: 72,
    }
    degree_multisets = {
        tuple(sorted(Counter(map(len, adjacency)).items()))
        for _, adjacency, _, _ in survivors
    }
    assert degree_multisets == {
        ((1, 4), (2, 2), (3, 2), (4, 1)),
        ((1, 4), (2, 3), (4, 2)),
        ((1, 3), (2, 5), (5, 1)),
    }
    for _, adjacency, distance, _ in survivors:
        nonleaves = [v for v in range(ORDER) if len(adjacency[v]) > 1]
        assert all(distance[u][v] <= 2 for u in nonleaves for v in nonleaves)

    total_orbits = 0
    endpoint_orbits = 0
    endpoint_survivors = 0
    corner_triple_orbits = 0
    corner_triple_survivors = 0
    cusp_types = Counter()
    corner_triple_cusp_types = Counter()
    for row, adjacency, _, labellings in survivors:
        automorphisms = graph_automorphisms(adjacency)
        orbit_counts = Counter(
            canonical_wall_labels(sides, automorphisms) for sides in labellings
        )
        assert orbit_counts == EXPECTED_ORBITS[row]
        total_orbits += len(orbit_counts)

        endpoint_labels = [
            sides
            for sides in labellings
            if has_endpoint_order(adjacency, sides)
        ]
        endpoint_counts = Counter(
            canonical_wall_labels(sides, automorphisms)
            for sides in endpoint_labels
        )
        assert endpoint_counts == EXPECTED_ENDPOINT_ORBITS[row]
        endpoint_orbits += len(endpoint_counts)
        endpoint_survivors += len(endpoint_labels)
        cusp_types.update(
            corner_leaf_cusp_types(adjacency, sides)
            for sides in endpoint_labels
        )

        corner_triple_labels = [
            sides
            for sides in endpoint_labels
            if not has_forbidden_corner_triple(adjacency, sides)
        ]
        corner_triple_counts = Counter(
            canonical_wall_labels(sides, automorphisms)
            for sides in corner_triple_labels
        )
        assert corner_triple_counts == EXPECTED_CORNER_TRIPLE_ORBITS[row]
        corner_triple_orbits += len(corner_triple_counts)
        corner_triple_survivors += len(corner_triple_labels)
        corner_triple_cusp_types.update(
            corner_leaf_cusp_types(adjacency, sides)
            for sides in corner_triple_labels
        )

    assert sum(len(labellings) for _, _, _, labellings in survivors) == 360
    assert total_orbits == 15
    assert endpoint_orbits == 9
    assert endpoint_survivors == 256
    assert cusp_types == Counter({("A", "B"): 144, ("A", "A"): 112})
    assert corner_triple_orbits == 3
    assert corner_triple_survivors == 88
    assert corner_triple_cusp_types == Counter({("A", "B"): 88})

    # The old smooth conclusion is retained as a separate final branch.  It
    # excludes both A and B precisely by forbidding their support cusps.
    total_escapes = sum(
        owner_escape(adjacency, sides)
        for _, adjacency, _, labellings in survivors
        for sides in labellings
    )
    assert total_escapes == 0
    print(
        "graphs=19 raw-graphs=5 raw-labellings=1636 "
        "after-sandwich-graphs=3 after-sandwich=360 orbits=15 "
        "endpoint-orbits=9 endpoint-survivors=256 "
        "cusp-AA=112 cusp-AB=144 "
        "after-corner-triple-orbits=3 after-corner-triple=88 "
        "smooth-owner-escapes=0"
    )


if __name__ == "__main__":
    main()
