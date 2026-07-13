#!/usr/bin/env python3
"""Replay the smooth n=12, (e,w)=(12,13) unicyclic-shell audit.

Every connected unicyclic graph is a cycle with one rooted tree attached at
each cycle vertex.  The replay generates those graphs canonically, keeps the
P6-free order-twelve graphs of maximum degree at most seven, and applies only
the exact wall consequences recorded in the accompanying exposition.  It then
checks the necessary escape from the corner-leaf torque obstruction.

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


def side_subsets(vertices, size, adjacency):
    """One wall, including the smooth wall-sandwich obstruction."""
    answer = []
    for choice in itertools.combinations(vertices, size):
        side = frozenset(choice)
        # Three same-wall neighbours of one square force the rigid
        # axis-parallel sandwich, which is not a C^2 wall chart.
        if any(len(side & neighbours) >= 3 for neighbours in adjacency):
            continue
        answer.append(side)
    return answer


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
        size: side_subsets(eligible, size, adjacency) for size in (2, 3, 4)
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


def owner_escape(adjacency, sides):
    """Necessary escape from the positive corner-leaf obstruction."""
    labels = [
        frozenset(side for side, vertices in enumerate(sides) if v in vertices)
        for v in range(len(adjacency))
    ]
    double = {vertex for vertex, label in enumerate(labels) if len(label) == 2}
    for corner_leaf in double:
        if len(adjacency[corner_leaf]) != 1:
            continue
        parent = next(iter(adjacency[corner_leaf]))
        # The torque lemma forbids a positive corner leaf whose parent carries
        # either incident wall row.  Opposite rows are already impossible.
        if labels[parent]:
            continue
        # A wallfree positive-support degree-two parent is an aligned-frame
        # cusp.  In the sole residual topology, escaping needs a positive
        # sibling leaf, which itself must be double-corner.
        if any(
            sibling != corner_leaf
            and len(adjacency[sibling]) == 1
            and sibling in double
            for sibling in adjacency[parent]
        ):
            return True
    return False


def main():
    surviving_graphs = []
    total_labellings = 0
    total_escapes = 0
    for row, adjacency, distance in unicyclic_graphs():
        labellings = wall_labellings(adjacency, distance)
        if not labellings:
            continue
        surviving_graphs.append((row, adjacency, distance, labellings))
        total_labellings += len(labellings)
        total_escapes += sum(
            owner_escape(adjacency, sides) for sides in labellings
        )

    assert len(surviving_graphs) == 1
    row, adjacency, distance, labellings = surviving_graphs[0]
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
    assert total_labellings == 72
    assert total_escapes == 0
    print("graphs=29 wall-survivors=1 labellings=72 owner-escapes=0")


if __name__ == "__main__":
    main()
