#!/usr/bin/env python3
"""Replay the fixed-geodesic classification used in the s(17) note.

This is a tiny exhaustive check of a purely graph-theoretic lemma.  Fix an
induced four-edge geodesic 0-1-2-3-4 in a connected P6-free graph.  Every
other vertex has one of the five possible traces on the geodesic listed
below.  For two, three, or four outside vertices we enumerate their traces
and all outside edges, then check connectivity, distance four, and the
absence of a six-vertex path.

The final ``physical`` filter is the geometric input proved in the note:
the common neighbourhood of two packed squares has independence number at
most two.  Trace D vertices, together with vertex 2, are independent common
neighbours of vertices 1 and 3, so at most one D can occur physically.
"""

from itertools import combinations, product


TRACES = {
    "Z": (),
    "A": (1,),
    "B": (2,),
    "C": (3,),
    "D": (1, 3),
}


def add_edge(adjacency: list[int], u: int, v: int) -> None:
    adjacency[u] |= 1 << v
    adjacency[v] |= 1 << u


def connected(adjacency: list[int]) -> bool:
    seen = 1
    stack = [0]
    while stack:
        vertex = stack.pop()
        unseen = adjacency[vertex] & ~seen
        while unseen:
            bit = unseen & -unseen
            unseen -= bit
            seen |= bit
            stack.append(bit.bit_length() - 1)
    return seen == (1 << len(adjacency)) - 1


def distance(adjacency: list[int], source: int, target: int) -> int:
    seen = 1 << source
    frontier = seen
    result = 0
    while frontier:
        if (frontier >> target) & 1:
            return result
        next_frontier = 0
        bits = frontier
        while bits:
            bit = bits & -bits
            bits -= bit
            next_frontier |= adjacency[bit.bit_length() - 1]
        frontier = next_frontier & ~seen
        seen |= frontier
        result += 1
    raise AssertionError("the graph is disconnected")


def has_six_vertex_path(adjacency: list[int]) -> bool:
    def extend(vertex: int, seen: int, length: int) -> bool:
        if length == 6:
            return True
        choices = adjacency[vertex] & ~seen
        while choices:
            bit = choices & -choices
            choices -= bit
            if extend(bit.bit_length() - 1, seen | bit, length + 1):
                return True
        return False

    return any(
        extend(vertex, 1 << vertex, 1)
        for vertex in range(len(adjacency))
    )


def enumerate_graphs(outside_count: int):
    outside_pairs = tuple(combinations(range(outside_count), 2))
    for trace_names in product(TRACES, repeat=outside_count):
        for outside_mask in range(1 << len(outside_pairs)):
            adjacency = [0] * (5 + outside_count)
            for vertex in range(4):
                add_edge(adjacency, vertex, vertex + 1)
            for offset, trace_name in enumerate(trace_names):
                for path_vertex in TRACES[trace_name]:
                    add_edge(adjacency, 5 + offset, path_vertex)
            for bit_index, (u, v) in enumerate(outside_pairs):
                if (outside_mask >> bit_index) & 1:
                    add_edge(adjacency, 5 + u, 5 + v)

            if not connected(adjacency):
                continue
            if distance(adjacency, 0, 4) != 4:
                continue
            if has_six_vertex_path(adjacency):
                continue

            edge_count = sum(bits.bit_count() for bits in adjacency) // 2
            outside_degrees = [0] * outside_count
            for bit_index, (u, v) in enumerate(outside_pairs):
                if (outside_mask >> bit_index) & 1:
                    outside_degrees[u] += 1
                    outside_degrees[v] += 1
            signature = (
                "".join(sorted(trace_names)),
                tuple(sorted(outside_degrees)),
            )
            yield edge_count, trace_names.count("D") <= 1, signature


ABSTRACT_TOP = {
    2: {
        8: {("DD", (0, 0))},
        7: {("AD", (0, 0)), ("BB", (1, 1)), ("CD", (0, 0))},
    },
    3: {
        10: {("DDD", (0, 0, 0))},
        9: {("ADD", (0, 0, 0)), ("CDD", (0, 0, 0))},
    },
    4: {
        12: {("DDDD", (0, 0, 0, 0))},
        11: {("ADDD", (0, 0, 0, 0)), ("CDDD", (0, 0, 0, 0))},
        10: {
            ("AADD", (0, 0, 0, 0)),
            ("ACDD", (0, 0, 0, 0)),
            ("BBBB", (1, 1, 1, 1)),
            ("CCDD", (0, 0, 0, 0)),
        },
    },
}


PHYSICAL_EQUALITY = {
    2: {
        ("AD", (0, 0)),
        ("BB", (1, 1)),
        ("CD", (0, 0)),
    },
    3: {
        ("AAD", (0, 0, 0)),
        ("ABB", (0, 1, 1)),
        ("ACD", (0, 0, 0)),
        ("BBB", (0, 1, 1)),
        ("BBC", (0, 1, 1)),
        ("CCD", (0, 0, 0)),
    },
    4: {("BBBB", (1, 1, 1, 1))},
}


if __name__ == "__main__":
    expected_abstract_counts = {
        2: {8: 1, 7: 5},
        3: {10: 1, 9: 6, 8: 21},
        4: {12: 1, 11: 8, 10: 27},
    }
    expected_physical_caps = {2: 7, 3: 8, 4: 10}

    for outside_count in (2, 3, 4):
        graphs = tuple(enumerate_graphs(outside_count))
        by_edges = {
            edge_count: {
                signature
                for count, _physical, signature in graphs
                if count == edge_count
            }
            for edge_count in ABSTRACT_TOP[outside_count]
        }
        assert by_edges == ABSTRACT_TOP[outside_count]

        labelled_counts = {
            edge_count: sum(count == edge_count for count, _, _ in graphs)
            for edge_count in expected_abstract_counts[outside_count]
        }
        assert labelled_counts == expected_abstract_counts[outside_count]

        physical_cap = max(
            edge_count for edge_count, physical, _ in graphs if physical
        )
        assert physical_cap == expected_physical_caps[outside_count]
        physical_equality = {
            signature
            for edge_count, physical, signature in graphs
            if physical and edge_count == physical_cap
        }
        assert physical_equality == PHYSICAL_EQUALITY[outside_count]

        order = 5 + outside_count
        print(
            f"n={order} abstract_max={max(count for count, _, _ in graphs)} "
            f"physical_cap={physical_cap} "
            f"equality_candidates={sorted(physical_equality)}"
        )
