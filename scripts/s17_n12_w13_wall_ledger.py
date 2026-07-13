#!/usr/bin/env python3
"""Replay the exact wall-colouring audit for the n=12, (e,w)=(13,13) shell.

The graph is a rank-two bow tie with a height-two tree attached at its hub.
All tests below are finite graph or wall-label consequences proved in
``doc/s17_four_center_kite_obstruction.tex``; no floating-point geometry is
used.  The replay asserts that every arm partition and wall colouring is
eliminated.
"""

import itertools
from collections import deque


SIDES = "LBRT"


def graph_for(parts):
    """Return the labelled bow tie with the given arm leaf counts."""
    names = ["h", "p0", "p1", "p2", "p3"]
    edges = {(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4)}
    q = 5
    arms = []
    for i, ell in enumerate(parts):
        parent = q
        q += 1
        names.append(f"x{i}")
        edges.add(tuple(sorted((0, parent))))
        leaves = []
        for j in range(ell):
            leaf = q
            q += 1
            names.append(f"y{i}{j}")
            edges.add(tuple(sorted((parent, leaf))))
            leaves.append(leaf)
        arms.append(leaves)
    assert q == 12, (parts, q)

    adj = [set() for _ in range(q)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)

    dist = [[99] * q for _ in range(q)]
    for start in range(q):
        dist[start][start] = 0
        todo = deque([start])
        while todo:
            u = todo.popleft()
            for v in adj[u]:
                if dist[start][v] == 99:
                    dist[start][v] = dist[start][u] + 1
                    todo.append(v)
    return names, adj, dist, arms


def valid_side_sets(vertices, size, adj):
    """Enumerate one wall, excluding four neighbours of one parent."""
    out = []
    for choice in itertools.combinations(vertices, size):
        side = frozenset(choice)
        if size == 4 and any(side <= neighbours for neighbours in adj):
            continue
        out.append(side)
    return out


def has_survivor(parts):
    names, adj, dist, arms = graph_for(parts)
    del names  # Labels are useful when debugging but not needed by the proof.
    vertices = tuple(range(1, 12))  # The eccentricity-two hub is wall-free.
    # This includes an arm parent when its arm has no depth-two children.
    leaves = frozenset(v for v in vertices if len(adj[v]) == 1)
    by_size = {
        size: valid_side_sets(vertices, size, adj) for size in (2, 3, 4)
    }

    # The inner component has one L and one B row.  The positive side counts
    # summing to thirteen are therefore exactly these four patterns.
    size_patterns = (
        (2, 3, 4, 4),
        (3, 2, 4, 4),
        (3, 3, 4, 3),
        (3, 3, 3, 4),
    )

    for sizes in size_patterns:
        for left in by_size[sizes[0]]:
            rights = [
                right
                for right in by_size[sizes[2]]
                if all(dist[u][v] >= 3 for u in left for v in right)
            ]
            for bottom in by_size[sizes[1]]:
                if len(left & bottom) > 1:
                    continue
                tops = [
                    top
                    for top in by_size[sizes[3]]
                    if all(dist[u][v] >= 3 for u in bottom for v in top)
                ]
                for right in rights:
                    if len(bottom & right) > 1:
                        continue
                    for top in tops:
                        if len(right & top) > 1 or len(top & left) > 1:
                            continue
                        sides = (left, bottom, right, top)
                        label_count = [
                            sum(v in side for side in sides) for v in range(12)
                        ]
                        if any(count > 2 for count in label_count):
                            continue
                        if not leaves <= {
                            v for v in vertices if label_count[v] > 0
                        }:
                            continue

                        corners = {
                            "LB": left & bottom,
                            "RT": right & top,
                            "LT": left & top,
                            "BR": bottom & right,
                        }

                        # Opposite corner carriers have diagonal separation
                        # greater than six and hence graph distance at least 4.
                        if any(
                            corners[a]
                            and corners[b]
                            and dist[next(iter(corners[a]))][
                                next(iter(corners[b]))
                            ]
                            < 4
                            for a, b in (("LB", "RT"), ("LT", "BR"))
                        ):
                            continue

                        # A vertex with three neighbours on a wall has depth
                        # at most 3/2.  Adjacent parents cannot have triples on
                        # opposite walls because L0-3 > sqrt(2).
                        triples = [
                            [
                                sum(u in side for u in adj[v]) >= 3
                                for side in sides
                            ]
                            for v in range(12)
                        ]
                        if any(
                            (triples[v][0] and triples[w][2])
                            or (triples[v][2] and triples[w][0])
                            or (triples[v][1] and triples[w][3])
                            or (triples[v][3] and triples[w][1])
                            for v in range(12)
                            for w in adj[v]
                            if v < w
                        ):
                            continue

                        # If v has triple support at a corner and v--w--c
                        # reaches the opposite corner, then the two-contact
                        # diagonal gap exceeds four.
                        corner_sides = (
                            (0, 1, "RT"),
                            (2, 3, "LB"),
                            (0, 3, "BR"),
                            (1, 2, "LT"),
                        )
                        if any(
                            triples[v][a]
                            and triples[v][b]
                            and any(
                                c in corners[opposite]
                                for w in adj[v]
                                for c in adj[w]
                            )
                            for v in range(12)
                            for a, b, opposite in corner_sides
                        ):
                            continue

                        return True
    return False


def arm_partitions():
    """All height-two bow-tie trees with total order twelve."""
    for arm_count in (1, 2, 3):
        for parts in itertools.combinations_with_replacement(
            range(7), arm_count
        ):
            if arm_count + sum(parts) == 7:
                yield parts


def main():
    outcomes = []
    for parts in arm_partitions():
        survives = has_survivor(parts)
        outcomes.append((parts, survives))
        print(f"{'SURVIVE' if survives else 'KILLED':7} {parts}")
    assert outcomes
    assert not any(survives for _, survives in outcomes)
    print(f"rows={len(outcomes)} survivors=0")


if __name__ == "__main__":
    main()
