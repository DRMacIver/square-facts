#!/usr/bin/env python3
"""Search random contact-tree packings for threshold-jump obstructions.

This is a diagnostic companion to ``threshold_squeeze_lp.py``.  It generates
random square packings whose contact graph is built as a tree, rotates each
packing to support directions where multiple centers can be exposed, filters
for the jump-wall shape from Chapter ``threshold_continuity``, and applies the
linear rotating-squeeze test.

The script is exploratory only: it does not import witnesses, update atlas
CSVs, or participate in atlas closure.
"""

from __future__ import annotations

import argparse
import math
import random
from collections import Counter
from dataclasses import dataclass

from threshold_squeeze_lp import (
    Packing,
    Square,
    analyze_packing,
    contact_choice_lists,
    obstruction_certificate_reports,
    pair_axis_choices,
    support_radius,
)


@dataclass(frozen=True)
class Candidate:
    packing: Packing
    contacts: int
    axis_choices: int


def normalize(specs: list[tuple[float, float, float]]) -> Packing:
    min_x = min(x for x, _, _ in specs)
    min_y = min(y for _, y, _ in specs)
    shifted = [(x - min_x, y - min_y, theta) for x, y, theta in specs]
    width = max(x for x, _, _ in shifted)
    height = max(y for _, y, _ in shifted)
    return Packing(
        width,
        height,
        tuple(Square(x, y, theta) for x, y, theta in shifted),
    )


def best_margin(packing: Packing, i: int, j: int) -> float:
    return max(choice.margin for choice in pair_axis_choices(packing, i, j))


def is_valid_packing(packing: Packing, tolerance: float) -> bool:
    for i in range(len(packing.squares)):
        for j in range(i + 1, len(packing.squares)):
            if best_margin(packing, i, j) < -tolerance:
                return False
    return True


def random_contact_tree(square_count: int, rng: random.Random) -> Packing:
    specs = [(0.0, 0.0, rng.uniform(0.0, math.pi / 2.0))]
    for index in range(1, square_count):
        parent = rng.randrange(index)
        parent_square = Square(*specs[parent])
        theta = rng.uniform(0.0, math.pi / 2.0)
        child_square = Square(0.0, 0.0, theta)

        transported = parent_square if rng.random() < 0.5 else child_square
        axis = transported.axes[rng.randrange(2)]
        if rng.random() < 0.5:
            axis = -axis
        tangent = (-axis[1], axis[0])

        distance = support_radius(parent_square, axis) + support_radius(
            child_square, axis
        )
        tangential_offset = rng.uniform(-0.05, 0.05)
        parent_x, parent_y, _ = specs[parent]
        specs.append(
            (
                parent_x + distance * axis[0] + tangential_offset * tangent[0],
                parent_y + distance * axis[1] + tangential_offset * tangent[1],
                theta,
            )
        )
    return normalize(specs)


def rotate_packing(packing: Packing, angle: float) -> Packing:
    cosine = math.cos(angle)
    sine = math.sin(angle)
    specs: list[tuple[float, float, float]] = []
    for square in packing.squares:
        specs.append(
            (
                cosine * square.x - sine * square.y,
                sine * square.x + cosine * square.y,
                (square.theta + angle) % (math.pi / 2.0),
            )
        )
    return normalize(specs)


def support_angles(packing: Packing) -> list[float]:
    """Angles at which at least two centers have the same horizontal coordinate."""

    angles: set[float] = set()
    for i in range(len(packing.squares)):
        for j in range(i + 1, len(packing.squares)):
            dx = packing.squares[j].x - packing.squares[i].x
            dy = packing.squares[j].y - packing.squares[i].y
            if abs(dx) + abs(dy) <= 1e-12:
                continue
            angle = math.atan2(dx, dy)
            angles.add(round(angle % (2.0 * math.pi), 12))
            angles.add(round((angle + math.pi) % (2.0 * math.pi), 12))
    return sorted(angles)


def exposed_ranges_overlap(packing: Packing) -> bool:
    left = [packing.squares[index].y for index in packing.exposed_left]
    right = [packing.squares[index].y for index in packing.exposed_right]
    return bool(
        left
        and right
        and max(left) > min(right) + 1e-8
        and max(right) > min(left) + 1e-8
    )


def contact_component_spans(
    packing: Packing, contact_tolerance: float
) -> tuple[bool, int, int]:
    parent = list(range(len(packing.squares)))

    def find(index: int) -> int:
        while parent[index] != index:
            parent[index] = parent[parent[index]]
            index = parent[index]
        return index

    def union(i: int, j: int) -> None:
        root_i = find(i)
        root_j = find(j)
        if root_i != root_j:
            parent[root_j] = root_i

    contact_lists = contact_choice_lists(packing, contact_tolerance)
    for choices in contact_lists:
        i, j = choices[0].pair
        union(i, j)

    left_roots = {find(index) for index in packing.exposed_left}
    right_roots = {find(index) for index in packing.exposed_right}
    axis_choices = math.prod(len(choices) for choices in contact_lists)
    return bool(left_roots & right_roots), len(contact_lists), axis_choices


def jump_wall_candidates(
    packing: Packing, contact_tolerance: float, max_axis_choices: int
) -> list[Candidate]:
    candidates: list[Candidate] = []
    for angle in support_angles(packing):
        rotated = rotate_packing(packing, angle)
        if not exposed_ranges_overlap(rotated):
            continue
        spans, contacts, axis_choices = contact_component_spans(
            rotated, contact_tolerance
        )
        if spans and axis_choices <= max_axis_choices:
            candidates.append(Candidate(rotated, contacts, axis_choices))
    return candidates


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=20260606)
    parser.add_argument("--trials", type=int, default=1000)
    parser.add_argument("--k-min", type=int, default=5)
    parser.add_argument("--k-max", type=int, default=9)
    parser.add_argument("--contact-tolerance", type=float, default=1e-7)
    parser.add_argument("--validity-tolerance", type=float, default=1e-7)
    parser.add_argument("--slack-tolerance", type=float, default=1e-8)
    parser.add_argument("--max-axis-choices", type=int, default=50_000)
    parser.add_argument("--max-obstructions", type=int, default=3)
    parser.add_argument("--certificate-limit", type=int, default=1)
    return parser.parse_args()


def main() -> None:
    args = parse_args()
    rng = random.Random(args.seed)
    summary: Counter[str] = Counter()
    examples: dict[str, tuple[int, Candidate]] = {}
    obstruction_count = 0
    valid_count = 0
    candidate_count = 0

    for square_count in range(args.k_min, args.k_max + 1):
        for _ in range(args.trials):
            packing = random_contact_tree(square_count, rng)
            if not is_valid_packing(packing, args.validity_tolerance):
                continue
            valid_count += 1
            for candidate in jump_wall_candidates(
                packing, args.contact_tolerance, args.max_axis_choices
            ):
                candidate_count += 1
                result = analyze_packing(
                    candidate.packing,
                    args.contact_tolerance,
                    args.slack_tolerance,
                    args.max_axis_choices,
                )
                summary[result.status] += 1
                examples.setdefault(result.status, (square_count, candidate))
                if result.status != "lp-obstruction":
                    continue

                obstruction_count += 1
                print(
                    f"obstruction k={square_count} "
                    f"width={candidate.packing.width:.12g} "
                    f"height={candidate.packing.height:.12g} "
                    f"contacts={candidate.contacts} "
                    f"axis_choices={candidate.axis_choices}"
                )
                for index, square in enumerate(candidate.packing.squares):
                    print(
                        f"  square {index}: "
                        f"x={square.x:.12g} y={square.y:.12g} "
                        f"theta={square.theta:.12g}"
                    )
                reports = obstruction_certificate_reports(
                    candidate.packing,
                    args.contact_tolerance,
                    args.max_axis_choices,
                    args.certificate_limit,
                )
                for report in reports:
                    print(
                        f"  certificate residual={report.balance_residual:.3g} "
                        f"pairing={report.bound_pairing:.3g}"
                    )
                    for label, weight in report.active_terms[:20]:
                        print(f"    {weight:9.5f} {label}")
                if obstruction_count >= args.max_obstructions:
                    break
            if obstruction_count >= args.max_obstructions:
                break
        if obstruction_count >= args.max_obstructions:
            break

    print("summary:")
    print(f"  valid_contact_trees: {valid_count}")
    print(f"  jump_wall_candidates: {candidate_count}")
    for status, count in sorted(summary.items()):
        print(f"  {status}: {count}")
    for status, (square_count, candidate) in sorted(examples.items()):
        print(
            f"  example {status}: k={square_count} "
            f"width={candidate.packing.width:.6g} "
            f"height={candidate.packing.height:.6g} "
            f"left={candidate.packing.exposed_left} "
            f"right={candidate.packing.exposed_right} "
            f"contacts={candidate.contacts} "
            f"axis_choices={candidate.axis_choices}"
        )


if __name__ == "__main__":
    main()
