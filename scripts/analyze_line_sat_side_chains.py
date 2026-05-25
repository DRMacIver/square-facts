#!/usr/bin/env python3
"""Analyze line-SAT survivors using side-sequence strip-chain bounds.

This is a diagnostic/proof-mining script, not an atlas source.  It reads
``scripts/line_sat_impossible.py`` JSON output and checks whether the displayed
center boxes reduce to a left/right side-chain obstruction:

* every total order consistent with the y-interval partial order is checked;
* maximal alternating left/right edge runs use the ``Z_g(w)`` chain threshold;
* other adjacent pairs use the elementary center-distance gap from their
  maximum horizontal separation.

The purpose is to connect concrete SAT line-cell survivors to the reusable
alternating-chain theorem recorded in ``doc/alternating_chain_dual.md``.
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
import sys
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from analyze_alternating_chain_threshold import (  # noqa: E402
    common_value,
    minimize_common,
    stationary_common_angle,
)


@dataclass(frozen=True)
class Box:
    square: int
    x_low: Fraction
    x_high: Fraction
    y_low: Fraction
    y_high: Fraction
    side: str


@dataclass(frozen=True)
class Segment:
    kind: str
    start: int
    end: int
    bound: float
    sides: str


def parse_fraction(text: str) -> Fraction:
    return Fraction(text)


def interval_max_distance(
    first_low: Fraction,
    first_high: Fraction,
    second_low: Fraction,
    second_high: Fraction,
) -> Fraction:
    return max(abs(second_high - first_low), abs(first_high - second_low))


def z_value(width: float, gaps: int) -> float:
    if gaps <= 0:
        return 0.0
    common = minimize_common(width, gaps, samples=20_000)
    theta = stationary_common_angle(width, gaps, common.theta)
    return common_value(width, gaps, theta)


def center_gap(first: Box, second: Box) -> float:
    horizontal = interval_max_distance(
        first.x_low,
        first.x_high,
        second.x_low,
        second.x_high,
    )
    horizontal_float = float(horizontal)
    if horizontal_float >= 1.0:
        return 0.0
    return math.sqrt(max(0.0, 1.0 - horizontal_float * horizontal_float))


def classify_side(x_low: Fraction, x_high: Fraction, width: Fraction) -> str | None:
    if x_low == 0:
        return "L"
    if x_high == width:
        return "R"
    return None


def load_boxes(data: dict[str, object]) -> tuple[Fraction, Fraction, list[Box]]:
    width = parse_fraction(str(data["a"]))
    height = parse_fraction(str(data["b"]))
    boxes: list[Box] = []
    for raw in data.get("center_boxes", []):
        if not isinstance(raw, dict):
            raise ValueError("center_boxes entries must be objects")
        x_low, x_high = (parse_fraction(str(part)) for part in raw["x_interval"])
        y_low, y_high = (parse_fraction(str(part)) for part in raw["y_interval"])
        side = classify_side(x_low, x_high, width)
        if side is None:
            side = "?"
        boxes.append(
            Box(
                square=int(raw["square"]),
                x_low=x_low,
                x_high=x_high,
                y_low=y_low,
                y_high=y_high,
                side=side,
            )
        )
    boxes.sort(key=lambda box: (box.y_low, box.y_high, box.x_low, box.square))
    return width, height, boxes


def order_is_consistent(order: tuple[int, ...], boxes: list[Box]) -> bool:
    positions = {item: position for position, item in enumerate(order)}
    for first, second in itertools.permutations(range(len(boxes)), 2):
        if boxes[first].y_high < boxes[second].y_low:
            if positions[first] > positions[second]:
                return False
    return True


def ordered_side_sequence_bound(
    width: Fraction, boxes: list[Box]
) -> tuple[float, list[Segment]]:
    total = 0.0
    segments: list[Segment] = []
    index = 0
    width_float = float(width)
    while index + 1 < len(boxes):
        if (
            boxes[index].side in {"L", "R"}
            and boxes[index + 1].side in {"L", "R"}
            and boxes[index].side != boxes[index + 1].side
        ):
            end = index + 1
            while (
                end + 1 < len(boxes)
                and boxes[end].side in {"L", "R"}
                and boxes[end + 1].side in {"L", "R"}
                and boxes[end].side != boxes[end + 1].side
            ):
                end += 1
            gaps = end - index
            bound = z_value(width_float, gaps)
            sides = "".join(box.side for box in boxes[index : end + 1])
            segments.append(Segment("alternating", index, end, bound, sides))
            total += bound
            index = end
            continue

        bound = center_gap(boxes[index], boxes[index + 1])
        sides = boxes[index].side + boxes[index + 1].side
        segments.append(Segment("center-gap", index, index + 1, bound, sides))
        total += bound
        index += 1
    return total, segments


def side_sequence_bound(
    width: Fraction, boxes: list[Box]
) -> tuple[float, list[Segment], list[Box]]:
    best_bound: float | None = None
    best_segments: list[Segment] = []
    best_boxes: list[Box] = []
    for order in itertools.permutations(range(len(boxes))):
        if not order_is_consistent(order, boxes):
            continue
        ordered_boxes = [boxes[index] for index in order]
        bound, segments = ordered_side_sequence_bound(width, ordered_boxes)
        if best_bound is None or bound < best_bound:
            best_bound = bound
            best_segments = segments
            best_boxes = ordered_boxes
    if best_bound is None:
        raise ValueError("no y-order is consistent with the center boxes")
    return best_bound, best_segments, best_boxes


def analyze_result(data: dict[str, object], label: str) -> dict[str, object]:
    width, height, boxes = load_boxes(data)
    if not boxes:
        raise ValueError(f"{label} has no center_boxes")
    lower_bound, segments, ordered_boxes = side_sequence_bound(width, boxes)
    available = float(
        max(box.y_high for box in boxes) - min(box.y_low for box in boxes)
    )
    container_height = float(height)
    return {
        "path": label,
        "a": str(width),
        "b": str(height),
        "status": data.get("status"),
        "side_sequence": "".join(box.side for box in ordered_boxes),
        "squares_by_height": [box.square for box in ordered_boxes],
        "available_span": available,
        "container_height": container_height,
        "lower_bound": lower_bound,
        "excess_over_available": lower_bound - available,
        "excess_over_container": lower_bound - container_height,
        "segments": [
            {
                "kind": segment.kind,
                "start": segment.start,
                "end": segment.end,
                "sides": segment.sides,
                "bound": segment.bound,
            }
            for segment in segments
        ],
    }


def analyze_path(path: Path) -> list[dict[str, object]]:
    data = json.loads(path.read_text())
    if isinstance(data, list):
        results: list[dict[str, object]] = []
        for index, item in enumerate(data):
            if not isinstance(item, dict):
                raise ValueError(f"{path}[{index}] is not an object")
            case = item.get("case")
            if isinstance(case, dict):
                suffix = f"{case.get('a')}x{case.get('b')}-n{case.get('n')}"
            else:
                suffix = str(index)
            results.append(analyze_result(item, f"{path}[{suffix}]"))
        return results
    if not isinstance(data, dict):
        raise ValueError(f"{path} must contain an object or list of objects")
    return [analyze_result(data, str(path))]


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Analyze line-SAT center boxes with side-chain bounds"
    )
    parser.add_argument("paths", nargs="+", type=Path)
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()

    results = [
        result
        for path in args.paths
        for result in analyze_path(path)
    ]
    if args.json:
        print(json.dumps(results, indent=2))
        return

    for result in results:
        print(
            "{path}: sides={side_sequence} lower={lower_bound:.12f} "
            "available={available_span:.12f} excess={excess_over_available:.12f}".format(
                **result
            )
        )
        for segment in result["segments"]:
            print(
                "  {kind} {start}->{end} {sides}: {bound:.12f}".format(
                    **segment
                )
            )


if __name__ == "__main__":
    main()
