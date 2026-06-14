#!/usr/bin/env python3
"""Union S17 completion pools by rounded placement coordinates."""

from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
from typing import Any


ANGLE_PERIOD = 0.5 * math.pi


def placement_key(row: dict[str, Any], digits: int) -> tuple[float, float, float]:
    return (
        round(float(row["x"]), digits),
        round(float(row["y"]), digits),
        round(float(row["theta"]) % ANGLE_PERIOD, digits),
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pools", nargs="+", type=Path)
    parser.add_argument("--digits", type=int, default=12)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    seen = set()
    squares = []
    sources = []
    for path in args.pools:
        payload = json.loads(path.read_text())
        source_count = 0
        new_count = 0
        for row in payload.get("squares", []):
            source_count += 1
            key = placement_key(row, args.digits)
            if key in seen:
                continue
            seen.add(key)
            copy = {
                "x": float(row["x"]),
                "y": float(row["y"]),
                "theta": float(row["theta"]) % ANGLE_PERIOD,
            }
            squares.append(copy)
            new_count += 1
        sources.append({"path": str(path), "source_count": source_count, "new_count": new_count})

    result = {
        "a": 4.6,
        "b": 4.6,
        "n": 17,
        "source": "union_s17_completion_pools",
        "digits": args.digits,
        "sources": sources,
        "squares": squares,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(result, indent=2) + "\n")
    print(
        f"wrote {args.out} squares={len(squares)} sources="
        f"{[(row['source_count'], row['new_count']) for row in sources]}",
        flush=True,
    )


if __name__ == "__main__":
    main()
