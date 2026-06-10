#!/usr/bin/env python3
"""Convert a weighted-unavoidable LP solution into a certifier input.

Reads the float-weight JSON written by `weighted_unavoidable_lp.py`, rounds
every weight up to an integer numerator over ``--denominator`` (rounding up
preserves the coverage condition), drops zero numerators, and checks that the
resulting total weight still has floor at most ``--require-upper``.  Writes
the integer-weight input consumed by `certify-weighted-unavoidable`.
"""

from __future__ import annotations

import argparse
import json
import math
from pathlib import Path


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--denominator", type=int, default=10000)
    parser.add_argument("--require-upper", type=int, required=True)
    args = parser.parse_args()

    with args.input.open() as file:
        payload = json.load(file)

    denominator = args.denominator
    points = []
    total = 0
    for point in payload["points"]:
        numerator = math.ceil(point["w"] * denominator - 1e-12)
        if numerator <= 0:
            continue
        total += numerator
        points.append(
            {
                "x": round(float(point["x"]), 6),
                "y": round(float(point["y"]), 6),
                "weight_num": numerator,
            }
        )

    upper = total // denominator
    print(
        f"points={len(points)} total={total}/{denominator} = {total / denominator:.6f} "
        f"upper bound {upper}"
    )
    if upper > args.require_upper:
        raise SystemExit(
            f"rounded total weight {total / denominator:.6f} gives upper bound "
            f"{upper} > required {args.require_upper}"
        )

    result = {
        "a": payload["a"],
        "b": payload["b"],
        "source": f"rationalized:{payload.get('source', args.input.name)}",
        "denominator": denominator,
        "points": points,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    with args.out.open("w") as file:
        json.dump(result, file, indent=2)
    print(f"wrote {args.out}")


if __name__ == "__main__":
    main()
