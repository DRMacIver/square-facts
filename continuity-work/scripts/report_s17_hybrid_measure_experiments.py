#!/usr/bin/env python3
"""Summarize sampled S17 hybrid point/segment/strip LP experiments.

The hybrid measure experiments are scratch upper-bound probes: point masses,
line-segment measures, and rectangle/strip measures are optimized to cover a
sampled family of contained unit squares.  A sampled value below 17 or 18 is
not meaningful by itself unless independent cover checks still have coverage at
least 1.  This reporter joins each solution artifact with nearby
``*covercheck.json`` and rectangle-pricing artifacts so the failure mode is
visible without opening large JSON files by hand.
"""

from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
from typing import Any


def load_json(path: Path) -> dict[str, Any] | None:
    try:
        payload = json.loads(path.read_text())
    except Exception:
        return None
    return payload if isinstance(payload, dict) else None


def support_count(payload: dict[str, Any], key: str) -> int:
    return len(payload.get(key, [])) if isinstance(payload.get(key), list) else 0


def best_cover(path: Path) -> float | None:
    payload = load_json(path)
    if payload is None:
        return None
    rows = (
        payload.get("refined_best")
        or payload.get("best")
        or payload.get("coarse_best")
        or []
    )
    covers = [
        float(row["cover"])
        for row in rows
        if isinstance(row, dict) and row.get("cover") is not None
    ]
    return min(covers) if covers else None


def matching_coverchecks(solution: Path, roots: list[Path]) -> list[dict[str, Any]]:
    matches = []
    solution_name = solution.name
    solution_stem = solution.stem
    for root in roots:
        for path in sorted(root.glob("*.json")):
            if "covercheck" not in path.name:
                continue
            payload = load_json(path)
            if payload is None:
                continue
            recorded = payload.get("solution")
            if recorded is not None and Path(str(recorded)).name == solution_name:
                matches.append({"path": str(path), "best_cover": best_cover(path)})
                continue
            if path.name.startswith(solution_stem):
                matches.append({"path": str(path), "best_cover": best_cover(path)})
    unique = {}
    for row in matches:
        unique[row["path"]] = row
    return sorted(
        unique.values(),
        key=lambda row: (
            math.inf if row["best_cover"] is None else row["best_cover"]
        ),
    )


def rectangle_pricing_rows(solution: Path, roots: list[Path]) -> list[dict[str, Any]]:
    rows = []
    dual_name = solution.with_suffix(".dual.json").name
    for root in roots:
        for path in sorted(root.glob("price-continuous-rect-measures*.json")):
            payload = load_json(path)
            if payload is None:
                continue
            dual = payload.get("dual")
            if dual is None or Path(str(dual)).name != dual_name:
                continue
            rows.append(
                {
                    "path": str(path),
                    "best_reduced_cost": payload.get("best_reduced_cost"),
                    "priced_count": support_count(payload, "priced"),
                }
            )
    return rows


def solution_row(path: Path, roots: list[Path]) -> dict[str, Any] | None:
    payload = load_json(path)
    if payload is None or payload.get("sampled_value") is None:
        return None
    coverchecks = matching_coverchecks(path, roots)
    prices = rectangle_pricing_rows(path, roots)
    best_checked_cover = min(
        (
            float(row["best_cover"])
            for row in coverchecks
            if row.get("best_cover") is not None
        ),
        default=None,
    )
    best_reduced_cost = min(
        (
            float(row["best_reduced_cost"])
            for row in prices
            if row.get("best_reduced_cost") is not None
        ),
        default=None,
    )
    return {
        "path": str(path),
        "sampled_value": float(payload["sampled_value"]),
        "min_sampled_cover": payload.get("min_sampled_cover"),
        "theta_count": payload.get("theta_count"),
        "square_step": payload.get("square_step"),
        "point_step": payload.get("point_step"),
        "segment_step": payload.get("segment_step"),
        "point_support": support_count(payload, "points"),
        "segment_support": support_count(payload, "segments"),
        "rectangle_support": support_count(payload, "rectangles"),
        "best_checked_cover": best_checked_cover,
        "covercheck_count": len(coverchecks),
        "coverchecks": coverchecks,
        "best_rectangle_reduced_cost": best_reduced_cost,
        "rectangle_price_count": len(prices),
        "rectangle_prices": prices,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--root", action="append", type=Path, default=[Path("build/search")]
    )
    parser.add_argument(
        "--pattern", action="append", default=["hybrid-point-segment*.json"]
    )
    parser.add_argument("--top", type=int, default=20)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    paths = []
    for root in args.root:
        for pattern in args.pattern:
            paths.extend(sorted(root.glob(pattern)))
    rows = []
    seen = set()
    for path in paths:
        if path in seen or path.name.endswith(".dual.json") or "covercheck" in path.name:
            continue
        seen.add(path)
        row = solution_row(path, args.root)
        if row is not None:
            rows.append(row)
    rows.sort(
        key=lambda row: (
            row["sampled_value"],
            math.inf if row["best_checked_cover"] is None else row["best_checked_cover"],
            row["path"],
        )
    )
    result = {
        "kind": "s17_hybrid_measure_experiment_report",
        "roots": [str(root) for root in args.root],
        "patterns": args.pattern,
        "solution_count": len(rows),
        "best_sampled_value": rows[0]["sampled_value"] if rows else None,
        "best_checked_cover": min(
            (
                float(row["best_checked_cover"])
                for row in rows
                if row.get("best_checked_cover") is not None
            ),
            default=None,
        ),
        "rows": rows[: args.top],
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(result, indent=2) + "\n")
    print(
        f"wrote {args.out} solutions={len(rows)} "
        f"best_sampled={result['best_sampled_value']} "
        f"best_checked_cover={result['best_checked_cover']}",
        flush=True,
    )


if __name__ == "__main__":
    main()
