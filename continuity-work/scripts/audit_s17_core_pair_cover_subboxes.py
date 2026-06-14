#!/usr/bin/env python3
"""Audit local-core cuts by interval-incompatible pair coverage.

For a proposed joint incompatibility cut, subdivide each cell box and ask a
strictly simpler certificate question: does every subbox product contain at
least one pair of cells that is already interval-incompatible?  If yes, the
joint cut reduces to finitely many pair certificates.  If not, the report shows
how much of the product is covered and where the pair-cover approach fails.
"""

from __future__ import annotations

import argparse
import itertools
import json
from pathlib import Path
from typing import Any

from audit_s17_pair_incompatibility_subboxes import interval_pair_audit, subcells


def parse_cores(text: str) -> list[list[int]]:
    cores = []
    for chunk in text.split(";"):
        if not chunk.strip():
            continue
        cores.append([int(part) for part in chunk.split(",") if part.strip()])
    return cores


def parse_int_list(text: str) -> list[int]:
    return [int(part) for part in text.split(",") if part.strip()]


def product_size(sizes: list[int]) -> int:
    out = 1
    for size in sizes:
        out *= size
    return out


def audit_core(
    cells: list[dict[str, Any]],
    indices: list[int],
    subdivisions: int,
    max_products: int,
) -> dict[str, Any]:
    subbox_lists = [subcells(cells[index], subdivisions) for index in indices]
    sizes = [len(rows) for rows in subbox_lists]
    total = product_size(sizes)
    if total > max_products:
        return {
            "indices": indices,
            "subdivisions": subdivisions,
            "subbox_counts": sizes,
            "product_count": total,
            "skipped": True,
            "skip_reason": f"product_count exceeds max_products={max_products}",
        }

    covered = 0
    cover_by_pair: dict[str, int] = {}
    worst_best_pair_upper = None
    worst_combo = None
    worst_combo_best_pair = None
    first_uncovered = None
    for combo_indices in itertools.product(*[range(size) for size in sizes]):
        combo = [
            subbox_lists[position][subbox_index]
            for position, subbox_index in enumerate(combo_indices)
        ]
        combo_covered = False
        best_pair_upper = None
        best_pair = None
        for left_pos, left in enumerate(combo):
            for right_pos in range(left_pos + 1, len(combo)):
                right = combo[right_pos]
                check = interval_pair_audit(left, right)
                upper = float(check["worst_axis_margin_upper"])
                pair = [indices[left_pos], indices[right_pos]]
                if best_pair_upper is None or upper > best_pair_upper:
                    best_pair_upper = upper
                    best_pair = pair
                if check["all_axis_margin_uppers_negative"]:
                    key = f"{pair[0]},{pair[1]}"
                    cover_by_pair[key] = cover_by_pair.get(key, 0) + 1
                    combo_covered = True
                    break
            if combo_covered:
                break
        assert best_pair_upper is not None
        assert best_pair is not None
        if combo_covered:
            covered += 1
        elif first_uncovered is None:
            first_uncovered = {
                "combo": list(combo_indices),
                "best_pair": best_pair,
                "best_pair_upper": best_pair_upper,
            }
        if worst_best_pair_upper is None or best_pair_upper > worst_best_pair_upper:
            worst_best_pair_upper = best_pair_upper
            worst_combo = list(combo_indices)
            worst_combo_best_pair = best_pair

    return {
        "indices": indices,
        "subdivisions": subdivisions,
        "subbox_counts": sizes,
        "product_count": total,
        "skipped": False,
        "covered_product_count": covered,
        "uncovered_product_count": total - covered,
        "all_products_pair_covered": covered == total,
        "cover_by_pair": cover_by_pair,
        "first_uncovered": first_uncovered,
        "worst_combo": worst_combo,
        "worst_combo_best_pair": worst_combo_best_pair,
        "worst_best_pair_upper": worst_best_pair_upper,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compatibility", type=Path)
    parser.add_argument(
        "--cores",
        required=True,
        help="semicolon-separated cell-index cores, e.g. '16,118,295;237,596,600'",
    )
    parser.add_argument("--subdivisions", default="1,2,3")
    parser.add_argument("--max-products", type=int, default=250000)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    payload = json.loads(args.compatibility.read_text())
    cells = payload["cells"]
    cores = parse_cores(args.cores)
    subdivisions = parse_int_list(args.subdivisions)
    rows = [
        audit_core(cells, core, subdivision, args.max_products)
        for core in cores
        for subdivision in subdivisions
    ]
    passed = [
        row
        for row in rows
        if not row.get("skipped") and row.get("all_products_pair_covered")
    ]
    result = {
        "compatibility": str(args.compatibility),
        "cores": cores,
        "subdivisions": subdivisions,
        "max_products": args.max_products,
        "row_count": len(rows),
        "passing_row_count": len(passed),
        "rows": rows,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(result, indent=2) + "\n")
    print(
        f"wrote {args.out} rows={len(rows)} passing={len(passed)}",
        flush=True,
    )


if __name__ == "__main__":
    main()
