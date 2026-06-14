#!/usr/bin/env python3
"""Cross-check the compact S17 sampled finite obstruction model.

This report consolidates the finite evidence behind the compact 60-cut
weighted-cell obstruction:

* the compact MILP with 52 role-capacity and 8 role-local cuts;
* source-aware coloring slack for every compact role-capacity cut;
* exhaustive finite-pool completion-capacity checks for every compact
  uncovered role-local triple.

It is still sampled finite-pool evidence, not a continuum certificate.
"""

from __future__ import annotations

import argparse
import json
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any


def load_json(path: Path) -> dict[str, Any]:
    return json.loads(path.read_text())


def role_local_rows(paths: list[Path]) -> list[dict[str, Any]]:
    rows = []
    for path in paths:
        payload = load_json(path)
        for row in payload.get("rows", []):
            copy = dict(row)
            copy["report"] = str(path)
            rows.append(copy)
    return rows


def summarize_role_local(rows: list[dict[str, Any]]) -> dict[str, Any]:
    total_checked = 0
    total_uncovered = 0
    all_blocked = True
    min_slack = None
    max_bound = None
    by_position = []
    for row in rows:
        samples = row.get("sampled_triples", [])
        total_checked += len(samples)
        total_uncovered += int(row.get("uncovered_count", 0))
        all_blocked = all_blocked and bool(row.get("capacity_blocks_all_sampled"))
        for sample in samples:
            slack = int(sample["best_slack"])
            bound = int(sample["best_extension_bound"])
            min_slack = slack if min_slack is None else min(min_slack, slack)
            max_bound = bound if max_bound is None else max(max_bound, bound)
        by_position.append(
            {
                "position": int(row["position"]),
                "roles": row.get("roles", []),
                "uncovered_count": int(row.get("uncovered_count", 0)),
                "checked_count": len(samples),
                "best_extension_bound_range": row.get("best_extension_bound_range"),
                "best_slack_range": row.get("best_slack_range"),
                "capacity_blocks_all_sampled": bool(row.get("capacity_blocks_all_sampled")),
                "report": row["report"],
            }
        )
    return {
        "position_count": len(rows),
        "positions": sorted(row["position"] for row in by_position),
        "total_uncovered_count": total_uncovered,
        "total_checked_count": total_checked,
        "all_uncovered_checked": total_uncovered == total_checked,
        "all_checked_blocked": all_blocked,
        "min_slack": min_slack,
        "max_extension_bound": max_bound,
        "by_position": sorted(by_position, key=lambda row: row["position"]),
    }


def summarize_role_capacity(structure: dict[str, Any]) -> dict[str, Any]:
    capacity = structure["role_capacity"]
    coloring = capacity.get("coloring_audit", {})
    block_rows = []
    for block in coloring.get("source_blocks", []):
        block_rows.append(
            {
                "source_block": block["source_block"],
                "cut_count": int(block["cut_count"]),
                "min_best_slack_range": block.get("min_best_slack_range"),
                "min_best_slack_counts": block.get("min_best_slack_counts", {}),
                "weakest_cuts": block.get("weakest_cuts", []),
            }
        )
    return {
        "cut_count": int(capacity["cut_count"]),
        "tight_count": int(capacity["tight_count"]),
        "matched_coloring_count": int(coloring.get("matched_cut_count", 0)),
        "missing_coloring_positions": coloring.get("missing_positions", []),
        "min_best_slack_range": coloring.get("min_best_slack_range"),
        "min_best_slack_counts": coloring.get("min_best_slack_counts", {}),
        "source_blocks": block_rows,
        "all_cuts_matched": int(coloring.get("matched_cut_count", 0)) == int(capacity["cut_count"])
        and not coloring.get("missing_positions"),
    }


def markdown(report: dict[str, Any]) -> str:
    lines = [
        "# S17 compact finite model",
        "",
        f"Compact cut count: `{report['compact']['cut_count']}`.",
        f"MILP gap: `{report['compact']['milp_gap']}`.",
        f"LP gap: `{report['compact']['lp_gap']}`.",
        "",
        "## Role Capacity",
        "",
        f"Matched coloring cuts: `{report['role_capacity']['matched_coloring_count']}` / "
        f"`{report['role_capacity']['cut_count']}`.",
        f"Slack range: `{report['role_capacity']['min_best_slack_range']}`.",
        "",
        "| source block | cuts | slack counts |",
        "| --- | ---: | --- |",
    ]
    for block in report["role_capacity"]["source_blocks"]:
        counts = ", ".join(
            f"{key}:{value}" for key, value in block["min_best_slack_counts"].items()
        )
        lines.append(f"| `{block['source_block']}` | {block['cut_count']} | {counts} |")
    lines.extend(
        [
            "",
            "## Role Local",
            "",
            f"Uncovered triples checked: `{report['role_local']['total_checked_count']}` / "
            f"`{report['role_local']['total_uncovered_count']}`.",
            f"All checked blocked: `{report['role_local']['all_checked_blocked']}`.",
            f"Minimum slack: `{report['role_local']['min_slack']}`.",
            "",
            "| position | roles | uncovered | bound range | slack range |",
            "| ---: | --- | ---: | --- | --- |",
        ]
    )
    for row in report["role_local"]["by_position"]:
        lines.append(
            f"| {row['position']} | `{row['roles']}` | {row['uncovered_count']} | "
            f"`{row['best_extension_bound_range']}` | `{row['best_slack_range']}` |"
        )
    lines.extend(["", "## Status", "", report["status"], ""])
    return "\n".join(lines)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compact-core", type=Path, required=True)
    parser.add_argument("--structure", type=Path, required=True)
    parser.add_argument(
        "--role-local-completion",
        action="append",
        type=Path,
        default=[],
        required=True,
    )
    parser.add_argument("--json-out", type=Path, required=True)
    parser.add_argument("--md-out", type=Path, default=None)
    args = parser.parse_args()

    compact = load_json(args.compact_core)
    structure = load_json(args.structure)
    role_capacity = summarize_role_capacity(structure)
    role_local = summarize_role_local(role_local_rows(args.role_local_completion))
    kind_counts = compact["final"]["cut_summary"]["kind_counts"]
    compact_summary = {
        "cut_count": int(compact["final"]["cut_summary"]["cut_count"]),
        "kind_counts": kind_counts,
        "milp_gap": compact["final"]["milp"].get("gap_to_total_weight"),
        "lp_gap": compact["final"]["lp"].get("gap_to_total_weight"),
    }
    checks = {
        "compact_milp_positive": float(compact_summary["milp_gap"]) > 0.0,
        "compact_cut_count_is_60": compact_summary["cut_count"] == 60,
        "role_capacity_all_matched": role_capacity["all_cuts_matched"],
        "role_capacity_slack_positive": (
            role_capacity["min_best_slack_range"] is not None
            and role_capacity["min_best_slack_range"][0] > 0
        ),
        "role_local_all_uncovered_checked": role_local["all_uncovered_checked"],
        "role_local_all_checked_blocked": role_local["all_checked_blocked"],
        "role_local_slack_positive": role_local["min_slack"] is not None
        and role_local["min_slack"] > 0,
    }
    status = (
        "All compact finite-model checks pass.  This is sampled finite-pool "
        "evidence: it verifies the generated finite obstruction model, but does "
        "not replace the remaining continuum and interval-certification work."
        if all(checks.values())
        else "Some compact finite-model checks failed; inspect the boolean checks."
    )
    report = {
        "compact_core": str(args.compact_core),
        "structure": str(args.structure),
        "role_local_completion_reports": [
            str(path) for path in args.role_local_completion
        ],
        "compact": compact_summary,
        "role_capacity": role_capacity,
        "role_local": role_local,
        "checks": checks,
        "status": status,
    }
    args.json_out.parent.mkdir(parents=True, exist_ok=True)
    args.json_out.write_text(json.dumps(report, indent=2) + "\n")
    if args.md_out is not None:
        args.md_out.parent.mkdir(parents=True, exist_ok=True)
        args.md_out.write_text(markdown(report))
    print(
        f"wrote {args.json_out} checks={sum(checks.values())}/{len(checks)} "
        f"role_local_checked={role_local['total_checked_count']} "
        f"capacity_matched={role_capacity['matched_coloring_count']}",
        flush=True,
    )


if __name__ == "__main__":
    main()
