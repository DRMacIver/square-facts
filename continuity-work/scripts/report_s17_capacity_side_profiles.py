#!/usr/bin/env python3
"""Report side/band profiles of S17 capacity cuts.

The sampled weighted-cell obstruction crosses only after completion-capacity
cuts.  This report asks what geometric information those cuts encode:

* which joint-cut families are tight at the final sampled MILP selection;
* how finite-pool capacity cuts distribute across nearest boundary sides;
* which coverage bands occur in the tight capacity obligations.

It is a proof-planning report, not a new certificate.
"""

from __future__ import annotations

import argparse
import json
import math
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any


SIDE = 4.6
CAPACITY_KINDS = {"finite_pool_capacity_core", "finite_pool_role_capacity"}


def nearest_side(cell: dict[str, Any]) -> str:
    x = float(cell["x"])
    y = float(cell["y"])
    theta = float(cell["theta"])
    radius = 0.5 * (abs(math.cos(theta)) + abs(math.sin(theta)))
    distances = {
        "left": x - radius,
        "right": SIDE - radius - x,
        "bottom": y - radius,
        "top": SIDE - radius - y,
    }
    return min(distances, key=distances.__getitem__)


def coverage_band(value: float) -> str:
    if value <= 0.8:
        return "<=0.8"
    if value <= 0.9:
        return "<=0.9"
    if value <= 0.95:
        return "<=0.95"
    if value <= 0.975:
        return "<=0.975"
    return "<=1.0"


def profile(indices: list[int], cells: list[dict[str, Any]]) -> dict[str, Any]:
    side_counts = Counter(nearest_side(cells[index]) for index in indices)
    band_counts = Counter(coverage_band(float(cells[index]["robust_lower"])) for index in indices)
    side_band_counts = Counter(
        f"{nearest_side(cells[index])}:{coverage_band(float(cells[index]['robust_lower']))}"
        for index in indices
    )
    robust = [float(cells[index]["robust_lower"]) for index in indices]
    return {
        "size": len(indices),
        "side_counts": dict(sorted(side_counts.items())),
        "band_counts": dict(sorted(band_counts.items())),
        "side_band_counts": dict(sorted(side_band_counts.items())),
        "min_robust_lower": min(robust) if robust else None,
        "max_robust_lower": max(robust) if robust else None,
        "sum_robust_lower": sum(robust),
    }


def cut_kind(cut: dict[str, Any]) -> str:
    return str(cut.get("kind", "unknown"))


def summarize_cut(
    position: int,
    cut: dict[str, Any],
    cells: list[dict[str, Any]],
    selected: set[int],
) -> dict[str, Any]:
    indices = [int(index) for index in cut["indices"]]
    rhs = int(cut.get("rhs", len(indices) - 1))
    lhs = len(selected & set(indices))
    row = {
        "position": position,
        "kind": cut_kind(cut),
        "rhs": rhs,
        "selected_lhs": lhs,
        "tight_at_final_milp": lhs == rhs,
        "slack_at_final_milp": rhs - lhs,
        "indices": indices,
        "roles": cut.get("roles"),
        "support": cut.get("support"),
        "needed_extension_count": cut.get("needed_extension_count"),
        "compatible_pool_count_range": cut.get("compatible_pool_count_range"),
        "extension_bound": (
            cut.get("extension_upper_bound")
            if "extension_upper_bound" in cut
            else max(cut.get("extension_clique_range", [None]))
            if "extension_clique_range" in cut
            else max(cut.get("extension_clique_bound_range", [None]))
            if "extension_clique_bound_range" in cut
            else None
        ),
        "profile": profile(indices, cells),
    }
    return row


def markdown(report: dict[str, Any]) -> str:
    lines = [
        "# S17 capacity side-profile report",
        "",
        f"Final MILP gap: `{report['milp']['gap_to_total_weight']}`.",
        f"Selected cell count: `{len(report['milp']['selected_indices'])}`.",
        "",
        "## Tight Cuts",
        "",
        "| kind | total | tight |",
        "| --- | ---: | ---: |",
    ]
    for kind, row in report["tight_by_kind"].items():
        lines.append(f"| `{kind}` | {row['total']} | {row['tight']} |")
    lines.extend(
        [
            "",
            "## Tight Capacity Cuts",
            "",
            "| kind | rhs | selected | sides | bands | extension bound |",
            "| --- | ---: | ---: | --- | --- | ---: |",
        ]
    )
    for row in report["tight_capacity_cuts"][:20]:
        sides = ", ".join(f"{k}:{v}" for k, v in row["profile"]["side_counts"].items())
        bands = ", ".join(f"{k}:{v}" for k, v in row["profile"]["band_counts"].items())
        lines.append(
            f"| `{row['kind']}` | {row['rhs']} | {row['selected_lhs']} | "
            f"{sides} | {bands} | {row['extension_bound']} |"
        )
    lines.extend(["", "## Conclusion", "", report["conclusion"], ""])
    return "\n".join(lines)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "artifact",
        type=Path,
        default=Path("build/search/s17-adaptive-cell-refine5-role-corecuts8-extensioncuts.json"),
    )
    parser.add_argument(
        "--milp-report",
        type=Path,
        default=Path("build/search/s17-weighted-cell-obstruction-report.json"),
    )
    parser.add_argument("--json-out", type=Path, required=True)
    parser.add_argument("--md-out", type=Path, default=None)
    args = parser.parse_args()

    artifact = json.loads(args.artifact.read_text())
    milp_report = json.loads(args.milp_report.read_text())
    cells = artifact["cells"]
    selected = set(int(index) for index in milp_report["milp"]["selected_indices"])

    by_kind_total = Counter(cut_kind(cut) for cut in artifact.get("joint_incompatibility_cuts", []))
    tight_by_kind = defaultdict(lambda: {"total": 0, "tight": 0})
    summarized = []
    for position, cut in enumerate(artifact.get("joint_incompatibility_cuts", [])):
        kind = cut_kind(cut)
        tight_by_kind[kind]["total"] += 1
        row = summarize_cut(position, cut, cells, selected)
        if row["tight_at_final_milp"]:
            tight_by_kind[kind]["tight"] += 1
        summarized.append(row)

    capacity = [row for row in summarized if row["kind"] in CAPACITY_KINDS]
    tight_capacity = [row for row in capacity if row["tight_at_final_milp"]]
    capacity_by_kind = {}
    for kind in sorted(CAPACITY_KINDS):
        rows = [row for row in capacity if row["kind"] == kind]
        tight_rows = [row for row in rows if row["tight_at_final_milp"]]
        capacity_by_kind[kind] = {
            "total": len(rows),
            "tight": len(tight_rows),
            "tight_side_counts": dict(
                sum((Counter(row["profile"]["side_counts"]) for row in tight_rows), Counter())
            ),
            "tight_band_counts": dict(
                sum((Counter(row["profile"]["band_counts"]) for row in tight_rows), Counter())
            ),
        }

    conclusion = (
        "The final sampled MILP crossing is actively using completion-capacity "
        f"information: {len(tight_capacity)} capacity cuts are tight at the "
        "selected 12-cell support.  Their profiles mix boundary sides and "
        "coverage bands, so the next branchless target should couple side/band "
        "profiles to extension-capacity or chart membership rather than adding "
        "more standalone side-band rank cuts."
    )
    report = {
        "artifact": str(args.artifact),
        "milp_report": str(args.milp_report),
        "milp": milp_report["milp"],
        "joint_cut_kind_counts": dict(sorted(by_kind_total.items())),
        "tight_by_kind": dict(sorted(tight_by_kind.items())),
        "capacity_by_kind": capacity_by_kind,
        "tight_capacity_cuts": sorted(
            tight_capacity,
            key=lambda row: (row["kind"], row["slack_at_final_milp"], row["position"]),
        ),
        "top_capacity_cuts_by_extension_slack": sorted(
            capacity,
            key=lambda row: (
                999 if row["extension_bound"] is None else row["extension_bound"],
                row["profile"]["size"],
            ),
        )[:40],
        "conclusion": conclusion,
    }
    args.json_out.parent.mkdir(parents=True, exist_ok=True)
    args.json_out.write_text(json.dumps(report, indent=2) + "\n")
    if args.md_out is not None:
        args.md_out.parent.mkdir(parents=True, exist_ok=True)
        args.md_out.write_text(markdown(report))
    print(
        f"wrote {args.json_out} tight_capacity={len(tight_capacity)} "
        f"kinds={dict((k, v['tight']) for k, v in capacity_by_kind.items())}",
        flush=True,
    )


if __name__ == "__main__":
    main()
