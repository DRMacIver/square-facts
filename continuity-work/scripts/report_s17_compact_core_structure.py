#!/usr/bin/env python3
"""Summarize the proof-facing structure of the compact S17 cut core."""

from __future__ import annotations

import argparse
import json
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any

from report_s17_capacity_side_profiles import coverage_band, nearest_side
from report_s17_cut_family_sensitivity import cut_kind
from report_s17_cut_source_sensitivity import source_items


def stored_cut_key(row: dict[str, Any]) -> tuple[Any, ...]:
    return (
        str(row["kind"]),
        tuple(sorted(int(index) for index in row["indices"])),
        int(row["rhs"]),
        tuple(str(source) for source in row.get("sources", [])),
    )


def artifact_cut_key(cut: dict[str, Any]) -> tuple[Any, ...]:
    indices = tuple(sorted(int(index) for index in cut.get("indices", [])))
    rhs = int(cut.get("rhs", len(indices) - 1))
    return (cut_kind(cut), indices, rhs, tuple(source_items(cut)))


def compact_cuts(
    artifact: dict[str, Any],
    compact_report: dict[str, Any],
) -> list[tuple[int, dict[str, Any]]]:
    wanted = {stored_cut_key(row) for row in compact_report["final_cut_keys"]}
    rows = []
    for position, cut in enumerate(artifact.get("joint_incompatibility_cuts", [])):
        if artifact_cut_key(cut) in wanted:
            rows.append((position, cut))
    return rows


def is_consecutive(roles: list[int]) -> bool:
    return bool(roles) and max(roles) - min(roles) + 1 == len(roles)


def source_label(cut: dict[str, Any]) -> str:
    sources = source_items(cut)
    if len(sources) == 1:
        return sources[0]
    if len(sources) == 3 and all("tightpairs" in source for source in sources):
        return "tightpairs-combined"
    return " + ".join(sources)


def profile(indices: list[int], cells: list[dict[str, Any]]) -> dict[str, Any]:
    side_counts = Counter(nearest_side(cells[index]) for index in indices)
    band_counts = Counter(coverage_band(float(cells[index]["robust_lower"])) for index in indices)
    side_band_counts = Counter(
        f"{nearest_side(cells[index])}:{coverage_band(float(cells[index]['robust_lower']))}"
        for index in indices
    )
    values = [float(cells[index]["robust_lower"]) for index in indices]
    return {
        "side_counts": dict(sorted(side_counts.items())),
        "band_counts": dict(sorted(band_counts.items())),
        "side_band_counts": dict(sorted(side_band_counts.items())),
        "min_robust_lower": min(values) if values else None,
        "max_robust_lower": max(values) if values else None,
        "sum_robust_lower": sum(values),
    }


def summarize_role_capacity(
    rows: list[tuple[int, dict[str, Any]]],
    cells: list[dict[str, Any]],
    selected: set[int],
) -> dict[str, Any]:
    by_block: dict[str, list[dict[str, Any]]] = defaultdict(list)
    role_frequency = Counter()
    tight_role_frequency = Counter()
    cut_rows = []
    for position, cut in rows:
        roles = [int(role) for role in cut.get("roles", [])]
        indices = [int(index) for index in cut.get("indices", [])]
        rhs = int(cut.get("rhs", len(indices) - 1))
        lhs = len(selected & set(indices))
        tight = lhs == rhs
        for role in roles:
            role_frequency[role] += 1
            if tight:
                tight_role_frequency[role] += 1
        source = source_label(cut)
        row = {
            "position": position,
            "roles": roles,
            "source_block": source,
            "role_count": int(cut.get("role_count", len(roles))),
            "support": int(cut.get("support", 0)),
            "indices_count": len(indices),
            "rhs": rhs,
            "selected_lhs": lhs,
            "tight_at_final": tight,
            "consecutive_roles": is_consecutive(roles),
            "needed_extension_count": cut.get("needed_extension_count"),
            "extension_clique_range": cut.get(
                "extension_clique_range",
                cut.get("extension_clique_bound_range"),
            ),
            "profile": profile(indices, cells),
        }
        by_block[source].append(row)
        cut_rows.append(row)

    blocks = []
    for source, block_rows in sorted(by_block.items()):
        side_counts = Counter()
        band_counts = Counter()
        for row in block_rows:
            side_counts.update(row["profile"]["side_counts"])
            band_counts.update(row["profile"]["band_counts"])
        blocks.append(
            {
                "source_block": source,
                "cut_count": len(block_rows),
                "tight_count": sum(row["tight_at_final"] for row in block_rows),
                "role_count_counts": dict(
                    sorted(Counter(row["role_count"] for row in block_rows).items())
                ),
                "support_counts": dict(
                    sorted(Counter(row["support"] for row in block_rows).items())
                ),
                "consecutive_count": sum(row["consecutive_roles"] for row in block_rows),
                "gapped_count": sum(not row["consecutive_roles"] for row in block_rows),
                "side_counts": dict(sorted(side_counts.items())),
                "band_counts": dict(sorted(band_counts.items())),
                "role_sets": [
                    {
                        "roles": row["roles"],
                        "rhs": row["rhs"],
                        "selected_lhs": row["selected_lhs"],
                        "tight_at_final": row["tight_at_final"],
                        "extension_clique_range": row["extension_clique_range"],
                    }
                    for row in block_rows
                ],
            }
        )
    return {
        "cut_count": len(cut_rows),
        "tight_count": sum(row["tight_at_final"] for row in cut_rows),
        "source_blocks": blocks,
        "cuts": cut_rows,
        "role_frequency": dict(sorted(role_frequency.items())),
        "tight_role_frequency": dict(sorted(tight_role_frequency.items())),
        "tight_cuts": [row for row in cut_rows if row["tight_at_final"]],
    }


def summarize_coloring_audit(
    cut_rows: list[dict[str, Any]],
    coloring_audit: dict[str, Any],
) -> dict[str, Any]:
    by_position = {}
    for row in coloring_audit.get("role_sets", []):
        for position in row.get("source_cut_positions", []):
            by_position[int(position)] = row

    matched = []
    missing = []
    by_block: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for cut in cut_rows:
        audit_row = by_position.get(int(cut["position"]))
        if audit_row is None:
            missing.append(cut["position"])
            continue
        lower_slack, upper_slack = audit_row.get("best_slack_range", [None, None])
        row = {
            "position": cut["position"],
            "source_block": cut["source_block"],
            "roles": cut["roles"],
            "original_bound_range": audit_row.get("original_bound_range"),
            "best_bound_range": audit_row.get("best_bound_range"),
            "best_slack_range": audit_row.get("best_slack_range"),
            "min_best_slack": lower_slack,
            "max_best_slack": upper_slack,
            "occurrence_count": audit_row.get("occurrence_count"),
        }
        matched.append(row)
        by_block[cut["source_block"]].append(row)

    block_rows = []
    for block, rows in sorted(by_block.items()):
        lower_slacks = [row["min_best_slack"] for row in rows if row["min_best_slack"] is not None]
        block_rows.append(
            {
                "source_block": block,
                "cut_count": len(rows),
                "min_best_slack_range": [
                    min(lower_slacks) if lower_slacks else None,
                    max(lower_slacks) if lower_slacks else None,
                ],
                "min_best_slack_counts": dict(sorted(Counter(lower_slacks).items())),
                "weakest_cuts": sorted(
                    rows,
                    key=lambda row: (
                        row["min_best_slack"]
                        if row["min_best_slack"] is not None
                        else 999,
                        row["position"],
                    ),
                )[:8],
            }
        )

    lower_slacks = [row["min_best_slack"] for row in matched if row["min_best_slack"] is not None]
    return {
        "audit": coloring_audit.get("milp_skeletons"),
        "matched_cut_count": len(matched),
        "missing_positions": missing,
        "min_best_slack_range": [
            min(lower_slacks) if lower_slacks else None,
            max(lower_slacks) if lower_slacks else None,
        ],
        "min_best_slack_counts": dict(sorted(Counter(lower_slacks).items())),
        "source_blocks": block_rows,
        "weakest_cuts": sorted(
            matched,
            key=lambda row: (
                row["min_best_slack"] if row["min_best_slack"] is not None else 999,
                row["position"],
            ),
        )[:12],
    }


def summarize_role_local(
    rows: list[tuple[int, dict[str, Any]]],
    cells: list[dict[str, Any]],
    selected: set[int],
) -> dict[str, Any]:
    cut_rows = []
    role_frequency = Counter()
    for position, cut in rows:
        roles = [int(role) for role in cut.get("roles", [])]
        indices = [int(index) for index in cut.get("indices", [])]
        rhs = int(cut.get("rhs", len(indices) - 1))
        lhs = len(selected & set(indices))
        for role in roles:
            role_frequency[role] += 1
        cut_rows.append(
            {
                "position": position,
                "roles": roles,
                "source_block": source_label(cut),
                "support": int(cut.get("support", 0)),
                "indices_count": len(indices),
                "rhs": rhs,
                "selected_lhs": lhs,
                "tight_at_final": lhs == rhs,
                "min_margin_range": cut.get("min_margin_range"),
                "robust_lower_sum_range": cut.get("robust_lower_sum_range"),
                "profile": profile(indices, cells),
            }
        )
    return {
        "cut_count": len(cut_rows),
        "tight_count": sum(row["tight_at_final"] for row in cut_rows),
        "role_frequency": dict(sorted(role_frequency.items())),
        "cuts": cut_rows,
    }


def summarize_role_local_coverage(
    cut_rows: list[dict[str, Any]],
    coverage_audit: dict[str, Any],
) -> dict[str, Any]:
    by_position = {int(row["position"]): row for row in coverage_audit.get("rows", [])}
    matched = []
    missing = []
    for cut in cut_rows:
        row = by_position.get(int(cut["position"]))
        if row is None:
            missing.append(cut["position"])
            continue
        matched.append(
            {
                "position": cut["position"],
                "roles": cut["roles"],
                "source_block": cut["source_block"],
                "role_sizes": row.get("role_sizes"),
                "triple_count": row.get("triple_count", 0),
                "certified_or_pair_covered_count": row.get(
                    "certified_or_pair_covered_count", 0
                ),
                "uncovered_count": row.get("uncovered_count", 0),
                "sampled_core_count": row.get("sampled_core_count", 0),
                "certified_exact_core_count": row.get(
                    "certified_exact_core_count", 0
                ),
                "pair_edge_covered_count": row.get("pair_edge_covered_count", 0),
                "uncovered_examples": row.get("uncovered_examples", []),
            }
        )
    total_triples = sum(row["triple_count"] for row in matched)
    total_covered = sum(row["certified_or_pair_covered_count"] for row in matched)
    total_uncovered = sum(row["uncovered_count"] for row in matched)
    return {
        "audit": coverage_audit.get("compatibility"),
        "matched_cut_count": len(matched),
        "missing_positions": missing,
        "total_role_triples": total_triples,
        "total_certified_or_pair_covered": total_covered,
        "total_uncovered": total_uncovered,
        "full_audit_total_role_triples": coverage_audit.get("total_role_triples"),
        "full_audit_total_uncovered": coverage_audit.get("total_uncovered"),
        "rows": sorted(
            matched,
            key=lambda row: (-row["uncovered_count"], row["position"]),
        ),
    }


def markdown(report: dict[str, Any]) -> str:
    coloring_blocks = {
        row["source_block"]: row
        for row in report["role_capacity"].get("coloring_audit", {}).get("source_blocks", [])
    }
    lines = [
        "# S17 compact role-capacity core structure",
        "",
        f"Final cut count: `{report['final_cut_count']}`.",
        f"Final MILP gap: `{report['final_milp_gap']}`.",
        f"Final LP gap: `{report['final_lp_gap']}`.",
        "",
        "## Role-Capacity Blocks",
        "",
        "| source block | cuts | tight | role counts | support | consecutive/gapped | strengthened slack |",
        "| --- | ---: | ---: | --- | --- | --- | --- |",
    ]
    for block in report["role_capacity"]["source_blocks"]:
        role_counts = ", ".join(f"{k}:{v}" for k, v in block["role_count_counts"].items())
        support = ", ".join(f"{k}:{v}" for k, v in block["support_counts"].items())
        coloring = coloring_blocks.get(block["source_block"])
        slack = (
            "n/a"
            if coloring is None
            else ", ".join(
                f"{k}:{v}" for k, v in coloring["min_best_slack_counts"].items()
            )
        )
        lines.append(
            f"| `{block['source_block']}` | {block['cut_count']} | "
            f"{block['tight_count']} | {role_counts} | {support} | "
            f"{block['consecutive_count']}/{block['gapped_count']} | {slack} |"
        )
    if report["role_capacity"].get("coloring_audit"):
        lines.extend(
            [
                "",
                "## Weakest Strengthened Capacity Cuts",
                "",
                "| source block | position | roles | slack range | best bound | occurrences |",
                "| --- | ---: | --- | --- | --- | ---: |",
            ]
        )
        for row in report["role_capacity"]["coloring_audit"]["weakest_cuts"]:
            lines.append(
                f"| `{row['source_block']}` | {row['position']} | `{row['roles']}` | "
                f"`{row['best_slack_range']}` | `{row['best_bound_range']}` | "
                f"{row['occurrence_count']} |"
            )
    lines.extend(
        [
            "",
            "## Tight Role-Capacity Cuts",
            "",
            "| source block | roles | lhs/rhs | extension range |",
            "| --- | --- | ---: | --- |",
        ]
    )
    for row in report["role_capacity"]["tight_cuts"]:
        lines.append(
            f"| `{row['source_block']}` | `{row['roles']}` | "
            f"{row['selected_lhs']}/{row['rhs']} | "
            f"`{row['extension_clique_range']}` |"
        )
    lines.extend(
        [
            "",
            "## Sampled Role-Local Cuts",
            "",
            "| source block | roles | tight | support | size | margin range | uncovered |",
            "| --- | --- | ---: | ---: | ---: | --- | ---: |",
        ]
    )
    coverage_rows = {
        int(row["position"]): row
        for row in report["role_local"].get("coverage_audit", {}).get("rows", [])
    }
    for row in report["role_local"]["cuts"]:
        coverage = coverage_rows.get(int(row["position"]), {})
        lines.append(
            f"| `{row['source_block']}` | `{row['roles']}` | "
            f"{row['selected_lhs'] == row['rhs']} | {row['support']} | "
            f"{row['indices_count']} | `{row['min_margin_range']}` | "
            f"{coverage.get('uncovered_count', 'n/a')} |"
        )
    if report["role_local"].get("coverage_audit"):
        coverage = report["role_local"]["coverage_audit"]
        lines.extend(
            [
                "",
                "## Compact Role-Local Coverage Residual",
                "",
                f"Matched compact role-local cuts: `{coverage['matched_cut_count']}`.",
                f"Compact role triples: `{coverage['total_role_triples']}`.",
                f"Covered by pair edges or exact cores: "
                f"`{coverage['total_certified_or_pair_covered']}`.",
                f"Uncovered compact triples: `{coverage['total_uncovered']}`.",
                "",
                "| position | roles | role sizes | uncovered | covered | triples |",
                "| ---: | --- | --- | ---: | ---: | ---: |",
            ]
        )
        for row in coverage["rows"]:
            lines.append(
                f"| {row['position']} | `{row['roles']}` | "
                f"`{row['role_sizes']}` | {row['uncovered_count']} | "
                f"{row['certified_or_pair_covered_count']} | "
                f"{row['triple_count']} |"
            )
    lines.extend(["", "## Interpretation", "", report["interpretation"], ""])
    return "\n".join(lines)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifact", type=Path)
    parser.add_argument("compact_report", type=Path)
    parser.add_argument("--role-capacity-coloring-audit", type=Path, default=None)
    parser.add_argument("--role-local-coverage-audit", type=Path, default=None)
    parser.add_argument("--json-out", type=Path, required=True)
    parser.add_argument("--md-out", type=Path, default=None)
    args = parser.parse_args()

    artifact = json.loads(args.artifact.read_text())
    compact = json.loads(args.compact_report.read_text())
    cells = artifact["cells"]
    selected = {
        int(row["cell_index"])
        for row in compact["final"]["milp"].get("selected_head", [])
    }
    rows = compact_cuts(artifact, compact)
    by_kind = defaultdict(list)
    for row in rows:
        by_kind[cut_kind(row[1])].append(row)
    role_capacity = summarize_role_capacity(
        by_kind["finite_pool_role_capacity"],
        cells,
        selected,
    )
    if args.role_capacity_coloring_audit is not None:
        role_capacity["coloring_audit"] = summarize_coloring_audit(
            role_capacity["cuts"],
            json.loads(args.role_capacity_coloring_audit.read_text()),
        )
    role_local = summarize_role_local(
        by_kind["sampled_role_local_infeasible_core"],
        cells,
        selected,
    )
    if args.role_local_coverage_audit is not None:
        role_local["coverage_audit"] = summarize_role_local_coverage(
            role_local["cuts"],
            json.loads(args.role_local_coverage_audit.read_text()),
        )
    interpretation = (
        "The compact sampled obstruction is no longer a miscellaneous local-core "
        "pool.  Its role-capacity side consists of three reusable ladders: a "
        "20-cut consecutive support-3 ladder, a 12-cut consecutive tightpairs "
        "ladder, and a 20-cut gapped support-6 ladder.  The active final support "
        "mostly stresses the consecutive ladders, while the eight role-local "
        "cuts cover a small list of three-role exclusions around roles 0..5 and "
        "the side roles 8 and 9."
    )
    report = {
        "artifact": str(args.artifact),
        "compact_report": str(args.compact_report),
        "role_capacity_coloring_audit": (
            None
            if args.role_capacity_coloring_audit is None
            else str(args.role_capacity_coloring_audit)
        ),
        "role_local_coverage_audit": (
            None
            if args.role_local_coverage_audit is None
            else str(args.role_local_coverage_audit)
        ),
        "final_cut_count": len(rows),
        "final_milp_gap": compact["final"]["milp"].get("gap_to_total_weight"),
        "final_lp_gap": compact["final"]["lp"].get("gap_to_total_weight"),
        "selected_indices": sorted(selected),
        "kind_counts": dict(sorted(Counter(cut_kind(cut) for _, cut in rows).items())),
        "role_capacity": role_capacity,
        "role_local": role_local,
        "interpretation": interpretation,
    }
    args.json_out.parent.mkdir(parents=True, exist_ok=True)
    args.json_out.write_text(json.dumps(report, indent=2) + "\n")
    if args.md_out is not None:
        args.md_out.parent.mkdir(parents=True, exist_ok=True)
        args.md_out.write_text(markdown(report))
    print(
        f"wrote {args.json_out} cuts={len(rows)} "
        f"role_capacity={role_capacity['cut_count']} role_local={role_local['cut_count']} "
        f"tight_capacity={role_capacity['tight_count']} tight_local={role_local['tight_count']}",
        flush=True,
    )


if __name__ == "__main__":
    main()
