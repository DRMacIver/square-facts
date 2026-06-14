#!/usr/bin/env python3
"""Summarize S17 oriented-center relaxation artifacts.

The oriented-center search is a proof-mining diagnostic for
``S_max(4.6, 4.6) >= 17``.  It partitions possible contained unit-square
placements by center boxes and orientation bins, builds a conservative
compatibility graph, and asks whether a 17-clique survives.  Refinement
artifacts then remove numerically false-positive pair edges inside survivor
cliques.

This reporter does not certify any edge deletion.  It records whether the
current relaxation has enough leverage to become a plausible interval proof.
"""

from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
from typing import Any


def load_json(path: Path) -> dict[str, Any]:
    return json.loads(path.read_text())


def margin_stats(rows: list[dict[str, Any]]) -> dict[str, Any]:
    margins = [float(row["margin"]) for row in rows if "margin" in row]
    if not margins:
        return {
            "count": 0,
            "negative_count": 0,
            "near_0p02_count": 0,
            "min_margin": None,
            "max_margin": None,
        }
    return {
        "count": len(margins),
        "negative_count": sum(1 for value in margins if value < 0.0),
        "near_0p02_count": sum(1 for value in margins if value < 0.02),
        "min_margin": min(margins),
        "max_margin": max(margins),
    }


def angle_counts(clique: list[dict[str, Any]]) -> dict[str, int]:
    counts: dict[str, int] = {}
    for node in clique:
        key = str(node.get("angle_bin"))
        counts[key] = counts.get(key, 0) + 1
    return dict(sorted(counts.items(), key=lambda item: int(item[0])))


def summarize_base(path: Path, payload: dict[str, Any]) -> dict[str, Any]:
    clique = payload.get("clique", [])
    return {
        "source": str(path),
        "step": payload.get("step"),
        "angle_bins": payload.get("angle_bins"),
        "node_count": payload.get("node_count"),
        "edge_count": payload.get("edge_count"),
        "clique_size": payload.get("clique_size"),
        "search_nodes": payload.get("search_nodes"),
        "angle_counts": angle_counts(clique),
    }


def summarize_pair_analysis(path: Path, payload: dict[str, Any]) -> dict[str, Any]:
    pairs = payload.get("pairs", [])
    stats = margin_stats(pairs)
    return {
        "source": str(path),
        "clique_source": payload.get("source"),
        "node_count": payload.get("node_count"),
        "pair_count": payload.get("pair_count"),
        "reported_negative_count": payload.get("negative_count"),
        "reported_near_count": payload.get("near_count"),
        **stats,
    }


def summarize_refinement(path: Path, payload: dict[str, Any]) -> dict[str, Any]:
    rounds = payload.get("rounds", [])
    rows = []
    for item in rounds:
        checked = margin_stats(item.get("checked_edges", []))
        removed = margin_stats(item.get("removed_edges", []))
        rows.append(
            {
                "round": item.get("round"),
                "edge_count": item.get("edge_count"),
                "clique_size": item.get("clique_size"),
                "search_nodes": item.get("search_nodes"),
                "analyzed_node_count": item.get("analyzed_node_count"),
                "checked_edge_count": checked["count"],
                "checked_negative_count": checked["negative_count"],
                "checked_near_0p02_count": checked["near_0p02_count"],
                "checked_min_margin": checked["min_margin"],
                "removed_edge_count": removed["count"],
                "removed_negative_count": removed["negative_count"],
                "removed_max_margin": removed["max_margin"],
            }
        )
    clique_sizes = [
        int(row["clique_size"])
        for row in rows
        if row.get("clique_size") is not None
    ]
    return {
        "source": str(path),
        "step": payload.get("step"),
        "angle_bins": payload.get("angle_bins"),
        "target": payload.get("target"),
        "margin_threshold": payload.get("margin_threshold"),
        "analyze_subclique": payload.get("analyze_subclique"),
        "node_count": payload.get("node_count"),
        "round_count": len(rounds),
        "removed_total": payload.get("removed_total"),
        "min_clique_size": min(clique_sizes) if clique_sizes else None,
        "max_clique_size": max(clique_sizes) if clique_sizes else None,
        "final_clique_size": clique_sizes[-1] if clique_sizes else None,
        "total_checked_edges": sum(row["checked_edge_count"] for row in rows),
        "total_checked_negative_edges": sum(row["checked_negative_count"] for row in rows),
        "rounds": rows,
    }


def classify(path: Path, payload: dict[str, Any]) -> str:
    if "rounds" in payload:
        return "refinement"
    if "pairs" in payload or "pair_count" in payload:
        return "pair_analysis"
    if "clique" in payload and "clique_size" in payload:
        return "base"
    return "unknown"


def write_markdown(report: dict[str, Any], path: Path) -> None:
    lines = [
        "# S17 oriented-center relaxation report",
        "",
        "This is proof-search evidence only; numerical pair pruning is not an interval certificate.",
        "",
        "## Base runs",
        "",
        "| source | step | bins | nodes | edges | clique |",
        "| --- | ---: | ---: | ---: | ---: | ---: |",
    ]
    for row in report["base_runs"]:
        lines.append(
            f"| `{row['source']}` | {row['step']} | {row['angle_bins']} | "
            f"{row['node_count']} | {row['edge_count']} | {row['clique_size']} |"
        )
    lines.extend(
        [
            "",
            "## Refinement runs",
            "",
            "| source | rounds | removed | clique range | final clique | checked negative |",
            "| --- | ---: | ---: | --- | ---: | ---: |",
        ]
    )
    for row in report["refinement_runs"]:
        lines.append(
            f"| `{row['source']}` | {row['round_count']} | {row['removed_total']} | "
            f"{row['min_clique_size']}..{row['max_clique_size']} | "
            f"{row['final_clique_size']} | {row['total_checked_negative_edges']} |"
        )
    lines.extend(
        [
            "",
            "## Pair analyses",
            "",
            "| source | pairs | negative | near < 0.02 | min margin |",
            "| --- | ---: | ---: | ---: | ---: |",
        ]
    )
    for row in report["pair_analyses"]:
        min_margin = row["min_margin"]
        if isinstance(min_margin, float) and math.isfinite(min_margin):
            min_text = f"{min_margin:.9g}"
        else:
            min_text = str(min_margin)
        lines.append(
            f"| `{row['source']}` | {row['pair_count']} | "
            f"{row['reported_negative_count']} | {row['reported_near_count']} | "
            f"{min_text} |"
        )
    lines.extend(["", "## Conclusion", "", report["conclusion"], ""])
    path.write_text("\n".join(lines))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "paths",
        nargs="*",
        type=Path,
        help="oriented-center JSON artifacts; defaults to build/search/oriented-center*.json",
    )
    parser.add_argument("--target", type=int, default=17)
    parser.add_argument("--json-out", type=Path, required=True)
    parser.add_argument("--md-out", type=Path, default=None)
    args = parser.parse_args()

    paths = args.paths or sorted(Path("build/search").glob("oriented-center*.json"))
    base_runs = []
    pair_analyses = []
    refinement_runs = []
    unknown = []
    for path in paths:
        payload = load_json(path)
        kind = classify(path, payload)
        if kind == "base":
            base_runs.append(summarize_base(path, payload))
        elif kind == "pair_analysis":
            pair_analyses.append(summarize_pair_analysis(path, payload))
        elif kind == "refinement":
            refinement_runs.append(summarize_refinement(path, payload))
        else:
            unknown.append(str(path))

    surviving = [
        row
        for row in base_runs
        if row.get("clique_size") is not None and int(row["clique_size"]) >= args.target
    ] + [
        row
        for row in refinement_runs
        if row.get("final_clique_size") is not None and int(row["final_clique_size"]) >= args.target
    ]
    if surviving:
        best_refined = min(
            (
                int(row["min_clique_size"])
                for row in refinement_runs
                if row.get("min_clique_size") is not None
            ),
            default=None,
        )
        conclusion = (
            f"The current oriented-center relaxation does not obstruct {args.target}: "
            f"survivor cliques remain.  The best refined clique size seen is "
            f"{best_refined}, still above the target."
        )
    else:
        conclusion = (
            f"No summarized oriented-center artifact contains a survivor "
            f"{args.target}-clique.  This would need interval-certified edge "
            f"pruning before becoming a proof."
        )

    report = {
        "target": args.target,
        "base_runs": sorted(base_runs, key=lambda row: (row.get("step") or 0, row.get("angle_bins") or 0)),
        "refinement_runs": sorted(refinement_runs, key=lambda row: str(row["source"])),
        "pair_analyses": sorted(pair_analyses, key=lambda row: str(row["source"])),
        "unknown": unknown,
        "conclusion": conclusion,
    }
    args.json_out.parent.mkdir(parents=True, exist_ok=True)
    args.json_out.write_text(json.dumps(report, indent=2) + "\n")
    if args.md_out is not None:
        args.md_out.parent.mkdir(parents=True, exist_ok=True)
        write_markdown(report, args.md_out)
    print(
        f"wrote {args.json_out} base={len(base_runs)} refinements={len(refinement_runs)} "
        f"pair_analyses={len(pair_analyses)}",
        flush=True,
    )


if __name__ == "__main__":
    main()
