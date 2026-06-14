#!/usr/bin/env python3
"""Summarize a sampled S17 weighted-cell obstruction artifact.

The role-cut workflow produces large JSON files whose final MILP result may
beat the weighted point total, but the proof obligations are spread across
several families of sampled cuts.  This report extracts the numerical crossing
and ranks the fragile sampled obligations that would need interval-certified
replacements.
"""

from __future__ import annotations

import argparse
import json
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any


def cut_kind(cut: dict[str, Any]) -> str:
    return str(cut.get("kind", "unknown"))


def upper_bound(cut: dict[str, Any]) -> float | None:
    for key in ("extension_clique_range", "extension_clique_bound_range"):
        if key in cut:
            return float(cut[key][1])
    if "max_extension_clique_size" in cut:
        return float(cut["max_extension_clique_size"])
    return None


def capacity_record(position: int, cut: dict[str, Any]) -> dict[str, Any] | None:
    bound = upper_bound(cut)
    needed = cut.get("needed_extension_count")
    if bound is None or needed is None:
        return None
    return {
        "position": position,
        "kind": cut_kind(cut),
        "size": len(cut.get("indices", [])),
        "rhs": cut.get("rhs"),
        "support": cut.get("support"),
        "needed_extension_count": int(needed),
        "extension_upper_bound": bound,
        "slack": float(needed) - bound,
        "compatible_pool_count_range": cut.get("compatible_pool_count_range"),
        "indices": cut.get("indices", []),
        "roles": cut.get("roles"),
        "source": cut.get("source"),
    }


def local_record(position: int, cut: dict[str, Any]) -> dict[str, Any] | None:
    if "min_margin_range" in cut:
        closest = float(cut["min_margin_range"][1])
        worst = float(cut["min_margin_range"][0])
        support = cut.get("support")
        examples = cut.get("core_indices", [])
    elif "min_margin" in cut:
        closest = float(cut["min_margin"])
        worst = closest
        support = cut.get("support")
        examples = [cut.get("indices", [])]
    else:
        return None
    return {
        "position": position,
        "kind": cut_kind(cut),
        "size": len(cut.get("indices", [])),
        "rhs": cut.get("rhs"),
        "support": support,
        "closest_margin": closest,
        "worst_margin": worst,
        "indices": cut.get("indices", []),
        "roles": cut.get("roles"),
        "core_examples": examples[:8],
        "source": cut.get("source"),
    }


def pair_key(left: int, right: int) -> tuple[int, int]:
    return (left, right) if left < right else (right, left)


def edge_redundancy(
    position: int,
    cut: dict[str, Any],
    incompatibility_pairs: set[tuple[int, int]],
) -> dict[str, Any] | None:
    indices = [int(index) for index in cut.get("indices", [])]
    rhs = cut.get("rhs")
    if rhs is None or float(rhs) < len(indices) - 1:
        return None
    for left_pos, left in enumerate(indices):
        for right in indices[left_pos + 1 :]:
            edge = pair_key(left, right)
            if edge in incompatibility_pairs:
                return {
                    "position": position,
                    "kind": cut_kind(cut),
                    "size": len(indices),
                    "rhs": rhs,
                    "indices": indices,
                    "implying_edge": list(edge),
                }
    return None


def final_milp(payload: dict[str, Any]) -> dict[str, Any]:
    section = payload.get("milp_skeleton_cutting", {})
    iterations = section.get("iterations", [])
    if not iterations:
        return {}
    row = iterations[-1]
    milp = row.get("milp", {})
    return {
        "status": section.get("status"),
        "objective": milp.get("objective"),
        "total_weight": section.get("total_weight"),
        "gap_to_total_weight": milp.get("gap_to_total_weight"),
        "beats_total_weight": milp.get("beats_total_weight"),
        "outside_mass": milp.get("outside_mass"),
        "cell_mass": milp.get("cell_mass"),
        "selected_indices": [entry["cell_index"] for entry in milp.get("selected", [])],
    }


def summarize(path: Path, top: int) -> dict[str, Any]:
    payload = json.loads(path.read_text())
    cuts = payload.get("joint_incompatibility_cuts", [])
    incompatibility_pairs = {
        pair_key(int(left), int(right))
        for left, right in payload.get("incompatibility_pairs", [])
    }
    kind_counts = Counter(cut_kind(cut) for cut in cuts)
    size_by_kind: dict[str, list[int]] = defaultdict(list)
    support_by_kind: dict[str, list[int]] = defaultdict(list)
    capacity = []
    local = []
    redundant_by_edge = []
    for position, cut in enumerate(cuts):
        kind = cut_kind(cut)
        size_by_kind[kind].append(len(cut.get("indices", [])))
        if cut.get("support") is not None:
            support_by_kind[kind].append(int(cut["support"]))
        cap = capacity_record(position, cut)
        if cap is not None:
            capacity.append(cap)
        loc = local_record(position, cut)
        if loc is not None:
            local.append(loc)
        redundant = edge_redundancy(position, cut, incompatibility_pairs)
        if redundant is not None:
            redundant_by_edge.append(redundant)

    capacity.sort(
        key=lambda row: (
            row["slack"],
            row["support"] if row["support"] is not None else -1,
            row["size"],
            row["position"],
        )
    )
    local.sort(
        key=lambda row: (
            -row["closest_margin"],
            row["support"] if row["support"] is not None else -1,
            row["size"],
            row["position"],
        )
    )

    by_kind = {}
    for kind, count in sorted(kind_counts.items()):
        sizes = size_by_kind[kind]
        supports = support_by_kind[kind]
        by_kind[kind] = {
            "count": count,
            "min_size": min(sizes),
            "max_size": max(sizes),
            "min_support": min(supports) if supports else None,
            "max_support": max(supports) if supports else None,
        }

    section = payload.get("milp_skeleton_cutting", {})
    return {
        "artifact": str(path),
        "cell_count": len(payload.get("cells", [])),
        "incompatibility_pair_count": len(payload.get("incompatibility_pairs", [])),
        "family_cut_count": section.get("initial_family_cut_count"),
        "joint_cut_count": len(cuts),
        "milp": final_milp(payload),
        "by_kind": by_kind,
        "edge_redundant_joint_cut_count": len(redundant_by_edge),
        "edge_redundant_by_kind": dict(
            Counter(row["kind"] for row in redundant_by_edge)
        ),
        "edge_redundant_joint_cuts": redundant_by_edge[:top],
        "top_capacity_obligations": capacity[:top],
        "top_local_obligations": local[:top],
    }


def compact_indices(indices: list[int], limit: int = 16) -> str:
    if len(indices) <= limit:
        return str(indices)
    head = ", ".join(str(index) for index in indices[:limit])
    return f"[{head}, ...] ({len(indices)} indices)"


def write_markdown(summary: dict[str, Any], path: Path) -> None:
    milp = summary["milp"]
    lines = [
        "# S17 weighted-cell sampled obstruction report",
        "",
        f"- Artifact: `{summary['artifact']}`",
        f"- Cells: `{summary['cell_count']}`",
        f"- Incompatibility pairs: `{summary['incompatibility_pair_count']}`",
        f"- Family cuts: `{summary['family_cut_count']}`",
        f"- Joint cuts: `{summary['joint_cut_count']}`",
        f"- Edge-redundant joint cuts: `{summary['edge_redundant_joint_cut_count']}`",
        f"- MILP status: `{milp.get('status')}`",
        f"- Objective: `{milp.get('objective')}`",
        f"- Total weight: `{milp.get('total_weight')}`",
        f"- Gap: `{milp.get('gap_to_total_weight')}`",
        f"- Selected cells: `{milp.get('selected_indices')}`",
        "",
        "## Cut Families",
        "",
        "| kind | count | size range | support range |",
        "| --- | ---: | ---: | ---: |",
    ]
    for kind, row in summary["by_kind"].items():
        support = (
            "-"
            if row["min_support"] is None
            else f"{row['min_support']}..{row['max_support']}"
        )
        lines.append(
            f"| `{kind}` | {row['count']} | {row['min_size']}..{row['max_size']} | {support} |"
        )
    lines.extend(["", "## Edge-Redundant Joint Cuts", ""])
    for row in summary["edge_redundant_joint_cuts"]:
        lines.append(
            "- "
            f"`{row['kind']}` pos `{row['position']}`: "
            f"edge `{row['implying_edge']}` implies indices "
            f"{compact_indices(row['indices'])}"
        )
    lines.extend(["", "## Fragile Capacity Obligations", ""])
    for row in summary["top_capacity_obligations"]:
        lines.append(
            "- "
            f"`{row['kind']}` pos `{row['position']}`: "
            f"needed `{row['needed_extension_count']}`, "
            f"upper `{row['extension_upper_bound']}`, slack `{row['slack']}`, "
            f"support `{row['support']}`, indices {compact_indices(row['indices'])}"
        )
    lines.extend(["", "## Fragile Local-Core Obligations", ""])
    for row in summary["top_local_obligations"]:
        lines.append(
            "- "
            f"`{row['kind']}` pos `{row['position']}`: "
            f"closest margin `{row['closest_margin']}`, "
            f"support `{row['support']}`, indices {compact_indices(row['indices'])}"
        )
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("\n".join(lines) + "\n")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifact", type=Path)
    parser.add_argument("--top", type=int, default=12)
    parser.add_argument("--json-out", type=Path, required=True)
    parser.add_argument("--md-out", type=Path)
    args = parser.parse_args()

    summary = summarize(args.artifact, args.top)
    args.json_out.parent.mkdir(parents=True, exist_ok=True)
    args.json_out.write_text(json.dumps(summary, indent=2) + "\n")
    if args.md_out is not None:
        write_markdown(summary, args.md_out)
    milp = summary["milp"]
    print(
        f"wrote {args.json_out} status={milp.get('status')} "
        f"gap={milp.get('gap_to_total_weight')} joint_cuts={summary['joint_cut_count']}",
        flush=True,
    )


if __name__ == "__main__":
    main()
