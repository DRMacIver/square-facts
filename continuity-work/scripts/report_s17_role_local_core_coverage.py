#!/usr/bin/env python3
"""Audit exact-triple coverage for S17 sampled role-local core cuts.

``sampled_role_local_infeasible_core`` cuts are role-level cuts: their stored
``core_indices`` are sampled examples, while the cut itself applies to the
expanded union of the role clusters.  This diagnostic follows each final cut
back to the artifact whose ``role_core_cut_mining`` section defined the roles,
enumerates triples with one cell from each role, and reports how many are
already explained by exact certified small cores or pair incompatibilities.
"""

from __future__ import annotations

import argparse
import itertools
import json
from pathlib import Path
from typing import Any


def pair_key(left: int, right: int) -> tuple[int, int]:
    return (left, right) if left < right else (right, left)


def source_paths(source: Any) -> list[Path]:
    if source is None:
        return []
    if isinstance(source, list):
        return [Path(path) for path in source]
    return [Path(str(source))]


def certified_cores(paths: list[Path]) -> set[tuple[int, ...]]:
    result = set()
    for path in paths:
        payload = json.loads(path.read_text())
        for row in payload.get("rows", []):
            interval = row.get("interval_subdivision_certificate")
            if interval is not None and not interval.get("certified"):
                continue
            result.add(tuple(sorted(int(index) for index in row.get("indices", []))))
    return result


def role_clusters(payload: dict[str, Any]) -> list[list[int]]:
    mining = payload.get("role_core_cut_mining", {})
    return [
        [int(index) for index in role["indices"]]
        for role in sorted(mining.get("roles", []), key=lambda row: int(row["role"]))
    ]


def find_definition(
    cut: dict[str, Any],
    definition_payloads: list[tuple[Path, dict[str, Any]]],
) -> tuple[Path | None, dict[str, Any] | None]:
    roles = cut.get("roles")
    indices = cut.get("indices")
    for path, payload in definition_payloads:
        for mined in payload.get("role_core_cut_mining", {}).get("new_cuts", []):
            if mined.get("roles") == roles and mined.get("indices") == indices:
                return path, payload
    return None, None


def triple_has_pair_edge(
    triple: tuple[int, int, int],
    incompatibility_pairs: set[tuple[int, int]],
) -> bool:
    return any(
        pair_key(left, right) in incompatibility_pairs
        for left, right in itertools.combinations(triple, 2)
    )


def audit_cut(
    position: int,
    cut: dict[str, Any],
    definition_payloads: list[tuple[Path, dict[str, Any]]],
    certified: set[tuple[int, ...]],
    incompatibility_pairs: set[tuple[int, int]],
    keep_examples: int,
) -> dict[str, Any]:
    definition_path, definition_payload = find_definition(cut, definition_payloads)
    if definition_payload is None:
        return {
            "position": position,
            "roles": cut.get("roles", []),
            "indices": cut.get("indices", []),
            "definition_found": False,
        }
    clusters = role_clusters(definition_payload)
    roles = [int(role) for role in cut.get("roles", [])]
    role_indices = [clusters[role] for role in roles]
    total = 0
    certified_count = 0
    pair_count = 0
    sampled_count = 0
    uncovered = []
    sampled = {
        tuple(sorted(int(index) for index in core))
        for core in cut.get("core_indices", [])
    }
    for triple in itertools.product(*role_indices):
        key = tuple(sorted(int(index) for index in triple))
        if len(set(key)) < len(key):
            continue
        total += 1
        has_pair = triple_has_pair_edge(key, incompatibility_pairs)
        is_certified = key in certified
        is_sampled = key in sampled
        if has_pair:
            pair_count += 1
        if is_certified:
            certified_count += 1
        if is_sampled:
            sampled_count += 1
        if not has_pair and not is_certified and len(uncovered) < keep_examples:
            uncovered.append(list(key))
    covered = 0
    for triple in itertools.product(*role_indices):
        key = tuple(sorted(int(index) for index in triple))
        if len(set(key)) < len(key):
            continue
        if key in certified or triple_has_pair_edge(key, incompatibility_pairs):
            covered += 1
    return {
        "position": position,
        "roles": roles,
        "indices": cut.get("indices", []),
        "definition_found": True,
        "definition_artifact": str(definition_path),
        "role_sizes": [len(indices) for indices in role_indices],
        "triple_count": total,
        "sampled_core_count": sampled_count,
        "certified_exact_core_count": certified_count,
        "pair_edge_covered_count": pair_count,
        "certified_or_pair_covered_count": covered,
        "uncovered_count": total - covered,
        "uncovered_examples": uncovered,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compatibility", type=Path)
    parser.add_argument(
        "--definition-artifact",
        action="append",
        type=Path,
        default=[],
        help="Artifact with role_core_cut_mining.new_cuts and role definitions.",
    )
    parser.add_argument(
        "--certified-cores",
        action="append",
        type=Path,
        default=[],
        help="Signed-axis audit artifact containing interval-certified exact cores.",
    )
    parser.add_argument("--keep-examples", type=int, default=12)
    parser.add_argument(
        "--core-list-out",
        type=Path,
        default=None,
        help="Optional text file of uncovered triples, semicolon-separated for --cores.",
    )
    parser.add_argument(
        "--max-core-list",
        type=int,
        default=200,
        help="Maximum uncovered triples written to --core-list-out.",
    )
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    payload = json.loads(args.compatibility.read_text())
    definition_payloads = [(args.compatibility, payload)]
    for path in args.definition_artifact:
        definition_payloads.append((path, json.loads(path.read_text())))
    certified = certified_cores(args.certified_cores)
    incompatibility_pairs = {
        pair_key(int(left), int(right))
        for left, right in payload.get("incompatibility_pairs", [])
    }
    rows = [
        audit_cut(
            position,
            cut,
            definition_payloads,
            certified,
            incompatibility_pairs,
            args.keep_examples,
        )
        for position, cut in enumerate(payload.get("joint_incompatibility_cuts", []))
        if cut.get("kind") == "sampled_role_local_infeasible_core"
    ]
    total_triples = sum(row.get("triple_count", 0) for row in rows)
    total_covered = sum(row.get("certified_or_pair_covered_count", 0) for row in rows)
    uncovered_for_core_list = []
    for row in sorted(rows, key=lambda item: item.get("uncovered_count", 0)):
        for triple in row.get("uncovered_examples", []):
            uncovered_for_core_list.append(triple)
            if len(uncovered_for_core_list) >= args.max_core_list:
                break
        if len(uncovered_for_core_list) >= args.max_core_list:
            break
    if args.core_list_out is not None:
        args.core_list_out.parent.mkdir(parents=True, exist_ok=True)
        args.core_list_out.write_text(
            ";".join(",".join(str(index) for index in triple) for triple in uncovered_for_core_list)
            + "\n"
        )
    result = {
        "compatibility": str(args.compatibility),
        "definition_artifacts": [str(path) for path in args.definition_artifact],
        "certified_cores": [str(path) for path in args.certified_cores],
        "cut_count": len(rows),
        "definition_found_count": sum(row.get("definition_found", False) for row in rows),
        "total_role_triples": total_triples,
        "total_certified_or_pair_covered": total_covered,
        "total_uncovered": total_triples - total_covered,
        "core_list_out": None if args.core_list_out is None else str(args.core_list_out),
        "core_list_count": len(uncovered_for_core_list),
        "rows": rows,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(result, indent=2) + "\n")
    print(
        f"wrote {args.out} cuts={len(rows)} triples={total_triples} "
        f"covered={total_covered} uncovered={total_triples - total_covered}",
        flush=True,
    )


if __name__ == "__main__":
    main()
