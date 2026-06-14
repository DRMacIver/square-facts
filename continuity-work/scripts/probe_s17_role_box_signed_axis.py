#!/usr/bin/env python3
"""Probe role-box signed-axis certificates for S17 role-local cuts.

The exact-triple coverage audit shows that enumerating one triple at a time is
not the right proof object for ``sampled_role_local_infeasible_core`` cuts.  This
diagnostic tests a stronger uniform candidate: take a sampled exact core, keep
its signed-contact chart, but replace each sampled cell by one coarse box that
contains the entire corresponding role cluster.  If such a certificate stays
negative, it explains the whole role product at once.

This is an exploratory floating-point probe.  It writes only under the chosen
output path, normally in ``build/``.
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
from pathlib import Path
from typing import Any

from audit_s17_core_signed_axis_lp import (
    active_contacts,
    angle_corner_audit,
    interval_subdivision_certificate_check,
    sampled_reweighted_angle_box_certificate,
    solve_signed_center_lp,
)
from cut_s17_cell_skeleton_lp import check_skeleton
from report_s17_role_local_core_coverage import find_definition, role_clusters


ANGLE_PERIOD = 0.5 * math.pi


def parse_positions(text: str) -> set[int]:
    return {int(part) for part in text.split(",") if part.strip()}


def shifted_interval_near(
    theta: float,
    radius: float,
    anchor: float,
) -> tuple[float, float]:
    shifted = theta + round((anchor - theta) / ANGLE_PERIOD) * ANGLE_PERIOD
    return shifted - radius, shifted + radius


def role_box_cell(
    cells: list[dict[str, Any]],
    sample_index: int,
    role_indices: list[int],
) -> dict[str, Any]:
    x_low = min(
        float(cells[index]["x"]) - float(cells[index]["xy_radius"])
        for index in role_indices
    )
    x_high = max(
        float(cells[index]["x"]) + float(cells[index]["xy_radius"])
        for index in role_indices
    )
    y_low = min(
        float(cells[index]["y"]) - float(cells[index]["xy_radius"])
        for index in role_indices
    )
    y_high = max(
        float(cells[index]["y"]) + float(cells[index]["xy_radius"])
        for index in role_indices
    )

    anchor = float(cells[sample_index]["theta"])
    theta_intervals = [
        shifted_interval_near(
            float(cells[index]["theta"]),
            float(cells[index]["theta_radius"]),
            anchor,
        )
        for index in role_indices
    ]
    theta_low = min(interval[0] for interval in theta_intervals)
    theta_high = max(interval[1] for interval in theta_intervals)

    return {
        **cells[sample_index],
        "x": 0.5 * (x_low + x_high),
        "y": 0.5 * (y_low + y_high),
        "theta": 0.5 * (theta_low + theta_high),
        "xy_radius": max(0.5 * (x_high - x_low), 0.5 * (y_high - y_low)),
        "theta_radius": 0.5 * (theta_high - theta_low),
        "role_box_sample_index": sample_index,
        "role_box_size": len(role_indices),
        "role_box_x_range": [x_low, x_high],
        "role_box_y_range": [y_low, y_high],
        "role_box_theta_range": [theta_low, theta_high],
    }


def role_box_cells_for_core(
    cells: list[dict[str, Any]],
    role_index_lists: list[list[int]],
    core: list[int],
) -> list[dict[str, Any]]:
    role_cells = list(cells)
    for sample_index, role_indices in zip(core, role_index_lists):
        role_cells[sample_index] = role_box_cell(cells, sample_index, role_indices)
    return role_cells


def cluster_ranges(
    cells: list[dict[str, Any]],
    indices: list[int],
) -> dict[str, tuple[float, float]]:
    x_values = [float(cells[index]["x"]) for index in indices]
    y_values = [float(cells[index]["y"]) for index in indices]
    anchor = float(cells[indices[0]]["theta"])
    theta_values = [
        float(cells[index]["theta"])
        + round((anchor - float(cells[index]["theta"])) / ANGLE_PERIOD) * ANGLE_PERIOD
        for index in indices
    ]
    return {
        "x": (min(x_values), max(x_values)),
        "y": (min(y_values), max(y_values)),
        "theta": (min(theta_values), max(theta_values)),
    }


def split_cluster(
    cells: list[dict[str, Any]],
    indices: list[int],
) -> tuple[list[int], list[int]]:
    if len(indices) <= 1:
        return indices, []
    ranges = cluster_ranges(cells, indices)
    axis = max(ranges, key=lambda key: ranges[key][1] - ranges[key][0])
    anchor = float(cells[indices[0]]["theta"])

    def key(index: int) -> float:
        if axis in {"x", "y"}:
            return float(cells[index][axis])
        theta = float(cells[index]["theta"])
        return theta + round((anchor - theta) / ANGLE_PERIOD) * ANGLE_PERIOD

    ordered = sorted(indices, key=key)
    midpoint = len(ordered) // 2
    return ordered[:midpoint], ordered[midpoint:]


def partition_cluster(
    cells: list[dict[str, Any]],
    indices: list[int],
    target_count: int,
) -> list[list[int]]:
    clusters = [list(indices)]
    while len(clusters) < target_count:
        split_index = max(
            range(len(clusters)),
            key=lambda index: (
                len(clusters[index]) > 1,
                max(
                    high - low
                    for low, high in cluster_ranges(cells, clusters[index]).values()
                )
                if len(clusters[index]) > 1
                else -1.0,
            ),
        )
        left, right = split_cluster(cells, clusters[split_index])
        if not right:
            break
        clusters[split_index : split_index + 1] = [left, right]
    return clusters


def representative_index(cells: list[dict[str, Any]], indices: list[int]) -> int:
    ranges = cluster_ranges(cells, indices)
    midpoint = {key: 0.5 * (low + high) for key, (low, high) in ranges.items()}
    anchor = float(cells[indices[0]]["theta"])

    def score(index: int) -> float:
        theta = float(cells[index]["theta"])
        shifted_theta = theta + round((anchor - theta) / ANGLE_PERIOD) * ANGLE_PERIOD
        return (
            (float(cells[index]["x"]) - midpoint["x"]) ** 2
            + (float(cells[index]["y"]) - midpoint["y"]) ** 2
            + (shifted_theta - midpoint["theta"]) ** 2
        )

    return min(indices, key=score)


def certificate_for_role_box(
    cells: list[dict[str, Any]],
    role_index_lists: list[list[int]],
    core: list[int],
    starts: int,
    seed: int,
    margin_threshold: float,
    reweight_angle_samples: int,
    reweight_angle_opt_starts: int,
    interval_depth: int,
) -> dict[str, Any]:
    exact = check_skeleton(cells, core, starts=starts, seed=seed)
    contacts = active_contacts(exact["solution"], core, margin_threshold=margin_threshold)
    role_cells = role_box_cells_for_core(cells, role_index_lists, core)
    role_boxes = [role_cells[index] for index in core]
    if not contacts:
        return {
            "core": core,
            "exact_local_min_margin": exact["min_margin"],
            "exact_negative_pair_count": exact["negative_pair_count"],
            "active_contact_count": 0,
            "role_boxes": role_boxes,
            "signed_center_lp": {
                "success": False,
                "reason": "no active contacts in representative exact core",
            },
            "angle_corner_audit": {
                "success": False,
                "reason": "no active contacts in representative exact core",
            },
            "reweighted_angle_box_certificate": None,
            "interval_subdivision_certificate": None,
        }
    center_lp = solve_signed_center_lp(role_cells, core, contacts)
    try:
        corner_audit = angle_corner_audit(role_cells, core, contacts)
    except AttributeError as error:
        corner_audit = {
            "success": False,
            "reason": f"angle corner audit unavailable: {error}",
        }
    reweighted = None
    if reweight_angle_samples >= 0:
        reweighted = sampled_reweighted_angle_box_certificate(
            role_cells,
            core,
            contacts,
            random_samples=reweight_angle_samples,
            seed=seed + 130363,
            verify_starts=reweight_angle_opt_starts,
        )
    interval = None
    if interval_depth >= 0:
        interval_certificate = (
            {"success": True, "contacts": reweighted["contacts"]}
            if reweighted and reweighted.get("success")
            else center_lp.get("weighted_contact_certificate", {})
        )
        interval = interval_subdivision_certificate_check(
            role_cells,
            core,
            interval_certificate,
            max_depth=interval_depth,
        )
    return {
        "core": core,
        "exact_local_min_margin": exact["min_margin"],
        "exact_negative_pair_count": exact["negative_pair_count"],
        "active_contact_count": len(contacts),
        "role_boxes": role_boxes,
        "signed_center_lp": center_lp,
        "angle_corner_audit": corner_audit,
        "reweighted_angle_box_certificate": reweighted,
        "interval_subdivision_certificate": interval,
    }


def summarize_attempts(attempts: list[dict[str, Any]]) -> dict[str, Any]:
    center_margins = [
        float(row["signed_center_lp"]["max_min_signed_margin"])
        for row in attempts
        if row["signed_center_lp"].get("success")
    ]
    corner_margins = [
        float(row["angle_corner_audit"]["max_max_min_signed_margin"])
        for row in attempts
        if row["angle_corner_audit"].get("max_max_min_signed_margin") is not None
    ]
    reweighted_bounds = [
        float(
            row["reweighted_angle_box_certificate"]["continuous_optimization"][
                "best_upper_bound"
            ]
        )
        for row in attempts
        if (row.get("reweighted_angle_box_certificate") or {}).get("success")
        and row["reweighted_angle_box_certificate"]
        .get("continuous_optimization", {})
        .get("success")
    ]
    interval_bounds = [
        float(row["interval_subdivision_certificate"]["max_terminal_upper_bound"])
        for row in attempts
        if (row.get("interval_subdivision_certificate") or {}).get(
            "max_terminal_upper_bound"
        )
        is not None
    ]
    return {
        "attempt_count": len(attempts),
        "center_infeasible_count": sum(value < 0.0 for value in center_margins),
        "center_margin_range": (
            [min(center_margins), max(center_margins)] if center_margins else None
        ),
        "angle_corner_all_infeasible_count": sum(
            row["angle_corner_audit"].get("all_corners_center_infeasible", False)
            for row in attempts
        ),
        "angle_corner_max_margin_range": (
            [min(corner_margins), max(corner_margins)] if corner_margins else None
        ),
        "reweighted_negative_count": sum(value < 0.0 for value in reweighted_bounds),
        "reweighted_upper_bound_range": (
            [min(reweighted_bounds), max(reweighted_bounds)]
            if reweighted_bounds
            else None
        ),
        "interval_certified_count": sum(
            (row.get("interval_subdivision_certificate") or {}).get("certified", False)
            for row in attempts
        ),
        "interval_upper_bound_range": (
            [min(interval_bounds), max(interval_bounds)] if interval_bounds else None
        ),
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
        "--positions",
        default="",
        help="Comma-separated final joint-cut positions to probe; empty probes all role-local cuts.",
    )
    parser.add_argument("--sample-limit", type=int, default=4)
    parser.add_argument(
        "--subclusters-per-role",
        type=int,
        default=1,
        help=(
            "If greater than one, geometrically bisect each role into this many "
            "subclusters and probe every subrole product using representative cores."
        ),
    )
    parser.add_argument(
        "--product-limit",
        type=int,
        default=0,
        help="Maximum subrole products to test per cut; zero means no limit.",
    )
    parser.add_argument("--starts", type=int, default=20)
    parser.add_argument("--seed", type=int, default=4242)
    parser.add_argument("--margin-threshold", type=float, default=0.02)
    parser.add_argument("--reweight-angle-samples", type=int, default=8)
    parser.add_argument("--reweight-angle-opt-starts", type=int, default=8)
    parser.add_argument("--interval-depth", type=int, default=-1)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    payload = json.loads(args.compatibility.read_text())
    cells = payload["cells"]
    definition_payloads = [(args.compatibility, payload)]
    for path in args.definition_artifact:
        definition_payloads.append((path, json.loads(path.read_text())))

    selected_positions = parse_positions(args.positions)
    rows = []
    for position, cut in enumerate(payload.get("joint_incompatibility_cuts", [])):
        if cut.get("kind") != "sampled_role_local_infeasible_core":
            continue
        if selected_positions and position not in selected_positions:
            continue
        definition_path, definition_payload = find_definition(cut, definition_payloads)
        if definition_payload is None:
            rows.append(
                {
                    "position": position,
                    "roles": cut.get("roles", []),
                    "definition_found": False,
                    "attempts": [],
                    "summary": summarize_attempts([]),
                }
            )
            continue
        clusters = role_clusters(definition_payload)
        roles = [int(role) for role in cut.get("roles", [])]
        role_index_lists = [clusters[role] for role in roles]
        attempts = []
        subcluster_sizes = None
        if args.subclusters_per_role > 1:
            partitioned_roles = [
                partition_cluster(cells, indices, args.subclusters_per_role)
                for indices in role_index_lists
            ]
            subcluster_sizes = [
                [len(indices) for indices in role] for role in partitioned_roles
            ]
            product_iterator = itertools.product(*partitioned_roles)
            for product_offset, product in enumerate(product_iterator):
                if args.product_limit > 0 and product_offset >= args.product_limit:
                    break
                product_role_indices = [list(indices) for indices in product]
                core = [
                    representative_index(cells, indices)
                    for indices in product_role_indices
                ]
                attempts.append(
                    certificate_for_role_box(
                        cells,
                        product_role_indices,
                        core,
                        starts=args.starts,
                        seed=args.seed + 1009 * position + 9176 * product_offset,
                        margin_threshold=args.margin_threshold,
                        reweight_angle_samples=args.reweight_angle_samples,
                        reweight_angle_opt_starts=args.reweight_angle_opt_starts,
                        interval_depth=args.interval_depth,
                    )
                )
        else:
            for sample_offset, raw_core in enumerate(
                cut.get("core_indices", [])[: args.sample_limit]
            ):
                core = [int(index) for index in raw_core]
                attempts.append(
                    certificate_for_role_box(
                        cells,
                        role_index_lists,
                        core,
                        starts=args.starts,
                        seed=args.seed + 1009 * position + 9176 * sample_offset,
                        margin_threshold=args.margin_threshold,
                        reweight_angle_samples=args.reweight_angle_samples,
                        reweight_angle_opt_starts=args.reweight_angle_opt_starts,
                        interval_depth=args.interval_depth,
                    )
                )
        rows.append(
            {
                "position": position,
                "roles": roles,
                "indices": cut.get("indices", []),
                "definition_found": True,
                "definition_artifact": str(definition_path),
                "role_sizes": [len(clusters[role]) for role in roles],
                "subclusters_per_role": args.subclusters_per_role,
                "subcluster_sizes": subcluster_sizes,
                "sampled_core_count": len(cut.get("core_indices", [])),
                "attempts": attempts,
                "summary": summarize_attempts(attempts),
            }
        )

    result = {
        "compatibility": str(args.compatibility),
        "definition_artifacts": [str(path) for path in args.definition_artifact],
        "positions": sorted(selected_positions),
        "sample_limit": args.sample_limit,
        "subclusters_per_role": args.subclusters_per_role,
        "product_limit": args.product_limit,
        "starts": args.starts,
        "seed": args.seed,
        "margin_threshold": args.margin_threshold,
        "reweight_angle_samples": args.reweight_angle_samples,
        "reweight_angle_opt_starts": args.reweight_angle_opt_starts,
        "interval_depth": args.interval_depth,
        "row_count": len(rows),
        "uniform_center_success_count": sum(
            row["summary"]["center_infeasible_count"] > 0 for row in rows
        ),
        "uniform_reweighted_success_count": sum(
            row["summary"]["reweighted_negative_count"] > 0 for row in rows
        ),
        "uniform_interval_success_count": sum(
            row["summary"]["interval_certified_count"] > 0 for row in rows
        ),
        "rows": rows,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(result, indent=2) + "\n")
    print(
        f"wrote {args.out} rows={len(rows)} "
        f"center_success={result['uniform_center_success_count']} "
        f"reweighted_success={result['uniform_reweighted_success_count']} "
        f"interval_success={result['uniform_interval_success_count']}",
        flush=True,
    )


if __name__ == "__main__":
    main()
