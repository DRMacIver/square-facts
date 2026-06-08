#!/usr/bin/env python3
"""Summarize empirical jump resolution status by evidence type.

``audit_jump_continuity_families.py`` intentionally records the strongest
source-specific evidence it knows for each jump.  For the continuity project we
also need a slightly different view: which apparent threshold jumps are already
explained by a continuous height envelope, which have sampled configuration
paths, and which still need deformation or obstruction work.

This script derives that worklist from existing continuity-work CSV outputs.
It does not search, certify, import bounds, or update atlas data.
"""

from __future__ import annotations

import argparse
import csv
from pathlib import Path


CONFIG_PATH_STATUSES = {
    "continuous-bridge",
    "coupled-residual-sampled-path-bridge",
    "height-relaxed-sampled-path-bridge",
}

ENDPOINT_ONLY_STATUSES = {
    "fixed-orientation-endpoint-fit",
    "residual-angle-endpoint-fit",
}


def read_csv_by_rank(path: Path) -> dict[int, dict[str, str]]:
    if not path.exists():
        return {}
    with path.open(newline="") as stream:
        return {int(raw["rank"]): raw for raw in csv.DictReader(stream)}


def read_all(path: Path) -> list[dict[str, str]]:
    with path.open(newline="") as stream:
        return list(csv.DictReader(stream))


def partial_open_notes(
    rank: int,
    partial_envelopes: dict[int, dict[str, str]],
    partial_probe: dict[int, dict[str, str]],
    partial_paths: dict[int, dict[str, str]],
) -> tuple[str, str, str]:
    envelope = partial_envelopes.get(rank)
    probe = partial_probe.get(rank)
    sampled_path = partial_paths.get(rank)
    if sampled_path is not None and sampled_path.get("status") == "sampled-configuration-path":
        return (
            "resolved-by-configuration-family",
            "sampled-configuration-path",
            (
                f"{sampled_path['note']}; worst sampled path margin "
                f"{sampled_path['worst_margin']} over {sampled_path['segments']} "
                f"segments"
            ),
        )
    threshold = "continuous-envelope"
    path = "not-found"
    if envelope is None:
        note = "partial-open branch crosses inside the interval; envelope CSV missing"
    else:
        note = (
            "left construction plus right branch gives continuous threshold envelope; "
            f"crossing offset {envelope['crossing_offset']}"
        )
    if probe is not None:
        note += (
            "; height-relaxed continuation did not cross left grid, "
            f"best width {probe['width']}"
        )
    return threshold, path, note


def boundary_stack_notes(
    rank: int,
    boundary_paths: dict[int, dict[str, str]],
) -> tuple[str, str, str] | None:
    sampled_path = boundary_paths.get(rank)
    if sampled_path is None or sampled_path.get("status") != "sampled-configuration-path":
        return None
    return (
        "resolved-by-configuration-family",
        "sampled-configuration-path",
        (
            f"{sampled_path['note']}; worst sampled path margin "
            f"{sampled_path['worst_margin']} over {sampled_path['segments']} "
            f"segments"
        ),
    )


def classify(
    raw: dict[str, str],
    partial_envelopes: dict[int, dict[str, str]],
    partial_probe_best: dict[int, dict[str, str]],
    partial_paths: dict[int, dict[str, str]],
    boundary_paths: dict[int, dict[str, str]],
) -> dict[str, str]:
    rank = int(raw["rank"])
    status = raw["status"]
    threshold_status = "unresolved"
    path_status = "unresolved"
    obstruction_status = "not-ruled-out"
    next_step = ""
    note = raw["note"]

    boundary_note = boundary_stack_notes(rank, boundary_paths)
    if boundary_note is not None:
        threshold_status, path_status, note = boundary_note
        obstruction_status = "not-needed"
        next_step = "upgrade numerical path evidence to proof if this case matters"
    elif status in CONFIG_PATH_STATUSES:
        threshold_status = "resolved-by-configuration-family"
        path_status = "sampled-configuration-path"
        obstruction_status = "not-needed"
        next_step = "upgrade numerical path evidence to proof if this case matters"
    elif status == "partial-open-bridge":
        threshold_status, path_status, partial_note = partial_open_notes(
            rank, partial_envelopes, partial_probe_best, partial_paths
        )
        if path_status == "sampled-configuration-path":
            obstruction_status = "not-needed"
            next_step = "upgrade numerical path evidence to proof if this case matters"
        else:
            obstruction_status = "not-ruled-out"
            next_step = "find a configuration path between left construction and right branch, or prove none for selected witnesses"
        note = partial_note
    elif status in ENDPOINT_ONLY_STATUSES:
        threshold_status = "endpoint-fit-only"
        path_status = "endpoint-found-path-not-found"
        obstruction_status = "not-ruled-out"
        if rank in {6, 16}:
            next_step = "replace chord interpolation by contact-following branch; final residual-center repair failed"
        elif rank in {4, 5}:
            next_step = "find additional intermediate chart; residual-angle waypoint LP fails at first waypoint"
        else:
            next_step = "find a sampled path from right witness to endpoint"
    elif status == "local-left-family":
        threshold_status = "local-only"
        path_status = "no-left-endpoint-fit-found"
        obstruction_status = "not-ruled-out"
        next_step = "rank 19: try a different boundary/residual parametrization or prove endpoint obstruction"
        note += "; angle splits and nearby residual-source swaps did not improve the relaxed endpoint obstruction"
    else:
        next_step = "classify this status"

    return {
        "rank": raw["rank"],
        "k": raw["k"],
        "source": raw["source"],
        "audit_status": status,
        "threshold_status": threshold_status,
        "configuration_path_status": path_status,
        "deformation_obstruction_status": obstruction_status,
        "method": raw["method"],
        "next_step": next_step,
        "note": note,
    }


def best_partial_probe(path: Path) -> dict[int, dict[str, str]]:
    result: dict[int, dict[str, str]] = {}
    if not path.exists():
        return result
    with path.open(newline="") as stream:
        for raw in csv.DictReader(stream):
            if raw["status"] != "tightened" or raw["width"] == "":
                continue
            rank = int(raw["rank"])
            current = result.get(rank)
            if current is None or float(raw["width"]) < float(current["width"]):
                result[rank] = raw
    return result


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--audit-csv",
        type=Path,
        default=Path("build/continuity-work/jump-continuity-audit.csv"),
    )
    parser.add_argument(
        "--partial-envelope-csv",
        type=Path,
        default=Path("build/continuity-work/partial-open-bridge-envelopes.csv"),
    )
    parser.add_argument(
        "--partial-probe-csv",
        type=Path,
        default=Path("build/continuity-work/height-relaxed-partial-open.csv"),
    )
    parser.add_argument(
        "--partial-path-csv",
        type=Path,
        default=Path("build/continuity-work/partial-open-sampled-configuration-paths.csv"),
    )
    parser.add_argument(
        "--boundary-path-csv",
        type=Path,
        default=Path("build/continuity-work/boundary-stack-sampled-configuration-paths.csv"),
    )
    parser.add_argument(
        "--output",
        type=Path,
        default=Path("build/continuity-work/jump-resolution-status.csv"),
    )
    return parser.parse_args()


def main() -> None:
    args = parse_args()
    partial_envelopes = read_csv_by_rank(args.partial_envelope_csv)
    partial_probe_best = best_partial_probe(args.partial_probe_csv)
    partial_paths = read_csv_by_rank(args.partial_path_csv)
    boundary_paths = read_csv_by_rank(args.boundary_path_csv)
    rows = [
        classify(
            raw,
            partial_envelopes,
            partial_probe_best,
            partial_paths,
            boundary_paths,
        )
        for raw in read_all(args.audit_csv)
    ]
    args.output.parent.mkdir(parents=True, exist_ok=True)
    fieldnames = [
        "rank",
        "k",
        "source",
        "audit_status",
        "threshold_status",
        "configuration_path_status",
        "deformation_obstruction_status",
        "method",
        "next_step",
        "note",
    ]
    with args.output.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=fieldnames, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)

    counts: dict[tuple[str, str], int] = {}
    for row in rows:
        key = (row["threshold_status"], row["configuration_path_status"])
        counts[key] = counts.get(key, 0) + 1
    summary = " ".join(
        f"{threshold}/{path}={count}"
        for (threshold, path), count in sorted(counts.items())
    )
    print(f"rows={len(rows)} {summary} output={args.output}")


if __name__ == "__main__":
    main()
