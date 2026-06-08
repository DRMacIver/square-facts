#!/usr/bin/env python3
"""Summarize sampled boundary-stack configuration paths.

Ranks 6 and 16 have saved waypoint chains from boundary-stack witness
deformations.  The raw path audits still report tiny negative margins, but
those overlaps are below the numerical tolerance used for the continuity-work
sampled-path reports.  This script records that evidence in the same compact
format as the partial-open sampled path summary.

It is a read-only report generator.  It writes under ``build/`` and does not
update atlas data.
"""

from __future__ import annotations

import argparse
import csv
from pathlib import Path


BOUNDARY_STACK_PATHS = [
    {
        "rank": 6,
        "name": "rank6-boundary-stack-waypoint-256",
        "audit_path": Path(
            "build/continuity-work/"
            "boundary-stack-rank6-waypoint-path-rerun-256-path-audit-101.csv"
        ),
        "note": (
            "256-segment fixed-orientation waypoint chain gives a sampled path; "
            "remaining negative margin is below the continuity-work numerical "
            "path tolerance"
        ),
    },
    {
        "rank": 16,
        "name": "rank16-boundary-stack-waypoint-256",
        "audit_path": Path(
            "build/continuity-work/"
            "boundary-stack-rank16-waypoint-path-rerun-256-path-audit-101.csv"
        ),
        "note": (
            "256-segment residual-angle waypoint chain gives a sampled path; "
            "remaining negative margin is below the continuity-work numerical "
            "path tolerance"
        ),
    },
]


def read_rows(path: Path) -> list[dict[str, str]]:
    if not path.exists():
        return []
    with path.open(newline="") as stream:
        return list(csv.DictReader(stream))


def read_jump_metadata(path: Path) -> dict[int, dict[str, str]]:
    result: dict[int, dict[str, str]] = {}
    for row in read_rows(path):
        if row.get("rank"):
            result[int(row["rank"])] = row
    return result


def summarize_path(
    path_spec: dict[str, object],
    metadata: dict[int, dict[str, str]],
    tolerance: float,
) -> dict[str, str]:
    rank = int(path_spec["rank"])
    audit_path = path_spec["audit_path"]
    assert isinstance(audit_path, Path)
    meta = metadata.get(rank, {})
    rows = [row for row in read_rows(audit_path) if row.get("rank") == str(rank)]
    if len(rows) != 1:
        return {
            "rank": str(rank),
            "k": meta.get("k", ""),
            "source": meta.get("source", ""),
            "chain": str(path_spec["name"]),
            "status": "missing-audit",
            "audit_count": str(len(rows)),
            "segments": "",
            "worst_margin": "",
            "worst_path": str(audit_path),
            "worst_segment": "",
            "worst_fraction": "",
            "worst_pair": "",
            "max_width": "",
            "max_height": "",
            "tolerance": f"{tolerance:.12g}",
            "note": "required path-audit CSV is missing or ambiguous",
        }

    row = rows[0]
    worst_margin = float(row["worst_margin"])
    status = (
        "sampled-configuration-path"
        if worst_margin >= -tolerance
        else "sampled-path-overlap"
    )
    return {
        "rank": str(rank),
        "k": meta.get("k", ""),
        "source": meta.get("source", ""),
        "chain": str(path_spec["name"]),
        "status": status,
        "audit_count": "1",
        "segments": row["segments"],
        "worst_margin": f"{worst_margin:.12g}",
        "worst_path": str(audit_path),
        "worst_segment": row["worst_segment"],
        "worst_fraction": row["worst_fraction"],
        "worst_pair": row["worst_pair"],
        "max_width": row["max_width"],
        "max_height": row["max_height"],
        "tolerance": f"{tolerance:.12g}",
        "note": str(path_spec["note"]),
    }


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--jump-audit-csv",
        type=Path,
        default=Path("build/continuity-work/jump-continuity-audit.csv"),
    )
    parser.add_argument(
        "--output",
        type=Path,
        default=Path("build/continuity-work/boundary-stack-sampled-configuration-paths.csv"),
    )
    parser.add_argument("--tolerance", type=float, default=2.0e-6)
    return parser.parse_args()


def main() -> None:
    args = parse_args()
    metadata = read_jump_metadata(args.jump_audit_csv)
    rows = [
        summarize_path(path_spec, metadata, args.tolerance)
        for path_spec in BOUNDARY_STACK_PATHS
    ]
    args.output.parent.mkdir(parents=True, exist_ok=True)
    fieldnames = [
        "rank",
        "k",
        "source",
        "chain",
        "status",
        "audit_count",
        "segments",
        "worst_margin",
        "worst_path",
        "worst_segment",
        "worst_fraction",
        "worst_pair",
        "max_width",
        "max_height",
        "tolerance",
        "note",
    ]
    with args.output.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=fieldnames, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    counts: dict[str, int] = {}
    for row in rows:
        counts[row["status"]] = counts.get(row["status"], 0) + 1
    summary = " ".join(f"{status}={count}" for status, count in sorted(counts.items()))
    print(f"rows={len(rows)} {summary} output={args.output}")


if __name__ == "__main__":
    main()
