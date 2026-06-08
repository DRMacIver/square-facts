#!/usr/bin/env python3
"""Summarize explicit sampled configuration paths for partial-open jumps.

Most partial-open diagnostics only show a continuous threshold envelope.  This
report records the cases where later continuation work has produced an actual
sampled labelled configuration path.  It reads existing path-audit CSVs under
``build/continuity-work`` and writes a compact status CSV, without updating
atlas data.
"""

from __future__ import annotations

import argparse
import csv
from pathlib import Path


RANK30_CORRECTED_CHAIN = [
    Path(
        "build/continuity-work/"
        "partial-open-bidirectional-continuation-rank30-fine-0-to-0p1-path-audit.csv"
    ),
    Path(
        "build/continuity-work/"
        "partial-open-bidirectional-continuation-rank30-fine-0p1-to-0p11-path-audit.csv"
    ),
    Path(
        "build/continuity-work/"
        "partial-open-bidirectional-continuation-rank30-corrected-0p11-to-0p17-path-audit.csv"
    ),
    Path(
        "build/continuity-work/"
        "partial-open-bidirectional-continuation-rank30-corrected-0p17-to-0p18-path-audit.csv"
    ),
    Path(
        "build/continuity-work/"
        "partial-open-bidirectional-continuation-rank30-corrected-0p18-to-0p3-path-audit.csv"
    ),
    Path(
        "build/continuity-work/"
        "partial-open-bidirectional-continuation-rank30-corrected-0p3-to-0p4-path-audit.csv"
    ),
    Path(
        "build/continuity-work/"
        "partial-open-bidirectional-continuation-rank30-corrected-0p4-to-0p5-path-audit.csv"
    ),
]


RANK29_CORRECTED_CHAIN = [
    Path(
        "build/continuity-work/"
        "partial-open-bidirectional-continuation-rank29-forward-half-path-audit.csv"
    ),
    Path(
        "build/continuity-work/"
        "partial-open-bidirectional-continuation-rank29-previous-0p5-to-0p51-path-audit.csv"
    ),
    Path(
        "build/continuity-work/"
        "partial-open-bidirectional-continuation-rank29-previous-0p51-to-0p512-path-audit.csv"
    ),
    Path(
        "build/continuity-work/"
        "partial-open-bidirectional-continuation-rank29-previous-0p512-to-0p514-path-audit.csv"
    ),
    Path(
        "build/continuity-work/"
        "partial-open-bidirectional-continuation-rank29-previous-0p514-to-0p518-path-audit.csv"
    ),
    Path(
        "build/continuity-work/"
        "partial-open-bidirectional-continuation-rank29-previous-0p518-to-0p519-path-audit.csv"
    ),
    Path(
        "build/continuity-work/"
        "partial-open-bidirectional-continuation-rank29-previous-0p519-to-0p52-path-audit.csv"
    ),
    Path(
        "build/continuity-work/"
        "partial-open-bidirectional-continuation-rank29-previous-0p52-to-0p525-path-audit.csv"
    ),
    Path(
        "build/continuity-work/"
        "partial-open-bidirectional-continuation-rank29-previous-0p525-to-0p53-path-audit.csv"
    ),
    Path(
        "build/continuity-work/"
        "partial-open-bidirectional-continuation-rank29-previous-0p53-to-0p55-path-audit.csv"
    ),
    Path(
        "build/continuity-work/"
        "partial-open-bidirectional-continuation-rank29-previous-0p55-to-0p552-path-audit.csv"
    ),
    Path(
        "build/continuity-work/"
        "partial-open-bidirectional-continuation-rank29-previous-0p552-to-0p554-path-audit.csv"
    ),
    Path(
        "build/continuity-work/"
        "partial-open-bidirectional-continuation-rank29-previous-0p554-to-0p56-path-audit.csv"
    ),
    Path(
        "build/continuity-work/"
        "partial-open-bidirectional-continuation-rank29-previous-0p56-to-0p58-path-audit.csv"
    ),
    Path(
        "build/continuity-work/"
        "partial-open-bidirectional-continuation-rank29-previous-0p58-to-0p588-path-audit.csv"
    ),
    Path(
        "build/continuity-work/"
        "partial-open-bidirectional-continuation-rank29-previous-0p588-to-0p589-path-audit.csv"
    ),
    Path(
        "build/continuity-work/"
        "partial-open-bidirectional-continuation-rank29-previous-0p589-to-0p59-path-audit.csv"
    ),
    Path(
        "build/continuity-work/"
        "partial-open-bidirectional-continuation-rank29-previous-0p59-to-0p6-path-audit.csv"
    ),
]


PARTIAL_OPEN_CHAINS = [
    {
        "rank": 29,
        "name": "rank29-corrected-0-to-0p6",
        "audit_paths": RANK29_CORRECTED_CHAIN,
        "note": (
            "micro-step warm-start branch gives a sampled path from fraction 0 "
            "to 0.6; remaining negative margins are endpoint-scale numerical "
            "contact tolerances"
        ),
    },
    {
        "rank": 30,
        "name": "rank30-corrected-0-to-0p5",
        "audit_paths": RANK30_CORRECTED_CHAIN,
        "note": (
            "corrected warm-start branch gives a sampled path from fraction 0 "
            "to 0.5; remaining negative margins are endpoint-scale numerical "
            "contact tolerances"
        ),
    }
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


def summarize_chain(
    chain: dict[str, object],
    metadata: dict[int, dict[str, str]],
    tolerance: float,
) -> dict[str, str]:
    rank = int(chain["rank"])
    audit_paths = list(chain["audit_paths"])  # type: ignore[arg-type]
    rows: list[tuple[Path, dict[str, str]]] = []
    missing = [path for path in audit_paths if not path.exists()]
    for path in audit_paths:
        for row in read_rows(path):
            if row.get("rank") == str(rank):
                rows.append((path, row))

    meta = metadata.get(rank, {})
    if missing or len(rows) != len(audit_paths):
        return {
            "rank": str(rank),
            "k": meta.get("k", ""),
            "source": meta.get("source", ""),
            "chain": str(chain["name"]),
            "status": "missing-audit",
            "audit_count": str(len(rows)),
            "segments": "",
            "worst_margin": "",
            "worst_path": str(missing[0] if missing else ""),
            "worst_segment": "",
            "worst_fraction": "",
            "worst_pair": "",
            "max_width": "",
            "max_height": "",
            "tolerance": f"{tolerance:.12g}",
            "note": "one or more required path-audit CSVs are missing",
        }

    worst_path, worst_row = min(rows, key=lambda item: float(item[1]["worst_margin"]))
    total_segments = sum(int(row["segments"]) for _, row in rows)
    max_width = max(float(row["max_width"]) for _, row in rows)
    max_height = max(float(row["max_height"]) for _, row in rows)
    worst_margin = float(worst_row["worst_margin"])
    status = (
        "sampled-configuration-path"
        if worst_margin >= -tolerance
        else "sampled-path-overlap"
    )
    return {
        "rank": str(rank),
        "k": meta.get("k", ""),
        "source": meta.get("source", ""),
        "chain": str(chain["name"]),
        "status": status,
        "audit_count": str(len(rows)),
        "segments": str(total_segments),
        "worst_margin": f"{worst_margin:.12g}",
        "worst_path": str(worst_path),
        "worst_segment": worst_row["worst_segment"],
        "worst_fraction": worst_row["worst_fraction"],
        "worst_pair": worst_row["worst_pair"],
        "max_width": f"{max_width:.12g}",
        "max_height": f"{max_height:.12g}",
        "tolerance": f"{tolerance:.12g}",
        "note": str(chain["note"]),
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
        default=Path("build/continuity-work/partial-open-sampled-configuration-paths.csv"),
    )
    parser.add_argument("--tolerance", type=float, default=2.0e-6)
    return parser.parse_args()


def main() -> None:
    args = parse_args()
    metadata = read_jump_metadata(args.jump_audit_csv)
    rows = [
        summarize_chain(chain, metadata, args.tolerance)
        for chain in PARTIAL_OPEN_CHAINS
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
