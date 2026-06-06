#!/usr/bin/env python3
"""Run certify-four-strip in resumable branch/vertex shards.

The underlying Rust binary can certify strip upper bounds for ordered chains,
but count-five runs have many branch/vertex cases.  This wrapper keeps those
runs reproducible by splitting the global case order into JSON shards under
``build/`` and writing a compact summary.

This is an opt-in diagnostic helper.  It does not update atlas CSVs or import
certificate results as bound sources.
"""

from __future__ import annotations

import argparse
import json
import subprocess
from pathlib import Path
from typing import Any


BRANCH_ORDER = ("LeftAxis", "LeftPerp", "RightAxis", "RightPerp")
BRANCH_CODES = {
    "LeftAxis": "LA",
    "LeftPerp": "LP",
    "RightAxis": "RA",
    "RightPerp": "RP",
}


# These encodings mirror certify-four-strip: vertices are little-endian binary
# vectors, and branch choices are little-endian base-4 digits.
def safe_decimal(value: float) -> str:
    return f"{value:.12g}".replace("-", "m").replace(".", "p")


def total_case_count(count: int) -> int:
    return (4 ** (count - 1)) * (2**count)


def branch_count(count: int) -> int:
    return 4 ** (count - 1)


def shard_path(out_dir: Path, start_case: int, case_limit: int) -> Path:
    end_case = start_case + case_limit - 1
    return out_dir / f"cases_{start_case:06d}_{end_case:06d}.json"


def vertex_filter(vertex: list[int]) -> str:
    return "".join(str(value) for value in vertex)


def branch_filter(branches: list[str]) -> str:
    return ",".join(BRANCH_CODES[branch] for branch in branches)


def vertex_index(vertex: list[int]) -> int:
    return sum(value << index for index, value in enumerate(vertex))


def branch_index(branches: list[str]) -> int:
    encoded = 0
    multiplier = 1
    for branch in branches:
        encoded += BRANCH_ORDER.index(branch) * multiplier
        multiplier *= len(BRANCH_ORDER)
    return encoded


def global_case_index(count: int, vertex: list[int], branches: list[str]) -> int:
    return vertex_index(vertex) * branch_count(count) + branch_index(branches) + 1


def first_unknown_case(summary: dict[str, Any]) -> dict[str, Any] | None:
    for case in summary.get("hardest_cases", []):
        if case.get("status") != "Certified":
            return case
    return None


def unknown_shard_record(
    args: argparse.Namespace,
    data: dict[str, Any],
    start_case: int,
    case_limit: int,
    path: Path,
) -> dict[str, Any]:
    record: dict[str, Any] = {
        "start_case": start_case,
        "case_limit": case_limit,
        "attempted_cases": data.get("cases"),
        "status": data.get("status"),
        "path": str(path),
    }
    if isinstance(data.get("cases"), int):
        record["stopped_case"] = start_case + int(data["cases"]) - 1
        prefix_count = max(0, int(data["cases"]) - 1)
        if prefix_count > 0:
            record["certified_prefix"] = {
                "start_case": start_case,
                "last_case": start_case + prefix_count - 1,
                "cases": prefix_count,
            }

    unknown = first_unknown_case(data)
    if unknown is not None:
        vertex = unknown.get("vertex")
        branches = unknown.get("branches")
        if isinstance(vertex, list) and isinstance(branches, list):
            record["hard_vertex"] = vertex
            record["hard_branches"] = branches
            record["hard_vertex_filter"] = vertex_filter(vertex)
            record["hard_branch_filter"] = branch_filter(branches)
            record["hard_global_case"] = global_case_index(args.count, vertex, branches)
            record["hard_case_retry_args"] = [
                "--count",
                str(args.count),
                "--width",
                f"{args.width:.17g}",
                "--height",
                f"{args.height:.17g}",
                "--only-vertex",
                record["hard_vertex_filter"],
                "--only-branches",
                record["hard_branch_filter"],
            ]
            record["hard_case"] = unknown
    return record


def matching_summary(data: dict[str, Any], args: argparse.Namespace) -> bool:
    if data.get("count") != args.count:
        return False
    try:
        width = float(data["width"])
        height = float(data["height"])
    except (KeyError, TypeError, ValueError):
        return False
    return abs(width - args.width) <= 1.0e-12 and abs(height - args.height) <= 1.0e-12


def certified_json(
    path: Path, args: argparse.Namespace, start_case: int, case_limit: int
) -> dict[str, Any] | None:
    if not path.exists():
        return None
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except json.JSONDecodeError:
        return None
    if data.get("status") != "Certified":
        return None
    if not matching_summary(data, args):
        return None
    if data.get("start_case") != start_case:
        return None
    if data.get("cases") != case_limit:
        return None
    return data


def read_json(path: Path) -> dict[str, Any] | None:
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return None


def certified_interval_from_summary(data: dict[str, Any]) -> tuple[int, int] | None:
    try:
        start_case = int(data["start_case"])
        case_count = int(data["cases"])
    except (KeyError, TypeError, ValueError):
        return None
    if case_count <= 0:
        return None
    if data.get("status") == "Certified":
        return (start_case, start_case + case_count - 1)
    prefix_count = case_count - 1
    if prefix_count <= 0:
        return None
    return (start_case, start_case + prefix_count - 1)


def merge_intervals(intervals: list[tuple[int, int]]) -> list[tuple[int, int]]:
    merged: list[tuple[int, int]] = []
    for start, end in sorted(intervals):
        if not merged or start > merged[-1][1] + 1:
            merged.append((start, end))
        else:
            old_start, old_end = merged[-1]
            merged[-1] = (old_start, max(old_end, end))
    return merged


def coverage_from_existing_shards(args: argparse.Namespace) -> dict[str, Any]:
    intervals: list[tuple[int, int]] = []
    shard_files = 0
    unknown_files = 0
    for path in sorted(args.out_dir.glob("cases_*.json")):
        data = read_json(path)
        if data is None or not matching_summary(data, args):
            continue
        shard_files += 1
        if data.get("status") != "Certified":
            unknown_files += 1
        interval = certified_interval_from_summary(data)
        if interval is not None:
            intervals.append(interval)

    merged = merge_intervals(intervals)
    certified_cases = sum(end - start + 1 for start, end in merged)
    first_uncovered = 1
    for start, end in merged:
        if first_uncovered < start:
            break
        first_uncovered = max(first_uncovered, end + 1)
    if first_uncovered > total_case_count(args.count):
        first_uncovered = None

    return {
        "shard_files": shard_files,
        "unknown_shard_files": unknown_files,
        "certified_cases": certified_cases,
        "intervals": [
            {"start_case": start, "last_case": end, "cases": end - start + 1}
            for start, end in merged
        ],
        "first_uncovered_case": first_uncovered,
    }


def run_shard(args: argparse.Namespace, start_case: int, case_limit: int) -> dict[str, Any]:
    command = [
        str(args.binary),
        "--count",
        str(args.count),
        "--width",
        f"{args.width:.17g}",
        "--height",
        f"{args.height:.17g}",
        "--max-nodes-per-case",
        str(args.max_nodes_per_case),
        "--max-depth",
        str(args.max_depth),
        "--json",
        "--start-case",
        str(start_case),
        "--case-limit",
        str(case_limit),
    ]
    completed = subprocess.run(
        command,
        check=False,
        text=True,
        capture_output=True,
    )
    if completed.returncode != 0:
        raise RuntimeError(
            "certify-four-strip failed for "
            f"start_case={start_case}, case_limit={case_limit}\n"
            f"stdout:\n{completed.stdout}\n"
            f"stderr:\n{completed.stderr}"
        )
    try:
        return json.loads(completed.stdout)
    except json.JSONDecodeError as error:
        raise RuntimeError(
            "certify-four-strip did not emit clean JSON for "
            f"start_case={start_case}, case_limit={case_limit}\n"
            f"stdout:\n{completed.stdout}\n"
            f"stderr:\n{completed.stderr}"
        ) from error


def summarize_shards(
    args: argparse.Namespace,
    shard_summaries: list[dict[str, Any]],
    unknown_shards: list[dict[str, Any]],
) -> dict[str, Any]:
    certified_cases = sum(
        int(summary.get("cases", 0))
        for summary in shard_summaries
        if summary.get("status") == "Certified"
    )
    total_nodes = sum(int(summary.get("total_nodes", 0)) for summary in shard_summaries)
    max_case_nodes = max(
        (int(summary.get("max_case_nodes", 0)) for summary in shard_summaries),
        default=0,
    )
    max_depth_seen = max(
        (int(summary.get("max_depth_seen", 0)) for summary in shard_summaries),
        default=0,
    )
    hardest_cases = sorted(
        (
            case
            for summary in shard_summaries
            for case in summary.get("hardest_cases", [])
        ),
        key=lambda case: int(case.get("nodes", 0)),
        reverse=True,
    )[:12]
    return {
        "count": args.count,
        "width": args.width,
        "height": args.height,
        "binary": str(args.binary),
        "shard_size": args.shard_size,
        "start_case": args.start_case,
        "last_case": args.last_case,
        "total_cases": total_case_count(args.count),
        "certified_cases": certified_cases,
        "shards": len(shard_summaries),
        "unknown_shards": unknown_shards,
        "total_nodes": total_nodes,
        "max_case_nodes": max_case_nodes,
        "max_depth_seen": max_depth_seen,
        "hardest_cases": hardest_cases,
        "coverage": coverage_from_existing_shards(args),
    }


def apply_resume_from_coverage(args: argparse.Namespace) -> bool:
    """Move ``start_case`` to the first uncovered case, if any remains."""

    if not args.resume_from_coverage:
        return True
    coverage = coverage_from_existing_shards(args)
    first_uncovered = coverage["first_uncovered_case"]
    if first_uncovered is None:
        return False
    args.start_case = int(first_uncovered)
    return args.start_case <= args.last_case


def write_summary(
    args: argparse.Namespace,
    shard_summaries: list[dict[str, Any]],
    unknown_shards: list[dict[str, Any]],
) -> None:
    summary = summarize_shards(args, shard_summaries, unknown_shards)
    summary_path = args.out_dir / "summary.json"
    summary_path.write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
    print(
        "summary: "
        f"certified_cases={summary['certified_cases']}/{summary['total_cases']} "
        f"coverage_cases={summary['coverage']['certified_cases']}/{summary['total_cases']} "
        f"first_uncovered={summary['coverage']['first_uncovered_case']} "
        f"shards={summary['shards']} max_case_nodes={summary['max_case_nodes']} "
        f"max_depth={summary['max_depth_seen']} out={summary_path}",
        flush=True,
    )


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Run certify-four-strip in resumable JSON shards."
    )
    parser.add_argument("--count", type=int, default=5)
    parser.add_argument("--width", type=float, required=True)
    parser.add_argument("--height", type=float, required=True)
    parser.add_argument(
        "--binary",
        type=Path,
        default=Path("target/release/certify-four-strip"),
        help="Path to the certify-four-strip binary.",
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=None,
        help="Directory for shard JSON and summary output.",
    )
    parser.add_argument("--shard-size", type=int, default=128)
    parser.add_argument("--start-case", type=int, default=1)
    parser.add_argument(
        "--last-case",
        type=int,
        default=None,
        help="Last global case to attempt; defaults to all cases.",
    )
    parser.add_argument(
        "--max-shards",
        type=int,
        default=None,
        help="Stop after this many shards, useful for smoke checks.",
    )
    parser.add_argument("--max-nodes-per-case", type=int, default=50_000)
    parser.add_argument("--max-depth", type=int, default=80)
    parser.add_argument(
        "--force",
        action="store_true",
        help="Rerun shards even if a certified shard JSON already exists.",
    )
    parser.add_argument(
        "--continue-on-unknown",
        action="store_true",
        help="Continue after a shard returns a non-certified status.",
    )
    parser.add_argument(
        "--resume-from-coverage",
        action="store_true",
        help=(
            "Start at the first uncovered global case from existing matching "
            "shard JSONs in --out-dir, ignoring --start-case."
        ),
    )
    return parser.parse_args()


def main() -> None:
    args = parse_args()
    if not 2 <= args.count <= 8:
        raise SystemExit("--count must be between 2 and 8")
    total_cases = total_case_count(args.count)
    if args.shard_size <= 0:
        raise SystemExit("--shard-size must be positive")

    if args.last_case is None:
        args.last_case = total_cases
    if args.last_case < 1 or args.last_case > total_cases:
        raise SystemExit(f"--last-case must lie in [1, {total_cases}]")
    if not args.binary.exists():
        raise SystemExit(f"binary not found: {args.binary}")

    if args.out_dir is None:
        args.out_dir = (
            Path("build")
            / "strip_cert_shards"
            / f"count{args.count}_w{safe_decimal(args.width)}_h{safe_decimal(args.height)}"
        )
    args.out_dir.mkdir(parents=True, exist_ok=True)

    if not apply_resume_from_coverage(args):
        write_summary(args, [], [])
        return
    if args.start_case < 1 or args.start_case > total_cases:
        raise SystemExit(f"--start-case must lie in [1, {total_cases}]")
    if args.last_case < args.start_case:
        raise SystemExit(f"--last-case must lie in [{args.start_case}, {total_cases}]")

    shard_summaries: list[dict[str, Any]] = []
    unknown_shards: list[dict[str, Any]] = []
    start_case = args.start_case
    shards_run = 0
    while start_case <= args.last_case:
        if args.max_shards is not None and shards_run >= args.max_shards:
            break
        case_limit = min(args.shard_size, args.last_case - start_case + 1)
        path = shard_path(args.out_dir, start_case, case_limit)
        data = None if args.force else certified_json(path, args, start_case, case_limit)
        if data is None:
            data = run_shard(args, start_case, case_limit)
            path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")
        shard_summaries.append(data)
        shards_run += 1
        status = data.get("status")
        print(
            f"{path.name}: {status} cases={data.get('cases')} "
            f"nodes={data.get('total_nodes')} max_case_nodes={data.get('max_case_nodes')}",
            flush=True,
        )
        if status != "Certified":
            unknown_shards.append(
                unknown_shard_record(args, data, start_case, case_limit, path)
            )
            if not args.continue_on_unknown:
                break
        start_case += case_limit

    write_summary(args, shard_summaries, unknown_shards)


if __name__ == "__main__":
    main()
