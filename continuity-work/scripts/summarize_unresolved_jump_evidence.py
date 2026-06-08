#!/usr/bin/env python3
"""Summarize evidence for unresolved empirical jump cases.

``jump-resolution-status.csv`` records the broad resolution bucket for every
empirical lower-bound jump.  This script narrows the remaining worklist by
joining in the later diagnostic CSVs: partial-open projection attempts,
boundary-stack waypoint/detour probes, and rank 19 endpoint obstruction
audits.

It is a read-only report generator.  It writes under ``build/`` and does not
update atlas data.
"""

from __future__ import annotations

import argparse
import csv
from pathlib import Path


def read_rows(path: Path) -> list[dict[str, str]]:
    if not path.exists():
        return []
    with path.open(newline="") as stream:
        return list(csv.DictReader(stream))


def by_rank(path: Path) -> dict[int, dict[str, str]]:
    return {int(row["rank"]): row for row in read_rows(path) if row.get("rank")}


def best_by_rank(
    path: Path, key: str, *, maximize: bool = True
) -> dict[int, dict[str, str]]:
    result: dict[int, dict[str, str]] = {}
    for row in read_rows(path):
        if not row.get("rank") or row.get(key, "") == "":
            continue
        rank = int(row["rank"])
        current = result.get(rank)
        if current is None:
            result[rank] = row
            continue
        value = float(row[key])
        current_value = float(current[key])
        if (maximize and value > current_value) or (
            not maximize and value < current_value
        ):
            result[rank] = row
    return result


def partial_open_evidence(
    rank: int,
    envelopes: dict[int, dict[str, str]],
    relabelled: dict[int, dict[str, str]],
    slsqp: dict[int, dict[str, str]],
    independent_projection: dict[int, dict[str, str]],
    relabel_sensitivity: dict[int, dict[str, str]],
    projection_profile: dict[int, dict[str, str]],
    bidirectional_continuation: dict[int, dict[str, str]],
    invalid_bidirectional_continuation: dict[int, list[dict[str, str]]],
    bidirectional_path_audit: dict[int, dict[str, str]],
    worst_bidirectional_path_audit: dict[int, dict[str, str]],
    saved_chord_repair: dict[int, dict[str, str]],
    repaired_path_audit: dict[int, dict[str, str]],
) -> tuple[str, str, str]:
    envelope = envelopes.get(rank, {})
    relabel = relabelled.get(rank, {})
    projection = slsqp.get(rank)
    positive = (
        "continuous threshold envelope: left construction held until "
        f"crossing offset {envelope.get('crossing_offset', '?')}, then right branch"
    )
    failures = []
    if relabel:
        failures.append(
            "direct relabelled chord overlap "
            f"{relabel.get('min_margin')} at pair {relabel.get('worst_pair')}"
        )
    if projection is not None:
        failures.append(
            "SLSQP projection "
            f"{projection.get('status')} after {projection.get('steps_completed')}/20 steps; "
            f"path margin {projection.get('path_margin') or 'not available'}"
        )
    elif rank == 42:
        failures.append("SLSQP projection not run: 23-square case too slow")
    independent = independent_projection.get(rank)
    if independent is not None:
        failures.append(
            "independent chord projection "
            f"{independent['status']} with {independent['projected_steps']}/"
            f"{independent['steps']} valid samples up to max fraction "
            f"{independent['max_fraction']}; first failure "
            f"{independent.get('first_failure_fraction') or 'none'}; "
            f"worst margin {independent['worst_margin']}"
        )
    profile = projection_profile.get(rank)
    if profile is not None:
        failures.append(
            "projection fraction profile "
            f"last valid {profile['last_valid_fraction'] or 'none'}, "
            f"first invalid {profile['first_invalid_fraction'] or 'none'}, "
            f"best invalid margin {profile['best_invalid_margin'] or 'n/a'}, "
            f"worst invalid margin {profile['worst_invalid_margin'] or 'n/a'}"
        )
    continuation = bidirectional_continuation.get(rank)
    if continuation is not None:
        failures.append(
            "warm-start continuation "
            f"{continuation['direction']} valid through fraction "
            f"{continuation['last_valid_fraction']} across "
            f"{continuation['valid_count']} valid rows; worst valid margin "
            f"{continuation['worst_valid_margin']}"
        )
    for invalid in invalid_bidirectional_continuation.get(rank, []):
        failures.append(
            "warm-start continuation stall "
            f"{invalid['direction']} {invalid['previous_fraction']} -> "
            f"{invalid['fraction']} with margin {invalid['margin']} "
            f"at pair {invalid['worst_pair']}"
        )
    path_audit = bidirectional_path_audit.get(rank)
    if path_audit is not None:
        failures.append(
            "best saved-witness interpolation audit "
            f"{path_audit['status']} with margin {path_audit['worst_margin']} "
            f"on segment {path_audit['worst_segment']} at fraction "
            f"{path_audit['worst_fraction']}"
        )
    worst_path_audit = worst_bidirectional_path_audit.get(rank)
    if (
        worst_path_audit is not None
        and (
            path_audit is None
            or worst_path_audit["worst_margin"] != path_audit["worst_margin"]
            or worst_path_audit["worst_segment"] != path_audit["worst_segment"]
        )
    ):
        failures.append(
            "worst saved-witness interpolation audit "
            f"{worst_path_audit['status']} with margin "
            f"{worst_path_audit['worst_margin']} on segment "
            f"{worst_path_audit['worst_segment']} at fraction "
            f"{worst_path_audit['worst_fraction']}"
        )
    repair = saved_chord_repair.get(rank)
    if repair is not None:
        failures.append(
            "saved-chord midpoint repair "
            f"{repair['status']} with {repair['moving_mode']}; "
            f"best half-path margin {repair['half_path_margin']} "
            f"and span {repair['max_width']}x{repair['max_height']}"
        )
    repaired_path = repaired_path_audit.get(rank)
    if repaired_path is not None:
        margin = float(repaired_path["worst_margin"])
        tolerance_note = " within 2e-6 tolerance" if margin >= -2.0e-6 else ""
        failures.append(
            "inserted-waypoint repaired path audit "
            f"{repaired_path['status']}{tolerance_note} with margin "
            f"{repaired_path['worst_margin']} over "
            f"{repaired_path['segments']} segments; path {repaired_path['path']}"
        )
    relabel = relabel_sensitivity.get(rank)
    if relabel is not None:
        failures.append(
            "alternate relabelling sweep best midpoint seed margin "
            f"{relabel['mid_seed_margin']} across {relabel['candidate_count']} "
            f"assignments; transform {relabel['transform']} weights {relabel['weights']}"
        )
    next_step = (
        "find nonlinear path between left construction and right branch, or "
        "prove selected witnesses are disconnected inside crossing rectangle"
    )
    return positive, "; ".join(failures), next_step


def endpoint_evidence(
    rank: int,
    resolution: dict[str, str],
    reachability: dict[int, dict[str, str]],
    detour: dict[int, dict[str, str]],
    edge_path: dict[int, dict[str, str]],
    sequential_detour: dict[int, dict[str, str]],
    rank6_best: dict[int, dict[str, str]],
    rank16_best: dict[int, dict[str, str]],
    final_repair: dict[int, dict[str, str]],
    smooth_audit: dict[int, dict[str, str]],
    midpoint_repair: dict[int, dict[str, str]],
    chord_projection: dict[int, dict[str, str]],
) -> tuple[str, str, str]:
    positive = resolution["note"]
    failures: list[str] = []
    next_step = resolution["next_step"]

    if rank in reachability:
        row = reachability[rank]
        failures.append(
            f"residual-angle reachability: direct ranges {row['direct_feasible_ranges']}, "
            f"greedy reaches {row['greedy_fraction']}"
        )
    if rank in detour:
        row = detour[rank]
        failures.append(
            f"two-parameter detour components {row['components']}, "
            f"same_component={row['same_component']}, "
            f"direct path margin {row.get('direct_path_margin', '') or 'n/a'}"
        )
    if rank in edge_path:
        row = edge_path[rank]
        failures.append(
            f"best detour edge path found={row['path_found']}, "
            f"bottleneck {row.get('bottleneck_margin', '') or 'n/a'}"
        )
    if rank in sequential_detour:
        row = sequential_detour[rank]
        failures.append(
            "sequential detour branch search "
            f"{row['status']} after {row['expanded']} expansions, "
            f"reached {row['reached_nodes']} nodes"
        )
    if rank == 6 and rank in rank6_best:
        row = rank6_best[rank]
        failures.append(
            f"waypoint overlap shrinks to {row['worst_margin']} at "
            f"{row['segments']} segments; endpoint margin {row['endpoint_margin']}"
        )
    if rank == 16 and rank in rank16_best:
        row = rank16_best[rank]
        failures.append(
            f"waypoint overlap shrinks to {row['worst_margin']} at "
            f"{row['segments']} segments; endpoint margin {row['endpoint_margin']}"
        )
    if rank in final_repair:
        row = final_repair[rank]
        failures.append(
            f"final-segment repair {row['status']}; full path margin {row['full_min_margin']}"
        )
    if rank in smooth_audit:
        row = smooth_audit[rank]
        failures.append(
            f"smooth waypoint interpolation worsens margin to {row['smooth_margin']}"
        )
    if rank in midpoint_repair:
        row = midpoint_repair[rank]
        failures.append(
            "worst-chord midpoint repair "
            f"{row['status']} with {row['moving_mode']} "
            f"moving {row['moving_indices']}; margin {row['after_margin']}"
        )
    if rank in chord_projection:
        row = chord_projection[rank]
        failures.append(
            "worst-chord constrained midpoint projection "
            f"{row['status']}; midpoint margin {row['projected_margin']}; "
            f"half-path margin {row['half_path_margin']}"
        )
    return positive, "; ".join(failures), next_step


def rank19_evidence(
    row: dict[str, str],
    row_angle: dict[int, dict[str, str]],
    contact: list[dict[str, str]],
    slack: list[dict[str, str]],
    refined_slack: list[dict[str, str]],
) -> tuple[str, str, str]:
    positive = row["note"]
    failures: list[str] = []
    angle = row_angle.get(19)
    if angle:
        failures.append(
            f"best angle-split relaxed overlap {angle['best_relaxed_overlap']} "
            f"at pair {angle['pair']}"
        )
    if contact:
        counts: dict[str, int] = {}
        for contact_row in contact:
            counts[contact_row["category"]] = counts.get(contact_row["category"], 0) + 1
        worst = contact[0]
        failures.append(
            "contact audit worst "
            f"{worst['pair']} ({worst['category']}); top counts "
            + ",".join(f"{key}:{counts[key]}" for key in sorted(counts))
        )
    if slack:
        height = first_fit(slack, lambda r: float(r["width_slack"]) == 0.0, "height_slack")
        equal = first_fit(
            slack,
            lambda r: abs(float(r["width_slack"]) - float(r["height_slack"])) < 1.0e-12,
            "height_slack",
        )
        failures.append(
            f"fixed chart needs height slack {height or 'none'} or equal slack {equal or 'none'}"
        )
    if refined_slack:
        by_mode = {row["mode"]: row for row in refined_slack}
        height = by_mode.get("height-only", {})
        equal = by_mode.get("equal", {})
        width = by_mode.get("width-only", {})
        failures.append(
            "refined fixed-chart slack thresholds "
            f"height-only={height.get('threshold') or height.get('status', 'n/a')}, "
            f"equal={equal.get('threshold') or equal.get('status', 'n/a')}, "
            f"width-only={width.get('threshold') or width.get('status', 'n/a')}"
        )
    next_step = (
        "try genuine residual-block deformation or different residual motif; "
        "current boundary/residual LP charts miss broadly"
    )
    return positive, "; ".join(failures), next_step


def first_fit(
    rows: list[dict[str, str]],
    predicate,
    order_key: str,
) -> str:
    fits = [
        row
        for row in rows
        if row.get("status") == "endpoint-fit" and predicate(row)
    ]
    fits.sort(key=lambda row: float(row[order_key]))
    if not fits:
        return ""
    row = fits[0]
    return f"({row['width_slack']},{row['height_slack']})"


def single_row_as_rank(path: Path, rank: int) -> dict[int, dict[str, str]]:
    rows = read_rows(path)
    return {rank: rows[0]} if rows else {}


def best_midpoint_repairs(root: Path) -> dict[int, dict[str, str]]:
    rows: list[dict[str, str]] = []
    for path in root.glob("worst-waypoint-chord-repair-rank*.csv"):
        rows.extend(read_rows(path))
    result: dict[int, dict[str, str]] = {}
    for row in rows:
        if not row.get("rank") or not row.get("after_margin"):
            continue
        rank = int(row["rank"])
        current = result.get(rank)
        moving_count = len(row.get("moving_indices", "").split(","))
        current_moving_count = (
            len(current.get("moving_indices", "").split(",")) if current else 0
        )
        if (
            current is None
            or float(row["after_margin"]) > float(current["after_margin"])
            or (
                float(row["after_margin"]) == float(current["after_margin"])
                and moving_count > current_moving_count
            )
        ):
            result[rank] = row
    return result


def best_chord_projections(root: Path) -> dict[int, dict[str, str]]:
    rows: list[dict[str, str]] = []
    for path in root.glob("worst-waypoint-chord-projection-rank*.csv"):
        rows.extend(read_rows(path))
    result: dict[int, dict[str, str]] = {}
    for row in rows:
        if not row.get("rank") or not row.get("half_path_margin"):
            continue
        rank = int(row["rank"])
        current = result.get(rank)
        if current is None or float(row["half_path_margin"]) > float(
            current["half_path_margin"]
        ):
            result[rank] = row
    return result


def best_independent_projections(root: Path) -> dict[int, dict[str, str]]:
    rows: list[dict[str, str]] = []
    for path in root.glob("partial-open-independent-projection-rank*.csv"):
        rows.extend(read_rows(path))
    result: dict[int, dict[str, str]] = {}
    for row in rows:
        if not row.get("rank") or not row.get("projected_steps"):
            continue
        row.setdefault("steps", row.get("projected_steps", ""))
        row.setdefault("max_fraction", "1")
        row.setdefault("first_failure_fraction", "")
        rank = int(row["rank"])
        current = result.get(rank)
        if current is None:
            result[rank] = row
            continue
        key = (
            int(row["projected_steps"]),
            float(row["max_fraction"]),
            float(row["worst_margin"]),
        )
        current_key = (
            int(current["projected_steps"]),
            float(current["max_fraction"]),
            float(current["worst_margin"]),
        )
        if key > current_key:
            result[rank] = row
    return result


def best_projection_profiles(root: Path) -> dict[int, dict[str, str]]:
    rows: list[dict[str, str]] = []
    for path in root.glob("partial-open-projection-profile-rank*.csv"):
        rows.extend(read_rows(path))
    by_profile_rank: dict[int, list[dict[str, str]]] = {}
    for row in rows:
        if row.get("rank") and row.get("fraction"):
            by_profile_rank.setdefault(int(row["rank"]), []).append(row)

    result: dict[int, dict[str, str]] = {}
    for rank, rank_rows in by_profile_rank.items():
        rank_rows.sort(key=lambda row: float(row["fraction"]))
        valid_rows = [row for row in rank_rows if row.get("status") == "valid"]
        invalid_rows = [row for row in rank_rows if row.get("status") == "invalid"]
        best_invalid = (
            max(invalid_rows, key=lambda row: float(row["margin"]))
            if invalid_rows
            else None
        )
        worst_invalid = (
            min(invalid_rows, key=lambda row: float(row["margin"]))
            if invalid_rows
            else None
        )
        result[rank] = {
            "rank": str(rank),
            "sample_count": str(len(rank_rows)),
            "last_valid_fraction": (
                valid_rows[-1]["fraction"] if valid_rows else ""
            ),
            "first_invalid_fraction": (
                invalid_rows[0]["fraction"] if invalid_rows else ""
            ),
            "best_invalid_margin": (
                best_invalid["margin"] if best_invalid is not None else ""
            ),
            "worst_invalid_margin": (
                worst_invalid["margin"] if worst_invalid is not None else ""
            ),
        }
    return result


def best_bidirectional_continuations(root: Path) -> dict[int, dict[str, str]]:
    candidates: dict[int, dict[str, str]] = {}
    all_rows_by_direction: dict[tuple[int, str], list[tuple[Path, dict[str, str]]]] = {}
    for path in root.glob("partial-open-bidirectional-continuation-rank*.csv"):
        rows = read_rows(path)
        by_direction: dict[tuple[int, str], list[dict[str, str]]] = {}
        for row in rows:
            if row.get("rank") and row.get("direction") and row.get("fraction"):
                all_rows_by_direction.setdefault(
                    (int(row["rank"]), row["direction"]), []
                ).append((path, row))
                by_direction.setdefault((int(row["rank"]), row["direction"]), []).append(
                    row
                )
        for (rank, direction), direction_rows in by_direction.items():
            candidate = summarize_continuation_file(rank, direction, direction_rows, path)
            if candidate is None:
                continue
            current = candidates.get(rank)
            if current is None or continuation_key(candidate) > continuation_key(current):
                candidates[rank] = candidate
    for (rank, direction), path_rows in all_rows_by_direction.items():
        aggregate = summarize_continuation_rows(rank, direction, path_rows)
        if aggregate is None:
            continue
        current = candidates.get(rank)
        if current is None or continuation_key(aggregate) > continuation_key(current):
            candidates[rank] = aggregate
    return candidates


def invalid_bidirectional_continuations(root: Path) -> dict[int, list[dict[str, str]]]:
    by_rank_direction: dict[tuple[int, str], dict[str, str]] = {}
    for path in root.glob("partial-open-bidirectional-continuation-rank*.csv"):
        for row in read_rows(path):
            if (
                not row.get("rank")
                or row.get("status") != "invalid"
                or not row.get("direction")
                or not row.get("fraction")
                or not row.get("previous_fraction")
            ):
                continue
            row = dict(row)
            row["path"] = str(path)
            key = (int(row["rank"]), row["direction"])
            current = by_rank_direction.get(key)
            if current is None or invalid_continuation_key(row) > invalid_continuation_key(
                current
            ):
                by_rank_direction[key] = row

    result: dict[int, list[dict[str, str]]] = {}
    for (rank, _), row in by_rank_direction.items():
        result.setdefault(rank, []).append(row)
    for rows in result.values():
        rows.sort(key=lambda row: row["direction"])
    return result


def invalid_continuation_key(row: dict[str, str]) -> tuple[float, float]:
    previous = float(row["previous_fraction"])
    fraction = float(row["fraction"])
    if row["direction"] == "forward":
        progress = previous
    else:
        progress = 1.0 - previous
    return progress, -abs(fraction - previous)


def summarize_continuation_file(
    rank: int, direction: str, rows: list[dict[str, str]], path: Path
) -> dict[str, str] | None:
    return summarize_continuation_rows(
        rank,
        direction,
        [(path, row) for row in rows],
    )


def summarize_continuation_rows(
    rank: int, direction: str, path_rows: list[tuple[Path, dict[str, str]]]
) -> dict[str, str] | None:
    valid_rows = [row for _, row in path_rows if row.get("status") == "valid"]
    if not valid_rows:
        return None
    last_valid = max(valid_rows, key=lambda row: float(row["fraction"]))
    worst_valid = min(valid_rows, key=lambda row: float(row["margin"]))
    paths = sorted({str(path) for path, row in path_rows if row.get("status") == "valid"})
    return {
        "rank": str(rank),
        "direction": direction,
        "valid_count": str(len(valid_rows)),
        "last_valid_fraction": last_valid["fraction"],
        "worst_valid_margin": worst_valid["margin"],
        "path": ";".join(paths),
    }


def continuation_key(row: dict[str, str]) -> tuple[float, int, float]:
    return (
        float(row["last_valid_fraction"]),
        int(row["valid_count"]),
        float(row["worst_valid_margin"]),
    )


def best_bidirectional_path_audits(root: Path) -> dict[int, dict[str, str]]:
    return select_bidirectional_path_audits(root, best=True)


def worst_bidirectional_path_audits(root: Path) -> dict[int, dict[str, str]]:
    return select_bidirectional_path_audits(root, best=False)


def select_bidirectional_path_audits(root: Path, *, best: bool) -> dict[int, dict[str, str]]:
    rows: list[dict[str, str]] = []
    for path in root.glob("partial-open-bidirectional-continuation-rank*-path-audit.csv"):
        rows.extend(read_rows(path))
    result: dict[int, dict[str, str]] = {}
    for row in rows:
        if not row.get("rank") or not row.get("worst_margin"):
            continue
        rank = int(row["rank"])
        current = result.get(rank)
        if current is None:
            result[rank] = row
            continue
        value = float(row["worst_margin"])
        current_value = float(current["worst_margin"])
        if (best and value > current_value) or (not best and value < current_value):
            result[rank] = row
    return result


def best_saved_chord_repairs(root: Path) -> dict[int, dict[str, str]]:
    rows: list[dict[str, str]] = []
    for path in root.glob("saved-witness-chord-penalty-repair-rank*.csv"):
        rows.extend(read_rows(path))
    result: dict[int, dict[str, str]] = {}
    for row in rows:
        if not row.get("rank") or not row.get("half_path_margin"):
            continue
        rank = int(row["rank"])
        current = result.get(rank)
        if current is None or float(row["half_path_margin"]) > float(
            current["half_path_margin"]
        ):
            result[rank] = row
    return result


def best_repaired_path_audits(root: Path) -> dict[int, dict[str, str]]:
    result: dict[int, dict[str, str]] = {}
    for path in root.glob("repaired-saved-witness-path-rank*-path-audit.csv"):
        for row in read_rows(path):
            if not row.get("rank") or not row.get("worst_margin"):
                continue
            row = dict(row)
            row["path"] = str(path)
            rank = int(row["rank"])
            current = result.get(rank)
            if current is None or repaired_path_key(row) > repaired_path_key(current):
                result[rank] = row
    return result


def repaired_path_key(row: dict[str, str]) -> tuple[float, int]:
    return float(row["worst_margin"]), int(row.get("segments") or 0)


def best_relabel_sensitivity(root: Path) -> dict[int, dict[str, str]]:
    rows: list[dict[str, str]] = []
    for path in root.glob("partial-open-relabeling-sensitivity-rank*.csv"):
        rows.extend(read_rows(path))
    result: dict[int, dict[str, str]] = {}
    counts: dict[int, int] = {}
    for row in rows:
        if not row.get("rank") or not row.get("mid_seed_margin"):
            continue
        rank = int(row["rank"])
        counts[rank] = counts.get(rank, 0) + 1
        current = result.get(rank)
        if current is None or float(row["mid_seed_margin"]) > float(
            current["mid_seed_margin"]
        ):
            result[rank] = row
    for rank, row in result.items():
        row["candidate_count"] = str(counts[rank])
    return result


def best_sequential_detours(root: Path) -> dict[int, dict[str, str]]:
    rows: list[dict[str, str]] = []
    for path in root.glob("boundary-stack-residual-angle-sequential-detour-rank*.csv"):
        rows.extend(read_rows(path))
    result: dict[int, dict[str, str]] = {}
    for row in rows:
        if not row.get("rank") or not row.get("reached_nodes"):
            continue
        rank = int(row["rank"])
        current = result.get(rank)
        if current is None or int(row["reached_nodes"]) > int(current["reached_nodes"]):
            result[rank] = row
    return result


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--resolution-csv",
        type=Path,
        default=Path("build/continuity-work/jump-resolution-status.csv"),
    )
    parser.add_argument(
        "--output",
        type=Path,
        default=Path("build/continuity-work/unresolved-jump-evidence.csv"),
    )
    return parser.parse_args()


def main() -> None:
    args = parse_args()
    root = args.resolution_csv.parent
    resolution_rows = read_rows(args.resolution_csv)
    envelopes = by_rank(root / "partial-open-bridge-envelopes.csv")
    relabelled = by_rank(root / "partial-open-relabelled-paths.csv")
    slsqp = by_rank(root / "partial-open-slsqp-projection-small-loose.csv")
    independent_projection = best_independent_projections(root)
    projection_profile = best_projection_profiles(root)
    bidirectional_continuation = best_bidirectional_continuations(root)
    invalid_bidirectional_continuation = invalid_bidirectional_continuations(root)
    bidirectional_path_audit = best_bidirectional_path_audits(root)
    worst_bidirectional_path_audit = worst_bidirectional_path_audits(root)
    saved_chord_repair = best_saved_chord_repairs(root)
    repaired_path_audit = best_repaired_path_audits(root)
    relabel_sensitivity = best_relabel_sensitivity(root)
    reachability = by_rank(root / "boundary-stack-residual-angle-reachability.csv")
    detour = by_rank(root / "boundary-stack-residual-angle-detour.csv")
    edge_path = by_rank(root / "boundary-stack-residual-angle-edge-path.csv")
    sequential_detour = best_sequential_detours(root)
    rank6_best = {6: max(
        read_rows(root / "boundary-stack-rank6-waypoint-path-extended.csv")
        or read_rows(root / "boundary-stack-rank6-waypoint-path.csv"),
        key=lambda row: int(row["segments"]),
    )}
    rank16_best = best_by_rank(
        root / "boundary-stack-residual-angle-waypoint-path-rank16-extended.csv",
        "segments",
    )
    final_repair = {
        **by_rank(root / "boundary-stack-final-segment-repair-rank6-smoke.csv"),
        **by_rank(root / "boundary-stack-final-segment-repair-rank16-smoke.csv"),
    }
    smooth_audit = by_rank(root / "smooth-waypoint-path-audit-256.csv") or by_rank(
        root / "smooth-waypoint-path-audit.csv"
    )
    midpoint_repair = best_midpoint_repairs(root)
    chord_projection = best_chord_projections(root)
    row_angle = single_row_as_rank(root / "boundary-stack-rank19-row-angle.csv", 19)
    contact = read_rows(root / "boundary-stack-rank19-contact-audit.csv")
    slack = read_rows(root / "boundary-stack-rank19-slack-sensitivity-local.csv")
    refined_slack = read_rows(root / "boundary-stack-rank19-refined-slack-threshold.csv")

    output_rows: list[dict[str, str]] = []
    for row in resolution_rows:
        if (
            row["threshold_status"] == "resolved-by-configuration-family"
            and row["configuration_path_status"] == "sampled-configuration-path"
        ):
            continue
        rank = int(row["rank"])
        if row["audit_status"] == "partial-open-bridge":
            positive, failures, next_step = partial_open_evidence(
                rank,
                envelopes,
                relabelled,
                slsqp,
                independent_projection,
                relabel_sensitivity,
                projection_profile,
                bidirectional_continuation,
                invalid_bidirectional_continuation,
                bidirectional_path_audit,
                worst_bidirectional_path_audit,
                saved_chord_repair,
                repaired_path_audit,
            )
        elif row["threshold_status"] == "endpoint-fit-only":
            positive, failures, next_step = endpoint_evidence(
                rank,
                row,
                reachability,
                detour,
                edge_path,
                sequential_detour,
                rank6_best,
                rank16_best,
                final_repair,
                smooth_audit,
                midpoint_repair,
                chord_projection,
            )
        elif rank == 19:
            positive, failures, next_step = rank19_evidence(
                row, row_angle, contact, slack, refined_slack
            )
        else:
            positive = row["note"]
            failures = ""
            next_step = row["next_step"]
        output_rows.append(
            {
                "rank": row["rank"],
                "k": row["k"],
                "source": row["source"],
                "bucket": f"{row['threshold_status']}/{row['configuration_path_status']}",
                "positive_evidence": positive,
                "failed_or_negative_evidence": failures,
                "next_step": next_step,
            }
        )

    args.output.parent.mkdir(parents=True, exist_ok=True)
    fieldnames = [
        "rank",
        "k",
        "source",
        "bucket",
        "positive_evidence",
        "failed_or_negative_evidence",
        "next_step",
    ]
    with args.output.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=fieldnames, lineterminator="\n")
        writer.writeheader()
        writer.writerows(output_rows)
    print(f"rows={len(output_rows)} output={args.output}")


if __name__ == "__main__":
    main()
