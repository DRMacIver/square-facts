#!/usr/bin/env python3
"""Run repeated random packing searches against high-gap atlas entries."""

from __future__ import annotations

import argparse
import csv
import json
import random
import shutil
import subprocess
import sys
from dataclasses import dataclass
from datetime import datetime
from pathlib import Path


@dataclass(frozen=True)
class AtlasRow:
    a: str
    b: str
    a_index: int
    b_index: int
    lower: int
    upper: int
    gap: int


@dataclass(frozen=True)
class AtlasMetrics:
    resolved: int
    total_gap: int
    max_gap: int


@dataclass(frozen=True)
class CommandResult:
    returncode: int
    stdout: str
    stderr: str


@dataclass(frozen=True)
class SearchOutcome:
    best_n: int | None
    best_witness: Path | None
    attempts: tuple[str, ...]


REPORT_FIELDS = [
    "run_id",
    "trial",
    "seed",
    "selected_a",
    "selected_b",
    "selected_lower",
    "selected_upper",
    "selected_gap",
    "target_n",
    "tighten_objective",
    "search_attempts",
    "search_valid",
    "raw_certified",
    "raw_a",
    "raw_b",
    "raw_margin",
    "raw_resolved_delta",
    "raw_total_gap_delta",
    "tight_certified",
    "tight_a",
    "tight_b",
    "tight_margin",
    "total_resolved_delta",
    "total_gap_delta",
    "final_resolved",
    "final_total_gap",
    "final_max_gap",
    "raw_witness",
    "raw_certificate",
    "tight_witness",
    "tight_certificate",
    "notes",
]


def read_atlas(path: Path) -> list[AtlasRow]:
    with path.open(newline="") as file:
        return [
            AtlasRow(
                a=row["a"],
                b=row["b"],
                a_index=int(row["a_index"]),
                b_index=int(row["b_index"]),
                lower=int(row["lower"]),
                upper=int(row["upper"]),
                gap=int(row["gap"]),
            )
            for row in csv.DictReader(file)
        ]


def atlas_metrics(rows: list[AtlasRow]) -> AtlasMetrics:
    gaps = [row.gap for row in rows]
    return AtlasMetrics(
        resolved=sum(1 for gap in gaps if gap == 0),
        total_gap=sum(gaps),
        max_gap=max(gaps, default=0),
    )


def pareto_maximal_by_gap(rows: list[AtlasRow]) -> list[AtlasRow]:
    groups: dict[int, list[AtlasRow]] = {}
    for row in rows:
        groups.setdefault(row.gap, []).append(row)

    maximal: list[AtlasRow] = []
    for group in groups.values():
        group.sort(key=lambda row: (-row.a_index, -row.b_index))
        max_b_seen = -1
        for row in group:
            if row.b_index > max_b_seen:
                maximal.append(row)
                max_b_seen = row.b_index
    return maximal


def choose_target(
    rng: random.Random,
    rows: list[AtlasRow],
    candidate_pool: int,
    min_gap: int,
    target_step: int,
    max_target_n: int | None,
    maximal_by_gap: bool,
) -> AtlasRow:
    def eligible(row: AtlasRow, gap_floor: int) -> bool:
        if row.gap < gap_floor or row.lower >= row.upper:
            return False
        target_n = min(row.lower + target_step, row.upper)
        return max_target_n is None or target_n <= max_target_n

    unresolved = [row for row in rows if eligible(row, min_gap)]
    if not unresolved:
        unresolved = [row for row in rows if eligible(row, 1)]
    if not unresolved:
        if max_target_n is None:
            raise SystemExit("atlas has no unresolved rows")
        raise SystemExit(f"atlas has no unresolved rows with target <= {max_target_n}")
    if maximal_by_gap:
        unresolved = pareto_maximal_by_gap(unresolved)
    unresolved.sort(key=lambda row: (row.gap, row.upper, row.lower), reverse=True)
    pool = unresolved[:candidate_pool]
    weights = [row.gap * row.gap for row in pool]
    return rng.choices(pool, weights=weights, k=1)[0]


def run_command(command: list[str], timeout: float | None = None) -> CommandResult:
    process = subprocess.run(
        command,
        text=True,
        capture_output=True,
        timeout=timeout,
        check=False,
    )
    return CommandResult(process.returncode, process.stdout, process.stderr)


def load_candidate(path: Path) -> dict[str, object] | None:
    if not path.exists():
        return None
    with path.open() as file:
        return json.load(file)


def load_certificate(path: Path) -> dict[str, object] | None:
    if not path.exists():
        return None
    with path.open() as file:
        return json.load(file)


def path_text(path: Path | None) -> str:
    return "" if path is None else str(path)


def write_report_header(path: Path) -> None:
    if path.exists():
        return
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", newline="") as file:
        writer = csv.DictWriter(file, fieldnames=REPORT_FIELDS, lineterminator="\n")
        writer.writeheader()


def append_report_row(path: Path, row: dict[str, object]) -> None:
    with path.open("a", newline="") as file:
        writer = csv.DictWriter(file, fieldnames=REPORT_FIELDS, lineterminator="\n")
        writer.writerow({field: row.get(field, "") for field in REPORT_FIELDS})


def slug_decimal(text: str) -> str:
    return text.replace(".", "p")


def run_atlas(args: argparse.Namespace) -> CommandResult:
    return run_command(
        [
            str(args.python),
            "scripts/bounds_atlas.py",
            "--atlas-path",
            str(args.atlas_path),
            "--report-dir",
            str(args.report_dir),
            "--cert-dir",
            str(args.cert_dir),
            "--d-max",
            str(args.d_max),
            "--exact-d-max",
            str(args.exact_d_max),
        ],
        timeout=args.atlas_timeout,
    )


def certify(
    certifier: Path,
    witness: Path,
    certificate: Path,
    timeout: float | None,
) -> tuple[bool, float | None, str]:
    result = run_command(
        [str(certifier), str(witness), "--cert-out", str(certificate)],
        timeout=timeout,
    )
    raw = load_certificate(certificate)
    if result.returncode != 0 or not raw or not raw.get("valid"):
        return False, None, result.stderr.strip() or result.stdout.strip()
    return True, float(raw["min_margin_lower"]), ""


def maybe_run_atlas(args: argparse.Namespace) -> tuple[AtlasMetrics, str]:
    result = run_atlas(args)
    if result.returncode != 0:
        return atlas_metrics(read_atlas(args.atlas_path)), (
            result.stderr.strip() or result.stdout.strip()
        )
    return atlas_metrics(read_atlas(args.atlas_path)), ""


def campaign_paths(
    args: argparse.Namespace,
    trial: int,
    row: AtlasRow,
    target_n: int,
) -> tuple[Path, Path, Path, Path]:
    stem = (
        f"campaign-{args.run_id}-t{trial:03d}-"
        f"{slug_decimal(row.a)}x{slug_decimal(row.b)}-n{target_n}"
    )
    raw_witness = args.witness_dir / "candidates" / f"{stem}-raw.json"
    raw_cert = args.cert_dir / f"{stem}-raw.cert.json"
    tight_witness = args.witness_dir / "candidates" / f"{stem}-tight.json"
    tight_cert = args.cert_dir / f"{stem}-tight.cert.json"
    return raw_witness, raw_cert, tight_witness, tight_cert


def attempt_search(
    args: argparse.Namespace,
    row: AtlasRow,
    trial: int,
    seed: int,
    n: int,
) -> tuple[bool, Path, str]:
    temp_witness = (
        args.temp_dir
        / f"campaign-{args.run_id}-t{trial:03d}-{slug_decimal(row.a)}x{slug_decimal(row.b)}-n{n}.json"
    )
    if temp_witness.exists():
        temp_witness.unlink()
    result = run_command(
        [
            str(args.search_bin),
            "--a",
            row.a,
            "--b",
            row.b,
            "--n",
            str(n),
            "--seconds",
            str(args.search_seconds),
            "--seed",
            str(seed + n),
            "--out",
            str(temp_witness),
        ],
        timeout=args.search_seconds + args.command_slack,
    )
    candidate = load_candidate(temp_witness)
    valid = bool(result.returncode == 0 and candidate and candidate.get("valid"))
    if valid:
        return True, temp_witness, f"{n}:found"
    note = "nonzero" if result.returncode != 0 else "miss"
    return False, temp_witness, f"{n}:{note}"


def search_gap(
    args: argparse.Namespace,
    row: AtlasRow,
    trial: int,
    seed: int,
) -> SearchOutcome:
    low = row.lower + args.target_step
    high = row.upper
    if args.max_target_n is not None:
        high = min(high, args.max_target_n)
    if low > high:
        return SearchOutcome(None, None, ())

    attempts: list[str] = []
    best_n: int | None = None
    best_witness: Path | None = None
    tried: set[int] = set()

    def try_n(n: int) -> bool:
        nonlocal best_n, best_witness
        tried.add(n)
        valid, witness, note = attempt_search(args, row, trial, seed, n)
        attempts.append(note)
        if valid and (best_n is None or n > best_n):
            best_n = n
            best_witness = witness
        return valid

    if args.target_strategy == "lower-plus-one":
        try_n(low)
        return SearchOutcome(best_n, best_witness, tuple(attempts))

    left = low
    right = high
    while left <= right:
        mid = (left + right + 1) // 2
        if try_n(mid):
            left = mid + 1
        else:
            right = mid - 1

    if best_n is None and low not in tried:
        try_n(low)

    return SearchOutcome(best_n, best_witness, tuple(attempts))


def run_trial(args: argparse.Namespace, rng: random.Random, trial: int) -> dict[str, object]:
    rows_before = read_atlas(args.atlas_path)
    metrics_before = atlas_metrics(rows_before)
    row = choose_target(
        rng,
        rows_before,
        args.candidate_pool,
        args.min_gap,
        args.target_step,
        args.max_target_n,
        args.maximal_by_gap,
    )
    seed = args.seed + trial
    args.cert_dir.mkdir(parents=True, exist_ok=True)
    args.temp_dir.mkdir(parents=True, exist_ok=True)

    notes: list[str] = []
    report: dict[str, object] = {
        "run_id": args.run_id,
        "trial": trial,
        "seed": seed,
        "selected_a": row.a,
        "selected_b": row.b,
        "selected_lower": row.lower,
        "selected_upper": row.upper,
        "selected_gap": row.gap,
    }

    search = search_gap(args, row, trial, seed)
    target_n = search.best_n if search.best_n is not None else min(
        row.lower + args.target_step,
        row.upper if args.max_target_n is None else min(row.upper, args.max_target_n),
    )
    report["target_n"] = target_n
    report["tighten_objective"] = args.tighten_objective
    report["search_attempts"] = " ".join(search.attempts)
    search_valid = search.best_witness is not None
    report["search_valid"] = search_valid
    if not search_valid:
        notes.append("search_no_valid_candidate")
        final_metrics = atlas_metrics(read_atlas(args.atlas_path))
        report.update(
            {
                "raw_certified": False,
                "tight_certified": False,
                "total_resolved_delta": final_metrics.resolved - metrics_before.resolved,
                "total_gap_delta": metrics_before.total_gap - final_metrics.total_gap,
                "final_resolved": final_metrics.resolved,
                "final_total_gap": final_metrics.total_gap,
                "final_max_gap": final_metrics.max_gap,
                "notes": ";".join(notes),
            }
        )
        return report

    raw_witness, raw_cert, tight_witness, tight_cert = campaign_paths(
        args, trial, row, target_n
    )
    raw_witness.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(search.best_witness, raw_witness)
    raw = load_candidate(raw_witness)
    report["raw_witness"] = raw_witness
    report["raw_a"] = raw.get("a", "") if raw else ""
    report["raw_b"] = raw.get("b", "") if raw else ""

    raw_certified, raw_margin, cert_note = certify(
        args.certifier_bin,
        raw_witness,
        raw_cert,
        args.cert_timeout,
    )
    report["raw_certified"] = raw_certified
    report["raw_margin"] = "" if raw_margin is None else f"{raw_margin:.12g}"
    if raw_certified:
        report["raw_certificate"] = raw_cert
        metrics_after_raw, atlas_note = maybe_run_atlas(args)
        if atlas_note:
            notes.append("raw_atlas_failed")
            notes.append(atlas_note)
    else:
        notes.append("raw_cert_failed")
        if cert_note:
            notes.append(cert_note)
        metrics_after_raw = atlas_metrics(read_atlas(args.atlas_path))
    report["raw_resolved_delta"] = metrics_after_raw.resolved - metrics_before.resolved
    report["raw_total_gap_delta"] = metrics_before.total_gap - metrics_after_raw.total_gap

    tighten = run_command(
        [
            str(args.tighten_bin),
            str(raw_witness),
            "--seconds",
            str(args.tighten_seconds),
            "--seed",
            str(seed),
            "--objective",
            args.tighten_objective,
            "--out",
            str(tight_witness),
        ],
        timeout=args.tighten_seconds + args.command_slack,
    )
    tight = load_candidate(tight_witness)
    if tighten.returncode != 0 or not tight or not tight.get("valid"):
        notes.append("tighten_failed")
        final_metrics = atlas_metrics(read_atlas(args.atlas_path))
        report.update(
            {
                "tight_certified": False,
                "total_resolved_delta": final_metrics.resolved - metrics_before.resolved,
                "total_gap_delta": metrics_before.total_gap - final_metrics.total_gap,
                "final_resolved": final_metrics.resolved,
                "final_total_gap": final_metrics.total_gap,
                "final_max_gap": final_metrics.max_gap,
                "notes": ";".join(notes),
            }
        )
        return report

    report["tight_witness"] = tight_witness
    report["tight_a"] = tight.get("a", "")
    report["tight_b"] = tight.get("b", "")
    tight_certified, tight_margin, cert_note = certify(
        args.certifier_bin,
        tight_witness,
        tight_cert,
        args.cert_timeout,
    )
    report["tight_certified"] = tight_certified
    report["tight_margin"] = "" if tight_margin is None else f"{tight_margin:.12g}"
    if tight_certified:
        report["tight_certificate"] = tight_cert
        final_metrics, atlas_note = maybe_run_atlas(args)
        if atlas_note:
            notes.append("tight_atlas_failed")
            notes.append(atlas_note)
    else:
        notes.append("tight_cert_failed")
        if cert_note:
            notes.append(cert_note)
        final_metrics = atlas_metrics(read_atlas(args.atlas_path))

    report["total_resolved_delta"] = final_metrics.resolved - metrics_before.resolved
    report["total_gap_delta"] = metrics_before.total_gap - final_metrics.total_gap
    report["final_resolved"] = final_metrics.resolved
    report["final_total_gap"] = final_metrics.total_gap
    report["final_max_gap"] = final_metrics.max_gap
    report["notes"] = ";".join(notes)
    return report


def default_run_id() -> str:
    return datetime.now().strftime("%Y%m%d-%H%M%S")


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser()
    parser.add_argument("--trials", type=int, default=100)
    parser.add_argument("--search-seconds", type=float, default=2.0)
    parser.add_argument("--tighten-seconds", type=float, default=1.0)
    parser.add_argument(
        "--tighten-objective",
        choices=["area", "width", "height", "max-side"],
        default="area",
    )
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--run-id", default=default_run_id())
    parser.add_argument("--candidate-pool", type=int, default=2000)
    parser.add_argument("--min-gap", type=int, default=5)
    parser.add_argument("--target-step", type=int, default=1)
    parser.add_argument("--max-target-n", type=int)
    parser.add_argument(
        "--allow-nonmaximal-targets",
        action="store_false",
        dest="maximal_by_gap",
        help="sample all eligible rows instead of Pareto-maximal rows within each gap",
    )
    parser.set_defaults(maximal_by_gap=True)
    parser.add_argument(
        "--target-strategy",
        choices=["binary", "lower-plus-one"],
        default="lower-plus-one",
    )
    parser.add_argument("--atlas-path", type=Path, default=Path("atlas/bounds.csv"))
    parser.add_argument("--report-dir", type=Path, default=Path("build/atlas"))
    parser.add_argument("--witness-dir", type=Path, default=Path("witnesses"))
    parser.add_argument("--cert-dir", type=Path, default=Path("witnesses/certificates"))
    parser.add_argument("--campaign-dir", type=Path, default=Path("witnesses/campaigns"))
    parser.add_argument("--temp-dir", type=Path, default=Path("build/search-campaign"))
    parser.add_argument("--report-path", type=Path)
    parser.add_argument("--python", type=Path, default=Path(".venv/bin/python"))
    parser.add_argument("--search-bin", type=Path, default=Path("target/release/packing-search"))
    parser.add_argument("--tighten-bin", type=Path, default=Path("target/release/tighten-packing"))
    parser.add_argument("--certifier-bin", type=Path, default=Path("target/release/certify-packing"))
    parser.add_argument("--d-max", type=int, default=500)
    parser.add_argument("--exact-d-max", type=int, default=100)
    parser.add_argument("--atlas-timeout", type=float, default=120.0)
    parser.add_argument("--cert-timeout", type=float, default=60.0)
    parser.add_argument("--command-slack", type=float, default=20.0)
    args = parser.parse_args()
    if args.trials < 1:
        raise SystemExit("--trials must be positive")
    if args.search_seconds <= 0 or args.tighten_seconds <= 0:
        raise SystemExit("search and tighten budgets must be positive")
    if args.target_step < 1:
        raise SystemExit("--target-step must be positive")
    if args.report_path is None:
        args.report_path = args.campaign_dir / f"{args.run_id}.csv"
    return args


def main() -> None:
    args = parse_args()
    rng = random.Random(args.seed)
    write_report_header(args.report_path)

    for trial in range(1, args.trials + 1):
        row = run_trial(args, rng, trial)
        append_report_row(args.report_path, row)
        print(
            "trial {trial}/{trials}: {a}x{b} target {n}, "
            "search_valid={valid}, raw_certified={raw}, tight_certified={tight}, "
            "resolved_delta={resolved_delta}, gap_delta={gap_delta}, final_resolved={resolved}".format(
                trial=trial,
                trials=args.trials,
                a=row["selected_a"],
                b=row["selected_b"],
                n=row["target_n"],
                valid=row.get("search_valid"),
                raw=row.get("raw_certified", False),
                tight=row.get("tight_certified", False),
                resolved_delta=row.get("total_resolved_delta", 0),
                gap_delta=row.get("total_gap_delta", 0),
                resolved=row.get("final_resolved", ""),
            ),
            flush=True,
        )

    print(f"wrote campaign report {args.report_path}")


if __name__ == "__main__":
    try:
        main()
    except subprocess.TimeoutExpired as error:
        print(f"command timed out: {error.cmd}", file=sys.stderr)
        raise
