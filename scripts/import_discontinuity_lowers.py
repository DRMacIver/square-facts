#!/usr/bin/env python3
"""Import improved N_max/S_max lower bounds from a discontinuity-search log.

The ``discontinuity-search`` tool (``tools/discontinuity_search``) logs an
interval-certified unit-square packing for every point it finds while tracing
the threshold curves ``T_k``.  A certified packing of ``k`` squares with centers
in ``[0, a] x [0, b]`` proves ``N_max(a, b) >= k`` (or, for contained packings,
``S_max(a, b) >= k``).  By monotonicity this also bounds the smallest grid cell
``(A, B)`` with ``A >= a`` and ``B >= b``.

This script scans a log directory, finds packings whose rounded-up grid cell
beats the current atlas lower bound, **re-validates each one with interval
arithmetic** using the tool's ``--recertify`` mode, and then writes the
accepted packings into the committed witness/certificate directories in exactly
the format the standard atlas importer (``read_certified_lowers`` /
``read_s_certified_lowers`` in ``scripts/atlas_bound_sources.py``) consumes.

It then runs the sanctioned ``make atlas-sources`` step so the bounds enter the
atlas through pure source-import + closure -- it never edits ``bounds.csv``
directly.  Use ``--no-import`` to only write the source files, or ``--dry-run``
to report improvements without writing anything.
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
import re
import subprocess
import sys
from dataclasses import dataclass
from decimal import ROUND_CEILING, Decimal
from pathlib import Path


@dataclass(frozen=True)
class Packing:
    a: float
    b: float
    squares: tuple
    contained: bool
    source: str
    min_margin: float | None
    origin: str  # file the packing came from, for provenance


def ceil_index(value: float, scale: int) -> int:
    """Smallest grid index ``i`` with ``i / scale >= value`` (float-noise safe).

    Rounds the value to 9 decimals first so that a coordinate that is really on
    the grid (but stored as ``0.7000000000000001``) does not spuriously round up
    a whole cell.
    """
    snapped = Decimal(str(round(value, 9)))
    return int((snapped * scale).to_integral_value(rounding=ROUND_CEILING))


def grid_string(index: int, scale: int) -> str:
    digits = len(str(scale)) - 1
    return f"{index / scale:.{digits}f}"


def read_atlas_lowers(path: Path) -> tuple[dict[tuple[int, int], int], int]:
    lowers: dict[tuple[int, int], int] = {}
    max_index = 0
    with path.open(newline="") as handle:
        for row in csv.DictReader(handle):
            i = int(row["a_index"])
            j = int(row["b_index"])
            lowers[(i, j)] = int(row["lower"])
            max_index = max(max_index, i, j)
    return lowers, max_index


def packing_from_record(record: dict, origin: str) -> Packing | None:
    squares = record.get("squares")
    if not isinstance(squares, list) or not squares:
        return None
    try:
        norm = tuple(
            (float(s["x"]), float(s["y"]), float(s["theta"])) for s in squares
        )
        a = float(record["a"])
        b = float(record["b"])
    except (KeyError, TypeError, ValueError):
        return None
    cert = record.get("cert") or {}
    margin = cert.get("min_margin_lower")
    if margin is None:
        margin = record.get("min_pair_margin")
    return Packing(
        a=a,
        b=b,
        squares=norm,
        contained=bool(record.get("contained", False)),
        source=str(record.get("source", "discontinuity")),
        min_margin=float(margin) if margin is not None else None,
        origin=origin,
    )


def collect_packings(log_dir: Path) -> list[Packing]:
    """Read every certified packing recorded under the log directory."""
    seen: set[tuple] = set()
    packings: list[Packing] = []

    def consider(record: dict, origin: str) -> None:
        packing = packing_from_record(record, origin)
        if packing is None:
            return
        key = (
            round(packing.a, 9),
            round(packing.b, 9),
            len(packing.squares),
            packing.squares[0],
        )
        if key in seen:
            return
        seen.add(key)
        packings.append(packing)

    for jsonl in sorted(log_dir.glob("**/packings.jsonl")):
        with jsonl.open() as handle:
            for line in handle:
                line = line.strip()
                if not line:
                    continue
                try:
                    consider(json.loads(line), str(jsonl))
                except json.JSONDecodeError:
                    continue
    for witness in sorted(log_dir.glob("**/witnesses/*.json")):
        try:
            consider(json.loads(witness.read_text()), str(witness))
        except json.JSONDecodeError:
            continue
    return packings


@dataclass
class Improvement:
    a_index: int
    b_index: int
    count: int
    packing: Packing


def find_improvements(
    packings: list[Packing],
    lowers: dict[tuple[int, int], int],
    scale: int,
    max_index: int,
) -> list[Improvement]:
    """Best improving packing per (unordered) grid cell."""
    best: dict[tuple[int, int], Improvement] = {}
    for packing in packings:
        count = len(packing.squares)
        a_index = ceil_index(packing.a, scale)
        b_index = ceil_index(packing.b, scale)
        if a_index > max_index or b_index > max_index:
            continue
        current = max(
            lowers.get((a_index, b_index), 0),
            lowers.get((b_index, a_index), 0),
        )
        if count <= current:
            continue
        cell = (min(a_index, b_index), max(a_index, b_index))
        candidate = Improvement(a_index, b_index, count, packing)
        existing = best.get(cell)
        if (
            existing is None
            or candidate.count > existing.count
            or (
                candidate.count == existing.count
                and (candidate.packing.min_margin or 0.0)
                > (existing.packing.min_margin or 0.0)
            )
        ):
            best[cell] = candidate
    return sorted(best.values(), key=lambda imp: (imp.a_index, imp.b_index))


def recertify(binary: Path, witness_path: Path) -> tuple[bool, float | None, int | None]:
    """Re-validate a witness with the tool's interval certifier."""
    result = subprocess.run(
        [str(binary), "--recertify", str(witness_path)],
        capture_output=True,
        text=True,
    )
    text = result.stdout + result.stderr
    valid = bool(re.search(r"valid=true", text)) and result.returncode == 0
    margin_match = re.search(r"min_margin_lower=([0-9.eE+\-]+)", text)
    pair_match = re.search(r"pair_count=(\d+)", text)
    margin = float(margin_match.group(1)) if margin_match else None
    pair_count = int(pair_match.group(1)) if pair_match else None
    return valid, margin, pair_count


def witness_value(packing: Packing) -> dict:
    return {
        "a": packing.a,
        "b": packing.b,
        "n": len(packing.squares),
        "source": f"discontinuity_import:{packing.source}",
        "contained": packing.contained,
        "valid": True,
        "max_overlap": 0.0,
        "min_pair_margin": packing.min_margin if packing.min_margin is not None else 0.0,
        "max_containment_violation": 0.0,
        "squares": [
            {"x": x, "y": y, "theta": theta} for (x, y, theta) in packing.squares
        ],
    }


def stem_for(imp: Improvement, scale: int) -> str:
    payload = json.dumps(
        [imp.a_index, imp.b_index, imp.count, imp.packing.squares], sort_keys=True
    )
    digest = hashlib.sha1(payload.encode()).hexdigest()[:8]
    a_label = grid_string(imp.a_index, scale).replace(".", "p")
    b_label = grid_string(imp.b_index, scale).replace(".", "p")
    return f"discontinuity-{a_label}x{b_label}-n{imp.count}-{digest}"


def write_sources(
    improvements: list[Improvement],
    *,
    scale: int,
    binary: Path,
    n_candidates: Path,
    n_certs: Path,
    s_candidates: Path,
    s_certs: Path,
    repo_root: Path,
) -> tuple[list[Path], list[Path]]:
    """Write witness + certificate files; returns (n_cert_paths, s_cert_paths)."""
    n_written: list[Path] = []
    s_written: list[Path] = []
    for imp in improvements:
        packing = imp.packing
        candidates_dir = s_candidates if packing.contained else n_candidates
        certs_dir = s_certs if packing.contained else n_certs
        candidates_dir.mkdir(parents=True, exist_ok=True)
        certs_dir.mkdir(parents=True, exist_ok=True)

        stem = stem_for(imp, scale)
        witness_path = candidates_dir / f"{stem}.json"
        witness_path.write_text(json.dumps(witness_value(packing), indent=2))

        valid, margin, pair_count = recertify(binary, witness_path)
        if not valid:
            print(
                f"  ! re-certification failed for cell "
                f"({imp.a_index},{imp.b_index}) n={imp.count}; skipping",
                file=sys.stderr,
            )
            witness_path.unlink(missing_ok=True)
            continue
        if margin is None:
            margin = packing.min_margin or 0.0

        try:
            witness_rel = witness_path.resolve().relative_to(repo_root).as_posix()
        except ValueError:
            witness_rel = str(witness_path)
        certificate = {
            "witness": witness_rel,
            "method": "interval_sat_inari_offgrid_recertified",
            "valid": True,
            "contained": packing.contained,
            "scale": scale,
            "a": grid_string(imp.a_index, scale),
            "b": grid_string(imp.b_index, scale),
            "a_index": imp.a_index,
            "b_index": imp.b_index,
            "n": imp.count,
            "source": witness_value(packing)["source"],
            "square_count": imp.count,
            "pair_count": pair_count if pair_count is not None else imp.count * (imp.count - 1) // 2,
            "min_margin_lower": margin,
            "witness_a": packing.a,
            "witness_b": packing.b,
        }
        cert_path = certs_dir / f"{stem}.cert.json"
        cert_path.write_text(json.dumps(certificate, indent=2))
        if packing.contained:
            s_written.append(cert_path)
        else:
            n_written.append(cert_path)
        print(
            f"  + {'S_max' if packing.contained else 'N_max'} >= {imp.count} at "
            f"cell ({imp.a_index},{imp.b_index}) "
            f"[{grid_string(imp.a_index, scale)} x {grid_string(imp.b_index, scale)}], "
            f"margin>={margin:.6g}  ->  {cert_path.name}"
        )
    return n_written, s_written


def parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("log_dir", type=Path, help="discontinuity-search --log-dir")
    p.add_argument("--atlas", type=Path, default=Path("atlas/bounds.csv"))
    p.add_argument("--s-atlas", type=Path, default=Path("atlas/s_bounds.csv"))
    p.add_argument("--scale", type=int, default=100)
    p.add_argument(
        "--bin",
        type=Path,
        default=Path("target/release/discontinuity-search"),
        help="discontinuity-search binary used to re-certify witnesses",
    )
    p.add_argument("--candidates-dir", type=Path, default=Path("witnesses/candidates"))
    p.add_argument("--cert-dir", type=Path, default=Path("witnesses/certificates"))
    p.add_argument("--s-candidates-dir", type=Path, default=Path("s_witnesses/candidates"))
    p.add_argument("--s-cert-dir", type=Path, default=Path("s_witnesses/certificates"))
    p.add_argument(
        "--dry-run",
        action="store_true",
        help="report improvements without writing files or importing",
    )
    p.add_argument(
        "--no-import",
        action="store_true",
        help="write source files but do not run 'make atlas-sources'",
    )
    return p


def main(argv: list[str] | None = None) -> int:
    args = parser().parse_args(argv)
    repo_root = Path.cwd().resolve()

    if not args.log_dir.exists():
        print(f"log directory not found: {args.log_dir}", file=sys.stderr)
        return 2
    if not args.dry_run and not args.bin.exists():
        print(
            f"re-certification binary not found: {args.bin}\n"
            "build it with: cargo build --release -p discontinuity-search",
            file=sys.stderr,
        )
        return 2

    lowers, max_index = read_atlas_lowers(args.atlas)
    # S_max bounds are tracked in a separate atlas; merge for cell lookups so a
    # contained packing is compared against the S atlas, not the N atlas.
    s_lowers: dict[tuple[int, int], int] = {}
    if args.s_atlas.exists():
        s_lowers, s_max = read_atlas_lowers(args.s_atlas)
        max_index = max(max_index, s_max)

    packings = collect_packings(args.log_dir)
    print(f"read {len(packings)} distinct certified packings from {args.log_dir}")

    n_packings = [p for p in packings if not p.contained]
    s_packings = [p for p in packings if p.contained]
    improvements = find_improvements(n_packings, lowers, args.scale, max_index)
    improvements += find_improvements(s_packings, s_lowers, args.scale, max_index)
    improvements.sort(key=lambda imp: (imp.packing.contained, imp.a_index, imp.b_index))

    if not improvements:
        print("no improved lower bounds found; atlas already covers this log.")
        return 0

    print(f"found {len(improvements)} improving grid cells:")
    if args.dry_run:
        for imp in improvements:
            kind = "S_max" if imp.packing.contained else "N_max"
            print(
                f"  {kind} >= {imp.count} at cell ({imp.a_index},{imp.b_index}) "
                f"[{grid_string(imp.a_index, args.scale)} x "
                f"{grid_string(imp.b_index, args.scale)}] "
                f"from witness ({imp.packing.a:.6f}, {imp.packing.b:.6f})"
            )
        print("dry run: no files written.")
        return 0

    n_written, s_written = write_sources(
        improvements,
        scale=args.scale,
        binary=args.bin,
        n_candidates=args.candidates_dir,
        n_certs=args.cert_dir,
        s_candidates=args.s_candidates_dir,
        s_certs=args.s_cert_dir,
        repo_root=repo_root,
    )
    print(
        f"wrote {len(n_written)} N_max and {len(s_written)} S_max certificate(s)."
    )

    if not (n_written or s_written):
        print("nothing re-certified; atlas not updated.")
        return 0

    if args.no_import:
        print("--no-import set: run 'make atlas-sources' to fold these into the atlas.")
        return 0

    print("importing into the atlas via 'make atlas-sources' ...")
    completed = subprocess.run(["make", "atlas-sources"])
    return completed.returncode


if __name__ == "__main__":
    raise SystemExit(main())
