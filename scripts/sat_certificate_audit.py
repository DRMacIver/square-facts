#!/usr/bin/env python3
"""Summarize which committed SAT certificates still carry atlas provenance.

This is a proof-mining diagnostic.  It does not update the atlas and should not
be wired into the routine closure path.
"""

from __future__ import annotations

import argparse
import csv
import json
import signal
import sys
import time
from dataclasses import dataclass
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from atlas_bound_sources import (  # noqa: E402
    EdgeDemandCellCoverCertificate,
    LocalObstructionCellCoverCertificate,
    center_bound_upper,
    edge_demand_cell_cover_feasible,
    edge_demand_justified_by_direct_bounds,
    local_obstruction_cell_cover_feasible,
    local_obstruction_demands_justified,
)


@dataclass(frozen=True)
class SatAtlasRow:
    a: str
    b: str
    lower: int
    upper: int
    source: str


def certificate_name(source: str) -> str | None:
    prefix = "sat_certificate:"
    if not source.startswith(prefix):
        return None
    return source[len(prefix) :].split(":", 1)[0]


def read_sat_rows(path: Path) -> list[SatAtlasRow]:
    rows: list[SatAtlasRow] = []
    with path.open(newline="") as handle:
        for row in csv.DictReader(handle):
            source = row.get("upper_source") or ""
            if certificate_name(source) is None:
                continue
            rows.append(
                SatAtlasRow(
                    a=row["a"],
                    b=row["b"],
                    lower=int(row["lower"]),
                    upper=int(row["upper"]),
                    source=source,
                )
            )
    return rows


def lazy_counts(certificate: dict[str, object]) -> dict[str, int]:
    fields = {
        "atlas": "lazy_atlas_cuts",
        "rot": "lazy_rotated_box_cuts",
        "area": "lazy_triple_area_cuts",
        "squeeze": "lazy_distance_squeeze_cuts",
        "chain": "lazy_ordered_chain_cuts",
        "interval": "lazy_interval_center_cuts",
        "corner": "lazy_corner_sat_cuts",
        "orient": "lazy_orientation_cell_cuts",
        "obox": "lazy_orientation_box_cuts",
    }
    return {label: int(certificate.get(field, 0) or 0) for label, field in fields.items()}


def active_cut_labels(counts: dict[str, int]) -> str:
    active = [f"{label}={value}" for label, value in counts.items() if value]
    return ",".join(active) if active else "-"


def edge_demands(certificate: dict[str, object]) -> tuple[str, ...]:
    labels = []
    for raw in certificate.get("edge_constraints", []):
        if not isinstance(raw, str) or ":" not in raw:
            continue
        labels.append(raw.split(":", 1)[0])
    return tuple(labels)


def scaled_decimal(text: object, scale: int) -> int:
    return atlas_index(str(text), scale)


def check_edge_demand_status(
    certificate: dict[str, object],
    *,
    scale: int,
    timeout_seconds: int,
) -> str:
    demands = edge_demands(certificate)
    if not demands:
        return "-"
    candidate = EdgeDemandCellCoverCertificate(
        width=scaled_decimal(certificate["a"], scale),
        height=scaled_decimal(certificate["b"], scale),
        target=int(certificate["n"]),
        grid=scaled_decimal(certificate["grid"], scale),
        demands=demands,
    )
    justified = edge_demand_justified_by_direct_bounds(candidate, scale)
    started = time.monotonic()

    def alarm(_signum: int, _frame: object) -> None:
        raise TimeoutError

    previous_handler = signal.signal(signal.SIGALRM, alarm)
    signal.alarm(timeout_seconds)
    try:
        feasible = edge_demand_cell_cover_feasible(
            candidate.width,
            candidate.height,
            candidate.target,
            candidate.grid,
            scale,
            candidate.demands,
        )
    except TimeoutError:
        return f"timeout:{'direct' if justified else 'needs-atlas'}"
    finally:
        signal.alarm(0)
        signal.signal(signal.SIGALRM, previous_handler)

    elapsed = time.monotonic() - started
    status = "feasible" if feasible else "infeasible"
    source = "direct" if justified else "needs-atlas"
    return f"{status}:{source}:{elapsed:.1f}s"


def check_local_obstruction_status(
    certificate: dict[str, object],
    *,
    scale: int,
    timeout_seconds: int,
    use_chain: bool,
    use_direct_boxes: bool,
    use_direct_rotated_box_triples: bool,
    use_direct_rotated_boxes: bool,
    direct_rotated_box_direction_max: int,
    direct_rotated_box_directions: tuple[tuple[int, int], ...],
    use_center_interval: bool,
    center_interval_resolution_depth: int,
    center_interval_max_nodes: int,
    center_interval_conflict_size_max: int,
) -> str:
    candidate = LocalObstructionCellCoverCertificate(
        width=scaled_decimal(certificate["a"], scale),
        height=scaled_decimal(certificate["b"], scale),
        target=int(certificate["n"]),
        grid=scaled_decimal(certificate["grid"], scale),
        demands=edge_demands(certificate),
        use_chain=use_chain,
        use_direct_boxes=use_direct_boxes,
        use_direct_rotated_box_triples=use_direct_rotated_box_triples,
        use_direct_rotated_boxes=use_direct_rotated_boxes,
        direct_rotated_box_direction_max=direct_rotated_box_direction_max,
        direct_rotated_box_directions=direct_rotated_box_directions,
        use_center_interval=use_center_interval,
        center_interval_resolution_depth=center_interval_resolution_depth,
        center_interval_max_nodes=center_interval_max_nodes,
        center_interval_conflict_size_max=center_interval_conflict_size_max,
    )
    justified = local_obstruction_demands_justified(candidate, scale)
    started = time.monotonic()

    def alarm(_signum: int, _frame: object) -> None:
        raise TimeoutError

    previous_handler = signal.signal(signal.SIGALRM, alarm)
    signal.alarm(timeout_seconds)
    try:
        feasible = local_obstruction_cell_cover_feasible(
            candidate.width,
            candidate.height,
            candidate.target,
            candidate.grid,
            scale,
            candidate.demands,
            candidate.use_area,
            candidate.use_squeeze,
            candidate.use_chain,
            candidate.use_direct_boxes,
            candidate.use_direct_rotated_box_triples,
            candidate.use_direct_rotated_boxes,
            candidate.direct_rotated_box_direction_max,
            candidate.direct_rotated_box_directions,
            candidate.use_center_interval,
            candidate.center_interval_resolution_depth,
            candidate.center_interval_max_nodes,
            candidate.center_interval_conflict_size_max,
        )
    except TimeoutError:
        return f"timeout:{'direct' if justified else 'needs-atlas'}"
    finally:
        signal.alarm(0)
        signal.signal(signal.SIGALRM, previous_handler)

    elapsed = time.monotonic() - started
    status = "feasible" if feasible else "infeasible"
    source = "direct" if justified else "needs-atlas"
    return f"{status}:{source}:{elapsed:.1f}s"


def atlas_index(text: str, scale: int) -> int:
    value = round(float(text) * scale)
    if abs(float(text) * scale - value) > 1e-9:
        raise ValueError(f"{text!r} is not on the 1/{scale} grid")
    return value


def parse_directions(text: str) -> tuple[tuple[int, int], ...]:
    if not text:
        return ()
    directions = []
    for item in text.split(";"):
        parts = item.split(",")
        if len(parts) != 2:
            raise SystemExit("--local-direct-rotated-box-directions uses p,q;p,q")
        try:
            directions.append((int(parts[0]), int(parts[1])))
        except ValueError as error:
            raise SystemExit("rotated-box directions must be integer pairs") from error
    return tuple(directions)


def format_table(rows: list[list[str]]) -> str:
    widths = [max(len(row[column]) for row in rows) for column in range(len(rows[0]))]
    lines = []
    for index, row in enumerate(rows):
        line = "  ".join(value.ljust(widths[column]) for column, value in enumerate(row))
        lines.append(line.rstrip())
        if index == 0:
            lines.append("  ".join("-" * width for width in widths).rstrip())
    return "\n".join(lines)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--atlas", type=Path, default=Path("atlas/bounds.csv"))
    parser.add_argument("--cert-dir", type=Path, default=Path("sat/certificates"))
    parser.add_argument("--scale", type=int, default=100)
    parser.add_argument(
        "--check-edge-demand",
        action="store_true",
        help="also test whether edge-strip demands alone refute each certificate",
    )
    parser.add_argument(
        "--check-local-obstruction",
        action="store_true",
        help=(
            "also test whether pairwise cell compatibility plus local area and "
            "distance-squeeze triple obstructions refute each certificate"
        ),
    )
    parser.add_argument(
        "--edge-demand-timeout",
        type=int,
        default=45,
        help="per-certificate timeout in seconds for --check-edge-demand",
    )
    parser.add_argument(
        "--local-obstruction-timeout",
        type=int,
        default=45,
        help="per-certificate timeout in seconds for --check-local-obstruction",
    )
    parser.add_argument(
        "--local-use-chain",
        action="store_true",
        help="include ordered-chain cell obstructions in --check-local-obstruction",
    )
    parser.add_argument(
        "--local-use-direct-boxes",
        action="store_true",
        help=(
            "include translated axis-aligned box capacity constraints from "
            "direct upper-bound formulas in --check-local-obstruction"
        ),
    )
    parser.add_argument(
        "--local-use-direct-rotated-box-triples",
        action="store_true",
        help=(
            "include translated rotated box capacity constraints for triples "
            "from direct upper-bound closure in --check-local-obstruction"
        ),
    )
    parser.add_argument(
        "--local-use-direct-rotated-boxes",
        action="store_true",
        help=(
            "include translated rotated box capacity constraints from direct "
            "upper-bound formulas in --check-local-obstruction"
        ),
    )
    parser.add_argument(
        "--local-direct-rotated-box-direction-max",
        type=int,
        default=6,
        help="maximum primitive direction component for direct rotated boxes",
    )
    parser.add_argument(
        "--local-direct-rotated-box-directions",
        default="",
        help="semicolon-separated primitive directions p,q;p,q for direct rotated boxes",
    )
    parser.add_argument(
        "--local-use-center-interval",
        action="store_true",
        help=(
            "at full candidate size, use exact interval subdivision to reject "
            "center boxes with no pairwise-distance-realizing point choice"
        ),
    )
    parser.add_argument(
        "--local-center-interval-resolution-depth",
        type=int,
        default=8,
        help="subdivision resolution depth for --local-use-center-interval",
    )
    parser.add_argument(
        "--local-center-interval-max-nodes",
        type=int,
        default=50_000,
        help="node budget per center-interval check",
    )
    parser.add_argument(
        "--local-center-interval-conflict-size-max",
        type=int,
        default=0,
        help=(
            "after a full candidate is center-interval infeasible, try to learn "
            "an infeasible subset up to this size"
        ),
    )
    args = parser.parse_args()
    local_direct_rotated_box_directions = parse_directions(
        args.local_direct_rotated_box_directions
    )

    sat_rows = read_sat_rows(args.atlas)
    header = [
        "cell",
        "target",
        "upper",
        "center",
        "gap",
        "iters",
        "edge",
        "lazy-cuts",
    ]
    if args.check_edge_demand:
        header.append("edge-demand")
    if args.check_local_obstruction:
        header.append("local")
    header.append("certificate")
    table = [header]
    for row in sat_rows:
        name = certificate_name(row.source)
        if name is None:
            continue
        cert_path = args.cert_dir / name
        with cert_path.open() as handle:
            certificate = json.load(handle)
        i = atlas_index(row.a, args.scale)
        j = atlas_index(row.b, args.scale)
        center = center_bound_upper(i, j, args.scale)
        counts = lazy_counts(certificate)
        target = int(certificate.get("n", row.upper + 1))
        output_row = [
            f"{row.a}x{row.b}",
            str(target),
            str(row.upper),
            str(center),
            str(center - row.upper),
            str(certificate.get("cegar_iterations", "?")),
            str(len(certificate.get("edge_constraints", []))),
            active_cut_labels(counts),
        ]
        if args.check_edge_demand:
            output_row.append(
                check_edge_demand_status(
                    certificate,
                    scale=args.scale,
                    timeout_seconds=args.edge_demand_timeout,
                )
            )
        if args.check_local_obstruction:
            output_row.append(
                check_local_obstruction_status(
                    certificate,
                    scale=args.scale,
                    timeout_seconds=args.local_obstruction_timeout,
                    use_chain=args.local_use_chain,
                    use_direct_boxes=args.local_use_direct_boxes,
                    use_direct_rotated_box_triples=(
                        args.local_use_direct_rotated_box_triples
                    ),
                    use_direct_rotated_boxes=args.local_use_direct_rotated_boxes,
                    direct_rotated_box_direction_max=(
                        args.local_direct_rotated_box_direction_max
                    ),
                    direct_rotated_box_directions=local_direct_rotated_box_directions,
                    use_center_interval=args.local_use_center_interval,
                    center_interval_resolution_depth=(
                        args.local_center_interval_resolution_depth
                    ),
                    center_interval_max_nodes=args.local_center_interval_max_nodes,
                    center_interval_conflict_size_max=(
                        args.local_center_interval_conflict_size_max
                    ),
                )
            )
        output_row.append(name)
        table.append(output_row)

    print(format_table(table))


if __name__ == "__main__":
    main()
