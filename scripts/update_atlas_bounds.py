#!/usr/bin/env python3
"""One-off bound import/recomputation for the persistent atlases.

This is the opt-in place for explicit atlas bound updates.  Do not move this
work into ``scripts/bounds_atlas.py`` or the routine ``make atlas`` target.

This script deliberately does not run consistency propagation.  It only updates
the persisted CSV rows with explicitly requested direct bounds or committed
source bounds, using ``atlas_bound_sources`` for the actual bound calculations
and imports.  Run ``make atlas`` afterwards to close the atlases under the
consistency rules.
"""

from __future__ import annotations

import argparse
from pathlib import Path

from atlas_bound_sources import (
    BoundSourceConfig,
    build_lower_tables,
    center_bound_upper,
    contained_grid_lower,
    contained_upper_bound,
    initial_lower_bound,
    read_n_axis_zigzag_lowers,
    read_n_boundary_stack_lowers,
    read_n_layered_row_lowers,
    read_n_one_sided_boundary_lowers,
    read_n_quadratic_axis_zigzag_lowers,
    read_n_separated_sum_lowers,
    read_certified_lowers,
    read_rotated_witness_subset_lowers,
    read_shifted_s_square_threshold_n_uppers,
    read_s_certified_lowers,
    read_s_literature_thresholds,
    read_s_sat_upper_certificates,
    read_s_unavoidable_uppers,
    read_s_witness_bounds,
    read_sat_upper_certificates,
    sum_of_two_squares,
    upper_bound,
)
from bounds_atlas import (
    AtlasRow,
    merge_row,
    read_existing_atlas,
    write_rows,
)


def upper_source_is_sat_derived(
    source: str,
    existing: dict[tuple[int, int], AtlasRow],
    *,
    seen: set[tuple[int, int]] | None = None,
) -> bool:
    if source.startswith("sat_certificate:"):
        return True
    if not source.startswith("symmetry:"):
        return False
    try:
        i_text, j_text = source.split(":", 1)[1].split(",", 1)
        key = (int(i_text), int(j_text))
    except ValueError:
        return False
    if seen is None:
        seen = set()
    if key in seen:
        return False
    referenced = existing.get(key)
    if referenced is None:
        return False
    seen.add(key)
    return upper_source_is_sat_derived(
        referenced.upper_source,
        existing,
        seen=seen,
    )


def prefer_direct_upper_source_over_sat(
    row: AtlasRow,
    candidate: AtlasRow,
    existing: dict[tuple[int, int], AtlasRow],
) -> bool:
    if candidate.upper != row.upper:
        return False
    if candidate.upper_source == row.upper_source:
        return False
    if candidate.upper_source.startswith("sat_certificate:"):
        return False
    if not upper_source_is_sat_derived(row.upper_source, existing):
        return False
    row.upper_source = candidate.upper_source
    return True


def parser() -> argparse.ArgumentParser:
    argument_parser = argparse.ArgumentParser(
        description="Update atlas CSVs with explicit non-propagation bounds."
    )
    argument_parser.add_argument(
        "--atlas-path", type=Path, default=Path("atlas/bounds.csv")
    )
    argument_parser.add_argument(
        "--s-atlas-path", type=Path, default=Path("atlas/s_bounds.csv")
    )
    argument_parser.add_argument("--scale", type=int, default=100)
    argument_parser.add_argument("--max-index", type=int, default=500)
    argument_parser.add_argument(
        "--only-n-cell",
        help=(
            "only update one N atlas cell, formatted as i,j atlas indices; "
            "useful for checking a single expensive bound-family certificate"
        ),
    )
    argument_parser.add_argument("--d-max", type=int, default=500)
    argument_parser.add_argument("--exact-d-max", type=int, default=500)
    argument_parser.add_argument(
        "--cert-dir", type=Path, default=Path("witnesses/certificates")
    )
    argument_parser.add_argument(
        "--sat-cert-dir", type=Path, default=Path("sat/certificates")
    )
    argument_parser.add_argument(
        "--s-sat-cert-dir", type=Path, default=Path("s_witnesses/sat_certificates")
    )
    argument_parser.add_argument(
        "--s-witness-manifest",
        type=Path,
        default=Path("s_witnesses/kingbird/manifest.csv"),
    )
    argument_parser.add_argument(
        "--s-thresholds-path",
        type=Path,
        default=Path("s_witnesses/literature_thresholds.csv"),
    )
    argument_parser.add_argument(
        "--s-cert-dir", type=Path, default=Path("s_witnesses/certificates")
    )
    argument_parser.add_argument(
        "--s-unavoidable-cert-dir",
        type=Path,
        default=Path("s_witnesses/unavoidable"),
    )
    argument_parser.add_argument(
        "--direct-lowers",
        action="store_true",
        help="recompute cheap direct lower bounds for N_max and S_max",
    )
    argument_parser.add_argument(
        "--direct-bounds",
        action="store_true",
        help="recompute cheap direct lower and upper bounds for N_max and S_max",
    )
    argument_parser.add_argument(
        "--source-bounds",
        action="store_true",
        help="import committed witness, certificate, SAT, and literature bounds",
    )
    argument_parser.add_argument(
        "--rotated-witness-lowers",
        action="store_true",
        help="import lower bounds from rotated projection boxes of committed N witnesses",
    )
    argument_parser.add_argument(
        "--n-boundary-lowers",
        action="store_true",
        help="derive N_max lower bounds from one-sided boundary rows and shifted N packings",
    )
    argument_parser.add_argument(
        "--n-boundary-stack-lowers",
        action="store_true",
        help="derive N_max lower bounds from stacked boundary rows and shifted N packings",
    )
    argument_parser.add_argument(
        "--n-separated-sum-lowers",
        action="store_true",
        help="derive N_max lower bounds by joining N packings with a sqrt(2) gap",
    )
    argument_parser.add_argument(
        "--n-layered-row-lowers",
        action="store_true",
        help="import explicit rational-offset layered-row N_max lower bounds",
    )
    argument_parser.add_argument(
        "--n-axis-zigzag-lowers",
        action="store_true",
        help="import same-orientation alternating-axis zigzag N_max lower bounds",
    )
    argument_parser.add_argument(
        "--n-quadratic-axis-zigzag-lowers",
        action="store_true",
        help=(
            "import non-Pythagorean alternating-axis zigzag N_max lower bounds "
            "checked exactly in quadratic fields"
        ),
    )
    argument_parser.add_argument(
        "--bound-families",
        action="store_true",
        help="recompute expensive lattice lower tables and cell-cover upper bounds",
    )
    return argument_parser


def parse_only_n_cell(text: str | None) -> tuple[int, int] | None:
    if text is None:
        return None
    parts = text.split(",")
    if len(parts) != 2:
        raise SystemExit("--only-n-cell must be formatted as i,j")
    try:
        return int(parts[0]), int(parts[1])
    except ValueError as error:
        raise SystemExit("--only-n-cell must contain integer atlas indices") from error


def make_config(args: argparse.Namespace) -> BoundSourceConfig:
    return BoundSourceConfig(
        scale=args.scale,
        max_index=args.max_index,
        d_max=args.d_max,
        exact_d_max=args.exact_d_max,
        atlas_path=args.atlas_path,
        s_atlas_path=args.s_atlas_path,
        cert_dir=args.cert_dir,
        sat_cert_dir=args.sat_cert_dir,
        s_sat_cert_dir=args.s_sat_cert_dir,
        s_witness_manifest=args.s_witness_manifest,
        s_thresholds_path=args.s_thresholds_path,
        s_cert_dir=args.s_cert_dir,
        s_unavoidable_cert_dir=args.s_unavoidable_cert_dir,
    )


def seeded_n_row(existing: AtlasRow | None, i: int, j: int, scale: int) -> AtlasRow:
    if existing is not None:
        return existing
    return AtlasRow(
        a_index=i,
        b_index=j,
        lower=0,
        upper=center_bound_upper(i, j, scale),
        lower_source="unseeded",
        upper_source="center_bound_seed",
    )


def seeded_s_row(existing: AtlasRow | None, i: int, j: int, scale: int) -> AtlasRow:
    if existing is not None:
        return existing
    lower, lower_source = contained_grid_lower(i, j, scale)
    upper, upper_source = contained_upper_bound(i, j, scale)
    return AtlasRow(
        a_index=i,
        b_index=j,
        lower=lower,
        upper=upper,
        lower_source=lower_source,
        upper_source=upper_source,
    )


def main() -> None:
    args = parser().parse_args()
    only_n_cell = parse_only_n_cell(args.only_n_cell)
    if not (
        args.direct_lowers
        or args.direct_bounds
        or args.source_bounds
        or args.rotated_witness_lowers
        or args.n_boundary_lowers
        or args.n_boundary_stack_lowers
        or args.n_separated_sum_lowers
        or args.n_layered_row_lowers
        or args.n_axis_zigzag_lowers
        or args.n_quadratic_axis_zigzag_lowers
        or args.bound_families
    ):
        raise SystemExit(
            "choose at least one of --direct-lowers, --direct-bounds, "
            "--source-bounds, --rotated-witness-lowers, --n-boundary-lowers, "
            "--n-boundary-stack-lowers, --n-separated-sum-lowers, "
            "--n-layered-row-lowers, --n-axis-zigzag-lowers, "
            "--n-quadratic-axis-zigzag-lowers, or --bound-families"
        )
    config = make_config(args)
    n_existing = read_existing_atlas(config.atlas_path)
    s_existing = read_existing_atlas(config.s_atlas_path)

    lower_family = None
    lower_family_source = None
    if args.bound_families and only_n_cell is None:
        reps = sum_of_two_squares(config.d_max)
        lower_family, lower_family_source = build_lower_tables(config, reps)

    certified_lowers = {}
    rotated_witness_lowers = {}
    n_boundary_lowers = {}
    n_boundary_stack_lowers = {}
    n_separated_sum_lowers = {}
    n_layered_row_lowers = {}
    n_axis_zigzag_lowers = {}
    n_quadratic_axis_zigzag_lowers = {}
    sat_uppers = {}
    shifted_s_threshold_n_uppers = {}
    s_witness_lowers = {}
    s_witness_uppers = {}
    s_literature_uppers = {}
    s_sat_uppers = {}
    s_certified_lowers = {}
    s_unavoidable_uppers = {}
    if args.source_bounds:
        certified_lowers = read_certified_lowers(config)
        sat_uppers = read_sat_upper_certificates(config)
        shifted_s_threshold_n_uppers, _ = read_shifted_s_square_threshold_n_uppers(
            config
        )
        s_witness_lowers, s_witness_uppers, _, _ = read_s_witness_bounds(config)
        s_literature_uppers, _ = read_s_literature_thresholds(config)
        s_sat_uppers = read_s_sat_upper_certificates(config)
        s_certified_lowers = read_s_certified_lowers(config)
        s_unavoidable_uppers, _ = read_s_unavoidable_uppers(config)
    if args.rotated_witness_lowers:
        rotated_witness_lowers = read_rotated_witness_subset_lowers(config)
    if args.n_boundary_lowers:
        n_boundary_lowers = read_n_one_sided_boundary_lowers(config, n_existing)
    if args.n_boundary_stack_lowers:
        n_boundary_stack_lowers = read_n_boundary_stack_lowers(config, n_existing)
    if args.n_separated_sum_lowers:
        n_separated_sum_lowers = read_n_separated_sum_lowers(config, n_existing)
    if args.n_layered_row_lowers:
        n_layered_row_lowers = read_n_layered_row_lowers(config, n_existing)
    if args.n_axis_zigzag_lowers:
        n_axis_zigzag_lowers = read_n_axis_zigzag_lowers(config, n_existing)
    if args.n_quadratic_axis_zigzag_lowers:
        n_quadratic_axis_zigzag_lowers = read_n_quadratic_axis_zigzag_lowers(
            config, n_existing
        )

    n_rows: list[AtlasRow] = []
    s_rows: list[AtlasRow] = []
    n_lower_updates = n_upper_updates = 0
    n_upper_source_updates = 0
    s_lower_updates = s_upper_updates = 0

    for i in range(config.max_index + 1):
        for j in range(config.max_index + 1):
            key = (i, j)
            apply_n_updates = only_n_cell is None or key == only_n_cell
            apply_s_updates = only_n_cell is None
            row = seeded_n_row(n_existing.get(key), i, j, config.scale)
            if args.bound_families and apply_n_updates:
                upper, upper_source = upper_bound(
                    i, j, config.scale, include_cell_cover=True
                )
                if only_n_cell is None:
                    assert lower_family is not None
                    assert lower_family_source is not None
                    lower = lower_family[i][j]
                    lower_source = lower_family_source[i][j]
                else:
                    lower = row.lower
                    lower_source = row.lower_source
                candidate = AtlasRow(
                    a_index=i,
                    b_index=j,
                    lower=lower,
                    upper=upper,
                    lower_source=lower_source,
                    upper_source=upper_source,
                )
                row, lower_updated, upper_updated = merge_row(row, candidate)
                n_lower_updates += int(lower_updated)
                n_upper_updates += int(upper_updated)
                if not upper_updated and prefer_direct_upper_source_over_sat(
                    row,
                    candidate,
                    n_existing,
                ):
                    n_upper_source_updates += 1
            elif args.direct_bounds and apply_n_updates:
                lower, lower_source = initial_lower_bound(i, j, config.scale)
                upper, upper_source = upper_bound(i, j, config.scale)
                candidate = AtlasRow(i, j, lower, upper, lower_source, upper_source)
                row, lower_updated, upper_updated = merge_row(row, candidate)
                n_lower_updates += int(lower_updated)
                n_upper_updates += int(upper_updated)
                if not upper_updated and prefer_direct_upper_source_over_sat(
                    row,
                    candidate,
                    n_existing,
                ):
                    n_upper_source_updates += 1
            elif args.direct_lowers and apply_n_updates:
                lower, lower_source = initial_lower_bound(i, j, config.scale)
                candidate = AtlasRow(
                    i, j, lower, row.upper, lower_source, row.upper_source
                )
                row, lower_updated, _ = merge_row(row, candidate)
                n_lower_updates += int(lower_updated)

            if apply_n_updates:
                for source_lower in (
                    certified_lowers,
                    rotated_witness_lowers,
                    n_boundary_lowers,
                    n_boundary_stack_lowers,
                    n_separated_sum_lowers,
                    n_layered_row_lowers,
                    n_axis_zigzag_lowers,
                    n_quadratic_axis_zigzag_lowers,
                ):
                    certified = source_lower.get(key)
                    if certified is None:
                        continue
                    candidate = AtlasRow(
                        i, j, certified[0], row.upper, certified[1], row.upper_source
                    )
                    row, lower_updated, _ = merge_row(row, candidate)
                    n_lower_updates += int(lower_updated)
                for source_upper in (sat_uppers, shifted_s_threshold_n_uppers):
                    sat_upper = source_upper.get(key)
                    if sat_upper is None:
                        continue
                    candidate = AtlasRow(
                        i, j, row.lower, sat_upper[0], row.lower_source, sat_upper[1]
                    )
                    row, _, upper_updated = merge_row(row, candidate)
                    n_upper_updates += int(upper_updated)
            n_rows.append(row)

            s_row = seeded_s_row(s_existing.get(key), i, j, config.scale)
            if (args.direct_bounds or args.bound_families) and apply_s_updates:
                lower, lower_source = contained_grid_lower(i, j, config.scale)
                upper, upper_source = contained_upper_bound(i, j, config.scale)
                candidate = AtlasRow(i, j, lower, upper, lower_source, upper_source)
                s_row, lower_updated, upper_updated = merge_row(s_row, candidate)
                s_lower_updates += int(lower_updated)
                s_upper_updates += int(upper_updated)
            elif args.direct_lowers and apply_s_updates:
                lower, lower_source = contained_grid_lower(i, j, config.scale)
                candidate = AtlasRow(
                    i, j, lower, s_row.upper, lower_source, s_row.upper_source
                )
                s_row, lower_updated, _ = merge_row(s_row, candidate)
                s_lower_updates += int(lower_updated)

            if apply_s_updates:
                for source_bounds in (
                    s_witness_lowers,
                    s_certified_lowers,
                ):
                    source_lower = source_bounds.get(key)
                    if source_lower is not None:
                        candidate = AtlasRow(
                            i,
                            j,
                            source_lower[0],
                            s_row.upper,
                            source_lower[1],
                            s_row.upper_source,
                        )
                        s_row, lower_updated, _ = merge_row(s_row, candidate)
                        s_lower_updates += int(lower_updated)

                for source_bounds in (
                    s_witness_uppers,
                    s_literature_uppers,
                    s_sat_uppers,
                    s_unavoidable_uppers,
                ):
                    source_upper = source_bounds.get(key)
                    if source_upper is not None:
                        candidate = AtlasRow(
                            i,
                            j,
                            s_row.lower,
                            source_upper[0],
                            s_row.lower_source,
                            source_upper[1],
                        )
                        s_row, _, upper_updated = merge_row(s_row, candidate)
                        s_upper_updates += int(upper_updated)
            s_rows.append(s_row)

    n_rows.sort(key=lambda row: row.key())
    s_rows.sort(key=lambda row: row.key())
    write_rows(config.atlas_path, n_rows, config.scale)
    write_rows(config.s_atlas_path, s_rows, config.scale)
    print(
        "Updated explicit bounds: "
        f"N lower {n_lower_updates}, N upper {n_upper_updates}, "
        f"N upper source {n_upper_source_updates}, "
        f"S lower {s_lower_updates}, S upper {s_upper_updates}."
    )


if __name__ == "__main__":
    main()
