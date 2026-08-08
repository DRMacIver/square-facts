#!/usr/bin/env python3
"""Compare line-SAT benchmark summary CSV files.

This is an opt-in reporting helper for experiments produced by
``scripts/line_sat_benchmark.py``.  It does not update atlas inputs.
"""

from __future__ import annotations

import argparse
import csv
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path
from typing import Iterable, Sequence


NormalizedCase = tuple[Fraction, Fraction, int]

STATUS_RANK = {
    "unsat": 0,
    "cut_limit": 1,
    "iteration_limit": 2,
    "unknown": 3,
    "sat": 4,
    "error": 9,
}


DISPLAY_COLUMNS = (
    "case",
    "source",
    "variant",
    "solver",
    "refinement_pass",
    "refinement_line_selection",
    "status",
    "iterations",
    "elapsed_seconds",
    "variables",
    "x_lines",
    "y_lines",
    "lazy_pairwise_cuts",
    "rectangle_cuts",
    "center_interval_cuts_added",
    "corner_sat_cuts_added",
    "corner_sat_status",
    "corner_sat_variables",
    "corner_sat_pair_checks",
    "corner_sat_seconds",
    "orientation_cell_cuts_added",
    "orientation_cell_cut_mode",
    "orientation_cell_status",
    "orientation_cell_nodes",
    "orientation_cell_seconds",
    "orientation_cell_minimize_mode",
    "orientation_cell_minimization_checks",
    "orientation_cell_minimization_seconds",
    "orientation_cell_expansion_checks",
    "orientation_cell_expansion_seconds",
    "triple_area_cuts_added",
    "distance_squeeze_cuts_added",
    "rotated_projection_cuts_added",
    "ordered_chain_cuts_added",
    "square_search_status",
    "square_search_max_overlap",
    "square_search_worst_pair",
    "square_search_worst_margin",
    "square_search_worst_pair_cells",
    "square_search_worst_pair_total_box_area",
    "square_search_worst_pair_hull_width",
    "square_search_worst_pair_hull_height",
    "square_search_worst_pair_hull_area",
    "top_refinement",
    "error",
)

SUMMARY_COLUMNS = (
    "group",
    "cases",
    "rows",
    "best_cases",
    "statuses",
    "avg_iterations",
    "avg_elapsed_seconds",
    "avg_variables",
    "avg_x_lines",
    "avg_y_lines",
    "avg_rectangle_cuts",
    "avg_triple_area_cuts_added",
    "avg_distance_squeeze_cuts_added",
    "avg_rotated_projection_scan_seconds",
    "avg_rotated_projection_cuts_added",
    "avg_ordered_chain_cuts_added",
    "avg_center_interval_cuts_added",
    "avg_corner_sat_cuts_added",
    "avg_orientation_cell_cuts_added",
    "avg_square_search_max_overlap",
    "avg_square_search_worst_pair_total_box_area",
    "avg_square_search_worst_pair_hull_area",
)


def discover_summary_paths(inputs: Sequence[Path]) -> list[Path]:
    paths: list[Path] = []
    for path in inputs:
        if path.is_file():
            paths.append(path)
            continue
        if not path.is_dir():
            raise SystemExit(f"input path does not exist: {path}")
        direct_summary = path / "summary.csv"
        if direct_summary.is_file():
            paths.append(direct_summary)
        else:
            paths.extend(sorted(path.rglob("summary.csv")))
    unique: dict[Path, None] = {}
    for path in paths:
        unique[path.resolve()] = None
    return sorted(unique)


def source_label(path: Path) -> str:
    parent = path.parent
    try:
        return str(parent.relative_to(Path.cwd()))
    except ValueError:
        return str(parent)


def load_rows(paths: Sequence[Path]) -> list[dict[str, str]]:
    rows: list[dict[str, str]] = []
    for path in paths:
        with path.open(newline="") as file:
            for row in csv.DictReader(file):
                row = dict(row)
                row["_source"] = source_label(path)
                rows.append(row)
    return rows


def int_value(row: dict[str, str], column: str, default: int = 0) -> int:
    value = row.get(column, "")
    if value == "":
        return default
    try:
        return int(value)
    except ValueError:
        return default


def float_value(row: dict[str, str], column: str, default: float = 0.0) -> float:
    value = row.get(column, "")
    if value == "":
        return default
    try:
        return float(value)
    except ValueError:
        return default


def optional_float_value(row: dict[str, str], column: str) -> float | None:
    value = row.get(column, "")
    if value == "":
        return None
    try:
        return float(value)
    except ValueError:
        return None


def case_key(row: dict[str, str]) -> tuple[str, str, str]:
    return row.get("a", ""), row.get("b", ""), row.get("n", "")


def normalized_case_key(row: dict[str, str]) -> NormalizedCase:
    a, b, n = case_key(row)
    return Fraction(a), Fraction(b), int(n)


def case_sort_key(key: tuple[str, str, str]) -> tuple[Fraction, Fraction, int]:
    return Fraction(key[0]), Fraction(key[1]), int(key[2])


def row_status_rank(row: dict[str, str]) -> int:
    return STATUS_RANK.get(row.get("status", ""), 8)


def sort_key(row: dict[str, str], mode: str) -> tuple[object, ...]:
    if mode == "speed":
        return (
            row_status_rank(row),
            float_value(row, "elapsed_seconds"),
            int_value(row, "iterations"),
            int_value(row, "variables"),
        )
    if mode == "survivor-overlap":
        return (
            row_status_rank(row),
            -float_value(row, "square_search_max_overlap"),
            int_value(row, "iterations"),
            float_value(row, "elapsed_seconds"),
        )
    return (
        row_status_rank(row),
        int_value(row, "iterations"),
        float_value(row, "elapsed_seconds"),
        int_value(row, "variables"),
    )


def last_pass_rows(rows: Iterable[dict[str, str]]) -> list[dict[str, str]]:
    groups: dict[tuple[str, str, str, str, str, str, str], dict[str, str]] = {}
    for row in rows:
        key = (
            row.get("_source", ""),
            row.get("variant", ""),
            row.get("solver", ""),
            row.get("a", ""),
            row.get("b", ""),
            row.get("n", ""),
            row.get("refinement_line_selection", ""),
        )
        current = groups.get(key)
        if current is None or int_value(row, "refinement_pass", -1) > int_value(
            current,
            "refinement_pass",
            -1,
        ):
            groups[key] = row
    return list(groups.values())


def filtered_rows(
    rows: Iterable[dict[str, str]],
    *,
    statuses: set[str],
    cases: set[NormalizedCase],
) -> list[dict[str, str]]:
    filtered: list[dict[str, str]] = []
    for row in rows:
        if statuses and row.get("status", "") not in statuses:
            continue
        if cases and normalized_case_key(row) not in cases:
            continue
        filtered.append(row)
    return filtered


def display_value(row: dict[str, str], column: str) -> str:
    if column == "case":
        a, b, n = case_key(row)
        return f"{a}x{b};n={n}"
    if column == "source":
        return row.get("_source", "")
    value = row.get(column, "")
    if column in {
        "elapsed_seconds",
        "corner_sat_seconds",
        "orientation_cell_seconds",
        "orientation_cell_minimization_seconds",
        "orientation_cell_expansion_seconds",
    } and value:
        try:
            return f"{float(value):.3f}"
        except ValueError:
            return value
    if column in {"square_search_max_overlap", "square_search_worst_margin"} and value:
        try:
            return f"{float(value):.6g}"
        except ValueError:
            return value
    return value


def format_float(value: float | None) -> str:
    if value is None:
        return ""
    return f"{value:.6g}"


def markdown_table(rows: Sequence[dict[str, str]], columns: Sequence[str]) -> str:
    if not rows:
        return "(no rows)"
    rendered = [[display_value(row, column) for column in columns] for row in rows]
    widths = [
        max(len(column), *(len(row[index]) for row in rendered))
        for index, column in enumerate(columns)
    ]
    lines = [
        "| "
        + " | ".join(column.ljust(widths[index]) for index, column in enumerate(columns))
        + " |",
        "| "
        + " | ".join("-" * widths[index] for index in range(len(columns)))
        + " |",
    ]
    for row in rendered:
        lines.append(
            "| "
            + " | ".join(value.ljust(widths[index]) for index, value in enumerate(row))
            + " |"
        )
    return "\n".join(lines)


def average(rows: Sequence[dict[str, str]], column: str) -> float | None:
    values = [
        value
        for row in rows
        if (value := optional_float_value(row, column)) is not None
    ]
    if not values:
        return None
    return sum(values) / len(values)


def summary_group_key(
    row: dict[str, str],
    group_columns: Sequence[str],
) -> tuple[str, ...]:
    values: list[str] = []
    for column in group_columns:
        if column == "source":
            values.append(row.get("_source", ""))
        else:
            values.append(row.get(column, ""))
    return tuple(values)


def summary_group_label(
    key: tuple[str, ...],
    group_columns: Sequence[str],
) -> str:
    return ", ".join(
        f"{column}={value or '-'}" for column, value in zip(group_columns, key)
    )


def policy_summary_rows(
    rows: Sequence[dict[str, str]],
    *,
    group_columns: Sequence[str],
    mode: str,
) -> list[dict[str, str]]:
    grouped: dict[tuple[str, ...], list[dict[str, str]]] = defaultdict(list)
    best_keys_by_case: dict[NormalizedCase, tuple[object, ...]] = {}
    for row in rows:
        grouped[summary_group_key(row, group_columns)].append(row)
        case = normalized_case_key(row)
        current_key = sort_key(row, mode)
        best_key = best_keys_by_case.get(case)
        if best_key is None or current_key < best_key:
            best_keys_by_case[case] = current_key

    best_cases_by_group: dict[tuple[str, ...], set[NormalizedCase]] = defaultdict(set)
    for row in rows:
        case = normalized_case_key(row)
        if sort_key(row, mode) == best_keys_by_case[case]:
            best_cases_by_group[summary_group_key(row, group_columns)].add(case)

    summary: list[dict[str, str]] = []
    for key, group_rows in grouped.items():
        status_counts = Counter(row.get("status", "") or "(blank)" for row in group_rows)
        cases = {normalized_case_key(row) for row in group_rows}
        summary.append(
            {
                "group": summary_group_label(key, group_columns),
                "cases": str(len(cases)),
                "rows": str(len(group_rows)),
                "best_cases": str(len(best_cases_by_group[key])),
                "statuses": ",".join(
                    f"{status}:{count}"
                    for status, count in sorted(status_counts.items())
                ),
                "avg_iterations": format_float(average(group_rows, "iterations")),
                "avg_elapsed_seconds": format_float(
                    average(group_rows, "elapsed_seconds")
                ),
                "avg_variables": format_float(average(group_rows, "variables")),
                "avg_x_lines": format_float(average(group_rows, "x_lines")),
                "avg_y_lines": format_float(average(group_rows, "y_lines")),
                "avg_rectangle_cuts": format_float(
                    average(group_rows, "rectangle_cuts")
                ),
                "avg_triple_area_cuts_added": format_float(
                    average(group_rows, "triple_area_cuts_added")
                ),
                "avg_distance_squeeze_cuts_added": format_float(
                    average(group_rows, "distance_squeeze_cuts_added")
                ),
                "avg_rotated_projection_scan_seconds": format_float(
                    average(group_rows, "rotated_projection_scan_seconds")
                ),
                "avg_rotated_projection_cuts_added": format_float(
                    average(group_rows, "rotated_projection_cuts_added")
                ),
                "avg_ordered_chain_cuts_added": format_float(
                    average(group_rows, "ordered_chain_cuts_added")
                ),
                "avg_center_interval_cuts_added": format_float(
                    average(group_rows, "center_interval_cuts_added")
                ),
                "avg_corner_sat_cuts_added": format_float(
                    average(group_rows, "corner_sat_cuts_added")
                ),
                "avg_orientation_cell_cuts_added": format_float(
                    average(group_rows, "orientation_cell_cuts_added")
                ),
                "avg_square_search_max_overlap": format_float(
                    average(group_rows, "square_search_max_overlap")
                ),
                "avg_square_search_worst_pair_total_box_area": format_float(
                    average(group_rows, "square_search_worst_pair_total_box_area")
                ),
                "avg_square_search_worst_pair_hull_area": format_float(
                    average(group_rows, "square_search_worst_pair_hull_area")
                ),
            }
        )
    return sorted(
        summary,
        key=lambda row: (
            -int_value(row, "best_cases"),
            -int_value(row, "cases"),
            float_value(row, "avg_iterations"),
            float_value(row, "avg_variables"),
            row["group"],
        ),
    )


def parse_case(text: str) -> NormalizedCase:
    separator = "," if "," in text else "x"
    parts = [part.strip() for part in text.split(separator)]
    if len(parts) != 3:
        raise argparse.ArgumentTypeError("case must be formatted as a,b,n or axbxn")
    try:
        return Fraction(parts[0]), Fraction(parts[1]), int(parts[2])
    except (ValueError, ZeroDivisionError) as error:
        raise argparse.ArgumentTypeError(f"invalid case: {text}") from error


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Summarize and rank line-SAT benchmark summary CSV rows."
    )
    parser.add_argument(
        "inputs",
        nargs="+",
        type=Path,
        help="summary.csv files or directories containing summary.csv files",
    )
    parser.add_argument(
        "--status",
        action="append",
        default=[],
        help="status to include; repeat to include multiple statuses",
    )
    parser.add_argument(
        "--case",
        action="append",
        type=parse_case,
        default=[],
        help="case filter as a,b,n or axbxn; repeat to include multiple cases",
    )
    parser.add_argument(
        "--last-pass-only",
        action="store_true",
        help="keep only the latest refinement pass for each source/variant/case",
    )
    parser.add_argument(
        "--top",
        type=int,
        default=3,
        help="rows to show per case after ranking",
    )
    parser.add_argument(
        "--sort",
        choices=["proof", "speed", "survivor-overlap"],
        default="proof",
        help=(
            "ranking mode: proof prefers proof-like statuses, speed then sorts "
            "by elapsed time, survivor-overlap prefers larger diagnostic "
            "square-search overlaps among equal statuses"
        ),
    )
    parser.add_argument(
        "--columns",
        default=",".join(DISPLAY_COLUMNS),
        help="comma-separated output columns; use source for the CSV parent directory",
    )
    parser.add_argument(
        "--policy-summary",
        action="store_true",
        help=(
            "also print an aggregate leaderboard grouped by variant, solver, "
            "and refinement policy"
        ),
    )
    parser.add_argument(
        "--summary-by",
        default="variant,solver,refinement_line_selection",
        help="comma-separated columns used by --policy-summary grouping",
    )
    parser.add_argument(
        "--summary-top",
        type=int,
        default=0,
        help="maximum policy-summary rows to show; zero means all",
    )
    parser.add_argument(
        "--summary-columns",
        default=",".join(SUMMARY_COLUMNS),
        help="comma-separated columns shown by --policy-summary",
    )
    return parser


def main() -> None:
    args = build_parser().parse_args()
    if args.top <= 0:
        raise SystemExit("--top must be positive")
    if args.summary_top < 0:
        raise SystemExit("--summary-top must be nonnegative")
    paths = discover_summary_paths(args.inputs)
    if not paths:
        raise SystemExit("no summary.csv files found")
    rows = load_rows(paths)
    if args.last_pass_only:
        rows = last_pass_rows(rows)
    rows = filtered_rows(
        rows,
        statuses=set(args.status),
        cases=set(args.case),
    )
    columns = [column.strip() for column in args.columns.split(",") if column.strip()]
    if not columns:
        raise SystemExit("--columns must include at least one column")
    summary_group_columns = [
        column.strip() for column in args.summary_by.split(",") if column.strip()
    ]
    if args.policy_summary and not summary_group_columns:
        raise SystemExit("--summary-by must include at least one column")
    summary_columns = [
        column.strip()
        for column in args.summary_columns.split(",")
        if column.strip()
    ]
    if args.policy_summary and not summary_columns:
        raise SystemExit("--summary-columns must include at least one column")

    print(f"loaded {len(rows)} rows from {len(paths)} summary files")
    status_counts = Counter(row.get("status", "") or "(blank)" for row in rows)
    status_summary = ", ".join(
        f"{status}={count}" for status, count in sorted(status_counts.items())
    )
    print("statuses: " + (status_summary or "(none)"))

    if args.policy_summary:
        summary = policy_summary_rows(
            rows,
            group_columns=summary_group_columns,
            mode=args.sort,
        )
        if args.summary_top:
            summary = summary[: args.summary_top]
        print()
        print("policy summary")
        print(markdown_table(summary, summary_columns))

    grouped: dict[tuple[str, str, str], list[dict[str, str]]] = defaultdict(list)
    for row in rows:
        grouped[case_key(row)].append(row)

    for key in sorted(grouped, key=case_sort_key):
        ranked = sorted(grouped[key], key=lambda row: sort_key(row, args.sort))
        print()
        print(f"case {key[0]} x {key[1]}, n={key[2]}")
        print(markdown_table(ranked[: args.top], columns))


if __name__ == "__main__":
    main()
