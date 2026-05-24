#!/usr/bin/env python3
"""Benchmark line-side SAT workbench variants on selected atlas-gap cases.

This is an opt-in experiment driver.  It does not update atlas inputs and does
not participate in routine atlas closure.
"""

from __future__ import annotations

import argparse
import csv
import json
import time
from pathlib import Path

from line_sat_impossible import build_parser as build_line_sat_parser
from line_sat_impossible import solve


DEFAULT_CASES = (
    ("0.67", "3.72", 6),
    ("1.96", "2.00", 8),
    ("2.63", "2.69", 13),
    ("3.49", "4.57", 25),
    ("4.99", "4.94", 35),
)

VARIANTS: dict[str, tuple[str, ...]] = {
    "exact-lazy": ("--pairwise-mode", "lazy"),
    "exact-upfront": (),
    "cardinality-lazy": (
        "--pairwise-mode",
        "lazy",
        "--rectangle-cut-mode",
        "cardinality",
    ),
    "no-pairwise-exact": ("--pairwise-mode", "none"),
}


def parse_case(text: str) -> tuple[str, str, int]:
    separator = "," if "," in text else "x"
    parts = [part.strip() for part in text.split(separator)]
    if len(parts) != 3:
        raise argparse.ArgumentTypeError("cases must be formatted as a,b,n or axbxn")
    try:
        n = int(parts[2])
    except ValueError as error:
        raise argparse.ArgumentTypeError("case target n must be an integer") from error
    return parts[0], parts[1], n


def run_case(
    *,
    case: tuple[str, str, int],
    variant: str,
    atlas_path: Path,
    max_iterations: int,
    max_pair_clauses: int,
    max_rectangle_checks: int,
    max_violations_per_iteration: int,
    max_exact_rectangle_clauses_per_rule: int,
    refinement_suggestions: int,
    solver: str,
) -> dict[str, object]:
    a, b, n = case
    line_sat_parser = build_line_sat_parser()
    argv = [
        "--a",
        a,
        "--b",
        b,
        "--n",
        str(n),
        "--atlas-path",
        str(atlas_path),
        "--solver",
        solver,
        "--max-iterations",
        str(max_iterations),
        "--max-pair-clauses",
        str(max_pair_clauses),
        "--max-rectangle-checks",
        str(max_rectangle_checks),
        "--max-violations-per-iteration",
        str(max_violations_per_iteration),
        "--max-exact-rectangle-clauses-per-rule",
        str(max_exact_rectangle_clauses_per_rule),
        "--refinement-suggestions",
        str(refinement_suggestions),
        *VARIANTS[variant],
    ]
    args = line_sat_parser.parse_args(argv)
    started = time.monotonic()
    try:
        result = solve(args)
        error = ""
    except SystemExit as exc:
        result = {
            "status": "error",
            "error": str(exc),
            "elapsed_seconds": time.monotonic() - started,
        }
        error = str(exc)
    result["case"] = {"a": a, "b": b, "n": n}
    result["variant"] = variant
    if error:
        result["error"] = error
    return result


def result_row(result: dict[str, object]) -> dict[str, object]:
    case = result["case"]
    assert isinstance(case, dict)
    suggestions = result.get("refinement_suggestions") or []
    first_suggestion = suggestions[0] if isinstance(suggestions, list) and suggestions else {}
    return {
        "variant": result.get("variant", ""),
        "a": case.get("a", ""),
        "b": case.get("b", ""),
        "n": case.get("n", ""),
        "status": result.get("status", ""),
        "elapsed_seconds": f"{float(result.get('elapsed_seconds', 0.0)):.6f}",
        "iterations": result.get("cegar_iterations", ""),
        "x_lines": result.get("x_line_count", ""),
        "y_lines": result.get("y_line_count", ""),
        "variables": result.get("variables", ""),
        "initial_clauses": result.get("initial_clauses", ""),
        "pairwise_clauses": result.get("pairwise_clauses", ""),
        "lazy_pairwise_cuts": result.get("lazy_pairwise_cuts", ""),
        "rectangle_rules": result.get("lazy_rectangle_rules", ""),
        "rectangle_cuts": result.get("lazy_rectangle_cuts", ""),
        "rectangle_truncated": result.get("lazy_rectangle_exact_truncated", ""),
        "top_refinement": (
            f"{first_suggestion.get('axis')}={first_suggestion.get('coordinate')}"
            if isinstance(first_suggestion, dict) and first_suggestion
            else ""
        ),
        "error": result.get("error", ""),
    }


def write_outputs(out_dir: Path, results: list[dict[str, object]]) -> tuple[Path, Path]:
    out_dir.mkdir(parents=True, exist_ok=True)
    json_path = out_dir / "results.json"
    csv_path = out_dir / "summary.csv"
    with json_path.open("w") as file:
        json.dump(results, file, indent=2, sort_keys=True)
        file.write("\n")
    rows = [result_row(result) for result in results]
    with csv_path.open("w", newline="") as file:
        writer = csv.DictWriter(file, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    return json_path, csv_path


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Run repeatable line-side SAT benchmark cases."
    )
    parser.add_argument("--atlas-path", type=Path, default=Path("atlas/bounds.csv"))
    parser.add_argument(
        "--case",
        action="append",
        type=parse_case,
        default=[],
        help="case as a,b,n or axbxn; repeat to override the default case set",
    )
    parser.add_argument(
        "--variant",
        action="append",
        choices=sorted(VARIANTS),
        default=[],
        help="variant to run; repeat to compare variants",
    )
    parser.add_argument("--solver", default="glucose3")
    parser.add_argument("--max-iterations", type=int, default=10)
    parser.add_argument("--max-pair-clauses", type=int, default=5_000_000)
    parser.add_argument("--max-rectangle-checks", type=int, default=2_000_000)
    parser.add_argument("--max-violations-per-iteration", type=int, default=8)
    parser.add_argument("--max-exact-rectangle-clauses-per-rule", type=int, default=128)
    parser.add_argument("--refinement-suggestions", type=int, default=3)
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=Path("build/line-sat/benchmark"),
    )
    return parser


def main() -> None:
    parser = build_parser()
    args = parser.parse_args()
    cases = args.case or list(DEFAULT_CASES)
    variants = args.variant or ["exact-lazy"]
    results: list[dict[str, object]] = []
    for case in cases:
        for variant in variants:
            print(f"running {variant} on {case[0]} x {case[1]}, n={case[2]}")
            result = run_case(
                case=case,
                variant=variant,
                atlas_path=args.atlas_path,
                max_iterations=args.max_iterations,
                max_pair_clauses=args.max_pair_clauses,
                max_rectangle_checks=args.max_rectangle_checks,
                max_violations_per_iteration=args.max_violations_per_iteration,
                max_exact_rectangle_clauses_per_rule=(
                    args.max_exact_rectangle_clauses_per_rule
                ),
                refinement_suggestions=args.refinement_suggestions,
                solver=args.solver,
            )
            results.append(result)
            print(
                "  {status}: iterations={iterations}, vars={vars}, "
                "rectangle_cuts={cuts}, elapsed={elapsed:.3f}s".format(
                    status=result.get("status"),
                    iterations=result.get("cegar_iterations", 0),
                    vars=result.get("variables", "-"),
                    cuts=result.get("lazy_rectangle_cuts", 0),
                    elapsed=float(result.get("elapsed_seconds", 0.0)),
                )
            )
    json_path, csv_path = write_outputs(args.out_dir, results)
    print(f"wrote {json_path}")
    print(f"wrote {csv_path}")


if __name__ == "__main__":
    main()
