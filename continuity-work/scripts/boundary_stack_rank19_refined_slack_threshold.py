#!/usr/bin/env python3
"""Refine rank 19 endpoint slack thresholds for the current best chart.

``boundary_stack_rank19_slack_sensitivity.py`` gives a coarse grid view of how
much endpoint box slack the current rank 19 angle-split chart needs.  This
script refines the exact-feasibility thresholds by bisection while keeping the
same offset chart fixed.

This writes only under ``build/`` and does not update atlas data.
"""

from __future__ import annotations

import argparse
import csv
from dataclasses import replace
from pathlib import Path

from boundary_stack_rank19_contact_audit import offsets_from_summary
from boundary_stack_rank19_row_angle_probe import build_model, solve_offsets


def parse_values(raw: str) -> list[float]:
    return [float(part) for part in raw.split(",") if part.strip()]


def exact_fit(base_model, offsets: tuple[float, ...], width_slack: float, height_slack: float):
    model = replace(
        base_model,
        endpoint_a=base_model.endpoint_a + width_slack,
        endpoint_b=base_model.endpoint_b + height_slack,
    )
    return solve_offsets(model, offsets, relaxed=False)


def relaxed_fit(base_model, offsets: tuple[float, ...], width_slack: float, height_slack: float):
    model = replace(
        base_model,
        endpoint_a=base_model.endpoint_a + width_slack,
        endpoint_b=base_model.endpoint_b + height_slack,
    )
    return solve_offsets(model, offsets, relaxed=True)


def threshold(
    base_model,
    offsets: tuple[float, ...],
    slack_for_value,
    *,
    high: float,
    iterations: int,
) -> tuple[float | None, object | None]:
    low = 0.0
    width_slack, height_slack = slack_for_value(high)
    high_fit = exact_fit(base_model, offsets, width_slack, height_slack)
    if high_fit is None:
        return None, relaxed_fit(base_model, offsets, width_slack, height_slack)
    for _ in range(iterations):
        mid = 0.5 * (low + high)
        width_slack, height_slack = slack_for_value(mid)
        if exact_fit(base_model, offsets, width_slack, height_slack) is None:
            low = mid
        else:
            high = mid
    width_slack, height_slack = slack_for_value(high)
    return high, exact_fit(base_model, offsets, width_slack, height_slack)


def threshold_height_for_width(
    base_model,
    offsets: tuple[float, ...],
    width_slack: float,
    *,
    high: float,
    iterations: int,
) -> tuple[float | None, object | None]:
    return threshold(
        base_model,
        offsets,
        lambda value: (width_slack, value),
        high=high,
        iterations=iterations,
    )


def row_from_fit(
    *,
    mode: str,
    width_slack: float,
    height_slack: float,
    threshold_value: float | None,
    fit,
) -> dict[str, object]:
    if threshold_value is None:
        if fit is None:
            return {
                "mode": mode,
                "width_slack": f"{width_slack:.12g}",
                "height_slack": f"{height_slack:.12g}",
                "threshold": "",
                "status": "no-fit-no-relaxed-result",
                "width": "",
                "height": "",
                "margin_or_negative_overlap": "",
                "pair": "",
            }
        overlap, width, height, margin, pair = fit
        return {
            "mode": mode,
            "width_slack": f"{width_slack:.12g}",
            "height_slack": f"{height_slack:.12g}",
            "threshold": "",
            "status": "no-fit-at-high",
            "width": f"{width:.12g}",
            "height": f"{height:.12g}",
            "margin_or_negative_overlap": f"{-overlap:.12g}",
            "pair": f"{pair[0]}-{pair[1]}",
        }
    _, width, height, margin, pair = fit
    return {
        "mode": mode,
        "width_slack": f"{width_slack:.12g}",
        "height_slack": f"{height_slack:.12g}",
        "threshold": f"{threshold_value:.12g}",
        "status": "endpoint-fit-threshold",
        "width": f"{width:.12g}",
        "height": f"{height:.12g}",
        "margin_or_negative_overlap": f"{margin:.12g}",
        "pair": f"{pair[0]}-{pair[1]}",
    }


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--atlas-path", type=Path, default=Path("atlas/bounds.csv"))
    parser.add_argument(
        "--classification-csv",
        type=Path,
        default=Path("build/continuity-work/atlas-jump-candidate-classification.csv"),
    )
    parser.add_argument(
        "--row-angle-csv",
        type=Path,
        default=Path("build/continuity-work/boundary-stack-rank19-row-angle.csv"),
    )
    parser.add_argument("--high", type=float, default=0.08)
    parser.add_argument("--iterations", type=int, default=32)
    parser.add_argument("--width-slacks", default="0,0.01,0.02,0.03,0.04,0.05")
    parser.add_argument(
        "--summary-csv",
        type=Path,
        default=Path("build/continuity-work/boundary-stack-rank19-refined-slack-threshold.csv"),
    )
    args = parser.parse_args()
    if args.high <= 0.0:
        parser.error("--high must be positive")
    if args.iterations < 1:
        parser.error("--iterations must be positive")
    return args


def main() -> None:
    args = parse_args()
    base_model = build_model(args.atlas_path, args.classification_csv)
    offsets = offsets_from_summary(args.row_angle_csv)
    rows: list[dict[str, object]] = []

    height_threshold, height_fit = threshold(
        base_model,
        offsets,
        lambda value: (0.0, value),
        high=args.high,
        iterations=args.iterations,
    )
    rows.append(
        row_from_fit(
            mode="height-only",
            width_slack=0.0,
            height_slack=height_threshold if height_threshold is not None else args.high,
            threshold_value=height_threshold,
            fit=height_fit,
        )
    )

    equal_threshold, equal_fit = threshold(
        base_model,
        offsets,
        lambda value: (value, value),
        high=args.high,
        iterations=args.iterations,
    )
    rows.append(
        row_from_fit(
            mode="equal",
            width_slack=equal_threshold if equal_threshold is not None else args.high,
            height_slack=equal_threshold if equal_threshold is not None else args.high,
            threshold_value=equal_threshold,
            fit=equal_fit,
        )
    )

    width_threshold, width_fit = threshold(
        base_model,
        offsets,
        lambda value: (value, 0.0),
        high=args.high,
        iterations=args.iterations,
    )
    rows.append(
        row_from_fit(
            mode="width-only",
            width_slack=width_threshold if width_threshold is not None else args.high,
            height_slack=0.0,
            threshold_value=width_threshold,
            fit=width_fit,
        )
    )

    for width_slack in parse_values(args.width_slacks):
        height, fit = threshold_height_for_width(
            base_model,
            offsets,
            width_slack,
            high=args.high,
            iterations=args.iterations,
        )
        rows.append(
            row_from_fit(
                mode="height-given-width",
                width_slack=width_slack,
                height_slack=height if height is not None else args.high,
                threshold_value=height,
                fit=fit,
            )
        )

    args.summary_csv.parent.mkdir(parents=True, exist_ok=True)
    fieldnames = [
        "mode",
        "width_slack",
        "height_slack",
        "threshold",
        "status",
        "width",
        "height",
        "margin_or_negative_overlap",
        "pair",
    ]
    with args.summary_csv.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=fieldnames, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)

    summary = " ".join(
        f"{row['mode']}={row['threshold'] or row['status']}" for row in rows[:3]
    )
    print(f"rows={len(rows)} {summary} output={args.summary_csv}")


if __name__ == "__main__":
    main()
