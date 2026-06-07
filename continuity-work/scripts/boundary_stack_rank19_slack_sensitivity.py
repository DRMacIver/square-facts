#!/usr/bin/env python3
"""Measure endpoint slack needed by the current rank 19 LP chart.

Rank 19 has no exact left-endpoint fit in the tested boundary-stack charts, but
the best relaxed LP miss is only about 0.0097.  This diagnostic keeps the best
angle-split residual chart fixed and asks how much extra endpoint width and/or
height makes the same LP chart feasible.

This writes only under ``build/`` and does not update atlas data.
"""

from __future__ import annotations

import argparse
import csv
import sys
from dataclasses import replace
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from boundary_stack_rank19_contact_audit import offsets_from_summary
from boundary_stack_rank19_row_angle_probe import build_model, solve_offsets


def parse_values(raw: str) -> list[float]:
    return [float(part) for part in raw.split(",") if part.strip()]


def first_fit(
    base_model,
    offsets: tuple[float, ...],
    *,
    width_slack: float,
    height_slack: float,
) -> tuple[bool, float, float, float, str]:
    model = replace(
        base_model,
        endpoint_a=base_model.endpoint_a + width_slack,
        endpoint_b=base_model.endpoint_b + height_slack,
    )
    exact = solve_offsets(model, offsets, relaxed=False)
    if exact is not None:
        _, width, height, margin, pair = exact
        return True, width, height, margin, f"{pair[0]}-{pair[1]}"
    relaxed = solve_offsets(model, offsets, relaxed=True)
    if relaxed is None:
        return False, float("nan"), float("nan"), float("nan"), ""
    overlap, width, height, margin, pair = relaxed
    return False, width, height, -overlap, f"{pair[0]}-{pair[1]}"


def threshold_scan(
    base_model,
    offsets: tuple[float, ...],
    values: list[float],
    mode: str,
) -> tuple[str, str]:
    for value in values:
        width_slack = value if mode in {"width", "equal"} else 0.0
        height_slack = value if mode in {"height", "equal"} else 0.0
        ok, *_ = first_fit(
            base_model,
            offsets,
            width_slack=width_slack,
            height_slack=height_slack,
        )
        if ok:
            return mode, f"{value:.12g}"
    return mode, ""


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
    parser.add_argument(
        "--slack-values",
        default="0,0.0025,0.005,0.0075,0.01,0.0125,0.015,0.02",
    )
    parser.add_argument(
        "--summary-csv",
        type=Path,
        default=Path("build/continuity-work/boundary-stack-rank19-slack-sensitivity.csv"),
    )
    args = parser.parse_args()
    values = parse_values(args.slack_values)
    if not values:
        parser.error("--slack-values must include at least one value")
    return args


def main() -> None:
    args = parse_args()
    slack_values = parse_values(args.slack_values)
    base_model = build_model(args.atlas_path, args.classification_csv)
    offsets = offsets_from_summary(args.row_angle_csv)
    rows: list[dict[str, object]] = []
    for width_slack in slack_values:
        for height_slack in slack_values:
            ok, width, height, margin, pair = first_fit(
                base_model,
                offsets,
                width_slack=width_slack,
                height_slack=height_slack,
            )
            rows.append(
                {
                    "rank": 19,
                    "width_slack": f"{width_slack:.12g}",
                    "height_slack": f"{height_slack:.12g}",
                    "status": "endpoint-fit" if ok else "relaxed-near-miss",
                    "width_cap": f"{base_model.endpoint_a + width_slack:.12g}",
                    "height_cap": f"{base_model.endpoint_b + height_slack:.12g}",
                    "width": f"{width:.12g}",
                    "height": f"{height:.12g}",
                    "margin_or_negative_overlap": f"{margin:.12g}",
                    "pair": pair,
                    "offsets": ",".join(f"{offset:.12g}" for offset in offsets),
                }
            )

    thresholds = dict(
        threshold_scan(base_model, offsets, slack_values, mode)
        for mode in ("width", "height", "equal")
    )
    args.summary_csv.parent.mkdir(parents=True, exist_ok=True)
    fieldnames = [
        "rank",
        "width_slack",
        "height_slack",
        "status",
        "width_cap",
        "height_cap",
        "width",
        "height",
        "margin_or_negative_overlap",
        "pair",
        "offsets",
    ]
    with args.summary_csv.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=fieldnames, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)

    print(
        " ".join(
            [
                f"rows={len(rows)}",
                f"width_only_first_fit={thresholds['width'] or 'none'}",
                f"height_only_first_fit={thresholds['height'] or 'none'}",
                f"equal_first_fit={thresholds['equal'] or 'none'}",
                f"output={args.summary_csv}",
            ]
        )
    )


if __name__ == "__main__":
    main()
