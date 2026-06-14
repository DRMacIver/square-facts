#!/usr/bin/env python3
"""Audit fragile S17 local cores by fixed signed-axis center LPs.

For a locally infeasible core, the optimizer often finds two barely negative
pair contacts sharing one square.  This diagnostic freezes the best signed
separating axes at the local-polish solution, then solves a linear max-min
problem over the cell center boxes for those signed margin inequalities.

If the optimum is negative, the fixed signed-axis chart is already infeasible
at the center-coordinate level.  This is not a final certificate, because the
axis directions and support constants still need interval treatment over the
angle boxes, but it identifies a small Farkas-style certificate target for the
joint local-core cut.  Cores can be supplied manually or loaded from mined
``joint_incompatibility_cuts`` in an adaptive-cell artifact.
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
from collections import Counter
from pathlib import Path
from typing import Any

import numpy as np
from scipy.optimize import linprog, minimize

from cut_s17_cell_skeleton_lp import check_skeleton
from lp_s17_adaptive_cell_cover import axes


AXIS_LABELS = ("L.u", "L.v", "R.u", "R.v")
INTERVAL_EPS = 1.0e-15


def parse_cores(text: str) -> list[list[int]]:
    cores = []
    for chunk in text.split(";"):
        if not chunk.strip():
            continue
        cores.append([int(part) for part in chunk.split(",") if part.strip()])
    return cores


def parse_kind_list(text: str) -> set[str]:
    return {part.strip() for part in text.split(",") if part.strip()}


def cores_from_cuts(
    payload: dict[str, Any],
    kinds: set[str],
    max_size: int | None,
) -> tuple[list[list[int]], list[dict[str, Any]]]:
    cores = []
    source_cuts = []
    seen = set()
    for position, cut in enumerate(payload.get("joint_incompatibility_cuts", [])):
        kind = str(cut.get("kind", ""))
        if kinds and kind not in kinds:
            continue
        raw_cores = [cut.get("indices", [])]
        raw_cores.extend(cut.get("core_indices", []))
        for raw_core in raw_cores:
            indices = tuple(sorted(int(index) for index in raw_core))
            if not indices:
                continue
            if max_size is not None and len(indices) > max_size:
                continue
            if indices in seen:
                continue
            seen.add(indices)
            cores.append(list(indices))
            source_cuts.append(
                {
                    "cut_position": position,
                    "kind": kind,
                    "indices": list(indices),
                    "rhs": cut.get("rhs"),
                    "label": cut.get("label"),
                    "source_iteration": cut.get("source_iteration"),
                    "min_margin": cut.get("min_margin"),
                    "min_margin_range": cut.get("min_margin_range"),
                    "support_mass": cut.get("support_mass"),
                    "violation": cut.get("violation"),
                    "from_core_indices": list(indices) != list(cut.get("indices", [])),
                }
            )
    return cores, source_cuts


def axis_for(label: str, left_theta: float, right_theta: float) -> np.ndarray:
    lu, lv = axes(left_theta)
    ru, rv = axes(right_theta)
    return {
        "L.u": lu,
        "L.v": lv,
        "R.u": ru,
        "R.v": rv,
    }[label]


def support_for(label: str, left_theta: float, right_theta: float) -> float:
    lu, lv = axes(left_theta)
    ru, rv = axes(right_theta)
    axis = axis_for(label, left_theta, right_theta)
    return 0.5 * (
        abs(float(lu @ axis))
        + abs(float(lv @ axis))
        + abs(float(ru @ axis))
        + abs(float(rv @ axis))
    )


def signed_axis_margins(left: list[float], right: list[float]) -> list[dict[str, Any]]:
    out = []
    delta = np.array([right[0] - left[0], right[1] - left[1]])
    for label in AXIS_LABELS:
        axis = axis_for(label, float(left[2]), float(right[2]))
        projection = float(delta @ axis)
        support = support_for(label, float(left[2]), float(right[2]))
        out.append(
            {
                "label": label,
                "projection": projection,
                "sign": 1 if projection >= 0.0 else -1,
                "support": support,
                "margin": abs(projection) - support,
                "axis": axis.tolist(),
            }
        )
    out.sort(key=lambda row: row["margin"], reverse=True)
    return out


def active_contacts(
    solution: list[list[float]],
    indices: list[int],
    margin_threshold: float,
) -> list[dict[str, Any]]:
    contacts = []
    for left_pos in range(len(indices)):
        for right_pos in range(left_pos + 1, len(indices)):
            margins = signed_axis_margins(solution[left_pos], solution[right_pos])
            best = margins[0]
            if float(best["margin"]) <= margin_threshold:
                contacts.append(
                    {
                        "left_pos": left_pos,
                        "right_pos": right_pos,
                        "left": indices[left_pos],
                        "right": indices[right_pos],
                        **best,
                    }
                )
    contacts.sort(key=lambda row: row["margin"])
    return contacts


def solve_signed_center_lp(
    cells: list[dict[str, Any]],
    indices: list[int],
    contacts: list[dict[str, Any]],
) -> dict[str, Any]:
    variable_count = 2 * len(indices) + 1
    t_index = variable_count - 1
    variable_names = []
    for index in indices:
        variable_names.extend([f"x_{index}", f"y_{index}"])
    variable_names.append("t")
    objective = np.zeros(variable_count)
    objective[t_index] = -1.0
    rows = []
    rhs = []
    constraint_records = []
    for contact in contacts:
        row = np.zeros(variable_count)
        axis = np.array(contact["axis"], dtype=float)
        sign = int(contact["sign"])
        left_pos = int(contact["left_pos"])
        right_pos = int(contact["right_pos"])
        # t <= sign * ((right-left) dot axis) - support
        # t - sign * ((right-left) dot axis) <= -support
        row[t_index] = 1.0
        row[2 * right_pos] += -sign * axis[0]
        row[2 * right_pos + 1] += -sign * axis[1]
        row[2 * left_pos] += sign * axis[0]
        row[2 * left_pos + 1] += sign * axis[1]
        rows.append(row)
        bound = -float(contact["support"])
        rhs.append(bound)
        constraint_records.append(
            {
                "kind": "signed_contact",
                "left": contact["left"],
                "right": contact["right"],
                "label": contact["label"],
                "sign": sign,
                "axis": contact["axis"],
                "support": float(contact["support"]),
                "row": row.tolist(),
                "rhs": bound,
            }
        )
    bounds = []
    bound_records = []
    for index in indices:
        cell = cells[index]
        for coordinate in ("x", "y"):
            lo = float(cell[coordinate]) - float(cell["xy_radius"])
            hi = float(cell[coordinate]) + float(cell["xy_radius"])
            bounds.append((lo, hi))
            bound_records.append(
                {
                    "kind": "box_bound",
                    "cell": index,
                    "coordinate": coordinate,
                    "lower": lo,
                    "upper": hi,
                }
            )
    bounds.append((None, None))
    bound_records.append(
        {
            "kind": "free_objective_variable",
            "coordinate": "t",
            "lower": None,
            "upper": None,
        }
    )
    result = linprog(
        objective,
        A_ub=np.array(rows) if rows else None,
        b_ub=np.array(rhs) if rhs else None,
        bounds=bounds,
        method="highs",
    )
    if not result.success:
        return {
            "success": False,
            "message": result.message,
            "status": int(result.status),
        }
    centers = result.x[: 2 * len(indices)].reshape((len(indices), 2)).tolist()
    inequality_duals = []
    for index, record in enumerate(constraint_records):
        residual = float(result.ineqlin.residual[index])
        marginal = float(result.ineqlin.marginals[index])
        copy = dict(record)
        copy.update(
            {
                "residual": residual,
                "marginal": marginal,
                "active": abs(residual) <= 1.0e-8,
            }
        )
        inequality_duals.append(copy)
    bound_duals = []
    for index, record in enumerate(bound_records):
        lower_residual = float(result.lower.residual[index])
        upper_residual = float(result.upper.residual[index])
        lower_marginal = float(result.lower.marginals[index])
        upper_marginal = float(result.upper.marginals[index])
        bound_duals.append(
            {
                **record,
                "variable": variable_names[index],
                "value": float(result.x[index]),
                "lower_residual": lower_residual,
                "upper_residual": upper_residual,
                "lower_marginal": lower_marginal,
                "upper_marginal": upper_marginal,
                "lower_active": abs(lower_residual) <= 1.0e-8,
                "upper_active": abs(upper_residual) <= 1.0e-8,
            }
        )
    active_inequalities = [row for row in inequality_duals if row["active"]]
    active_bounds = [
        row
        for row in bound_duals
        if row["lower_active"] or row["upper_active"]
    ]
    weighted_certificate = weighted_contact_certificate(
        active_inequalities,
        bound_records,
        variable_names,
    )
    return {
        "success": True,
        "message": result.message,
        "status": int(result.status),
        "minimization_objective": float(result.fun),
        "max_min_signed_margin": float(result.x[t_index]),
        "centers": centers,
        "variable_names": variable_names,
        "inequality_duals": inequality_duals,
        "bound_duals": bound_duals,
        "active_inequality_count": len(active_inequalities),
        "active_bound_count": len(active_bounds),
        "weighted_contact_certificate": weighted_certificate,
        "certificate_summary": {
            "active_inequalities": [
                {
                    "left": row["left"],
                    "right": row["right"],
                    "label": row["label"],
                    "sign": row["sign"],
                    "marginal": row["marginal"],
                }
                for row in active_inequalities
            ],
            "active_bounds": [
                {
                    "variable": row["variable"],
                    "side": "lower" if row["lower_active"] else "upper",
                    "value": row["value"],
                    "marginal": (
                        row["lower_marginal"]
                        if row["lower_active"]
                        else row["upper_marginal"]
                    ),
                }
                for row in active_bounds
            ],
        },
    }


def weighted_contact_certificate(
    active_inequalities: list[dict[str, Any]],
    bound_records: list[dict[str, Any]],
    variable_names: list[str],
) -> dict[str, Any]:
    weights = [-float(row["marginal"]) for row in active_inequalities]
    weight_sum = sum(weights)
    if not active_inequalities or weight_sum <= 0.0:
        return {
            "success": False,
            "reason": "no positive active contact weights",
        }
    normalized = [weight / weight_sum for weight in weights]
    variable_count = len(variable_names)
    coefficients = np.zeros(variable_count - 1)
    constant = 0.0
    contacts = []
    for weight, row in zip(normalized, active_inequalities):
        row_vector = np.array(row["row"], dtype=float)
        constant += weight * float(row["rhs"])
        coefficients += -weight * row_vector[:-1]
        contacts.append(
            {
                "left": row["left"],
                "right": row["right"],
                "label": row["label"],
                "sign": row["sign"],
                "weight": weight,
                "raw_marginal": row["marginal"],
            }
        )
    upper_bound = constant
    variable_terms = []
    for index, coefficient in enumerate(coefficients):
        record = bound_records[index]
        lower = float(record["lower"])
        upper = float(record["upper"])
        use_upper = coefficient >= 0.0
        value = upper if use_upper else lower
        contribution = coefficient * value
        upper_bound += contribution
        variable_terms.append(
            {
                "variable": variable_names[index],
                "cell": record["cell"],
                "coordinate": record["coordinate"],
                "coefficient": float(coefficient),
                "bound_side": "upper" if use_upper else "lower",
                "bound_value": value,
                "contribution": float(contribution),
            }
        )
    return {
        "success": True,
        "weight_sum_before_normalization": weight_sum,
        "constant": float(constant),
        "upper_bound": float(upper_bound),
        "contacts": contacts,
        "variable_terms": variable_terms,
    }


def angle_corner_contacts(
    cells: list[dict[str, Any]],
    indices: list[int],
    contacts: list[dict[str, Any]],
    corner: tuple[int, ...],
) -> list[dict[str, Any]]:
    theta_values = []
    for bit, index in zip(corner, indices):
        cell = cells[index]
        theta = float(cell["theta"])
        radius = float(cell["theta_radius"])
        theta_values.append(theta - radius if bit == 0 else theta + radius)
    out = []
    for contact in contacts:
        left_pos = int(contact["left_pos"])
        right_pos = int(contact["right_pos"])
        label = str(contact["label"])
        left_theta = theta_values[left_pos]
        right_theta = theta_values[right_pos]
        copy = dict(contact)
        copy["axis"] = axis_for(label, left_theta, right_theta).tolist()
        copy["support"] = support_for(label, left_theta, right_theta)
        copy["angle_corner"] = list(corner)
        copy["left_theta"] = left_theta
        copy["right_theta"] = right_theta
        out.append(copy)
    return out


def angle_corner_audit(
    cells: list[dict[str, Any]],
    indices: list[int],
    contacts: list[dict[str, Any]],
) -> dict[str, Any]:
    rows = []
    for corner in itertools.product([0, 1], repeat=len(indices)):
        corner_contacts = angle_corner_contacts(cells, indices, contacts, corner)
        lp = solve_signed_center_lp(cells, indices, corner_contacts)
        rows.append(
            {
                "corner": list(corner),
                "success": lp.get("success", False),
                "max_min_signed_margin": lp.get("max_min_signed_margin"),
                "active_inequality_count": lp.get("active_inequality_count"),
                "active_bound_count": lp.get("active_bound_count"),
                "certificate_summary": lp.get("certificate_summary"),
                "weighted_contact_certificate": lp.get("weighted_contact_certificate"),
            }
        )
    successful = [row for row in rows if row["success"]]
    margins = [
        float(row["max_min_signed_margin"])
        for row in successful
        if row["max_min_signed_margin"] is not None
    ]
    return {
        "corner_count": len(rows),
        "success_count": len(successful),
        "all_corners_center_infeasible": len(margins) == len(rows)
        and all(margin < 0.0 for margin in margins),
        "min_max_min_signed_margin": min(margins) if margins else None,
        "max_max_min_signed_margin": max(margins) if margins else None,
        "max_weighted_certificate_upper_bound": max(
            (
                row["weighted_contact_certificate"]["upper_bound"]
                for row in rows
                if row.get("weighted_contact_certificate", {}).get("success")
            ),
            default=None,
        ),
        "worst_corner": (
            max(
                rows,
                key=lambda row: (
                    float("inf")
                    if row["max_min_signed_margin"] is None
                    else float(row["max_min_signed_margin"])
                ),
            )
            if rows
            else None
        ),
        "rows": rows,
    }


def center_bounds(cells: list[dict[str, Any]], indices: list[int]) -> list[tuple[float, float]]:
    bounds = []
    for index in indices:
        cell = cells[index]
        for coordinate in ("x", "y"):
            radius = float(cell["xy_radius"])
            center = float(cell[coordinate])
            bounds.append((center - radius, center + radius))
    return bounds


def theta_bounds(cells: list[dict[str, Any]], indices: list[int]) -> list[tuple[float, float]]:
    return [
        (
            float(cells[index]["theta"]) - float(cells[index]["theta_radius"]),
            float(cells[index]["theta"]) + float(cells[index]["theta_radius"]),
        )
        for index in indices
    ]


def contact_linear_terms(
    indices: list[int],
    contact: dict[str, Any],
    theta_values: np.ndarray,
) -> tuple[np.ndarray, float]:
    index_position = {index: position for position, index in enumerate(indices)}
    left_pos = index_position[int(contact["left"])]
    right_pos = index_position[int(contact["right"])]
    left_theta = float(theta_values[left_pos])
    right_theta = float(theta_values[right_pos])
    axis = axis_for(str(contact["label"]), left_theta, right_theta)
    support = support_for(str(contact["label"]), left_theta, right_theta)
    sign = int(contact["sign"])
    coefficients = np.zeros(2 * len(indices))
    coefficients[2 * right_pos : 2 * right_pos + 2] += sign * axis
    coefficients[2 * left_pos : 2 * left_pos + 2] -= sign * axis
    return coefficients, -support


def weighted_bound_at_theta(
    cells: list[dict[str, Any]],
    indices: list[int],
    certificate: dict[str, Any],
    theta_values: np.ndarray,
) -> float:
    coefficients = np.zeros(2 * len(indices))
    constant = 0.0
    for contact in certificate.get("contacts", []):
        contact_coefficients, contact_constant = contact_linear_terms(
            indices, contact, theta_values
        )
        weight = float(contact["weight"])
        coefficients += weight * contact_coefficients
        constant += weight * contact_constant
    upper_bound = constant
    for coefficient, (lower, upper) in zip(coefficients, center_bounds(cells, indices)):
        upper_bound += coefficient * (upper if coefficient >= 0.0 else lower)
    return float(upper_bound)


def angle_samples(
    bounds: list[tuple[float, float]],
    random_count: int,
    seed: int,
) -> list[np.ndarray]:
    rng = np.random.default_rng(seed)
    samples = [np.array([(lower + upper) / 2.0 for lower, upper in bounds])]
    for corner in itertools.product([0, 1], repeat=len(bounds)):
        samples.append(
            np.array([bounds[index][bit] for index, bit in enumerate(corner)])
        )
    for _ in range(random_count):
        samples.append(
            np.array([rng.uniform(lower, upper) for lower, upper in bounds])
        )
    return samples


def optimize_weighted_certificate_angle_box(
    cells: list[dict[str, Any]],
    indices: list[int],
    certificate: dict[str, Any],
    starts: int,
    seed: int,
) -> dict[str, Any]:
    if not certificate.get("success"):
        return {
            "success": False,
            "reason": "weighted contact certificate unavailable",
        }
    bounds = theta_bounds(cells, indices)
    start_points = angle_samples(bounds, starts, seed)

    def objective(theta: np.ndarray) -> float:
        return -weighted_bound_at_theta(cells, indices, certificate, theta)

    best_value = -float("inf")
    best_theta = None
    successful_runs = 0
    for start in start_points:
        initial_value = weighted_bound_at_theta(cells, indices, certificate, start)
        if initial_value > best_value:
            best_value = initial_value
            best_theta = start
        result = minimize(
            objective,
            start,
            method="L-BFGS-B",
            bounds=bounds,
            options={"maxiter": 200},
        )
        if result.success and result.x is not None:
            successful_runs += 1
            value = weighted_bound_at_theta(cells, indices, certificate, result.x)
            if value > best_value:
                best_value = value
                best_theta = result.x
    return {
        "success": True,
        "start_count": len(start_points),
        "optimizer_success_count": successful_runs,
        "best_upper_bound": float(best_value),
        "best_theta": None if best_theta is None else [float(value) for value in best_theta],
        "certificate_stays_negative": bool(best_value < 0.0),
    }


def sampled_reweighted_angle_box_certificate(
    cells: list[dict[str, Any]],
    indices: list[int],
    contacts: list[dict[str, Any]],
    random_samples: int,
    seed: int,
    verify_starts: int,
) -> dict[str, Any]:
    if not contacts:
        return {
            "success": False,
            "reason": "no active contacts",
        }
    bounds = theta_bounds(cells, indices)
    samples = angle_samples(bounds, random_samples, seed)
    contact_count = len(contacts)
    center_variable_count = 2 * len(indices)
    z_start = contact_count
    gamma_index = z_start + len(samples) * center_variable_count
    variable_count = gamma_index + 1

    objective = np.zeros(variable_count)
    objective[gamma_index] = 1.0
    rows = []
    rhs = []
    box_bounds = center_bounds(cells, indices)
    for sample_index, theta in enumerate(samples):
        contact_coefficients = []
        contact_constants = []
        for contact in contacts:
            coefficients, constant = contact_linear_terms(indices, contact, theta)
            contact_coefficients.append(coefficients)
            contact_constants.append(constant)
        contact_coefficients_array = np.array(contact_coefficients)
        contact_constants_array = np.array(contact_constants)
        sample_z_start = z_start + sample_index * center_variable_count
        for variable_index, (lower, upper) in enumerate(box_bounds):
            for bound_value in (lower, upper):
                row = np.zeros(variable_count)
                row[:contact_count] = (
                    contact_coefficients_array[:, variable_index] * bound_value
                )
                row[sample_z_start + variable_index] -= 1.0
                rows.append(row)
                rhs.append(0.0)
        row = np.zeros(variable_count)
        row[:contact_count] = contact_constants_array
        row[sample_z_start : sample_z_start + center_variable_count] = 1.0
        row[gamma_index] = -1.0
        rows.append(row)
        rhs.append(0.0)

    equality = np.zeros((1, variable_count))
    equality[0, :contact_count] = 1.0
    result = linprog(
        objective,
        A_ub=np.array(rows),
        b_ub=np.array(rhs),
        A_eq=equality,
        b_eq=np.array([1.0]),
        bounds=[(0.0, None)] * contact_count
        + [(None, None)] * (variable_count - contact_count),
        method="highs",
    )
    if not result.success or result.x is None:
        return {
            "success": False,
            "status": int(result.status),
            "message": result.message,
        }
    weighted_contacts = []
    for contact, weight in zip(contacts, result.x[:contact_count]):
        weighted_contacts.append(
            {
                "left": contact["left"],
                "right": contact["right"],
                "label": contact["label"],
                "sign": contact["sign"],
                "weight": float(weight),
            }
        )
    certificate = {
        "success": True,
        "contacts": weighted_contacts,
    }
    continuous_check = optimize_weighted_certificate_angle_box(
        cells,
        indices,
        certificate,
        starts=verify_starts,
        seed=seed + 99991,
    )
    return {
        "success": True,
        "sample_count": len(samples),
        "random_sample_count": random_samples,
        "sampled_upper_bound": float(result.fun),
        "sampled_certificate_stays_negative": bool(float(result.fun) < 0.0),
        "contacts": weighted_contacts,
        "continuous_optimization": continuous_check,
    }


def expanded_interval(lower: float, upper: float) -> tuple[float, float]:
    return (lower - INTERVAL_EPS, upper + INTERVAL_EPS)


def contains_multiple(
    lower: float,
    upper: float,
    offset: float,
    period: float,
) -> bool:
    first = math.ceil((lower - offset) / period)
    last = math.floor((upper - offset) / period)
    return first <= last


def sin_range(interval: tuple[float, float]) -> tuple[float, float]:
    lower, upper = interval
    values = [math.sin(lower), math.sin(upper)]
    if contains_multiple(lower, upper, math.pi / 2.0, 2.0 * math.pi):
        values.append(1.0)
    if contains_multiple(lower, upper, 3.0 * math.pi / 2.0, 2.0 * math.pi):
        values.append(-1.0)
    return expanded_interval(min(values), max(values))


def cos_range(interval: tuple[float, float]) -> tuple[float, float]:
    lower, upper = interval
    values = [math.cos(lower), math.cos(upper)]
    if contains_multiple(lower, upper, 0.0, 2.0 * math.pi):
        values.append(1.0)
    if contains_multiple(lower, upper, math.pi, 2.0 * math.pi):
        values.append(-1.0)
    return expanded_interval(min(values), max(values))


def lower_abs_sin(interval: tuple[float, float]) -> float:
    lower, upper = interval
    if contains_multiple(lower, upper, 0.0, math.pi):
        return 0.0
    return max(0.0, min(abs(math.sin(lower)), abs(math.sin(upper))) - INTERVAL_EPS)


def lower_abs_cos(interval: tuple[float, float]) -> float:
    lower, upper = interval
    if contains_multiple(lower, upper, math.pi / 2.0, math.pi):
        return 0.0
    return max(0.0, min(abs(math.cos(lower)), abs(math.cos(upper))) - INTERVAL_EPS)


def add_interval(
    left: tuple[float, float],
    right: tuple[float, float],
) -> tuple[float, float]:
    return expanded_interval(left[0] + right[0], left[1] + right[1])


def scale_interval(interval: tuple[float, float], scalar: float) -> tuple[float, float]:
    values = [scalar * interval[0], scalar * interval[1]]
    return expanded_interval(min(values), max(values))


def axis_component_intervals(
    label: str,
    left_interval: tuple[float, float],
    right_interval: tuple[float, float],
) -> tuple[tuple[float, float], tuple[float, float]]:
    theta_interval = left_interval if label.startswith("L.") else right_interval
    s = sin_range(theta_interval)
    c = cos_range(theta_interval)
    if label.endswith(".u"):
        return c, s
    return scale_interval(s, -1.0), c


def support_lower_bound(
    left_interval: tuple[float, float],
    right_interval: tuple[float, float],
) -> float:
    delta_interval = (right_interval[0] - left_interval[1], right_interval[1] - left_interval[0])
    return 0.5 * (
        1.0 + lower_abs_sin(delta_interval) + lower_abs_cos(delta_interval)
    )


def interval_certificate_upper_bound(
    cells: list[dict[str, Any]],
    indices: list[int],
    certificate: dict[str, Any],
    theta_box: list[tuple[float, float]],
) -> float:
    index_position = {index: position for position, index in enumerate(indices)}
    coefficients = [(0.0, 0.0)] * (2 * len(indices))
    constant_upper = 0.0
    for contact in certificate.get("contacts", []):
        left_pos = index_position[int(contact["left"])]
        right_pos = index_position[int(contact["right"])]
        left_cell = cells[int(contact["left"])]
        right_cell = cells[int(contact["right"])]
        x_axis, y_axis = axis_component_intervals(
            str(contact["label"]),
            theta_box[left_pos],
            theta_box[right_pos],
        )
        support_lower = support_lower_bound(theta_box[left_pos], theta_box[right_pos])
        sign = int(contact["sign"])
        weight = float(contact["weight"])
        delta_x = float(right_cell["x"]) - float(left_cell["x"])
        delta_y = float(right_cell["y"]) - float(left_cell["y"])
        nominal_projection = add_interval(
            scale_interval(x_axis, sign * delta_x),
            scale_interval(y_axis, sign * delta_y),
        )
        constant_upper += weight * (nominal_projection[1] - support_lower)
        weighted_x = scale_interval(x_axis, weight * sign)
        weighted_y = scale_interval(y_axis, weight * sign)
        coefficients[2 * right_pos] = add_interval(
            coefficients[2 * right_pos], weighted_x
        )
        coefficients[2 * right_pos + 1] = add_interval(
            coefficients[2 * right_pos + 1], weighted_y
        )
        coefficients[2 * left_pos] = add_interval(
            coefficients[2 * left_pos], scale_interval(weighted_x, -1.0)
        )
        coefficients[2 * left_pos + 1] = add_interval(
            coefficients[2 * left_pos + 1], scale_interval(weighted_y, -1.0)
        )

    upper_bound = constant_upper
    for position, index in enumerate(indices):
        radius = float(cells[index]["xy_radius"])
        for coefficient in coefficients[2 * position : 2 * position + 2]:
            upper_bound += max(abs(coefficient[0]), abs(coefficient[1])) * radius
            upper_bound += INTERVAL_EPS
    return float(upper_bound + INTERVAL_EPS)


def split_theta_box(
    box: list[tuple[float, float]],
) -> tuple[list[tuple[float, float]], list[tuple[float, float]]]:
    index = max(range(len(box)), key=lambda position: box[position][1] - box[position][0])
    lower, upper = box[index]
    midpoint = (lower + upper) / 2.0
    left = list(box)
    right = list(box)
    left[index] = (lower, midpoint)
    right[index] = (midpoint, upper)
    return left, right


def interval_subdivision_certificate_check(
    cells: list[dict[str, Any]],
    indices: list[int],
    certificate: dict[str, Any],
    max_depth: int,
) -> dict[str, Any]:
    if not certificate.get("success"):
        return {
            "success": False,
            "reason": "certificate unavailable",
        }
    initial_box = theta_bounds(cells, indices)
    stack = [(initial_box, 0)]
    certified = 0
    unresolved = []
    max_processed_upper = -float("inf")
    max_processed_box = None
    terminal_upper_bounds = []
    while stack:
        box, depth = stack.pop()
        upper = interval_certificate_upper_bound(cells, indices, certificate, box)
        if upper > max_processed_upper:
            max_processed_upper = upper
            max_processed_box = box
        if upper < 0.0:
            certified += 1
            terminal_upper_bounds.append(upper)
            continue
        if depth >= max_depth:
            terminal_upper_bounds.append(upper)
            unresolved.append({"depth": depth, "upper_bound": upper, "theta_box": box})
            continue
        left, right = split_theta_box(box)
        stack.append((right, depth + 1))
        stack.append((left, depth + 1))
    unresolved.sort(key=lambda row: row["upper_bound"], reverse=True)
    return {
        "success": True,
        "max_depth": max_depth,
        "certified_box_count": certified,
        "unresolved_box_count": len(unresolved),
        "certified": len(unresolved) == 0,
        "max_terminal_upper_bound": (
            float(max(terminal_upper_bounds)) if terminal_upper_bounds else None
        ),
        "max_processed_upper_bound": float(max_processed_upper),
        "max_processed_box": max_processed_box,
        "worst_unresolved": unresolved[:10],
    }


def audit_core(
    cells: list[dict[str, Any]],
    indices: list[int],
    starts: int,
    seed: int,
    margin_threshold: float,
    angle_opt_starts: int,
    reweight_angle_samples: int,
    reweight_angle_opt_starts: int,
    interval_depth: int,
) -> dict[str, Any]:
    feasibility = check_skeleton(cells, indices, starts=starts, seed=seed)
    contacts = active_contacts(
        feasibility["solution"],
        indices,
        margin_threshold=margin_threshold,
    )
    lp = solve_signed_center_lp(cells, indices, contacts)
    corner_audit = angle_corner_audit(cells, indices, contacts)
    angle_box_certificate = None
    if angle_opt_starts >= 0:
        angle_box_certificate = optimize_weighted_certificate_angle_box(
            cells,
            indices,
            lp.get("weighted_contact_certificate", {}),
            starts=angle_opt_starts,
            seed=seed + 104729,
        )
    reweighted_angle_box_certificate = None
    if reweight_angle_samples >= 0:
        reweighted_angle_box_certificate = sampled_reweighted_angle_box_certificate(
            cells,
            indices,
            contacts,
            random_samples=reweight_angle_samples,
            seed=seed + 130363,
            verify_starts=reweight_angle_opt_starts,
        )
    interval_check = None
    if interval_depth >= 0:
        interval_certificate = (
            {
                "success": True,
                "contacts": reweighted_angle_box_certificate["contacts"],
            }
            if reweighted_angle_box_certificate
            and reweighted_angle_box_certificate.get("success")
            else lp.get("weighted_contact_certificate", {})
        )
        interval_check = interval_subdivision_certificate_check(
            cells,
            indices,
            interval_certificate,
            max_depth=interval_depth,
        )
    return {
        "indices": indices,
        "local_min_margin": feasibility["min_margin"],
        "local_negative_pair_count": feasibility["negative_pair_count"],
        "active_contact_count": len(contacts),
        "active_contacts": contacts,
        "signed_center_lp": lp,
        "angle_corner_audit": corner_audit,
        "angle_box_certificate_optimization": angle_box_certificate,
        "reweighted_angle_box_certificate": reweighted_angle_box_certificate,
        "interval_subdivision_certificate": interval_check,
    }


def result_summary(rows: list[dict[str, Any]]) -> dict[str, Any]:
    successful = [
        row
        for row in rows
        if row["signed_center_lp"].get("success")
        and row["angle_corner_audit"].get("success_count", 0)
        == row["angle_corner_audit"].get("corner_count", -1)
    ]
    base_margins = [
        float(row["signed_center_lp"]["max_min_signed_margin"])
        for row in successful
    ]
    corner_max_margins = [
        float(row["angle_corner_audit"]["max_max_min_signed_margin"])
        for row in successful
    ]
    weighted_corner_bounds = [
        float(row["angle_corner_audit"]["max_weighted_certificate_upper_bound"])
        for row in successful
        if row["angle_corner_audit"].get("max_weighted_certificate_upper_bound")
        is not None
    ]
    base_angle_box_bounds = [
        float(row["angle_box_certificate_optimization"]["best_upper_bound"])
        for row in rows
        if (row.get("angle_box_certificate_optimization") or {}).get("success")
    ]
    reweighted_angle_box_bounds = [
        float(
            row["reweighted_angle_box_certificate"]["continuous_optimization"][
                "best_upper_bound"
            ]
        )
        for row in rows
        if (row.get("reweighted_angle_box_certificate") or {}).get("success")
        and row["reweighted_angle_box_certificate"]
        .get("continuous_optimization", {})
        .get("success")
    ]
    interval_checks = [
        row["interval_subdivision_certificate"]
        for row in rows
        if (row.get("interval_subdivision_certificate") or {}).get("success")
    ]
    interval_worst_bounds = [
        float(row["max_terminal_upper_bound"])
        for row in interval_checks
        if row.get("max_terminal_upper_bound") is not None
    ]
    shape_counts = Counter(
        (
            len(row["indices"]),
            int(row["signed_center_lp"].get("active_inequality_count", -1)),
            int(row["signed_center_lp"].get("active_bound_count", -1)),
            int(row["active_contact_count"]),
        )
        for row in rows
    )
    return {
        "base_margin_range": (
            [min(base_margins), max(base_margins)] if base_margins else None
        ),
        "angle_corner_max_margin_range": (
            [min(corner_max_margins), max(corner_max_margins)]
            if corner_max_margins
            else None
        ),
        "angle_corner_weighted_upper_bound_range": (
            [min(weighted_corner_bounds), max(weighted_corner_bounds)]
            if weighted_corner_bounds
            else None
        ),
        "base_angle_box_certificate_count": len(base_angle_box_bounds),
        "base_angle_box_certificate_negative_count": sum(
            bound < 0.0 for bound in base_angle_box_bounds
        ),
        "base_angle_box_certificate_upper_bound_range": (
            [min(base_angle_box_bounds), max(base_angle_box_bounds)]
            if base_angle_box_bounds
            else None
        ),
        "reweighted_angle_box_certificate_count": len(reweighted_angle_box_bounds),
        "reweighted_angle_box_certificate_negative_count": sum(
            bound < 0.0 for bound in reweighted_angle_box_bounds
        ),
        "reweighted_angle_box_certificate_upper_bound_range": (
            [min(reweighted_angle_box_bounds), max(reweighted_angle_box_bounds)]
            if reweighted_angle_box_bounds
            else None
        ),
        "interval_subdivision_certificate_count": len(interval_checks),
        "interval_subdivision_certified_count": sum(
            row.get("certified", False) for row in interval_checks
        ),
        "interval_subdivision_worst_upper_bound_range": (
            [min(interval_worst_bounds), max(interval_worst_bounds)]
            if interval_worst_bounds
            else None
        ),
        "shape_counts": [
            {
                "core_size": key[0],
                "active_inequality_count": key[1],
                "active_bound_count": key[2],
                "active_contact_count": key[3],
                "count": count,
            }
            for key, count in sorted(shape_counts.items())
        ],
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compatibility", type=Path)
    parser.add_argument(
        "--cores",
        default="",
        help="semicolon-separated cell-index cores, e.g. '16,118,295;237,596,600'",
    )
    parser.add_argument(
        "--cores-from-cuts",
        action="store_true",
        help="Load unique cores from compatibility joint_incompatibility_cuts.",
    )
    parser.add_argument(
        "--cut-kinds",
        default="local_infeasible_core,local_infeasible_milp_core,local_infeasible_triple_core,sampled_role_local_infeasible_core",
        help="comma-separated cut kinds used with --cores-from-cuts; empty means all kinds",
    )
    parser.add_argument(
        "--max-core-size",
        type=int,
        default=None,
        help="maximum core size loaded from cuts; manual --cores are not filtered",
    )
    parser.add_argument("--starts", type=int, default=40)
    parser.add_argument("--seed", type=int, default=4242)
    parser.add_argument("--margin-threshold", type=float, default=0.02)
    parser.add_argument(
        "--angle-opt-starts",
        type=int,
        default=-1,
        help=(
            "random multistarts for optimizing the fixed weighted-contact "
            "certificate over the angle box; negative disables this diagnostic"
        ),
    )
    parser.add_argument(
        "--reweight-angle-samples",
        type=int,
        default=-1,
        help=(
            "random angle samples, in addition to center and corners, for a "
            "sampled LP that reweights active contacts; negative disables it"
        ),
    )
    parser.add_argument(
        "--reweight-angle-opt-starts",
        type=int,
        default=64,
        help="random multistarts for checking the reweighted certificate",
    )
    parser.add_argument(
        "--interval-depth",
        type=int,
        default=-1,
        help=(
            "maximum binary subdivision depth for a conservative interval "
            "check of the chosen weighted-contact certificate; negative "
            "disables it"
        ),
    )
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    payload = json.loads(args.compatibility.read_text())
    cells = payload["cells"]
    cores = parse_cores(args.cores)
    source_cuts = []
    if args.cores_from_cuts:
        cut_cores, source_cuts = cores_from_cuts(
            payload,
            parse_kind_list(args.cut_kinds),
            args.max_core_size,
        )
        existing = {tuple(core) for core in cores}
        for core in cut_cores:
            key = tuple(core)
            if key not in existing:
                existing.add(key)
                cores.append(core)
    if not cores:
        raise SystemExit("no cores supplied; use --cores or --cores-from-cuts")
    rows = [
        audit_core(
            cells,
            core,
            starts=args.starts,
            seed=args.seed + 1009 * index,
            margin_threshold=args.margin_threshold,
            angle_opt_starts=args.angle_opt_starts,
            reweight_angle_samples=args.reweight_angle_samples,
            reweight_angle_opt_starts=args.reweight_angle_opt_starts,
            interval_depth=args.interval_depth,
        )
        for index, core in enumerate(cores)
    ]
    infeasible = [
        row
        for row in rows
        if row["signed_center_lp"].get("success")
        and row["signed_center_lp"]["max_min_signed_margin"] < 0.0
    ]
    corner_infeasible = [
        row
        for row in rows
        if row["angle_corner_audit"].get("all_corners_center_infeasible")
    ]
    summary = result_summary(rows)
    result = {
        "compatibility": str(args.compatibility),
        "cores": cores,
        "cores_from_cuts": args.cores_from_cuts,
        "cut_kinds": sorted(parse_kind_list(args.cut_kinds)),
        "max_core_size": args.max_core_size,
        "source_cuts": source_cuts,
        "starts": args.starts,
        "seed": args.seed,
        "margin_threshold": args.margin_threshold,
        "angle_opt_starts": args.angle_opt_starts,
        "reweight_angle_samples": args.reweight_angle_samples,
        "reweight_angle_opt_starts": args.reweight_angle_opt_starts,
        "interval_depth": args.interval_depth,
        "row_count": len(rows),
        "fixed_axis_center_infeasible_count": len(infeasible),
        "angle_corner_center_infeasible_count": len(corner_infeasible),
        "summary": summary,
        "rows": rows,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(result, indent=2) + "\n")
    print(
        f"wrote {args.out} fixed_axis_center_infeasible={len(infeasible)}/{len(rows)} "
        f"angle_corner_center_infeasible={len(corner_infeasible)}/{len(rows)} "
        f"base_margin_range={summary['base_margin_range']}",
        flush=True,
    )


if __name__ == "__main__":
    main()
