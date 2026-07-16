#!/usr/bin/env python3
"""Certify the deformed Green outer packages through delta=1/1000.

The original outer-package replay independently encloses the deformed
quantities t, u, a=1-u, and the inverted top-wall distance.  That product
enclosure eventually loses the decisive cancellation in the R0/L2 projection
scalar.  Here the geometry is instead evaluated from one common deformation
interval:

    w=w0+delta, p=sqrt(2-w^2), u=(p+w)/2, t=(p-w)/2.

The projection chart is also centred on equal square orientations.  If
r=sin(abs(theta-phi)), q=cos(theta-phi), and h=1-q, each slack is evaluated
both in its original form and as its exact equal-orientation value plus terms
containing one of r, h, C-c, or S-s.  Intersecting the two outward interval
evaluations keeps the stable form near r=0 and the direct form away from it.

The analytic L0/doubleton transfer and top-to-bottom scaffold inversion are
reused unchanged from s17_green_deformed_outer_packages.  This checker selects
its wider range locally and does not change the shared target.  Normal replay
is deterministic and solver-free.
"""

from __future__ import annotations

import argparse
import contextlib
import functools
import hashlib
import json
import math
from dataclasses import asdict, dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any, Iterator

import sympy as sp

import s17_green_deformed_outer_packages as production
from s17_green_adjacent_threading import (
    SQRT2,
    Interval,
    square_interval,
    sqrt_interval,
)
from s17_green_r0_outer_loss import (
    parameter_box,
    sqrt_nonnegative,
)


KIND = "s17_green_deformed_outer_correlated_range_v1"
ROOT = Path(__file__).resolve().parents[1]
DEFAULT_CERTIFICATE = (
    ROOT
    / "doc"
    / "certificates"
    / "s17-green-deformed-outer-correlated-range.cert.json"
)
MAX_INCREMENT = Fraction(1, 1000)
DEFAULT_MAX_DEPTH = 36
DEFAULT_SCALAR_DELTA_SPLITS = 32
DEFAULT_SCALAR_SINE_SPLITS = 4096
SINE_MIN = production.SINE_MIN
SINE_MAX = production.SINE_MAX
DELTA_MAX_I = production.interval_from_fraction(MAX_INCREMENT)

# These are direct interval evaluations of the exact endpoint constants.
T0_I = (12.0 + 2.0 * SQRT2) / 17.0
Y0_I = SQRT2 - 0.5
W0_I = (6.0 * SQRT2 - 15.0) / 17.0


@contextlib.contextmanager
def installed_exact_transfer_range(
    increment: Fraction = MAX_INCREMENT,
) -> Iterator[None]:
    """Temporarily select the range read by the existing exact audit."""

    previous_increment = production.MAX_INCREMENT
    previous_delta = production.D
    try:
        production.MAX_INCREMENT = increment
        production.D = sp.Rational(increment.numerator, increment.denominator)
        yield
    finally:
        production.MAX_INCREMENT = previous_increment
        production.D = previous_delta


def audit_exact_transfer() -> production.ExactAudit:
    """Run the production scalar-transfer proof at this checker's range."""

    with installed_exact_transfer_range():
        return production.audit_exact_transfer()


def audit_scaffold_inversion() -> production.InversionAudit:
    """Reuse the exact, range-symbolic scaffold inversion audit."""

    return production.audit_scaffold_inversion()


def audit_wall_monotonicity() -> dict[str, dict[str, str]]:
    """Prove why the inverted top support implies the bottom clauses."""

    carrier_cosine, carrier_sine = sp.symbols("C S", real=True)
    q, r, wall = sp.symbols("q r y", real=True)
    defect, threaded_sine, side_gap = sp.symbols(
        "d s g", real=True
    )
    carrier_bottom = (
        carrier_cosine
        + carrier_sine
        - wall
        - carrier_cosine * carrier_sine
    )
    lower = {
        "eA*C": carrier_cosine * q * (1 - carrier_cosine)
        + r
        * (
            carrier_cosine
            - wall
            + carrier_cosine * carrier_sine
        )
        - defect * carrier_cosine,
        "eB*S": q * carrier_bottom
        + r * carrier_sine**2
        - defect * carrier_sine,
        "fA": 1 - carrier_cosine - q * defect + r * (1 - threaded_sine),
        "fB*S": carrier_bottom
        - q * defect * carrier_sine
        + r * (1 - threaded_sine) * carrier_sine,
    }
    upper = {
        "eA": q * (1 - carrier_cosine) - defect,
        "eB*S": q * carrier_bottom
        + r * (1 - carrier_sine) * carrier_sine
        - defect * carrier_sine,
        "fA": 1 - carrier_cosine - q * defect + r * side_gap,
        "fB*S": carrier_bottom
        - q * defect * carrier_sine
        + r * side_gap * carrier_sine,
    }
    expected_lower = {"eA*C": -r, "eB*S": -q, "fA": 0, "fB*S": -1}
    expected_upper = {"eA": 0, "eB*S": -q, "fA": 0, "fB*S": -1}
    for name, expression in lower.items():
        assert sp.diff(expression, wall) == expected_lower[name]
    for name, expression in upper.items():
        assert sp.diff(expression, wall) == expected_upper[name]

    return {
        "lower_orientation": {
            "eA*C": "-r",
            "eB*S": "-q",
            "fA": "0",
            "fB*S": "-1",
        },
        "upper_orientation": {
            "eA": "0",
            "eB*S": "-q",
            "fA": "0",
            "fB*S": "-1",
        },
        "signs": {
            "r": "nonnegative orientation-gap sine",
            "q": "nonnegative orientation-gap cosine",
            "conclusion": "top wall y0+eta is pointwise worst",
        },
    }


def audit_gap_coordinates() -> dict[str, str]:
    """Verify the orientation-gap coordinates and stable h identity."""

    sine, cosine, r, q = sp.symbols("s c r q", real=True)
    lower_carrier = (cosine * q + sine * r, sine * q - cosine * r)
    upper_carrier = (cosine * q - sine * r, sine * q + cosine * r)
    unit_product = (sine**2 + cosine**2) * (r**2 + q**2)
    for carrier in (lower_carrier, upper_carrier):
        assert sp.expand(carrier[0] ** 2 + carrier[1] ** 2) == sp.expand(
            unit_product
        )
    assert sp.factor(r**2 - (1 - q) * (1 + q)) == r**2 + q**2 - 1

    return {
        "lower": (
            "r=z*s covers 0<=theta-phi<=theta; "
            "(C,S)=(c*q+s*r,s*q-c*r)"
        ),
        "upper": (
            "r=z*c covers 0<=phi-theta<=pi/2-theta; "
            "(C,S)=(c*q-s*r,s*q+c*r)"
        ),
        "stable_h": "q^2+r^2=1 implies 1-q=r^2/(1+q)",
    }


@dataclass(frozen=True)
class Box:
    delta_lower: float
    delta_upper: float
    sine_lower: float
    sine_upper: float
    gap_lower: float
    gap_upper: float
    depth: int


@dataclass(frozen=True)
class BranchSummary:
    leaf_count: int
    split_count: int
    visited_node_count: int
    evaluation_count: int
    maximum_depth: int
    minimum_lower_bounds: dict[str, float]
    transcript_sha256: str


def audit_centered_reformulation() -> tuple[str, ...]:
    """Verify the centred slack identities as exact polynomials."""

    sine, cosine = sp.symbols("s c", real=True)
    sine_increment, cosine_increment = sp.symbols("Z X", real=True)
    gap_sine, h = sp.symbols("r h", real=True)
    horizontal_step, row_step, shear, wall = sp.symbols(
        "a t u y", real=True
    )

    carrier_sine = sine + sine_increment
    carrier_cosine = cosine + cosine_increment
    q = 1 - h
    defect_overhang = (
        horizontal_step * cosine + row_step * sine - 1
    )
    base_bottom = cosine + sine - wall - cosine * sine
    bottom_increment = (
        cosine_increment * (1 - sine)
        + sine_increment * (1 - cosine)
        - cosine_increment * sine_increment
    )
    carrier_bottom = base_bottom + bottom_increment
    base_f = base_bottom - defect_overhang * sine
    base_fa = 1 - cosine - defect_overhang
    threaded_side_gap = 1 - shear * sine - row_step * cosine

    base_g = cosine * (1 - cosine)
    g_increment = (
        cosine_increment * (1 - 2 * cosine) - cosine_increment**2
    )
    carrier_g = base_g + g_increment
    centred_lower = {
        "lower_eA*C": cosine * base_fa
        + g_increment
        - h * carrier_g
        + gap_sine
        * (
            carrier_cosine
            - wall
            + carrier_cosine * carrier_sine
        )
        - defect_overhang * cosine_increment,
        "lower_eB*S": base_f
        + bottom_increment
        - h * carrier_bottom
        + gap_sine * carrier_sine**2
        - defect_overhang * sine_increment,
        "lower_fA": base_fa
        - cosine_increment
        + h * defect_overhang
        + gap_sine * (1 - sine),
        "lower_fB*S": base_f
        + bottom_increment
        - defect_overhang * sine_increment
        + h * defect_overhang * carrier_sine
        + gap_sine * (1 - sine) * carrier_sine,
    }
    raw_lower = {
        "lower_eA*C": carrier_cosine * q * (1 - carrier_cosine)
        + gap_sine
        * (
            carrier_cosine
            - wall
            + carrier_cosine * carrier_sine
        )
        - defect_overhang * carrier_cosine,
        "lower_eB*S": q * carrier_bottom
        + gap_sine * carrier_sine**2
        - defect_overhang * carrier_sine,
        "lower_fA": 1
        - carrier_cosine
        - q * defect_overhang
        + gap_sine * (1 - sine),
        "lower_fB*S": carrier_bottom
        - q * defect_overhang * carrier_sine
        + gap_sine * (1 - sine) * carrier_sine,
    }

    centred_upper = {
        "upper_eA": base_fa
        - cosine_increment
        - h * (1 - carrier_cosine),
        "upper_eB*S": base_f
        + bottom_increment
        - h * carrier_bottom
        + gap_sine * (1 - carrier_sine) * carrier_sine
        - defect_overhang * sine_increment,
        "upper_fA": base_fa
        - cosine_increment
        + h * defect_overhang
        + gap_sine * threaded_side_gap,
        "upper_fB*S": base_f
        + bottom_increment
        - defect_overhang * sine_increment
        + h * defect_overhang * carrier_sine
        + gap_sine * threaded_side_gap * carrier_sine,
    }
    raw_upper = {
        "upper_eA": q * (1 - carrier_cosine) - defect_overhang,
        "upper_eB*S": q * carrier_bottom
        + gap_sine * (1 - carrier_sine) * carrier_sine
        - defect_overhang * carrier_sine,
        "upper_fA": 1
        - carrier_cosine
        - q * defect_overhang
        + gap_sine * threaded_side_gap,
        "upper_fB*S": carrier_bottom
        - q * defect_overhang * carrier_sine
        + gap_sine * threaded_side_gap * carrier_sine,
    }

    centred = centred_lower | centred_upper
    raw = raw_lower | raw_upper
    for name in centred:
        assert sp.expand(centred[name] - raw[name]) == 0
    return tuple(sorted(centred))


def correlated_geometry(delta: Interval) -> production.UniformGeometry:
    """Enclose the true t(delta), u(delta), a(delta), and y0+eta(delta)."""

    w = W0_I + delta
    p = sqrt_interval(2.0 - square_interval(w))
    shear = (p + w) * 0.5
    row_step = (p - w) * 0.5
    horizontal_step = 1.0 - shear
    eta = delta + 3.0 * (T0_I - row_step)
    wall_distance = Y0_I + eta
    return production.UniformGeometry(
        row_step=row_step,
        shear=shear,
        horizontal_step=horizontal_step,
        wall_distance=wall_distance,
    )


def evaluate_centered(box: Box, lower_orientation: bool) -> dict[str, Interval]:
    """Evaluate in angle-gap coordinates, centred on equal orientations.

    The third coordinate is z in [0,1].  On the lower branch
    sin(theta-phi)=z*sin(theta); on the upper branch it is
    z*cos(theta).  Thus the whole triangular orientation domain is covered.
    Every returned expression is written as its exact value at phi=theta
    plus terms containing one of the vanishing increments r, h=1-q,
    X=C-c, or Z=S-s.  In particular the tight base value is the scalar F.
    """

    geometry = correlated_geometry(
        parameter_box(box.delta_lower, box.delta_upper)
    )
    sine = parameter_box(box.sine_lower, box.sine_upper)
    gap_ratio = parameter_box(box.gap_lower, box.gap_upper)
    cosine = sqrt_interval(1.0 - square_interval(sine))

    if lower_orientation:
        gap_sine = gap_ratio * sine
    else:
        gap_sine = gap_ratio * cosine
    gap_cosine = sqrt_nonnegative(1.0 - square_interval(gap_sine))
    # Stable exact identity 1-q = r^2/(1+q), avoiding cancellation at r=0.
    h = square_interval(gap_sine) / (1.0 + gap_cosine)

    if lower_orientation:
        cosine_increment = -cosine * h + sine * gap_sine
        sine_increment = -sine * h - cosine * gap_sine
    else:
        cosine_increment = -cosine * h - sine * gap_sine
        sine_increment = -sine * h + cosine * gap_sine

    carrier_cosine = cosine + cosine_increment
    carrier_sine = sine + sine_increment
    defect_overhang = (
        geometry.horizontal_step * cosine
        + geometry.row_step * sine
        - 1.0
    )
    base_bottom = (
        cosine
        + sine
        - geometry.wall_distance
        - cosine * sine
    )
    bottom_increment = (
        cosine_increment * (1.0 - sine)
        + sine_increment * (1.0 - cosine)
        - cosine_increment * sine_increment
    )
    carrier_bottom = base_bottom + bottom_increment

    base_f = base_bottom - defect_overhang * sine
    base_fa = 1.0 - cosine - defect_overhang

    if lower_orientation:
        base_g = cosine * (1.0 - cosine)
        g_increment = (
            cosine_increment * (1.0 - 2.0 * cosine)
            - square_interval(cosine_increment)
        )
        carrier_g = base_g + g_increment
        return {
            "eA*C": cosine * base_fa
            + g_increment
            - h * carrier_g
            + gap_sine
            * (
                carrier_cosine
                - geometry.wall_distance
                + carrier_cosine * carrier_sine
            )
            - defect_overhang * cosine_increment,
            "eB*S": base_f
            + bottom_increment
            - h * carrier_bottom
            + gap_sine * square_interval(carrier_sine)
            - defect_overhang * sine_increment,
            "fA": base_fa
            - cosine_increment
            + h * defect_overhang
            + gap_sine * (1.0 - sine),
            "fB*S": base_f
            + bottom_increment
            - defect_overhang * sine_increment
            + h * defect_overhang * carrier_sine
            + gap_sine * (1.0 - sine) * carrier_sine,
        }

    threaded_side_gap = (
        1.0
        - geometry.shear * sine
        - geometry.row_step * cosine
    )
    return {
        "eA": base_fa
        - cosine_increment
        - h * (1.0 - carrier_cosine),
        "eB*S": base_f
        + bottom_increment
        - h * carrier_bottom
        + gap_sine * (1.0 - carrier_sine) * carrier_sine
        - defect_overhang * sine_increment,
        "fA": base_fa
        - cosine_increment
        + h * defect_overhang
        + gap_sine * threaded_side_gap,
        "fB*S": base_f
        + bottom_increment
        - defect_overhang * sine_increment
        + h * defect_overhang * carrier_sine
        + gap_sine * threaded_side_gap * carrier_sine,
    }


def evaluate_raw_gap(box: Box, lower_orientation: bool) -> dict[str, Interval]:
    """Evaluate the original formulas in the same angle-gap coordinates."""

    geometry = correlated_geometry(
        parameter_box(box.delta_lower, box.delta_upper)
    )
    sine = parameter_box(box.sine_lower, box.sine_upper)
    gap_ratio = parameter_box(box.gap_lower, box.gap_upper)
    cosine = sqrt_interval(1.0 - square_interval(sine))
    gap_sine = gap_ratio * (sine if lower_orientation else cosine)
    q = sqrt_nonnegative(1.0 - square_interval(gap_sine))
    h = square_interval(gap_sine) / (1.0 + q)

    if lower_orientation:
        cosine_increment = -cosine * h + sine * gap_sine
        sine_increment = -sine * h - cosine * gap_sine
    else:
        cosine_increment = -cosine * h - sine * gap_sine
        sine_increment = -sine * h + cosine * gap_sine

    carrier_cosine = cosine + cosine_increment
    carrier_sine = sine + sine_increment
    defect_overhang = (
        geometry.horizontal_step * cosine
        + geometry.row_step * sine
        - 1.0
    )
    carrier_bottom = (
        carrier_cosine
        + carrier_sine
        - geometry.wall_distance
        - carrier_cosine * carrier_sine
    )

    if lower_orientation:
        return {
            "eA*C": carrier_cosine * q * (1.0 - carrier_cosine)
            + gap_sine
            * (
                carrier_cosine
                - geometry.wall_distance
                + carrier_cosine * carrier_sine
            )
            - defect_overhang * carrier_cosine,
            "eB*S": q * carrier_bottom
            + gap_sine * square_interval(carrier_sine)
            - defect_overhang * carrier_sine,
            "fA": 1.0
            - carrier_cosine
            - q * defect_overhang
            + gap_sine * (1.0 - sine),
            "fB*S": carrier_bottom
            - q * defect_overhang * carrier_sine
            + gap_sine * (1.0 - sine) * carrier_sine,
        }

    threaded_side_gap = (
        1.0
        - geometry.shear * sine
        - geometry.row_step * cosine
    )
    return {
        "eA": q * (1.0 - carrier_cosine) - defect_overhang,
        "eB*S": q * carrier_bottom
        + gap_sine * (1.0 - carrier_sine) * carrier_sine
        - defect_overhang * carrier_sine,
        "fA": 1.0
        - carrier_cosine
        - q * defect_overhang
        + gap_sine * threaded_side_gap,
        "fB*S": carrier_bottom
        - q * defect_overhang * carrier_sine
        + gap_sine * threaded_side_gap * carrier_sine,
    }


def intersect_evaluations(
    first: dict[str, Interval], second: dict[str, Interval]
) -> dict[str, Interval]:
    result: dict[str, Interval] = {}
    for name in first:
        lower = max(first[name].lo, second[name].lo)
        upper = min(first[name].hi, second[name].hi)
        if lower > upper:
            raise ArithmeticError(
                f"independent interval evaluations are disjoint for {name}: "
                f"{first[name]} versus {second[name]}"
            )
        result[name] = Interval(lower, upper)
    return result


def evaluate_box(
    box: Box, lower_orientation: bool
) -> dict[str, Interval]:
    """Intersect stable centred and direct outward evaluations."""

    return intersect_evaluations(
        evaluate_centered(box, lower_orientation),
        evaluate_raw_gap(box, lower_orientation),
    )


def normalized_widths(box: Box) -> tuple[tuple[float, str], ...]:
    return (
        (
            (box.delta_upper - box.delta_lower) / DELTA_MAX_I.hi,
            "delta",
        ),
        (
            (box.sine_upper - box.sine_lower) / (SINE_MAX - SINE_MIN),
            "sine",
        ),
        (box.gap_upper - box.gap_lower, "gap"),
    )


def split_box(box: Box, coordinate: str | None = None) -> tuple[Box, Box]:
    """Bisect one coordinate, defaulting to the longest normalized one."""

    if coordinate is None:
        _, coordinate = max(normalized_widths(box), key=lambda item: item[0])
    values = asdict(box)

    lower_name = f"{coordinate}_lower"
    upper_name = f"{coordinate}_upper"
    midpoint = (values[lower_name] + values[upper_name]) * 0.5
    if not values[lower_name] < midpoint < values[upper_name]:
        raise ArithmeticError(f"{coordinate} bisection did not shrink its parent")

    left = dict(values)
    right = dict(values)
    left[upper_name] = midpoint
    right[lower_name] = midpoint
    left["depth"] = box.depth + 1
    right["depth"] = box.depth + 1
    return Box(**left), Box(**right)


def interval_record(value: Interval) -> list[str]:
    """Serialize an interval by exact binary64 hexadecimal endpoints."""

    return [value.lo.hex(), value.hi.hex()]


def update_leaf_transcript(
    digest: Any,
    box: Box,
    values: dict[str, Interval],
    lower_orientation: bool,
) -> None:
    """Bind one accepted leaf and every certified slack interval."""

    fields = [
        "lower" if lower_orientation else "upper",
        box.delta_lower.hex(),
        box.delta_upper.hex(),
        box.sine_lower.hex(),
        box.sine_upper.hex(),
        box.gap_lower.hex(),
        box.gap_upper.hex(),
        str(box.depth),
    ]
    for name in sorted(values):
        fields.extend((name, values[name].lo.hex(), values[name].hi.hex()))
    digest.update(("|".join(fields) + "\n").encode("ascii"))


def certify_boundary_scalar(
    delta_splits: int, sine_splits: int
) -> dict[str, object]:
    """Give a quantitative interval lower bound for the tight scalar F."""

    if delta_splits <= 0 or sine_splits <= 0:
        raise ValueError((delta_splits, sine_splits))
    delta_bounds = [
        DELTA_MAX_I.hi * index / delta_splits
        for index in range(delta_splits + 1)
    ]
    sine_bounds = [
        SINE_MIN
        + (SINE_MAX - SINE_MIN) * index / sine_splits
        for index in range(sine_splits + 1)
    ]
    minimum = math.inf
    tightest: dict[str, object] | None = None
    transcript = hashlib.sha256()
    for delta_index in range(delta_splits):
        geometry = correlated_geometry(
            parameter_box(
                delta_bounds[delta_index],
                delta_bounds[delta_index + 1],
            )
        )
        for sine_index in range(sine_splits):
            sine = parameter_box(
                sine_bounds[sine_index],
                sine_bounds[sine_index + 1],
            )
            cosine = sqrt_interval(1.0 - square_interval(sine))
            defect_overhang = (
                geometry.horizontal_step * cosine
                + geometry.row_step * sine
                - 1.0
            )
            base_bottom = (
                cosine
                + sine
                - geometry.wall_distance
                - cosine * sine
            )
            value = base_bottom - defect_overhang * sine
            transcript.update(
                (
                    "|".join(
                        (
                            str(delta_index),
                            str(sine_index),
                            delta_bounds[delta_index].hex(),
                            delta_bounds[delta_index + 1].hex(),
                            sine_bounds[sine_index].hex(),
                            sine_bounds[sine_index + 1].hex(),
                            value.lo.hex(),
                            value.hi.hex(),
                        )
                    )
                    + "\n"
                ).encode("ascii")
            )
            if value.lo < minimum:
                minimum = value.lo
                tightest = {
                    "delta_hex": [
                        delta_bounds[delta_index].hex(),
                        delta_bounds[delta_index + 1].hex(),
                    ],
                    "sine_hex": [
                        sine_bounds[sine_index].hex(),
                        sine_bounds[sine_index + 1].hex(),
                    ],
                    "interval_hex": interval_record(value),
                }
    assert tightest is not None and minimum > 0.0
    return {
        "delta_splits": delta_splits,
        "sine_splits": sine_splits,
        "box_count": delta_splits * sine_splits,
        "global_lower_bound": minimum,
        "tightest_box": tightest,
        "transcript_sha256": transcript.hexdigest(),
    }


def certify_branch(
    lower_orientation: bool,
    max_depth: int,
) -> BranchSummary:
    root = Box(
        0.0,
        DELTA_MAX_I.hi,
        SINE_MIN,
        SINE_MAX,
        0.0,
        1.0,
        0,
    )
    stack: list[tuple[Box, dict[str, Interval] | None]] = [(root, None)]
    leaf_count = 0
    split_count = 0
    visited_count = 0
    evaluator_call_count = 0
    maximum_depth = 0
    minima: dict[str, float] = {}
    transcript = hashlib.sha256()

    while stack:
        box, saved_values = stack.pop()
        visited_count += 1
        if saved_values is None:
            values = evaluate_box(box, lower_orientation)
            evaluator_call_count += 1
        else:
            values = saved_values
        if all(value.lo > 0.0 for value in values.values()):
            leaf_count += 1
            maximum_depth = max(maximum_depth, box.depth)
            for name, value in values.items():
                minima[name] = min(minima.get(name, math.inf), value.lo)
            update_leaf_transcript(
                transcript, box, values, lower_orientation
            )
            continue

        if box.depth >= max_depth:
            raise AssertionError(
                "correlated projection replay reached maximum depth: "
                f"branch={'lower' if lower_orientation else 'upper'} "
                f"box={box} values={values}"
            )

        split_count += 1
        candidates = []
        for _, coordinate in normalized_widths(box):
            children = split_box(box, coordinate)
            child_values = tuple(
                evaluate_box(child, lower_orientation) for child in children
            )
            evaluator_call_count += 2
            child_minima = tuple(
                min(value.lo for value in result.values())
                for result in child_values
            )
            certified_children = sum(
                all(value.lo > 0.0 for value in result.values())
                for result in child_values
            )
            clipped_sum = sum(min(0.0, value) for value in child_minima)
            score = (
                certified_children,
                clipped_sum,
                min(child_minima),
            )
            candidates.append((score, children, child_values))
        _, children, child_values = max(
            candidates, key=lambda candidate: candidate[0]
        )
        stack.extend(zip(children, child_values, strict=True))

    if leaf_count != split_count + 1:
        raise ArithmeticError("accepted leaves do not form a full binary tree")
    if visited_count != 2 * split_count + 1:
        raise ArithmeticError("visited-node count is inconsistent")

    return BranchSummary(
        leaf_count=leaf_count,
        split_count=split_count,
        visited_node_count=visited_count,
        evaluation_count=evaluator_call_count,
        maximum_depth=maximum_depth,
        minimum_lower_bounds=minima,
        transcript_sha256=transcript.hexdigest(),
    )


def exact_transfer_record(
    audit: production.ExactAudit,
) -> dict[str, object]:
    """Serialize the reused exact analytic transfer audit."""

    return {
        "source": "s17_green_deformed_outer_packages.audit_exact_transfer",
        "range_installed_locally": str(MAX_INCREMENT),
        "defect_excess_cap": sp.sstr(audit.defect_excess_cap),
        "wall_distance_cap": sp.sstr(audit.wall_distance_cap),
        "shear_cap": sp.sstr(audit.shear_cap),
        "row_step_floor": sp.sstr(audit.row_step_floor),
        "positive_margins": {
            name: sp.sstr(value) for name, value in audit.margins.items()
        },
        "decimal_margins": {
            name: str(sp.N(value, 18))
            for name, value in audit.margins.items()
        },
    }


def inversion_record(
    audit: production.InversionAudit,
) -> dict[str, object]:
    """Serialize the reused exact scaffold-inversion audit."""

    return {
        "source": "s17_green_deformed_outer_packages.audit_scaffold_inversion",
        "centre": "(L/2,my+3*t/2)",
        "point_mapping": list(audit.point_mapping),
        "top_wall_image": "y=-eta",
        "mapped_top_row_wall_distance": "my+eta",
        "label_mapping": audit.label_mapping,
        "owner_neighbour_mapping": {
            label: [list(source), list(target)]
            for label, (source, target) in audit.owner_neighbour_mapping.items()
        },
        "closed_cohit_mapping": [
            list(audit.cohit_mapping[0]),
            list(audit.cohit_mapping[1]),
        ],
    }


@functools.lru_cache(maxsize=None)
def generate_certificate(
    max_depth: int = DEFAULT_MAX_DEPTH,
    scalar_delta_splits: int = DEFAULT_SCALAR_DELTA_SPLITS,
    scalar_sine_splits: int = DEFAULT_SCALAR_SINE_SPLITS,
) -> dict[str, object]:
    """Generate the deterministic correlated outer-range certificate."""

    centred_identities = audit_centered_reformulation()
    gap_coordinates = audit_gap_coordinates()
    exact = audit_exact_transfer()
    inversion = audit_scaffold_inversion()
    scalar = certify_boundary_scalar(
        scalar_delta_splits, scalar_sine_splits
    )
    lower = certify_branch(True, max_depth)
    upper = certify_branch(False, max_depth)
    certified = (
        all(value > 0.0 for value in lower.minimum_lower_bounds.values())
        and all(value > 0.0 for value in upper.minimum_lower_bounds.values())
        and float(scalar["global_lower_bound"]) > 0.0
        and all(production.positive(value) for value in exact.margins.values())
    )
    return {
        "kind": KIND,
        "status": "certified" if certified else "unresolved",
        "statement": {
            "deformation_interval": ["0", str(MAX_INCREMENT)],
            "hypotheses": (
                "F is a contained unit square, its interior avoids all 16 "
                "scaffold points, and F properly threads the named defect; "
                "every comparison square D is contained and interior-disjoint "
                "from F"
            ),
            "outer_losses": {
                "L0": "p1",
                "R0": "p2",
                "L2": "p13",
                "R2": "p14",
            },
            "local_owner_implications": {
                "L0": "p1 in int(D) => p0 in int(D)",
                "R0": "p2 in int(D) => p1 in int(D)",
                "L2": "p13 in int(D) => p14 in int(D)",
                "R2": "p14 in int(D) => p15 in int(D)",
            },
            "forbidden_closed_cohits": {
                "L0": ["p1", "p2"],
                "R2": ["p13", "p14"],
            },
        },
        "shared_target_changed": False,
        "arithmetic": {
            "projection": (
                "outward-rounded binary64 intervals with exact rational "
                "square-root endpoint checks"
            ),
            "reformulation": "exact symbolic polynomial identities",
            "optimizer_used": False,
            "normal_replay_solver_free": True,
        },
        "exact_transfer": exact_transfer_record(exact),
        "exact_scaffold_inversion": inversion_record(inversion),
        "wall_monotonicity": audit_wall_monotonicity(),
        "correlated_geometry": {
            "w": "w0+delta",
            "p": "sqrt(2-w^2)",
            "u": "(p+w)/2",
            "t": "(p-w)/2",
            "a": "1-u",
            "eta": "delta+3*(t0-t)",
            "wall_distance": "y0+eta",
        },
        "parameterization": {
            "threaded_sine_interval": [SINE_MIN, SINE_MAX],
            "gap_ratio_interval": [0.0, 1.0],
            "lower_orientation": (
                "r=z*sin(theta), phi=theta-asin(r)"
            ),
            "upper_orientation": (
                "r=z*cos(theta), phi=theta+asin(r)"
            ),
            "q": "sqrt(1-r^2)",
            "stable_h": "1-q=r^2/(1+q)",
            "projection_evaluation": (
                "intersection of direct and equal-orientation-centred forms"
            ),
            "split_rule": "three-coordinate deterministic lookahead",
            "maximum_depth_limit": max_depth,
        },
        "exact_gap_coordinate_audit": gap_coordinates,
        "exact_centered_reformulation_identities": list(
            centred_identities
        ),
        "boundary_scalar": scalar,
        "branches": {
            "S<=s": asdict(lower),
            "S>=s": asdict(upper),
        },
    }


def render_certificate(certificate: dict[str, object]) -> str:
    """Serialize a certificate canonically for byte-for-byte replay."""

    return json.dumps(certificate, indent=2, sort_keys=True) + "\n"


def certificate_sha256(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


@dataclass(frozen=True)
class ReplaySummary:
    """Headline values returned by a successful replay."""

    lower_leaves: int
    upper_leaves: int
    lower_nodes: int
    upper_nodes: int
    lower_maximum_depth: int
    upper_maximum_depth: int
    minimum_projection_margin: float
    boundary_scalar_margin: float
    minimum_exact_margin: float
    lower_transcript_sha256: str
    upper_transcript_sha256: str
    certificate_sha256: str


def replay_certificate(
    path: Path = DEFAULT_CERTIFICATE,
) -> ReplaySummary:
    """Regenerate and compare the committed certificate byte for byte."""

    recorded_text = path.read_text(encoding="utf-8")
    recorded = json.loads(recorded_text)
    if recorded.get("kind") != KIND:
        raise AssertionError(f"unexpected certificate kind in {path}")
    parameters = recorded["parameterization"]
    scalar = recorded["boundary_scalar"]
    regenerated_text = render_certificate(
        generate_certificate(
            int(parameters["maximum_depth_limit"]),
            int(scalar["delta_splits"]),
            int(scalar["sine_splits"]),
        )
    )
    if recorded_text != regenerated_text:
        raise AssertionError(f"certificate replay differs from {path}")
    if recorded.get("status") != "certified":
        raise AssertionError("certificate does not prove strict overlap")

    lower = recorded["branches"]["S<=s"]
    upper = recorded["branches"]["S>=s"]
    minimum_projection = min(
        float(value)
        for branch in (lower, upper)
        for value in branch["minimum_lower_bounds"].values()
    )
    scalar_margin = float(scalar["global_lower_bound"])
    exact_margins = recorded["exact_transfer"]["decimal_margins"]
    minimum_exact = min(float(value) for value in exact_margins.values())
    if min(minimum_projection, scalar_margin, minimum_exact) <= 0.0:
        raise AssertionError("certificate contains a nonpositive margin")
    return ReplaySummary(
        lower_leaves=int(lower["leaf_count"]),
        upper_leaves=int(upper["leaf_count"]),
        lower_nodes=int(lower["visited_node_count"]),
        upper_nodes=int(upper["visited_node_count"]),
        lower_maximum_depth=int(lower["maximum_depth"]),
        upper_maximum_depth=int(upper["maximum_depth"]),
        minimum_projection_margin=minimum_projection,
        boundary_scalar_margin=scalar_margin,
        minimum_exact_margin=minimum_exact,
        lower_transcript_sha256=str(lower["transcript_sha256"]),
        upper_transcript_sha256=str(upper["transcript_sha256"]),
        certificate_sha256=certificate_sha256(regenerated_text),
    )


def main() -> None:
    """Write or replay the deterministic correlated outer certificate."""

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", type=Path, default=DEFAULT_CERTIFICATE)
    parser.add_argument(
        "--write-certificate",
        action="store_true",
        help="regenerate and write --certificate instead of replaying it",
    )
    parser.add_argument("--max-depth", type=int, default=DEFAULT_MAX_DEPTH)
    parser.add_argument(
        "--scalar-delta-splits",
        type=int,
        default=DEFAULT_SCALAR_DELTA_SPLITS,
    )
    parser.add_argument(
        "--scalar-sine-splits",
        type=int,
        default=DEFAULT_SCALAR_SINE_SPLITS,
    )
    args = parser.parse_args()

    if args.write_certificate:
        text = render_certificate(
            generate_certificate(
                args.max_depth,
                args.scalar_delta_splits,
                args.scalar_sine_splits,
            )
        )
        args.certificate.parent.mkdir(parents=True, exist_ok=True)
        args.certificate.write_text(text, encoding="utf-8", newline="\n")
        print(
            f"wrote {args.certificate} "
            f"sha256={certificate_sha256(text)}"
        )
        return

    summary = replay_certificate(args.certificate)
    print(
        "deformed Green correlated outer range: PASS "
        f"leaves={summary.lower_leaves}+{summary.upper_leaves} "
        f"nodes={summary.lower_nodes}+{summary.upper_nodes} "
        f"depths={summary.lower_maximum_depth},"
        f"{summary.upper_maximum_depth} "
        f"projection_margin={summary.minimum_projection_margin:.12g} "
        f"scalar_margin={summary.boundary_scalar_margin:.12g} "
        f"exact_margin={summary.minimum_exact_margin:.12g} "
        f"sha256={summary.certificate_sha256}"
    )


if __name__ == "__main__":
    main()
