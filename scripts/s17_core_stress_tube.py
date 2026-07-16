#!/usr/bin/env python3
"""Replay the robust side-4.6 S17 core-stress orientation-tube theorem.

The inherited continuity-work certificate gives a normalized nonnegative
stress for one *exact* structured frame chart.  This file independently
replays that rational identity and adds a uniform angular perturbation
argument.  No optimizer is imported or invoked during generation or replay.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import sys
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any


if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)


ROOT = Path(__file__).resolve().parents[1]
DEFAULT_CERTIFICATE = (
    ROOT / "doc/certificates/s17-4p6-core-stress-tube.cert.json"
)
BASE_CERTIFICATE = (
    ROOT / "continuity-work/certificates/s17-4p6-core-stress.json"
)
BASE_VERIFIER = (
    ROOT / "continuity-work/scripts/verify_s17_core_stress_certificate.py"
)

SCHEMA = "square-facts.s17-core-stress-orientation-tube.v1"
BASE_SCHEMA = "square-facts.s17-core-stress-candidate.v1"
BASE_CERTIFICATE_SHA256 = (
    "8034a6b7657e164ba5a0a57e3b0e8083d027f5c76da5f34fd3ff64417900ac7f"
)
BASE_VERIFIER_SHA256 = (
    "9c302124062289d7735e8a66821502e7fcb7029a5174ab651a62d991a251f768"
)
# Filled after canonical generation.  Replay rejects even mathematically
# equivalent recodings, so the committed artifact is byte-for-byte pinned.
EXPECTED_CERTIFICATE_SHA256 = (
    "d6e5c31b4e1af6f744631ebd64f3790861e2cc226b243c863afea07316f1b217"
)

SIDE = Fraction(23, 5)
ANGLE_RADIUS = Fraction(1, 600)
SQRT2_STRICT_UPPER = Fraction(10, 7)
ROW_ERROR_CAP = Fraction(1, 75)
BOUNDARY_ERROR_CAP = Fraction(1, 840)
BASE_STRESS_RESERVE = Fraction(1, 72)
ROBUST_STRESS_RESERVE = Fraction(1, 1800)

OBJECTIVE_NUMERATOR = [
    Fraction(-7),
    Fraction(-14),
    Fraction(126),
    Fraction(-196),
    Fraction(63),
]
OBJECTIVE_DENOMINATOR = [
    Fraction(105),
    Fraction(175),
    Fraction(70),
    Fraction(35),
    Fraction(35),
]

AXIS_ORIENTATIONS = {
    0: "horizontal",
    1: "horizontal",
    2: "vertical",
    3: "horizontal",
    4: "vertical",
    5: "vertical",
    6: "vertical",
    7: "horizontal",
}
TILTED = set(range(8, 15))
TRIPLE_ZERO = (Fraction(0), Fraction(0), Fraction(0))

EXPECTED_SUPPORT_LABELS: list[dict[str, Any]] = [
    {
        "kind": "pair",
        "i": 0,
        "j": 1,
        "axis": "L.v",
        "projection_sign": "-1",
    },
    {
        "kind": "pair",
        "i": 1,
        "j": 7,
        "axis": "L.v",
        "projection_sign": "-1",
    },
    {
        "kind": "pair",
        "i": 3,
        "j": 4,
        "axis": "R.u",
        "projection_sign": "-1",
    },
    {
        "kind": "pair",
        "i": 4,
        "j": 12,
        "axis": "R.u",
        "projection_sign": "-1",
    },
    {
        "kind": "pair",
        "i": 7,
        "j": 8,
        "axis": "R.v",
        "projection_sign": "-1",
    },
    {
        "kind": "pair",
        "i": 8,
        "j": 13,
        "axis": "R.v",
        "projection_sign": "-1",
    },
    {
        "kind": "pair",
        "i": 12,
        "j": 14,
        "axis": "L.u",
        "projection_sign": "-1",
    },
    {
        "kind": "pair",
        "i": 13,
        "j": 14,
        "axis": "L.u",
        "projection_sign": "1",
    },
    {"kind": "boundary", "i": 0, "side": "top"},
    {"kind": "boundary", "i": 3, "side": "top"},
    {"kind": "boundary", "i": 4, "side": "right"},
    {"kind": "boundary", "i": 7, "side": "left"},
    {"kind": "boundary", "i": 13, "side": "bottom"},
]


def trim(poly: list[Fraction]) -> list[Fraction]:
    result = list(poly)
    while len(result) > 1 and result[-1] == 0:
        result.pop()
    return result


def parse_poly(values: list[Any]) -> list[Fraction]:
    return trim([Fraction(str(value)) for value in values])


def encode_fraction(value: Fraction) -> str:
    return str(value)


def encode_poly(poly: list[Fraction]) -> list[str]:
    return [encode_fraction(value) for value in trim(poly)]


def encode_values(values: list[Fraction]) -> list[str]:
    """Encode a fixed-length vector without polynomial-style zero trimming."""

    return [encode_fraction(value) for value in values]


def add_poly(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    result = [Fraction(0)] * max(len(a), len(b))
    for index, value in enumerate(a):
        result[index] += value
    for index, value in enumerate(b):
        result[index] += value
    return trim(result)


def sub_poly(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    return add_poly(a, [-value for value in b])


def scale_poly(scale: Fraction, poly: list[Fraction]) -> list[Fraction]:
    return trim([scale * value for value in poly])


def mul_poly(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    result = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, av in enumerate(a):
        for j, bv in enumerate(b):
            result[i + j] += av * bv
    return trim(result)


def is_zero(poly: list[Fraction]) -> bool:
    return all(value == 0 for value in poly)


def compose_affine(
    poly: list[Fraction], start: Fraction, end: Fraction
) -> list[Fraction]:
    """Return ``poly(start + (end-start) u)`` in the power basis."""

    width = end - start
    result = [Fraction(0)] * len(poly)
    for degree, coefficient in enumerate(poly):
        for local_degree in range(degree + 1):
            result[local_degree] += (
                coefficient
                * math.comb(degree, local_degree)
                * start ** (degree - local_degree)
                * width**local_degree
            )
    return trim(result)


def bernstein_coefficients(poly: list[Fraction]) -> list[Fraction]:
    """Convert a power-basis polynomial on [0,1] to Bernstein form."""

    degree = len(poly) - 1
    return [
        sum(
            poly[j] * Fraction(math.comb(k, j), math.comb(degree, j))
            for j in range(k + 1)
        )
        for k in range(degree + 1)
    ]


def bernstein_on(
    poly: list[Fraction], start: Fraction, end: Fraction
) -> list[Fraction]:
    return bernstein_coefficients(compose_affine(poly, start, end))


def sum_rational_terms(
    numerators: list[list[Fraction]], denominators: list[list[Fraction]]
) -> tuple[list[Fraction], list[Fraction]]:
    common = [Fraction(1)]
    for denominator in denominators:
        common = mul_poly(common, denominator)
    total = [Fraction(0)]
    for omitted, numerator in enumerate(numerators):
        factor = [Fraction(1)]
        for index, denominator in enumerate(denominators):
            if index != omitted:
                factor = mul_poly(factor, denominator)
        total = add_poly(total, mul_poly(numerator, factor))
    return trim(total), trim(common)


def parse_triple(values: list[Any]) -> tuple[Fraction, Fraction, Fraction]:
    a0, ac, asin = (Fraction(str(value)) for value in values)
    return a0, ac, asin


def add_triple(
    a: tuple[Fraction, Fraction, Fraction],
    b: tuple[Fraction, Fraction, Fraction],
) -> tuple[Fraction, Fraction, Fraction]:
    return a[0] + b[0], a[1] + b[1], a[2] + b[2]


def scale_triple(
    scale: Fraction, value: tuple[Fraction, Fraction, Fraction]
) -> tuple[Fraction, Fraction, Fraction]:
    return scale * value[0], scale * value[1], scale * value[2]


def sub_triple(
    a: tuple[Fraction, Fraction, Fraction],
    b: tuple[Fraction, Fraction, Fraction],
) -> tuple[Fraction, Fraction, Fraction]:
    return add_triple(a, scale_triple(Fraction(-1), b))


def trig_linear_num(values: tuple[Fraction, Fraction, Fraction]) -> list[Fraction]:
    a0, ac, asin = values
    # cos(theta)=(1-t^2)/(1+t^2), sin(theta)=2t/(1+t^2).
    return trim([a0 + ac, 2 * asin, a0 - ac])


def orientation_kind(square: int) -> str:
    if square in TILTED:
        return "tilted"
    return AXIS_ORIENTATIONS[square]


def axis_kind(square: int) -> str:
    return "tilted" if square in TILTED else "axis_aligned"


def axis_components(
    square: int, axis_name: str
) -> tuple[
    tuple[Fraction, Fraction, Fraction],
    tuple[Fraction, Fraction, Fraction],
]:
    kind = orientation_kind(square)
    if kind == "horizontal":
        if axis_name == "u":
            return (Fraction(1), Fraction(0), Fraction(0)), TRIPLE_ZERO
        if axis_name == "v":
            return TRIPLE_ZERO, (Fraction(1), Fraction(0), Fraction(0))
    elif kind == "vertical":
        if axis_name == "u":
            return TRIPLE_ZERO, (Fraction(1), Fraction(0), Fraction(0))
        if axis_name == "v":
            return (Fraction(-1), Fraction(0), Fraction(0)), TRIPLE_ZERO
    elif kind == "tilted":
        if axis_name == "u":
            return (Fraction(0), Fraction(1), Fraction(0)), (
                Fraction(0),
                Fraction(0),
                Fraction(1),
            )
        if axis_name == "v":
            return (Fraction(0), Fraction(0), Fraction(-1)), (
                Fraction(0),
                Fraction(1),
                Fraction(0),
            )
    raise AssertionError(f"bad frame axis: square={square} axis={axis_name}")


def support_term(
    square: int, owner: int
) -> tuple[Fraction, Fraction, Fraction]:
    if axis_kind(square) == axis_kind(owner):
        return Fraction(1), Fraction(0), Fraction(0)
    return Fraction(0), Fraction(1), Fraction(1)


def add_expr_term(
    terms: dict[tuple[str, int], tuple[Fraction, Fraction, Fraction]],
    field: str,
    index: int,
    coefficient: tuple[Fraction, Fraction, Fraction],
) -> None:
    key = field, index
    terms[key] = add_triple(terms.get(key, TRIPLE_ZERO), coefficient)
    if terms[key] == TRIPLE_ZERO:
        del terms[key]


def derived_expression(label: dict[str, Any]) -> dict[str, Any]:
    """Derive one frozen signed margin from its geometric row label."""

    terms: dict[tuple[str, int], tuple[Fraction, Fraction, Fraction]] = {}
    constant = TRIPLE_ZERO
    if label["kind"] == "pair":
        side, axis_name = str(label["axis"]).split(".")
        i = int(label["i"])
        j = int(label["j"])
        sign = Fraction(str(label["projection_sign"]))
        owner = i if side == "L" else j
        axis_x, axis_y = axis_components(owner, axis_name)
        add_expr_term(terms, "x", j, scale_triple(sign, axis_x))
        add_expr_term(terms, "x", i, scale_triple(-sign, axis_x))
        add_expr_term(terms, "y", j, scale_triple(sign, axis_y))
        add_expr_term(terms, "y", i, scale_triple(-sign, axis_y))
        support = add_triple(support_term(i, owner), support_term(j, owner))
        constant = scale_triple(Fraction(-1, 2), support)
    elif label["kind"] == "boundary":
        i = int(label["i"])
        side = str(label["side"])
        radius = (
            (Fraction(0), Fraction(1, 2), Fraction(1, 2))
            if i in TILTED
            else (Fraction(1, 2), Fraction(0), Fraction(0))
        )
        if side == "left":
            add_expr_term(terms, "x", i, (Fraction(1), Fraction(0), Fraction(0)))
            constant = scale_triple(Fraction(-1), radius)
        elif side == "right":
            add_expr_term(terms, "x", i, (Fraction(-1), Fraction(0), Fraction(0)))
            constant = sub_triple((SIDE, Fraction(0), Fraction(0)), radius)
        elif side == "bottom":
            add_expr_term(terms, "y", i, (Fraction(1), Fraction(0), Fraction(0)))
            constant = scale_triple(Fraction(-1), radius)
        elif side == "top":
            add_expr_term(terms, "y", i, (Fraction(-1), Fraction(0), Fraction(0)))
            constant = sub_triple((SIDE, Fraction(0), Fraction(0)), radius)
        else:
            raise AssertionError(f"bad wall side: {side}")
    else:
        raise AssertionError(f"bad row kind: {label['kind']}")
    return {"const": constant, "terms": terms}


def encoded_expression(expression: dict[str, Any]) -> dict[str, Any]:
    terms: dict[tuple[str, int], tuple[Fraction, Fraction, Fraction]] = {}
    for term in expression["terms"]:
        add_expr_term(
            terms,
            str(term["field"]),
            int(term["index"]),
            parse_triple(term["coeff"]),
        )
    return {"const": parse_triple(expression["const"]), "terms": terms}


def stress_sum(
    support: list[dict[str, Any]],
    term_numerators: list[list[Fraction]],
    trig_denominator: list[Fraction],
) -> tuple[list[Fraction], list[Fraction]]:
    numerators = []
    denominators = []
    for row, term_numerator in zip(support, term_numerators):
        numerators.append(mul_poly(parse_poly(row["numerator"]), term_numerator))
        denominators.append(
            mul_poly(parse_poly(row["denominator"]), trig_denominator)
        )
    return sum_rational_terms(numerators, denominators)


def relative_path(path: Path) -> str:
    return str(path.resolve().relative_to(ROOT))


def file_sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _require(condition: bool, message: str) -> None:
    if not condition:
        raise AssertionError(message)


def audit_base_certificate(
    certificate_path: Path = BASE_CERTIFICATE,
    verifier_path: Path = BASE_VERIFIER,
) -> dict[str, Any]:
    """Independently replay the inherited exact rational stress identity."""

    certificate_raw = certificate_path.read_bytes()
    verifier_raw = verifier_path.read_bytes()
    _require(
        hashlib.sha256(certificate_raw).hexdigest() == BASE_CERTIFICATE_SHA256,
        "inherited core-stress certificate hash mismatch",
    )
    _require(
        hashlib.sha256(verifier_raw).hexdigest() == BASE_VERIFIER_SHA256,
        "inherited core-stress verifier hash mismatch",
    )
    payload = json.loads(certificate_raw)
    _require(payload.get("schema") == BASE_SCHEMA, "base schema mismatch")
    _require(payload.get("interval") == [0, 1], "base interval mismatch")
    support = payload.get("support")
    _require(isinstance(support, list), "base support is not a list")
    labels = [row.get("label") for row in support]
    _require(labels == EXPECTED_SUPPORT_LABELS, "base signed support word mismatch")

    weight_sign_checks = []
    for index, row in enumerate(support):
        numerator = parse_poly(row["numerator"])
        denominator = parse_poly(row["denominator"])
        numerator_bernstein = bernstein_on(numerator, Fraction(0), Fraction(1))
        denominator_bernstein = bernstein_on(
            denominator, Fraction(0), Fraction(1)
        )
        _require(
            all(value >= 0 for value in numerator_bernstein),
            f"negative stress numerator at row {index}",
        )
        _require(
            all(value > 0 for value in denominator_bernstein),
            f"nonpositive stress denominator at row {index}",
        )
        weight_sign_checks.append(
            {
                "row": index,
                "numerator_bernstein": encode_values(numerator_bernstein),
                "denominator_bernstein": encode_values(denominator_bernstein),
                "numerator_min": encode_fraction(min(numerator_bernstein)),
                "denominator_min": encode_fraction(min(denominator_bernstein)),
            }
        )

    identity = payload.get("identity")
    _require(isinstance(identity, dict), "base identity missing")
    _require(identity.get("coordinate_count") == 15, "coordinate count mismatch")
    trig_denominator = parse_poly(identity.get("trig_denominator", []))
    _require(trig_denominator == [Fraction(1), Fraction(0), Fraction(1)],
             "trigonometric denominator mismatch")
    expressions = identity.get("row_expressions")
    _require(
        isinstance(expressions, list) and len(expressions) == len(support),
        "row expression count mismatch",
    )
    for index, (label, expression) in enumerate(zip(labels, expressions)):
        _require(
            derived_expression(label) == encoded_expression(expression),
            f"derived signed-margin expression mismatch at row {index}",
        )

    weight_numerators = [parse_poly(row["numerator"]) for row in support]
    weight_denominators = [parse_poly(row["denominator"]) for row in support]
    sum_num, sum_den = sum_rational_terms(
        weight_numerators, weight_denominators
    )
    normalization_residual = sub_poly(sum_num, sum_den)
    _require(is_zero(normalization_residual), "stress weights do not sum to one")

    coordinate_residuals = []
    for field in ("x", "y"):
        for coordinate in range(15):
            terms = [[Fraction(0)] for _ in support]
            for row_index, expression in enumerate(expressions):
                for term in expression["terms"]:
                    if (
                        term["field"] == field
                        and int(term["index"]) == coordinate
                    ):
                        terms[row_index] = add_poly(
                            terms[row_index],
                            trig_linear_num(parse_triple(term["coeff"])),
                        )
            numerator, _ = stress_sum(support, terms, trig_denominator)
            _require(
                is_zero(numerator),
                f"center cancellation failed for {field}_{coordinate}",
            )
            coordinate_residuals.append(
                {"field": field, "index": coordinate, "numerator": ["0"]}
            )

    constant_terms = [
        trig_linear_num(parse_triple(expression["const"]))
        for expression in expressions
    ]
    objective_num, objective_den = stress_sum(
        support, constant_terms, trig_denominator
    )
    encoded_objective_num = parse_poly(payload["objective"]["numerator"])
    encoded_objective_den = parse_poly(payload["objective"]["denominator"])
    _require(
        encoded_objective_num == OBJECTIVE_NUMERATOR
        and encoded_objective_den == OBJECTIVE_DENOMINATOR,
        "base objective polynomial mismatch",
    )
    objective_residual = sub_poly(
        mul_poly(objective_num, encoded_objective_den),
        mul_poly(encoded_objective_num, objective_den),
    )
    _require(is_zero(objective_residual), "base objective identity mismatch")

    return {
        "certificate": {
            "path": relative_path(certificate_path),
            "sha256": BASE_CERTIFICATE_SHA256,
            "bytes": len(certificate_raw),
            "schema": BASE_SCHEMA,
        },
        "original_verifier_provenance": {
            "path": relative_path(verifier_path),
            "sha256": BASE_VERIFIER_SHA256,
            "bytes": len(verifier_raw),
            "executed_by_this_replay": False,
        },
        "independent_checks": {
            "support_size": len(support),
            "support_labels": labels,
            "weight_sign_checks": weight_sign_checks,
            "weights_nonnegative": True,
            "weight_denominators_positive": True,
            "weights_sum_to_one": True,
            "normalization_residual": encode_poly(normalization_residual),
            "coordinate_count": 15,
            "coordinate_residual_count": len(coordinate_residuals),
            "all_center_coefficients_cancel": True,
            "objective_identity": True,
            "objective_residual": encode_poly(objective_residual),
        },
    }


def objective_gap_certificate() -> dict[str, Any]:
    """Certify N/D < -1/72 on [0,1] using four exact pieces."""

    comparison = sub_poly(
        scale_poly(Fraction(-72), OBJECTIVE_NUMERATOR),
        OBJECTIVE_DENOMINATOR,
    )
    expected = [
        Fraction(399),
        Fraction(833),
        Fraction(-9142),
        Fraction(14077),
        Fraction(-4571),
    ]
    _require(comparison == expected, "-72N-D identity mismatch")
    denominator_bernstein = bernstein_on(
        OBJECTIVE_DENOMINATOR, Fraction(0), Fraction(1)
    )
    _require(
        all(value > 0 for value in denominator_bernstein),
        "objective denominator is not positive",
    )
    pieces = []
    for index in range(4):
        start = Fraction(index, 4)
        end = Fraction(index + 1, 4)
        coefficients = bernstein_on(comparison, start, end)
        _require(
            all(value > 0 for value in coefficients),
            f"objective comparison is not positive on piece {index}",
        )
        pieces.append(
            {
                "interval": [encode_fraction(start), encode_fraction(end)],
                "coefficients": encode_values(coefficients),
                "minimum_coefficient": encode_fraction(min(coefficients)),
            }
        )
    global_minimum = min(
        Fraction(value)
        for piece in pieces
        for value in piece["coefficients"]
    )
    return {
        "objective": {
            "numerator": encode_poly(OBJECTIVE_NUMERATOR),
            "denominator": encode_poly(OBJECTIVE_DENOMINATOR),
        },
        "denominator_bernstein_on_unit_interval": encode_values(
            denominator_bernstein
        ),
        "denominator_minimum_coefficient": encode_fraction(
            min(denominator_bernstein)
        ),
        "comparison_identity": "P=-72*N-D",
        "comparison_polynomial": encode_poly(comparison),
        "pieces": pieces,
        "piece_count": 4,
        "minimum_comparison_bernstein_coefficient": encode_fraction(
            global_minimum
        ),
        "conclusion": "q(t)=N(t)/D(t)<-1/72 for every 0<=t<=1",
    }


def perturbation_certificate() -> dict[str, Any]:
    """Check the exact rational budget for the orientation tube."""

    sqrt2_square_reserve = SQRT2_STRICT_UPPER**2 - 2
    owner_center_upper = SQRT2_STRICT_UPPER * SIDE * ANGLE_RADIUS
    other_support_upper = SQRT2_STRICT_UPPER * ANGLE_RADIUS
    pair_upper = owner_center_upper + other_support_upper
    boundary_upper = SQRT2_STRICT_UPPER * ANGLE_RADIUS / 2
    reserve = BASE_STRESS_RESERVE - ROW_ERROR_CAP
    _require(
        sqrt2_square_reserve > 0, "the asserted strict sqrt(2) bound failed"
    )
    _require(pair_upper == ROW_ERROR_CAP, "pair perturbation budget mismatch")
    _require(
        boundary_upper == BOUNDARY_ERROR_CAP,
        "boundary perturbation budget mismatch",
    )
    _require(
        reserve == ROBUST_STRESS_RESERVE,
        "robust stress reserve mismatch",
    )
    return {
        "constants": {
            "container_side_L": encode_fraction(SIDE),
            "angle_radius_epsilon": encode_fraction(ANGLE_RADIUS),
            "strict_sqrt2_upper": encode_fraction(SQRT2_STRICT_UPPER),
            "sqrt2_upper_squared_minus_2": encode_fraction(
                sqrt2_square_reserve
            ),
            "uniform_row_error_cap": encode_fraction(ROW_ERROR_CAP),
            "base_stress_reserve": encode_fraction(BASE_STRESS_RESERVE),
            "robust_stress_reserve": encode_fraction(ROBUST_STRESS_RESERVE),
        },
        "analytic_lemmas": [
            "2*sin(delta/2)<=delta for 0<=delta<=1/600",
            "the diameter of [0,L]^2 is sqrt(2)*L",
            "h(phi)=(|cos(phi)|+|sin(phi)|)/2 is sqrt(2)/2-Lipschitz",
            "the relative angle of two frames changes by at most the sum of their angular changes",
        ],
        "pair_row": {
            "formula": "m=sigma*(c_j-c_i).n-h_i(n)-h_j(n)",
            "owner_axis_chord_change_upper": "epsilon",
            "center_term_error_upper": "sqrt(2)*L*epsilon",
            "owner_support_error": "0",
            "other_relative_angle_change_upper": "2*epsilon",
            "other_support_error_upper": "sqrt(2)*epsilon",
            "total_error_strict_upper_formula": "sqrt(2)*(L+1)*epsilon",
            "rational_owner_center_upper_using_sqrt2_lt_10_over_7": encode_fraction(
                owner_center_upper
            ),
            "rational_other_support_upper_using_sqrt2_lt_10_over_7": encode_fraction(
                other_support_upper
            ),
            "rational_total_upper": encode_fraction(pair_upper),
            "strict_conclusion": "|m_actual-m_frozen|<1/75",
        },
        "boundary_row": {
            "wall_normal": "fixed",
            "center_term_error": "0",
            "support_error_strict_upper_formula": "sqrt(2)*epsilon/2",
            "rational_upper_using_sqrt2_lt_10_over_7": encode_fraction(
                boundary_upper
            ),
            "strict_conclusion": "|m_actual-m_frozen|<1/840<1/75",
        },
        "stress_budget": {
            "identity": "1/72-1/75=1/1800",
            "weighted_actual_margin_upper": "q+1/75<-1/1800",
            "weighted_actual_margin_lower_if_rows_nonnegative": "0",
            "contradiction": True,
        },
    }


def theorem_statement() -> dict[str, Any]:
    return {
        "name": "robust side-4.6 core-stress orientation-tube theorem",
        "scope": (
            "a labelled 15-square core selected from a putative packing of "
            "17 interior-disjoint unit squares in [0,23/5]^2"
        ),
        "local_not_global": (
            "this excludes the pinned signed chart and does not assert that "
            "every putative 17-square packing enters the chart"
        ),
        "hypotheses": {
            "centers": (
                "c_0,...,c_14 are arbitrary points of [0,23/5]^2; no "
                "anchor-coordinate approximation is assumed"
            ),
            "structured_frames": {
                "horizontal_angle_0": [0, 1, 3, 7],
                "vertical_angle_pi_over_2": [2, 4, 5, 6],
                "common_tilt_angle_theta": [8, 9, 10, 11, 12, 13, 14],
                "tilt_parameter": "t=tan(theta/2)",
                "tilt_parameter_interval": ["0", "1"],
            },
            "angular_distance": {
                "definition": (
                    "d_square(alpha,beta)=min_{k in Z} "
                    "|alpha-beta-k*pi/2|"
                ),
                "maximum": "1/600",
                "ordinary_lift_bound": (
                    "after the role-compatible square-symmetry choice, each "
                    "lifted actual angle alpha_i satisfies "
                    "|alpha_i-alpha_i_structured|<=1/600; its labelled frame "
                    "is u_i=(cos(alpha_i),sin(alpha_i)), "
                    "v_i=(-sin(alpha_i),cos(alpha_i))"
                ),
                "role_compatible_lift": (
                    "for every square choose a minimizing square-symmetry "
                    "representative whose labelled u/v roles are those in "
                    "the signed support word"
                ),
                "independence": (
                    "the fifteen actual frame perturbations are independent; "
                    "only the structured tilted frames share theta"
                ),
            },
            "signed_support_word": EXPECTED_SUPPORT_LABELS,
            "role_requirement": (
                "L/R owner, u/v owner axis, projection sign, boundary side, "
                "and square labels are exactly those of the support word"
            ),
            "actual_rows": (
                "all thirteen actual signed pair/boundary margins, evaluated "
                "with the actual frames and arbitrary centers, are nonnegative"
            ),
        },
        "conclusion": (
            "the hypotheses are inconsistent: their normalized nonnegative "
            "stress would give a weighted actual-margin sum strictly below "
            "-1/1800 although every summand is nonnegative"
        ),
    }


def generate_certificate(
    base_certificate: Path = BASE_CERTIFICATE,
    base_verifier: Path = BASE_VERIFIER,
) -> dict[str, Any]:
    return {
        "schema": SCHEMA,
        "status": "certified",
        "statement": theorem_statement(),
        "base_stress_audit": audit_base_certificate(
            base_certificate, base_verifier
        ),
        "objective_gap": objective_gap_certificate(),
        "orientation_perturbation": perturbation_certificate(),
        "replay": {
            "arithmetic": "exact fractions and exact Bernstein coefficients",
            "optimizer_required": False,
            "canonical_json": "sorted keys, indent 2, ASCII, final newline",
        },
    }


def canonical_bytes(data: Any) -> bytes:
    return (
        json.dumps(data, sort_keys=True, indent=2, ensure_ascii=True) + "\n"
    ).encode("ascii")


@dataclass(frozen=True)
class ReplaySummary:
    support_size: int
    objective_pieces: int
    minimum_comparison_coefficient: Fraction
    row_error_cap: Fraction
    robust_reserve: Fraction
    certificate_sha256: str


def replay_certificate(
    certificate: Path = DEFAULT_CERTIFICATE,
    base_certificate: Path = BASE_CERTIFICATE,
    base_verifier: Path = BASE_VERIFIER,
) -> ReplaySummary:
    raw = certificate.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    _require(
        digest == EXPECTED_CERTIFICATE_SHA256,
        "robust core-stress certificate hash mismatch",
    )
    data = json.loads(raw)
    _require(raw == canonical_bytes(data), "certificate JSON is not canonical")
    expected = generate_certificate(base_certificate, base_verifier)
    _require(data == expected, "certificate payload differs from exact replay")
    return ReplaySummary(
        support_size=len(data["statement"]["hypotheses"]["signed_support_word"]),
        objective_pieces=int(data["objective_gap"]["piece_count"]),
        minimum_comparison_coefficient=Fraction(
            data["objective_gap"][
                "minimum_comparison_bernstein_coefficient"
            ]
        ),
        row_error_cap=Fraction(
            data["orientation_perturbation"]["constants"][
                "uniform_row_error_cap"
            ]
        ),
        robust_reserve=Fraction(
            data["orientation_perturbation"]["constants"][
                "robust_stress_reserve"
            ]
        ),
        certificate_sha256=digest,
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--certificate", type=Path, default=DEFAULT_CERTIFICATE
    )
    parser.add_argument("--generate", action="store_true")
    args = parser.parse_args()
    if args.generate:
        data = generate_certificate()
        raw = canonical_bytes(data)
        args.certificate.parent.mkdir(parents=True, exist_ok=True)
        args.certificate.write_bytes(raw)
        print(
            f"wrote {args.certificate} sha256={hashlib.sha256(raw).hexdigest()}",
            flush=True,
        )
        return
    summary = replay_certificate(args.certificate)
    print(
        "S17 side-4.6 robust core-stress tube: PASS "
        f"support={summary.support_size} pieces={summary.objective_pieces} "
        f"row_error<{summary.row_error_cap} "
        f"reserve={summary.robust_reserve} "
        f"sha256={summary.certificate_sha256}",
        flush=True,
    )


if __name__ == "__main__":
    main()
