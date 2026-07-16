#!/usr/bin/env python3
"""Certify the exact correlated L1+T12 co-hit exclusion on a delta range.

This is the range version of :mod:`s17_green_t12_l1_cohit_correlated`.
It proves the same deliberately strong relaxation uniformly for

    0 <= delta <= 19/5000.

The exact channel triangle and L1 centre rectangle are eliminated before
the two-variable owner Farkas LP.  The scaffold quantities are enclosed by
monotone endpoint hulls over the full delta interval.  A fixed balanced
depth-three split gives eight initial channel-orientation cells; descendants
split the longest root-normalized channel, owner, or L1 angle parameter.

SciPy is used only during generation to propose dyadic Farkas multipliers.
Normal replay is solver-free and checks every stored multiplier with outward
binary64 interval arithmetic.  This is a local proof certificate, not an
atlas source.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any

import sympy as sp

import s17_green_t12_l1_cohit_correlated as core


KIND = "s17_green_t12_l1_cohit_correlated_range_farkas_v4"
ROOT = Path(__file__).resolve().parents[1]
DEFAULT_CERTIFICATE = (
    ROOT
    / "doc"
    / "certificates"
    / "s17-green-t12-l1-cohit-correlated-range.cert.json"
)
DEFAULT_MAXIMUM_INCREMENT = Fraction(19, 5000)
DEFAULT_CHANNEL_RADIUS = Fraction(47, 200)
DEFAULT_R_PARTITION_DEPTH = 3
DEFAULT_MAXIMUM_DEPTH = 23
SPLIT_COORDINATES = ("r", "a", "z")


@dataclass(frozen=True)
class RangeParameters:
    maximum_increment: Fraction
    channel_radius: Fraction
    r_partition_depth: int


DEFAULT_PARAMETERS = RangeParameters(
    DEFAULT_MAXIMUM_INCREMENT,
    DEFAULT_CHANNEL_RADIUS,
    DEFAULT_R_PARTITION_DEPTH,
)


def interval_hex(value: core.Interval) -> list[str]:
    return [value.lo.hex(), value.hi.hex()]


def make_range_geometry(parameters: RangeParameters) -> core.Geometry:
    """Return monotone endpoint hulls for the complete delta interval."""

    geometry_parameters = core.ProofParameters(
        parameters.maximum_increment, parameters.channel_radius
    )
    lower = core.make_geometry(
        core.ProofParameters(Fraction(0), parameters.channel_radius)
    )
    upper = core.make_geometry(geometry_parameters)
    delta = core.Interval(
        0.0, core.upper_float(parameters.maximum_increment)
    )

    # On -1<w<0, p increases, u increases, and t decreases with delta.
    t = core.Interval(upper.t.lo, lower.t.hi)
    u = core.Interval(lower.u.lo, upper.u.hi)
    defect_a = core.Interval(upper.defect_a.lo, lower.defect_a.hi)
    # l^2=2-2u decreases; the complementary diagonal increases.
    defect_length = core.Interval(
        upper.defect_length.lo, lower.defect_length.hi
    )
    long_diagonal = core.Interval(
        lower.long_diagonal.lo, upper.long_diagonal.hi
    )
    container_side = core.Interval(
        lower.container_side.lo, upper.container_side.hi
    )
    my = core.Interval(lower.my.lo, upper.my.hi)
    # eta increases from exactly zero.  Include the tiny outward error at 0.
    eta = core.Interval(min(0.0, lower.eta.lo), upper.eta.hi)
    # sqrt(1-l^-2) decreases with l as delta increases.
    zmax = core.Interval(upper.zmax.lo, lower.zmax.hi)
    radius = parameters.channel_radius
    return core.Geometry(
        geometry_parameters,
        delta,
        t,
        u,
        defect_a,
        defect_length,
        long_diagonal,
        container_side,
        my,
        eta,
        zmax,
        core.Interval(core.lower_float(-radius), core.upper_float(radius)),
        core.Interval(-1.0, 1.0),
    )


def validate_range_identities() -> dict[str, str]:
    """Symbolically verify every monotonicity used by the endpoint hulls."""

    w = sp.symbols("w", real=True)
    p = sp.sqrt(2 - w**2)
    u = (p + w) / 2
    t = (p - w) / 2
    defect_a = 1 - u
    defect_square = sp.expand(defect_a**2 + t**2)
    eta_derivative = sp.simplify(1 - 3 * sp.diff(t, w))

    assert sp.simplify(sp.diff(p, w) + w / p) == 0
    assert sp.simplify(p**2 - w**2 - 2 * (1 - w**2)) == 0
    assert sp.simplify(sp.diff(u, w) - (1 - w / p) / 2) == 0
    assert sp.simplify(sp.diff(t, w) + (1 + w / p) / 2) == 0
    assert sp.simplify(defect_square - (2 - 2 * u)) == 0
    assert sp.simplify(
        eta_derivative - (1 + sp.Rational(3, 2) * (1 + w / p))
    ) == 0

    ell = sp.symbols("ell", positive=True)
    long_diagonal = sp.sqrt(4 - ell**2)
    zmax = sp.sqrt(1 - ell**-2)
    assert sp.simplify(sp.diff(long_diagonal, ell) + ell / long_diagonal) == 0
    assert sp.simplify(sp.diff(zmax, ell) - 1 / (ell**3 * zmax)) == 0

    x = sp.symbols("x", nonnegative=True)
    angular_cost = sp.sqrt(2 - x) + x / 2 - sp.sqrt(2)
    angular_cost_derivative = sp.Rational(1, 2) - 1 / (2 * sp.sqrt(2 - x))
    assert sp.simplify(sp.diff(angular_cost, x) - angular_cost_derivative) == 0

    root_two = sp.sqrt(2)
    t0 = (12 + 2 * root_two) / 17
    lambda0 = (40 * root_two + 19) / 17
    assert sp.simplify(lambda0 - (2 * root_two - 1 + 3 * t0)) == 0

    return {
        "range": "w=w0+delta with -1<w<0 and p=sqrt(2-w^2)>abs(w)",
        "p": "dp/dw=-w/p>0",
        "u": "du/dw=(1-w/p)/2>0",
        "t": "dt/dw=-(1+w/p)/2<0",
        "defect": "ell^2=(1-u)^2+t^2=2-2u decreases",
        "long_diagonal": "sqrt(4-ell^2) increases",
        "eta": "deta/dw=1+3(1+w/p)/2>0 and eta(0)=0",
        "zmax": "sqrt(1-ell^-2) decreases",
        "channel_angular_cost": (
            "A'(x)=1/2-1/(2*sqrt(2-x))>0 for 0<=x<1"
        ),
    }


def validate_range_domain(
    parameters: RangeParameters, geometry: core.Geometry
) -> dict[str, Any]:
    """Check the range hulls, angle coverage, and L1 chart prerequisites."""

    identities = validate_range_identities()
    lower = core.make_geometry(
        core.ProofParameters(Fraction(0), parameters.channel_radius)
    )
    upper = core.make_geometry(
        core.ProofParameters(
            parameters.maximum_increment, parameters.channel_radius
        )
    )
    w0 = (6.0 * core.SQRT2 - 15.0) / 17.0
    w1 = w0 + core.rational_interval(parameters.maximum_increment)
    if w0.lo <= -1.0 or w1.hi >= 0.0:
        raise ArithmeticError("scaffold shear left the monotone interval")
    if geometry.eta.lo > 0.0 or geometry.eta.hi < upper.eta.hi:
        raise ArithmeticError("eta range does not contain both endpoints")
    if geometry.defect_length.lo <= 1.0:
        raise ArithmeticError("L1 defect length is not greater than one")
    if geometry.defect_length.hi >= math.sqrt(2.0):
        raise ArithmeticError("L1 defect length reached sqrt(2)")
    if geometry.long_diagonal.lo <= geometry.defect_length.hi:
        raise ArithmeticError("L1 long diagonal is not uniformly longer")

    radius_square = parameters.channel_radius**2
    radius_x = core.Interval(0.0, core.upper_float(radius_square))
    radius_p = core.sqrt_interval(core.TWO - radius_x)
    angular_cost_derivative = core.HALF - core.ONE / (core.TWO * radius_p)
    if angular_cost_derivative.lo <= 0.0:
        raise ArithmeticError("channel angular cost is not increasing")
    boundary = core.channel_terms(
        geometry, core.rational_interval(parameters.channel_radius)
    ).remaining
    if boundary.hi >= 0.0:
        raise ArithmeticError("channel radius does not cover the delta range")
    kappa_lower = (1 - radius_square) / 2
    if kappa_lower <= 0:
        raise ArithmeticError("channel kappa can vanish")
    if parameters.r_partition_depth < 1:
        raise ArithmeticError("range proof requires a positive r partition depth")

    endpoint_hulls = {
        "delta": interval_hex(geometry.delta),
        "t": interval_hex(geometry.t),
        "u": interval_hex(geometry.u),
        "defect_a": interval_hex(geometry.defect_a),
        "defect_length": interval_hex(geometry.defect_length),
        "long_diagonal": interval_hex(geometry.long_diagonal),
        "container_side": interval_hex(geometry.container_side),
        "eta": interval_hex(geometry.eta),
        "zmax": interval_hex(geometry.zmax),
    }
    endpoint_sources = {
        "delta_zero": {
            "t": interval_hex(lower.t),
            "u": interval_hex(lower.u),
            "eta": interval_hex(lower.eta),
            "zmax": interval_hex(lower.zmax),
        },
        "delta_maximum": {
            "t": interval_hex(upper.t),
            "u": interval_hex(upper.u),
            "eta": interval_hex(upper.eta),
            "zmax": interval_hex(upper.zmax),
        },
    }
    return {
        "angle_bound_reserve": -boundary.hi,
        "channel_angular_cost_derivative": interval_hex(
            angular_cost_derivative
        ),
        "channel_boundary_remaining": interval_hex(boundary),
        "channel_radius": str(parameters.channel_radius),
        "delta_interval": ["0", str(parameters.maximum_increment)],
        "endpoint_hulls": endpoint_hulls,
        "endpoint_sources": endpoint_sources,
        "kappa_lower": float(kappa_lower),
        "monotonicity": identities,
        "w_interval": interval_hex(core.Interval(w0.lo, w1.hi)),
    }


def root_box(geometry: core.Geometry) -> core.Box:
    return core.Box(
        geometry.r_range,
        geometry.a_range,
        core.Interval(-geometry.zmax.hi, geometry.zmax.hi),
    )


def normalized_width(
    geometry: core.Geometry, box: core.Box, coordinate: str
) -> float:
    value = getattr(box, coordinate)
    if coordinate == "a":
        denominator = 2.0
    elif coordinate == "z":
        denominator = 2.0 * geometry.zmax.hi
    else:
        denominator = geometry.r_range.hi - geometry.r_range.lo
    return (value.hi - value.lo) / denominator


def split_box(
    geometry: core.Geometry,
    parameters: RangeParameters,
    box: core.Box,
) -> tuple[str, float, core.Box, core.Box]:
    """Apply the pinned r partition, then split the longest parameter."""

    if box.depth < parameters.r_partition_depth:
        coordinate = "r"
    else:
        coordinate = max(
            SPLIT_COORDINATES,
            key=lambda name: (
                normalized_width(geometry, box, name),
                -SPLIT_COORDINATES.index(name),
            ),
        )
    value = getattr(box, coordinate)
    split = value.lo / 2.0 + value.hi / 2.0
    if not value.lo < split < value.hi:
        raise ArithmeticError("range parameter bisection did not shrink")
    lower_fields = {"r": box.r, "a": box.a, "z": box.z}
    upper_fields = dict(lower_fields)
    lower_fields[coordinate] = core.Interval(value.lo, split)
    upper_fields[coordinate] = core.Interval(split, value.hi)
    return (
        coordinate,
        split,
        core.Box(**lower_fields, depth=box.depth + 1),
        core.Box(**upper_fields, depth=box.depth + 1),
    )


def generate_tree(
    geometry: core.Geometry,
    parameters: RangeParameters,
    box: core.Box,
    branch: tuple[str, int, str, int],
    maximum_depth: int,
) -> list[Any]:
    if box.depth < parameters.r_partition_depth:
        coordinate, split, lower, upper = split_box(
            geometry, parameters, box
        )
        return [
            "split",
            coordinate,
            split.hex(),
            generate_tree(
                geometry, parameters, lower, branch, maximum_depth
            ),
            generate_tree(
                geometry, parameters, upper, branch, maximum_depth
            ),
        ]

    rows, remaining = core.build_rows(
        geometry, box.r, box.a, box.z, *branch
    )
    if rows is None:
        return ["prune", remaining.hi.hex()]
    certified = core.certify_box(geometry, box, branch)
    if certified is not None:
        margin, sparse = certified
        return ["leaf", margin.hex(), sparse]
    if box.depth >= maximum_depth:
        raise AssertionError(
            "correlated cohit range generation reached maximum depth: "
            f"{branch, box}"
        )
    coordinate, split, lower, upper = split_box(geometry, parameters, box)
    return [
        "split",
        coordinate,
        split.hex(),
        generate_tree(geometry, parameters, lower, branch, maximum_depth),
        generate_tree(geometry, parameters, upper, branch, maximum_depth),
    ]


def tree_statistics(
    tree: list[Any], depth: int = 0
) -> tuple[int, int, int, int, int, float]:
    """Return nodes, Farkas leaves, prunes, splits, depth, margin."""

    if tree[0] == "leaf":
        return 1, 1, 0, 0, depth, float.fromhex(tree[1])
    if tree[0] == "prune":
        return 1, 0, 1, 0, depth, math.inf
    left = tree_statistics(tree[3], depth + 1)
    right = tree_statistics(tree[4], depth + 1)
    return (
        left[0] + right[0] + 1,
        left[1] + right[1],
        left[2] + right[2],
        left[3] + right[3] + 1,
        max(left[4], right[4]),
        min(left[5], right[5]),
    )


def transcript_sha256(branches: list[list[Any]]) -> str:
    payload = json.dumps(branches, separators=(",", ":"), sort_keys=True)
    return hashlib.sha256(payload.encode("ascii")).hexdigest()


def expected_statement(parameters: RangeParameters) -> dict[str, Any]:
    return {
        "channel": "T12=(p12,p13)",
        "conditional_on_tube": "L1=(p5,p9)",
        "container_increment_interval": [
            "0",
            str(parameters.maximum_increment),
        ],
        "conclusion": (
            "uniformly, no cohit square is interior-disjoint from both "
            "T12 and L1"
        ),
        "forbidden_closed_cohit": ["p9", "p13"],
        "method": (
            "monotone scaffold endpoint hulls; exact channel triangle and "
            "L1 centre rectangle eliminated before owner Farkas LP"
        ),
    }


def r_partition_cells(
    geometry: core.Geometry, parameters: RangeParameters
) -> list[list[str]]:
    cells = [geometry.r_range]
    for _ in range(parameters.r_partition_depth):
        refined = []
        for value in cells:
            middle = value.lo / 2.0 + value.hi / 2.0
            refined.extend(
                (
                    core.Interval(value.lo, middle),
                    core.Interval(middle, value.hi),
                )
            )
        cells = refined
    return [interval_hex(value) for value in cells]


def expected_domain(
    geometry: core.Geometry,
    parameters: RangeParameters,
    maximum_depth: int,
) -> dict[str, Any]:
    return {
        "branch_count": len(core.QD_AXES) * 2 * len(core.FD_AXES) * 2,
        "channel_elimination": "h*max(0,cy+abs(cz)/kappa)",
        "channel_reduced_interval": interval_hex(geometry.r_range),
        "delta_treatment": "monotone outward endpoint hulls",
        "dropped_conditions": [
            "containment of D",
            "containment of F",
            "disjointness of Q and F",
            "all extra scaffold-point exclusions",
        ],
        "fd_axes": list(core.FD_AXES),
        "l1_centre_elimination": "abs(nv)*X(z)+abs(sv)*Y(z)",
        "l1_z_interval": [
            (-geometry.zmax.hi).hex(),
            geometry.zmax.hi.hex(),
        ],
        "maximum_depth": maximum_depth,
        "owner_coordinate_box": [
            "-0x1.0000000000000p-1",
            "0x1.0000000000000p-1",
        ],
        "owner_reduced_interval": [
            "-0x1.0000000000000p+0",
            "0x1.0000000000000p+0",
        ],
        "parameter_split_policy": (
            f"first {parameters.r_partition_depth} levels split r; thereafter "
            "split the longest root-normalized width among r,a,z with "
            "ties r before a before z"
        ),
        "qd_axes": list(core.QD_AXES),
        "r_partition_cells": r_partition_cells(geometry, parameters),
        "r_partition_depth": parameters.r_partition_depth,
        "row_count": core.ROW_COUNT,
        "split_coordinates": list(SPLIT_COORDINATES),
    }


def generate_certificate(
    parameters: RangeParameters = DEFAULT_PARAMETERS,
    maximum_depth: int = DEFAULT_MAXIMUM_DEPTH,
) -> dict[str, Any]:
    core.validate_exact_identities()
    geometry = make_range_geometry(parameters)
    range_audit = validate_range_domain(parameters, geometry)
    branches: list[list[Any]] = []
    root = root_box(geometry)
    for qd_axis in core.QD_AXES:
        for qd_sign in (-1, 1):
            for fd_axis in core.FD_AXES:
                for fd_sign in (-1, 1):
                    branch = (qd_axis, qd_sign, fd_axis, fd_sign)
                    branches.append(
                        [
                            *branch,
                            generate_tree(
                                geometry,
                                parameters,
                                root,
                                branch,
                                maximum_depth,
                            ),
                        ]
                    )
    stats = [tree_statistics(row[4]) for row in branches]
    summary = {
        "accepted_leaves": sum(row[1] for row in stats),
        "binary_splits": sum(row[3] for row in stats),
        "branch_count": len(branches),
        "maximum_depth": max(row[4] for row in stats),
        "minimum_margin": min(row[5] for row in stats).hex(),
        "pruned_leaves": sum(row[2] for row in stats),
        "visited_node_count": sum(row[0] for row in stats),
    }
    return {
        "branches": branches,
        "domain": expected_domain(
            geometry, parameters, maximum_depth
        ),
        "exact_elimination_identities": core.validate_exact_identities(),
        "kind": KIND,
        "proof_parameters": {
            "channel_radius": str(parameters.channel_radius),
            "maximum_increment": str(parameters.maximum_increment),
            "r_partition_depth": parameters.r_partition_depth,
        },
        "range_audit": range_audit,
        "statement": expected_statement(parameters),
        "status": "certified",
        "summary": summary,
        "transcript_sha256": transcript_sha256(branches),
    }


def render_certificate(certificate: dict[str, Any]) -> str:
    return json.dumps(certificate, separators=(",", ":"), sort_keys=True) + "\n"


def certificate_sha256(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def parse_hex(value: Any, label: str) -> float:
    if not isinstance(value, str):
        raise AssertionError(f"{label} is not a string")
    result = float.fromhex(value)
    if not math.isfinite(result) or result.hex() != value:
        raise AssertionError(f"invalid {label}: {value!r}")
    return result


def parse_fraction(value: Any, label: str) -> Fraction:
    if not isinstance(value, str):
        raise AssertionError(f"{label} is not a string")
    try:
        result = Fraction(value)
    except (ValueError, ZeroDivisionError) as error:
        raise AssertionError(f"invalid {label}: {value!r}") from error
    if result <= 0 or str(result) != value:
        raise AssertionError(f"noncanonical {label}: {value!r}")
    return result


def replay_tree(
    geometry: core.Geometry,
    parameters: RangeParameters,
    tree: Any,
    box: core.Box,
    branch: tuple[str, int, str, int],
    maximum_depth: int,
) -> tuple[int, int, int, int, int, float]:
    if not isinstance(tree, list) or not tree:
        raise AssertionError("malformed correlated cohit range tree")
    if tree[0] == "prune":
        if len(tree) != 2 or box.depth < parameters.r_partition_depth:
            raise AssertionError("malformed range prune")
        rows, remaining = core.build_rows(
            geometry, box.r, box.a, box.z, *branch
        )
        if rows is not None or remaining.hi >= 0.0:
            raise AssertionError("invalid range channel prune")
        stored = parse_hex(tree[1], "prune upper")
        if stored != remaining.hi:
            raise AssertionError("stored range prune upper mismatch")
        return 1, 0, 1, 0, box.depth, math.inf
    if tree[0] == "leaf":
        if len(tree) != 3 or box.depth < parameters.r_partition_depth:
            raise AssertionError("malformed range Farkas leaf")
        rows, _ = core.build_rows(
            geometry, box.r, box.a, box.z, *branch
        )
        if rows is None:
            raise AssertionError("range Farkas leaf is channel-infeasible")
        margin = core.replay_weights(rows, tree[2])
        stored = parse_hex(tree[1], "leaf margin")
        if margin != stored:
            raise AssertionError("stored range leaf margin mismatch")
        return 1, 1, 0, 0, box.depth, margin
    if tree[0] != "split" or len(tree) != 5 or box.depth >= maximum_depth:
        raise AssertionError("malformed range split")
    coordinate, split, lower, upper = split_box(
        geometry, parameters, box
    )
    stored = parse_hex(tree[2], "split point")
    if tree[1] != coordinate or stored != split:
        raise AssertionError("range split policy mismatch")
    left = replay_tree(
        geometry,
        parameters,
        tree[3],
        lower,
        branch,
        maximum_depth,
    )
    right = replay_tree(
        geometry,
        parameters,
        tree[4],
        upper,
        branch,
        maximum_depth,
    )
    return (
        left[0] + right[0] + 1,
        left[1] + right[1],
        left[2] + right[2],
        left[3] + right[3] + 1,
        max(left[4], right[4]),
        min(left[5], right[5]),
    )


@dataclass(frozen=True)
class ReplaySummary:
    parameters: RangeParameters
    branches: int
    accepted_leaves: int
    pruned_leaves: int
    binary_splits: int
    visited_nodes: int
    maximum_depth: int
    minimum_margin: float
    transcript_sha256: str
    certificate_sha256: str


def replay_certificate(path: Path = DEFAULT_CERTIFICATE) -> ReplaySummary:
    recorded_text = path.read_text(encoding="utf-8")
    certificate = json.loads(recorded_text)
    if certificate.get("kind") != KIND or certificate.get("status") != "certified":
        raise AssertionError("unexpected correlated cohit range certificate")
    raw_parameters = certificate.get("proof_parameters")
    if not isinstance(raw_parameters, dict) or set(raw_parameters) != {
        "channel_radius",
        "maximum_increment",
        "r_partition_depth",
    }:
        raise AssertionError("missing cohit range proof parameters")
    partition_depth = raw_parameters["r_partition_depth"]
    if not isinstance(partition_depth, int) or partition_depth < 1:
        raise AssertionError("invalid r partition depth")
    parameters = RangeParameters(
        parse_fraction(raw_parameters["maximum_increment"], "maximum increment"),
        parse_fraction(raw_parameters["channel_radius"], "channel radius"),
        partition_depth,
    )
    geometry = make_range_geometry(parameters)
    if certificate.get("statement") != expected_statement(parameters):
        raise AssertionError("correlated cohit range statement mismatch")
    domain = certificate.get("domain")
    if not isinstance(domain, dict):
        raise AssertionError("missing correlated cohit range domain")
    maximum_depth = domain.get("maximum_depth")
    if not isinstance(maximum_depth, int) or domain != expected_domain(
        geometry, parameters, maximum_depth
    ):
        raise AssertionError("correlated cohit range domain mismatch")
    if certificate.get("range_audit") != validate_range_domain(
        parameters, geometry
    ):
        raise AssertionError("correlated cohit range audit mismatch")
    if certificate.get("exact_elimination_identities") != core.validate_exact_identities():
        raise AssertionError("cohit range elimination identity mismatch")

    branches = certificate.get("branches")
    if not isinstance(branches, list):
        raise AssertionError("missing correlated cohit range branches")
    expected = {
        (qa, qs, fa, fs)
        for qa in core.QD_AXES
        for qs in (-1, 1)
        for fa in core.FD_AXES
        for fs in (-1, 1)
    }
    seen: set[tuple[str, int, str, int]] = set()
    stats = []
    root = root_box(geometry)
    for row in branches:
        if not isinstance(row, list) or len(row) != 5:
            raise AssertionError("malformed correlated cohit range branch")
        key = tuple(row[:4])
        if key not in expected or key in seen:
            raise AssertionError(f"invalid range branch key: {key!r}")
        seen.add(key)
        stats.append(
            replay_tree(
                geometry,
                parameters,
                row[4],
                root,
                key,
                maximum_depth,
            )
        )
    if seen != expected:
        raise AssertionError("correlated cohit range branch cover is incomplete")
    summary = {
        "accepted_leaves": sum(row[1] for row in stats),
        "binary_splits": sum(row[3] for row in stats),
        "branch_count": len(branches),
        "maximum_depth": max(row[4] for row in stats),
        "minimum_margin": min(row[5] for row in stats).hex(),
        "pruned_leaves": sum(row[2] for row in stats),
        "visited_node_count": sum(row[0] for row in stats),
    }
    if certificate.get("summary") != summary:
        raise AssertionError("correlated cohit range summary mismatch")
    transcript = transcript_sha256(branches)
    if certificate.get("transcript_sha256") != transcript:
        raise AssertionError("correlated cohit range transcript mismatch")
    return ReplaySummary(
        parameters,
        len(branches),
        summary["accepted_leaves"],
        summary["pruned_leaves"],
        summary["binary_splits"],
        summary["visited_node_count"],
        summary["maximum_depth"],
        float.fromhex(summary["minimum_margin"]),
        transcript,
        certificate_sha256(recorded_text),
    )


def cli_fraction(value: str) -> Fraction:
    try:
        result = Fraction(value)
    except (ValueError, ZeroDivisionError) as error:
        raise argparse.ArgumentTypeError(str(error)) from error
    if result <= 0:
        raise argparse.ArgumentTypeError("value must be positive")
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", type=Path, default=DEFAULT_CERTIFICATE)
    parser.add_argument("--generate", action="store_true")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--maximum-depth", type=int, default=DEFAULT_MAXIMUM_DEPTH)
    parser.add_argument(
        "--maximum-increment",
        type=cli_fraction,
        default=DEFAULT_MAXIMUM_INCREMENT,
    )
    parser.add_argument(
        "--channel-radius", type=cli_fraction, default=DEFAULT_CHANNEL_RADIUS
    )
    parser.add_argument(
        "--r-partition-depth", type=int, default=DEFAULT_R_PARTITION_DEPTH
    )
    args = parser.parse_args()
    if args.generate:
        output = args.output or args.certificate
        parameters = RangeParameters(
            args.maximum_increment,
            args.channel_radius,
            args.r_partition_depth,
        )
        text = render_certificate(
            generate_certificate(parameters, args.maximum_depth)
        )
        output.parent.mkdir(parents=True, exist_ok=True)
        output.write_text(text, encoding="utf-8", newline="\n")
        print(f"wrote {output} sha256={certificate_sha256(text)}")
        return
    if args.output is not None:
        parser.error("--output is only valid with --generate")
    summary = replay_certificate(args.certificate)
    print(
        "correlated Green L1+T12 conditional cohit range certificate: PASS "
        f"delta=[0,{summary.parameters.maximum_increment}] "
        f"branches={summary.branches} leaves={summary.accepted_leaves} "
        f"prunes={summary.pruned_leaves} splits={summary.binary_splits} "
        f"depth={summary.maximum_depth} "
        f"minimum_margin={summary.minimum_margin:.12g} "
        f"transcript={summary.transcript_sha256} "
        f"sha256={summary.certificate_sha256}"
    )


if __name__ == "__main__":
    main()
