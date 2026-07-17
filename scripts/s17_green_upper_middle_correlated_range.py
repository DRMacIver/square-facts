#!/usr/bin/env python3
"""Certify the Green upper-middle clauses through ``delta=1/200``.

The legacy upper-middle checker deliberately forgets the correlations among
the deformed scaffold quantities

``w=w0+delta, p=sqrt(2-w^2), t=(p-w)/2, u=(p+w)/2, a=1-u``.

One coarse independent box is still enough for the structural, owner, and
nonstrict families through ``delta=1/200``.  It is not enough for either all
42 strict projection charts or the twelve weak charts.  This checker covers
both families by twenty-eight exact ``Q(sqrt(2))`` endpoint slabs.  Square-root
endpoints are enclosed by an exact integer bisection; no floating-point value
participates even in locating the bracket.

The upper ``L1`` wall has coordinate ``y0+eta``, where
``eta=delta+3*(t0-t)``.  Every projection target is nondecreasing in that
wall coordinate, so these nine upper-wall checks also cover the reflected
lower ``R1`` wall, whose coordinate is only ``y0``.  The two outer tangent
signs that defeated the old independent box are handled by the exact
identity

``dF_z/dw=(1-z^2)(1-w/p)/2+z(1+w/p)>0``.

Normal replay authenticates the unchanged first twenty-six slab records
against their previously replayed certificate, regenerates the two appended
slabs and every range-wide audit, and reconstructs the compact manifest byte
for byte.  The optional full-generation path still recomputes all twenty-eight
slabs.  Neither path invokes an optimizer or numerical solver.  This is a
local theorem checker, not an atlas source.
"""

from __future__ import annotations

import argparse
import builtins
import contextlib
import functools
import hashlib
import json
import os
import subprocess
import sys
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Iterator

# Every exact fold spawned by this module runs with this guard enabled.  Put
# it before importing either SymPy or the legacy kernel so an accidental
# numerical-solver dependency is detected even during module import.
if os.environ.get("S17_EXACT_REPLAY_IMPORT_GUARD") == "1":
    _unguarded_import = builtins.__import__

    def _exact_replay_import(
        name: str, *args: object, **kwargs: object
    ) -> object:
        level = kwargs.get("level", args[3] if len(args) > 3 else 0)
        if level == 0 and (name == "numpy" or name.startswith("scipy")):
            raise AssertionError(f"numerical solver import during exact replay: {name}")
        return _unguarded_import(name, *args, **kwargs)

    builtins.__import__ = _exact_replay_import

import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

import s17_green_upper_middle_perturbation as base  # noqa: E402


Q = base.Q
Interval = base.Interval
OUTER_CEILING_INCREMENT = Fraction(712_759_441, 500_000_000_000)
MAX_INCREMENT = Fraction(1, 200)
SLAB_ENDPOINTS = (
    Fraction(0),
    Fraction(1, 5_000),
    Fraction(1, 2_500),
    Fraction(3, 5_000),
    Fraction(1, 1_250),
    Fraction(1, 1_000),
    Fraction(3, 2_500),
    Fraction(7, 5_000),
    OUTER_CEILING_INCREMENT,
    Fraction(3, 2_000),
    Fraction(17, 10_000),
    Fraction(481, 250_000),
    Fraction(21, 10_000),
    Fraction(23, 10_000),
    Fraction(1, 400),
    Fraction(27, 10_000),
    Fraction(29, 10_000),
    Fraction(3, 1_000),
    Fraction(31, 10_000),
    Fraction(2, 625),
    Fraction(33, 10_000),
    Fraction(17, 5_000),
    Fraction(7, 2_000),
    Fraction(19, 5_000),
    Fraction(1, 250),
    Fraction(17, 4_000),
    Fraction(9, 2_000),
    Fraction(19, 4_000),
    MAX_INCREMENT,
)
SQRT_DECIMAL_PLACES = 40
KIND = "s17_green_upper_middle_correlated_range_v8"
THEOREM_SCOPE = (
    f"bottom-anchored deformed Green scaffold for 0 <= delta <= "
    f"{MAX_INCREMENT}; L1 upper loss and R1 upper loss"
)
DEFAULT_CERTIFICATE = (
    ROOT
    / "doc"
    / "certificates"
    / "s17-green-upper-middle-correlated-range.cert.json"
)
PREFIX_CERTIFICATE = (
    ROOT
    / "doc"
    / "certificates"
    / "s17-green-upper-middle-correlated-range-d0045-prefix.cert.json"
)
PREFIX_CERTIFICATE_SHA256 = (
    "2c76b31f85e9b2df38b8ef36a1821be6c0f9745ca4acf4912279298d3e9e4ee8"
)
PREFIX_SLAB_COUNT = 26
PREFIX_SLAB_CANONICAL_BYTES = 73_267
PREFIX_SLAB_SHA256 = (
    "17934b83aff9c88607b49713bc23ac2fe57a29a9d0773ae16aa46bf8f34f453b"
)
APPENDED_SLAB_INDICES = (26, 27)


def _exact_q_record(value: Q) -> dict[str, str]:
    return value.as_json()


def _exact_interval_record(value: Interval) -> dict[str, dict[str, str]]:
    return {
        "lower": _exact_q_record(value.lo),
        "upper": _exact_q_record(value.hi),
    }


def sqrt_q_interval(value: Q, places: int = SQRT_DECIMAL_PLACES) -> Interval:
    """Return a certified rational bracket for ``sqrt(value)``.

    The bracket has width ``10**(-places)``.  Integer bisection makes its
    construction deterministic and keeps every comparison in
    ``Q(sqrt(2))``.
    """

    if value.sign() <= 0:
        raise ValueError("square-root radicand must be positive")
    if places < 1:
        raise ValueError("square-root precision must be positive")
    scale = 10**places
    lower_numerator = 0
    upper_numerator = 2 * scale
    while (
        value
        - Q(Fraction(upper_numerator, scale))
        * Q(Fraction(upper_numerator, scale))
    ).sign() >= 0:
        upper_numerator *= 2
    while upper_numerator - lower_numerator > 1:
        middle = (lower_numerator + upper_numerator) // 2
        candidate = Q(Fraction(middle, scale))
        if (value - candidate * candidate).sign() >= 0:
            lower_numerator = middle
        else:
            upper_numerator = middle
    lower = Q(Fraction(lower_numerator, scale))
    upper = Q(Fraction(upper_numerator, scale))
    assert upper_numerator == lower_numerator + 1
    assert (value - lower * lower).sign() >= 0
    assert (upper * upper - value).sign() > 0
    return Interval(lower, upper)


@dataclass(frozen=True)
class ScaffoldEndpoint:
    delta: Fraction
    w: Q
    p_squared: Q
    p: Interval
    t: Interval
    u: Interval
    a: Interval
    mx: Interval
    eta: Interval

    def record(self) -> dict[str, object]:
        return {
            "delta": str(self.delta),
            "w": _exact_q_record(self.w),
            "p_squared": _exact_q_record(self.p_squared),
            "p": _exact_interval_record(self.p),
            "t": _exact_interval_record(self.t),
            "u": _exact_interval_record(self.u),
            "a": _exact_interval_record(self.a),
            "mx": _exact_interval_record(self.mx),
            "eta": _exact_interval_record(self.eta),
        }


@functools.lru_cache(maxsize=None)
def scaffold_at(delta: Fraction) -> ScaffoldEndpoint:
    """Enclose every nonlinear scaffold quantity at one exact endpoint."""

    delta = Fraction(delta)
    if not 0 <= delta <= MAX_INCREMENT:
        raise ValueError(delta)
    w = base.U0 - base.T0 + delta
    p_squared = Q(2) - w * w
    p = sqrt_q_interval(p_squared)
    t = (p - w) * Fraction(1, 2)
    u = (p + w) * Fraction(1, 2)
    a = 1 - u
    mx = Interval.coerce(base.SQRT2_Q) - t * Fraction(1, 2)
    eta = Interval.coerce(Q(delta)) + 3 * (Interval.coerce(base.T0) - t)
    return ScaffoldEndpoint(delta, w, p_squared, p, t, u, a, mx, eta)


@dataclass(frozen=True)
class SlabConstants:
    index: int
    lower: Fraction
    upper: Fraction
    T: Interval
    U: Interval
    A: Interval
    MX: Interval
    Y0: Interval
    eta: Interval

    def record(self) -> dict[str, object]:
        return {
            "slab_index": self.index,
            "delta_interval": [str(self.lower), str(self.upper)],
            "installed_intervals": {
                "T": _exact_interval_record(self.T),
                "U": _exact_interval_record(self.U),
                "A": _exact_interval_record(self.A),
                "MX": _exact_interval_record(self.MX),
                "Y0": _exact_interval_record(self.Y0),
                "eta": _exact_interval_record(self.eta),
            },
        }


@functools.lru_cache(maxsize=None)
def slab_constants(index: int) -> SlabConstants:
    """Return monotone exact endpoint hulls for one projection slab."""

    if not 0 <= index < len(SLAB_ENDPOINTS) - 1:
        raise IndexError(index)
    lower = SLAB_ENDPOINTS[index]
    upper = SLAB_ENDPOINTS[index + 1]
    at_lower = scaffold_at(lower)
    at_upper = scaffold_at(upper)

    # On the certified domain t decreases, while u, mx, and eta increase.
    t = Interval(at_upper.t.lo, at_lower.t.hi)
    u = Interval(at_lower.u.lo, at_upper.u.hi)
    a = Interval(1 - at_upper.u.hi, 1 - at_lower.u.lo)
    mx = Interval(at_lower.mx.lo, at_upper.mx.hi)
    eta = Interval(at_lower.eta.lo, at_upper.eta.hi)
    y0 = eta + base.Y00
    return SlabConstants(index, lower, upper, t, u, a, mx, y0, eta)


def _range_constants(delta: Fraction) -> dict[str, object]:
    """Return the legacy safe independent hull at a chosen range."""

    return {
        "DELTA": delta,
        "T": Interval(base.T0 - delta, base.T0),
        "U": Interval(base.U0, base.U0 + delta),
        "A": Interval(base.A0 - delta, base.A0),
        "MX": Interval(base.MX0, base.MX0 + delta * Fraction(1, 2)),
        "Y0": Interval(base.Y00, base.Y00 + 4 * delta),
    }


@contextlib.contextmanager
def _installed(replacements: dict[str, object]) -> Iterator[None]:
    previous = {name: getattr(base, name) for name in replacements}
    try:
        for name, value in replacements.items():
            setattr(base, name, value)
        yield
    finally:
        for name, value in previous.items():
            setattr(base, name, value)


@contextlib.contextmanager
def installed_range(delta: Fraction = MAX_INCREMENT) -> Iterator[None]:
    """Temporarily install the full independent range in the legacy kernel."""

    with _installed(_range_constants(Fraction(delta))):
        yield


@contextlib.contextmanager
def installed_projection_slab(index: int) -> Iterator[None]:
    """Temporarily install one tight upper-wall projection slab."""

    slab = slab_constants(index)
    replacements: dict[str, object] = {
        "DELTA": slab.upper,
        "T": slab.T,
        "U": slab.U,
        "A": slab.A,
        "MX": slab.MX,
        "Y0": slab.Y0,
    }
    with _installed(replacements):
        yield


def audit_slab_monotonicity() -> dict[str, str]:
    """Verify the calculus identities behind every slab endpoint hull."""

    w = sp.symbols("w", real=True)
    p = sp.sqrt(2 - w**2)
    t = (p - w) / 2
    u = (p + w) / 2
    t0 = sp.symbols("t0", real=True)
    eta = w + 3 * (t0 - t)
    assert sp.simplify(sp.diff(p, w) + w / p) == 0
    assert sp.simplify(sp.diff(t, w) + (1 + w / p) / 2) == 0
    assert sp.simplify(sp.diff(u, w) - (1 - w / p) / 2) == 0
    assert sp.simplify(sp.diff(eta, w) - (1 + sp.Rational(3, 2) * (1 + w / p))) == 0

    w0 = base.U0 - base.T0
    w1 = w0 + MAX_INCREMENT
    p0 = base.U0 + base.T0
    assert p0.sign() > 0
    assert p0 * p0 == Q(2) - w0 * w0
    assert (p0 - w0).scale(Fraction(1, 2)) == base.T0
    assert (p0 + w0).scale(Fraction(1, 2)) == base.U0
    assert (w0 + 1).sign() > 0
    assert w1.sign() < 0
    assert (1 - w0 * w0).sign() > 0
    assert (1 - w1 * w1).sign() > 0
    eta_at_zero = scaffold_at(Fraction(0)).eta
    assert eta_at_zero.lo.sign() <= 0 <= eta_at_zero.hi.sign()
    return {
        "domain": "-1<w<0 and p=sqrt(2-w^2)>abs(w)",
        "p": "dp/dw=-w/p>0",
        "t": "dt/dw=-(1+w/p)/2<0",
        "u": "du/dw=(1-w/p)/2>0",
        "a": "a=1-u decreases",
        "mx": "mx=sqrt(2)-t/2 increases",
        "eta": "deta/dw=1+3*(1+w/p)/2>0 and eta(0)=0",
    }


def audit_exact_slab_partition() -> dict[str, object]:
    """Return the deterministic exact endpoint and partition manifest."""

    assert SLAB_ENDPOINTS[0] == 0
    assert SLAB_ENDPOINTS[-1] == MAX_INCREMENT
    assert all(
        lower < upper
        for lower, upper in zip(
            SLAB_ENDPOINTS[:-1], SLAB_ENDPOINTS[1:], strict=True
        )
    )
    endpoints = [scaffold_at(delta) for delta in SLAB_ENDPOINTS]
    bracket_width = Q(Fraction(1, 10**SQRT_DECIMAL_PLACES))
    for endpoint in endpoints:
        assert endpoint.p.lo.sign() > 0
        assert endpoint.p.hi - endpoint.p.lo == bracket_width
        assert (
            endpoint.p_squared - endpoint.p.lo * endpoint.p.lo
        ).sign() >= 0
        assert (
            endpoint.p.hi * endpoint.p.hi - endpoint.p_squared
        ).sign() > 0
    return {
        "sqrt_bracket": {
            "construction": (
                "exact integer bisection in Q(sqrt(2)); no floating-point seed"
            ),
            "decimal_places": SQRT_DECIMAL_PLACES,
            "width": str(Fraction(1, 10**SQRT_DECIMAL_PLACES)),
        },
        "monotonicity": audit_slab_monotonicity(),
        "slab_endpoints": [str(value) for value in SLAB_ENDPOINTS],
        "endpoint_brackets": [endpoint.record() for endpoint in endpoints],
    }


def audit_symbolic_correlations() -> dict[str, str]:
    """Verify the scaffold identities used at the outer angle boundary."""

    w, z = sp.symbols("w z", real=True)
    p = sp.sqrt(2 - w**2)
    t = (p - w) / 2
    u = (p + w) / 2
    a = 1 - u
    boundary = (a + 1) * z**2 - 2 * t * z + (1 - a)
    derivative = (1 - z**2) * (1 - w / p) / 2 + z * (1 + w / p)
    p13_cap_gap = z * (p - w) - (1 - z**2) * (1 - (p + w) / 2)
    p13_cap_derivative = (
        (1 - z**2) / 2
        - z
        - ((1 - z**2) / 2 + z) * w / p
    )

    assert sp.simplify(sp.diff(boundary, w) - derivative) == 0
    assert sp.simplify(sp.diff(p13_cap_gap, w) - p13_cap_derivative) == 0
    assert sp.simplify(t**2 + u**2 - 1) == 0
    assert sp.simplify(t**2 - a * u - a) == 0

    return {
        "scaffold": "p=sqrt(2-w^2), t=(p-w)/2, u=(p+w)/2, a=1-u",
        "boundary": "F_z=(a+1)z^2-2tz+(1-a)",
        "derivative": (
            "dF_z/dw=(1-z^2)(1-w/p)/2+z(1+w/p)>0 "
            "for -1<w<0 and 0<z<1"
        ),
        "p13_cap_gap": "G_z=z*(p-w)-(1-z^2)*(1-(p+w)/2)",
        "p13_cap_derivative": (
            "dG_z/dw=(1-z^2)/2-z-((1-z^2)/2+z)*w/p"
        ),
        "owner_identity": "t^2-a*u=a>0",
    }


def _boundary_value(z: Fraction) -> Interval:
    return (base.A + 1) * (z * z) - base.T * (2 * z) + (1 - base.A)


def audit_correlated_angle_domain() -> dict[str, object]:
    """Certify the threaded tangent chart with the true scaffold correlation."""

    symbolic = audit_symbolic_correlations()
    endpoint_checks = base.endpoint.validate_angle_domain()
    lower_z = base.endpoint.TANGENT_LOWER
    upper_z = base.endpoint.TANGENT_UPPER
    assert 0 < lower_z < 1
    assert 0 < upper_z < 1
    assert endpoint_checks.lower_value.sign() > 0
    assert endpoint_checks.upper_value.sign() > 0

    w0 = base.U0 - base.T0
    w1 = w0 + base.DELTA
    assert (w0 + 1).sign() > 0
    assert w1.sign() < 0
    assert (1 - w0 * w0).sign() > 0
    assert (1 - w1 * w1).sign() > 0

    independent_lower = _boundary_value(lower_z)
    independent_upper = _boundary_value(upper_z)
    # Pin that this is genuinely a correlation repair at the promoted range.
    assert independent_lower.lo.sign() < 0
    assert independent_upper.lo.sign() < 0

    interior = -_boundary_value(Fraction(3, 5))
    cap = base.P13_CAP
    cap_constant = (1 - cap * cap) * Fraction(1, 2) - cap
    cap_w_coefficient = (1 - cap * cap) * Fraction(1, 2) + cap
    assert cap_constant > 0
    assert cap_w_coefficient > 0
    # For G=2*z*t-(1-z^2)*a the symbolic identity above gives
    # G'=cap_constant-cap_w_coefficient*w/p.  Thus G'>0 because w<0<p,
    # and its exact minimum is the undeformed endpoint below.
    p13_minimum = (
        base.T0 * (2 * cap) - base.A0 * (1 - cap * cap)
    )
    assert p13_minimum.sign() > 0
    remaining = {
        "threaded_interior_inside": interior,
        "p13_cap_correlated_minimum": Interval.coerce(p13_minimum),
        "one_minus_t": 1 - base.T,
        "owner_identity_box": base.T * base.T - base.A * base.U,
    }
    for name, check in remaining.items():
        if check.lo.sign() <= 0:
            raise AssertionError((name, check))

    return {
        "symbolic_identities": symbolic,
        "w_interval": {
            "lower": base.quadratic_record(w0),
            "upper": base.quadratic_record(w1),
            "strictly_inside": [-1, 0],
        },
        "outer_tangent_endpoints": {
            "lower_z": str(lower_z),
            "upper_z": str(upper_z),
            "endpoint_lower_value": base.quadratic_record(
                endpoint_checks.lower_value
            ),
            "endpoint_upper_value": base.quadratic_record(
                endpoint_checks.upper_value
            ),
            "monotonicity": "strictly increasing in delta",
        },
        "discarded_independent_box": {
            "lower_endpoint": base.interval_record(independent_lower),
            "upper_endpoint": base.interval_record(independent_upper),
            "purpose": "diagnostic only; lower endpoints are negative",
        },
        "p13_cap_correlation": {
            "cap": str(cap),
            "derivative": symbolic["p13_cap_derivative"],
            "positive_constant_term": str(cap_constant),
            "positive_negative_w_coefficient": str(cap_w_coefficient),
            "minimum_at_delta_zero": base.quadratic_record(p13_minimum),
        },
        "remaining_interval_checks": {
            name: base.interval_record(value) for name, value in remaining.items()
        },
    }


def audit_wall_monotonicity() -> dict[str, object]:
    """Verify exactly that the upper ``L1`` wall is the worst wall chart."""

    y0, wall, x = sp.symbols("y0 wall x", real=True)
    c_a, s_a, c_d, s_d, q_fa = sp.symbols(
        "c_a s_a c_d s_d q_fa", nonnegative=True
    )
    d_lower = c_a * x + s_a * (wall - y0)
    z_lower = c_d * x + s_d * (wall - y0)
    targets = {
        "f_f": -d_lower,
        "f_e": -q_fa * d_lower,
        "g_f_p13_3": -z_lower,
        "g_e_p13_3": -q_fa * z_lower,
        "g_e_p13_0": -z_lower,
        "hminus_f": sp.Integer(0),
        "hminus_e": sp.Integer(0),
        "hplus_e_p13_0": sp.Integer(0),
    }
    derivatives = {
        label: sp.simplify(sp.diff(expression, y0))
        for label, expression in targets.items()
    }
    expected = {
        "f_f": s_a,
        "f_e": q_fa * s_a,
        "g_f_p13_3": s_d,
        "g_e_p13_3": q_fa * s_d,
        "g_e_p13_0": s_d,
        "hminus_f": sp.Integer(0),
        "hminus_e": sp.Integer(0),
        "hplus_e_p13_0": sp.Integer(0),
    }
    assert derivatives == expected
    assert 0 < base.P13_CAP < base.endpoint.TANGENT_LOWER
    assert 0 < base.endpoint.TANGENT_LOWER < base.endpoint.TANGENT_UPPER < 1
    return {
        "target_derivatives_with_respect_to_Y0": {
            label: str(value) for label, value in derivatives.items()
        },
        "sign_domain": {
            "s_a": "sin(phi)>=0 in the first-quadrant charts",
            "s_d": "sin(psi)>=0 in the first-quadrant charts",
            "q_fa": "cos(theta-phi)>0 in the first-quadrant charts",
        },
        "wall_coordinates": {
            "L1": "Y0=my+eta(delta)",
            "R1": "Y0=my",
            "eta": "eta(0)=0 and eta is strictly increasing",
        },
        "conclusion": (
            "every projection target at the R1 wall is at most its value "
            "at the corresponding L1 wall"
        ),
    }


def _audit_record(audit: base.UpperAudit) -> dict[str, object]:
    return {
        "charts": audit.count,
        "largest_upper": base.quadratic_record(audit.largest_upper),
        "negative_charts": audit.negative_count,
        "zero_charts": audit.zero_count,
        "transcript_sha256": audit.transcript_sha256,
    }


def _projection_chart_specs() -> tuple[tuple[str, object, bool, str], ...]:
    """Return the canonical 42-chart order used by the endpoint fold."""

    specs = [
        (label, order, False, f"{label}|{''.join(order)}|full")
        for label in base.STRICT_LABELS
        for order in base.endpoint.ORDERS
    ]
    specs.extend(
        (
            label,
            order,
            True,
            f"{label}|{''.join(order)}|p13-cap",
        )
        for label in ("g_e_p13_0", "hplus_e_p13_0")
        for order in base.P13_ORDERS
    )
    assert len(specs) == 42
    return tuple(specs)


def _worker_payload(
    family: str,
    slab_index: int | None = None,
    chart_index: int | None = None,
) -> dict[str, object]:
    """Run one memory-intensive exact fold in an isolated process."""

    if family == "projection":
        if slab_index is None:
            raise ValueError("projection worker requires a slab index")
        slab = slab_constants(slab_index)
        with installed_projection_slab(slab_index):
            projection = base.audit_strict_projection()
            weak_p, weak_sum = base.audit_weak()
        record = slab.record()
        record["wall"] = "L1 upper wall (pointwise worst for R1)"
        record["audit"] = _audit_record(projection)
        record["weak_p_support"] = _audit_record(weak_p)
        record["weak_contradiction"] = _audit_record(weak_sum)
        return {"projection_slab": record}
    if family == "projection-chart":
        if slab_index is None or chart_index is None:
            raise ValueError("projection-chart worker requires slab and chart indices")
        label, order, p13_cap, key = _projection_chart_specs()[chart_index]
        with installed_projection_slab(slab_index):
            geometry = base.make_geometry(order, p13_cap=p13_cap)
            function = base.target(label, geometry)
            upper = base.maximum_upper(function.numerator)
        return {"key": key, "upper": base.quadratic_record(upper)}
    if family in {"weak-p-chart", "weak-sum-chart"}:
        if slab_index is None or chart_index is None:
            raise ValueError("weak chart worker requires slab and chart indices")
        order = base.endpoint.ORDERS[chart_index]
        with installed_projection_slab(slab_index):
            p_numerator, sum_numerator = base.weak_polynomials(order)
            numerator = (
                p_numerator if family == "weak-p-chart" else sum_numerator
            )
            upper = base.maximum_upper(numerator)
        return {
            "key": "".join(order),
            "upper": base.quadratic_record(upper),
        }
    if family == "projection-fold":
        if slab_index is None or chart_index is not None:
            raise ValueError("projection-fold worker requires only a slab index")
        fold = base.UpperFold("projection")
        for index in range(len(_projection_chart_specs())):
            payload = _run_worker("projection-chart", slab_index, index)
            fold.add(str(payload["key"]), _q_from_record(payload["upper"]))
        return {"audit": _audit_record(fold.finish(42, strictly_negative=True))}
    if family == "weak-fold":
        if slab_index is None or chart_index is not None:
            raise ValueError("weak-fold worker requires only a slab index")
        p_fold = base.UpperFold("weak-p")
        sum_fold = base.UpperFold("weak-sum")
        for index in range(len(base.endpoint.ORDERS)):
            p_payload = _run_worker("weak-p-chart", slab_index, index)
            sum_payload = _run_worker("weak-sum-chart", slab_index, index)
            key = str(p_payload["key"])
            if sum_payload["key"] != key:
                raise AssertionError("weak chart key mismatch")
            p_fold.add(key, _q_from_record(p_payload["upper"]))
            sum_fold.add(key, _q_from_record(sum_payload["upper"]))
        return {
            "p_audit": _audit_record(p_fold.finish(6, strictly_negative=True)),
            "sum_audit": _audit_record(
                sum_fold.finish(6, strictly_negative=True)
            ),
        }
    if slab_index is not None:
        raise ValueError("slab index is valid only for projection workers")
    if chart_index is not None:
        raise ValueError("chart index is valid only for chart workers")
    with installed_range():
        if family == "structural":
            return {"structural": _audit_record(base.audit_structural())}
    raise ValueError(family)


def _run_worker(
    family: str,
    slab_index: int | None = None,
    chart_index: int | None = None,
) -> dict[str, object]:
    """Isolate exact polynomial folds so their peak tensors are released."""

    if family in {
        "projection-chart",
        "weak-p-chart",
        "weak-sum-chart",
        "projection-fold",
        "weak-fold",
    } and hasattr(os, "fork"):
        read_fd, write_fd = os.pipe()
        process_id = os.fork()
        if process_id == 0:  # pragma: no cover - exercised through parent replay
            os.close(read_fd)
            try:
                unguarded_import = builtins.__import__

                def guarded_import(
                    name: str, *args: object, **kwargs: object
                ) -> object:
                    level = kwargs.get("level", args[3] if len(args) > 3 else 0)
                    if level == 0 and (name == "numpy" or name.startswith("scipy")):
                        raise AssertionError(
                            f"numerical solver import during exact replay: {name}"
                        )
                    return unguarded_import(name, *args, **kwargs)

                builtins.__import__ = guarded_import
                envelope = {
                    "ok": _worker_payload(family, slab_index, chart_index)
                }
            except BaseException as error:
                envelope = {
                    "error": f"{type(error).__name__}: {error}"
                }
            data = json.dumps(
                envelope, separators=(",", ":"), sort_keys=True
            ).encode("utf-8")
            try:
                while data:
                    written = os.write(write_fd, data)
                    data = data[written:]
            finally:
                os.close(write_fd)
            os._exit(0)

        os.close(write_fd)
        chunks: list[bytes] = []
        while True:
            chunk = os.read(read_fd, 65_536)
            if not chunk:
                break
            chunks.append(chunk)
        os.close(read_fd)
        _, status = os.waitpid(process_id, 0)
        if status != 0:
            raise RuntimeError(f"exact chart worker exited with status {status}")
        envelope = json.loads(b"".join(chunks))
        if "error" in envelope:
            raise RuntimeError(str(envelope["error"]))
        payload = envelope["ok"]
        if not isinstance(payload, dict):
            raise TypeError(type(payload))
        return payload

    command = [
        sys.executable,
        str(Path(__file__).resolve()),
        "--worker",
        family,
    ]
    if slab_index is not None:
        command.extend(("--slab-index", str(slab_index)))
    if chart_index is not None:
        command.extend(("--chart-index", str(chart_index)))
    environment = os.environ.copy()
    environment["S17_EXACT_REPLAY_IMPORT_GUARD"] = "1"
    completed = subprocess.run(
        command,
        check=True,
        capture_output=True,
        env=environment,
        text=True,
    )
    payload = json.loads(completed.stdout)
    if not isinstance(payload, dict):
        raise TypeError(type(payload))
    return payload


def _run_projection_slab(index: int) -> dict[str, object]:
    """Fold one slab with each high-memory chart in a fresh subprocess."""

    weak_p = base.UpperFold("weak-p")
    weak_sum = base.UpperFold("weak-sum")
    for chart_index in range(len(base.endpoint.ORDERS)):
        p_payload = _run_worker("weak-p-chart", index, chart_index)
        sum_payload = _run_worker("weak-sum-chart", index, chart_index)
        key = str(p_payload["key"])
        if sum_payload["key"] != key:
            raise AssertionError("weak chart key mismatch")
        weak_p.add(key, _q_from_record(p_payload["upper"]))
        weak_sum.add(key, _q_from_record(sum_payload["upper"]))
    projection = _run_worker("projection-fold", index)

    slab = slab_constants(index).record()
    slab["wall"] = "L1 upper wall (pointwise worst for R1)"
    slab["audit"] = projection["audit"]
    slab["weak_p_support"] = _audit_record(
        weak_p.finish(6, strictly_negative=True)
    )
    slab["weak_contradiction"] = _audit_record(
        weak_sum.finish(6, strictly_negative=True)
    )
    return slab


def _q_from_record(record: dict[str, object]) -> Q:
    exact = record["exact"]
    if not isinstance(exact, dict):
        raise TypeError(type(exact))
    return Q(Fraction(exact["rational"]), Fraction(exact["sqrt2"]))


def _strict_audit_records(
    strict: dict[str, object],
) -> list[tuple[str, dict[str, object]]]:
    records: list[tuple[str, dict[str, object]]] = []
    for name in ("structural",):
        record = strict[name]
        if not isinstance(record, dict):
            raise TypeError(type(record))
        records.append((name, record))
    slabs = strict["projection_slabs"]
    if not isinstance(slabs, list):
        raise TypeError(type(slabs))
    for slab in slabs:
        if not isinstance(slab, dict):
            raise TypeError(type(slab))
        for family, key in (
            ("projection", "audit"),
            ("weak_p_support", "weak_p_support"),
            ("weak_contradiction", "weak_contradiction"),
        ):
            audit = slab.get(key)
            if not isinstance(audit, dict):
                raise TypeError(type(audit))
            records.append((f"{family}_slab_{slab['slab_index']}", audit))
    return records


def _transcript_sha256(
    range_partition: dict[str, object],
    strict: dict[str, object],
    nonstrict: dict[str, object],
    angle_domain: dict[str, object],
) -> str:
    transcript = hashlib.sha256()
    transcript.update(f"kind|{KIND}\ndelta|{MAX_INCREMENT}\n".encode())
    transcript.update(
        json.dumps(range_partition, separators=(",", ":"), sort_keys=True).encode()
    )
    transcript.update(b"\n")
    derivative = angle_domain["symbolic_identities"]
    if not isinstance(derivative, dict):
        raise TypeError(type(derivative))
    transcript.update(f"angle|{derivative['derivative']}\n".encode())
    for family, audit in _strict_audit_records(strict) + [
        ("endpoint_hplus", nonstrict)
    ]:
        largest = _q_from_record(audit["largest_upper"])
        transcript.update(
            (
                f"{family}|{audit['charts']}|{audit['negative_charts']}|"
                f"{audit['zero_charts']}|{largest.transcript_text()}|"
                f"{audit['transcript_sha256']}\n"
            ).encode()
        )
    return transcript.hexdigest()


def _prefix_dependency_record() -> dict[str, object]:
    """Describe the immutable exact evidence reused by normal replay."""

    return {
        "artifact": PREFIX_CERTIFICATE.name,
        "delta_interval": ["0", "9/2000"],
        "certificate_sha256": PREFIX_CERTIFICATE_SHA256,
        "projection_slab_count": PREFIX_SLAB_COUNT,
        "projection_slabs_canonical_bytes": PREFIX_SLAB_CANONICAL_BYTES,
        "projection_slabs_sha256": PREFIX_SLAB_SHA256,
        "appended_slabs_regenerated": list(APPENDED_SLAB_INDICES),
        "full_regeneration_command": (
            "scripts/s17_green_upper_middle_correlated_range.py "
            "--write-certificate"
        ),
    }


def _global_audits() -> dict[str, object]:
    """Recompute every range-wide exact audit at the current endpoint."""

    range_partition = audit_exact_slab_partition()
    wall_monotonicity = audit_wall_monotonicity()
    with installed_range():
        deformation = base.audit_deformation_and_first_separator()
        angle_domain = audit_correlated_angle_domain()
        owner_pruning = base.audit_owner_pruning_ledger()
        nonstrict = _audit_record(base.audit_nonstrict_endpoint())
        hplus_identities = base.audit_hplus_identities()
    return {
        "range_partition": range_partition,
        "wall_monotonicity": wall_monotonicity,
        "deformation": deformation,
        "angle_domain": angle_domain,
        "owner_pruning": owner_pruning,
        "nonstrict": nonstrict,
        "hplus_identities": hplus_identities,
    }


def _assemble_certificate(
    projection_slabs: list[dict[str, object]],
    global_audits: dict[str, object],
) -> dict[str, object]:
    """Assemble a canonical manifest from independently checked records."""

    range_partition = global_audits["range_partition"]
    wall_monotonicity = global_audits["wall_monotonicity"]
    deformation = global_audits["deformation"]
    angle_domain = global_audits["angle_domain"]
    owner_pruning = global_audits["owner_pruning"]
    nonstrict = global_audits["nonstrict"]
    hplus_identities = global_audits["hplus_identities"]
    for value in (
        range_partition,
        wall_monotonicity,
        deformation,
        angle_domain,
        owner_pruning,
        nonstrict,
        hplus_identities,
    ):
        if not isinstance(value, dict):
            raise TypeError(type(value))

    strict_records: dict[str, object] = {"projection_slabs": projection_slabs}
    strict_records.update(_run_worker("structural"))

    strict_values = [
        _q_from_record(record["largest_upper"])
        for _, record in _strict_audit_records(strict_records)
    ]
    largest_strict_upper = base.qmax(strict_values)
    assert largest_strict_upper.sign() < 0
    projection_values = [
        _q_from_record(slab["audit"]["largest_upper"])
        for slab in projection_slabs
    ]
    largest_projection_upper = base.qmax(projection_values)
    projection_summary = {
        "slab_count": len(projection_slabs),
        "charts_per_slab": 42,
        "total_chart_replays": 42 * len(projection_slabs),
        "largest_upper": base.quadratic_record(largest_projection_upper),
        "all_strictly_negative": True,
    }

    transcript = _transcript_sha256(
        range_partition, strict_records, nonstrict, angle_domain
    )
    return {
        "kind": KIND,
        "status": "certified",
        "theorem_scope": THEOREM_SCOPE,
        "claims": [
            "L1 hole implies p9 lost or p12 lost",
            "R1 hole implies p6 lost or p3 lost",
        ],
        "delta_interval": ["0", str(MAX_INCREMENT)],
        "arithmetic": {
            "branch_decisions": (
                "exact Q(sqrt(2)) intervals and rational Bernstein conversion"
            ),
            "square_root_endpoints": "exact integer bisection in Q(sqrt(2))",
            "symbolic_identities": "exact SymPy polynomial simplification",
            "floating_point_used_for_decisions": False,
            "normal_replay_solver_free": True,
            "optimizer_used": False,
            "worker_import_guard": ["numpy", "scipy"],
        },
        "exact_slab_partition": range_partition,
        "deformation_and_first_separator": deformation,
        "correlated_angle_domain": angle_domain,
        "wall_monotonicity": wall_monotonicity,
        "owner_pruning_ledger": owner_pruning,
        "strict_certificates": strict_records,
        "projection_summary": projection_summary,
        "largest_strict_upper": base.quadratic_record(largest_strict_upper),
        "nonstrict_hplus": {
            "endpoint": nonstrict,
            "exact_symbolic_identities": hplus_identities,
            "strict_face": (
                "closed equality requires W=1/2, but ownership gives W<1/2"
            ),
        },
        "replay_prefix_dependency": _prefix_dependency_record(),
        "shared_target_changed": False,
        "transcript_sha256": transcript,
    }


@functools.lru_cache(maxsize=1)
def generate_certificate() -> dict[str, object]:
    """Fully regenerate the exact twenty-eight-slab upper-middle manifest."""

    # Fail cheap global preconditions before starting the expensive chart
    # workers.  Each chart runs in a disposable worker so its exact tensor is
    # released before the next chart.
    global_audits = _global_audits()
    projection_slabs = [
        _run_projection_slab(index)
        for index in range(len(SLAB_ENDPOINTS) - 1)
    ]
    return _assemble_certificate(projection_slabs, global_audits)


def render_certificate(certificate: dict[str, object]) -> str:
    """Serialize a certificate canonically for byte-for-byte replay."""

    return json.dumps(certificate, separators=(",", ":"), sort_keys=True) + "\n"


def certificate_sha256(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _canonical_json(value: object) -> str:
    return json.dumps(value, separators=(",", ":"), sort_keys=True)


def _validate_projection_slab(index: int, slab: dict[str, object]) -> None:
    """Check one compact slab record against exact current constants."""

    if slab.get("slab_index") != index:
        raise AssertionError((index, slab.get("slab_index")))
    expected = slab_constants(index).record()
    for key in ("slab_index", "delta_interval", "installed_intervals"):
        if slab.get(key) != expected[key]:
            raise AssertionError(("slab constants changed", index, key))
    expected_charts = {
        "audit": 42,
        "weak_p_support": 6,
        "weak_contradiction": 6,
    }
    for key, charts in expected_charts.items():
        audit = slab.get(key)
        if not isinstance(audit, dict):
            raise AssertionError(("missing slab audit", index, key))
        if (
            audit.get("charts") != charts
            or audit.get("negative_charts") != charts
            or audit.get("zero_charts") != 0
            or _q_from_record(audit["largest_upper"]).sign() >= 0
        ):
            raise AssertionError(("invalid slab audit", index, key))


def _authenticated_prefix_slabs(
    recorded: dict[str, object],
) -> list[dict[str, object]]:
    """Load and authenticate the immutable first twenty-six slab records."""

    if recorded.get("replay_prefix_dependency") != _prefix_dependency_record():
        raise AssertionError("upper-middle prefix dependency changed")
    prefix_text = PREFIX_CERTIFICATE.read_text(encoding="utf-8")
    if certificate_sha256(prefix_text) != PREFIX_CERTIFICATE_SHA256:
        raise AssertionError("upper-middle prefix certificate hash changed")
    prefix_certificate = json.loads(prefix_text)
    if (
        prefix_certificate.get("kind") != KIND
        or prefix_certificate.get("status") != "certified"
        or prefix_certificate.get("delta_interval") != ["0", "9/2000"]
    ):
        raise AssertionError("unexpected upper-middle prefix certificate")
    prefix_strict = prefix_certificate.get("strict_certificates")
    if not isinstance(prefix_strict, dict):
        raise AssertionError("missing prefix strict certificates")
    prefix_slabs = prefix_strict.get("projection_slabs")
    if not isinstance(prefix_slabs, list) or len(prefix_slabs) != PREFIX_SLAB_COUNT:
        raise AssertionError("unexpected upper-middle prefix slab count")
    prefix_canonical = _canonical_json(prefix_slabs)
    if (
        len(prefix_canonical.encode("utf-8")) != PREFIX_SLAB_CANONICAL_BYTES
        or certificate_sha256(prefix_canonical) != PREFIX_SLAB_SHA256
    ):
        raise AssertionError("upper-middle prefix slab hash changed")

    strict = recorded.get("strict_certificates")
    if not isinstance(strict, dict):
        raise AssertionError("missing strict upper-middle records")
    recorded_slabs = strict.get("projection_slabs")
    if (
        not isinstance(recorded_slabs, list)
        or len(recorded_slabs) != len(SLAB_ENDPOINTS) - 1
        or recorded_slabs[:PREFIX_SLAB_COUNT] != prefix_slabs
    ):
        raise AssertionError("recorded prefix differs from authenticated evidence")
    for index, slab in enumerate(prefix_slabs):
        if not isinstance(slab, dict):
            raise AssertionError(("invalid prefix slab", index))
        _validate_projection_slab(index, slab)
    return prefix_slabs


def _regenerate_for_normal_replay(
    recorded: dict[str, object],
) -> dict[str, object]:
    """Regenerate appended slabs and all range-wide delta=.005 audits."""

    prefix_slabs = _authenticated_prefix_slabs(recorded)
    strict = recorded["strict_certificates"]
    if not isinstance(strict, dict):
        raise AssertionError("missing strict upper-middle records")
    recorded_slabs = strict["projection_slabs"]
    if not isinstance(recorded_slabs, list):
        raise AssertionError("missing upper-middle projection slabs")

    appended: list[dict[str, object]] = []
    for index in APPENDED_SLAB_INDICES:
        regenerated = _run_projection_slab(index)
        _validate_projection_slab(index, regenerated)
        if regenerated != recorded_slabs[index]:
            raise AssertionError(f"appended slab {index} replay differs")
        appended.append(regenerated)
    return _assemble_certificate(prefix_slabs + appended, _global_audits())


@dataclass(frozen=True)
class ReplaySummary:
    projection_slabs: int
    projection_chart_replays: int
    structural_charts: int
    weak_charts: int
    minimum_strict_margin: float
    transcript_sha256: str
    certificate_sha256: str


def replay_certificate(path: Path = DEFAULT_CERTIFICATE) -> ReplaySummary:
    """Authenticate the prefix, regenerate new evidence, and compare bytes."""

    recorded_text = path.read_text(encoding="utf-8")
    recorded = json.loads(recorded_text)
    if recorded.get("kind") != KIND or recorded.get("status") != "certified":
        raise AssertionError(f"unexpected upper-middle range certificate in {path}")
    regenerated_text = render_certificate(_regenerate_for_normal_replay(recorded))
    if recorded_text != regenerated_text:
        raise AssertionError(f"certificate replay differs from {path}")

    if recorded.get("delta_interval") != ["0", str(MAX_INCREMENT)]:
        raise AssertionError("upper-middle range statement mismatch")
    strict = recorded.get("strict_certificates")
    if not isinstance(strict, dict):
        raise AssertionError("missing strict upper-middle records")
    audits = _strict_audit_records(strict)
    for family, audit in audits:
        upper = _q_from_record(audit["largest_upper"])
        if upper.sign() >= 0:
            raise AssertionError(f"nonnegative strict record: {family}")
        if audit["negative_charts"] != audit["charts"] or audit["zero_charts"] != 0:
            raise AssertionError(f"incomplete strict record: {family}")
    largest = _q_from_record(recorded["largest_strict_upper"])
    if largest.sign() >= 0:
        raise AssertionError("nonnegative global strict upper bound")
    summary = recorded["projection_summary"]
    if not isinstance(summary, dict):
        raise AssertionError("missing projection summary")
    return ReplaySummary(
        projection_slabs=int(summary["slab_count"]),
        projection_chart_replays=int(summary["total_chart_replays"]),
        structural_charts=int(strict["structural"]["charts"]),
        weak_charts=sum(
            int(slab[key]["charts"])
            for slab in strict["projection_slabs"]
            for key in ("weak_p_support", "weak_contradiction")
        ),
        minimum_strict_margin=(-largest).to_float(),
        transcript_sha256=str(recorded["transcript_sha256"]),
        certificate_sha256=certificate_sha256(recorded_text),
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", type=Path, default=DEFAULT_CERTIFICATE)
    parser.add_argument(
        "--write-certificate",
        action="store_true",
        help="regenerate and write --certificate instead of replaying it",
    )
    parser.add_argument("--format", choices=("text", "json"), default="text")
    parser.add_argument(
        "--worker",
        choices=(
            "structural",
            "projection",
            "projection-chart",
            "weak-p-chart",
            "weak-sum-chart",
            "projection-fold",
            "weak-fold",
        ),
        help=argparse.SUPPRESS,
    )
    parser.add_argument("--slab-index", type=int, help=argparse.SUPPRESS)
    parser.add_argument("--chart-index", type=int, help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.worker is not None:
        print(
            json.dumps(
                _worker_payload(args.worker, args.slab_index, args.chart_index),
                separators=(",", ":"),
                sort_keys=True,
            )
        )
        return
    if args.slab_index is not None or args.chart_index is not None:
        parser.error("--slab-index and --chart-index are internal worker options")
    if args.write_certificate:
        text = render_certificate(generate_certificate())
        args.certificate.parent.mkdir(parents=True, exist_ok=True)
        args.certificate.write_text(text, encoding="utf-8", newline="\n")
        print(
            f"wrote {args.certificate} sha256={certificate_sha256(text)}"
        )
        return
    if args.format == "json":
        print(render_certificate(generate_certificate()), end="")
        return

    summary = replay_certificate(args.certificate)
    print(
        "Green correlated upper-middle range certificate: PASS "
        f"delta=[0,{MAX_INCREMENT}] slabs={summary.projection_slabs} "
        f"projection_charts={summary.projection_chart_replays} "
        f"structural_charts={summary.structural_charts} "
        f"weak_charts={summary.weak_charts} "
        f"minimum_strict_margin={summary.minimum_strict_margin:.12g} "
        f"transcript={summary.transcript_sha256} "
        f"sha256={summary.certificate_sha256}"
    )


if __name__ == "__main__":
    main()
