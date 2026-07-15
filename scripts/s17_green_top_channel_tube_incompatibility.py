#!/usr/bin/env python3
"""Replay the exact algebra behind the perturbed top-channel/tube exclusion.

For the deformed Green scaffold at container increment ``0 <= delta <=
10^-10``, the top channels T13 and T12 are incompatible with the outer
defect tubes R2 and L2 respectively.  The written proof compares a channel
square with the endpoint 45-degree diamond, establishes a uniform endpoint
projection-overlap margin, and then spends a small Hausdorff/axis-rotation
allowance.

This script checks the radical identities and every rational margin used by
that proof.  It is a document-proof replay, not an atlas bound source.
"""

from __future__ import annotations

from dataclasses import dataclass

import sympy as sp


SQRT2 = sp.sqrt(2)
MAX_INCREMENT = sp.Rational(1, 10**10)
ANGLE_RADIUS = sp.Rational(1, 10_000)
ENDPOINT_SIDE = (40 * SQRT2 + 19) / 17
ENDPOINT_T = (12 + 2 * SQRT2) / 17
ENDPOINT_U = (8 * SQRT2 - 3) / 17
ENDPOINT_W = ENDPOINT_U - ENDPOINT_T


@dataclass(frozen=True)
class AuditSummary:
    """Exact margins pinned by a successful replay."""

    top_slack: sp.Expr
    endpoint_margin: sp.Rational
    perturbation_cost: sp.Rational
    final_margin: sp.Rational


def positive(value: sp.Expr) -> bool:
    """Ask SymPy to decide one exact strict inequality."""

    return bool(sp.simplify(value) > 0)


def audit_channel_chart() -> None:
    """Check the exact horizontal-chord chart for a top channel."""

    r, eta, tau, zeta = sp.symbols("r eta tau zeta", real=True)
    p, depth = sp.symbols("p depth", positive=True)
    kappa = (1 - r**2) / 2
    c = (p + r) / 2
    s = (p - r) / 2
    wall_margin = SQRT2 - sp.Rational(1, 2)

    assert sp.expand(c + s - p) == 0
    assert sp.expand(c - s - r) == 0
    assert sp.expand(c * s - (p**2 - r**2) / 4) == 0

    left = (c * depth - sp.Rational(1, 2)) / s
    right = (sp.Rational(1, 2) - s * depth) / c
    chord = sp.factor(right - left)
    midpoint = sp.factor((left + right) / 2)
    assert (
        sp.simplify(
            (chord - (p / 2 - depth) / (c * s)).subs(p**2, 2 - r**2)
        )
        == 0
    )
    assert (
        sp.simplify(
            (
                midpoint
                - r * (2 * depth * p - 1) / (4 * c * s)
            ).subs(p**2, 2 - r**2)
        )
        == 0
    )

    angular_cost = r**2 * (sp.Rational(1, 2) - 1 / (SQRT2 + p))
    endpoint_identity = (kappa - p + wall_margin + angular_cost).subs(
        r**2, 2 - p**2
    )
    assert sp.simplify(endpoint_identity) == 0

    clearance = (eta - tau - angular_cost) / kappa
    centre_x = (
        (1 + zeta) / 2
        - r * (2 * depth * p - 1) / (4 * kappa)
    )
    assert {eta, tau} <= clearance.free_symbols
    assert zeta in centre_x.free_symbols


def audit_channel_neighborhood() -> None:
    """Check the quantitative channel-to-endpoint-diamond estimates."""

    kappa_lower = (1 - ANGLE_RADIUS**2) / 2
    assert kappa_lower > sp.Rational(49, 100)

    # The endpoint clearances sum to at most eta/kappa.  These deliberately
    # loose rational comparisons imply the coordinate estimates in the note.
    clearance_bound = 4 * MAX_INCREMENT / kappa_lower
    assert clearance_bound < sp.Rational(1, 10**8)
    assert clearance_bound / 2 < ANGLE_RADIUS / 100
    assert (
        4 * MAX_INCREMENT + ANGLE_RADIUS**2 / 4
        < ANGLE_RADIUS / 100
    )
    assert sp.Rational(25, 49) + sp.Rational(2, 100) < 1

    # For p^2=2-r^2, the squared displacement of either channel frame vector
    # from its 45-degree value is
    #   (r^2 + (sqrt(2)-p)^2)/2
    # = sqrt(2) r^2/(sqrt(2)+p) < r^2.
    r, p = sp.symbols("r p", real=True)
    frame_square = (r**2 + (SQRT2 - p) ** 2) / 2
    reduced = sp.factor((frame_square - SQRT2 * r**2 / (SQRT2 + p)))
    numerator = sp.together(reduced).as_numer_denom()[0]
    assert sp.rem(numerator, p**2 + r**2 - 2, p) == 0


def deformed_parameters(delta: sp.Expr) -> tuple[sp.Expr, sp.Expr, sp.Expr]:
    """Return ``(t,u,eta)`` for the exact top-only deformation."""

    w = ENDPOINT_W + delta
    total = sp.sqrt(2 - w**2)
    u = (total + w) / 2
    t = (total - w) / 2
    eta = sp.simplify(delta + 3 * (ENDPOINT_T - t))
    return t, u, eta


def audit_deformation() -> sp.Expr:
    """Check the scaffold identities and the uniform endpoint bounds."""

    delta = sp.symbols("delta", real=True)
    w = ENDPOINT_W + delta
    total = sp.symbols("total", positive=True)
    u = (total + w) / 2
    t = (total - w) / 2

    assert sp.expand(u - t - w) == 0
    circle = sp.expand(u**2 + t**2 - 1).subs(total**2, 2 - w**2)
    assert sp.simplify(circle) == 0
    horizontal_span = 2 * SQRT2 + 2 + u - t
    assert sp.simplify(horizontal_span - ENDPOINT_SIDE - delta) == 0
    defect_identity = sp.expand((1 - u) ** 2 + t**2 - (2 - 2 * u))
    assert sp.simplify(defect_identity.subs(total**2, 2 - w**2)) == 0

    t1, u1, eta1 = deformed_parameters(MAX_INCREMENT)
    assert positive(ENDPOINT_T - t1)
    assert positive(MAX_INCREMENT - (ENDPOINT_T - t1))
    assert positive(u1 - ENDPOINT_U)
    assert positive(MAX_INCREMENT - (u1 - ENDPOINT_U))
    assert positive(eta1 - 2 * MAX_INCREMENT)
    assert positive(4 * MAX_INCREMENT - eta1)

    defect0 = sp.sqrt(2 - 2 * ENDPOINT_U)
    assert positive(sp.Rational(3, 250) - (defect0 - 1))
    g1 = 1 - (u1 + t1) / SQRT2
    assert positive(g1 - sp.Rational(7, 200))
    g0 = 1 - (ENDPOINT_U + ENDPOINT_T) / SQRT2
    assert positive(sp.Rational(1, 20) - g0)

    # If B_e=(1-u)c+t*s >= 1 and x=tan(theta), then x<5/2.
    # Indeed the squared feasibility polynomial is already negative at 5/2
    # and decreases thereafter.  Consequently s<5/sqrt(29)<19/20, so the
    # n-axis upper overlap reserve 1-s is larger than g.
    x_fence = sp.Rational(5, 2)
    fence_value = (1 - ENDPOINT_U + ENDPOINT_T * x_fence) ** 2 - (
        1 + x_fence**2
    )
    assert positive(-fence_value)
    fence_derivative_sign = (
        ENDPOINT_U**2 * x_fence
        - ENDPOINT_T * (1 - ENDPOINT_U)
    )
    assert positive(fence_derivative_sign)
    assert sp.Rational(25, 29) < sp.Rational(361, 400)

    # The channel angle estimate r^2 <= (6+4sqrt(2))*eta fits in |r|<R.
    assert positive(
        ANGLE_RADIUS**2 - (6 + 4 * SQRT2) * eta1
    )
    return eta1


def audit_projection_margins() -> tuple[sp.Rational, sp.Rational, sp.Rational]:
    """Check the endpoint reserve and the perturbation expenditure."""

    defect_allowance = sp.Rational(3, 250)
    gap_allowance = sp.Rational(7, 200)
    diagonal_cosine = sp.Rational(7, 10)
    endpoint_margin = diagonal_cosine * (gap_allowance - defect_allowance)
    assert endpoint_margin == sp.Rational(161, 10_000)

    # The non-tight endpoint axes have much larger reserves.  These rational
    # comparisons are the estimates used in the written proof.
    assert sp.Rational(1, 2) - defect_allowance > endpoint_margin
    assert gap_allowance > endpoint_margin
    assert sp.Rational(7, 10) - defect_allowance > endpoint_margin

    # Centre displacement < R and frame displacement < R imply Hausdorff
    # distance < 2R.  The following residual inequality is the quantitative
    # centre estimate after the leading 25R/49 term.
    residual = (
        50 * (4 * MAX_INCREMENT) / 49
        + 4 * MAX_INCREMENT
        + ANGLE_RADIUS**2 / 2
    )
    assert residual < 24 * ANGLE_RADIUS / 49

    # Both endpoint squares lie in B(0,3/2): their centres lie in B(0,3/4)
    # and a unit-square circumradius is below 3/4.
    assert (
        sp.Rational(13, 25) ** 2 + sp.Rational(1, 2) ** 2
        < sp.Rational(3, 4) ** 2
    )
    assert (
        sp.Rational(1, 2) ** 2 + sp.Rational(1, 4) ** 2
        < sp.Rational(3, 4) ** 2
    )
    assert 1 / SQRT2 < sp.Rational(3, 4)

    perturbation_cost = 5 * ANGLE_RADIUS
    final_margin = endpoint_margin - perturbation_cost
    assert final_margin == sp.Rational(39, 2500)
    assert final_margin > 0
    return endpoint_margin, perturbation_cost, final_margin


def run_audit() -> AuditSummary:
    """Replay the complete exact arithmetic audit."""

    audit_channel_chart()
    audit_channel_neighborhood()
    top_slack = audit_deformation()
    endpoint_margin, perturbation_cost, final_margin = (
        audit_projection_margins()
    )
    return AuditSummary(
        top_slack=top_slack,
        endpoint_margin=endpoint_margin,
        perturbation_cost=perturbation_cost,
        final_margin=final_margin,
    )


def main() -> None:
    summary = run_audit()
    print("perturbed Green top-channel/tube audit: PASS")
    print(
        "increment<=1e-10 "
        f"top_slack={sp.N(summary.top_slack, 14)} "
        f"endpoint_margin={summary.endpoint_margin} "
        f"final_margin={summary.final_margin}"
    )


if __name__ == "__main__":
    main()
