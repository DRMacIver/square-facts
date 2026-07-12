#!/usr/bin/env python3
"""Exact audit of a side margin for the common-frame s(17) theorem.

This checker reuses the exact Fraction/interval Farkas engine in
``check_s17_common_frame_phase_slots.py`` and audits every change needed to
replace L=23/5 by

    L_STAR = 23009/5000.

It also checks the rational inequalities used by the five-line Ferrers
collision, the high-angle square-norm Oler bound, and the resulting
near-common-frame core reduction.  Floating point is used only for the final
displayed angles and certified-margin summaries.
"""

from __future__ import annotations

import importlib.util
import math
from fractions import Fraction as Q
from pathlib import Path
import sys


SCRIPT_DIR = Path(__file__).resolve().parent
ENGINE = SCRIPT_DIR / "check_s17_common_frame_phase_slots.py"
L_STAR = Q(23009, 5000)
L_TARGET = Q(23, 5)


def load_engine():
    spec = importlib.util.spec_from_file_location("phase_slot_engine", ENGINE)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    module.L = L_STAR
    return module


def alpha_polynomial(parameter: Q) -> Q:
    # A_1=5 iff P^2-LP+4=0.
    return parameter * parameter - L_STAR * parameter + 4


def beta_polynomial(parameter: Q) -> Q:
    # A_3=4 iff 3P^2-LP+1=0.
    return 3 * parameter * parameter - L_STAR * parameter + 1


def isolate_endpoints() -> tuple[Q, Q, Q, Q]:
    alpha_lower = Q(2_326_593_802_751, 2_000_000_000_000)
    alpha_upper = Q(2_908_242_253_439, 2_500_000_000_000)
    beta_lower = Q(12_718_473_797_509, 10**13)
    beta_upper = Q(1_271_847_379_751, 10**12)

    assert alpha_polynomial(alpha_lower) > 0
    assert alpha_polynomial(alpha_upper) < 0
    assert beta_polynomial(beta_lower) < 0
    assert beta_polynomial(beta_upper) > 0

    # Derivative signs isolate the intended roots and order all later ranges.
    assert 2 * alpha_upper - L_STAR < 0
    assert 6 * beta_lower - L_STAR > 0
    assert alpha_upper < Q(1209, 1000) < Q(1243, 1000) < beta_lower
    assert beta_upper < Q(13, 10)
    return alpha_lower, alpha_upper, beta_lower, beta_upper


def audit_low_phase_and_slots(module) -> list[tuple[str, int, Q]]:
    alpha_lower, alpha_upper, beta_lower, beta_upper = isolate_endpoints()
    assert alpha_lower > 1
    assert beta_upper * beta_upper < 2

    # Regenerate the exact load-jump tables at the new value of L.
    module.verify_phase_order(alpha_lower, alpha_upper, beta_lower, beta_upper)
    module.verify_slot_tables()

    # Audit the phase orders used by the two-cell and four-cell tables.
    whole = module.Interval(alpha_lower, beta_upper)
    a1, a2, a3, a4 = (
        module.a_interval(whole, level) for level in range(1, 5)
    )
    assert (a1 + a2).upper < 10
    assert (a2 - a3).lower > 0

    # These identities and the isolated roots give A_1>=5 and A_3>=4 on
    # the closed middle sector.  They also audit the phase-order equality
    # A_2+A_4=2A_3 coefficientwise.
    for parameter in (Q(6, 5), Q(5, 4), Q(13, 10)):
        assert module.a_value(parameter, 1) - 5 == -alpha_polynomial(parameter)
        assert module.a_value(parameter, 3) - 4 == -beta_polynomial(parameter)
        assert module.a_value(parameter, 2) + module.a_value(
            parameter, 4
        ) == 2 * module.a_value(parameter, 3)

    four_cell = module.Interval(Q(1209, 1000), beta_upper)
    f1, f2, f3, f4 = (
        module.a_interval(four_cell, level) for level in range(1, 5)
    )
    assert f1.lower > 5
    assert (f1 + f2).upper < 10
    assert (f3 + f4).upper < 8
    assert (f2 - f3).lower > 0
    split = Q(1209, 1000)
    assert 8 - (module.a_value(split, 3) + module.a_value(split, 4)) == Q(
        523_073, 5_000_000
    )

    # The low simple-phase sectors abut the two algebraic endpoints.
    # A_1 is increasing and A_2,A_3,A_4 decrease on the whole range.
    assert L_STAR - 2 * beta_upper > 0
    assert L_STAR - 4 * alpha_lower < 0

    pieces = (
        (alpha_lower, Q(1209, 1000), module.RAY_TWO),
        (Q(1209, 1000), Q(1243, 1000), module.RAY_MIDDLE),
        (Q(1243, 1000), beta_upper, module.RAY_HIGH),
    )
    results: list[tuple[str, int, Q]] = []
    for lower, upper, ray in pieces:
        leaves = module.interval_cover(lower, upper, ray)
        worst_margin = min(margin for _lo, _hi, margin in leaves)
        assert worst_margin > 0
        results.append((ray.name, len(leaves), worst_margin))

    # At the m=4-to-m=5 boundary c=L/5 and s<2/5, hence P<4/3.
    c0 = L_STAR / 5
    assert c0 * c0 > Q(21, 25)
    assert c0 + Q(2, 5) < Q(4, 3)
    assert Q(2, 5) < Q(13, 25)
    p = Q(4, 3)
    a1_at_four_thirds = L_STAR * p - p * p + 1
    assert a1_at_four_thirds < 6
    return results


def a_value(parameter: Q, level: int) -> Q:
    return L_STAR * parameter - level * (parameter * parameter - 1)


def audit_ferrers_sector() -> dict[str, Q]:
    """Audit theta_0 <= theta <= arcsin(13/25)."""

    lower = Q(13, 10)
    upper = Q(11, 8)

    # At theta_0, c=L/5 and c+s>13/10.
    c0 = L_STAR / 5
    rhs = lower - c0
    assert rhs > 0
    assert 1 - c0 * c0 > rhs * rhs

    # At s=13/25, P=(13+2 sqrt(114))/25 < 11/8.
    assert 256 * 114 < 171 * 171

    # Monotonicities used to reduce every Ferrers sign to an endpoint.
    assert L_STAR - 2 * upper > 0
    assert L_STAR - 4 * lower < 0
    assert 2 * L_STAR - 6 * upper > 0
    assert 2 * L_STAR - 10 * lower < 0

    margins = {
        "D>2/3": lower * lower - 1 - Q(2, 3),
        "A1>5": a_value(lower, 1) - 5,
        "A1<6": 6 - a_value(upper, 1),
        "A2<5": 5 - a_value(lower, 2),
        "A2>4": a_value(upper, 2) - 4,
        "A1+A2<10": 10 - (a_value(upper, 1) + a_value(upper, 2)),
        "A2+A3>8": a_value(upper, 2) + a_value(upper, 3) - 8,
        "A1+A4>8": a_value(upper, 1) + a_value(upper, 4) - 8,
        "A2+A5>6": a_value(upper, 2) + a_value(upper, 5) - 6,
        "A1+A5>6": a_value(upper, 1) + a_value(upper, 5) - 6,
        "A1-2>A4": a_value(lower, 1) - 2 - a_value(lower, 4),
        "A2-2>A5": a_value(lower, 2) - 2 - a_value(lower, 5),
    }
    assert all(value > 0 for value in margins.values())

    # Reconstruct both phase-capacity vectors at one exact interior point.
    parameter = Q(4, 3)
    values = [a_value(parameter, level) for level in range(1, 6)]
    ell = values[1] / 2 - 2
    upper_phase = 3 - values[0] / 2
    assert 0 < ell < upper_phase < Q(1, 2)
    phase_a = (ell + upper_phase) / 2
    phase_b = 1 - phase_a

    def capacity(phase: Q) -> dict[int, int]:
        result: dict[int, int] = {}
        for index in range(-7, 8):
            count = sum(2 * abs(phase + index) < value for value in values)
            if count:
                result[index] = count
        return result

    assert capacity(phase_a) == {-2: 3, -1: 5, 0: 5, 1: 4, 2: 1}
    assert capacity(phase_b) == {-3: 1, -2: 4, -1: 5, 0: 5, 1: 3}

    # m=5 on this angular sector.  At its upper endpoint,
    # c=sqrt(1-(13/25)^2)>4/5>L/6.
    assert Q(456, 625) > Q(16, 25)
    assert L_STAR < Q(24, 5)
    return margins


def audit_oler_sector() -> Q:
    # Oler gives N <= L^2-2L sin(theta)+2 sin(theta)^2.
    sine = Q(13, 25)
    assert 2 * sine * sine < 1
    value = L_STAR * L_STAR - 2 * L_STAR * sine + 2 * sine * sine
    margin = 17 - value
    assert margin == Q(1_712_719, 25_000_000)
    assert margin > 0
    # The derivative -2L+4s is negative through s=1/sqrt(2).
    assert 2 * L_STAR > 3
    assert 8 < 9  # 2 sqrt(2)<3, after squaring.
    return margin


def audit_orientation_bridge() -> float:
    ratio = L_STAR / L_TARGET
    assert ratio == Q(23009, 23000)
    assert L_TARGET * ratio == L_STAR
    # Thus eta_*>0, the arcsine argument is in (0,1), and
    # eta_*<pi/12 because cos(pi/12)+sin(pi/12)=sqrt(3/2).
    assert ratio > 1
    assert ratio * ratio < Q(3, 2)
    eta = math.asin(float(ratio) / math.sqrt(2)) - math.pi / 4
    return eta


def main() -> None:
    module = load_engine()
    slot_results = audit_low_phase_and_slots(module)
    ferrers_margins = audit_ferrers_sector()
    oler_margin = audit_oler_sector()
    eta = audit_orientation_bridge()

    print("PASS common-frame side margin L*=23009/5000")
    for name, leaves, margin in slot_results:
        print(f"{name}: leaves={leaves}, worst_margin={float(margin):.12g}")
    print(
        "Ferrers: smallest rational margin="
        f"{min(ferrers_margins.values())} "
        f"({float(min(ferrers_margins.values())):.12g})"
    )
    print(f"Oler margin at sin(theta)=13/25: {oler_margin}")
    print(
        "orientation covering radius threshold eta*="
        f"{eta:.15g} rad = {math.degrees(eta):.12g} degrees"
    )
    print(
        "forced pairwise frame spread > 2 eta*="
        f"{2 * eta:.15g} rad = {2 * math.degrees(eta):.12g} degrees"
    )


if __name__ == "__main__":
    main()
