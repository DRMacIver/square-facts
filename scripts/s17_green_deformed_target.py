#!/usr/bin/env python3
"""Shared exact parameters for the promoted deformed-Green bound."""

from __future__ import annotations

import math
from fractions import Fraction

import sympy as sp


TARGET_INCREMENT = Fraction(19, 5_000)
TARGET_INCREMENT_Q = sp.Rational(
    TARGET_INCREMENT.numerator, TARGET_INCREMENT.denominator
)
CHANNEL_RADIUS = Fraction(47, 200)
CHANNEL_RADIUS_Q = sp.Rational(
    CHANNEL_RADIUS.numerator, CHANNEL_RADIUS.denominator
)


def top_slack_for_increment(increment: Fraction | sp.Rational) -> sp.Expr:
    """Return the exact slack above the deformed Green top row."""

    delta = sp.Rational(increment)
    root_two = sp.sqrt(2)
    t0 = (12 + 2 * root_two) / 17
    u0 = (8 * root_two - 3) / 17
    k = u0 - t0 + delta
    t = (sp.sqrt(2 - k**2) - k) / 2
    return sp.simplify(delta + 3 * (t0 - t))


def channel_angular_cost_at_radius(radius: Fraction | sp.Rational) -> sp.Expr:
    """Return the exact top-channel angular cost at ``|r|=radius``.

    If ``x=r^2`` then the channel chart's angular cost is
    ``x*(1/2 - 1/(sqrt(2) + sqrt(2-x)))``.  Rationalizing the denominator
    gives the equivalent expression below.  Its derivative with respect to
    ``x`` is positive for ``0 <= x < 1``.
    """

    r = sp.Rational(radius)
    x = r**2
    return sp.simplify(sp.sqrt(2 - x) + x / 2 - sp.sqrt(2))


def channel_radius_cover_reserve(
    increment: Fraction | sp.Rational,
    radius: Fraction | sp.Rational,
) -> sp.Expr:
    """Return exact angular cost remaining after paying the top slack.

    A positive value proves that every feasible channel has ``|r|<radius``:
    the angular cost is even in ``r`` and strictly increasing in ``r^2`` on
    the asserted domain ``0<radius<1``.
    """

    r = sp.Rational(radius)
    assert 0 < r < 1
    return sp.simplify(
        channel_angular_cost_at_radius(r) - top_slack_for_increment(increment)
    )


def exact_float(value: float) -> Fraction:
    """Return the exact rational represented by one binary64 value."""

    return Fraction(*value.as_integer_ratio())


def lower_float(value: Fraction) -> float:
    """Return the greatest binary64 value no larger than ``value``."""

    result = float(value)
    while exact_float(result) > value:
        result = math.nextafter(result, -math.inf)
    return result


def upper_float(value: Fraction) -> float:
    """Return the least binary64 value no smaller than ``value``."""

    result = float(value)
    while exact_float(result) < value:
        result = math.nextafter(result, math.inf)
    return result


def float_interval(value: Fraction) -> tuple[float, float]:
    """Return tight binary64 endpoints enclosing one exact rational."""

    return lower_float(value), upper_float(value)
