#!/usr/bin/env python3
"""Shared exact parameters for the promoted deformed-Green bound."""

from __future__ import annotations

import math
from fractions import Fraction

import sympy as sp


TARGET_INCREMENT = Fraction(712_759_441, 500_000_000_000)
TARGET_INCREMENT_Q = sp.Rational(
    TARGET_INCREMENT.numerator, TARGET_INCREMENT.denominator
)
CHANNEL_RADIUS = Fraction(19, 100)
CHANNEL_RADIUS_Q = sp.Rational(
    CHANNEL_RADIUS.numerator, CHANNEL_RADIUS.denominator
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
