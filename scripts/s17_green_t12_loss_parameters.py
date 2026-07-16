#!/usr/bin/env python3
"""Pinned parameters for the legacy unconditional T12-loss certificate.

The certificate proves the older implication ``T12 => p13 lost`` only at
the increment below.  Keeping its parameters local prevents a later promoted
Green target from silently changing the theorem that the committed
certificate replays.
"""

from __future__ import annotations

from fractions import Fraction


TARGET_INCREMENT = Fraction(481, 250_000)
CHANNEL_RADIUS = Fraction(27, 125)
