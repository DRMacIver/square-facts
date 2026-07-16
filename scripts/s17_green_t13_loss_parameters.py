#!/usr/bin/env python3
"""Pinned parameters for the production T13-to-p14-loss certificate.

The certificate proves ``T13 => p14 lost`` at the increment below.  Keeping
these parameters local lets the certificate replay independently of any
later change to the assembled Green theorem target.
"""

from __future__ import annotations

from fractions import Fraction


TARGET_INCREMENT = Fraction(31, 10000)
CHANNEL_RADIUS = Fraction(7, 25)
