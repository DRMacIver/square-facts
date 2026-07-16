#!/usr/bin/env python3
"""Pinned parameters for the production T13-to-p14-loss certificate.

The certificate proves ``T13 => p14 lost`` at the increment below.  Keeping
these parameters local lets the certificate replay independently of any
later change to the assembled Green theorem target.
"""

from __future__ import annotations

from fractions import Fraction

from s17_green_deformed_target import channel_radius_cover_reserve


TARGET_INCREMENT = Fraction(19, 5000)
CHANNEL_RADIUS = Fraction(47, 200)
