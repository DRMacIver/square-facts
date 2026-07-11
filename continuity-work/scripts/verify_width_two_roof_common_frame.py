#!/usr/bin/env python3
"""Verify the exact polynomial signs in the common-frame roof proof.

This is a small theorem verifier, not an atlas source.  It reads and writes no
atlas data.  The expected Bernstein coefficient stream is written explicitly
below, so a change in either the polynomial or its stated certificate fails
rather than silently regenerating a different proof.
"""

from __future__ import annotations

import sys
from fractions import Fraction
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

from exact_bernstein import (  # noqa: E402
    SparsePolynomial,
    bernstein_on_box,
)


EXPECTED_BERNSTEIN = (
    Fraction(101247, 131072),
    Fraction(460699, 147456),
    Fraction(3407339, 589824),
    Fraction(187675, 21504),
    Fraction(32173, 2688),
    Fraction(31229, 2016),
    Fraction(3701, 192),
    Fraction(839, 36),
    Fraction(248, 9),
    Fraction(32),
)


def verify() -> str:
    s = SparsePolynomial.variable(1, 0)
    one = SparsePolynomial.constant(1, 1)

    p = s**4 + 3 * s**2 - 4 * s + 1
    if p.evaluate((Fraction(187, 250),)) != Fraction(
        -1_731_539, 3_906_250_000
    ):
        raise AssertionError("the rational lower isolation check for mu changed")

    a0 = s**4 - 2 * s**2 + 5
    c0 = s**5 - 12 * s**2 + 7 * s + 4
    expected_c0_factor = (s - 1) * (s**4 + s**3 + s**2 - 11 * s - 4)
    if c0 != expected_c0_factor:
        raise AssertionError("the C_0 factorization changed")

    q = (
        2 * s**9
        + 2 * s**8
        - 3 * s**7
        - 27 * s**6
        + 5 * s**5
        + 13 * s**4
        + 123 * s**3
        - 45 * s**2
        - 47 * s
        + 9
    )
    squared_difference = (one - s**2) * a0**2 - c0**2
    if squared_difference != (one - s) * q:
        raise AssertionError("the derivative square-difference identity changed")

    narrow_margin = (
        Fraction(661, 1000) * Fraction(1073, 256)
        - c0.evaluate((Fraction(187, 250),))
    )
    if narrow_margin != Fraction(900_629_761_877, 62_500_000_000_000):
        raise AssertionError("the narrow derivative margin changed")

    expansion = bernstein_on_box(q, ((Fraction(3, 4), Fraction(1)),))
    if expansion.coefficients != EXPECTED_BERNSTEIN:
        raise AssertionError(
            "the common-frame roof Bernstein coefficient stream changed"
        )
    summary = expansion.summary()
    if not summary.nonnegative or summary.zero_count:
        raise AssertionError("the common-frame roof certificate is not positive")

    return (
        "PASS width-two/common-frame-roof: "
        f"coefficients={summary.coefficient_count} "
        f"minimum={summary.minimum} sha256={summary.digest}"
    )


def main() -> None:
    print(verify())


if __name__ == "__main__":
    main()
