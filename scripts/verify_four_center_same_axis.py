#!/usr/bin/env python3
"""Verify the equality-touching same-axis four-center comparisons exactly.

This is the repair certificate for the residual cases in which all three
separating branches use an ``A`` axis and the side vertex starts at zero and
ends at one.  On the all-equal-angle face their finite-axis lower bound is

    (3 - w cos(theta)) / sin(theta),

so the squared residual against ``sqrt(9-w^2)`` restricts to a square with a
curved interior zero set.  Coefficientwise nonnegative Bernstein certificates
for that *squared* five-variable polynomial are therefore impossible, even
after finite axis-aligned subdivision.  Instead this verifier certifies the
unsquared comparison with a suitable common angle.

There is a useful one-gap comparison behind the choice.  Let ``s`` be the
angle supplying an A branch in a gap with endpoint angles ``a,b``, let
``t=max(a,b)``, put ``d=t-min(a,b)``, and write

    rho = (1 + cos(d) + sin(d)) / 2.

For ``Delta in {-1,0,1}`` and ``0 <= w <= 1/2``, moving an A branch from its
chosen source to the pair maximum cannot decrease the standard lower bound:

    (rho - w Delta cos(s)) / sin(s)
        >= (1 - w Delta cos(t)) / sin(t).

It is immediate when ``s=t``.  Otherwise, after cross multiplication, the
worst case is ``w Delta=1/2`` and the remaining difference is

    sin(d)/2 * (sin(t) * (1 + tan(d/2)) + 2 cos(t) - 1) >= 0.

More generally, the elementary termwise comparison works with a common
``phi`` at least as large as every chosen source, provided a ``Delta=+1`` gap
also has ``phi`` no larger than that pair's maximum.  That criterion handles
most cases.  To cover all cases uniformly, including those where these
one-gap intervals have empty intersection, this script chooses ``phi`` to be
the largest of the three actual branch-source angles and certifies the *sum*

    G_0 + G_1 + G_2 - (3 - w cos(phi)) / sin(phi) >= 0.

The manifest consists of eight L/R owner words, the four vertices
``0**1``, and all 24 strict angle orders: exactly ``8*4*24 = 768`` cases.
Half-angle simplex coordinates turn each summed difference into a rational
function on the unit five-cube.  Its denominator is checked to be positive on
the open cube, and its numerator is converted to the tensor Bernstein basis
at its exact power degree using :mod:`exact_bernstein`.  Every coefficient is
checked exactly over ``QQ``.  Horizontal reflection (angle complementation,
side complementation, and A/P exchange) supplies the 768 dual all-P cases.

This verifier is intentionally separate from atlas closure.  It neither reads
nor writes the persisted atlas CSV files.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import math
import re
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass
from fractions import Fraction
from typing import Iterable, Sequence

import sympy as sp

try:
    from exact_bernstein import SparsePolynomial, unit_box_bernstein
except ModuleNotFoundError:  # Imported as ``scripts.verify_four_center_same_axis``.
    from scripts.exact_bernstein import SparsePolynomial, unit_box_bernstein


OWNER_WORDS = tuple("".join(word) for word in itertools.product("LR", repeat=3))
TOUCHING_VERTICES = tuple(
    (0, middle_left, middle_right, 1)
    for middle_left, middle_right in itertools.product((0, 1), repeat=2)
)
ANGLE_ORDERS = tuple(itertools.permutations(range(4)))
EXPECTED_FULL_CASE_COUNT = 8 * 4 * math.factorial(4)


@dataclass(frozen=True, slots=True)
class SameAxisCase:
    """One owner-word, touching-vertex, and strict-angle-order datum."""

    owner_word: str
    vertex: tuple[int, int, int, int]
    order: tuple[int, int, int, int]

    @property
    def name(self) -> str:
        vertex = "".join(map(str, self.vertex))
        order = "".join(map(str, self.order))
        return f"{self.owner_word}/{vertex}/{order}"


@dataclass(frozen=True, slots=True)
class SameAxisCaseSummary:
    """Stable exact certificate statistics for one manifest case."""

    name: str
    anchor_square: int
    degrees: tuple[int, ...]
    coefficient_count: int
    zero_count: int
    minimum: Fraction
    maximum: Fraction
    digest: str


@dataclass(frozen=True, slots=True)
class SameAxisManifestSummary:
    """Stable aggregate statistics for a complete or filtered manifest."""

    case_count: int
    owner_word_count: int
    vertex_count: int
    order_count: int
    coefficient_count: int
    zero_count: int
    minimum: Fraction
    maximum: Fraction
    digest: str


EXPECTED_FULL_AGGREGATE = SameAxisManifestSummary(
    case_count=EXPECTED_FULL_CASE_COUNT,
    owner_word_count=8,
    vertex_count=4,
    order_count=24,
    coefficient_count=1_388_000,
    zero_count=19_388,
    minimum=Fraction(0),
    maximum=Fraction(32),
    digest="d972f05436c169c38fbfbb19f0b22802f9d1d934e57a3948001ea5ad5762240f",
)


def manifest(owner_words: Sequence[str] = OWNER_WORDS) -> tuple[SameAxisCase, ...]:
    """Return the deterministic owner/vertex/order case manifest."""

    selected = tuple(owner_words)
    if len(set(selected)) != len(selected):
        raise ValueError("owner words must not be repeated")
    if any(owner_word not in OWNER_WORDS for owner_word in selected):
        raise ValueError("every owner word must be one of " + ", ".join(OWNER_WORDS))
    cases = tuple(
        SameAxisCase(owner_word, vertex, order)
        for owner_word in OWNER_WORDS
        if owner_word in selected
        for vertex in TOUCHING_VERTICES
        for order in ANGLE_ORDERS
    )
    expected = len(selected) * len(TOUCHING_VERTICES) * len(ANGLE_ORDERS)
    if len(cases) != expected:
        raise AssertionError(f"expected {expected} manifest cases, found {len(cases)}")
    return cases


def _half_angle_sine(value: sp.Expr) -> sp.Expr:
    return 2 * value / (1 + value**2)


def _half_angle_cosine(value: sp.Expr) -> sp.Expr:
    return (1 - value**2) / (1 + value**2)


def _support_radius_half_angle(low: sp.Expr, high: sp.Expr) -> sp.Expr:
    """Return ``rho`` when ``low <= high`` are half-angle tangents."""

    return (
        (1 + low * high) * (1 + low * high - low + high)
        / ((1 + low**2) * (1 + high**2))
    )


def _sympy_to_sparse(polynomial: sp.Poly) -> SparsePolynomial:
    terms = []
    for exponent, coefficient in polynomial.terms():
        rational = sp.Rational(coefficient)
        terms.append(
            (exponent, Fraction(int(rational.p), int(rational.q)))
        )
    return SparsePolynomial(len(polynomial.gens), terms)


def _case_numerator(
    case: SameAxisCase,
) -> tuple[sp.Poly, sp.Poly, int]:
    """Return the cleared comparison numerator, denominator, and anchor."""

    width, r0, r1, r2, r3 = sp.symbols("lambda r0 r1 r2 r3")
    variables = (width, r0, r1, r2, r3)
    ordered_values = (
        r0 * r1 * r2 * r3,
        r1 * r2 * r3,
        r2 * r3,
        r3,
    )
    half_angles: list[sp.Expr] = [sp.S.Zero] * 4
    for position, square in enumerate(case.order):
        half_angles[square] = ordered_values[position]

    rank = {square: position for position, square in enumerate(case.order)}
    source_squares = tuple(
        gap if owner == "L" else gap + 1
        for gap, owner in enumerate(case.owner_word)
    )
    anchor_square = max(source_squares, key=rank.__getitem__)

    total = sp.S.Zero
    for gap, source_square in enumerate(source_squares):
        left = half_angles[gap]
        right = half_angles[gap + 1]
        if rank[gap] <= rank[gap + 1]:
            low, high = left, right
        else:
            low, high = right, left
        support = _support_radius_half_angle(low, high)
        source = half_angles[source_square]
        side_step = case.vertex[gap + 1] - case.vertex[gap]
        total += (
            support - width * side_step * _half_angle_cosine(source) / 2
        ) / _half_angle_sine(source)

    anchor = half_angles[anchor_square]
    common_angle = (
        3 - width * _half_angle_cosine(anchor) / 2
    ) / _half_angle_sine(anchor)
    numerator, denominator = sp.fraction(sp.cancel(total - common_angle))
    numerator_poly = sp.Poly(numerator, *variables, domain=sp.QQ)
    denominator_poly = sp.Poly(denominator, *variables, domain=sp.QQ)

    # The simplex chart is used only for strict interior angles, so every r_j
    # is positive.  A nonzero polynomial with nonnegative power coefficients
    # is then strictly positive.  This exact check records the sign convention
    # used when the rational comparison is cleared.
    denominator_coefficients = tuple(
        sp.Rational(coefficient) for _, coefficient in denominator_poly.terms()
    )
    if not denominator_coefficients or any(
        coefficient < 0 for coefficient in denominator_coefficients
    ):
        raise AssertionError(f"{case.name}: denominator is not manifestly positive")
    if denominator_poly.degree(width) != 0:
        raise AssertionError(f"{case.name}: denominator unexpectedly depends on lambda")

    return numerator_poly, denominator_poly, anchor_square


def verify_case(case: SameAxisCase) -> SameAxisCaseSummary:
    """Generate and verify one exact unsquared Bernstein certificate."""

    numerator, _, anchor_square = _case_numerator(case)
    sparse = _sympy_to_sparse(numerator)
    expansion = unit_box_bernstein(sparse)
    summary = expansion.summary()
    if not summary.nonnegative:
        negative = [
            (index, coefficient)
            for index, coefficient in expansion.items()
            if coefficient < 0
        ]
        preview = ", ".join(
            f"{index}: {coefficient}" for index, coefficient in negative[:8]
        )
        raise AssertionError(
            f"{case.name}: {len(negative)} negative Bernstein coefficients; {preview}"
        )
    return SameAxisCaseSummary(
        name=case.name,
        anchor_square=anchor_square,
        degrees=summary.degrees,
        coefficient_count=summary.coefficient_count,
        zero_count=summary.zero_count,
        minimum=summary.minimum,
        maximum=summary.maximum,
        digest=summary.digest,
    )


def verify_manifest(
    cases: Sequence[SameAxisCase], jobs: int = 1
) -> tuple[tuple[SameAxisCaseSummary, ...], SameAxisManifestSummary]:
    """Verify every selected case and return per-case and aggregate records."""

    if jobs < 1:
        raise ValueError("jobs must be positive")
    if jobs == 1:
        summaries = tuple(verify_case(case) for case in cases)
    else:
        try:
            with ProcessPoolExecutor(max_workers=jobs) as executor:
                summaries = tuple(executor.map(verify_case, cases, chunksize=4))
        except PermissionError:
            # Some restricted runners disallow the semaphore query performed
            # by ProcessPoolExecutor.  Exactness and output order do not depend
            # on parallelism, so retain a deterministic sequential fallback.
            summaries = tuple(verify_case(case) for case in cases)

    hasher = hashlib.sha256()
    hasher.update(b"square-facts.four-center-same-axis.v1\n")
    for summary in summaries:
        fields: Iterable[object] = (
            summary.name,
            summary.anchor_square,
            ",".join(map(str, summary.degrees)),
            summary.coefficient_count,
            summary.zero_count,
            summary.minimum,
            summary.maximum,
            summary.digest,
        )
        hasher.update(("|".join(map(str, fields)) + "\n").encode("ascii"))

    owners = {case.owner_word for case in cases}
    vertices = {case.vertex for case in cases}
    orders = {case.order for case in cases}
    aggregate = SameAxisManifestSummary(
        case_count=len(cases),
        owner_word_count=len(owners),
        vertex_count=len(vertices),
        order_count=len(orders),
        coefficient_count=sum(summary.coefficient_count for summary in summaries),
        zero_count=sum(summary.zero_count for summary in summaries),
        minimum=min(summary.minimum for summary in summaries),
        maximum=max(summary.maximum for summary in summaries),
        digest=hasher.hexdigest(),
    )
    return summaries, aggregate


def verify_full_aggregate(summary: SameAxisManifestSummary) -> None:
    """Reject drift in the complete 768-case certificate manifest."""

    if summary != EXPECTED_FULL_AGGREGATE:
        raise AssertionError(
            "full same-axis aggregate changed:\n"
            f"  expected {EXPECTED_FULL_AGGREGATE}\n"
            f"  observed {summary}"
        )


def _parse_owner_word(value: str) -> str:
    owner_word = value.upper()
    if not re.fullmatch(r"[LR]{3}", owner_word):
        raise argparse.ArgumentTypeError(
            "owner word must contain exactly three L/R letters"
        )
    return owner_word


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--owner-word",
        action="append",
        type=_parse_owner_word,
        help="verify only this L/R owner word; repeat to select several",
    )
    parser.add_argument(
        "--jobs",
        type=int,
        default=1,
        help="worker processes for case generation and checking (default: 1)",
    )
    parser.add_argument(
        "--verbose",
        action="store_true",
        help="print one exact summary line per manifest case",
    )
    return parser.parse_args()


def main() -> None:
    args = parse_args()
    selected = OWNER_WORDS if args.owner_word is None else tuple(args.owner_word)
    cases = manifest(selected)
    summaries, aggregate = verify_manifest(cases, args.jobs)

    if args.verbose:
        for summary in summaries:
            print(
                f"PASS {summary.name}: anchor={summary.anchor_square} "
                f"degrees={summary.degrees} coefficients={summary.coefficient_count} "
                f"zeros={summary.zero_count} minimum={summary.minimum} "
                f"maximum={summary.maximum} sha256={summary.digest}"
            )

    full = len(selected) == len(OWNER_WORDS)
    if full:
        verify_full_aggregate(aggregate)
    label = "full" if full else "filtered"
    print(
        f"PASS same-axis-touching/{label}: cases={aggregate.case_count} "
        f"owners={aggregate.owner_word_count} vertices={aggregate.vertex_count} "
        f"orders={aggregate.order_count} coefficients={aggregate.coefficient_count} "
        f"zeros={aggregate.zero_count} minimum={aggregate.minimum} "
        f"maximum={aggregate.maximum} sha256={aggregate.digest}"
    )


if __name__ == "__main__":
    main()
