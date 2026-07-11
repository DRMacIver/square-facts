import math
import sys
from fractions import Fraction
from pathlib import Path

import pytest

sys.path.append(str(Path(__file__).resolve().parents[1] / "scripts"))

from exact_bernstein import (
    BernsteinExpansion,
    SparsePolynomial,
    bernstein_on_box,
    exact_fraction,
    iter_multi_indices,
    pullback_to_unit_box,
    unit_box_bernstein,
)


def direct_tensor_coefficients(
    polynomial: SparsePolynomial, degrees: tuple[int, ...]
) -> tuple[Fraction, ...]:
    """Independent literal implementation of the displayed tensor formula."""

    coefficients = []
    for bernstein_index in iter_multi_indices(degrees):
        total = Fraction()
        for power, coefficient in polynomial.terms:
            if all(entry <= bound for entry, bound in zip(power, bernstein_index)):
                total += coefficient * math.prod(
                    Fraction(math.comb(bound, entry), math.comb(degree, entry))
                    for entry, bound, degree in zip(
                        power, bernstein_index, degrees
                    )
                )
        coefficients.append(total)
    return tuple(coefficients)


def test_exact_fraction_accepts_only_canonical_exact_inputs() -> None:
    assert exact_fraction(3) == 3
    assert exact_fraction(Fraction(-2, 5)) == Fraction(-2, 5)
    assert exact_fraction("-2/5") == Fraction(-2, 5)

    with pytest.raises(TypeError):
        exact_fraction(0.5)  # type: ignore[arg-type]
    with pytest.raises(TypeError):
        exact_fraction(True)  # type: ignore[arg-type]
    with pytest.raises(ValueError, match="noncanonical"):
        exact_fraction("2/4")
    with pytest.raises(ValueError, match="noncanonical"):
        exact_fraction("0.5")


def test_sparse_polynomial_normalizes_duplicate_and_zero_terms() -> None:
    polynomial = SparsePolynomial(
        2,
        [
            ((1, 0), "1/2"),
            ((0, 1), 3),
            ((1, 0), "1/2"),
            ((2, 2), 0),
            ((0, 1), -3),
        ],
    )

    assert polynomial.terms == (((1, 0), Fraction(1)),)
    assert polynomial.degrees() == (1, 0)
    assert polynomial.coefficient((0, 0)) == 0


def test_sparse_polynomial_arithmetic_and_evaluation() -> None:
    x = SparsePolynomial.variable(2, 0)
    y = SparsePolynomial.variable(2, 1)
    polynomial = (x + y) ** 2 - 2 * x * y + Fraction(1, 3)

    assert polynomial == SparsePolynomial(
        2,
        {
            (0, 0): Fraction(1, 3),
            (2, 0): 1,
            (0, 2): 1,
        },
    )
    assert polynomial.evaluate((Fraction(1, 2), Fraction(1, 3))) == Fraction(
        25, 36
    )


def test_polynomial_substitution_is_exact() -> None:
    x = SparsePolynomial.variable(2, 0)
    y = SparsePolynomial.variable(2, 1)
    source = x**2 + y

    u = SparsePolynomial.variable(2, 0)
    v = SparsePolynomial.variable(2, 1)
    substituted = source.substitute((u + v, u * v))

    assert substituted == u**2 + 3 * u * v + v**2


def test_pullback_to_rational_unit_box() -> None:
    x = SparsePolynomial.variable(2, 0)
    y = SparsePolynomial.variable(2, 1)
    polynomial = x**2 + x * y

    pulled_back = pullback_to_unit_box(
        polynomial,
        ((Fraction(-1), Fraction(1)), (Fraction(2), Fraction(4))),
    )

    assert pulled_back == SparsePolynomial(
        2,
        {
            (0, 0): -1,
            (0, 1): -2,
            (1, 1): 4,
            (2, 0): 4,
        },
    )


def test_known_univariate_bernstein_coefficients() -> None:
    x = SparsePolynomial.variable(1, 0)

    concave = unit_box_bernstein(x * (1 - x))
    assert concave.degrees == (2,)
    assert concave.coefficients == (Fraction(0), Fraction(1, 2), Fraction(0))

    square = unit_box_bernstein((x - Fraction(1, 2)) ** 2)
    assert square.coefficients == (
        Fraction(1, 4),
        Fraction(-1, 4),
        Fraction(1, 4),
    )


def test_tensor_bernstein_coefficients_for_separable_polynomial() -> None:
    x = SparsePolynomial.variable(2, 0)
    y = SparsePolynomial.variable(2, 1)
    expansion = unit_box_bernstein(x * (1 - x) + y * (1 - y))

    assert expansion.degrees == (2, 2)
    assert expansion.coefficients == tuple(
        map(
            Fraction,
            (
                0,
                Fraction(1, 2),
                0,
                Fraction(1, 2),
                1,
                Fraction(1, 2),
                0,
                Fraction(1, 2),
                0,
            ),
        )
    )
    assert expansion.coefficient((1, 1)) == 1


def test_axis_transform_matches_literal_tensor_formula() -> None:
    polynomial = SparsePolynomial(
        3,
        {
            (0, 0, 0): Fraction(2, 3),
            (2, 0, 1): Fraction(-5, 7),
            (1, 1, 0): Fraction(3, 11),
            (0, 1, 2): Fraction(7, 13),
            (2, 1, 2): Fraction(-1, 17),
        },
    )
    degrees = (3, 2, 3)

    expansion = unit_box_bernstein(polynomial, degrees)

    assert expansion.coefficients == direct_tensor_coefficients(polynomial, degrees)


def test_requested_higher_degree_matches_explicit_degree_elevation() -> None:
    x = SparsePolynomial.variable(2, 0)
    y = SparsePolynomial.variable(2, 1)
    polynomial = x * y

    base = unit_box_bernstein(polynomial)
    elevated = base.elevate((2, 3))
    direct = unit_box_bernstein(polynomial, (2, 3))

    assert elevated == direct
    assert direct.coefficients == tuple(
        Fraction(i, 2) * Fraction(j, 3)
        for i in range(3)
        for j in range(4)
    )


def test_bernstein_coefficients_on_arbitrary_rational_box() -> None:
    x = SparsePolynomial.variable(1, 0)

    expansion = bernstein_on_box(x, ((-1, 2),), (2,))

    assert expansion.coefficients == (
        Fraction(-1),
        Fraction(1, 2),
        Fraction(2),
    )


def test_exact_summary_records_signs_extrema_and_stable_digest() -> None:
    x = SparsePolynomial.variable(1, 0)
    expansion = unit_box_bernstein(x * (1 - x))

    summary = expansion.summary()

    assert summary.degrees == (2,)
    assert summary.coefficient_count == 3
    assert summary.negative_count == 0
    assert summary.zero_count == 2
    assert summary.positive_count == 1
    assert summary.minimum == 0
    assert summary.minimum_index == (0,)
    assert summary.maximum == Fraction(1, 2)
    assert summary.maximum_index == (1,)
    assert summary.nonnegative
    assert not summary.nonpositive
    assert summary.positive_on_open_unit_box
    assert not summary.negative_on_open_unit_box
    assert summary.digest == (
        "542d136566f42f6478364c80dc99771d54558ebff466e00b649a87b8a45f9497"
    )


def test_zero_polynomial_has_a_well_defined_exact_summary() -> None:
    expansion = unit_box_bernstein(SparsePolynomial.zero(2), (1, 2))
    summary = expansion.summary()

    assert expansion.coefficients == (Fraction(0),) * 6
    assert summary.minimum_index == (0, 0)
    assert summary.maximum_index == (0, 0)
    assert summary.nonnegative
    assert summary.nonpositive
    assert not summary.positive_on_open_unit_box
    assert not summary.negative_on_open_unit_box


def test_invalid_dimensions_degrees_and_boxes_are_rejected() -> None:
    with pytest.raises(ValueError, match="length"):
        SparsePolynomial(2, {((1,), 1)})
    with pytest.raises(ValueError, match="nonnegative"):
        SparsePolynomial(1, {((-1,), 1)})
    with pytest.raises(TypeError):
        SparsePolynomial(1, {((0,), 0.5)})  # type: ignore[dict-item]

    x = SparsePolynomial.variable(1, 0)
    with pytest.raises(ValueError, match="exceed requested"):
        unit_box_bernstein(x**2, (1,))
    with pytest.raises(ValueError, match="cannot lower"):
        unit_box_bernstein(x, (2,)).elevate((1,))
    with pytest.raises(ValueError, match="low < high"):
        pullback_to_unit_box(x, ((1, 1),))
    with pytest.raises(ValueError, match="require 3 coefficients"):
        BernsteinExpansion((2,), (0, 1))
