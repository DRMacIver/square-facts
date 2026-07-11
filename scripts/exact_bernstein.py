#!/usr/bin/env python3
"""Small exact kernel for sparse polynomials and Bernstein certificates.

The kernel deliberately uses only :class:`fractions.Fraction` and standard
library integer arithmetic.  It is independent of the symbolic generator used
by the four-center transition work, so a generated sparse power polynomial can
be checked without trusting a computer-algebra system.

Power polynomials are sparse and multivariate.  Bernstein expansions are dense
tensor-product expansions, with coefficients ordered lexicographically by
multi-index (the final axis varies fastest).
"""

from __future__ import annotations

import hashlib
import itertools
import math
from dataclasses import dataclass
from fractions import Fraction
from typing import Iterable, Iterator, Mapping, Sequence, TypeAlias


MultiIndex: TypeAlias = tuple[int, ...]
ExactValue: TypeAlias = int | str | Fraction
TermInput: TypeAlias = (
    Mapping[MultiIndex, ExactValue]
    | Iterable[tuple[MultiIndex, ExactValue]]
)


def exact_fraction(value: ExactValue) -> Fraction:
    """Return an exact rational, rejecting floats and noncanonical strings.

    Canonical strings are precisely the strings emitted by ``str(Fraction)``:
    integers such as ``"3"`` and reduced fractions such as ``"-2/5"``.
    This restriction prevents certificate readers from silently accepting
    decimal approximations or multiple encodings of the same rational.
    """

    if isinstance(value, bool):
        raise TypeError("booleans are not exact rational inputs")
    if isinstance(value, Fraction):
        return value
    if type(value) is int:
        return Fraction(value)
    if isinstance(value, str):
        try:
            rational = Fraction(value)
        except (ValueError, ZeroDivisionError) as error:
            raise ValueError(f"invalid rational string {value!r}") from error
        if value != str(rational):
            raise ValueError(
                f"noncanonical rational string {value!r}; use {str(rational)!r}"
            )
        return rational
    raise TypeError(
        f"expected int, canonical rational string, or Fraction; got {type(value).__name__}"
    )


def _validate_nonnegative_integer(value: object, description: str) -> int:
    if isinstance(value, bool) or not isinstance(value, int) or value < 0:
        raise ValueError(f"{description} must be a nonnegative integer")
    return value


def _validate_degrees(
    degrees: Sequence[int], variable_count: int | None = None
) -> tuple[int, ...]:
    out = tuple(
        _validate_nonnegative_integer(degree, f"degree {axis}")
        for axis, degree in enumerate(degrees)
    )
    if variable_count is not None and len(out) != variable_count:
        raise ValueError(
            f"expected {variable_count} degree entries, received {len(out)}"
        )
    return out


def iter_multi_indices(degrees: Sequence[int]) -> Iterator[MultiIndex]:
    """Yield tensor multi-indices in deterministic lexicographic order."""

    validated = _validate_degrees(degrees)
    yield from itertools.product(*(range(degree + 1) for degree in validated))


@dataclass(frozen=True, slots=True)
class SparsePolynomial:
    """A canonical sparse power polynomial over ``QQ``.

    ``terms`` may initially be either a mapping or an iterable of
    ``(multi_index, coefficient)`` pairs.  Duplicate terms are combined, zero
    coefficients are removed, and the stored tuple is lexicographically
    sorted, making equality and hashing deterministic.

    The zero polynomial retains ``variable_count`` even though it has no
    terms.  Its degree in each variable is taken to be zero for the purposes of
    choosing a default tensor Bernstein degree.
    """

    variable_count: int
    terms: tuple[tuple[MultiIndex, Fraction], ...] | TermInput = ()

    def __post_init__(self) -> None:
        variable_count = _validate_nonnegative_integer(
            self.variable_count, "variable_count"
        )
        raw_terms = (
            self.terms.items() if isinstance(self.terms, Mapping) else self.terms
        )
        combined: dict[MultiIndex, Fraction] = {}
        for raw_exponent, raw_coefficient in raw_terms:
            exponent = tuple(raw_exponent)
            if len(exponent) != variable_count:
                raise ValueError(
                    f"term exponent {exponent} has length {len(exponent)}, "
                    f"expected {variable_count}"
                )
            for axis, power in enumerate(exponent):
                _validate_nonnegative_integer(power, f"exponent {axis}")
            coefficient = exact_fraction(raw_coefficient)
            if coefficient:
                combined[exponent] = combined.get(exponent, Fraction()) + coefficient
                if not combined[exponent]:
                    del combined[exponent]
        object.__setattr__(self, "variable_count", variable_count)
        object.__setattr__(self, "terms", tuple(sorted(combined.items())))

    @classmethod
    def zero(cls, variable_count: int) -> SparsePolynomial:
        return cls(variable_count)

    @classmethod
    def constant(
        cls, variable_count: int, coefficient: ExactValue
    ) -> SparsePolynomial:
        value = exact_fraction(coefficient)
        terms: tuple[tuple[MultiIndex, Fraction], ...] = ()
        if value:
            terms = (((0,) * variable_count, value),)
        return cls(variable_count, terms)

    @classmethod
    def variable(cls, variable_count: int, axis: int) -> SparsePolynomial:
        _validate_nonnegative_integer(variable_count, "variable_count")
        _validate_nonnegative_integer(axis, "variable axis")
        if axis >= variable_count:
            raise ValueError(
                f"variable axis {axis} is outside dimension {variable_count}"
            )
        exponent = tuple(1 if index == axis else 0 for index in range(variable_count))
        return cls(variable_count, ((exponent, Fraction(1)),))

    def coefficient(self, exponent: Sequence[int]) -> Fraction:
        key = tuple(exponent)
        if len(key) != self.variable_count:
            raise ValueError(
                f"coefficient index has length {len(key)}, expected {self.variable_count}"
            )
        for axis, power in enumerate(key):
            _validate_nonnegative_integer(power, f"exponent {axis}")
        return dict(self.terms).get(key, Fraction())

    def degrees(self) -> tuple[int, ...]:
        if not self.terms:
            return (0,) * self.variable_count
        return tuple(
            max(exponent[axis] for exponent, _ in self.terms)
            for axis in range(self.variable_count)
        )

    def evaluate(self, values: Sequence[ExactValue]) -> Fraction:
        if len(values) != self.variable_count:
            raise ValueError(
                f"expected {self.variable_count} evaluation values, received {len(values)}"
            )
        point = tuple(exact_fraction(value) for value in values)
        return sum(
            coefficient
            * math.prod(value**power for value, power in zip(point, exponent))
            for exponent, coefficient in self.terms
        )

    def _coerce_other(
        self, other: SparsePolynomial | ExactValue
    ) -> SparsePolynomial:
        if isinstance(other, SparsePolynomial):
            if other.variable_count != self.variable_count:
                raise ValueError(
                    "cannot combine polynomials with different variable counts"
                )
            return other
        return SparsePolynomial.constant(self.variable_count, other)

    def __neg__(self) -> SparsePolynomial:
        return SparsePolynomial(
            self.variable_count,
            ((exponent, -coefficient) for exponent, coefficient in self.terms),
        )

    def __add__(
        self, other: SparsePolynomial | ExactValue
    ) -> SparsePolynomial:
        right = self._coerce_other(other)
        return SparsePolynomial(
            self.variable_count, itertools.chain(self.terms, right.terms)
        )

    def __radd__(
        self, other: SparsePolynomial | ExactValue
    ) -> SparsePolynomial:
        return self + other

    def __sub__(
        self, other: SparsePolynomial | ExactValue
    ) -> SparsePolynomial:
        return self + (-self._coerce_other(other))

    def __rsub__(
        self, other: SparsePolynomial | ExactValue
    ) -> SparsePolynomial:
        return self._coerce_other(other) - self

    def __mul__(
        self, other: SparsePolynomial | ExactValue
    ) -> SparsePolynomial:
        right = self._coerce_other(other)
        if not self.terms or not right.terms:
            return SparsePolynomial.zero(self.variable_count)
        products = []
        for left_exponent, left_coefficient in self.terms:
            for right_exponent, right_coefficient in right.terms:
                products.append(
                    (
                        tuple(
                            left_power + right_power
                            for left_power, right_power in zip(
                                left_exponent, right_exponent
                            )
                        ),
                        left_coefficient * right_coefficient,
                    )
                )
        return SparsePolynomial(self.variable_count, products)

    def __rmul__(
        self, other: SparsePolynomial | ExactValue
    ) -> SparsePolynomial:
        return self * other

    def __pow__(self, exponent: int) -> SparsePolynomial:
        _validate_nonnegative_integer(exponent, "polynomial exponent")
        result = SparsePolynomial.constant(self.variable_count, 1)
        factor = self
        remaining = exponent
        while remaining:
            if remaining & 1:
                result = result * factor
            remaining >>= 1
            if remaining:
                factor = factor * factor
        return result

    def substitute(
        self, replacements: Sequence[SparsePolynomial]
    ) -> SparsePolynomial:
        """Substitute exact polynomials for all source variables."""

        if len(replacements) != self.variable_count:
            raise ValueError(
                f"expected {self.variable_count} replacements, received {len(replacements)}"
            )
        if not replacements:
            if self.variable_count == 0:
                return self
            raise ValueError("cannot infer target dimension from no replacements")
        target_count = replacements[0].variable_count
        if any(
            replacement.variable_count != target_count
            for replacement in replacements
        ):
            raise ValueError("all replacement polynomials must have the same dimension")

        maximum_powers = self.degrees()
        cached_powers: list[list[SparsePolynomial]] = []
        for replacement, maximum in zip(replacements, maximum_powers):
            powers = [SparsePolynomial.constant(target_count, 1)]
            for _ in range(maximum):
                powers.append(powers[-1] * replacement)
            cached_powers.append(powers)

        result = SparsePolynomial.zero(target_count)
        for exponent, coefficient in self.terms:
            term = SparsePolynomial.constant(target_count, coefficient)
            for axis, power in enumerate(exponent):
                term = term * cached_powers[axis][power]
            result = result + term
        return result


def pullback_to_unit_box(
    polynomial: SparsePolynomial,
    box: Sequence[tuple[ExactValue, ExactValue]],
) -> SparsePolynomial:
    """Substitute ``x_j = low_j + (high_j-low_j) t_j`` exactly."""

    if len(box) != polynomial.variable_count:
        raise ValueError(
            f"expected {polynomial.variable_count} box intervals, received {len(box)}"
        )
    replacements = []
    for axis, (raw_low, raw_high) in enumerate(box):
        low = exact_fraction(raw_low)
        high = exact_fraction(raw_high)
        if low >= high:
            raise ValueError(
                f"box interval {axis} must have low < high, received [{low}, {high}]"
            )
        variable = SparsePolynomial.variable(polynomial.variable_count, axis)
        replacements.append(low + (high - low) * variable)
    return polynomial.substitute(replacements)


@dataclass(frozen=True, slots=True)
class BernsteinSummary:
    """Exact deterministic statistics for a tensor Bernstein expansion."""

    degrees: tuple[int, ...]
    coefficient_count: int
    negative_count: int
    zero_count: int
    positive_count: int
    minimum: Fraction
    minimum_index: MultiIndex
    maximum: Fraction
    maximum_index: MultiIndex
    digest: str

    @property
    def nonnegative(self) -> bool:
        return self.negative_count == 0

    @property
    def nonpositive(self) -> bool:
        return self.positive_count == 0

    @property
    def positive_on_open_unit_box(self) -> bool:
        return self.nonnegative and self.positive_count > 0

    @property
    def negative_on_open_unit_box(self) -> bool:
        return self.nonpositive and self.negative_count > 0


@dataclass(frozen=True, slots=True)
class BernsteinExpansion:
    """A dense tensor-product Bernstein expansion on the unit box."""

    degrees: tuple[int, ...] | Sequence[int]
    coefficients: tuple[Fraction, ...] | Sequence[ExactValue]

    def __post_init__(self) -> None:
        degrees = _validate_degrees(self.degrees)
        coefficients = tuple(exact_fraction(value) for value in self.coefficients)
        expected = math.prod(degree + 1 for degree in degrees)
        if len(coefficients) != expected:
            raise ValueError(
                f"degrees {degrees} require {expected} coefficients, "
                f"received {len(coefficients)}"
            )
        object.__setattr__(self, "degrees", degrees)
        object.__setattr__(self, "coefficients", coefficients)

    def items(self) -> Iterator[tuple[MultiIndex, Fraction]]:
        yield from zip(iter_multi_indices(self.degrees), self.coefficients)

    def coefficient(self, index: Sequence[int]) -> Fraction:
        key = tuple(index)
        if len(key) != len(self.degrees):
            raise ValueError(
                f"coefficient index has length {len(key)}, expected {len(self.degrees)}"
            )
        offset = 0
        for axis, (entry, degree) in enumerate(zip(key, self.degrees)):
            _validate_nonnegative_integer(entry, f"Bernstein index {axis}")
            if entry > degree:
                raise ValueError(
                    f"Bernstein index {entry} exceeds degree {degree} on axis {axis}"
                )
            offset = offset * (degree + 1) + entry
        return self.coefficients[offset]

    def elevate(self, target_degrees: Sequence[int]) -> BernsteinExpansion:
        """Elevate the tensor degrees exactly without changing the polynomial."""

        targets = _validate_degrees(target_degrees, len(self.degrees))
        if any(target < source for source, target in zip(self.degrees, targets)):
            raise ValueError(
                f"cannot lower Bernstein degrees from {self.degrees} to {targets}"
            )

        data = {
            index: coefficient
            for index, coefficient in self.items()
            if coefficient
        }
        current_degrees = list(self.degrees)
        for axis, target in enumerate(targets):
            source = current_degrees[axis]
            if source == target:
                continue
            grouped: dict[MultiIndex, dict[int, Fraction]] = {}
            for index, coefficient in data.items():
                key = index[:axis] + index[axis + 1 :]
                grouped.setdefault(key, {})[index[axis]] = coefficient

            transformed: dict[MultiIndex, Fraction] = {}
            for key, line in grouped.items():
                for target_index in range(target + 1):
                    total = Fraction()
                    for source_index, coefficient in line.items():
                        added_index = target_index - source_index
                        if 0 <= added_index <= target - source:
                            total += (
                                coefficient
                                * math.comb(source, source_index)
                                * math.comb(target - source, added_index)
                                / math.comb(target, target_index)
                            )
                    if total:
                        index = key[:axis] + (target_index,) + key[axis:]
                        transformed[index] = total
            data = transformed
            current_degrees[axis] = target

        coefficients = tuple(
            data.get(index, Fraction()) for index in iter_multi_indices(targets)
        )
        return BernsteinExpansion(targets, coefficients)

    def summary(self) -> BernsteinSummary:
        indexed = tuple(self.items())
        minimum_index, minimum = min(indexed, key=lambda item: (item[1], item[0]))
        maximum_index, maximum = min(indexed, key=lambda item: (-item[1], item[0]))

        hasher = hashlib.sha256()
        hasher.update(b"square-facts.tensor-bernstein.v1\n")
        hasher.update((",".join(map(str, self.degrees)) + "\n").encode("ascii"))
        for index, coefficient in indexed:
            hasher.update((",".join(map(str, index)) + ":").encode("ascii"))
            hasher.update((str(coefficient) + "\n").encode("ascii"))

        negative_count = sum(coefficient < 0 for coefficient in self.coefficients)
        zero_count = sum(coefficient == 0 for coefficient in self.coefficients)
        positive_count = len(self.coefficients) - negative_count - zero_count
        return BernsteinSummary(
            degrees=self.degrees,
            coefficient_count=len(self.coefficients),
            negative_count=negative_count,
            zero_count=zero_count,
            positive_count=positive_count,
            minimum=minimum,
            minimum_index=minimum_index,
            maximum=maximum,
            maximum_index=maximum_index,
            digest=hasher.hexdigest(),
        )


def unit_box_bernstein(
    polynomial: SparsePolynomial,
    degrees: Sequence[int] | None = None,
) -> BernsteinExpansion:
    """Convert a sparse power polynomial to the tensor Bernstein basis.

    If ``degrees`` exceeds the power degree in an axis, the result is the
    corresponding exact degree-elevated expansion.
    """

    actual_degrees = polynomial.degrees()
    targets = (
        actual_degrees
        if degrees is None
        else _validate_degrees(degrees, polynomial.variable_count)
    )
    if any(actual > target for actual, target in zip(actual_degrees, targets)):
        raise ValueError(
            f"polynomial degrees {actual_degrees} exceed requested degrees {targets}"
        )

    data = dict(polynomial.terms)
    for axis, degree in enumerate(targets):
        grouped: dict[MultiIndex, dict[int, Fraction]] = {}
        for exponent, coefficient in data.items():
            key = exponent[:axis] + exponent[axis + 1 :]
            grouped.setdefault(key, {})[exponent[axis]] = coefficient

        transformed: dict[MultiIndex, Fraction] = {}
        for key, power_line in grouped.items():
            for bernstein_index in range(degree + 1):
                coefficient = sum(
                    power_coefficient
                    * Fraction(
                        math.comb(bernstein_index, power),
                        math.comb(degree, power),
                    )
                    for power, power_coefficient in power_line.items()
                    if power <= bernstein_index
                )
                if coefficient:
                    exponent = (
                        key[:axis] + (bernstein_index,) + key[axis:]
                    )
                    transformed[exponent] = coefficient
        data = transformed

    coefficients = tuple(
        data.get(index, Fraction()) for index in iter_multi_indices(targets)
    )
    return BernsteinExpansion(targets, coefficients)


def bernstein_on_box(
    polynomial: SparsePolynomial,
    box: Sequence[tuple[ExactValue, ExactValue]],
    degrees: Sequence[int] | None = None,
) -> BernsteinExpansion:
    """Return exact Bernstein coefficients on an arbitrary rational box."""

    return unit_box_bernstein(pullback_to_unit_box(polynomial, box), degrees)
