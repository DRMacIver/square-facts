#!/usr/bin/env python3
"""Exact central-box audit for the hard lower Green ``L1`` branch.

This proves only the following local statement.  In the hard lower ``L1``
domino branch (the selected outside branches and negative ``A--D`` ordering),
the ``f/f``, ``e/f``, and ``f/g`` separator families are infeasible when the
two singleton half-angle tangents lie in ``[47/100, 169/250]``.  The threaded
square's half-angle tangent lies in that interval automatically.  The
remaining ``e/g`` family is replayed by ``s17_green_l1_eg_central.py``.

All calculations are symbolic in ``Q(sqrt(2))``.  This is a proof replay, not
an atlas bound source and not a proof of either full middle-domino clause.
"""

from __future__ import annotations

from dataclasses import dataclass

import sympy as sp


R2 = sp.sqrt(2)
T = (12 + 2 * R2) / 17
U = (8 * R2 - 3) / 17
A = 1 - U
Y0 = R2 - sp.Rational(1, 2)

HALF_ANGLE_LOWER = sp.Rational(47, 100)
HALF_ANGLE_UPPER = sp.Rational(169, 250)

THEOREM_SCOPE = (
    "hard lower L1 branch only; central singleton half-angle box; "
    "f/f, e/f, and f/g separator families"
)

COMMON_BERNSTEIN_ROWS = (
    (
        sp.Rational(159161, 10240000),
        sp.Rational(34273, 4096000),
        sp.Rational(92849, 40960000),
        sp.Rational(8121, 16384000),
        sp.Rational(1315369, 163840000),
    ),
    (
        sp.Rational(1315369, 163840000),
        sp.Rational(318691, 20480000),
        sp.Rational(41469, 1280000),
        sp.Rational(5081, 80000),
        sp.Rational(289, 2500),
    ),
)
LARGEST_NONCOMMON_COEFFICIENT = (
    -sp.Rational(43338430116856034057, 273437500000000000)
    + sp.Rational(61192355392748864397, 546875000000000000) * R2
)


@dataclass(frozen=True)
class GridSummary:
    family: str
    shape: tuple[int, int]
    coefficient_count: int
    largest_coefficient: sp.Expr


@dataclass(frozen=True)
class CentralAuditSummary:
    theorem_scope: str
    half_angle_box: tuple[sp.Rational, sp.Rational]
    common_coefficient_count: int
    ff_alignment_grid_shapes: tuple[tuple[int, int], tuple[int, int]]
    ef_grid_shapes: tuple[tuple[int, int], tuple[int, int]]
    fg_grid_shapes: tuple[tuple[int, int], tuple[int, int]]
    largest_noncommon_coefficient: sp.Expr


def positive(value: sp.Expr) -> bool:
    return sp.simplify(value).is_positive is True


def negative(value: sp.Expr) -> bool:
    return sp.simplify(value).is_negative is True


def half_sine(value: sp.Symbol) -> sp.Expr:
    return 2 * value / (1 + value**2)


def half_cosine(value: sp.Symbol) -> sp.Expr:
    return (1 - value**2) / (1 + value**2)


def bottom_z_lower(value: sp.Symbol) -> sp.Expr:
    cosine = half_cosine(value)
    sine = half_sine(value)
    return cosine / sine + sp.Rational(1, 2) - cosine - Y0 / sine


def bernstein_1d(
    polynomial: sp.Expr,
    variable: sp.Symbol,
    lower: sp.Rational,
    upper: sp.Rational,
) -> tuple[sp.Expr, ...]:
    z = sp.Dummy("z")
    transformed = sp.Poly(
        sp.expand(polynomial.subs(variable, lower + (upper - lower) * z)),
        z,
        extension=R2,
    )
    degree = transformed.degree()
    powers = tuple(
        transformed.coeff_monomial(z**index)
        for index in range(degree + 1)
    )
    return tuple(
        sp.simplify(
            sum(
                powers[index]
                * sp.binomial(order, index)
                / sp.binomial(degree, index)
                for index in range(order + 1)
            )
        )
        for order in range(degree + 1)
    )


def bernstein_2d(
    polynomial: sp.Expr,
    first: sp.Symbol,
    second: sp.Symbol,
    lower: sp.Rational,
    upper: sp.Rational,
) -> tuple[tuple[sp.Expr, ...], ...]:
    z = sp.Dummy("z")
    w = sp.Dummy("w")
    transformed = sp.Poly(
        sp.expand(
            polynomial.subs(
                {
                    first: lower + (upper - lower) * z,
                    second: lower + (upper - lower) * w,
                },
                simultaneous=True,
            )
        ),
        z,
        w,
        extension=R2,
    )
    first_degree = transformed.degree(z)
    second_degree = transformed.degree(w)
    powers = {
        (i, j): transformed.coeff_monomial(z**i * w**j)
        for i in range(first_degree + 1)
        for j in range(second_degree + 1)
    }
    return tuple(
        tuple(
            sp.simplify(
                sum(
                    powers[i, j]
                    * sp.binomial(k, i)
                    / sp.binomial(first_degree, i)
                    * sp.binomial(m, j)
                    / sp.binomial(second_degree, j)
                    for i in range(k + 1)
                    for j in range(m + 1)
                )
            )
            for m in range(second_degree + 1)
        )
        for k in range(first_degree + 1)
    )


def grid_summary(
    family: str, rows: tuple[tuple[sp.Expr, ...], ...]
) -> GridSummary:
    flat = tuple(value for row in rows for value in row)
    assert flat
    assert all(negative(value) for value in flat)
    return GridSummary(
        family=family,
        shape=(len(rows), len(rows[0])),
        coefficient_count=len(flat),
        largest_coefficient=max(flat, key=lambda value: float(value)),
    )


def common_angle_check() -> tuple[tuple[sp.Expr, ...], ...]:
    """Prove the exact common-angle projection numerator is negative."""

    s = sp.symbols("s", real=True)
    assert positive(sp.Rational(349, 400) - T)
    assert positive(sp.Rational(183, 200) - Y0)

    rational_r = (
        3 * s - sp.Rational(183, 200) - sp.Rational(349, 200) * s**2
    )
    squared_difference = sp.expand(
        rational_r**2 - (2 * s - 1) ** 2 * (1 - s**2)
    )
    expected = (
        281801 * s**4
        - 578800 * s**3
        + 367734 * s**2
        - 59600 * s
        - 6511
    ) / 40000
    assert sp.simplify(squared_difference - expected) == 0

    intervals = (
        (sp.Rational(3, 4), sp.Rational(7, 8)),
        (sp.Rational(7, 8), sp.Integer(1)),
    )
    rows = tuple(bernstein_1d(expected, s, *interval) for interval in intervals)
    assert rows == COMMON_BERNSTEIN_ROWS
    assert all(positive(value) for row in rows for value in row)

    # R is concave, so its minimum on [3/4,1] is at an endpoint.
    assert positive(rational_r.subs(s, sp.Rational(3, 4)))
    assert positive(rational_r.subs(s, 1))
    return rows


def validate_half_angle_box() -> tuple[sp.Rational, sp.Rational]:
    """Check that threading forces tan(theta/2) into the central box."""

    x = sp.symbols("x", real=True)
    thread_quadratic = sp.expand((A - 1) + 2 * T * x - (A + 1) * x**2)
    assert negative(thread_quadratic.subs(x, HALF_ANGLE_LOWER))
    assert positive(thread_quadratic.subs(x, sp.Rational(1, 2)))
    assert negative(thread_quadratic.subs(x, HALF_ANGLE_UPPER))
    assert negative(sp.Poly(thread_quadratic, x).coeff_monomial(x**2))
    return HALF_ANGLE_LOWER, HALF_ANGLE_UPPER


def threaded_end_alignment_check() -> None:
    """Prove an ``f``-projection mismatch never improves the threaded end."""

    x, y = sp.symbols("x y", real=True)
    lower, upper = HALF_ANGLE_LOWER, HALF_ANGLE_UPPER

    # x <= y: B_minus=C(x)-y D(x), and D is positive on the box.
    b_minus = sp.expand(
        (x - y) * (1 + x**2) + (x - 1) ** 2 * (1 + x * y)
    )
    d_coefficient = sp.expand(-sp.diff(b_minus, y))
    assert all(
        positive(value)
        for value in bernstein_1d(d_coefficient, x, lower, upper)
    )
    assert all(
        positive(value)
        for value in bernstein_1d(
            sp.expand(b_minus.subs(y, upper)), x, lower, upper
        )
    )

    # x >= y: B_plus is increasing in y, so put y at the lower endpoint.
    angle_numerator = (1 - T) + (1 + T) * x**2 - 2 * U * x
    b_plus = sp.expand(
        angle_numerator * (1 + x * y) - (x - y) * (1 + x**2)
    )
    assert all(
        positive(value)
        for value in bernstein_1d(sp.diff(b_plus, y), x, lower, upper)
    )
    assert all(
        positive(value)
        for value in bernstein_1d(
            sp.expand(b_plus.subs(y, lower)), x, lower, upper
        )
    )


def bottom_end_alignment_grids() -> tuple[GridSummary, GridSummary]:
    """Prove an ``f``-projection mismatch never improves the bottom end."""

    x, y = sp.symbols("x y", positive=True)
    sx, cx = half_sine(x), half_cosine(x)
    sy, cy = half_sine(y), half_cosine(y)
    zx, zy = bottom_z_lower(x), bottom_z_lower(y)
    cosine_difference = cx * cy + sx * sy
    sine_difference = sx * cy - cx * sy

    summaries: list[GridSummary] = []
    for label, absolute_sign, expected_positive in (
        ("ff/psi>=phi", 1, False),
        ("ff/psi<=phi", -1, True),
    ):
        difference = sp.cancel(
            zx * cosine_difference
            - (sx - sp.Rational(1, 2)) * sine_difference
            + sp.Rational(1, 2)
            * (cosine_difference + absolute_sign * sine_difference)
            - zy
            - sp.Rational(1, 2)
        )
        numerator, denominator = sp.fraction(difference)
        expected_denominator = 4 * x * y * (1 + x**2) * (1 + y**2)
        assert sp.expand(denominator - expected_denominator) == 0
        factor = sp.cancel(-numerator / (x - y))
        assert sp.expand(numerator + (x - y) * factor) == 0
        rows = bernstein_2d(
            factor, x, y, HALF_ANGLE_LOWER, HALF_ANGLE_UPPER
        )
        flat = tuple(value for row in rows for value in row)
        if expected_positive:
            assert all(positive(value) for value in flat)
            negative_rows = tuple(
                tuple(-value for value in row) for row in rows
            )
        else:
            assert all(negative(value) for value in flat)
            negative_rows = rows
        summaries.append(grid_summary(label, negative_rows))

    return summaries[0], summaries[1]


def triangle_bernstein_rows(
    numerator: sp.Expr,
    later: sp.Symbol,
    earlier: sp.Symbol,
) -> tuple[tuple[sp.Expr, ...], ...]:
    along = sp.Dummy("along")
    across = sp.Dummy("across")
    mapped_earlier = HALF_ANGLE_LOWER + (
        HALF_ANGLE_UPPER - HALF_ANGLE_LOWER
    ) * along
    mapped_later = mapped_earlier + (
        HALF_ANGLE_UPPER - mapped_earlier
    ) * across
    transformed = sp.expand(
        numerator.subs(
            {earlier: mapped_earlier, later: mapped_later}, simultaneous=True
        )
    )
    return bernstein_2d(
        transformed, along, across, sp.Rational(0), sp.Rational(1)
    )


def ef_central_grids() -> tuple[GridSummary, GridSummary]:
    """Use D alignment and check both theta/phi order triangles."""

    theta, phi = sp.symbols("theta phi", positive=True)
    theta_sine, theta_cosine = half_sine(theta), half_cosine(theta)
    phi_sine, phi_cosine = half_sine(phi), half_cosine(phi)
    angle_cosine = theta_cosine * phi_cosine + theta_sine * phi_sine
    angle_sine = theta_sine * phi_cosine - theta_cosine * phi_sine
    f_bound = A * theta_cosine + T * theta_sine - sp.Rational(1, 2)
    d_aligned = (
        -U * phi_cosine - T * phi_sine + bottom_z_lower(phi) + 1
    )

    summaries: list[GridSummary] = []
    for label, theta_after_phi, absolute_sign, y_extreme in (
        (
            "ef/theta>=phi",
            True,
            1,
            sp.Rational(1, 2) - A * phi_sine - T * phi_cosine,
        ),
        (
            "ef/theta<=phi",
            False,
            -1,
            phi_sine - sp.Rational(1, 2),
        ),
    ):
        width = sp.Rational(1, 2) * (
            1 + angle_cosine + absolute_sign * angle_sine
        )
        gap = sp.cancel(
            f_bound
            - angle_cosine * d_aligned
            - angle_sine * y_extreme
            - width
        )
        numerator, denominator = sp.fraction(gap)
        expected_denominator = (
            68 * phi * (1 + theta**2) * (1 + phi**2) ** 2
        )
        assert sp.expand(denominator - expected_denominator) == 0
        rows = (
            triangle_bernstein_rows(numerator, theta, phi)
            if theta_after_phi
            else triangle_bernstein_rows(numerator, phi, theta)
        )
        summaries.append(grid_summary(label, rows))
    return summaries[0], summaries[1]


def fg_central_grids() -> tuple[GridSummary, GridSummary]:
    """Use F alignment and check both psi/phi order triangles."""

    psi, phi = sp.symbols("psi phi", positive=True)
    psi_sine, psi_cosine = half_sine(psi), half_cosine(psi)
    phi_sine, phi_cosine = half_sine(phi), half_cosine(phi)
    angle_cosine = psi_cosine * phi_cosine + psi_sine * phi_sine
    angle_sine = psi_sine * phi_cosine - psi_cosine * phi_sine
    f_aligned = A * phi_cosine + T * phi_sine - sp.Rational(3, 2)
    d_bound = -U * psi_cosine - T * psi_sine + bottom_z_lower(psi)

    summaries: list[GridSummary] = []
    for label, psi_after_phi, absolute_sign, y_extreme in (
        (
            "fg/psi>=phi",
            True,
            1,
            phi_sine - sp.Rational(1, 2),
        ),
        (
            "fg/psi<=phi",
            False,
            -1,
            sp.Rational(1, 2) - A * phi_sine - T * phi_cosine,
        ),
    ):
        width = sp.Rational(1, 2) * (
            1 + angle_cosine + absolute_sign * angle_sine
        )
        gap = sp.cancel(
            angle_cosine * f_aligned
            + angle_sine * y_extreme
            - d_bound
            - width
        )
        numerator, denominator = sp.fraction(gap)
        expected_denominator = (
            68 * psi * (1 + psi**2) * (1 + phi**2) ** 2
        )
        assert sp.expand(denominator - expected_denominator) == 0
        rows = (
            triangle_bernstein_rows(numerator, psi, phi)
            if psi_after_phi
            else triangle_bernstein_rows(numerator, phi, psi)
        )
        summaries.append(grid_summary(label, rows))
    return summaries[0], summaries[1]


def run_audit() -> CentralAuditSummary:
    common_rows = common_angle_check()
    half_angle_box = validate_half_angle_box()
    threaded_end_alignment_check()
    ff = bottom_end_alignment_grids()
    ef = ef_central_grids()
    fg = fg_central_grids()
    noncommon = (*ff, *ef, *fg)
    largest = max(
        (summary.largest_coefficient for summary in noncommon),
        key=lambda value: float(value),
    )
    assert sp.simplify(largest - LARGEST_NONCOMMON_COEFFICIENT) == 0

    return CentralAuditSummary(
        theorem_scope=THEOREM_SCOPE,
        half_angle_box=half_angle_box,
        common_coefficient_count=sum(len(row) for row in common_rows),
        ff_alignment_grid_shapes=(ff[0].shape, ff[1].shape),
        ef_grid_shapes=(ef[0].shape, ef[1].shape),
        fg_grid_shapes=(fg[0].shape, fg[1].shape),
        largest_noncommon_coefficient=largest,
    )


def main() -> None:
    summary = run_audit()
    print("Green lower-L1 central hard-branch audit: PASS")
    print(f"scope={summary.theorem_scope}")
    print(
        "half_angle_box="
        f"[{summary.half_angle_box[0]}, {summary.half_angle_box[1]}]"
    )
    print(
        f"common_coefficients={summary.common_coefficient_count} "
        f"ff={summary.ff_alignment_grid_shapes} "
        f"ef={summary.ef_grid_shapes} fg={summary.fg_grid_shapes}"
    )
    print(
        "largest_noncommon_coefficient="
        f"{sp.sstr(summary.largest_noncommon_coefficient)}"
    )


if __name__ == "__main__":
    main()
