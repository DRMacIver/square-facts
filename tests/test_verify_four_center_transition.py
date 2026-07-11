import json
import sys
from fractions import Fraction
from pathlib import Path

import pytest
import sympy as sp

sys.path.append(str(Path(__file__).resolve().parents[1] / "scripts"))

from exact_bernstein import SparsePolynomial, unit_box_bernstein

from verify_four_center_transition import (
    _canonical_residual_case,
    _chain_reversal_case,
    _horizontal_reflection_case,
    ResidualCertificateSummary,
    analytic_repair_certificates,
    finite_axis_lower_bound,
    iter_mixed_residual_cases,
    iter_nontouching_same_axis_representatives,
    residual_sparse_polynomial,
    scalar_crossover_certificate,
    sparse_bernstein_coefficients,
    verify_residual_family_manifest,
)
from verify_four_center_same_axis import EXPECTED_FULL_AGGREGATE


REPOSITORY_ROOT = Path(__file__).resolve().parents[1]


def test_scalar_crossover_has_exact_rational_isolating_interval() -> None:
    summary = scalar_crossover_certificate()

    assert summary.roots_in_transition_interval == 1
    assert summary.isolating_interval == (
        Fraction(8563, 10_000),
        Fraction(8564, 10_000),
    )


def test_repaired_historical_identities_are_exact() -> None:
    summary = analytic_repair_certificates()

    assert summary.half_width_integer_margin == 3_269_783
    assert summary.wide_coefficient_identity_count == 5


def test_fast_sparse_conversion_matches_independent_exact_kernel() -> None:
    polynomial = SparsePolynomial(
        3,
        {
            (0, 0, 0): Fraction(2, 3),
            (3, 1, 0): Fraction(-5, 7),
            (1, 2, 2): Fraction(11, 13),
            (2, 0, 1): Fraction(17, 19),
        },
    )
    degrees = (4, 3, 3)

    assert tuple(sparse_bernstein_coefficients(polynomial, degrees)) == (
        unit_box_bernstein(polynomial, degrees).coefficients
    )


def test_residual_manifest_pins_complete_canonical_shard() -> None:
    summary = ResidualCertificateSummary(
        shard_index=3,
        shard_count=4,
        case_count=240,
        coefficient_count=21_210_840,
        zero_count=8_103_144,
        minimum=Fraction(0),
        digest="6b4c0db9ae12f684a60bd9a74b1bb2064802753787667ec0a95c95a0b7a99c77",
    )

    verify_residual_family_manifest(
        "same-axis-nontouching", summary, max_cases=None
    )
    with pytest.raises(AssertionError, match="shard 3 changed"):
        verify_residual_family_manifest(
            "same-axis-nontouching",
            ResidualCertificateSummary(
                shard_index=summary.shard_index,
                shard_count=summary.shard_count,
                case_count=summary.case_count,
                coefficient_count=summary.coefficient_count,
                zero_count=summary.zero_count,
                minimum=summary.minimum,
                digest="0" * 64,
            ),
            max_cases=None,
        )


def test_transition_manifest_companions_match_their_pinned_sources() -> None:
    certificate_directory = (
        REPOSITORY_ROOT
        / "continuity-work"
        / "certificates"
        / "four-center-transition"
    )
    with (certificate_directory / "transition-bernstein-manifest.json").open(
        encoding="utf-8"
    ) as handle:
        transition = json.load(handle)
    companions = transition["companion_certificates"]

    same_axis = companions["same-axis-touching"]
    assert same_axis == {
        "verifier": "scripts/verify_four_center_same_axis.py",
        "case_count": EXPECTED_FULL_AGGREGATE.case_count,
        "reflected_dual_case_count": EXPECTED_FULL_AGGREGATE.case_count,
        "coefficient_count": EXPECTED_FULL_AGGREGATE.coefficient_count,
        "zero_count": EXPECTED_FULL_AGGREGATE.zero_count,
        "minimum": str(EXPECTED_FULL_AGGREGATE.minimum),
        "maximum": str(EXPECTED_FULL_AGGREGATE.maximum),
        "sha256": EXPECTED_FULL_AGGREGATE.digest,
    }

    stationary_path = certificate_directory / "stationary-critical-boxes.json"
    with stationary_path.open(encoding="utf-8") as handle:
        stationary_source = json.load(handle)
    partition = stationary_source["partition"]
    polynomial_degrees = {
        name: metadata["degrees"]
        for name, metadata in stationary_source["polynomials"].items()
    }
    coefficient_count = sum(
        (polynomial_degrees[leaf["polynomial"]][0] + 1)
        * (polynomial_degrees[leaf["polynomial"]][1] + 1)
        for leaf in stationary_source["leaves"]
    )
    assert companions["stationary-critical"] == {
        "verifier": "scripts/verify_four_center_stationary.py",
        "manifest": (
            "continuity-work/certificates/four-center-transition/"
            "stationary-critical-boxes.json"
        ),
        "leaf_count": partition["leaf_count"],
        "coefficient_count": coefficient_count,
        "replay_sha256": partition["replay_sha256"],
    }


def test_residual_manifest_contains_every_canonical_shard() -> None:
    manifest_path = (
        REPOSITORY_ROOT
        / "continuity-work"
        / "certificates"
        / "four-center-transition"
        / "transition-bernstein-manifest.json"
    )
    with manifest_path.open(encoding="utf-8") as handle:
        families = json.load(handle)["residual_families"]

    for metadata in families.values():
        shards = metadata["shards"]
        assert [shard["shard_index"] for shard in shards] == list(
            range(metadata["shard_count"])
        )
        assert sum(shard["case_count"] for shard in shards) == metadata[
            "symmetry_representative_count"
        ]
        assert sum(shard["coefficient_count"] for shard in shards) == metadata[
            "aggregate_coefficient_count"
        ]
        assert sum(shard["zero_count"] for shard in shards) == metadata[
            "aggregate_zero_count"
        ]
        assert all(shard["minimum"] == "0" for shard in shards)


def test_sparse_residual_matches_direct_rational_geometry() -> None:
    cases = (
        (("LA", "LP", "RA"), (0, 1, 1, 0), (2, 0, 3, 1)),
        (("RA", "RA", "LA"), (1, 0, 0, 1), (3, 1, 0, 2)),
    )
    for branches, vertex, order in cases:
        point = (
            sp.Rational(4, 5),
            sp.Rational(2, 3),
            sp.Rational(3, 5),
            sp.Rational(4, 7),
            sp.Rational(5, 8),
        )
        width, r0, r1, r2, r3 = point
        ordered_values = (
            r0 * r1 * r2 * r3,
            r1 * r2 * r3,
            r2 * r3,
            r3,
        )
        half_angles = [sp.S.Zero] * 4
        for position, square in enumerate(order):
            half_angles[square] = ordered_values[position]
        lower_bound = finite_axis_lower_bound(
            branches, vertex, half_angles, width, order
        )
        direct_residual = sp.factor(4 * lower_bound**2 - (36 - width**2))
        sparse_residual = residual_sparse_polynomial(
            branches, vertex, order
        ).evaluate(tuple(str(value) for value in point))

        # Clearing the three positive branch denominators multiplies the
        # geometric residual by their positive square.  Thus the independently
        # assembled sparse polynomial must have the same exact sign.
        ratio = sp.factor(sp.Rational(sparse_residual) / direct_residual)
        assert ratio > 0


def test_sparse_residual_is_exact_cleared_geometric_polynomial() -> None:
    width, r0, r1, r2, r3 = sp.symbols("lambda r0 r1 r2 r3")
    variables = (width, r0, r1, r2, r3)
    ordered_values = (
        r0 * r1 * r2 * r3,
        r1 * r2 * r3,
        r2 * r3,
        r3,
    )
    case = (("LA", "LA", "LP"), (0, 0, 0, 1), (0, 1, 2, 3))

    lower_bound = finite_axis_lower_bound(
        case[0], case[1], ordered_values, width, case[2]
    )
    numerator, denominator = sp.fraction(lower_bound)
    direct = 4 * numerator**2 - (36 - width**2) * denominator**2
    # The sparse generator retains the positive interior factor cancelled by
    # SymPy when it simplifies G.  Its square is exactly the expected effect of
    # clearing the uncancelled common denominator.
    expected = sp.Poly(
        64 * r1**2 * r2**2 * r3**2 * direct,
        *variables,
        domain=sp.QQ,
    )
    sparse = residual_sparse_polynomial(*case)
    observed = sp.Poly.from_dict(
        {
            exponent: sp.Rational(coefficient.numerator, coefficient.denominator)
            for exponent, coefficient in sparse.terms
        },
        variables,
        domain=sp.QQ,
    )

    assert observed == expected


def test_residual_symmetry_generators_preserve_exact_geometry() -> None:
    case = (("LA", "RP", "LP"), (0, 1, 1, 0), (2, 0, 3, 1))
    horizontal = _horizontal_reflection_case(case)
    reversal = _chain_reversal_case(case)

    assert _horizontal_reflection_case(horizontal) == case
    assert _chain_reversal_case(reversal) == case
    assert _horizontal_reflection_case(reversal) == _chain_reversal_case(
        horizontal
    )

    ordered_values = (
        sp.Rational(1, 7),
        sp.Rational(1, 4),
        sp.Rational(2, 5),
        sp.Rational(3, 4),
    )
    half_angles = [sp.S.Zero] * 4
    for position, square in enumerate(case[2]):
        half_angles[square] = ordered_values[position]
    width = sp.Rational(4, 5)
    original = finite_axis_lower_bound(
        case[0], case[1], half_angles, width, case[2]
    )

    complemented = tuple((1 - value) / (1 + value) for value in half_angles)
    reflected_value = finite_axis_lower_bound(
        horizontal[0], horizontal[1], complemented, width, horizontal[2]
    )
    reversed_value = finite_axis_lower_bound(
        reversal[0], reversal[1], tuple(reversed(half_angles)), width, reversal[2]
    )

    assert sp.cancel(original - reflected_value) == 0
    assert sp.cancel(original - reversed_value) == 0


def test_residual_case_split_is_complete_and_has_expected_orbits() -> None:
    mixed = tuple(iter_mixed_residual_cases())
    mixed_representatives = tuple(
        case for case in mixed if case == _canonical_residual_case(case)
    )
    same_axis_representatives = tuple(
        iter_nontouching_same_axis_representatives()
    )

    assert len(mixed) == 15_744
    assert len(set(mixed)) == 15_744
    assert len(mixed_representatives) == 3_936
    assert len(same_axis_representatives) == 960

    # There are 64 branch words, 14 nonconstant side vertices, and 24 strict
    # angle orders.  The split consists of all mixed-axis cases, all same-axis
    # cases, and the two sharp alternating families handled analytically.
    all_nonconstant = 4**3 * 14 * 24
    same_axis = 2 * 8 * 14 * 24
    sharp_alternating = 2 * 8 * 24
    assert len(mixed) + same_axis + sharp_alternating == all_nonconstant

    # The non-touching same-axis part has 960 four-element symmetry orbits.
    # The omitted 1,536 cases are precisely the all-A 0-to-1 touching family
    # and its all-P reflected dual, checked by the unsquared verifier.
    assert 4 * len(same_axis_representatives) + 2 * 8 * 4 * 24 == same_axis


def test_same_axis_touching_squared_residual_has_curved_zero_obstruction() -> None:
    polynomial = residual_sparse_polynomial(
        ("LA", "LA", "LA"), (0, 0, 0, 1), (0, 1, 2, 3)
    )
    # A raw minimal-degree tensor certificate is impossible here: on the
    # all-equal-angle face the residual is a nonconstant square with an
    # interior zero arc.  This concrete negative coefficient guards the
    # reason that the touching family uses a separate unsquared certificate.
    from verify_four_center_transition import sparse_bernstein_coefficients

    coefficients = sparse_bernstein_coefficients(polynomial)
    assert min(coefficients) < 0
    assert sum(coefficient < 0 for coefficient in coefficients) == 4
