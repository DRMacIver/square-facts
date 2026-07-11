import json
import sys
from pathlib import Path

import pytest

sys.path.append(str(Path(__file__).resolve().parents[1] / "scripts"))

from exact_bernstein import SparsePolynomial, bernstein_on_box, unit_box_bernstein
from verify_four_center_stationary import (
    DEFAULT_CERTIFICATE,
    DyadicAxis,
    bernstein_on_dyadic_leaf,
    parse_leaves,
    verify_partition,
)


def test_dyadic_replay_matches_direct_exact_box_expansion() -> None:
    z = SparsePolynomial.variable(2, 0)
    u = SparsePolynomial.variable(2, 1)
    polynomial = (z - u) ** 2 + z * u
    axes = (DyadicAxis(3, 3), DyadicAxis(1, 2))

    replayed = bernstein_on_dyadic_leaf(unit_box_bernstein(polynomial), axes)
    direct = bernstein_on_box(
        polynomial,
        (axes[0].interval, axes[1].interval),
    )

    assert replayed == direct


def test_stationary_manifest_rejects_missing_and_overlapping_coverage() -> None:
    payload = json.loads(DEFAULT_CERTIFICATE.read_text(encoding="utf-8"))
    leaves = parse_leaves(payload)

    verify_partition(leaves)
    with pytest.raises(AssertionError, match="do not cover"):
        verify_partition(leaves[:-1])
    with pytest.raises(AssertionError, match="overlap"):
        verify_partition(leaves + (leaves[0],))
