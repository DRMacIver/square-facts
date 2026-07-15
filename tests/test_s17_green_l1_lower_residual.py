import builtins
import functools
import sys
from fractions import Fraction
from pathlib import Path

import pytest


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_l1_lower_residual as residual  # noqa: E402


@functools.lru_cache(maxsize=1)
def replayed() -> residual.ResidualReplaySummary:
    return residual.replay_certificate()


def test_exact_64_to_32_ledger_accounts_for_overlaps_before_subtraction() -> None:
    ledger = residual.coverage_ledger()

    assert ledger.structural_count == 64
    assert ledger.elimination_counts == (
        ("owner-f+/g+", 16),
        ("p1=3,m+", 4),
        ("hard-global", 6),
        ("escape-A-f-", 4),
        ("escape-A-g--hard", 2),
        ("aligned-p1=0-f-", 4),
    )
    assert ledger.aligned_hard_overlap == 2
    assert ledger.aligned_escape_a_f_overlap == 2
    assert ledger.eliminated_union_count == 32
    assert ledger.residual_count == 32


def test_eleven_relaxations_partition_all_32_residual_branches() -> None:
    ledger = residual.coverage_ledger()

    assert len(residual.RELAXATIONS) == 11
    assert ledger.group_multiplicities == (
        ("e-p1=0-m-", 4),
        ("e-p1=0-m+", 4),
        ("e-p1=0-g-", 4),
        ("e-p1=0-h-", 4),
        ("e-p1=0-h+", 4),
        ("e-p1=3-m-", 2),
        ("e-p1=3-h-", 2),
        ("e-p1=3-h+", 2),
        ("f-p1=3-m-", 2),
        ("f-p1=3-h-", 2),
        ("f-p1=3-h+", 2),
    )
    assert sum(count for _, count in ledger.group_multiplicities) == 32


def test_relaxed_rows_really_drop_the_claimed_exact_constraints() -> None:
    p1_zero = residual.RELAXATIONS[0]
    p1_three = residual.RELAXATIONS[5]
    zero_names = tuple(row.name for row in residual.interval_rows(
        residual.root_box(p1_zero), p1_zero
    ))
    three_names = tuple(row.name for row in residual.interval_rows(
        residual.root_box(p1_three), p1_three
    ))

    assert zero_names == ("F-A:e", "A-D:m:-1", "D-bottom", "A-p1:0")
    assert three_names == (
        "F-A:e",
        "A-D:m:-1",
        "D-bottom",
        "A-p1:3",
        "A-p6:2",
    )
    assert all("D-neighbour" not in name for name in zero_names + three_names)


def test_owner_sign_domains_use_verified_outward_exact_thresholds() -> None:
    audit = residual.validate_owner_domains()

    assert audit.exact_threshold_lower_sign == -1
    assert audit.exact_threshold_upper_sign == 1
    assert audit.unit_identity
    assert audit.equality_projection.sign() == 0
    assert len(audit.root_domains) == 11


def test_elementary_owner_and_aligned_lemma_constants_are_exact() -> None:
    audit = residual.validate_elementary_lemmas()

    assert audit.u_positive and audit.t_positive
    assert audit.a_plus_u == 1
    assert audit.p1_minus_q == (
        residual.pruning.QuadraticCoefficient(Fraction(1), Fraction()),
        residual.pruning.QuadraticCoefficient(Fraction(), Fraction()),
    )
    assert audit.p1_minus_q_f_projection == 1
    assert audit.owner_positive_axes_excluded == ("f+", "g+")
    assert audit.aligned_lemmas == (
        "p1=3,m+ gives 1<sin(phi)",
        "p1=0,f- gives 1<cos(phi)",
    )


def test_closed_bisection_covers_parent_and_changes_only_one_coordinate() -> None:
    parent = residual.root_box(residual.RELAXATIONS[0])
    for coordinate in range(3):
        left, right = parent.split_on(coordinate)
        residual._validate_closed_split(parent, coordinate, left, right)


def test_tampered_split_and_stored_summary_are_rejected() -> None:
    relaxation = residual.RELAXATIONS[1]
    with pytest.raises(ValueError, match="invalid split coordinate"):
        residual.replay_node(
            {"t": "s", "c": 3, "l": {"t": "e"}, "r": {"t": "e"}},
            residual.root_box(relaxation),
            relaxation,
            residual.TreeCounts(),
        )

    counts = residual.TreeCounts(visited=1, leaves=1)
    with pytest.raises(ValueError, match="tree summary mismatch"):
        residual._validate_structural_record(
            {"visited": 2, "leaves": 1, "empty": 0, "depth": 0},
            counts,
        )


def test_false_empty_and_insufficient_dual_leaves_are_rejected() -> None:
    relaxation = residual.RELAXATIONS[1]
    root = residual.root_box(relaxation)
    with pytest.raises(ValueError, match="nonempty threaded chart"):
        residual.replay_node(
            {"t": "e"}, root, relaxation, residual.TreeCounts()
        )
    with pytest.raises(ValueError, match="does not prove negativity"):
        residual.replay_node(
            {"t": "d", "w": [[0, 1, 1]]},
            root,
            relaxation,
            residual.TreeCounts(),
        )


@pytest.mark.parametrize(
    "records",
    (
        [[0, 1, 3]],
        [[0, -1, 2]],
        [[0, 1, 2], [0, 1, 4]],
        [[4, 1, 2]],
        [[0, 2, 4]],
    ),
)
def test_weight_parser_rejects_nondyadic_or_noncanonical_records(records) -> None:
    with pytest.raises(ValueError):
        residual.replay_weights(records, 4)


def test_full_certificate_replays_without_importing_scipy(monkeypatch) -> None:
    original_import = builtins.__import__

    def guarded_import(name, *args, **kwargs):
        if name == "scipy" or name.startswith("scipy."):
            raise AssertionError("normal certificate replay imported SciPy")
        return original_import(name, *args, **kwargs)

    monkeypatch.setattr(builtins, "__import__", guarded_import)
    summary = replayed()

    assert summary.theorem_scope == residual.THEOREM_SCOPE
    assert summary.coverage.residual_count == 32
    assert len(summary.relaxations) == 11
    assert sum(item.exact_multiplicity for item in summary.relaxations) == 32
    assert all(item.visited == 2 * item.leaves - 1 for item in summary.relaxations)
    assert all(item.worst_upper < 0.0 for item in summary.relaxations)
    assert summary.certificate_bytes == residual.EXPECTED_CERTIFICATE_BYTES
    assert summary.certificate_sha256 == residual.EXPECTED_CERTIFICATE_SHA256
    observed = tuple(
        (
            item.name,
            item.visited,
            item.leaves,
            item.empty,
            item.maximum_depth,
            item.worst_upper.hex(),
        )
        for item in summary.relaxations
    )
    assert observed == residual.EXPECTED_TREE_SUMMARIES
    assert sum(item.visited for item in summary.relaxations) == 178_365
    assert sum(item.leaves for item in summary.relaxations) == 89_188


def test_dual_replay_keeps_nonzero_variable_residual_support() -> None:
    relaxation = residual.RELAXATIONS[1]
    box = residual.root_box(relaxation)
    # This exact one-row multiplier leaves translation coefficients; the
    # outward support calculation, rather than stationarity, proves the root.
    bound = residual.dual_upper_bound(
        box,
        relaxation,
        (Fraction(0), Fraction(0), Fraction(0), Fraction(1)),
    )

    assert bound.sigma == 1
    assert bound.upper < 0.0
