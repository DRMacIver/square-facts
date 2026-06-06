import random
import sys
from pathlib import Path

sys.path.append(str(Path(__file__).resolve().parents[1] / "scripts"))

from threshold_squeeze_lp import (
    Packing,
    Square,
    contact_choice_lists,
    potential_cycle_result,
)

from search_threshold_contact_trees import (
    contact_cycle_core_size,
    grid_capacity_status,
    horizontal_lock_candidates,
    horizontal_lock_topology,
    jump_wall_candidates,
    potential_choice_profile,
    potential_graph_shape,
    random_branching_horizontal_lock_probe,
    random_cyclic_horizontal_lock_probe,
    random_mixed_horizontal_lock_probe,
    random_nonlocked_cycle_probe,
    support_linear_lock_result,
)


def test_cyclic_horizontal_lock_probe_has_spanning_lock_cycle() -> None:
    packing = random_cyclic_horizontal_lock_probe(
        6,
        random.Random(20260622),
        vertical_step=0.6,
        tangential_limit=0.05,
        validity_tolerance=1e-7,
        attachment_attempts=100,
    )

    assert packing is not None
    candidates = horizontal_lock_candidates(
        packing, contact_tolerance=1e-7, max_axis_choices=1000
    )
    assert len(candidates) == 1
    assert horizontal_lock_topology(packing, contact_tolerance=1e-7).status == (
        "spanning-lock-cyclic"
    )
    assert support_linear_lock_result(packing, contact_tolerance=1e-7).status == (
        "nonisolated"
    )
    assert grid_capacity_status(6, packing) == "grid-capacity-no-jump"


def test_axis_parallel_lock_row_is_support_linear_obstruction() -> None:
    packing = Packing(
        2.0,
        0.0,
        (
            Square(0.0, 0.0, 0.0),
            Square(1.0, 0.0, 0.0),
            Square(2.0, 0.0, 0.0),
        ),
    )

    result = support_linear_lock_result(packing, contact_tolerance=1e-7)
    assert result.status == "obstruction"
    assert result.certificate_bound_pairing is not None
    assert result.certificate_bound_pairing < -0.5
    assert result.certificate_balance_residual is not None
    assert result.certificate_balance_residual < 1e-7
    assert any(label.startswith("contract ") for label, _ in result.certificate_terms)


def test_branching_horizontal_lock_probe_has_spanning_lock_tree() -> None:
    packing = random_branching_horizontal_lock_probe(
        4,
        random.Random(20260632),
        tangential_limit=0.05,
        validity_tolerance=1e-7,
        attachment_attempts=100,
    )

    assert packing is not None
    candidates = horizontal_lock_candidates(
        packing, contact_tolerance=1e-7, max_axis_choices=1000
    )
    assert len(candidates) == 1
    assert horizontal_lock_topology(packing, contact_tolerance=1e-7).status == (
        "spanning-lock-branching-tree"
    )
    assert support_linear_lock_result(packing, contact_tolerance=1e-7).status == (
        "obstruction"
    )
    assert grid_capacity_status(4, packing) == "grid-capacity-no-jump"


def test_nonlocked_cycle_probe_has_potential_squeezable_support_views() -> None:
    packing = random_nonlocked_cycle_probe(
        3,
        3,
        random.Random(17),
        tangential_limit=0.05,
        validity_tolerance=1e-7,
        contact_tolerance=1e-7,
        cycle_attempts=200,
        attachment_attempts=100,
    )

    assert packing is not None
    assert len(contact_choice_lists(packing, contact_tolerance=1e-7)) == 3
    assert (
        horizontal_lock_topology(
            packing, contact_tolerance=1e-7
        ).locked_contacts
        == 0
    )
    candidates = jump_wall_candidates(
        packing, contact_tolerance=1e-7, max_axis_choices=1000
    )
    assert candidates
    potential_results = {
        potential_cycle_result(
            candidate.packing,
            contact_tolerance=1e-7,
            max_axis_choices=1000,
        )
        for candidate in candidates
    }
    assert {result.status for result in potential_results} == {"squeezable"}
    assert {result.locked_contacts for result in potential_results} == {0}
    assert {
        potential_graph_shape(candidate.packing, 1e-7, 1000).status
        for candidate in candidates
    } == {"acyclic-squeeze"}
    assert {
        potential_choice_profile(candidate.packing, 1e-7, 1000).status
        for candidate in candidates
    } == {"some-acyclic-squeeze"}


def test_nonlocked_four_cycle_probe_has_potential_squeezable_support_views() -> None:
    packing = random_nonlocked_cycle_probe(
        4,
        4,
        random.Random(2157),
        tangential_limit=0.05,
        validity_tolerance=1e-7,
        contact_tolerance=1e-7,
        cycle_attempts=200,
        attachment_attempts=100,
    )

    assert packing is not None
    assert len(contact_choice_lists(packing, contact_tolerance=1e-7)) == 4
    assert contact_cycle_core_size(packing, contact_tolerance=1e-7) == 4
    assert (
        horizontal_lock_topology(
            packing, contact_tolerance=1e-7
        ).locked_contacts
        == 0
    )
    candidates = jump_wall_candidates(
        packing, contact_tolerance=1e-7, max_axis_choices=1000
    )
    assert candidates
    potential_results = {
        potential_cycle_result(
            candidate.packing,
            contact_tolerance=1e-7,
            max_axis_choices=1000,
        )
        for candidate in candidates
    }
    assert {result.status for result in potential_results} == {"squeezable"}
    assert {result.locked_contacts for result in potential_results} == {0}
    assert {
        potential_graph_shape(candidate.packing, 1e-7, 1000).status
        for candidate in candidates
    } == {"acyclic-squeeze"}
    assert {
        potential_choice_profile(candidate.packing, 1e-7, 1000).status
        for candidate in candidates
    } == {"some-acyclic-squeeze"}


def test_mixed_horizontal_lock_probe_is_support_linearly_squeezable() -> None:
    packing = random_mixed_horizontal_lock_probe(
        7,
        random.Random(20260616),
        row_length=5,
        row_max=5,
        tilt_min=0.15,
        tilt_max=0.75,
        vertical_jitter=0.03,
        tangential_limit=0.05,
        validity_tolerance=1e-7,
        attachment_attempts=100,
    )

    assert packing is not None
    assert horizontal_lock_topology(packing, contact_tolerance=1e-7).status == (
        "spanning-lock-mixed-path"
    )
    assert support_linear_lock_result(packing, contact_tolerance=1e-7).status == (
        "squeezable"
    )
