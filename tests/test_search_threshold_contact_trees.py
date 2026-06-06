import random
import sys
from pathlib import Path

sys.path.append(str(Path(__file__).resolve().parents[1] / "scripts"))

from search_threshold_contact_trees import (
    grid_capacity_status,
    horizontal_lock_candidates,
    horizontal_lock_topology,
    random_cyclic_horizontal_lock_probe,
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
    assert grid_capacity_status(6, packing) == "grid-capacity-no-jump"
