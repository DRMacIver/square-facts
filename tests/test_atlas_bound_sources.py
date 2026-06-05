import sys
from pathlib import Path

sys.path.append(str(Path(__file__).resolve().parents[1] / "scripts"))

from atlas_bound_sources import (
    TARGETED_CELL_COVER_CERTIFICATES,
    targeted_cell_cover_bound,
    upper_bound,
)


def test_targeted_cell_cover_certificates() -> None:
    for a_index, b_index, columns, rows, upper in TARGETED_CELL_COVER_CERTIFICATES:
        assert targeted_cell_cover_bound(a_index, b_index, 100) == (
            upper,
            f"cell_cover:{columns}x{rows}",
        )
        assert targeted_cell_cover_bound(b_index, a_index, 100) == (
            upper,
            f"cell_cover:{rows}x{columns}",
        )


def test_targeted_cell_cover_updates_upper_bound() -> None:
    assert upper_bound(118, 196, 100, include_cell_cover=True) == (
        5,
        "cell_cover:6x22",
    )


def test_targeted_cell_cover_is_scale_and_cell_specific() -> None:
    assert targeted_cell_cover_bound(152, 159, 10) is None
    assert targeted_cell_cover_bound(152, 158, 100) is None
