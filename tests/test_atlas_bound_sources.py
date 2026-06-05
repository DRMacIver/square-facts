import sys
from pathlib import Path

sys.path.append(str(Path(__file__).resolve().parents[1] / "scripts"))

from atlas_bound_sources import targeted_cell_cover_bound, upper_bound


def test_targeted_cell_cover_certificate() -> None:
    assert targeted_cell_cover_bound(152, 159, 100) == (5, "cell_cover:12x13")
    assert targeted_cell_cover_bound(159, 152, 100) == (5, "cell_cover:13x12")
    assert upper_bound(152, 159, 100, include_cell_cover=True) == (
        5,
        "cell_cover:12x13",
    )


def test_targeted_cell_cover_is_scale_and_cell_specific() -> None:
    assert targeted_cell_cover_bound(152, 159, 10) is None
    assert targeted_cell_cover_bound(152, 158, 100) is None
