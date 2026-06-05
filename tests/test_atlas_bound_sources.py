import sys
from pathlib import Path

sys.path.append(str(Path(__file__).resolve().parents[1] / "scripts"))

from atlas_bound_sources import (
    LAYERED_ROW_CONSTRUCTIONS,
    TARGETED_CELL_COVER_CERTIFICATES,
    LayeredRowConstruction,
    layered_row_threshold,
    targeted_cell_cover_bound,
    upper_bound,
)


def test_one_three_two_d25_layered_row_threshold() -> None:
    construction = next(
        construction
        for construction in LAYERED_ROW_CONSTRUCTIONS
        if construction.source == "layered_rows:1-3-2:D25:den20"
    )
    assert construction == LayeredRowConstruction(
        "layered_rows:1-3-2:D25:den20",
        (1, 3, 2),
        (4, 3),
        20,
        (0, -26, -13),
    )
    assert layered_row_threshold(construction, 100) == (6, 172, 181)


def test_one_three_one_d1465_layered_row_threshold() -> None:
    construction = next(
        construction
        for construction in LAYERED_ROW_CONSTRUCTIONS
        if construction.source == "layered_rows:1-3-1:D1465:den23"
    )
    assert construction == LayeredRowConstruction(
        "layered_rows:1-3-1:D1465:den23",
        (1, 3, 1),
        (21, 32),
        23,
        (0, -11, 24),
    )
    assert layered_row_threshold(construction, 100) == (5, 110, 197)


def test_one_three_one_d250_layered_row_threshold() -> None:
    construction = next(
        construction
        for construction in LAYERED_ROW_CONSTRUCTIONS
        if construction.source == "layered_rows:1-3-1:D250:den9"
    )
    assert construction == LayeredRowConstruction(
        "layered_rows:1-3-1:D250:den9",
        (1, 3, 1),
        (9, 13),
        9,
        (0, -5, 8),
    )
    assert layered_row_threshold(construction, 100) == (5, 114, 187)


def test_one_three_one_strip_layered_row_thresholds() -> None:
    expected = {
        "layered_rows:1-3-1:D18097:den76": (
            LayeredRowConstruction(
                "layered_rows:1-3-1:D18097:den76",
                (1, 3, 1),
                (76, 111),
                76,
                (0, -41, 70),
            ),
            (5, 113, 189),
        ),
        "layered_rows:1-3-1:D1994:den25": (
            LayeredRowConstruction(
                "layered_rows:1-3-1:D1994:den25",
                (1, 3, 1),
                (25, 37),
                25,
                (0, -13, 24),
            ),
            (5, 112, 192),
        ),
        "layered_rows:1-3-1:D13:den2": (
            LayeredRowConstruction(
                "layered_rows:1-3-1:D13:den2",
                (1, 3, 1),
                (2, 3),
                2,
                (0, -1, 2),
            ),
            (5, 111, 195),
        ),
        "layered_rows:1-3-1:D5245:den42": (
            LayeredRowConstruction(
                "layered_rows:1-3-1:D5245:den42",
                (1, 3, 1),
                (42, 59),
                42,
                (0, -25, 34),
            ),
            (5, 116, 182),
        ),
        "layered_rows:1-3-1:D949:den18": (
            LayeredRowConstruction(
                "layered_rows:1-3-1:D949:den18",
                (1, 3, 1),
                (18, 25),
                18,
                (0, -11, 14),
            ),
            (5, 117, 180),
        ),
        "layered_rows:1-3-1:D41:den4": (
            LayeredRowConstruction(
                "layered_rows:1-3-1:D41:den4",
                (1, 3, 1),
                (4, 5),
                4,
                (0, -3, 2),
            ),
            (5, 125, 164),
        ),
    }
    constructions = {
        construction.source: construction for construction in LAYERED_ROW_CONSTRUCTIONS
    }

    for source, (construction, threshold) in expected.items():
        assert constructions[source] == construction
        assert layered_row_threshold(construction, 100) == threshold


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
