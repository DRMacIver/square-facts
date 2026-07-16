from __future__ import annotations

import sys
from fractions import Fraction
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_deformed_target as target  # noqa: E402
import s17_green_t13_loss as enclosure  # noqa: E402


def test_legacy_global_channel_enclosure_tracks_the_shared_target() -> None:
    assert target.TARGET_INCREMENT == Fraction(712_759_441, 500_000_000_000)
    assert target.CHANNEL_RADIUS == Fraction(19, 100)
    assert enclosure.DELTA_EXACT == target.TARGET_INCREMENT
    assert enclosure.exact_float(enclosure.ETA.lo) > 0
    assert enclosure.exact_float(enclosure.ETA.hi) < 4 * enclosure.DELTA_EXACT
    assert enclosure.exact_float(enclosure.R_Q) ** 2 > (
        6 + 4 * enclosure.exact_float(enclosure.SQRT2.hi)
    ) * enclosure.exact_float(enclosure.ETA.hi)


def test_legacy_box_still_builds_every_closed_branch_relaxation() -> None:
    for axis in enclosure.AXES:
        rows = enclosure.build_rows(
            enclosure.Interval(-0.25, 0.25),
            "e+",
            "f-",
            axis,
            -1,
        )
        assert len(rows) == enclosure.ROW_COUNT == 11


def test_production_t13_proof_is_the_correlated_checker() -> None:
    makefile = (ROOT / "Makefile").read_text(encoding="utf-8")
    target_block = makefile.split("verify-s17-green-t13-loss:", 1)[1].split(
        "\n\n", 1
    )[0]
    assert "s17_green_t13_loss_correlated.py" in target_block
    assert "s17-green-t13-loss-correlated.cert.json" in target_block
