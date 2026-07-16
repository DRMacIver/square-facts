from __future__ import annotations

import subprocess
import sys
from pathlib import Path

import sympy as sp


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_defect_midpoint_cohits as midpoint  # noqa: E402


def test_uniform_exact_midpoint_audit() -> None:
    audit = midpoint.run_audit()

    assert audit.maximum_increment == sp.Rational(1, 200)
    assert audit.defect_length_upper == sp.Rational(51, 50)
    assert audit.midpoint_reserve_lower == sp.Rational(49, 100)
    assert audit.tube_count == 6
    assert audit.deleted_edges == (
        (1, 5),
        (5, 9),
        (9, 13),
        (2, 6),
        (6, 10),
        (10, 14),
    )
    assert sp.simplify(
        midpoint.DEFECT_LENGTH_UPPER**2
        - audit.defect_length_squared_at_zero
        > 0
    ) is sp.true


def test_cli_replays_without_external_state() -> None:
    result = subprocess.run(
        [sys.executable, str(ROOT / "scripts" / "s17_green_defect_midpoint_cohits.py")],
        check=True,
        capture_output=True,
        text=True,
    )
    assert result.stdout.startswith("Green defect midpoint co-hit audit: PASS\n")
    assert "delta=[0,1/200] tubes=6" in result.stdout
    assert "p6-p10" in result.stdout
