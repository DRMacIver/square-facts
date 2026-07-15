from __future__ import annotations

import sys
from pathlib import Path

import sympy as sp


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_top_channel_tube_incompatibility as incompatibility  # noqa: E402


def test_exact_deformation_fits_the_target_width() -> None:
    delta = sp.symbols("delta", real=True)
    t, u, eta = incompatibility.deformed_parameters(delta)

    horizontal_span = 2 * sp.sqrt(2) + 2 - t + u

    assert sp.simplify(
        horizontal_span - incompatibility.ENDPOINT_SIDE - delta
    ) == 0
    assert sp.simplify(t**2 + u**2 - 1) == 0
    assert delta in eta.free_symbols


def test_top_channel_tube_audit_has_pinned_positive_margin() -> None:
    summary = incompatibility.run_audit()

    assert summary.endpoint_margin == sp.Rational(161, 10_000)
    assert summary.perturbation_cost == sp.Rational(1, 2_000)
    assert summary.final_margin == sp.Rational(39, 2_500)
    assert summary.projection_identity_count == 12
    assert summary.centre_l1_upper == sp.Rational(
        12_501_423, 245_000_000_000
    )
    assert summary.centre_l1_upper < incompatibility.ANGLE_RADIUS
    assert 2 * incompatibility.MAX_INCREMENT < summary.top_slack
    assert summary.top_slack < 4 * incompatibility.MAX_INCREMENT
