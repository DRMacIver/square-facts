from __future__ import annotations

import json
import math
import sys
from fractions import Fraction
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_top_channel_tube_direct as direct  # noqa: E402


def numeric_scaffold(delta: float) -> tuple[float, float, float]:
    root_two = math.sqrt(2.0)
    t0 = (12.0 + 2.0 * root_two) / 17.0
    u0 = (8.0 * root_two - 3.0) / 17.0
    w = u0 - t0 + delta
    total = math.sqrt(2.0 - w * w)
    u = (total + w) / 2.0
    t = (total - w) / 2.0
    side = (40.0 * root_two + 19.0) / 17.0
    eta = side + delta - (2.0 * root_two - 1.0 + 3.0 * t)
    return t, u, eta


def numeric_direct_bounds(delta: float, r: float, a: float) -> dict[str, float]:
    """Enumerate the channel triangle and tube rectangle independently."""

    root_two = math.sqrt(2.0)
    t, u, eta = numeric_scaffold(delta)
    p = math.sqrt(2.0 - r * r)
    C, S = (p + r) / 2.0, (p - r) / 2.0
    kappa = (1.0 - r * r) / 2.0
    angular_cost = r * r * (0.5 - 1.0 / (root_two + p))
    remaining = eta - angular_cost
    assert remaining >= 0.0

    q = math.sqrt(2.0 - a * a)
    c, s = (q + a) / 2.0, (q - a) / 2.0
    B = (1.0 - u) * c + t * s
    assert B >= 1.0

    chi = c * C + s * S
    sigma = s * C - c * S
    halfwidth = (abs(chi) + abs(sigma)) / 2.0
    d0 = root_two - 0.5 + angular_cost - p / 2.0
    qx0 = 0.5 - r * (2.0 * d0 * p - 1.0) / (4.0 * kappa)

    Ulo, Uhi = 0.5, B - 0.5
    Vlo, Vhi = 0.5 - s, u * s + t * c - 0.5
    tube_centres = {
        "E": (Ulo, Uhi),
        "N": (Vlo, Vhi),
        "F": tuple(
            chi * U - sigma * V
            for U in (Ulo, Uhi)
            for V in (Vlo, Vhi)
        ),
        "M": tuple(
            sigma * U + chi * V
            for U in (Ulo, Uhi)
            for V in (Vlo, Vhi)
        ),
    }

    # The channel parameter domain is the triangle with these three vertices.
    channel_vertices = (
        (0.0, 0.0),
        (remaining, -remaining / kappa),
        (remaining, remaining / kappa),
    )
    lower = {name: math.inf for name in direct.AXIS_NAMES}
    for y, zeta in channel_vertices:
        d = d0 + y
        qx = qx0 - r * p * y / (2.0 * kappa) + zeta / 2.0
        channel_centres = {
            "E": c * qx - s * d,
            "N": -s * qx - c * d,
            "F": C * qx - S * d,
            "M": -S * qx - C * d,
        }
        for axis in ("E", "N", "F", "M"):
            for tube_centre in tube_centres[axis]:
                difference = tube_centre - channel_centres[axis]
                lower[f"{axis}+"] = min(
                    lower[f"{axis}+"], difference + 0.5 + halfwidth
                )
                lower[f"{axis}-"] = min(
                    lower[f"{axis}-"], -difference + 0.5 + halfwidth
                )
    return lower


def test_exact_reduction_and_rational_root_domain() -> None:
    identities = direct.validate_exact_identities()
    domain = direct.validate_domain()

    assert direct.DELTA_EXACT == Fraction(1, 200)
    assert direct.CHANNEL_R_CAP_EXACT == Fraction(7, 20)
    assert direct.TARGET_MARGIN_EXACT == Fraction(1, 50)
    assert identities["channel_depth"] == "d=d0+y with y=eta-A-tau"
    assert identities["relative_frame"].endswith("e.m=sigma,n.m=chi")
    assert (
        identities["label_isometry"]
        == "T13/R2 and T12/L2 both map to O,H,A,B"
    )
    assert domain["delta_interval"] == ["0", "1/200"]
    assert domain["channel_r_interval"] == ["-7/20", "7/20"]
    assert domain["tube_a_interval"] == ["-1", "0"]
    assert domain["channel_angle_cap_reserve_lower"] > 0.0012
    assert domain["kappa_lower"] > 0.438


def test_point_boxes_outwardly_enclose_the_exact_eight_minima() -> None:
    samples = (
        (0.005, 0.0, -0.2),
        (0.005, 0.2, -0.2),
        (0.005, -0.25, -0.2),
        (0.002, 0.1, -0.2),
        (0.001, -0.1, -0.2),
    )
    for delta, r, a in samples:
        box = direct.Box(
            direct.Interval.point(delta),
            direct.Interval.point(r),
            direct.Interval.point(a),
        )
        interval_result = direct.evaluate_box(box)
        exact_result = numeric_direct_bounds(delta, r, a)

        assert interval_result.prune_reason is None
        assert tuple(interval_result.lower_bounds) == direct.AXIS_NAMES
        for name in direct.AXIS_NAMES:
            lower = interval_result.lower_bounds[name]
            exact = exact_result[name]
            assert lower <= exact
            assert exact - lower < 2.0e-13


def test_only_closed_chart_infeasibility_is_pruned() -> None:
    channel_box = direct.Box(
        direct.Interval.point(0.0),
        direct.Interval.point(0.35),
        direct.Interval.point(-0.2),
    )
    tube_box = direct.Box(
        direct.Interval.point(0.005),
        direct.Interval.point(0.0),
        direct.Interval.point(-1.0),
    )

    channel_result = direct.evaluate_box(channel_box)
    tube_result = direct.evaluate_box(tube_box)
    assert channel_result.prune_reason == "channel"
    assert channel_result.prune_upper is not None
    assert channel_result.prune_upper < 0.0
    assert tube_result.prune_reason == "tube"
    assert tube_result.prune_upper is not None
    assert tube_result.prune_upper < 0.0


def test_split_children_outwardly_cover_the_parent() -> None:
    root = direct.Box(
        direct.DELTA_RANGE,
        direct.CHANNEL_R_RANGE,
        direct.TUBE_A_RANGE,
    )
    lower, upper = direct.split_box(root)

    assert lower.delta.lo <= root.delta.lo
    assert lower.delta.hi >= upper.delta.lo
    assert upper.delta.hi >= root.delta.hi
    assert lower.r == upper.r == root.r
    assert lower.a == upper.a == root.a
    assert lower.depth == upper.depth == 1


def test_committed_certificate_replays_byte_for_byte() -> None:
    recorded = json.loads(direct.DEFAULT_CERTIFICATE.read_text(encoding="utf-8"))
    summary = direct.replay_certificate()

    assert recorded["kind"] == direct.KIND
    assert recorded["status"] == "certified"
    assert recorded["statement"] == direct.expected_statement()
    assert summary.accepted_leaves == 11_437
    assert summary.pruned_leaves == 4_745
    assert summary.binary_splits == 16_181
    assert summary.global_lower_bound > 0.02
    replay = recorded["separating_axis_replay"]
    assert replay["channel_infeasibility_prunes"] == 589
    assert replay["tube_infeasibility_prunes"] == 4_156
    assert replay["visited_boxes"] == 32_363
    assert replay["maximum_depth"] == 18
    assert (
        summary.transcript_sha256
        == "301b8b8f71d2b8a6a371a8a83beb926208c2b606eb6c3904d288d7d75b1b2fc6"
    )
    assert (
        summary.certificate_sha256
        == "b0774718c004772ddd9c4d4b7a6f34d04d4536e6dd792c457f56c7bc2e6857e5"
    )
