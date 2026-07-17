from __future__ import annotations

import builtins
import hashlib
import json
import math
import sys
from fractions import Fraction
from pathlib import Path

import pytest


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_l2_t13_p13_unused_correlated as conditional  # noqa: E402


EXPECTED_CERTIFICATE_SHA256 = (
    "1dc7a1adf834684368a788e6f63cff72d4a9ad507318e7c7dd281541e99affc9"
)
EXPECTED_TRANSCRIPT_SHA256 = (
    "7b8897902f9e5484d4e074407fb7776992a80e6c889a1376ffa358f85efc1a59"
)


def _middle(value: conditional.Interval) -> float:
    return conditional.midpoint(value)


def _vector_middle(
    vector: tuple[conditional.Interval, conditional.Interval],
) -> tuple[float, float]:
    return _middle(vector[0]), _middle(vector[1])


def _dot(first: tuple[float, float], second: tuple[float, float]) -> float:
    return first[0] * second[0] + first[1] * second[1]


def _centre_at(
    centre: conditional.Centre,
    variables: list[float],
) -> tuple[float, float]:
    return tuple(
        _middle(centre.constant[coordinate])
        + sum(
            _middle(column[coordinate]) * value
            for column, value in zip(centre.matrix, variables, strict=True)
        )
        for coordinate in (0, 1)
    )  # type: ignore[return-value]


def test_target_domain_and_exact_identity_audits_are_pinned() -> None:
    channel_audit = conditional.validate_channel_domain()
    tube_audit = conditional.validate_tube_domain()
    identities = conditional.exact_identities()

    assert conditional.DELTA_EXACT == Fraction(1, 200)
    assert conditional.CHANNEL_RADIUS_EXACT == Fraction(27, 100)
    assert conditional.PROOF_PARAMETERS == conditional.ProofParameters(
        delta=Fraction(1, 200),
        channel_radius=Fraction(27, 100),
    )
    assert channel_audit["channel_reduced_interval"] == [
        "-27/100",
        "27/100",
    ]
    assert channel_audit["channel_cover_method"] == (
        "exact monotone angular cost A(r^2)"
    )
    assert channel_audit["exact_channel_cover_reserve"] > 0.0
    assert tube_audit["tube_sine_interval"] == [
        conditional.Z_RANGE.lo.hex(),
        conditional.Z_RANGE.hi.hex(),
    ]
    assert identities["owner_centre"] == ("cD-p13=-alpha*e_D-beta*f_D")
    assert identities["channel_centre"] == ("cQ-p13=(qx0,d0)+tau*(qx_y,1)+zeta*(1/2,0)")
    assert identities["l2_chart"] == ("cF-p13=(-(1-u)/2,-t/2)+x*n(z)+y*s(z)")
    assert identities["d_f_support_sign"] == (
        "D-F eliminated row uses p13-midpoint(L2)=((1-u)/2,t/2), the negative of cF-p13"
    )
    assert identities["channel_support_sign"] == (
        "Q-F uses channel_bonus(sign=-sigma) to maximise sigma*(cQ translation).v"
    )


def test_exact_parameter_api_rejects_the_old_monotonic_substitution() -> None:
    assert conditional.require_exact_parameters(
        Fraction(1, 200), Fraction(27, 100)
    ) == conditional.PROOF_PARAMETERS
    with pytest.raises(AssertionError, match="do not equal"):
        conditional.require_exact_parameters(Fraction(1, 200), Fraction(7, 20))
    with pytest.raises(AssertionError, match="do not equal"):
        conditional.require_exact_parameters(Fraction(1, 250), Fraction(241, 1000))


def test_target_l2_tube_chart_is_pinned_to_the_d005_domain() -> None:
    target_delta = conditional.tight_rational_interval(Fraction(1, 200))
    target_w = conditional.U0 - conditional.T0 + target_delta
    target_total = conditional.sqrt_interval(
        conditional.TWO - conditional.square_interval(target_w)
    )
    target_u = (target_total + target_w) / conditional.TWO
    target_t = (target_total - target_w) / conditional.TWO
    target_defect_a = conditional.ONE - target_u
    target_defect_length = conditional.sqrt_interval(
        conditional.square_interval(target_defect_a)
        + conditional.square_interval(target_t)
    )
    target_zmax = conditional.sqrt_interval(
        conditional.square_interval(target_defect_length) - conditional.ONE
    ) / target_defect_length

    assert conditional.ZMAX == target_zmax
    assert conditional.R_RANGE.lo <= -float(Fraction(27, 100))
    assert conditional.R_RANGE.hi >= float(Fraction(27, 100))


def test_six_variable_centres_and_all_primary_sat_signs() -> None:
    box = conditional.Box(
        conditional.exact(0.11),
        conditional.exact(0.37),
        conditional.exact(-0.08),
    )
    branch = ((2, -1), (3, 1), (0, -1))
    rows, _, _ = conditional.build_rows(box, branch)
    assert rows is not None
    _, _, centres, _ = conditional.centres_and_bounds(box)
    variables = [0.13, -0.17, 0.001, -0.0007, 0.002, -0.003]

    assert _vector_middle(centres[0].matrix[0]) == pytest.approx(
        tuple(-value for value in _vector_middle(centres[0].frame[0]))
    )
    assert _vector_middle(centres[0].matrix[1]) == pytest.approx(
        tuple(-value for value in _vector_middle(centres[0].frame[1]))
    )
    assert _vector_middle(centres[1].matrix[2]) == pytest.approx(
        (_middle(conditional.channel_terms(box.r).qx_y), 1.0)
    )
    assert _vector_middle(centres[1].matrix[3]) == pytest.approx((0.5, 0.0))
    assert _vector_middle(centres[2].constant) == pytest.approx(
        _vector_middle(conditional.L2_MIDPOINT_OFFSET)
    )

    centre_values = [_centre_at(centre, variables) for centre in centres]
    pairs = ((0, 1), (0, 2), (1, 2))
    for row_index, ((left_index, right_index), (axis_index, sign)) in enumerate(
        zip(pairs, branch, strict=True), start=24
    ):
        left, right = centres[left_index], centres[right_index]
        axis_interval = (*left.frame, *right.frame)[axis_index]
        axis = _vector_middle(axis_interval)
        radius = 0.5 * sum(
            abs(_dot(_vector_middle(frame_axis), axis))
            for frame_axis in (*left.frame, *right.frame)
        )
        gap = _dot(
            (
                centre_values[left_index][0] - centre_values[right_index][0],
                centre_values[left_index][1] - centre_values[right_index][1],
            ),
            axis,
        )
        row = rows[row_index]
        row_defect = sum(
            _middle(coefficient) * value
            for coefficient, value in zip(row[:-1], variables, strict=True)
        ) - _middle(row[-1])
        assert row_defect == pytest.approx(radius - sign * gap, abs=2.0e-12)


def test_all_three_squares_use_both_container_walls() -> None:
    box = conditional.Box(
        conditional.exact(-0.09),
        conditional.exact(0.43),
        conditional.exact(0.06),
    )
    branch = ((0, -1), (1, 1), (2, -1))
    rows, _, _ = conditional.build_rows(box, branch)
    assert rows is not None
    _, owner_halfwidth, centres, _ = conditional.centres_and_bounds(box)
    variables = [0.09, -0.14, 0.0012, 0.0003, -0.002, 0.004]
    widths = (
        (owner_halfwidth, owner_halfwidth),
        tuple(conditional.frame_halfwidth(centres[1].frame, i) for i in (0, 1)),
        tuple(conditional.frame_halfwidth(centres[2].frame, i) for i in (0, 1)),
    )

    row_index = 12
    for centre, centre_widths in zip(centres, widths, strict=True):
        centre_value = _centre_at(centre, variables)
        for coordinate in (0, 1):
            global_coordinate = (
                _middle(conditional.P13_X if coordinate == 0 else conditional.P13_Y)
                + centre_value[coordinate]
            )
            width = _middle(centre_widths[coordinate])
            lower_row = rows[row_index]
            upper_row = rows[row_index + 1]
            lower_defect = sum(
                _middle(coefficient) * value
                for coefficient, value in zip(lower_row[:-1], variables, strict=True)
            ) - _middle(lower_row[-1])
            upper_defect = sum(
                _middle(coefficient) * value
                for coefficient, value in zip(upper_row[:-1], variables, strict=True)
            ) - _middle(upper_row[-1])
            assert lower_defect == pytest.approx(width - global_coordinate, abs=2.0e-12)
            assert upper_defect == pytest.approx(
                global_coordinate + width - _middle(conditional.CONTAINER_SIDE),
                abs=2.0e-12,
            )
            row_index += 2


def test_redundant_support_rows_have_the_audited_signs() -> None:
    box = conditional.Box(
        conditional.exact(0.12),
        conditional.exact(0.31),
        conditional.exact(-0.07),
    )
    branch = ((3, -1), (0, 1), (2, -1))
    rows, terms, _ = conditional.build_rows(box, branch)
    assert rows is not None
    _, _, centres, _ = conditional.centres_and_bounds(box)
    owner_e, owner_f = centres[0].frame

    correct: list[
        tuple[conditional.Interval, conditional.Interval, conditional.Interval]
    ] = []
    conditional.tube_separator_row(
        correct,
        owner_e,
        owner_f,
        box.z,
        tuple(-value for value in conditional.L2_MIDPOINT_OFFSET),
        "d_e",
        1,
        "r",
    )
    wrong: list[
        tuple[conditional.Interval, conditional.Interval, conditional.Interval]
    ] = []
    conditional.tube_separator_row(
        wrong,
        owner_e,
        owner_f,
        box.z,
        conditional.L2_MIDPOINT_OFFSET,
        "d_e",
        1,
        "r",
    )
    assert rows[28][0] == correct[0][0]
    assert rows[28][1] == correct[0][1]
    assert rows[28][-1] == correct[0][-1]
    assert rows[28][-1] != wrong[0][-1]

    q_square, f_square = centres[1], centres[2]
    axis = (*q_square.frame, *f_square.frame)[2]
    radius = (
        sum(
            (
                conditional.dot(frame_axis, axis).abs()
                for frame_axis in (*q_square.frame, *f_square.frame)
            ),
            conditional.ZERO,
        )
        / conditional.TWO
    )
    normal, side, x_bound, y_bound = conditional.tube_frame(box.z)
    constant = (
        q_square.constant[0] - f_square.constant[0],
        q_square.constant[1] - f_square.constant[1],
    )
    expected_rhs = (
        -conditional.dot(constant, axis)
        - radius
        + conditional.channel_bonus(terms, axis, 1)
        + conditional.rectangle_bonus(
            conditional.dot(normal, axis),
            conditional.dot(side, axis),
            x_bound,
            y_bound,
        )
    )
    assert rows[29][-1] == expected_rhs


def test_certificate_records_only_the_hypotheses_used() -> None:
    recorded = json.loads(conditional.DEFAULT_CERTIFICATE.read_text())

    assert recorded["statement"] == conditional.expected_statement()
    assert recorded["statement"]["container_increment"] == "1/200"
    assert recorded["statement"]["channel_radius"] == "27/100"
    assert recorded["domain"]["proof_parameters"] == {
        "channel_radius": "27/100",
        "delta": "1/200",
        "reuse_policy": "exact equality required",
    }
    assert recorded["domain"]["primary_row_count"] == 27
    assert recorded["domain"]["row_count"] == 30
    assert recorded["domain"]["pairwise_axes"] == {
        "D-F": ["d_e", "d_f", "f_n", "f_s"],
        "D-Q": ["d_e", "d_f", "q_e", "q_f"],
        "Q-F": ["q_e", "q_f", "f_n", "f_s"],
    }
    assert recorded["domain"]["not_assumed"] == [
        "that Q avoids any scaffold point beyond its channel chart",
        "that F avoids any scaffold point beyond its threading chart",
        "any additional scaffold-point exclusion",
    ]


def test_certificate_replays_and_regenerates_byte_for_byte() -> None:
    path = conditional.DEFAULT_CERTIFICATE
    recorded_text = path.read_text(encoding="utf-8")
    summary = conditional.replay_certificate(path)

    assert summary.branches == 512
    assert summary.accepted_leaves == 48_538
    assert summary.pruned_leaves == 915
    assert summary.binary_splits == 48_941
    assert summary.visited_nodes == 98_394
    assert summary.maximum_depth == 24
    assert summary.minimum_margin == float.fromhex("0x1.03bbf089e7fffp-17")
    assert summary.transcript_sha256 == EXPECTED_TRANSCRIPT_SHA256
    assert summary.certificate_sha256 == EXPECTED_CERTIFICATE_SHA256
    assert hashlib.sha256(path.read_bytes()).hexdigest() == (
        EXPECTED_CERTIFICATE_SHA256
    )

    regenerated = conditional.render_certificate(conditional.generate_certificate())
    assert regenerated == recorded_text


def test_normal_replay_never_imports_an_optimizer(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    original_import = builtins.__import__

    def guarded_import(name: str, *args: object, **kwargs: object) -> object:
        if name == "numpy" or name.startswith("scipy"):
            raise AssertionError(f"optimizer import during replay: {name}")
        return original_import(name, *args, **kwargs)

    monkeypatch.setattr(builtins, "__import__", guarded_import)
    assert conditional.replay_certificate().branches == 512


def _first_leaf(node: list[object]) -> list[object] | None:
    if node[0] == "leaf":
        return node
    if node[0] == "prune":
        return None
    return _first_leaf(node[3]) or _first_leaf(node[4])  # type: ignore[arg-type]


def test_replay_rejects_a_tampered_weight(tmp_path: Path) -> None:
    recorded = json.loads(conditional.DEFAULT_CERTIFICATE.read_text())
    leaf = _first_leaf(recorded["records"][0][2])
    assert leaf is not None
    leaf[2][0][1] = "0x0.0p+0"  # type: ignore[index]
    tampered = tmp_path / "tampered-l2-t13-p13-unused.cert.json"
    tampered.write_text(conditional.render_certificate(recorded))

    with pytest.raises(AssertionError, match="invalid dyadic Farkas weight"):
        conditional.replay_certificate(tampered)


@pytest.mark.parametrize(
    ("section", "field", "replacement", "message"),
    [
        ("statement", "container_increment", "9/2000", "statement mismatch"),
        ("statement", "channel_radius", "7/20", "statement mismatch"),
        ("domain", "proof_parameters", {}, "domain mismatch"),
        ("domain_audit", "channel", {}, "domain audit mismatch"),
    ],
)
def test_replay_rejects_parameter_metadata_tampering(
    tmp_path: Path,
    section: str,
    field: str,
    replacement: object,
    message: str,
) -> None:
    recorded = json.loads(conditional.DEFAULT_CERTIFICATE.read_text())
    recorded[section][field] = replacement
    tampered = tmp_path / f"tampered-{section}-{field}.cert.json"
    tampered.write_text(conditional.render_certificate(recorded))
    with pytest.raises(AssertionError, match=message):
        conditional.replay_certificate(tampered)


def test_certificate_summary_is_numerically_self_consistent() -> None:
    summary = conditional.replay_certificate()
    assert summary.visited_nodes == (
        summary.accepted_leaves + summary.pruned_leaves + summary.binary_splits
    )
    assert math.isfinite(summary.minimum_margin)
