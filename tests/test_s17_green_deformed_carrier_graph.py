from __future__ import annotations

import sys
from pathlib import Path

import sympy as sp


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_boundary_charge_ledger as boundary  # noqa: E402
import s17_green_deformed_carrier_graph as carriers  # noqa: E402


def test_inventory_keeps_23_labels_but_removes_both_top_wall_diamonds() -> None:
    rows = carriers.carrier_types()
    summary = carriers.run_audit()

    assert carriers.deformed.DELTA == sp.Rational(31, 10_000)
    assert len(rows) == 25
    assert summary.mesh_type_count == 17
    assert summary.wall_type_count == 8
    assert summary.carrier_label_count == len(boundary.CARRIER_EDGES) == 23
    assert summary.multiply_typed_label_count == 2
    assert carriers.EXCLUDED_TOP_WALL_DIAMONDS == ((12, 13), (13, 14))
    assert all(
        ("wall", carrier) not in {row.key for row in rows}
        for carrier in carriers.EXCLUDED_TOP_WALL_DIAMONDS
    )
    assert {
        row.carrier
        for row in rows
        if sum(other.carrier == row.carrier for other in rows) == 2
    } == {(1, 2), (2, 3)}


def test_top_wall_diamond_chord_is_strictly_shorter_than_unit_gap() -> None:
    chord = carriers.top_wall_chord_length()
    summary = carriers.run_audit()

    assert sp.simplify(chord - (1 - 2 * carriers.deformed.ETA)) == 0
    assert sp.simplify(summary.top_wall_chord_deficit - 2 * carriers.deformed.ETA) == 0
    assert carriers.positive(summary.top_wall_chord_deficit)
    assert 0.01289 < float(summary.top_wall_chord_deficit) < 0.01290


def test_all_carrier_types_have_slide_independent_unit_inward_normals() -> None:
    allowed_mesh_normals = (
        (sp.Integer(1), sp.Integer(0)),
        (carriers.deformed.U, carriers.deformed.T),
        (-carriers.deformed.U, carriers.deformed.T),
    )
    for row in carriers.carrier_types():
        for inward in row.inward_normals:
            assert sp.simplify(carriers.dot(inward, inward) - 1) == 0
        if row.kind == "mesh":
            assert any(
                all(
                    sp.simplify(value - expected) == 0
                    for value, expected in zip(
                        row.inward_normals[0], allowed, strict=True
                    )
                )
                for allowed in allowed_mesh_normals
            )
            assert row.inward_normals[1] == carriers.scale(
                -1, row.inward_normals[0]
            )
        else:
            center = carriers.wall_center(row.carrier)
            assert row.inward_normals == tuple(
                carriers.wall_inward_normal(
                    center, carriers.points()[point_index]
                )
                for point_index in row.carrier
            )


def test_exact_shared_endpoint_audit_has_only_five_necessary_label_pairs() -> None:
    summary = carriers.run_audit()

    assert summary.tangent_compatible_type_pair_count == 5
    assert (
        summary.tangent_compatible_type_pairs
        == carriers.EXPECTED_TANGENT_COMPATIBLE_TYPE_PAIRS
    )
    assert carriers.necessary_label_pairs() == tuple(
        sorted(carriers.EXPECTED_NECESSARY_LABEL_PAIRS)
    )
    assert summary.necessary_label_pair_count == 5
    assert summary.conservative_label_pair_count == 6
    assert summary.conservative_extra_pair_count == 1
    assert summary.conservative_extra_pairs == (
        ((8, 12), (12, 13)),
    )
    assert set(carriers.necessary_label_pairs()).issubset(boundary.SHARING_PAIRS)


def test_surviving_cross_wall_pair_has_exact_overlap_projection() -> None:
    projection = carriers.bottom_right_cross_wall_projection()
    summary = carriers.run_audit()

    assert all(
        sp.simplify(value - expected) == 0
        for value, expected in zip(
            projection,
            (sp.Integer(1), (carriers.deformed.T - 1) / carriers.SQRT2),
            strict=True,
        )
    )
    assert carriers.positive(1 - abs(projection[1]))
    assert summary.cross_wall_projection == projection


def test_old_six_pair_graph_still_gives_only_forests_of_paths() -> None:
    summary = carriers.run_audit()

    assert summary.conservative_carrier_set_count == 10_339
    assert summary.necessary_pairwise_carrier_set_count == 8_567
    assert summary.maximum_conservative_carrier_count == 10
    assert summary.minimum_nonempty_endpoint_surplus == 1
    for case in boundary.carrier_cases():
        is_forest_of_paths, endpoint_surplus = carriers.endpoint_forest_data(
            case.edges
        )
        assert is_forest_of_paths
        if case.edges:
            assert endpoint_surplus >= 1


def test_full_replay_prints_deterministic_summary(capsys) -> None:
    carriers.main()
    output = capsys.readouterr().out

    assert output.startswith("deformed Green carrier-sharing audit: PASS\n")
    assert "types=17+8 labels=23 multiply_typed_labels=2" in output
    assert "necessary_sharing=5 conservative_sharing=6 conservative_extra=1" in output
    assert "carrier_sets=10339 necessary_pairwise_sets=8567" in output
    assert "top_wall_chord=1-2*eta" in output
    assert "cross_projection=(1,(t-1)/sqrt(2))" in output
