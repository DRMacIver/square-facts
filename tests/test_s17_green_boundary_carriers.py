import sys
from pathlib import Path

import sympy as sp


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_boundary_carriers as carriers  # noqa: E402


def test_realization_inventory_is_17_mesh_plus_10_wall_diamonds() -> None:
    rows = carriers.realizations()

    assert len(rows) == 27
    assert sum(row.kind == "mesh" for row in rows) == 17
    assert sum(row.kind == "wall" for row in rows) == 10
    assert carriers.MESH_CARRIERS == (
        (1, 2),
        (1, 4),
        (2, 3),
        (2, 5),
        (3, 6),
        (4, 5),
        (4, 9),
        (5, 6),
        (5, 10),
        (6, 11),
        (9, 10),
        (9, 12),
        (10, 11),
        (10, 13),
        (11, 14),
        (12, 13),
        (13, 14),
    )
    assert carriers.WALL_DIAMONDS == (
        (1, 2),
        (2, 3),
        (12, 13),
        (13, 14),
        (0, 4),
        (4, 8),
        (8, 12),
        (3, 7),
        (7, 11),
        (11, 15),
    )


def test_every_wall_contact_is_side_relative_interior_exactly() -> None:
    for carrier in carriers.WALL_DIAMONDS:
        row = carriers.wall_realization(carrier)
        assert row.center is not None
        for endpoint, inward in zip(
            (carriers.green.POINTS[index] for index in carrier),
            row.inward_normals,
            strict=True,
        ):
            recovered = carriers.wall_inward_normal(row.center, endpoint)
            assert recovered == inward
            assert sp.simplify(carriers.dot(inward, inward) - 1) == 0


def test_exact_tangent_audit_leaves_precisely_six_shared_pairs() -> None:
    summary = carriers.run_audit()

    assert summary.compatible_pair_count == 6
    assert summary.compatible_pairs == carriers.EXPECTED_COMPATIBLE_PAIRS
    assert summary.compatible_pairs == (
        (("mesh", (1, 2)), ("mesh", (2, 3))),
        (("mesh", (4, 5)), ("mesh", (5, 6))),
        (("mesh", (9, 10)), ("mesh", (10, 11))),
        (("mesh", (12, 13)), ("mesh", (13, 14))),
        (("wall", (2, 3)), ("wall", (3, 7))),
        (("wall", (8, 12)), ("wall", (12, 13))),
    )


def test_both_cross_wall_centre_displacements_have_pinned_projection() -> None:
    projections = carriers.cross_wall_projections()
    expected = (
        sp.Integer(1),
        sp.Rational(2, 17) - 5 * carriers.SQRT2 / 34,
    )

    assert len(projections) == 2
    for projection in projections:
        assert all(
            sp.simplify(value - target) == 0
            for value, target in zip(projection, expected, strict=True)
        )
    assert bool(abs(expected[1]) < 1)


def test_full_replay_prints_deterministic_summary(capsys) -> None:
    carriers.main()
    output = capsys.readouterr().out

    assert output.startswith("exact Green boundary-carrier tangent audit: PASS\n")
    assert "mesh=17 wall=10" in output
    assert "compatible=6" in output
    assert "cross_projection=(1," in output
