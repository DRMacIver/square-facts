import sys
from pathlib import Path

import sympy as sp


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_near_triangulation as green  # noqa: E402


def test_exact_scaffold_identities_and_margins() -> None:
    green.verify_scaffold_identities()

    assert len(green.POINTS) == 16
    assert sp.simplify(green.ROW_STEP**2 + green.SHEAR**2) == 1
    assert green.POINTS[0] == (green.X_MARGIN, green.Y_MARGIN)
    assert green.POINTS[-1] == (
        sp.simplify(green.X_MARGIN + green.SHEAR + 2),
        sp.simplify(green.Y_MARGIN + 3 * green.ROW_STEP),
    )


def test_18_faces_have_33_edges_and_exactly_six_defects() -> None:
    defect_edges, _ = green.verify_triangulation()

    assert len(green.FACES) == 18
    assert len(green.triangulation_edges()) == 33
    assert defect_edges == green.EXPECTED_DEFECT_EDGES
    assert defect_edges == {
        (1, 5),
        (2, 6),
        (5, 9),
        (6, 10),
        (9, 13),
        (10, 14),
    }
    assert all(
        sp.simplify(green.squared_distance(edge) - green.DEFECT_SQUARED_LENGTH) == 0
        for edge in defect_edges
    )


def test_face_areas_stitch_to_the_inner_rectangle_exactly() -> None:
    _, stitched_area = green.verify_triangulation()

    expected = sp.simplify((green.SHEAR + 2) * 3 * green.ROW_STEP)
    assert sp.simplify(stitched_area - expected) == 0
    assert all(green.twice_signed_area(face) != 0 for face in green.FACES)


def test_section_fence_endpoint_equalities() -> None:
    green.verify_section_endpoints()

    parameter = sp.symbols("p", real=True)
    horizontal = parameter - (parameter**2 - 1) / 2
    vertical = parameter - green.ROW_STEP * (parameter**2 - 1) / 2
    assert sp.simplify(horizontal.subs(parameter, green.SQRT2) - green.Y_MARGIN) == 0
    assert sp.simplify(vertical.subs(parameter, green.SQRT2) - green.X_MARGIN) == 0


def test_doubleton_small_constants_have_exact_positive_reserve() -> None:
    green.verify_doubleton_constants()

    assert bool(green.DELTA < sp.Rational(3, 250))
    assert bool(green.Y0 / green.K < sp.Rational(7, 3))
    assert bool(green.G > sp.Rational(3, 100))
    assert bool(green.DELTA < 1 - green.Y0)
    assert bool(green.DELTA * green.Y0 / green.K < green.G)


def test_full_replay_returns_the_pinned_summary(capsys) -> None:
    summary = green.run_audit()

    assert summary.face_count == 18
    assert summary.edge_count == 33
    assert summary.defect_edges == tuple(sorted(green.EXPECTED_DEFECT_EDGES))
    assert summary.defect_squared_length == (40 - 16 * green.SQRT2) / 17

    green.main()
    output = capsys.readouterr().out
    assert output.startswith("exact Green near-triangulation audit: PASS\n")
    assert "faces=18 edges=33" in output
