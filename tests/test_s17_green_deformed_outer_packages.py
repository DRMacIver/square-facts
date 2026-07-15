import hashlib
import json
import sys
from pathlib import Path

import sympy as sp


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_deformed_outer_packages as outer  # noqa: E402


EXPECTED_CERTIFICATE_SHA256 = (
    "cf8ad11cd8346e9e2f65c3576ea2c1c45cc27d1d62cc2c14b0a9cfd7f371b679"
)
EXPECTED_TRANSCRIPT_SHA256 = {
    "S<=s": "a00096e1769dbd3a06cda6511d2cc4462f566cca06f6324c806aa63eb81d0669",
    "S>=s": "52e4e8fb160245e221c221cbdc7df5f18c93add8b7d2de46314f264c5593ef47",
}


def test_exact_transfer_audit_covers_both_wall_supports_and_all_six_claims() -> None:
    audit = outer.audit_exact_transfer()

    assert all(outer.positive(value) for value in audit.margins.values())
    assert audit.wall_distance_cap == outer.Y0_EXACT + 4 * outer.D
    assert audit.shear_cap == outer.U0_EXACT + outer.D
    assert audit.row_step_floor == outer.T0_EXACT - outer.D
    assert float(sp.N(audit.margins["l0_positive_m_overlap"], 18)) > 0.0015
    assert float(
        sp.N(audit.margins["doubleton_positive_m_ratio"], 18)
    ) > 0.012

    statement = outer.generate_certificate()["statement"]
    assert statement["deformation_interval"] == ["0", "1/2500000"]
    assert statement["outer_losses"] == {
        "L0": "p1",
        "R0": "p2",
        "L2": "p13",
        "R2": "p14",
    }
    assert statement["forbidden_closed_cohits"] == {
        "L0": ["p1", "p2"],
        "R2": ["p13", "p14"],
    }
    assert statement["local_owner_implications"] == {
        "L0": "p1 in int(D) => p0 in int(D)",
        "R0": "p2 in int(D) => p1 in int(D)",
        "L2": "p13 in int(D) => p14 in int(D)",
        "R2": "p14 in int(D) => p15 in int(D)",
    }
    assert "interior avoids all 16 scaffold points" in statement["hypotheses"]
    assert "central inversion" in statement["top_transfer"]


def test_symbolic_scaffold_inversion_proves_every_top_transfer_identity() -> None:
    inversion = outer.audit_scaffold_inversion()

    assert inversion.point_mapping == tuple(reversed(range(16)))
    assert inversion.label_mapping == {"R2": "L0", "L2": "R0"}
    assert inversion.owner_neighbour_mapping == {
        "R2": ((14, 15), (1, 0)),
        "L2": ((13, 14), (2, 1)),
    }
    assert inversion.cohit_mapping == ((13, 14), (2, 1))

    recorded = outer.generate_certificate()["exact_scaffold_inversion"]
    assert recorded["centre"] == "(L/2,my+3*t/2)"
    assert recorded["point_mapping"] == list(reversed(range(16)))
    assert recorded["top_wall_image"] == "y=-eta"
    assert recorded["mapped_top_row_wall_distance"] == "my+eta"
    assert recorded["label_mapping"] == {"R2": "L0", "L2": "R0"}


def test_interval_geometry_contains_endpoint_and_uniform_deformation_box() -> None:
    increment = outer.interval_from_fraction(outer.MAX_INCREMENT)

    assert outer.exact_float(increment.lo) <= outer.MAX_INCREMENT
    assert outer.MAX_INCREMENT <= outer.exact_float(increment.hi)
    assert outer.GEOMETRY.row_step.lo < float(outer.T0_EXACT.evalf())
    assert outer.GEOMETRY.row_step.hi > float(outer.T0_EXACT.evalf())
    assert outer.GEOMETRY.shear.lo < float(outer.U0_EXACT.evalf())
    assert outer.GEOMETRY.shear.hi > float(
        (outer.U0_EXACT + outer.D).evalf()
    )
    assert outer.GEOMETRY.wall_distance.lo < float(outer.Y0_EXACT.evalf())
    assert outer.GEOMETRY.wall_distance.hi > float(
        (outer.Y0_EXACT + 4 * outer.D).evalf()
    )


def test_uniform_r0_l2_cover_has_pinned_positive_slacks() -> None:
    certificate = outer.generate_certificate()
    lower = certificate["branches"]["S<=s"]
    upper = certificate["branches"]["S>=s"]

    assert certificate["status"] == "certified"
    assert lower["leaf_count"] == 19_056
    assert lower["visited_node_count"] == 38_111
    assert lower["maximum_depth"] == 21
    assert lower["minimum_lower_bounds"] == {
        "eA*C": 0.04821005684733837,
        "eB*S": 1.1586912085303177e-06,
        "fA": 0.05104936309979392,
        "fB*S": 3.882827961237955e-07,
    }
    assert upper["leaf_count"] == 4_442
    assert upper["visited_node_count"] == 8_883
    assert upper["maximum_depth"] == 18
    assert upper["minimum_lower_bounds"] == {
        "eA": 0.34489224787583306,
        "eB*S": 3.5004023745574505e-06,
        "fA": 0.34567920867314716,
        "fB*S": 7.206508808124157e-08,
    }
    assert lower["transcript_sha256"] == EXPECTED_TRANSCRIPT_SHA256["S<=s"]
    assert upper["transcript_sha256"] == EXPECTED_TRANSCRIPT_SHA256["S>=s"]


def test_committed_certificate_replays_byte_for_byte() -> None:
    path = outer.DEFAULT_CERTIFICATE
    recorded_text = path.read_text(encoding="utf-8")
    recorded = json.loads(recorded_text)
    regenerated_text = outer.render_certificate(
        outer.generate_certificate(
            recorded["parameterization"]["maximum_depth_limit"]
        )
    )

    assert recorded_text == regenerated_text
    assert hashlib.sha256(path.read_bytes()).hexdigest() == EXPECTED_CERTIFICATE_SHA256
    summary = outer.replay_certificate(path)
    assert summary.lower_leaves == 19_056
    assert summary.upper_leaves == 4_442
    assert summary.lower_maximum_depth == 21
    assert summary.upper_maximum_depth == 18
    assert summary.minimum_lower_bound == 7.206508808124157e-08
    assert summary.minimum_geometric_margin > 0.0015
    assert summary.minimum_exact_margin > 1.4e-7
    assert summary.sha256 == EXPECTED_CERTIFICATE_SHA256


def test_command_line_replay_reports_pass(monkeypatch, capsys) -> None:
    monkeypatch.setattr(
        sys,
        "argv",
        [
            "s17_green_deformed_outer_packages.py",
            "--certificate",
            str(outer.DEFAULT_CERTIFICATE),
        ],
    )
    outer.main()
    output = capsys.readouterr().out

    assert output.startswith("deformed Green outer packages: PASS ")
    assert "leaves=19056+4442" in output
    assert "depths=21,18" in output
    assert "geometric_margin=0.00157232780988" in output
    assert EXPECTED_CERTIFICATE_SHA256 in output
