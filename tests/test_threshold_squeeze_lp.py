import math
import sys
from pathlib import Path

sys.path.append(str(Path(__file__).resolve().parents[1] / "scripts"))

from threshold_squeeze_lp import (
    Packing,
    Square,
    analyze_packing,
    contact_choice_lists,
    linear_rotating_choice_certificate,
    linear_rotating_choice_system,
    obstruction_certificate_reports,
)


def test_horizontal_touching_pair_is_first_order_obstruction() -> None:
    packing = Packing(
        1.0,
        0.0,
        (
            Square(0.0, 0.0, 0.0),
            Square(1.0, 0.0, 0.0),
        ),
    )

    result = analyze_packing(
        packing,
        contact_tolerance=1e-9,
        slack_tolerance=1e-9,
        max_axis_choices=100,
    )

    assert result.status == "lp-obstruction"
    assert result.contacts == 1
    assert result.choices_checked == 2


def test_horizontal_touching_pair_has_farkas_certificate() -> None:
    packing = Packing(
        1.0,
        0.0,
        (
            Square(0.0, 0.0, 0.0),
            Square(1.0, 0.0, 0.0),
        ),
    )
    choices = (contact_choice_lists(packing, contact_tolerance=1e-9)[0][0],)
    system = linear_rotating_choice_system(packing, choices)

    certificate = linear_rotating_choice_certificate(packing, choices)

    assert certificate is not None
    assert certificate.shape == (len(system.rows),)
    assert min(certificate) >= -1e-9
    assert abs(certificate @ system.rows).max() <= 1e-8
    assert certificate @ system.bounds <= -1.0 + 1e-8
    assert any(label.startswith("span:") for label in system.labels)
    assert any(label.startswith("open:") for label in system.labels)


def test_obstruction_certificate_report_labels_active_terms() -> None:
    packing = Packing(
        1.0,
        0.0,
        (
            Square(0.0, 0.0, 0.0),
            Square(1.0, 0.0, 0.0),
        ),
    )

    reports = obstruction_certificate_reports(
        packing,
        contact_tolerance=1e-9,
        max_axis_choices=100,
        limit=1,
    )

    assert len(reports) == 1
    assert reports[0].balance_residual <= 1e-8
    assert reports[0].bound_pairing <= -1.0 + 1e-8
    labels = [label for label, _ in reports[0].active_terms]
    assert any(label.startswith("span:") for label in labels)
    assert any(label.startswith("open:") for label in labels)


def test_tilted_touching_pair_has_linear_rotating_squeeze() -> None:
    width = 0.8
    height = math.sqrt(1.0 - width * width)
    theta = math.atan2(height, width)
    packing = Packing(
        width,
        height,
        (
            Square(0.0, 0.0, theta),
            Square(width, height, theta),
        ),
    )

    result = analyze_packing(
        packing,
        contact_tolerance=1e-9,
        slack_tolerance=1e-9,
        max_axis_choices=100,
    )

    assert result.status == "rotating-all-active-squeezable"
    assert result.contacts == 1


def test_separated_pair_has_no_near_contacts() -> None:
    packing = Packing(
        0.0,
        1.2,
        (
            Square(0.0, 0.0, 0.0),
            Square(0.0, 1.2, 0.0),
        ),
    )

    result = analyze_packing(
        packing,
        contact_tolerance=1e-9,
        slack_tolerance=1e-9,
        max_axis_choices=100,
    )

    assert result.status == "no-near-contacts"
    assert result.contacts == 0
