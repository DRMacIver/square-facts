import copy
import hashlib
import sys
from fractions import Fraction
from pathlib import Path

import pytest


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_common45_outer_manifest as outer  # noqa: E402


def digest(relative: str) -> str:
    return hashlib.sha256((ROOT / relative).read_bytes()).hexdigest()


def endpoint_terminal() -> dict[str, str]:
    input_path = "s_witnesses/unavoidable_inputs/s17-endpoint-four-chain-diagonal-twelve-point.json"
    certificate_path = "s_witnesses/unavoidable/s17-endpoint-four-chain-diagonal-twelve-point.cert.json"
    return {
        "kind": "bare_route",
        "input": input_path,
        "certificate": certificate_path,
        "input_sha256": digest(input_path),
        "certificate_sha256": digest(certificate_path),
    }


def small_equal_shear_simplex() -> outer.Simplex:
    center = (
        outer.ETA / 3,
        outer.ETA / 3,
        outer.H / 2,
    )
    delta = outer.q(Fraction(1, 10_000))
    return (
        center,
        (center[0] + delta, center[1], center[2]),
        (center[0], center[1] + delta, center[2]),
        (center[0], center[1], center[2] + delta),
    )


def test_exact_initial_triangulations_cover_all_three_charts() -> None:
    assert outer.validate_initial_cover() == {"+++": 3, "++-": 5, "+-+": 6}


def test_initial_manifest_is_explicitly_open() -> None:
    summary = outer.verify_manifest(outer.initial_manifest(), allow_open=True)
    assert summary.roots == 14
    assert summary.open_leaves == 14
    with pytest.raises(AssertionError, match="unresolved open leaf"):
        outer.verify_manifest(outer.initial_manifest())


def test_exact_edge_split_preserves_structural_cover() -> None:
    manifest = outer.initial_manifest()
    manifest["roots"][0]["tree"] = {
        "split": {
            "edge": [0, 3],
            "ratio": "2/5",
            "children": [
                {"open": "left child"},
                {"open": "right child"},
            ],
        }
    }
    summary = outer.verify_manifest(manifest, allow_open=True)
    assert summary.splits == 1
    assert summary.open_leaves == 15


def test_committed_endpoint_terminal_encloses_a_nondegenerate_simplex() -> None:
    outer.verify_terminal(
        "+++",
        small_equal_shear_simplex(),
        endpoint_terminal(),
        replay=False,
        certifier=ROOT / "target/release/certify-unavoidable",
    )


def test_terminal_hash_binding_rejects_changed_reference() -> None:
    terminal = endpoint_terminal()
    terminal["input_sha256"] = "0" * 64
    with pytest.raises(AssertionError, match="input_sha256"):
        outer.verify_terminal(
            "+++",
            small_equal_shear_simplex(),
            terminal,
            replay=False,
            certifier=ROOT / "target/release/certify-unavoidable",
        )


def test_obstacle_boxes_must_enclose_entire_simplex() -> None:
    input_path = ROOT / endpoint_terminal()["input"]
    input_data = outer.load_json(input_path)
    far = copy.deepcopy(small_equal_shear_simplex())
    displacement = outer.q(Fraction(1, 10))
    far = tuple((vertex[0], vertex[1], vertex[2] + displacement) for vertex in far)
    with pytest.raises(AssertionError, match="y box"):
        outer.verify_route_enclosure("+++", far, input_data)


def test_pi_over_four_enclosure_is_tight_and_exact() -> None:
    low, high = outer.pi_over_four_interval()
    assert low < high
    assert high - low < Fraction(1, 10**40)
