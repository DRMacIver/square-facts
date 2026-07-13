import json
import sys
from pathlib import Path

import pytest

sys.path.append(str(Path(__file__).resolve().parents[1] / "scripts"))

from atlas_bound_sources import BoundSourceConfig, read_s_unavoidable_uppers


def make_config(tmp_path: Path) -> BoundSourceConfig:
    return BoundSourceConfig(
        scale=100,
        max_index=600,
        d_max=2,
        exact_d_max=2,
        atlas_path=tmp_path / "bounds.csv",
        s_atlas_path=tmp_path / "s_bounds.csv",
        cert_dir=tmp_path / "certs",
        sat_cert_dir=tmp_path / "sat",
        s_witness_manifest=tmp_path / "manifest.json",
        s_thresholds_path=tmp_path / "thresholds.csv",
        s_cert_dir=tmp_path / "s_certs",
        s_unavoidable_cert_dir=tmp_path / "unavoidable",
    )


def write_cert(tmp_path: Path, name: str, payload: dict) -> None:
    directory = tmp_path / "unavoidable"
    directory.mkdir(exist_ok=True)
    with (directory / name).open("w") as file:
        json.dump(payload, file)


def base_unweighted(**overrides) -> dict:
    payload = {
        "certificate_kind": "unavoidable_set_v1",
        "valid": True,
        "scale": 100,
        "strict_below_a_index": 199,
        "strict_below_b_index": 199,
        "upper_bound": 1,
    }
    payload.update(overrides)
    return payload


def base_weighted(**overrides) -> dict:
    payload = {
        "certificate_kind": "weighted_unavoidable_set_v1",
        "valid": True,
        "scale": 100,
        "strict_below_a_index": 460,
        "strict_below_b_index": 460,
        "upper_bound": 17,
        "denominator": 10000,
        "weight_numerator_total": 179900,
    }
    payload.update(overrides)
    return payload


def test_reads_unweighted_certificate(tmp_path: Path) -> None:
    write_cert(tmp_path, "one-point.json", base_unweighted())
    uppers, count = read_s_unavoidable_uppers(make_config(tmp_path))
    assert count == 1
    assert uppers[(199, 199)] == (1, "s_unavoidable:one-point.json")


def test_reads_weighted_certificate(tmp_path: Path) -> None:
    write_cert(tmp_path, "weighted.json", base_weighted())
    uppers, count = read_s_unavoidable_uppers(make_config(tmp_path))
    assert count == 1
    assert uppers[(460, 460)] == (17, "s_unavoidable:weighted.json")


def test_weighted_upper_bound_must_match_weight_totals(tmp_path: Path) -> None:
    write_cert(tmp_path, "bad-upper.json", base_weighted(upper_bound=16))
    with pytest.raises(SystemExit):
        read_s_unavoidable_uppers(make_config(tmp_path))


def test_weighted_requires_positive_denominator(tmp_path: Path) -> None:
    write_cert(tmp_path, "bad-denominator.json", base_weighted(denominator=0))
    with pytest.raises(SystemExit):
        read_s_unavoidable_uppers(make_config(tmp_path))


def test_unknown_kind_rejected(tmp_path: Path) -> None:
    write_cert(
        tmp_path, "unknown.json", base_unweighted(certificate_kind="mystery_v1")
    )
    with pytest.raises(SystemExit):
        read_s_unavoidable_uppers(make_config(tmp_path))


@pytest.mark.parametrize(
    "kind", ["conditional_unavoidable_set_v1", "halfplane_unavoidable_set_v1"]
)
def test_non_atlas_certificate_kind_skipped(tmp_path: Path, kind: str) -> None:
    write_cert(tmp_path, "conditional.json", base_unweighted(certificate_kind=kind))
    uppers, count = read_s_unavoidable_uppers(make_config(tmp_path))
    assert count == 0
    assert uppers == {}


def test_invalid_certificate_skipped(tmp_path: Path) -> None:
    write_cert(tmp_path, "invalid.json", base_weighted(valid=False))
    uppers, count = read_s_unavoidable_uppers(make_config(tmp_path))
    assert count == 0
    assert uppers == {}
