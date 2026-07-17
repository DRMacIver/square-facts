from __future__ import annotations

import functools
import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path

import pytest


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_upper_middle_correlated_range as correlated  # noqa: E402
import s17_green_upper_middle_perturbation as base  # noqa: E402


EXPECTED_CERTIFICATE_SHA256 = (
    "a1f850427ace6a6ca1b2afdd10643003a969865028bff45da8206ef31c83e330"
)
EXPECTED_TRANSCRIPT_SHA256 = (
    "8bd67ea28e26eba4d276ad19dbca467e3f7669d8db5eb8f9da388b6e281c48c6"
)
EXPECTED_PROJECTION_TRANSCRIPTS = (
    "da19f4db8cd74769bab5f58903345438195adef84d683ab549c28c6ce5609a8e",
    "9225b3d27bb1a0a439d51df98b5a00d09ef44744a8dd0865e261450b3598983c",
    "1af4145f3e710ea78a1434486ffc5b463913ca21ce082bb5fdf56968269da449",
    "9d0adb2a20fe345f8718ed9eb840d92a0c511252bb9ecfb2a6b14fa2b27a939a",
    "f711976a7f21ac8d017b56f43b10fe690a6e4d9cc6bd25ecef1aca85ccd8050c",
    "7cac37fca31516ab6c6ae25b22397ad1b4767ab584a0e5e949620d95cdf1cd86",
    "231a5c2138eb67830d81cc980e7371881bbfb76b05c82477d3a732badb77fc1c",
    "1232b8c8831b628c06ea1bd94e6dcdaeaec3a4187fc6a48e7e659512dc40cc67",
    "67b5184acb7cf26d44ffdd6155573eb8a1fa3bd37b4b2364a801ef31a1099c53",
    "32452a8aaabada53315356b1be8b0060e81427eefa6d5bb3eaa7c9d479f03340",
    "d7d1c4dbf3fb99fc1bb8801cc5bf4bd5b8b84e7a7395157d246846cdee5af7e9",
    "a81fd6ca840329704b597c3910b559e0674b183a76106aad731c1ebde07c0b80",
    "c6f278cedbfd84f44ac778c515357d900283559b1a4d4cef4409c7bf17e69d7f",
    "e1475b3b638227bc66cdb59e1e3c740b4eceb7448b379f1dad401ff1aa70fbdd",
    "33e9620751505c35f4c2d6851e13ce533a74b7770d4b4c07caf490f6e73d7335",
    "f98587db802e5ea75e8130215819726673b244eb8cac19bdcaec827174a333fb",
    "216bf5bbcbc258f708533999b2e373a3948f1b6eb766a37ce22edfb7409f277b",
    "f9c76656c9bfe5920a57876c780d9780882274a973dd5c7effeb47728d73d155",
    "d2f7f1c652c2b3f6a4c09ddabc39015c1c804e317025f53a0406c7464989f0f1",
    "8e60686a7c2508641f703e20943af86013054bcf7b8032ce1c0d1e70ca48f10b",
    "77689c7c4a8262a504ebaef41ff65e88182a176f29dd7bab0540d4420f5ef875",
    "78fe26530ee8788620b41d6b78709fb98320e3c7ea711a36f62e3e3e288b0d12",
    "e74367631388564e88fe6f96d75b15a4f45f49182f4f93fd2527f23cf6f8d4b1",
    "5340aec27dc28261e67e653d01e786bffc60f7d4156a19907db6749d70a08eae",
    "bb206c8dcbe23fe2d92129dd31a6f45dd2bfe366c8502b155f141f9b718d569c",
    "021f3241fe864930cb7a458284491882ee181e17d6c97c9f60d74e39b48a5e4d",
    "ba189cda3feeec2a5c920ea3d53e7b936d40f3b93898b0a7b2d13e1955875699",
    "e8a6a996210592bafc5cb60e81a3dfa2e8567788e950c040fd85a706583427cc",
)


@functools.lru_cache(maxsize=1)
def replayed_certificate() -> correlated.ReplaySummary:
    return correlated.replay_certificate()


def quadratic_from_record(record: dict[str, object]) -> correlated.Q:
    exact = record["exact"]
    assert isinstance(exact, dict)
    return correlated.Q(
        Fraction(exact["rational"]),
        Fraction(exact["sqrt2"]),
    )


def exact_q(record: dict[str, str]) -> correlated.Q:
    return correlated.Q(Fraction(record["rational"]), Fraction(record["sqrt2"]))


def test_twenty_eight_exact_slabs_cover_the_full_range_and_restore_the_kernel() -> None:
    assert correlated.OUTER_CEILING_INCREMENT == Fraction(
        712_759_441, 500_000_000_000
    )
    assert correlated.MAX_INCREMENT == Fraction(1, 200)
    assert correlated.SLAB_ENDPOINTS == (
        Fraction(0),
        Fraction(1, 5000),
        Fraction(1, 2500),
        Fraction(3, 5000),
        Fraction(1, 1250),
        Fraction(1, 1000),
        Fraction(3, 2500),
        Fraction(7, 5000),
        Fraction(712_759_441, 500_000_000_000),
        Fraction(3, 2000),
        Fraction(17, 10000),
        Fraction(481, 250000),
        Fraction(21, 10000),
        Fraction(23, 10000),
        Fraction(1, 400),
        Fraction(27, 10000),
        Fraction(29, 10000),
        Fraction(3, 1000),
        Fraction(31, 10000),
        Fraction(2, 625),
        Fraction(33, 10000),
        Fraction(17, 5000),
        Fraction(7, 2000),
        Fraction(19, 5000),
        Fraction(1, 250),
        Fraction(17, 4000),
        Fraction(9, 2000),
        Fraction(19, 4000),
        Fraction(1, 200),
    )
    partition = correlated.audit_exact_slab_partition()
    assert partition["slab_endpoints"] == [
        "0",
        "1/5000",
        "1/2500",
        "3/5000",
        "1/1250",
        "1/1000",
        "3/2500",
        "7/5000",
        "712759441/500000000000",
        "3/2000",
        "17/10000",
        "481/250000",
        "21/10000",
        "23/10000",
        "1/400",
        "27/10000",
        "29/10000",
        "3/1000",
        "31/10000",
        "2/625",
        "33/10000",
        "17/5000",
        "7/2000",
        "19/5000",
        "1/250",
        "17/4000",
        "9/2000",
        "19/4000",
        "1/200",
    ]
    assert partition["sqrt_bracket"] == {
        "construction": (
            "exact integer bisection in Q(sqrt(2)); no floating-point seed"
        ),
        "decimal_places": 40,
        "width": "1/10000000000000000000000000000000000000000",
    }

    endpoints = partition["endpoint_brackets"]
    assert isinstance(endpoints, list) and len(endpoints) == 29
    width = correlated.Q(Fraction(1, 10**40))
    for endpoint in endpoints:
        p_squared = exact_q(endpoint["p_squared"])
        p = endpoint["p"]
        lower = exact_q(p["lower"])
        upper = exact_q(p["upper"])
        assert upper - lower == width
        assert (p_squared - lower * lower).sign() >= 0
        assert (upper * upper - p_squared).sign() > 0

    original = (base.DELTA, base.T, base.U, base.A, base.MX, base.Y0)
    for index in range(28):
        slab = correlated.slab_constants(index)
        assert slab.lower == correlated.SLAB_ENDPOINTS[index]
        assert slab.upper == correlated.SLAB_ENDPOINTS[index + 1]
        with correlated.installed_projection_slab(index):
            assert (base.DELTA, base.T, base.U, base.A, base.MX, base.Y0) == (
                slab.upper,
                slab.T,
                slab.U,
                slab.A,
                slab.MX,
                slab.Y0,
            )
        assert (base.DELTA, base.T, base.U, base.A, base.MX, base.Y0) == original


def test_angle_and_wall_correlations_are_exactly_audited() -> None:
    symbolic = correlated.audit_symbolic_correlations()
    assert symbolic["derivative"] == (
        "dF_z/dw=(1-z^2)(1-w/p)/2+z(1+w/p)>0 "
        "for -1<w<0 and 0<z<1"
    )
    assert symbolic["p13_cap_derivative"] == (
        "dG_z/dw=(1-z^2)/2-z-((1-z^2)/2+z)*w/p"
    )
    wall = correlated.audit_wall_monotonicity()
    assert wall["target_derivatives_with_respect_to_Y0"] == {
        "f_f": "s_a",
        "f_e": "q_fa*s_a",
        "g_f_p13_3": "s_d",
        "g_e_p13_3": "q_fa*s_d",
        "g_e_p13_0": "s_d",
        "hminus_f": "0",
        "hminus_e": "0",
        "hplus_e_p13_0": "0",
    }
    assert wall["conclusion"] == (
        "every projection target at the R1 wall is at most its value "
        "at the corresponding L1 wall"
    )

    original_delta = base.DELTA
    with correlated.installed_range():
        angle = correlated.audit_correlated_angle_domain()
        assert base.DELTA == Fraction(1, 200)
    assert base.DELTA == original_delta
    discarded = angle["discarded_independent_box"]
    for name in ("lower_endpoint", "upper_endpoint"):
        lower = discarded[name]["lower"]
        assert quadratic_from_record(lower).sign() < 0
    for interval in angle["remaining_interval_checks"].values():
        assert quadratic_from_record(interval["lower"]).sign() > 0
    cap = angle["p13_cap_correlation"]
    assert cap["cap"] == "34/125"
    assert Fraction(cap["positive_constant_term"]) > 0
    assert Fraction(cap["positive_negative_w_coefficient"]) > 0
    assert quadratic_from_record(cap["minimum_at_delta_zero"]).sign() > 0


def test_recorded_manifest_is_compact_exact_and_solver_free() -> None:
    path = correlated.DEFAULT_CERTIFICATE
    recorded = json.loads(path.read_text(encoding="utf-8"))
    assert path.stat().st_size < 145_000
    assert recorded["kind"] == correlated.KIND
    assert recorded["status"] == "certified"
    assert recorded["delta_interval"] == [
        "0",
        "1/200",
    ]
    assert recorded["shared_target_changed"] is False
    assert recorded["replay_prefix_dependency"] == {
        "artifact": correlated.PREFIX_CERTIFICATE.name,
        "delta_interval": ["0", "9/2000"],
        "certificate_sha256": correlated.PREFIX_CERTIFICATE_SHA256,
        "projection_slab_count": 26,
        "projection_slabs_canonical_bytes": 73_267,
        "projection_slabs_sha256": correlated.PREFIX_SLAB_SHA256,
        "appended_slabs_regenerated": [26, 27],
        "full_regeneration_command": (
            "scripts/s17_green_upper_middle_correlated_range.py "
            "--write-certificate"
        ),
    }
    assert (
        hashlib.sha256(correlated.PREFIX_CERTIFICATE.read_bytes()).hexdigest()
        == correlated.PREFIX_CERTIFICATE_SHA256
    )
    assert recorded["arithmetic"] == {
        "branch_decisions": (
            "exact Q(sqrt(2)) intervals and rational Bernstein conversion"
        ),
        "floating_point_used_for_decisions": False,
        "normal_replay_solver_free": True,
        "optimizer_used": False,
        "square_root_endpoints": "exact integer bisection in Q(sqrt(2))",
        "symbolic_identities": "exact SymPy polynomial simplification",
        "worker_import_guard": ["numpy", "scipy"],
    }
    strict = recorded["strict_certificates"]
    assert strict["structural"]["charts"] == 38
    slabs = strict["projection_slabs"]
    assert len(slabs) == 28
    assert tuple(slab["audit"]["transcript_sha256"] for slab in slabs) == (
        EXPECTED_PROJECTION_TRANSCRIPTS
    )
    for index, slab in enumerate(slabs):
        assert slab["slab_index"] == index
        assert slab["delta_interval"] == [
            str(correlated.SLAB_ENDPOINTS[index]),
            str(correlated.SLAB_ENDPOINTS[index + 1]),
        ]
        audit = slab["audit"]
        assert audit["charts"] == audit["negative_charts"] == 42
        assert audit["zero_charts"] == 0
        assert quadratic_from_record(audit["largest_upper"]).sign() < 0
        for key in ("weak_p_support", "weak_contradiction"):
            weak = slab[key]
            assert weak["charts"] == weak["negative_charts"] == 6
            assert weak["zero_charts"] == 0
            assert quadratic_from_record(weak["largest_upper"]).sign() < 0


def test_solver_free_replay_is_byte_for_byte_deterministic() -> None:
    correlated.generate_certificate.cache_clear()
    original = (base.DELTA, base.T, base.U, base.A, base.MX, base.Y0)
    summary = replayed_certificate()
    assert (base.DELTA, base.T, base.U, base.A, base.MX, base.Y0) == original
    assert summary.projection_slabs == 28
    assert summary.projection_chart_replays == 1176
    assert summary.structural_charts == 38
    assert summary.weak_charts == 336
    assert summary.minimum_strict_margin > 0.020
    assert summary.transcript_sha256 == EXPECTED_TRANSCRIPT_SHA256
    assert summary.certificate_sha256 == EXPECTED_CERTIFICATE_SHA256
    assert (
        hashlib.sha256(correlated.DEFAULT_CERTIFICATE.read_bytes()).hexdigest()
        == EXPECTED_CERTIFICATE_SHA256
    )


def test_replay_rejects_a_tampered_manifest(tmp_path: Path) -> None:
    recorded = json.loads(correlated.DEFAULT_CERTIFICATE.read_text())
    recorded["replay_prefix_dependency"]["projection_slabs_sha256"] = "0" * 64
    tampered = tmp_path / "tampered-upper-middle-range.cert.json"
    tampered.write_text(correlated.render_certificate(recorded))
    with pytest.raises(AssertionError, match="prefix dependency changed"):
        correlated.replay_certificate(tampered)
