import functools
import sys
from fractions import Fraction
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))

import s17_green_l1_upper_projection as projection  # noqa: E402


EXPECTED_TRANSCRIPT_SHA256 = (
    "9a1f9208b670e9ceabf46fa47e69b3b98dc80291280577e664997bc1387a0e3a"
)
EXPECTED_POLYNOMIAL_CASES = {
    "f_f": 4,
    "f_e": 4,
    "g_f_p13_3": 4,
    "g_e_p13_3": 4,
    "g_e_p13_0": 2,
    "hminus_f": 4,
    "hminus_e": 6,
    "hplus_e_p13_3": 4,
    "hplus_e_p13_0": 2,
}


@functools.lru_cache(maxsize=1)
def generated_certificate() -> dict:
    return projection.generate_certificate()


def quadratic_from_json(value: dict[str, str]) -> projection.Q:
    return projection.Q(
        Fraction(value["rational"]),
        Fraction(value["sqrt2"]),
    )


def test_exact_domain_bridges_have_the_claimed_signs() -> None:
    certificate = generated_certificate()
    cap = certificate["p13_branch_0_chart"]
    direct = certificate["direct_m_negative_fact"]

    assert cap["half_tangent_cap"] == "34/125"
    assert cap["cap_polynomial_value"] == {
        "rational": "37476/53125",
        "sqrt2": "-132752/265625",
    }
    assert quadratic_from_json(cap["cap_polynomial_value"]).sign() < 0
    assert Fraction(cap["half_tangent_cap"]) < projection.exact.TANGENT_LOWER
    assert cap["order_charts"] == [list(order) for order in projection.P13_ORDERS]
    assert direct["name"] == "t-1"
    assert direct["value"] == {"rational": "-5/17", "sqrt2": "2/17"}
    assert quadratic_from_json(direct["value"]).sign() < 0


def test_all_48_root_bernstein_chambers_have_the_required_exact_sign() -> None:
    certificate = generated_certificate()

    assert certificate["transcript_sha256"] == EXPECTED_TRANSCRIPT_SHA256
    assert certificate["root_chamber_count"] == 48
    assert len(certificate["chambers"]) == 48
    nonpositive_zeros = 0
    for chamber in certificate["chambers"]:
        maximum = quadratic_from_json(chamber["maximum_coefficient"])
        if chamber["required_sign"] == "negative":
            assert maximum.sign() < 0
        else:
            assert chamber["label"] == "hplus_e_p13_3"
            assert maximum.sign() <= 0
            nonpositive_zeros += maximum.sign() == 0
        assert all(power >= 0 for power in chamber["denominator_powers"])
        assert chamber["bernstein_coefficient_count"] == (
            (chamber["degrees"][0] + 1)
            * (chamber["degrees"][1] + 1)
            * (chamber["degrees"][2] + 1)
        )
    assert nonpositive_zeros == 2


def test_charts_cover_each_pinned_scalar_family() -> None:
    chambers = generated_certificate()["chambers"]

    standard_labels = set(projection.STRICT_STANDARD_LABELS) | {"hplus_e_p13_3"}
    for label in standard_labels:
        selected = [chamber for chamber in chambers if chamber["label"] == label]
        assert {tuple(chamber["order"]) for chamber in selected} == set(
            projection.exact.ORDERS
        )
        assert {chamber["chart"] for chamber in selected} == {"full_order_chamber"}
    for label in ("g_e_p13_0", "hplus_e_p13_0"):
        selected = [chamber for chamber in chambers if chamber["label"] == label]
        assert {tuple(chamber["order"]) for chamber in selected} == set(
            projection.P13_ORDERS
        )
        assert {chamber["chart"] for chamber in selected} == {"p13_branch_0_cap"}


def test_certificate_closes_the_44_case_owner_pruning_residual() -> None:
    certificate = generated_certificate()

    assert certificate["kind"] == "s17_green_l1_upper_projection_v1"
    assert certificate["status"] == "certified"
    assert certificate["theorem_scope"] == (
        "final 44 exact upper-L1 cases after owner-axis pruning"
    )
    assert certificate["relaxations"] == [
        "drop every p10 exclusion",
        "drop the second carrier's neighbour exclusion",
    ]
    assert certificate["input_exact_cases"] == 44
    assert certificate["direct_m_negative_cases"] == 10
    assert {
        label: family["exact_cases"]
        for label, family in certificate["polynomial_families"].items()
    } == EXPECTED_POLYNOMIAL_CASES
    assert certificate["polynomial_exact_cases"] == 34
    assert (
        certificate["direct_m_negative_cases"] + certificate["polynomial_exact_cases"]
        == certificate["input_exact_cases"]
    )
