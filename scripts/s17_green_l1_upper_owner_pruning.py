#!/usr/bin/env python3
"""Analytic owner-axis pruning for the upper Green ``L1`` domino.

The structural Bernstein certificate in
:mod:`s17_green_l1_upper_pruning` leaves 80 exact branches.  This checker
applies three elementary geometric observations before any remaining
trigonometric certification.

First, let the singleton-square centres be

``c_A=a_0`` and ``c_D=q+d_0``, where ``0`` is strictly inside ``A`` and
``q=(-u,-t)`` is strictly inside ``D``.  If their separating owner axis is
``v`` with sign ``sigma``, then

``sigma*(c_D-c_A).v >= h_A(v)+h_D(v)``.

Strict interior containment gives
``sigma*(d_0-a_0).v < h_A(v)+h_D(v)``, so necessarily

``sigma*q.v > 0``.                                                   (1)

Since ``q.f=-u*cos(phi)-t*sin(phi)<0`` and likewise ``q.g<0``, positive
``f`` and ``g`` branches are impossible.  On ``m``, (1) says that the
positive branch requires ``u*sin(phi)-t*cos(phi)>0``.

Second, ``p13=q+(1,0)``.  If ``p13`` escapes ``A`` through branch 3 while
the ``A--D`` separator is positive on ``m``, strict owner support gives

``1 < (p13-q).(-m) = sin(phi)``,

which is impossible.  The companion branch-0/negative-``f`` ordering gives
``1<cos(phi)`` and is equally impossible.

The only positive-``m`` cases not covered by that unit-neighbour argument
have ``p13`` branch 0.  Their carrier box and branch inequality require

``a*cos(phi)-t*sin(phi) >= 0``,

whereas (1) requires ``u*sin(phi)-t*cos(phi)>0``.  These angular conditions
would imply both ``tan(phi)<=a/t`` and ``tan(phi)>t/u``.  They are disjoint
because this checker verifies exactly that ``t^2>a*u`` in ``Q(sqrt(2))``.

Finally, the already-certified weak-family theorem removes the surviving
positive-``h`` branches with ``F--A`` axis ``f`` and ``p13`` branch 3.

The five disjoint eliminations remove 36 of the 80 structurally surviving
branches and leave 44.  This is a document-proof checker, not an atlas bound
source.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from dataclasses import asdict, dataclass
from typing import Any

import s17_green_l1_upper_pruning as structural
import s17_green_l1_upper_weak as exact


KIND = "s17_green_l1_upper_owner_pruning_v1"


@dataclass(frozen=True, order=True)
class Case:
    fa_axis: str
    p13_escape: int
    p10_escape: int
    p8_escape: int
    d_escape: str
    ad_axis: str
    ad_sign: int


def structural_survivors() -> tuple[Case, ...]:
    cases = tuple(
        Case(*combination, d_escape, ad_axis, ad_sign)
        for combination in structural.SURVIVORS
        for d_escape, ad_axis, ad_sign in itertools.product(
            ("C", "D"), ("f", "m", "g", "h"), (-1, 1)
        )
    )
    assert len(cases) == 80
    return cases


def elimination(case: Case) -> str | None:
    if case.ad_axis in ("f", "g") and case.ad_sign == 1:
        return "owner_sign_f_or_g_positive"
    if case.ad_axis == "m" and case.ad_sign == 1 and case.p13_escape == 3:
        return "unit_neighbour_m_positive_p13_3"
    if case.ad_axis == "m" and case.ad_sign == 1 and case.p13_escape == 0:
        return "angle_incompatible_m_positive_p13_0"
    if case.ad_axis == "f" and case.ad_sign == -1 and case.p13_escape == 0:
        return "unit_neighbour_f_negative_p13_0"
    if (
        case.fa_axis == "f"
        and case.ad_axis == "h"
        and case.ad_sign == 1
        and case.p13_escape == 3
    ):
        return "prior_weak_h_positive_family"
    return None


def remaining_family(case: Case) -> str:
    if case.ad_axis == "m" and case.ad_sign == -1:
        return "m_negative"
    if case.ad_axis == "f" and case.ad_sign == -1:
        assert case.p13_escape == 3
        return "f_negative_p13_3"
    if case.ad_axis == "g" and case.ad_sign == -1:
        return "g_negative"
    if case.ad_axis == "h" and case.ad_sign == -1:
        return "h_negative"
    if case.ad_axis == "h" and case.ad_sign == 1:
        return "h_positive_fa_e"
    raise AssertionError(case)


def generate_certificate() -> dict[str, Any]:
    exact.validate_angle_domain()
    cases = structural_survivors()
    eliminated: dict[str, list[Case]] = {}
    remaining: dict[str, list[Case]] = {}
    for case in cases:
        reason = elimination(case)
        if reason is None:
            remaining.setdefault(remaining_family(case), []).append(case)
        else:
            eliminated.setdefault(reason, []).append(case)

    expected_eliminations = {
        "owner_sign_f_or_g_positive": 20,
        "unit_neighbour_m_positive_p13_3": 8,
        "angle_incompatible_m_positive_p13_0": 2,
        "unit_neighbour_f_negative_p13_0": 2,
        "prior_weak_h_positive_family": 4,
    }
    expected_remaining = {
        "m_negative": 10,
        "f_negative_p13_3": 8,
        "g_negative": 10,
        "h_negative": 10,
        "h_positive_fa_e": 6,
    }
    assert {name: len(group) for name, group in eliminated.items()} == (
        expected_eliminations
    )
    assert {name: len(group) for name, group in remaining.items()} == (
        expected_remaining
    )

    angle_gap = exact.T * exact.T - exact.A * exact.U
    assert exact.U.sign() > 0
    assert exact.T.sign() > 0
    assert exact.A.sign() > 0
    assert angle_gap.sign() > 0

    transcript = hashlib.sha256()
    for case in cases:
        transcript.update(
            (
                "|".join(map(str, asdict(case).values()))
                + "|"
                + (elimination(case) or remaining_family(case))
                + "\n"
            ).encode()
        )
    transcript.update(("t2-au|" + angle_gap.transcript_text() + "\n").encode())

    return {
        "kind": KIND,
        "status": "certified",
        "input_exact_cases": len(cases),
        "exact_angle_fact": {
            "name": "t^2-a*u",
            "value": angle_gap.as_json(),
            "value_float": angle_gap.to_float(),
            "sign": angle_gap.sign(),
        },
        "eliminated_families": {
            name: {
                "exact_cases": len(group),
                "cases": [asdict(case) for case in group],
            }
            for name, group in eliminated.items()
        },
        "eliminated_exact_cases": sum(map(len, eliminated.values())),
        "remaining_families": {
            name: {
                "exact_cases": len(group),
                "cases": [asdict(case) for case in group],
            }
            for name, group in remaining.items()
        },
        "remaining_exact_cases": sum(map(len, remaining.values())),
        "transcript_sha256": transcript.hexdigest(),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--format", choices=("text", "json"), default="text")
    args = parser.parse_args()
    certificate = generate_certificate()
    if args.format == "json":
        print(json.dumps(certificate, indent=2, sort_keys=True))
        return
    print(
        "Green upper-L1 owner-axis pruning certificate: PASS "
        f"exact_cases={certificate['input_exact_cases']}->"
        f"{certificate['remaining_exact_cases']} "
        f"families={len(certificate['eliminated_families'])} "
        f"sha256={certificate['transcript_sha256']}"
    )


if __name__ == "__main__":
    main()
