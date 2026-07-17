#!/usr/bin/env python3
"""Certify only the retained analytic deformed-Green outer packages.

Uniformly for ``0 <= delta <= 9/2000``, this checker certifies exactly four
geometric inputs:

* an L0 hole loses p1;
* an R2 hole loses p14;
* L0 excludes a closed co-hit square containing both p1 and p2;
* R2 excludes a closed co-hit square containing both p13 and p14.

The bottom L0 and doubleton arguments are the exact analytic transfer audit
from :mod:`s17_green_deformed_outer_packages`.  Exact central inversion of
the scaffold transfers those statements to R2 while enlarging the wall
distance to the already audited common range.  The upstream transfer routine
also evaluates some conservative preliminary inequalities for the other
outer chart; those values are neither serialized nor consumed here.

In particular this module does not import, run, or claim the R0/L2 projection
trees, their equal-orientation boundary scalar, or the scalar-ceiling result.
Replay is deterministic, exact, and solver-free.  This is a local proof
certificate, not an atlas bound source.
"""

from __future__ import annotations

import argparse
import contextlib
import functools
import hashlib
import json
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Iterator

import sympy as sp

import s17_green_deformed_outer_packages as production


KIND = "s17_green_deformed_outer_retained_v1"
ROOT = Path(__file__).resolve().parents[1]
DEFAULT_CERTIFICATE = (
    ROOT
    / "doc"
    / "certificates"
    / "s17-green-deformed-outer-retained.cert.json"
)
MAX_INCREMENT = Fraction(9, 2000)
DELTA = sp.Rational(MAX_INCREMENT.numerator, MAX_INCREMENT.denominator)


# Only these exact-transfer margins are proof inputs of the retained claims.
# The grouping records their role and prevents the certificate from silently
# acquiring the unrelated outer-chart preliminaries returned by the upstream
# audit.
RETAINED_MARGIN_GROUPS: dict[str, tuple[str, ...]] = {
    "uniform_deformation": (
        "deformation_t_floor",
        "deformation_u_cap",
        "deformation_eta_positive",
        "deformation_eta_cap",
        "deformed_defect_stays_long",
        "wall_distance_stays_below_one",
        "row_step_exceeds_shear",
        "wall_distance_exceeds_shear",
    ),
    "l0_loss": (
        "l0_e_axis_overlap",
        "l0_positive_m_overlap",
        "l0_negative_m_overlap",
        "l0_angle_derivative",
        "l0_angle_cap",
        "l0_bottom_support",
    ),
    "closed_doubleton": (
        "doubleton_angle_monotonicity",
        "doubleton_angle_cap",
        "doubleton_defect_below_wall_slack",
        "doubleton_positive_m_ratio",
        "doubleton_k_exceeds_wall_slack",
        "doubleton_concavity",
        "doubleton_negative_m",
    ),
}
RETAINED_MARGIN_NAMES = frozenset(
    name for names in RETAINED_MARGIN_GROUPS.values() for name in names
)
EXPECTED_UPSTREAM_AUXILIARY_COUNT = 7

CLAIMS = (
    "L0 hole implies p1 lost",
    "R2 hole implies p14 lost",
    "L0 hole excludes a closed co-hit square containing p1 and p2",
    "R2 hole excludes a closed co-hit square containing p13 and p14",
)


@contextlib.contextmanager
def installed_transfer_range() -> Iterator[None]:
    """Temporarily install the retained range in the upstream exact audit."""

    previous_increment = production.MAX_INCREMENT
    previous_delta = production.D
    try:
        production.MAX_INCREMENT = MAX_INCREMENT
        production.D = DELTA
        yield
    finally:
        production.MAX_INCREMENT = previous_increment
        production.D = previous_delta


@dataclass(frozen=True)
class RetainedAudit:
    exact: production.ExactAudit
    inversion: production.InversionAudit
    retained_margins: dict[str, dict[str, sp.Expr]]
    upstream_auxiliary_count: int


def run_retained_audit() -> RetainedAudit:
    """Run only the exact analytic transfer and symbolic inversion sources."""

    with installed_transfer_range():
        exact = production.audit_exact_transfer()
        inversion = production.audit_scaffold_inversion()

    available = set(exact.margins)
    if not RETAINED_MARGIN_NAMES.issubset(available):
        missing = sorted(RETAINED_MARGIN_NAMES - available)
        raise AssertionError(f"missing retained exact-transfer margins: {missing}")
    auxiliary = available - RETAINED_MARGIN_NAMES
    if len(auxiliary) != EXPECTED_UPSTREAM_AUXILIARY_COUNT:
        raise AssertionError("upstream exact-transfer margin inventory changed")

    retained = {
        group: {name: exact.margins[name] for name in names}
        for group, names in RETAINED_MARGIN_GROUPS.items()
    }
    if not all(
        production.positive(value)
        for margins in retained.values()
        for value in margins.values()
    ):
        raise AssertionError("retained exact-transfer margin is nonpositive")

    # Restrict the range-symbolic inversion output to the one top label and
    # one top closed co-hit transfer used by this certificate.
    assert inversion.point_mapping == tuple(reversed(range(16)))
    assert inversion.label_mapping["R2"] == "L0"
    assert inversion.owner_neighbour_mapping["R2"] == ((14, 15), (1, 0))
    assert inversion.cohit_mapping == ((13, 14), (2, 1))
    return RetainedAudit(exact, inversion, retained, len(auxiliary))


def _margin_record(margins: dict[str, sp.Expr]) -> dict[str, object]:
    return {
        "exact": {name: sp.sstr(value) for name, value in margins.items()},
        "decimal": {
            name: str(sp.N(value, 18)) for name, value in margins.items()
        },
    }


def _inversion_record(inversion: production.InversionAudit) -> dict[str, object]:
    return {
        "source": "s17_green_deformed_outer_packages.audit_scaffold_inversion",
        "centre": "(L/2,my+3*t/2)",
        "point_mapping": list(inversion.point_mapping),
        "top_wall_image": "y=-eta",
        "mapped_top_row_wall_distance": "my+eta",
        "retained_label_mapping": {"R2": inversion.label_mapping["R2"]},
        "retained_owner_neighbour_mapping": {
            "R2": [
                list(inversion.owner_neighbour_mapping["R2"][0]),
                list(inversion.owner_neighbour_mapping["R2"][1]),
            ]
        },
        "retained_closed_cohit_mapping": [
            list(inversion.cohit_mapping[0]),
            list(inversion.cohit_mapping[1]),
        ],
    }


def _evidence_transcript(
    exact_transfer: dict[str, object], inversion: dict[str, object]
) -> str:
    payload = json.dumps(
        {"exact_transfer": exact_transfer, "inversion": inversion},
        separators=(",", ":"),
        sort_keys=True,
    )
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()


@functools.cache
def generate_certificate() -> dict[str, object]:
    """Generate the compact deterministic retained-outer manifest."""

    audit = run_retained_audit()
    exact_transfer = {
        "source": "s17_green_deformed_outer_packages.audit_exact_transfer",
        "range_installed_locally": str(MAX_INCREMENT),
        "wall_distance_cap": sp.sstr(audit.exact.wall_distance_cap),
        "shear_cap": sp.sstr(audit.exact.shear_cap),
        "row_step_floor": sp.sstr(audit.exact.row_step_floor),
        "margin_groups": {
            group: _margin_record(margins)
            for group, margins in audit.retained_margins.items()
        },
        "serialized_margin_count": len(RETAINED_MARGIN_NAMES),
        "upstream_auxiliary_margins_serialized": False,
    }
    inversion = _inversion_record(audit.inversion)
    return {
        "kind": KIND,
        "status": "certified",
        "statement": {
            "deformation_interval": ["0", str(MAX_INCREMENT)],
            "hypotheses": (
                "F is a contained unit square, its interior avoids all 16 "
                "scaffold points, and F properly threads the named defect; "
                "every comparison square D is contained and interior-disjoint "
                "from F"
            ),
            "claims": list(CLAIMS),
        },
        "arithmetic": {
            "exact_field": "Q(sqrt(2)) with exact SymPy sign decisions",
            "floating_point_used_for_decisions": False,
            "normal_replay_solver_free": True,
            "optimizer_used": False,
        },
        "dependency_boundary": {
            "used": [
                "s17_green_deformed_outer_packages.audit_exact_transfer",
                "s17_green_deformed_outer_packages.audit_scaffold_inversion",
            ],
            "projection_tree_used": False,
            "boundary_scalar_used": False,
            "scalar_ceiling_used": False,
            "upstream_auxiliary_check_count": audit.upstream_auxiliary_count,
            "upstream_auxiliary_checks_are_not_claims": True,
        },
        "exact_transfer": exact_transfer,
        "exact_scaffold_inversion": inversion,
        "evidence_transcript_sha256": _evidence_transcript(
            exact_transfer, inversion
        ),
    }


def render_certificate(certificate: dict[str, object]) -> str:
    return json.dumps(certificate, indent=2, sort_keys=True) + "\n"


def certificate_sha256(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


@dataclass(frozen=True)
class ReplaySummary:
    retained_margin_count: int
    minimum_uniform_margin: float
    minimum_l0_margin: float
    minimum_doubleton_margin: float
    upstream_auxiliary_count: int
    evidence_transcript_sha256: str
    certificate_sha256: str


def replay_certificate(path: Path = DEFAULT_CERTIFICATE) -> ReplaySummary:
    """Regenerate and compare the retained manifest byte for byte."""

    recorded_text = path.read_text(encoding="utf-8")
    recorded = json.loads(recorded_text)
    if recorded.get("kind") != KIND or recorded.get("status") != "certified":
        raise AssertionError("unexpected retained outer certificate")
    regenerated = generate_certificate()
    regenerated_text = render_certificate(regenerated)
    if recorded_text != regenerated_text:
        raise AssertionError(f"certificate replay differs from {path}")
    if recorded.get("statement") != regenerated["statement"]:
        raise AssertionError("retained outer statement mismatch")

    dependency = recorded.get("dependency_boundary")
    if not isinstance(dependency, dict) or any(
        dependency.get(name) is not False
        for name in (
            "projection_tree_used",
            "boundary_scalar_used",
            "scalar_ceiling_used",
        )
    ):
        raise AssertionError("retained certificate crossed its dependency boundary")

    audit = run_retained_audit()
    minima = {
        group: min(float(sp.N(value, 18)) for value in margins.values())
        for group, margins in audit.retained_margins.items()
    }
    if min(minima.values()) <= 0.0:
        raise AssertionError("retained certificate has a nonpositive margin")
    transcript = _evidence_transcript(
        regenerated["exact_transfer"], regenerated["exact_scaffold_inversion"]
    )
    if recorded.get("evidence_transcript_sha256") != transcript:
        raise AssertionError("retained evidence transcript mismatch")
    return ReplaySummary(
        retained_margin_count=len(RETAINED_MARGIN_NAMES),
        minimum_uniform_margin=minima["uniform_deformation"],
        minimum_l0_margin=minima["l0_loss"],
        minimum_doubleton_margin=minima["closed_doubleton"],
        upstream_auxiliary_count=audit.upstream_auxiliary_count,
        evidence_transcript_sha256=transcript,
        certificate_sha256=certificate_sha256(regenerated_text),
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", type=Path, default=DEFAULT_CERTIFICATE)
    parser.add_argument(
        "--write-certificate",
        action="store_true",
        help="regenerate and write --certificate instead of replaying it",
    )
    args = parser.parse_args()
    if args.write_certificate:
        text = render_certificate(generate_certificate())
        args.certificate.parent.mkdir(parents=True, exist_ok=True)
        args.certificate.write_text(text, encoding="utf-8", newline="\n")
        print(f"wrote {args.certificate} sha256={certificate_sha256(text)}")
        return
    summary = replay_certificate(args.certificate)
    print(
        "retained analytic deformed Green outer packages: PASS "
        f"delta=[0,{MAX_INCREMENT}] "
        f"margins={summary.retained_margin_count} "
        f"minimum_uniform={summary.minimum_uniform_margin:.12g} "
        f"minimum_L0={summary.minimum_l0_margin:.12g} "
        f"minimum_doubleton={summary.minimum_doubleton_margin:.12g} "
        "projection_scalar_used=false "
        f"sha256={summary.certificate_sha256}"
    )


if __name__ == "__main__":
    main()
