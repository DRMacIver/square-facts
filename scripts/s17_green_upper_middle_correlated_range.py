#!/usr/bin/env python3
"""Certify the retained Green upper-middle clauses beyond the box plateau.

The production upper-middle checker deliberately gives ``a=1-u`` and ``t``
independent interval occurrences.  That is harmless at the currently promoted
target, but its lower threaded-angle boundary becomes inconclusive near
``delta=1.31146e-5``.  The failure is artificial: on the actual scaffold

``w=w0+delta, p=sqrt(2-w^2), t=(p-w)/2, u=(p+w)/2, a=1-u``.

For a half-angle tangent ``z`` the threaded boundary polynomial is

``F_z=(a+1)z^2-2tz+(1-a)``.

On ``-1<w<0`` and ``0<z<1`` its exact derivative is

``F_z'=(1-z^2)(1-w/p)/2 + z(1+w/p) > 0``.

Thus both fixed outer tangent endpoints become *more* exterior as the
scaffold is deformed.  This checker retains that exact correlation for the
two affected scalar signs, while reusing the original exact
``Q(sqrt(2))`` interval--Bernstein replay for every other branch.  The latter
still closes with comfortable margins through ``delta=1/10000``.

The shared promoted target is not changed.  This is a local theorem checker,
not an atlas source.
"""

from __future__ import annotations

import argparse
import contextlib
import functools
import hashlib
import json
import subprocess
import sys
from fractions import Fraction
from pathlib import Path
from typing import Iterator

import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

import s17_green_upper_middle_perturbation as base  # noqa: E402


Q = base.Q
Interval = base.Interval
MAX_INCREMENT = Fraction(1, 10_000)
KIND = "s17_green_upper_middle_correlated_range_v1"
THEOREM_SCOPE = (
    f"bottom-anchored deformed Green scaffold for 0 <= delta <= "
    f"{MAX_INCREMENT}; L1 upper loss and R1 upper loss"
)


def _range_constants(delta: Fraction) -> dict[str, object]:
    """Return the original safe intervals at a separately chosen range."""

    return {
        "DELTA": delta,
        "T": Interval(base.T0 - delta, base.T0),
        "U": Interval(base.U0, base.U0 + delta),
        "A": Interval(base.A0 - delta, base.A0),
        "MX": Interval(base.MX0, base.MX0 + delta * Fraction(1, 2)),
        "Y0": Interval(base.Y00, base.Y00 + 4 * delta),
    }


@contextlib.contextmanager
def installed_range(delta: Fraction = MAX_INCREMENT) -> Iterator[None]:
    """Temporarily install a range without changing the shared target.

    The underlying checker predates a parameter object and reads six module
    constants.  Keeping their replacement in one exception-safe context makes
    the widened theorem replay isolated and leaves the production certificate
    byte-for-byte unchanged.
    """

    replacements = _range_constants(delta)
    previous = {name: getattr(base, name) for name in replacements}
    try:
        for name, value in replacements.items():
            setattr(base, name, value)
        yield
    finally:
        for name, value in previous.items():
            setattr(base, name, value)


def audit_symbolic_correlations() -> dict[str, str]:
    """Verify the scaffold identities used to cross the old scalar ceiling."""

    w, z = sp.symbols("w z", real=True)
    p = sp.sqrt(2 - w**2)
    t = (p - w) / 2
    u = (p + w) / 2
    a = 1 - u
    boundary = (a + 1) * z**2 - 2 * t * z + (1 - a)
    derivative = (1 - z**2) * (1 - w / p) / 2 + z * (1 + w / p)

    assert sp.simplify(sp.diff(boundary, w) - derivative) == 0
    assert sp.simplify(t**2 + u**2 - 1) == 0
    assert sp.simplify(t**2 - a * u - a) == 0

    return {
        "scaffold": (
            "p=sqrt(2-w^2), t=(p-w)/2, u=(p+w)/2, a=1-u"
        ),
        "boundary": "F_z=(a+1)z^2-2tz+(1-a)",
        "derivative": (
            "dF_z/dw=(1-z^2)(1-w/p)/2+z(1+w/p)>0 "
            "for -1<w<0 and 0<z<1"
        ),
        "owner_identity": "t^2-a*u=a>0",
    }


def _boundary_value(z: Fraction) -> Interval:
    return (base.A + 1) * (z * z) - base.T * (2 * z) + (1 - base.A)


def audit_correlated_angle_domain() -> dict[str, object]:
    """Certify the threaded tangent chart with the true scaffold correlation."""

    symbolic = audit_symbolic_correlations()
    endpoint_checks = base.endpoint.validate_angle_domain()
    lower_z = base.endpoint.TANGENT_LOWER
    upper_z = base.endpoint.TANGENT_UPPER
    assert 0 < lower_z < 1
    assert 0 < upper_z < 1
    assert endpoint_checks.lower_value.sign() > 0
    assert endpoint_checks.upper_value.sign() > 0

    w0 = base.U0 - base.T0
    w1 = w0 + base.DELTA
    assert (w0 + 1).sign() > 0
    assert w1.sign() < 0
    # Hence p^2-w^2=2(1-w^2)>0 and p>|w| throughout.  Both summands in
    # the displayed derivative are strictly positive at either outer z.
    assert (1 - w0 * w0).sign() > 0
    assert (1 - w1 * w1).sign() > 0

    independent_lower = _boundary_value(lower_z)
    independent_upper = _boundary_value(upper_z)
    # Pin that this is genuinely a correlation repair: the old independent
    # coefficient box is already inconclusive at this range.
    assert independent_lower.lo.sign() < 0
    assert independent_upper.lo.sign() < 0

    interior = -_boundary_value(Fraction(3, 5))
    p13 = -(
        base.A * (1 - base.P13_CAP * base.P13_CAP)
        - base.T * (2 * base.P13_CAP)
    )
    one_minus_t = 1 - base.T
    owner_identity_box = base.T * base.T - base.A * base.U
    for name, check in (
        ("threaded interior inside", interior),
        ("p13 cap negative", p13),
        ("1-t", one_minus_t),
        ("t^2-a*u box", owner_identity_box),
    ):
        if check.lo.sign() <= 0:
            raise AssertionError((name, check))

    return {
        "symbolic_identities": symbolic,
        "w_interval": {
            "lower": base.quadratic_record(w0),
            "upper": base.quadratic_record(w1),
            "strictly_inside": [-1, 0],
        },
        "outer_tangent_endpoints": {
            "lower_z": str(lower_z),
            "upper_z": str(upper_z),
            "endpoint_lower_value": base.quadratic_record(
                endpoint_checks.lower_value
            ),
            "endpoint_upper_value": base.quadratic_record(
                endpoint_checks.upper_value
            ),
            "monotonicity": "strictly increasing in delta",
        },
        "discarded_independent_box": {
            "lower_endpoint": base.interval_record(independent_lower),
            "upper_endpoint": base.interval_record(independent_upper),
            "purpose": "diagnostic only; lower endpoints are negative",
        },
        "remaining_interval_checks": {
            "threaded_interior_inside": base.interval_record(interior),
            "p13_cap_negative": base.interval_record(p13),
            "one_minus_t": base.interval_record(one_minus_t),
            "owner_identity_box": base.interval_record(owner_identity_box),
        },
    }


def _audit_record(audit: base.UpperAudit) -> dict[str, object]:
    return {
        "charts": audit.count,
        "largest_upper": base.quadratic_record(audit.largest_upper),
        "negative_charts": audit.negative_count,
        "zero_charts": audit.zero_count,
        "transcript_sha256": audit.transcript_sha256,
    }


def _worker_payload(family: str) -> dict[str, object]:
    """Run one memory-intensive exact fold in the installed range."""

    with installed_range():
        if family == "structural":
            return {"structural": _audit_record(base.audit_structural())}
        if family == "weak":
            weak_p, weak_sum = base.audit_weak()
            return {
                "weak_p_support": _audit_record(weak_p),
                "weak_contradiction": _audit_record(weak_sum),
            }
        if family == "projection":
            return {"projection": _audit_record(base.audit_strict_projection())}
    raise ValueError(family)


def _run_worker(family: str) -> dict[str, object]:
    """Isolate exact polynomial folds so Python releases their peak memory."""

    completed = subprocess.run(
        [sys.executable, str(Path(__file__).resolve()), "--worker", family],
        check=True,
        capture_output=True,
        text=True,
    )
    payload = json.loads(completed.stdout)
    if not isinstance(payload, dict):
        raise TypeError(type(payload))
    return payload


def _q_from_record(record: dict[str, object]) -> Q:
    exact = record["exact"]
    if not isinstance(exact, dict):
        raise TypeError(type(exact))
    return Q(Fraction(exact["rational"]), Fraction(exact["sqrt2"]))


@functools.lru_cache(maxsize=1)
def generate_certificate() -> dict[str, object]:
    """Generate the widened exact local upper-middle certificate."""

    # These exact rational polynomial folds have large, disjoint temporary
    # tensors.  Run them before populating the endpoint-checker caches in this
    # process, and isolate them so every tensor is released between families.
    strict_records: dict[str, object] = {}
    for family in ("projection", "structural", "weak"):
        strict_records.update(_run_worker(family))

    with installed_range():
        deformation = base.audit_deformation_and_first_separator()
        angle_domain = audit_correlated_angle_domain()
        owner_pruning = base.audit_owner_pruning_ledger()
        nonstrict = base.audit_nonstrict_endpoint()
        hplus_identities = base.audit_hplus_identities()

    transcript = hashlib.sha256()
    transcript.update(f"kind|{KIND}\ndelta|{MAX_INCREMENT}\n".encode())
    transcript.update(
        (
            "angle-monotonicity|"
            + str(angle_domain["symbolic_identities"]["derivative"])
            + "\n"
        ).encode()
    )
    transcript_records = (
        ("structural", strict_records["structural"]),
        ("weak-p", strict_records["weak_p_support"]),
        ("weak-sum", strict_records["weak_contradiction"]),
        ("projection", strict_records["projection"]),
        ("endpoint-hplus", _audit_record(nonstrict)),
    )
    for family, audit in transcript_records:
        if not isinstance(audit, dict):
            raise TypeError(type(audit))
        largest = _q_from_record(audit["largest_upper"])
        transcript.update(
            (
                f"{family}|{audit['charts']}|{audit['negative_charts']}|"
                f"{audit['zero_charts']}|{largest.transcript_text()}|"
                f"{audit['transcript_sha256']}\n"
            ).encode()
        )
    transcript.update(
        (
            "owner-pruning|"
            + str(owner_pruning["input_exact_cases"])
            + "|"
            + str(owner_pruning["eliminated_exact_cases"])
            + "|"
            + str(owner_pruning["remaining_exact_cases"])
            + "|"
            + str(owner_pruning["endpoint_transcript_sha256"])
            + "\n"
        ).encode()
    )

    return {
        "kind": KIND,
        "status": "certified",
        "theorem_scope": THEOREM_SCOPE,
        "claims": [
            "L1 hole implies p9 lost or p12 lost",
            "R1 hole implies p6 lost or p3 lost",
        ],
        "delta_interval": ["0", str(MAX_INCREMENT)],
        "arithmetic": {
            "branch_decisions": (
                "exact Q(sqrt(2)) intervals and rational Bernstein conversion"
            ),
            "correlated_scalar_decisions": "exact symbolic identities",
            "floating_point_used_for_decisions": False,
            "optimizer_used": False,
        },
        "deformation_and_first_separator": deformation,
        "correlated_angle_domain": angle_domain,
        "owner_pruning_ledger": owner_pruning,
        "strict_certificates": strict_records,
        "nonstrict_hplus": {
            "endpoint": _audit_record(nonstrict),
            "exact_symbolic_identities": hplus_identities,
            "strict_face": (
                "closed equality requires W=1/2, but ownership gives W<1/2"
            ),
        },
        "local_wall_charts": {
            "L1": "upper support Y0=my+eta with 0<=eta<4*delta",
            "R1": "bottom support Y0=my after reflection through p6",
            "common_interval": "my<=Y0<=my+4*delta",
        },
        "shared_target_changed": False,
        "transcript_sha256": transcript.hexdigest(),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--format", choices=("text", "json"), default="text")
    parser.add_argument(
        "--worker",
        choices=("structural", "weak", "projection"),
        help=argparse.SUPPRESS,
    )
    args = parser.parse_args()
    if args.worker is not None:
        print(json.dumps(_worker_payload(args.worker), sort_keys=True))
        return
    certificate = generate_certificate()
    if args.format == "json":
        print(json.dumps(certificate, indent=2, sort_keys=True))
        return

    strict = certificate["strict_certificates"]
    print("Green correlated upper-middle range certificate: PASS")
    print(f"scope={certificate['theorem_scope']}")
    print(
        "strict charts="
        f"{strict['structural']['charts']}+"
        f"{strict['weak_contradiction']['charts']}+"
        f"{strict['projection']['charts']} "
        "largest uppers="
        f"{strict['structural']['largest_upper']['float']:.12g},"
        f"{strict['weak_contradiction']['largest_upper']['float']:.12g},"
        f"{strict['projection']['largest_upper']['float']:.12g}"
    )
    print("outer threaded tangents=exact monotonic correlated proof")
    print(f"sha256={certificate['transcript_sha256']}")


if __name__ == "__main__":
    main()
