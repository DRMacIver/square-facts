#!/usr/bin/env python3
"""Certify that every high-r Candidate-B singleton handoff excludes L1.

Above ``r=21/100``, Candidate B leaves open the possibility that p10 has a
singleton owner ``S``.  If L1 is selected, its threaded empty square ``F``
has the exact centre chart

    c_F = midpoint(p5,p9) + x n_F + y s_F,
    |x| <= X(z),  |y| <= Y(z).

The proof exhausts both Q--D axes, all eight D--S axes, the four p5 and four
p9 escape faces, and all eight F--S axes.  Three interval-sensitive families
are refined by the four exhaustive p6 faces.  Dependency-sensitive cells use
fixed dyadic parameter covers to retain the original SAT alternatives without
extra geometric assumptions.  Each branch support-eliminates
``x,y`` and appends one row to Candidate B's residual rows.  Every resulting
four-variable system is infeasible.

Generation uses SciPy only to propose Farkas weights.  Replay checks the
stored subdivision and weights with outward binary64 interval arithmetic and
imports no optimizer.  This is a local proof certificate, not an atlas bound
source.
"""

from __future__ import annotations

import argparse
import gzip
import hashlib
import itertools
import json
import math
import time
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any

import s17_green_t12_l1_cohit_correlated as l1
import s17_green_t12_p10_loss_correlated as candidate


m = candidate.m
Interval = m.Interval
ZERO, HALF, ONE, TWO = m.ZERO, m.HALF, m.ONE, m.TWO
ROOT = Path(__file__).resolve().parents[1]
KIND = "s17_green_t12_p10_l1_tail_correlated_farkas_v3"
DEFAULT_CERTIFICATE = (
    ROOT / "doc" / "certificates"
    / "s17-green-t12-p10-l1-tail-correlated.cert.json.gz"
)
DELTA = Fraction(1, 200)
R_RANGE = candidate.TAIL_R_RANGE
A_RANGE = candidate.A_RANGE
B_RANGE = candidate.B_RANGE
GEOMETRY = l1.make_geometry(
    l1.ProofParameters(DELTA, candidate.CHANNEL_RADIUS)
)
Z_RANGE = Interval(-GEOMETRY.zmax.hi, GEOMETRY.zmax.hi)
AXES = ("f_n", "f_s", "s_e", "s_f")
SF_CHOICES = tuple(itertools.product(AXES, (-1, 1)))
CRITICAL_SF_CHOICES = (("f_s", -1), ("s_f", -1))
TAIL_P6_REFINEMENT_ROOT = (
    "owner_f", -1, "s_e", -1, "f+", "f+"
)
UPPER_P6_REFINEMENT_ROOT = ("q_e", 1, "s_f", -1, "e-", "e-")
UPPER_P6_SF_CHOICES = (("f_s", -1), ("s_e", 1))
UPPER_P6_SECOND_ROOT = ("q_e", 1, "s_f", -1, "e-", "f+")
UPPER_P6_SECOND_SF_CHOICES = (("f_s", -1), ("s_e", 1))
MIDDLE_P6_REFINEMENT_ROOT = ("q_e", 1, "s_e", -1, "e-", "f+")
MIDDLE_P6_SF_CHOICES = (("f_s", -1), ("s_e", 1), ("s_f", -1))
MIDDLE_P6_SECOND_ROOT = ("q_e", 1, "s_e", -1, "f+", "f+")
MIDDLE_P6_SECOND_SF_CHOICES = (("f_s", -1), ("s_f", -1))
P6_REFINEMENT_SPECS = (
    (candidate.P6_REFINEMENT_ROOT, SF_CHOICES),
    (candidate.DUAL_Y_BRANCH, CRITICAL_SF_CHOICES),
    (TAIL_P6_REFINEMENT_ROOT, CRITICAL_SF_CHOICES),
    (UPPER_P6_REFINEMENT_ROOT, UPPER_P6_SF_CHOICES),
    (UPPER_P6_SECOND_ROOT, UPPER_P6_SECOND_SF_CHOICES),
    (MIDDLE_P6_REFINEMENT_ROOT, MIDDLE_P6_SF_CHOICES),
    (MIDDLE_P6_SECOND_ROOT, MIDDLE_P6_SECOND_SF_CHOICES),
)
GENERIC_BRANCHES = tuple(
    (*qd_choice, *ds_choice, p5_face, p9_face, sf_axis, sf_sign)
    for qd_choice in candidate.QD_CHOICES
    for ds_choice in candidate.DS_CHOICES
    for p5_face in candidate.FACES
    for p9_face in candidate.FACES
    for sf_axis, sf_sign in SF_CHOICES
    if not any(
        (*qd_choice, *ds_choice, p5_face, p9_face) == base_branch
        and (sf_axis, sf_sign) in sf_choices
        for base_branch, sf_choices in P6_REFINEMENT_SPECS
    )
)
REFINED_BRANCHES = tuple(
    (*base_branch, p6_face, sf_axis, sf_sign)
    for base_branch, sf_choices in P6_REFINEMENT_SPECS
    for sf_axis, sf_sign in sf_choices
    for p6_face in candidate.FACES
)
BRANCHES = (*GENERIC_BRANCHES, *REFINED_BRANCHES)
assert (
    len(GENERIC_BRANCHES) == 2027
    and len(REFINED_BRANCHES) == 84
    and len(BRANCHES) == 2111
)
MAX_DEPTH = 48
FORCED_GRID_QD_DS = ("owner_f", -1, "d_f", -1)
FORCED_GRID_P5_FACES = ("e-", "f+", "f-")
FORCED_GRID_BASE_SCHEDULE = ("r", "r", "a", "a", *("b",) * 6)
FORCED_GRID_BASE_BRANCHES = tuple(
    (*FORCED_GRID_QD_DS, p5_face, p9_face, sf_axis, sf_sign)
    for p5_face in FORCED_GRID_P5_FACES
    for p9_face in candidate.FACES
    for sf_axis, sf_sign in SF_CHOICES
)
FORCED_GRID_FALLBACK_BRANCHES = (
    (*FORCED_GRID_QD_DS, "e-", "f+", "f_s", -1),
    (*FORCED_GRID_QD_DS, "e-", "f+", "s_f", -1),
    (*FORCED_GRID_QD_DS, "f+", "e-", "s_f", -1),
    (*FORCED_GRID_QD_DS, "f+", "f+", "f_s", -1),
    (*FORCED_GRID_QD_DS, "f+", "f+", "s_f", -1),
    ("q_e", 1, "d_f", -1, "e-", "f+", "f_s", -1),
    ("q_e", 1, "d_f", -1, "e-", "f+", "s_f", -1),
    ("q_e", 1, "d_f", -1, "f+", "f+", "f_s", -1),
    ("q_e", 1, "d_f", -1, "f+", "f+", "s_f", -1),
    ("q_e", 1, "s_e", -1, "f+", "e+", "f_s", -1),
    ("q_e", 1, "s_e", -1, "f+", "e+", "s_f", -1),
)
FORCED_GRID_Z_BRANCHES = (
    (*FORCED_GRID_QD_DS, "e-", "e-", "s_f", -1),
)
FORCED_GRID_SECOND_FAMILY_ROOT = (
    "owner_f", -1, "s_e", -1, "f+"
)
FORCED_GRID_SECOND_FAMILY_BRANCHES = tuple(
    (*FORCED_GRID_SECOND_FAMILY_ROOT, p9_face, sf_axis, sf_sign)
    for p9_face in candidate.FACES
    for sf_axis, sf_sign in SF_CHOICES
    if (*FORCED_GRID_SECOND_FAMILY_ROOT, p9_face, sf_axis, sf_sign)
    in GENERIC_BRANCHES
)
FORCED_GRID_THIRD_FAMILY_ROOT = ("q_e", 1, "s_e", 1, "e-")
FORCED_GRID_THIRD_FAMILY_BRANCHES = tuple(
    (*FORCED_GRID_THIRD_FAMILY_ROOT, p9_face, sf_axis, sf_sign)
    for p9_face in candidate.FACES
    for sf_axis, sf_sign in SF_CHOICES
    if (*FORCED_GRID_THIRD_FAMILY_ROOT, p9_face, sf_axis, sf_sign)
    in GENERIC_BRANCHES
)
FORCED_GRID_ISOLATED_SCHEDULES = {
    ("q_e", 1, "d_f", -1, "e-", "e-", "f_s", -1): (
        "r", "r", "a", "a", *("b",) * 7, "z", "z"
    ),
    ("q_e", 1, "d_f", -1, "e-", "e-", "s_e", 1): (
        "r", "r", "a", "a", *("b",) * 7, "z", "z"
    ),
    ("q_e", 1, "d_f", -1, "e-", "f+", "f_s", -1): (
        "r", "r", "a", "a", *("b",) * 7, "z", "z"
    ),
    ("q_e", 1, "d_f", -1, "e-", "f+", "s_e", 1): (
        "r", "r", "a", "a", *("b",) * 7, "z", "z"
    ),
    ("q_e", 1, "d_f", -1, "e-", "f+", "s_f", -1): (
        "r", "r", "a", "a", *("b",) * 7, "z", "z"
    ),
    ("owner_f", -1, "s_f", -1, "e-", "e-", "f_s", -1): (
        "r", "r", "a", "a", *("b",) * 8, "z", "z"
    ),
    ("owner_f", -1, "s_f", -1, "e-", "e-", "s_e", 1): (
        "r", "r", "a", "a", *("b",) * 8, "z", "z"
    ),
    ("owner_f", -1, "s_f", -1, "e-", "e-", "s_f", -1): (
        "r", "r", "a", "a", *("b",) * 8, "z", "z"
    ),
    ("owner_f", -1, "s_f", -1, "e-", "f+", "f_s", -1): (
        "r", "r", "a", "a", *("b",) * 8, "z", "z"
    ),
    ("owner_f", -1, "s_f", -1, "e-", "f+", "s_e", 1): (
        "r", "r", "a", "a", *("b",) * 8, "z", "z"
    ),
    ("owner_f", -1, "s_f", -1, "e-", "f+", "s_f", -1): (
        "r", "r", "a", "a", *("b",) * 8, "z", "z"
    ),
    ("owner_f", -1, "s_f", -1, "f+", "e-", "f_s", -1): (
        "r", "r", "a", "a", *("b",) * 8, "z", "z"
    ),
    ("owner_f", -1, "s_f", -1, "f+", "e-", "s_e", 1): (
        "r", "r", "a", "a", *("b",) * 8, "z", "z"
    ),
    ("owner_f", -1, "s_f", -1, "f+", "e-", "s_f", -1): (
        "r", "r", "a", "a", *("b",) * 8, "z", "z"
    ),
    ("owner_f", -1, "s_f", -1, "f+", "f+", "f_s", -1): (
        "r", "r", "a", "a", *("b",) * 8, "z", "z"
    ),
    ("owner_f", -1, "s_f", -1, "f+", "f+", "s_e", 1): (
        "r", "r", "a", "a", *("b",) * 8, "z", "z"
    ),
    ("owner_f", -1, "s_f", -1, "f+", "f+", "s_f", -1): (
        "r", "r", "a", "a", *("b",) * 8, "z", "z"
    ),
    ("owner_f", -1, "s_f", -1, "f-", "e-", "f_s", -1): (
        "r", "r", "a", "a", *("b",) * 8, "z", "z"
    ),
    ("owner_f", -1, "s_f", -1, "f-", "e-", "s_e", 1): (
        "r", "r", "a", "a", *("b",) * 8, "z", "z"
    ),
    ("owner_f", -1, "s_f", -1, "f-", "e-", "s_f", -1): (
        "r", "r", "a", "a", *("b",) * 8, "z", "z"
    ),
    ("owner_f", -1, "s_f", -1, "f-", "f+", "f_s", -1): (
        "r", "r", "a", "a", *("b",) * 8, "z", "z"
    ),
    ("owner_f", -1, "s_f", -1, "f-", "f+", "s_e", 1): (
        "r", "r", "a", "a", *("b",) * 8, "z", "z"
    ),
    ("owner_f", -1, "s_f", -1, "f-", "f+", "s_f", -1): (
        "r", "r", "a", "a", *("b",) * 8, "z", "z"
    ),
    ("q_e", 1, "d_f", -1, "f+", "e+", "f_s", -1): (
        "r", "r", "a", "a", *("b",) * 7
    ),
    ("q_e", 1, "d_f", -1, "f+", "e+", "s_f", -1): (
        "r", "r", "a", "a", *("b",) * 7, "z", "z"
    ),
    ("q_e", 1, "d_f", -1, "f+", "f+", "f_s", -1): (
        "r", "r", "a", "a", *("b",) * 7, "z", "z"
    ),
    ("q_e", 1, "d_f", -1, "f+", "f+", "s_f", -1): (
        "r", "r", "a", "a", *("b",) * 7, "z", "z"
    ),
    ("q_e", 1, "s_f", -1, "e-", "e-", "s_f", -1): (
        "r", "r", "a", "a", *("b",) * 7, "z", "z"
    ),
    ("q_e", 1, "d_f", -1, "f-", "e-", "s_e", 1): (
        "r", "r", "a", "a", *("b",) * 7, "z", "z"
    ),
    ("q_e", 1, "d_f", -1, "f-", "e-", "s_f", -1): (
        "r", "r", "a", "a", *("b",) * 7, "z", "z"
    ),
    ("q_e", 1, "d_f", -1, "f-", "e-", "f_s", -1): (
        "r", "r", "a", "a", *("b",) * 7, "z", "z"
    ),
    ("q_e", 1, "d_f", -1, "f-", "f+", "f_s", -1): (
        "r", "r", "a", "a", *("b",) * 7, "z", "z"
    ),
    ("q_e", 1, "d_f", -1, "f-", "f+", "s_e", 1): (
        "r", "r", "a", "a", *("b",) * 7, "z", "z"
    ),
    ("q_e", 1, "d_f", -1, "f-", "f+", "s_f", -1): (
        "r", "r", "a", "a", *("b",) * 7, "z", "z"
    ),
    ("q_e", 1, "s_f", -1, "e-", "f+", "s_f", -1): (
        "r", "r", "a", "a", *("b",) * 7, "z", "z"
    ),
    ("q_e", 1, "d_f", -1, "f-", "f-", "f_s", -1): (
        "r", "r", "a", "a", *("b",) * 7, "z", "z"
    ),
    ("q_e", 1, "d_f", -1, "f-", "f-", "s_e", 1): (
        "r", "r", "a", "a", *("b",) * 7, "z", "z"
    ),
    ("q_e", 1, "d_f", -1, "f-", "f-", "s_f", -1): (
        "r", "r", "a", "a", *("b",) * 7, "z", "z"
    ),
    ("q_e", 1, "d_f", -1, "e-", "e-", "s_f", -1): (
        "r", "r", "a", "a", *("b",) * 7, "z", "z"
    ),
    ("q_e", 1, "s_f", -1, "f+", "f+", "f_s", -1): (
        "r", "r", "a", "a", *("b",) * 6
    ),
    ("q_e", 1, "s_f", -1, "f+", "e-", "s_f", -1): (
        "r", "r", "a", "a", *("b",) * 7, "z", "z"
    ),
    ("q_e", 1, "s_f", -1, "f+", "f+", "s_f", -1): (
        "r", "r", "a", "a", *("b",) * 7, "z", "z"
    ),
    ("owner_f", -1, "d_e", -1, "e-", "f+", "f-", "f_s", -1): (
        "r", "r", "a", "a", *("b",) * 7, "z", "z"
    ),
    ("owner_f", -1, "d_e", -1, "e-", "f+", "e+", "s_e", 1): (
        "r", "r", "a", "a", *("b",) * 7, "z", "z"
    ),
    ("owner_f", -1, "d_e", -1, "e-", "f+", "e-", "s_e", 1): (
        "r", "r", "a", "a", *("b",) * 7, "z", "z"
    ),
    ("owner_f", -1, "d_e", -1, "e-", "f+", "f-", "s_e", 1): (
        "r", "r", "a", "a", *("b",) * 7, "z", "z"
    ),
    ("q_e", 1, "s_e", -1, "f+", "e+", "f_s", -1): (
        "r", "r", "a", "a", *("b",) * 7, "z", "z"
    ),
    ("q_e", 1, "s_f", -1, "f-", "e-", "f_s", -1): (
        "r", "r", "a", "a", *("b",) * 7, "z", "z"
    ),
    ("q_e", 1, "s_e", -1, "f+", "e+", "s_f", -1): (
        "r", "r", "a", "a", *("b",) * 7, "z", "z"
    ),
    ("q_e", 1, "s_f", -1, "f-", "e-", "s_e", 1): (
        "r", "r", "a", "a", *("b",) * 7, "z", "z"
    ),
    ("q_e", 1, "s_f", -1, "f-", "e-", "s_f", -1): (
        "r", "r", "a", "a", *("b",) * 7, "z", "z"
    ),
    **{
        ("q_e", 1, "s_f", -1, "f-", "f+", sf_axis, sf_sign): (
            "r", "r", "a", "a", *("b",) * 7, "z", "z"
        )
        for sf_axis, sf_sign in (
            ("f_s", -1), ("s_e", 1), ("s_f", -1)
        )
    },
    (*candidate.DUAL_Y_BRANCH, "e-", "f_s", -1): (
        "r", "r", "a", "a", *("b",) * 7, "z", "z"
    ),
    (*candidate.DUAL_Y_BRANCH, "f-", "f_s", -1): (
        "r", "r", "a", "a", *("b",) * 7, "z", "z"
    ),
    **{
        (*candidate.DUAL_Y_BRANCH, p6_face, "s_f", -1): (
            "r", "r", "a", "a", *("b",) * 7, "z", "z"
        )
        for p6_face in candidate.FACES
    },
    **{
        ("owner_f", -1, "d_e", -1, "e-", "f+", p6_face,
         "s_f", -1): (
            "r", "r", "a", "a", *("b",) * 7, "z", "z"
        )
        for p6_face in candidate.FACES
    },
}
FORCED_GRID_SECOND_FAMILY_SCHEDULES = {
    branch: ("r", "r", "a", "a", *("b",) * 8)
    for branch in FORCED_GRID_SECOND_FAMILY_BRANCHES
}
FORCED_GRID_THIRD_FAMILY_SCHEDULES = {
    branch: ("r", "r", "a", "a", *("b",) * 6)
    for branch in FORCED_GRID_THIRD_FAMILY_BRANCHES
}
FORCED_GRID_TAIL_P6_SCHEDULES = {
    (*TAIL_P6_REFINEMENT_ROOT, p6_face, sf_axis, sf_sign): (
        "r", "r", "a", "a", *("b",) * 7, "z", "z"
    )
    if p6_face == "f-"
    else ("r", "r", "a", "a", *("b",) * 6)
    for p6_face in candidate.FACES
    for sf_axis, sf_sign in CRITICAL_SF_CHOICES
}
FORCED_GRID_UPPER_P6_SCHEDULES = {
    (*UPPER_P6_REFINEMENT_ROOT, p6_face, sf_axis, sf_sign): (
        ("r", "r", "a", "a", *("b",) * 8, "z", "z", "z")
        if p6_face == "f-"
        else ("r", "r", "a", "a", *("b",) * 6)
        if p6_face == "f+"
        else ("r", "r", "a", "a", *("b",) * 7, "z", "z")
    )
    for p6_face in candidate.FACES
    for sf_axis, sf_sign in UPPER_P6_SF_CHOICES
}
FORCED_GRID_UPPER_P6_SECOND_SCHEDULES = {
    (*UPPER_P6_SECOND_ROOT, p6_face, sf_axis, sf_sign): (
        ("r", "r", "a", "a", *("b",) * 8, "z", "z", "z")
        if p6_face == "f-"
        else ("r", "r", "a", "a", *("b",) * 6)
        if p6_face == "f+"
        else ("r", "r", "a", "a", *("b",) * 7, "z", "z")
    )
    for p6_face in candidate.FACES
    for sf_axis, sf_sign in UPPER_P6_SECOND_SF_CHOICES
}
FORCED_GRID_MIDDLE_P6_SCHEDULES = {
    (*MIDDLE_P6_REFINEMENT_ROOT, p6_face, sf_axis, sf_sign): (
        ("r", "r", "a", "a", *("b",) * 8, "z", "z", "z")
        if p6_face == "f-" and sf_axis != "s_e"
        else ("r", "r", "a", "a", *("b",) * 6)
    )
    for p6_face in candidate.FACES
    for sf_axis, sf_sign in MIDDLE_P6_SF_CHOICES
}
FORCED_GRID_MIDDLE_P6_SECOND_SCHEDULES = {
    (*MIDDLE_P6_SECOND_ROOT, p6_face, sf_axis, sf_sign): (
        "r", "r", "a", "a", *("b",) * 7, "z", "z"
    )
    for p6_face in candidate.FACES
    for sf_axis, sf_sign in MIDDLE_P6_SECOND_SF_CHOICES
}
FORCED_GRID_EXTRA_SCHEDULES = {
    **FORCED_GRID_ISOLATED_SCHEDULES,
    **FORCED_GRID_SECOND_FAMILY_SCHEDULES,
    **FORCED_GRID_THIRD_FAMILY_SCHEDULES,
    **FORCED_GRID_TAIL_P6_SCHEDULES,
    **FORCED_GRID_UPPER_P6_SCHEDULES,
    **FORCED_GRID_UPPER_P6_SECOND_SCHEDULES,
    **FORCED_GRID_MIDDLE_P6_SCHEDULES,
    **FORCED_GRID_MIDDLE_P6_SECOND_SCHEDULES,
}
FORCED_GRID_SCHEDULES = {
    branch: (
        ("r", "r", "a", "a", *("b",) * 7, "z", "z")
        if branch in FORCED_GRID_FALLBACK_BRANCHES
        else (*FORCED_GRID_BASE_SCHEDULE, "z", "z")
        if branch in FORCED_GRID_Z_BRANCHES
        else FORCED_GRID_BASE_SCHEDULE
    )
    for branch in FORCED_GRID_BASE_BRANCHES
}
FORCED_GRID_SCHEDULES.update(FORCED_GRID_EXTRA_SCHEDULES)
FORCED_GRID_BRANCHES = tuple(FORCED_GRID_SCHEDULES)
assert all(branch in BRANCHES for branch in FORCED_GRID_BRANCHES)


def validate_manifest() -> dict[str, int]:
    """Prove that every original SAT cell is covered exactly once.

    An unrefined cell contributes its one generic root.  A refined cell
    contributes no generic root and exactly the four p6 escape faces, whose
    union is exhaustive because a singleton p10-owner excludes p6.
    """

    cells = {
        (*qd_choice, *ds_choice, p5_face, p9_face, sf_axis, sf_sign)
        for qd_choice in candidate.QD_CHOICES
        for ds_choice in candidate.DS_CHOICES
        for p5_face in candidate.FACES
        for p9_face in candidate.FACES
        for sf_axis, sf_sign in SF_CHOICES
    }
    refined_cells = {
        (*base_branch, sf_axis, sf_sign)
        for base_branch, sf_choices in P6_REFINEMENT_SPECS
        for sf_axis, sf_sign in sf_choices
    }
    if len(refined_cells) != sum(
        len(sf_choices) for _, sf_choices in P6_REFINEMENT_SPECS
    ) or not refined_cells <= cells:
        raise AssertionError("invalid or duplicate p6 refinement spec")

    generic = set(GENERIC_BRANCHES)
    refined: dict[tuple[Any, ...], list[str]] = {}
    for branch in REFINED_BRANCHES:
        cell = (*branch[:6], *branch[-2:])
        refined.setdefault(cell, []).append(branch[6])
    for cell in cells:
        if cell in refined_cells:
            if cell in generic or tuple(refined.get(cell, ())) != candidate.FACES:
                raise AssertionError(("bad refined cell", cell))
        elif cell not in generic or cell in refined:
            raise AssertionError(("bad generic cell", cell))
    if generic - cells or set(refined) - cells:
        raise AssertionError("branch outside original SAT cover")
    return {
        "original_cells": len(cells),
        "generic_cells": len(generic),
        "p6_refined_cells": len(refined_cells),
        "p6_refined_roots": len(REFINED_BRANCHES),
        "expanded_roots": len(BRANCHES),
    }


def interval_hex(value: Interval) -> list[str]:
    return [value.lo.hex(), value.hi.hex()]


def midpoint(value: Interval) -> float:
    return value.lo / 2.0 + value.hi / 2.0


@dataclass(frozen=True)
class Box:
    r: Interval
    a: Interval
    b: Interval
    z: Interval
    depth: int = 0


def append_sf_row(rows, b: Interval, z: Interval, axis_name: str, sign: int):
    """Append one support-eliminated S--F separating-axis row."""

    s_e, s_f = candidate.frame(b)
    f_n, f_s, x_bound, y_bound = l1.l1_frame(GEOMETRY, z)
    if axis_name == "f_n":
        axis = f_n
        nv, sv = ONE, ZERO
        ev, fv = m.dot(s_e, axis), m.dot(s_f, axis)
        radius = HALF + (ev.abs() + fv.abs()) / TWO
    elif axis_name == "f_s":
        axis = f_s
        nv, sv = ZERO, ONE
        ev, fv = m.dot(s_e, axis), m.dot(s_f, axis)
        radius = HALF + (ev.abs() + fv.abs()) / TWO
    elif axis_name == "s_e":
        axis = s_e
        ev, fv = ONE, ZERO
        nv, sv = m.dot(f_n, axis), m.dot(f_s, axis)
        radius = HALF + (nv.abs() + sv.abs()) / TWO
    elif axis_name == "s_f":
        axis = s_f
        ev, fv = ZERO, ONE
        nv, sv = m.dot(f_n, axis), m.dot(f_s, axis)
        radius = HALF + (nv.abs() + sv.abs()) / TWO
    else:
        raise ValueError(axis_name)

    translation_support = l1.l1_rectangle_bonus(
        nv, sv, x_bound, y_bound
    )
    # S is based at p10 and F at midpoint(p5,p9).
    p10_minus_midpoint = ((ONE + m.U) / TWO, m.T / TWO)
    sigma = m.exact(float(sign))
    candidate.add(
        rows,
        (ZERO, ZERO, sigma * ev, sigma * fv),
        sigma * m.dot(p10_minus_midpoint, axis)
        - radius + translation_support,
    )


def rows_for(box: Box, branch):
    """Return one complete singleton-handoff plus S--F SAT alternative."""

    if len(branch) not in (8, 9):
        raise ValueError(branch)
    base_branch = branch[:-2]
    rows, remaining = candidate.build_rows(
        box.r, box.a, box.b, base_branch
    )
    if rows is None:
        return None, remaining
    base_row_count = len(rows)
    if base_row_count not in (14, 15):
        raise AssertionError(base_row_count)
    append_sf_row(rows, box.b, box.z, *branch[-2:])
    if len(rows) != base_row_count + 1:
        raise AssertionError(len(rows))
    return rows, remaining


def sample_box(box: Box) -> Box:
    """Choose a feasible-side point used only to propose a multiplier."""

    return Box(
        m.exact(m.feasible_channel_sample(box.r)),
        m.exact(midpoint(box.a)),
        m.exact(midpoint(box.b)),
        m.exact(midpoint(box.z)),
    )


def discover_weights(box: Box, branch):
    """Use a point LP to propose a normalized nonnegative Farkas vector."""

    import numpy as np
    from scipy.optimize import linprog

    rows, _ = rows_for(sample_box(box), branch)
    if rows is None:
        return None
    matrix = np.asarray([
        [midpoint(value) for value in row[:4]] for row in rows
    ])
    rhs = np.asarray([midpoint(row[4]) for row in rows])
    equality = np.vstack((matrix.T, np.ones(len(rows))))
    result = linprog(
        rhs,
        A_eq=equality,
        b_eq=np.asarray((0.0, 0.0, 0.0, 0.0, 1.0)),
        bounds=(0.0, None),
        method="highs",
    )
    if not result.success or result.fun >= -1e-12:
        return None
    return [
        0.0 if value < 1e-14 else max(float(value), 0.0)
        for value in result.x
    ]


def encode_weights(weights: list[float]) -> list[list[int | str]]:
    return [
        [index, value.hex()]
        for index, value in enumerate(weights)
        if value > 0.0
    ]


def replay_weights(rows, sparse: list[list[int | str]]) -> float:
    """Replay one outward Farkas certificate on a full parameter box."""

    residual = [ZERO, ZERO, ZERO, ZERO]
    rhs_sum = ZERO
    seen: set[int] = set()
    for entry in sparse:
        if not isinstance(entry, list) or len(entry) != 2:
            raise AssertionError(entry)
        index, encoded = entry
        if type(index) is not int or index in seen or not 0 <= index < len(rows):
            raise AssertionError(index)
        if not isinstance(encoded, str):
            raise AssertionError(encoded)
        weight = float.fromhex(encoded)
        if (
            not math.isfinite(weight) or weight <= 0.0
            or weight.hex() != encoded
        ):
            raise AssertionError(encoded)
        seen.add(index)
        lam = m.exact(weight)
        row = rows[index]
        for coordinate in range(4):
            residual[coordinate] = (
                residual[coordinate] + lam * row[coordinate]
            )
        rhs_sum = rhs_sum + lam * row[4]
    if not seen:
        raise AssertionError("empty Farkas vector")

    # Every owner coordinate is in [-1/2,1/2].  This correction turns a
    # pointwise null vector into a rigorous interval-box certificate.
    defect = rhs_sum
    for value in residual:
        defect = defect + HALF * value.abs()
    if defect.hi >= 0.0:
        raise AssertionError(("nonnegative Farkas defect", defect))
    return -defect.hi


def try_weights(box: Box, branch, weights):
    rows, _ = rows_for(box, branch)
    if rows is None or weights is None:
        return None
    sparse = encode_weights(weights)
    try:
        margin = replay_weights(rows, sparse)
    except AssertionError:
        return None
    return margin, sparse


def split_on(box: Box, coordinate: str):
    if coordinate not in ("r", "a", "b", "z"):
        raise ValueError(coordinate)
    value = getattr(box, coordinate)
    cut = midpoint(value)
    values = {
        name: getattr(box, name) for name in ("r", "a", "b", "z")
    }
    low_values, high_values = dict(values), dict(values)
    low_values[coordinate] = Interval(value.lo, cut)
    high_values[coordinate] = Interval(cut, value.hi)
    return (
        coordinate,
        cut,
        Box(**low_values, depth=box.depth + 1),
        Box(**high_values, depth=box.depth + 1),
    )


def split_box(box: Box):
    domains = {
        "r": R_RANGE,
        "a": A_RANGE,
        "b": B_RANGE,
        "z": Z_RANGE,
    }
    widths = {
        name: (getattr(box, name).hi - getattr(box, name).lo)
        / (domain.hi - domain.lo)
        for name, domain in domains.items()
    }
    coordinate = max(("r", "a", "b", "z"), key=widths.get)
    return split_on(box, coordinate)


def generate_tree(box: Box, branch, inherited=None):
    remaining = m.channel_terms(box.r).remaining
    if remaining.hi < 0.0:
        return ["prune", remaining.hi.hex()]

    certified = try_weights(box, branch, inherited)
    if certified is not None:
        margin, sparse = certified
        return ["leaf", margin.hex(), sparse]

    proposed = discover_weights(box, branch)
    certified = try_weights(box, branch, proposed)
    if certified is not None:
        margin, sparse = certified
        return ["leaf", margin.hex(), sparse]
    if box.depth >= MAX_DEPTH:
        raise AssertionError(("maximum depth", branch, box))

    coordinate, cut, low, high = split_box(box)
    child_weights = proposed if proposed is not None else inherited
    return [
        "split", coordinate, cut.hex(),
        generate_tree(low, branch, child_weights),
        generate_tree(high, branch, child_weights),
    ]


def generate_forced_grid_tree(
    box: Box, branch, schedule, allow_fallback: bool = False
):
    """Certify one dependency-sensitive root on a fixed dyadic cover."""

    if schedule:
        coordinate, cut, low, high = split_on(box, schedule[0])
        return [
            "split",
            coordinate,
            cut.hex(),
            generate_forced_grid_tree(
                low, branch, schedule[1:], allow_fallback
            ),
            generate_forced_grid_tree(
                high, branch, schedule[1:], allow_fallback
            ),
        ]
    remaining = m.channel_terms(box.r).remaining
    if remaining.hi < 0.0:
        return ["prune", remaining.hi.hex()]
    proposed = discover_weights(box, branch)
    certified = try_weights(box, branch, proposed)
    if certified is None:
        if allow_fallback:
            return generate_tree(box, branch)
        raise AssertionError(("forced-grid leaf failed", branch, box))
    margin, sparse = certified
    return ["leaf", margin.hex(), sparse]


def generate_root_tree(branch):
    schedule = FORCED_GRID_SCHEDULES.get(tuple(branch))
    if schedule is not None:
        return generate_forced_grid_tree(
            root_box(),
            branch,
            schedule,
            tuple(branch) in FORCED_GRID_FALLBACK_BRANCHES,
        )
    return generate_tree(root_box(), branch)


def replay_tree(tree, box: Box, branch, stats):
    stats["nodes"] += 1
    stats["maximum_depth"] = max(stats["maximum_depth"], box.depth)
    if tree[0] == "prune":
        remaining = m.channel_terms(box.r).remaining
        if remaining.hi >= 0.0 or tree != ["prune", remaining.hi.hex()]:
            raise AssertionError(("bad prune", branch, box))
        stats["prunes"] += 1
        return
    if tree[0] == "leaf":
        rows, _ = rows_for(box, branch)
        if rows is None:
            raise AssertionError("leaf on pruned box")
        margin = replay_weights(rows, tree[2])
        if tree[1] != margin.hex():
            raise AssertionError((tree[1], margin.hex()))
        stats["leaves"] += 1
        stats["minimum_margin"] = min(stats["minimum_margin"], margin)
        return
    if tree[0] != "split" or len(tree) != 5:
        raise AssertionError(tree)

    coordinate = tree[1]
    if coordinate not in ("r", "a", "b", "z"):
        raise AssertionError(coordinate)
    value = getattr(box, coordinate)
    cut = float.fromhex(tree[2])
    if cut.hex() != tree[2] or not value.lo < cut < value.hi:
        raise AssertionError((coordinate, tree[2]))
    values = {name: getattr(box, name) for name in ("r", "a", "b", "z")}
    low_values, high_values = dict(values), dict(values)
    low_values[coordinate] = Interval(value.lo, cut)
    high_values[coordinate] = Interval(cut, value.hi)
    stats["splits"] += 1
    replay_tree(
        tree[3], Box(**low_values, depth=box.depth + 1), branch, stats
    )
    replay_tree(
        tree[4], Box(**high_values, depth=box.depth + 1), branch, stats
    )


def validate_domain() -> dict[str, Any]:
    """Pin the Candidate-B and exact L1 chart interfaces."""

    if candidate.DELTA_EXACT != DELTA:
        raise AssertionError(candidate.DELTA_EXACT)
    if candidate.TAIL_CUT != Fraction(21, 100):
        raise AssertionError(candidate.TAIL_CUT)
    if candidate.CHANNEL_RADIUS != Fraction(27, 100):
        raise AssertionError(candidate.CHANNEL_RADIUS)
    if candidate.QD_CHOICES != (("owner_f", -1), ("q_e", 1)):
        raise AssertionError(candidate.QD_CHOICES)
    if len(candidate.DS_CHOICES) != 8 or candidate.FACES != (
        "e+", "e-", "f+", "f-"
    ):
        raise AssertionError((candidate.DS_CHOICES, candidate.FACES))
    if GEOMETRY.parameters.increment != DELTA:
        raise AssertionError(GEOMETRY.parameters)
    if GEOMETRY.eta.lo <= 0.0:
        raise ArithmeticError("target top slack is not positive")
    if not 1.0 < GEOMETRY.defect_length.lo:
        raise ArithmeticError("L1 defect length is not greater than one")
    if GEOMETRY.defect_length.hi >= math.sqrt(2.0):
        raise ArithmeticError("L1 defect length reached sqrt(2)")
    if GEOMETRY.long_diagonal.lo <= GEOMETRY.defect_length.hi:
        raise ArithmeticError("L1 long diagonal is not longer")
    if candidate.validate_domain()["r_upper"] != str(candidate.R_UPPER):
        raise AssertionError("candidate channel-domain audit changed")
    return {
        "delta": str(DELTA),
        "channel_reduced_interval": [
            str(candidate.TAIL_CUT), str(candidate.R_UPPER)
        ],
        "owner_D_reduced_interval": [
            str(value) for value in candidate.OWNER_A_EXACT
        ],
        "owner_S_reduced_interval": ["-1", "1"],
        "l1_z_interval": interval_hex(Z_RANGE),
        "l1_defect_length": interval_hex(GEOMETRY.defect_length),
        "l1_long_diagonal": interval_hex(GEOMETRY.long_diagonal),
        "candidate_channel_audit": candidate.validate_domain(),
    }


def validate_identities() -> dict[str, Any]:
    """Audit the separating row and its exact Candidate-B prefix."""

    sp = m.sp
    sigma, gamma, theta, ev, fv = sp.symbols(
        "sigma gamma theta ev fv", real=True
    )
    offset, radius, x, y, nv, sv = sp.symbols(
        "offset radius x y nv sv", real=True
    )
    direct = sigma * (
        offset - gamma * ev - theta * fv - x * nv - y * sv
    ) - radius
    row_slack = (
        sigma * offset - radius - sigma * x * nv - sigma * y * sv
        - sigma * gamma * ev - sigma * theta * fv
    )
    if sp.expand(direct - row_slack) != 0:
        raise AssertionError("S--F row identity failed")

    d, z = sp.symbols("d z", positive=True)
    zmax_square = (d**2 - 1) / d**2
    if sp.simplify(1 - zmax_square - 1 / d**2) != 0:
        raise AssertionError("L1 endpoint identity failed")

    sample = Box(
        m.exact(0.22), m.exact(-0.22), m.exact(-0.22), m.exact(0.0)
    )
    checked = 0
    checked_base: set[tuple[Any, ...]] = set()
    prefix_row_counts: set[int] = set()
    for branch in BRANCHES:
        base_branch = tuple(branch[:-2])
        base_rows, _ = candidate.build_rows(
            sample.r, sample.a, sample.b, base_branch
        )
        rows, _ = rows_for(sample, branch)
        if (
            base_rows is None or len(base_rows) not in (14, 15)
            or rows is None or rows[:-1] != base_rows
        ):
            raise AssertionError(("singleton-handoff prefix mismatch", branch))
        checked_base.add(base_branch)
        prefix_row_counts.add(len(base_rows))
        checked += 1
    return {
        "candidate_kind": candidate.KIND,
        "candidate_prefix_row_counts": sorted(prefix_row_counts),
        "candidate_base_branches": len(checked_base),
        "separating_row_identity": (
            "sigma*(cS-cF).v>=R, with cS-cF=offset-gamma*eS-"
            "theta*fS-x*nF-y*sF"
        ),
        "translation_support": "abs(nF.v)*X(z)+abs(sF.v)*Y(z)",
        "l1_endpoint_identity": "1-zmax^2=1/d^2",
        "checked_discrete_roots": checked,
        "manifest_cover": validate_manifest(),
        "forced_grid_refinement": {
            "base_family": {
                "Q--D_and_D--S_choice": list(FORCED_GRID_QD_DS),
                "p5_escape_faces": list(FORCED_GRID_P5_FACES),
                "branches": len(FORCED_GRID_BASE_BRANCHES),
            },
            "second_family": {
                "candidate_prefix": list(FORCED_GRID_SECOND_FAMILY_ROOT),
                "generic_branches": len(
                    FORCED_GRID_SECOND_FAMILY_BRANCHES
                ),
            },
            "third_family": {
                "candidate_prefix": list(FORCED_GRID_THIRD_FAMILY_ROOT),
                "generic_branches": len(
                    FORCED_GRID_THIRD_FAMILY_BRANCHES
                ),
            },
            "tail_p6_family": {
                "candidate_branch": list(TAIL_P6_REFINEMENT_ROOT),
                "F--S_choices": [
                    list(choice) for choice in CRITICAL_SF_CHOICES
                ],
                "p6_escape_faces": list(candidate.FACES),
            },
            "upper_p6_family": {
                "candidate_branch": list(UPPER_P6_REFINEMENT_ROOT),
                "F--S_choices": [
                    list(choice) for choice in UPPER_P6_SF_CHOICES
                ],
                "p6_escape_faces": list(candidate.FACES),
            },
            "upper_p6_second_family": {
                "candidate_branch": list(UPPER_P6_SECOND_ROOT),
                "F--S_choices": [
                    list(choice) for choice in UPPER_P6_SECOND_SF_CHOICES
                ],
                "p6_escape_faces": list(candidate.FACES),
            },
            "middle_p6_family": {
                "candidate_branch": list(MIDDLE_P6_REFINEMENT_ROOT),
                "F--S_choices": [
                    list(choice) for choice in MIDDLE_P6_SF_CHOICES
                ],
                "p6_escape_faces": list(candidate.FACES),
            },
            "middle_p6_second_family": {
                "candidate_branch": list(MIDDLE_P6_SECOND_ROOT),
                "F--S_choices": [
                    list(choice) for choice in MIDDLE_P6_SECOND_SF_CHOICES
                ],
                "p6_escape_faces": list(candidate.FACES),
            },
            "isolated_branches": [
                list(branch) for branch in FORCED_GRID_ISOLATED_SCHEDULES
            ],
            "branches": [
                {
                    "branch": list(branch),
                    "split_schedule": list(FORCED_GRID_SCHEDULES[branch]),
                    "forced_leaf_boxes": (
                        2 ** len(FORCED_GRID_SCHEDULES[branch])
                    ),
                    "terminal_fallback": (
                        branch in FORCED_GRID_FALLBACK_BRANCHES
                    ),
                }
                for branch in FORCED_GRID_BRANCHES
            ],
        },
    }


def expected_statement() -> dict[str, Any]:
    return {
        "delta": str(DELTA),
        "conditional_on": [
            "the Candidate-B high-r singleton handoff",
            "L1 has a properly threaded empty unit square F",
        ],
        "channel_reduced_interval": [
            str(candidate.TAIL_CUT), str(candidate.R_UPPER)
        ],
        "exhaustive_cover": {
            "Q--D_choices": 2,
            "D--S_choices": 8,
            "p5_escape_faces": 4,
            "p9_escape_faces": 4,
            "F--S_choices": 8,
            "original_cells": 2048,
            "generic_roots": 2027,
            "p6_refined_cells": 21,
            "p6_refined_roots": 84,
            "total_roots": 2111,
        },
        "p6_refinements": [
            {
                "candidate_branch": list(base_branch),
                "F--S_choices": [list(choice) for choice in sf_choices],
                "p6_escape_faces": list(candidate.FACES),
            }
            for base_branch, sf_choices in P6_REFINEMENT_SPECS
        ],
        "separating_axes": list(AXES),
        "separating_signs": [-1, 1],
        "conclusion": "L1_excluded",
        "conclusion_meaning": (
            "no L1-threaded empty square is interior-disjoint from the "
            "singleton p10-owner S"
        ),
    }


def canonical_bytes(data) -> bytes:
    return (
        json.dumps(data, sort_keys=True, separators=(",", ":")) + "\n"
    ).encode("utf-8")


def compressed_certificate_bytes(data: dict[str, Any]) -> bytes:
    """Return a reproducible gzip artifact for the canonical JSON."""

    return gzip.compress(canonical_bytes(data), compresslevel=9, mtime=0)


def write_certificate(path: Path, data: dict[str, Any]) -> None:
    path.write_bytes(compressed_certificate_bytes(data))


def read_certificate(path: Path) -> tuple[dict[str, Any], bytes]:
    compressed = path.read_bytes()
    raw = gzip.decompress(compressed)
    data = json.loads(raw)
    if raw != canonical_bytes(data):
        raise AssertionError("noncanonical decompressed certificate")
    return data, compressed


def root_box() -> Box:
    return Box(R_RANGE, A_RANGE, B_RANGE, Z_RANGE)


def payload() -> dict[str, Any]:
    records = []
    started = time.monotonic()
    for index, branch in enumerate(BRANCHES, 1):
        branch_started = time.monotonic()
        tree = generate_root_tree(branch)
        branch_seconds = time.monotonic() - branch_started
        records.append([list(branch), tree])
        if branch_seconds >= 1.0:
            print(
                f"L1 handoff slow root {index}/{len(BRANCHES)} {branch} "
                f"seconds={branch_seconds:.3f}",
                flush=True,
            )
        if index % 32 == 0 or index == len(BRANCHES):
            print(
                f"L1 handoff {index}/{len(BRANCHES)} "
                f"seconds={time.monotonic() - started:.3f}",
                flush=True,
            )
    result = {
        "kind": KIND,
        "status": "certified",
        "domain_audit": validate_domain(),
        "identity_audit": validate_identities(),
        "statement": expected_statement(),
        "branches": records,
    }
    result["transcript_sha256"] = hashlib.sha256(
        canonical_bytes(records)
    ).hexdigest()
    return result


def replay(
    data: dict[str, Any], artifact_bytes: bytes | None = None
) -> dict[str, Any]:
    if data.get("kind") != KIND or data.get("status") != "certified":
        raise AssertionError(data.get("kind"))
    if data.get("domain_audit") != validate_domain():
        raise AssertionError("domain audit mismatch")
    if data.get("identity_audit") != validate_identities():
        raise AssertionError("identity audit mismatch")
    if data.get("statement") != expected_statement():
        raise AssertionError("statement mismatch")
    expected = [list(branch) for branch in BRANCHES]
    if [record[0] for record in data.get("branches", [])] != expected:
        raise AssertionError("branch manifest mismatch")

    stats = {
        "roots": len(BRANCHES),
        "nodes": 0,
        "leaves": 0,
        "prunes": 0,
        "splits": 0,
        "maximum_depth": 0,
        "minimum_margin": math.inf,
    }
    for encoded_branch, tree in data["branches"]:
        replay_tree(tree, root_box(), tuple(encoded_branch), stats)
    transcript = hashlib.sha256(
        canonical_bytes(data["branches"])
    ).hexdigest()
    if data.get("transcript_sha256") != transcript:
        raise AssertionError("transcript hash mismatch")
    stats["sha256"] = hashlib.sha256(
        canonical_bytes(data) if artifact_bytes is None else artifact_bytes
    ).hexdigest()
    return stats


def replay_certificate(path: Path = DEFAULT_CERTIFICATE) -> dict[str, Any]:
    data, compressed = read_certificate(path)
    return replay(data, compressed)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--generate", action="store_true")
    parser.add_argument("--certificate", type=Path, default=DEFAULT_CERTIFICATE)
    args = parser.parse_args()
    if args.generate:
        write_certificate(args.certificate, payload())
    print(json.dumps(replay_certificate(args.certificate), indent=2))


if __name__ == "__main__":
    main()
