#!/usr/bin/env python3
"""Benchmark line-side SAT workbench variants on selected atlas-gap cases.

This is an opt-in experiment driver.  It does not update atlas inputs and does
not participate in routine atlas closure.
"""

from __future__ import annotations

import argparse
import csv
import json
import shlex
import time
from fractions import Fraction
from pathlib import Path

from line_sat_impossible import build_parser as build_line_sat_parser
from line_sat_impossible import solve


DEFAULT_CASES = (
    ("0.67", "3.72", 6),
    ("1.96", "2.00", 8),
    ("2.63", "2.69", 13),
    ("3.49", "4.57", 25),
    ("4.99", "4.94", 35),
)

VARIANTS: dict[str, tuple[str, ...]] = {
    "exact-lazy": ("--pairwise-mode", "lazy"),
    "exact1-lazy": (
        "--pairwise-mode",
        "lazy",
        "--max-exact-rectangle-clauses-per-rule",
        "1",
    ),
    "exact8-lazy": (
        "--pairwise-mode",
        "lazy",
        "--max-exact-rectangle-clauses-per-rule",
        "8",
    ),
    "exact32-lazy": (
        "--pairwise-mode",
        "lazy",
        "--max-exact-rectangle-clauses-per-rule",
        "32",
    ),
    "promote0-lazy": (
        "--pairwise-mode",
        "lazy",
        "--max-exact-rectangle-clauses-per-rule",
        "0",
        "--promote-truncated-rectangle-cardinality",
    ),
    "promoted-lazy": (
        "--pairwise-mode",
        "lazy",
        "--rectangle-cut-mode",
        "promoted-cardinality",
    ),
    "promoted-totalizer-lazy": (
        "--pairwise-mode",
        "lazy",
        "--rectangle-cut-mode",
        "promoted-cardinality",
        "--cardinality-encoding",
        "totalizer",
    ),
    "promoted-mtotalizer-lazy": (
        "--pairwise-mode",
        "lazy",
        "--rectangle-cut-mode",
        "promoted-cardinality",
        "--cardinality-encoding",
        "mtotalizer",
    ),
    "promoted-kmtotalizer-lazy": (
        "--pairwise-mode",
        "lazy",
        "--rectangle-cut-mode",
        "promoted-cardinality",
        "--cardinality-encoding",
        "kmtotalizer",
    ),
    "promoted-kmtotalizer-first-rect-lazy": (
        "--pairwise-mode",
        "lazy",
        "--rectangle-cut-mode",
        "promoted-cardinality",
        "--cardinality-encoding",
        "kmtotalizer",
        "--rectangle-violation-selection",
        "first",
    ),
    "promoted-kmtotalizer-rect250-lazy": (
        "--pairwise-mode",
        "lazy",
        "--rectangle-cut-mode",
        "promoted-cardinality",
        "--cardinality-encoding",
        "kmtotalizer",
        "--max-rectangle-checks",
        "250",
    ),
    "promoted-kmtotalizer-ordered-pairwise-rect250-lazy": (
        "--pairwise-mode",
        "lazy",
        "--lazy-pairwise-cut-mode",
        "ordered",
        "--rectangle-cut-mode",
        "promoted-cardinality",
        "--cardinality-encoding",
        "kmtotalizer",
        "--max-rectangle-checks",
        "250",
    ),
    "promoted-kmtotalizer-expanded-rect250-lazy": (
        "--pairwise-mode",
        "lazy",
        "--lazy-pairwise-cut-mode",
        "expanded",
        "--rectangle-cut-mode",
        "promoted-cardinality",
        "--cardinality-encoding",
        "kmtotalizer",
        "--max-rectangle-checks",
        "250",
    ),
    "promoted-kmtotalizer-expanded-rect250-chain-lazy": (
        "--pairwise-mode",
        "lazy",
        "--lazy-pairwise-cut-mode",
        "expanded",
        "--rectangle-cut-mode",
        "promoted-cardinality",
        "--cardinality-encoding",
        "kmtotalizer",
        "--max-rectangle-checks",
        "250",
        "--ordered-chain-cuts",
    ),
    "promoted-kmtotalizer-expanded-rect250-triple-lazy": (
        "--pairwise-mode",
        "lazy",
        "--lazy-pairwise-cut-mode",
        "expanded",
        "--rectangle-cut-mode",
        "promoted-cardinality",
        "--cardinality-encoding",
        "kmtotalizer",
        "--max-rectangle-checks",
        "250",
        "--triple-area-cuts",
    ),
    "promoted-kmtotalizer-expanded-rect250-squeeze-lazy": (
        "--pairwise-mode",
        "lazy",
        "--lazy-pairwise-cut-mode",
        "expanded",
        "--rectangle-cut-mode",
        "promoted-cardinality",
        "--cardinality-encoding",
        "kmtotalizer",
        "--max-rectangle-checks",
        "250",
        "--distance-squeeze-cuts",
    ),
    "promoted-kmtotalizer-expanded-rect250-rotated-lazy": (
        "--pairwise-mode",
        "lazy",
        "--lazy-pairwise-cut-mode",
        "expanded",
        "--rectangle-cut-mode",
        "promoted-cardinality",
        "--cardinality-encoding",
        "kmtotalizer",
        "--max-rectangle-checks",
        "250",
        "--rotated-projection-cuts",
    ),
    "promoted-kmtotalizer-expanded-rect250-rotated-corner-lazy": (
        "--pairwise-mode",
        "lazy",
        "--lazy-pairwise-cut-mode",
        "expanded",
        "--rectangle-cut-mode",
        "promoted-cardinality",
        "--cardinality-encoding",
        "kmtotalizer",
        "--max-rectangle-checks",
        "250",
        "--rotated-projection-cuts",
        "--corner-sat-cuts",
    ),
    "promoted-kmtotalizer-expanded-rect250-rotated-orientation-lazy": (
        "--pairwise-mode",
        "lazy",
        "--lazy-pairwise-cut-mode",
        "expanded",
        "--rectangle-cut-mode",
        "promoted-cardinality",
        "--cardinality-encoding",
        "kmtotalizer",
        "--max-rectangle-checks",
        "250",
        "--rotated-projection-cuts",
        "--orientation-cell-cuts",
    ),
    "promoted-kmtotalizer-expanded-rect250-rotated-min-orientation-lazy": (
        "--pairwise-mode",
        "lazy",
        "--lazy-pairwise-cut-mode",
        "expanded",
        "--rectangle-cut-mode",
        "promoted-cardinality",
        "--cardinality-encoding",
        "kmtotalizer",
        "--max-rectangle-checks",
        "250",
        "--rotated-projection-cuts",
        "--orientation-cell-cuts",
        "--orientation-cell-minimize",
    ),
    "promoted-kmtotalizer-expanded-rect250-rotated-min-batch-orientation-lazy": (
        "--pairwise-mode",
        "lazy",
        "--lazy-pairwise-cut-mode",
        "expanded",
        "--rectangle-cut-mode",
        "promoted-cardinality",
        "--cardinality-encoding",
        "kmtotalizer",
        "--max-rectangle-checks",
        "250",
        "--rotated-projection-cuts",
        "--orientation-cell-cuts",
        "--orientation-cell-minimize",
        "--orientation-cell-minimize-mode",
        "batch",
        "--orientation-cell-minimization-timeout-seconds",
        "0.05",
    ),
    "promoted-kmtotalizer-expanded-rect250-rotated-expanded-orientation-lazy": (
        "--pairwise-mode",
        "lazy",
        "--lazy-pairwise-cut-mode",
        "expanded",
        "--rectangle-cut-mode",
        "promoted-cardinality",
        "--cardinality-encoding",
        "kmtotalizer",
        "--max-rectangle-checks",
        "250",
        "--rotated-projection-cuts",
        "--orientation-cell-cuts",
        "--orientation-cell-cut-mode",
        "expanded",
    ),
    "promoted-kmtotalizer-expanded-rect250-rotated-neighborhood-orientation-lazy": (
        "--pairwise-mode",
        "lazy",
        "--lazy-pairwise-cut-mode",
        "expanded",
        "--rectangle-cut-mode",
        "promoted-cardinality",
        "--cardinality-encoding",
        "kmtotalizer",
        "--max-rectangle-checks",
        "250",
        "--rotated-projection-cuts",
        "--orientation-cell-cuts",
        "--orientation-cell-cut-mode",
        "expanded-neighborhood",
    ),
    "promoted-kmtotalizer-expanded-rect250-expanded-rotated-lazy": (
        "--pairwise-mode",
        "lazy",
        "--lazy-pairwise-cut-mode",
        "expanded",
        "--rectangle-cut-mode",
        "promoted-cardinality",
        "--cardinality-encoding",
        "kmtotalizer",
        "--max-rectangle-checks",
        "250",
        "--rotated-projection-cuts",
        "--rotated-projection-cut-mode",
        "expanded",
    ),
    "promoted-kmtotalizer-expanded-rect250-triple-chain-lazy": (
        "--pairwise-mode",
        "lazy",
        "--lazy-pairwise-cut-mode",
        "expanded",
        "--rectangle-cut-mode",
        "promoted-cardinality",
        "--cardinality-encoding",
        "kmtotalizer",
        "--max-rectangle-checks",
        "250",
        "--triple-area-cuts",
        "--ordered-chain-cuts",
    ),
    "promoted-kmtotalizer-expanded-rect250-triple-squeeze-chain-lazy": (
        "--pairwise-mode",
        "lazy",
        "--lazy-pairwise-cut-mode",
        "expanded",
        "--rectangle-cut-mode",
        "promoted-cardinality",
        "--cardinality-encoding",
        "kmtotalizer",
        "--max-rectangle-checks",
        "250",
        "--triple-area-cuts",
        "--distance-squeeze-cuts",
        "--ordered-chain-cuts",
    ),
    "promoted-kmtotalizer-expanded-rect250-triple-squeeze-chain-rotated-lazy": (
        "--pairwise-mode",
        "lazy",
        "--lazy-pairwise-cut-mode",
        "expanded",
        "--rectangle-cut-mode",
        "promoted-cardinality",
        "--cardinality-encoding",
        "kmtotalizer",
        "--max-rectangle-checks",
        "250",
        "--triple-area-cuts",
        "--distance-squeeze-cuts",
        "--ordered-chain-cuts",
        "--rotated-projection-cuts",
    ),
    "promoted-kmtotalizer-expanded-ordered-pairwise-rect250-lazy": (
        "--pairwise-mode",
        "lazy",
        "--lazy-pairwise-cut-mode",
        "expanded-ordered",
        "--rectangle-cut-mode",
        "promoted-cardinality",
        "--cardinality-encoding",
        "kmtotalizer",
        "--max-rectangle-checks",
        "250",
    ),
    "projection-promoted-kmtotalizer-rect250-lazy": (
        "--pairwise-mode",
        "lazy",
        "--projection-strip-rectangle-bounds",
        "--rectangle-cut-mode",
        "promoted-cardinality",
        "--cardinality-encoding",
        "kmtotalizer",
        "--max-rectangle-checks",
        "250",
    ),
    "balanced-check-promoted-kmtotalizer-rect250-lazy": (
        "--pairwise-mode",
        "lazy",
        "--rectangle-cut-mode",
        "promoted-cardinality",
        "--cardinality-encoding",
        "kmtotalizer",
        "--max-rectangle-checks",
        "250",
        "--rectangle-check-order",
        "balanced",
    ),
    "order-strip-promoted-kmtotalizer-rect250-lazy": (
        "--pairwise-mode",
        "lazy",
        "--upfront-order-strip-clauses",
        "--rectangle-cut-mode",
        "promoted-cardinality",
        "--cardinality-encoding",
        "kmtotalizer",
        "--max-rectangle-checks",
        "250",
    ),
    "current-rect250-lazy": (
        "--pairwise-mode",
        "lazy",
        "--rectangle-cut-mode",
        "current",
        "--max-rectangle-checks",
        "250",
    ),
    "ordered-current-rect250-lazy": (
        "--pairwise-mode",
        "lazy",
        "--rectangle-cut-mode",
        "ordered-current",
        "--max-rectangle-checks",
        "250",
    ),
    "projection-current-rect250-lazy": (
        "--pairwise-mode",
        "lazy",
        "--projection-strip-rectangle-bounds",
        "--rectangle-cut-mode",
        "current",
        "--max-rectangle-checks",
        "250",
    ),
    "balanced-check-current-rect250-lazy": (
        "--pairwise-mode",
        "lazy",
        "--rectangle-cut-mode",
        "current",
        "--max-rectangle-checks",
        "250",
        "--rectangle-check-order",
        "balanced",
    ),
    "balanced-check-ordered-current-rect250-lazy": (
        "--pairwise-mode",
        "lazy",
        "--rectangle-cut-mode",
        "ordered-current",
        "--max-rectangle-checks",
        "250",
        "--rectangle-check-order",
        "balanced",
    ),
    "order-strip-current-rect250-lazy": (
        "--pairwise-mode",
        "lazy",
        "--upfront-order-strip-clauses",
        "--rectangle-cut-mode",
        "current",
        "--max-rectangle-checks",
        "250",
    ),
    "order-strip-ordered-current-rect250-lazy": (
        "--pairwise-mode",
        "lazy",
        "--upfront-order-strip-clauses",
        "--rectangle-cut-mode",
        "ordered-current",
        "--max-rectangle-checks",
        "250",
    ),
    "current-expanded-rect250-lazy": (
        "--pairwise-mode",
        "lazy",
        "--lazy-pairwise-cut-mode",
        "expanded",
        "--rectangle-cut-mode",
        "current",
        "--max-rectangle-checks",
        "250",
    ),
    "current-ordered-pairwise-rect250-lazy": (
        "--pairwise-mode",
        "lazy",
        "--lazy-pairwise-cut-mode",
        "ordered",
        "--rectangle-cut-mode",
        "current",
        "--max-rectangle-checks",
        "250",
    ),
    "current-expanded-ordered-pairwise-rect250-lazy": (
        "--pairwise-mode",
        "lazy",
        "--lazy-pairwise-cut-mode",
        "expanded-ordered",
        "--rectangle-cut-mode",
        "current",
        "--max-rectangle-checks",
        "250",
    ),
    "exact8-rect250-lazy": (
        "--pairwise-mode",
        "lazy",
        "--rectangle-cut-mode",
        "exact",
        "--max-exact-rectangle-clauses-per-rule",
        "8",
        "--max-rectangle-checks",
        "250",
    ),
    "exact8-ordered-pairwise-rect250-lazy": (
        "--pairwise-mode",
        "lazy",
        "--lazy-pairwise-cut-mode",
        "ordered",
        "--rectangle-cut-mode",
        "exact",
        "--max-exact-rectangle-clauses-per-rule",
        "8",
        "--max-rectangle-checks",
        "250",
    ),
    "exact8-expanded-ordered-pairwise-rect250-lazy": (
        "--pairwise-mode",
        "lazy",
        "--lazy-pairwise-cut-mode",
        "expanded-ordered",
        "--rectangle-cut-mode",
        "exact",
        "--max-exact-rectangle-clauses-per-rule",
        "8",
        "--max-rectangle-checks",
        "250",
    ),
    "projection-exact8-rect250-lazy": (
        "--pairwise-mode",
        "lazy",
        "--projection-strip-rectangle-bounds",
        "--rectangle-cut-mode",
        "exact",
        "--max-exact-rectangle-clauses-per-rule",
        "8",
        "--max-rectangle-checks",
        "250",
    ),
    "balanced-check-exact8-rect250-lazy": (
        "--pairwise-mode",
        "lazy",
        "--rectangle-cut-mode",
        "exact",
        "--max-exact-rectangle-clauses-per-rule",
        "8",
        "--max-rectangle-checks",
        "250",
        "--rectangle-check-order",
        "balanced",
    ),
    "window-rect250-lazy": (
        "--pairwise-mode",
        "lazy",
        "--rectangle-cut-mode",
        "window-exact",
        "--max-rectangle-checks",
        "250",
    ),
    "window8-rect250-lazy": (
        "--pairwise-mode",
        "lazy",
        "--rectangle-cut-mode",
        "window-exact",
        "--max-exact-rectangle-clauses-per-rule",
        "8",
        "--max-rectangle-checks",
        "250",
    ),
    "balanced-check-window8-rect250-lazy": (
        "--pairwise-mode",
        "lazy",
        "--rectangle-cut-mode",
        "window-exact",
        "--max-exact-rectangle-clauses-per-rule",
        "8",
        "--max-rectangle-checks",
        "250",
        "--rectangle-check-order",
        "balanced",
    ),
    "ordered-exact8-rect250-lazy": (
        "--pairwise-mode",
        "lazy",
        "--rectangle-cut-mode",
        "ordered-exact",
        "--max-exact-rectangle-clauses-per-rule",
        "8",
        "--max-rectangle-checks",
        "250",
    ),
    "order-strip-exact8-rect250-lazy": (
        "--pairwise-mode",
        "lazy",
        "--upfront-order-strip-clauses",
        "--rectangle-cut-mode",
        "exact",
        "--max-exact-rectangle-clauses-per-rule",
        "8",
        "--max-rectangle-checks",
        "250",
    ),
    "order-strip-ordered-exact8-rect250-lazy": (
        "--pairwise-mode",
        "lazy",
        "--upfront-order-strip-clauses",
        "--rectangle-cut-mode",
        "ordered-exact",
        "--max-exact-rectangle-clauses-per-rule",
        "8",
        "--max-rectangle-checks",
        "250",
    ),
    "exact8-expanded-rect250-lazy": (
        "--pairwise-mode",
        "lazy",
        "--lazy-pairwise-cut-mode",
        "expanded",
        "--rectangle-cut-mode",
        "exact",
        "--max-exact-rectangle-clauses-per-rule",
        "8",
        "--max-rectangle-checks",
        "250",
    ),
    "ordered-exact8-expanded-rect250-lazy": (
        "--pairwise-mode",
        "lazy",
        "--lazy-pairwise-cut-mode",
        "expanded",
        "--rectangle-cut-mode",
        "ordered-exact",
        "--max-exact-rectangle-clauses-per-rule",
        "8",
        "--max-rectangle-checks",
        "250",
    ),
    "strip-cardinality-rect250-lazy": (
        "--pairwise-mode",
        "lazy",
        "--rectangle-cut-mode",
        "strip-cardinality",
        "--cardinality-encoding",
        "kmtotalizer",
        "--max-rectangle-checks",
        "250",
    ),
    "strip-cardinality-expanded-rect250-lazy": (
        "--pairwise-mode",
        "lazy",
        "--lazy-pairwise-cut-mode",
        "expanded",
        "--rectangle-cut-mode",
        "strip-cardinality",
        "--cardinality-encoding",
        "kmtotalizer",
        "--max-rectangle-checks",
        "250",
    ),
    "promoted-kmtotalizer-rect250-history-lazy": (
        "--pairwise-mode",
        "lazy",
        "--rectangle-cut-mode",
        "promoted-cardinality",
        "--cardinality-encoding",
        "kmtotalizer",
        "--max-rectangle-checks",
        "250",
        "--refinement-suggestion-source",
        "history",
    ),
    "promoted-kmtotalizer-rect250-center-lazy": (
        "--pairwise-mode",
        "lazy",
        "--rectangle-cut-mode",
        "promoted-cardinality",
        "--cardinality-encoding",
        "kmtotalizer",
        "--max-rectangle-checks",
        "250",
        "--center-search",
    ),
    "promoted-kmtotalizer-rect250-square-lazy": (
        "--pairwise-mode",
        "lazy",
        "--rectangle-cut-mode",
        "promoted-cardinality",
        "--cardinality-encoding",
        "kmtotalizer",
        "--max-rectangle-checks",
        "250",
        "--square-search",
    ),
    "promoted-kmtotalizer-rect250-square-history-lazy": (
        "--pairwise-mode",
        "lazy",
        "--rectangle-cut-mode",
        "promoted-cardinality",
        "--cardinality-encoding",
        "kmtotalizer",
        "--max-rectangle-checks",
        "250",
        "--square-search",
        "--refinement-suggestion-source",
        "history",
    ),
    "exact8-rect250-square-fast-limit-history-lazy": (
        "--pairwise-mode",
        "lazy",
        "--rectangle-cut-mode",
        "exact",
        "--max-exact-rectangle-clauses-per-rule",
        "8",
        "--max-rectangle-checks",
        "250",
        "--square-search",
        "--square-search-starts",
        "1",
        "--square-search-maxiter",
        "100",
        "--search-on-limit",
        "--refinement-suggestion-source",
        "history",
    ),
    "promoted-kmtotalizer-rect250-square-fast-limit-history-lazy": (
        "--pairwise-mode",
        "lazy",
        "--rectangle-cut-mode",
        "promoted-cardinality",
        "--cardinality-encoding",
        "kmtotalizer",
        "--max-rectangle-checks",
        "250",
        "--square-search",
        "--square-search-starts",
        "1",
        "--square-search-maxiter",
        "100",
        "--search-on-limit",
        "--refinement-suggestion-source",
        "history",
    ),
    "promoted-kmtotalizer-rect250-center-interval-lazy": (
        "--pairwise-mode",
        "lazy",
        "--rectangle-cut-mode",
        "promoted-cardinality",
        "--cardinality-encoding",
        "kmtotalizer",
        "--max-rectangle-checks",
        "250",
        "--center-interval-cuts",
    ),
    "periodic-center-exact8-rect250-lazy": (
        "--pairwise-mode",
        "lazy",
        "--rectangle-cut-mode",
        "exact",
        "--max-exact-rectangle-clauses-per-rule",
        "8",
        "--max-rectangle-checks",
        "250",
        "--center-interval-cuts",
        "--center-interval-period",
        "25",
        "--center-interval-max-nodes",
        "5000",
    ),
    "periodic-center-promoted-kmtotalizer-rect250-lazy": (
        "--pairwise-mode",
        "lazy",
        "--rectangle-cut-mode",
        "promoted-cardinality",
        "--cardinality-encoding",
        "kmtotalizer",
        "--max-rectangle-checks",
        "250",
        "--center-interval-cuts",
        "--center-interval-period",
        "25",
        "--center-interval-max-nodes",
        "5000",
    ),
    "promoted-kmtotalizer-rect250-chain-lazy": (
        "--pairwise-mode",
        "lazy",
        "--rectangle-cut-mode",
        "promoted-cardinality",
        "--cardinality-encoding",
        "kmtotalizer",
        "--max-rectangle-checks",
        "250",
        "--ordered-chain-cuts",
    ),
    "promoted-kmtotalizer-rect250-history-chain-lazy": (
        "--pairwise-mode",
        "lazy",
        "--rectangle-cut-mode",
        "promoted-cardinality",
        "--cardinality-encoding",
        "kmtotalizer",
        "--max-rectangle-checks",
        "250",
        "--refinement-suggestion-source",
        "history",
        "--ordered-chain-cuts",
    ),
    "promoted-kmtotalizer-rect250-triple-lazy": (
        "--pairwise-mode",
        "lazy",
        "--rectangle-cut-mode",
        "promoted-cardinality",
        "--cardinality-encoding",
        "kmtotalizer",
        "--max-rectangle-checks",
        "250",
        "--triple-area-cuts",
    ),
    "promoted-kmtotalizer-rect250-squeeze-lazy": (
        "--pairwise-mode",
        "lazy",
        "--rectangle-cut-mode",
        "promoted-cardinality",
        "--cardinality-encoding",
        "kmtotalizer",
        "--max-rectangle-checks",
        "250",
        "--distance-squeeze-cuts",
    ),
    "promoted-kmtotalizer-rect250-history-triple-lazy": (
        "--pairwise-mode",
        "lazy",
        "--rectangle-cut-mode",
        "promoted-cardinality",
        "--cardinality-encoding",
        "kmtotalizer",
        "--max-rectangle-checks",
        "250",
        "--refinement-suggestion-source",
        "history",
        "--triple-area-cuts",
    ),
    "promoted-kmtotalizer-rect250-triple-chain-lazy": (
        "--pairwise-mode",
        "lazy",
        "--rectangle-cut-mode",
        "promoted-cardinality",
        "--cardinality-encoding",
        "kmtotalizer",
        "--max-rectangle-checks",
        "250",
        "--triple-area-cuts",
        "--ordered-chain-cuts",
    ),
    "promoted-kmtotalizer-rect250-triple-squeeze-chain-lazy": (
        "--pairwise-mode",
        "lazy",
        "--rectangle-cut-mode",
        "promoted-cardinality",
        "--cardinality-encoding",
        "kmtotalizer",
        "--max-rectangle-checks",
        "250",
        "--triple-area-cuts",
        "--distance-squeeze-cuts",
        "--ordered-chain-cuts",
    ),
    "promoted-kmtotalizer-rect1000-lazy": (
        "--pairwise-mode",
        "lazy",
        "--rectangle-cut-mode",
        "promoted-cardinality",
        "--cardinality-encoding",
        "kmtotalizer",
        "--max-rectangle-checks",
        "1000",
    ),
    "promoted-kmtotalizer-adaptive-rect-lazy": (
        "--pairwise-mode",
        "lazy",
        "--rectangle-cut-mode",
        "promoted-cardinality",
        "--cardinality-encoding",
        "kmtotalizer",
        "--max-rectangle-checks",
        "2000000",
        "--initial-rectangle-checks",
        "250",
        "--rectangle-check-growth-interval",
        "50",
        "--rectangle-check-growth-factor",
        "8",
    ),
    "promoted-kmtotalizer-adaptive-rect-history-lazy": (
        "--pairwise-mode",
        "lazy",
        "--rectangle-cut-mode",
        "promoted-cardinality",
        "--cardinality-encoding",
        "kmtotalizer",
        "--max-rectangle-checks",
        "2000000",
        "--initial-rectangle-checks",
        "250",
        "--rectangle-check-growth-interval",
        "50",
        "--rectangle-check-growth-factor",
        "8",
        "--refinement-suggestion-source",
        "history",
    ),
    "promoted-kmtotalizer-expanded-pairwise-lazy": (
        "--pairwise-mode",
        "lazy",
        "--lazy-pairwise-cut-mode",
        "expanded",
        "--rectangle-cut-mode",
        "promoted-cardinality",
        "--cardinality-encoding",
        "kmtotalizer",
    ),
    "promoted-cardnet-lazy": (
        "--pairwise-mode",
        "lazy",
        "--rectangle-cut-mode",
        "promoted-cardinality",
        "--cardinality-encoding",
        "cardnetwrk",
    ),
    "promoted-sortnet-lazy": (
        "--pairwise-mode",
        "lazy",
        "--rectangle-cut-mode",
        "promoted-cardinality",
        "--cardinality-encoding",
        "sortnetwrk",
    ),
    "promote8-lazy": (
        "--pairwise-mode",
        "lazy",
        "--max-exact-rectangle-clauses-per-rule",
        "8",
        "--promote-truncated-rectangle-cardinality",
    ),
    "promote32-lazy": (
        "--pairwise-mode",
        "lazy",
        "--max-exact-rectangle-clauses-per-rule",
        "32",
        "--promote-truncated-rectangle-cardinality",
    ),
    "window-lazy": (
        "--pairwise-mode",
        "lazy",
        "--exact-rectangle-subset-order",
        "window",
    ),
    "expanded-pairwise-lazy": (
        "--pairwise-mode",
        "lazy",
        "--lazy-pairwise-cut-mode",
        "expanded",
    ),
    "symmetry-lazy": (
        "--pairwise-mode",
        "lazy",
        "--break-vertical-reflection",
    ),
    "exact-upfront": (),
    "current-lazy": (
        "--pairwise-mode",
        "lazy",
        "--rectangle-cut-mode",
        "current",
    ),
    "strip-cardinality-lazy": (
        "--pairwise-mode",
        "lazy",
        "--rectangle-cut-mode",
        "strip-cardinality",
    ),
    "upfront-strips-lazy": (
        "--pairwise-mode",
        "lazy",
        "--upfront-axis-strip-cardinality",
    ),
    "upfront128-strips-lazy": (
        "--pairwise-mode",
        "lazy",
        "--upfront-axis-strip-cardinality",
        "--max-upfront-axis-strip-cardinality-rules",
        "128",
    ),
    "upfront128-balanced-strips-lazy": (
        "--pairwise-mode",
        "lazy",
        "--upfront-axis-strip-cardinality",
        "--max-upfront-axis-strip-cardinality-rules",
        "128",
        "--upfront-axis-strip-selection",
        "balanced",
    ),
    "upfront-frontier-strips-lazy": (
        "--pairwise-mode",
        "lazy",
        "--upfront-axis-strip-cardinality",
        "--upfront-axis-strip-frontier",
    ),
    "upfront128-frontier-strips-lazy": (
        "--pairwise-mode",
        "lazy",
        "--upfront-axis-strip-cardinality",
        "--upfront-axis-strip-frontier",
        "--max-upfront-axis-strip-cardinality-rules",
        "128",
    ),
    "cardinality-lazy": (
        "--pairwise-mode",
        "lazy",
        "--rectangle-cut-mode",
        "cardinality",
    ),
    "no-pairwise-exact": ("--pairwise-mode", "none"),
}


def parse_case(text: str) -> tuple[str, str, int]:
    separator = "," if "," in text else "x"
    parts = [part.strip() for part in text.split(separator)]
    if len(parts) != 3:
        raise argparse.ArgumentTypeError("cases must be formatted as a,b,n or axbxn")
    try:
        n = int(parts[2])
    except ValueError as error:
        raise argparse.ArgumentTypeError("case target n must be an integer") from error
    return parts[0], parts[1], n


def parse_fraction(text: str) -> Fraction:
    try:
        return Fraction(text)
    except (ValueError, ZeroDivisionError) as error:
        raise argparse.ArgumentTypeError(f"invalid rational bound: {text}") from error


def atlas_gap_cases(
    atlas_path: Path,
    *,
    limit: int,
    min_gap: int,
    min_a: Fraction | None,
    max_a: Fraction | None,
    min_b: Fraction | None,
    max_b: Fraction | None,
    min_upper: int | None,
    max_upper: int | None,
    repeat_uppers: bool,
) -> list[tuple[str, str, int]]:
    if limit <= 0:
        return []
    rows: list[tuple[int, int, int, int, int, str, str, int]] = []
    with atlas_path.open(newline="") as file:
        for row in csv.DictReader(file):
            gap = int(row["gap"])
            if gap < min_gap:
                continue
            upper = int(row["upper"])
            if upper <= 0:
                continue
            if min_upper is not None and upper < min_upper:
                continue
            if max_upper is not None and upper > max_upper:
                continue
            a_index = int(row["a_index"])
            b_index = int(row["b_index"])
            if a_index <= 0 or b_index <= 0 or a_index > b_index:
                continue
            a = Fraction(row["a"])
            b = Fraction(row["b"])
            if min_a is not None and a < min_a:
                continue
            if max_a is not None and a > max_a:
                continue
            if min_b is not None and b < min_b:
                continue
            if max_b is not None and b > max_b:
                continue
            rows.append(
                (
                    -gap,
                    -upper,
                    -(a_index * b_index),
                    -a_index,
                    -b_index,
                    row["a"],
                    row["b"],
                    upper,
                )
            )
    cases: list[tuple[str, str, int]] = []
    seen_uppers: set[int] = set()
    for *_, a, b, upper in sorted(rows):
        if not repeat_uppers and upper in seen_uppers:
            continue
        cases.append((a, b, upper))
        seen_uppers.add(upper)
        if len(cases) >= limit:
            break
    return cases


def run_case(
    *,
    case: tuple[str, str, int],
    variant: str,
    atlas_path: Path,
    ignore_full_atlas_upper: bool,
    max_iterations: int,
    max_pair_clauses: int,
    max_rectangle_checks: int,
    max_violations_per_iteration: int,
    max_exact_rectangle_clauses_per_rule: int,
    refinement_suggestions: int,
    line_sat_extra_args: tuple[str, ...],
    extra_x_lines: tuple[str, ...],
    extra_y_lines: tuple[str, ...],
    solver: str,
) -> dict[str, object]:
    a, b, n = case
    line_sat_parser = build_line_sat_parser()
    argv = [
        "--a",
        a,
        "--b",
        b,
        "--n",
        str(n),
        "--atlas-path",
        str(atlas_path),
        "--solver",
        solver,
        "--max-iterations",
        str(max_iterations),
        "--max-pair-clauses",
        str(max_pair_clauses),
        "--max-rectangle-checks",
        str(max_rectangle_checks),
        "--max-violations-per-iteration",
        str(max_violations_per_iteration),
        "--max-exact-rectangle-clauses-per-rule",
        str(max_exact_rectangle_clauses_per_rule),
        "--refinement-suggestions",
        str(refinement_suggestions),
        *VARIANTS[variant],
        *line_sat_extra_args,
    ]
    if ignore_full_atlas_upper:
        argv.append("--ignore-full-atlas-upper")
    for line in extra_x_lines:
        argv.extend(("--extra-x-line", line))
    for line in extra_y_lines:
        argv.extend(("--extra-y-line", line))
    args = line_sat_parser.parse_args(argv)
    started = time.monotonic()
    try:
        result = solve(args)
        error = ""
    except SystemExit as exc:
        result = {
            "status": "error",
            "error": str(exc),
            "elapsed_seconds": time.monotonic() - started,
        }
        error = str(exc)
    result["case"] = {"a": a, "b": b, "n": n}
    result["variant"] = variant
    result["line_sat_extra_args"] = list(line_sat_extra_args)
    result["extra_x_lines"] = list(extra_x_lines)
    result["extra_y_lines"] = list(extra_y_lines)
    if error:
        result["error"] = error
    return result


def refinement_line_additions(
    result: dict[str, object],
    *,
    existing_x: set[str],
    existing_y: set[str],
    limit: int,
    selection: str,
) -> tuple[list[str], list[str]]:
    suggestions = result.get("refinement_suggestions") or []
    if not isinstance(suggestions, list) or limit <= 0:
        return [], []
    extra_x: list[str] = []
    extra_y: list[str] = []

    def add_suggestion(suggestion: object) -> bool:
        if not isinstance(suggestion, dict):
            return False
        coordinate = suggestion.get("coordinate")
        axis = suggestion.get("axis")
        if not isinstance(coordinate, str):
            return False
        if axis == "x" and coordinate not in existing_x:
            extra_x.append(coordinate)
            existing_x.add(coordinate)
            return True
        if axis == "y" and coordinate not in existing_y:
            extra_y.append(coordinate)
            existing_y.add(coordinate)
            return True
        return False

    def suggestion_reasons(suggestion: object) -> list[str]:
        if not isinstance(suggestion, dict):
            return []
        reasons = suggestion.get("reasons")
        if not isinstance(reasons, list):
            return []
        return [str(reason) for reason in reasons]

    def suggestion_key(suggestion: object) -> tuple[str, str] | None:
        if not isinstance(suggestion, dict):
            return None
        axis = suggestion.get("axis")
        coordinate = suggestion.get("coordinate")
        if axis not in {"x", "y"} or not isinstance(coordinate, str):
            return None
        return str(axis), coordinate

    def overlap_prioritized_suggestions() -> list[object]:
        prioritized: list[object] = []
        seen_keys: set[tuple[str, str]] = set()

        def collect(reason: str) -> None:
            for suggestion in suggestions:
                key = suggestion_key(suggestion)
                if key is None or key in seen_keys:
                    continue
                if reason not in suggestion_reasons(suggestion):
                    continue
                prioritized.append(suggestion)
                seen_keys.add(key)

        collect("square_search_worst_overlap_midpoint")
        collect("square_search_overlap_midpoint")
        collect("square_search_center")
        for suggestion in suggestions:
            key = suggestion_key(suggestion)
            if key is None or key in seen_keys:
                continue
            prioritized.append(suggestion)
            seen_keys.add(key)
        return prioritized

    def add_axis_balanced(ordered_suggestions: Sequence[object]) -> None:
        by_axis: dict[str, list[object]] = {"x": [], "y": []}
        for suggestion in ordered_suggestions:
            key = suggestion_key(suggestion)
            if key is None:
                continue
            by_axis[key[0]].append(suggestion)
        first_axis = "x"
        for suggestion in ordered_suggestions:
            key = suggestion_key(suggestion)
            if key is not None:
                first_axis = key[0]
                break
        axes = [first_axis, "y" if first_axis == "x" else "x"]
        offsets = {"x": 0, "y": 0}
        while len(extra_x) + len(extra_y) < limit:
            changed = False
            for axis in axes:
                while offsets[axis] < len(by_axis[axis]):
                    suggestion = by_axis[axis][offsets[axis]]
                    offsets[axis] += 1
                    if add_suggestion(suggestion):
                        changed = True
                        break
                if len(extra_x) + len(extra_y) >= limit:
                    break
            if not changed:
                break

    if selection == "overlap":
        for suggestion in overlap_prioritized_suggestions():
            add_suggestion(suggestion)
            if len(extra_x) + len(extra_y) >= limit:
                break
        return extra_x, extra_y

    if selection == "overlap-balanced":
        add_axis_balanced(overlap_prioritized_suggestions())
        return extra_x, extra_y

    if selection == "search":
        search_suggestions: list[object] = []
        other_suggestions: list[object] = []
        for suggestion in suggestions:
            reasons = suggestion_reasons(suggestion)
            if any(reason.startswith("square_search_") for reason in reasons):
                search_suggestions.append(suggestion)
            else:
                other_suggestions.append(suggestion)
        for suggestion in [*search_suggestions, *other_suggestions]:
            add_suggestion(suggestion)
            if len(extra_x) + len(extra_y) >= limit:
                break
        return extra_x, extra_y

    if selection == "balanced":
        add_axis_balanced(suggestions)
        return extra_x, extra_y

    if selection == "diverse":
        by_bucket: dict[tuple[str, str], list[object]] = {}
        bucket_order: list[tuple[str, str]] = []
        for suggestion in suggestions:
            if not isinstance(suggestion, dict):
                continue
            axis = suggestion.get("axis")
            if axis not in {"x", "y"}:
                continue
            reasons = suggestion_reasons(suggestion) or ["unknown"]
            for reason in reasons:
                bucket = (reason, str(axis))
                if bucket not in by_bucket:
                    by_bucket[bucket] = []
                    bucket_order.append(bucket)
                by_bucket[bucket].append(suggestion)
        offsets = {bucket: 0 for bucket in bucket_order}
        while len(extra_x) + len(extra_y) < limit:
            changed = False
            for bucket in bucket_order:
                while offsets[bucket] < len(by_bucket[bucket]):
                    suggestion = by_bucket[bucket][offsets[bucket]]
                    offsets[bucket] += 1
                    if add_suggestion(suggestion):
                        changed = True
                        break
                if len(extra_x) + len(extra_y) >= limit:
                    break
            if not changed:
                break
        return extra_x, extra_y

    for suggestion in suggestions:
        add_suggestion(suggestion)
        if len(extra_x) + len(extra_y) >= limit:
            break
    return extra_x, extra_y


def result_row(result: dict[str, object]) -> dict[str, object]:
    case = result["case"]
    assert isinstance(case, dict)
    suggestions = result.get("refinement_suggestions") or []
    first_suggestion = suggestions[0] if isinstance(suggestions, list) and suggestions else {}
    first_suggestion_reasons = (
        first_suggestion.get("reasons", [])
        if isinstance(first_suggestion, dict)
        else []
    )
    first_suggestion_squares = (
        first_suggestion.get("squares", [])
        if isinstance(first_suggestion, dict)
        else []
    )
    center_search = result.get("center_search_result") or {}
    if not isinstance(center_search, dict):
        center_search = {}
    square_search = result.get("square_search_result") or {}
    if not isinstance(square_search, dict):
        square_search = {}
    center_interval = result.get("last_center_interval_check") or {}
    if not isinstance(center_interval, dict):
        center_interval = {}
    corner_sat = result.get("last_corner_sat_check") or {}
    if not isinstance(corner_sat, dict):
        corner_sat = {}
    orientation_cell = result.get("last_orientation_cell_check") or {}
    if not isinstance(orientation_cell, dict):
        orientation_cell = {}
    iterations = int(result.get("cegar_iterations", 0) or 0)
    elapsed_seconds = float(result.get("elapsed_seconds", 0.0))
    rectangle_scan_seconds = float(result.get("cegar_rectangle_scan_seconds", 0.0))
    total_rectangle_checks = int(result.get("total_rectangle_checks", 0) or 0)
    lazy_rectangle_cuts = int(result.get("lazy_rectangle_cuts", 0) or 0)
    lazy_pairwise_cuts = int(result.get("lazy_pairwise_cuts", 0) or 0)
    lazy_pairwise_cut_literals = int(
        result.get("lazy_pairwise_cut_literals", 0) or 0
    )
    lazy_triple_area_cuts = int(result.get("lazy_triple_area_cuts", 0) or 0)
    lazy_distance_squeeze_cuts = int(
        result.get("lazy_distance_squeeze_cuts", 0) or 0
    )
    lazy_rotated_projection_cuts = int(
        result.get("lazy_rotated_projection_cuts", 0) or 0
    )
    lazy_ordered_chain_cuts = int(result.get("lazy_ordered_chain_cuts", 0) or 0)
    lazy_corner_sat_cuts = int(result.get("lazy_corner_sat_cuts", 0) or 0)
    lazy_orientation_cell_cuts = int(
        result.get("lazy_orientation_cell_cuts", 0) or 0
    )

    def per_iteration(value: int | float) -> str:
        return f"{value / iterations:.6f}" if iterations else ""

    def rectangle_scan_us_per_check() -> str:
        if total_rectangle_checks <= 0:
            return ""
        return f"{1_000_000 * rectangle_scan_seconds / total_rectangle_checks:.6f}"

    def worst_pair_localization() -> dict[str, str]:
        worst_pair = square_search.get("worst_pair")
        center_boxes = result.get("center_boxes")
        if not isinstance(worst_pair, list) or len(worst_pair) != 2:
            return {}
        if not isinstance(center_boxes, list):
            return {}
        boxes_by_square: dict[int, dict[str, object]] = {}
        for box in center_boxes:
            if not isinstance(box, dict):
                continue
            square = box.get("square")
            if isinstance(square, int):
                boxes_by_square[square] = box
        pair_boxes = [boxes_by_square.get(index) for index in worst_pair]
        if any(box is None for box in pair_boxes):
            return {}

        x_lows: list[Fraction] = []
        x_highs: list[Fraction] = []
        y_lows: list[Fraction] = []
        y_highs: list[Fraction] = []
        x_spans: list[Fraction] = []
        y_spans: list[Fraction] = []
        areas: list[Fraction] = []
        cells: list[str] = []
        for box in pair_boxes:
            assert box is not None
            x_interval = box.get("x_interval")
            y_interval = box.get("y_interval")
            x_indices = box.get("x_line_indices")
            y_indices = box.get("y_line_indices")
            if (
                not isinstance(x_interval, list)
                or not isinstance(y_interval, list)
                or len(x_interval) != 2
                or len(y_interval) != 2
            ):
                return {}
            x_low, x_high = Fraction(str(x_interval[0])), Fraction(str(x_interval[1]))
            y_low, y_high = Fraction(str(y_interval[0])), Fraction(str(y_interval[1]))
            x_span = x_high - x_low
            y_span = y_high - y_low
            x_lows.append(x_low)
            x_highs.append(x_high)
            y_lows.append(y_low)
            y_highs.append(y_high)
            x_spans.append(x_span)
            y_spans.append(y_span)
            areas.append(x_span * y_span)
            if (
                isinstance(x_indices, list)
                and isinstance(y_indices, list)
                and len(x_indices) == 2
                and len(y_indices) == 2
            ):
                cells.append(
                    f"x{x_indices[0]}-{x_indices[1]}:y{y_indices[0]}-{y_indices[1]}"
                )
        hull_width = max(x_highs) - min(x_lows)
        hull_height = max(y_highs) - min(y_lows)
        hull_area = hull_width * hull_height
        total_area = sum(areas, Fraction(0))
        return {
            "square_search_worst_pair_cells": ";".join(cells),
            "square_search_worst_pair_x_spans": ",".join(str(span) for span in x_spans),
            "square_search_worst_pair_y_spans": ",".join(str(span) for span in y_spans),
            "square_search_worst_pair_box_areas": ",".join(str(area) for area in areas),
            "square_search_worst_pair_total_box_area": f"{float(total_area):.6f}",
            "square_search_worst_pair_hull_width": str(hull_width),
            "square_search_worst_pair_hull_height": str(hull_height),
            "square_search_worst_pair_hull_area": f"{float(hull_area):.6f}",
        }

    worst_pair_metrics = worst_pair_localization()

    return {
        "variant": result.get("variant", ""),
        "solver": result.get("solver", ""),
        "a": case.get("a", ""),
        "b": case.get("b", ""),
        "n": case.get("n", ""),
        "refinement_pass": result.get("refinement_pass", ""),
        "refinement_line_selection": result.get("refinement_line_selection", ""),
        "refinement_suggestion_pool": result.get(
            "refinement_suggestion_pool",
            "",
        ),
        "status": result.get("status", ""),
        "elapsed_seconds": f"{float(result.get('elapsed_seconds', 0.0)):.6f}",
        "elapsed_seconds_per_iteration": per_iteration(elapsed_seconds),
        "solve_seconds": f"{float(result.get('cegar_solve_seconds', 0.0)):.6f}",
        "model_decode_seconds": (
            f"{float(result.get('cegar_model_decode_seconds', 0.0)):.6f}"
        ),
        "center_search_seconds": (
            f"{float(result.get('center_search_seconds', 0.0)):.6f}"
        ),
        "square_search_seconds": (
            f"{float(result.get('square_search_seconds', 0.0)):.6f}"
        ),
        "center_interval_check_seconds": (
            f"{float(result.get('center_interval_check_seconds', 0.0)):.6f}"
        ),
        "corner_sat_check_seconds": (
            f"{float(result.get('corner_sat_check_seconds', 0.0)):.6f}"
        ),
        "orientation_cell_check_seconds": (
            f"{float(result.get('orientation_cell_check_seconds', 0.0)):.6f}"
        ),
        "orientation_cell_expansion_seconds": (
            f"{float(result.get('orientation_cell_expansion_seconds', 0.0)):.6f}"
        ),
        "orientation_cell_minimization_seconds": (
            f"{float(result.get('orientation_cell_minimization_seconds', 0.0)):.6f}"
        ),
        "pairwise_scan_seconds": (
            f"{float(result.get('cegar_pairwise_scan_seconds', 0.0)):.6f}"
        ),
        "triple_area_scan_seconds": (
            f"{float(result.get('cegar_triple_area_scan_seconds', 0.0)):.6f}"
        ),
        "distance_squeeze_scan_seconds": (
            f"{float(result.get('cegar_distance_squeeze_scan_seconds', 0.0)):.6f}"
        ),
        "rotated_projection_scan_seconds": (
            f"{float(result.get('cegar_rotated_projection_scan_seconds', 0.0)):.6f}"
        ),
        "ordered_chain_scan_seconds": (
            f"{float(result.get('cegar_ordered_chain_scan_seconds', 0.0)):.6f}"
        ),
        "rectangle_scan_seconds": (
            f"{float(result.get('cegar_rectangle_scan_seconds', 0.0)):.6f}"
        ),
        "pairwise_cut_seconds": (
            f"{float(result.get('cegar_pairwise_cut_seconds', 0.0)):.6f}"
        ),
        "triple_area_cut_seconds": (
            f"{float(result.get('cegar_triple_area_cut_seconds', 0.0)):.6f}"
        ),
        "distance_squeeze_cut_seconds": (
            f"{float(result.get('cegar_distance_squeeze_cut_seconds', 0.0)):.6f}"
        ),
        "ordered_chain_cut_seconds": (
            f"{float(result.get('cegar_ordered_chain_cut_seconds', 0.0)):.6f}"
        ),
        "rectangle_cut_seconds": (
            f"{float(result.get('cegar_rectangle_cut_seconds', 0.0)):.6f}"
        ),
        "rectangle_scan_us_per_check": rectangle_scan_us_per_check(),
        "iterations": result.get("cegar_iterations", ""),
        "break_vertical_reflection": result.get("break_vertical_reflection", ""),
        "ignore_full_atlas_upper": result.get("ignore_full_atlas_upper", ""),
        "refinement_suggestion_source": result.get(
            "refinement_suggestion_source",
            "",
        ),
        "upfront_axis_strip_frontier": result.get(
            "upfront_axis_strip_frontier",
            "",
        ),
        "upfront_order_strip_clauses": result.get(
            "upfront_order_strip_clauses",
            "",
        ),
        "upfront_order_strip_candidate_rules": result.get(
            "upfront_order_strip_candidate_rules",
            "",
        ),
        "upfront_order_strip_rules": result.get("upfront_order_strip_rules", ""),
        "upfront_order_strip_clause_count": result.get(
            "upfront_order_strip_clause_count",
            "",
        ),
        "upfront_order_strip_truncated": result.get(
            "upfront_order_strip_truncated",
            "",
        ),
        "max_upfront_order_strip_clauses": result.get(
            "max_upfront_order_strip_clauses",
            "",
        ),
        "upfront_axis_strip_candidate_rules": result.get(
            "upfront_axis_strip_candidate_rules",
            "",
        ),
        "upfront_axis_strip_rules": result.get("upfront_axis_strip_rules", ""),
        "upfront_axis_strip_clauses": result.get("upfront_axis_strip_clauses", ""),
        "upfront_axis_strip_truncated": result.get(
            "upfront_axis_strip_truncated",
            "",
        ),
        "upfront_axis_strip_selection": result.get(
            "upfront_axis_strip_selection",
            "",
        ),
        "max_upfront_axis_strip_rules": result.get(
            "max_upfront_axis_strip_cardinality_rules",
            "",
        ),
        "lazy_pairwise_cut_mode": result.get("lazy_pairwise_cut_mode", ""),
        "center_search": result.get("center_search", ""),
        "center_search_status": center_search.get("status", ""),
        "center_search_starts": center_search.get("starts", ""),
        "center_search_maxiter": result.get("center_search_maxiter", ""),
        "center_search_min_margin": center_search.get("min_margin", ""),
        "square_search": result.get("square_search", ""),
        "square_search_status": square_search.get("status", ""),
        "square_search_starts": square_search.get("starts", ""),
        "square_search_maxiter": result.get("square_search_maxiter", ""),
        "square_search_max_overlap": square_search.get("max_overlap", ""),
        "square_search_sum_overlap_squared": square_search.get(
            "sum_overlap_squared",
            "",
        ),
        "square_search_worst_pair": (
            ",".join(str(index) for index in square_search.get("worst_pair", []))
            if isinstance(square_search.get("worst_pair"), list)
            else ""
        ),
        "square_search_worst_margin": square_search.get("worst_margin", ""),
        "square_search_worst_pair_cells": worst_pair_metrics.get(
            "square_search_worst_pair_cells",
            "",
        ),
        "square_search_worst_pair_x_spans": worst_pair_metrics.get(
            "square_search_worst_pair_x_spans",
            "",
        ),
        "square_search_worst_pair_y_spans": worst_pair_metrics.get(
            "square_search_worst_pair_y_spans",
            "",
        ),
        "square_search_worst_pair_box_areas": worst_pair_metrics.get(
            "square_search_worst_pair_box_areas",
            "",
        ),
        "square_search_worst_pair_total_box_area": worst_pair_metrics.get(
            "square_search_worst_pair_total_box_area",
            "",
        ),
        "square_search_worst_pair_hull_width": worst_pair_metrics.get(
            "square_search_worst_pair_hull_width",
            "",
        ),
        "square_search_worst_pair_hull_height": worst_pair_metrics.get(
            "square_search_worst_pair_hull_height",
            "",
        ),
        "square_search_worst_pair_hull_area": worst_pair_metrics.get(
            "square_search_worst_pair_hull_area",
            "",
        ),
        "search_on_limit": result.get("search_on_limit", ""),
        "center_interval_cuts": result.get("center_interval_cuts", ""),
        "center_interval_status": center_interval.get("status", ""),
        "center_interval_nodes": center_interval.get("nodes", ""),
        "center_interval_depth": center_interval.get("resolution_depth", ""),
        "center_interval_max_nodes": result.get("center_interval_max_nodes", ""),
        "center_interval_period": result.get("center_interval_period", ""),
        "center_interval_checks": result.get("center_interval_checks", ""),
        "corner_sat_cuts": result.get("corner_sat_cuts", ""),
        "corner_sat_status": corner_sat.get("status", ""),
        "corner_sat_variables": corner_sat.get("variables", ""),
        "corner_sat_exactly_clauses": corner_sat.get("exactly_clauses", ""),
        "corner_sat_incompatibility_clauses": corner_sat.get(
            "incompatibility_clauses",
            "",
        ),
        "corner_sat_pair_checks": corner_sat.get("pair_checks", ""),
        "corner_sat_seconds": corner_sat.get("elapsed_seconds", ""),
        "corner_sat_checks": result.get("corner_sat_checks", ""),
        "corner_grid": result.get("corner_grid", ""),
        "corner_grid_floor": result.get("corner_grid_floor", ""),
        "corner_center_subdivisions": result.get(
            "corner_center_subdivisions",
            "",
        ),
        "corner_sat_max_corner_cells_per_center": result.get(
            "corner_sat_max_corner_cells_per_center",
            "",
        ),
        "corner_sat_max_pair_checks": result.get(
            "corner_sat_max_pair_checks",
            "",
        ),
        "corner_sat_minimize": result.get("corner_sat_minimize", ""),
        "corner_local_search_starts": result.get(
            "corner_local_search_starts",
            "",
        ),
        "corner_local_search_tolerance": result.get(
            "corner_local_search_tolerance",
            "",
        ),
        "orientation_cell_cuts": result.get("orientation_cell_cuts", ""),
        "orientation_cell_cut_mode": result.get("orientation_cell_cut_mode", ""),
        "orientation_cell_status": orientation_cell.get("status", ""),
        "orientation_cell_nodes": orientation_cell.get("nodes", ""),
        "orientation_cell_max_nodes": result.get(
            "orientation_cell_max_nodes",
            "",
        ),
        "orientation_cell_max_depth": result.get(
            "orientation_cell_max_depth",
            "",
        ),
        "orientation_cell_timeout_seconds": result.get(
            "orientation_cell_timeout_seconds",
            "",
        ),
        "orientation_cell_period": result.get("orientation_cell_period", ""),
        "orientation_cell_minimize": result.get("orientation_cell_minimize", ""),
        "orientation_cell_minimize_mode": result.get(
            "orientation_cell_minimize_mode",
            "",
        ),
        "orientation_cell_minimize_min_size": result.get(
            "orientation_cell_minimize_min_size",
            "",
        ),
        "orientation_cell_minimize_max_size": result.get(
            "orientation_cell_minimize_max_size",
            "",
        ),
        "orientation_cell_max_minimization_checks": result.get(
            "orientation_cell_max_minimization_checks",
            "",
        ),
        "orientation_cell_minimization_timeout_seconds": result.get(
            "orientation_cell_minimization_timeout_seconds",
            "",
        ),
        "orientation_cell_expansion_timeout_seconds": result.get(
            "orientation_cell_expansion_timeout_seconds",
            "",
        ),
        "orientation_cell_position_branch_weight": result.get(
            "orientation_cell_position_branch_weight",
            "",
        ),
        "orientation_cell_checks": result.get("orientation_cell_checks", ""),
        "orientation_cell_minimization_checks": result.get(
            "orientation_cell_minimization_checks",
            "",
        ),
        "orientation_cell_expansion_checks": result.get(
            "orientation_cell_expansion_checks",
            "",
        ),
        "orientation_cell_max_expansion_checks": result.get(
            "orientation_cell_max_expansion_checks",
            "",
        ),
        "orientation_cell_seconds": (
            f"{float(result.get('orientation_cell_check_seconds', 0.0)):.6f}"
        ),
        "triple_area_cuts": result.get("triple_area_cuts", ""),
        "max_triple_area_violations_per_iteration": result.get(
            "max_triple_area_violations_per_iteration",
            "",
        ),
        "distance_squeeze_cuts": result.get("distance_squeeze_cuts", ""),
        "max_distance_squeeze_violations_per_iteration": result.get(
            "max_distance_squeeze_violations_per_iteration",
            "",
        ),
        "rotated_projection_cuts": result.get("rotated_projection_cuts", ""),
        "rotated_projection_cut_mode": result.get(
            "rotated_projection_cut_mode",
            "",
        ),
        "rotated_projection_direction_max": result.get(
            "rotated_projection_direction_max",
            "",
        ),
        "max_rotated_projection_violations_per_iteration": result.get(
            "max_rotated_projection_violations_per_iteration",
            "",
        ),
        "ordered_chain_cuts": result.get("ordered_chain_cuts", ""),
        "ordered_chain_axis": result.get("ordered_chain_axis", ""),
        "ordered_chain_tolerance": result.get("ordered_chain_tolerance", ""),
        "max_ordered_chain_violations_per_iteration": result.get(
            "max_ordered_chain_violations_per_iteration",
            "",
        ),
        "rectangle_cut_mode": result.get("rectangle_cut_mode", ""),
        "rectangle_violation_selection": result.get(
            "rectangle_violation_selection",
            "",
        ),
        "rectangle_check_order": result.get("rectangle_check_order", ""),
        "projection_strip_rectangle_bounds": result.get(
            "projection_strip_rectangle_bounds",
            "",
        ),
        "max_rectangle_checks": result.get("max_rectangle_checks", ""),
        "initial_rectangle_checks": result.get("initial_rectangle_checks", ""),
        "rectangle_check_growth_interval": result.get(
            "rectangle_check_growth_interval",
            "",
        ),
        "rectangle_check_growth_factor": result.get(
            "rectangle_check_growth_factor",
            "",
        ),
        "max_rectangle_check_limit_used": result.get(
            "max_rectangle_check_limit_used",
            "",
        ),
        "exact_cap": result.get("max_exact_rectangle_clauses_per_rule", ""),
        "exact_subset_order": result.get("exact_rectangle_subset_order", ""),
        "x_lines": result.get("x_line_count", ""),
        "y_lines": result.get("y_line_count", ""),
        "variables": result.get("variables", ""),
        "initial_clauses": result.get("initial_clauses", ""),
        "pairwise_clauses": result.get("pairwise_clauses", ""),
        "lazy_pairwise_cuts": result.get("lazy_pairwise_cuts", ""),
        "lazy_pairwise_cut_literals": result.get("lazy_pairwise_cut_literals", ""),
        "lazy_ordered_pairwise_cuts": result.get("lazy_ordered_pairwise_cuts", ""),
        "lazy_cell_pairwise_cuts": result.get("lazy_cell_pairwise_cuts", ""),
        "pairwise_expansion_cache_entries": result.get(
            "pairwise_expansion_cache_entries",
            "",
        ),
        "pairwise_expansion_cache_hits": result.get(
            "pairwise_expansion_cache_hits",
            "",
        ),
        "pairwise_expansion_cache_misses": result.get(
            "pairwise_expansion_cache_misses",
            "",
        ),
        "lazy_pairwise_literals_per_cut": (
            f"{lazy_pairwise_cut_literals / lazy_pairwise_cuts:.6f}"
            if lazy_pairwise_cuts
            else ""
        ),
        "lazy_pairwise_cuts_per_iteration": per_iteration(lazy_pairwise_cuts),
        "total_pairwise_violations": result.get("total_pairwise_violations", ""),
        "triple_area_cuts_added": result.get("lazy_triple_area_cuts", ""),
        "triple_area_cuts_per_iteration": per_iteration(lazy_triple_area_cuts),
        "total_triple_area_violations": result.get(
            "total_triple_area_violations",
            "",
        ),
        "distance_squeeze_cuts_added": result.get(
            "lazy_distance_squeeze_cuts",
            "",
        ),
        "distance_squeeze_cuts_per_iteration": per_iteration(
            lazy_distance_squeeze_cuts
        ),
        "total_distance_squeeze_violations": result.get(
            "total_distance_squeeze_violations",
            "",
        ),
        "rotated_projection_cuts_added": result.get(
            "lazy_rotated_projection_cuts",
            "",
        ),
        "rotated_projection_cuts_per_iteration": per_iteration(
            lazy_rotated_projection_cuts
        ),
        "total_rotated_projection_violations": result.get(
            "total_rotated_projection_violations",
            "",
        ),
        "rotated_projection_expansion_cache_entries": result.get(
            "rotated_projection_expansion_cache_entries",
            "",
        ),
        "ordered_chain_cuts_added": result.get("lazy_ordered_chain_cuts", ""),
        "ordered_chain_cuts_per_iteration": per_iteration(lazy_ordered_chain_cuts),
        "total_ordered_chain_violations": result.get(
            "total_ordered_chain_violations",
            "",
        ),
        "center_interval_cuts_added": result.get("lazy_center_interval_cuts", ""),
        "corner_sat_cuts_added": result.get("lazy_corner_sat_cuts", ""),
        "corner_sat_cuts_per_iteration": per_iteration(lazy_corner_sat_cuts),
        "orientation_cell_cuts_added": result.get(
            "lazy_orientation_cell_cuts",
            "",
        ),
        "orientation_cell_cuts_per_iteration": per_iteration(
            lazy_orientation_cell_cuts
        ),
        "rectangle_rules": result.get("lazy_rectangle_rules", ""),
        "total_rectangle_violations": result.get("total_rectangle_violations", ""),
        "total_rectangle_checks": result.get("total_rectangle_checks", ""),
        "total_rectangle_checks_per_iteration": per_iteration(
            total_rectangle_checks
        ),
        "last_rectangle_checks": result.get("last_rectangle_checks", ""),
        "last_rectangle_check_limit": result.get("last_rectangle_check_limit", ""),
        "last_rectangle_checks_truncated": result.get(
            "last_rectangle_checks_truncated",
            "",
        ),
        "rectangle_cuts": result.get("lazy_rectangle_cuts", ""),
        "rectangle_cuts_per_iteration": per_iteration(lazy_rectangle_cuts),
        "rectangle_truncated": result.get("lazy_rectangle_exact_truncated", ""),
        "cardinality_promotions": result.get(
            "lazy_rectangle_cardinality_promotions",
            "",
        ),
        "cardinality_promotion_clauses": result.get(
            "lazy_rectangle_cardinality_promotion_clauses",
            "",
        ),
        "cardinality_encoding": result.get("cardinality_encoding", ""),
        "extra_x_lines": ",".join(str(line) for line in result.get("extra_x_lines", [])),
        "extra_y_lines": ",".join(str(line) for line in result.get("extra_y_lines", [])),
        "line_sat_extra_args": " ".join(
            shlex.quote(str(arg)) for arg in result.get("line_sat_extra_args", [])
        ),
        "refinement_lines_added": result.get("refinement_lines_added", ""),
        "refinement_x_lines_added": result.get("refinement_x_lines_added", ""),
        "refinement_y_lines_added": result.get("refinement_y_lines_added", ""),
        "refinement_x_lines_selected": ",".join(
            str(line) for line in result.get("refinement_x_lines_selected", [])
        ),
        "refinement_y_lines_selected": ",".join(
            str(line) for line in result.get("refinement_y_lines_selected", [])
        ),
        "refinement_suggestion_count": (
            len(suggestions) if isinstance(suggestions, list) else ""
        ),
        "top_refinement": (
            f"{first_suggestion.get('axis')}={first_suggestion.get('coordinate')}"
            if isinstance(first_suggestion, dict) and first_suggestion
            else ""
        ),
        "top_refinement_reasons": (
            ",".join(str(reason) for reason in first_suggestion_reasons)
            if isinstance(first_suggestion_reasons, list)
            else ""
        ),
        "top_refinement_squares": (
            ",".join(str(square) for square in first_suggestion_squares)
            if isinstance(first_suggestion_squares, list)
            else ""
        ),
        "error": result.get("error", ""),
    }


def write_outputs(out_dir: Path, results: list[dict[str, object]]) -> tuple[Path, Path]:
    out_dir.mkdir(parents=True, exist_ok=True)
    json_path = out_dir / "results.json"
    csv_path = out_dir / "summary.csv"
    with json_path.open("w") as file:
        json.dump(results, file, indent=2, sort_keys=True)
        file.write("\n")
    rows = [result_row(result) for result in results]
    with csv_path.open("w", newline="") as file:
        writer = csv.DictWriter(file, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    return json_path, csv_path


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Run repeatable line-side SAT benchmark cases."
    )
    parser.add_argument("--atlas-path", type=Path, default=Path("atlas/bounds.csv"))
    parser.add_argument(
        "--ignore-full-atlas-upper",
        action="store_true",
        help=(
            "pass through to line_sat_impossible so known full-rectangle atlas "
            "uppers do not short-circuit proof-regeneration benchmarks"
        ),
    )
    parser.add_argument(
        "--case",
        action="append",
        type=parse_case,
        default=[],
        help="case as a,b,n or axbxn; repeat to override the default case set",
    )
    parser.add_argument(
        "--atlas-gap-cases",
        type=int,
        default=0,
        help=(
            "append this many current atlas gap rows as benchmark cases; "
            "target n is the current atlas upper bound"
        ),
    )
    parser.add_argument(
        "--atlas-gap-min-gap",
        type=int,
        default=1,
        help="minimum atlas gap for --atlas-gap-cases",
    )
    parser.add_argument(
        "--atlas-gap-min-a",
        type=parse_fraction,
        default=None,
        help="minimum rectangle width included by --atlas-gap-cases",
    )
    parser.add_argument(
        "--atlas-gap-max-a",
        type=parse_fraction,
        default=None,
        help="maximum rectangle width included by --atlas-gap-cases",
    )
    parser.add_argument(
        "--atlas-gap-min-b",
        type=parse_fraction,
        default=None,
        help="minimum rectangle height included by --atlas-gap-cases",
    )
    parser.add_argument(
        "--atlas-gap-max-b",
        type=parse_fraction,
        default=None,
        help="maximum rectangle height included by --atlas-gap-cases",
    )
    parser.add_argument(
        "--atlas-gap-min-upper",
        type=int,
        default=None,
        help="minimum current atlas upper bound included by --atlas-gap-cases",
    )
    parser.add_argument(
        "--atlas-gap-max-upper",
        type=int,
        default=None,
        help="maximum current atlas upper bound included by --atlas-gap-cases",
    )
    parser.add_argument(
        "--atlas-gap-repeat-uppers",
        action="store_true",
        help=(
            "allow --atlas-gap-cases to include multiple rows with the same "
            "current atlas upper bound"
        ),
    )
    parser.add_argument(
        "--variant",
        action="append",
        choices=sorted(VARIANTS),
        default=[],
        help="variant to run; repeat to compare variants",
    )
    parser.add_argument(
        "--solver",
        action="append",
        default=[],
        help=(
            "PySAT solver backend; repeat to compare solver backends. "
            "Defaults to glucose3."
        ),
    )
    parser.add_argument(
        "--line-sat-extra",
        action="append",
        default=[],
        help=(
            "extra arguments passed through to line_sat_impossible.py; repeat "
            "or quote a shlex-split string, for example "
            "--line-sat-extra='--square-search --square-search-starts 1'"
        ),
    )
    parser.add_argument("--max-iterations", type=int, default=10)
    parser.add_argument("--max-pair-clauses", type=int, default=5_000_000)
    parser.add_argument("--max-rectangle-checks", type=int, default=2_000_000)
    parser.add_argument("--max-violations-per-iteration", type=int, default=8)
    parser.add_argument("--max-exact-rectangle-clauses-per-rule", type=int, default=128)
    parser.add_argument("--refinement-suggestions", type=int, default=3)
    parser.add_argument(
        "--line-refinement-passes",
        type=int,
        default=0,
        help="rerun each case this many times with top suggested lines inserted",
    )
    parser.add_argument(
        "--refinement-lines-per-pass",
        type=int,
        default=4,
        help="maximum suggested x/y lines inserted before each refinement rerun",
    )
    parser.add_argument(
        "--refinement-line-selection",
        action="append",
        choices=[
            "score",
            "balanced",
            "diverse",
            "search",
            "overlap",
            "overlap-balanced",
        ],
        default=[],
        help=(
            "how to choose suggested x/y lines during refinement passes; "
            "score keeps the highest-scoring suggestions, balanced alternates "
            "between x and y suggestions, diverse round-robins by suggestion "
            "reason, search prioritizes square-search-derived suggestions, "
            "overlap prioritizes square-search overlap midpoints, and "
            "overlap-balanced alternates axes after overlap prioritization. "
            "Repeat to compare policies in one output."
        ),
    )
    parser.add_argument(
        "--balanced-refinement-suggestion-pool-multiplier",
        type=int,
        default=2,
        help=(
            "when using balanced, diverse, search, overlap, or "
            "overlap-balanced line refinement, ask the solver for this many "
            "times --refinement-lines-per-pass suggestions so lower-ranked "
            "suggestions can still be selected"
        ),
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=Path("build/line-sat/benchmark"),
    )
    return parser


def main() -> None:
    parser = build_parser()
    args = parser.parse_args()
    if args.line_refinement_passes < 0:
        parser.error("--line-refinement-passes must be nonnegative")
    if args.refinement_lines_per_pass < 0:
        parser.error("--refinement-lines-per-pass must be nonnegative")
    if args.atlas_gap_cases < 0:
        parser.error("--atlas-gap-cases must be nonnegative")
    if args.atlas_gap_min_gap < 0:
        parser.error("--atlas-gap-min-gap must be nonnegative")
    if args.atlas_gap_min_upper is not None and args.atlas_gap_min_upper < 1:
        parser.error("--atlas-gap-min-upper must be positive")
    if args.atlas_gap_max_upper is not None and args.atlas_gap_max_upper < 1:
        parser.error("--atlas-gap-max-upper must be positive")
    if (
        args.atlas_gap_min_upper is not None
        and args.atlas_gap_max_upper is not None
        and args.atlas_gap_min_upper > args.atlas_gap_max_upper
    ):
        parser.error("--atlas-gap-min-upper cannot exceed --atlas-gap-max-upper")
    for min_name, max_name in (("a", "a"), ("b", "b")):
        minimum = getattr(args, f"atlas_gap_min_{min_name}")
        maximum = getattr(args, f"atlas_gap_max_{max_name}")
        if minimum is not None and minimum < 0:
            parser.error(f"--atlas-gap-min-{min_name} must be nonnegative")
        if maximum is not None and maximum < 0:
            parser.error(f"--atlas-gap-max-{max_name} must be nonnegative")
        if minimum is not None and maximum is not None and minimum > maximum:
            parser.error(
                f"--atlas-gap-min-{min_name} cannot exceed --atlas-gap-max-{max_name}"
            )
    if args.balanced_refinement_suggestion_pool_multiplier < 1:
        parser.error("--balanced-refinement-suggestion-pool-multiplier must be positive")
    line_sat_extra_args: list[str] = []
    for extra in args.line_sat_extra:
        try:
            line_sat_extra_args.extend(shlex.split(extra))
        except ValueError as error:
            parser.error(f"invalid --line-sat-extra value {extra!r}: {error}")
    cases = list(args.case)
    cases.extend(
        atlas_gap_cases(
            args.atlas_path,
            limit=args.atlas_gap_cases,
            min_gap=args.atlas_gap_min_gap,
            min_a=args.atlas_gap_min_a,
            max_a=args.atlas_gap_max_a,
            min_b=args.atlas_gap_min_b,
            max_b=args.atlas_gap_max_b,
            min_upper=args.atlas_gap_min_upper,
            max_upper=args.atlas_gap_max_upper,
            repeat_uppers=args.atlas_gap_repeat_uppers,
        )
    )
    if not cases:
        cases = list(DEFAULT_CASES)
    variants = args.variant or ["exact-lazy"]
    solvers = args.solver or ["glucose3"]
    refinement_line_selections = args.refinement_line_selection or ["score"]
    results: list[dict[str, object]] = []
    line_refinement_pool_modes = {
        "balanced",
        "diverse",
        "search",
        "overlap",
        "overlap-balanced",
    }
    for case in cases:
        for variant in variants:
            for solver in solvers:
                for refinement_line_selection in refinement_line_selections:
                    refinement_suggestion_multiplier = (
                        args.balanced_refinement_suggestion_pool_multiplier
                        if refinement_line_selection in line_refinement_pool_modes
                        else 1
                    )
                    suggestion_count = (
                        args.refinement_suggestions
                        if args.line_refinement_passes == 0
                        else max(
                            args.refinement_suggestions,
                            refinement_suggestion_multiplier
                            * args.refinement_lines_per_pass,
                        )
                    )
                    extra_x: list[str] = []
                    extra_y: list[str] = []
                    seen_x: set[str] = set()
                    seen_y: set[str] = set()
                    for refinement_pass in range(args.line_refinement_passes + 1):
                        selection_suffix = (
                            ""
                            if len(refinement_line_selections) == 1
                            else f", selection={refinement_line_selection}"
                        )
                        suffix = (
                            selection_suffix
                            if args.line_refinement_passes == 0
                            else (
                                f", refinement pass {refinement_pass}"
                                f"{selection_suffix}"
                            )
                        )
                        print(
                            f"running {variant} with {solver} on "
                            f"{case[0]} x {case[1]}, n={case[2]}{suffix}",
                            flush=True,
                        )
                        result = run_case(
                            case=case,
                            variant=variant,
                            atlas_path=args.atlas_path,
                            ignore_full_atlas_upper=args.ignore_full_atlas_upper,
                            max_iterations=args.max_iterations,
                            max_pair_clauses=args.max_pair_clauses,
                            max_rectangle_checks=args.max_rectangle_checks,
                            max_violations_per_iteration=(
                                args.max_violations_per_iteration
                            ),
                            max_exact_rectangle_clauses_per_rule=(
                                args.max_exact_rectangle_clauses_per_rule
                            ),
                            refinement_suggestions=suggestion_count,
                            line_sat_extra_args=tuple(line_sat_extra_args),
                            extra_x_lines=tuple(extra_x),
                            extra_y_lines=tuple(extra_y),
                            solver=solver,
                        )
                        result["refinement_pass"] = refinement_pass
                        result["refinement_line_selection"] = refinement_line_selection
                        result["refinement_suggestion_pool"] = suggestion_count
                        results.append(result)
                        print(
                            "  {status}: iterations={iterations}, vars={vars}, "
                            "triple_cuts={triple_cuts}, squeeze_cuts={squeeze_cuts}, "
                            "rotated_cuts={rotated_cuts}, chain_cuts={chain_cuts}, "
                            "center_cuts={center_cuts}, corner_cuts={corner_cuts}, "
                            "orientation_cuts={orientation_cuts}, "
                            "rectangle_cuts={cuts}, "
                            "elapsed={elapsed:.3f}s".format(
                                status=result.get("status"),
                                iterations=result.get("cegar_iterations", 0),
                                vars=result.get("variables", "-"),
                                triple_cuts=result.get("lazy_triple_area_cuts", 0),
                                squeeze_cuts=result.get(
                                    "lazy_distance_squeeze_cuts",
                                    0,
                                ),
                                rotated_cuts=result.get(
                                    "lazy_rotated_projection_cuts",
                                    0,
                                ),
                                chain_cuts=result.get("lazy_ordered_chain_cuts", 0),
                                center_cuts=result.get(
                                    "lazy_center_interval_cuts",
                                    0,
                                ),
                                corner_cuts=result.get("lazy_corner_sat_cuts", 0),
                                orientation_cuts=result.get(
                                    "lazy_orientation_cell_cuts",
                                    0,
                                ),
                                cuts=result.get("lazy_rectangle_cuts", 0),
                                elapsed=float(result.get("elapsed_seconds", 0.0)),
                            ),
                            flush=True,
                        )
                        if result.get("status") == "unsat":
                            result["refinement_lines_added"] = 0
                            result["refinement_x_lines_added"] = 0
                            result["refinement_y_lines_added"] = 0
                            result["refinement_x_lines_selected"] = []
                            result["refinement_y_lines_selected"] = []
                            break
                        if refinement_pass >= args.line_refinement_passes:
                            break
                        added_x, added_y = refinement_line_additions(
                            result,
                            existing_x=seen_x,
                            existing_y=seen_y,
                            limit=args.refinement_lines_per_pass,
                            selection=refinement_line_selection,
                        )
                        result["refinement_lines_added"] = len(added_x) + len(added_y)
                        result["refinement_x_lines_added"] = len(added_x)
                        result["refinement_y_lines_added"] = len(added_y)
                        result["refinement_x_lines_selected"] = added_x
                        result["refinement_y_lines_selected"] = added_y
                        if not added_x and not added_y:
                            print("  no new refinement lines suggested", flush=True)
                            break
                        extra_x.extend(added_x)
                        extra_y.extend(added_y)
                        print(
                            "  adding refinement lines: x={x_lines} y={y_lines}".format(
                                x_lines=",".join(added_x) or "-",
                                y_lines=",".join(added_y) or "-",
                            ),
                            flush=True,
                        )
    json_path, csv_path = write_outputs(args.out_dir, results)
    print(f"wrote {json_path}", flush=True)
    print(f"wrote {csv_path}", flush=True)


if __name__ == "__main__":
    main()
