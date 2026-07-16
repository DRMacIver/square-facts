#!/usr/bin/env python3
"""Compatibility entry point for the exact correlated L1+T12 co-hit proof.

The historical module name predates the correlation-preserving checker.  The
production implementation now lives in
:mod:`s17_green_t12_l1_cohit_correlated`; this wrapper preserves the familiar
CLI and import API.
"""

from s17_green_t12_l1_cohit_correlated import *  # noqa: F401,F403
from s17_green_t12_l1_cohit_correlated import main


if __name__ == "__main__":
    main()
