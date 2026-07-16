#!/usr/bin/env python3
"""Compatibility entry point for the correlated L1+T12 co-hit range proof.

The historical module name predates the correlation-preserving checker.  The
production implementation now lives in
:mod:`s17_green_t12_l1_cohit_correlated_range`; this wrapper preserves the
familiar CLI and import API.  The fixed ``delta=1/10000`` checkpoint remains
available from :mod:`s17_green_t12_l1_cohit_correlated`.
"""

from s17_green_t12_l1_cohit_correlated_range import *  # noqa: F401,F403
from s17_green_t12_l1_cohit_correlated_range import main


if __name__ == "__main__":
    main()
