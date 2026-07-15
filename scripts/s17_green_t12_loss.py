#!/usr/bin/env python3
"""Compatibility entry point for the correlated T12 loss certificate.

The production module name and Make target predate the exact-channel
checker.  The implementation now lives in
:mod:`s17_green_t12_loss_correlated`; this wrapper preserves the familiar
CLI and import API for the theorem assembler.
"""

from s17_green_t12_loss_correlated import *  # noqa: F401,F403
from s17_green_t12_loss_correlated import main


if __name__ == "__main__":
    main()
