# SAT artifacts

This directory stores persistent outputs from targeted SAT experiments.

- `certificates/` contains trusted upper-bound inputs for the atlas.  A
  certificate is currently just a committed `sat_impossible.py` JSON result with
  `"status": "unsat"`; later versions may add independent proof logs.
- `survivors/` contains `"status": "sat"` outputs.  These are diagnostic
  artifacts only.  They record selected grid cells, and often numerical center
  placements, for later geometric inspection.  They do not certify lower bounds
  or upper bounds.
