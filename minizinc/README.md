# MiniZinc artifacts

This directory is for persistent outputs from targeted MiniZinc experiments.

`scripts/minizinc_impossible.py` is an experimental center-cell workbench.  It
uses MiniZinc for the finite assignment problem and reuses the SAT workbench's
external geometric checks for lazy CEGAR cuts.  These runs are opt-in proof
mining artifacts; they are not part of routine atlas propagation.

- `survivors/` is for `"status": "sat"` diagnostic cell models.
- `certificates/` is for `"status": "unsat"` outputs if a run is saved for
  later inspection.

Do not import these results into the atlas directly without first deciding which
checks are trusted for the intended bound and routing the import through an
explicit non-closure update step.
