# SAT artifacts

This directory stores persistent outputs from targeted SAT experiments.

- `certificates/` contains trusted upper-bound inputs for the atlas.  A
  certificate is currently just a committed `sat_impossible.py` JSON result with
  `"status": "unsat"`; later versions may add independent proof logs.
- `survivors/` contains `"status": "sat"` outputs.  These are diagnostic
  artifacts only.  They record selected grid cells, and often numerical center
  placements, for later geometric inspection.  They do not certify lower bounds
  or upper bounds.
- `proof_summaries/` contains small hand-inspected summaries of selected
  certificates.  These are proof-mining artifacts: they record which broad
  geometric alternatives replace many low-level CEGAR clauses, and what
  general theorem the certificate appears to be pointing at.

The SAT runner's `--save-classified` option writes results to these directories
according to status.  It refuses circular `atlas_full_rectangle` UNSAT results
because those are only restatements of the current atlas.

Some survivors include `last_corner_sat_check`.  This is the optional finite
privileged-corner SAT layer: UNSAT results from that inner SAT are used only as
lazy cuts inside the outer run, while SAT results record a corner assignment
and a diagnostic local-search attempt.  If `center_subdivisions` is larger than
`1`, each inner variable represents a joint choice of a refined center subcell
and a corner cell.

Some runs also report `lazy_ordered_chain_cuts`.  These are center-only cuts:
the selected cells contain a vertically ordered chain whose mandatory adjacent
center gaps already require more height than the cell chain has available.

Runs with `--rotated-box-cuts` also report `lazy_rotated_box_cuts`.  These are
atlas-bound cuts for selected cell subsets whose conservative rotated bounding
rectangle already has upper bound below the subset size.  They are optional
CEGAR workbench cuts and are not part of routine atlas propagation.

Runs with `--orientation-cell-cuts` may also use
`--orientation-cell-translate-cuts`.  In that mode, when the interval
orientation checker proves one selected cell pattern infeasible, the SAT loop
also cuts every uniform grid translation of that same pattern that stays inside
the rectangle and uses congruent grid cells.  This is still a diagnostic
workbench cut, not an independent proof log.

The `--orientation-box-cuts` option is another diagnostic layer.  After an
exact selected-cell model is interval-certified infeasible, it tries to widen
non-edge cells across their row, verifies that broader row/edge box family, and
adds a cardinality cut over the corresponding cell groups if the broader check
is also infeasible.  This can be expensive and should be used selectively.

The `--orientation-side-zigzag-cuts` option is a narrower version for the
four-square thin-strip pattern mined from the `0.52 x 2.67` and `0.51 x 2.68`
certificates.  When the selected cells alternate between the left and right
sides in vertical order, it widens each cell only to a side band near the same
edge, checks that side-band zigzag with `check-cell-packing`, and adds a
cardinality cut if the broad side-band pattern is infeasible.  This keeps the
cut tied to the LRLR/RLRL orientation family instead of widening every middle
row across the full rectangle.
