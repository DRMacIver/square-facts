# Repository Instructions

## Atlas Boundary

`make atlas` and `scripts/bounds_atlas.py` must remain pure consistency
propagation over the existing persisted CSV rows:

- read `atlas/bounds.csv` and `atlas/s_bounds.csv`;
- apply same-atlas and cross-atlas consistency rules;
- write the closed CSVs and reports under `build/atlas/` and `build/s_atlas/`.

This is an invariant of the project, not an implementation detail to revisit.
The only allowed reasons for a row to change during `make atlas` are the
closure rules applied to values already present in the two CSVs: symmetry,
monotonicity, subadditivity/superadditivity, and the documented `N_max`/`S_max`
comparison rules. If a change would discover, import, recompute, certify, or
search for a bound, it is not atlas closure and must not be placed on this path.

Do not add any explicit bound calculation, theorem/formula recomputation,
certificate import, witness import, SAT solving, search, certification,
literature import, lattice scan, or other expensive/non-closure work to
`make atlas` or `scripts/bounds_atlas.py`.

All non-closure updates belong in a separate opt-in step:

- committed witnesses/certificates/literature imports: `make atlas-sources`;
- cheap direct theorem/formula bounds: `make atlas-lowers` or
  `make atlas-direct`;
- expensive bound families: `make atlas-enrich`;
- new bound formulas/import readers: `scripts/atlas_bound_sources.py` via
  `scripts/update_atlas_bounds.py`, or another explicitly named one-off tool.

After a separate update step changes the persisted CSV inputs, run `make atlas`
only to close those inputs under consistency. If a proposed change would make
routine `make atlas` do anything other than closure, put it behind a separate
target or command instead.

Before editing atlas-related build logic, check this boundary first. A fast
direct bound is still a direct bound; a cheap source import is still a source
import; a useful certificate scan is still a certificate scan. None of those
belong in the routine atlas build.

## Commit Discipline

When making repository changes, commit your work in small, well-contained chunks
as you go. Each commit should have a coherent purpose, and unrelated edits
should be split rather than bundled together.

Do not stop with uncommitted work in the tree. Before handing work back, either
commit every intended change or explicitly state why committing is impossible.
