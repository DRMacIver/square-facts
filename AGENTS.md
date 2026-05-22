# Repository Instructions

## Atlas Boundary

`make atlas` and `scripts/bounds_atlas.py` must remain pure consistency
propagation over the existing persisted CSV rows:

- read `atlas/bounds.csv` and `atlas/s_bounds.csv`;
- apply same-atlas and cross-atlas consistency rules;
- write the closed CSVs and reports under `build/atlas/` and `build/s_atlas/`.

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
