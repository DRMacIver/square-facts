---
name: square-facts-atlas
description: Atlas workflow and safety rules for Square Facts. Use before touching atlas/bounds.csv, atlas/s_bounds.csv, scripts/bounds_atlas.py, scripts/update_atlas_bounds.py, scripts/atlas_bound_sources.py, Makefile atlas targets, atlas reports, or any N_max/S_max bound import, closure, source, search, certificate, or direct-bound update.
---

# Square Facts Atlas

This skill is deliberately strict. The atlas is both data and theorem ledger; keep routine closure pure.

## Hard Boundary

`make atlas` and `scripts/bounds_atlas.py` must only:

- read `atlas/bounds.csv` and `atlas/s_bounds.csv`;
- apply consistency rules to already persisted rows;
- write closed CSVs and reports under `build/atlas/` and `build/s_atlas/`.

Allowed closure reasons:

- symmetry;
- monotonicity;
- `N_max` subadditivity;
- `S_max` superadditivity;
- documented comparison rules between `N_max` and `S_max`, including the rounded-up `sqrt(2)` margin.

Forbidden in atlas closure:

- explicit theorem or formula recomputation;
- witness or certificate import;
- solver work, search, tightening, certification, or lattice scans;
- literature import;
- discovery of new bounds from anything other than already persisted CSV rows.

## File Roles

- `atlas/bounds.csv`: persistent `N_max(a,b)` bounds on the `0.01` grid.
- `atlas/s_bounds.csv`: persistent `S_max(a,b)` bounds on the same grid.
- `scripts/bounds_atlas.py`: closure engine only.
- `scripts/update_atlas_bounds.py`: opt-in update driver for non-closure sources.
- `scripts/atlas_bound_sources.py`: direct formula and source-bound machinery.
- `scripts/merge_atlas_csv.py`: Git merge driver that keeps strongest already-present rows.
- `atlas/README.md`: concise atlas semantics.

## Choosing A Target

- Use `make atlas` only to close already changed persisted CSV inputs.
- Use `make atlas-sources` for committed certificates, witnesses, and source imports.
- Use `make atlas-lowers` for cheap direct theorem or formula lower bounds.
- Use `make atlas-direct` for cheap direct lower and upper bounds.
- Use `make atlas-enrich` for expensive bound-family recomputation.
- Use named construction imports such as `atlas-n-axis-zigzag` only for their documented family.
- Add a new explicit target when an operation does not fit an existing opt-in path.

## Editing Rules

- Before editing atlas build logic, read `AGENTS.md`, `atlas/README.md`, the relevant Makefile target, and the touched script.
- If an operation changes persisted CSV values for a non-closure reason, keep it outside `make atlas`.
- Keep source strings meaningful enough to audit why a bound exists.
- Do not silently regenerate broad CSV ranges unless the task explicitly calls for it.

## Validation

For script changes:

```bash
make atlas
python3 -m pytest tests/test_merge_atlas_csv.py
```

Use existing tests where relevant. Add focused tests for closure or merge behavior when changing logic.

For source updates, run the appropriate opt-in target first, then `make atlas` as closure. Inspect `git diff atlas/bounds.csv atlas/s_bounds.csv` before committing.
