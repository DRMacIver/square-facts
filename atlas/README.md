# Bounds Atlas

`bounds.csv` is the persistent working atlas for `N_max(a,b)`, the
center-constrained packing number, on the `0.01` grid for `0 <= a,b <= 5`.
`s_bounds.csv` is the analogous atlas for `S_max(a,b)`, the number of
interior-disjoint unit squares that can be packed wholly inside the rectangle.
Each row records the best lower and upper bounds currently known to the project
for that grid point, together with the source of each bound.

Update it with:

```bash
make atlas
```

The update command preserves stronger bounds already present in the CSV files,
loads committed certificates and imported witnesses, applies cheap direct
formula bounds including Nagamochi's rectangle upper bound for `S_max`, imports
standalone `S_max` threshold bounds and unavoidable-set certificates, propagates
the elementary consistency rules within and between the two atlases, and writes
derived reports under the gitignored `build/atlas/` and `build/s_atlas/`
directories.
It does not rerun expensive lattice or cover searches; use `make atlas-enrich`
for that one-off enrichment step.
