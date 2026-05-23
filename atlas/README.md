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
propagates the elementary consistency rules within and between the two atlases,
and writes derived reports under the gitignored `build/atlas/` and
`build/s_atlas/` directories.
It does not import certificates or witnesses, recompute formula bounds, scan
literature inputs, run SAT/search/certification tools, or rerun lattice or
cover searches.  Use the explicit opt-in targets such as `make atlas-sources`,
`make atlas-direct`, `make atlas-rotated-witnesses`, `make atlas-n-boundary`,
`make atlas-n-boundary-stack`, `make atlas-n-separated`, or
`make atlas-n-layered-rows`, `make atlas-n-axis-zigzag`, or
`make atlas-enrich` to merge those non-closure bounds before running the
closure pass.

The closure rules are symmetry, monotonicity, center subadditivity, contained
superadditivity, and the documented `N_max`/`S_max` comparison rules.  In
particular, the `sqrt(2)` margin comparison is used both as
`S_max(a,b) >= N_max(a-sqrt(2),b-sqrt(2))` and, equivalently, as the shifted
upper-bound rule `N_max(a,b) <= S_max(a+sqrt(2),b+sqrt(2))`, with the margin
rounded upward on the grid.
