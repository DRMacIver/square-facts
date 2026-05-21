# Bounds Atlas

`bounds.csv` is the persistent working atlas for the `0.01` grid on
`0 <= a,b <= 5`.  Each row records the best lower and upper bounds currently
known to the project for that grid point, together with the source of each
bound.

Update it with:

```bash
make atlas
```

The update command preserves stronger bounds already present in the CSV and
writes derived reports, such as `unresolved.csv` and `summary.txt`, under the
gitignored `build/atlas/` directory.
