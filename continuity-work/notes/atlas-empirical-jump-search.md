# Atlas Empirical Jump Search

This note records the first atlas-facing empirical search for continuity
candidates.  The companion script is
`continuity-work/scripts/atlas_empirical_threshold_jumps.py`.

The script defines, from the persisted `N_max` lower-bound atlas only,

```text
T_lower[k](a) = min { b : atlas_lower(a, b) >= k }.
```

This is only a best-known upper estimate for the true threshold `T_k(a)`.
Large drops in `T_lower[k]` as `a` increases should not be read as evidence of
real discontinuity by themselves.  They instead mark places where one of three
things may be happening:

1. the right-hand witness probably squeezes left and should improve the atlas;
2. there is a genuine unsqueezable wall, hence a possible discontinuity;
3. the true threshold has a very steep but continuous transition.

The first case is expected to dominate, especially near square-packing
literature imports.  The point of the scan is to rank these places rather than
guess which explanation is correct.

Example focused on the `[3,4] x [3,4]` window:

```sh
python3 continuity-work/scripts/atlas_empirical_threshold_jumps.py \
  --a-min 3 --a-max 4 --height-min 3 --height-max 4 --min-drop 0.10
```

The exact integer-width grid constructions dominate the largest raw jumps.  To
focus on less automatic construction imports, exclude them:

```sh
python3 continuity-work/scripts/atlas_empirical_threshold_jumps.py \
  --a-min 3 --a-max 4 --height-min 3 --height-max 4 --min-drop 0.10 \
  --exclude-right-source axis_grid
```

Useful columns:

- `k`: threshold count being tested.
- `a_left`, `a_right`: adjacent atlas widths compared.
- `T_left`, `T_right`: empirical lower-bound thresholds.
- `drop`: vertical drop from `T_left` to `T_right`.
- `left@T_right`: known lower count just left of the candidate wall at the
  right-hand empirical threshold height.
- `miss`: how many additional centers are missing from the left column at
  that height to match `k`.
- `right_source`: provenance of the right-hand threshold witness.

The strongest candidates should be followed by witness-level checks when the
source points to a concrete imported packing, and by local squeeze attempts
when a nearby witness is available.

## First Scan Results

The focused non-axis scan of the `[3,4] x [3,4]` window with `min-drop=0.10`
found seven candidates:

```text
k   a_left  a_right  T_left  T_right  drop  right source
21  3.99    4.00     3.89    3.72     0.17  n_boundary_stack_y:rows=2,clearance=21
20  3.98    3.99     3.42    3.30     0.12  sheared_grid:5x4
17  2.99    3.00     4.00    3.88     0.12  n_boundary_stack_y:rows=3,clearance=21
18  3.53    3.54     3.65    3.54     0.11  lattice_average:D=2,w=(1,1)
21  3.88    3.89     4.00    3.89     0.11  layered_45_rows:1-3-5-6-4-2
19  3.98    3.99     3.32    3.22     0.10  layered_ends:m=5,e0=4,e1=5,rows=4,D=16210,w=(127,9)
20  3.97    3.98     3.52    3.42     0.10  sheared_grid:5x4
```

A global non-axis scan with `min-drop=0.15` found six sharper candidates:

```text
k   a_left  a_right  T_left  T_right  drop  right source
26  3.99    4.00     5.00    4.72     0.28  n_boundary_stack_y:rows=3,clearance=21
21  3.53    3.54     4.45    4.25     0.20  lattice_average:D=2,w=(1,1)
28  4.59    4.60     4.79    4.60     0.19  layered_45_rows:1-3-5-7-6-4-2
21  3.99    4.00     3.89    3.72     0.17  n_boundary_stack_y:rows=2,clearance=21
26  4.99    5.00     4.00    3.84     0.16  n_boundary_stack_y:rows=2,clearance=21
31  4.99    5.00     4.95    4.80     0.15  n_boundary_stack_y:rows=4,clearance=21
```

My current read is that these are mostly improvement targets, not evidence for
discontinuity.  The boundary-stack jumps at exact integer widths and the
sheared-grid/lattice-average jumps one grid column before a construction point
look especially like places where a squeezed or slightly perturbed witness may
be missing from the atlas.  They are still good empirical targets because a
failed squeeze attempt would be informative for the inactive-minimizer search.

## Cell-Squeeze Checker Follow-Up

The first pass of `check_cell_squeezable.py` only understood committed witness
files and certified witness subsets.  After adding virtual synthesis for the
main formula families, the global non-axis candidate list with `min-drop=0.10`
is now classified by:

```sh
python3 continuity-work/scripts/classify_atlas_jump_candidates.py \
  --csv-output build/continuity-work/atlas-jump-candidate-classification.csv
```

The current status is:

```text
total candidates:                         44
selected witness or formula:              44
formula-backed selections:                41
overall fast-positive squeeze evidence:   16
span-only formula selections, not positive: 28
separate committed left-fit witnesses:     0
uninstantiated sources:                    0
plausible unsqueezable targets:            0
```

Equivalently, every current candidate is in one of two buckets:

- `squeezable-fast`: 16 candidates.  These are lattice, diagonal-chain,
  layered-end, symmetry, or certified witness-subset cells where the selected
  virtual packing either has strict width slack or passes the existing
  first-order squeeze diagnostic.
- `needs-concrete-placement`: 28 candidates.  These are span-only formula
  records, mostly sheared grids, boundary stacks, and layered 45-degree rows.
  For these, the current checker can instantiate the atlas construction
  dimensions but does not yet produce a concrete LP-testable placement or a
  strict left-fit witness.

This shifts the next empirical target: the suspicious cells are no longer
"missing witness data" in bulk.  They are the span-only formula rows where the
atlas construction lands exactly on the grid boundary and a real perturbation,
symbolic family derivative, or explicit squeezed variant has not yet been
extracted.

No candidate is currently classified as a plausible unsqueezable/discontinuity
target.  That classification is reserved for a concrete LP-supported placement
where the fast checker finds no squeeze evidence.
