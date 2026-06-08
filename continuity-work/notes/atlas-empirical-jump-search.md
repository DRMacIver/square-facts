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
selected concrete witness or formula:      44
squeezable-fast:                           38
squeezable tilted-boundary:                 6
plausible unsqueezable targets:             0
needs concrete placement:                   0
needs witness search:                       0
```

Equivalently, every current candidate is in one of two terminal buckets:

- `squeezable-fast`: 38 candidates.  These include the former span-only
  sheared-grid and layered-45-row sources, plus lattice, diagonal-chain,
  layered-end, symmetry, and certified witness-subset cells.  The selected
  concrete packing either has strict width slack, a committed left fit, or
  passes the existing first-order squeeze diagnostic.
- `squeezable-tilted-boundary`: 6 candidates.  These are all concrete
  recursive boundary-stack placements at exact integer widths whose selected
  boundary-stack witness is locally locked, but whose tilted-boundary variant
  gives an explicit squeeze:

```text
k   a     T     source                                      LP status
26  4.00  4.72  n_boundary_stack_y:rows=3,clearance=21      too-many-axis-choices, 52 contacts
21  4.00  3.72  n_boundary_stack_y:rows=2,clearance=21      too-many-axis-choices, 35 contacts
26  5.00  3.84  n_boundary_stack_y:rows=2,clearance=21      too-many-axis-choices, 45 contacts
31  5.00  4.80  n_boundary_stack_y:rows=4,clearance=21      too-many-axis-choices, 74 contacts
17  3.00  3.88  n_boundary_stack_y:rows=3,clearance=21      too-many-axis-choices, 33 contacts
32  5.00  4.84  n_boundary_stack_y:rows=3,clearance=21      too-many-axis-choices, 66 contacts
```

The selected boundary-stack placements are not themselves squeezed by the fast
LP diagnostic.  Their full axis-aligned boundary rows lock the integer width in
the obvious contact graph.  The tilted-boundary construction below resolves
them by changing the boundary rows, so the current scan has no remaining
plausible discontinuity target.

## Rank 7 Sheared-Grid Continuity Bridge

The rank 7 candidate is the large non-axis jump

```text
k = 30,  a_left = 4.98,  a_right = 4.99,
T_left = 4.47,  T_right = 4.33,
source = sheared_grid:6x5.
```

This jump is not a new local wall.  It lies on a single continuous sheared-grid
branch.  The relevant branch is the swapped `6x5` sheared grid: put
`r = 5`, `c = 4`, and for `0 < a < r` set

```text
s = a / r,
gamma = sqrt(1 - s^2),
theta = asin(s),
phi = pi/2 - theta.
```

Use common square angle `phi` and centers

```text
p_ij(a) = (i s, i gamma + j / s),
0 <= i <= 5,  0 <= j <= 4.
```

The rectangle span is

```text
width(a)  = a,
height(a) = sqrt(25 - a^2) + 20/a.
```

The non-overlap check is exact at the formula level.  In the square-coordinate
frame with angle `phi`, moving from `(i,j)` to `(i+1,j)` changes one square
coordinate by exactly `1`, while moving from `(i,j)` to `(i,j+1)` changes the
other square coordinate by exactly `1`.  Integer combinations therefore have
square-coordinate `L_infty` norm at least `1`, with equality only at intended
contacts.

Sampling this branch across the apparent atlas jump gives:

```text
a       height(a)       grid height
4.980   4.46283041510   4.47
4.981   4.45073358240   4.46
4.982   4.43833408637   4.44
4.983   4.42560634726   4.43
4.984   4.41252096339   4.42
4.985   4.39904386019   4.40
4.986   4.38513517898   4.39
4.987   4.37074780098   4.38
4.988   4.35582534845   4.36
4.989   4.34029941717   4.35
4.990   4.32408564465   4.33
```

The companion reproduction command is:

```sh
python3 continuity-work/scripts/sheared_grid_family_samples.py \
  --samples 11 \
  --witness-dir build/continuity-work/rank7-sheared-grid-family-witnesses
```

This writes `build/continuity-work/rank7-sheared-grid-family.csv` and sampled
witness JSON files.  The computed square-coordinate `L_infty` margins are zero
up to floating-point roundoff, as expected for a touching grid.

Conclusion: this candidate is explanation (3), a very sharp continuous
transition.  The derivative

```text
height'(a) = -a / sqrt(25 - a^2) - 20/a^2
```

ranges from about `-11.95` at `a=4.98` to about `-16.59` at `a=4.99`, so a
single `0.01` atlas step naturally produces an apparent vertical drop of about
`0.14`.  The family does not improve the `0.01` atlas grid at the left endpoint
because it already rounds to the known `4.47` threshold there, but it removes
the discontinuity interpretation for the region between the two grid columns.

## All-Candidate Continuity-Family Audit

The current source-aware audit command is:

```sh
python3 continuity-work/scripts/audit_jump_continuity_families.py \
  --output build/continuity-work/jump-continuity-audit.csv
```

The audit combines several kinds of evidence:

- analytic sheared-grid branches of the form
  `height(a) = sqrt(r^2 - a^2) + rc/a`;
- the analytic diagonal-chain branch;
- source-specific layered-end branches in which the row offsets are optimized
  by a small linear program at each sampled width;
- generic same-angle row-offset branches for formula witnesses whose
  square-coordinate rows are separated by at least one unit;
- numerical rigid-rotation minimization for selected formula witnesses and
  selected committed witness subsets;
- height-relaxed width-tightener runs, where the height cap is interpolated
  from the right empirical threshold up to the left empirical threshold;
- sampled labelled paths through height-relaxed tightener outputs, with a
  single inserted waypoint for rank 41;
- the already-constructed tilted-boundary-stack local squeezes and chained
  width-tightener runs.

The current status over the 44 empirical lower-bound jumps is:

```text
status                              count
continuous-bridge                      31
coupled-residual-sampled-path-bridge    1
fixed-orientation-endpoint-fit          1
residual-angle-endpoint-fit             3
height-relaxed-sampled-path-bridge      3
partial-open-bridge                     4
local-left-family                       1
```

For planning the continuity work, the more useful derived audit is:

```sh
python3 continuity-work/scripts/summarize_jump_resolution_status.py
```

It separates threshold-envelope evidence from configuration-path evidence:

```text
threshold / configuration-path status                         count
continuous-envelope / not-found                                   2
endpoint-fit-only / endpoint-found-path-not-found                 2
local-only / no-left-endpoint-fit-found                           1
resolved-by-configuration-family / sampled-configuration-path      39
```

Thus the current frontier is 5 configuration-path gaps.  Two of those
(`36,42`) already have continuous empirical-threshold envelopes, but no path
connecting the endpoint construction to the right-hand branch.  Two
boundary-stack cases (`4,5`) have left endpoint fits but no sampled path from
the right witness.  Rank 19 remains the only case with no left endpoint fit in
the tested charts.  The previous endpoint-family gaps at ranks `6` and `16`
are now recorded as sampled configuration paths at the same `2e-6` empirical
tolerance used for the partial-open path summaries.

The current diagnostic evidence for those 5 gaps is consolidated by:

```sh
python3 continuity-work/scripts/summarize_unresolved_jump_evidence.py
```

This writes `build/continuity-work/unresolved-jump-evidence.csv`.  The current
compressed worklist is:

```text
rank  bucket                                      current obstruction summary
4     endpoint fit, no path                       residual-angle chart has a parameter gap; two-parameter detour is connected but edge paths overlap
5     endpoint fit, no path                       residual-angle and two-parameter charts split into disconnected sampled components
19    no endpoint fit                             relaxed LP has broad boundary/residual and residual/internal active set
36    continuous envelope, no configuration path  projection fails at first chord step
42    continuous envelope, no configuration path  relabelled chord fails; SLSQP projection not run at this size
```

The 31 full continuous bridges are:

```text
rank  source / method
2     lattice_average:D=2,w=(1,1)       LP row offsets
3     layered_45_rows:1-3-5-7-6-4-2     LP row offsets
7     sheared_grid:6x5                  analytic sheared grid
8     sheared_grid:6x3                  analytic sheared grid
9     sheared_grid:6x4                  analytic sheared grid
11    lattice_average:D=2,w=(1,1)       LP row offsets
12    sheared_grid:5x3                  analytic sheared grid
13    sheared_grid:5x4                  analytic sheared grid
14    sheared_grid:5x5                  analytic sheared grid
15    sheared_grid:5x2                  analytic sheared grid
17    sheared_grid:4x5                  analytic sheared grid
18    lattice_average:D=2,w=(1,1)       LP row offsets
20    lattice_exact:D=197,w=(1,14)      LP row offsets
21    sheared_grid:3x5                  analytic sheared grid
22    sheared_grid:4x4                  analytic sheared grid
23    layered_ends:6,5,6 rows=3         LP row offsets
24    layered_45_rows:1-3-5-6-4-2       LP row offsets
25    lattice_average:D=2,w=(1,1)       LP row offsets
26    layered_ends:6,5,6 rows=5         LP row offsets
27    sheared_grid:6x5                  analytic sheared grid
28    lattice_exact:D=145,w=(1,12)      LP row offsets
31    sheared_grid:3x3                  analytic sheared grid
32    sheared_grid:2x5                  analytic sheared grid
34    sheared_grid:3x4                  analytic sheared grid
35    sheared_grid:4x3                  analytic sheared grid
37    layered_ends:5,4,5 rows=3         LP row offsets
38    sheared_grid:5x3                  analytic sheared grid
39    layered_ends:5,4,5 rows=4         LP row offsets
40    sheared_grid:5x4                  analytic sheared grid
43    layered_ends:5,4,5 rows=5         LP row offsets
44    sheared_grid:5x5                  analytic sheared grid
```

Here `continuous-bridge` means that the sampled family stays below the
left-column empirical threshold throughout the whole adjacent-width interval
and reaches the right-column empirical threshold at the right endpoint.

The 4 partial open-interval bridges are:

```text
rank  source                       first sampled a below left threshold
29    diagonal_chain               4.9825
30    sheared_grid:4x2             2.9805
36    sheared_grid:6x2             4.9830
42    layered_ends:6,5,6 rows=4    4.9810
```

In these cases the same analytic branch crosses below the left-column
empirical threshold shortly after the left grid column, but it does not fit
under that threshold at the left endpoint itself.  Thus the apparent atlas
drop is explained on most of the open interval, but the left endpoint is still
covered by some other known construction.

The crossing locations are refined by:

```sh
python3 continuity-work/scripts/partial_open_bridge_envelopes.py \
  --output build/continuity-work/partial-open-bridge-envelopes.csv
```

This reports:

```text
rank  left source                  left gap       crossing a     crossing offset
29    alternating_45_chain         0.0267661581   4.982328773    0.00232877277
30    tiled_corner_center:2x1      0.00254373871  2.980283087    0.000283087392
36    lattice_average:D=2,w=(1,1)  0.0307822223   4.982621559    0.00262155860
42    tiled_corner_center:4x2      0.00946018060  4.980981852    0.000981851963
```

Here `left gap` is the amount by which the right-hand family exceeds the left
empirical threshold at the left grid endpoint.  A continuous upper envelope for
the empirical threshold is obtained by keeping the left-source construction at
height `T_left` until the listed crossing, then following the right-hand family.
This removes the apparent vertical jump at the level of known threshold
envelopes.  It is not, however, a continuous path in configuration space
between the two constructions.

A direct height-relaxed continuation attempt from the right-hand selected
packings did not turn these partial-open envelopes into labelled paths:

```sh
python3 continuity-work/scripts/height_relaxed_bridge_probe.py \
  --ranks 29,30,36,42 --steps 10 --seconds 2 \
  --summary-csv build/continuity-work/height-relaxed-partial-open.csv \
  --out-dir build/continuity-work/height-relaxed-partial-open

python3 continuity-work/scripts/probe_height_relaxed_paths.py \
  --input-dir build/continuity-work/height-relaxed-partial-open \
  --output build/continuity-work/height-relaxed-partial-open-path-audit.csv \
  --samples 101
```

No run crossed the left grid.  The best widths at the left height cap were:

```text
rank  best width      left width  sampled path margin
29    4.98406943553   4.98       -2.83e-4
30    2.98325648730   2.98       -9.92e-4
36    4.98673852442   4.98       -2.66e-4
42    4.98929311285   4.98       -1.14e-1
```

A more expensive 20-step, 8-second-per-step rerun for the two sheared-grid
partial cases improved the terminal widths, but still did not cross:

```sh
python3 continuity-work/scripts/height_relaxed_bridge_probe.py \
  --ranks 30,36 --steps 20 --seconds 8 --seed 20260610 \
  --summary-csv build/continuity-work/height-relaxed-partial-open-sheared-refined.csv \
  --out-dir build/continuity-work/height-relaxed-partial-open-sheared-refined

python3 continuity-work/scripts/probe_height_relaxed_paths.py \
  --input-dir build/continuity-work/height-relaxed-partial-open-sheared-refined \
  --output build/continuity-work/height-relaxed-partial-open-sheared-refined-path-audit.csv \
  --samples 101
```

The refined outputs reached width `2.98138254479` for rank 30 and
`4.98443758365` for rank 36, with sampled labelled-path margins
`-1.64e-4` and `-7.02e-4` respectively.  Thus this particular continuation
strategy failed even in the easiest partial-open cases.  It does not rule out
a different path connecting the left-source construction to the right branch.

A direct endpoint-to-branch path test is also negative for the reconstructible
partial-open cases:

```sh
python3 continuity-work/scripts/partial_open_relabelled_path_probe.py
```

This constructs the left endpoint packing and the right-hand analytic branch
at the crossing point, tries four reflections of the right packing, relabels
by minimum-cost matching, and samples straight-line interpolation inside
`R_{crossing_a,T_left}`.  The probe reconstructs the tiled-corner-center left
sources and the layered-end right branch, so all four partial-open cases are
now covered.  All four fail by substantial overlaps:

```text
rank  left -> right branch                         best transform       margin
29    alternating_45_chain -> diagonal_chain       reflect-x            -0.262124390294
30    tiled_corner_center:2x1 -> sheared_grid      reflect-x            -0.344293771788
36    lattice_average:D=2,w=(1,1) -> sheared_grid  reflect-y            -0.340018805387
42    tiled_corner_center:4x2 -> layered_ends      reflect-x            -0.336705746568
```

The result is negative evidence only for simple relabelled straight-line paths,
not for nonlinear paths through intermediate packings.

Using those overlapping chord samples as local-tightener seeds also fails:

```sh
python3 continuity-work/scripts/partial_open_tighten_waypoint_probe.py \
  --steps 5 --seconds 1 \
  --summary-csv build/continuity-work/partial-open-tighten-waypoints.csv \
  --out-dir build/continuity-work/partial-open-tighten-waypoints
```

All 16 intermediate seeds are rejected before optimization because
`tighten-packing` requires an already valid-enough input witness.  The sampled
seed overlaps range from about `0.0216` to `0.276`, so this route does not
provide a repair mechanism for the partial-open gaps.  A useful next attempt
would need a solver that can start from overlapping sketches, or an explicit
intermediate valid packing family.

A bounded SLSQP projection probe tests the first version of such a solver on
the smaller partial-open cases:

```sh
python3 continuity-work/scripts/partial_open_slsqp_projection_probe.py \
  --ranks 29,30,36 --accept-tolerance 1e-5 --contact-tolerance=-1e-6 \
  --maxiter 1000 \
  --summary-csv build/continuity-work/partial-open-slsqp-projection-small-loose.csv
```

At each chord fraction it minimizes distance to the relabelled chord target
subject to center bounds and sampled pairwise non-overlap constraints.  This
gets a little farther for rank 29, but does not produce a bridge: rank 29
reaches 4 of 20 steps before non-convergence at fraction `0.25`, with path
margin `-1.35078624205e-5`.  Rank 30 fails to converge on the first `0.05`
step with final margin about `-1.02414867875e-6`, and rank 36 has an invalid
first step with margin about `-5.00829816328e-5`.  Rank 42 was not included in
this bounded pass because the same SLSQP formulation is too slow at 23
squares.  This is mild positive evidence that rank 29 has a nearby nonlinear
route away from the endpoint, but still negative evidence for resolving the
partial-open gaps by straightforward projection onto the relabelled chord.

A second projection diagnostic removes the sequential-continuation component
of that failure.  Instead of starting each step from the previous projected
packing, it independently starts from the relabelled chord target at each
sampled fraction and projects directly onto the box and non-overlap
constraints:

```sh
python3 continuity-work/scripts/partial_open_independent_projection_probe.py \
  --ranks 29 --steps 5 --max-fraction 0.5 --path-samples 31 --maxiter 300 \
  --summary-csv build/continuity-work/partial-open-independent-projection-rank29-left-half.csv \
  --write-witnesses \
  --out-dir build/continuity-work/partial-open-independent-projection-rank29-left-half

python3 continuity-work/scripts/partial_open_independent_projection_probe.py \
  --ranks 30 --steps 2 --path-samples 11 --maxiter 80 \
  --summary-csv build/continuity-work/partial-open-independent-projection-rank30-smoke.csv

python3 continuity-work/scripts/partial_open_independent_projection_probe.py \
  --ranks 36 --steps 2 --path-samples 11 --maxiter 1000 \
  --summary-csv build/continuity-work/partial-open-independent-projection-rank36-midpoint-long.csv

python3 continuity-work/scripts/partial_open_independent_projection_probe.py \
  --ranks 42 --steps 2 --path-samples 7 --maxiter 30 \
  --summary-csv build/continuity-work/partial-open-independent-projection-rank42-smoke.csv
```

The independent projections sharpen the picture:

```text
rank  valid samples             first failure  worst margin
29    4/5 up to fraction 0.5    0.5            -0.00442277998843
30    1/2 up to fraction 1      0.5            -0.962870982747
36    1/2 up to fraction 1      0.5            -0.0000347006799959
42    1/2 up to fraction 1      0.5            -0.177377158931
```

Thus rank 29 has a plausible nearby route through the first two-fifths of the
relabelled chord but encounters a real midpoint obstruction in this projection
model.  Rank 36 is a much closer midpoint near-miss than rank 30 or rank 42,
but even a larger SLSQP budget leaves a negative margin.  Ranks 30 and 42 do
not look close to the relabelled chord midpoint at all under this diagnostic.
This does not rule out a nonlinear path through a different intermediate
family, but it makes the direct relabelled-chord neighborhood a poor candidate
for three of the four partial-open cases, and still incomplete for rank 29.

A later rank 42 left-end smoke test shows that the midpoint obstruction is not
an immediate local obstruction at the tiled-corner-center endpoint.  Starting
from the left endpoint and projecting toward the relabelled layered-end target,
small forward steps reach fractions `0.01`, `0.02`, and `0.03` inside the
`4.98098185196 x 3.36` crossing rectangle:

```sh
python3 -u continuity-work/scripts/partial_open_bidirectional_continuation.py \
  --ranks 42 --directions forward \
  --seeds previous,blend-25,blend-50,chord \
  --fractions 0.01 --path-samples 7 --maxiter 60 \
  --verbose-attempts --write-witnesses \
  --out-dir build/continuity-work/partial-open-bidirectional-continuation-rank42-left-smoke-witnesses \
  --summary-csv build/continuity-work/partial-open-bidirectional-continuation-rank42-left-smoke-witnesses.csv
```

The projected endpoints have margins between `-5.23728274304e-7` and
`-4.48259303454e-7`, hence are valid at the `2e-6` empirical tolerance.  The
first labelled path segment `0 -> 0.01` also audits within tolerance, with
worst sampled margin `-5.23728274304e-7`.

The next two short labelled chords are close but not accepted at this
tolerance: `0.01 -> 0.02` audits at `-4.23579968961e-6`, and `0.02 -> 0.03`
audits at `-4.83220015957e-6`.  Finer continuation from `0.03` reaches `0.032`
with endpoint margin `-5.31332093545e-7`, and the labelled chord
`0.03 -> 0.032` audits within tolerance with margin `-6.8345806048e-7`.
The next target, `0.034`, misses the endpoint tolerance at `-4.80816402659e-6`
for pair `3-18`; the earlier coarse `0.03 -> 0.04` smoke test failed more
substantially, with margin `-0.000552162331846` at pair `6-20`.

The two small chord failures are repairable by inserting one projected
midpoint in each segment:

```sh
python3 continuity-work/scripts/repair_saved_witness_path.py \
  --input-dir build/continuity-work/partial-open-bidirectional-continuation-rank42-left-0p01-to-0p02-witnesses/rank42-forward \
  --rank 42 --samples 51 --insertions 3 --maxiter 300 \
  --accept-tolerance 2e-6 \
  --out-dir build/continuity-work/repaired-saved-witness-path-rank42-left-0p01-to-0p02 \
  --summary-csv build/continuity-work/repaired-saved-witness-path-rank42-left-0p01-to-0p02.csv

python3 continuity-work/scripts/repair_saved_witness_path.py \
  --input-dir build/continuity-work/partial-open-bidirectional-continuation-rank42-left-0p02-to-0p03-witnesses/rank42-forward \
  --rank 42 --samples 51 --insertions 3 --maxiter 300 \
  --accept-tolerance 2e-6 \
  --out-dir build/continuity-work/repaired-saved-witness-path-rank42-left-0p02-to-0p03 \
  --summary-csv build/continuity-work/repaired-saved-witness-path-rank42-left-0p02-to-0p03.csv
```

The stitched repaired path from fraction `0` to `0.03` audits at
`-1.42058357555e-6` over five segments, and the direct `0.03 -> 0.032` chord
audits at `-6.8345806048e-7`; together these give sampled local-path evidence
through fraction `0.032` at the current tolerance.  So rank 42 now has a short
continuous local branch away from the left endpoint, but still no sampled
configuration path through the handoff; the next useful rank 42 experiment is
probably a new intermediate family or a stronger endpoint projection past the
`0.032 -> 0.034` stall, not another direct midpoint projection.

The same warm-start continuation probe used later for rank 36 also improves
rank 29.  With early stopping after the first valid seed, the forward
continuation reaches the old midpoint obstruction:

```sh
python3 -u continuity-work/scripts/partial_open_bidirectional_continuation.py \
  --ranks 29 --directions forward \
  --seeds previous,blend-50,extrapolated,chord \
  --stop-after-first-valid \
  --fractions 0.1,0.2,0.3,0.4,0.5 \
  --path-samples 21 --maxiter 500 --write-witnesses \
  --out-dir build/continuity-work/partial-open-bidirectional-continuation-rank29-forward-half-witnesses \
  --summary-csv build/continuity-work/partial-open-bidirectional-continuation-rank29-forward-half-witnesses.csv

python3 continuity-work/scripts/probe_height_relaxed_paths.py \
  --input-dir build/continuity-work/partial-open-bidirectional-continuation-rank29-forward-half-witnesses/rank29-forward \
  --ranks 29 --samples 61 \
  --output build/continuity-work/partial-open-bidirectional-continuation-rank29-forward-half-path-audit.csv
```

All five projected samples through fraction `0.5` are accepted, and the
straight-line audit of the saved half-path has worst margin
`-0.000000138789078674`, on the first segment at its endpoint.  This is
effectively at the solver contact-tolerance scale, so the old rank 29 midpoint
failure should be treated as a seed artifact rather than a structural
obstruction.  A full forward run then stalled at fraction `0.6`, making the
next localized rank 29 bottleneck the interval just beyond the midpoint.

Restarting from the saved fraction `0.5` witness and using smaller steps pushes
the feasible samples a little farther.  The run reaches `0.58` with
`blend-50` seeds, and a chord-seeded restart from `0.58` reaches fraction
`0.59`:

```sh
python3 -u continuity-work/scripts/partial_open_bidirectional_continuation.py \
  --ranks 29 --directions forward \
  --restart-witness build/continuity-work/partial-open-bidirectional-continuation-rank29-forward-half-witnesses/rank29-forward/rank29-step005.json \
  --restart-fraction 0.5 \
  --seeds blend-50,chord,extrapolated,previous \
  --stop-after-first-valid \
  --fractions 0.52,0.54,0.56,0.58 \
  --path-samples 21 --maxiter 400 --write-witnesses \
  --out-dir build/continuity-work/partial-open-bidirectional-continuation-rank29-restart-0p5-to-0p58-witnesses \
  --summary-csv build/continuity-work/partial-open-bidirectional-continuation-rank29-restart-0p5-to-0p58-witnesses.csv

python3 -u continuity-work/scripts/partial_open_bidirectional_continuation.py \
  --ranks 29 --directions forward \
  --restart-witness build/continuity-work/partial-open-bidirectional-continuation-rank29-restart-0p5-to-0p58-witnesses/rank29-forward/rank29-step004.json \
  --restart-fraction 0.58 \
  --seeds chord --stop-after-first-valid \
  --fractions 0.59 \
  --path-samples 21 --maxiter 300 --write-witnesses \
  --out-dir build/continuity-work/partial-open-bidirectional-continuation-rank29-restart-0p58-to-0p59-witnesses \
  --summary-csv build/continuity-work/partial-open-bidirectional-continuation-rank29-restart-0p58-to-0p59-witnesses.csv
```

The fraction `0.59` packing is accepted with margin `-0.00000146071524676`.
However, the straight-line audit of the short `0.58`--`0.59` witness segment
is bad: worst margin `-0.275246120347` at internal fraction `0.366666666667`.
A subsequent restart from `0.59` misses fraction `0.60` with best margin
`-0.0000084423753246`.  So rank 29 has moved from a midpoint obstruction to a
sharp post-midpoint path/continuation obstruction around `0.59`--`0.60`.

Local midpoint repair does not currently look promising for this rank 29
post-midpoint segment.  The contact-neighborhood penalty repair improves the
half-path margin only to `-0.242570089722`.  Moving all six squares is better,
but still far from valid:

```sh
python3 -u continuity-work/scripts/repair_saved_witness_chord_penalty.py \
  --input-dir build/continuity-work/partial-open-bidirectional-continuation-rank29-restart-0p58-to-0p59-witnesses/rank29-forward \
  --rank 29 --samples 61 --moving-mode all --displacement-weight 1e-6 \
  --maxiter 3000 \
  --summary-csv build/continuity-work/saved-witness-chord-penalty-repair-rank29-all-weight1e-6.csv
```

This reaches half-path margin `-0.102827821799` and midpoint margin
`-0.0690464756115`, while expanding to span
`5.26277079497 x 0.551574267763`, outside the
`4.98232877277 x 0.42` box.  Thus the current evidence is that the
`0.58`--`0.59` obstruction needs a different branch or a multi-waypoint detour,
not a single inserted midpoint.

That obstruction was later removed by micro-step warm-start continuation.  The
cleaned branch first repairs the interval from `0.5` to `0.52` using steps as
small as `0.0002`, then continues in short batches through `0.6`.  The most
delicate old segment, `0.58`--`0.59`, is replaced by separate paths
`0.58`--`0.588`, `0.588`--`0.589`, and `0.589`--`0.59`; the last uses
`0.0001` steps:

```sh
python3 -u continuity-work/scripts/partial_open_bidirectional_continuation.py \
  --ranks 29 --directions forward \
  --restart-witness build/continuity-work/partial-open-bidirectional-continuation-rank29-previous-0p588-to-0p59-witnesses/rank29-forward/rank29-step002.json \
  --restart-fraction 0.589 \
  --seeds previous,blend-25,blend-50,chord,blend-75,extrapolated \
  --stop-after-first-valid --verbose-attempts \
  --fractions 0.5891,0.5892,0.5893,0.5894,0.5895,0.5896,0.5897,0.5898,0.5899,0.59 \
  --path-samples 21 --maxiter 120 --write-witnesses \
  --out-dir build/continuity-work/partial-open-bidirectional-continuation-rank29-previous-0p589-to-0p59-witnesses \
  --summary-csv build/continuity-work/partial-open-bidirectional-continuation-rank29-previous-0p589-to-0p59-witnesses.csv

python3 -u continuity-work/scripts/partial_open_bidirectional_continuation.py \
  --ranks 29 --directions forward \
  --restart-witness build/continuity-work/partial-open-bidirectional-continuation-rank29-previous-0p589-to-0p59-witnesses/rank29-forward/rank29-step010.json \
  --restart-fraction 0.59 \
  --seeds previous,blend-25,blend-50,chord,blend-75,extrapolated \
  --stop-after-first-valid --verbose-attempts \
  --fractions 0.591,0.592,0.594,0.596,0.598,0.6 \
  --path-samples 21 --maxiter 120 --write-witnesses \
  --out-dir build/continuity-work/partial-open-bidirectional-continuation-rank29-previous-0p59-to-0p6-witnesses \
  --summary-csv build/continuity-work/partial-open-bidirectional-continuation-rank29-previous-0p59-to-0p6-witnesses.csv
```

The helper `summarize_partial_open_sampled_paths.py` now records this as the
chain `rank29-corrected-0-to-0p6`.  Across 18 audited subpaths and 92 sampled
segments, the maximum span is `4.98232877277 x 0.42` and the worst margin is
`-0.00000181854732673`, within the `2e-6` sampled-path tolerance.  This moves
rank 29 out of the unresolved list; it is now numerical evidence for a
continuous configuration family, not evidence of a discontinuity.

A per-fraction version of the independent projection probe was then run on the
rank 36 near-miss:

```sh
python3 -u continuity-work/scripts/partial_open_projection_profile.py \
  --ranks 36 \
  --fractions 0.35,0.4,0.45,0.48,0.5,0.52,0.55,0.6 \
  --path-samples 21 --maxiter 2000 \
  --summary-csv build/continuity-work/partial-open-projection-profile-rank36-midband.csv
```

The accepted samples reach fraction `0.45`; the samples at `0.48`, `0.50`,
`0.52`, `0.55`, and `0.60` are rejected.  The rejected margins range from
`-0.000417199151299` to a best near-miss of `-0.00000238070528946`.  This
supports the same conclusion as the midpoint run, but more locally: rank 36
has a feasible-looking approach to the handoff, then a narrow unresolved
obstruction near the midpoint of this particular relabelled chord.  It is
positive evidence for a nearby nonlinear route, but not evidence of an actual
continuous family across the jump.

That rank 36 obstruction is sensitive to the continuation method.  A
warm-start continuation probe, using the previous projected state and simple
blended/extrapolated seeds rather than only the chord target, repairs the
midband:

```sh
python3 -u continuity-work/scripts/partial_open_bidirectional_continuation.py \
  --ranks 36 --directions forward \
  --seeds previous,blend-50,extrapolated \
  --fractions 0.35,0.4,0.45,0.48,0.5,0.52,0.55,0.6,0.65,0.7,0.75,0.8,0.85,0.9 \
  --path-samples 21 --maxiter 400 \
  --summary-csv build/continuity-work/partial-open-bidirectional-continuation-rank36-forward-to-0p9.csv
```

All sampled fractions in this run are accepted, with worst valid margin
`-0.00000048190987556`, so the earlier failure at `0.48`--`0.60` should be
treated as a solver/seed artifact.  This is strong evidence that the rank 36
empirical jump is removable by a nonlinear family at least through most of the
handoff.  The last stretch from fraction `0.9` to the right endpoint remains
unresolved in the persisted diagnostics: a full run reached `0.95` before a
later seed stalled, but it was interrupted before writing a CSV.

The same forward run was repeated with saved witnesses:

```sh
python3 -u continuity-work/scripts/partial_open_bidirectional_continuation.py \
  --ranks 36 --directions forward \
  --seeds previous,blend-50,extrapolated \
  --fractions 0.35,0.4,0.45,0.48,0.5,0.52,0.55,0.6,0.65,0.7,0.75,0.8,0.85,0.9 \
  --path-samples 21 --maxiter 400 --write-witnesses \
  --out-dir build/continuity-work/partial-open-bidirectional-continuation-rank36-forward-to-0p9-witnesses \
  --summary-csv build/continuity-work/partial-open-bidirectional-continuation-rank36-forward-to-0p9-witnesses.csv

python3 continuity-work/scripts/probe_height_relaxed_paths.py \
  --input-dir build/continuity-work/partial-open-bidirectional-continuation-rank36-forward-to-0p9-witnesses/rank36-forward \
  --ranks 36 --samples 41 \
  --output build/continuity-work/partial-open-bidirectional-continuation-rank36-forward-to-0p9-path-audit.csv
```

This writes 15 configurations, including the left endpoint and 14 projected
waypoints through fraction `0.9`.  The straight-line interpolation audit still
fails: the worst sampled overlap is `-0.0473568964404` on segment `11`, at
interpolation fraction `0.525`, with worst pair `7,10`.  Since segment `11`
is the `0.75`--`0.80` step, this is now a localized interpolation problem
rather than a failure to find feasible configurations.  A refinement attempt
with extra fractions `0.76`, `0.77`, `0.78`, `0.79` found valid points through
`0.77` before stalling at `0.78`.

Two local midpoint repair probes were then tried on that saved segment.  First,
a constrained projection of the worst sampled chord point found an almost
feasible midpoint, but did not improve the half-chord path: with the strict
tolerance the inserted point has margin `-0.00000412966389551`, and with a
looser acceptance threshold repeated insertions leave the same `7,10` overlap
at about `-0.0473`.  Second, a penalty repair that optimizes the inserted
midpoint against both half-chords gives much stronger but still invalid
near-misses:

```sh
python3 -u continuity-work/scripts/repair_saved_witness_chord_penalty.py \
  --input-dir build/continuity-work/partial-open-bidirectional-continuation-rank36-forward-to-0p9-witnesses/rank36-forward \
  --rank 36 --samples 41 --moving-mode all --displacement-weight 1e-6 \
  --maxiter 3000 \
  --summary-csv build/continuity-work/saved-witness-chord-penalty-repair-rank36-all-weight1e-6.csv
```

The best all-square midpoint penalty run improves the half-path margin from
`-0.0473568964404` to `-0.000367005716881`, but the midpoint path reaches span
`4.98339853317 x 1.42202530828`, outside the current `4.9826215586 x 1.42`
rectangle.  Worst-pair-only repair barely helps (`-0.0460117815522`), and the
contact-neighborhood repair reaches only `-0.00290735767478`.  So the current
evidence is that the bad `0.75`--`0.80` chord is close to repairable, but not
by a single inserted midpoint inside the same box.

A later attempt to reproduce the rank 30 branch-stitching strategy from the
left endpoint found an additional early obstruction.  Coarse steps from
fraction `0` to `0.05` and `0.05` to `0.1` find valid projected packings, but
their straight-line audits have real overlaps (`-0.0000834813343825` and
`-0.000661313906045`).  Several of these coarse overlaps can be repaired by
subdivision: for example `0.01`--`0.02` subdivided into `0.002` steps audits at
`-0.00000140731672704`, and `0.03`--`0.04` subdivided similarly audits at
`-0.00000196068808933`, within the `2e-6` numerical tolerance used for sampled
path reports.

The method breaks down near fraction `0.11`.  A previous-state chain reaches
`0.11`, but the next target-tracking projection snaps to a different branch
even for a tiny parameter increment:

```sh
python3 -u continuity-work/scripts/partial_open_bidirectional_continuation.py \
  --ranks 36 --directions forward \
  --restart-witness build/continuity-work/partial-open-bidirectional-continuation-rank36-previous-0p1-to-0p15-subdiv-witnesses/rank36-forward/rank36-step001.json \
  --restart-fraction 0.11 \
  --seeds previous,chord,blend-25,blend-50,blend-75,extrapolated \
  --stop-after-first-valid --verbose-attempts \
  --fractions 0.11001 \
  --path-samples 21 --maxiter 220 --write-witnesses \
  --out-dir build/continuity-work/partial-open-bidirectional-continuation-rank36-previous-0p11-to-0p11001-witnesses \
  --summary-csv build/continuity-work/partial-open-bidirectional-continuation-rank36-previous-0p11-to-0p11001-witnesses.csv

python3 continuity-work/scripts/probe_height_relaxed_paths.py \
  --input-dir build/continuity-work/partial-open-bidirectional-continuation-rank36-previous-0p11-to-0p11001-witnesses/rank36-forward \
  --ranks 36 --samples 101 \
  --output build/continuity-work/partial-open-bidirectional-continuation-rank36-previous-0p11-to-0p11001-path-audit.csv
```

The endpoint at `0.11001` is valid with margin `-0.000000138634852931`, but
the straight chord from `0.11` to it has margin `-0.000273731053016`.  The
largest labelled displacement over this `0.00001` fraction step is about
`0.00503500290384` for square `7`, with several other squares moving about
`0.0016`; this is far too large to be interpreted as a local continuation of
the `0.11` witness.  Midpoint penalty repairs on this tiny segment were started
with all-square and contact-neighborhood moving sets, but both stalled without
writing a result.  The current rank 36 lesson is therefore different from rank
30: target-tracking projection finds many valid packings, but near `0.11` it
appears to jump between branches.  A proof or stronger numerical path likely
needs a contact-following continuation model rather than more interpolation
fractions for the same chord target.

A later focused smoke test probed the other visible rank 36 branch boundary,
the refined path near the bad `0.75`--`0.80` chord.  Restarting from the saved
`0.77` refined witness and targeting only `0.772` gives a near miss but not an
accepted continuation step:

```sh
python3 -u continuity-work/scripts/partial_open_bidirectional_continuation.py \
  --ranks 36 --directions forward \
  --restart-witness build/continuity-work/partial-open-bidirectional-continuation-rank36-forward-to-0p9-refined-witnesses/rank36-forward/rank36-step013.json \
  --restart-fraction 0.77 \
  --seeds previous,blend-25,blend-50,chord \
  --fractions 0.772 --path-samples 21 --maxiter 120 \
  --verbose-attempts --write-witnesses \
  --out-dir build/continuity-work/partial-open-bidirectional-continuation-rank36-refined-0p77-to-0p772-smoke-witnesses \
  --summary-csv build/continuity-work/partial-open-bidirectional-continuation-rank36-refined-0p77-to-0p772-smoke-witnesses.csv
```

The best seed is `blend-25`, with margin `-3.98796658463e-6` at pair `8-10`
inside the same `4.9826215586 x 1.42` box.  A higher-iteration single-target
rerun was too slow to be useful interactively.  Together with the reverse
endpoint smoke test (`1 -> 0.975`, margin `-8.9217996123e-5`), this strengthens
the diagnosis that rank 36 is not missing a simple continuation parameter
sample.  The promising forward branch through `0.9` and the endpoint branch are
both present, but the current projection charts do not supply a sampled
configuration path between them.

Rank 30 is also improved by warm-start and chord-seeded continuation, although
it still does not cross the midpoint.  A chord-only forward run reaches
fraction `0.3` before a direct step to `0.4` fails:

```sh
python3 -u continuity-work/scripts/partial_open_bidirectional_continuation.py \
  --ranks 30 --directions forward --seeds chord \
  --stop-after-first-valid \
  --fractions 0.1,0.2,0.3 \
  --path-samples 11 --maxiter 250 --write-witnesses \
  --out-dir build/continuity-work/partial-open-bidirectional-continuation-rank30-chord-to-0p3-witnesses \
  --summary-csv build/continuity-work/partial-open-bidirectional-continuation-rank30-chord-to-0p3-witnesses.csv
```

Restarting from the saved `0.3` witness then reaches `0.35` and `0.4`, and
restarting from `0.4` reaches `0.45`:

```sh
python3 -u continuity-work/scripts/partial_open_bidirectional_continuation.py \
  --ranks 30 --directions forward \
  --restart-witness build/continuity-work/partial-open-bidirectional-continuation-rank30-chord-to-0p3-witnesses/rank30-forward/rank30-step003.json \
  --restart-fraction 0.3 \
  --seeds chord,blend-50,previous --stop-after-first-valid \
  --fractions 0.35,0.4 \
  --path-samples 11 --maxiter 250 --write-witnesses \
  --out-dir build/continuity-work/partial-open-bidirectional-continuation-rank30-restart-0p3-to-0p4-witnesses \
  --summary-csv build/continuity-work/partial-open-bidirectional-continuation-rank30-restart-0p3-to-0p4-witnesses.csv

python3 -u continuity-work/scripts/partial_open_bidirectional_continuation.py \
  --ranks 30 --directions forward \
  --restart-witness build/continuity-work/partial-open-bidirectional-continuation-rank30-restart-0p3-to-0p4-witnesses/rank30-forward/rank30-step002.json \
  --restart-fraction 0.4 \
  --seeds chord,blend-50,previous --stop-after-first-valid \
  --fractions 0.45 \
  --path-samples 11 --maxiter 300 --write-witnesses \
  --out-dir build/continuity-work/partial-open-bidirectional-continuation-rank30-restart-0p4-to-0p45-witnesses \
  --summary-csv build/continuity-work/partial-open-bidirectional-continuation-rank30-restart-0p4-to-0p45-witnesses.csv
```

Finer restarts from the `0.45` witness reach essentially all the way to the
midpoint:

```sh
python3 -u continuity-work/scripts/partial_open_bidirectional_continuation.py \
  --ranks 30 --directions forward \
  --restart-witness build/continuity-work/partial-open-bidirectional-continuation-rank30-restart-0p4-to-0p45-witnesses/rank30-forward/rank30-step001.json \
  --restart-fraction 0.45 \
  --seeds blend-50,previous,chord --stop-after-first-valid \
  --fractions 0.46,0.47,0.48,0.49 \
  --path-samples 11 --maxiter 250 --write-witnesses \
  --out-dir build/continuity-work/partial-open-bidirectional-continuation-rank30-restart-0p45-to-0p49-witnesses \
  --summary-csv build/continuity-work/partial-open-bidirectional-continuation-rank30-restart-0p45-to-0p49-witnesses.csv

python3 -u continuity-work/scripts/partial_open_bidirectional_continuation.py \
  --ranks 30 --directions forward \
  --restart-witness build/continuity-work/partial-open-bidirectional-continuation-rank30-restart-0p45-to-0p49-witnesses/rank30-forward/rank30-step004.json \
  --restart-fraction 0.49 \
  --seeds blend-50,previous,chord --stop-after-first-valid \
  --fractions 0.495 \
  --path-samples 11 --maxiter 250 --write-witnesses \
  --out-dir build/continuity-work/partial-open-bidirectional-continuation-rank30-restart-0p49-to-0p495-witnesses \
  --summary-csv build/continuity-work/partial-open-bidirectional-continuation-rank30-restart-0p49-to-0p495-witnesses.csv

python3 -u continuity-work/scripts/partial_open_bidirectional_continuation.py \
  --ranks 30 --directions forward \
  --restart-witness build/continuity-work/partial-open-bidirectional-continuation-rank30-restart-0p49-to-0p495-witnesses/rank30-forward/rank30-step001.json \
  --restart-fraction 0.495 \
  --seeds blend-50,previous,chord --stop-after-first-valid \
  --fractions 0.4975,0.499 \
  --path-samples 11 --maxiter 250 --write-witnesses \
  --out-dir build/continuity-work/partial-open-bidirectional-continuation-rank30-restart-0p495-to-0p499-witnesses \
  --summary-csv build/continuity-work/partial-open-bidirectional-continuation-rank30-restart-0p495-to-0p499-witnesses.csv

python3 -u continuity-work/scripts/partial_open_bidirectional_continuation.py \
  --ranks 30 --directions forward \
  --restart-witness build/continuity-work/partial-open-bidirectional-continuation-rank30-restart-0p495-to-0p499-witnesses/rank30-forward/rank30-step002.json \
  --restart-fraction 0.499 \
  --seeds blend-50,previous,chord --stop-after-first-valid \
  --fractions 0.4995,0.4999 \
  --path-samples 11 --maxiter 250 --write-witnesses \
  --out-dir build/continuity-work/partial-open-bidirectional-continuation-rank30-restart-0p499-to-0p4999-witnesses \
  --summary-csv build/continuity-work/partial-open-bidirectional-continuation-rank30-restart-0p499-to-0p4999-witnesses.csv

python3 -u continuity-work/scripts/partial_open_bidirectional_continuation.py \
  --ranks 30 --directions forward \
  --restart-witness build/continuity-work/partial-open-bidirectional-continuation-rank30-restart-0p499-to-0p4999-witnesses/rank30-forward/rank30-step002.json \
  --restart-fraction 0.4999 \
  --seeds previous,chord,blend-50 --stop-after-first-valid \
  --fractions 0.5 \
  --path-samples 11 --maxiter 250 --write-witnesses \
  --out-dir build/continuity-work/partial-open-bidirectional-continuation-rank30-restart-0p4999-to-0p5-witnesses \
  --summary-csv build/continuity-work/partial-open-bidirectional-continuation-rank30-restart-0p4999-to-0p5-witnesses.csv
```

The exact midpoint sample at fraction `0.5` is accepted with margin
`-0.000000392013981054` when the previous-state seed is tried first.  The saved
`0.4999`--`0.5` segment audits at `-0.000000392013981054`, at the midpoint
endpoint, but the earlier saved
`0`--`0.3` prefix still has a real interpolation overlap
`-0.0453038424858`.  Thus rank 30 no longer has a midpoint-packing
obstruction in this labelled continuation model; the remaining issue is path
interpolation, especially in the earlier `0`--`0.3` prefix.

The bad prefix was later traced to an overly coarse branch jump.  Re-running
the warm-start continuation on smaller fractions and then staying on the
corrected branch gives a full sampled path from the left endpoint to the
midpoint:

```sh
python3 -u continuity-work/scripts/partial_open_bidirectional_continuation.py \
  --ranks 30 --directions forward \
  --seeds previous,blend-25,blend-50,chord,blend-75,extrapolated \
  --stop-after-first-valid \
  --fractions 0.01,0.02,0.03,0.04,0.05,0.06,0.07,0.08,0.09,0.1 \
  --path-samples 21 --maxiter 500 --write-witnesses \
  --out-dir build/continuity-work/partial-open-bidirectional-continuation-rank30-fine-0-to-0p1-witnesses \
  --summary-csv build/continuity-work/partial-open-bidirectional-continuation-rank30-fine-0-to-0p1-witnesses.csv

python3 -u continuity-work/scripts/partial_open_bidirectional_continuation.py \
  --ranks 30 --directions forward \
  --restart-witness build/continuity-work/partial-open-bidirectional-continuation-rank30-fine-0-to-0p1-witnesses/rank30-forward/rank30-step010.json \
  --restart-fraction 0.1 \
  --seeds previous,chord,blend-25,blend-50 --stop-after-first-valid \
  --fractions 0.11 \
  --path-samples 21 --maxiter 120 --write-witnesses \
  --out-dir build/continuity-work/partial-open-bidirectional-continuation-rank30-fine-0p1-to-0p11-witnesses \
  --summary-csv build/continuity-work/partial-open-bidirectional-continuation-rank30-fine-0p1-to-0p11-witnesses.csv

python3 -u continuity-work/scripts/partial_open_bidirectional_continuation.py \
  --ranks 30 --directions forward \
  --restart-witness build/continuity-work/partial-open-bidirectional-continuation-rank30-fine-0p1-to-0p11-witnesses/rank30-forward/rank30-step001.json \
  --restart-fraction 0.11 \
  --seeds previous,blend-25,blend-50,chord,blend-75,extrapolated \
  --stop-after-first-valid \
  --fractions 0.12,0.13,0.14,0.15,0.16,0.17 \
  --path-samples 21 --maxiter 250 --write-witnesses \
  --out-dir build/continuity-work/partial-open-bidirectional-continuation-rank30-corrected-0p11-to-0p17-witnesses \
  --summary-csv build/continuity-work/partial-open-bidirectional-continuation-rank30-corrected-0p11-to-0p17-witnesses.csv

python3 -u continuity-work/scripts/partial_open_bidirectional_continuation.py \
  --ranks 30 --directions forward \
  --restart-witness build/continuity-work/partial-open-bidirectional-continuation-rank30-corrected-0p11-to-0p17-witnesses/rank30-forward/rank30-step006.json \
  --restart-fraction 0.17 \
  --seeds previous,blend-25,blend-50,chord,blend-75,extrapolated \
  --stop-after-first-valid \
  --fractions 0.171,0.172,0.173,0.174,0.175,0.176,0.177,0.178,0.179,0.18 \
  --path-samples 21 --maxiter 250 --write-witnesses \
  --out-dir build/continuity-work/partial-open-bidirectional-continuation-rank30-corrected-0p17-to-0p18-witnesses \
  --summary-csv build/continuity-work/partial-open-bidirectional-continuation-rank30-corrected-0p17-to-0p18-witnesses.csv

python3 -u continuity-work/scripts/partial_open_bidirectional_continuation.py \
  --ranks 30 --directions forward \
  --restart-witness build/continuity-work/partial-open-bidirectional-continuation-rank30-corrected-0p17-to-0p18-witnesses/rank30-forward/rank30-step010.json \
  --restart-fraction 0.18 \
  --seeds previous,blend-25,blend-50,chord,blend-75,extrapolated \
  --stop-after-first-valid \
  --fractions 0.19,0.2,0.21,0.22,0.23,0.24,0.25,0.26,0.27,0.28,0.29,0.3 \
  --path-samples 21 --maxiter 250 --write-witnesses \
  --out-dir build/continuity-work/partial-open-bidirectional-continuation-rank30-corrected-0p18-to-0p3-witnesses \
  --summary-csv build/continuity-work/partial-open-bidirectional-continuation-rank30-corrected-0p18-to-0p3-witnesses.csv

python3 -u continuity-work/scripts/partial_open_bidirectional_continuation.py \
  --ranks 30 --directions forward \
  --restart-witness build/continuity-work/partial-open-bidirectional-continuation-rank30-corrected-0p18-to-0p3-witnesses/rank30-forward/rank30-step012.json \
  --restart-fraction 0.3 \
  --seeds previous,blend-25,blend-50,chord,blend-75,extrapolated \
  --stop-after-first-valid \
  --fractions 0.325,0.35,0.375,0.4 \
  --path-samples 21 --maxiter 250 --write-witnesses \
  --out-dir build/continuity-work/partial-open-bidirectional-continuation-rank30-corrected-0p3-to-0p4-witnesses \
  --summary-csv build/continuity-work/partial-open-bidirectional-continuation-rank30-corrected-0p3-to-0p4-witnesses.csv

python3 -u continuity-work/scripts/partial_open_bidirectional_continuation.py \
  --ranks 30 --directions forward \
  --restart-witness build/continuity-work/partial-open-bidirectional-continuation-rank30-corrected-0p3-to-0p4-witnesses/rank30-forward/rank30-step004.json \
  --restart-fraction 0.4 \
  --seeds previous,blend-25,blend-50,chord,blend-75,extrapolated \
  --stop-after-first-valid \
  --fractions 0.425,0.45,0.46,0.47,0.48,0.49,0.495,0.499,0.4995,0.4999,0.5 \
  --path-samples 21 --maxiter 250 --write-witnesses \
  --out-dir build/continuity-work/partial-open-bidirectional-continuation-rank30-corrected-0p4-to-0p5-witnesses \
  --summary-csv build/continuity-work/partial-open-bidirectional-continuation-rank30-corrected-0p4-to-0p5-witnesses.csv
```

Auditing these seven saved subpaths with `101` samples per segment gives `54`
segments, maximum span `2.98028308739 x 1.35`, and worst margin
`-0.000000750769759583`, attained at an endpoint.  The helper
`summarize_partial_open_sampled_paths.py` records this as a sampled
configuration path with tolerance `2e-6`, moving rank 30 out of the unresolved
list.

One possible weakness in the relabelled-chord diagnostics is that they use a
single minimum-cost matching between the left construction and the reflected
right endpoint.  The relabelling sensitivity probe varies the coordinate and
angle weights in that matching, deduplicates the resulting assignments, and
audits the midpoint seed margin:

```sh
python3 continuity-work/scripts/partial_open_relabeling_sensitivity_probe.py \
  --ranks 30,36 --samples 31 --project-top 0 \
  --summary-csv build/continuity-work/partial-open-relabeling-sensitivity-rank30-rank36-direct.csv

python3 continuity-work/scripts/partial_open_relabeling_sensitivity_probe.py \
  --ranks 29,42 --samples 31 --project-top 0 \
  --summary-csv build/continuity-work/partial-open-relabeling-sensitivity-rank29-rank42-direct.csv
```

The best midpoint seeds across these alternate assignments are:

```text
rank  assignments  best midpoint margin  transform             weights
29    4            -0.151790955          identity-x/reflect-y  1,1,0.05
30    8            -0.344293771788       reflect-x/identity-y  1,1,0.05
36    8            -0.336005870296       identity-x/reflect-y  1,1,0.05
42    12           -0.333906040365       reflect-x/identity-y  0.25,1,0.05
```

Thus the relabelled-chord midpoint obstruction is robust under this small
assignment-weight sweep.  Rank 29 improves at the midpoint compared with its
full direct-path worst margin, but it is still far from valid before any
projection.  For ranks 30, 36, and 42, alternate relabellings do not materially
improve the midpoint seed.

The original 6 boundary-stack jumps have explicit local left families, all
from the tilted-boundary construction.  These rule out interpreting the right
endpoint as a locally isolated wall for that construction, but the simple
local squeeze is too small to cross a `0.01` atlas step:

```text
rank  source
1     n_boundary_stack_y:rows=3,clearance=21
4     n_boundary_stack_y:rows=2,clearance=21
5     n_boundary_stack_y:rows=2,clearance=21
6     n_boundary_stack_y:rows=4,clearance=21
16    n_boundary_stack_y:rows=3,clearance=21
19    n_boundary_stack_y:rows=3,clearance=21
```

A height-relaxed tightener rerun from the selected boundary-stack witnesses
also does not cross the left grid column:

```sh
python3 continuity-work/scripts/height_relaxed_bridge_probe.py \
  --ranks 1,4,5,6,16,19 --steps 8 --seconds 2 \
  --summary-csv build/continuity-work/height-relaxed-boundary-stacks.csv \
  --out-dir build/continuity-work/height-relaxed-boundary-stacks
```

All 48 rows remain at the original integer width.  The best widths by rank are:

```text
rank  best width  best height      crossed left grid
1     4.00        4.71515338941   no
4     4.00        3.71515338941   no
5     5.00        3.83135845680   no
6     5.00        4.80000000000   no
16    3.00        3.88000000000   no
19    5.00        4.83135845680   no
```

This is negative evidence for deforming the selected boundary-stack witnesses
across the neighbouring grid column.  It is not evidence against the separate
tilted-boundary family, which already gives a strict but very small left
squeeze.

The next diagnostic asks how far that explicit tilted-boundary family can go
if the residual component is still kept fixed, but is top-aligned in the taller
left-hand rectangle rather than in the right-hand rectangle:

```sh
python3 continuity-work/scripts/boundary_stack_height_budget_probe.py \
  --output build/continuity-work/boundary-stack-height-budget.csv
```

The script also writes
`build/continuity-work/boundary-stack-height-budget-curve.csv`, sampling the
available height interval from the right height to the left height.  Even with
the extra left-side height, this fixed-residual tilted family does not approach
a full grid crossing:

```text
rank  width decrease  needed decrease  max theta / required theta  limiting pair
1     0.00193630937   0.01             0.988                      14-25
4     0.00193630937   0.01             0.621                      9-20
5     0.00308727510   0.01             0.556                      11-25
6     0.00233712172   0.01             0.483                      23-30
16    0.00255117535   0.01             0.505                      11-14
19    0.00161149704   0.01             0.401                      17-31
```

Rank 1 almost reaches the boundary tilt angle needed for the grid crossing,
but the fixed residual still has width about `3.998`, so the combined packing
cannot fit in width `3.99`.  For the other ranks, a boundary/residual contact
blocks the tilt much earlier.  This still leaves open a more coupled
deformation that simultaneously changes the residual packing; it rules out
only this fixed-residual tilted-boundary family as a full-step bridge.

The sampled curve shows the same plateau.  At the right height the width
decrease is between \(8.6\cdot 10^{-7}\) and \(4.0\cdot 10^{-5}\).  By halfway
through the available height budget it has grown, but remains far short of
`0.01`; at the left height the decreases are exactly those in the table above.

The next coupled-residual probe allows the recursive residual rows to slide in
their own square-axis direction, rotate together, and translate while the
boundary stack is tilted all the way to the left grid width:

```sh
python3 continuity-work/scripts/boundary_stack_coupled_residual_probe.py \
  --ranks 1,4,5,6,16,19 --tries 8 --maxiter 500 \
  --path-samples 0 --audit-path-samples 41 --write-witnesses
```

The endpoint results are:

```text
rank  status       width           height          min margin       path height excess
1     path-bridge  3.99            4.99999999999  -7.87e-12        0
4     not-fit      3.99036145709   3.89584437666  -0.0511497307    0.00584437666
5     not-fit      4.99056417608   4.00890701953  -0.0892487061    0.00890701953
6     not-fit      4.99009232102   4.95253054037  -0.0516014116    0.00253054037
16    not-fit      2.99            4.00274255535  -0.0335681887    0.00274255535
19    not-fit      4.99086179531   4.9631792      -0.136329991     0.0131792
```

Thus the coupled model upgrades rank 1 from "fixed residual nearly crosses" to
a sampled numerical bridge: the left endpoint fits at the full adjacent grid
width, with only roundoff-scale overlap, and the straight-line parameter path
from the right witness to this left endpoint stays within the right width and
left height on the sampled grid.  By continuity of the center span, this gives
numerical evidence for a continuous one-family bridge across the whole
neighbouring width interval for that rank.  For the other five boundary-stack
ranks, the same restricted coupled model fails even as an endpoint fit, with
genuine overlaps between about `0.03` and `0.14` and small but nonzero height
excesses.  This narrows the remaining question: resolving the boundary-stack
jumps now seems to require a less rigid residual deformation model for ranks
4, 5, 6, 16, and 19.

A further fixed-orientation LP chart probe lets each residual center move
independently while preserving all square orientations.  For a sampled chart,
choosing one separating axis for every pair turns the left-endpoint feasibility
problem into a linear program:

```sh
python3 continuity-work/scripts/boundary_stack_fixed_orientation_lp_probe.py \
  --ranks 4,5,6,16,19 --charts 250 --write-witnesses
```

This finds one additional full left-endpoint fit:

```text
rank  status           width  height         endpoint margin  straight-line path margin
6     lp-endpoint-fit  4.99   4.94809166843 -7.99e-15        -0.00135372484
```

The witness is written to
`build/continuity-work/boundary-stack-fixed-orientation-lp/rank06-k31-a500-b480-fixed-orientation-lp.json`.
The naive straight-line interpolation from the original right witness to this
endpoint remains slightly invalid, with a worst sampled margin about
`-0.00135`, so this is not yet a continuous bridge.  For ranks 4, 5, 16, and
19, all 250 sampled fixed-orientation charts were infeasible.  This is stronger
negative evidence than the row-offset failure, because the residual centers
are independent, but it still does not rule out unsampled separating-axis
charts or residual orientation changes.

The same probe now also solves a relaxed LP for infeasible charts, minimizing a
uniform allowed pair-overlap while keeping the left width and height caps.  The
best sampled obstruction scales are:

```text
rank  charts  best relaxed overlap  active pair
4     250     0.0169096052562       13-15
5     250     0.0162346865515       19-20
16    250     0.00161588711503      9-13
19    250     0.0216847827271       29-31
```

A wider `5000`-chart run for rank 16 did not improve the `0.00161588711503`
relaxation.  Thus rank 16 is the closest remaining fixed-orientation
near-miss, while ranks 4, 5, and 19 have sampled fixed-orientation obstruction
scales about an order of magnitude larger.  These are not impossibility
certificates, but they make the residual-orientation changes look like the
next necessary degree of freedom for the four still-local cases.

Allowing that single residual-orientation degree of freedom resolves three of
the four endpoint problems.  The probe

```sh
python3 continuity-work/scripts/boundary_stack_residual_angle_lp_probe.py \
  --write-witnesses
```

scans a common residual angle and solves the same independent-center LP.  It
finds:

```text
rank  angle delta  endpoint span       endpoint margin      direct path margin
4     -0.265       3.99 x 3.8896059718 -4.88e-15           -0.0811345096
5     -0.370       4.99 x 3.9989619945 -5.33e-15           -0.1501835598
16     0.165       2.99 x 3.9990038573 -2.22e-16           -0.0034480147
19    near miss    4.99 x 4.95         -0.0097137076      --
```

The witnesses are written under
`build/continuity-work/boundary-stack-residual-angle-lp/`.  These are still
endpoint fits, not bridges: the naive labelled straight-line paths from the
right witnesses collide, quite badly for ranks 4 and 5.  Rank 16 is now in the
same qualitative position as rank 6 was before waypoint refinement: a valid
left endpoint with a small direct-path obstruction.  Rank 19 is the only
remaining boundary-stack jump with no full left-endpoint fit from any tested
model; even with a common residual-angle scan its best relaxed overlap is
about `0.00971`.

Allowing independent orientation offsets for the three residual rows, and then
for the individual residual squares, does not improve rank 19 in the tested
charts:

```sh
python3 continuity-work/scripts/boundary_stack_rank19_row_angle_probe.py
```

The seeded sample tests the common-angle values, a small row-angle grid, 500
random row-angle triples in `[-0.6,0.6]^3`, coordinate perturbations of the
common angle on each residual square, and 1250 random individual-square angle
splits around the common-angle near miss.  The best row is still at the same
relaxed-overlap scale:

```text
status                       best relaxed overlap  active pair  mode        offsets
no-angle-split-endpoint-fit  0.00971370758852      29-31        individual  -0.375,-0.325,-0.325,-0.325,-0.325,-0.325,-0.325,-0.325,-0.325,-0.325,-0.325,-0.325,-0.325,-0.325
```

The active pair changes under the individual perturbation, but the relaxed
overlap is exactly the same as the common-angle near miss in this sample.  Thus
splitting the residual orientations, by itself, does not appear to be the
missing degree of freedom for rank 19.

The inherited residual source itself also seems hard to improve locally.  The
rank 19 boundary stack uses all 14 centers of its recursive residual witness,
so there is no subset choice inside that residual.  A nearby residual-source
scan substitutes alternative formula witnesses from residual cells with
slightly smaller width and larger height:

```sh
python3 continuity-work/scripts/boundary_stack_rank19_residual_source_probe.py
```

This scans residual cells `4.90 <= a <= 5.00`, `1.50 <= b <= 1.74`, deduplicates
formula sources, and tests common/row angle LP charts for each substitute.
It finds 11 layered-end residual sources.  None gives a rank 19 endpoint fit,
and the original `D=493,w=(18,13)` residual remains the best relaxed chart:

```text
best relaxed overlap  residual source
0.00971370758852      D=493,w=(18,13)  original recursive residual
0.00977726136694      D=74,w=(7,5)
0.00992323007024      D=3049,w=(45,32)
0.0101731788215       D=433,w=(17,12)
```

Thus the obvious local residual-source swap, like residual angle splitting,
does not explain rank 19.

A contact audit of the best relaxed rank 19 chart localizes what the remaining
overlap is doing:

```sh
python3 continuity-work/scripts/boundary_stack_rank19_contact_audit.py
```

Using the best angle-split row from
`build/continuity-work/boundary-stack-rank19-row-angle.csv`, the relaxed chart
has uniform slack `0.00971370758852` in a `4.99 x 4.95` endpoint box.  The
worst actual pairwise margins include both boundary/residual and
residual/residual pairs: among the top 20 overlaps, 3 are boundary/residual and
17 are residual/residual.  The first three boundary/residual pairs are
`12-19`, `16-28`, and `17-31`, all against residual row `0`; the remaining
listed overlaps are internal to the 14-square residual block.  Thus the rank
19 near miss is not a single boundary interface contact that can plausibly be
fixed by moving the stack alone.  The relaxed LP is using the same slack across
a broad active set, so a successful endpoint chart probably needs a genuine
residual-block deformation, a different residual motif, or a more global
coupled parameterization.

A slack-sensitivity scan makes the same point quantitatively:

```sh
python3 continuity-work/scripts/boundary_stack_rank19_slack_sensitivity.py \
  --slack-values 0,0.03,0.031,0.032,0.033,0.034,0.035,0.044,0.045,0.046,0.047,0.048,0.049 \
  --summary-csv build/continuity-work/boundary-stack-rank19-slack-sensitivity-local.csv
```

Keeping the same best angle-split chart fixed, height slack alone first gives
an exact LP fit at about `0.047`, while equal width/height slack first fits at
about `0.032`.  Width slack alone has no fit in this local grid.  These are
much larger than the original relaxed overlap `0.00971370758852`, because the
box expansion changes the active residual placement rather than simply paying
off one contact.  Thus the current rank 19 chart is not just a barely too-small
endpoint box; it remains a residual-crowding problem even after moderate box
slack.

Refining the same fixed-chart slack thresholds by bisection gives:

```sh
python3 continuity-work/scripts/boundary_stack_rank19_refined_slack_threshold.py \
  --high 0.08 --iterations 32 \
  --summary-csv build/continuity-work/boundary-stack-rank19-refined-slack-threshold.csv
```

The refined thresholds are:

```text
mode         threshold
height only  0.0467272212729
equal        0.0312683082558
width only   no fit up to 0.08
```

The local tradeoff curve is also broad: even after adding `0.05` width slack,
the same chart still needs about `0.023539416939` height slack.  This sharpens
the earlier conclusion that the rank 19 obstruction in the current chart is
not a tiny endpoint-box miss.

A residual-angle waypoint refinement tests this analogy for ranks 4, 5, and
16:

```sh
python3 continuity-work/scripts/boundary_stack_residual_angle_waypoint_path_probe.py \
  --ranks 4,5,16 --segments 8,16,32,64,128 --samples 51 --write-waypoints
```

For rank 16 the same L1 waypoint method gives a steadily shrinking
straight-segment overlap:

```text
segments  worst margin       n^2 overlap       log-log slope  worst pair  max span
8         -2.00911370366e-4  0.0128583277034   --             12-15       3 x 4
16        -5.84781866115e-5  0.0149704157726   -1.7805887346  12-15       3 x 4
32        -1.86506730893e-5  0.0190982892434   -1.6486708773  12-15       3 x 4
64        -6.66610155431e-6  0.0273043519664   -1.4843124959  12-15       3 x 4
128       -2.66670228044e-6  0.0436912501627   -1.3217865297  12-15       3 x 4
256       -1.16657007487e-6  0.0764523364269   --             12-15       3 x 4
512       -5.41565436718e-7  0.141968129843    -1.1070653988  12-15       3.00000000662 x 4
```

This is the same pattern as rank 6: a fixed endpoint and a persistent
single-pair chord error that decreases under waypoint refinement.  The
extended `256` and `512` segment rows keep the absolute overlap shrinking, but
the scaled overlap grows, so this is evidence for a nearby smooth branch rather
than a clean quadratic convergence law.  It is still not a sampled
collision-free path.  For ranks 4 and 5, the same sequential waypoint LP fails
already at the first intermediate waypoint for all tested segment counts, so
their endpoint fits require a different intermediate chart or additional
degrees of freedom.

A reachability scan makes this failure more precise:

```sh
python3 continuity-work/scripts/boundary_stack_residual_angle_reachability_probe.py
```

The direct right-seeded residual-angle chart is not monotone in the scalar
parameter.  With 101 sampled parameter values, rank 4 is feasible on
`0-0.20` and `0.26-1`, while rank 5 is feasible on `0-0.13` and `0.93-1`.
Thus the endpoint fits for ranks 4 and 5 are real in this LP chart, but the
same chart has sampled feasibility gaps between the right-hand branch and the
endpoint region.  A greedy L1 continuation from the previous waypoint stalls
at `0.2009765625` for rank 4 and `0.1333984375` for rank 5, with only
roundoff-scale overlaps at the last accepted waypoint.  Rank 16 is sampled
feasible on the full interval and greedily reaches the endpoint.  The remaining
rank 4 and rank 5 problem is therefore a chart-bridging problem, not an
endpoint-existence problem.

A two-parameter residual-angle detour scan tests the most direct chart
enlargement:

```sh
python3 continuity-work/scripts/boundary_stack_residual_angle_detour_probe.py
```

Here the boundary tilt fraction and the common residual-angle change are
sampled independently.  On the default `51 x 61` grid, rank 4 has a single
sampled feasible component containing both the right witness and the left
endpoint.  This is positive evidence that the linear residual-angle schedule
was too restrictive.  However, the sampled component is not yet a continuous
configuration path: independently solved nodes along the grid path have
straight-segment margin `-0.118496976992` at pair `13-16`, and sequential LP
continuation along the same grid path fails at fraction `0.14`.  So rank 4
now has a sampled feasible corridor in the enlarged chart, but still no
sampled collision-free family.

For rank 5, the same default scan finds two sampled feasible components, with
the start component reaching fraction `0.86` and angle deltas only down to
about `-0.06`, while the endpoint component lives in the negative-angle band
from about `-0.45` to `-0.26`.  A wider scan,

```sh
python3 continuity-work/scripts/boundary_stack_residual_angle_detour_probe.py \
  --ranks 5 --angle-min -0.8 --angle-max 0.5 --angle-samples 131 \
  --summary-csv build/continuity-work/boundary-stack-residual-angle-detour-rank5-wide.csv \
  --grid-csv build/continuity-work/boundary-stack-residual-angle-detour-rank5-wide-grid.csv
```

still leaves the right witness and endpoint in different sampled components
and finds three components overall.  This is negative evidence for resolving
rank 5 by only adding a free common residual angle to the boundary-tilt chart.

A bottleneck edge-path audit tests whether the rank 4 detour component merely
needed a better route through the sampled feasible nodes:

```sh
python3 continuity-work/scripts/boundary_stack_residual_angle_edge_path_probe.py
```

This solves each feasible detour node directly, audits straight-line
interpolation across neighbouring feasible nodes, and chooses the path whose
worst sampled edge margin is maximal.  With 21 samples per edge, rank 4 still
has best bottleneck margin only `-0.113904557433`, at pair `13-16`, with maximum
span `4 x 3.89`.  Rank 5 has no start-to-end path in this grid, as before.
Thus the rank 4 detour component is connected as an LP feasibility set, but the
current direct LP selection is not even close to a sampled collision-free path.
The remaining rank 4 problem is a branch-selection or continuation problem
inside the feasible component, not just a routing problem across sampled nodes.

A branch-aware sequential detour search tests this directly by treating the
LP solution branch as part of the state.  From a reached grid node, it attempts
neighbouring residual-angle detour nodes using the current packing as the next
LP seed:

```sh
python3 continuity-work/scripts/boundary_stack_residual_angle_sequential_detour_search.py \
  --ranks 4 --fraction-samples 51 --angle-samples 61 --path-samples 31 \
  --max-expansions 1500 --write-path \
  --summary-csv build/continuity-work/boundary-stack-residual-angle-sequential-detour-rank4.csv \
  --out-dir build/continuity-work/boundary-stack-residual-angle-sequential-detour-rank4

python3 continuity-work/scripts/boundary_stack_residual_angle_sequential_detour_search.py \
  --ranks 5 --fraction-samples 51 --angle-samples 61 --path-samples 31 \
  --max-expansions 1500 \
  --summary-csv build/continuity-work/boundary-stack-residual-angle-sequential-detour-rank5.csv
```

This does not find a branch path.  Rank 4 exhausts `828` reached branch states
without reaching the endpoint, and rank 5 exhausts `691`.  A wider but coarser
rank 4 grid with angle range `[-0.6,0.25]` also exhausts, reaching `348` nodes.
Thus the rank 4 detour failure is not just that independently chosen LP optima
lie on different branches; this branch-aware neighbour search still cannot
continue the right witness to the left endpoint in the tested two-parameter
chart.

The rank 6 endpoint obstruction is concentrated in the path rather than the
endpoint.  A sequential waypoint probe chooses fixed-orientation LP waypoints
at evenly spaced boundary-tilt parameters, minimizing residual-center motion
from the previous waypoint:

```sh
python3 continuity-work/scripts/boundary_stack_rank6_waypoint_path_probe.py \
  --segments 8,16,32,64,128 --samples 51 --write-waypoints
```

The sampled straight-line segment audit is:

```text
segments  worst margin       n^2 overlap       log-log slope  worst pair  max span
8         -1.98641138895e-4  0.0127130328893   --             20-26       5 x 4.95
16        -5.32076197066e-5  0.0136211506449   -1.9004596685  20-26       5 x 4.95
32        -1.51865151126e-5  0.0155509914753   -1.8088420156  20-26       5 x 4.95
64        -4.75264108557e-6  0.0194668178865   -1.6759894889  20-26       5 x 4.95
128       -1.66786990019e-6  0.0273263804447   -1.5107226971  20-26       5 x 4.95
256       -6.62147483066e-7  0.0433944974502   --             21-28       5 x 4.95
512       -3.07315249026e-7  0.0805608486407   -1.1074332353  23-30       5 x 4.95
```

The endpoint in this sequential branch reaches `4.99 x 4.95` with only
roundoff-scale endpoint overlap.  The finite straight-segment paths are still
invalid, but the overlap shrinks quickly under refinement and is always the
same type of boundary/residual interface contact.  In the extended `256` and
`512` segment runs the active pair moves along that interface (`21-28`, then
`23-30`), so the obstruction is better viewed as an active contact chain than
as a single isolated bad pair.  This is useful evidence for a continuous
nonlinear branch through the rank 6 endpoint, but it is not yet a sampled
collision-free path or a proof.

A direct midpoint-bump correction along the offending boundary normal was also
tested informally.  It fixes the selected boundary/residual contact but
immediately exposes neighboring residual contacts of comparable size, so the
right next step is not a one-pair local patch; it is either a contact-following
parametrization of the whole active chain or a stronger LP/chart continuity
argument.

A more systematic final-segment repair probe makes the same point.  It fixes
the endpoint boundary stack, lets only the residual endpoint centers move, and
optimizes the sampled final chord into the endpoint:

```sh
python3 continuity-work/scripts/boundary_stack_final_segment_repair_probe.py \
  --ranks 16 --segments 64 --tries 1 --maxiter 40 \
  --segment-samples 11 --audit-samples 21 \
  --summary-csv build/continuity-work/boundary-stack-final-segment-repair-rank16-smoke.csv

python3 continuity-work/scripts/boundary_stack_final_segment_repair_probe.py \
  --ranks 6 --segments 64 --tries 1 --maxiter 40 \
  --segment-samples 11 --audit-samples 21 \
  --summary-csv build/continuity-work/boundary-stack-final-segment-repair-rank6-smoke.csv
```

Both smoke runs fail:

```text
rank  endpoint span          endpoint margin   final-segment margin   full-path margin
16    2.99 x 4.00000000414  -6.74e-10         -2.15e-7              -2.74e-6
6     4.99 x 4.95000088469  -1.38e-6          -3.28e-6              -3.28e-6
```

For rank 16, the optimizer moves the obstruction away from the original
`12-15` pair but does not clear the full path.  For rank 6, the endpoint itself
loses feasibility slightly and the active path pair remains on the
boundary/residual interface.  This is negative evidence for repairing these
endpoint-only paths by changing only the final residual-center positions.

A naive smooth interpolation through the saved LP waypoints also fails:

```sh
python3 continuity-work/scripts/audit_smooth_waypoint_paths.py
```

This compares the usual straight-line interpolation with a Catmull--Rom style
cubic interpolation through neighbouring saved waypoints.  On the saved
`128`-segment paths, smoothing makes the overlaps much worse and slightly
overshoots the box:

```text
rank  linear margin       smooth margin       smooth max span
6     -1.66786990019e-6   -1.20699918194e-4  5.00074052 x 4.95022912796
16    -2.66670228044e-6   -1.40011581325e-4  3.00074052 x 4.00004616653
```

Thus the rank 6 and rank 16 endpoint paths are not fixed by simply replacing
linear chords with a generic smooth interpolant through the LP optima.  Any
successful path likely needs contact-aware continuation or a different
selection of intermediate residual centers, not just post-processing the
existing waypoint sequence.

The same conclusion holds after regenerating denser saved waypoint paths:

```sh
python3 continuity-work/scripts/boundary_stack_rank6_waypoint_path_probe.py \
  --segments 256 --samples 21 --write-waypoints \
  --summary-csv build/continuity-work/boundary-stack-rank6-waypoint-path-rerun-256.csv \
  --out-dir build/continuity-work/boundary-stack-rank6-waypoint-path-rerun

python3 continuity-work/scripts/boundary_stack_residual_angle_waypoint_path_probe.py \
  --ranks 16 --segments 256 --samples 21 --write-waypoints \
  --summary-csv build/continuity-work/boundary-stack-residual-angle-waypoint-path-rerun-rank16-256.csv \
  --out-dir build/continuity-work/boundary-stack-residual-angle-waypoint-path-rerun

python3 continuity-work/scripts/audit_smooth_waypoint_paths.py \
  --samples 21 \
  --dirs build/continuity-work/boundary-stack-rank6-waypoint-path-rerun/segments256 \
         build/continuity-work/boundary-stack-residual-angle-waypoint-path-rerun/rank16-segments256 \
  --summary-csv build/continuity-work/smooth-waypoint-path-audit-256.csv
```

At `256` segments the linear margins improve to `-6.62147483066e-7` for rank
6 and `-1.16657007487e-6` for rank 16, but smooth interpolation still gives
much worse margins:

```text
rank  linear margin       smooth margin       smooth max span
6     -6.62147483066e-7   -1.00120029908e-4  5.000739375 x 4.9501095554
16    -1.16657007487e-6   -6.84644888544e-5  3.000739375 x 4.00005466022
```

A local midpoint-insertion repair of the single worst `256`-step chord gives
the same negative message in a more contact-aware way:

```sh
python3 continuity-work/scripts/repair_worst_waypoint_chord.py \
  --dirs build/continuity-work/boundary-stack-residual-angle-waypoint-path-rerun/rank16-segments256 \
  --samples 5 --maxiter 120 --moving-mode contact-neighborhood \
  --summary-csv build/continuity-work/worst-waypoint-chord-repair-rank16-contact-neighborhood.csv

python3 continuity-work/scripts/repair_worst_waypoint_chord.py \
  --dirs build/continuity-work/boundary-stack-rank6-waypoint-path-rerun/segments256 \
  --samples 5 --maxiter 120 --moving-mode contact-neighborhood \
  --summary-csv build/continuity-work/worst-waypoint-chord-repair-rank6-contact-neighborhood.csv
```

The rank 16 worst chord is the final chord, with worst pair `12-15` at the
midpoint.  Moving the contact neighborhood `{8,12,13,15}` improves the sampled
margin only from `-1.16657007487e-6` to `-7.87841926475e-7`.  The rank 6 worst
chord is also the final chord, with worst pair `21-28` at the midpoint.  Moving
the contact neighborhood `{15,16,20,21,22,27,28,29}` improves the margin only
from `-6.62147483066e-7` to `-6.10292535619e-7`.  Enlarging the near-contact
tolerance to `0.01` selects the same active neighborhoods and gives the same
outcomes.  Thus the remaining tiny overlaps are not fixed by inserting a
single optimized midpoint, even when the local active contact neighborhood is
allowed to move.

A stronger midpoint diagnostic projects the worst chord midpoint directly onto
the box and pairwise non-overlap constraints using SLSQP:

```sh
python3 continuity-work/scripts/project_worst_waypoint_chord.py \
  --dirs build/continuity-work/boundary-stack-residual-angle-waypoint-path-rerun/rank16-segments256 \
  --samples 5 --maxiter 500 \
  --summary-csv build/continuity-work/worst-waypoint-chord-projection-rank16.csv

python3 continuity-work/scripts/project_worst_waypoint_chord.py \
  --dirs build/continuity-work/boundary-stack-rank6-waypoint-path-rerun/segments256 \
  --samples 5 --maxiter 300 \
  --summary-csv build/continuity-work/worst-waypoint-chord-projection-rank6.csv
```

This again improves but does not repair the paths.  For rank 16, the midpoint
margin improves from `-1.16657007487e-6` to `-2.02757229895e-8`, but the two
half-chords still have worst sampled margin `-3.00150034382e-7`.  For rank 6,
the midpoint margin improves from `-6.62147483066e-7` to `-6.29904837735e-8`,
but the two half-chords still have worst sampled margin `-1.69615131274e-7`.
Thus even a constrained feasible-neighbour projection of the worst midpoint
does not by itself produce a strictly valid sampled path.  However, direct
audits of the saved 256-segment waypoint chains at 101 samples per segment
show that the remaining linear-interpolation overlaps are below the `2e-6`
continuity-work tolerance:

```sh
python3 continuity-work/scripts/probe_height_relaxed_paths.py \
  --input-dir build/continuity-work/boundary-stack-rank6-waypoint-path-rerun/segments256 \
  --ranks 6 --samples 101 \
  --output build/continuity-work/boundary-stack-rank6-waypoint-path-rerun-256-path-audit-101.csv

python3 continuity-work/scripts/probe_height_relaxed_paths.py \
  --input-dir build/continuity-work/boundary-stack-residual-angle-waypoint-path-rerun/rank16-segments256 \
  --ranks 16 --samples 101 \
  --output build/continuity-work/boundary-stack-rank16-waypoint-path-rerun-256-path-audit-101.csv

python3 continuity-work/scripts/summarize_boundary_stack_sampled_paths.py
```

```text
rank  segments  worst sampled margin  status at tolerance 2e-6
6     256       -6.62147483066e-7     sampled configuration path
16    256       -1.16657007487e-6     sampled configuration path
```

So ranks 6 and 16 now count as empirical continuous-family evidence, but the
evidence remains numerical: it is a dense waypoint-chain audit, not a symbolic
contact-following branch or an exact certificate.

For 3 jumps, the direct rigid-rotation test was too restrictive, but
height-relaxed width tightening gives sampled path bridges.  These are
numerical path witnesses rather than clean branch formulas: the optimizer is
allowed to use the extra height available on the left side of the jump, and the
saved outputs are connected by sampled labelled interpolation paths.

```text
rank  source
10    symmetry:445,351
33    witness_subset:campaign-20260522-011138-t024-4p79x4p69-n26-width-s13.cert.json
41    witness_subset:campaign-20260522-002319-t005-4p91x4p92-n28-height-cap5-s137.cert.json
```

The broader reproduction command used for the height-relaxed pass is:

```sh
python3 continuity-work/scripts/height_relaxed_bridge_probe.py \
  --ranks 2,3,10,11,18,23,24,25,26,33,37,39,41,42,43 \
  --steps 3 --seconds 1 \
  --summary-csv build/continuity-work/height-relaxed-negative-cases.csv \
  --out-dir build/continuity-work/height-relaxed-negative-cases
```

A finer path-oriented rerun for these three mixed-angle rows is:

```sh
python3 continuity-work/scripts/height_relaxed_bridge_probe.py \
  --ranks 10,33,41 --steps 12 --seconds 1 \
  --summary-csv build/continuity-work/height-relaxed-path-fine.csv \
  --out-dir build/continuity-work/height-relaxed-path-fine
```

The companion path check samples labelled linear interpolation between
consecutive saved tightener outputs:

```sh
python3 continuity-work/scripts/probe_height_relaxed_paths.py \
  --input-dir build/continuity-work/height-relaxed-path-fine \
  --ranks 10,33,41 \
  --output build/continuity-work/height-relaxed-path-audit.csv
```

The 12-step output gives sampled path evidence for two of the three rows:

```text
rank  path status           worst sampled margin   max span
10    sampled-path-valid    1.91e-5                3.50040068725 x 4.57965283351
33    sampled-path-valid    2.69e-6                2.40355267952 x 2.67961466800
41    sampled-path-overlap -6.06e-3                3.80686295063 x 4.40989002325
```

For rank 41, a finer 48-step run still has a sampled overlap in a labelled
linear segment:

```sh
python3 continuity-work/scripts/height_relaxed_bridge_probe.py \
  --ranks 41 --steps 48 --seconds 0.25 \
  --summary-csv build/continuity-work/height-relaxed-path-rank41-fine.csv \
  --out-dir build/continuity-work/height-relaxed-path-rank41-fine

python3 continuity-work/scripts/probe_height_relaxed_paths.py \
  --input-dir build/continuity-work/height-relaxed-path-rank41-fine \
  --ranks 41 --samples 101 \
  --output build/continuity-work/height-relaxed-path-rank41-audit.csv
```

The 48-step path audit reports worst sampled margin about `-7.78e-3`, so rank
41 is not resolved by direct labelled interpolation through the saved fine
tightener outputs.

The remaining rank-41 collision is local to segment 1 -> 2, pair `(12,15)`.
The script

```sh
python3 continuity-work/scripts/construct_rank41_waypoint_path.py \
  --out-dir build/continuity-work/height-relaxed-path-rank41-waypoint

python3 continuity-work/scripts/probe_height_relaxed_paths.py \
  --input-dir build/continuity-work/height-relaxed-path-rank41-waypoint \
  --ranks 41 --samples 101 \
  --output build/continuity-work/height-relaxed-path-rank41-waypoint-audit.csv
```

inserts one waypoint into that segment.  The waypoint has sampled
`min_pair_margin = 1.8586e-4` and span
`3.78777958063 x 4.32801882402`.  The resulting full rank-41 sampled path has
49 segments and worst sampled margin about `2.70e-8`, with maximum span
`3.80686295063 x 4.40974590178`.  The main audit therefore records rank 41 as
`height-relaxed-sampled-path-bridge`, not merely as a height-relaxed existence
bridge.

The selected subsets in these mixed-angle cases are also forced by their parent
witnesses.  The command

```sh
python3 continuity-work/scripts/enumerate_subset_fits.py \
  --ranks 10,33,41 --max-combinations 6000000 \
  --output build/continuity-work/subset-fit-enumeration-mixed.csv
```

enumerates same-size subsets of the parent witness that fit the corresponding
right-hand rectangle.  It finds exactly one fitting subset in each case, and
that subset is the one already selected:

```text
rank  parent count  subset size  fitting subsets  removed parent indices
10    28            21           1                2 7 14 19 25 26 27
33    26            10           1                0 1 2 5 10 11 15 16 17 18 19 20 21 22 23 24
41    28            22           1                22 23 24 25 26 27
```

Thus, for rank 41, the original straight-line path failure was not an artifact
of having chosen a bad 22-subset from the same 28-square witness.  The inserted
waypoint resolves the sampled path failure, but the evidence remains numerical:
it is a sampled path through optimizer outputs, not a formula-level continuous
family or certificate.

## Same-Angle Row-Offset Bridges

The layered-end row-offset observation applies to a wider class of formula
witnesses.  Suppose all selected squares have the same angle \(\theta\).  In
the associated square-coordinate frame, group the centers into horizontal rows
\[
  (u,v)=(u_{ij},v_i),
\]
with adjacent \(v_i\) separated by at least \(1\), and with the \(u_{ij}\) in
each row separated by at least \(1\).  Then each row may be translated by an
independent offset \(\alpha_i\):
\[
  (u,v)=(u_{ij}+\alpha_i,v_i).
\]
Within a row, horizontal square-coordinate gaps remain at least \(1\).  Between
different rows, the vertical square-coordinate gap is already at least \(1\).
Thus this row sliding preserves interior disjointness for every choice of the
offsets.

For a fixed enclosing width and a fixed angle, optimizing the row offsets and
the enclosing height is again a linear program.  The audit now detects this
pattern directly from formula witnesses and samples/refines the common angle.
This turns six former height-relaxed numerical bridges into structured full
bridges:

```text
rank  source
2     lattice_average:D=2,w=(1,1)
3     layered_45_rows:1-3-5-7-6-4-2
11    lattice_average:D=2,w=(1,1)
18    lattice_average:D=2,w=(1,1)
24    layered_45_rows:1-3-5-6-4-2
25    lattice_average:D=2,w=(1,1)
```

It also subsumes the earlier rigid-rotation successes for the two
`lattice_exact` rows.  It does not remove the endpoint misses for the
diagonal-chain and thin sheared-grid partial bridges: their left endpoints
remain above the left empirical threshold for this family.

## Boundary-Stack Target Probe

The first follow-up pass found and fixed a geometry issue in the virtual
formula tooling: swapping rectangle axes is the reflection
\((x,y)\mapsto(y,x)\), so square angles must transform as
\(\theta\mapsto\pi/2-\theta\).  Using \(\theta+\pi/2\) made swapped residual
layered-end witnesses slightly overlapping.  After correcting this, the six
materialized boundary-stack witnesses are accepted by the Rust tightener, but
the selected boundary-stack witnesses themselves remain locally width-locked.

The probe command is:

```sh
python3 continuity-work/scripts/probe_plausible_unsqueezable_candidates.py \
  --seconds 20 --seed 20260609
```

The same result was obtained with seeds `20260608`, `20260609`, and
`20260610`: every candidate returned `not-squeezed`, with output width equal
to the starting integer width.

Additional diagnostics on the six corrected witnesses:

```text
k   a     T     potential-cycle status   vertical stretch      affine
26  4.00  4.72  horizontal-lock-span     non-rising-contact    too-many-affine-axis-choices
21  4.00  3.72  horizontal-lock-span     non-rising-contact    too-many-affine-axis-choices
26  5.00  3.84  horizontal-lock-span     non-rising-contact    too-many-affine-axis-choices
31  5.00  4.80  horizontal-lock-span     non-rising-contact    too-many-affine-axis-choices
17  3.00  3.88  horizontal-lock-span     non-rising-contact    too-many-affine-axis-choices
32  5.00  4.84  horizontal-lock-span     non-rising-contact    too-many-affine-axis-choices
```

This is still not a proof that no squeezed placement exists.  It says only
that the specific boundary-stack witnesses are locally locked by their
axis-aligned boundary rows, and that short width-tightener runs from those
witnesses did not escape to a different squeezed configuration.  The next
useful step is either a targeted search initialized away from the boundary
stack, or a structural upper-bound argument for the left-neighbour rectangles.

An initial away-from-stack search tried the immediate left-neighbour
rectangles:

```text
k   search rectangle   result after 20s / 256 trials
26  3.99 x 4.72        no valid packing; best overlap 0.062528376769
21  3.99 x 3.72        no valid packing; best overlap 0.045282782892
26  4.99 x 3.84        no valid packing; best overlap 0.070382190689
31  4.99 x 4.80        no valid packing; best overlap 0.072591284688
17  2.99 x 3.88        no valid packing; best overlap 0.037556904594
32  4.99 x 4.84        no valid packing; best overlap 0.090819285448
```

These runs used `target/release/packing-search --require-valid` and wrote
derived candidates under `build/continuity-work/search-left-neighbor-rank*.json`.
They did not find a squeeze, but the near misses are not certificates.  At this
stage all six candidates remained open.

## Layered-End Row-Offset Bridges

The remaining repeated negative cases were all `layered_ends` sources.  The
rigid-rotation test was too narrow for these: it froze the row offsets used by
one rational formula witness.

The formula construction has a useful simplification.  Write the common square
angle as \(\theta\), with \(\cos\theta=p/\sqrt D\) and
\(\sin\theta=q/\sqrt D\).  In the square-coordinate frame
\[
  u=x\cos\theta+y\sin\theta,\qquad
  v=-x\sin\theta+y\cos\theta,
\]
the centers in a layered-end witness lie in horizontal rows
\[
  (u,v)=(j+\alpha_i,i),
\]
where row \(i\) has a fixed length but the offsets \(\alpha_i\) may vary.
For any choice of offsets, centers in the same row remain separated by one
unit in the \(u\)-coordinate, and centers in adjacent rows remain separated by
one unit in the \(v\)-coordinate.  Thus non-overlap is preserved while the rows
slide independently.

For a fixed width \(a\) and angle \(\theta\), minimizing the enclosing height
over the offsets \(\alpha_i\) is a small linear program.  The audit samples
\(\theta\), refines it with one-dimensional minimization, and applies this LP
at each sampled width in the jump interval.

This resolves all six formerly negative layered-end rows:

```text
rank  status                 source
23    continuous bridge      layered_ends:m=6,e0=5,e1=6,rows=3,D=2218,w=(47,3)
26    continuous bridge      layered_ends:m=6,e0=5,e1=6,rows=5,D=965,w=(31,2)
37    continuous bridge      layered_ends:m=5,e0=4,e1=5,rows=3,D=197,w=(14,1)
39    continuous bridge      layered_ends:m=5,e0=4,e1=5,rows=4,D=16210,w=(127,9)
42    partial-open bridge    layered_ends:m=6,e0=5,e1=6,rows=4,D=3985,w=(63,4)
43    continuous bridge      layered_ends:m=5,e0=4,e1=5,rows=5,D=197,w=(14,1)
```

Rank 42 is a genuine endpoint bookkeeping miss for this family: the optimized
height at \(a=4.98\) is about \(3.36946\), while the left empirical threshold
is \(3.36\).  The same continuous family crosses below the left threshold by
the next sampled width, \(a=4.981\), and reaches the right endpoint threshold.

After adding this row-offset test, the sampled height-relaxed paths, and the
coupled residual boundary-stack path for rank 1, then later recording sampled
waypoint paths for ranks 6 and 16, the audit has 39 of 44 jumps resolved by
sampled configuration-family evidence.  The remaining cases are 2 partial
open-interval bridges with no configuration path yet (`36,42`), 2
boundary-stack endpoint fits whose known charts still have path gaps (`4,5`),
and 1 local boundary-stack squeeze with no tested endpoint fit (`19`).  This
is evidence against most visible atlas jumps being true discontinuities, but it
is not yet a uniform theorem that every jump is bridged by a single exact
formula family on the closed adjacent grid interval.

## Tilted-Boundary Resolution

The six boundary-stack candidates are in fact squeezable.  The successful
construction is a one-parameter perturbation of the boundary rows rather than a
new global search witness.

For a candidate of integer width \(W\) with \(r\) stacked boundary rows, replace
the bottom \(r(W+1)\) axis-aligned centers
\[
  (i,j),\qquad 0\leq i\leq W,\quad 0\leq j<r,
\]
by the tilted grid
\[
  p_{i,j}=i(\cos\theta,\sin\theta)+j(0,\sec\theta),
  \qquad 0\leq i\leq W,\quad 0\leq j<r,
\]
using common square axes
\[
  u=(\cos\theta,\sin\theta),
  \qquad
  v=(-\sin\theta,\cos\theta).
\]
Same-row neighbors differ by \(u\), and same-column neighbors in adjacent rows
have \(v\)-projection exactly \(1\), so the tilted boundary stack remains
interior-disjoint.  Its width is \(W\cos\theta<W\) for every
\(\theta>0\).  Keep the recursive residual packing unchanged and top-align it
inside the original cell.  For sufficiently small \(\theta\), continuity
preserves all boundary/residual separations.

The script

```sh
python3 continuity-work/scripts/construct_boundary_stack_squeezes.py \
  --write-witnesses
```

uses \(\theta=10^{-4}\), writes derived witnesses under
`build/continuity-work/boundary-stack-squeezes/`, and checks all pairwise
separating margins numerically.  The resulting widths are:

```text
k   original cell   squeezed width       width decrease
26  4.00 x 4.72     3.99999998           0.00000002
21  4.00 x 3.72     3.99999998           0.00000002
26  5.00 x 3.84     4.999999975          0.000000025
31  5.00 x 4.80     4.999999975          0.000000025
17  3.00 x 3.88     2.999999985          0.000000015
32  5.00 x 4.84     4.999999975          0.000000025
```

The minimum reported margins are at exact tangencies, up to floating-point
roundoff around \(10^{-16}\).  Thus the six empirical jump candidates are not
discontinuity witnesses: each admits an explicit placement with the same
height and strictly smaller width.  The batch classifier now records these as
`squeezable-tilted-boundary`, while keeping `squeezable-fast` for cells
resolved by strict slack, committed left fits, or the first-order LP diagnostic.

## Optimized Tilted-Boundary Endpoints

The next experiment was to push the one-parameter tilted-boundary family as far
as it numerically goes.  Running

```sh
python3 continuity-work/scripts/construct_boundary_stack_squeezes.py \
  --optimize --write-witnesses \
  --out-dir build/continuity-work/boundary-stack-optimized-squeezes
```

expands and bisects the tilt angle until the first pairwise separating margin
falls to the `1e-9` tolerance.  This gives the following limiting rectangles:

```text
k   original cell   optimized width      width decrease       theta
26  4.00 x 4.72     3.99998942999069     0.00001057000931     0.00229891430478
21  4.00 x 3.72     3.99998942398782     0.00001057601218     0.00229956700668
26  5.00 x 3.84     4.99995957896069     0.00004042103931     0.00402099956601
31  5.00 x 4.80     4.99999914465568     0.00000085534432     0.000584925411424
17  3.00 x 3.88     2.99999748638951     0.00000251361049     0.00129450398368
32  5.00 x 4.84     4.99995961070298     0.00004038929702     0.00401942042568
```

These endpoints do not yet look like good nonsqueezable-rectangle candidates.
With `contact_tolerance=1e-6`, the rotating LP all-active sufficient test
still reports `rotating-all-active-squeezable` for all six optimized witnesses.
With the all-active shortcut disabled, the rotating and potential-cycle tests
hit their axis-choice caps.  The fixed-orientation diagnostics are mixed:

```text
k   optimized rectangle       vertical / affine status
26  3.99998942999069 x 4.72   non-rising-contact / too-many-affine-axis-choices
21  3.99998942398782 x 3.72   non-rising-contact / too-many-affine-axis-choices
26  4.99995957896069 x 3.84   non-rising-contact / too-many-affine-axis-choices
31  4.99999914465568 x 4.80   vertical-stretch-squeezable / affine-vertical-stretch-squeezable
17  2.99999748638951 x 3.88   vertical-stretch-squeezable / affine-vertical-stretch-squeezable
32  4.99995961070298 x 4.84   non-rising-contact / too-many-affine-axis-choices
```

Two of the six are therefore still positively classified as squeezable by a
simple fixed-orientation diagnostic.  For the remaining four, two 20-second
`tighten-packing --objective width` runs from the optimized witnesses did not
decrease the width further, but this is only negative numerical evidence.  The
current conclusion is that optimizing the tilted-boundary family gives sharper
non-grid test rectangles, but it does not yet produce a rectangle for which
we have evidence strong enough to say that no same-count squeeze exists.
