# Square Facts

Mathematics and formal proofs for square-packing questions.

See `TODO.md` for current follow-up tasks and verification commands.

## Current contents

- `doc/square_packing_book.tex` is the main exposition.  It is split into
  chapter files under `doc/chapters/` and includes the basic framework,
  center-bound theorem, construction families, exact small-value chapters for
  \(\Nmax=2,3,4\), the computational atlas, and a literature review.  The
  three-center obstructions and thin-strip arguments are included inside the
  \(\Nmax=2\) and \(\Nmax=3\) chapters rather than as a standalone chapter.
- `SquareFacts/Basic.lean` contains the checked Lean formalization of the
  finite score bookkeeping lemma used by the note, plus the integer grid
  cardinality for the sharpness construction.
- `SquareFacts/OneSquareScore.lean` contains the checked algebraic core of the
  one-square score lemma: the first-quadrant rotated-square score certificate
  and the clipping inequalities used in its proof.
- `SquareFacts/RegionBetween.lean` contains the checked measure-theoretic bridge
  for the one-square lemma, using mathlib's `regionBetween` API to identify
  the explicit clipping and cap formulas with actual Lebesgue area plus
  boundary slice length.
- `SquareFacts/QuadrantGeometry.lean` proves that those explicit measured
  clipping regions lie inside the normalized first-quadrant rotated square in
  the corresponding cases.
- `SquareFacts/QuadrantScore.lean` defines the actual local first-quadrant
  score and proves the normalized quadrant lower bound, including the bridge
  from the explicit measured clipping and cap formulas into that score.
- `SquareFacts/RectangleScore.lean` contains the checked measure-theoretic
  bookkeeping for the rectangle score: pairwise-disjoint measurable sets whose
  individual scores are at least `1` have cardinality at most
  `(a + 1) * (b + 1)`.
- `SquareFacts/RotatedSquare.lean` defines the open interior of an arbitrarily
  rotated unit square, proves the centered score decomposition into four
  quadrant contributions, and handles the reflection/orientation normalization
  needed for arbitrary unit direction vectors.
- `SquareFacts/CenterBound.lean` contains the checked final assembly theorem
  for finite families of rotated-square interiors.
- `SquareFacts/ElementaryObstructions.lean` contains checked elementary
  geometric estimates used by the first three-center obstruction chapter,
  including the squared center-distance lemma, the rectangle diagonal
  squared-distance bound, the determinant-area bound for triangles in
  rectangles, the coordinate non-obtuse criterion, and the checked reduction of
  the `1 x s`, area-diameter, and diagonal-sensitive obstructions to the
  quoted center-area lemma and a checked reduction of that lemma to its compact
  all-distances-`< sqrt 2` branch, plus a checked counterexample showing that
  the adjacent-side coordinate gap is not forced directly by rotated
  disjointness.  It also contains checked scalar inequalities used
  by the short-offset and offset square chord lemmas, the ordered-rectangle
  offset chord contradiction, and coordinate span and scalar ingredients for the
  wide-strip obtuse-triple obstruction.
- `SquareFacts/ElementaryObstructions/Scalar.lean` contains small reusable
  scalar endpoint lemmas split out of the elementary-obstruction development.
  It currently packages the weighted northwest corner endpoint used to localize
  the remaining center-area adjacent-contact branch.
- `three_unit_squares_rectangle.tex` is a recovered standalone proof sketch for
  the three-square thin-rectangle result.  It is now marked as a sketch rather
  than as a proof: the formalisation audit has exposed the same unresolved
  center-area compact-branch gaps recorded in the book chapter.
- `SquareFacts/LatticeConstructions.lean` contains checked lower-bound
  constructions from the lattice-construction chapter, starting with the
  diagonal chain, side-midpoint three-center seed, alternating 45-degree chain,
  alternating-axis zigzag certificate, layered square-axis row certificate,
  rectangular sheared grid, four- and six-square sheared-grid corollaries,
  full two-column odd-chain family, and the five-square corner-centre
  construction.
- `SquareFacts/Sharpness.lean` contains the checked integer-grid sharpness
  construction: the centers lie in the rectangle, the open interiors of the
  axis-parallel unit squares are pairwise disjoint, and the cardinality is
  `(a + 1) * (b + 1)`.

## Verification

The repository has a small `make`-based build system:

```bash
make pdf    # writes build/square_packing_book.pdf
make figures  # regenerates book heatmaps and witness-gallery inputs
make literature-sources  # downloads cached literature PDFs/pages under build/
make lean   # checks the Lean proofs
make rust   # builds the Rust search tools
make python-env  # creates .venv from pyproject.toml/uv.lock with uv
make all    # checks Lean and builds the PDF and Rust tools
make check  # also scans Lean files for sorry/admit/axiom placeholders
make configure-atlas-merge-driver  # configure Git's atlas CSV merge driver
make atlas  # pure consistency propagation for atlas/bounds.csv and atlas/s_bounds.csv
make s-area-floor-targets  # report S_max cells where the area floor is still open
make atlas-sources  # import committed certificates/witnesses, then propagate
make atlas-rotated-witnesses  # import rotated projection boxes from N witnesses, then propagate
make atlas-n-boundary  # import one-sided boundary-row N lower bounds, then propagate
make atlas-n-boundary-stack  # import stacked boundary-row N lower bounds, then propagate
make atlas-n-separated  # import sqrt(2)-separated N sum lower bounds, then propagate
make atlas-n-layered-rows  # import rational-offset layered-row N lower bounds, then propagate
make atlas-n-axis-zigzag  # import alternating-axis zigzag N lower bounds, then propagate
make atlas-direct  # one-off cheap direct theorem/formula bounds, then propagate
make atlas-enrich  # one-off expensive direct bound families, then propagate
make sat-impossible  # targeted SAT abstraction for one hard upper-bound cell
make minizinc-impossible  # experimental MiniZinc center-cell abstraction
make scip-center-opt  # optimize occupied center cells with PySCIPOpt
make cbc-center-opt  # optimize occupied center cells with in-process CBC
make check-cell-packing  # interval-check a saved SAT cell model with rotations
make packing-search  # searches for an explicit construction candidate
make tighten-packing  # shrinks the saved candidate's center rectangle
make certify-packing  # interval-certifies the default saved candidate
make random-search-campaign  # repeatedly samples high-gap atlas cells
make witness  # search, tighten, certify, and merge the default candidate
```

The PDF build first regenerates the atlas heatmaps, exact small-value atlas
maps, and witness-gallery inputs from `atlas/bounds.csv`, `atlas/s_bounds.csv`,
and `witnesses/`, then uses `latexmk` when it is available and otherwise falls
back to rerunning `pdflatex` until references settle.  The generated files live
under `build/`, which is ignored by git.

The atlas target rewrites the persistent `0.01`-grid files for both center
packings (`atlas/bounds.csv`, for `N_max`) and contained packings
(`atlas/s_bounds.csv`, for `S_max`) only after closing the already persisted
rows under consistency.  This is a hard boundary: the normal `make atlas` path
must remain pure consistency propagation within and between `N_max` and
`S_max`.  It must not import new certificates or witnesses, recompute direct
formula bounds, run SAT/search/certification tools, scan literature inputs, or
perform expensive bound-family calculations.  The test is semantic rather than
performance-based: even a cheap operation that discovers, imports, or
recomputes a bound belongs outside `make atlas`.  During `make atlas`, bounds
may change only because the already persisted CSV rows force stronger values by
the documented closure rules: symmetry, monotonicity,
subadditivity/superadditivity, and the `N_max`/`S_max` comparison rules.
Python dependencies are managed by `uv` through `pyproject.toml` and `uv.lock`.
Run `make python-env` once after checkout or dependency changes; `make atlas`
then uses `.venv/bin/python` for repeatable local runs.
The experimental `make minizinc-impossible` target also requires a `minizinc`
CLI on `PATH`; it is not installed by `uv`.
The experimental `make scip-center-opt` and `make cbc-center-opt` targets use
PySCIPOpt and Python-MIP/CBC from the Python environment managed by `uv`.

Run `make configure-atlas-merge-driver` once per checkout to install the local
Git merge driver declared in `.gitattributes` for `atlas/bounds.csv` and
`atlas/s_bounds.csv`.  The driver runs `scripts/merge_atlas_csv.py`, which
merges atlas rows by keeping the strongest lower and upper bounds already
present in the three merge inputs and preserving source strings that support
those chosen values.  It does not recompute bounds or run atlas propagation.

When new certificates, witnesses, or imported literature thresholds are added,
use `make atlas-sources` to merge those source bounds into the persistent CSVs
and then propagate.  When a new theorem/formula lower bound is added to the
bound-source code, use `make atlas-lowers`; `make atlas-direct` recomputes both
cheap direct lower and upper bounds.  These targets run
`scripts/update_atlas_bounds.py`, which delegates explicit bound calculations to
`scripts/atlas_bound_sources.py`, and then call the pure `make atlas` closure.
If a new atlas-related operation is not consistency propagation, add it to one
of these opt-in paths or to another explicitly named one-off command, not to
`make atlas` or `scripts/bounds_atlas.py`.

There are also named opt-in importers for specialized `N_max` constructions:
`make atlas-n-axis-zigzag` uses Pythagorean alternating-axis zigzags, while
`make atlas-n-quadratic-axis-zigzag` extends the same construction to
non-Pythagorean integer directions and checks candidates exactly in
quadratic fields before writing any CSV row.

The opt-in `make atlas-enrich` target reruns the older direct bound families,
including finite sum-of-two-squares lattice lower-bound scans and cover upper
bounds.  It uses `D <= 500` by default; configure `D_MAX` for average coset
bounds and `EXACT_D_MAX` for exact sampled-coset counts if you want to override
that, for example:

```bash
make atlas-enrich D_MAX=2500 EXACT_D_MAX=2500
```

The exploratory construction search is a Rust binary.  Override
`SEARCH_ARGS` to choose the rectangle, target number of squares, and output
path:

```bash
make packing-search SEARCH_ARGS="--a 3.95 --b 4.86 --n 22 --seconds 30 --out build/search/3.95x4.86-n22.json"
```

Pass `--contained` when searching for `S_max` witnesses.  In this mode the
search includes containment margins in its objective and reports a candidate as
valid only when the squares are both pairwise interior-disjoint and wholly
inside the requested rectangle.

The search can also start from the numerical centers saved in a SAT survivor:

```bash
make packing-search SEARCH_ARGS="--a 1.99 --b 1.20 --n 6 --seconds 30 --sat-seed sat/survivors/1p99x1p20-n6-grid0p05.json --out build/search/1.99x1.20-n6-from-sat.json"
```

Search witnesses that matter should be written under `witnesses/candidates/`
and committed.  Certified witnesses live under `witnesses/certificates/`; the
certifier uses interval arithmetic to prove the saved centers are in the target
rectangle and the corresponding unit-square interiors are pairwise disjoint.
For contained-packing witnesses, use the same certifier with `--contained`:
these candidates live under `s_witnesses/candidates/`, their certificates live
under `s_witnesses/certificates/`, and `make atlas-sources` imports them as
lower bounds for `S_max` before running consistency propagation.  The contained
check additionally proves that each whole rotated unit square lies inside the
claimed rectangle.  The
`certify-contained-packing` make target is a convenience wrapper around this
mode.
The `tighten-packing` target runs a post-search optimizer that keeps a valid
placement but tries to shrink its enclosing rectangle before certification.
By default this means the rectangle enclosing the centers.  Pass
`--contained` to tighten the rectangle enclosing the whole rotated squares
instead, for `S_max` witnesses.  The `--objective width`, `--objective height`,
and `--objective max-side` options bias the optimizer toward one-sided or
balanced improvements; `--max-a` and `--max-b` allow a one-sided run to trade
growth in the other side against the chosen objective.
The `random-search-campaign` target repeatedly samples Pareto-maximal high-gap
atlas entries, tries to find a `lower + 1` witness in the time budget, certifies
raw and tightened placements separately when possible, and appends a progress
CSV under `witnesses/campaigns/`.

For contained-packing upper bounds from unavoidable point sets, use
`make certify-unavoidable` or run the `certify-unavoidable` Rust binary
directly.  Inputs live under `s_witnesses/unavoidable_inputs/`; checked
certificates live under `s_witnesses/unavoidable/` and are imported by
`make atlas-sources`.  Passing `--failure-out path` to the Rust binary records
the first unresolved interval box when the check exhausts its node or depth
budget; this is useful for CEGAR-style proof mining, but it is not a
counterexample certificate.
The `greedy-unavoidable` target runs a randomized workbench for finding
candidate unavoidable point sets.  Its outputs go under
`build/greedy_unavoidable/`; treat them as proof-mining candidates until they
are separately checked by `certify-unavoidable`.
The workbench has two search families.  The `center`, `random`, and `cover`
modes build a set by repeatedly sampling an uncovered square and adding a point
to it.  The `delete` mode starts with a dense random set, optionally augmented
by a small deterministic anchor grid, and greedily deletes points while a fixed
large sample of contained unit squares is still hit.
The `cegar-unavoidable` target runs a more structured workbench.  It samples a
finite family of contained unit squares, generates candidate points from
centers, vertices, random interior points, and pairwise edge intersections,
solves the resulting hitting-set problem with PySAT, then validates by fresh
sampling and optionally by `certify-unavoidable`.

The `sat-impossible` target runs a deliberately targeted SAT abstraction for
one rectangle and one target cardinality.  It is meant as an impossibility
workbench for selected hard cells, not as part of the routine atlas update.  It
partitions the center rectangle into a grid, uses one Boolean variable per
cell, forces exactly `N` occupied cells, adds all pairwise cell incompatibility
clauses whose farthest possible center distance is still less than `1`, and
then lazily adds cuts from atlas upper bounds on bounding boxes of selected
cells.  It also lazily cuts selected triples using two geometric obstructions:
the three-square center-area obstruction, and a distance-squeeze check that
derives necessary coordinate bounds from two distance requirements and cuts the
triple when those bounds are incompatible.  When a model survives those cheaper
cuts, the ordered-chain pass looks for vertically ordered chains whose
necessary center-to-center rises already exceed the available height.  It can
also add many horizontally shifted chain clauses in one batch, which is useful
for thin-strip models that otherwise move from one near-identical chain to the
next.  The tool can also run an exact interval branch-and-bound check over the
selected cells and cut the whole model if the center-distance constraints are
inconsistent.  For surviving `sat` models, it runs a numerical
center-feasibility search as a diagnostic; this is not used as a proof, but it
helps distinguish genuinely center-feasible abstractions from likely spurious
cell choices.  Long runs, including blocking orientation-checker subprocesses,
report progress to stderr every 15 seconds by default; pass
`--progress-interval 0` to silence this or another positive number to change
the cadence.
Pass `--rotated-box-cuts` to also query atlas upper bounds for conservative
rotated bounding rectangles around selected cell subsets.  The candidate
orientations are primitive integer directions with bounded components, and
the projected side lengths are rounded upward before the atlas lookup.  This
is a center-only lazy cut: it can rule out a selected cell pattern using a
better-fitting rotated rectangle, but it does not run during atlas
propagation.  To sample current gaps and compare these cuts against the
axis-aligned-only version, run:

```bash
make sat-rotated-box-probe SAT_ROTATED_PROBE_ARGS="--trials 8 --grid 0.05 --max-iterations 100 --timeout-seconds 30"
```

The probe writes paired JSON results under `build/sat/rotated-box-probe/`; it
does not create atlas inputs or certificates.

The `scip-center-opt` target is an optimization version of the same center-cell
abstraction.  Instead of choosing a target `N`, it creates one binary variable
per grid cell and maximizes the number of occupied cells.  It adds the pairwise
center-distance incompatibilities up front, and by default adds the Pareto
frontier of contiguous grid-cell rectangle cardinality cuts whose upper bounds
are already in the atlas.  A rectangle cut is omitted only when a strict
containing rectangle has the same or a stronger upper bound, so the containing
cut implies it.  The full target rectangle's current atlas row is ignored by
default to avoid circular rediscovery.  Remaining geometric checks run in the
same CEGAR style as the SAT workbench, adding linear cuts for newly found
obstructions and resolving the optimization model.  Override the default
instance with:

```bash
make scip-center-opt SCIP_CENTER_ARGS="--a 1.96 --b 2.00 --grid 0.20 --max-iterations 20 --scip-time-limit 10 --out build/scip/1p96x2p00-grid0p20.json"
```

The `cbc-center-opt` target uses the same script with `--solver cbc`, backed by
Python-MIP's in-process CBC bindings.  Its default instance starts with only
the pairwise center-distance constraints, disables initial atlas rectangle and
axis cuts, disables CBC preprocessing for stability, and prints per-iteration
CEGAR progress:

```bash
make cbc-center-opt CBC_CENTER_ARGS="--solver cbc --a 4.99 --b 4.94 --grid 0.25 --no-axis-cardinality-cuts --no-rectangle-cardinality-cuts --atlas-cut-max-subset-size 3 --progress --out build/cbc/4p99x4p94-grid0p25.json"
```

Pass `--cbc-preprocess` to request CBC's normal preprocessing path.  This can
give stronger dual bounds on some models, but the Python-MIP/cbcbox binding has
segfaulted there on dense strip instances, so the default is the more stable
CEGAR-search mode.

The JSON result records both the incumbent and dual bound.  An `optimal` result
is a proof relative to the trusted atlas bounds, the selected MILP solver, and the center-cell
abstraction; non-optimal dual bounds are useful diagnostics for proof mining
but are not imported into the atlas by any routine target.  Fine grids can
generate many candidate rectangles, so use `--max-rectangle-regions` or
`--no-rectangle-cardinality-cuts` when exploring larger instances; pass
`--rectangle-cut-mode all` only when comparing against the unreduced rectangle
set.  To keep only the three-center obstruction rectangles, pass
`--rectangle-upper-equals 2`; this filters the initial rectangle cuts to atlas
rows with `N_max <= 2` before applying the frontier reduction.

For thin-strip cases where centers are feasible but the actual square
orientations appear impossible, add `--orientation-cell-cuts`.  This calls the
Rust `check-cell-packing` interval checker on surviving SAT cell models.  The
checker branches over the center coordinates inside the selected cells and over
the square rotation angles, cutting a cell model only when interval arithmetic
proves that no assignment of rotated unit squares can realize it.  This option
is substantially slower and should only be used for targeted certificate
generation.  The checker and SAT workbench both expose a position-branch weight
for proof-mining these cases; smaller values prioritize angle refinement, while
larger values prioritize splitting center-coordinate intervals.  The checker
also uses a vertical line-intersection pruning pass: when all selected center
boxes lie in a strip of width at most `1`, any actual packing gives disjoint
vertical chord intervals on the middle line, and interval bounds on those
chords can rule out a whole angle/position box.
For contained-packing proof mining, run the same SAT workbench on the shrunken
center rectangle and pass `--orientation-container A,B
--orientation-container-offset 0.5,0.5` together with
`--orientation-cell-cuts`; this makes the orientation checker also enforce that
the realized unit squares fit inside the original `A x B` rectangle.
The `make s-area-floor-targets` report includes the corresponding shrunken
center rectangle columns and `sat_target_n` for each open `S_max` area-floor
cell.
When `--save-classified` is used with `--orientation-container`, non-circular
`unsat` results are saved under `s_witnesses/sat_certificates/` and imported as
`S_max` upper bounds by `make atlas-sources`; center-only `N_max` certificates
remain under `sat/certificates/`.
There is also a targeted three-square diagnostic for the proposed two-corner
reduction:

```bash
make corner-three-search CORNER_THREE_ARGS="--a 0.22 --b 1.98 --max-nodes 250000 --max-depth 65"
```

This exhaustively checks the cases where one center is fixed at `(0,0)` and a
second center is fixed at one of the other rectangle corners, while the third
center and all three rotations vary.  An infeasible result is currently only a
diagnostic for the proposed reduction; it is not imported into the atlas.
For four-square strip upper bounds, the `certify-four-strip` binary proves
`N_max(w,h) <= 3` by ordering centers by height, enumerating separating axes
for consecutive pairs, reducing the x-coordinate minimization to side vertices,
and interval-checking the orientation variables.  The current direct atlas
source records certified rows from `0.24 x 2.99` through `0.52 x 2.67` as
`four_strip_interval:*` bounds.  The binary also has an experimental `--count`
option for larger ordered chains, but those larger-count checks are not yet an
atlas source.  Use `--progress-every` for long larger-count runs, and use
`--only-vertex` plus `--only-branches` to isolate a hard case reported in the
JSON summary.

```bash
cargo build --release --bin certify-four-strip
target/release/certify-four-strip --width 0.24 --height 2.99 --max-nodes-per-case 1000000 --max-depth 90
```

Pass `--orientation-cell-translate-cuts` to the SAT workbench to cut every
uniform grid translation of an orientation-infeasible selected-cell pattern.
Pass `--orientation-row-sweep-cuts` to try a narrower family cut: after an
exact orientation-cell infeasibility, it broadens one selected cell to the
whole horizontal grid row while keeping the other selected cells fixed, then
adds a cardinality cut if that row-sweep family is interval-certified
infeasible.  Use `--orientation-family-position-branch-weight` to tune the
broadened family checks separately from exact cell checks, and
`--orientation-row-sweep-max-cuts-per-model` to allow more than one row-family
cut from the same exact survivor.  Add
`--orientation-row-sweep-edge-pair-cuts` to try the paired top/bottom edge-row
family before the single-row sweep families.
Pass `--orientation-box-cuts` to try a broader follow-up check that widens
non-edge cells across their row and adds a cardinality cut when that whole
row/edge box family is interval-certified infeasible.
The cheaper `--corner-sat-cuts` option adds a finite privileged-corner SAT
check before the interval orientation checker.  For each selected center cell it
chooses exactly one grid cell for a distinguished square corner, adds pairwise
corner-placement incompatibility clauses when interval projection bounds prove
the corresponding two squares must overlap, and cuts the outer SAT model if the
corner SAT is UNSAT.  A SAT corner assignment is not a packing certificate, but
it is recorded with a corner-seeded local-search attempt for later inspection.
Use `--corner-center-subdivisions k` to refine each selected center cell into a
`k x k` grid inside this inner SAT layer, so each inner variable represents a
joint center-subcell and corner-cell choice.  This can make the corner
abstraction much sharper, but the pairwise option checks grow quickly.
Override `SAT_ARGS` to choose the instance:

```bash
make sat-impossible SAT_ARGS="--a 1.96 --b 2.00 --n 7 --grid 0.05 --cut-mode box --out build/sat/1p96x2p00-n7.json"
```

A reported `unsat` result is an obstruction relative to the trusted atlas
bounds and the SAT solver result; this first tool does not emit an independent
proof log.  To make an upper bound persistent, write the `unsat` JSON output to
`sat/certificates/` and commit it.  The atlas updater reads those committed SAT
certificates as trusted upper-bound inputs; it does not run SAT itself.  A
reported `sat` result writes the surviving occupied cells, which should be
treated as a concrete geometric follow-up question rather than a packing
witness.  Add `--save-classified` to save non-circular `unsat` runs directly
under `sat/certificates/` and surviving `sat` placements under
`sat/survivors/`:

```bash
make sat-impossible SAT_ARGS="--a 1.96 --b 2.00 --n 7 --grid 0.05 --cut-mode box --out build/sat/1p96x2p00-n7.json --save-classified"
```

```bash
~/.elan/bin/lake build
```

There should be no `sorry`, `admit`, or `axiom` placeholders:

```bash
rg -n "sorry|admit|axiom" SquareFacts
```

## Formalization status

The center-bound theorem from Chapter 3 of `doc/square_packing_book.tex`
(`doc/chapters/center_bound.tex`) is fully formalized.  The main checked
endpoint is:

```lean
SquareFacts.CenterBound.card_le_of_rotated_unit_square_centers
```

It proves that a finite family of pairwise-disjoint open interiors of
arbitrarily rotated unit squares, with centers in `RectangleScore.rectangle a b`
and unit direction vectors `c ^ 2 + s ^ 2 = 1`, has cardinality at most
`(a + 1) * (b + 1)`.

The per-square score lower bound is discharged in Lean through
`SquareFacts.RotatedSquare.centeredRectangleScoreMeasure_real_openUnitSquare_ge_one`.
The normalized first-quadrant theorem
`SquareFacts.QuadrantScore.quadrantScore_ge_quarter`, the four-quadrant centered
score decomposition, orientation normalization, finite summation bookkeeping,
rectangle measure bookkeeping, and integer-grid sharpness construction are all
checked.

The elementary estimates from `doc/chapters/nmax_two_obstructions.tex` are now
partly checked in coordinate form:

```lean
SquareFacts.RotatedSquare.mem_openUnitSquare_of_sqDistance_lt_quarter
SquareFacts.RotatedSquare.centerLine_mem_openUnitSquare
SquareFacts.ElementaryObstructions.center_sq_distance_ge_one_of_disjoint_openUnitSquare
SquareFacts.ElementaryObstructions.sqDistance_le_rectangle_diagonal
SquareFacts.ElementaryObstructions.endpointDistance_le_rectangle_diagonal
SquareFacts.ElementaryObstructions.sqDistance_nonneg
SquareFacts.ElementaryObstructions.dotAt_leftEndpoint_eq_sqDistance_sub_middleDot
SquareFacts.ElementaryObstructions.dotAt_rightEndpoint_eq_sqDistance_sub_middleDot
SquareFacts.ElementaryObstructions.endpoint_dots_nonneg_of_middleDot_nonpos
SquareFacts.ElementaryObstructions.triangleArea_le_rectangle
SquareFacts.ElementaryObstructions.twiceTriangleArea_eq_two_mul_triangleArea
SquareFacts.ElementaryObstructions.triangleArea_ge_half_of_nonobtuse_sqDistance_ge_one_of_sqDistance_ge_two
SquareFacts.ElementaryObstructions.centerArea_metricBranch_of_sqDistance_ge_two
SquareFacts.ElementaryObstructions.CenterAreaCompactBranch
SquareFacts.ElementaryObstructions.centerAreaLemma_of_compactBranch
SquareFacts.ElementaryObstructions.centerAreaCompactBranch_of_centerAreaLemma
SquareFacts.ElementaryObstructions.AxisAlignedCentralCompactBranch
SquareFacts.ElementaryObstructions.UpperRightCentralCrossingCompactBranch
SquareFacts.ElementaryObstructions.UpperRightCentralCrossingRemainingBranch
SquareFacts.ElementaryObstructions.UpperRightCentralCrossingRightAboveSideBranch
SquareFacts.ElementaryObstructions.UpperRightCentralCrossingRightSideHighBranch
SquareFacts.ElementaryObstructions.UpperRightCentralCrossingAboveSideBranch
SquareFacts.ElementaryObstructions.UpperRightDoubleCentralCrossingBranch
SquareFacts.ElementaryObstructions.UpperRightDoubleCentralCrossingNonSouthwestBranch
SquareFacts.ElementaryObstructions.center_firstCoord_ge_one_of_disjoint_origin_right_of_abs_second_lt_half
SquareFacts.ElementaryObstructions.upperRightCentralCrossing_center_constraints
SquareFacts.ElementaryObstructions.upperRightCentralCrossing_unitSeparator_northeast
SquareFacts.ElementaryObstructions.exists_northeast_unitSeparator_of_upperRightCentralCrossing
SquareFacts.ElementaryObstructions.originCentralCrossing_unitSeparator_northeast_of_nonneg
SquareFacts.ElementaryObstructions.exists_northeast_unitSeparator_of_originCentralCrossing_nonneg
SquareFacts.ElementaryObstructions.originCentralCrossing_unitSeparator_northwest_of_nonpos_nonneg
SquareFacts.ElementaryObstructions.exists_northwest_unitSeparator_of_originCentralCrossing_nonpos_nonneg
SquareFacts.ElementaryObstructions.originCentralCrossing_unitSeparator_southeast_of_nonneg_nonpos
SquareFacts.ElementaryObstructions.exists_southeast_unitSeparator_of_originCentralCrossing_nonneg_nonpos
SquareFacts.ElementaryObstructions.originCentralCrossing_unitSeparator_southwest_of_nonpos_nonpos
SquareFacts.ElementaryObstructions.exists_southwest_unitSeparator_of_originCentralCrossing_nonpos_nonpos
SquareFacts.ElementaryObstructions.upperRight_center_triangleArea_ge_half_of_openUnitSquare_left
SquareFacts.ElementaryObstructions.upperRight_center_triangleArea_ge_half_of_openUnitSquare_below
SquareFacts.ElementaryObstructions.upperRight_center_triangleArea_ge_half_of_southwest_center
SquareFacts.ElementaryObstructions.upperRight_center_triangleArea_ge_half_of_openUnitSquare_right_low_center
SquareFacts.ElementaryObstructions.upperRightCentralCrossingCompactBranch_of_remaining
SquareFacts.ElementaryObstructions.upperRightCentralCrossingRightAboveSideBranch_of_rightHigh_or_above
SquareFacts.ElementaryObstructions.upperRightCentralCrossingRemainingBranch_of_rightAboveSide_or_doubleCrossing
SquareFacts.ElementaryObstructions.upperRightCentralCrossingCompactBranch_of_rightAboveSide_or_doubleCrossing
SquareFacts.ElementaryObstructions.upperRightDoubleCentralCrossingBranch_of_nonSouthwest
SquareFacts.ElementaryObstructions.upperRightCentralCrossingCompactBranch_of_rightAboveSide_or_nonSouthwestDoubleCrossing
SquareFacts.ElementaryObstructions.upperRightCentralCrossingCompactBranch_of_rightHigh_or_above_or_nonSouthwestDoubleCrossing
SquareFacts.ElementaryObstructions.RightCentralCrossingCompactBranch
SquareFacts.ElementaryObstructions.FirstCentralCrossingCompactBranch
SquareFacts.ElementaryObstructions.CentralCrossingCompactBranch
SquareFacts.ElementaryObstructions.centerAreaCompactBranch_of_axisAlignedCentralCompactBranch
SquareFacts.ElementaryObstructions.centerAreaLemma_of_axisAlignedCentralCompactBranch
SquareFacts.ElementaryObstructions.rightCentralCrossingCompactBranch_of_upperRightCentralCrossingCompactBranch
SquareFacts.ElementaryObstructions.firstCentralCrossingCompactBranch_of_rightCentralCrossingCompactBranch
SquareFacts.ElementaryObstructions.centralCrossingCompactBranch_of_firstCentralCrossingCompactBranch
SquareFacts.ElementaryObstructions.centralCrossingCompactBranch_of_rightCentralCrossingCompactBranch
SquareFacts.ElementaryObstructions.axisAlignedCentralCompactBranch_of_centralCrossingCompactBranch
SquareFacts.ElementaryObstructions.centralCrossingCompactBranch_of_axisAlignedCentralCompactBranch
SquareFacts.ElementaryObstructions.axisAlignedCentralCompactBranch_iff_centralCrossingCompactBranch
SquareFacts.ElementaryObstructions.centerAreaCompactBranch_of_centralCrossingCompactBranch
SquareFacts.ElementaryObstructions.centerAreaLemma_of_centralCrossingCompactBranch
SquareFacts.ElementaryObstructions.axisAlignedCentralCompactBranch_of_rightCentralCrossingCompactBranch
SquareFacts.ElementaryObstructions.centerAreaCompactBranch_of_rightCentralCrossingCompactBranch
SquareFacts.ElementaryObstructions.centerAreaLemma_of_rightCentralCrossingCompactBranch
SquareFacts.ElementaryObstructions.centralCrossingCompactBranch_of_upperRightCentralCrossingCompactBranch
SquareFacts.ElementaryObstructions.axisAlignedCentralCompactBranch_of_upperRightCentralCrossingCompactBranch
SquareFacts.ElementaryObstructions.centerAreaCompactBranch_of_upperRightCentralCrossingCompactBranch
SquareFacts.ElementaryObstructions.centerAreaLemma_of_upperRightCentralCrossingCompactBranch
SquareFacts.ElementaryObstructions.centralCrossingCompactBranch_of_upperRightCentralCrossingRemainingBranch
SquareFacts.ElementaryObstructions.axisAlignedCentralCompactBranch_of_upperRightCentralCrossingRemainingBranch
SquareFacts.ElementaryObstructions.centerAreaCompactBranch_of_upperRightCentralCrossingRemainingBranch
SquareFacts.ElementaryObstructions.centerAreaLemma_of_upperRightCentralCrossingRemainingBranch
SquareFacts.ElementaryObstructions.centralCrossingCompactBranch_of_rightAboveSide_or_doubleCrossing
SquareFacts.ElementaryObstructions.axisAlignedCentralCompactBranch_of_rightAboveSide_or_doubleCrossing
SquareFacts.ElementaryObstructions.centerAreaCompactBranch_of_rightAboveSide_or_doubleCrossing
SquareFacts.ElementaryObstructions.centerAreaLemma_of_rightAboveSide_or_doubleCrossing
SquareFacts.ElementaryObstructions.centralCrossingCompactBranch_of_rightAboveSide_or_nonSouthwestDoubleCrossing
SquareFacts.ElementaryObstructions.axisAlignedCentralCompactBranch_of_rightAboveSide_or_nonSouthwestDoubleCrossing
SquareFacts.ElementaryObstructions.centerAreaCompactBranch_of_rightAboveSide_or_nonSouthwestDoubleCrossing
SquareFacts.ElementaryObstructions.centerAreaLemma_of_rightAboveSide_or_nonSouthwestDoubleCrossing
SquareFacts.ElementaryObstructions.centralCrossingCompactBranch_of_rightHigh_or_above_or_nonSouthwestDoubleCrossing
SquareFacts.ElementaryObstructions.axisAlignedCentralCompactBranch_of_rightHigh_or_above_or_nonSouthwestDoubleCrossing
SquareFacts.ElementaryObstructions.centerAreaCompactBranch_of_rightHigh_or_above_or_nonSouthwestDoubleCrossing
SquareFacts.ElementaryObstructions.centerAreaLemma_of_rightHigh_or_above_or_nonSouthwestDoubleCrossing
SquareFacts.ElementaryObstructions.center_firstCoord_ge_one_of_openUnitSquare_right_of_axisAligned
SquareFacts.ElementaryObstructions.center_firstCoord_le_neg_one_of_openUnitSquare_left_of_axisAligned
SquareFacts.ElementaryObstructions.center_secondCoord_ge_one_of_openUnitSquare_above_of_axisAligned
SquareFacts.ElementaryObstructions.center_secondCoord_le_neg_one_of_openUnitSquare_below_of_axisAligned
SquareFacts.ElementaryObstructions.center_firstCoord_ge_half_add_half_sum_of_openUnitSquare_right
SquareFacts.ElementaryObstructions.center_secondCoord_ge_half_add_half_sum_of_openUnitSquare_above
SquareFacts.ElementaryObstructions.center_firstCoord_ge_half_add_half_abs_sum_of_openUnitSquare_right
SquareFacts.ElementaryObstructions.center_secondCoord_ge_half_add_half_abs_sum_of_openUnitSquare_above
SquareFacts.ElementaryObstructions.center_firstCoord_le_neg_half_add_half_abs_sum_of_openUnitSquare_left
SquareFacts.ElementaryObstructions.center_secondCoord_le_neg_half_add_half_abs_sum_of_openUnitSquare_below
SquareFacts.ElementaryObstructions.abs_firstCoord_sub_center_le_half_abs_sum_of_mem_openUnitSquare
SquareFacts.ElementaryObstructions.abs_secondCoord_sub_center_le_half_abs_sum_of_mem_openUnitSquare
SquareFacts.ElementaryObstructions.openUnitSquare_right_of_center_firstCoord_ge_half_add_half_abs_sum
SquareFacts.ElementaryObstructions.openUnitSquare_left_of_center_firstCoord_le_neg_half_add_half_abs_sum
SquareFacts.ElementaryObstructions.openUnitSquare_above_of_center_secondCoord_ge_half_add_half_abs_sum
SquareFacts.ElementaryObstructions.openUnitSquare_below_of_center_secondCoord_le_neg_half_add_half_abs_sum
SquareFacts.ElementaryObstructions.openUnitSquare_right_iff_center_firstCoord_ge_half_add_half_abs_sum
SquareFacts.ElementaryObstructions.openUnitSquare_left_iff_center_firstCoord_le_neg_half_add_half_abs_sum
SquareFacts.ElementaryObstructions.openUnitSquare_above_iff_center_secondCoord_ge_half_add_half_abs_sum
SquareFacts.ElementaryObstructions.openUnitSquare_below_iff_center_secondCoord_le_neg_half_add_half_abs_sum
SquareFacts.ElementaryObstructions.originSideSupported
SquareFacts.ElementaryObstructions.originCentralCrossing
SquareFacts.ElementaryObstructions.originCentralCrossing_iff_exists_crosses_support_lines
SquareFacts.ElementaryObstructions.not_sideSupported_openUnitSquare_iff_center_inside_support_box
SquareFacts.ElementaryObstructions.originCentralCrossing_iff_center_inside_support_box
SquareFacts.ElementaryObstructions.center_abs_first_or_second_ge_half_of_disjoint_origin
SquareFacts.ElementaryObstructions.originCentralCrossing_center_in_annular_support_box
SquareFacts.ElementaryObstructions.center_four_cases_of_disjoint_origin
SquareFacts.ElementaryObstructions.originCentralCrossing_center_in_four_case_support_box
SquareFacts.ElementaryObstructions.originCentralCrossing_reflectFirst
SquareFacts.ElementaryObstructions.originCentralCrossing_reflectSecond
SquareFacts.ElementaryObstructions.oppositeHorizontal_sqDistance_ge_four_of_openUnitSquare_sides
SquareFacts.ElementaryObstructions.oppositeVertical_sqDistance_ge_four_of_openUnitSquare_sides
SquareFacts.ElementaryObstructions.sameSideRight_triangleArea_ge_half
SquareFacts.ElementaryObstructions.sameSideLeft_triangleArea_ge_half
SquareFacts.ElementaryObstructions.sameSideAbove_triangleArea_ge_half
SquareFacts.ElementaryObstructions.sameSideBelow_triangleArea_ge_half
SquareFacts.ElementaryObstructions.sameSideRight_triangleArea_ge_half_of_openUnitSquare_right
SquareFacts.ElementaryObstructions.sameSideLeft_triangleArea_ge_half_of_openUnitSquare_left
SquareFacts.ElementaryObstructions.sameSideAbove_triangleArea_ge_half_of_openUnitSquare_above
SquareFacts.ElementaryObstructions.sameSideBelow_triangleArea_ge_half_of_openUnitSquare_below
SquareFacts.ElementaryObstructions.rightUpper_det_lt_one_forces_positive_cross
SquareFacts.ElementaryObstructions.rightUpper_det_lt_one_forces_capacity
SquareFacts.ElementaryObstructions.rightUpper_det_lt_one_forces_delta_signs
SquareFacts.ElementaryObstructions.adjacentRightAbove_det_lt_one_forces_positive_cross
SquareFacts.ElementaryObstructions.adjacentRightAbove_det_lt_one_forces_capacity
SquareFacts.ElementaryObstructions.adjacentRightAbove_det_lt_one_forces_delta_signs
SquareFacts.ElementaryObstructions.axisAlignedCorner_det_ge_one_of_horizontal_gap
SquareFacts.ElementaryObstructions.axisAlignedCorner_det_ge_one_of_vertical_gap
SquareFacts.ElementaryObstructions.axisAligned_openUnitSquare_disjoint_coordinate_sep
SquareFacts.ElementaryObstructions.sameOrientation_openUnitSquare_disjoint_coordinate_sep
SquareFacts.ElementaryObstructions.sameOrientation_openUnitSquare_disjoint_iff_coordinate_sep
SquareFacts.ElementaryObstructions.convex_openUnitSquare
SquareFacts.ElementaryObstructions.exists_strictSeparatingFunctional_openUnitSquare_of_disjoint
SquareFacts.ElementaryObstructions.linearFunctional_center_add_halfWidth_le_of_openUnitSquare_lt
SquareFacts.ElementaryObstructions.linearFunctional_center_sub_halfWidth_ge_of_lt_openUnitSquare
SquareFacts.ElementaryObstructions.linearFunctional_halfWidth_sum_le_center_projection_of_strictSeparates_openUnitSquare
SquareFacts.ElementaryObstructions.exists_linearFunctional_halfWidth_sum_le_center_projection_of_disjoint_openUnitSquare
SquareFacts.ElementaryObstructions.exists_unitDirection_halfWidth_sum_le_center_projection_of_disjoint_openUnitSquare
SquareFacts.ElementaryObstructions.linearFunctional_halfWidth_pos_of_unitDirection
SquareFacts.ElementaryObstructions.linearFunctional_halfWidth_sum_pos_of_unitDirection
SquareFacts.ElementaryObstructions.linearFunctional_halfWidth_ge_half_of_unitDirection
SquareFacts.ElementaryObstructions.linearFunctional_halfWidth_sum_ge_one_of_unitDirection
SquareFacts.ElementaryObstructions.one_le_x_add_y_sub_mul_of_weighted_unit_sum
SquareFacts.ElementaryObstructions.weighted_unit_sum_cornerSupport_det_ge_one
SquareFacts.ElementaryObstructions.cornerSupport_det_ge_one_of_weighted_threshold_nonpos
SquareFacts.ElementaryObstructions.cornerSupport_det_ge_one_of_weighted_quadratic_threshold
SquareFacts.ElementaryObstructions.cornerSupport_det_ge_one_of_weighted_threshold_disjunction
SquareFacts.ElementaryObstructions.concave_quadratic_threshold_of_endpoints
SquareFacts.ElementaryObstructions.concave_quadratic_threshold_of_conditional_endpoints
SquareFacts.ElementaryObstructions.concave_quadratic_threshold_of_left_endpoint_nonpos_slope
SquareFacts.ElementaryObstructions.concave_quadratic_threshold_of_right_endpoint_pos_slope
SquareFacts.ElementaryObstructions.actualSupport_threshold_expr_of_neg_pos_signs
SquareFacts.ElementaryObstructions.actualSupport_threshold_expr_of_neg_neg_signs
SquareFacts.ElementaryObstructions.actualSupport_threshold_expr_of_pos_neg_signs
SquareFacts.ElementaryObstructions.actualSupport_threshold_expr_of_pos_pos_signs
SquareFacts.ElementaryObstructions.ratio_bounds_of_neg_pos_signs
SquareFacts.ElementaryObstructions.ratio_bounds_of_neg_neg_signs
SquareFacts.ElementaryObstructions.ratio_bounds_of_pos_neg_signs
SquareFacts.ElementaryObstructions.ratio_bounds_of_pos_pos_signs
SquareFacts.ElementaryObstructions.orientation_cross_le_of_neg_pos_signs
SquareFacts.ElementaryObstructions.orientation_cross_ge_of_pos_neg_signs
SquareFacts.ElementaryObstructions.endpoint_coordinate_order_of_cross_le
SquareFacts.ElementaryObstructions.endpoint_coordinate_order_of_cross_ge
SquareFacts.ElementaryObstructions.one_le_add_of_nonneg_unit
SquareFacts.ElementaryObstructions.actualSupport_threshold_product_sub_four_nonneg
SquareFacts.ElementaryObstructions.actualSupport_left_endpoint_threshold_of_same_orientation
SquareFacts.ElementaryObstructions.actualSupport_right_endpoint_threshold_of_same_orientation
SquareFacts.ElementaryObstructions.actualSupport_left_endpoint_threshold_of_horizontal_orientation
SquareFacts.ElementaryObstructions.actualSupport_left_endpoint_threshold_of_vertical_orientation
SquareFacts.ElementaryObstructions.actualSupport_left_endpoint_threshold_of_cross_le
SquareFacts.ElementaryObstructions.actualSupport_right_endpoint_threshold_of_cross_le
SquareFacts.ElementaryObstructions.actualSupport_right_endpoint_threshold_of_horizontal_orientation
SquareFacts.ElementaryObstructions.actualSupport_lower_endpoint_threshold_of_pos_neg_cross_ge_of_pos
SquareFacts.ElementaryObstructions.actualSupport_upper_endpoint_threshold_of_pos_neg_cross_ge_of_pos
SquareFacts.ElementaryObstructions.actualSupport_threshold_sq_of_pos_neg_signs_cross_ge_of_pos
SquareFacts.ElementaryObstructions.actualSupport_threshold_disjunction_of_pos_neg_signs_cross_ge_of_pos
SquareFacts.ElementaryObstructions.actualSupport_threshold_disjunction_of_pos_neg_signs_nonneg
SquareFacts.ElementaryObstructions.actualSupport_threshold_sq_of_neg_neg_signs_of_pos
SquareFacts.ElementaryObstructions.actualSupport_threshold_disjunction_of_neg_neg_signs_nonneg
SquareFacts.ElementaryObstructions.actualSupport_threshold_sq_of_pos_pos_signs_of_pos
SquareFacts.ElementaryObstructions.actualSupport_threshold_disjunction_of_pos_pos_signs_nonneg
SquareFacts.ElementaryObstructions.actualSupport_threshold_sq_of_neg_pos_signs_of_endpoint_thresholds
SquareFacts.ElementaryObstructions.actualSupport_threshold_sq_of_neg_pos_signs_same_orientation
SquareFacts.ElementaryObstructions.actualSupport_threshold_sq_of_neg_pos_signs_cross_le
SquareFacts.ElementaryObstructions.actualSupport_threshold_sq_of_neg_pos_signs_cross_le_of_nonneg_right
SquareFacts.ElementaryObstructions.actualSupport_threshold_sq_of_neg_pos_signs_cross_le_nonneg
SquareFacts.ElementaryObstructions.actualSupport_threshold_disjunction_of_neg_pos_signs_nonneg
SquareFacts.ElementaryObstructions.actualSupport_threshold_disjunction_nonneg
SquareFacts.ElementaryObstructions.axisRight_actualSupport_threshold_disjunction
SquareFacts.ElementaryObstructions.axisUpper_actualSupport_threshold_disjunction
SquareFacts.ElementaryObstructions.single_actualSupport_positive_part_bound_counterexample
SquareFacts.ElementaryObstructions.linearFunctional_halfWidth_negSecondAxis_self
SquareFacts.ElementaryObstructions.linearFunctional_halfWidth_negSecondAxis_other
SquareFacts.ElementaryObstructions.adjacentRightAbove_unitSeparator_not_southeast_of_det_lt_one
SquareFacts.ElementaryObstructions.exists_unitSeparator_not_southeast_of_adjacentRightAbove_det_lt_one
SquareFacts.ElementaryObstructions.adjacentRightAbove_det_ge_one_of_northeast_unitSeparator
SquareFacts.ElementaryObstructions.adjacentRightAbove_det_ge_one_of_southwest_unitSeparator
SquareFacts.ElementaryObstructions.adjacentRightAbove_det_ge_one_of_northwest_weighted_unit_sum
SquareFacts.ElementaryObstructions.adjacentRightAbove_det_ge_one_of_northwest_threshold_nonpos
SquareFacts.ElementaryObstructions.adjacentRightAbove_det_ge_one_of_northwest_quadratic_threshold
SquareFacts.ElementaryObstructions.adjacentRightAbove_det_ge_one_of_northwest_threshold_disjunction
SquareFacts.ElementaryObstructions.adjacentRightAbove_det_ge_one_of_northwest_actualSupport_disjunction
SquareFacts.ElementaryObstructions.adjacentRightAbove_det_ge_one_of_northwest_actualSupport
SquareFacts.ElementaryObstructions.adjacentRightAbove_det_ge_one_of_northwest_axisRight_actualSupport
SquareFacts.ElementaryObstructions.adjacentRightAbove_det_ge_one_of_northwest_axisUpper_actualSupport
SquareFacts.ElementaryObstructions.adjacentRightAbove_unitSeparator_northwest_of_det_lt_one
SquareFacts.ElementaryObstructions.exists_unitSeparator_northwest_of_adjacentRightAbove_det_lt_one
SquareFacts.ElementaryObstructions.adjacentRightAbove_det_ge_one_of_arbitrary_disjoint
SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_arbitrary_disjoint
SquareFacts.ElementaryObstructions.adjacentRightAbove_det_ge_one_of_axisRight_disjoint
SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_axisRight_disjoint
SquareFacts.ElementaryObstructions.adjacentRightAbove_det_ge_one_of_axisUpper_disjoint
SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_axisUpper_disjoint
SquareFacts.ElementaryObstructions.adjacentLeftAbove_triangleArea_ge_half_of_arbitrary_disjoint
SquareFacts.ElementaryObstructions.adjacentLeftAbove_triangleArea_ge_half_of_axisLeft_disjoint
SquareFacts.ElementaryObstructions.adjacentLeftAbove_triangleArea_ge_half_of_axisUpper_disjoint
SquareFacts.ElementaryObstructions.adjacentRightBelow_triangleArea_ge_half_of_arbitrary_disjoint
SquareFacts.ElementaryObstructions.adjacentRightBelow_triangleArea_ge_half_of_axisRight_disjoint
SquareFacts.ElementaryObstructions.adjacentRightBelow_triangleArea_ge_half_of_axisLower_disjoint
SquareFacts.ElementaryObstructions.adjacentLeftBelow_triangleArea_ge_half_of_arbitrary_disjoint
SquareFacts.ElementaryObstructions.adjacentLeftBelow_triangleArea_ge_half_of_axisLeft_disjoint
SquareFacts.ElementaryObstructions.adjacentLeftBelow_triangleArea_ge_half_of_axisLower_disjoint
SquareFacts.ElementaryObstructions.sideSupportedCompactBranch_origin
SquareFacts.ElementaryObstructions.sideSupportedCompactBranch_origin_of_axisFirst
SquareFacts.ElementaryObstructions.sideSupportedCompactBranch_origin_of_axisSecond
SquareFacts.ElementaryObstructions.adjacentRightAbove_det_ge_one_of_rightOrientation_relativeFirstSep
SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_relativeFirstSep
SquareFacts.ElementaryObstructions.adjacentRightAbove_det_ge_one_of_rightOrientation_relativeNegFirstSep
SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_relativeNegFirstSep
SquareFacts.ElementaryObstructions.adjacentRightAbove_det_ge_one_of_upperOrientation_relativeFirstSep
SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_relativeFirstSep
SquareFacts.ElementaryObstructions.adjacentRightAbove_det_ge_one_of_upperOrientation_relativeNegFirstSep
SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_relativeNegFirstSep
SquareFacts.ElementaryObstructions.adjacentLeftAbove_triangleArea_ge_half_of_rightOrientation_relativeFirstSep
SquareFacts.ElementaryObstructions.adjacentLeftAbove_triangleArea_ge_half_of_rightOrientation_relativeNegFirstSep
SquareFacts.ElementaryObstructions.adjacentRightBelow_triangleArea_ge_half_of_rightOrientation_relativeFirstSep
SquareFacts.ElementaryObstructions.adjacentRightBelow_triangleArea_ge_half_of_rightOrientation_relativeNegFirstSep
SquareFacts.ElementaryObstructions.adjacentLeftBelow_triangleArea_ge_half_of_rightOrientation_relativeFirstSep
SquareFacts.ElementaryObstructions.adjacentLeftBelow_triangleArea_ge_half_of_rightOrientation_relativeNegFirstSep
SquareFacts.ElementaryObstructions.adjacentLeftAbove_triangleArea_ge_half_of_upperOrientation_relativeFirstSep
SquareFacts.ElementaryObstructions.adjacentLeftAbove_triangleArea_ge_half_of_upperOrientation_relativeNegFirstSep
SquareFacts.ElementaryObstructions.adjacentRightBelow_triangleArea_ge_half_of_lowerOrientation_relativeFirstSep
SquareFacts.ElementaryObstructions.adjacentRightBelow_triangleArea_ge_half_of_lowerOrientation_relativeNegFirstSep
SquareFacts.ElementaryObstructions.adjacentLeftBelow_triangleArea_ge_half_of_lowerOrientation_relativeFirstSep
SquareFacts.ElementaryObstructions.adjacentLeftBelow_triangleArea_ge_half_of_lowerOrientation_relativeNegFirstSep
SquareFacts.ElementaryObstructions.adjacentRightAbove_det_ge_one_of_rightOrientation_relativeNegSecondSep
SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_relativeNegSecondSep
SquareFacts.ElementaryObstructions.adjacentRightAbove_det_ge_one_of_upperOrientation_relativeNegSecondSep
SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_relativeNegSecondSep
SquareFacts.ElementaryObstructions.adjacentLeftAbove_triangleArea_ge_half_of_rightOrientation_relativeNegSecondSep
SquareFacts.ElementaryObstructions.adjacentRightBelow_triangleArea_ge_half_of_rightOrientation_relativeNegSecondSep
SquareFacts.ElementaryObstructions.adjacentLeftBelow_triangleArea_ge_half_of_rightOrientation_relativeNegSecondSep
SquareFacts.ElementaryObstructions.adjacentLeftAbove_triangleArea_ge_half_of_upperOrientation_relativeNegSecondSep
SquareFacts.ElementaryObstructions.adjacentRightBelow_triangleArea_ge_half_of_lowerOrientation_relativeNegSecondSep
SquareFacts.ElementaryObstructions.adjacentLeftBelow_triangleArea_ge_half_of_lowerOrientation_relativeNegSecondSep
SquareFacts.ElementaryObstructions.openUnitSquare_disjoint_of_relative_coordinate_sep
SquareFacts.ElementaryObstructions.axisAlignedCorner_gap_of_disjoint_outside
SquareFacts.ElementaryObstructions.axisAlignedCorner_triangleArea_ge_half
SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_coordinate_gap
SquareFacts.ElementaryObstructions.adjacentLeftAbove_triangleArea_ge_half_of_coordinate_gap
SquareFacts.ElementaryObstructions.adjacentRightBelow_triangleArea_ge_half_of_coordinate_gap
SquareFacts.ElementaryObstructions.adjacentLeftBelow_triangleArea_ge_half_of_coordinate_gap
SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_strongLocalSep
SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_localSep
SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_firstLocalSep
SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_strongFirstLocalSep
SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_negSecondLocalSep
SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_strongNegSecondLocalSep
SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_negFirstLocalSep
SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_strongNegFirstLocalSep
SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_strongSep
SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_relativeSep
SquareFacts.ElementaryObstructions.adjacentLeftAbove_triangleArea_ge_half_of_rightOrientation_relativeSep
SquareFacts.ElementaryObstructions.adjacentRightBelow_triangleArea_ge_half_of_rightOrientation_relativeSep
SquareFacts.ElementaryObstructions.adjacentLeftBelow_triangleArea_ge_half_of_rightOrientation_relativeSep
SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_sep_of_halfWidth_le
SquareFacts.ElementaryObstructions.adjacentLeftAbove_triangleArea_ge_half_of_rightOrientation_sep_of_halfWidth_le
SquareFacts.ElementaryObstructions.adjacentRightBelow_triangleArea_ge_half_of_rightOrientation_sep_of_halfWidth_le
SquareFacts.ElementaryObstructions.adjacentLeftBelow_triangleArea_ge_half_of_rightOrientation_sep_of_halfWidth_le
SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_sep_of_halfWidth_le
SquareFacts.ElementaryObstructions.adjacentLeftAbove_triangleArea_ge_half_of_upperOrientation_sep_of_halfWidth_le
SquareFacts.ElementaryObstructions.adjacentRightBelow_triangleArea_ge_half_of_lowerOrientation_sep_of_halfWidth_le
SquareFacts.ElementaryObstructions.adjacentLeftBelow_triangleArea_ge_half_of_lowerOrientation_sep_of_halfWidth_le
SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_strongLocalSep
SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_strongFirstLocalSep
SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_strongNegSecondLocalSep
SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_strongNegFirstLocalSep
SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_strongSep
SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_relativeSep
SquareFacts.ElementaryObstructions.adjacentLeftAbove_triangleArea_ge_half_of_upperOrientation_relativeSep
SquareFacts.ElementaryObstructions.adjacentRightBelow_triangleArea_ge_half_of_lowerOrientation_relativeSep
SquareFacts.ElementaryObstructions.adjacentLeftBelow_triangleArea_ge_half_of_lowerOrientation_relativeSep
SquareFacts.ElementaryObstructions.upperRight_rightSide_scalar_shortcut_counterexample
SquareFacts.ElementaryObstructions.upperRight_upperSide_scalar_shortcut_counterexample
SquareFacts.ElementaryObstructions.axisAlignedCentral_sideSupport_counterexample
SquareFacts.ElementaryObstructions.adjacentRightAbove_coordinate_gap_counterexample
SquareFacts.ElementaryObstructions.axisAlignedCorner_triangleArea_ge_half_of_disjoint_axisAligned
SquareFacts.ElementaryObstructions.axisAlignedCorner_triangleArea_ge_half_of_sideSeparated_axisAligned
SquareFacts.ElementaryObstructions.no_three_openUnitSquare_centers_in_one_by_s_of_centerArea
SquareFacts.ElementaryObstructions.no_three_openUnitSquare_centers_in_one_by_s_of_axisAlignedCentral
SquareFacts.ElementaryObstructions.no_three_openUnitSquare_centers_in_rectangle_of_area_diameter_of_centerArea
SquareFacts.ElementaryObstructions.no_three_openUnitSquare_centers_in_rectangle_of_area_diameter_of_axisAlignedCentral
SquareFacts.ElementaryObstructions.no_three_openUnitSquare_centers_in_rectangle_of_area_diagonal_of_centerArea
SquareFacts.ElementaryObstructions.no_three_openUnitSquare_centers_in_rectangle_of_area_diagonal_of_axisAlignedCentral
SquareFacts.ElementaryObstructions.shortOffsetSquareChord_algebra
SquareFacts.ElementaryObstructions.offsetSquareChord_algebra
SquareFacts.ElementaryObstructions.offsetSquareChord_endpoint_algebra
SquareFacts.ElementaryObstructions.offsetSquareChord_offCentral_length_bound
SquareFacts.ElementaryObstructions.centralVerticalChord_mem_openUnitSquare
SquareFacts.ElementaryObstructions.centralUnitChord_mem_openUnitSquare
SquareFacts.ElementaryObstructions.rightOffCentralVerticalChord_mem_openUnitSquare
SquareFacts.ElementaryObstructions.leftOffCentralVerticalChord_mem_openUnitSquare
SquareFacts.ElementaryObstructions.rightOffCentralShortOffsetUnitChord_mem_openUnitSquare
SquareFacts.ElementaryObstructions.leftOffCentralShortOffsetUnitChord_mem_openUnitSquare
SquareFacts.ElementaryObstructions.shortOffsetVerticalUnitChord_exists_openUnitSquare
SquareFacts.ElementaryObstructions.rightOffCentralOffsetChord_mem_openUnitSquare
SquareFacts.ElementaryObstructions.leftOffCentralOffsetChord_mem_openUnitSquare
SquareFacts.ElementaryObstructions.offsetVerticalChord_exists_openUnitSquare
SquareFacts.ElementaryObstructions.verticalFoot_mem_openUnitSquare_of_abs_lt_half
SquareFacts.ElementaryObstructions.shortOffsetVerticalUnitChord_withFoot_openUnitSquare
SquareFacts.ElementaryObstructions.offsetVerticalChord_withFoot_openUnitSquare
SquareFacts.ElementaryObstructions.shortOffsetVerticalUnitChord_withFootParameter_openUnitSquare
SquareFacts.ElementaryObstructions.offsetVerticalChord_withFootParameter_openUnitSquare
SquareFacts.ElementaryObstructions.shortOffsetVerticalUnitChord_withFootParameter_openUnitSquare_of_abs_second_le
SquareFacts.ElementaryObstructions.offsetVerticalChord_withFootParameter_openUnitSquare_of_abs_second_le
SquareFacts.ElementaryObstructions.lineLocal_orientation_sq
SquareFacts.ElementaryObstructions.lineLocalCoord_mem_openUnitSquare
SquareFacts.ElementaryObstructions.shortOffsetLineChord_withFoot_openUnitSquare
SquareFacts.ElementaryObstructions.shortOffsetLineChord_withFootParameter_openUnitSquare
SquareFacts.ElementaryObstructions.offsetLineChord_withFoot_openUnitSquare
SquareFacts.ElementaryObstructions.offsetLineChord_withFootParameter_openUnitSquare
SquareFacts.ElementaryObstructions.shortOffsetLineChord_withFootParameter_anyOrientation_openUnitSquare
SquareFacts.ElementaryObstructions.offsetLineChord_withFootParameter_anyOrientation_openUnitSquare
SquareFacts.ElementaryObstructions.lineFootParameter_eq_offsetBase
SquareFacts.ElementaryObstructions.endpointDirection_sq
SquareFacts.ElementaryObstructions.endpointDirection_param
SquareFacts.ElementaryObstructions.linePoint_eq_offsetFootCoord
SquareFacts.ElementaryObstructions.dotAt_leftEndpoint_eq_mul_lineFootParameter
SquareFacts.ElementaryObstructions.dotAt_rightEndpoint_eq_mul_lineFootParameter_complement
SquareFacts.ElementaryObstructions.lineFootParameter_between_of_endpoint_dots
SquareFacts.ElementaryObstructions.signedTwiceTriangleArea_eq_mul_signedLineOffset
SquareFacts.ElementaryObstructions.twiceTriangleArea_eq_mul_abs_signedLineOffset
SquareFacts.ElementaryObstructions.abs_signedLineOffset_lt_of_twiceTriangleArea_lt_mul
SquareFacts.ElementaryObstructions.abs_signedLineOffset_le_of_twiceTriangleArea_le_mul
SquareFacts.ElementaryObstructions.abs_signedLineOffset_endpointDirection_le_of_triangleArea_le
SquareFacts.ElementaryObstructions.lineParameterIntervals_disjoint_of_disjoint_openUnitSquares
SquareFacts.ElementaryObstructions.centerLine_leftHalfChord_mem_openUnitSquare
SquareFacts.ElementaryObstructions.centerLine_rightHalfChord_mem_openUnitSquare
SquareFacts.ElementaryObstructions.lineInterval_left_endpoint_ge_half_of_disjoint_left_half
SquareFacts.ElementaryObstructions.lineInterval_right_endpoint_le_of_disjoint_right_half
SquareFacts.ElementaryObstructions.lineInterval_length_le_endpoint_distance_of_disjoint_half_chords
SquareFacts.ElementaryObstructions.endpointDistance_lower_of_middleLineInterval
SquareFacts.ElementaryObstructions.endpointDistance_lower_of_lineChord_withFootParameter
SquareFacts.ElementaryObstructions.endpointDistance_lower_of_shortOffsetLineChord
SquareFacts.ElementaryObstructions.endpointDistance_lower_of_offsetLineChord
SquareFacts.ElementaryObstructions.endpointDistance_lower_of_shortOffsetLineChord_anyOrientation
SquareFacts.ElementaryObstructions.endpointDistance_lower_of_offsetLineChord_anyOrientation
SquareFacts.ElementaryObstructions.endpointDistance_lower_of_shortOffsetLineChord_fromEndpointDots
SquareFacts.ElementaryObstructions.endpointDistance_lower_of_shortOffsetLineChord_fromEndpointDots_of_abs_le
SquareFacts.ElementaryObstructions.endpointDistance_lower_of_offsetLineChord_fromEndpointDots
SquareFacts.ElementaryObstructions.endpointDistance_lower_of_shortOffsetLineChord_fromEndpointDotsAndArea
SquareFacts.ElementaryObstructions.endpointDistance_lower_of_shortOffsetLineChord_fromEndpointDotsAndArea_le
SquareFacts.ElementaryObstructions.endpointDistance_lower_of_offsetLineChord_fromEndpointDotsAndArea
SquareFacts.ElementaryObstructions.endpointDistance_lower_of_shortOffsetLineChord_fromEndpointDotsAndTriangleArea
SquareFacts.ElementaryObstructions.endpointDistance_lower_of_shortOffsetLineChord_fromEndpointDotsAndTriangleArea_le
SquareFacts.ElementaryObstructions.endpointDistance_lower_of_offsetLineChord_fromEndpointDotsAndTriangleArea
SquareFacts.ElementaryObstructions.endpointDistance_lower_of_shortOffsetLineChord_fromEndpointDistanceAndTriangleArea
SquareFacts.ElementaryObstructions.endpointDistance_lower_of_shortOffsetLineChord_fromEndpointDistanceAndTriangleArea_le
SquareFacts.ElementaryObstructions.endpointDistance_lower_of_offsetLineChord_fromEndpointDistanceAndTriangleArea
SquareFacts.ElementaryObstructions.endpointDistance_lower_of_shortOffsetLineChord_fromEndpointDistanceAndMiddleDot
SquareFacts.ElementaryObstructions.endpointDistance_lower_of_shortOffsetLineChord_fromEndpointDistanceAndMiddleDot_le
SquareFacts.ElementaryObstructions.endpointDistance_lower_of_offsetLineChord_fromEndpointDistanceAndMiddleDot
SquareFacts.ElementaryObstructions.triangleArea_le_width_mul_endpoint_vertical_gap_of_ordered_rectangle
SquareFacts.ElementaryObstructions.endpoint_vertical_gap_le_endpointDistance
SquareFacts.ElementaryObstructions.endpointDistance_lower_of_shortOffsetLineChord_fromOrderedRectangleAndTriangleArea_le
SquareFacts.ElementaryObstructions.endpointDistance_lower_of_shortOffsetLineChord_fromOrderedRectangleAndWidth_le_tau
SquareFacts.ElementaryObstructions.shortOffsetData_of_orderedRectangleAndWidth_le_tau
SquareFacts.ElementaryObstructions.endpointDistance_bounds_of_shortOffsetLineChord_fromOrderedRectangleAndWidth_le_tau
SquareFacts.ElementaryObstructions.horizontal_gap_le_rectangle_width
SquareFacts.ElementaryObstructions.vertical_gap_le_rectangle_height
SquareFacts.ElementaryObstructions.width_le_half_of_area_le_gap
SquareFacts.ElementaryObstructions.endpoint_dots_nonneg_of_width_half_and_vertical_gaps
SquareFacts.ElementaryObstructions.endpoint_dots_nonneg_of_ordered_rectangle_disjoint
SquareFacts.ElementaryObstructions.offsetChord_height_span_of_ordered_rectangle_disjoint
SquareFacts.ElementaryObstructions.endpointDistance_lower_of_offsetLineChord_fromOrderedRectangleAndTriangleArea
SquareFacts.ElementaryObstructions.endpoint_dots_nonneg_of_ordered_rectangle_disjoint_of_area_le_gap
SquareFacts.ElementaryObstructions.endpointDistance_lower_of_offsetLineChord_fromOrderedRectangleAreaGapAndTriangleArea
SquareFacts.ElementaryObstructions.offsetChord_endpointLower_to_areaRatio
SquareFacts.ElementaryObstructions.offsetChord_areaRatio_mono_on_endpoint_interval
SquareFacts.ElementaryObstructions.offsetChord_scalar_contradiction_from_endpoint_bounds
SquareFacts.ElementaryObstructions.offsetChord_area_gap_strict_of_height_span_and_final
SquareFacts.ElementaryObstructions.offsetChord_endpointDistance_bounds_of_ordered_rectangle_disjoint
SquareFacts.ElementaryObstructions.offsetChord_orderedRectangle_contradiction_of_strict_area
SquareFacts.ElementaryObstructions.offsetChord_orderedRectangle_contradiction
SquareFacts.ElementaryObstructions.offsetChord_orderedRectangle_contradiction_of_pairwise
SquareFacts.ElementaryObstructions.no_three_openUnitSquare_centers_in_rectangle_of_offset_chord
SquareFacts.ElementaryObstructions.card_le_two_of_openUnitSquare_centers_in_rectangle_of_offset_chord
SquareFacts.ElementaryObstructions.horizontalSpan3_le_rectangle
SquareFacts.ElementaryObstructions.verticalSpan3_le_rectangle
SquareFacts.ElementaryObstructions.vertical_gap_ge_sqrt_one_sub_sq_of_sqDistance_ge_one
SquareFacts.ElementaryObstructions.fourSquareShearedUpperSpanLower
SquareFacts.ElementaryObstructions.wideStrip_inv_le_width_add_sqrt
SquareFacts.ElementaryObstructions.wideStrip_inv_le_one_add_sqrt
SquareFacts.ElementaryObstructions.wideStrip_sameVerticalSide_scalar_contradiction
SquareFacts.ElementaryObstructions.wideStrip_sqrt_sum_lower_of_add_le
SquareFacts.ElementaryObstructions.wideStrip_oppositeHorizontalSide_scalar
SquareFacts.ElementaryObstructions.wideStrip_sameHorizontalSide_small_sq_scalar
SquareFacts.ElementaryObstructions.wideStrip_sameHorizontalSide_large_sq_scalar
SquareFacts.ElementaryObstructions.wideStrip_sameHorizontalSide_scalar
SquareFacts.ElementaryObstructions.wideStrip_relative_obtuse_verticalSpan
SquareFacts.ElementaryObstructions.wideStrip_obtuse_triangle_verticalSpan
SquareFacts.ElementaryObstructions.no_three_openUnitSquare_centers_in_wide_strip_of_centerArea
SquareFacts.ElementaryObstructions.no_three_openUnitSquare_centers_in_wide_strip_of_axisAlignedCentral
SquareFacts.ElementaryObstructions.wideStrip_three_verticalSpan_lower_of_centerArea
SquareFacts.ElementaryObstructions.wideStrip_three_verticalSpan_lower_of_axisAlignedCentral
SquareFacts.ElementaryObstructions.wideStrip_ordered_pair_gap_lower
SquareFacts.ElementaryObstructions.wideStrip_ordered_triple_gap_sum_lower_of_centerArea
SquareFacts.ElementaryObstructions.wideStrip_ordered_triple_gap_sum_lower_of_axisAlignedCentral
SquareFacts.ElementaryObstructions.no_four_ordered_openUnitSquare_centers_in_wide_strip_of_centerArea
SquareFacts.ElementaryObstructions.no_four_ordered_openUnitSquare_centers_in_wide_strip_of_axisAlignedCentral
SquareFacts.ElementaryObstructions.no_four_openUnitSquare_centers_in_wide_strip_of_centerArea
SquareFacts.ElementaryObstructions.card_le_three_of_openUnitSquare_centers_in_wide_strip_of_centerArea
SquareFacts.ElementaryObstructions.no_four_openUnitSquare_centers_in_wide_strip_of_axisAlignedCentral
SquareFacts.ElementaryObstructions.card_le_three_of_openUnitSquare_centers_in_wide_strip_of_axisAlignedCentral
SquareFacts.ElementaryObstructions.sameOrientation_local_sqDistance
SquareFacts.ElementaryObstructions.sameOrientation_local_det_origin
SquareFacts.ElementaryObstructions.sameOrientation_local_origin_dot
SquareFacts.ElementaryObstructions.sameOrientation_local_dotAt_left
SquareFacts.ElementaryObstructions.sameOrientation_local_dotAt_right
SquareFacts.ElementaryObstructions.wideStrip_three_openUnitSquares_construction
SquareFacts.WideStrip.NmaxLowerWitness
SquareFacts.WideStrip.NmaxUpperBound
SquareFacts.WideStrip.NmaxValue
SquareFacts.WideStrip.nat_le_floor_add_one_of_pred_le
SquareFacts.WideStrip.ordered_unit_interval_chain_card_le_span
SquareFacts.WideStrip.right_endpoint_le_left_endpoint_of_disjoint_Ioo_of_ordered_points
SquareFacts.WideStrip.ordered_interval_endpoints_of_disjoint_Ioo_chain
SquareFacts.WideStrip.ordered_middle_unit_intervals_endpoint_distance_lower
SquareFacts.WideStrip.disjoint_ordered_middle_unit_intervals_endpoint_distance_lower
SquareFacts.WideStrip.finite_middle_unit_intervals_endpoint_distance_lower
SquareFacts.WideStrip.finite_middle_line_intervals_endpoint_distance_lower
SquareFacts.WideStrip.finite_middle_line_intervals_endpoint_distance_lower_of_shortOffset
SquareFacts.WideStrip.finite_middle_line_intervals_endpoint_distance_lower_of_orderedRectangleAndWidth_le_tau
SquareFacts.WideStrip.finite_middle_cardinality_bound_of_orderedRectangleAndWidth_le_tau
SquareFacts.WideStrip.card_le_floor_diag_add_one_of_openUnitSquare_centers_in_very_narrow_strip
SquareFacts.WideStrip.nmaxValue_very_narrow_strip
SquareFacts.WideStrip.no_odd_ordered_openUnitSquare_centers_in_wide_strip_of_centerArea
SquareFacts.WideStrip.no_even_ordered_openUnitSquare_centers_in_wide_strip_of_centerArea
SquareFacts.WideStrip.no_five_ordered_openUnitSquare_centers_in_wide_strip_of_centerArea
SquareFacts.WideStrip.no_five_openUnitSquare_centers_in_wide_strip_of_centerArea
SquareFacts.WideStrip.card_le_four_of_openUnitSquare_centers_in_wide_strip_of_centerArea
SquareFacts.WideStrip.no_six_ordered_openUnitSquare_centers_in_wide_strip_of_centerArea
SquareFacts.WideStrip.no_six_openUnitSquare_centers_in_wide_strip_of_centerArea
SquareFacts.WideStrip.card_le_five_of_openUnitSquare_centers_in_wide_strip_of_centerArea
SquareFacts.LatticeConstructions.diagonalChain_openUnitSquares_construction
SquareFacts.LatticeConstructions.sideMidpointThree_openUnitSquares_construction
SquareFacts.LatticeConstructions.alternating45Chain_openUnitSquares_construction
SquareFacts.LatticeConstructions.alternatingAxisZigzag_openUnitSquares_construction
SquareFacts.LatticeConstructions.layeredSquareAxisRows_openUnitSquares_construction
SquareFacts.LatticeConstructions.sevenSquareLayeredRows_openUnitSquares_construction
SquareFacts.LatticeConstructions.sevenSquareLayeredRows_swapped_openUnitSquares_construction
SquareFacts.LatticeConstructions.small45LayeredRowsSix_openUnitSquares_construction
SquareFacts.LatticeConstructions.small45LayeredRowsTen_openUnitSquares_construction
SquareFacts.LatticeConstructions.small45LayeredRowsTwentyOne_openUnitSquares_construction
SquareFacts.LatticeConstructions.small45LayeredRowsTwentyEight_openUnitSquares_construction
SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsThreeOne_openUnitSquares_construction
SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsFiveTwo_openUnitSquares_construction
SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsThreeTwo_openUnitSquares_construction
SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsFiveThree_openUnitSquares_construction
SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsFiveOne_openUnitSquares_construction
SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsFourOne_openUnitSquares_construction
SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsThreeOneTen_openUnitSquares_construction
SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsFiveTwoTen_openUnitSquares_construction
SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsTwoOneTen_openUnitSquares_construction
SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsFiveThreeTen_openUnitSquares_construction
SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsThreeTwoTen_openUnitSquares_construction
SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsFiveFourTen_openUnitSquares_construction
SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsFourThreeTen_openUnitSquares_construction
SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsTwoOneTwelve_openUnitSquares_construction
SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsFiveTwoTwelve_openUnitSquares_construction
SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsOneOneSeventeen_openUnitSquares_construction
SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsLengthAt
SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsLengths_eq_lengthAt
SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsLengths_le_m
SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsColumn_lt_m
SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsHeightNumerator
SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsHeightEndpointNumerator
SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsHeightNumerator_bounds_noShear
SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsCenter_firstCoord_scaled_noShear
SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsCenter_secondCoord_scaled_noShear
SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsShiftedCenter_firstCoord_scaled_noShear
SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsShiftedCenter_firstCoord_mem_Icc_noShear
SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsShiftedCenter_secondCoord_scaled_noShear
SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsShiftedCenter_secondCoord_scaled_eq_heightNumerator_noShear
SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsShiftedCenter_secondCoord_mem_Icc_noShear
SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsShiftedCenter_mem_rectangle_noShear
SquareFacts.LatticeConstructions.rationalOffsetLayeredRows_noShear_openUnitSquares_construction
SquareFacts.LatticeConstructions.rectangularShearedGrid_openUnitSquares_construction
SquareFacts.LatticeConstructions.fourSquareShearedGrid_openUnitSquares_construction
SquareFacts.LatticeConstructions.sixSquareShearedGrid_openUnitSquares_construction
SquareFacts.LatticeConstructions.wideStripTwo_openUnitSquares_construction
SquareFacts.LatticeConstructions.wideStripOddGapSumLower
SquareFacts.LatticeConstructions.wideStripEvenGapSumLower
SquareFacts.LatticeConstructions.wideStripOddGapThreshold_simplify
SquareFacts.LatticeConstructions.wideStripEvenGapThreshold_simplify
SquareFacts.LatticeConstructions.wideStripOddGapThresholdLower
SquareFacts.LatticeConstructions.wideStripEvenGapThresholdLower
SquareFacts.LatticeConstructions.wideStripOddGapThresholdContradiction
SquareFacts.LatticeConstructions.wideStripEvenGapThresholdContradiction
SquareFacts.LatticeConstructions.twoColumnOddChain_openUnitSquares_construction
SquareFacts.LatticeConstructions.cornerCenterFive_openUnitSquares_construction
```

## Continuation notes

The first center-bound theorem is complete.  The remaining formalization work is
to continue pulling named results from the TeX chapters into Lean, starting with
the elementary obstruction and construction lemmas that later atlas statements
reuse.

1. Keep `doc/chapters/center_bound.tex` aligned with theorem names and proof
   structure as Lean files are reorganized.
2. Optionally shorten or refactor the long measure-decomposition proofs in
   `SquareFacts/RotatedSquare.lean`.
3. Continue formalizing `doc/chapters/nmax_two_obstructions.tex`; the
   elementary coordinate estimates and the reduction of the `1 x s` obstruction
   and the area-diameter, diagonal-sensitive, and wide-strip sheared-threshold
   upper obstructions to the center-area input are checked.  The
   diagonal-sensitive reduction is stated in squared-coordinate form without a
   separate diagonal-domain hypothesis; its squared obtuse estimate is vacuous
   outside that range.  The `r = 1` two-column construction used for the
   construction half of the wide-strip
   sheared threshold is also checked.  The scalar inequalities used by the
   first two chord lemmas are checked, and the normalized vertical open-square
   forms of the short-offset and offset chord lemmas are packaged.  The
   short-offset package now includes the closed endpoint hypothesis
   `|x| <= (sqrt 2 - 1) / 2` for the transported foot-containing unit interval
   and its arbitrary-orientation endpoint-distance consequences, including the
   endpoint-dot, middle-angle, ordered-rectangle, and area wrappers.  It also
   checks the width-`tau` ordered-triple endpoint-distance core used in the
   exact very-narrow strip proof, the rectangle-diagonal endpoint upper bound,
   the ordered one-dimensional interval-packing count, the ordering of disjoint
   intervals from sorted marked foot parameters, the finite sorting wrapper for
   unordered middle intervals, and the final `n - 1 <= D` to
   `n <= floor(D) + 1` conversion.  It now also checks the finite
   line-parameter bridge that turns a common endpoint line, pairwise square
   disjointness, endpoint half-chords, and unordered middle intervals into
   `k + 1 <= ell`, and the closed short-offset assembly that constructs those
   middle intervals from per-square signed-offset and foot-between hypotheses.
   It now proves those per-middle hypotheses from the height-ordered rectangle
   geometry and packages the selected-endpoints cardinality bound
   `k + 2 <= floor(sqrt(w^2+h^2)) + 1`.  The remaining theorem-level work
   there has also been checked at the finite-cardinality level: Lean sorts a
   hypothetical overlarge subfamily by height, chooses the bottom/top endpoint
   centers, enumerates the middle centers between them, and feeds the induced
   order and pairwise-disjointness data into the selected-endpoints theorem.
   The project-level `N_max` presentation for finite packings is now explicit
   as `NmaxLowerWitness`, `NmaxUpperBound`, and `NmaxValue`; the full
   very-narrow equality is checked as `nmaxValue_very_narrow_strip`, using the
   diagonal-chain construction for the lower bound and the finite-cardinality
   theorem for the upper bound.  The
   offset chord package remains strict
   where the open-square model requires it.  The
   construction chapter now has checked
   versions of the diagonal chain, side-midpoint three-center seed,
   alternating 45-degree chain, alternating-axis zigzag certificate,
   layered square-axis row certificate, the seven-square layered-row corollary
   in both side orders, the small 45-degree layered-square table, rectangular
   sheared grid, its side-interchanged wide-strip specialization, four- and
   six-square sheared-grid corollaries, general two-column odd-chain
   construction, the two-corner construction for the `n = 2` exact wide-strip
   lower threshold, five-square corner-centre construction, and tiled
   corner-centre construction.  The paired-gap summation and threshold-form
   parity simplifications, including the contradiction form from a total span
   bound, used in the exact wide sheared-strip band upper bound, the
   adjacent-gap and consecutive-triple geometric estimates feeding that
   summation, the ordered-span calculation used in the exact four-square
   sheared upper bound, the conditional ordered-center no-four reduction below
   the four-square threshold, Nat-indexed odd/even ordered-center bridges
   for the exact wide-strip upper summation, the unordered fixed five- and
   six-center wrappers obtained by sorting named centers by height, and the
   general unordered finite odd/even threshold cardinality wrappers obtained by
   sorting an arbitrary embedded finite subfamily are also checked.  The
   rational-offset layered-row family is checked up to an explicit bounding-box
   containment hypothesis, exact center count, and unsheared endpoint-coordinate
   simplification, including scalar height-numerator bounds, translated
   coordinate formulas, the width-side interval bound, conditional
   endpoint-controlled rectangle containment, and the corresponding unsheared
   endpoint-controlled construction theorem.  The exact four-square upper
   finite-cardinality wrapper is now checked as well.  Apart from these checked
   chord, offset-chord, four-square upper, and exact wide-strip upper pieces,
   the rational-offset unconditional/general height/full bounding-box span
   calculation and the arbitrary-orientation compact branch of the quoted
   center-area lemma remain TeX-only.  Lean now
   reduces that compact branch to the normalized case with the chosen central
   square axis-aligned at the origin and the two outside squares still allowed
   arbitrary orientations, retaining the two origin-distance `< 2` hypotheses
   from the actual compact branch rather than asking for a stronger normalized
   statement.  It also checks that arbitrary disjoint rotated outside squares do
   not automatically lie beyond one side-supporting line of the normalized
   central square, so the remaining compact branch still needs a real
   contact/sliding or direct rotated-contact estimate.  Lean now also proves
   the converse to the sharp side-support bounds: lying beyond a side is
   equivalent to the corresponding center coordinate being at least the
   projected half-width `(|c| + |s|) / 2` past that supporting line.  Thus the
   central-crossing alternative is formalized as a strict box condition on the
   outside center relative to these four sharp support thresholds.  Lean now
   also names the remaining normalized compact branch:
   `CentralCrossingCompactBranch` is the case where at least one outside square
   is central-crossing, and it proves that this branch is equivalent to the full
   normalized central compact branch because the side-supported complement is
   already checked.  Lean further unpacks central crossing as genuine projection
   crossing of all four supporting lines, and combines it with disjointness from
   the normalized central square to place the center in the strict support box
   but outside the central open square; Lean packages the latter as the four
   explicit coordinate cases `x >= 1 / 2`, `x <= -1 / 2`, `y >= 1 / 2`, or
   `y <= -1 / 2`.  Lean then uses reflection, coordinate swap, and interchange
   of the two outside squares to reduce this residual branch to
   `UpperRightCentralCrossingCompactBranch`: the representative case where the
   first outside square is central-crossing and its center satisfies
   `x >= 1 / 2` and `0 <= y`.  In that representative Lean now also packages
   the scalar center constraints `1 <= x^2 + y^2 < 2`, the strict support-box
   inequalities, and the overhang bounds `2*x - 1 < |c| + |s|` and
   `2*y - 1 < |c| + |s|`.  It also proves the first contact-direction fact for
   this representative: any unit support-function separator between the
   normalized central square and the crossing square points northeast.  This
   separator-direction fact is now also checked in all four closed quadrants:
   northeast for nonnegative coordinates, northwest for `x <= 0 <= y`,
   southeast for `y <= 0 <= x`, and southwest for nonpositive coordinates.
   Each non-first-quadrant form is obtained by reflecting the first-quadrant
   theorem, so the formal proof does not add a new geometric assumption.
   In the same upper-right representative, Lean now also discharges the
   side-supported subcases where the second outside square lies beyond the left
   or lower side of the normalized central square: the compact annulus for the
   crossing center and non-obtuseness at the origin already force the
   determinant-area bound.  The remaining upper-right work is therefore still
   real, but it no longer includes those two side-supported positions for the
   second square.  Lean now names this narrowed input as
   `UpperRightCentralCrossingRemainingBranch` and proves that it suffices for
   the old upper-right representative, hence for the full center-area lemma.
   It further splits that narrowed input into two explicit residual targets:
   `UpperRightCentralCrossingRightAboveSideBranch`, where the second square is
   side-supported on the right or above, and
   `UpperRightDoubleCentralCrossingBranch`, where both outside squares are
   central-crossing.  Lean now also discharges the right-supported subcase in
   which the upper-right crossing center still has `B.2 < 1 / 2`: an
   inscribed-disk argument forces `1 <= B.1`, and the checked same-side-right
   determinant estimate applies.  The side-supported residual is therefore
   narrowed to `UpperRightCentralCrossingRightSideHighBranch`, where the
   second square is right-supported and `1 / 2 <= B.2`, together with
   `UpperRightCentralCrossingAboveSideBranch`.  In the double-crossing branch,
   Lean also discharges the
   southwest closed-quadrant placement of the second center: the two annular
   center-distance lower bounds and non-obtuseness at the origin force the
   determinant-area bound.  Thus the double-crossing input is further narrowed
   to `UpperRightDoubleCentralCrossingNonSouthwestBranch`.
   Lean also records rational scalar counterexamples showing
   that the corresponding right- and upper-side-supported placements cannot be
   proved from center annulus, center separation, and non-obtuseness alone;
   those cases must use more of the actual square disjointness or contact
   geometry.
   The recovered
   `three_unit_squares_rectangle.tex` proof sketch follows this intended
   minimal-counterexample and sliding-to-a-corner route, but its side-neighbour
   classification and monotone-sliding determinant steps are not yet justified
   by the formal proof.  The normalized
   fully axis-aligned compact center-area branch is checked by classifying the
   two outside squares into
   supporting-side cases, and the full common-orientation center-area special
   case is checked: the metric branch handles large center distances, while the
   compact branch translates the central square to the origin and transports to
   the axis-aligned branch in shared local coordinates.  For the center-area
   lemma, the
   adjacent-side coordinate gap currently used by the checked extremal branch
   is only a sufficient endpoint of the intended sliding/replacement argument;
   Lean now checks a concrete counterexample showing it is not a direct
   consequence of arbitrary rotated adjacent-side disjointness.  In the compact
   right/upper adjacent branch, Lean now also checks that determinant failure
   alone forces the right-to-upper center displacement to point up and left,
   using the origin-distance bounds rather than a local separating-axis
   hypothesis.  It also now checks the full same-orientation adjacent-side
   subcase in all four reflected positions: the right/upper representative
   branch sign-normalizes an
   arbitrary common displayed orientation and splits the common local-coordinate
   separation into its four signed cases, while the other adjacent positions
   are derived by coordinate reflections.  Some of those cases require the
   absolute-determinant form because the signed determinant need not be
   positive.  It now also checks the arbitrary-orientation right/upper subcase
   where separation occurs along one of the right square's displayed axes and
   the right square's displayed half-width is no larger than the upper square's
   displayed vertical half-width, plus the coordinate-transposed companion
   where separation occurs along one of the upper square's displayed axes under
   the opposite half-width ordering.  All four signed local-coordinate branches
   are strengthened further and packaged by chosen square: if the separation
   reaches the chosen square's own support threshold, no half-width ordering is
   needed.  It also checks that the natural relative-orientation projected
   half-width threshold is sufficient for disjointness, and bridges that
   threshold to these packages when the projected half-width dominates the chosen
   square's central support half-width.  Coordinate reflections now give both
   this relative-projection bridge and the half-width-ordered displayed-axis
   packages for the left/upper, right/lower, and left/lower adjacent side
   positions as well.  Lean also checks the generic
   separating-line step: open rotated squares are convex, so mathlib's
   Hahn-Banach separation theorem gives a strict separating continuous linear
   functional for any two disjoint open rotated squares.  It also checks the
   support-function consequence of such a separator: in the separator's
   nonzero direction, the center displacement is at least the sum of the two
   projected half-widths.  This is also packaged directly from disjointness by
   expanding the abstract linear functional into nonzero scalar coordinate
   coefficients, and then normalized to a unit direction.  In the compact
   right/upper determinant-failure branch, the normalized separator is also
   constrained: it cannot lie in the closed southeast quadrant.  Lean now also
   checks that northeast- and southwest-pointing unit separators already force
   the determinant bound, using the universal `>= 1` lower bound on the sum of
   two projected unit-square half-widths.  Consequently, under determinant
   failure in the sign-normalized right/upper adjacent branch, any supplied unit
   separator must point northwest; this is also packaged directly from
   disjointness as an existential northwest-separator theorem.  Lean also
   isolates the corresponding northwest endpoint: if such a northwest unit
   direction sees the up-left center displacement at least as far as it sees the
   corner vector `(-1, 1)`, then the determinant is already at least `1`.  This
   has now been sharpened to the exact quadratic threshold obtained from the
   determinant sublevel hyperbola
   `(H - X) * (K - Y) = H * K - 1`, again packaged at point level for the
   right/upper branch.  The threshold statement has no separate nonnegativity
   side condition: if the threshold expression is negative, determinant failure
   is already contradictory; this negative-threshold branch is now packaged
   separately as well.  Lean now also packages the point-level disjunctive
   criterion: the northwest support calculation is exactly the disjunction
   between this negative branch and the squared quadratic threshold.  This is
   also specialized to the actual projected half-width sum of the two outside
   squares, removing the abstract support parameter from the point-level
   statement.  Lean now proves this actual-support disjunction for
   arbitrary nonnegative displayed orientations and wires it into the
   right/upper adjacent branch with a supplied northwest separator.  Combining
   this with the disjointness-supplied northwest-separator theorem discharges
   the compact right/upper adjacent subcase from mutual disjointness for
   arbitrary outside orientations, including the corresponding triangle-area
   lower-bound form.  Coordinate reflections give the same arbitrary-orientation
   result for the other three adjacent side positions.  Consequently, Lean now
   also proves the side-supported normalized compact branch for arbitrary
   outside orientations whenever both outside squares are supplied with actual
   supporting sides of the normalized central square: the proof combines the
   checked same-side, opposite-side, and adjacent-side branches.
   The finite-axis results use this to discharge the natural subcase where
   either outside square's southeast-oriented displayed second normal supplies
   the separator: in
   that case the determinant is already at least `1`.  In the right/upper
   representative, Lean also checks both signs of each outside square's displayed
   first-normal threshold, by specializing the northeast and southwest
   unit-separator theorems.  Coordinate-reflected adjacent positions are no
   longer part of this particular finite-axis gap: Lean now proves the
   corresponding first-normal and southeast-oriented second-normal triangle-area
   forms for the left/upper, right/lower, and left/lower side choices, with the
   reflected sign convention on the chosen displayed normal.  The remaining
   finite-axis gap
   is the remaining finite-axis/contact specialization needed to replace that
   arbitrary separating direction by one of the checked
   relative-projection, support-threshold, or half-width-ordered configurations.
   The current scalar audit also identifies a better proof shape for the
   northwest support calculation: after the four-sign split, representative
   cases simplify to explicit ratio inequalities such as the
   `beta * s <= alpha * c`, `alpha * p <= beta * q` case, where the threshold
   expression becomes
   `(alpha * (1 + p - q) + beta * (1 - c + s)) / 2` and the sign hypotheses
   bound `alpha / beta` between the corresponding orientation ratios.  Lean now
   checks all four absolute-value sign simplifications and the corresponding
   ratio lower, upper, or interval bounds.  For the representative interval
   case it also checks the concave-quadratic interpolation step that reduces an
   intermediate ratio to endpoint threshold inequalities.  It also checks the
   orientation cross-order consequences of the two interval sign cases and the
   endpoint-coordinate orders forced by both cross-order directions.  For the
   representative interval it checks both
   same-orientation endpoint inequalities, the horizontal and vertical boundary
   inequalities for the left ratio endpoint, the full left endpoint inequality
   under that cross-order, the full right endpoint inequality under that
   cross-order, and the nonzero-coordinate wrapper that turns the two endpoint
   threshold inequalities into the full squared-threshold conclusion for this
   sign case.  The same-orientation subcase and the whole representative sign
   case, including the zero-coordinate orientation boundaries compatible with
   that sign pattern, are now packaged all the way through that wrapper.  Lean
   also proves both ratio endpoints for the opposite interval sign case under
   the precise positivity hypotheses needed by the disjunctive threshold proof;
   without those positivity hypotheses these endpoint inequalities are false,
   but the false cases are already in the nonpositive-threshold branch.  Lean
   now has the corresponding conditional concavity bridge and packages the
   whole opposite interval, including the zero-coordinate boundary, through the
   original absolute-value threshold disjunction.  For the double-negative
   one-sided sign interval, Lean checks the decreasing-threshold ray from the
   relevant lower endpoint to the zero of the threshold and packages the full
   nonnegative-coordinate absolute-value disjunction.  For the double-positive
   one-sided sign interval, Lean checks the increasing-threshold ray from the
   zero of the threshold to the relevant upper endpoint and packages the full
   nonnegative-coordinate absolute-value disjunction under the ambient
   nonnegative-weight hypothesis `0 <= α` needed by the axis boundary cases.
   The four absolute-value sign branches of the scalar support split are now
   checked and connected to the adjacent-contact center-area argument through
   the arbitrary-orientation side-supported branch.  Lean packages the remaining
   compact center-area work as `CentralCrossingCompactBranch`: after the
   side-supported theorem, this is equivalent to proving the normalized compact
   branch, and it is the case where at least one outside square fails the four
   sharp center-coordinate support inequalities.  The central-crossing outside
   center is now also known to lie outside the central open square, packaged as
   the four coordinate half-plane cases, so future arguments can branch on
   which side of the central closed square contains the center.  The symmetry
   reduction is now checked too: proving the upper-right-center representative
   `UpperRightCentralCrossingCompactBranch` suffices for the full center-area
   lemma, and Lean records the corresponding annular/support-box scalar
   constraints and northeast central-square separator for that upper-right
   center.  The separator statement is now generalized by reflection to all
   four closed quadrants, giving the expected northeast, northwest, southeast,
   or southwest sign pattern for the unit support separator.  The left- and
   lower-side-supported placements of the second outside square in this
   representative are also checked directly by determinant estimates, leaving
   the formally named `UpperRightCentralCrossingRemainingBranch`: the
   right/upper side-supported placements and the genuinely central-crossing
   second-square cases.  Lean now records this as the disjunction of
   `UpperRightCentralCrossingRightAboveSideBranch` and
   `UpperRightDoubleCentralCrossingBranch`, and then removes the southwest
   closed-quadrant second-center case from the latter, leaving
   `UpperRightDoubleCentralCrossingNonSouthwestBranch`.  It also narrows the
   right-supported part of the former: if the crossing center has `B.2 < 1/2`,
   then disjointness from the central square and the inscribed disk inside the
   crossing square force `1 <= B.1`, so the same-side-right estimate closes the
   case.  The side-supported frontier is now the high-right branch
   `UpperRightCentralCrossingRightSideHighBranch` and the above-side branch
   `UpperRightCentralCrossingAboveSideBranch`.  Lean also checks that
   a center-only scalar proof of those right/upper placements is false, via
   explicit rational center configurations with area `< 1 / 2`.
