# Open Questions

This file records exploratory research questions that are in scope for this
project.  The emphasis is the small and medium rectangle regime for unit-square
packings, especially the interaction between exact low-count theorems,
certified computation, and the persistent `N_max`/`S_max` atlases.

## Scope Notes

The center-area obstruction has been imported from the completed
`CenterAreaLemma` Lean project and is no longer listed as an open question.
Remaining questions should treat it as an available geometric theorem, while
still keeping any downstream atlas updates behind explicit opt-in source steps.

Asymptotic wasted-space questions for very large square-in-square packings are
out of scope here.  Classical `s(n)` results remain useful as small-regime
sources for `S_max` and `N_max`, but this repository is not trying to resolve
the large-`n` asymptotic theory.

The atlas boundary still applies.  Any work below that discovers, imports,
searches for, certifies, or recomputes bounds belongs behind an explicit
opt-in source step, not in routine `make atlas` closure.

## Thin-Strip Phase Diagram

Determine the exact behavior of `N_max(w,h)` in thin and moderately thin
rectangles.

The current exact `N_max = 2`, `N_max = 3`, and `N_max = 4` regions suggest a
larger strip-counting theory.  The recurring ingredients are ordered centers,
vertical or oblique chord intervals, parity effects, alternating chains,
two-column constructions, and sheared-grid lower bounds.  The main question is
whether these ingredients assemble into a usable exact formula or finite family
of threshold bands.

Concrete subquestions:

- For fixed small width `w`, what is the exact step function
  `h -> N_max(w,h)`?
- Are the observed odd/even and ordered-center strip obstructions the first
  cases of a uniform theorem?
- Which lower-bound patterns are actually extremal in each width range:
  diagonal chains, alternating `45`-degree chains, two-column chains, sheared
  grids, or mixed motifs?
- Can the experimental larger-count `certify-four-strip` branches be turned
  into theorem families rather than isolated certificates?

Useful next artifacts would be conjectural threshold plots, a table of exact
candidate formulas by width band, and proof templates that separate the
ordering, chord, and scalar-inequality components.

## Threshold Continuity and Jump Obstructions

Resolve whether the one-variable threshold functions
`T_k(a) = min {b : N_max(a,b) >= k}` are continuous for every `k`.

Current theorem status:

- `T_k` is nonincreasing, lower semicontinuous, and right-continuous.
- For each fixed `k`, its graph is semialgebraic over the rationals, so it has
  only finitely many possible discontinuities, all at algebraic widths.
- A discontinuity is equivalent to a positive flat interval and to a
  positive-width global minimizer of horizontal center span that leaves slack
  in its vertical-span cap.
- `T_k` is continuous for `k <= 9`.
- Every `T_k` is continuous on `[0,1]`, with exact formulas on the two strip
  subranges recorded in the book.
- Every possible discontinuity is at a positive integer width, hence at an
  integer width at least `2`.  After a lower-triangular carrier deformation,
  any inactive minimizer has a left-to-right contact component consisting of
  axis-parallel squares on integer-spaced x-layers; all contacts involving
  other orientations have opened.
- Axis-parallel threshold packings cannot produce jumps.  Nor can a point
  satisfying the integer-grid capacity hypothesis
  `k <= (floor(a)+1)(floor(T_k(a))+1)`.
- In the second height band, the two largest arithmetic-excess cases are
  impossible.  Consequently `T_10` can jump only at width `2`.

The general question is still open, now only at integer widths.  The former
book-sized contact-stress development and the atlas jump campaigns did not
prove the required global replacement theorem and did not produce a
counterexample.  They are retained under `continuity-work/` as a research
archive, not as current theorem exposition.  The durable target remains the
exclusion of positive-width inactive minimizers.  Any future proof must be
global enough to replace a locally jammed axis component while preserving or
relocating the positively separated squares around it; continuity of a
lower-count threshold does not by itself keep the replacement in the same
configuration-space component.

The cardinality-minimal unresolved threshold is `T_10`, and its only possible
jump is at width `2` in the third height band.  The current carrier audit
reduces this case to a small family of row and contact types.  If `mu` solves
`1/mu + sqrt(1 - mu^2) = 2` in `(1/sqrt(2), 3/4)`, put
`gamma = sqrt(1 - mu^2)` and
`H_* = 3/2 + 3 mu/2 + gamma/2 = 2.9540412171...`.  The focused target is to
prove that every strict ten-square carrier-normal-form inactive minimizer of
width `2` and height below `3` has height at least `H_*`.  Narrower
ten-square constructions approach this height, so the carrier-frontier bound
would prove continuity of `T_10` at width `2`.

Two tempting promotions of the integer carrier normal form are false.  A
six-square pure-axis spanning component can be an exact strict local width
minimum, so the backbone need not have an arbitrarily small squeeze.  Even a
tangent-rigid spanning backbone does not force the whole packing to satisfy
integer-grid capacity: an exact eight-square rigid ladder in width `3` can be
combined with five positively separated diagonal squares in total height
less than `3`, giving `13 > 4*3` centers.  A different global lattice
construction repacks those `13` squares more tightly, so this is a warning
against local promotion, not a discontinuity.  The coordinates and exact
stress certificates are recorded in
`continuity-work/notes/integer-carrier-normal-form.md`.

The affine-carrier route is now closed as a universal strategy: even the
axis-parallel `2 x 2` grid cannot be squeezed by applying one affine map to
the old squares and then inscribing a new unit square in each affine image.
The contact-aware tilted-grid construction succeeds precisely because it is
not a carrier construction.

The material below this paragraph is a historical work log.  Its conditional
normal forms and numerical runs should not be cited as a resolution of the
question.

<details>
<summary>Archived continuity work log</summary>

Chapter `threshold_continuity` proves the compactness/right-continuity
principle, semialgebraic finiteness of the jump set for each fixed `k`,
continuity for `k <= 9`, two all-`k` exact strip ranges, and several local
squeezing criteria.  The main clean route is now the global center-span squeeze
conjecture: every finite packing with center spans `(a,b)` should be
replaceable, for every `epsilon > 0`, by a packing of the same cardinality with
center spans `(a - delta, b + epsilon)` for some `delta > 0`.  This is stronger
than needed for continuity, but it is the right non-atlas-shaped target: a proof
would settle all `T_k` at once, while a failure would identify a genuinely
horizontally incompressible finite packing.  The center-rectangle convention
removes boundary-clearance issues for the square bodies, but not mutual-contact
issues; even vertical stretching of centers can create overlaps when square
orientations are fixed.  Thus a proof must allow rotations, contact changes, or
a replacement construction rather than relying on fixed-orientation affine
monotonicity.

The disk-center analogue is solved in the chapter: every finite set of centers
with mutual Euclidean distances at least `1` can be squeezed to smaller
horizontal span with arbitrarily small vertical-span increase, by a horizontal
contraction plus an `O(sqrt(t))` vertical perturbation.  Consequently any
counterexample to the square-packing squeeze conjecture must use simultaneous
square-orientation compatibility; it cannot be detected from the inscribed
radius-`1/2` disks alone.
The chapter also records the square-compatible structure of unit-distance
contacts: in each connected component they form a rotated integer-grid pattern,
because a unit-distance square contact forces the joining direction to be a
side-axis direction for both squares and this propagates through the component.
The smallest warning example is the unit equilateral triangle: its vertices are
pairwise distance `1`, but they cannot be centers of three interior-disjoint
unit squares because the three edge directions are not contained in two
perpendicular grid directions.

A related three-square perimeter strengthening remains open and should not be
treated as established.  The tempting claim is that if three
interior-disjoint unit squares have centers `A,B,C`, then
`|A-B| + |B-C| + |C-A| >= 1 + sqrt(5)`, which would strengthen the unit
equilateral obstruction.  A previously considered proof tried to fix one
square and relax the other two centers to points outside its rounded extension
`Q + B(0,1/2)`, with mutual distance at least `1`.  That relaxed statement is
false: for the axis-aligned unit square centered at the origin, the points
`B = (1,a)` and `C = (a,1)` with `a = 1 - 1/sqrt(2)` lie outside the rounded
extension and satisfy `|B-C| = 1`, but
`|B| + |C| + |B-C| = 1 + 2 sqrt(1+a^2) < 1 + sqrt(5)`.  Any valid proof of the
perimeter claim therefore has to use actual square-orientation constraints, or
else the claim itself needs a counterexample.

There is a weaker variational target than the full global squeeze conjecture,
now isolated in the chapter as Conjecture
`conj:no-inactive-width-minimizers`.  If a left jump exists at `a`, with
`b = T_k(a)` and left limit `c > b`, then for every `b < y < c` the threshold
packing at `(a,b)` is a global minimizer of horizontal center span among all
`k`-packings with vertical span at most `y`, but it uses strictly less than the
allowed height.  Conversely, any positive-width inactive minimizer gives a
positive flat interval of `T_k`, and symmetry turns that flat interval into a
left jump at its height.  Thus continuity is equivalent to ruling out
positive-width inactive minimizers of horizontal span under a height cap.  This
looks like the right focused unjamming statement.  The chapter also records a
small order-theoretic warning: closed symmetric upward-closed semialgebraic
sets can have exactly this flat-interval/jump behaviour, so the remaining
argument must use unit-square geometry, not just compactness, symmetry, or
semialgebraicity.  Inactive width minimizers are exactly positive flat
intervals of the threshold function after swapping the rectangle coordinates.
For fixed `k`, these positive flat intervals are finite algebraic features:
their endpoints and constant threshold value are real algebraic.
Consequently their unused height interval must avoid the exact strictly
decreasing strip ranges: its lower endpoint is at least `(sqrt(2)-1)/2`, and
either its upper endpoint is at most `1/sqrt(2)` or its lower endpoint is at
least `1`.  Any such inactive width minimizer must also be horizontally
braced, with overlapping exposed vertical ranges and a contact component
meeting both left-exposed and right-exposed squares.  More generally, inactive
width minimizers are not left-squeezable, so they must fail the finite-order
pathwise, pathwise first-order, linear rotating, and
fixed-orientation infinitesimal squeeze criteria.  They also inherit the
jump-wall local obstruction profile: a non-rising contact, rotating-stress
certificates for all fixed transported-axis choices, and either a spanning
horizontal-lock component or persistent positive potential cycles for every
nonlocked-axis choice.  The support-linear promotion machinery also applies:
at least one left-to-right component must either contain a non-horizontally
locked contact or carry a finite support-linear stress certificate.
Equivalently, inactive width minimizers now satisfy the same pointwise local
obstruction trichotomy as jump-wall packings: pure locked finite stress, no
lock span but persistent positive potential cycles, or coexistence of a lock
span with a mixed left-to-right contact component.  In the forest case this
collapses further: an inactive minimizer must contain a left-to-right
horizontal-lock path, and each edge on that path is incident to a square with a
horizontal side axis.  A numerical or exact inactive-minimizer candidate would
therefore be a genuine counterexample to continuity, not merely a separate flat
segment phenomenon.

As a direct probe of this formulation, the existing `target/release/tighten-packing`
tool can be run with `--objective width --max-b HEIGHT_PLUS_EPS` on saved
witnesses or generated contact probes.  A small run with height cap
`raw_height + 0.01` squeezed five committed witnesses and nine generated
horizontal-lock/nonlocked-cycle probes, with no failures; for the committed
five-square witness `small-1p48x1p36-n5-tight.json`, the same width objective
still found smaller widths with height allowances `10^-3`, `10^-4`, and
`10^-5`.  A follow-up tiny-cap run on nineteen cases, including committed
witnesses and generated lock/cycle probes, initially left two short-run
failures; rerunning those with four seeds found a smaller width for the
seven-square witness `small-1p97x2p00-n7-tight.json` even at height allowance
`10^-5`, and a much smaller but still positive squeeze for the generated
branching-lock probe.  This is only heuristic evidence, but it supports looking
for a second-order or replacement-packing proof before returning to
contact-branch enumeration.
When using `--max-b` for tiny height caps, the optimizer's grid scale matters:
the cap is rounded up to the chosen grid.  A fine-grid rerun with
`--scale 1000000`, `--objective width`, height cap `raw_height + 10^-5`, and
seed `20260608` squeezed all six representative committed witnesses tested:
`small-1p48x1p36-n5-tight.json`, `small-1p47x1p37-n5-tight.json`,
`small-1p97x2p00-n7-tight.json`, `small-1p76x1p78-n6-tight.json`,
`small-1p31x1p98-n6-tight.json`, and `thin-0p82x4p94-n9-tight.json`.  The
width decreases ranged from about `0.0014` to `0.0146`, with valid outputs
inside the fine height caps.  This does not certify the absence of inactive
minimizers, but it is a useful sanity check that the committed witnesses are
not even numerically close to the variational obstruction.
The opt-in helper `scripts/probe_inactive_width_minimizers.py` now wraps this
diagnostic for saved witness files, using actual center span rather than the
declared rounded rectangle dimensions when setting the height cap.  Its output
belongs under `build/` and should be treated as exploratory evidence only, not
as a witness import or atlas source step.
A full short pass over all \(80\) committed `witnesses/candidates/*.json` with
`--epsilon 1e-5 --seconds 1 --seed 20260609 --scale 1000000 --summary-only`
squeezed \(69\) witnesses and left \(11\) short-run non-squeezed cases.  Rerunning
those \(11\) with `--seconds 4` and seeds `20260608`, `20260610`, and
`20260611` squeezed \(8\) more.  A deeper rerun of the remaining three with
`--seconds 10`, seeds `20260612..20260614`, and caps `10^-5` and `10^-4`
squeezed `small-0p35x1p97-n3-tight.json`, leaving only
`small-0p98x1p23-n4-tight.json` and `small-1p42x1p96-n6-tight.json` unsqueezed
by this optimizer probe.  These last two are not local obstruction candidates:
`threshold_squeeze_lp.py --show-potential-cycle --show-vertical-stretch
--show-affine` classifies the former as rotating-all-active, vertical-stretch,
and affine squeezable, and the latter as having width slack.  Thus none of the
committed witnesses currently gives numerical evidence for an inactive width
minimizer.

The finite-order local problem is complete in the
following sense: continuity at a point is equivalent to the existence of one
threshold-realizing packing with horizontal slack or a finite-order pathwise
squeeze.  A counterexample is now forced into a narrow shape: it must have a
genuine left jump, every packing along the jump wall must have full horizontal
span with overlapping exposed vertical ranges, and each such packing must
contain a contact-graph component meeting both exposed sides.  At a
positive-height threshold corner, every threshold-realizing packing must also
have a contact-graph component meeting its bottom-exposed and top-exposed
squares, so a positive-height jump corner is contact-braced in both coordinate
directions.  On compact subintervals of the jump wall, semialgebraic selection
reduces the wall to finitely many labelled real-analytic packing branches
after refining by the finite exposed-set and side-axis margin patterns used by
the local squeezing tests.  Symmetry
also forces a jump at `a` with `b = T_k(a)` and left limit `c > b` to create a
flat shelf `T_k(y) = a` for every `b <= y < c`, while the open lower-left box
`x < a, y < c` remains `k`-free.  That shelf cannot straddle the diagonal:
either `a <= b` or `c <= a`.  In particular the shelf cannot cross the
exact-strip ranges, and every rotated-lattice capacity must satisfy
`ceil(a sqrt(D)) ceil(c sqrt(D)) <= D(k - 1)` for `D = p^2 + q^2`; the
integer-grid case is `k > ceil(a) ceil(c)`.  The exact sampled-coset variant
also bounds the largest actual coset in each finite sampled lattice window.
The whole shelf must stay under the diagonal-chain envelope
`c <= sqrt((k - 1)^2 - a^2)`.  It must also stay below every construction
envelope coming from the alternating-chain, odd two-column, tiled corner-center,
and rectangular sheared-grid families; more generally, any continuous
lower-bound envelope for `k` centers immediately gives such a shelf
obstruction.  In the limiting equality case this becomes a direct no-jump
criterion: any construction family that approaches `(a, T_k(a))` from the left
proves left-continuity at `a`.  Stacked boundary rows and separated sums give
recursive versions of this obstruction, turning lower-count threshold
information into necessary conditions for a higher-count shelf.  That spanning
component must fail the
finite-order pathwise, linear rotating, and fixed-orientation infinitesimal
squeezing tests.  It must also contain a non-rising contact: a contact for
which every tight separating axis fails to open under the vertical-stretch
squeeze.  Its horizontal-lock subgraph must either span from the left-exposed
side to the right-exposed side, or the remaining nonlocked contacts must force
a positive cycle in the vertical-velocity potential system.  On a refined
analytic branch with no horizontal-lock span, this is a fixed finite
obstruction: for every fixed choice of nonhorizontal tight axes on the
nonlocked contacts, one directed potential cycle has positive total weight
throughout the branch.  In particular, without a horizontal-lock span, every
fixed choice of nonhorizontal tight axes on the nonlocked contacts must first
produce a directed potential cycle, so the nonlocked contacts must contain a
cycle crossing the `L`/`R`/`0` exposure labels of the horizontal-lock
components; in the forest case this reduces to a left-to-right horizontal-lock
path, with every locked edge incident to an axis-parallel square.  At a
positive-height threshold corner with contact graph a forest, the same packing
must also contain an ordinary contact path from bottom-exposed to top-exposed
squares.  Isolated monotone
projection-touching chains are now false obstructions: a tilted square can be
rotated to reduce its horizontal support radius while preserving the chain,
while an all-axis chain can be squeezed by a small rigid rotation.  More
generally, an isolated signed horizontal-lock path squeezes whenever a
support-radius perturbation with nonzero endpoint coefficient can reduce the
endpoint span.  Thus a remaining
horizontal-lock obstruction must first fail the support-linear graph squeeze
on its locked component.  Such a failure now has a finite support-linear
Farkas certificate.  In the path case the support-linear LP is now exactly
classified: positive coefficients can fail only at horizontally axis-parallel
squares, while negative coefficients can fail only at horizontal-axis or
maximal-support squares.  If the same path also survives the more flexible
geometric coefficient squeeze, the negative-coefficient horizontal-axis
endpoint is removed, so negative coefficients must have maximal horizontal
support.  Any remaining path or tree obstruction therefore has to be either an
attachment/cycle compatibility obstruction or a higher-order false obstruction
that is invisible to the support-linear LP.

The same promotion has also been pushed up from paths to whole horizontally
locked components: if every left-to-right isolated locked component satisfies
the support-linear graph squeeze, and all other contact components fail to
span left-to-right, then the whole packing is left-squeezable.  Thus a
jump-wall packing must contain a left-to-right component that either has a
non-horizontal contact or is support-linear infeasible.  In the pure locked
case the infeasibility is finite: the component carries a support-linear
Farkas certificate supported on locked-edge equations, support constraints,
and exposed-contraction inequalities.  The remaining local
obstruction has therefore split into a mixed-contact geometry problem and a
finite support-linear-stress problem.  Combining this with the horizontal-lock
potential criterion gives a sharper
three-way local obstruction: a pure locked spanning component with a finite
support-linear stress, no horizontal-lock span but a persistent positive
potential cycle for every nonhorizontal-axis choice, or coexistence of a
horizontal-lock span with a left-to-right mixed contact component.  On each
analytic jump-wall branch, after finite refinement, these same alternatives can
be made with fixed labelled components, fixed admissible axis choices, and
fixed positive potential cycles.  In the pure locked branch, the Farkas
multipliers themselves can be selected semialgebraically and analytically with
fixed support after further finite refinement.  If the pure locked component
is a simple path, this already forces the path coefficients to sit at support
endpoints throughout the branch: positive coefficients only at horizontal-axis
squares, and negative coefficients only at horizontal-axis or maximal-support
squares.  Under the isolated-promotion hypotheses, the negative-coefficient
horizontal-axis option is also removed, so the whole branch is
coefficient-extreme.

There is one useful promotion from isolated chains to whole packings: if an
isolated signed locked path supplies a left-exposed and a right-exposed square,
and every remaining nonpath contact component fails to span from the left side
to the right side, then a coefficient squeeze of the path squeezes the whole
packing.  Consequently a jump-wall packing can contain such an isolated
globally spanning path only in the coefficient-extreme case.  More generally,
if all left-to-right contact components are disjoint isolated signed paths
removed by the coefficient squeeze, then squeezing all of them at once squeezes
the whole packing.  Thus any jump-wall packing must contain at least one
left-to-right spanning component that is not of this isolated
coefficient-squeezable path type.

The current proof strategy should therefore not be to enumerate contact graphs
one at a time.  The forest/simple-path subcase already shows why this would
become another atlas-chasing problem: a left-to-right locked path and a
bottom-to-top bracing path can coexist in one contact path, and the isolated
chain squeeze lemmas still do not automatically become whole-packing squeezes
once attachments or a nonsqueezable left-to-right spanning component is
present.  The more promising target is a structural theorem about the
certificates themselves.  Either a support-linear stress on a locked path/tree
should force a recognizable higher-order false obstruction, such as an
axis-parallel row/branch/cycle that is removed by a tilted-grid or
replacement-packing argument, or it should give a genuinely new local rigidity
mechanism.  In the latter case the certificate, together with the algebraic
active-type branch reduction, would be a much smaller object to search for
than a full contact atlas.

The diagnostic script now reports index-free support-linear certificate
profiles.  In two bounded support-preserving all-axis lock probes, the simple
path and branching cases produced the same profile:
`axis-fixed-ge:3,contract:1,edge-ge:2`.  The commands
`--branching-horizontal-lock-probes --preserve-lock-row-support --k-min 5
--k-max 10 --seed 20260633 --candidate-limit 20 --candidate-axis-choice-limit
0 --max-axis-choices 1000 --max-obstructions 0` and
`--horizontal-lock-probes --horizontal-lock-row-length 3
--preserve-lock-row-support --k-min 8 --k-max 11 --seed 20260620
--candidate-limit 20 --candidate-axis-choice-limit 0 --max-axis-choices 0
--max-obstructions 0` both gave this profile on all \(20\) collected
support-linear obstructions.  This is evidence that the all-axis row and
all-axis branch are manifestations of the same small dual obstruction, rather
than independent cases.

Two fresh bounded probes after the inactive-minimizer forest reduction gave no
new obstruction type.  The support-preserving locked-row command
`--horizontal-lock-probes --horizontal-lock-row-length 3
--preserve-lock-row-support --trials 200 --k-min 6 --k-max 10 --seed 20260661
--candidate-limit 30 --candidate-axis-choice-limit 0 --max-axis-choices 1000
--max-obstructions 0` collected \(30\) jump-wall-shaped candidates; all \(30\)
had a spanning all-axis locked path, were coefficient-extreme, had the same
`axis-fixed-ge:3,contract:1,edge-ge:2` support-linear profile, and failed the
grid-capacity necessary condition for a jump.  The complementary
`--nonlocked-cycle-probes --nonlocked-cycle-size 4 --trials 300 --k-min 6
--k-max 10 --seed 20260662 --candidate-limit 30
--candidate-axis-choice-limit 0 --max-axis-choices 1000 --max-obstructions 0`
run collected \(30\) candidates with no horizontal locks; all \(30\) were
removed by the rotating and horizontal-lock-potential tests, and again all
failed the grid-capacity necessary condition.  These are only bounded negative
diagnostics, but they support treating the all-axis lock stress and the
nonlocked-cycle branch as separate filters rather than as a promising combined
counterexample mechanism.
A later five-cycle no-lock probe,
`--nonlocked-cycle-probes --nonlocked-cycle-size 5 --trials 1200 --k-min 6
--k-max 12 --seed 20260606 --candidate-limit 120 --max-axis-choices 300000
--max-obstructions 0`, found \(66\) jump-wall-shaped candidates.  All \(66\)
were rotating-all-active-squeezable, potential-cycle-squeezable, and
potential-graph-acyclic-squeezable, and all \(66\) failed both the threshold
profile and scalar grid-capacity jump tests.  This adds a second five-cycle
sample with no evidence for the persistent positive-potential-cycle branch.

A jump point must also beat the
integer-grid capacity of the floored rectangle:
`k > (floor(a) + 1)(floor(T_k(a)) + 1)`, and the global center bound must
exceed that floored-grid capacity by at least one.  Equivalently, writing
`a = q + alpha` and `T_k(a) = r + beta`, with fractional parts
`0 <= alpha,beta < 1`, a jump must satisfy
`alpha(r + 1) + beta(q + 1) + alpha beta >= 1`.  In particular, a threshold
packing in which all squares are axis-parallel is ruled out, because it can be
replaced by a finite integer-grid pattern and then tilted from the left.  There
is now also a left-limit version: if `b = T_k(a)` and
`c = lim_{x -> a-} T_k(x) > b`, then any jump must satisfy
`(a + 1)(b + 1) >= 1 + ceil(a) ceil(c)`, and more generally the same
one-unit excess over each rotated-lattice lower-left capacity.  Eliminating
the unknown `c` gives the pointwise necessary condition
`(a + 1)(b + 1) >= 1 + ceil(ceil(a sqrt(D)) (floor(b sqrt(D)) + 1) / D)` for
every `D = p^2 + q^2`.  The exact sampled-coset obstruction has the analogous
pointwise form with `floor(b sqrt(D))` replacing `ceil(c sqrt(D)) - 1` in the
finite grid height.  The diagnostic script `scripts/threshold_squeeze_lp.py`
implements the finite LP check for the linear rotating test on saved witness
files; with
`--show-potential-cycle` it also reports the horizontal-lock potential-cycle
filter.  The companion `--show-potential-cycle-details` flag prints one fixed
transported-axis choice and positive directed cycle when that obstruction is
available.  With `--show-vertical-stretch` it reports the fixed-orientation
vertical-stretch filter, and with `--show-affine` it reports the two-parameter
fixed-orientation affine-squeeze filter.

Concrete subquestions:

- Is the global center-span squeeze conjecture true?  If it is false, what is
  the smallest horizontally incompressible packing, and can it be promoted to an
  actual discontinuity of some `T_k`?
- Can positive-width inactive minimizers of horizontal center span under a
  height cap be ruled out directly, perhaps by a second-order unjamming or
  replacement-packing argument?
- Does every threshold point admit at least one threshold-realizing packing
  with horizontal slack or a finite-order pathwise squeeze?
- Can failure of the rotating-squeeze LP be converted, via Farkas duality, into
  a useful contact-stress certificate for possible jump walls?
- Which first-order obstructions are false obstructions of the same kind as
  horizontal rows and finite grids, where a quadratic or tilted deformation
  removes the apparent jump?
- Can targeted searches for left-to-right contact components find a realizable
  packing that fails the LP obstruction and is not explained by a known
  higher-order squeeze?
- Can the fixed contact-type branch reduction be turned into a finite-order
  squeeze on each remaining obstruction type, especially the two cases of a
  spanning horizontal-lock component or a persistent positive potential cycle?

Useful next artifacts would be a geometric interpretation of the Farkas stress
certificates produced by `scripts/threshold_squeeze_lp.py`, a library of
second-order squeeze lemmas for common false obstructions, and a reproducible
search report for small contact graphs that survive the current LP filter.
The scalar companion `scripts/threshold_jump_shelf_scan.py` now records the
lower-left shelf scan separately from the contact-graph search.  Its default
sampled run applies the exact-strip, center-bound, pointwise rotated-lattice
excess, pointwise exact sampled-coset, rotated-lattice lower-left, exact
sampled-coset lower-left, diagonal-chain, alternating-chain, odd two-column,
tiled corner-center, half-tiled corner-center, rectangular sheared-grid, and
bounded alternating-axis zigzag obstructions in both rectangle orientations,
together with the diagonal shelf position, exact small thresholds for `k <= 3`
and the proved four-center construction curve inside the recursive filters,
the ordered small-block lower bound from the exact thresholds for `k <= 3`,
the middle-line chord strip lower bound, and the endpoint-line chord strip
lower bound at the threshold point and along the symmetric shelf, the
recursive stacked-boundary obstruction, and the catalogued finite layered-row
construction points, to possible `(a,c)` shelf corners.  The bounded zigzag
filter checks
`1 <= p,q <= 20` and up to four extra gaps by default.  The opt-in
`--atlas-lower-points atlas/bounds.csv` filter reads the persisted `N_max`
atlas lower bounds as additional point obstructions; this is a read-only
diagnostic, not an atlas closure or source-update step.  It separates shelf
points already contradicted by committed lower-bound data from points that
still need a continuous construction envelope or local squeezing argument.
After adding the pointwise rotated-lattice excess and pointwise exact
sampled-coset filters, the bounded command `--k-min 5 --k-max 10 --samples 24
--max-side 5 --rotated-d-max 80 --exact-coset-d-max 20 --max-examples 2
--reason-limit 8` ran successfully.  The rejection reason
`no-threshold-b-survives-pointwise-tests` accounted for many sampled shelf
corners in every tested count, from \(525\) of \(2304\) samples at \(k=10\) to
\(695\) of \(2304\) samples at \(k=6\), while leaving a small survivor set for
the other scalar envelopes to profile.
A small random shelf scan with
`--k-min 5 --k-max 8 --random-samples 2000 --seed 20260606 --max-side 5
--rotated-d-max 65 --exact-coset-d-max 65 --recursive-separated-samples 8
--layered-row-max-count 8 --layered-row-max-rows 3
--layered-row-max-length 5 --layered-row-angle-samples 16
--axis-zigzag-direction-max 4` left \(9,18,25,23\) sampled survivors for
\(k=5,6,7,8\), respectively.  The nearest-envelope summaries again put the
survivors near the diagonal-chain, tiled corner-center, half-tiled
corner-center, and endpoint-height envelopes, with no new broad survivor
regime.
The half-tiled corner-center construction extends the tiled corner-center
envelope to parity-matching half-grid subrectangles; it is now a direct scalar
filter and is also available to the recursive stacked-boundary helper.
The opt-in
`--recursive-separated-samples` filter samples the
separated-sum obstruction but did not introduce a `recursive-separated-sum`
rejection in the bounded run
`--k-min 5 --k-max 12 --samples 30 --recursive-separated-samples 8`; the
larger run
`--k-min 5 --k-max 16 --samples 80 --recursive-separated-samples 12`
likewise produced no separated-sum rejections.  With
the generated layered-row point sampler enabled, the bounded run with
`--k-min 5 --k-max 12 --samples 30`, `--layered-row-max-count 12`,
`--layered-row-max-rows 4`, `--layered-row-max-length 5`,
`--layered-row-angle-samples 12`, and `--layered-row-offset-denominator 3`
produced no additional rejections beyond the current filters.  With
`--k-min 5 --k-max 16 --samples 80 --max-examples 0 --reason-limit 0`, the
endpoint-line chord lower bound accounts for between 9676 and 11,425
rejections for each fixed `k`, the middle-line chord lower bound accounts for
between 1375 and 2460 more, the ordered small-block lower bound accounts for
between 2107 and 3995 more, and the half-tiled corner-center filter accounts
for 2514 rejections after the earlier tiled and lattice filters, including
418 at `k = 9`.  The bounded alternating-axis zigzag filter, now applied in
both orientations, adds 1157 more rejections, including 299 at `k = 5`, 290
at `k = 7`, and 266 at `k = 9`.  The stacked-boundary filter accounts for
116 additional rejections after the earlier scalar filters.  At this
resolution, sampled survivors remain for every `5 <= k <= 16`, ranging from
146 at `k = 5` to 456 at `k = 16`.  The survivors should be read
as a to-do list for sharper lower
envelopes or local squeezing, not as candidate discontinuities.
The survivor-profile output groups survivors by exact-strip band, diagonal
side, and floor box.  In the same run, the remaining scalar gaps split into
two visible regimes: for `5 <= k <= 9`, survivors still touch the thin
transition band `tau < side < 1/sqrt(2)`, while for `12 <= k <= 16` all
sampled survivors are broad-broad profiles with both sides greater than `1`.
At `k = 5`, the two largest displayed profiles have 45 points each: one with
`a` broad, `c` in the thin transition, `c < a`, and floor box `(3,0)`, and
the symmetric one with floor box `(0,3)`.
The nearest minimal-count tiled-profile output is even more structured: all
`k = 5` survivors are closest to the `(1,1)` five-center corner-center
ellipse; `k = 6..8` are split between `(1,2)` and `(2,1)` eight-center
patterns; `k = 9..11` are split between `(1,3)` and `(3,1)` eleven-center
patterns; `k = 12,13` are all closest to the `(2,2)` thirteen-center pattern;
`k = 14` is split between `(1,4)` and `(4,1)`; and `k = 15,16` is split
between `(1,5)` and `(5,1)`.  This makes a sharper next proof target:
understand whether the tiled corner-center envelope can be strengthened, or
combined with the shelf/contact constraints, near its minimal pattern for the
requested `k`.
The corresponding half-tiled profile output gives a second short list rather
than a diffuse set: at `k = 5` the closest minimal half-tiled profiles are
`(I,J) = (4,1)`, `(2,2)`, and `(1,4)`; at `k = 13` they are mainly the
balanced `(4,4)` profile plus the long strips `(1,12)` and `(12,1)`; and at
`k = 16` they are mainly `(3,7)` and `(7,3)`.  This suggests looking for a
strengthening of the parity-grid envelope or a contact/shelf argument tied to
these few near-miss half-tiled patterns.
The scanner also has a nearest-scalar-envelope profile.  It compares survivor
slacks against the endpoint-height, symmetric endpoint-height, diagonal-chain,
tiled corner-center, and half-tiled corner-center inequalities.  The slack
units are mixed, so this is only a prioritization diagnostic, but it is useful:
in the no-atlas deterministic run, most survivors are nearest to the half-tiled
corner-center envelope, including all `k = 12` and `k = 15` survivors and
424/456 survivors at `k = 16`.  At `k = 5`, however, the symmetric zigzag
filter makes the diagonal-chain side dominant: the no-atlas split is 82
diagonal-nearest and 52 half-tiled-nearest; with atlas lower points, the
remaining 130 samples are mainly 82 diagonal-nearest and 38 half-tiled-nearest.
This separates the smallest unresolved case into two concrete subproblems:
sharpen the now-dominant five-center transition-strip diagonal obstruction,
and sharpen the smaller parity-grid corner-center envelope near its half-tiled
boundary.
For `k = 5`, the optional atlas-lower scan leaves only 130 sampled survivors.
They split into 90 broad/thin points near the five-center transition strip
just below `1/sqrt(2)` and 40 broad/broad points near the five-square
corner-center ellipse.  The Lean `WideStrip` bridge confirms the exact
five-center wide-strip threshold for `1/sqrt(2) <= w < 1`, so the broad/thin
survivors are not a missing citation to the wide-strip theorem; they point to
a new transition-strip argument for five centers.
The current theorem-level scalar reduction is sharper than this sampled
description.  Any five-center jump, with `b = T_5(a)` and left limit `c`, must
lie in one of three regimes: broad-broad with `1 < a < 2`,
`1 <= b < c <= 2`, `1/a^2 + 1/c^2 >= 1`, and center-bound excess
`(a + 1)(b + 1) >= 5`; transition/broad with
`tau < a < 1/sqrt(2)`, `4 sqrt(1 - a^2) <= b < c <= 4`, and the odd
two-column, alternating-chain, and half-tiled upper envelopes on `c`; or the
coordinate-opposite broad/transition regime with `tau <= b < c <= 1/sqrt(2)`,
`2 sqrt(2) <= a < 4`, and the corresponding upper envelopes on `a`.  The
transition/broad regime also has the strict ordering `a < b < c`, while the
broad/transition regime has `b < c < a`; in the broad-broad case the shelf
lies on one side of the diagonal and the smaller side of that ordering is at
most `sqrt(2)`.  These restrictions still leave real work: the scalar
envelopes are consistent throughout the transition strip, so closing `k = 5`
requires either a new five-center transition-strip theorem or a local
squeezing argument for the remaining broad-broad corner-center regime.
The existing `certify-four-strip` binary gives a plausible rigorous
computational route for this transition-strip subproblem via its experimental
`--count 5` mode, which attempts to prove `N_max(w,h) <= 4`.  A representative
unresolved-scale check,
`target/release/certify-four-strip --count 5 --width 0.43 --height 3.93 --max-nodes-per-case 50000 --max-depth 80 --json`,
progressed through 1024 of 8192 branch/vertex cases before being stopped as
too long for an interactive run.  Two 128-case shards of the same target
certified successfully:
`--start-case 1 --case-limit 128` certified with 206,480 total nodes, maximum
4,823 nodes in one case, and depth 19; `--start-case 1025 --case-limit 128`
certified with 1,019,696 total nodes, maximum 69,571 nodes in one case, and
depth 27.  A larger resumed campaign with the helper below has now cached
contiguous certified coverage through global case `2980` for this same
`(w,h) = (0.43,3.93)` target.  The hardest certified cases so far all have
vertex pattern `01010`; the largest single-case node counts in the prefix are
7,187,599 at case `2765`, 4,963,105 at `2797`, 4,404,045 at `2757`,
4,345,601 at `2767`, 3,868,639 at `2637`, 3,037,957 at `2799`, and
2,963,823 at `2789`.  A later single-case-shard continuation certified cases
`2817` through `2980`; its largest new case used 176,103 nodes at case `2888`.
The current first uncovered case is `2981`.  This is not yet a proof or atlas
source, but it suggests that a sharded count-five strip-certificate campaign,
with special
handling for a small number of hard branch/vertex cases, could turn the
broad/thin survivor band into rigorous upper-bound evidence.  The helper
`scripts/run_strip_cert_shards.py` wraps this binary in resumable JSON shards;
for example,
`python3 scripts/run_strip_cert_shards.py --count 5 --width 0.43 --height 3.93 --resume-from-coverage --shard-size 1 --max-shards 32 --max-nodes-per-case 5000000 --max-depth 90 --continue-on-unknown`
writes shard files and a summary under `build/strip_cert_shards/`.  When a
shard stops at a non-certified case, the summary records the hard global case,
the certified prefix before that case, the vertex and branch filters, retry
arguments for the isolated case, and merged coverage intervals from all
matching shard JSON files already present in the output directory.
Adding `--atlas-lower-points atlas/bounds.csv` to the same run lowers the
survivor range to 130 through 446, with survivors still present for every
tested `k`.  The profile makes the remaining gaps more precise: after the
symmetric zigzag filter the largest `k = 5` broad/thin profiles remain at 45
samples in each orientation, while the broad-broad `(1,1)` profiles drop from
28 to 20 samples in each orientation with atlas lower points.  For larger `k`
the dominant survivor profiles remain broad-broad floor boxes where isolated
atlas lower points have less explanatory power than a missing continuous
construction envelope or a sharper recursive obstruction.
LP obstruction alone is deliberately not treated as a candidate jump: horizontal
rows and finite integer grids already fail the first-order test, but the
tilted-grid construction in the book squeezes them by a higher-order motion.
The opt-in diagnostic `scripts/search_threshold_contact_trees.py` is a first
piece of that report: with
`--trials 2500 --k-min 5 --k-max 9 --seed 20260606`, it found 2,420
jump-wall-shaped support views of random valid contact trees, all of which were
`rotating-all-active-squeezable`.  With
`--trials 1200 --k-min 5 --k-max 9 --seed 20260607 --double-contact-probability 0.55`,
it found 1,968 jump-wall-shaped support views from components allowing
double-contact placements, again all `rotating-all-active-squeezable`.  A
larger pure-tree run with
`--trials 10000 --k-min 5 --k-max 12 --seed 20260608` found 10,128
jump-wall-shaped support views, all `rotating-all-active-squeezable`.
A focused `k = 5` run
`--trials 2000 --k-min 5 --k-max 5 --seed 20260621 --candidate-limit 80 --max-obstructions 0`
again found 80 jump-wall-shaped candidates, all
`rotating-all-active-squeezable` and all `potential-cycle-squeezable`; 74 were
already `threshold-profile-grid-capacity-no-jump`, with the remaining six
split between the two-direction bracing and vertical-stretch filters.
After adding the horizontal-lock potential-cycle diagnostic, the smaller
deterministic run
`--trials 1000 --k-min 5 --k-max 9 --seed 20260610` found 972
jump-wall-shaped candidates, all `rotating-all-active-squeezable` and all
`potential-cycle-squeezable`; the double-contact run
`--trials 500 --k-min 5 --k-max 9 --seed 20260611 --double-contact-probability 0.55`
found 862 candidates with the same two statuses.  With the newer
fixed-orientation filters, the pure-tree run had 934
`vertical-stretch-squeezable`, 38 `non-rising-contact`, 934
`affine-vertical-stretch-squeezable`, 2 `affine-all-active-squeezable`, and 36
`affine-obstruction` candidates.  The double-contact run had the corresponding
counts 756, 106, 756, 6, and 100.  All affine obstructions in these two runs
were still `rotating-all-active-squeezable`.  The added lock-topology summary
found `lock-topology-no-locks` for all candidates in these same two runs.  The
floored-grid scalar filter found 914/972 and 828/862
`scalar-grid-capacity-no-jump` candidates respectively; the 58 and 34
grid-capacity-excess candidates that remain were still removed by the rotating
and potential-cycle tests.
The ordinary contact-bracing summary further separates positive-height
threshold-corner candidates from horizontal support views: in the pure-tree
run, 78/972 were `contact-brace-horizontal-only` and 894/972 were
`contact-brace-same-component-two-direction`; in the double-contact run, the
corresponding counts were 694/862 and 168/862.
The threshold-profile cross-filter applies the grid-capacity,
two-direction-bracing, vertical-stretch, potential-cycle, and rotating tests
in order.  In the pure-tree run the profile was 914 grid-capacity no-jump
cases, 8 not-two-direction-braced cases, and 50 vertical-stretch squeezable
cases; in the double-contact run it was 828, 10, and 24 respectively.  In the
larger pure-tree run with `--trials 10000 --k-min 5 --k-max 12 --seed
20260608`, the profile was 9514 grid-capacity no-jump cases, 68
not-two-direction-braced cases, 544 vertical-stretch squeezable cases, and 2
potential-cycle squeezable cases.  No sampled random contact-component support
view survived the combined profile.
The targeted nonlocked-cycle probe now accepts `--nonlocked-cycle-size` for
larger unicyclic no-lock bases.  With its default triangular base,
`--nonlocked-cycle-probes --trials 100 --k-min 3 --k-max 3 --seed 17 --candidate-limit 20 --max-axis-choices 100000 --max-obstructions 0`
starts from a genuine three-square contact cycle with no horizontal locks.  It
found 20 jump-wall-shaped candidates, all `lock-topology-no-locks`,
`rotating-all-active-squeezable`, `potential-cycle-squeezable`, and
`potential-choice-some-acyclic-squeeze`; the threshold profile split them into
9 grid-capacity no-jump cases and 11 vertical-stretch squeezable cases.  The
larger attachment run
`--nonlocked-cycle-probes --trials 500 --k-min 5 --k-max 10 --seed 20260703 --candidate-limit 200 --max-axis-choices 200000 --max-obstructions 0`
found 200 candidates, again all no-lock, rotating-squeezable, and
potential-cycle squeezable, and all `potential-choice-some-acyclic-squeeze`; the
profile was 192 grid-capacity no-jump, 4 not-two-direction-braced, and 4
vertical-stretch squeezable.
The minimal four-cycle run
`--nonlocked-cycle-probes --nonlocked-cycle-size 4 --trials 100 --k-min 4 --k-max 4 --seed 2157 --candidate-limit 20 --max-axis-choices 100000 --max-obstructions 0`
found 8 candidates, all no-lock, rotating-squeezable,
potential-cycle-squeezable, `potential-choice-some-acyclic-squeeze`, and
grid-capacity no-jump.  The four-cycle attachment run
`--nonlocked-cycle-probes --nonlocked-cycle-size 4 --trials 800 --k-min 5 --k-max 10 --seed 20260704 --candidate-limit 200 --max-axis-choices 200000 --max-obstructions 0`
found 200 candidates, again all no-lock, rotating-squeezable, and
potential-cycle-squeezable, and all `potential-choice-some-acyclic-squeeze`; the
threshold profile was 198 grid-capacity no-jump and 2 potential-cycle
squeezable.  A remaining positive-cycle obstruction, if it exists, is
therefore more structured than a bare triangular or four-cycle nonlocked
component with generic one-contact attachments: these samples did not force
directed potential cycles for every fixed nonhorizontal axis choice.
The broader classified run
`--double-contact-probability 1.0 --double-contact-attempts 300 --trials 5000 --k-min 6 --k-max 14 --seed 20260710 --candidate-limit 500 --max-axis-choices 500000 --max-obstructions 0`
likewise found 500 candidates, all `potential-choice-some-acyclic-squeeze`;
only 4 passed grid capacity, and all 4 were vertical-stretch squeezable.  The
five-cycle unicyclic run
`--nonlocked-cycle-probes --nonlocked-cycle-size 5 --trials 500 --k-min 6 --k-max 12 --seed 20260711 --candidate-limit 200 --max-axis-choices 200000 --max-obstructions 0`
found 64 candidates, again all `potential-choice-some-acyclic-squeeze` and all
grid-capacity no-jump.
A small fresh four-cycle rerun
`--nonlocked-cycle-probes --nonlocked-cycle-size 4 --trials 80 --k-min 5 --k-max 10 --seed 20260642 --candidate-limit 30 --candidate-axis-choice-limit 0 --max-axis-choices 1000 --max-obstructions 0`
found 20 candidates; all were rotating-all-active-squeezable,
potential-cycle-squeezable, `potential-choice-some-acyclic-squeeze`, and
grid-capacity no-jump.
The same script now has a targeted `--horizontal-lock-probes` mode for exact
horizontal-lock spans.  Broader runs should usually use the
`--candidate-limit` option, because the probe generator deliberately creates
many first-order false obstructions.  The canonical probe
`--horizontal-lock-probes --horizontal-lock-row-length 3 --trials 1 --k-min 5 --k-max 5 --seed 20260612 --max-obstructions 1`
constructs a five-square axis-parallel tree in a `2 x 2` center rectangle and
reports `lp-obstruction`, `potential-cycle-horizontal-lock-span`,
`non-rising-contact`, and `affine-obstruction`.  This is a deliberate false
obstruction, not a candidate jump, because the packing is axis-parallel and is
covered by the tilted-grid/grid-capacity no-jump argument.
The support-preserving exact-lock branch run
`--horizontal-lock-probes --horizontal-lock-row-length 3 --preserve-lock-row-support --trials 300 --k-min 8 --k-max 11 --seed 20260620 --candidate-limit 80 --candidate-axis-choice-limit 0 --max-axis-choices 0`
collected 80 jump-wall-shaped candidates, all with a horizontal-lock span and a
non-rising contact; with fixed-axis enumeration disabled they report
`too-many-axis-choices`.  The new summaries classify all 80 as
`lock-topology-spanning-lock-axis-path` and
`scalar-grid-capacity-no-jump`; the signed path diagnostic classifies the
underlying locked rows as `lock-path-coefficient-extreme`.  A full check of
the first `k = 8` candidate gives an LP obstruction, but its stress certificate
only uses the underlying axis-parallel locked row, and the floored grid
capacity at its dimensions is already 12, so it is not threshold-jump evidence.
The branching variant
`--branching-horizontal-lock-probes --preserve-lock-row-support --trials 200 --k-min 5 --k-max 10 --seed 20260633 --candidate-limit 80 --candidate-axis-choice-limit 0 --max-axis-choices 1000 --max-obstructions 0`
starts from a four-square all-axis branching locked component.  It diagnosed
80 jump-wall-shaped candidates, all `rotating-squeezable`,
`potential-cycle-horizontal-lock-span`, `vertical-stretch-non-rising-contact`,
and `affine-obstruction`, with topology
`lock-topology-spanning-lock-branching-tree`.  The path diagnostic correctly
reports `lock-path-not-simple-path`, while the support-linear diagnostic
reports `support-linear-lock-obstruction` with a finite certificate on the
underlying all-axis branch.  All 80 were still
`scalar-grid-capacity-no-jump`, so simple all-axis branching locks are also
controlled false obstructions under the current threshold-corner filters.
A smaller rerun with seed 20260641 and candidate limit 30 gave the same
profile: all 30 branching-lock candidates were rotating-squeezable,
support-linear lock obstructions with the same certificate profile, and
`scalar-grid-capacity-no-jump`.
The cyclic variant
`--cyclic-horizontal-lock-probes --preserve-lock-row-support --trials 30 --k-min 7 --k-max 8 --seed 20260623 --candidate-limit 20 --max-axis-choices 1000 --max-obstructions 0`
starts from a four-square horizontal-lock cycle rather than a row.  It
diagnosed 20 jump-wall-shaped candidates, all `lp-obstruction`,
`potential-cycle-horizontal-lock-span`, `vertical-stretch-non-rising-contact`,
and `affine-obstruction`, with topology
`lock-topology-spanning-lock-cyclic`.  The support-linear diagnostic reports
all 20 as `support-linear-lock-nonisolated`, because the locked cycle has
additional contacts inside the same component.  All 20 were nevertheless
`scalar-grid-capacity-no-jump`, so these all-axis cyclic locks are another
controlled false obstruction rather than candidate jumps.  Varying the cyclic
vertical step gives the same conclusion in two bounded checks:
`--cyclic-lock-vertical-step 0.8 --preserve-lock-row-support --trials 40 --k-min 7 --k-max 9 --seed 20260713 --candidate-limit 20 --max-axis-choices 1000 --max-obstructions 0`
and
`--cyclic-lock-vertical-step 0.95 --preserve-lock-row-support --trials 40 --k-min 7 --k-max 9 --seed 20260714 --candidate-limit 20 --max-axis-choices 1000 --max-obstructions 0`
each produced 20 jump-wall-shaped candidates, all with the same cyclic
horizontal-lock span, LP/affine/vertical-stretch obstruction statuses, and
all 40 were still `scalar-grid-capacity-no-jump`.
The mixed variant
`--mixed-horizontal-lock-probes --trials 1000 --k-min 7 --k-max 12 --seed 20260616 --candidate-limit 300 --max-obstructions 0`
replaces the exact row by an alternating row of axis-parallel and tilted
squares.  It diagnosed 300 jump-wall-shaped candidates, all
`rotating-all-active-squeezable`, and all 300 had an actual horizontal-lock
span.  All 300 were still
`vertical-stretch-non-rising-contact` and `affine-obstruction`; the new
summaries classify all 300 as `lock-topology-spanning-lock-mixed-path` and
`lock-path-coefficient-squeezable`, and the support-linear diagnostic
classifies them as `support-linear-lock-squeezable`.  The scalar summary
classifies all 300 as `scalar-grid-capacity-no-jump`, so this run separates
the useful rotating, signed-path, and support-linear tests from the weaker
fixed-orientation filters.
The book now also proves that the basic three-square mixed horizontal-lock
path is squeezable, the smallest alternating mixed horizontal-lock cycle is
impossible, and every isolated monotone projection-touching chain or isolated
signed horizontal-lock path with a reducible nonzero endpoint coefficient is a
finite-order false obstruction.  More generally, the support-linear
horizontal-lock graph criterion now turns a feasible support-radius velocity
system on an isolated locked component into an explicit left squeeze, while
an infeasible normalized system carries a finite support-linear Farkas
certificate.  A real jump would need a larger compatibility obstruction than
a single locked row or the minimal mixed cycle, and it must make this
support-linear graph system fail in a way that survives the scalar
threshold-corner filters.
A saved-witness run
`scripts/threshold_squeeze_lp.py witnesses/candidates --summary-only --show-potential-cycle --show-vertical-stretch --show-affine --contact-tolerance 1e-4 --slack-tolerance 1e-6 --max-axis-choices 1000000`
found no LP obstruction: 64 witnesses had width slack, 9 had no near contacts,
and 7 were `rotating-all-active-squeezable`.  The potential-cycle summary was
37 `squeezable`, 39 `no-near-contacts`, and 4
`too-many-potential-axis-choices`.  The vertical-stretch summary was 64
`slack-width`, 9 `no-near-contacts`, 6 `vertical-stretch-squeezable`, and 1
`non-rising-contact`; that survivor was still
`rotating-all-active-squeezable`.  The affine summary was 64 `slack-width`,
9 `no-near-contacts`, 6 `affine-vertical-stretch-squeezable`, and 1
`too-many-affine-axis-choices`.

</details>

## Fractional Center-Packing Deficit

Understand how far `N_max(a,b)` can fall below the global score bound when
`a` and `b` are not integers.

At integer side lengths the score bound is sharp:
`N_max(a,b) = (a + 1)(b + 1)`.  Away from integer sides, the atlas still has
large gaps, especially near the upper-right corner of the current `0 <= a,b <=
5` grid.  This points to a structural small-regime question: what controls the
deficit from the score bound in fractional rectangles?

Concrete subquestions:

- For small `a,b`, when is the score bound sharp after taking the integer
  floor, and when is there a forced deficit?
- Are near-integer rectangles governed mostly by boundary-row constructions,
  contained-packing transfer, or genuinely center-only phenomena?
- Can one-sided boundary rows, stacked boundary rows, separated sums, and
  layered-row constructions be organized into a coherent lower-bound theory?
- What new upper-bound principle would close the largest remaining atlas gaps
  without relying only on cell-by-cell SAT certificates?

This question is deliberately small-regime and atlas-facing.  It is separate
from the large-`n` wasted-space asymptotics for square-in-square packings.

## Area-Floor Rigidity for Contained Packings

Characterize when the elementary area upper bound for `S_max(a,b)` is sharp.

The basic lower bound gives `S_max(a,b) >= floor(a) floor(b)`, while the area
bound gives `S_max(a,b) <= floor(ab)`.  Grid equality explains one sharpness
case, and Nagamochi-style area-floor obstructions plus line-intersection
obstructions explain many failures.  The open question is whether these
principles are shadows of a cleaner rigidity theorem.

Concrete subquestions:

- Is there a practical characterization of the rectangles with
  `S_max(a,b) = floor(ab)` in the small atlas range?
- Beyond the known grid-equality cases, are there sporadic sharp area-floor
  packings, or do all sharp cases come from a finite list of mechanisms?
- Can multi-line chord estimates be made systematic enough to close broad
  families of area-floor targets?
- How should square-in-square threshold data be combined with rectangular
  obstructions without turning the atlas into an unstructured ledger of
  special cases?

A useful short-term target is to keep improving the `s-area-floor-targets`
workflow until it suggests conjectural region descriptions, not just isolated
open cells.

### Historical diagnostics for the former \(s(17)>4.6\) target

The active \(s(17)\) proof project is now documented separately in
`doc/s17_lower_bound_research_state.md`.  Its promoted theorem is the
concrete bound
\[
s(17)>\frac{40\sqrt2+19}{17}+\frac{7}{2000}
     =4.448708382054341291\ldots .
\]
This is an explicit numerical separation, not merely a proof that the
published endpoint bound is strict.  The full aggregate replay passes: it
checks all twelve certificate manifests, 18 classification faces and 6
defects, 25 tube cases, 25 carrier types, 10,339 carrier sets, 4 top cases,
and 468,685 finite rows with zero failures and minimum reserve zero.  Its
minimum Farkas margin is \(2.88604541317\times10^{-11}\).  Compact attainment
makes the displayed inequality strict.  This supersedes the previous
\(31/10000\) deformation theorem.

The new \(T12\) architecture replaces the false unconditional loss by
\(T12\Rightarrow(p_{12}\text{ lost})\lor(p_{13}\text{ lost})\).  In the
singleton-\(p_{13}\) escape, a second correlated certificate makes
\(p_{10}\) lost using the \(p_5,p_9\) exclusions, without an \(L1\)
hypothesis; an orientation guard then supports a midpoint certificate
deleting the co-hit edge \((p_{10},p_{14})\).  Generic defect midpoints delete
each selected tube's endpoint co-hit edge, with the \(R1\) edge
\((p_6,p_{10})\) essential.  The separate certified statements
\(L2+T13\Rightarrow p_{13}\) unused and
\(L1+T12\Rightarrow\neg(9,13)\) supply the other new repairs.  The resulting
exact ledger checks 468,685 rows---263,483 without \(T12\), 102,601 in the
\(p_{13}\)-lost branch, and 102,601 in the singleton escape---with zero
failures and minimum reserve zero.  The corrected v3 \(L2+T13\) certificate
is pinned to increment \(7/2000\) and channel radius \(9/40\); it closes all
512 branches in 98,406 nodes with minimum strict margin
about \(5.8\times10^{-6}\).  A previous uniform-through-\(1/200\) claim
was retired after aggregate validation caught an unjustified monotonic reuse
of a target-specific parameter package.

The present two-channel classification has its first structural ceiling at
increment \(0.0050480663\ldots\).  The old 366,084-row post-outer ledger,
unconditional extra \(T13\) loss, and the claim that \(L1\) is essential to
the \(p_{10}\) escape are historical rather than live proof inputs.  The
material below records still older side-\(4.6\) experiments and dead ends.
Files under `continuity-work/` are historical data sources for those
experiments, not the home or authoritative state of the \(s(17)\) project.

Increment \(7/2000=0.0035\) is the current promoted production rung.  The
difficult \(T12\) endpoint package closes there in 1,209,524 nodes with
minimum strict margin \(2.88604541317\times10^{-11}\).  The next rational
rung \(19/5000=0.0038\) is under read-only audit.  Its complete \(T12\)
stack closes, but the non-\(T12\) packages have not yet been promoted.  The
unchanged shared-translation
relaxation develops strict feasible models near increment \(0.0038647\) and
fails in all four combined branches by \(0.004\).  Thus \(0.004\) requires a
new correlated inequality, not merely more subdivision.

The targeted wall/corner audit for s(17) > 4.6 is now resolved locally; the
full derivations are in [s17-conjectures.tex](s17-conjectures.tex) and the
main exact lemmas are in the computational-atlas chapter.  For centers at
heights 1/2 <= y_1 <= y_2 <= 1/sqrt(2), the near-wall horizontal gap has an
exact two-branch formula, and optimizing it over heights at most 0.7 gives
0.9896927112504717...  The sharp corner-center threshold is
1 + 1/(2 sqrt(2)) = 1.3535533905...: below it a corner contains at most one
center, while at the endpoint an axis square and a 45-degree square attain
equality.

The other proposed local ingredients are negative.  A vertically stacked
axis pair has zero horizontal gap across the proposed first/second-layer
ranges.  A 45-degree square centered midway between two lines has equal chords
of length sqrt(2)-D, so no positive chord-distribution surplus exists; at the
relevant spacing D=0.92, sliding the center realizes every split of the sharp
total in the closed feasible set (the endpoint splits use tangent,
zero-length chords).  The proposed global count also conflated the capacity
of a 3.2 center box with the contained-packing capacity of a 3.2 square:
sixteen axis squares can have all centers farther than 0.7 from the boundary
of the side-4.6 container.  Even after ignoring that error, an actual
eight-square top/bottom boundary packing meets all four-per-band and
one-per-corner caps.  This route therefore needs a joint
boundary-versus-interior completion inequality, not sharper independent local
capacities.

The cell `S_max(4.6,4.6) >= 17` has a particularly informative near-miss.  The
best current search state does not find a valid 17-square contained packing;
instead it produces a 17-square configuration invalid by about `0.01450826`.
Deleting two appendage squares leaves a locked 15-square core with the same
deficit.  A promising upper-bound route is to combine weighted necessary-point
LPs with a local stress certificate for this core: in the observed structured
model, the active contact equations have a positive first-order dual vector at
the observed common tilted angle.  That fixed vector does not cancel center
terms uniformly as the angle varies, so the better certificate target is
angle-parametrized: for each fixed tilted angle in the structured sign chart,
solve a nonnegative stress LP that cancels all center-position coefficients and
normalizes the stress sum to `1`.  On sampled first-quadrant angles this LP is
feasible throughout, and a single 13-contact support extracted at the observed
angle continues to solve the cancellation equations across the sampled
first-quadrant chart.  Its remaining constant term stays negative; bounded
one-dimensional optimization gives a numerical maximum about `-0.01413594`,
while near the observed angle the worst sampled value is about `-0.01449919`,
with equality residuals at numerical roundoff.  After the substitution
`t = tan(theta/2)`, the fitted stress coefficients and objective are
quartic-over-quartic rational functions on `0 <= t <= 1`; coefficient
nonnegativity and denominator positivity pass a whole-interval Bernstein sign
check, and objective negativity passes after splitting the interval in two.
This discovery calculation has now been upgraded to a rigorous theorem.  Only
nine squares occur with nonzero stress, only seven orientations are
controlled, and a joint perturbation proof permits angular error \(3/800\).
The selected pair-row graph is the path
\(0-1-7-8-13-14-12-4-3\), with five selected wall-containment rows; no pair
contact equality or centre-anchor approximation is assumed.  A complementary
global route-overlap ellipse forces either short-route mass or shared
horizontal/vertical contact use, but still does not extract this sign chart.
The remaining challenge is the global reduction: prove that every surviving
packing enters such a certified chart, or generate enough analogous stress
cuts to cover the other low-coverage survivors.

A lower-bound audit over saved `build/search` artifacts gives the current
constructive baseline.  `continuity-work/scripts/audit_s17_nearmiss_candidates.py`
finds `211` saved 17-square placement artifacts, none valid at side `4.6`.
Among nonoverlapping candidates, the smallest translated square side is
`4.67553009360455`, from the Kingbird square-17 family; these candidates are
far from the `4.6` near-miss chart, with anchor RMS distance about `0.175`.
At side `4.6`, the best saved near-miss remains the nonsmooth-pair-ascent
candidate with target violation `0.014508245563070288` and translated bounding
side `4.629016485958189`.  The `95` saved candidates within RMS `0.01` of
that anchor all pass the current core-stress chart test.  Thus the constructive
side currently gives no evidence for `S_max(4.6,4.6) >= 17` outside the same
near-miss basin, and the side-minimizing Kingbird motif appears to be a
separate lower-bound family rather than a near route to side `4.6`.

A contact-changing side-homotopy probe reinforces that separation.  The script
`continuity-work/scripts/chain_s17_side_homotopy.py` starts from a valid
larger-side 17-packing, repeatedly shrinks the containing side, rescales the
centers, and polishes the true fixed-side max-min violation objective without
preserving a contact chart.  From the exact Kingbird import at side
`4.67553009360455`,

```bash
python continuity-work/scripts/chain_s17_side_homotopy.py \
  --start build/search/kingbird-square-17.json \
  --target 4.6 --initial-step 0.002 --min-step 0.0005 \
  --maxiter 600 --jitter-count 2 --jitter-scale 0.006 \
  --seed 2026061404 \
  --out-prefix build/search/s17-side-homotopy-kingbird-import-20260614 \
  --summary-out build/search/s17-side-homotopy-kingbird-import-20260614-summary.json
```

accepts no side-decreasing step.  The attempted sides
`4.67353009360455`, `4.67453009360455`, and `4.67503009360455` polish to
minimum margins `-0.0005151082899905735`, `-0.0002575541449956198`, and
`-0.00012877707249797643`, respectively.  The same probe from the grid-side
`4.68` tightened Kingbird artifact also accepts no shrink down to step
`0.00125`.  This is not a proof of local optimality, but it is a bounded
negative for a nearby contact-changing path from the Kingbird packing toward
side `4.6`.

A short motif-recombination control run also fails to find a competitive
constructive basin.  Running `build/search/motif_recombine_s17.py` with
`8000` random overlays of existing `6..11` square motifs and polishing the top
`8` seeds gives best target violation `0.029903642187949275`, from an
`8+9` layer/contained-campaign overlay, still about twice the known
nonsmooth-pair near-miss violation.  The standard audit output
`build/search/s17-motif-recombine-20260614-nearmiss-audit.json` has
`valid_at_side_count = 0` and `nonoverlapping_count = 0`; the best polished
candidate by violation has translated required side `4.659795773766389` and
anchor RMS distance `0.30693891186622924`, while the smallest translated side
among the run is `4.607035250092322` but still has pair overlap
`0.05442993723563139`.  This suggests that naive two-motif recombination is
not a promising route to `4.6`; a lower-bound attack would need a genuinely
coupled 17-square motif rather than juxtaposed smaller packings.

A sharper weighted-cell formulation now exists for that global reduction.  On
the current refine3 adaptive cells around sampled low-coverage placements, the
pairwise LP relaxation is too weak, but adding the `19` maximal incompatible
family cuts makes the cell relaxation integral.  The resulting LP would beat
the total weighted point mass if every placement outside the represented
low-coverage cells had robust coverage at least about `1.267`; at outside floor
`1.266` it still misses by about `0.0017`, and at `1.267` it clears by about
`0.0053`.  This gives a concrete continuum-cover target for the weighted
necessary-point route: prove the outside floor, or add further low-coverage
cell families until the required floor drops.

The first pair-tightening experiment suggests the padding graph was a major
source of slack.  Locally optimizing borderline cell pairs in the refine4
adaptive set adds `597` incompatibilities and makes the family-cut LP clear
the weighted total at outside floor `1.267`.  A broader refine5 set covers much
more of the finite low-coverage pool but still leaves many sampled placements
below `1.267`; after `8514` tightened pair cuts its LP crosses only near
outside floor `1.337`.  Repeated selected 12-cell skeletons are locally
infeasible, so the next target is small joint-realizability cuts rather than
more whole-skeleton no-good cuts.

The first small-core mining pass found eight locally infeasible 3-cell cores,
then two pair cores and eleven more 3-cell cores from the resulting fractional
LP support.  These cuts only lift the refine5 lower bound at outside floor
`1.267` from `16.6421` to `16.6479`, still far below the total weight
`16.9919`.  This suggests that individual no-good cuts are too local; the next
proof-mining step should aggregate equivalent cell alternatives into
cluster-level realizability cuts.

The binary version of the same refine5 cell relaxation gives a useful
correction: after the mined small-core cuts, the integer optimum at outside
floor `1.267` is still only `16.6482`, and a MILP skeleton-cut loop finds two
more 3-cell cuts before reaching a locally feasible 12-cell skeleton with
objective `16.6612`.  The integer floor profile then crosses near `1.336`.
So the next obstruction is not merely fractional LP splitting; it must either
bound the completion capacity of these feasible 12-cell low-coverage
skeletons or replace the broad cell cover by aggregated cluster variables.

The first finite-pool completion audit supports that direction: the locally
feasible 12-cell skeletons found by the MILP have zero compatible extensions
in the combined sampled pool.  Adding whole-skeleton unextendability cuts does
not move the objective, because near-equivalent variants remain; however, the
unextendable variants share a six-cell core whose sampled extension clique is
only `5` or `6`, far below the `11` needed to complete to `17`.  This points
to small-core or cluster-level completion-capacity cuts as the next concrete
target.

A first high-support capacity miner checks common subsets of size `4` through
`6` across those unextendable skeletons.  It emits `21` sampled completion
cuts, including the four-cell anchor `[104,301,382,401]`, whose extension
clique coloring upper bound is `11 < 13`.  These cuts only move the
outside-floor `1.267` integer objective from `16.66115` to `16.66154`; the MILP
then shifts to a nearby `[102,381]` anchor family.  The next implementation
target is therefore systematic cluster-family discovery, not just one common
core.

A lower-support capacity pass over the shifted family emits another `40`
sampled four-cell completion cuts, but the integer objective remains on the
same `16.66522` plateau.  The next extension-cut run finds more neighboring
unextendable skeletons and local infeasible cores.  This strengthens the case
that the useful abstraction is geometric cluster roles, not individual
cell-index cuts.

The first role-level capacity miner supports that: clustering selected cells by
geometry with radius `0.16`, expanding each role to nearby cells, and cutting
sampled completion capacity over role groups lifts the outside-floor `1.267`
integer objective to `16.67856`; at outside floor `1.33`, the sampled integer
bound slightly exceeds the weighted total.  A new adjacent role plateau remains
with shared core `[73,377,382,499,581,600,601,608]`, so the path is still
proof-mining rather than proof, but role-level cuts are now the most promising
scale.

The next useful abstraction is role-level local-core infeasibility, not just
completion capacity.  A focused second role-capacity pass on the adjacent
plateau emits `20` sampled role-capacity cuts and moves the outside-floor
`1.267` integer objective to `16.71648`.  The new
`continuity-work/scripts/mine_s17_role_core_cuts.py` then clusters repeated
`local_infeasible_milp_core` triples by geometry and expands them to nearby
roles.  Successive sampled role-core cuts over the repeated
`[50/51/52] x [75/76/77/78] x [368/370]`,
`[75/76/77/78] x [268] x [368/370]`,
`[43/45] x [161] x [524]`, `[57] x [206/207] x [600]`,
`[102/103/118] x [179/180/181/208] x [401]`,
`[75/76/77/78] x [368/370] x [601]`,
`[75/76/77/78] x [368/370] x [569]`,
`[23] x [118] x [296/297/298]`,
`[low-corner] x [32/33/34] x [301]`,
`[237] x [592/593/594/595/597/599] x [600]`, and
`[low-corner] x [33/35/36] x [499]` families lift the same integer objective
through `16.85480`, `16.90027`, `16.93737`, `16.95452`, `16.96143`,
`16.96918`, and `16.98083`.  Alternating back to role-capacity cuts on the
resulting locally feasible but finite-pool-unextendable plateaux then gives a
sampled crossing: `build/search/s17-adaptive-cell-refine5-role-corecuts8-extensioncuts.json`
has `2247` family cuts and `281` sampled joint cuts, and its outside-floor
`1.267` MILP objective is `17.001139890004193`, exceeding the weighted total
`16.991880594603234` by about `0.00926`.  This is the first full sampled
weighted-cell obstruction at the target floor.  It is still proof-mining
evidence rather than a proof: the outside-floor cover, role expansions,
completion-capacity bounds, and local-core cuts all need interval-certified
uniform replacements.  See
`continuity-work/notes/s17-weighted-cell-obstruction-certification.md` and
`continuity-work/scripts/report_s17_weighted_cell_obstruction.py` for the
current cut inventory and the most fragile sampled certification targets.
The same final cut set does not yet give a pure LP obstruction at outside
floor `1.267`: its family/joint-cut LP objective is only
`16.713376144632726`, about `0.2785` below the weighted total.  However, the
first fractional LP support has mass `12` and integer rank only `11` under the
existing family and joint cuts, giving a valid linear support-rank cut.  A
mixed support/threshold rank-cut pass adds `40` support-rank cuts plus two
low-coverage threshold cuts at `robust_lower <= 0.925` and `<= 0.95`, but
still leaves gap about `-0.2753`.  Thus the branchless weighted-LP route has
not failed, but the next abstraction should be broader threshold or
role-quotient rank profiles, not a long list of one-off fractional-support
cuts.  Expanding LP supports to nearby geometric roles is a stronger version:
the first support expands to `220` cells at radius `0.16` while keeping LP
mass `12` and integer rank `11`, and a short separation pass adds `9`
role-expanded support-rank cuts plus one threshold cut.  This improves the LP
gap only to about `-0.2561` before the configured candidates have no further
violation.  The next pure-LP attempt therefore needs genuinely new aggregate
role or coverage-band inequalities, not just expanded versions of the current
LP basis supports.
An adaptive reweighting probe gives a complementary signal.  Keeping only the
base weighted-unavoidable cut pool, one can re-optimize the point weights under
total cap `16.9995` so that the `44` observed bad cell-LP patterns all have
positive margin, with worst margin about `0.00027`.  But this overfits the
finite base pool: a coarse sweep finds new placements with coverage as low as
`0.2216`.  Including the stored extra/worst payload cuts makes the same cap
strongly negative, and the finite pattern margin turns positive only above
total cap `17`.  Thus reweighting remains promising only as an iterative
three-way cutting plane that alternates point-weight optimization,
low-coverage placement separation, and cell-pattern separation.  A first
implementation of that loop is already a useful negative result for the
current point support: at cap `16.9995`, the base-cut run becomes infeasible
after two separator rounds, and the payload-cut run becomes infeasible after
one.  Even a cap `17.2` control fails after three rounds while the separated
cell-LP gaps remain below `-1.78`.  The next reweighting attempt should add
new point support near the separated low-coverage holes, not merely adjust
weights on the existing weighted-unavoidable support.  A support-growth variant
that adds rotated grids of candidate points inside separated low-coverage
placements confirms this diagnosis but does not solve it: the base-cut model
stays feasible for four rounds and improves the final cell-LP gap to about
`-1.407`, but every round still separates `1000` low-coverage placements and
the reweighting margin remains negative after the first round.  With payload
cuts, support growth still fails immediately at cap `16.9995`; at cap `17.2`
it remains feasible for four rounds but has final margin about `-0.971` and
cell-LP gap about `-1.861`.  The current adaptive cell relaxation is therefore
still too weak under reoptimized weights.

A scratch scan of saved 17-square search outputs supports focusing on this
motif.  With deficit cutoff `0.015` and active-contact tolerance `1e-5`, the
scan found `88` candidate files and `44` coarse contact clusters; the top `30`
individual candidates all had the same 15-square core component plus two
appendage squares.  Looser clustering at tolerance `2e-4` gives the same top
basin and groups the strongest near-misses into the same connected core
component.  This is not a global reduction, but it suggests that the current
search evidence has one dominant survivor chart rather than many unrelated
near-sharp motifs.
Adding an optimal assignment distance to the best near-miss strengthens this
picture: among `103` saved candidates within deficit `0.02`, all were within
RMS distance `0.0183` of the anchor after permuting square labels, and the top
`95` by margin were within RMS distance `0.01`.  The first more visibly
different search basins in this saved-output scan are substantially worse,
around deficit `0.0188`.
See `doc/s17_4p6_stress_route.md` for the current exact theorem, global
route-overlap lemma, finite extraction target, and local/global gap.  The
older note under `continuity-work/` is discovery provenance only.

A coarse orientation-aware center-region relaxation has also been tested as a
possible global upper-bound shape.  The script
`build/search/oriented_center_bnb.py` partitions center boxes and angle
intervals, then asks for a clique in the conservative compatibility graph.
At step `0.25` with `8` angle bins, the raw relaxation still has a survivor
clique of size `27`.  Numerical pair refinement finds many false-positive
edges inside survivor cliques, but not enough: a ten-round run of
`build/search/refine_oriented_clique_loop.py` with threshold `0.02` removes
`132` suspect edges, yet the exposed clique sizes stay in the range `24..27`
and the final clique has size `25`.  The report generator
`continuity-work/scripts/report_s17_oriented_center_relaxation.py` summarizes
these artifacts in
`build/search/s17-oriented-center-relaxation-report.{json,md}`.  This makes
plain pair-pruned orientation boxes a bounded negative result; a viable
orientation relaxation would need either much sharper interval pruning,
adaptive subdivision around the survivor clique, or constraints involving
three or more oriented boxes at once.

## Sharper Transfer Between `S_max` and `N_max`

Find stronger ways to move information between contained packings and
center-constrained packings.

The current `sqrt(2)` margin comparison is robust but blunt: a center packing
in an `a x b` rectangle fits into a contained packing after adding a
`sqrt(2)` margin in each direction.  Many actual configurations have smaller
orientation-dependent projection boxes, and some SAT work already explores
rotated box cuts.  The open question is whether this can become a theorem
family rather than a computational patch.

Concrete subquestions:

- Can support-function or projected-width data give an orientation-aware
  comparison between `N_max` and `S_max`?
- Are there useful transfer rules for classes of packings, such as common
  orientation, bounded angle range, ordered strips, or lattice motifs?
- Can rotated bounding rectangles be certified in a way that produces reusable
  atlas source bounds rather than one-off SAT cuts?
- Is there a local-to-global transfer principle that uses contained-packing
  obstructions on selected subfamilies of centers?

This is one of the most promising bridges between the geometric theorem
chapters and the computational atlas.

## Classification of Lower-Bound Motifs

Classify the construction patterns that are responsible for good small-regime
lower bounds.

The repository already contains many recurring motifs: integer grids, diagonal
chains, side-midpoint seeds, alternating `45`-degree chains, alternating-axis
zigzags, layered rows, rational-offset rows, sheared grids, two-column chains,
and corner-center constructions.  The open question is whether near-optimal
small-regime packings are generated by a finite grammar of such motifs, or
whether new mixed-orientation contact graphs keep appearing.

Concrete subquestions:

- Which motifs explain the lower bound on each open atlas frontier?
- Can search output be clustered by contact graph, orientation pattern, or
  lattice coordinates to identify genuinely new constructions?
- Are the rational-offset and sheared-grid families instances of a more
  general parametric construction?
- Can every strong witness be tightened into a small exact certificate over
  rational or quadratic coordinates?

The desired output is not just a larger witness library.  The goal is a
taxonomy that suggests theorem statements and reduces duplicate search effort.

## Proof-Producing Computation

Turn computational obstruction work into small, checkable mathematical
artifacts.

The SAT and interval tools already locate hard cells, certify many
infeasibility statements, and expose useful survivors.  The open question is
how to make these results more portable and explanatory: independent proof
logs, compact certificates, theorem-family mining, and eventually Lean-facing
interfaces where appropriate.

Concrete subquestions:

- What is the smallest trusted certificate format for SAT-derived upper
  bounds?
- Which interval-checker cuts correspond to reusable geometric lemmas?
- Can survivors be automatically promoted into geometric follow-up questions:
  exact search, witness tightening, rotated-box analysis, or obstruction
  conjectures?
- How much of the certificate stack can be checked without trusting the search
  procedure that found it?

This question is partly engineering, but the mathematical payoff is important:
the best outcome is computation that produces new reusable inequalities rather
than only closing individual grid cells.
