# Research Map

## Current Reduction

The continuity question has been reduced to excluding positive-width inactive
width minimizers.  A discontinuity for some fixed `k` is equivalent to a flat
threshold interval and to an inactive minimizer with unused height.

At such a witness, the finite side-axis chart argument gives a branchwise
obstruction.  The min-type clearance package
`04b0-min-type-clearance.tex` now records the local viewpoint: an inactive
minimizer is a clearance-critical point of the finite active-chart clearance
minimum.  A clearance-improving direction is already a genuine center-span
squeeze, while failure of such a direction lets Gordan duality recover the
same multiplier balance as the Fritz John/KKT stress certificate.  In
the tame set-valued language, this is the exact place where a black-box
continuity theorem would need an openness or lower-continuity hypothesis; the
literature search in `web-search-2026-06-07-tame-selection.md` found generic
continuity and selection results, but no theorem that supplies this hypothesis
at a branch wall.  In
support-sign regular side-axis charts,
`lem:support-sign-regularity-strictifies-clearance-directions` lets future
primal squeeze arguments focus on the real span and separation clearances:
support-sign inequalities only have to be kept nonclosing before being
strictified by the regularity vector.  The finite-path version
`lem:support-sign-regularity-strictifies-finite-clearance-paths` gives the
same rule for corridor and first-blocker squeezes that are not purely
first-order.  In
the dual direction, `cor:support-sign-regular-chart-primal-dual-normal-form`
is the local endpoint: every support-sign-regular side-axis chart has either
a clearance-improving direction or one of the two span-stress normal forms.
For inactive minimizers,
`cor:support-sign-regular-inactive-chart-normal-form` removes the primal
alternative by minimality.  In
arbitrary charts there can be a
support-sign-only singular stress, but after choosing support signs regularly
the active alternatives are:

1. a tilted stressed cycle;
2. a horizontal selected-axis spanning stress.

This is the useful normal form.  The goal is to rule out these stress
certificates as variational equilibria, not to enumerate contact graphs.
The component virtual-work identity further shows that every nontrivial
positive-stress component carries positive exposed load on both sides and can
be renormalized to unit load, so the remaining analysis can be connected
component by connected component.

For the detailed proof chain and the current remaining gaps, see
`normal-form-roadmap.md`.

## Best Directions

### 1. Stress Topology

Classify the positive stress support rather than the full contact graph.
Important objects are cyclic cores, horizontal trees, cut fluxes, exposed
loads, and signed projection walks.

This is currently the strongest organizing principle.  The horizontal-tree
material already shows that single-source single-sink tree stresses collapse
to a constant-flux path, and isolated survivors must be coefficient-extreme
backtracking zigzags.

The new component invariant strengthens this: load-free positive-stress
components cannot occur in a positive-width span stress.  See
`stress-component-invariants.md`.

### 2. Pure Singular Branch

Pure internal singular stresses cannot use separation margins: dotting the
center-balance equations with the centers makes every positive separation
coefficient contribute a positive amount.  Thus pure internal singular
stresses are support-sign-only, and support-sign regularity removes them.
The focused status note is in `pure-singular-targets.md`.

### 3. Horizontal Span Stresses

A horizontal selected-axis spanning stress behaves like a one-dimensional load
transport problem.  The reduced tree skeleton carries signed cut flow, and
branching requires branching exposed load.
For a connected all-horizontal component, the situation is stronger than just
the tree case: orienting every stressed edge by increasing horizontal
coordinate gives a nonnegative acyclic flow, and every edge lies on a monotone
source-to-sink path.  After unit-load renormalization, the whole component is
a weighted superposition of monotone boundary-to-boundary paths.  Thus
horizontal cyclic cores should be attacked as path-splitting/path-merging
networks rather than as independent circulations.
Each path with `m` contacts also has a narrow width window
`m <= w <= (1/2 + 1/sqrt(2)) m`, so some width bands rule out the
all-horizontal branch before any contact-interaction analysis.  Explicitly,
with `c = 1/2 + 1/sqrt(2)`, the all-horizontal branch is impossible for
center spans in `(0,1)`, `(c,2)`, `(2c,3)`, `(3c,4)`, and `(4c,5)`.
So in those center-span bands, any support-sign-regular discontinuity
obstruction must be a tilted selected-axis cycle.
Every monotone path in such a decomposition must visibly interact externally
with the rest of the packing in an inactive minimizer: otherwise the isolated
monotone chain squeeze promotes to a global left squeeze, and nonconsecutive
contacts between vertices of the path are impossible.  If an attachment square
lies in the same all-horizontal stress component, it belongs to another
monotone source-to-sink path in the same flow decomposition, so the stressed
attachment case is a path-path coupling rather than a free local contact.  If
the attachment contact is stressed, the touched path vertex is either an
exposed endpoint of the second path, lies on a shared adjacent stressed edge,
or is a true flow-network branch.  Shared adjacent edges extend to maximal
common directed intervals whose endpoints are exposed-load vertices or true
positive-flow branches.  If the shared interval lies in a branch-free,
load-free degree-two corridor, the sharing path is forced to be the same
corridor.  For an inactive branch-free corridor, the remaining blocker is
therefore an endpoint contact, an unstressed internal contact, or an off-path
spanning component.  If the endpoints are clean and no off-path component
spans, this becomes a pure unstressed internal blocker problem.  A
same-component blocker is still structured: it lies on another monotone flow
path that is edge-disjoint from the branch-free corridor.

The likely next theorem should attack the remaining contact-interaction cases:
passive attachments touching the path, path-path couplings, or separate
off-path spanning components.  In the older single-source tree residual,
repeated exposed-side returns contain a balanced side-return excursion.  The
external-blocker branch has one new simplification: a support-minimal
zero-time Farkas obstruction is supported on blocker contacts to a single
off-corridor contact component.  Thus the next external-blocker question is
one-component geometry, not simultaneous motion of many obstacles.  Moreover
that one-component certificate can be compressed to at most three blocker
contacts, giving a bounded local core for the external branch; the true
three-contact case is a balanced \((A_b,c_b)\)-circuit, while all nonzero
cores reduce to at most two contacts, and genuine two-contact cores have
opposite component-translation roles.  The endpoint is packaged as
`cor:external-blocker-core-trichotomy`.  The new normal-coordinate form
`cor:external-blocker-cores-normal-coordinates` identifies the translation
coefficient with the horizontal component of the blocker normal, so the next
external-blocker attack can talk about one, two, or three contact normals
rather than abstract `c_b` signs.  The paired formula
`lem:external-blocker-corridor-work-formula` similarly expands the
nonpositive `A_b` condition into selected center and angular work.  The
one-contact filter `cor:no-bad-normal-work-no-one-contact-core` records the
first concrete target: make every bad-normal contact have positive selected
work, then the external obstruction must be at least two-contact.  The
mixed-pair determinant gate
`prop:mixed-two-contact-cores-determinant-gate` gives the next target before
the balanced three-contact case, and
`prop:genuine-balanced-triples-determinant-sign` turns that final case into a
cyclic determinant-sign test.  These filters are now packaged as
`cor:finite-external-core-checklist`, with the contrapositive
`cor:external-core-free-corridors-have-another-residual`: if all three finite
normal-work patterns are absent, the residual is not clean external and must
be endpoint, off-path-spanning, or same-component cross-path.

### 4. Tilted Cycles

Tilted stressed edges carry vertical circulation, so they cannot be isolated
bridges or leaves.  More strongly, after orienting each tilted stressed edge by
the sign of its vertical flux, the tilted subgraph is a nonnegative circulation
and decomposes into directed simple cycles.  Each such cycle can be written
with upward selected side axes on every edge, and every cycle edge has
projected length between `1` and `sqrt(2)` in its own upward selected axis.
Such a cycle cannot use one constant upward selected axis throughout, so it
has at least two normal-turning vertices where adjacent cycle edges use
distinct upward selected axes.  A promising target is therefore an
angular-stationarity contradiction at these normal-turning vertices.  The
same directed-cycle decomposition also gives tangential coefficients whose
closure is forced by the positive upward projections, so transported torque
arms are tied to a global cycle identity rather than being independent local
parameters.  In fact the tangential coefficients have a forced downward
imbalance: some edge has tangential displacement with negative vertical
component, and the total tangential size is bounded below by the upward normal
contribution.  If the upward selected axes all lean weakly to the same
horizontal side, then those tangential coefficients must also change sign; and
if the tangential coefficients have one weak sign, the axes must lean to both
horizontal sides.  Thus every directed tilted cycle has a packaged
side-or-sign variation: either tangential signs vary, or selected axes lean
to both horizontal sides.  This variation occurs at transition indices around
the cycle, and selected-axis side transitions are normal-turning vertices
unless a vertical selected axis is incident.  If tangential transitions are
absent entirely, the tangential coefficients have one strict sign, so the
remaining variation is forced into side-crossing selected axes.  In that
one-sign regime the selected-axis biases split: the `ell`-weighted horizontal
bias points with the tangential sign, while the `|t|`-weighted horizontal bias
points against it.  Equivalently, after splitting selected axes by horizontal
side, the `ell`-weighted and `|t|`-weighted projection winners are opposite
side classes; in particular, the `|t|`-winning side contains an edge with
larger `|t|/ell` than some edge on the `ell`-winning side.  In the clean
survivor case with no vertical selected axes and no outside angular
compensation at side-crossing vertices, there must be at least two repeated
isolated torque-opposition vertices; more precisely, any cyclic passage
between the two sides of the ratio inversion must cross a torque-gated side
transition.  The current local alternative is explicit: either the two
incident cycle margins
balance angularly by themselves, or off-cycle stressed margins/support-sign
terms compensate.  The angular derivatives are now identified with tangential
support offsets on a fixed support-sign branch, so the isolated two-edge case
is sign-restricted in geometric terms: the two torque arms must both vanish or
have opposite signs.  The current target is therefore to rule out global
opposition of these explicit torque arms around a directed tilted cycle, or
else force the compensation branch.  Same-sign normal turning is already
forced into compensation, which is the natural place to look for a horizontal
span feed.  Fixed-normal torque arms are bounded support offsets; the remaining
hard subcase is when transported selected normals bring in free tangential
center offsets, with only bounded support-vector corrections.  A relaxed
scalar model check shows why this extra geometric information is necessary:
one-sign upward-normal cycles satisfying closure, downward tangency, side
splitting, and ratio inversion exist even with no vertical selected axis.  See
`tilted-cycle-relaxed-models.md`.  Therefore the proof should now focus on
transport/support geometry at torque-gated side transitions, not on more
scalar cycle identities.  The first such filter is now available: if both
incident normals at a normal-turning vertex are transported by the turning
square and both adjacent same-sign tangencies are larger than `1/sqrt(2)`,
then outside angular compensation is forced.  Hence a clean side transition
with double transport has a small adjacent tangency, and any large-tangency
clean gate must use a restricted transport pattern: at least one incident
selected axis is transported with the neighbouring endpoint.  The next
cycle-level question is whether these exported transport choices can be
arranged around every large gate without creating a tangential transition,
vertical axis, or outside angular compensation.  In the mixed case, where
exactly one incident axis is exported, the exported fixed-normal support
offset has sign opposite to the common tangential sign.  Thus large clean
gates now impose support-sign data, not only endpoint-transport data.  In the
double-export case, the two fixed-normal support offsets must either oppose in
sign or vanish together, and the zero case forces both selected normals into
support-diagonal directions of the turning square.  Equivalently, large clean
gates now impose side-of-support-diagonal tests on exported normals.  The
relaxed scalar
witness also shows that large gates are not forced: every side transition can
have one small adjacent tangency.  Thus the clean branch now splits into
large support-constrained gates versus a repeated-small-gate placement
problem; in the latter branch at least two side-transition indices are
adjacent to small tangencies.  The repeated-small branch has a first
combinatorial refinement: either two distinct small tangency edges occur, or
one small edge is a one-edge excursion into the opposite horizontal side
between consecutive side-transition vertices.  Equivalently, that one-edge
excursion is an isolated one-edge run in the cyclic side-class word.  If this
is the true singleton-small branch rather than merely one local witness, then
those two adjacent vertices are the only side transitions of the cycle.  The
ratio inversion is then pinned to the singleton edge: it is either the
small high-ratio witness on the \(|t|\)-winning side, or the low-ratio witness
beaten by an edge in the complementary side run.  In side-bias form, either
that small edge controls the whole complementary \(|t|\)-weighted horizontal
projection, or its \(\ell\)-weighted projection dominates the whole
complementary side run.  Equivalently, one projection of the complementary
side run is uniformly small: below \(1/\sqrt2\) in the \(|t|\)-weighted
horizontal projection, or below \(\sqrt2\) in the \(\ell\)-weighted
horizontal projection.  In horizontal-lean terms, either the two
transition-adjacent complementary edges have total lean below \(1\), or the
entire complementary side run has total lean below \(\sqrt2\).  For cycles of
length at least three, this forces some complementary selected axis to be
closer to vertical than a diagonal side axis; except in the triangular case
where the singleton lies on the \(\ell\)-winning side, it can be chosen with
horizontal component below \(1/2\).  The only apparent failure mode is a
triangular \(\ell\)-winner residual, but the two closure identities now rule
that residual out by a horizontal-work versus vertical-demand gap.  This is
now packaged as
`cor:clean-tilted-cycles-three-gate-branches`: any clean tilted cycle of
length at least three has a support-constrained large gate, two distinct small
side-transition-adjacent tangencies, or a singleton-small excursion with a
near-vertical complementary axis.  The focused target note is
`tilted-gate-targets.md`.  The follow-up split
`cor:singleton-near-verticality-adjacent-or-buried` is important: the
near-vertical complementary axis is either adjacent to a side-transition gate,
or lies in an internal complementary run whose total horizontal lean is
\(<\sqrt2-1\).  The side-class refinement
`cor:singleton-near-verticality-side-class-refinement` shows that the buried
case only occurs with the singleton edge on the \(\ell\)-winning side; an
\(|t|\)-winning singleton has total adjacent complementary lean below \(1\).
In the buried/nonadjacent case,
`cor:nonadjacent-near-verticality-long-superdiagonal-singleton` also forces
the singleton edge itself to be long and superdiagonal, with
\(\ell_pX_p>1+\sum_JX_q\).  The adjacent-work bound
`cor:nonadjacent-singleton-adjacent-tangential-work` says the two
side-transition-adjacent complementary edges still carry more than
\(1/\sqrt2\) of \(|t|\)-weighted horizontal work.
After phantom pruning this becomes a realized high-work pair by
`cor:phantom-pruned-buried-singletons-high-adjacent-work`.  At exact singleton
threshold, the local endpoint is now packaged by
`cor:exact-threshold-buried-singletons-export-patterns`: both high adjacent
normals are exported, or exactly one is exported and the singleton normal is
exported with opposite fixed support sign at the other gate.  The exported
high gate itself still carries the support-offset constraint of
`cor:exact-threshold-exported-high-gates-support-constrained`, equivalently
the support-diagonal side test of
`cor:exact-threshold-exported-high-gates-support-diagonal-tests`.

### 5. Dual Height-Slack Certificate

The inactive-minimizer problem is a width minimization with a slack height cap.
A stronger dual theorem might say that every zero-height-load certificate
either reduces to the two support-sign-regular branches above or directly
produces a width-decreasing
perturbation.

The working translation to rigidity and jamming language is in
`rigidity-dictionary.md`.  The more concrete local target is now separated in
`primal-dual-unjamming-target.md`: prove that, in a smooth side-axis chart,
failure of a finite-order width-decreasing motion can be represented by one of
the already isolated dual normal forms, namely a tilted selected-axis cycle or
an all-horizontal selected-axis span component.

### 6. First-Jump Symmetry

If `k` is the first discontinuous threshold, all lower thresholds are
continuous.  The symmetric shelf should then give both horizontal and vertical
inactive-minimizer structures.  Combining the two may force simultaneous
stress certificates that are stronger than either direction alone.
The first concrete form is
`cor:first-jump-exact-lower-count-collars`: for a first \(k\)-jump, every
height in the open shelf has a left collar of rectangles with capacity exactly
`k-1`.  Thus a first jump is not just a \(k\)-obstruction; immediately to its
left it is a saturated \((k-1)\)-packing regime.  Equivalently,
`cor:first-jump-one-center-capacity-birth` says each shelf height sees the
capacity jump from exactly `k-1` just left of the wall to at least `k` at the
wall.  The uniform form `cor:first-jump-uniform-shelf-collars` strengthens
this over compact shelf intervals: the same left collar works for every
height between two algebraic shelf heights `B<Y`.  Since
`\mathcal T_1,\ldots,\mathcal T_4` are continuous,
`cor:minimal-discontinuities-higher-count-capacity-births` says any global
counterexample can be chosen with `k >= 5` and with this one-center birth
normal form.  The wall packing itself is also braced:
`cor:first-jump-wall-packings-braced-births` says every \(k\)-packing at an
open shelf height has full horizontal span, overlapping exposed vertical
ranges in both directions, and exact \((k-1)\)-capacity immediately to the
left.
This now combines with the support-sign regular stress dichotomy:
`cor:minimal-bad-thresholds-saturated-stress-birth-witnesses` packages any
global counterexample as an algebraic inactive minimizer with two algebraic
shelf heights `B<Y`, a uniform exact `(k-1)` collar immediately left of the
wall throughout the whole interval `[B,Y]`, and a regularized chart carrying
either a tilted selected-axis cycle or an all-horizontal spanning stress
component.  This is the current best normal form for a minimal bad threshold.
The affine-squeeze diagnostic
`cor:minimal-bad-witnesses-have-non-rising-contact` adds that such a witness
must contain a contact whose every tight separating axis is non-rising under
vertical stretch; otherwise the fixed-orientation affine squeeze test would
remove it.  The non-rising contact is horizontally substantial:
`lem:non-rising-tight-contacts-horizontal-work` gives horizontal center
separation at least `1`, so `cor:no-jumps-below-unit-width` rules out jumps
with width below `1`.  Thus `cor:thresholds-continuous-below-unit-width`
proves all thresholds continuous on `[0,1)`, and
`cor:thresholds-continuous-up-to-unit-width` adds the endpoint `1` using the
exact strip formula there.  Also,
`cor:inactive-minimizers-have-unit-width` says any inactive-minimizer witness
must have positive span strictly larger than `1`.

## Anti-Direction

Do not chase `k = 5` contact atlases unless a small case is being used to
extract a reusable stress motif.  A large contact-graph catalogue is unlikely
to become a proof of the general theorem.

## Current TeX Organization

The former monolithic `tex/04-local-squeezing.tex` is now a wrapper around
smaller proof-order modules `04a` through `04i`.  The next organizational work
is conceptual rather than mechanical: each module should get a short dependency
summary.  The main normal-form chain is now collected in
`normal-form-roadmap.md`.
