# Normal-Form Roadmap

This note collects the proof reductions that are currently spread across the
split LaTeX files.  It is a working map, not a finished proof.  The purpose is
to make clear what has already been reduced to finite stress obstructions and
what still has to be ruled out.

## Target

For each `k`, prove that `\mathcal T_k` is continuous.

The present strategy is equivalent to proving:

> There are no positive-width inactive width minimizers.

In local notation, an inactive width minimizer is a `k`-packing with horizontal
center span `A > 0` and vertical center span `< Y`, where `A` is globally
minimal among all `k`-packings with vertical span at most `Y`.

Primary labels:

- `conj:no-inactive-width-minimizers`
- `cor:inactive-minimizer-exclusion-equivalent-continuity`
- `cor:equivalent-discontinuity-forms`

Source file:

- `tex/04a-squeezing-and-inactive-minimizers.tex`

## Scalar And Algebraic Reduction

A discontinuity is forced to be a left jump, and a left jump is equivalent to
a positive flat interval.  Such a flat interval gives an inactive minimizer.
Conversely, any positive-width inactive minimizer gives a positive flat
interval and hence a jump.

The same reduction can be made algebraic:

- the jump width, jump value, and left limit are real algebraic;
- fixed active types have semialgebraic realization regions, and their lower
  height boundaries are piecewise algebraic;
- bare contact graphs inherit the same algebraic-height statement only after
  taking a finite union over compatible active types;
- the inactive minimizer can be chosen with algebraic center and orientation
  coordinates;
- the shelf data `B < Y` can be chosen algebraic with
  `\mathcal T_k(B) = \mathcal T_k(Y) = A`.

Primary labels:

- `cor:threshold-jump-data-algebraic`
- `cor:threshold-flat-interval-data-algebraic`
- `prop:fixed-active-type-algebraic-heights`
- `cor:fixed-contact-graph-algebraic-height`
- `rem:contact-graphs-active-types`
- `prop:jump-inactive-width-minimizer`
- `prop:inactive-minimizers-flat-threshold-intervals`
- `cor:algebraic-inactive-minimizer-witnesses`

Consequence: a counterexample is not a transcendental or limiting pathology.
It is a finite algebraic event with a globally minimal slack-height packing.
The polynomial-root analogy from square-in-square work is therefore useful
only after refining from a contact graph to an active type: side-axis choices,
support signs, accidental extra contacts, and exposed boundary coordinates
are part of the finite algebraic branch data.

## Variational Stress Reduction

At an inactive minimizer, minimize horizontal span with a slack vertical height
cap.  In any fixed smooth side-axis active chart, Fritz John/KKT gives one of
two finite dual certificates:

1. a normalized span stress, if the chart is regular;
2. a finite singular stress, if the chart is irregular.

Positive exposed-load singular stresses normalize to the same span-stress
picture.  The only genuinely separate singular case is pure internal: all
left- and right-support coefficients vanish.  The dot-with-centers identity
now shows that such a pure internal stress has no separation support; after a
support-sign regular chart choice it is impossible.

For normalized span stresses, the same dot-with-centers bookkeeping gives
`cor:normalized-span-stress-virtual-work`:

```tex
w = \sum_e \mu_e\bigl(h_i(n_e) + h_j(n_e)\bigr).
```

Thus the two remaining stress branches must account for the entire horizontal
center span through stressed active side-axis lengths.

The identity also localizes to each stress-support component:
`cor:normalized-span-stress-spanning-component` says every nontrivial
positive-width component carries positive exposed load on both sides and has
its own component virtual-work identity.  Hence
`cor:nontrivial-span-stress-components-renormalize` lets the remaining tilted
and horizontal branches be studied one connected stress component at a time,
with unit left and right exposed load.  The same reduction applies to
positive-load singular stresses after the normalization in
`cor:singular-stress-positive-load-reduces-to-span-stress`.

Primary labels:

- `lem:side-axis-charts-finite-local-cover`
- `prop:inactive-minimizer-fritz-john-stress`
- `cor:regular-inactive-minimizer-kkt-stress`
- `prop:irregular-active-chart-singular-stress`
- `cor:singular-stress-positive-load-reduces-to-span-stress`
- `cor:normalized-span-stress-virtual-work`
- `cor:normalized-span-stress-spanning-component`
- `cor:nontrivial-span-stress-components-renormalize`
- `cor:finite-stress-certificates-algebraic`

Source file:

- `tex/04b-stress-certificates.tex`

## Branchwise Obstructions

The current cleanest normal form is:

> If `\mathcal T_k` is discontinuous, then there is an algebraic inactive
> minimizer such that every compatible side-axis choice can first be
> phantom-pruned and then support-sign-regularized; the resulting chart
> carries at least one of two finite span-stress certificates.

The local support-sign-regular endpoint no longer needs the discontinuity
hypothesis.  First,
`cor:support-sign-regular-chart-primal-dual-normal-form` says that any
support-sign-regular side-axis chart either has a clearance-improving primal
direction or carries one of the two span-stress normal forms.  Then
`cor:support-sign-regular-inactive-chart-normal-form` removes the primal
alternative for positive-width inactive minimizers by minimality.  The
discontinuity-specific corollaries now only supply algebraic witnesses and
compatible support-sign-regular branches.

Before support-sign regularization, there is also a diagnostic singular
alternative:

- **Support-sign-only singular stress.**
  The chart is irregular and the singular stress has no exposed support load.
  By `cor:pure-internal-singular-stresses-no-separation`, all separation
  coefficients vanish.  Support-sign regularity excludes this case.

The two remaining certificates are:

1. **Tilted stressed cycle.**
   A normalized span stress or positive-load normalized singular stress has a
   stress component meeting both exposed sides and containing a cycle whose
   selected side axes are all tilted.  The component may be renormalized to
   unit exposed load.

2. **Horizontal selected-axis span.**
   A normalized span stress or positive-load normalized singular stress has a
   component meeting both exposed sides, with positive total support multiplier
   on each side, and every stressed edge in that component has horizontal
   selected side axis.  The component may be renormalized to unit exposed
   load.

Primary labels:

- `cor:regular-inactive-tilted-cycle-or-horizontal-span`
- `cor:discontinuity-finite-stress-obstruction`
- `cor:finite-branchwise-obstruction-continuity-criterion`
- `cor:support-sign-regular-side-axis-trichotomy`
- `cor:forbidden-span-bands-force-tilted-cycles`
- `cor:support-sign-regular-obstruction-continuity-criterion`

Source file:

- `tex/04c-pure-singular-stresses.tex`

The primal side is now slightly sharper.  In a support-sign regular chart,
`lem:support-sign-regularity-strictifies-clearance-directions` says that a
direction decreasing `w`, strictly opening all active non-support-sign
clearances, and not closing active support signs already gives a full
clearance direction after a small perturbation.  Combined with
`prop:clearance-directions-give-local-squeezes`, this means future local
squeeze constructions can treat support signs as artificial constraints to be
kept weakly feasible, not as geometric contacts requiring their own strict
opening argument.
The finite-path analogue
`lem:support-sign-regularity-strictifies-finite-clearance-paths` gives the
same rule when the squeeze is a small path rather than a first-order vector,
which is the form needed for projection-chain and first-blocker arguments.

The continuity theorem follows if these two support-sign-regular certificates
can be ruled out uniformly for all `k`.

## Pure Internal Singular Stress

What is known:

- a pure internal singular stress has no positive separation support, by the
  dot-with-centers virtual-work identity;
- degree-two vertices transmit one coefficient and one common unoriented
  selected-axis direction in the now-vacuous positive-separation diagnostic;
- after suppressing degree-two transmitters, every genuine branch vertex has
  degree at least `3` in that diagnostic;
- rank-one components are unbranched;
- rank-two branch skeletons are initially only theta cores or figure-eight
  cores, and the theta alternative is ruled out by a path-projection
  contradiction;
- branch vertices carry positive planar equilibria;
- simple odd cycles have signed projection-balance restrictions, and short odd
  cycles of lengths `3` and `5` are impossible.

Primary labels:

- `cor:pure-internal-singular-stresses-cyclic`
- `cor:pure-internal-singular-stresses-no-separation`
- `cor:degree-two-pure-singular-vertices-transmit`
- `cor:degree-two-pure-singular-components-parallel`
- `cor:pure-singular-supports-branch-skeletons`
- `cor:rank-one-pure-singular-supports-unbranched`
- `cor:pure-singular-cycle-rank-branch-excess`
- `cor:rank-two-pure-singular-branch-core`
- `cor:pure-singular-branch-vertices-equilibrate`
- `cor:pure-singular-theta-cores-impossible`
- `cor:rank-two-pure-singular-branch-cores-figure-eight`
- `cor:pure-singular-simple-triangles-impossible`
- `cor:pure-singular-odd-cycles-sign-count-balanced`

Remaining proof gap:

There is no remaining pure-separation proof gap.  Support-sign-only singular
stresses remain only as a chart-choice issue, and
`cor:sign-regular-pure-singular-stresses-use-cycles` now excludes them after
support-sign regularization.

Likely next theorem shape:

> A support-sign regular branchwise obstruction is either a tilted selected-axis
> cycle or a horizontal selected-axis span.

## Tilted Stressed Cycles

What is known:

- tilted stressed edges carry vertical circulation;
- after orienting each tilted stressed edge by the sign of its vertical flux,
  the tilted subgraph decomposes into positive weighted directed cycles;
- each directed tilted cycle has upward selected side axes on all cycle edges,
  and every edge has positive projected length between `1` and `sqrt(2)` in
  its own upward selected axis;
- decomposing each directed edge in its own upward basis gives tangential
  coefficients `t_q`; `cor:directed-tilted-cycles-tangential-closure` says
  these coefficients are not all zero and must close the upward normal
  displacement of the cycle;
- more sharply,
  `cor:directed-tilted-cycles-downward-tangency` says the tangential
  coefficients have a forced negative vertical imbalance: some edge has
  `t_q (m_q)_x < 0`, so its tangential displacement has negative vertical
  component, and the total tangential size is at least the total upward normal
  contribution;
- if all upward selected axes lean weakly to one horizontal side, then
  `cor:one-sided-tilted-cycles-tangential-sign-change` says the tangential
  coefficients must take both signs;
- conversely, if all tangential coefficients have one weak sign, then
  `cor:one-sign-tangency-forces-two-sided-axes` says the upward selected axes
  must lean to both horizontal sides;
- `cor:one-sign-tangency-opposite-weighted-side-biases` sharpens this:
  in a one-strict-sign tangency cycle, the `ell`-weighted horizontal bias of
  the selected axes and the `|t|`-weighted horizontal bias point to opposite
  sides, with the `|t|` bias quantitatively dominating the upward normal
  contribution;
- `cor:one-sign-tangency-side-split-bias` rewrites the same fact by splitting
  selected axes into the two horizontal sides relative to the tangential sign:
  one side wins the `ell`-weighted projection, while the opposite side wins
  the `|t|`-weighted projection;
- `cor:one-sign-tangency-side-ratio-inversion` turns this into a side-to-side
  ratio inversion: some edge on the `|t|`-winning side has larger
  tangential-to-normal ratio `|t|/ell` than some edge on the `ell`-winning
  side;
- equivalently for later use,
  `cor:tilted-cycles-side-or-sign-variation` packages this as a dichotomy:
  every directed tilted cycle has either tangential sign variation or
  selected axes leaning to both horizontal sides;
- `cor:tilted-cycles-have-transition-indices` turns this into at least two
  cyclic transition indices: either tangential sign transitions, or
  horizontal-side transitions of selected axes, the latter being
  normal-turning vertices unless a vertical selected axis is incident;
- `cor:no-tangential-transitions-one-sign-tangency` records the useful
  contrapositive normal form: if the tangential transition alternative is
  absent, then all tangential coefficients have one strict sign, so the
  selected axes must lean to both horizontal sides;
- `cor:clean-tilted-cycles-repeated-torque-opposition` packages the clean
  survivor case: if there are no tangential transition indices, no vertical
  selected axes, and no outside angular compensation at side-crossing
  normal-turning vertices, then at least two such vertices must satisfy the
  isolated torque-arm opposition condition;
- `cor:clean-tilted-cycles-torque-gated-ratio-inversion` packages the current
  clean survivor normal form: the side-to-side `|t|/ell` ratio inversion must
  be crossed through side transitions, and every such transition is an
  isolated torque-opposition vertex;
- `cor:large-transported-tangencies-force-compensation` is the first explicit
  transport-choice filter: if both incident selected normals at a
  normal-turning vertex are transported by the turning square and both
  adjacent tangential coefficients are larger than `1/sqrt(2)` in the common
  sign, then outside angular compensation is forced;
- `cor:clean-transported-side-transitions-small-tangency` specializes this to
  the clean survivor: every torque-gated side transition with both normals
  transported by the turning square has at least one adjacent tangential
  coefficient of size at most `1/sqrt(2)`;
- `cor:clean-large-side-transitions-export-transport` is the contrapositive
  form needed for cycle-level bookkeeping: every clean side transition whose
  two adjacent tangencies are both larger than `1/sqrt(2)` must transport at
  least one incident selected axis with the corresponding neighbouring square,
  not with the turning square;
- `cor:mixed-large-side-transitions-exported-support-sign` converts the
  mixed-transport large-gate case into support-sign data: if exactly one
  incident selected axis is exported to a neighbouring endpoint, then the
  fixed-normal support offset on the exported edge has sign opposite to the
  common tangential sign;
- `cor:double-exported-side-transitions-support-offset-opposition` finishes
  the local large-gate transport taxonomy: if both incident selected axes are
  exported, then the two fixed-normal support offsets at the turning square
  either both vanish, forcing both normals into chosen support-diagonal
  directions, or have opposite signs;
- `lem:support-offset-signs-diagonal-side-tests` and
  `cor:large-side-gates-support-diagonal-tests` turn those support-offset
  signs into support-diagonal geometry: a mixed-export large gate chooses a
  side of the turning square's support diagonal for the exported normal,
  while a double-export large gate puts the two exported normals on opposite
  support-diagonal sides unless both are support-diagonal;
- `cor:clean-side-transitions-small-or-support-constrained` packages the
  current clean side-transition normal form: each side transition either has
  a small adjacent tangency, or is large and satisfies one of the mixed- or
  double-export support-offset constraints;
- `cor:clean-tilted-cycles-large-support-or-repeated-small-gates` globalizes
  this around the cycle: every clean tilted cycle either has a
  support-constrained large side gate, or has at least two side-transition
  indices adjacent to a small tangency;
- `cor:repeated-small-gates-two-edges-or-one-edge-excursion` refines the
  repeated-small branch: either there are two distinct small tangency edges
  adjacent to side transitions, or a single small edge is a one-edge excursion
  between two consecutive side-transition vertices;
- `cor:one-edge-excursions-isolated-side-runs` records the side-word
  consequence of the latter case: the small edge is an isolated one-edge run
  in the cyclic word of horizontal side classes;
- `cor:singleton-small-branch-two-side-transitions` globalizes the singleton
  small-edge subcase: if there is no large support-constrained gate and no
  two distinct small transition-adjacent edges, then the singleton small edge
  is adjacent to the only two side transitions of the cycle;
- `cor:singleton-small-branch-pins-ratio-inversion` combines this side-word
  normal form with the side-to-side ratio inversion: the unique side-class
  edge is forced to be one of the two ratio-inversion witnesses;
- `cor:singleton-small-branch-side-bias-inequalities` records the corresponding
  quantitative side-bias split: if the singleton edge is on the \(|t|\)-winner
  side, it bounds the whole complementary \(|t|\)-weighted horizontal
  projection by at most \(1/\sqrt2\); if it is on the \(\ell\)-winner side,
  its \(\ell\)-weighted horizontal projection dominates the whole
  complementary run;
- `cor:singleton-small-branch-small-complementary-run` strips this to a
  compact target: the complementary side run has either
  \(|t|\)-weighted horizontal projection below \(1/\sqrt2\), or
  \(\ell\)-weighted horizontal projection below \(\sqrt2\);
- `cor:singleton-small-branch-shallow-complementary-lean` turns the compact
  bound into side-axis geometry: either the two transition-adjacent
  complementary edges have total horizontal lean \(<1\), or the whole
  complementary run has total horizontal lean \(<\sqrt2\);
- `cor:singleton-small-branch-subdiagonal-complementary-axis` extracts the
  first contact-realization hook from this: for a cycle of length at least
  three, some complementary selected axis is closer to vertical than a
  diagonal side axis;
- `cor:singleton-small-branch-near-vertical-axis` sharpens this except in the
  triangular case with the singleton edge on the \(\ell\)-winning side: a
  complementary selected axis has horizontal component \(<1/2\);
- `cor:singleton-small-no-near-vertical-triangular-residual` names the exact
  exception: if no complementary edge has horizontal component \(<1/2\), then
  the cycle is triangular, the singleton edge is on the \(\ell\)-winning side,
  and the two complementary axes still have total horizontal lean \(<\sqrt2\);
- `cor:triangular-singleton-residual-superdiagonal-axis` sharpens the named
  exception: the singleton axis is superdiagonal, \(X_p>1/\sqrt2\), so the
  residual has one strongly horizontal singleton axis and two moderate
  complementary axes;
- `cor:triangular-singleton-residual-long-low-ratio-edge` adds that this
  singleton edge has projected length \(\ell_p>1\), strict tangential ratio
  \( |t_p|/\ell_p<1/\sqrt2\), and is beaten in ratio by one complementary
  edge;
- `cor:triangular-singleton-residual-impossible` eliminates the named
  triangular residual by comparing the horizontal closure's upper bound on
  complementary tangential work with the vertical closure's lower demand;
- `cor:singleton-near-verticality-adjacent-or-buried` localizes the resulting
  near-verticality: either a transition-adjacent complementary edge has
  \(X<1/2\), or the near-verticality is buried in an internal complementary
  run with total horizontal lean \(<\sqrt2-1\);
- `cor:singleton-near-verticality-side-class-refinement` separates the same
  endpoint by side class: an \(I_-\) singleton gives adjacent total lean
  \(<1\), while an \(I_+\) singleton either has adjacent near-verticality or
  the buried \(<\sqrt2-1\) internal run;
- `cor:nonadjacent-near-verticality-long-superdiagonal-singleton` sharpens the
  buried/nonadjacent branch: the singleton edge is long and superdiagonal,
  with \(\ell_pX_p>1+\sum_JX_q\), \(X_p>1/\sqrt2\), and
  \(\ell_p>1\);
- `cor:nonadjacent-singleton-adjacent-tangential-work` adds that the two
  transition-adjacent complementary edges carry more than \(1/\sqrt2\) total
  \(|t|\)-weighted horizontal work;
- `cor:phantom-pruned-buried-singletons-high-adjacent-work` combines this
  buried branch with the phantom-pruned normal form: the two
  transition-adjacent complementary edges obey
  \(1/\sqrt2<|t_q|\leq\ell_q\), have \(X_q\geq1/2\), and carry more than
  \(1/\sqrt2\) total \(\ell\)-weighted horizontal work as well as
  \(|t|\)-weighted work;
- `cor:high-transport-singleton-gates-constrain-small-edge` is the local
  singleton-gate torque consequence: at either singleton side transition, if
  the high complementary edge is transported by the turning square, then the
  small singleton edge must either have a transported support correction
  satisfying \(\varepsilon S_p>|t_p|\), or, if exported, a fixed-normal
  support offset of sign opposite to the common tangential sign;
- `cor:double-high-transport-singleton-pins-both-supports` couples the two
  buried singleton gates: if both high adjacent complementary normals are
  transported with their side-transition squares, then the singleton edge has
  a dominating transported support correction at its owner endpoint, an
  opposite-sign fixed support offset at the other endpoint, and
  \(|t_p|<1/\sqrt2\);
- `cor:threshold-singleton-gates-export-high-normal` is the endpoint
  contraposition: if the singleton edge has \(|t_p|=1/\sqrt2\), then at least
  one high adjacent complementary normal is exported away from its
  side-transition square;
- `cor:phantom-pruned-buried-singletons-transport-split` packages the
  phantom-pruned buried endpoint: either a realized high adjacent
  complementary normal is exported from its side-transition square, or both
  high adjacent normals are gate-transported and the singleton edge is pinned
  by the two-ended strict support pattern;
- `cor:threshold-buried-singletons-realized-exported-high-normal` removes the
  pinned branch at the exact small threshold: if
  \(|t_p|=1/\sqrt2\), then a transition-adjacent complementary edge is
  realized, high, and exported from its side-transition square;
- `cor:exact-threshold-high-transport-exports-singleton` records the
  complementary exact-threshold gate rule: whenever a high adjacent normal is
  still transported with the side-transition square, the singleton normal is
  exported at that endpoint and has fixed support offset of sign opposite to
  \(\varepsilon\);
- `cor:exact-threshold-exported-high-gates-support-constrained` records the
  other exact-threshold gate rule: if the high adjacent normal is exported,
  then a transported singleton forces a nonpositive exported-high support
  sign, while a double-exported gate has zero or opposite fixed support
  offsets;
- `cor:exact-threshold-exported-high-gates-support-diagonal-tests` rewrites
  that rule as a support-diagonal side test at the turning square, parallel
  to `cor:large-side-gates-support-diagonal-tests`;
- `cor:exact-threshold-buried-singletons-export-patterns` packages the
  exact-threshold buried endpoint into three chart patterns: both high
  adjacent normals exported, left high exported with singleton export at the
  right gate, or right high exported with singleton export at the left gate;
- `cor:clean-tilted-cycles-three-gate-branches` packages the resulting
  cycle-level split: every clean tilted cycle of length at least three has
  either a support-constrained large side gate, two distinct small
  side-transition-adjacent tangency edges, or a singleton-small side
  excursion whose complementary run contains a selected axis with horizontal
  component \(<1/2\);
- relaxed one-sign scalar tilted cycles satisfying the closure, downward
  tangency, side-split, and ratio-inversion identities do exist; see
  `tilted-cycle-relaxed-models.md`.  Thus the final contradiction cannot be
  another scalar closure identity alone, and must use contact realization,
  transport choices, angular stationarity, or compensation into another
  stress component;
- no directed tilted cycle has one constant upward selected axis throughout;
  hence every such cycle has at least two normal-turning vertices where
  adjacent cycle edges use distinct upward selected axes;
- at each normal-turning vertex, either the two incident cycle margins are
  angularly balanced by themselves or the vertex receives angular
  compensation from off-cycle stressed margins or active support-sign terms;
- `lem:side-axis-margin-angular-derivative` identifies each incident angular
  derivative as a tangential support offset on the chosen support-sign branch;
- `lem:tangential-support-offset-bound` bounds the fixed-normal angular terms
  by the half-diagonal, with the sharper value `1/2` when the fixed normal is
  a side axis of the turning square;
- in the isolated two-edge angular-balance case, the two angular derivatives
  must either both vanish or have opposite signs;
- equivalently, `cor:isolated-normal-turning-torque-opposition` rewrites the
  isolated case as cancellation of two explicit incident torque arms;
- `cor:transported-torque-arms-tangential-offsets` separates a transported
  torque arm into a tangential center offset and a bounded support correction;
- `cor:projection-realized-tilted-edges-ratio` adds the first explicit contact
  realization filter: if a selected tight side-axis edge is a true
  square-boundary contact, then its tangential coefficient satisfies
  `|t_q| <= ell_q`.  Thus any edge with `|t_q| > ell_q` is a phantom tight
  separator rather than contact geometry;
- `lem:phantom-tight-separators-can-be-made-inactive` makes the previous
  diagnostic actionable: when `|t_q| > ell_q`, the quarter-turned side axis is
  a strict separator for the same pair, so a replacement side-axis chart can
  make that pair inactive and remove it from that chart's active clearances;
- `lem:side-axis-charts-can-be-phantom-pruned` applies this replacement over
  finitely many selected pair alternatives, producing a compatible chart in
  which every active selected side-axis margin satisfies `|t| <= ell`;
- `cor:support-sign-regular-obstruction-charts-can-be-phantom-pruned`
  propagates the pruning through support-sign regularization and the inactive
  normal form, so every positively stressed selected tilted edge in the
  resulting tilted-cycle obstruction satisfies `|t_q| <= ell_q`;
- every tilted stressed bridge is impossible, so tilted stressed edges live in
  cyclic cores;
- every nontrivial stress-support component carries positive exposed load on
  both sides and can be renormalized to unit exposed load;
- a span stress meeting both exposed sides either has a tilted cycle or a
  horizontal selected-axis spanning component.

Primary labels:

- `cor:tilted-stress-vertical-circulation`
- `cor:tilted-vertical-flux-cycle-decomposition`
- `cor:directed-tilted-cycles-upward-normals`
- `cor:directed-tilted-cycles-tangential-closure`
- `cor:directed-tilted-cycles-downward-tangency`
- `cor:one-sided-tilted-cycles-tangential-sign-change`
- `cor:one-sign-tangency-forces-two-sided-axes`
- `cor:one-sign-tangency-opposite-weighted-side-biases`
- `cor:one-sign-tangency-side-split-bias`
- `cor:one-sign-tangency-side-ratio-inversion`
- `cor:tilted-cycles-side-or-sign-variation`
- `cor:tilted-cycles-have-transition-indices`
- `cor:no-tangential-transitions-one-sign-tangency`
- `cor:clean-tilted-cycles-repeated-torque-opposition`
- `cor:clean-tilted-cycles-torque-gated-ratio-inversion`
- `cor:large-transported-tangencies-force-compensation`
- `cor:clean-transported-side-transitions-small-tangency`
- `cor:clean-large-side-transitions-export-transport`
- `cor:mixed-large-side-transitions-exported-support-sign`
- `cor:double-exported-side-transitions-support-offset-opposition`
- `lem:support-offset-signs-diagonal-side-tests`
- `cor:large-side-gates-support-diagonal-tests`
- `cor:clean-side-transitions-small-or-support-constrained`
- `cor:clean-tilted-cycles-large-support-or-repeated-small-gates`
- `cor:repeated-small-gates-two-edges-or-one-edge-excursion`
- `cor:one-edge-excursions-isolated-side-runs`
- `cor:singleton-small-branch-two-side-transitions`
- `cor:singleton-small-branch-pins-ratio-inversion`
- `cor:singleton-small-branch-side-bias-inequalities`
- `cor:singleton-small-branch-small-complementary-run`
- `cor:singleton-small-branch-shallow-complementary-lean`
- `cor:singleton-small-branch-subdiagonal-complementary-axis`
- `cor:singleton-small-branch-near-vertical-axis`
- `cor:singleton-small-no-near-vertical-triangular-residual`
- `cor:triangular-singleton-residual-superdiagonal-axis`
- `cor:triangular-singleton-residual-long-low-ratio-edge`
- `cor:triangular-singleton-residual-impossible`
- `cor:clean-tilted-cycles-three-gate-branches`
- `cor:directed-tilted-cycles-normal-turning`
- `lem:side-axis-margin-angular-derivative`
- `lem:tangential-support-offset-bound`
- `cor:normal-turning-vertices-need-angular-compensation`
- `cor:isolated-normal-turning-balance-opposite-signs`
- `cor:isolated-normal-turning-torque-opposition`
- `cor:transported-torque-arms-tangential-offsets`
- `cor:span-stress-bridges-horizontal`
- `cor:span-stress-cycle-core-reduction`
- `cor:span-stress-tilted-cycle-or-horizontal-span`

Remaining proof gap:

Rule out a positive tilted selected-axis cycle in an inactive minimizer, or
show that such a cycle can be locally unjammed unless it feeds a horizontal
span obstruction.

Promising route:

Use angular stationarity plus vertical circulation.  The desired statement is
not a contact-graph classification; it should be a directed-cycle obstruction
for the decomposed vertical-flux cycles, using their upward-normal contact
equalities and the forced normal-turning vertices as the places where angular
stationarity must balance distinct incident axes.  The next local obstruction
is to use `lem:side-axis-margin-angular-derivative` to convert each isolated
balance into a statement about tangential support offsets.  After
`cor:isolated-normal-turning-balance-opposite-signs`, such a vertex can only
survive if the two incident angular derivatives are both zero or have opposite
signs; geometrically, the two torque arms must vanish or oppose each other.
The new target is to show that a directed tilted cycle cannot arrange this
opposition at all forced normal-turning vertices unless some off-cycle or
support-sign term supplies angular compensation.  That compensation should
then feed a horizontal span obstruction.  The relevant outside language may be
prestress stability or second-order rigidity for tensegrity frameworks.

The local split is now clearer: fixed-normal torque arms are uniformly bounded
support offsets, while transported-normal torque arms contain the tangential
center offset of the contact, up to a bounded support correction.  The
transported terms are the hard case, but
`cor:directed-tilted-cycles-tangential-closure` shows that the same tangential
coefficients are globally constrained by cycle closure.  After
`cor:no-tangential-transitions-one-sign-tangency` and
`cor:clean-tilted-cycles-repeated-torque-opposition`, the remaining clean
cycle survivor has one strict tangential sign, selected axes crossing the
vertical side at least twice, and repeated isolated torque opposition at those
side-crossing normal-turning vertices.  The one-sign case also has opposite
weighted side biases by
`cor:one-sign-tangency-opposite-weighted-side-biases`: the `ell`-weighted
selected axes lean with the tangential sign, while the `|t|`-weighted selected
axes lean against it.  The side-split version
`cor:one-sign-tangency-side-split-bias` says this as a competition between the
two strict side classes, and
`cor:one-sign-tangency-side-ratio-inversion` forces a corresponding
side-to-side inversion of the ratios `|t|/ell`.  The relaxed scalar model
shows that this ratio inversion can be transported around a closed cycle if
we forget the square-contact and angular data.  A promising next lemma must
therefore be sharper: the torque-gated normal form should be combined with
transport choices and bounded support offsets to show that every attempted
clean transport either violates isolated torque opposition or requires an
off-cycle/support-sign angular compensation term.  Such compensation is the
natural candidate for feeding a horizontal span obstruction.  The first
concrete version is now
`cor:clean-transported-side-transitions-small-tangency`: if a clean
side-transition is transported on both incident edges by the turning square,
then one adjacent tangential coefficient is at most `1/sqrt(2)`.  Thus any
clean cycle whose torque-gated side transitions are all adjacent to large
tangencies must avoid double transport at those gates, forcing a restricted
transport pattern.  Equivalently, by
`cor:clean-large-side-transitions-export-transport`, such large gates export
at least one incident selected axis to a neighbouring endpoint.  The next
cycle-level question is whether these exported transport choices and their
forced support-offset signs can be arranged around every large gate without
creating a tangential transition, vertical axis, or outside angular
compensation.  The mixed-transport case is now constrained by
`cor:mixed-large-side-transitions-exported-support-sign`; the remaining
double-export subcase is constrained by
`cor:double-exported-side-transitions-support-offset-opposition`.  The
support-offset signs are now geometric by
`cor:large-side-gates-support-diagonal-tests`: the mixed case chooses a side
of the support diagonal for the exported normal, and the double-export case
puts the two exported normals on opposite support-diagonal sides unless both
are support-diagonal.  Thus every
large clean side gate is now in one of three local forms:

1. double transport by the turning square is impossible;
2. mixed export forces the exported support offset to have sign opposite to
   the common tangential sign;
3. double export forces opposite fixed-normal support offsets, unless both
   incident normals are support-diagonal directions for the turning square.

The relaxed scalar witness in `tilted-cycle-relaxed-models.md` also shows that
large gates are not forced by the scalar identities: all side transitions can
have one small adjacent tangency.  It also fails the new
projection-realization filter on one edge, where `|t_q|/ell_q > 1`; so the
support-sign-regular obstruction can be moved to a phantom-pruned chart before
the stress normal form is applied.  Thus the tilted branch may now assume all
positively stressed selected tilted edges satisfy `|t_q| <= ell_q`.  The next
split is genuine and is now recorded by
`cor:clean-tilted-cycles-large-support-or-repeated-small-gates`: either a
clean tilted cycle has a support-constrained large side gate, or it has at
least two small-adjacent side-transition indices.  The repeated-small branch
now has a first internal split by
`cor:repeated-small-gates-two-edges-or-one-edge-excursion`: either two
distinct small tangency edges have to be placed around side transitions, or a
single small edge is a one-edge excursion into the opposite horizontal side.
By `cor:one-edge-excursions-isolated-side-runs`, the latter case is exactly
a small isolated one-edge run in the cyclic word of horizontal side classes.
Moreover, `cor:singleton-small-branch-two-side-transitions` shows that in the
true singleton-small branch this one edge accounts for the only two side
transitions in the cycle.
The ratio inversion is then pinned by
`cor:singleton-small-branch-pins-ratio-inversion`: if the singleton edge lies
on the \(|t|\)-winning side, it is the high-ratio witness despite
\(|t_p|/\ell_p\leq1/\sqrt2\); if it lies on the \(\ell\)-winning side, some
edge in the long complementary side run has a strictly larger ratio.
The side-bias form in
`cor:singleton-small-branch-side-bias-inequalities` is probably the most useful
next target: either a single small edge controls the whole complementary
\(|t|\)-weighted horizontal projection, or a single edge's \(\ell\)-weighted
horizontal projection dominates the whole complementary side run.
The compact form is
`cor:singleton-small-branch-small-complementary-run`: in the singleton branch,
one of the two complementary-run projections is uniformly small
\((<1/\sqrt2\) in the \(|t|\)-weight, or \(<\sqrt2\) in the
\(\ell\)-weight).
The latest geometric form is
`cor:singleton-small-branch-shallow-complementary-lean`: either the two
complementary edges adjacent to the singleton side excursion have total
horizontal lean \(<1\), or the whole complementary side run has total
horizontal lean \(<\sqrt2\).  This is a plausible entry point for a contact
realization argument, because it says the long side run is forced close to
vertical in aggregate.
The immediate local consequence is
`cor:singleton-small-branch-subdiagonal-complementary-axis`: for a cycle of
length at least three, some complementary selected axis is closer to vertical
than a diagonal side axis.  The sharpened consequence
`cor:singleton-small-branch-near-vertical-axis` says that, except for the
triangular case where the singleton lies on the \(\ell\)-winning side, the
axis can be chosen with horizontal component \(<1/2\).  The named residual
`cor:singleton-small-no-near-vertical-triangular-residual` identifies the only
way this could fail; the two sharpenings
`cor:triangular-singleton-residual-superdiagonal-axis` and
`cor:triangular-singleton-residual-long-low-ratio-edge` make that residual
very rigid.  The closure comparison in
`cor:triangular-singleton-residual-impossible` then rules it out: the
horizontal closure leaves less than one unit of complementary tangential work,
while vertical closure demands more than one.  Thus the singleton-small branch
now always contains a complementary selected axis with horizontal component
\(<1/2\).  The next geometric question is whether such a near-vertical
complementary axis can pass through the two torque-gated side transitions of a
singleton side excursion.  The first post-residual split,
`cor:singleton-near-verticality-adjacent-or-buried`, says that either the
near-vertical axis is adjacent to one of those gates, or it lies in an
internal complementary run whose total horizontal lean is \(<\sqrt2-1\).
The side-class version
`cor:singleton-near-verticality-side-class-refinement` shows that the buried
case occurs only with the singleton edge on the \(\ell\)-winning side; the
\(|t|\)-winning singleton case always has the two transition-adjacent
complementary leans summing to less than one.
The nonadjacent version
`cor:nonadjacent-near-verticality-long-superdiagonal-singleton` further says
that the buried case must pair the shallow internal run with a long
superdiagonal singleton edge satisfying
\(\ell_pX_p>1+\sum_JX_q\).
The same buried branch also has the adjacent-work bound
`cor:nonadjacent-singleton-adjacent-tangential-work`, so the two gates spend
more than \(1/\sqrt2\) of \(|t|\)-weighted horizontal work even though the
near-verticality is internal.  After phantom pruning this becomes
`cor:phantom-pruned-buried-singletons-high-adjacent-work`: the same two
transition-adjacent edges also spend more than \(1/\sqrt2\) of
\(\ell\)-weighted horizontal work, with \(1/\sqrt2<|t_q|\leq\ell_q\) on each
edge.  The first local torque consequence is
`cor:high-transport-singleton-gates-constrain-small-edge`: if one of those
high adjacent normals is transported by the turning square, the singleton
edge at that gate must carry either a dominating transported support
correction or an exported support offset with the opposite sign.
If both high adjacent normals are transported at their respective gates,
`cor:double-high-transport-singleton-pins-both-supports` makes this a
two-ended singleton constraint and upgrades the small singleton tangency to a
strict inequality.
Consequently the exact-threshold singleton case is forced into an exported
high-normal branch by `cor:threshold-singleton-gates-export-high-normal`.
After phantom pruning, the current endpoint is the transport split
`cor:phantom-pruned-buried-singletons-transport-split`: an exported realized
high adjacent normal, or a pinned strict singleton support pattern.
At exact singleton threshold, only the first alternative remains by
`cor:threshold-buried-singletons-realized-exported-high-normal`.
If the other high adjacent normal remains gate-transported, then
`cor:exact-threshold-high-transport-exports-singleton` forces the singleton
normal to be exported with the opposite fixed support sign at that endpoint.
Thus `cor:exact-threshold-buried-singletons-export-patterns` reduces the
exact-threshold buried branch to either a double high-export pattern or a
single high export paired with an opposite-sign singleton export at the
remaining gate.
The exported-high gate itself is not free: by
`cor:exact-threshold-exported-high-gates-support-constrained`, it also carries
either a weak opposite-sign support constraint on the high normal or a
zero/opposition constraint between the two exported fixed support offsets.
The support-diagonal translation is
`cor:exact-threshold-exported-high-gates-support-diagonal-tests`.
The packaged branch statement is
`cor:clean-tilted-cycles-three-gate-branches`: every clean tilted cycle of
length at least three must now fall into one of three explicit targets, namely
a support-constrained large gate, two distinct small transition-adjacent
tangencies, or a singleton-small side excursion with a complementary selected
axis satisfying \(|(m_q)_x|<1/2\).
The focused target map is `tilted-gate-targets.md`.  The remaining subbranches
must use contact realization, placement, or component coupling rather than more
scalar closure.

## Horizontal Selected-Axis Spans

Forest charts already force the obstruction into a horizontal selected-axis
path:

- acyclic side-axis alternatives force a left-to-right path with horizontal
  selected margins;
- such a path satisfies signed horizontal projection-touching equations;
- isolated acyclic paths are either squeezable or coefficient-extreme;
- isolated monotone paths cannot survive in inactive minimizers, so isolated
  survivors must backtrack.

Primary labels:

- `cor:forest-side-axis-alternatives-force-horizontal-spans`
- `cor:acyclic-side-axis-alternatives-force-horizontal-selected-paths`
- `lem:horizontal-selected-margins-projection-equalities`
- `cor:acyclic-stress-paths-signed-projection-touching`
- `cor:inactive-acyclic-stress-paths-isolated-extreme`
- `cor:inactive-isolated-acyclic-stress-paths-backtrack`

For tree stress components:

- every tree edge is horizontal cut flux;
- load-free degree-two vertices transmit one flux;
- the reduced load-and-branch skeleton is a signed Kirchhoff flow;
- every skeleton edge lies on a directed source-to-sink load path;
- branching requires branching exposed load;
- a single-source single-sink tree collapses to one constant-flux path.

Before imposing a tree hypothesis, all-horizontal connected components already
have a useful directed-flow structure.  By
`cor:all-horizontal-stress-components-monotone-flow`, orienting each stressed
edge by increasing horizontal coordinate gives a nonnegative acyclic flow, and
every stressed edge lies on a directed path from positive left exposed load to
positive right exposed load.  Thus cyclic all-horizontal cores are not
load-free circulations; they are split/merge networks of monotone
source-to-sink paths.  By
`cor:all-horizontal-unit-components-path-decomposition`, after unit-load
renormalization the entire component is a positive weighted superposition of
such monotone boundary-to-boundary projection-touching paths, with total path
weight `1`.  Each such path with `m` contacts also satisfies the width window
`m <= w <= (1/2 + 1/sqrt(2)) m`, by
`cor:all-horizontal-flow-path-contact-count`.  By
`cor:inactive-horizontal-flow-paths-need-interaction`, each path in such a
decomposition must visibly interact with the rest of the packing in an
inactive minimizer: a nonconsecutive path contact, an attachment touching the
path, or an off-path component spanning both exposed sides.
The first interaction case is impossible:
`cor:monotone-flow-nonconsecutive-contacts-impossible` says nonconsecutive
path squares are closed-disjoint, because two path edges force horizontal
separation at least \(2\), while intersecting closed unit squares have centers
at distance at most \(\sqrt2\).  Hence
`cor:inactive-horizontal-flow-paths-need-external-interaction` says every
monotone flow path must interact externally, either through a path attachment
or through an off-path component spanning the exposed sides.  Moreover
`cor:stressed-attachments-are-flow-path-couplings` says that an attachment to
a square in the same all-horizontal stress component is really a coupling to
another monotone source-to-sink flow path in the same decomposition; if the
attachment contact is stressed, one of the decomposed paths uses that edge.
The stressed-edge subcase is graph-theoretically local:
`cor:stressed-path-couplings-create-flow-network-events` says the touched
path vertex is an exposed endpoint of the second path, lies on a shared
adjacent stressed edge, or has a genuinely additional incident stressed edge.
When the shared-edge alternative occurs,
`cor:shared-flow-path-intervals-end-at-load-or-branches` enlarges it to a
maximal common directed interval whose two endpoints are exposed-load vertices
or genuine positive-flow branch vertices.  Consequently
`cor:branch-free-flow-corridors-path-unique` removes the branch-free
degree-two corridor case: any decomposed path sharing a stressed edge with
such a corridor is the same corridor, and no stressed off-path attachment can
touch its interior.  In an inactive minimizer,
`cor:branch-free-inactive-corridors-need-passive-or-endpoint-blockers` then
leaves only endpoint attachments, passive or unstressed internal blockers, or
off-path spanning components for such corridors.  If the endpoints are clean
and no off-path component spans, then
`cor:endpoint-clean-branch-free-corridors-have-unstressed-internal-blockers`
leaves a single residual obstruction: an unstressed internal blocker.  If that
blocker lies in the same all-horizontal stress component, then
`cor:same-component-passive-blockers-ride-edge-disjoint-paths` places it on a
second monotone flow path that shares no stressed edge with the corridor.
The complementary clean external-blocker branch now has its own dual
obstruction:
`cor:clean-external-residuals-need-zero-time-dual-obstruction` says that, if
endpoint blockers, off-path spanning components, and same-component cross-path
blockers are all excluded, then the current external blocker contacts cannot
be opened by one-sided component translations during a corridor squeeze; a
zero-time Farkas certificate must appear instead.  The promotion step is
`prop:opened-external-blockers-promote-corridor-squeeze`.  The Farkas
certificate can be chosen support-minimal, and then
`prop:minimal-zero-time-blocker-duals-one-component` and
`cor:one-component-zero-time-blocker-obstruction` localize it to contacts
with one off-corridor contact component.  The clean external branch is
therefore a one-component obstruction, not a simultaneous multi-obstacle
atlas.  A planar Caratheodory argument then gives
`prop:one-component-blocker-duals-three-contact-support` and
`cor:external-blocker-duals-three-contact-core`: the one-component
obstruction can be represented using at most three current blocker contacts.
The conic refinement `prop:three-contact-blocker-cores-balanced` and
`cor:external-blocker-cores-two-contact-or-balanced` says more: either two
contacts suffice, or the three-contact core is a positive balanced circuit in
the \((A_b,c_b)\)-plane.
The remaining two-contact branch is scalar:
`prop:two-contact-blocker-cores-mixed` says that, unless one contact already
certifies the obstruction, the two contacts have opposite translation roles.
The packaged endpoint is `cor:external-blocker-core-trichotomy`.
The translation coefficient in this endpoint is concrete:
`lem:external-translation-coefficients-normal-components` gives
`c_b = (n_b)_x` after orienting each blocker normal from the corridor square
toward the off-corridor component, and
`cor:external-blocker-cores-normal-coordinates` records the same endpoint in
the `(A_b, (n_b)_x)` plane.  The companion
`lem:external-blocker-corridor-work-formula` expands `A_b` into selected
center velocity and selected angular terms, so the remaining external-blocker
problem is now an explicit local normal/velocity calculation.
The first filter is
`cor:no-bad-normal-work-no-one-contact-core`: once the chosen corridor squeeze
opens every one-contact-compatible bad-normal contact by positive
selected-square work, the one-contact alternative is gone and only mixed
two-contact or balanced three-contact external cores remain.
The second filter is
`prop:mixed-two-contact-cores-determinant-gate`: a mixed two-contact core
must be an opposite-normal pair satisfying the side-specific work signs and
the determinant inequality
`(n_{b_+})_x A_{b_-} - (n_{b_-})_x A_{b_+} <= 0`.
The final balanced filter is
`prop:genuine-balanced-triples-determinant-sign`: a genuine balanced
three-contact circuit has three cyclic determinants with one common nonzero
sign; a collinear balance hides a two-contact zero-sum subcertificate.  The
combined endpoint is `cor:finite-external-core-checklist`.  Its
contrapositive, `cor:external-core-free-corridors-have-another-residual`,
records that without one of these finite normal-work patterns the
branch-free corridor residual must be endpoint, off-path-spanning, or
same-component cross-path rather than clean external.
Writing `c = 1/2 + 1/sqrt(2)`, the integer contact-count condition is empty
in the explicit span intervals
`(0,1)`, `(c,2)`, `(2c,3)`, `(3c,4)`, and `(4c,5)`; by
`cor:all-horizontal-flow-forbidden-width-bands`, those widths cannot support
an all-horizontal unit-load branch at all.
Consequently, by `cor:forbidden-span-bands-force-tilted-cycles`, if a
discontinuity has inactive-minimizer center span in one of those bands, every
support-sign-regular obstruction chart is forced into the tilted-cycle
alternative.

Primary labels:

- `cor:all-horizontal-stress-components-monotone-flow`
- `cor:all-horizontal-unit-components-path-decomposition`
- `cor:all-horizontal-flow-path-contact-count`
- `cor:all-horizontal-flow-forbidden-width-bands`
- `cor:inactive-horizontal-flow-paths-need-interaction`
- `cor:monotone-flow-nonconsecutive-contacts-impossible`
- `cor:inactive-horizontal-flow-paths-need-external-interaction`
- `cor:stressed-attachments-are-flow-path-couplings`
- `cor:stressed-path-couplings-create-flow-network-events`
- `cor:shared-flow-path-intervals-end-at-load-or-branches`
- `cor:branch-free-flow-corridors-path-unique`
- `cor:branch-free-inactive-corridors-need-passive-or-endpoint-blockers`
- `cor:endpoint-clean-branch-free-corridors-have-unstressed-internal-blockers`
- `cor:same-component-passive-blockers-ride-edge-disjoint-paths`
- `cor:tree-stress-edges-carry-cut-flux`
- `cor:load-free-degree-two-tree-vertices-transmit-one-flux`
- `cor:horizontal-tree-stresses-load-branch-skeleton`
- `cor:horizontal-tree-skeletons-kirchhoff-balance`
- `cor:horizontal-tree-skeleton-edges-on-load-paths`
- `cor:horizontal-tree-skeleton-flow-path-decomposition`
- `cor:horizontal-tree-skeleton-branching-needs-branching-load`
- `cor:horizontal-tree-single-source-sink-one-edge`

For single-source tree spans, the residual alternatives are explicit:

1. a repeated exposed-side vertex on the path;
2. an off-path square touches the path;
3. an off-path contact component spans both exposed sides;
4. the path is coefficient-extreme and backtracking.

The first alternative contains a balanced side-return excursion.

Primary labels:

- `cor:inactive-single-source-tree-stresses-zigzag-extreme`
- `cor:inactive-single-source-tree-stress-residual-alternatives`
- `cor:single-source-tree-repeated-side-balanced-excursion`
- `cor:isolated-acyclic-stress-backtracking-runs-extreme`
- `cor:isolated-acyclic-stress-path-walk-stays-inside`
- `cor:isolated-acyclic-stress-backtracking-runs-paid`
- `cor:shortest-isolated-stress-zigzags-axis-minimal`
- `cor:four-edge-isolated-stress-zigzags-impossible`

Remaining proof gaps:

- handle the external interactions forced on monotone horizontal source-to-sink
  paths: passive path attachments, path-path couplings, and off-path spanning
  components;
- compare the explicit forbidden all-horizontal span bands with the exact
  small-width strip regimes and any possible first-jump widths;
- handle branching tree skeletons with multiple exposed loads;
- turn balanced side-return excursions into squeezes or contradictions;
- handle passive path attachments and off-path spanning components without
  starting a contact-graph atlas;
- finish the coefficient-extreme backtracking zigzag classification or replace
  it by a general unjamming theorem.

The focused working note `horizontal-span-targets.md` now separates these
remaining horizontal cases into monotone path interactions, tree residuals,
and three concrete next-lemma shapes: first blocker, path-path coupling
compression, and minimal off-path spanning.

## Contact-Level Local Obstructions

The inactive minimizer is also constrained directly as a packing, independent
of the KKT chart:

- it is not left-squeezable;
- it is horizontally braced;
- it fails the finite-order pathwise, first-order, rotating, and
  fixed-orientation squeeze tests;
- it has a local contact obstruction trichotomy: support-linear locked
  stress, nonlocked positive potential cycle, or mixed locked/nonlocked
  spanning structure;
- it has an algebraic local obstruction normal form combining these facts.

Primary labels:

- `prop:inactive-width-minimizers-not-left-squeezable`
- `prop:inactive-width-minimizers-horizontally-braced`
- `cor:inactive-width-minimizers-fail-finite-order-squeezing`
- `cor:inactive-width-minimizer-local-obstruction-profile`
- `cor:inactive-width-minimizer-local-obstruction-trichotomy`
- `cor:algebraic-local-obstruction-normal-form`

Source file:

- `tex/04e-inactive-obstructions-and-shelves.tex`

This contact-level trichotomy is useful diagnostically, but it is not yet the
main proof route.  It is more likely to supply local replacements for the
remaining horizontal-span cases.

## First-Jump Collars

If \(k\) is the first threshold with a discontinuity, then all lower threshold
functions are continuous.  The shelf argument now gives a sharper local
capacity statement:
`cor:first-jump-exact-lower-count-collars` says that, at a first \(k\)-jump,
every height in the open jump shelf has a left neighbourhood in which the
capacity is exactly `k-1`.  The equivalent wall formulation is
`cor:first-jump-one-center-capacity-birth`: at each shelf height, the capacity
jumps from exactly `k-1` just left of the wall to at least `k` at the wall.
The strengthened version `cor:first-jump-uniform-shelf-collars` makes this
uniform over any compact height subinterval inside the shelf: there is one
left collar in which every rectangle with height between `B` and `Y` has
capacity exactly `k-1`.
Since the first four thresholds are continuous,
`cor:minimal-discontinuities-higher-count-capacity-births` packages any global
counterexample as a least-cardinality one with `k >= 5` and the same
one-center-birth behaviour.  The wall witnesses are additionally braced:
`cor:first-jump-wall-packings-braced-births` combines the birth formulation
with the jump-wall obstruction, so every shelf-height wall packing has full
horizontal span and exposed vertical ranges crossing in both directions.
The stress side is now packaged in
`cor:minimal-bad-thresholds-saturated-stress-birth-witnesses`: a minimal
counterexample has an algebraic inactive-minimizer witness at algebraic shelf
heights `B<Y`, a uniform exact `(k-1)` capacity collar immediately to the left
for every height in `[B,Y]`, and, after support-sign regularization of any
compatible side-axis choice, one of the two surviving stress topologies: a
tilted selected-axis cycle or an all-horizontal selected-axis spanning
component.

This converts the first-jump branch into a saturated-lower-count problem.  A
possible next target is to compare a \(k\)-packing on the shelf wall with the
nearby exact \((k-1)\)-packing collars: if the missing square can be inserted
or traded along a continuous lower-threshold family, the first jump is ruled
out.

There is also a local affine-squeeze diagnostic:
`cor:minimal-bad-witnesses-have-non-rising-contact` says that the algebraic
minimal-bad witness must contain a contact for which every tight separating
axis is non-rising under vertical stretch.  Thus any candidate survivor cannot
have all contacts opened by the fixed-orientation affine squeeze criterion.
The geometric strengthening
`lem:non-rising-tight-contacts-horizontal-work` turns such a contact into at
least one unit of horizontal center separation.  Consequently
`cor:no-jumps-below-unit-width` rules out all jump widths below `1`, and
`cor:thresholds-continuous-below-unit-width` gives a genuine continuity region
for every threshold on `[0,1)`.  Combining this with the exact strip formula
at the endpoint gives `cor:thresholds-continuous-up-to-unit-width`: every
threshold is continuous on `[0,1]`.  Equivalently,
`cor:inactive-minimizers-have-unit-width` says every positive-width inactive
width minimizer has span strictly larger than `1`, while
`cor:minimal-bad-witnesses-unit-horizontal-contact-span` puts the sharper
unit-horizontal-contact requirement on the minimal algebraic witness.

## Current Best Attack Order

1. **Import rigidity language.**
   Build a precise dictionary between side-axis active charts and tensegrity
   frameworks with objective load.  The hoped-for theorem is a second-order or
   prestress-stability statement that turns a zero-height-load width minimum
   into either a squeeze or one of the already isolated stress motifs.

2. **Prove a tilted-cycle obstruction.**
   Use vertical circulation and angular stationarity.  A successful cycle
   theorem would remove one of the two remaining branches without enumerating
   contact graphs.

3. **Compress horizontal span stresses.**
   For trees, reduce branching flows to source-to-sink paths and prove that
   every path residual either squeezes or splits into a smaller obstruction.
   For cyclic horizontal cores, use the monotone-flow reduction: there is no
   horizontal circulation in the increasing-\(x\) orientation, only path
   splitting and merging in a weighted source-to-sink path decomposition.
   Every decomposed monotone path must now pay for survival by one of the
   visible interaction alternatives.

4. **Use computation only on stress motifs.**
   Search should target coefficient-extreme zigzags, horizontal stress
   decompositions, and tilted-cycle stationarity equations.  A catalogue of
   `k = 5` packings is not the right artifact.

## Practical Next Artifacts

- `rigidity-dictionary.md`: translate active-chart/KKT terms into tensegrity
  and jamming terms.  This now exists and should be refined as the relevant
  rigidity literature is read more carefully.
- `pure-singular-targets.md`: status note recording that the pure internal
  separation branch is closed by the dot-with-centers identity and that the
  support-sign-only residue is removed by support-sign regularization.
- `horizontal-span-targets.md`: separate tree, cyclic-core, and attachment
  cases, with proposed non-atlas squeeze or reduction targets for each.
