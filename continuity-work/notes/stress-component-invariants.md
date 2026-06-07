# Stress Component Invariants

This note records the component-level consequences of the span-stress
virtual-work identity.  These are useful because they reduce the remaining
tilted-cycle and horizontal-span branches to connected stress supports.

## Formal Invariants

Let \(C\) be a connected component of the positive stress-support graph in a
normalized span stress.  The same statements apply to a positive-load singular
stress after dividing by its exposed-load total.  Write

```tex
\lambda_C = \sum_{r \in C \cap L} \alpha_r
```

for its left exposed load.  The cut-balance equation gives the same value on
the right exposed side.  The component virtual-work identity is

```tex
\lambda_C w =
  \sum_{e \in E(C)} \mu_e (h_i(n_e) + h_j(n_e)).
```

Consequences:

- a positive-width component containing any stressed edge has
  `\lambda_C > 0`;
- every nontrivial positive-stress component meets both exposed sides;
- after dividing all component multipliers by `\lambda_C`, the component is a
  unit-load normalized force-balance system on its own vertices;
- tilted cycles cannot live in load-free components;
- positive-load singular stresses have the same connected-component
  reduction after normalization.

The TeX labels are `cor:normalized-span-stress-spanning-component` and
`cor:nontrivial-span-stress-components-renormalize`; positive-load singular
stresses inherit them through
`cor:singular-stress-positive-load-reduces-to-span-stress`.

## Use In The Remaining Branches

Tilted-cycle branch:

- it is enough to study a connected stress component with unit exposed load;
- any tilted cycle belongs to such a component, not to a disposable internal
  self-stress;
- `cor:tilted-vertical-flux-cycle-decomposition` orients the tilted stressed
  edges by the sign of `\mu_e (n_e)_y` and decomposes the resulting
  nonnegative circulation into directed simple cycles;
- `cor:directed-tilted-cycles-upward-normals` rewrites each such directed
  cycle with upward selected side axes and projected edge lengths in
  `[1, sqrt(2)]`;
- `cor:directed-tilted-cycles-tangential-closure` decomposes each edge into
  upward-normal and tangential coefficients and shows the tangential
  coefficients must close a strictly positive upward contribution;
- `cor:directed-tilted-cycles-downward-tangency` turns this closure into a
  signed vertical imbalance: some tangential displacement must have negative
  vertical component, and the total tangential size is bounded below by the
  total upward normal contribution;
- `cor:one-sided-tilted-cycles-tangential-sign-change` adds that if the
  upward selected axes all lean weakly to the same horizontal side, then the
  tangential coefficients must change sign;
- `cor:one-sign-tangency-forces-two-sided-axes` gives the dual obstruction:
  if the tangential coefficients all have one weak sign, then the upward
  selected axes must lean to both horizontal sides;
- `cor:one-sign-tangency-opposite-weighted-side-biases` strengthens the
  one-strict-sign case: the `ell`-weighted selected-axis horizontal bias and
  the `|t|`-weighted horizontal bias have opposite signs, and the latter is
  bounded below by the total upward normal contribution;
- `cor:one-sign-tangency-side-split-bias` gives the same invariant after
  splitting the selected axes by horizontal side relative to the tangential
  sign: the `ell`-weighted and `|t|`-weighted projection winners are opposite
  side classes;
- `cor:one-sign-tangency-side-ratio-inversion` converts that side split into
  a ratio statement: the `|t|`-winning side contains an edge with larger
  `|t|/ell` than some edge on the `ell`-winning side;
- `cor:tilted-cycles-side-or-sign-variation` packages these one-sided
  obstructions as a dichotomy: every directed tilted cycle has either
  tangential sign variation or selected axes leaning to both horizontal sides;
- `cor:tilted-cycles-have-transition-indices` localizes this variation at
  least twice around the cycle, giving either tangential sign transitions or
  horizontal-side transitions of selected axes; the latter are normal-turning
  vertices unless a vertical selected axis is incident;
- `cor:no-tangential-transitions-one-sign-tangency` says that if the
  tangential transition alternative is absent, then all tangential
  coefficients have one strict sign, forcing selected axes to lean to both
  horizontal sides;
- `cor:clean-tilted-cycles-repeated-torque-opposition` isolates the clean
  survivor: if tangential transitions, vertical selected axes, and outside
  angular compensation are all absent at the relevant side-crossing vertices,
  then at least two side-crossing normal-turning vertices must balance by
  isolated torque-arm opposition;
- `cor:clean-tilted-cycles-torque-gated-ratio-inversion` combines the clean
  hypotheses with the ratio inversion: the edges witnessing the side-to-side
  `|t|/ell` inversion are separated by torque-gated side transitions;
- `cor:large-transported-tangencies-force-compensation` adds a transport
  filter: a normal-turning vertex with same-sign adjacent tangencies larger
  than `1/sqrt(2)` cannot be isolated if both incident selected normals are
  transported by the turning square;
- `cor:clean-transported-side-transitions-small-tangency` says that, in the
  clean survivor, every side transition with double transport by the turning
  square has a small adjacent tangency;
- `cor:clean-large-side-transitions-export-transport` rewrites the same
  constraint in the useful contrapositive form: a clean side transition with
  both adjacent tangencies larger than `1/sqrt(2)` must transport at least one
  incident selected axis with the neighbouring endpoint;
- `cor:mixed-large-side-transitions-exported-support-sign` says that if a
  large clean side transition exports exactly one incident selected axis, then
  the fixed-normal support offset on that exported edge has sign opposite to
  the common tangential sign;
- `cor:double-exported-side-transitions-support-offset-opposition` says that
  if both incident axes are exported, then the two fixed-normal support
  offsets at the turning square either both vanish, forcing support-diagonal
  incident normals, or have opposite signs;
- `lem:support-offset-signs-diagonal-side-tests` and
  `cor:large-side-gates-support-diagonal-tests` reinterpret those offset
  signs as side-of-support-diagonal conditions for the exported normals;
- `cor:clean-side-transitions-small-or-support-constrained` packages the
  clean side-transition branch: each side transition either has a small
  adjacent tangency, or is large and falls into the mixed/double-export
  support-offset alternatives;
- `cor:clean-tilted-cycles-large-support-or-repeated-small-gates` globalizes
  the local branch: every clean tilted cycle either has a support-constrained
  large side transition, or has at least two side-transition indices adjacent
  to small tangencies;
- `cor:repeated-small-gates-two-edges-or-one-edge-excursion` splits the
  repeated-small alternative into two distinct small tangency edges, or a
  single small tangency edge forming a one-edge excursion between consecutive
  side-transition vertices;
- `cor:one-edge-excursions-isolated-side-runs` rewrites the one-edge
  excursion as an isolated one-edge run in the cyclic side-class word;
- `cor:singleton-small-branch-two-side-transitions` sharpens the complementary
  singleton-small branch: if no large support-constrained gate and no two
  distinct small transition-adjacent edges occur, then that singleton small
  edge is adjacent to the only two side transitions;
- `cor:singleton-small-branch-pins-ratio-inversion` says that this singleton
  edge is also forced to be one of the ratio-inversion witnesses;
- `cor:singleton-small-branch-side-bias-inequalities` converts the same
  singleton branch into quantitative side-bias constraints: the singleton
  edge either controls the complementary \(|t|\)-weighted projection, or its
  \(\ell\)-weighted projection dominates the complementary run;
- `cor:singleton-small-branch-small-complementary-run` records the compact
  consequence: the complementary run has either \(|t|\)-weighted horizontal
  projection below \(1/\sqrt2\), or \(\ell\)-weighted horizontal projection
  below \(\sqrt2\);
- `cor:singleton-small-branch-shallow-complementary-lean` converts this into
  horizontal-lean geometry: either the two complementary transition-adjacent
  edges have total horizontal lean below \(1\), or the whole complementary run
  has total horizontal lean below \(\sqrt2\);
- `cor:singleton-small-branch-subdiagonal-complementary-axis` records the
  resulting local target for cycles of length at least three: some
  complementary selected axis is closer to vertical than a diagonal side
  axis;
- `cor:singleton-small-branch-near-vertical-axis` sharpens the singleton
  target except in the triangular \(\ell\)-winner case: the complementary
  selected axis can be chosen with horizontal component below \(1/2\);
- `cor:singleton-small-no-near-vertical-triangular-residual` packages that
  exception as a named residual: if all complementary selected axes have
  horizontal component at least \(1/2\), then the cycle has exactly three
  edges and the two complementary axes have total horizontal lean below
  \(\sqrt2\);
- `cor:triangular-singleton-residual-superdiagonal-axis` adds that the
  singleton axis in this residual is superdiagonal, so the exceptional
  triangle has one strongly horizontal singleton axis and two moderate
  complementary axes;
- `cor:triangular-singleton-residual-long-low-ratio-edge` adds that the
  singleton edge is long, has strict tangential ratio below \(1/\sqrt2\), and
  is beaten in ratio by one complementary edge;
- `cor:triangular-singleton-residual-impossible` uses the two scalar closure
  identities to rule out that residual, so the singleton-small branch always
  has a complementary selected axis with horizontal component below \(1/2\);
- `cor:singleton-near-verticality-adjacent-or-buried` splits that endpoint
  into the transition-adjacent near-vertical gate and the buried case where an
  internal complementary run has total horizontal lean below \(\sqrt2-1\);
- `cor:singleton-near-verticality-side-class-refinement` records that the
  buried case is only an \(I_+\) singleton phenomenon; an \(I_-\) singleton
  instead gives total transition-adjacent complementary lean below \(1\);
- `cor:nonadjacent-near-verticality-long-superdiagonal-singleton` strengthens
  the buried branch by forcing a long superdiagonal singleton edge with
  \(\ell_pX_p>1+\sum_JX_q\), \(X_p>1/\sqrt2\), and \(\ell_p>1\);
- `cor:nonadjacent-singleton-adjacent-tangential-work` adds that the two
  transition-adjacent complementary edges still carry more than
  \(1/\sqrt2\) total \(|t|\)-weighted horizontal work;
- `cor:phantom-pruned-buried-singletons-high-adjacent-work` turns that into a
  contact-realized target in phantom-pruned obstruction charts: both adjacent
  complementary edges have \(1/\sqrt2<|t_q|\leq\ell_q\), horizontal component
  at least \(1/2\), and more than \(1/\sqrt2\) total \(\ell\)-weighted
  horizontal work;
- `cor:high-transport-singleton-gates-constrain-small-edge` records the
  corresponding local torque gate: whenever such a high adjacent edge is
  transported with the turning square, isolated angular balance forces the
  small singleton edge to supply either a dominating transported support
  correction or an exported opposite-sign support offset;
- `cor:double-high-transport-singleton-pins-both-supports` records the
  two-gate consequence: double high transport pins one transported singleton
  support correction and one exported singleton support sign, and forces the
  singleton tangency below the small-gate threshold strictly;
- `cor:threshold-singleton-gates-export-high-normal` records the endpoint
  branch: if the singleton tangency equals \(1/\sqrt2\), then one of the high
  adjacent complementary normals must be exported from its gate square;
- `cor:phantom-pruned-buried-singletons-transport-split` packages the
  contact-realized endpoint: exported realized high normal versus
  gate-transported pinned strict singleton support pattern;
- `cor:threshold-buried-singletons-realized-exported-high-normal` says that
  at the exact small threshold the pinned strict branch disappears, leaving a
  realized high exported normal;
- `cor:exact-threshold-high-transport-exports-singleton` adds that an
  exact-threshold gate with gate-transported high normal must export the
  singleton normal and impose the opposite fixed support sign there;
- `cor:exact-threshold-exported-high-gates-support-constrained` adds the
  complementary exported-high gate constraint: if the singleton is transported
  at that gate, the exported high fixed support offset has nonpositive
  \(\varepsilon\)-sign, while double export gives zero or opposite fixed
  offsets;
- `cor:exact-threshold-exported-high-gates-support-diagonal-tests` translates
  the preceding sign constraints into chosen support-diagonal side tests at
  the turning square;
- `cor:exact-threshold-buried-singletons-export-patterns` packages the
  phantom-pruned exact-threshold buried branch: both high adjacent normals are
  exported, or the remaining gate-transported high normal forces singleton
  export with opposite fixed support sign at that endpoint;
- relaxed one-sign scalar tilted cycles satisfying these closure and
  ratio-inversion identities exist, so the obstruction must be ruled out
  using contact-realization, transport-choice, support-offset, or compensation
  data that the scalar model forgets;
- `cor:directed-tilted-cycles-normal-turning` says the upward selected axis
  cannot be constant around the cycle, so every directed tilted cycle has at
  least two normal-turning vertices;
- `cor:normal-turning-vertices-need-angular-compensation` says each such
  vertex is either locally balanced by its two incident cycle margins or needs
  angular compensation from off-cycle stressed margins/support-sign terms;
- `lem:side-axis-margin-angular-derivative` converts the angular derivatives
  in that stationarity equation into tangential support offsets on the chosen
  support-sign branch;
- `lem:tangential-support-offset-bound` shows fixed-normal angular derivatives
  are uniformly bounded support offsets; only transported-normal torque arms
  carry unrestricted tangential center offsets;
- `cor:isolated-normal-turning-balance-opposite-signs` sharpens the local
  two-edge case: without outside angular compensation, the two incident
  angular derivatives must both vanish or have opposite signs;
- `cor:isolated-normal-turning-torque-opposition` rewrites the same isolated
  case as cancellation of two explicit incident torque arms, split according
  to whether the selected normal is transported by the turning square or by
  its neighbour;
- `cor:transported-torque-arms-tangential-offsets` identifies the transported
  arms as tangential center offsets minus bounded support-vector corrections;
- the component still has to transport one unit of horizontal load across the
  full center width while its tilted part carries these directed vertical-flux
  cycles.

Horizontal-span branch:

- disconnected horizontal stress supports split into independent unit-load
  components after renormalization;
- tree reductions can focus on one connected component without tracking
  unrelated stressed components;
- `cor:all-horizontal-stress-components-monotone-flow` turns any connected
  all-horizontal component, even with undirected cycles, into a nonnegative
  acyclic flow after orienting each edge by increasing horizontal coordinate;
- every horizontal stressed edge lies on a monotone directed source-to-sink
  path from left exposed load to right exposed load;
- `cor:all-horizontal-unit-components-path-decomposition` upgrades this to a
  weighted decomposition of any unit-load all-horizontal component into
  monotone boundary-to-boundary projection-touching paths, with total path
  weight `1`;
- `cor:all-horizontal-flow-path-contact-count` says each decomposed path with
  `m` contacts has
  `m <= w <= (1/2 + 1/sqrt(2)) m`, giving immediate forbidden width bands for
  all-horizontal components;
- `cor:all-horizontal-flow-forbidden-width-bands` makes these bands explicit:
  if `c = 1/2 + 1/sqrt(2)`, then all-horizontal unit-load components are
  impossible for `w` in `(0,1)`, `(c,2)`, `(2c,3)`, `(3c,4)`, or `(4c,5)`;
- `cor:forbidden-span-bands-force-tilted-cycles` feeds this back into the
  support-sign-regular obstruction trichotomy: in those span bands, a
  discontinuity obstruction must use the tilted-cycle branch;
- `cor:inactive-horizontal-flow-paths-need-interaction` says that in an
  inactive minimizer every such monotone path must have visible contact
  interaction: a nonconsecutive path contact, an attachment touching the path,
  or an off-path component spanning the exposed sides.
- `cor:monotone-flow-nonconsecutive-contacts-impossible` removes the first
  interaction: nonconsecutive squares on a monotone all-horizontal flow path
  are automatically closed-disjoint;
- `cor:inactive-horizontal-flow-paths-need-external-interaction` therefore
  says every such path must have a path attachment or an off-path component
  spanning the exposed sides.
- `cor:stressed-attachments-are-flow-path-couplings` refines the attachment
  case: if the attached square is in the same all-horizontal stress component,
  it lies on another monotone source-to-sink path in the same decomposition;
  if the attachment contact is stressed, one decomposed path uses that contact
  edge.
- `cor:stressed-path-couplings-create-flow-network-events` localizes that
  stressed-edge subcase at the touched path vertex: the second path has an
  exposed endpoint there, shares an adjacent stressed edge with the first
  path, or creates a genuinely additional incident stressed edge.
- `cor:shared-flow-path-intervals-end-at-load-or-branches` enlarges a shared
  adjacent edge to a maximal common directed interval whose endpoints are
  exposed-load vertices or true positive-flow branch vertices.
- `cor:branch-free-flow-corridors-path-unique` says that if a decomposed path
  has load-free degree-two internal vertices, then any path sharing a stressed
  edge with it is the same path, and no stressed off-path attachment touches
  its interior.
- `cor:branch-free-inactive-corridors-need-passive-or-endpoint-blockers` adds
  the inactive-minimizer consequence: such a corridor still needs an endpoint
  attachment, an unstressed internal blocker, or an off-path spanning
  component.
- `cor:endpoint-clean-branch-free-corridors-have-unstressed-internal-blockers`
  isolates the endpoint-clean/no-spanning residue as a pure unstressed
  internal blocker.
- `cor:same-component-passive-blockers-ride-edge-disjoint-paths` says a
  same-component passive internal blocker rides on another monotone flow path
  that shares no stressed edge with the branch-free corridor.

## Next Targets

1. Prove that a directed vertical-flux cycle either violates angular
   stationarity at a normal-turning vertex, or else exports angular
   compensation to another obstruction.  The relaxed scalar model shows that
   closure, downward tangency, and ratio inversion alone are insufficient, so
   the next lemma must use transport choices, bounded support offsets, and
   component coupling at torque-gated side transitions.  The current transport
   filter says that clean double-transport side transitions require a small
   adjacent tangency, so the next subcase is the complementary restricted
   transport pattern at large-tangency gates: the selected axis must be
   exported to a neighbouring endpoint on at least one side of the gate.  In
   the mixed case, the exported support offset now has a forced sign; in the
   double-export case, the two bounded fixed-normal support offsets must
   oppose in sign unless both incident normals are support-diagonal directions
   for the turning square.  Equivalently, a large gate imposes explicit
   support-diagonal side tests at the turning square.  The relaxed scalar
   witness shows that every side
   transition can be small-adjacent, so the cycle-level split is now:
   support-constrained large gate, or repeated small gates.  The repeated
   small branch now further splits into two distinct small edges or a one-edge
   side excursion, and the true singleton-small branch has exactly two side
   transitions around that isolated one-edge side run.  In that true
   singleton branch, the side-to-side ratio inversion is pinned to the
   singleton edge on one side and a complementary-run edge on the other.  The
   side-bias inequalities now give the quantitative form of the same split,
   force one uniformly small complementary-run projection, and finally force
   a shallow complementary side run in horizontal-lean terms.  In cycles of
   length at least three this produces a complementary subdiagonal axis.  The
   endpoint is now sharpened by
   `cor:triangular-singleton-residual-impossible`, which removes the only
   apparent exception to the \(<1/2\) near-vertical conclusion, and is
   packaged by `cor:clean-tilted-cycles-three-gate-branches`:
   a clean tilted cycle has a support-constrained large gate, two distinct
   small side-transition-adjacent tangency edges, or a singleton-small
   excursion with such a near-vertical complementary axis.
2. Use the monotone-flow reduction to replace cyclic all-horizontal cores by
   weighted source-to-sink path decompositions, then identify which path
   interactions can block the existing signed-path squeezing arguments.
   The remaining external interactions are now explicit: passive path
   attachments, path-path couplings inside an all-horizontal component, and
   off-path spanning components.  The stressed path-path coupling case now
   splits into exposed-endpoint, shared-interval, and true-branch events; the
   shared intervals have exposed-load or true-branch endpoints, and
   branch-free degree-two corridors are path-unique.  In an inactive
   minimizer, a branch-free corridor's remaining blockers are endpoint
   contacts, unstressed internal contacts, or off-path spanning components;
   after excluding endpoint and spanning alternatives, only an unstressed
   internal contact remains.  Same-component passive blockers are carried by
   edge-disjoint monotone flow paths.
3. Compare the explicit forbidden span bands against the exact strip and
   lattice ranges already known in the continuity notes.
4. Revisit single-source tree spans with the stronger permission to discard
   unrelated components after renormalizing the chosen component.
