# Horizontal Span Targets

This note isolates the remaining all-horizontal stress branch from the larger
normal-form roadmap.  The aim is to prevent the horizontal work from turning
into contact-atlas chasing: every target below is phrased in terms of
stress-flow paths, attachments, and exposed-load transport.

## Current Reduction

In a support-sign-regular inactive minimizer, any obstruction that is not a
tilted selected-axis cycle has a connected all-horizontal selected-axis stress
component.  After renormalizing the component to unit exposed load, the known
structure is:

- orient every stressed edge by increasing horizontal coordinate;
- this gives a nonnegative acyclic flow;
- every edge lies on a monotone path from a positive left load to a positive
  right load;
- the unit-load component is a weighted superposition of such monotone
  boundary-to-boundary paths;
- each decomposed path with `m` contacts has width
  `m <= w <= (1/2 + 1/sqrt(2)) m`;
- if a decomposed path were isolated from the rest of the packing, the
  monotone projection-chain squeeze would promote to a global left squeeze.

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
- `cor:endpoint-clean-corridors-external-or-edge-disjoint-blockers`
- `cor:branch-free-corridor-residual-trichotomy`
- `cor:same-component-residuals-cross-path-contacts`
- `cor:cross-path-blockers-horizontally-local`
- `cor:cross-path-residuals-have-bounded-interaction-blocks`
- `cor:cross-path-residuals-are-bounded-local-couplings`
- `cor:same-component-residuals-have-six-vertex-local-models`
- `cor:six-vertex-residual-models-one-horizontal-window`
- `cor:isolated-monotone-projection-chain-promotes`
- `prop:inactive-width-minimizers-not-left-squeezable`

## Forbidden Width Bands

Let

```text
c = 1/2 + 1/sqrt(2).
```

The all-horizontal unit-load branch is impossible when the center span `w`
lies in

```text
(0, 1), (c, 2), (2c, 3), (3c, 4), (4c, 5).
```

Thus any support-sign-regular discontinuity witness with center span in one
of these bands must use the tilted-cycle branch.  These bands are useful as a
sanity check for small-width or first-jump arguments: if another part of the
proof localizes a hypothetical first jump into one of these intervals, the
horizontal branch is already gone.

## Remaining Interaction Cases

By `cor:inactive-horizontal-flow-paths-need-interaction`, every monotone path
in the flow decomposition must pay for survival by at least one visible
interaction.  The apparent nonconsecutive path-contact case is impossible:
`cor:monotone-flow-nonconsecutive-contacts-impossible` says two path edges
already force horizontal separation at least `2`, while intersecting closed
unit squares have center distance at most `sqrt(2)`.  Consequently
`cor:inactive-horizontal-flow-paths-need-external-interaction` leaves only two
external interaction cases.

### Path Attachment

A closed square on the monotone path meets a closed square outside the path.
By `cor:stressed-attachments-are-flow-path-couplings`, if the attached square
belongs to the same all-horizontal stress component, then it lies on another
monotone source-to-sink flow path in the same decomposition.  If the
attachment contact itself is stressed, some decomposed path uses that edge.
Thus the stressed part of this case is no longer an arbitrary local
attachment: it is a coupling between monotone flow paths.
The stressed-edge subcase is further localized by
`cor:stressed-path-couplings-create-flow-network-events`: at the touched path
vertex there is an exposed endpoint of the second path, a shared adjacent
stressed edge, or a genuinely additional incident stressed edge.
The shared-edge alternative can be enlarged to a maximal common directed
interval, and
`cor:shared-flow-path-intervals-end-at-load-or-branches` says that both ends
of such an interval are exposed-load vertices or genuine positive-flow branch
vertices.
Consequently `cor:branch-free-flow-corridors-path-unique` says that a
load-free degree-two corridor is path-unique: any decomposed path sharing a
stressed edge with it is the same corridor, and no stressed off-path
attachment can touch its interior.
For an inactive minimizer, this gives
`cor:branch-free-inactive-corridors-need-passive-or-endpoint-blockers`: a
branch-free corridor still needs an endpoint attachment, a passive or
unstressed internal blocker, or an off-path spanning component.
If the endpoints are clean and there is no off-path spanning component, then
`cor:endpoint-clean-branch-free-corridors-have-unstressed-internal-blockers`
leaves exactly one obstruction: an unstressed internal contact.
If that blocker lies in the same all-horizontal stress component, then
`cor:same-component-passive-blockers-ride-edge-disjoint-paths` puts it on
another monotone flow path that shares no stressed edge with the corridor.
Equivalently,
`cor:endpoint-clean-corridors-external-or-edge-disjoint-blockers` packages the
endpoint-clean branch-free residual as exactly two cases: an external blocker
outside the horizontal stress component, or an unstressed contact to an
edge-disjoint monotone path in the same component.
For later use, `cor:branch-free-corridor-residual-trichotomy` folds the
endpoint-clean hypotheses back into a single four-way statement: endpoint
blocker, off-path spanning component, external internal blocker, or
edge-disjoint same-component blocker path.
If the first three cases are excluded,
`cor:same-component-residuals-cross-path-contacts` names the remaining object:
an unstressed cross-contact from an internal vertex of the branch-free corridor
to a vertex on another edge-disjoint monotone source-to-sink path in the same
horizontal stress component.
The first geometric restriction on that object is
`cor:cross-path-blockers-horizontally-local`: a fixed corridor square can meet
at most three vertices of the second monotone path, all lying in the horizontal
window of radius `sqrt(2)` around the corridor square.
Specialized back to the residual case,
`cor:cross-path-residuals-have-bounded-interaction-blocks` turns this into a
bounded interaction block: the relevant edge-disjoint path has a consecutive
block of at most three vertices containing every possible contact with the
chosen corridor square.
The packaged form
`cor:cross-path-residuals-are-bounded-local-couplings` records the object to
feed into later compression arguments: only a subpath with at most two
positive-flow edges of the second path is locally coupled to the chosen
corridor square.
Finally,
`cor:same-component-residuals-have-six-vertex-local-models` adds the two
adjacent corridor edges around the touched internal square, producing a
bounded two-path local model with at most six vertices and at most four
positive-flow path edges.  The remaining cross-path blocker is therefore a
finite local geometry problem, not an unbounded path interaction.
The follow-up
`cor:six-vertex-residual-models-one-horizontal-window` puts the whole local
model in the same horizontal window of radius `sqrt(2)` around the touched
corridor square.  Thus the residual has uniformly bounded horizontal diameter
`2 sqrt(2)`.
The ported finite model, including the `0`, `1`, and `2` blocker-edge
branches, is isolated in `cross-path-local-models.md`.
The complementary external-blocker and off-path-spanning branches are isolated
in `external-blockers.md`; these should be attacked by first-contact and
minimality arguments rather than by a local contact atlas.  The first step
there is now a zero-time blocker test: existing external contacts must be
opened by the corridor squeeze plus one-sided component translations, or a
Farkas dual gives a smaller external-blocker stress certificate.
For any support-sign-regular chart used in such a corridor squeeze, support
signs should be treated as weak feasibility constraints:
`lem:support-sign-regularity-strictifies-finite-clearance-paths` says that a
finite squeeze path which strictly opens the real span and separation
clearances and keeps support signs nonnegative can be perturbed into an honest
local squeeze.
The TeX labels are `prop:zero-time-blocker-translation-alternative` and
`cor:external-blockers-zero-time-dual-obstruction`.  The feasible branch is
removed by `prop:opened-external-blockers-promote-corridor-squeeze`, so a
clean external residual in an inactive minimizer must satisfy
`cor:clean-external-residuals-need-zero-time-dual-obstruction`.
The support-minimal dual is now localized by
`prop:minimal-zero-time-blocker-duals-one-component` and
`cor:one-component-zero-time-blocker-obstruction`: all blocker multipliers
may be taken on contacts to one off-corridor contact component.  Thus the
external branch has been reduced from "several moving obstacles" to a single
left-only, right-only, or interior component carrying nonpositive
corridor-work.  The planar convex-hull refinement
`prop:one-component-blocker-duals-three-contact-support` further compresses
this to at most three blocker contacts, recorded as
`cor:external-blocker-duals-three-contact-core`.  The conic refinement
`prop:three-contact-blocker-cores-balanced` and
`cor:external-blocker-cores-two-contact-or-balanced` says that a genuine
three-contact core is only needed in the balanced case
\(\sum\lambda_b(A_b,c_b)=(0,0)\); otherwise two contacts suffice.  Finally
`prop:two-contact-blocker-cores-mixed` classifies the genuine two-contact
case: after excluding a one-contact certificate, the two contacts must have
opposite \(c\)-roles, with the work-nonpositive contact using the forbidden
translation sign for a one-sided component.  The final packaged statement is
`cor:external-blocker-core-trichotomy`, which reduces the clean external
branch to one-contact, mixed-two-contact, or balanced-three-contact cores.
The coefficient `c_b` in these cores has also been geometricized:
`lem:external-translation-coefficients-normal-components` says that, with the
blocker margin oriented from the corridor square toward the off-corridor
component, `c_b = (n_b)_x`.  Thus
`cor:external-blocker-cores-normal-coordinates` lets this branch be read as a
normal-direction statement in the `(A_b, (n_b)_x)` plane.  The companion
formula `lem:external-blocker-corridor-work-formula` expands `A_b` into
selected center work and selected angular work, giving the next geometric
quantity to control.
The one-contact part is now filtered by
`cor:one-contact-external-cores-explicit` and
`cor:no-bad-normal-work-no-one-contact-core`: only bad-normal contacts with
nonpositive selected-square work can support a one-contact core.
The mixed two-contact branch is filtered by
`prop:mixed-two-contact-cores-determinant-gate` and
`cor:no-determinant-gate-no-mixed-two-contact-core`: an opposite-normal pair
must satisfy the side-specific work signs and
`\Delta=(n_{b_+})_xA_{b_-}-(n_{b_-})_xA_{b_+}\le 0`.
The balanced three-contact branch is filtered by
`prop:genuine-balanced-triples-determinant-sign` and
`cor:balanced-external-cores-determinant-triples`: a genuine triple has all
three cyclic determinants nonzero with one common sign; otherwise it contains
a two-contact zero-sum subcertificate.
These filters are packaged as `cor:finite-external-core-checklist`.
The contrapositive package
`cor:external-core-free-corridors-have-another-residual` is the practical
elimination criterion: once endpoint blockers, off-path spanning components,
and same-component cross-path blockers are excluded, the external branch can
survive only through one of these three finite normal-work patterns.

Target theorem shape:

> A path attachment either is passive relative to the all-horizontal stress
> component and can be translated away during the projection-chain squeeze, or
> it is a coupling between two monotone flow paths that forces a smaller
> split/merge obstruction.

Useful local data to extract:

- whether the attachment contact has a horizontal selected axis;
- whether the attached square belongs to a different stressed component;
- whether the attached contact component meets an exposed side;
- if the square lies in the same component, whether the two coupled flow paths
  split before the attachment, merge after it, share a longer interval, or
  meet at an exposed-load endpoint;
- for a shared interval, the two endpoint events: exposed load or true
  positive-flow branching;
- whether the chosen path has a load-free degree-two interior, in which case
  stressed path-path coupling has already collapsed to path equality;
- for a branch-free inactive corridor, whether the remaining blocker is at an
  endpoint, is an unstressed internal contact, or belongs to an off-path
  spanning component;
- for an endpoint-clean branch-free corridor with no off-path spanning
  component, the first unstressed internal contact under the projection-chain
  squeeze;
- whether that unstressed blocker is outside the all-horizontal component, or
  lies on an edge-disjoint monotone flow path in the same component.
- in the external case, which single off-corridor component carries the
  zero-time dual, and whether its component sign condition is left-only,
  right-only, or interior-balanced;
- which one, two, or three contacts form the compressed external blocker
  core, and how their \((A_b,(n_b)_x)\) points sit relative to the allowed
  component cone;
- in the two-contact branch, which contact supplies nonpositive corridor work
  and which supplies the component-translation sign compensation, using
  `lem:external-blocker-corridor-work-formula` to interpret the work term and
  `prop:mixed-two-contact-cores-determinant-gate` to check the multiplier
  ratio;
- before the two-contact branch, whether the selected corridor squeeze makes
  all one-contact-compatible bad-normal work positive, which would remove the
  one-contact alternative by `cor:no-bad-normal-work-no-one-contact-core`;
- in the three-contact branch, whether the positive balanced circuit can be
  interpreted as a local stress that forces an off-path spanning component or
  a simultaneous inward move, after first applying
  `prop:genuine-balanced-triples-determinant-sign` to remove hidden
  two-contact subcertificates.

The genuinely passive residue is now sharper: the attached square is outside
the all-horizontal component, or the touching contact is unstressed and not
explained by a path-path coupling.  Such a square should behave like a
translateable obstacle with positive slack after a sufficiently small path
squeeze, unless it is exactly the first contact blocking the squeeze.  That
"first blocker" formulation may be the right way to avoid case analysis.

### Off-Path Spanning Component

The contact graph induced by off-path squares has a connected component that
meets both exposed sides.  This is a recursive obstruction rather than a local
path obstruction.

Target theorem shape:

> If every decomposed monotone path is blocked only by off-path spanning
> components, then there is either a smaller all-horizontal unit-load component
> or two disjoint exposed-spanning structures whose simultaneous inward motion
> gives a global squeeze.

Useful local data to extract:

- whether the off-path spanning component carries stress in the same
  all-horizontal component;
- whether it carries its own normalized span stress after restriction;
- whether it shares exposed vertices with the chosen path;
- whether two such spanning structures are closed-disjoint.

This case is where a minimal-counterexample argument may be more effective
than a local geometric lemma.  Choose a counterexample with the smallest
number of squares in the all-horizontal component, then take a decomposed path
whose blocking off-path spanning component has minimal size.

## Tree Residuals

For tree stress components the situation is sharper.  The load-and-branch
skeleton is a signed Kirchhoff tree flow; if there is only one positive source
and one negative sink, the skeleton collapses to one constant-flux path.  The
remaining alternatives for such a path are:

- repeated exposed-side vertex on the path;
- an attachment touching the path;
- an off-path component spanning both exposed sides;
- coefficient-extreme backtracking.

Primary labels:

- `cor:horizontal-tree-stresses-load-branch-skeleton`
- `cor:horizontal-tree-skeleton-flow-path-decomposition`
- `cor:horizontal-tree-single-source-sink-one-edge`
- `cor:inactive-single-source-tree-stress-residual-alternatives`
- `cor:single-source-tree-repeated-side-balanced-excursion`
- `cor:isolated-acyclic-stress-backtracking-runs-extreme`
- `cor:four-edge-isolated-stress-zigzags-impossible`

The strongest existing tree-specific handle is the balanced side-return
excursion.  The next target should be:

> A balanced side-return excursion inside a coefficient-extreme path contains
> either a shorter coefficient-squeezable subpath or a two-column alternating
> pattern with forced horizontal support radii.

This would convert the repeated-exposed-side alternative into the same
coefficient-extreme zigzag problem already being narrowed.

## Suggested Next Lemmas

1. **First Blocker Lemma.**  Start with the monotone projection-chain squeeze
   on a decomposed path and let \(t_0\) be the first time at which some
   nonpath contact becomes tight.  Show that the blocker is either a path
   attachment or an off-path spanning component in the sense above, with a
   concrete active margin that can be added to the stress support.

2. **Path-Path Coupling Compression Lemma.**  If an attachment couples two
   monotone flow paths in the same all-horizontal component, first reduce the
   local coupling to an exposed endpoint, a shared interval, or a true branch
   vertex.  Then enlarge any shared edge to a maximal shared interval whose
   endpoints are exposed load or true branches, and show that the split/merge
   interval between the two paths either passes through one of those endpoint
   events, carries a smaller all-horizontal obstruction, or gives a
   simultaneous squeeze of both paths.  Branch-free degree-two corridors are
   already unique and should be treated as isolated-chain candidates whose
   only residual blockers are endpoint contacts, unstressed internal contacts,
   or off-path spanning components.  Once endpoints and off-path spanning are
   excluded, the target becomes a pure unstressed-first-blocker problem,
   split into outside-component blockers and passive contacts with
   edge-disjoint flow paths.

3. **Minimal Off-Path Spanning Lemma.**  In a minimal all-horizontal
   obstruction, an off-path spanning component blocking a decomposed path must
   itself carry unit horizontal load.  Otherwise the chosen path squeeze and a
   small translation of the off-path component should reduce the total span.

The first and third targets look most likely to replace contact enumeration
with a compactness/minimality argument; the second should be treated as a
network-flow compression problem rather than as local atlas chasing.
