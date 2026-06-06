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
- `cor:monotone-flow-nonconsecutive-contacts-tilted`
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
interaction.  There are three cases.

### Nonconsecutive Path Contact

Two nonconsecutive squares on the same monotone flow path have intersecting
closures.  Because the path itself is strictly increasing in horizontal
coordinate and every path edge is a horizontal projection-touching contact,
this creates a chord across a monotone horizontal chain.
The first useful filter is now proved:
`cor:monotone-flow-nonconsecutive-contacts-tilted` says that such a chord
cannot be horizontal.  Any nonconsecutive path contact is therefore a tilted
contact feed into the rest of the obstruction.

Target theorem shape:

> A monotone projection-touching chain with a nonconsecutive contact either
> has a smaller isolated subchain that satisfies a signed coefficient squeeze,
> or contains a local cycle that feeds a tilted selected-axis obstruction.

Useful local data to extract:

- the horizontal span between the two chord endpoints;
- which tilted side-axis chart realizes the chord contact;
- whether the chord plus the path segment creates a mixed horizontal/tilted
  cycle;
- whether the chord crosses a support-radius extremal vertex on the path.

This should not be attacked by enumerating all possible path chords.  The
proved filter above removes the horizontal-chord subcase, so the remaining
question is how the tilted chord couples to the all-horizontal flow balance.

### Path Attachment

A closed square on the monotone path meets a closed square outside the path.
This is the likely place where the weighted path decomposition hides a
branching flow or a coupled tilted cycle.

Target theorem shape:

> A path attachment either can be translated with an off-path component during
> the projection-chain squeeze, or it supplies an additional stress edge that
> lies on another source-to-sink path sharing a path vertex or interval.

Useful local data to extract:

- whether the attached square belongs to the same all-horizontal stress
  component;
- whether the attachment contact itself is stressed;
- whether the attachment contact has a horizontal selected axis;
- whether the attached component meets an exposed side.

If the attachment is not stressed and does not meet an exposed side, it should
behave like a passive obstacle with positive slack after a sufficiently small
path squeeze, unless it is exactly the first contact blocking the squeeze.
That "first blocker" formulation may be the right way to avoid case analysis.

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

2. **Horizontal Chord Lemma.**  A nonconsecutive horizontal selected-axis chord
   in a monotone projection-touching path creates either a smaller monotone
   source-to-sink subpath or a coefficient-extreme backtracking loop after
   deleting the chord interval.

3. **Tilted Attachment Feed Lemma.**  A nonhorizontal selected-axis attachment
   to an all-horizontal flow path either gives angular freedom for the path
   squeeze or creates a tilted stressed cycle when combined with the KKT
   balance at the attachment vertex.

4. **Minimal Off-Path Spanning Lemma.**  In a minimal all-horizontal
   obstruction, an off-path spanning component blocking a decomposed path must
   itself carry unit horizontal load.  Otherwise the chosen path squeeze and a
   small translation of the off-path component should reduce the total span.

The first and fourth targets look most likely to replace contact enumeration
with a compactness/minimality argument.
