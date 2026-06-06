# Primal-Dual Unjamming Target

This note records the proof shape suggested by the rigidity and jamming
literature.  It is a target formulation, not a completed theorem.  The purpose
is to replace contact-graph enumeration with a single reusable primal/dual
language for local squeezing.

## Local Model

Work in a smooth active chart at a positive-width inactive width minimizer.
The variables are the span variables `ell,w`, the square centers, and the
orientation parameters.  The constraints are

```text
x_i - ell >= 0,
ell + w - x_i >= 0,
g_s >= 0,
```

where each `g_s` is a chosen side-axis separation margin or a support-sign
inequality making such a margin smooth.

The primal problem is:

```text
decrease w while keeping all active inequalities nonnegative,
allowing only an arbitrarily small increase of vertical center span.
```

The dual object is a nonnegative multiplier certificate.  In a regular chart,
`cor:regular-inactive-minimizer-kkt-stress` gives a normalized span stress
with total left and right exposed load equal to `1`.  In an irregular chart,
`prop:irregular-active-chart-singular-stress` gives an abnormal singular
stress supported on active constraints and with no objective term.

The min-type Morse literature suggests a compact alternate packaging: take
the minimum of all active chart clearances together with the signed span
clearance for decreasing `w`.  A branch wall is then a nonsmooth critical
point of this local clearance minimum, and the multiplier stress is the
mechanical-balance certificate.  This is vocabulary rather than a proof: the
remaining work is still to show that slack-height balanced critical points are
fake obstructions unless they contain one of the tilted or horizontal normal
forms.

The TeX packaging is now:

- `def:active-chart-clearances`
- `def:local-clearance-critical-chart`
- `prop:clearance-directions-give-local-squeezes`
- `prop:inactive-minimizers-clearance-critical`
- `cor:clearance-critical-chart-multiplier-balance`
- `rem:min-type-clearance-role`

The first proposition is the primal half: a direction decreasing `w` and
opening all active clearances already gives a genuine center-span squeeze.
The remaining statements say that inactive minimizers have no such direction,
so Gordan duality produces the balanced stress certificate.

For support-sign regular side-axis charts, the artificial support-sign
constraints can be handled separately:
`lem:support-sign-regularity-strictifies-clearance-directions` says that a
direction which strictly opens all non-support-sign active clearances and does
not close active support signs can be perturbed by the support-sign regularity
vector into a full clearance-improving direction.  This is useful for future
squeeze constructions because support signs are chart smoothness data, not
geometric contacts.
The finite-path version is
`lem:support-sign-regularity-strictifies-finite-clearance-paths`: a path that
strictly opens the real active clearances and keeps active support signs
weakly feasible can also be perturbed to an honest local squeeze.

The corresponding local endpoint is
`cor:support-sign-regular-chart-primal-dual-normal-form`: a support-sign
regular side-axis chart either has a clearance-improving primal direction, or
it carries one of the two remaining span-stress normal forms.  The inactive
version, `cor:support-sign-regular-inactive-chart-normal-form`, just removes
the primal alternative by minimality.  Thus the support-sign-regular local
problem is now a clean primal/dual dichotomy: find a real-clearance squeeze,
or eliminate tilted-cycle and all-horizontal span stresses.

## What Is Already Proved

The following pieces already form the first-order primal/dual theorem.

- `prop:inactive-minimizer-fritz-john-stress`: every inactive minimizer has a
  Fritz John multiplier certificate in every smooth active chart.
- `cor:regular-inactive-minimizer-kkt-stress`: a regular chart has a
  normalized horizontal-load stress.
- `prop:irregular-active-chart-singular-stress`: failure of chart regularity
  is itself a finite singular stress.
- `prop:pathwise-first-order-squeezing`,
  `prop:finite-order-pathwise-squeezing`, and
  `cor:linear-rotating-squeezing`: explicit primal motions imply a left
  squeeze.
- `prop:rotating-squeeze-farkas-certificate`: failure of a rotating
  first-order squeeze has a Farkas dual certificate.

Thus the first-order story is complete: a missing first-order squeeze is
detected by a finite stress certificate.  The continuity problem begins after
that point, because first-order stresses can be false obstructions.

## Desired Upgrade

The useful theorem would have the following shape.

> In a smooth side-axis chart at a positive-width inactive width minimizer,
> either there is a finite-order width-decreasing motion satisfying the chart
> constraints to sufficient order, or every dual certificate can be replaced
> by one of the two normal-form stress obstructions: a tilted selected-axis
> cycle or an all-horizontal selected-axis span component.

The TeX already proves the normal-form side of this target after the relevant
support-sign regularization:

- pure internal singular stresses disappear after support-sign regularity;
- tilted selected-axis stress supports decompose into directed vertical-flux
  cycles;
- all-horizontal selected-axis span components become monotone source-to-sink
  flow networks.

The exact TeX bridge is:

- `cor:span-stress-tilted-cycle-or-horizontal-span`: every normalized span
  stress already has a left-to-right stress component with a tilted stressed
  cycle, or a left-to-right stress component whose stressed selected axes are
  all horizontal;
- `cor:singular-stress-positive-load-reduces-to-span-stress`: every singular
  stress with exposed load reduces to the same normalized span-stress
  dichotomy;
- `cor:support-sign-regular-side-axis-trichotomy`: after support-sign regular
  refinement, a discontinuity witness must present a nonempty pure-singular
  separation cycle, a tilted stress cycle, or a horizontal selected-axis span;
- `cor:support-sign-regular-obstruction-continuity-criterion`: excluding the
  tilted-cycle and all-horizontal span alternatives for every algebraic
  inactive minimizer proves continuity for the fixed `k`.

The missing upgrade is not another KKT theorem.  It is a finite-order
unjamming theorem saying that every first-order dual certificate outside those
two stress topologies is fake.

## Why This Avoids Atlas Chasing

A contact graph records too much irrelevant data and too little variational
data.  The primal-dual formulation keeps only:

- active margin covectors;
- nonnegative multiplier signs;
- exposed load on the span supports;
- angular stationarity at each square;
- stress-support topology.

A proof can then classify stress supports instead of classifying drawings.
The current split is:

- horizontal load transport, handled as a nonnegative acyclic flow;
- tilted vertical flux, handled as a nonnegative circulation;
- support-sign-only singular residue, already eliminated under regularization.

## Next Lemma Shape

The next TeX-level lemma should be local and reusable:

> Let a finite active-chart stress certificate be a positive normalized
> horizontal-load stress.  If its positive stress support contains neither a
> tilted selected-axis cycle nor an all-horizontal selected-axis component
> meeting both exposed sides, then the chart admits a first-order or
> finite-order width-decreasing motion.

This statement is deliberately weaker than continuity and stronger than the
current graph reductions.  It would turn the normal-form alternative into a
true dichotomy: either a primal squeeze exists, or the remaining proof may
focus only on the tilted-cycle and horizontal-flow modules.

## Concrete Subtargets

1. **Circuit pruning.**  Show that a dual certificate with an edge that is
   neither part of tilted vertical circulation nor horizontal load transport
   can be reduced by deleting or perturbing a positive multiplier while
   preserving exposed-load balance.

2. **Abnormal pruning.**  Convert every singular certificate with exposed load
   into a normalized span stress, and every singular certificate without
   exposed load into the support-sign-only branch already ruled out in
   `04c`.

3. **Second-order false-stress filter.**  Package the row/grid examples as
   false first-order stresses: a stress certificate survives only if it has
   nonnegative work against all finite-order squeezing jets.

4. **Path/cycle isolation.**  Once the stress support is reduced to horizontal
   flow paths and tilted cycles, use the existing specialized modules:
   `horizontal-span-targets.md` for the flow branch and
   `tilted-cycle-relaxed-models.md` for the tilted branch.

## Current Risk

The main risk is that the desired upgrade is too strong in one chart: a
certificate might disappear only after switching active charts.  That is not
fatal, but it changes the theorem shape.  The chart-invariant version should
say that if every nearby active chart fails to give a finite-order squeeze,
then some chart carries one of the normal-form stresses.
