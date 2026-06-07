# Rigidity And Jamming Dictionary

This note translates the current continuity proof strategy into rigidity,
tensegrity, and jamming language.  It is deliberately provisional: the
existing TeX results are authoritative, and the purpose here is to identify
which standard rigidity concepts might replace further contact-graph case
analysis.

## Guiding Translation

An inactive width minimizer is a packing that minimizes horizontal span under
a slack vertical height cap.  In a fixed side-axis active chart, this is a
finite inequality-constrained optimization problem:

```tex
minimize w
subject to x_i - \ell >= 0,
           \ell + w - x_i >= 0,
           g_s >= 0.
```

The inequalities `g_s >= 0` are chosen smooth side-axis separation margins
and support-sign inequalities.  The variables are center coordinates,
orientation coordinates, and the span variables `\ell,w`.

Rigidity-theory reading:

- **configuration**: centers and orientations of the labelled squares;
- **framework**: the fixed side-axis active chart;
- **struts / nonpenetration constraints**: active separation margins
  `g_s >= 0`;
- **walls / support constraints**: `x_i - \ell >= 0` and
  `\ell + w - x_i >= 0`;
- **load**: the objective covector `dw`, i.e. horizontal span decrease;
- **self-stress / equilibrium stress**: nonnegative multipliers balancing
  `dw` against active support and separation differentials;
- **abnormal stress**: a singular dependence among active constraints with no
  objective load.

Primary TeX labels:

- `def:smooth-active-packing-chart`
- `lem:side-axis-charts-finite-local-cover`
- `prop:inactive-minimizer-fritz-john-stress`
- `cor:regular-inactive-minimizer-kkt-stress`
- `prop:irregular-active-chart-singular-stress`

## What Is Already Proved

### First-order equilibrium

For an inactive width minimizer, every smooth active chart has a Fritz John
certificate:

```tex
0 =
  \lambda_0 dw
  - sum_i alpha_i d(x_i-\ell)
  - sum_i beta_i d(\ell+w-x_i)
  - sum_s mu_s dg_s.
```

If the chart is regular, `\lambda_0 > 0`, and the certificate normalizes to
total left support load `1` and total right support load `1`.  This is exactly
an equilibrium stress balancing one unit of horizontal compressive load across
the packing.

If the chart is irregular, the abnormal case `\lambda_0 = 0` is possible.  In
rigidity language, this is not an equilibrium under external load; it is a
linear dependence among active constraint normals.  In the current proof this
is either support-sign-only after the dot-with-centers identity, or it has
exposed support load and can be renormalized to a span stress.

### First-order unjamming tests

The pathwise, rotating, and fixed-orientation squeeze tests are local
unjamming tests:

- a feasible first-order or finite-order motion that strictly decreases
  horizontal span and does not decrease active margins gives a left squeeze;
- failure of a fixed-axis rotating squeeze has a Farkas certificate;
- the horizontal-lock potential test is a fixed-orientation unjamming theorem:
  if the relevant directed graph has no positive cycle, a vertical potential
  supplies velocities that open all nonlocked contacts while left and right
  exposed components move toward each other.

Primary TeX labels:

- `prop:pathwise-first-order-squeezing`
- `prop:finite-order-pathwise-squeezing`
- `prop:rotating-squeeze-linear-program`
- `prop:rotating-squeeze-farkas-certificate`
- `prop:infinitesimal-fixed-orientation-squeezing`
- `prop:horizontal-lock-potential-squeezing`

### Stress topology

The normalized span stress already has graph-theoretic structure:

- tilted stressed edges form vertical circulations and cannot be bridges;
- tree stress edges are horizontal cut fluxes;
- horizontal tree stresses reduce to a Kirchhoff flow on a load-and-branch
  skeleton;
- single-source single-sink tree stresses collapse to one constant-flux path.

Rigidity reading:

- tilted cycles are the cyclic prestress part;
- horizontal trees are load-transfer paths;
- pure singular separation supports are ruled out by virtual work.

Primary TeX labels:

- `cor:tilted-stress-vertical-circulation`
- `cor:span-stress-bridges-horizontal`
- `cor:tree-stress-edges-carry-cut-flux`
- `cor:horizontal-tree-stresses-load-branch-skeleton`
- `cor:horizontal-tree-skeletons-kirchhoff-balance`
- `cor:horizontal-tree-single-source-sink-one-edge`

## Mismatches With Standard Rigidity

The translation is useful but not exact.

### Squares are oriented bodies, not point frameworks

Each square has center variables and one angular variable.  A contact margin
depends on the selected separating side axis and on support-radius terms.  The
active chart makes this smooth only after choosing side-axis alternatives and
support signs.

Implication: standard bar-joint rigidity statements will not apply directly.
The correct analogue is a body framework or tensegrity framework with
configuration-dependent constraint covectors.

The local angular covectors now have an explicit geometric interpretation.
`lem:side-axis-margin-angular-derivative` says that, on a fixed support-sign
branch, rotating one endpoint of a side-axis margin differentiates the margin
by a tangential support offset.  If the selected normal is fixed, the
derivative is `rho_r(n) . Jn`; if the selected normal is transported with the
rotating square, the derivative is `(P_s-P_r-rho_s(n)) . Jn`, with the
obvious endpoint convention.  The label
`lem:support-offset-signs-diagonal-side-tests` further identifies the sign of
the fixed-normal term with a side-of-support-diagonal test for the rotating
square.

Rigidity reading: the angular stationarity equation is a torque-balance
equation.  The tilted-cycle normal-turning obstruction is therefore not just
an abstract sign condition; isolated balance requires the two incident torque
arms at a turning square to vanish or point with opposite signs.  The TeX
label `cor:isolated-normal-turning-torque-opposition` records this as a local
torque-opposition condition.  The fixed-normal arms are bounded by
`lem:tangential-support-offset-bound`; transported-normal arms are the
tensegrity-like lever arms that still carry free tangential geometry.  The
label `cor:transported-torque-arms-tangential-offsets` records that split as
"center offset minus bounded support correction."  The cycle identity
`cor:directed-tilted-cycles-tangential-closure` is the corresponding global
closure law for those center offsets, and
`cor:directed-tilted-cycles-downward-tangency` strengthens it to a signed
vertical imbalance: the tilted cycle must spend downward tangential motion to
cancel its strict upward normal contribution.  When the upward selected axes
lean to one horizontal side, `cor:one-sided-tilted-cycles-tangential-sign-change`
also forces the tangential coefficients to take both signs; when the
tangential coefficients have one weak sign,
`cor:one-sign-tangency-forces-two-sided-axes` forces the axes to lean to both
horizontal sides.  The packaged label
`cor:tilted-cycles-side-or-sign-variation` records the resulting
side-or-sign variation dichotomy, and
`cor:tilted-cycles-have-transition-indices` localizes the variation to
transition indices around the cycle.  If tangential transitions are absent,
`cor:no-tangential-transitions-one-sign-tangency` forces all tangential
coefficients to have one strict sign, so the variation is carried by
side-crossing axes.  In this one-sign regime,
`cor:one-sign-tangency-opposite-weighted-side-biases` says that the
`ell`-weighted and `|t|`-weighted horizontal biases of the selected axes point
to opposite sides; `cor:one-sign-tangency-side-split-bias` expresses this as
opposite winning side classes for the two weights, and
`cor:one-sign-tangency-side-ratio-inversion` forces a side-to-side inversion
of `|t|/ell` ratios.  The clean-cycle packaging culminates in
`cor:clean-tilted-cycles-torque-gated-ratio-inversion`: if vertical selected
axes and outside angular compensation are also absent, the ratio inversion has
to cross side transitions that all realize the isolated torque-opposition
pattern.

### Contacts are one-sided

Interior-disjointness is expressed by inequalities, not equalities.  Active
contacts behave like struts: first-order motions may increase margins, but
may not decrease them.  This matches tensegrity better than bar frameworks.

Implication: equilibrium stresses must have nonnegative coefficients on
contact constraints.  Any theorem imported from rigidity theory must preserve
the sign convention.

### The objective is not a container wall pressure

The width variable `w` is an optimization variable, and the left/right supports
are bookkeeping constraints for center span.  The normalized span stress
balances `dw`, not a physical wall force on square bodies.

Implication: the right external-load model is "loaded tensegrity" or
"framework under a prescribed objective covector", not ordinary rigidity with
fixed boundary walls.

### First-order jamming is insufficient

The TeX already records false first-order obstructions: ordinary rows and
integer grids can fail first-order rotating tests while still being squeezed
at second order by tilting.

Primary label:

- `rem:first-order-stress-not-jump`

Implication: a self-stress only matters if it obstructs all finite-order
width-decreasing motions, or if it can be converted into one of the finite
normal-form stress motifs.

### Min-type Morse theory is the closest topology analogue

The hard-sphere configuration-space literature studies a tautological
clearance function: the minimum of all pairwise and boundary clearances.
Topology changes as particle radius varies are detected by mechanically
balanced critical configurations for this nonsmooth minimum.

The local continuity problem has the same formal shape after fixing a
side-axis chart, except that the parameter is horizontal span rather than
particle radius:

- the active side-axis margins and support inequalities are the clearance
  functions;
- trying to decrease `w` is a one-sided motion in parameter space;
- a failed first-order decrease gives a nonnegative balancing certificate;
- the Fritz John/KKT stress is the mechanical-balance condition.

This gives a useful dictionary, not a black-box proof.  Min-type Morse theory
predicts balanced stresses at feasibility walls, but it does not say that
slack-height walls disappear.  The continuity proof still has to use square
support geometry to show that every such balanced wall either admits a
finite-order width squeeze or falls into the tilted-cycle/horizontal-span
normal forms.

The local TeX package `04b0-min-type-clearance.tex` records this explicitly:
`prop:clearance-directions-give-local-squeezes` says a clearance-improving
primal direction gives a genuine center-span squeeze,
`prop:inactive-minimizers-clearance-critical` says inactive minimizers are
therefore clearance-critical in every smooth active chart, and
`cor:clearance-critical-chart-multiplier-balance` recovers the multiplier
balance from elementary Gordan duality.

## Candidate Prestress-Stability Formulation

A standard prestress-stability theorem often has the following shape:

1. first-order flexes satisfy the linearized active constraints;
2. an equilibrium stress is positive enough on the second variation to block
   every nontrivial first-order flex;
3. therefore the framework is locally rigid modulo trivial motions.

The continuity problem wants an almost opposite statement:

> If a side-axis chart at a slack-height width minimizer has a normalized
> horizontal-load stress, then either the stress is one of the already isolated
> motifs or there is a finite-order flex decreasing width.

This suggests the useful object is not "is this packing prestress stable?",
but rather:

```text
prestress stability relative to the horizontal span objective,
with the vertical-height direction left slack.
```

The desired contradiction would be:

- the KKT stress says the packing is first-order width-stable in this active
  chart;
- slack height and square support geometry force a second-order or
  finite-order width-decreasing flex unless the stress has tilted-cycle or
  horizontal-span topology;
- the remaining topologies are then ruled out by separate scalar/graph
  arguments.

## How The Remaining Obstructions Look In Rigidity Language

### Pure internal singular stress

Rigidity name:

- self-stress circuit with no external load, but only in support-sign
  directions.

Current structure:

- the dot-with-centers identity rules out every positive side-axis separation
  coefficient;
- support-sign regularity rules out the remaining support-sign-only singular
  identities.

Possible imported idea:

- circuits of the constraint-normal matroid, now mainly as a chart-quality
  diagnostic.

Concrete target:

No active pure-singular target remains after support-sign regularization.

### Tilted stressed cycle

Rigidity name:

- cyclic stressed subframework carrying circulation.

Current structure:

- tilted stress has vertical circulation;
- tilted stressed bridges are impossible;
- tilted edges live in cyclic cores.

Possible imported idea:

- cycle stress with angular equilibrium;
- second-order work of the stress around a cycle.

Concrete target:

Use angular stationarity to show that a positive tilted selected-axis cycle
cannot be a slack-height horizontal-load prestress, unless it couples to a
horizontal span component.

### Horizontal selected-axis span

Rigidity name:

- load path or force chain transmitting horizontal compression.

Current structure:

- tree edges are horizontal cut flux;
- tree skeletons carry Kirchhoff flow;
- single-source trees collapse to constant-flux paths;
- isolated path survivors must be coefficient-extreme and backtracking.

Possible imported idea:

- force-chain decomposition;
- separating cuts and equilibrium flow;
- unjamming motions localized to a path or branch.

Concrete target:

Prove a path-compression theorem: any horizontal force chain with slack height
either admits a width-decreasing flex or decomposes into smaller exposed-load
obstructions.

## Dictionary Table

| Continuity-work term | Rigidity / jamming term | Caveat |
| --- | --- | --- |
| smooth active chart | local tensegrity branch | depends on side-axis and support-sign choices |
| side-axis margin `g_s >= 0` | strut / nonpenetration constraint | covector includes orientation support terms |
| left/right exposed support | external support constraint | support is for center span, not square body wall |
| width derivative `dw` | objective load | not a physical contact force |
| normalized span stress | equilibrium stress under horizontal load | nonnegative contact multipliers |
| singular stress with zero support load | self-stress / circuit | lives on active constraints, not necessarily contacts only |
| regular chart | constraint qualification | abnormal stress excluded |
| left squeeze | finite unjamming motion decreasing width | allows small height increase |
| rotating squeeze LP | first-order unjamming LP | false obstructions need second-order checks |
| Farkas certificate | dual jammed/stressed certificate | only first-order unless upgraded |
| horizontal-lock component | force chain with horizontal contacts | support-linear test adds scalar constraints |
| tilted stressed cycle | cyclic prestress / circulation | angular stationarity is essential |
| horizontal tree skeleton | load-transfer network | Kirchhoff flow, not arbitrary tree |
| free vertex/rattler | vertex with no exposed support load | may still be constrained by contacts |

## Suggested Next Lemmas

### 1. Objective-loaded tensegrity lemma

Formulate a side-axis chart as a finite tensegrity with objective covector
`dw`.  Prove a general lemma:

> A regular inactive minimizer is first-order width-jammed in the chart if and
> only if it carries a normalized nonnegative equilibrium stress balancing
> the horizontal objective load.

This is already essentially proved by
`cor:regular-inactive-minimizer-kkt-stress`; the value is to package it in
language that can interface with prestress-stability results.

### 2. Second-order false-stress filter

Identify a second-order test that removes first-order Farkas stresses coming
from rows and integer grids.  It should explain why
`rem:first-order-stress-not-jump` is not an accident.

Possible statement:

> If every normalized span stress has zero or negative second-order work along
> some finite-order width-decreasing formal motion, then the packing is
> left-squeezable.

This is currently only a target, not a theorem.

### 3. Loaded force-chain compression lemma

For horizontal selected-axis spans, prove that any nonbranching load path is
either squeezed or coefficient-extreme/backtracking, and that any branching
tree decomposes into paths whose residual obstructions can be handled
independently.

The current TeX proves the single-source part.  The missing generalization is
how to recombine several source-to-sink paths without atlas chasing.

## Reading Priorities

From `literature-leads.md`, the most relevant sources are:

1. Connelly--Whiteley on second-order rigidity and prestress stability.
2. Donev--Torquato--Stillinger--Connelly on jamming and LP unjamming.

Read these for theorem shapes and terminology, not for a direct square-packing
result.  In particular, look for:

- treatment of inequality constraints in tensegrity;
- how self-stresses interact with second-order flexes;
- criteria distinguishing first-order jamming from true local jamming;
- decomposition of stress supports into circuits or force chains.

## Current Assessment

The rigidity dictionary supports the existing strategy rather than replacing
it.  The most likely useful import is a clean second-order or prestress
language for this statement:

> A first-order horizontal-load stress is only a genuine continuity obstruction
> if it survives finite-order unjamming; the surviving stresses should have
> one of the tilted-cycle or horizontal force-chain forms already isolated in
> the TeX.

This is why the next proof work should focus on finite-order stress survival,
not on enumerating contact graphs.

The focused target statement is factored out into
`primal-dual-unjamming-target.md`.  That note separates the first-order
primal/dual facts already proved in the TeX from the missing finite-order
upgrade: every genuine no-squeeze certificate should reduce to a tilted
selected-axis cycle or an all-horizontal selected-axis span component.
