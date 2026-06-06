# Pure Singular Status

This note isolates the pure internal singular-stress branch of the continuity
normal form.  The main conclusion is now simple: a pure internal singular
stress cannot put positive coefficient on any active side-axis separation
margin.  After a support-sign regular chart choice, the pure singular branch
disappears entirely.

## What Counts As Pure Singular

In a side-axis smooth active chart, an irregular chart gives a finite singular
stress certificate.  The pure internal case is the part with zero exposed
support load: all left-support and right-support coefficients vanish.

The singular identity can still use:

- active side-axis separation margins, with coefficients `c_e >= 0`;
- active support-sign inequalities, with nonnegative coefficients.

The important center-coordinate consequence is:

```tex
- sum_{e:i(e)=r} c_e n_e + sum_{e:j(e)=r} c_e n_e = 0
```

at every square `r`.  Support-sign constraints do not enter this center
balance.  Thus the positive separation support behaves like a force-balanced
graph with nonnegative edge coefficients and selected side-axis directions.

Primary labels:

- `prop:irregular-active-chart-singular-stress`
- `cor:pure-internal-singular-stresses-cyclic`
- `cor:pure-internal-singular-stresses-no-separation`
- `cor:sign-regular-pure-singular-stresses-use-cycles`
- `cor:support-sign-regular-obstruction-continuity-criterion`

## Global Virtual-Work Identity

The decisive observation is to dot the center-balance equation at each square
with that square's center and sum over all squares.  For an active side-axis
margin

```tex
g_e = (P_j - P_i) . n_e - h_i(n_e) - h_j(n_e),
```

the contribution is

```tex
c_e (P_j - P_i) . n_e
= c_e (h_i(n_e) + h_j(n_e)).
```

This is strictly positive whenever `c_e > 0`.  Since the summed
center-balance equation is zero, every separation coefficient must vanish.

Consequences:

- pure internal singular stresses are support-sign-only;
- all cyclic, unbranched, theta, figure-eight, and higher-rank positive
  separation supports are vacuous in the pure internal branch;
- the earlier graph reductions remain useful as diagnostics for why the old
  low-rank case analysis looked plausible, but they are no longer proof
  targets.

## Immediate Reductions

### Support-sign-only stresses

In a support-sign regular chart, a singular identity supported only on active
support-sign constraints is impossible: evaluating on the support-sign
regularity vector makes every active support-sign differential positive.

Consequences:

- pure internal singular stresses have no separation support by
  `cor:pure-internal-singular-stresses-no-separation`;
- if a support-sign regular chart had a pure internal singular stress, it
  would be support-sign-only, and evaluating on the regularity vector would
  contradict the singular identity;
- therefore support-sign regular side-axis charts have only the tilted-cycle
  and horizontal-span stress alternatives.

Primary labels:

- `def:support-sign-regular-side-axis-chart`
- `lem:support-sign-branches-can-be-regular`
- `cor:sign-regular-pure-singular-stresses-use-cycles`
- `cor:sign-regular-forest-charts-force-horizontal-spans`
- `cor:forest-side-axis-alternatives-force-horizontal-spans`

Status:

No further support-sign-only theorem seems needed in the sign-regular branch.
The remaining use of support-sign-only stresses is diagnostic: if such a
stress appears, the chart choice was not support-sign regular or included
locally identically zero sign constraints.

## Retired Separation-Support Targets

The following labels still exist in the TeX and record useful intermediate
structure, but they are now vacuous for pure internal singular stresses:

- `cor:degree-two-pure-singular-vertices-transmit`
- `cor:degree-two-pure-singular-components-parallel`
- `cor:pure-singular-supports-branch-skeletons`
- `cor:rank-one-pure-singular-supports-unbranched`
- `cor:rank-two-pure-singular-branch-core`
- `cor:pure-singular-branch-vertices-equilibrate`
- `cor:pure-singular-simple-cycles-signed-balance`
- `cor:pure-singular-simple-triangles-impossible`
- `cor:pure-singular-odd-cycles-sign-count-balanced`
- `cor:pure-singular-theta-cores-impossible`
- `cor:rank-two-pure-singular-branch-cores-figure-eight`

They are worth keeping for two reasons:

- they document why the earlier low-rank case analysis was internally
  consistent;
- variants may be useful later for non-pure span stresses, where exposed
  support loads prevent the dot-with-centers contradiction.

## Current Consequence For Continuity Work

After support-sign regularization, the finite branchwise obstruction no
longer has a pure internal singular alternative.  The remaining obstruction
types are:

1. tilted selected-axis cycles in a normalized span stress;
2. horizontal selected-axis spanning stresses.

The next useful work should move to those two branches.  The pure-singular
branch should only re-enter as a diagnostic for a bad support-sign chart
choice or for locally identically zero sign constraints that were not removed.
