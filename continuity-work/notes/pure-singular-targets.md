# Pure Singular Targets

This note isolates the pure internal singular-stress branch of the continuity
normal form.  The aim is to turn "rule out pure singular stresses" into a
small list of concrete local problems.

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
- `cor:sign-regular-pure-singular-stresses-use-cycles`

## Immediate Reductions

### Support-sign-only stresses

In a support-sign regular chart, a singular identity supported only on active
support-sign constraints is impossible: evaluating on the support-sign
regularity vector makes every active support-sign differential positive.

Consequences:

- after choosing support signs regularly, pure singular stresses must use at
  least one separation edge;
- in a forest side-axis chart, support-sign regularity removes the pure
  singular alternative entirely, forcing horizontal selected-axis span stress.

Primary labels:

- `def:support-sign-regular-side-axis-chart`
- `lem:support-sign-branches-can-be-regular`
- `cor:sign-regular-pure-singular-stresses-use-cycles`
- `cor:sign-regular-forest-charts-force-horizontal-spans`
- `cor:forest-side-axis-alternatives-force-horizontal-spans`

Target:

No further support-sign-only theorem seems needed in the sign-regular branch.
The remaining use of support-sign-only stresses is diagnostic: if such a
stress appears, the chart choice was not support-sign regular or included
locally identically zero sign constraints.

## Positive Separation Support

Let `H` be the graph of active side-axis separation margins with positive
singular coefficient.

Already proved:

- every edge of `H` lies on a cycle;
- no positive-coefficient edge is a bridge;
- every degree-two vertex transmits a single coefficient and a single
  unoriented selected-axis direction;
- a connected degree-two component has one common coefficient and one common
  unoriented selected-axis direction;
- any connected component is either an unbranched common-axis cycle component
  or has a branch skeleton of minimum degree `3`.

Primary labels:

- `cor:pure-internal-singular-stresses-cyclic`
- `cor:degree-two-pure-singular-vertices-transmit`
- `cor:degree-two-pure-singular-components-parallel`
- `cor:pure-singular-supports-branch-skeletons`

Interpretation:

The pure-singular branch is already a circuit problem.  After suppressing
degree-two transmitters, the only data are:

- a finite branch skeleton;
- one positive coefficient per skeleton edge;
- one unoriented selected-axis line per skeleton edge;
- positive planar equilibrium at every branch vertex.

## Target A: Unbranched Common-Axis Cycles

In the unbranched case, all selected axes are parallel and all coefficients
are equal.  For a simple cycle, projecting around the common selected-axis
direction gives a signed balance:

```tex
sum_q epsilon_q (h_{i_q}^n + h_{i_{q+1}}^n) = 0.
```

Known consequences:

- the signs are not all equal;
- if all support radii on the cycle are equal, the cycle length is even;
- odd cycles of length `3` and `5` are impossible;
- a length `7` survivor must have a `3`-against-`4` sign split, and the three
  minority lengths have average at least `4/3`.

Primary labels:

- `cor:pure-singular-simple-cycles-signed-balance`
- `cor:pure-singular-simple-triangles-impossible`
- `cor:pure-singular-odd-cycles-sign-count-balanced`

Concrete next lemmas:

1. **Even common-axis cycle squeeze.**
   Show that an even unbranched common-axis cycle either has an alternating
   signed projection structure that can be sheared/squeezed, or contains a
   smaller pure-singular subcycle.

2. **Length-seven odd cycle obstruction.**
   Use `1/2 <= h_i^n <= 1/sqrt(2)` and the `3`-against-`4` balance to force
   at least one support radius close to `1/sqrt(2)`.  Then test whether the
   required diagonal orientations can be compatible around the cycle.

3. **Minority-length amplification.**
   Generalize the length-seven calculation: for any odd survivor, the minority
   sign class must carry unusually large projection lengths.  Try to convert
   this into a diagonal-vertex count that contradicts cycle closure or angular
   stationarity.

Useful computation:

Search over sign patterns and support-radius intervals only, not full
packings.  For each odd length `m`, enumerate feasible sign counts and the
minimum required minority average.  This is a scalar feasibility filter, not a
packing search.

## Target B: Rank-Two Theta Cores

A rank-two branch skeleton with two degree-three vertices is a theta core:
three internally degree-two paths between the same two branch vertices.

Known structure:

- each of the three paths has one common coefficient and one common selected
  axis along the path;
- at each branch vertex the same three positive coefficients appear in a
  positive planar equilibrium;
- the three unoriented selected-axis lines at a degree-three branch vertex are
  pairwise distinct;
- the origin lies in the interior of the triangle spanned by the signed unit
  vectors at each branch vertex.

Primary labels:

- `cor:rank-two-pure-singular-branch-core`
- `cor:pure-singular-branch-vertices-equilibrate`
- `lem:weighted-three-direction-equilibria-rigid`
- `cor:theta-branch-equilibria-congruent`
- `cor:theta-endpoint-signs-global`

Concrete equations:

At branch vertex `u`, there are signs and unit vectors

```tex
epsilon_a c_a n_a + epsilon_b c_b n_b + epsilon_c c_c n_c = 0.
```

At branch vertex `v`, the same coefficients appear, but the first selected
axis on each path is the same unoriented line transmitted from `u` along that
path.  A priori the signed endpoint direction may flip independently on each
path:

```tex
delta_a epsilon_a c_a n_a
+ delta_b epsilon_b c_b n_b
+ delta_c epsilon_c c_c n_c
= 0.
```

Along each path, degree-two transmission fixes its internal coefficient and
selected-axis line, so each path has a signed projection-touching balance
between the two branch vertices in that path's selected direction.
The endpoint sign corollary proves that the apparent independent flips are
not real: `delta_a = delta_b = delta_c`.

Concrete next lemmas:

1. **Endpoint-frame compatibility.**
   The matched triple equilibrium statement is now proved:
   `lem:weighted-three-direction-equilibria-rigid` and
   `cor:theta-branch-equilibria-congruent` show that the two signed endpoint
   triples are congruent once the three path coefficients are fixed.
   `cor:theta-endpoint-signs-global` strengthens this using path-axis
   transmission: the endpoint triples agree up to one global reversal.  The
   next question is whether the three degree-two transmitted paths can
   realize one common branch-to-branch displacement under this fixed-line
   endpoint frame.

2. **Theta path-projection incompatibility.**
   With congruent branch triples established, each of the three paths imposes
   a displacement projection between the same two branch centers.  Three
   independent selected directions may overdetermine the branch displacement,
   unless the path projection sums satisfy a special linear relation.

3. **Theta squeeze target.**
   If the special linear relation holds, use it to define a local flex that
   moves the two branch vertices toward each other while adjusting the three
   paths by their degree-two transmission directions.

Useful computation:

Set up a symbolic/numeric theta-core feasibility problem using only:

- three positive coefficients;
- one triple-equilibrium direction triple;
- one global endpoint sign, not three independent path signs;
- three path projection lengths in `[path_length, path_length/sqrt(2)]` after
  expanding each path;
- equality of the resulting branch-to-branch displacement vector.

This is much smaller than a packing contact-graph search.

## Target C: Rank-Two Figure-Eight Cores

A rank-two branch skeleton with one degree-four vertex is a figure-eight core:
two degree-two cycles meeting at one branch vertex.

Known structure:

- each loop has one common coefficient and one common selected-axis direction
  along each degree-two segment represented by the skeleton loop;
- at the shared branch vertex there is a four-half-edge positive equilibrium;
- the two half-edges of each loop carry the same loop coefficient.

Primary labels:

- `cor:rank-two-pure-singular-branch-core`
- `cor:pure-singular-branch-vertices-equilibrate`

Concrete next lemmas:

1. **Figure-eight splits into two cycle balances.**
   Each loop should inherit an unbranched common-axis cycle balance after
   expanding the loop.  If both loops can be treated independently, the
   figure-eight reduces to Target A plus a four-vector branch equilibrium.

2. **Four-half-edge equilibrium classification.**
   Classify positive equilibria of four signed unit vectors where opposite
   loop half-edges have equal coefficients in pairs.  Either the equilibrium
   decomposes into two opposite pairs, or it contains a genuine crossing
   quadrilateral.

3. **Degenerate opposite-pair squeeze.**
   If the branch equilibrium decomposes into two opposite pairs, then the
   figure-eight may be two independent cycles touching at one vertex.  Try to
   separate or rotate one loop to produce a local squeeze or reduce to a
   smaller unbranched cycle obstruction.

Useful computation:

Enumerate the coefficient ratio `c_1/c_2` and four signed unit directions
modulo rotation for the branch equilibrium.  The goal is not to find a packing;
it is to classify which equilibrium types are possible before adding path
closure constraints.

## Target D: Higher-Rank Branch Skeletons

Higher cycle rank is controlled:

```tex
|V(C^*)| <= 2 rho - 2,
|E(C^*)| <= 3 rho - 3.
```

Primary label:

- `cor:pure-singular-branch-skeleton-cycle-rank-size`

Current status:

Do not attack higher-rank skeletons directly yet.  First handle rank one and
rank two.  If rank-two cores are impossible by a local argument, then every
higher-rank branch skeleton contains a smaller theta or figure-eight-like
minor only if that local argument is minor-closed.  It probably is not
automatically minor-closed, so this needs care.

Concrete next lemma:

> Any branch skeleton of cycle rank at least `2` contains a rank-two
> theta/figure-eight subcore whose inherited coefficients still satisfy the
> needed local equilibrium equations.

This is a graph-and-flow inheritance question, not a packing question.  It is
probably false without choosing the right notion of subcore, so test it before
using it.

## What Would Finish This Branch

The pure-singular branch is removed if we can prove:

> In a support-sign regular side-axis chart at an inactive minimizer, no pure
> internal singular stress with nonempty positive separation support exists.

A plausible staged proof is:

1. support-sign regularity removes support-sign-only stresses;
2. unbranched common-axis cycles squeeze or contain an impossible signed
   balance;
3. rank-two theta and figure-eight cores are impossible by local equilibrium
   and projection constraints;
4. higher-rank branch skeletons contain a rank-one or rank-two obstruction
   inherited by a subcore.

Step 4 is currently the weakest part.  If inheritance fails, the alternate
route is to use a general second-order prestress/unjamming theorem for pure
singular circuits.

## Proposed Next Work

1. Analyze theta endpoint-frame compatibility: with one signed equilibrium
   triple, one global endpoint sign, and three transmitted path axes, decide
   whether the three path projection equations can all produce one branch
   displacement.
2. Build a small scalar script for odd common-axis cycle sign counts and
   support-radius averages.
3. Classify the four-half-edge figure-eight equilibrium algebraically.
4. Investigate whether branch skeletons contain meaningful rank-two subcores
   with inherited positive equilibrium data.

The best first target is still the theta-core compatibility problem: it is
local, rank-two, and independent of the full packing size `k`, but the purely
three-force and endpoint-sign parts are now separated out.
