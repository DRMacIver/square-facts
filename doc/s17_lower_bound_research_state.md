# Improving the lower bound on \(s(17)\): research state

Status date: 14 July 2026

## Verdict and recommended attack

No strict improvement is proved yet.  The best published lower bound used in
this repository is

\[
 L_0:=\frac{40\sqrt2+19}{17}=4.4452083820\ldots,
\]

attributed to T. Green (2000, private communication) in Friedman's survey.

The best-founded route to an improvement is now:

1. work at the exact endpoint \(L=L_0\);
2. use frozen-frame minimum-side stress to force a labelled, cheap physical
   contact route of four or five squares across opposite walls;
3. cover the compact parameter space of every such cheap route by certified
   boxes;
4. in each box, prove by an orientation-sensitive conditional transversal
   that at most twelve squares can avoid a four-square route, or at most
   eleven can avoid a five-square route.

The count is then at most \(4+12=16\) or \(5+11=16\), contradicting a
seventeen-square packing.  This route does not require the unresolved
actual-contact torque bridge.  It also attacks exactly the orientation data
which the global branch-and-bound and orientation-free unavoidable-set
relaxations discard.

The immediate research target should therefore be a proof-producing outer
cover of the four-square route charts.  The smallest useful milestone is the
complete common-\(45^\circ\) four-route stratum, not another isolated
representative.  It is at most a three-dimensional compact family after
wall closure and exercises every essential part of the proposed verifier.

## Why excluding equality is enough

The packing optimum \(s(n)\) is attained.  Label the squares by their centers
and frame angles modulo \(\pi/2\).  Along a bounded minimizing sequence these
parameters lie in a compact set.  Containment is closed, and pairwise
interior-disjointness is closed because the separating-axis theorem expresses
it as a finite union of closed frame-axis inequalities.  A convergent
subsequence therefore gives an optimum packing.

Consequently, proving that no seventeen-square packing exists at side exactly
\(L_0\) proves the strict statement

\[
 s(17)>L_0.
\]

This need not initially supply a decimal \(\varepsilon\).  A finite endpoint
cover whose inequalities retain positive margins should in practice persist
to \(L_0+\varepsilon\), and can then yield an explicit rational improvement.

Now suppose for contradiction that seventeen squares pack at \(L_0\).  Freeze
their orientations and minimize the container side.  Green's lower bound
forces the frozen-frame minimum to remain exactly \(L_0\).  The established
minimum-side LP stress is supported on genuine physical contacts and has a
component joining opposite walls.  The augmented-work theorem then supplies
a simple opposite-wall route with augmented work
\(\widetilde W(P)\leq L_0\).  Its route lower bound forces exactly three or
four contact edges.  At the endpoint the theorem also gives

\[
 S_3+S_4\geq
 2-\frac{L_0-2}{\sqrt2}
 =\frac{15\sqrt2-12}{34}
 =0.27098\ldots>0.
\]

Thus every equality packing contains either a four-square or a five-square
physical route with selected owner-axis labels and a closed cheap-work
inequality.  No torque qualification is used in this reduction.

## Authoritative files

| Role | File or command |
| --- | --- |
| Proof-development archive | `doc/s17_four_center_kite_obstruction.tex` |
| Rendered archive | `make s17-kite-note` |
| Proof-facing state map | `doc/s17_lower_bound_research_state.md` |
| Conditional unavoidable-set checker | `tools/packing_search/src/bin/certify-unavoidable.rs` |
| Endpoint four-route input | `s_witnesses/unavoidable_inputs/s17-endpoint-four-chain-diagonal-twelve-point.json` |
| Endpoint four-route certificate | `s_witnesses/unavoidable/s17-endpoint-four-chain-diagonal-twelve-point.cert.json` |
| Endpoint replay | `make verify-s17-endpoint-four-chain-diagonal` |

The long TeX file is an archive of proved lemmas, exact countermodels, finite
case analyses, and live reductions.  It is not a linear proof.  This document
is the entry point for the present project.  Files under `continuity-work/`
are historical diagnostics from a different research project; they are not
the home of the \(s(17)\) project and are not authoritative for its current
strategy.

## Established theory

The following pieces are already rigorous in the TeX archive.

| Result | Exact role here |
| --- | --- |
| Common-frame exclusion | Seventeen common-frame squares do not fit, with reserve through side \(4.6018\).  This is a useful terminal, but not a promotion theorem from nearly common frames. |
| Minimum-side physical stress | After freezing frames and minimizing the side, a normalized LP stress is supported only on physical contacts, and some positive-stress component joins opposite walls. |
| Augmented route work | At \(L_0\), some labelled scalar-flow route satisfies \(\widetilde W(P)\leq L_0\), hence has three or four contact edges. |
| Four-route monotonicity | Every four-square opposite-wall physical route at \(L\geq L_0\) advances strictly across the container and its union is an ordered compact crosscut. |
| Four-route charts | After finite chirality, owner-axis, and sign choices, the family at fixed \(L\) lies in compact semianalytic charts of dimension at most seven. |
| Common-diagonal endpoint chart | The complete fixed-\(45^\circ\) branch at \(L_0\) reduces, modulo container symmetries, to three compact polyhedral charts of dimension at most three.  Nonconsecutive disjointness is automatic and every route has \(\widetilde W=5/\sqrt2<L_0\). |
| Conditional transversal verifier | Given fixed points and interval-uncertain obstacle squares, outward-rounded interval enumeration proves that every compatible outsider overlaps an obstacle or strictly contains a point. |
| Torque-qualified trichotomy | If a compatible actual-point torque stress exists, short routes create ears, extra wall load, or an isolated five-square path.  This remains useful only as a fallback because its universal nonsmooth torque bridge is open. |

Two qualifications are important.

- The crosscut theorem alone does not bound the two complementary capacities.
  Nonconsecutive tangencies can create pockets.  A conditional transversal
  over the full compatible-outsider domain avoids this topological gap.
- Positive-flow route families are not closed when a multiplier tends to
  zero.  The outer computation must include the zero-flow boundary strata.
  Covering all physical opposite-wall chains is the easiest safe domain; the
  sharper domain is the closure of the labelled cheap-route inequalities.

For a route \(R\), let \(\nu(R)\) be the maximum number of further packed
squares interior-disjoint from its route squares.  It is sufficient to prove
the following only for the closed labelled route families satisfying the
augmented-work inequality:

\[
 \nu(R)\leq12\quad\text{for every cheap four-square route},
 \qquad
 \nu(R)\leq11\quad\text{for every cheap five-square route}.
\]

Covering every physical route is a simpler but stronger sufficient theorem.
The first outer implementation should retain the cheap-work inequality unless
doing so makes the chart verification materially harder.

## Certified local evidence

### Endpoint straight-diagonal four-route

Put

\[
 d_0=\frac{L_0-\sqrt2}{3},\qquad
 e_0=\frac{4\sqrt2-L_0}{3},
\]

and take four common-\(45^\circ\) squares with centers

\[
 C_i^0=\left(\frac1{\sqrt2}+i d_0,
 L_0-2\sqrt2+i e_0\right),\qquad 0\leq i\leq3.
\]

These form an exact left-right physical contact route.  The committed
twelve-point interval certificate proves more than terminality of this one
configuration: each obstacle center coordinate and each obstacle angle may
vary independently by \(0.02\) around the decimal nominal data.  The TeX
bridge proves that the open box of radius \(19/1000\) around the exact radical
chain lies inside that certified obstacle box.  Every further square then
contains one of twelve points strictly in its interior, so the packing has at
most sixteen squares.

The verifier uses the rational enclosing side \(4.44521>L_0\), strict point
half-width \(0.49\), and 15,867 interval boxes.  Replay it with

~~~bash
make verify-s17-endpoint-four-chain-diagonal
~~~

A scratch robustness pilot certified the same motif in a container more than
\(0.0229\) above \(L_0\), with center and angle radii \(0.023\).  This larger
artifact is not promoted; its role is diagnostic.  It shows that local
terminal capacity is not balanced on a numerical knife-edge.

### Five-square elbow

The archive also contains an exact common-diagonal five-square wall-elbow
terminal with eleven points, replayed by

~~~bash
make verify-s17-diagonal-wall-elbow
~~~

A scratch endpoint pilot enlarged its independent center and angle radii to
\(0.01\) in a container about \(0.02\) above \(L_0\).  This elbow belongs to
the torque-qualified adjacent-wall branch; it is not by itself a cover of
the general five-square opposite-wall route family.

These computations support one conclusion: the local checker already has
ample power near the known motifs.  The missing object is a complete outer
cover of route space.

## Primary work programme

### 1. Build the outer four-route verifier

The fixed-\(45^\circ\) initial domain is now exact.  Its three sign
representatives are \((+,+,+)\), \((+,+,-)\), and \((+,-,+)\).  In each,
the three nonnegative contact-rise parameters have fixed sum

\[
 \eta=\frac{56-19\sqrt2}{34}<1,
\]

and one vertical translation is cut out by explicit linear containment
inequalities.  This is a three-dimensional polytope, not merely a sampled
parameterization.  Its exact theorem is
`prop:kite-endpoint-common-diagonal-staircase-chart` in the proof archive.

Use the established contact parametrization.  A chart records four frame
angles, three transverse contact parameters, and one initial transverse
coordinate, subject to one wall-closure equation.  Finite choices record
chirality, owner axis, support signs, and nonconsecutive separating axes.
Retain the selected-axis expression for \(\widetilde W(P)\leq L_0\); it is
valuable geometric information, not merely a stress multiplier.

For every chart box, a proof-producing driver should:

1. reject it by interval containment, contact closure, or nonconsecutive
   separation when possible;
2. enclose each of the four obstacle centers and angles;
3. find twelve candidate hitting points for the compatible outsiders;
4. invoke the existing outward-rounded conditional checker;
5. subdivide if either geometry or terminality is unresolved;
6. emit a manifest whose child boxes cover the exact initial chart.

The checker currently accepts one common symmetric center radius and one
common angle radius.  Per-obstacle rectangular intervals would sharply reduce
dependency loss.  The current hitting-point search also ignores obstacles;
an obstacle-aware CEGAR loop is the main missing computational component.

The initial chart domain must include all degeneracies: common-frame
edge--edge contacts, vertex contacts, contacts with more than one valid owner
axis, nonconsecutive route contacts, endpoint contact with adjacent walls,
and internal wall contacts.  A route is simple but need not be induced.  It
is safe for several labelled charts to cover the same degenerate geometry.

Start by terminalizing the entire exact common-\(45^\circ\) polytope.  It is
small enough to expose schema and quantifier errors, but broad enough that
success would be a real theorem rather than another local patch.  Then allow
one, two, and finally all four frame angles to vary.

### 2. Add the five-route chart theorem

Write the analogue of the four-route contact-chart proposition.  Before
symmetry reduction it should have five frame angles, four transverse contact
parameters, and one initial transverse coordinate, minus wall closure: at
most nine dimensions.  Verify this dimension and every degenerate
common-frame face explicitly rather than treating it as an implementation
assumption.

Only after the four-route outer machinery is reliable should it be applied to
five routes with eleven points.  A counterexample admitting twelve outsiders
would be useful: it would prove that positive-stress or torque data must be
retained instead of trying to certify all physical chains.

### 3. Extract a quantitative improvement

An endpoint cover proves the strict theorem by attainment.  Preserve all
interval margins and then rerun the finite cover over
\([L_0,L_0+\delta]\).  The local pilots suggest that the terminal
certificates will not determine the first \(\delta\); chart coverage or a
new route type is more likely to do so.

## Secondary route: recover Green's equality structure

If Green's exact sixteen-point unavoidable set at \(L_0\) can be recovered,
a minimal Hall-deficient family in a hypothetical seventeen-packing has a
strong boundary-tight core:

- its point neighborhood has size one less than the square family;
- the square-point incidence graph is connected;
- every neighboring point lies on at least two square boundaries;
- every incidence is boundary-tight.

This could collapse equality to finitely many incidence types and produce a
more elegant proof than route-space covering.  At present, however, the
published survey gives a theorem, a schematic figure, and the private-
communication attribution, but no exact coordinates or proof.

The most natural exact reading of the schematic is false.  Put

\[
 t=\frac{12+2\sqrt2}{17},\qquad
 u=4t-3=\frac{8\sqrt2-3}{17},
\]

\[
 m_x=\sqrt2-\frac t2,\qquad m_y=\sqrt2-\frac12.
\]

Use rows \(y=m_y+jt\), with horizontal offsets

\[
 (0,u,u+1,u+2)\quad\text{for even }j,
 \qquad
 (0,1,2,u+2)\quad\text{for odd }j,
\]

translated by \(m_x\).  Although

\[
 t^2+u^2=1,\qquad t+2m_x=1+2m_y=2\sqrt2,
\]

the contained unit square of angle \(\pi/3\) and center

\[
 \left(\frac{7101}{5000},\frac{16347}{5000}\right)
\]

avoids all sixteen points with positive margin.  The escape belongs to an
open inter-row rhombus family, not a rounding or boundary-convention issue.

The same row combinatorics does give an exact elementary unavoidable set at

\[
 L_\triangle=2\sqrt2+\frac{13}{\sqrt{65}}
 =4.4408786744\ldots,
\]

using \(p=4/\sqrt{65}\), \(q=8/\sqrt{65}\), and
\(h=7/\sqrt{65}\).  Boundary rectangles close at equality and the interior
triangulates with edge lengths at most one because
\(h^2+p^2=1\).  This is a useful exact reconstruction of the published
lemmas, but it falls short of Green by \(0.0043297076\ldots\).  Until the
missing rhombus ingredient or the original communication is found, the Hall
route should remain secondary.

## Working ideas retained as fallbacks

- A torque-balanced isolated five-square thrust arch may determine a fixed
  boundary-to-boundary segment independent of internal face shear.  If the
  generic five-route capacity statement is false, this fixed-crosscut idea
  could reduce the torque-qualified survivors to low-dimensional cap
  problems.
- The signed transverse torque identity and coherent-shear repair remain the
  best tools for charging ears and extra wall load if capacity cannot be
  proved for all physical routes.
- Tilted first-band rigidity supplies an orientation-labelled local model,
  but its current layer count is one square short of a global contradiction.

These are not part of the primary proof line unless the unconditional route
capacity programme produces genuine survivor families.

## Dead ends and warnings

| Approach | Established obstruction |
| --- | --- |
| Orientation-free unavoidable points | Computation plateaus near side \(4.37\); the supplied 17-point sheared four-column pattern is already unavoidable there.  Removing orientation cannot bridge the endpoint gap. |
| Generic placement branch-and-bound | The parallel solver stalls near \(4.416\).  More subdivision of the same relaxation is not the planned route. |
| Reading exact Green coordinates from Figure 34 | The natural radical reconstruction has a robust \(60^\circ\) empty square, as above. |
| Scalar stress, route length, or obliquity alone | Abstract assignments satisfy all current scalar budgets.  Signed geometry or actual incidence is essential. |
| Frozen-frame force without actual torque | Alternating-frame paths can satisfy force and work while failing moment balance. |
| Ruling out every isolated five-path by equilibrium | False: genuine torque-balanced thrust arches exist above the endpoint.  They must be used as barriers or capacity obstacles. |
| Crosscut topology alone | A connected opposite-wall route separates top from bottom, but it does not automatically cap the number of squares in its complementary components. |
| Treating a local certificate as the theorem | A representative obstacle box proves only an open patch.  The outer chart cover and its exact domain bridge are indispensable. |

The former target \(s(17)>4.6\) remains a useful stress test, but it should
not control the first proof.  Exact endpoint exclusion removes a gap of more
than \(0.15\) from the immediate task and eliminates several route families
that appear only later.

## Promotion and validation rules

- **Established theorem:** numbered in the TeX archive, all hypotheses
  explicit, exact proof present, `make s17-kite-note` clean, and affected
  pages visually inspected.
- **Computational certificate:** committed input and output, outward-rounded
  verifier, deterministic replay target, and a prose bridge from exact
  geometry to every decimal interval.
- **Outer cover:** exact initial chart domain, directed interval evaluation,
  auditable subdivision manifest, and a checker which verifies that the
  child boxes cover their parent.  A list of successful sampled boxes is not
  a cover.
- **Working calculation:** explicitly labelled and kept here or in a focused
  companion note.
- **Countermodel:** retain the shortest exact witness and remove failed proof
  text from the live proof line.
- **Atlas boundary:** none of this belongs in routine atlas closure.  Only a
  separately verified source update may eventually change persisted bounds.

Useful validation commands are

~~~bash
make verify-s17-endpoint-four-chain-diagonal
make verify-s17-diagonal-wall-elbow
make s17-kite-note
rg -n "LaTeX Warning|Undefined control|Overfull|Underfull|multiply defined" \
  build/s17_four_center_kite_obstruction.log
~~~

The project is complete only when every cheap labelled four- and five-square
route in the closed endpoint families is terminalized, or when a rigorously
stronger stress/incidence reduction removes the surviving route boxes.
