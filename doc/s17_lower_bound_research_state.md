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
3. first try to terminalize each four-route box by a twelve-point
   orientation-sensitive conditional transversal;
4. on a hard wall or tangency stratum, use stress equilibrium to force one
   of two directed companion families, and first try a pair of branchwise
   weighted *overhit* certificates: each system hits every compatible
   outsider by at least \(1\), overhits every companion in its own branch by
   at least \(1+\delta\), and has total weight less than \(13+\delta\);
5. where that charge is unavailable, cover the whole universally quantified
   companion family as five-obstacle charts with eleven points;
6. cover the remaining cheap four- and five-route charts by the same
   proof-producing outer subdivision.

The count is then at most \(4+12=16\), with the forced companion paying the
extra transversal charge, or \(5+11=16\) in the explicit-obstacle fallback.
This route does not require the unresolved actual-contact torque bridge.  It
also attacks exactly the orientation data which the global branch-and-bound
and orientation-free unavoidable-set relaxations discard.

The immediate research target should therefore be a proof-producing outer
cover of the common-\(45^\circ\) four-route stratum.  The bare route is a
three-dimensional compact polyhedral family.  The preferred hard leaf keeps
that dimension and verifies two branchwise overhit systems.  If that
fails, a square physically contacting a specified route square adds only an
angle and a transverse contact parameter, giving finitely many fallback
charts of dimension at most five.  Both problems are substantially smaller
than the original seventeen-square configuration space.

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
| Exact common-\(45^\circ\) outer-manifest checker | `scripts/s17_common45_outer_manifest.py` |
| Outer-manifest unit tests | `tests/test_s17_common45_outer_manifest.py` |
| Endpoint four-route input | `s_witnesses/unavoidable_inputs/s17-endpoint-four-chain-diagonal-twelve-point.json` |
| Endpoint four-route certificate | `s_witnesses/unavoidable/s17-endpoint-four-chain-diagonal-twelve-point.cert.json` |
| Endpoint replay | `make verify-s17-endpoint-four-chain-diagonal` |
| Shallow-V companion input | `s_witnesses/unavoidable_inputs/s17-endpoint-shallow-v-companion-eleven-point.json` |
| Shallow-V companion certificate | `s_witnesses/unavoidable/s17-endpoint-shallow-v-companion-eleven-point.cert.json` |
| Shallow-V companion replay | `make verify-s17-endpoint-shallow-v-companion` |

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
| Positive-stress companions on the diagonal chart | The positive-contact component containing a common-\(45^\circ\) four-route has at least two further squares.  For every stress sign word, one actual companion is forced in the union of just two directed contact families: the left endpoint in one vertical direction, or the first sign-switch square (the right endpoint for a constant word) in the opposite direction.  Route plus one companion has finite charts of dimension at most five and needs only eleven transversal points. |
| Directed companion overhit criteria | If a weighted point set gives every route-compatible outsider weight at least \(1\), every member of a forced companion family weight at least \(1+\delta\), and has total weight \(W<13+\delta\), then there are at most twelve outsiders.  The two-site disjunction may use two different weighted systems, one per branch: if the first companion exists use its system, and otherwise stress forces the second.  Thus no single system must overhit the union. |
| Arbitrary-axis slope ledger | At any horizontal positive-flow route vertex, exact force balance relates incoming and outgoing horizontal flow, selected-axis slope, wall reactions, and off-route contact force.  Away from vertical walls, a slope increase demands bottom load and a slope decrease demands top load unless a directionally constrained companion is present; endpoint analogues and zero/vertical-axis degeneracies are explicit. |
| Conditional transversal verifier | Given fixed points and interval-uncertain obstacle squares, outward-rounded interval enumeration proves that every compatible outsider overlaps an obstacle or strictly contains a point. |
| Exact outer-cover foundation | The committed manifest checker exactly verifies all 14 tetrahedra covering the three common-\(45^\circ\) route polytopes, exact edge-split child coverage, radical-to-decimal obstacle enclosures, SHA-bound terminal inputs and certificates, strict point hits, and terminal replay.  It deliberately rejects companion leaves until their universal branch quantifier is represented. |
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
half-width \(0.49\), and 16,035 interval boxes.  Replay it with

~~~bash
make verify-s17-endpoint-four-chain-diagonal
~~~

A scratch robustness pilot certified the same motif in a container more than
\(0.0229\) above \(L_0\), with center and angle radii \(0.023\).  This larger
artifact is not promoted; its role is diagnostic.  It shows that local
terminal capacity is not balanced on a numerical knife-edge.

### Whole-chart diagnostics and the forced companion

The three exact common-diagonal polytopes have respectively 6, 8, and 8
labelled vertices, falling into five geometric symmetry classes.  An
obstacle-aware CEGAR pilot gives the following picture.

- Twelve-point fixed-obstacle certificates were found at an interior point
  of every sign chamber and at one of the five vertex classes.  A second
  vertex has a promising twelve-point sampled candidate but is not certified.
- The remaining three classes are much harder for a *point transversal*: even
  thirteen or fourteen optimized points leave small sampled gaps in the
  hardest runs.  All are wall or corner degeneracies, rather than chart
  interiors.
- Direct packing searches nevertheless found no thirteen compatible
  outsiders at any of the 22 vertices or three interior samples.  The
  closest shallow-V case appears to stop far below unit outsider side.  This
  is heuristic evidence only; it says that transversal difficulty need not
  reflect actual packing capacity.
- Dense three-dimensional outsider samples miss lower-dimensional obstacle
  tangencies.  Feeding exact failure midpoints from the interval verifier
  back into the point optimizer was necessary even in cases which ultimately
  certified.  Any production search must therefore use verifier-driven
  CEGAR, not random sampling alone.

Stress equilibrium explains why the hard vertices are special.  More
strongly, fix the selected-sign word and let \(j\) be its first switch, or
\(j=3\) for a constant word.  The route always has a direct companion either
at \(Q_0\), with vertical force sign opposite to \(\sigma_0\), or at \(Q_j\),
with the opposite force direction.  If neither existed, those two route
squares would have to lie on opposite horizontal walls, contradicting the
strict route-span bound.  Thus every common-diagonal route has a uniformly
two-site directed companion alternative.  Globally the positive-contact
component contains at least two squares outside the route.

At the hardest shallow-V vertex, the sign switch forces an upward companion
at the raised route square.  A pilot over arbitrary-frame physical contacts
found a nontrivial such companion for which eleven points have already been
rigorously certified against the five obstacles even when every obstacle
center and angle varies independently by \(0.000234375\) (10,535 interval
boxes).  Thus the extra obstacle removes the apparent point-count obstruction
on one genuine open contact patch.  Replay it with

~~~bash
make verify-s17-endpoint-shallow-v-companion
~~~

The remaining task is a cover of *all* allowed companions, not evidence that
eleven points can work.  One need not necessarily introduce the companion as
a fifth interval obstacle.  For each directed family, a weighted hitting
system of total weight \(W\) which hits every compatible outsider by at least
\(1\) and every companion in that family by at least \(1+\delta\) suffices
when \(W-\delta<13\).  The two systems may differ: if the first contact
exists, use its system; otherwise stress forces the second contact and its
system applies.  The actual companion pays the extra charge, while disjoint
interiors prevent any point weight from being spent twice.  This is the
preferred lower-dimensional hard-leaf test.

Initial sampled weighted LPs are inconclusive.  Without a continuous
adversarial outsider oracle they collapse to \(\delta=0\) and exploit holes
between samples; such solutions are not evidence for the criterion.  The
next pilot must impose a positive bonus and alternate exact or locally
optimized outsider and companion counterexamples with the weight solve.
An independent packing pilot tested 25 admissible upward-companion branches
at this vertex and found no arrangement of twelve further unit squares.  Its
weakest branch admits twelve outsiders of side \(0.895\), but continuation
already fails near \(0.900\).  These scale figures are heuristic and are used
only to prioritize the cover.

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

For the outer implementation, write \(e=\eta\), \(h=w-e\), use coordinates
\((a_0,a_1,\zeta_0)\), and order the vertices as follows:

\[
\begin{array}{c|l}
(+,+,+) & (0,0,0),(0,0,h),(0,e,0),(0,e,h),(e,0,0),(e,0,h),\\
(+,+,-) & (0,0,e),(0,0,w),(0,e/2,0),(0,e,0),(0,e,h),
       (e/2,0,0),(e,0,0),(e,0,h),\\
(+,-,+) & (0,0,0),(0,0,h),(0,e/2,w),(0,e,e),(0,e,w),
       (e/2,e/2,0),(e,0,0),(e,0,h).
\end{array}
\]

With zero-based indices in these rows, exact triangulations are

\[
\begin{array}{c|l}
(+,+,+) & 0135,\ 0235,\ 0245,\\
(+,+,-) & 0147,\ 0235,\ 0347,\ 0356,\ 0367,\\
(+,-,+) & 0135,\ 0156,\ 1247,\ 1347,\ 1357,\ 1567.
\end{array}
\]

Indeed, in coordinates \((x,y,z)=(a_0,a_1,\zeta_0)\), the facet descriptions
are

\[
\begin{aligned}
P_{+++}&=\{x,y\geq0, x+y\leq e, 0\leq z\leq h\},\\
P_{++-}&=\{x,y\geq0, x+y\leq e, z\geq0,
 z+2x+2y\geq e, z+x+y\leq w\},\\
P_{+-+}&=\{x,y\geq0, x+y\leq e, z\geq0,
 z+x-y\geq0, z+x\leq w, z-2y\leq h\}.
\end{aligned}
\]

Exact determinants separate every pair of tetrahedron interiors, and their
volume sums are respectively

\[
 \frac{e^2(3-2e)}2,\qquad
 \frac{e^2(12-7e)}8,qquad
 \frac{e^2(9-5e)}6,
\]

which agree with direct integration of these facet descriptions.  The
committed outer-manifest checker independently verifies the vertex lists,
facets, pairwise interior separation, exact volumes, and all fourteen
tetrahedra rather than treating this prose as a certificate.

Use the established contact parametrization.  A chart records four frame
angles, three transverse contact parameters, and one initial transverse
coordinate, subject to one wall-closure equation.  Finite choices record
chirality, owner axis, support signs, and nonconsecutive separating axes.
Retain the selected-axis expression for \(\widetilde W(P)\leq L_0\); it is
valuable geometric information, not merely a stress multiplier.

For every chart cell, a proof-producing driver should:

1. reject it by interval containment, contact closure, or nonconsecutive
   separation when possible;
2. enclose each of the four obstacle centers and angles;
3. find twelve candidate hitting points for the compatible outsiders;
4. invoke the existing outward-rounded conditional checker;
5. if that fails on a cell with a fixed stress sign word, search separately
   for two weighted base covers, each with an extra \(\delta\) hit on one of
   the two directed companion families;
6. if the overhit charge fails, enumerate *all* stress-forced companion
   contact branches, add the companion as a fifth obstacle, and search for
   eleven points;
7. subdivide if either geometry or terminality is unresolved;
8. emit a manifest whose child cells cover the exact initial chart and whose
   leaves reference replayable interval certificates.

The checker now accepts per-obstacle rectangular center radii and angle
radii, in addition to the legacy common radii.  Since every fixed-diagonal
route center is affine in the chart parameters, its exact coordinate range
over a parameter simplex is attained at a vertex; no common worst-case
\(L^\infty\) radius is needed.  The three initial polytopes have exact
triangulations into 3, 5, and 6 tetrahedra.  Longest-edge bisection gives an
especially simple auditable outer tree: each child pair covers its parent
simplex exactly.

The exact manifest layer is implemented.  It SHA-binds each terminal input
and certificate, checks its independently derived route-center enclosure,
requires at most twelve strict hitting points and no hidden half-plane
restriction, and replays the certificate by default.  At present it accepts
only bare-route terminals.  It intentionally rejects a companion terminal
because one favourable fifth obstacle does not discharge the universal
companion quantifier.  The missing verifier primitive is either the weighted
two-site overhit condition or a manifest node covering every companion
branch.

A scratch obstacle-aware CEGAR optimizer now exists and has exposed the
correct boundary cases, but it is not yet a proof-producing outer driver.
The production version should treat the interval verifier's failure midpoint
as the primary separation oracle.  For an overhit leaf, it may use separate
systems for the two directed companion families, but must certify
\(W-\delta<13\) for each; a sampled LP with \(\delta=0\) is merely an
ordinary, incomplete base cover.  For an explicit companion branch, use its frame angle
and normalized transverse contact coordinate as the two extra parameters and
retain the force-direction sign supplied by the stress theorem.

The initial chart domain must include all degeneracies: common-frame
edge--edge contacts, vertex contacts, contacts with more than one valid owner
axis, nonconsecutive route contacts, endpoint contact with adjacent walls,
and internal wall contacts.  A route is simple but need not be induced.  It
is safe for several labelled charts to cover the same degenerate geometry.

Start with a hybrid cover of the exact common-\(45^\circ\) polytope: bare
twelve-point leaves in its easy interior, weighted two-site leaves where
possible, and universally covered route-plus-companion eleven-point leaves
on the remaining hard cells.  It is small enough to expose schema and
quantifier errors, but broad enough that success would be a real theorem
rather than another local patch.  Next use the established arbitrary-axis
slope ledger while allowing one, two, and finally all four frame angles to
vary.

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
make verify-s17-endpoint-shallow-v-companion
make verify-s17-diagonal-wall-elbow
make s17-kite-note
rg -n "LaTeX Warning|Undefined control|Overfull|Underfull|multiply defined" \
  build/s17_four_center_kite_obstruction.log
~~~

The project is complete only when every cheap labelled four- and five-square
route in the closed endpoint families is terminalized, or when a rigorously
stronger stress/incidence reduction removes the surviving route boxes.
