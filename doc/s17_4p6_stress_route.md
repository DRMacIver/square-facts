# The \(s(17)>4.6\) stress-route programme

Status date: 16 July 2026

## Status at a glance

This note is the proof-facing home of the side-\(4.6\) stress route. The
current rigorous result is a **local** obstruction: a selected signed-row
path through nine unit squares cannot occur in the square of side \(23/5\)
when seven specified square frames lie in explicit angular tubes. It is not
yet a proof that every putative packing of seventeen squares contains such a
path, and therefore it does not yet prove \(s(17)>4.6\).

The authoritative replay package is:

- `scripts/s17_core_stress_tube.py`;
- `doc/certificates/s17-4p6-core-stress-tube.cert.json`;
- `tests/test_s17_core_stress_tube.py`.

The certificate has SHA-256
`fa61d7df8da15c437d0d93cbe05f6c64b3493b7fb92e3c38f82ce48f9f5f74a7`.
Normal replay uses exact rational arithmetic and exact Bernstein
coefficients, imports no optimizer, and hash-pins the older discovery
artifact from `continuity-work/`. Files under `continuity-work/` are
provenance and exploratory data, not the home or authoritative statement of
the current \(s(17)\) project.

The independent deformed-Green programme supplies the immediate concrete
lower bounds just above Green's endpoint. Its state is recorded in
`doc/s17_lower_bound_research_state.md`. The stress route is the
higher-risk attempt to bridge the much larger gap to \(4.6\).

## The proved nine-square theorem

Let \(L=23/5\), and let \(c_i\) be the centres of nine labelled unit squares
with labels

\[
 V=\{0,1,3,4,7,8,12,13,14\}.
\]

For a unit vector \(n\), write

\[
 h_i(n)=\frac{|u_i\mathbin\cdot n|+|v_i\mathbin\cdot n|}{2}
\]

for the support radius of square \(i\), where \((u_i,v_i)\) is one of its
oriented orthonormal frames. For a pair \(i,j\), axis \(n\), and sign
\(\sigma\in\{-1,1\}\), put

\[
 m_{ij}(n,\sigma)
 =\sigma(c_j-c_i)\mathbin\cdot n-h_i(n)-h_j(n).
\]

A nonnegative pair margin is the corresponding separating-axis inequality.
The analogous top, bottom, left, and right wall margins are the usual
containment inequalities.

The eight selected pair rows, in path order, are:

| pair | selected owner axis | sign | weight |
| --- | --- | ---: | ---: |
| \(0,1\) | \(v_0\) | \(-1\) | \(A\) |
| \(1,7\) | \(v_1\) | \(-1\) | \(A\) |
| \(7,8\) | \(v_8\) | \(-1\) | \(D\) |
| \(8,13\) | \(v_{13}\) | \(-1\) | \(D\) |
| \(13,14\) | \(u_{13}\) | \(+1\) | \(C\) |
| \(12,14\) | \(u_{12}\) | \(-1\) | \(C\) |
| \(4,12\) | \(u_{12}\) | \(-1\) | \(C\) |
| \(3,4\) | \(u_4\) | \(-1\) | \(B\) |

Thus the selected pair-row graph is the path

\[
 0-1-7-8-13-14-12-4-3.
\]

The five selected wall rows use the top margins of \(0,3\), the right margin
of \(4\), the left margin of \(7\), and the bottom margin of \(13\). Their
weights are respectively \(A,B,F,F,E\). These are containment inequalities;
nonnegativity does not assert wall contact.

Choose \(0\leq t\leq1\), with

\[
 \theta=2\arctan t.
\]

Modulo the quarter-turn symmetry of a square, the actual orientations of
\(0,1,7\) are within \(3/800\) of \(0\), the orientation of \(4\) is within
\(3/800\) of \(\pi/2\), and the orientations of \(8,12,13\) are within
\(3/800\) of the common angle \(\theta\). Squares \(3\) and \(14\) have
arbitrary orientations.

**Nine-square signed wall-route theorem.** No nine contained unit squares in
\([0,23/5]^2\) satisfy these thirteen nonnegative margins and seven angular
tube conditions.

This is substantially stronger than the original discovery statement. Six
of the fifteen original core labels have identically zero stress
coefficients and disappear. Two of the nine remaining squares need no
orientation control. No assumption is made that the centres are close to
the numerical near-miss centres. No pair contact equality, on or off the
path, is required.

## Exact stress calculation

Put

\[
 R(t)=(t+1)^2(t^2-t+3)=3+5t+2t^2+t^3+t^4.
\]

The six nonnegative rational weight functions are

\[
\begin{aligned}
 A&=\frac{(1-t^2)^2}{2R},&
 B&=\frac{2t^2}{R},&
 C&=\frac{t+t^3}{R},\\
 D&=\frac{1-t^4}{2R},&
 F&=\frac{t-t^3}{R},&
 E&=\frac{(1+t^2)^2}{2R}.
\end{aligned}
\]

In the committed certificate order the thirteen weights are

\[
 A,A,B,C,D,D,C,C,A,B,F,F,E.
\]

They sum to one and cancel every centre coordinate exactly. The remaining
weighted frozen margin is

\[
 q(t)=
 \frac{-7-14t+126t^2-196t^3+63t^4}
 {105+175t+70t^2+35t^3+35t^4},
\]

and exact Bernstein checks prove \(q(t)<-1/72\) on \(0\leq t\leq1\).

The robust proof budgets perturbations jointly. The equal-\(C\) rows on
\(4,12\) and \(12,14\) have the same actual axis \(u_{12}\), so their centre
terms telescope. The total centre-error weight is

\[
 W(t)=\frac{2(t^3+t+1)}{R(t)}.
\]

Only the two cross-class pair supports and the tilted bottom-wall support can
increase the weighted margin. Their total support-error weight is

\[
 S(t)=\frac{3+4t+2t^2+4t^3-t^4}{4R(t)}.
\]

For angular error \(\varepsilon\), the weighted actual margin is strictly
less than

\[
 q(t)+\sqrt2\,\varepsilon\bigl(LW(t)+S(t)\bigr).
\]

Replace \(\sqrt2\) by the larger rational \(99/70\) and set
\(\varepsilon=3/800\). The negative of this larger rational surrogate is

\[
 \frac{G(t)}{1{,}120{,}000R(t)},
\]

where

\[
 G(t)=164897+387412t-4034970t^2+6211412t^3-2014515t^4.
\]

Splitting \([0,1]\) into four equal intervals gives strictly positive exact
Bernstein coefficients. The smallest is \(4667/32\). Since \(R(t)\leq12\),
the weighted actual margin is strictly below

\[
 -\frac{4667}{430080000}<0.
\]

This contradicts nonnegativity of all thirteen selected margins.

The freedom of roles \(3\) and \(14\) is structural: they occur only as
nonowners at directions where their frozen support is the global minimum
\(1/2\), and square \(3\)'s wall row has the same one-sided property. By
contrast, the present fixed stress cannot simply free role \(7\). Replacing
its relevant support by the worst orientation changes its objective to

\[
 \frac{23t^4-61t^3+31t^2+t-2}{10R(t)},
\]

which is \(1/990>0\) at \(t=1/2\). This diagnoses the present stress; it is
not a theorem that every possible stress requires role-\(7\) control.

## A global route-overlap ellipse

There is also a rigorous global incidence statement, independent of the
nine-square certificate. Retain the established minimum-side physical
stress theory for

\[
 L_0\leq L\leq\frac{23}{5},
\]

normalized so that the horizontal and vertical opposite-wall flow totals
satisfy \(H+V=1\). Decompose both scalar flows into simple wall-to-wall
routes. For each positive physical contact \(e\), let \(x_e,y_e\) be its
aggregate horizontal and vertical route uses, let \(\lambda_e\) be its
contact multiplier, and put

\[
 \mathcal C=\sum_e(x_e+y_e),\qquad
 I=\sum_e\min(x_e,y_e),\qquad
 \mathcal M=\sum_e\lambda_e.
\]

Coordinate capacity gives

\[
 x_e\leq\lambda_e|(n_e)_x|,
 \qquad
 y_e\leq\lambda_e|(n_e)_y|,
\]

and hence \(\lambda_e\geq\sqrt{x_e^2+y_e^2}\). Applying the triangle
inequality to
\((\max(x_e,y_e),\min(x_e,y_e))\), then using the stress work budget, gives

\[
 \boxed{(\mathcal C-I)^2+I^2\leq\mathcal M^2\leq(L-1)^2.}
 \tag{1}
\]

Let \(S_k\) be the total route weight on routes with exactly \(k\) contact
edges. Every route has at least three contacts, so

\[
 \mathcal C\geq6-3S_3-2S_4-S_5,
\]

and in particular \(\mathcal C\geq4-S_3\). These lower bounds may replace
\(\mathcal C\) in (1). Indeed,

\[
 I\leq\frac{\mathcal C}{2}
 \leq\frac{\sqrt2\,\mathcal M}{2}
 \leq\frac{9\sqrt2}{5}<3,
\]

whereas the route-length lower bounds are at least \(3\), so the relevant
squared term is increasing. Consequently

\[
 \boxed{(4-S_3-I)^2+I^2\leq(L-1)^2.}
 \tag{2}
\]

At \(L\leq23/5\), (2) implies

\[
 \boxed{\max(S_3,I)\geq
 \frac{40-2\sqrt{305}}{25}
 =0.202860064274161548\ldots .}
 \tag{3}
\]

If \(S_3=0\), the stronger conclusion is

\[
 \boxed{I\geq2-\frac{\sqrt{62}}5
 =0.425198425197637796\ldots .}
 \tag{4}
\]

Two useful coarser-class versions are

\[
 \boxed{\max(S_3+S_4,I)\geq
 \frac{75-\sqrt{2615}}{50}
 =0.477258585956352308\ldots ,}
 \tag{5}
\]

and

\[
 \boxed{\max(S_3+S_4+S_5,I)\geq
 \frac{120-48\sqrt2}{85}
 =0.613149988306958090\ldots .}
 \tag{6}
\]

Thus either a positive amount of stress uses short opposite-wall routes, or
there is substantial shared use by the horizontal and vertical flow
families. If \(I>0\), some physical contact lies on both a left--right route
and a bottom--top route, whose union touches all four walls. This is genuine
horizontal/vertical incidence that scalar route-length bounds discard.

The ellipse still does **not** force the certified chart. It does not control
the lengths of both routes through the shared edge, nine distinct squares,
the owner-axis sign word, the five selected wall rows, or the seven angular
tubes. Moreover, these KKT routes use tight physical contacts, whereas the
nine-square theorem consumes selected nonnegative separating rows without
assuming contact equality. A bridge between the two structures is still
missing.

This limitation is sharp at the aggregate level. An exact five-vertex
capacity model takes the same four-edge path as both flows, with

\[
 H=\frac{1+\sqrt{62}/10}{2},\qquad
 V=\frac{1-\sqrt{62}/10}{2},
\]

and on every edge sets \(x_e=H\), \(y_e=V\), and \(\lambda_e=9/10\). It has
\(\mathcal C=4\), \(S_4=1\),
\(I=2-\sqrt{62}/5\), and \(\mathcal M=18/5\), attaining equality in (1)
and (4). It is not claimed to satisfy all geometric support-work and torque
conditions. It proves that the ellipse alone cannot imply a nine-role chart.

## The missing finite globalization lemma

A finite route-or-capacity formulation currently looks most promising.
Partition the centre square into the \(8\times8\) half-open cells

\[
 C_{ab}=
 [23a/40,23(a+1)/40)\times[23b/40,23(b+1)/40).
\]

Each cell has capacity one: its squared diameter is \(529/800<1\), whereas
centres of interior-disjoint unit squares are at distance at least one
because their open inscribed radius-\(1/2\) discs are disjoint. Refine these
cells by rational half-angle intervals \(z=\tan(\alpha/2)\). Pair
compatibility, wall containment, and route margins then become rational
interval questions.

One sufficient finite lemma is:

> Every capacity-feasible selection of seventeen centre-orientation cells
> that survives the weighted necessary-point inequality contains an ordered
> nine-cell tuple whose seven controlled roles satisfy the common uniform
> \(3/800\) angular tubes and whose eight selected separating rows have the
> required signs.

Such a lemma would finish the proof: map a putative packing injectively to
its seventeen cells, choose its actual separating-axis colours, extract the
nine-row path, and apply the theorem above. A later implementation may use a
separately proved anisotropic weighted-error predicate, which is sharper than
the uniform tube.

Boundary equalities in the weighted-point model must use strict-interior
coverage or an exact tie rule; closed numerical membership is not a
proof-safe substitute. The existing weighted candidate measure has total
mass \(16.9918805946\ldots\), and the current adaptive model has 611 cells,
2,247 family cuts, and 281 sampled joint cuts. A sampled role-capacity
relaxation crosses the required weighted threshold near outside floor
\(1.267\), but no interval-certified continuum cover currently justifies
that floor. These figures locate promising route hyperedges; they are not
theorem inputs.

## Promising next steps

1. Retarget the 611-cell survivor model to search directly for nine-route
   hyperedges. The original fifteen-core membership predicate is
   unnecessarily restrictive.
2. Add the route-overlap ellipse and its \(S_3\), \(S_3+S_4\), and
   \(S_{\leq5}\) branches to retain horizontal/vertical incidence rather than
   only scalar route length.
3. Replace sampled pair compatibility and weighted coverage by outward
   interval bounds on centre-orientation cells. Split only cells occurring in
   a surviving capacity assignment.
4. Add a certified route hyperedge whenever one common tilt interval and the
   eight required separating rows satisfy the stress budget.
5. Run exact SAT or MILP only on this finite certified abstraction. If it
   survives, extract the small residual patterns as targets for new stress
   charts or geometric capacity lemmas.
6. Keep the deformed-Green increment ladder separate. It is the efficient
   source of immediate concrete improvements; this route programme is the
   higher-risk path to a large jump.

## Established dead ends and cautions

- Orientation-free unavoidable-set and centre-only relaxations are far too
  weak in this regime. Existing unavoidable-point computations plateau near
  side \(4.37\), and the current stress explicitly diagnoses why one
  orientation role cannot simply be discarded.
- The weighted necessary-point measure alone is not yet a proof. Its sampled
  cell and completion cuts lack a certified continuum-cover step.
- The dominance of one numerical near-miss basin is useful for discovering
  stresses but is not a global reduction.
- Independent wall-band and corner-capacity inequalities do not combine into
  the required global count; explicit configurations meet the separate caps.
- Scalar route length, total obliquity, and orientation entropy admit abstract
  assignments that evade contradiction. Signed geometry and actual
  horizontal/vertical incidence are essential.

The current mathematical bottleneck is precise: certify a finite
route-or-capacity extraction, or exhibit a surviving finite pattern that
identifies the next genuinely different local theorem.
