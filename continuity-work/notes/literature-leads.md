# Literature Leads

Search date: 2026-06-06.

This note records targeted literature leads for the continuity project.  The
goal is not a general bibliography.  The useful question is whether outside
work supplies language, theorems, or algorithms that can replace contact-graph
case analysis with stress or rigidity structure.

For the focused follow-up search on 2026-06-07, see
`web-search-2026-06-07.md`.  Its main conclusion is that no direct continuity
theorem turned up; the useful citations instead support the existing split
between semialgebraic branch control and stress/jamming-style local
obstruction.

For the second focused pass on exact square-packing methods, piercing,
unavoidable sets, and validated computation, see
`web-search-2026-06-07-exact-packing.md`.  Its main conclusion is the same:
these sources are useful guardrails and citation leads, but they do not replace
the local squeeze/stress proof.

For the third focused pass on the user's fixed-contact-graph polynomial-root
question for rectangles, see
`web-search-2026-06-07-contact-polynomial-rectangles.md`.  Its conclusion is
that a full active chart gives a semialgebraic, piecewise algebraic branch
picture, but a bare contact graph is too coarse and the resulting algebraic
bookkeeping does not prove continuity.

For a later continuity-focused follow-up, see
`web-search-2026-06-07-continuity-followup.md`.  Its conclusion is that no
direct theorem surfaced; the strongest outside support is min-type Morse theory
for hard particles, which validates the stress-certificate viewpoint but does
not replace the geometric elimination of the remaining stress normal forms.

For the focused tame set-valued continuity and selection pass, see
`web-search-2026-06-07-tame-selection.md`.  Its conclusion is that generic
continuity, Hardt-style triviality, metric regularity, and definable-choice
results do not provide the missing left squeeze.  Their openness or
lower-continuity hypotheses are exactly the local squeezing assertion still
to be proved geometrically.

For a focused pass on semialgebraic tangency varieties, local minimizers, and
critical-value finiteness, see
`web-search-2026-06-07-tangency-critical-values.md`.  Its conclusion is that
tangency theory may compress finite-order local-minimum bookkeeping, but it
does not replace the square-specific elimination of stress normal forms.

For the later broader reconnaissance pass, see
`web-search-2026-06-07-related-literature-recon.md`.  Its most useful new
lead is Ellsworth's analytic-minimization account of polynomial-root
reconstruction for fixed square-packing charts.  The pass otherwise reinforces
the min-type/stress strategy and gives no direct continuity theorem.

## Summary

No direct result on continuity of the center-rectangle thresholds was found.
The best leads are adjacent:

1. exact square-packing papers support the algebraic-branch viewpoint, but
   mostly after a contact or active type has already been fixed;
2. tensegrity and rigidity theory has the right vocabulary for self-stress,
   infinitesimal rigidity, prestress stability, and second-order obstruction;
3. jamming algorithms translate local unjamming into linear programming over
   contact constraints, which is close to the finite-order squeeze tests;
4. semialgebraic optimization supplies standard compactness, stratification,
   and multiplier language, but probably not a geometric contradiction by
   itself;
5. tame set-valued continuity and selection theorems give generic continuity
   and definable branch control, but their hypotheses do not move a wall
   packing into smaller width;
6. continuity results for parallel or infinite rectangle packing are close
   enough to cite as boundary markers, but their hypotheses do not cover
   rotated unit-square center thresholds;
7. interval/validated-computation packing papers are useful only if we later
   want exact certificates for small survivor motifs.

The most promising follow-up is to recast the current horizontal/tilted stress
trichotomy as a tensegrity-style prestress or second-order rigidity statement.

## Tenth Pass: Hard-Particle Configuration Spaces and Min-Type Morse Theory

Search date: 2026-06-06.

This pass looked for topology-of-configuration-space work where the parameter
is particle size or container size.  The useful discovery is not a continuity
theorem for `T_k`, but a close conceptual analogue of the stress certificates
already appearing in the local squeezing proof.

### Useful confirmations

1. Baryshnikov--Bubenik--Kahle develop a min-type Morse theory for hard
   spheres in a bounded region.  Their tautological function is the minimum of
   boundary and pairwise clearance functions, and the sublevel/superlevel
   changes are governed by mechanically balanced configurations.  This is very
   close to our branch-wall picture: a critical width should be detected by a
   finite family of active clearance functions and a nonnegative balancing
   stress.

2. The same paper is useful as a warning about the correct level of
   abstraction.  The critical object is not a contact graph by itself, but a
   balanced active set for a nonsmooth min function.  That matches the current
   decision to classify stresses, exposed loads, and selected axes rather than
   drawings.

3. Alpert--Bauer--Kahle--MacPherson--Spendlove study ordered configuration
   spaces of hard squares in a `p x q` rectangle and replace the continuous
   space by a homotopy-equivalent cubical cell complex.  Their squares are
   axis-parallel and contained in the rectangle, so the model is not our
   rotated-square center-threshold problem.  Still, it is a strong signal that
   hard-square configuration spaces can have useful finite cell models when
   the geometry has enough axis structure.

4. Alpert--Kahle--MacPherson's disk-in-strip work and later related topology
   papers organize hard-particle behavior into parameter regimes.  This is
   probably not directly reusable for the proof, but it gives language for why
   `T_k` discontinuities would be branch-wall events in a tame family rather
   than isolated numerical accidents.

5. Ericok--Ganesan--Mason use a Morse-theoretic search for critical hard-sphere
   configurations and observe many critical configurations near phase-change
   behavior.  This reinforces the computational warning: searching critical
   configurations can become large quickly.  If computation enters this
   continuity project, it should search stress motifs or balanced cores, not
   raw configurations.

### Consequence for the continuity project

There is a promising expository and proof-organization move:

- Define a local "tautological clearance" function for a fixed active
  side-axis chart, with the span objective included as one distinguished
  clearance.  A one-sided jump wall should correspond to a min-type critical
  point relative to decreasing width.  The existing Fritz John/KKT
  certificates are exactly the mechanical-balance condition for that
  nonsmooth critical point.

This probably does not prove continuity by itself.  Min-type Morse theory
explains why balanced stresses mark topology or feasibility changes; our
problem is to prove that the balanced stresses compatible with slack height
are fake obstructions, or else fall into the finite tilted/horizontal motifs
now being eliminated.  The best immediate use is therefore vocabulary and
normal-form discipline, not a black-box theorem.

### Sources checked

- Yuliy Baryshnikov, Peter Bubenik, and Matthew Kahle, "Min-type Morse theory
  for configuration spaces of hard spheres", arXiv:1108.3061.
  <https://arxiv.org/abs/1108.3061>
- Hannah Alpert, Ulrich Bauer, Matthew Kahle, Robert MacPherson, and Kelly
  Spendlove, "Homology of configuration spaces of hard squares in a
  rectangle", arXiv:2010.14480.
  <https://arxiv.org/abs/2010.14480>
- Hannah Alpert, Matthew Kahle, and Robert MacPherson, "Configuration spaces
  of disks in an infinite strip", arXiv:1908.04241.
  <https://arxiv.org/abs/1908.04241>
- O. B. Ericok, K. Ganesan, and J. K. Mason, "Configuration spaces of hard
  spheres", arXiv:2106.10315.
  <https://arxiv.org/abs/2106.10315>

## Ninth Pass: Polynomial Branches and Parametric Continuity

Search date: 2026-06-06.

This pass followed up the specific "polynomial root for a fixed contact
pattern" question, with an eye toward rectangles of fixed width.  The search
did not find a published theorem in exactly our language: fixed-width,
rotatable unit-square center packings in rectangles, with a specified active
contact chart.  It did find enough adjacent material to make the local
statement safe as a semialgebraic branch lemma, while also confirming that this
is not by itself a continuity proof.

### Useful confirmations

1. Altunkaynak explicitly phrases rectangle packing as an algebraic problem:
   converting geometric packing constraints into polynomial equations.  This
   is aimed at rectangle-packing/perfect-packing problems rather than our
   rotated congruent-square threshold functions, but it supports the general
   modeling principle: once the active incidence data and orientation charts
   are fixed, all constraints are algebraic.

2. The current Ellsworth/Friedman square-in-square catalogue is the best
   concrete evidence for the phenomenon the question pointed at.  It records
   polynomial-root side lengths whenever known, including \(s(11)\) as a
   degree-8 root, \(s(17)\) as a degree-18 root, and newer examples with much
   higher degree.  This is evidence for "fixed active type gives an algebraic
   branch", not for "bare contact graph is sufficient".

3. The catalogue's rigidity page is also conceptually useful: it distinguishes
   rigid, semi-rigid, alternative, and continuously reachable rearrangements.
   That distinction matches our concern that a contact graph can support a
   positive-dimensional packing space, so an optimum can occur at an endpoint
   or singular point rather than being determined by contact equations alone.

4. Semialgebraic optimization and set-valued map literature gives the right
   language for what our fixed-chart lemma should say: projected feasible sets
   are semialgebraic, value functions are tame/piecewise analytic after
   stratification, regular isolated optima satisfy KKT and polynomial
   elimination relations, and nongeneric branch walls are where continuity has
   to be proved geometrically.  Berge-style maximum theorems are useful
   background, but their lower-hemicontinuity hypothesis on feasible
   correspondences is essentially the missing squeeze statement in our
   problem.

5. Liu's "continuity properties for infinite rectangle packing" and Martin's
   compactness theorems are nearby but not directly applicable.  They concern
   parallel or infinite packing limits.  They are useful boundary markers for
   compactness arguments, not substitutes for left-continuity of
   \(\mathcal T_k\).

### Consequence for the continuity project

There is probably a clean theorem worth stating in the working text:

- Fix \(k\), a finite side-axis/boundary active chart, and a width \(a\).
  The set of feasible heights \(b\) for that chart is semialgebraic in
  \((a,b)\).  At an isolated regular local optimum, \(a\) and \(b\) satisfy a
  nonzero polynomial relation over \(\mathbb Q\), after any algebraic constants
  introduced by the chosen chart are eliminated.  Equivalently, for fixed
  algebraic \(a\), the isolated branch height is algebraic; for symbolic
  \(a\), it is algebraic over \(\mathbb Q(a)\).

This theorem should be treated as bookkeeping.  It can explain finite
piecewise-algebraic behavior away from singularities and branch changes, but a
finite semialgebraic lower envelope can still have one-sided jumps.  The actual
continuity proof still has to rule out inactive branch walls by producing a
left squeeze or an impossible stress certificate.

### Sources checked

- Baris Altunkaynak, "An Algebraic Approach to Rectangle Packing Problems",
  arXiv:math/0403194.
  <https://arxiv.org/abs/math/0403194>
- David Ellsworth, "Squares in Squares", based on Erich Friedman's catalogue.
  <https://kingbird.myphotos.cc/packing/squares_in_squares.html>
- David Ellsworth, "Squares in Squares: Rigid packings".
  <https://kingbird.myphotos.cc/packing/squares_in_squares__rigid.html>
- David Ellsworth, "Analytic Minimization of Underdetermined Nonlinear
  Systems".
  <https://kingbird.myphotos.cc/packing/squares_in_squares__analytic_minimization.html>
- Hiroshi Nagamochi, "Packing Unit Squares in a Rectangle", Electronic Journal
  of Combinatorics 12(1), R37 (2005).
  <https://www.combinatorics.org/ojs/index.php/eljc/article/view/v12i1r37>
- Walter Stromquist, "Packing 10 or 11 Unit Squares in a Square", Electronic
  Journal of Combinatorics 10(1), R8 (2003).
  <https://www.combinatorics.org/ojs/index.php/eljc/article/view/v10i1r8>
- Zhiheng Liu, "On Continuity Properties for Infinite Rectangle Packing",
  arXiv:1705.02443.
  <https://arxiv.org/abs/1705.02443>
- Greg Martin, "Compactness Theorems for Geometric Packings", Journal of
  Combinatorial Theory, Series A 97(2), 225--238 (2002).
  <https://arxiv.org/abs/math/0005054>
- Jae Hyoung Lee and Tien-Son Pham, "Openness, Holder metric regularity and
  Holder continuity properties of semialgebraic set-valued maps",
  arXiv:2004.02188.
  <https://arxiv.org/abs/2004.02188>
- Eugene A. Feinberg, Pavlo O. Kasyanov, and David N. Kraemer, "Continuity of
  Parametric Optima for Possibly Discontinuous Functions and Noncompact
  Decision Sets", arXiv:2109.06299.
  <https://arxiv.org/abs/2109.06299>
- Gue Myung Lee and Tien-Son Pham, "Stability and Genericity for
  Semi-Algebraic Compact Programs".
  <https://optimization-online.org/wp-content/uploads/2015/06/4958.pdf>

## Eighth Pass: Rectangle Literature and Rigidity/Jamming Cross-Checks

Search date: 2026-06-06.

This pass looked for material that might either replace the current
horizontal-stress proof search or justify a smaller finite reduction.  It did
not find a direct continuity theorem for the functions `T_k(a)`, nor a theorem
that a bare contact graph determines a polynomial branch in the rotated
unit-square-in-rectangle setting.

### Useful confirmations

1. The exact square-in-square catalogues strongly support the algebraic-branch
   picture after enough active data is fixed.  Ellsworth's current catalogue
   records many known side lengths as polynomial roots, including the
   17-square packing as a degree-18 root and several newer high-degree
   examples.  This is good evidence for the active-type statement, but still
   not a continuity theorem.

2. Nagamochi's rectangle theorem is directly adjacent to `N_max(a,b)`: it gives
   a global upper count for unit squares in rectangles just below prescribed
   dimensions.  Its proof style is a score/global-obstruction argument, not a
   local branch-wall argument, so it is useful context rather than an obvious
   tool for left-continuity.

3. Hougardy's proof for Moser's square-packing problem is a warning sign for
   brute-force case splitting.  It reduces an axis-parallel variable-square
   packing theorem to finitely many checked rectangle-packing cases, but the
   paper explicitly describes millions of cases and substantial engineering
   even for a very different problem.  This reinforces the decision not to
   solve continuity by contact-atlas enumeration.

4. Neuwohner's finite reduction for Moser's problem is another useful boundary
   marker: finite reductions are possible in some axis-parallel square-packing
   problems, but the mechanism depends on variable side lengths and area
   tails.  It does not obviously transfer to fixed unit squares with rotations
   and a width parameter.

5. Connelly--Whiteley and Connelly--Gortler--Theran remain the best conceptual
   leads.  Their framework treats fixed-contact packing spaces, self-stress,
   infinitesimal rigidity, prestress stability, and second-order obstruction as
   the central objects.  That vocabulary matches our current stress
   certificates much better than a contact graph catalogue does.

6. Donev--Torquato--Stillinger--Connelly's jamming algorithm is also close in
   spirit: unjamming is tested by a linear program over contact constraints,
   and a failed primal motion has a dual stress interpretation.  This suggests
   a concrete rewrite target for our local squeezing certificates: present
   them as a finite-dimensional primal/dual motion-stress pair.

7. Semialgebraic optimization literature supports only a generic statement:
   typical active-type optima have finitely many critical points, active
   manifolds, strict complementarity, and second-order behavior.  The
   continuity problem is precisely about nongeneric branch walls, so this
   literature can organize the reduction but cannot by itself rule out jumps.

8. Recent hardness work for packing unit squares into simple polygons is not
   about rectangles, but it is a useful caution: even very constrained packing
   questions can encode large combinatorial complexity.  This is another
   reason to keep the proof structural and stress-based.

### Consequence for the continuity project

The literature points toward the following division:

- State a compact fixed-active-type semialgebraic lemma, including the
  polynomial-branch corollary for isolated regular optima, but do not lean on
  it for the geometric contradiction.
- Recast the current KKT/span-stress material as a tensegrity/jamming-style
  primal-dual certificate.  The target formulation should say: either there is
  a left-squeezing motion, or a balanced self-stress blocks all such first-order
  motions and must fall into the horizontal/tilted normal forms.
- Treat finite case reduction as a fallback for tiny survivor motifs only.
  Hougardy-style generation plus a small verifier could be useful for checking
  a bounded residual pattern, but it should not become the main proof strategy.

### Sources checked

- David Ellsworth, "Squares in Squares", based on Erich Friedman's catalogue.
  Current page records known side lengths, polynomial-root data, rigidity flags,
  and SVG source data for many packings.
  <https://kingbird.myphotos.cc/packing/squares_in_squares.html>
- Hiroshi Nagamochi, "Packing Unit Squares in a Rectangle", Electronic Journal
  of Combinatorics 12(1), R37 (2005).
  <https://www.combinatorics.org/ojs/index.php/eljc/article/view/v12i1r37>
- Stefan Hougardy, "On Packing Squares into a Rectangle", Computational
  Geometry 44 (2011), 456--463.
  <https://www.or.uni-bonn.de/~hougardy/paper/SquarePacking.pdf>
- Meike Neuwohner, "Reducing Moser's Square Packing Problem to a Bounded Number
  of Squares", arXiv:2103.06597.
  <https://arxiv.org/abs/2103.06597>
- Robert Connelly and Walter Whiteley, "The Stability of Tensegrity
  Frameworks", International Journal of Space Structures 7(2), 1992.
  <https://journals.sagepub.com/doi/10.1177/026635119200700208>
- Robert Connelly, Steven J. Gortler, and Louis Theran, "Rigidity for sticky
  disks", arXiv:1809.02006.
  <https://arxiv.org/abs/1809.02006>
- Aleksandar Donev, Salvatore Torquato, Frank H. Stillinger, and Robert
  Connelly, "A Linear Programming Algorithm to Test for Jamming in Hard-Sphere
  Packings", arXiv:cond-mat/0208502.
  <https://arxiv.org/abs/cond-mat/0208502>
- D. Drusvyatskiy, A. D. Ioffe, and A. S. Lewis, "Generic Minimizing Behavior in
  Semialgebraic Optimization", SIAM Journal on Optimization 26(1), 2016.
  <https://epubs.siam.org/doi/10.1137/15M1020770>
- Mikkel Abrahamsen and Jack Stade, "Hardness of Packing, Covering and
  Partitioning Simple Polygons with Unit Squares", FOCS 2024.
  <https://ieee-focs.org/FOCS-2024-Papers/pdfs/FOCS2024-1oojWxXs5YAKfs3z3lBRMF/167400b355/167400b355.pdf>

## Seventh Pass: Fixed Contact Graphs, Algebraic Branches, and Rigidity

Search date: 2026-06-06.

This pass followed up the question of whether the square-in-square
"polynomial root from a contact pattern" phenomenon has a rectangle analogue.
The answer still appears to be yes in the active-type sense, but not in a way
that by itself proves continuity.

### Main takeaways

1. For a fixed finite active type and a fixed width `a`, the minimum height is
   governed by a semialgebraic feasibility problem.  Therefore isolated regular
   branch optima satisfy some polynomial relation `P(a,b)=0`.  If `a` is
   algebraic, the corresponding isolated branch height is algebraic.  For
   transcendental `a`, the honest statement is algebraicity over `Q(a)`.

2. A bare contact graph is not quite enough data.  For rotated squares one must
   also record which side-axis/contact chart realizes each contact, which
   boundary supports are active, orientation/sign choices, and which
   inequalities are being treated as active at the branch wall.

3. The square-packing literature gives strong evidence for exact algebraic
   branch behavior after patterns are fixed, but it does not provide a
   continuity theorem for threshold functions.  Friedman and the modern
   Ellsworth catalogue record many exact values or polynomial-root side
   lengths, while Kearney--Shiu, Stromquist, Nagamochi, and Bentz give useful
   lower-bound methods for specific square-in-square cases.

4. The more promising structural import is still rigidity language rather than
   contact enumeration.  Connelly--Gortler--Theran's "sticky disk" work is not
   about squares, but its setup is very close in spirit: fix a contact graph,
   study the local space of packings, and use stress/rigidity structure to
   understand allowed motions.  This supports treating our span-stress
   certificates as the central object, rather than treating the contact graph
   atlas as the central object.

### Consequence for the continuity project

The literature supports the following division of labor.

- Use real algebraic geometry only for finiteness, branch stratification, and
  the claim that an isolated active-type optimum lies on an algebraic branch.
- Do not expect the algebraic-branch theorem to rule out jumps: a finite
  semialgebraic lower envelope can still fail left-continuity.
- Keep the proof focused on the geometric missing step: an inactive width
  minimizer at a branch wall must admit a left squeeze, or else its KKT/stress
  certificate must fall into one of the horizontal or tilted obstruction
  families already isolated in the notes.

### Sources checked

- David Ellsworth, "Squares in Squares", based on Erich Friedman's original
  catalogue.  This explicitly marks known degree-at-least-three polynomial
  roots for square-in-square side lengths and gives SVG source data for
  individual packings.
  <https://kingbird.myphotos.cc/packing/squares_in_squares.html>
- Erich Friedman, "Packing Unit Squares in Squares: A Survey and New Results",
  Electronic Journal of Combinatorics DS7.  This is still the best compact
  entry point for exact square-in-square results, diagonal-strip motifs, and
  lower-bound methods.
  <https://www.combinatorics.org/files/Surveys/ds7/ds7v5-2009/ds7-2009.html>
- Michael J. Kearney and Peter Shiu, "Efficient Packing of Unit Squares in a
  Square", Electronic Journal of Combinatorics 9(1), R14 (2002).  Useful for
  the duality/lower-bound viewpoint around `s(6)=s(7)=3`.
  <https://www.combinatorics.org/ojs/index.php/eljc/article/view/v9i1r14>
- Walter Stromquist, "Packing 10 or 11 Unit Squares in a Square", Electronic
  Journal of Combinatorics 10(1), R8 (2003).  Useful because it isolates the
  first case where non-45-degree behavior is forced under a natural restricted
  comparison.
  <https://www.combinatorics.org/ojs/index.php/eljc/article/view/v10i1r8>
- Hiroshi Nagamochi, "Packing Unit Squares in a Rectangle", Electronic Journal
  of Combinatorics 12(1), R37 (2005).  Global rectangle obstruction, not a
  local continuity theorem, but directly adjacent to our `N_max(a,b)` setting.
  <https://www.combinatorics.org/ojs/index.php/eljc/article/view/v12i1r37>
- Wolfram Bentz, "Optimal Packings of 13 and 46 Unit Squares in a Square",
  Electronic Journal of Combinatorics 17(1), R126 (2010).  Useful for
  unavoidable-set and restricted-movement lemmas rather than for continuity.
  <https://www.combinatorics.org/ojs/index.php/eljc/article/download/v17i1r126/pdf/>
- Baris Altunkaynak, "An Algebraic Approach to Rectangle Packing Problems",
  arXiv:math/0403194.  Direct precedent for translating packing geometry into
  polynomial equations.
  <https://arxiv.org/abs/math/0403194>
- Adam L. Buchsbaum, Emden R. Gansner, Cecilia M. Procopiuc, and Suresh
  Venkatasubramanian, "Rectangular Layouts and Contact Graphs",
  arXiv:cs/0611107.  Cautionary adjacent result: fixed contact graph area
  optimization for isothetic rectangle layouts is already NP-hard.
  <https://arxiv.org/abs/cs/0611107>
- Saugata Basu, "Algorithms in Real Algebraic Geometry: A Survey",
  arXiv:1409.1534.  Citation path for quantifier elimination, semialgebraic
  projection, and stratification.
  <https://arxiv.org/abs/1409.1534>
- Zhiheng Liu, "On Continuity Properties for Infinite Rectangle Packing",
  arXiv:1705.02443.  Parallel-rectangle continuity result; useful mainly as a
  boundary marker because our rotated-square center-threshold setting lacks
  its structure.
  <https://arxiv.org/abs/1705.02443>
- Robert Connelly, Steven J. Gortler, and Louis Theran, "Rigidity for sticky
  disks", arXiv:1809.02006 / Proc. R. Soc. A (2019).  Useful language for
  fixed-contact spaces, stresses, and jamming; not directly applicable to
  rotated squares.
  <https://arxiv.org/abs/1809.02006>

## Sixth Pass: Targeted Web Search After Algebraic Branch Question

Search date: 2026-06-06.

This pass checked whether the algebraic-branch discussion had missed a known
rectangle-parametric theorem, and whether the classical square-packing
catalogues contain stronger fixed-contact statements than the current notes
use.

### What changed

No direct theorem for the continuity of `\mathcal T_k` was found.  The new
useful lead is Liu's short note on continuity properties for infinite
rectangle packing.  It studies parallel rectangle packing, so it does not
apply to our oriented unit squares or center-rectangle thresholds.  Still, it
is worth citing as nearby literature with "continuity" in the title, because
it marks a real boundary: the known continuity statements appear to require
parallel rectangle structure that our problem deliberately lacks.

The search also reinforced the active-type correction to the fixed-contact
algebraicity claim.  Ellsworth's square-in-square catalogue records many exact
side lengths as radicals or polynomial roots, including modern alternative
packings and rearrangement classes.  This is evidence that rigid optimized
patterns often live on algebraic branches, but it is not a theorem about a
bare contact graph.  Friedman's survey likewise treats exact square-in-square
values and pattern-driven lower/upper bounds, while Nagamochi's rectangle
paper gives global counting obstructions for unit squares in rectangles rather
than local branch continuity.

### Updated answer to the user's question

For our rectangle setting, the clean statement remains:

> Fix a finite active type, including side-axis charts, boundary supports,
> active non-overlap witnesses, and orientation/sign choices.  Then the set of
> realizable `(a,b)` is semialgebraic.  Hence, after stratifying, each regular
> one-dimensional minimum-height branch satisfies a polynomial relation
> `P(a,b)=0`.

For an algebraic width `a`, an isolated branch height is algebraic.  For a
transcendental width, the right statement is algebraicity over `Q(a)`, not
algebraicity over `Q`.  A contact graph alone is too coarse because it hides
the finite choices where branch switching happens.

### Continuity implication

This web pass makes contact-graph enumeration look even less promising.  The
external literature supports a finite semialgebraic/algebraic branch picture,
but does not supply the missing left-squeezing theorem.  A jump would still
have to occur at a finite branch wall carrying an inactive minimizer, so the
current stress-normal-form program remains the live route:

- use semialgebraicity only to reduce to branch walls and algebraic witnesses;
- use the KKT/span-stress certificate to avoid enumerating active types;
- finish by ruling out the horizontal and tilted support-sign-regular stress
  obstructions.

Sources checked in this pass:

- Zhiheng Liu, "On Continuity Properties for Infinite Rectangle Packing",
  arXiv:1705.02443.
  <https://arxiv.org/abs/1705.02443>
- David Ellsworth, "Squares in Squares: Older / Alternative Packings".
  <https://kingbird.myphotos.cc/packing/squares_in_squares__compared.html>
- Erich Friedman, "Packing Unit Squares in Squares: A Survey and New
  Results", Electronic Journal of Combinatorics DS7.
  <https://www.combinatorics.org/ojs/index.php/eljc/article/view/DS7>
- Hiroshi Nagamochi, "Packing Unit Squares in a Rectangle", Electronic Journal
  of Combinatorics 12(1), R37 (2005).
  <https://www.combinatorics.org/ojs/index.php/eljc/article/view/v12i1r37>
- Baris Altunkaynak, "An Algebraic Approach to Rectangle Packing Problems".
  <https://arxiv.org/abs/math/0403194>
- Tarski-Seidenberg reference page used only for the projection reminder.
  <https://planetmath.org/tarskiseidenbergtheorem>

## Fifth Pass: Algebraic Branches for Rectangles

Search date: 2026-06-06.

This pass was prompted by the question:

> If a contact graph is fixed, and the rectangle width `a` is fixed, is the
> minimum height for packings with that graph a root of a polynomial?

### Short answer

Yes after the usual correction: the fixed object should be a finite
**active type**, not just an abstract contact graph.  The active type records
which side-axis chart is used for each square-square or square-boundary
contact, which non-overlap/support inequalities are active, and the relevant
orientation/sign choices.  Once that data is fixed, the realization problem is
a finite semialgebraic feasibility problem in the centers, rotation variables,
and height.

For a fixed active type `A`, introduce variables

- center coordinates `(x_i,y_i)`;
- rotation coordinates `(c_i,s_i)` with `c_i^2+s_i^2=1`;
- the enclosing height `b`;
- any auxiliary variables needed to encode chosen feature/contact witnesses.

Contacts and supports become polynomial equalities; non-overlap, containment,
and chart-validity conditions become polynomial inequalities.  Therefore the
set of `(a,b)` for which `A` is realizable is semialgebraic by
Tarski-Seidenberg projection.  Consequently, after stratifying:

- each branchwise minimum-height function is semialgebraic;
- on one-dimensional regular strata it is algebraic/Nash, so it satisfies
  some nonzero relation `P(a,b)=0`;
- for algebraic fixed width `a`, any isolated optimal branch height `b` is
  algebraic;
- for transcendental `a`, the honest statement is algebraicity over `Q(a)`,
  equivalently a polynomial relation `P(a,b)=0`, not necessarily a polynomial
  in `b` over `Q` alone.

The contact graph by itself is too coarse.  It may hide several different
side choices, boundary supports, tangency features, and inequality-sign
patterns.  Those hidden finite choices are exactly the branch switches that
matter for continuity.

### What the search found

The closest rectangle-packing literature does not seem to state this exact
claim for rotated unit squares in a center-constrained rectangle, but it
strongly supports the algebraic/semialgebraic framing.

- Altunkaynak explicitly describes converting rectangle-packing geometry into
  polynomial equations.  This is not our exact model, but it is a useful
  precedent for the algebraization step.
  Source: Baris Altunkaynak, "An Algebraic Approach to Rectangle Packing
  Problems".
  <https://arxiv.org/abs/math/0403194>
- Lipovetsky--Lipovetsky's dissection model for optimal rectangle packing
  expresses packing width and height by max-plus/semi-ring polynomials attached
  to finite dissection data.  This is for axis-aligned rectangle embeddings,
  not rotated unit-square center packings, but it is another example where
  finite combinatorial packing data gives algebraic height/width formulae.
  Source: Alexander Lipovetsky and Evgeny Lipovetsky, "A dissection method for
  the optimal rectangle packing problem. Part I".
  <https://www.researchgate.net/publication/381045230_A_dissection_method_for_the_optimal_rectangle_packing_problem_Part_I_Basic_definitions_and_properties>
- Buchsbaum--Gansner--Procopiuc--Venkatasubramanian show that optimizing area
  for isothetic rectangular layouts with a prescribed contact graph is already
  NP-hard.  This is a caution, not a contradiction: finite-branch algebraicity
  can hold even when the family of branches is computationally unpleasant.
  Source: "Rectangular Layouts and Contact Graphs".
  <https://arxiv.org/abs/cs/0611107>
- Friedman's square-in-square survey is still the cleanest context for exact
  unit-square packing values and contact-pattern-driven examples.  It records
  exact small cases and warns that circle-packing computational methods do not
  directly generalize to squares.
  Source: Erich Friedman, "Packing Unit Squares in Squares: A Survey and New
  Results".
  <https://www.combinatorics.org/files/Surveys/ds7/ds7v1-1998.pdf>
- Basu's survey is a good citation path for the underlying real-algebraic
  facts: effective quantifier elimination, semialgebraic projection, and
  stratification.
  Source: Saugata Basu, "Algorithms in Real Algebraic Geometry: A Survey".
  <https://arxiv.org/abs/1409.1534>

### Continuity implication

This is useful, but it does not prove continuity.  It rules out wild behavior:
for fixed `k`, any threshold graph over a bounded parameter window is governed
by finitely many semialgebraic branches after refining to active types.  A jump
would have to be a finite branch-switch or limiting-active-type event.

The missing geometric statement is still the same one as in the local notes:
every would-be inactive width minimizer at such a branch wall must admit a
left squeeze, or else its stress certificate must fall into one of the
remaining horizontal/tilted obstruction families.  In particular, this search
does not make contact-graph enumeration attractive; it mainly justifies
treating active branches as algebraic objects while continuing the stress
analysis.

## Fourth Pass: Continuity, Triviality, and Stress Tests

Search date: 2026-06-06.

This pass looked for a theorem that would turn the existing compactness and
semialgebraic structure into continuity of `T_k`.  I did not find one.  The
better conclusion is that the standard theorems isolate exactly the missing
geometric input.

### Parametric optimization

Berge-type maximum theorems say that value functions are continuous when the
objective is continuous and the feasible-set correspondence is continuous, in
the upper- and lower-hemicontinuous sense.  In our setting compactness gives
the easy half: limiting feasible configurations stay feasible at the limiting
width/height, which is the right-continuity argument already in the chapter.
The hard half is lower hemicontinuity from the left: can every width-`a`
threshold packing be approximated by nearby width-`a' < a` threshold packings
without increasing height?  That is precisely the left-squeezing problem.

Continuity implication: citing a maximum theorem will not prove the result, but
it gives a clean conceptual restatement.  A jump at `a` is exactly a failure of
the feasible packing correspondence to be lower hemicontinuous from the left at
height `T_k(a)`.

Source:

- Eugene A. Feinberg, Pavlo O. Kasyanov, and David N. Kraemer, "Continuity of
  Parametric Optima for Possibly Discontinuous Functions and Noncompact
  Decision Sets", arXiv:2109.06299.
  <https://arxiv.org/abs/2109.06299>

### Semialgebraic triviality

The semialgebraic literature is useful for finiteness, not for the missing
inequality.  Hardt triviality says that a semialgebraic family has finitely many
definably trivial fiber types over a finite partition of parameter space.  Basu
and Vorobjov's discussion is a convenient reference point: after partitioning,
fibers over each piece are definably homeomorphic.  Drusvyatskiy--Ioffe--Lewis
also give a useful generic-optimization warning: typical semialgebraic
optimization problems have analytic active manifolds, strict complementarity,
and second-order conditions.  Our possible jumps are therefore nongeneric
boundary events, which fits the stress-certificate approach.

Continuity implication: this supports the finite branch/wall picture and the
piecewise algebraic statements.  It still cannot rule out a jump, because a
semialgebraic lower envelope can be right-continuous and have a finite upward
jump.  The theorem to prove remains geometric: the relevant wall fibers must
have a left squeeze.

Sources:

- Saugata Basu and Nicolai Vorobjov, "On the Number of Homotopy Types of
  Fibres of a Definable Map", arXiv:math/0605517.
  <https://www.math.purdue.edu/~sbasu/definable.pdf>
- Saugata Basu, "Algorithms in Real Algebraic Geometry: A Survey",
  arXiv:1409.1534.
  <https://arxiv.org/abs/1409.1534>
- Dmitriy Drusvyatskiy, Adrian S. Lewis, and Alexander D. Ioffe, "Generic
  Minimizing Behavior in Semialgebraic Optimization", SIAM Journal on
  Optimization 25(2), 1164--1194 (2015).
  <https://epubs.siam.org/doi/10.1137/15M1020770>

### Rigidity and jamming

The rigidity/jamming literature remains the best match for the current proof
shape.  Connelly--Whiteley define prestress stability and second-order rigidity
for tensegrity frameworks, with stress tests combining self-stresses and
first-order flexes.  Power gives a modern finite-framework proof path in which
prestress stability implies continuous rigidity.  Donev--Torquato--Stillinger--
Connelly formulate jamming tests as linear programs over contact networks,
which is very close to the finite-order squeeze LPs in the continuity notes.

The translation is not literal.  Our contacts are side-axis inequalities for
rotating squares, with boundary support reactions and angular stationarity.
Still, the dictionary is strong:

- selected side-axis contacts are struts;
- support-sign terms are external supports/reactions;
- normalized span stresses are equilibrium stresses with a horizontal load;
- the remaining tilted-cycle branch looks like a second-order/prestress
  obstruction carried by angular torque at normal-turning vertices.

Continuity implication: a promising next task is to formulate an explicit
"no prestress-stable span obstruction" lemma in the side-axis chart.  The
stress component already gives the equilibrium certificate.  What is missing is
a second-order sign calculation showing that every support-sign-regular tilted
cycle either admits a left squeeze or exports load to a horizontal/span
obstruction already covered by the path analysis.

Sources:

- Robert Connelly and Walter Whiteley, "Second-Order Rigidity and Prestress
  Stability for Tensegrity Frameworks", SIAM Journal on Discrete Mathematics
  9(3), 453--491 (1996).
  <https://pi.math.cornell.edu/~connelly/pdf/10.1137_S0895480192229236.pdf>
- Stephen Power, "Equilibrium stresses and rigidity for infinite tensegrities
  and frameworks", arXiv:2207.14369.
  <https://arxiv.org/abs/2207.14369>
- Aleksandar Donev, Salvatore Torquato, Frank H. Stillinger, and Robert
  Connelly, "A Linear Programming Algorithm to Test for Jamming in Hard-Sphere
  Packings", arXiv:cond-mat/0208502.
  <https://arxiv.org/abs/cond-mat/0208502>
- Robert Connelly, Steven J. Gortler, and Louis Theran, "Rigidity for sticky
  disks", arXiv:1809.02006.
  <https://arxiv.org/abs/1809.02006>

### Square-packing-specific leads

Nagamochi's rectangle paper is directly about unit squares in rectangles, but
it gives global counting upper bounds rather than local continuity.  It may be
useful for exact strip ranges and endpoint sanity checks.

Dewar's contact-count paper is about homothetic square packings with various
side lengths and includes generic contact-count phenomena.  It is mostly a
cautionary lead for us: equal unit squares are deliberately nongeneric, so
generic sparse-contact conclusions should not be expected to transfer.

The hard-square slit-confinement paper is not our finite center-threshold
problem, but it is a striking external confirmation of the horizontal/tilted
phase split.  The close-packing phases are parallel rows, tilted stacked
structures, and row/tilt hybrids.  The paper also explicitly warns that if only
centres are confined and orientations are unrestricted, tilted structures
destabilize parallel phases; that is much closer to our center-rectangle model
than ordinary container packing is.

Sources:

- Hiroshi Nagamochi, "Packing Unit Squares in a Rectangle", Electronic Journal
  of Combinatorics 12(1), R37 (2005).
  <https://www.combinatorics.org/ojs/index.php/eljc/article/view/v12i1r37>
- Sean Dewar, "How many contacts can exist between oriented squares of various
  sizes?", arXiv:2210.10422.
  <https://arxiv.org/abs/2210.10422>
- Gustavo Bautista-Carbajal, Peter Gurin, Szabolcs Varga, and Gerardo
  Odriozola, "Phase diagram of hard squares in slit confinement", Scientific
  Reports 8, 8886 (2018).
  <https://www.nature.com/articles/s41598-018-26922-3>

### Updated strategy from this pass

The outside literature strengthens, rather than replaces, the current local
program:

1. Rephrase the continuity theorem as lower hemicontinuity of the feasible
   packing correspondence from the left.
2. Use Hardt/semialgebraic triviality only to justify finite branch/wall
   reductions; do not expect it to rule out jumps.
3. Continue translating the stress certificates into tensegrity language,
   especially second-order/prestress tests on the remaining tilted-cycle branch.
4. Treat exact square-packing catalogues and confined-square phase diagrams as
   motif checks, not as proof engines.

The most concrete next lemma suggested by this pass is:

> A support-sign-regular tilted vertical-flux cycle cannot be a prestress-stable
> obstruction to decreasing width unless its second-order angular load is
> exported through an all-horizontal span component.

This is close to the current torque-opposition and tangential-closure
corollaries, and it avoids enumerating contact graphs.

## Third Pass: Literature Search for Continuity Strategy

Search date: 2026-06-06.

No paper found in this pass appears to state a continuity theorem for the
center-rectangle thresholds.  The search was still useful because it separated
three outside threads:

- exact unit-square-in-square catalogues and surveys;
- confined hard-square close-packing phase diagrams;
- rigidity, tensegrity, and jamming papers using stress certificates.

### Exact square packing catalogues

Friedman's survey frames the classical square-in-square problem as determining
the smallest side length `s(n)` and records exact lower-bound proofs and
pattern-driven constructions for small `n`.  It also notes that methods for
circle packings did not directly transfer to squares, which is a useful
warning against expecting a black-box contact-graph theorem.

David Ellsworth's interactive catalogue is useful as a modern computational
companion: it records alternative packings, continuous rearrangement classes,
and many side lengths as exact expressions or polynomial roots.  This is
evidence for the branchwise algebraic picture, not for continuity.

Continuity implication: these sources support the current active-type
algebraic reduction.  They do not make contact-graph chasing more attractive;
if anything, the number of alternative rigid/rearrangement classes reinforces
that a proof should classify stresses or obstructions, not full atlases.

Sources:

- Erich Friedman, "Packing Unit Squares in Squares: A Survey and New
  Results", Electronic Journal of Combinatorics DS7.
  <https://www.combinatorics.org/files/Surveys/ds7/ds7v5-2009/ds7-2009.html>
- David Ellsworth, "Squares in Squares: Older / Alternative Packings".
  <https://kingbird.myphotos.cc/packing/squares_in_squares__compared.html>

### Confined hard squares

Bautista-Carbajal--Gurin--Varga--Odriozola study hard squares in slit
confinement and give a close-packing phase diagram for slit height below
`4.5`.  Their close-packing structures are named in a physics vocabulary, but
geometrically the relevant motifs are exactly the ones we keep seeing:
parallel rows, tilted `n`-square stacks, and row-plus-tilted hybrid structures.
They give explicit transition formulas such as
`H_c(n)=n-1+sqrt(2n-1)/n` for the competition between `(n-1)` parallel rows
and tilted `n`-stack structures.

Continuity implication: this is not our finite-`k` threshold problem, and it
is density/thermodynamic rather than exact center-threshold optimization.
Still, it is a useful independent sanity check for the horizontal/tilted
dichotomy.  It suggests that strip-width regimes may naturally split into
parallel-flow and tilted-stack phases, which matches the current
all-horizontal forbidden-band work.

Source:

- Gustavo Bautista-Carbajal, Peter Gurin, Szabolcs Varga, and Gerardo
  Odriozola, "Phase diagram of hard squares in slit confinement",
  Scientific Reports 8, 8886 (2018).
  <https://www.nature.com/articles/s41598-018-26922-3>

### Rigidity, tensegrity, and jamming

The best conceptual match remains rigidity/jamming rather than packing
catalogues.  Connelly--Gortler--Theran's sticky-disk paper explicitly studies
fixed contact graphs, smooth realization spaces, rigidity, and jamming through
framework and stress language.  The objects are disks with generic radii, not
oriented unit squares, so the theorems do not transfer directly, but the proof
architecture is close to what the continuity project is already doing.

The jamming literature also treats allowed motions by linearized contact
constraints and uses stress/Farkas alternatives to certify absence of
first-order unjamming.  This is the right analogy for our normalized span
stress certificates.  The main adaptation is that square contacts are
nonsmooth until a side-axis chart is fixed, and orientations add angular
stationarity conditions.

Continuity implication: a promising next reading task is not "find a theorem
to cite", but "translate the current obstruction into tensegrity terms."  In
particular:

- selected side-axis contacts behave like struts;
- left/right exposed loads are external loads or support reactions;
- normalized span stresses are equilibrium stresses for horizontal span;
- the remaining tilted-cycle branch is a prestress/second-order obstruction
  with angular balance at normal-turning vertices.

Sources:

- Connelly, Gortler, and Theran, "Rigidity for sticky disks".
  <https://arxiv.org/abs/1809.02006>
- Donev, Torquato, Stillinger, and Connelly, "Jamming in hard sphere and disk
  packings".
  <https://arxiv.org/abs/cond-mat/0208502>

### Semialgebraic methods and contact-layout complexity

The real-algebraic searches confirmed that the chapter's current
Tarski-Seidenberg/semialgebraic branch arguments are standard.  Basu's survey
is a useful citation path for quantifier elimination, cylindrical
decomposition, and semialgebraic algorithms.  This is good cleanup material,
but it is unlikely to provide the missing geometric contradiction.

Rectangular contact-layout papers are also a cautionary tale: for isothetic
rectangles, optimizing area for a given contact graph is already NP-hard.
That does not contradict finite-`k` algebraicity, but it is further evidence
that "fix the graph and optimize" is not a workable general proof strategy.

Sources:

- Saugata Basu, "Algorithms in Real Algebraic Geometry: A Survey".
  <https://arxiv.org/abs/1409.1534>
- Adam L. Buchsbaum, Emden R. Gansner, Cecilia M. Procopiuc, and Suresh
  Venkatasubramanian, "Rectangular Layouts and Contact Graphs".
  <https://arxiv.org/abs/cs/0611107>

### Updated strategy from this pass

This literature pass strengthens the case for the current proof strategy:

1. keep the semialgebraic algebraicity material as a branch-control lemma;
2. do not try to enumerate contact graphs or active types;
3. develop a jamming/tensegrity dictionary for side-axis charts;
4. attack the remaining obstruction as a stress-support classification:
   horizontal unit-load flow components versus tilted vertical-flux cycles.

The most useful immediate follow-up is to read the tensegrity/prestress
stability sources looking for a second-order statement that matches
`cor:isolated-normal-turning-balance-opposite-signs`: isolated same-sign
normal turning cannot be stationary, so every surviving tilted cycle must
either have zero/opposite local angular derivatives or export angular load to
off-cycle/support constraints.

## Second Pass: Fixed Contact Graphs and Rectangular Parameters

Search date: 2026-06-06.

Question considered:

> If a contact graph or active pattern is fixed, and the rectangle width `a`
> is fixed, is the minimum height a root of a polynomial?

Provisional answer:

Yes in the semialgebraic sense, but the exact statement should be about a
fixed **active type**, not only an abstract graph.  The active type should
record enough side/boundary/support choices to turn contacts and active
non-overlap witnesses into a finite polynomial system.  With variables for
centers, rotations `(c_i,s_i)` satisfying `c_i^2+s_i^2=1`, and the height `b`,
the feasible set for that active type is semialgebraic.  Tarski-Seidenberg
then implies that its projection to the `(a,b)` plane is semialgebraic.

Consequences:

- For a fixed active type, the attainable `(a,b)` region is semialgebraic.
- The branchwise minimum-height function is semialgebraic on its domain.
- On one-dimensional regular strata, it is algebraic/Nash: locally it
  satisfies a nonzero polynomial relation `P(a,b)=0`.
- If `a` is algebraic, the corresponding branch value `b` is algebraic
  whenever it is an isolated boundary value of the projected feasible set.
- If `a` is arbitrary/transcendental, the honest claim is that `b` is
  algebraic over the field generated by `a`, or equivalently is a root of a
  polynomial in `b` whose coefficients are polynomial/rational functions of
  `a`.  It need not be algebraic over `Q`.

This is weaker than a continuity theorem.  It says that any discontinuity, if
one exists, must occur by a finite semialgebraic branch switch or a limiting
active-type phenomenon, not by wild oscillation.  That supports the existing
normal-form strategy, but it does not by itself rule out an upward jump.

Useful formulation for the TeX notes:

> For each finite active type `A`, the set of parameter pairs `(a,b)` for
> which `A` has a realization is semialgebraic over `Q`.  Hence the lower
> envelope of finitely many active-type branches over any bounded
> `(a,b,k)` regime is semialgebraic and piecewise algebraic after stratifying.

The main caveat is finiteness.  For fixed `k` and bounded widths/heights there
are only finitely many squares and finitely many choices of pairwise
side-axis/boundary active data, but this has to be stated at the active-chart
level.  A bare contact graph can hide finitely many different side choices,
boundary supports, and inequality-sign patterns, and those are exactly where
branch switches live.

### Sources from this pass

- Tarski-Seidenberg: semialgebraic sets are closed under projection.  This is
  the core reason projected feasibility regions in `(a,b)` remain
  semialgebraic.
  Source: <https://planetmath.org/tarskiseidenbergtheorem>.
- Altunkaynak's short note gives a nearby precedent for converting rectangle
  packing geometry into polynomial equations.  It is not our exact problem,
  but it is useful as a sanity check that a packing/contact-pattern problem can
  be algebraized.
  Source: <https://arxiv.org/abs/math/0403194>.
- Friedman's survey remains the best square-in-square orientation source.  It
  records exact results, technical lower-bound lemmas, and many pattern-driven
  constructions.  It also explicitly says computer-aided methods for circles
  did not directly generalize to squares, which is a warning against expecting
  a clean circle-packing style rigidity theorem.
  Source: <https://kingbird.myphotos.cc/packing/squares.html>.
- Buchsbaum--Gansner--Procopiuc--Venkatasubramanian show that even for
  isothetic rectangle contact layouts, area optimization for a given contact
  graph is NP-hard, and fixed-height/fixed-width optimization is also hard.
  This is not a barrier to finite-`k` algebraicity, but it is a warning that
  "given graph" does not make global optimization combinatorially harmless.
  Source: <https://arxiv.org/abs/cs/0611107>.
- Connelly--Gortler--Theran on sticky discs is a useful rigidity analogue:
  fixed contact graphs lead to framework constraints, generic rigidity, and
  polynomial-relation obstructions.  The exact theorem is for discs with
  generic radii, not congruent squares, but the contact-graph/rigidity
  vocabulary remains relevant.
  Source: <https://pmc.ncbi.nlm.nih.gov/articles/PMC6405455/>.

Status in the notes:

This has been incorporated into `tex/01-threshold-basics.tex` as
`prop:fixed-active-type-algebraic-heights`,
`cor:fixed-contact-graph-algebraic-height`, and
`rem:contact-graphs-active-types`.  The remaining useful follow-up is not to
enumerate the resulting branches, but to ask whether their discriminants or
limiting active-type changes can identify the finite inactive-minimizer walls
that the stress analysis still has to rule out.

## Exact Unit-Square Packing

### Friedman survey

Source:
[Erich Friedman, "Packing Unit Squares in Squares: A Survey and New Results"](
https://www.combinatorics.org/files/Surveys/ds7/ds7v5-2009/ds7-2009.html).

This is still the best orientation source for square-in-square exact results
and computational methods.  It is useful for historical context and examples
of contact-pattern-driven exact packings, but it does not appear to contain a
general continuity or deformation theorem of the kind needed here.

Connection to our work:

- supports the chapter's existing remark that polynomial-root computations
  are naturally branchwise/contact-type statements;
- useful for checking whether any small exact packing has the same stress
  motifs as our survivor cases;
- not a promising route to the general theorem if used as a catalogue.

### Kearney and Shiu, efficient square packing

Source:
[Michael J. Kearney and Peter Shiu, "Efficient Packing of Unit Squares in a
Square", Electronic Journal of Combinatorics 9 (2002), R14](
https://www.combinatorics.org/ojs/index.php/eljc/article/view/v9i1r14).

The paper is a representative exact/computational square-in-square source.  It
is relevant mostly because it explains how fixed patterns lead to concrete
coordinates and exact expressions.

Connection to our work:

- reinforces that "fixed graph gives polynomial data" is plausible but should
  be stated semialgebraically for rectangles and refined active types;
- suggests using exact small packings as test cases for stress certificates,
  not as a proof strategy.

### Nagamochi, packing unit squares in a rectangle

Source:
[Hiroshi Nagamochi, "Packing Unit Squares in a Rectangle", Electronic Journal
of Combinatorics 12 (2005), R37](
https://www.combinatorics.org/ojs/index.php/eljc/article/view/v12i1r37).

This is one of the more directly rectangular sources already recorded in the
repo.  It concerns contained unit-square packings, not the center-constrained
threshold functions, but its area and line-intersection obstructions are close
in spirit to the existing `S_max`/`N_max` transfer questions.

Connection to our work:

- useful for contained-packing obstruction vocabulary;
- possibly relevant to shelf lower-left capacity obstructions;
- not obviously related to inactive center-width minimizers.

### Gensane and Ryckelynck, dense square packings

Source:
[Thierry Gensane and Philippe Ryckelynck, "Improved Dense Packings of
Congruent Squares in a Square", Discrete & Computational Geometry 34 (2005)](
https://link.springer.com/article/10.1007/s00454-004-1129-z).

This is useful as an example of systematic construction/search for dense
square packings.  It is more construction-facing than obstruction-facing.

Connection to our work:

- may help identify lower-bound motifs that obstruct jump shelves from the
  left;
- not a likely source of the stress/continuity theorem.

## Rigidity and Tensegrity

### Connelly and Whiteley, second-order rigidity and prestress stability

Source:
[Robert Connelly and Walter Whiteley, "Second-Order Rigidity and Prestress
Stability for Tensegrity Frameworks"](
https://arxiv.org/abs/2206.02643).

This is the strongest conceptual lead.  The paper studies first-order and
second-order rigidity for tensegrity frameworks and the role of self-stress in
certifying prestress stability.  Our inactive-minimizer obstruction already
has the same shape: first-order width squeezing fails, so a nonnegative stress
certificate appears; the open question is whether that stress is compatible
with actual second-order or finite-order unjamming.

Connection to our work:

- translate left/right support loads and contact inequalities into a
  tensegrity framework with bars/cables/struts;
- compare normalized span stresses with equilibrium stresses;
- check whether the horizontal tree and tilted cycle cases are recognizable
  as prestress-stable substructures or as failures of prestress stability;
- look for a second-order criterion that rules out zero-height-load
  horizontal width minima.

Most promising concrete task:

Reformulate a side-axis chart as a tensegrity framework whose objective is
horizontal span, then ask whether every normalized KKT span stress with slack
height fails the prestress-stability quadratic form in a direction that
decreases width.

## Jamming and Unjamming

### Donev, Torquato, Stillinger, and Connelly, jamming in hard-sphere packings

Source:
[Aleksandar Donev, Salvatore Torquato, Frank H. Stillinger, and Robert
Connelly, "Jamming in hard sphere and disk packings"](
https://arxiv.org/abs/cond-mat/0208502).

This line of work formulates local unjamming in terms of feasible motions
under contact constraints and uses linear programming to detect first-order
unjamming directions.  The objects are disks/spheres rather than oriented
squares, but the algorithmic KKT/Farkas picture is close to the current
finite-order squeeze tests.

Connection to our work:

- the LP unjamming viewpoint supports treating computation as stress-motif
  extraction rather than contact-atlas enumeration;
- the distinction between first-order and higher-order jamming is directly
  relevant to the current finite-order squeezing material;
- because squares have orientations and nonsmooth support choices, the theory
  will need adaptation through side-axis active charts.

Most promising concrete task:

Build a small "jamming dictionary" for the chapter: jammed packing,
first-order unjamming, self-stress, strict jamming, rattlers/free vertices,
and how each maps to our inactive-minimizer terminology.

## Semialgebraic Optimization

Searches for semialgebraic KKT and Fritz John theory mostly confirmed that the
chapter is using standard real-algebraic tools: Tarski-Seidenberg projection,
curve selection, semialgebraic stratification, and KKT/Fritz John multipliers.
This literature is probably useful for cleanup and citation, but not likely to
settle the geometric obstruction.

Good source types to consult next:

- standard real algebraic geometry references for semialgebraic curve
  selection and stratification;
- polynomial optimization texts for Fritz John/KKT conditions under weak
  regularity;
- o-minimal optimization papers only if the current branch arguments become
  technically delicate.

Connection to our work:

- can make the algebraic inactive-minimizer and branch-selection arguments
  more canonical;
- unlikely to replace the horizontal/tilted/singular stress analysis.

## Validated Computation

Validated numerical methods for packing could be useful later if a minimal
stress motif appears feasible and needs to be certified impossible or
reconstructed exactly.  This should not be the next step.

Use only for focused questions such as:

- can a coefficient-extreme five-edge horizontal zigzag be completed by
  attachments?
- can a tilted stress cycle satisfy angular stationarity with slack height?

## Search Queries Worth Reusing

```text
"Packing Unit Squares in Squares" contact graph polynomial root
"unit squares" "rectangle" "optimal packing"
"Second-Order Rigidity and Prestress Stability" tensegrity
rigidity theory self stress tensegrity prestress stability Connelly Whiteley
jamming hard sphere packings self stress linear programming Connelly Donev
semialgebraic optimization Fritz John KKT active constraints
```

## Recommended Next Reading

1. Connelly--Whiteley on prestress stability.
2. Donev--Torquato--Stillinger--Connelly on jamming/unjamming LPs.
3. Friedman and Kearney--Shiu only for exact-packing context and examples.
4. Nagamochi only when returning to contained-packing transfer or shelf
   obstructions.

The working hypothesis after this pass is that rigidity/jamming literature is
more relevant to the continuity proof than additional square-packing catalogues.

## Follow-up Search: 2026-06-06

The follow-up search checked whether the fixed-contact-graph polynomial-root
phenomenon from square-in-square packing has a ready-made rectangle analogue,
or whether there is an existing continuity theorem for parametric packing
thresholds.  I did not find a direct continuity theorem for these
center-rectangle thresholds.

Confirmed useful sources:

- Erich Friedman, "Packing Unit Squares in Squares: A Survey and New Results":
  <https://www.combinatorics.org/ojs/index.php/eljc/article/view/DS7>.
  This remains the cleanest citation for the exact square-in-square context in
  which side lengths are often given as algebraic numbers or polynomial roots.
- Michael J. Kearney and Peter Shiu, "Efficient Packing of Unit Squares in a
  Square": <https://www.combinatorics.org/ojs/index.php/eljc/article/view/v9i1r14>.
  Useful as a nearby exact-packing reference, not as a continuity tool.
- "An Algebraic Approach to Rectangle Packing Problems":
  <https://arxiv.org/abs/math/0403194>.  This supports the idea that rectangle
  packing constraints can be encoded algebraically, but it does not address our
  moving-width threshold question.
- Basu, "Algorithms in Real Algebraic Geometry: A Survey":
  <https://arxiv.org/abs/1409.1534>.  Good citation support for quantifier
  elimination, semialgebraic projection, and finite stratification.
- Connelly--Whiteley, "Second-Order Rigidity and Prestress Stability for
  Tensegrity Frameworks":
  <https://connellytensegrity.com/pdf/10.1137_S0895480192229236.pdf>.
  This is still the most relevant rigidity source for stress-plus-flex
  certificates.
- Donev--Torquato--Stillinger--Connelly, "A Linear Programming Algorithm to
  Test for Jamming in Hard-Sphere Packings":
  <https://arxiv.org/abs/cond-mat/0208502>.  This remains the best model for
  treating a failed squeeze as an LP/Farkas certificate rather than as a contact
  graph enumeration problem.

Bottom line: the literature supports the branch algebraicity answer already in
Section 1 and the fixed-active-type correction to the contact-graph question.
It does not seem to remove the main geometric burden.  The next proof work
should keep using semialgebraicity only to reduce to finitely many analytic
wall branches, then use rigidity/jamming language to classify or rule out the
stress certificates on those branches.

## Second Follow-up Web Search: 2026-06-06

This search was prompted by the question of whether more literature searching
would help the continuity project.  The answer is yes for orientation and
citations, but probably not because a theorem already solves our continuity
problem.

Searches run:

```text
"contact graph" "square packing" polynomial root
"packing" "unit squares" rectangle "contact graph"
"rectangle packing" algebraic "polynomial" "contact"
"packing squares" "rigidity" "contact graph"
site:arxiv.org square packing contact graph rigidity
"semialgebraic" "value function" optimization piecewise analytic
"parametric semialgebraic optimization" "value function"
"Berge maximum theorem" "semialgebraic"
"minimal area" "congruent squares" packing rectangle rotation
"Framework for exists R-Completeness" "Two-Dimensional Packing Problems"
```

### New or sharpened leads

1. Anchored rectangle packing is a good cautionary analogue.
   Balas and Toth study locally maximal axis-parallel anchored rectangle
   packings and count them through augmented contact graphs.  The useful point
   for us is not the anchoring model itself, but the phenomenon that maximal
   packings can form plateaus and that the right finite datum is an augmented
   contact type, not a bare graph.  This reinforces the current choice to work
   with active side-axis charts, port data, and stress supports rather than
   trying to enumerate contact graphs alone.

2. Ellsworth's analytic-minimization notes give the closest match to the
   "17 squares as a polynomial root" workflow.  The method is exactly the
   active-equation viewpoint: choose variables such as the enclosing side and
   tilt parameters, impose selected contact equations, and add singular
   Jacobian or derivative equations when the natural contact equations leave a
   positive-dimensional curve.  This is strong evidence for the local
   polynomial-branch statement, but it also shows why "fixed graph" is too weak:
   the active equations, degrees of freedom, and endpoint/singularity choices
   matter.

3. Generic semialgebraic optimization gives a clean citation for the safe
   branch theorem.  Lee--Pham prove generic analyticity of the optimizer and
   value function under regularity, unique active manifold, and second-order
   growth hypotheses.  This is a good external source for the sentence
   "regular isolated branches are analytic/algebraic after refinement", but the
   hypotheses are exactly what can fail at a jump wall.

4. Existential-real hardness for two-dimensional packing is useful background
   pessimism.  Abrahamsen--Miltzow--Seiferth show many two-dimensional packing
   problems with rotations are complete for the existential theory of the
   reals.  Their objects are polygonal pieces rather than identical unit
   squares in a rectangle, so this is not a theorem about our problem.  It does
   support the judgement that a broad exact contact-atlas strategy is unlikely
   to be pleasant.

5. Nagamochi remains the main adjacent rectangle theorem for unit squares.
   The theorem is global and score/unavoidable-set based, not a branch-wall
   continuity result.  It is more likely to help with shelf obstructions or
   transfer lemmas than with the current same-component residual stress problem.

### Updated interpretation

The literature now points to a stable division of labor:

- Use semialgebraic geometry for finiteness, algebraicity, branch selection,
  and generic analytic language.
- Use rigidity and jamming for the actual obstruction: either a left squeeze
  exists, or a stress certificate blocks it.
- Use anchored rectangle packing as a warning example when explaining why a
  bare contact graph is not the right finite object.
- Use exact square-in-square catalogues only to motivate polynomial branch
  behavior and to cite examples, not as a model for the continuity proof.

### Sources checked in this pass

- Kevin Balas and Csaba D. Toth, "On the number of anchored rectangle packings
  for a planar point set", Theoretical Computer Science 654 (2016), 143--154:
  <https://www.sciencedirect.com/science/article/pii/S0304397516001973>.
- David Ellsworth, "Squares in Squares":
  <https://kingbird.myphotos.cc/packing/squares_in_squares.html>.
- David Ellsworth, "Analytic Minimization of Underdetermined Nonlinear
  Systems":
  <https://kingbird.myphotos.cc/packing/squares_in_squares__analytic_minimization.html>.
- Robert Connelly, Steven J. Gortler, and Louis Theran, "Rigidity for sticky
  disks":
  <https://theran.lt/papers/j018-sticky.html>.
- Aleksandar Donev, Salvatore Torquato, Frank H. Stillinger, and Robert
  Connelly, "A Linear Programming Algorithm to Test for Jamming in Hard-Sphere
  Packings":
  <https://arxiv.org/abs/cond-mat/0208502>.
- Gue Myung Lee and Tien-Son Pham, "Generic properties for semialgebraic
  programs":
  <https://optimization-online.org/2015/06/4957/>.
- Mikkel Abrahamsen, Tillmann Miltzow, and Nadja Seiferth, "Framework for
  Existential Real-Completeness of Two-Dimensional Packing Problems":
  <https://arxiv.org/abs/2004.07558>.
- Hiroshi Nagamochi, "Packing Unit Squares in a Rectangle":
  <https://www.combinatorics.org/ojs/index.php/eljc/article/download/v12i1r37/pdf>.

## Third Follow-up Web Search: 2026-06-06

This was a fresh check after the question of whether more web searching would
help.  I searched for direct continuity statements, fixed-contact polynomial
branch results, semialgebraic value-function theorems, and rigidity/jamming
analogues.

Searches run:

```text
square packing contact graph polynomial root exact 17 squares
unit squares in square 17 squares polynomial root contact graph
rectangle packing contact graph algebraic polynomial optimization fixed graph
parametric semialgebraic optimization value function continuity packing
"Generic properties" semialgebraic optimization value function KKT Fritz John
"Semialgebraic" "value function" "Holder continuity" optimization
"Hardt triviality" semialgebraic optimization value function
"semialgebraic set-valued maps" Holder continuity
jamming rigidity contact graph packing convex bodies infinitesimal motions
"tensegrity" "packing" "contact graph" "rigidity"
"collectively jammed" packing contact graph rigidity framework
"rigidity" "square packing" contact graph
"continuity" "unit squares" "rectangle" packing threshold
"N_max" square packing rectangle continuity
"smallest rectangle" "unit squares" packing continuity
"Packing Unit Squares in a Rectangle" Nagamochi
```

### Result of the pass

No direct continuity theorem for the center-threshold functions turned up.  In
particular, searches for continuity of unit-square-in-rectangle thresholds only
returned Nagamochi-style global bounds, exact square-in-square catalogues, and
general packing-complexity papers.  That makes it unlikely that there is a
standard named theorem we are missing.

The literature does support the current split of the problem:

1. **Algebraic branch control.**  Altunkaynak is a useful citation for the
   broad principle that rectangle-packing constraints can be encoded as
   polynomial systems.  Friedman/Ellsworth-style exact square-in-square
   catalogues give concrete examples where selected active equations lead to
   algebraic side lengths.  This supports the chapter's fixed-active-type
   semialgebraic lemma, but it does not prove left-continuity.

2. **Bare contact graphs are too coarse.**  Buchsbaum--Gansner--Procopiuc--
   Venkatasubramanian show that even isothetic rectangle layouts with a given
   contact graph have nontrivial and NP-hard area optimization.  This is not
   our rotated congruent-square problem, but it is a good warning citation:
   a graph alone is not the right finite datum for exact branch chasing.

3. **Generic semialgebraic optimization is cleanup, not the missing proof.**
   Drusvyatskiy--Ioffe--Lewis give a clean generic picture: finite critical
   points, active manifolds, strict complementarity, and second-order
   conditions for typical semialgebraic problems.  Daniilidis--Pang and
   Lee--Pham give complementary tame set-valued-map continuity language.  These
   sources justify saying that regular pieces behave well, while also making
   clear that nongeneric branch walls need separate geometry.

4. **Rigidity/jamming remains the closest proof analogue.**  Connelly--Gortler--
   Theran's sticky-disk work explicitly studies fixed contact graphs, smooth
   packing spaces, stresses, rigidity, and jamming motions.  The objects are
   disks rather than squares, but the language is much closer to the current
   Farkas/stress certificates than contact-graph enumeration is.

5. **Complexity results support pessimism about atlas chasing.**  The
   Abrahamsen--Miltzow--Seiferth existential-real completeness framework is
   for broader two-dimensional packing families, not identical unit squares in
   a rectangle.  Still, it is useful background for why an exact finite
   contact-pattern enumeration strategy should be treated as a last resort.

### What to do with this

Use the sources as citations and guardrails, not as a replacement proof.  The
continuity proof still appears to need the local squeeze/stress argument:
reduce to a finite semialgebraic wall branch, pass to a Farkas certificate, and
then rule out the surviving stress core geometrically.

The most promising citation upgrade in the current text would be a short
paragraph in the semialgebraic section saying:

> The external literature supports this only as a branch-control statement.
> Exact square-packing catalogues show algebraic side lengths after active
> equations have been selected; semialgebraic optimization gives generic
> analytic active manifolds; rigidity and jamming theory explain why a failed
> local motion should be witnessed by a stress.  None of these statements
> rules out a one-sided jump without the square-specific geometric squeeze.

### Sources checked or rechecked in this pass

- Baris Altunkaynak, "An Algebraic Approach to Rectangle Packing Problems":
  <https://arxiv.org/abs/math/0403194>.
- Erich Friedman, "Packing Unit Squares in Squares: A Survey and New Results":
  <https://www.combinatorics.org/ojs/index.php/eljc/article/view/DS7>.
- Hiroshi Nagamochi, "Packing Unit Squares in a Rectangle":
  <https://www.combinatorics.org/ojs/index.php/eljc/article/view/v12i1r37>.
- Adam L. Buchsbaum, Emden R. Gansner, Cecilia M. Procopiuc, and Suresh
  Venkatasubramanian, "Rectangular Layouts and Contact Graphs":
  <https://arxiv.org/abs/cs/0611107>.
- D. Drusvyatskiy, A. D. Ioffe, and A. S. Lewis, "Generic minimizing behavior
  in semi-algebraic optimization":
  <https://arxiv.org/abs/1504.07694>.
- Aris Daniilidis and C. H. Jeffrey Pang, "Continuity of set-valued maps
  revisited in the light of tame geometry":
  <https://arxiv.org/abs/0905.0373>.
- Jae Hyoung Lee and Tien-Son Pham, "Openness, Holder metric regularity and
  Holder continuity properties of semialgebraic set-valued maps":
  <https://arxiv.org/abs/2004.02188>.
- Robert Connelly, Steven J. Gortler, and Louis Theran, "Rigidity for sticky
  disks":
  <https://arxiv.org/abs/1809.02006>.
- Mikkel Abrahamsen, Tillmann Miltzow, and Nadja Seiferth, "Framework for
  Existential Real-Completeness of Two-Dimensional Packing Problems":
  <https://arxiv.org/abs/2004.07558>.
