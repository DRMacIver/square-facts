# Literature Leads

Search date: 2026-06-06.

This note records targeted literature leads for the continuity project.  The
goal is not a general bibliography.  The useful question is whether outside
work supplies language, theorems, or algorithms that can replace contact-graph
case analysis with stress or rigidity structure.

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
5. interval/validated-computation packing papers are useful only if we later
   want exact certificates for small survivor motifs.

The most promising follow-up is to recast the current horizontal/tilted stress
trichotomy as a tensegrity-style prestress or second-order rigidity statement.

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
