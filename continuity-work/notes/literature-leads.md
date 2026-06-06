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

## Exact Unit-Square Packing

### Friedman survey

Source:
[Erich Friedman, "Packing Unit Squares in Squares: A Survey and New Results"](
https://erich-friedman.github.io/papers/squares/squares.html).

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
- check whether the horizontal tree, tilted cycle, and pure singular cases are
  recognizable as prestress-stable substructures or as failures of prestress
  stability;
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

- can a rank-two pure singular theta core satisfy the local equilibrium
  equations?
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
