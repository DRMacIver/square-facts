# Web Search: Continuity Follow-Up

Search date: 2026-06-07.

This pass followed up the question of whether more literature search would
help the continuity project.  The answer is yes, but mostly as strategic
confirmation and citation support.  I did not find a theorem that directly
proves continuity of the rotated unit-square center thresholds
`\mathcal T_k(a)`.

## Searches Run

Representative queries:

```text
"continuity" "packing" "unit squares" rectangle
"continuity" "rectangle packing" "fixed width"
"infinite rectangle packing" continuity properties
"packing" "congruent squares" "continuity"
"Compactness theorems for geometric packings" Martin
"semialgebraic" "value function" parametric optimization continuity
"hard squares" "rectangle" configuration spaces topology
"Min-type Morse theory" "configuration spaces" "hard spheres"
"An Algebraic Approach to Rectangle Packing Problems" arxiv
```

## Findings

### No direct continuity theorem surfaced

Zhiheng Liu's "On Continuity Properties for Infinite Rectangle Packing" is the
closest title match.  It concerns parallel rectangle packing and perfect
packing questions for infinite families.  This makes it useful as a boundary
marker, but its hypotheses do not cover our problem: finitely many congruent
unit squares, arbitrary rotations, centers constrained to an `a \times b`
rectangle, and a one-sided width squeeze.

Greg Martin's "Compactness Theorems for Geometric Packings" is closer to the
compactness side of our setup.  It proves that certain "pack for every
epsilon" statements imply exact limiting packings.  This supports the
right-semicontinuity/closedness language, but it does not address the missing
left-continuity statement.  In our notation, compactness gives limiting
packings at the candidate threshold; the hard part is still to move them into
slightly smaller widths without spending the height slack.

### Hard-particle Morse theory is the best conceptual analogue

Baryshnikov--Bubenik--Kahle's min-type Morse theory for hard spheres is the
most useful outside framework found.  Their tautological function is a minimum
of clearance functions, and critical configurations are mechanically balanced.
This is almost exactly the local shape of the current continuity proof:

- a finite active chart gives a minimum of smooth clearance functions;
- a clearance-improving direction gives a local squeeze;
- failure of such a direction gives a nonnegative Farkas/KKT stress;
- the remaining problem is to eliminate the possible stressed normal forms.

This does not prove continuity by itself.  It gives vocabulary and reassurance
that the current stress certificates are the right level of abstraction.  It
also explains why bare contact graphs are too coarse: the critical datum is a
balanced active set, not merely adjacency.

### Hard-square topology is nearby but not directly transferable

Alpert--Bauer--Kahle--MacPherson--Spendlove study ordered configuration spaces
of hard squares in a `p \times q` rectangle and build a homotopy-equivalent
cubical complex.  Later work on hard-square Betti numbers develops the same
axis-parallel configuration-space direction.  This is relevant background for
hard-square spaces in rectangles, but it relies on axis-parallel squares and
integer-grid/cubical structure.  Our rotated-square local charts have different
active constraints.

The useful warning is that even simple hard-square configuration spaces can
have nontrivial topology and many regime changes.  This reinforces that a
large contact-atlas chase is unlikely to be the clean route.

### Semialgebraic optimization supports branch bookkeeping only

Basu's survey on algorithms in real algebraic geometry is a good citation for
Tarski--Seidenberg projection and semialgebraic finiteness.  General
semialgebraic optimization literature also confirms the expected local picture:
regular active manifolds give analytic or algebraic value branches, while
singular walls require additional analysis.

This is useful for the fixed-active-chart polynomial-root discussion, but it
does not solve continuity.  A semialgebraic lower envelope can still have a
jump unless the inactive wall is ruled out geometrically.

### Complexity results are guardrails

Abrahamsen--Miltzow--Seiferth show that broad two-dimensional packing problems
with rotations are `\exists\mathbb R`-complete.  Their result is not about
congruent unit squares in rectangles, so it should not be cited as evidence of
hardness for our exact problem.  It is still a useful guardrail: once rotations
and containment are present, the natural feasibility language is polynomial
inequalities over the reals, and expecting a simple graph-only classification
is not realistic.

### The algebraic rectangle-packing lead is weaker than it first looks

Altunkaynak's "An Algebraic Approach to Rectangle Packing Problems" explicitly
turns geometric packing constraints into algebraic equations, mostly in the
perfect-packing setting.  It supports the broad modeling principle, but it is
not the exact theorem we would want for fixed-width rotated unit-square
thresholds.  Our safer statement remains:

- fixed full active chart implies a semialgebraic feasible set in `(a,b)`;
- regular isolated branches satisfy polynomial relations after elimination;
- a bare contact graph does not determine a single polynomial.

## Consequence For The Continuity Strategy

This pass strengthens, rather than changes, the current direction.

1. Keep compactness as the source of right-semicontinuity and limiting
   inactive minimizers.
2. Use semialgebraic geometry only for finite branch control and polynomial
   branch language.
3. Treat the local obstruction as a min-type critical point, with the Farkas
   stress as the mechanically balanced certificate.
4. Continue eliminating stress normal forms geometrically; do not restart a
   contact-graph enumeration program.

The closest expository upgrade would be a short note in the TeX saying that
the local squeeze obstruction is the square-packing analogue of a balanced
critical configuration in min-type Morse theory.  This would give readers a
recognized framework for why stresses appear, without importing a theorem that
does not apply.

## Sources Worth Keeping

- Zhiheng Liu, "On Continuity Properties for Infinite Rectangle Packing",
  arXiv:1705.02443.
  <https://arxiv.org/abs/1705.02443>
- Greg Martin, "Compactness Theorems for Geometric Packings",
  arXiv:math/0005054; Journal of Combinatorial Theory, Series A 97 (2002),
  225--238.
  <https://arxiv.org/abs/math/0005054>
- Yuliy Baryshnikov, Peter Bubenik, and Matthew Kahle, "Min-type Morse theory
  for configuration spaces of hard spheres", arXiv:1108.3061; IMRN 2014.
  <https://arxiv.org/abs/1108.3061>
- Hannah Alpert, Ulrich Bauer, Matthew Kahle, Robert MacPherson, and Kelly
  Spendlove, "Homology of configuration spaces of hard squares in a
  rectangle", arXiv:2010.14480; Algebraic & Geometric Topology 23 (2023).
  <https://arxiv.org/abs/2010.14480>
- Hannah Alpert, Matthew Kahle, and Robert MacPherson, "Asymptotic Betti
  numbers for hard squares in the homological liquid regime",
  arXiv:2207.13139.
  <https://arxiv.org/abs/2207.13139>
- Saugata Basu, "Algorithms in Real Algebraic Geometry: A Survey",
  arXiv:1409.1534.
  <https://arxiv.org/abs/1409.1534>
- Mikkel Abrahamsen, Tillmann Miltzow, and Nadja Seiferth, "Framework for
  `\exists \mathbb R`-Completeness of Two-Dimensional Packing Problems",
  arXiv:2004.07558; TheoretiCS 3 (2024).
  <https://arxiv.org/abs/2004.07558>
- Baris Altunkaynak, "An Algebraic Approach to Rectangle Packing Problems",
  arXiv:math/0403194.
  <https://arxiv.org/abs/math/0403194>
- Hiroshi Nagamochi, "Packing Unit Squares in a Rectangle", Electronic Journal
  of Combinatorics 12 (2005), R37.
  <https://www.combinatorics.org/ojs/index.php/eljc/article/view/v12i1r37>
