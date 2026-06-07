# Web Search: 2026-06-07

## Question

Would another literature search help with the continuity problem for
`\mathcal T_k(a)`?

Short answer: yes, but mainly as guardrails.  I did not find a theorem that
directly proves continuity of rotated unit-square center thresholds in
rectangles.  The useful outside material instead supports the current split:

- semialgebraic geometry controls finite branch structure and polynomial
  relations for fixed active types;
- hard-particle Morse/jamming literature explains why failed local motions
  should be represented by balanced stresses;
- exact square-packing catalogues motivate algebraic side-length branches but
  do not make contact-graph enumeration attractive;
- rectangle-specific unit-square papers are useful for global obstruction
  vocabulary, not for the local jump-wall question.

## Searches Run

Representative queries:

```text
square packing contact graph polynomial root smallest enclosing square 17 squares
Packing Unit Squares in Squares Friedman Electronic Journal of Combinatorics
Packing Unit Squares in a Rectangle Nagamochi
semialgebraic value function parametric polynomial optimization compact
Tarski Seidenberg parametric optimization semialgebraic
configuration spaces hard disks box topology jamming
Homology of configuration spaces of hard squares in a rectangle
Min-type Morse theory for configuration spaces of hard spheres
```

## Results

### Algebraic Branches

For a fixed active type, the rectangle-width/height feasibility problem is a
finite semialgebraic problem.  This gives the right analogue of the
square-in-square "root of a polynomial" phenomenon:

- the projected feasible set in `(a,b)` is semialgebraic;
- its one-dimensional regular lower-boundary strata are algebraic/Nash
  branches;
- for algebraic `a`, an isolated optimal height on such a branch is algebraic;
- for arbitrary `a`, the correct claim is algebraicity over `\mathbb Q(a)`,
  equivalently a polynomial relation `P(a,b)=0`.

This is already in the TeX as
`prop:fixed-active-type-algebraic-heights` and
`cor:fixed-contact-graph-algebraic-height`.  The search reinforces that these
should remain branch-control lemmas, not the main proof strategy.  A
semialgebraic lower envelope can still have a one-sided jump.

Best citation roles:

- Friedman's survey gives the classical square-in-square exact-results
  context and many pattern-driven packings.
- Nagamochi gives a directly rectangular unit-square obstruction theorem,
  useful background for contained packings.
- Lasserre gives a modern parametric polynomial-optimization reference for
  value functions and semidefinite relaxations.
- Basu's real-algebraic-geometry survey is a clean citation path for
  quantifier elimination and semialgebraic finiteness.

### Hard-Particle Topology and Jamming

The strongest conceptual match remains min-type Morse theory for hard spheres.
Baryshnikov--Bubenik--Kahle study a minimum-clearance function whose critical
points are mechanically balanced configurations.  This is almost exactly the
shape of the current local package:

- define a finite chart clearance minimum;
- a clearance-improving direction gives a local squeeze;
- failure produces a Farkas/KKT balance;
- the remaining proof must rule out the possible balanced stress normal forms.

The hard-square-in-rectangle topology papers are less directly usable because
their squares are axis-parallel and the parameters are integer rectangle
dimensions, but they support the idea that hard-square configuration spaces
can have finite combinatorial models in the right coordinates.

This suggests a citation and exposition upgrade, not a new proof: present the
stress certificates as the square-specific version of a min-type critical
configuration, then continue attacking tilted cycles and all-horizontal span
stresses geometrically.

## Effect on Current Strategy

The search makes brute-force contact-atlas chasing look even less promising.
The outside literature repeatedly points away from bare contact graphs:

- exact packings need active equations, not just adjacency;
- semialgebraic optimization regularizes branches only after active manifolds
  are fixed;
- jamming and rigidity theories organize local obstruction by stresses and
  motions;
- topology papers can have many critical configurations even for small hard
  particles.

The best next mathematical direction is unchanged:

1. keep the semialgebraic material as finite branch/wall control;
2. use min-type/Farkas language to package the local obstruction cleanly;
3. eliminate the two support-sign-regular stress normal forms:
   tilted selected-axis cycles and all-horizontal span stresses.

## Sources

- Erich Friedman, "Packing Unit Squares in Squares: A Survey and New Results",
  Electronic Journal of Combinatorics, Dynamic Survey DS7.
  <https://www.combinatorics.org/ojs/index.php/eljc/article/view/DS7>
- Hiroshi Nagamochi, "Packing Unit Squares in a Rectangle", Electronic Journal
  of Combinatorics 12 (2005), R37.
  <https://www.combinatorics.org/ojs/index.php/eljc/article/view/v12i1r37>
- Yuliy Baryshnikov, Peter Bubenik, and Matthew Kahle, "Min-type Morse theory
  for configuration spaces of hard spheres", arXiv:1108.3061 / IMRN 2014.
  <https://arxiv.org/abs/1108.3061>
- Hannah Alpert, Ulrich Bauer, Matthew Kahle, Robert MacPherson, and Kelly
  Spendlove, "Homology of configuration spaces of hard squares in a
  rectangle", arXiv:2010.14480 / Algebraic & Geometric Topology 2023.
  <https://arxiv.org/abs/2010.14480>
- Jean B. Lasserre, "A joint+marginal approach to parametric polynomial
  optimization", arXiv:0905.2497 / SIAM Journal on Optimization 2010.
  <https://arxiv.org/abs/0905.2497>
- Saugata Basu, "Algorithms in Real Algebraic Geometry: A Survey",
  arXiv:1409.1534.
  <https://arxiv.org/abs/1409.1534>
