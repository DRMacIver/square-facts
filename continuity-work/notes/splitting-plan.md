# Splitting Plan

The first split in `tex/` follows the old book chapter's top-level sections.
The main remaining problem is that `tex/04-local-squeezing.tex` is still a
monolith.

## Proposed Local-Squeezing Modules

### `04a-squeezing-and-inactive-minimizers.tex`

Definitions of left-squeezability, the global center-span squeeze conjecture,
jump walls, symmetric shelves, inactive width minimizers, and the equivalence
between discontinuities and inactive minimizers.

### `04b-stress-certificates.tex`

Smooth active charts, side-axis finite covers, Fritz John/KKT stresses,
singular stresses, normalized span stresses, force balance, angular
stationarity, and the finite obstruction trichotomy.

### `04c-pure-singular-stresses.tex`

Pure internal singular stresses, cyclic support, degree-two transmission,
branch skeletons, rank-one unbranched components, rank-two theta and
figure-eight cores, and simple-cycle sign balances.

### `04d-horizontal-tree-stresses.tex`

Horizontal cut flux, load-free degree-two transmission, load-and-branch
skeletons, Kirchhoff flow, leaf signs, source-to-sink paths, path
decomposition, single-source collapse, and residual alternatives.

### `04e-path-zigzag-tests.tex`

Projection-touching chains, support-linear path tests, coefficient extremes,
isolated acyclic stress paths, backtracking, side-return excursions, and the
short zigzag exclusions.

### `04f-shelf-and-envelope-obstructions.tex`

Jump shelves, exact-strip exclusions, left-approaching constructions, lattice
capacity, rotated-lattice excess, diagonal-chain envelopes, recursive
lower-bound operations, and first-discontinuity recursion.

### `04g-locks-and-potential-squeezing.tex`

Contact graphs, pathwise finite-order squeezing, rotating squeeze tests,
horizontal locks, support-linear obstructions, potential squeezing, nonlocked
cycles, analytic jump-wall branches, and affine squeezing.

## Promotion Rule

Keep exploratory proofs in this workspace until a module has a coherent
beginning-to-end narrative.  Promote only stable results back into
`doc/chapters/threshold_continuity.tex`, and only after deciding whether the
main book should contain the full proof or a shorter curated version.
