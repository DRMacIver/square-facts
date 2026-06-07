# Splitting Plan

The first split in `tex/` followed the old book chapter's top-level sections.
The second split made `tex/04-local-squeezing.tex` a wrapper around smaller
files.  The local-squeezing material is now divided into proof-order modules.
Some modules have grown past the original rough 1500-line target; new
specialized refinements should go into follow-on files rather than making the
large proof-order files larger.

## Current Local-Squeezing Modules

### `04a-squeezing-and-inactive-minimizers.tex`

Definitions of left-squeezability, the global center-span squeeze conjecture,
jump walls, symmetric shelves, inactive width minimizers, and the equivalence
between discontinuities and inactive minimizers.

### `04b-stress-certificates.tex`

Smooth active charts, side-axis finite covers, Fritz John/KKT stresses,
singular stresses, normalized span stresses, force balance, angular
stationarity, and the finite obstruction trichotomy.

### `04b1-tilted-cycle-refinements.tex`

Small consequences and refinements for the directed tilted-cycle branch,
beginning with the downward tangential-motion consequence of tangential
closure.

### `04b2`--`04b4` tilted gate refinements

The clean tilted-cycle gate analysis is split by proof layer:

- `04b2-tilted-gate-splits.tex`: large-gate and small-gate splits, including
  the triangular singleton residual contradiction.
- `04b3-singleton-gate-refinements.tex`: post-residual singleton refinements,
  adjacent/buried near-verticality, buried high-work bounds, and the
  non-threshold two-ended support pinning rule.
- `04b4-buried-singleton-endpoints.tex`: phantom-pruned buried endpoint split,
  exact-threshold exported-high rules, and the support-diagonal formulations
  for those exact-threshold gates.

### `04c-pure-singular-stresses.tex`

Pure internal singular stresses, cyclic support, degree-two transmission,
branch skeletons, rank-one unbranched components, rank-two theta and
figure-eight cores, and simple-cycle sign balances.

### `04d-acyclic-paths-and-horizontal-trees.tex`

Wrapper for the acyclic and horizontal-flow material.  Its content is split
into the following proof-order submodules:

- `04d1-horizontal-flow-paths.tex`: acyclic side-axis path reductions,
  horizontal selected projection equalities, all-horizontal monotone flow,
  path decompositions, forbidden width bands, and path-interaction blockers.
- `04d2-acyclic-tree-flows.tex`: signed projection chains, isolated acyclic
  stress paths, horizontal tree cut flux, load-free degree-two transmission,
  skeleton flow, path decomposition, and single-source collapse.
- `04d3-free-leaves-and-forest-spans.tex`: angular tests for free stressed
  leaves, axis-or-diagonal free vertices, constrained leaves, and forest span
  tree normal forms.
- `04d4-horizontal-external-blockers.tex`: zero-time external blocker
  translation LP, including the Farkas dual obstruction for existing
  corridor--external contacts.

### `04e-inactive-obstructions-and-shelves.tex`

Inactive local obstruction profiles, algebraic normal forms, jump shelves,
exact-strip exclusions, lattice capacity, rotated-lattice excess, diagonal
envelopes, recursive lower-bound operations, and first-discontinuity recursion.

### `04f-contact-squeezing-and-rotations.tex`

Contact graphs, contact-component squeezing, vertical bracing, pathwise
finite-order squeezing, rotating squeeze tests, Farkas certificates for
rotating obstructions, and fixed-orientation squeezing.

### `04g-horizontal-locks-and-support-linear.tex`

Horizontal locks, mixed-lock triples, no minimal mixed-lock cycle,
alternating-lock chains, projection-touching chains, support-linear graph
squeezing, and support-linear stress certificates.

### `04h-signed-paths-and-zigzags.tex`

Exact support-linear path criterion, signed path coefficient tests,
coefficient-extreme survivors, path-shaped support-linear obstructions,
isolated and disjoint spanning path promotion, inactive path obstructions,
backtracking, balanced side-return excursions, and short zigzag exclusions.

### `04i-potential-branches-and-affine-squeezing.tex`

Horizontal-lock forest reduction, potential squeezing, nonlocked-cycle
squeezes, contact bracing, positive potential cycles, analytic jump-wall
branch refinements, pure-lock analytic stresses, endpoint support, and affine
squeezing.

## Next Organization Targets

- Pull the high-level normal-form statements out of the proof-order modules
  into a short roadmap file, without duplicating proofs.
- Add dependency summaries at the top of each `04*` module once the proof
  direction stabilizes.
- Decide whether the shelf/construction-envelope material should eventually
  move out of local squeezing into its own top-level `05-*` sequence.

## Promotion Rule

Keep exploratory proofs in this workspace until a module has a coherent
beginning-to-end narrative.  Promote only stable results back into
`doc/chapters/threshold_continuity.tex`, and only after deciding whether the
main book should contain the full proof or a shorter curated version.
