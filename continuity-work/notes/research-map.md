# Research Map

## Current Reduction

The continuity question has been reduced to excluding positive-width inactive
width minimizers.  A discontinuity for some fixed `k` is equivalent to a flat
threshold interval and to an inactive minimizer with unused height.

At such a witness, the finite side-axis chart argument gives a branchwise
obstruction:

1. a pure internal singular stress;
2. a tilted stressed cycle;
3. a horizontal selected-axis spanning stress.

This is the useful normal form.  The goal is to rule out these stress
certificates as variational equilibria, not to enumerate contact graphs.

For the detailed proof chain and the current remaining gaps, see
`normal-form-roadmap.md`.

## Best Directions

### 1. Stress Topology

Classify the positive stress support rather than the full contact graph.
Important objects are cyclic cores, horizontal trees, cut fluxes, exposed
loads, and signed projection walks.

This is currently the strongest organizing principle.  The horizontal-tree
material already shows that single-source single-sink tree stresses collapse
to a constant-flux path, and isolated survivors must be coefficient-extreme
backtracking zigzags.

### 2. Pure Singular Cores

Pure internal singular stresses are cyclic when they use separation margins.
After suppressing degree-two transmitters, rank-one components are unbranched,
and rank-two branch cores are only theta or figure-eight cores.

The next useful target is a local equilibrium obstruction for these low-rank
cores, especially theta cores with matched triple equilibria and figure-eight
cores with one four-half-edge equilibrium.
The focused target list is in `pure-singular-targets.md`.
The three-force part of the theta target is now separated: the endpoint
equilibrium triples are congruent for fixed path coefficients, so the
remaining theta question is whether three transmitted paths can realize one
branch displacement between a fixed signed endpoint frame and its global
reversal or copy.

### 3. Horizontal Span Stresses

A horizontal selected-axis spanning stress behaves like a one-dimensional load
transport problem.  The reduced tree skeleton carries signed cut flow, and
branching requires branching exposed load.

The likely next theorem should attack the remaining nonisolated cases:
repeated exposed-side returns, attachments touching the path, or separate
off-path spanning components.  Repeated exposed-side returns now contain a
balanced side-return excursion.

### 4. Tilted Cycles

Tilted stressed edges carry vertical circulation, so they cannot be isolated
bridges or leaves.  A promising target is an angular-stationarity contradiction
for a positive tilted cycle, or a deformation theorem that squeezes every such
cycle unless it feeds a horizontal span obstruction.

### 5. Dual Height-Slack Certificate

The inactive-minimizer problem is a width minimization with a slack height cap.
A stronger dual theorem might say that every zero-height-load certificate
either reduces to the trichotomy above or directly produces a width-decreasing
perturbation.

The working translation to rigidity and jamming language is in
`rigidity-dictionary.md`.

### 6. First-Jump Symmetry

If `k` is the first discontinuous threshold, all lower thresholds are
continuous.  The symmetric shelf should then give both horizontal and vertical
inactive-minimizer structures.  Combining the two may force simultaneous
stress certificates that are stronger than either direction alone.

## Anti-Direction

Do not chase `k = 5` contact atlases unless a small case is being used to
extract a reusable stress motif.  A large contact-graph catalogue is unlikely
to become a proof of the general theorem.

## Current TeX Organization

The former monolithic `tex/04-local-squeezing.tex` is now a wrapper around
smaller proof-order modules `04a` through `04i`.  The next organizational work
is conceptual rather than mechanical: each module should get a short dependency
summary.  The main normal-form chain is now collected in
`normal-form-roadmap.md`.
