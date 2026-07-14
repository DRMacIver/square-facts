# Continuity Work

This directory is the research workspace for the threshold-continuity
project.  The main book chapter `doc/chapters/threshold_continuity.tex` inputs
only the proved, curated modules listed below.  The stress modules, numerical
experiments, and open-direction logs remain available to the standalone
research driver, but they are not book content.

## Layout

- `continuity-work.tex`: standalone LaTeX driver for the split continuity
  notes.
- `tex/`: LaTeX modules split from the former giant book chapter.  These files
  are now the active LaTeX source for the continuity chapter.
- `notes/`: Markdown working notes, roadmaps, and open questions.
- `scripts/`: exploratory scripts for the continuity project.  Most are
  read-only diagnostics; atlas-updating scripts in this directory are opt-in
  tools and must not be wired into routine atlas closure.

## Book Modules

- `tex/01-threshold-basics.tex`: definition of `\mathcal T_k`, compactness,
  right continuity, semialgebraicity, and algebraic branch data.
- `tex/02-first-thresholds.tex`: exact continuity for the first thresholds.
- `tex/03-exact-strip-ranges.tex`: exact all-threshold strip ranges and block
  lower bounds.
- `tex/04a-squeezing-and-inactive-minimizers.tex`: left squeezing, jump
  walls, shelves, inactive width minimizers, and algebraic witnesses.
- `tex/05-grid-patterns-not-jumps.tex`: integer-grid and axis-parallel
  exclusions.
- `tex/08-book-status.tex`: the all-`k` continuity theorem on `[0,1]`, the
  integer-width carrier normal form for any remaining jump, localization of
  the arithmetic excess to strictly narrower deficient carrier-column runs,
  the per-column factor-two and boundary-token deficit bounds, the exclusion
  of jump heights below `1` (and below `2` at width `2`), the exclusion of
  top two excesses throughout the second height band, continuity of the first
  nine thresholds, the proof that `T_10` can jump only at width `2`, the
  all-height exclusion
  of sharp maximal excess at width `2`, continuity of the eleven-square
  threshold at width `2`, exclusion of the sharp ten-square carrier there,
  the universal affine-carrier obstruction, and the precise status of the
  general question.

## Research-Archive Modules

- `tex/04-local-squeezing.tex`: standalone wrapper for the local stress and
  squeezing investigations below.
- `tex/04b-stress-certificates.tex`: side-axis charts, Fritz John/KKT
  stresses, normalized span stresses, and exposed-load singular stresses.
- `tex/04b0-min-type-clearance.tex`: local tautological-clearance viewpoint
  relating clearance-improving directions, min-type criticality, and
  multiplier balances.
- `tex/04b1-tilted-cycle-refinements.tex`: focused refinements for the
  directed tilted-cycle branch of the span-stress obstruction.
- `tex/04b2-tilted-gate-splits.tex`: large-gate and small-gate splits for
  clean directed tilted cycles.
- `tex/04b3-singleton-gate-refinements.tex`: post-residual singleton-gate
  refinements, including adjacent/buried near-verticality and buried-branch
  work bounds.
- `tex/04b4-buried-singleton-endpoints.tex`: phantom-pruned and
  exact-threshold endpoint packages for buried singleton gates.
- `tex/04c-pure-singular-stresses.tex`: pure internal singular stresses,
  branch skeletons, low-rank cores, and forest chart reductions.
- `tex/04c1-support-sign-clearance.tex`: support-sign regularity as a way to
  strictify clearance directions without treating sign branches as contacts.
- `tex/04c2-support-sign-normal-form.tex`: local primal/dual normal form and
  inactive two-stress normal form for support-sign-regular charts.
- `tex/04d-acyclic-paths-and-horizontal-trees.tex`: acyclic selected paths,
  horizontal tree stresses, skeleton flows, exposed leaves, and constrained
  spanning trees, plus the zero-time external-blocker translation test.
- `tex/04e-inactive-obstructions-and-shelves.tex`: inactive local obstruction
  normal forms, jump shelves, lattice/excess tests, and construction
  envelopes.
- `tex/04f-contact-squeezing-and-rotations.tex`: contact components,
  finite-order pathwise squeezing, rotating squeeze LPs, and fixed-orientation
  squeezing.
- `tex/04g-horizontal-locks-and-support-linear.tex`: horizontal locks,
  mixed-lock squeezes, projection-touching chains, and support-linear lock
  certificates.
- `tex/04h-signed-paths-and-zigzags.tex`: signed lock-path coefficient tests,
  isolated spanning path promotion, inactive path obstructions, and short
  zigzag exclusions.
- `tex/04i-potential-branches-and-affine-squeezing.tex`: potential squeezing,
  analytic jump-wall branch structure, pure-lock branch stresses, and affine
  squeezing.
- `tex/06-width-two-stress-test.tex`: a resolved width-two false lead.
- `tex/07-open-problems-and-directions.tex`: historical open-direction and
  experiment log.  It is not a statement of current theorem status.

## Build

From the repository root:

```sh
mkdir -p build/continuity-work
pdflatex -interaction=nonstopmode -halt-on-error \
  -output-directory build/continuity-work \
  continuity-work/continuity-work.tex
pdflatex -interaction=nonstopmode -halt-on-error \
  -output-directory build/continuity-work \
  continuity-work/continuity-work.tex
```

The standalone notes intentionally reference results from the main book, so
some undefined-reference warnings are expected until the workspace gets its own
dependency appendix or imports selected background chapters.

## Editing Policy

Use this directory as the active scratchpad for continuity work.  When a result
stabilizes, add it to one of the book modules or promote it in a new small,
curated module and explicitly include that module from the book wrapper.
Until then, prefer local Markdown notes over expanding the theorem chapter or
adding another research module to the book wrapper.

## Working Notes

- notes/s17-4p6-research-state.md: proof-facing status of the
  \(s(17)>4.6\) project, separating established theory, live short-route
  branches, computational evidence, countermodels, and prioritized next
  steps.
- `notes/research-map.md`: current proof-strategy map.
- `notes/normal-form-roadmap.md`: detailed chain of reductions and remaining
  obstruction families.
- `notes/rigidity-dictionary.md`: translation between the current
  active-chart/KKT setup and rigidity, tensegrity, and jamming language.
- `notes/primal-dual-unjamming-target.md`: compact target theorem for turning
  local no-squeeze certificates into tilted-cycle or horizontal-flow normal
  forms.
- `notes/branch-control-status.md`: proof-facing status of the
  semialgebraic/algebraic branch-control reductions and the remaining
  geometric obligations.
- `notes/pure-singular-targets.md`: status note for the pure internal
  singular-stress branch, now closed after support-sign regularization.
- `notes/tilted-cycle-relaxed-models.md`: relaxed scalar examples showing
  that tilted-cycle closure identities alone cannot rule out the tilted
  branch.
- `notes/stress-component-invariants.md`: component-level span-stress
  virtual-work and renormalization consequences.
- `notes/horizontal-span-targets.md`: focused map of the remaining
  all-horizontal stress branch, split into monotone path interactions,
  tree residuals, and suggested next lemmas.
- `notes/cross-path-local-models.md`: finite window-local model for the
  same-component branch-free cross-path residual.
- `notes/external-blockers.md`: first-blocker/minimality strategy for
  external blockers and off-path spanning components in the horizontal branch.
- `notes/open-questions.md`: local open questions and abandoned leads.
- `notes/integer-carrier-normal-form.md`: proof-facing summary of the
  integer-width carrier reduction, exact one-band shelf arithmetic, mixed-sign
  backbone obstruction, factor-two and interior-deficit localization, exact
  locally rigid examples, and the counterexamples to componentwise,
  slot-charging, angular-minimization, and grid-capacity promotion arguments.
- `scripts/verify_width_two_roof_common_frame.py`: exact rational and
  Bernstein verifier for the sharp common-frame flat-roof lemma at the current
  width-two seven-square frontier.
- `notes/splitting-plan.md`: next TeX module split.
- `notes/atlas-empirical-jump-search.md`: atlas lower-bound scan for large
  empirical threshold drops that may indicate squeezable witness gaps, sharp
  gradients, or possible discontinuity candidates.
- `scripts/check_cell_squeezable.py`: fast read-only check for whether a grid
  cell's current best-known atlas count has committed witness evidence of a
  left squeeze.
- `scripts/classify_atlas_jump_candidates.py`: batch classifier for empirical
  threshold-jump candidates using the cell-squeeze checker.
- `scripts/probe_plausible_unsqueezable_candidates.py`: materializes the
  current plausible jump candidates and runs the width tightener against them.
- `scripts/construct_boundary_stack_squeezes.py`: constructs the tilted
  boundary-stack squeezes resolving the six integer-width jump candidates.
- `scripts/boundary_stack_height_budget_probe.py`: tests how far the explicit
  tilted-boundary family can be pushed when the residual is kept fixed but the
  full left-side height budget is allowed.
- `scripts/boundary_stack_coupled_residual_probe.py`: exploratory nonlinear
  probe for the six boundary-stack jumps, allowing the recursive residual rows
  to slide, rotate together, and translate while the boundary stack tilts.
- `scripts/boundary_stack_fixed_orientation_lp_probe.py`: samples
  fixed-orientation separating-axis LP charts for boundary-stack endpoints,
  allowing independent residual-center motion under the left width/height caps.
- `scripts/boundary_stack_residual_angle_lp_probe.py`: scans a common residual
  angle and solves independent-center LP charts, producing endpoint fits for
  three former boundary-stack local-only cases.
- `scripts/boundary_stack_residual_angle_waypoint_path_probe.py`: builds
  sequential LP waypoints for residual-angle endpoint fits, currently giving
  converging path evidence for rank 16 and intermediate-chart failures for
  ranks 4 and 5.
- `scripts/boundary_stack_residual_angle_reachability_probe.py`: scans the
  existing residual-angle waypoint chart to locate direct-feasibility gaps and
  greedy continuation barriers for ranks 4, 5, and 16.
- `scripts/boundary_stack_residual_angle_detour_probe.py`: samples a
  two-parameter residual-angle chart for ranks 4 and 5, testing whether the
  right witness and residual-angle endpoint lie in the same sampled feasible
  component and auditing the induced grid path.
- `scripts/boundary_stack_residual_angle_edge_path_probe.py`: audits
  straight-line edges between feasible residual-angle detour nodes and searches
  for the route with the best sampled bottleneck clearance.
- `scripts/boundary_stack_rank6_waypoint_path_probe.py`: builds sequential
  fixed-orientation LP waypoints for the rank 6 endpoint fit and audits the
  shrinking straight-segment overlap along the resulting path.
- `scripts/boundary_stack_final_segment_repair_probe.py`: tries a local
  endpoint-residual-center optimization to repair the final waypoint chord for
  the rank 6 and rank 16 boundary-stack endpoint paths.
- `scripts/audit_smooth_waypoint_paths.py`: compares straight-line waypoint
  interpolation with a Catmull--Rom style smooth interpolation through saved
  rank 6 and rank 16 endpoint-waypoint paths.
- `scripts/boundary_stack_rank19_row_angle_probe.py`: samples independent
  residual-row and residual-square angle offsets for rank 19, confirming no
  improvement over the common-angle near miss in the tested charts.
- `scripts/boundary_stack_rank19_residual_source_probe.py`: scans nearby
  formula residual sources for rank 19 and tests whether swapping the
  recursive residual improves the left-endpoint LP obstruction.
- `scripts/boundary_stack_rank19_contact_audit.py`: reconstructs the best
  relaxed rank 19 endpoint chart and ranks actual pairwise overlaps by
  boundary/residual category.
- `scripts/boundary_stack_rank19_slack_sensitivity.py`: varies rank 19
  endpoint width/height caps in the best relaxed chart to measure how much
  box slack is needed before the same LP chart becomes feasible.
- `scripts/chain_squeeze_jump_candidates.py`: repeatedly runs the local width
  tightener on formula-backed jump candidates to test whether infinitesimal
  squeezes integrate across the neighbouring grid column.
- `scripts/sheared_grid_family_samples.py`: samples the continuous swapped
  sheared-grid family that bridges the rank 7 empirical threshold jump.
- `scripts/audit_jump_continuity_families.py`: source-aware status audit for
  all empirical lower-bound jumps, combining analytic branches, rigid
  rotations, local tilted-boundary squeezes, and chained-tightener evidence.
- `scripts/summarize_jump_resolution_status.py`: derived worklist that
  separates continuous threshold envelopes, sampled configuration paths, and
  unresolved deformation/obstruction tasks.
- `scripts/summarize_unresolved_jump_evidence.py`: joins the later diagnostic
  CSVs into a compact nine-row evidence table for the remaining unresolved
  empirical jumps.
- `scripts/height_relaxed_bridge_probe.py`: runs the width tightener with
  height caps interpolating from the right empirical threshold up to the left
  empirical threshold, testing whether a selected packing crosses the left
  grid column when vertical slack is allowed.
- `scripts/probe_height_relaxed_paths.py`: samples labelled linear
  interpolations through saved height-relaxed tightener outputs to test whether
  the numerical bridge witnesses are connected by a simple collision-free path.
- `scripts/partial_open_relabelled_path_probe.py`: tests whether partial-open
  endpoint constructions and right-hand crossing branches are connected by
  minimum-cost relabelled straight-line interpolation.
- `scripts/partial_open_tighten_waypoint_probe.py`: seeds the local tightener
  from partial-open relabelled interpolation waypoints, testing whether
  overlapping chord samples can be repaired inside the crossing rectangle.
- `scripts/partial_open_slsqp_projection_probe.py`: bounded nonlinear
  projection attempt for partial-open relabelled chord waypoints, using SLSQP
  constraints for center bounds and pairwise non-overlap.
- `scripts/construct_rank41_waypoint_path.py`: inserts and validates the
  waypoint that repairs the sampled rank 41 height-relaxed path.
- `scripts/enumerate_subset_fits.py`: for witness-subset jump candidates,
  enumerates same-size subsets of the parent witness that fit the right-hand
  jump rectangle, useful for checking whether a selected subset is forced.
- `scripts/partial_open_bridge_envelopes.py`: refines partial-open bridges by
  computing the crossing point where the right-hand family drops below the
  left threshold, giving a continuous two-family threshold envelope.
- `scripts/squeeze_atlas_lowers.py`: opt-in updater that reconstructs current
  atlas lower-bound placements, optionally runs the width tightener on them,
  and proposes smaller-grid lower rows with dirty-cell fixed-point tracking.
  It writes to `build/continuity-work/squeezed-bounds.csv` by default; use
  `--in-place` deliberately, then run `make atlas` for ordinary closure.
- `scripts/cell_squeeze_common.py` and `scripts/cell_squeeze_formulas.py`:
  helper modules for the cell-squeeze checker.
- `notes/literature-leads.md`: targeted literature pass and citation leads.
- `notes/web-search-2026-06-07.md`: focused follow-up literature search on
  algebraic branch control, semialgebraic optimization, and hard-particle
  topology.
- `notes/web-search-2026-06-07-exact-packing.md`: second focused literature
  search on exact square-packing methods, piercing/unavoidable-set leads, and
  rigorous interval certification.
- `notes/web-search-2026-06-07-contact-polynomial-rectangles.md`: focused
  literature search on fixed contact types, polynomial-root branch data, and
  rectangle width parameters.
- `notes/web-search-2026-06-07-tame-selection.md`: focused literature search
  on semialgebraic set-valued continuity, metric regularity, Hardt
  triviality, and definable selection as possible black-box squeeze tools.
- `notes/web-search-2026-06-07-tangency-critical-values.md`: focused
  literature search on semialgebraic tangency varieties, local minimizers, and
  critical-value finiteness as possible finite-order squeeze bookkeeping.
