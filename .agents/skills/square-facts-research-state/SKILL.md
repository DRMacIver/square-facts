---
name: square-facts-research-state
description: Exploratory research-state guidance for Square Facts. Use when Codex brainstorms, prioritizes, documents, or investigates open questions, conjectures, construction motifs, proof strategies, atlas gaps, literature leads, or small-regime square-packing research directions.
---

# Square Facts Research State

Use this for exploratory work. Keep conclusions provisional, but tie them to repo artifacts whenever possible.

## Current Scope

- Focus on small and medium rectangle regimes for unit-square packings.
- Treat the imported center-area lemma as available, not as an open project.
- Treat asymptotic wasted-space questions for very large square-in-square packings as out of scope.
- Keep atlas updates behind explicit opt-in source steps. Exploration may suggest sources; routine closure may not discover them.

## Main Open Questions

Read `OPEN_QUESTIONS.md` for details. Current themes:

- thin-strip phase diagrams for `N_max(w,h)`;
- fractional center-packing deficit from the global score bound;
- area-floor rigidity for contained packings `S_max`;
- sharper transfer between `S_max` and `N_max`;
- classification of lower-bound motifs;
- proof-producing computation and reusable certificates.

## Useful Artifacts To Produce

- conjectural threshold plots or tables;
- exact candidate formulas by width or height band;
- taxonomy of construction motifs and contact graphs;
- reusable scalar or geometric inequalities;
- Lean theorem targets with informal proof sketches;
- atlas-facing source steps, not direct closure changes;
- lists of high-value cells or regions to search, certify, or prove.

## Investigation Workflow

- Start from a concrete artifact: atlas gap, witness, theorem chapter, Lean module, SAT survivor, or open-question paragraph.
- Search the repo for existing machinery before inventing a new path.
- Separate evidence types: theorem, checked Lean, certificate, numerical search, SAT abstraction, heuristic plot, and informal conjecture.
- Prefer small experiments that identify structure over broad campaigns with hard-to-read outputs.
- When proposing a new bound family, state whether it is a lower construction, upper obstruction, transfer rule, or source import.

## Motif Vocabulary

Common lower-bound patterns already present:

- integer grids;
- diagonal chains;
- side-midpoint seeds;
- alternating `45`-degree chains;
- alternating-axis zigzags;
- rational-offset and layered rows;
- sheared grids;
- two-column chains;
- corner-center constructions.

Use this vocabulary to compare new witnesses before declaring a motif new.

## Output Discipline

- Document durable questions in `OPEN_QUESTIONS.md` or a focused chapter note.
- Do not overfit to one grid cell without saying why it matters structurally.
- If recommending computation, give exact commands and expected artifact locations.
- If recommending proof work, identify likely Lean modules and book chapters.
