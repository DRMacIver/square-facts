---
name: square-facts-book-exposition
description: Guidance for editing the Square Facts book and TeX exposition. Use when Codex modifies doc/square_packing_book.tex, doc/chapters/*.tex, mathematical prose, chapter structure, TikZ diagrams, captions, references, generated figures, or validates the rendered PDF.
---

# Square Facts Book Exposition

Use this for prose and diagram work in the book. The goal is a readable mathematical text, not a wrapper around code or Lean references.

## Chapter Map

- `doc/chapters/basic_framework.tex`: definitions and score framework.
- `doc/chapters/center_bound.tex`: center-bound theorem.
- `doc/chapters/lattice_constructions.tex`: lower-bound construction families.
- `doc/chapters/center_area_lemma.tex`: informal proof of the imported center-area lemma.
- `doc/chapters/two_square_region.tex` and `nmax_two_obstructions.tex`: exact `N_max=2` region and obstructions.
- `doc/chapters/three_square_region.tex` and `nmax_three_strips.tex`: exact `N_max=3` region and strip arguments.
- `doc/chapters/four_square_region.tex`: exact `N_max=4` material.
- `doc/chapters/computational_atlas.tex`: atlas and computational summaries.
- `doc/chapters/literature_review.tex`: literature context.

## Exposition Principles

- Make informal proofs complete enough to read independently. Do not replace proof steps with references to Lean theorem names.
- Use Lean as a fact-checking source, not as prose.
- Preserve local terminology once introduced. If notation is ambiguous, add a diagram or a short convention paragraph.
- Prefer concise proof paragraphs with named lemmas when they reduce cognitive load.
- Keep generated and manual figures distinct. Generated figures normally live under `build/figures`; hand-written explanatory diagrams can be TikZ inside chapter files.
- Avoid changing unrelated chapter style or global TeX setup unless necessary.

## Diagram Workflow

- Use TikZ for schematic geometry and local case diagrams.
- Add a caption that says what the diagram is proving or distinguishing, not just what it depicts.
- Check label consistency between text, figure labels, captions, and proof notation.
- After adding diagrams, build and visually inspect the affected PDF pages:

```bash
make pdf
rg -n "Overfull|Underfull|LaTeX Warning|undefined|Rerun|Warning" build/square_packing_book.log
pdftoppm -f PAGE -l PAGE -png -r 140 build/square_packing_book.pdf /private/tmp/square_facts_page
```

Use the rendered PNGs to catch label collisions, figure drift, and unreadable text.

## Validation

- Run `make pdf` after chapter edits.
- Treat the `rerunfilecheck` package banner as benign; treat actual LaTeX warnings, undefined references, overfull boxes, and missing files as actionable.
- Run `git diff --check`.
- For major proof edits, also run targeted searches for stale notation and theorem names.

## Common Pitfalls

- Do not let a chapter become a list of Lean references.
- Do not introduce notation that conflicts with a nearby variable, especially single-letter geometric labels.
- Do not rely on a diagram alone for a proof step; the text should state the inequality or geometric implication.
- Do not commit generated `build/` outputs.
