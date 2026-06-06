# Continuity Work

This directory is a separate workspace for the threshold-continuity project.
The main book chapter `doc/chapters/threshold_continuity.tex` is now only a
thin wrapper that inputs the split LaTeX files from this directory.  New
continuity work should happen here first, where it can be edited, rearranged,
and annotated without making the main book chapter larger.

## Layout

- `continuity-work.tex`: standalone LaTeX driver for the split continuity
  notes.
- `tex/`: LaTeX modules split from the former giant book chapter.  These files
  are now the active LaTeX source for the continuity chapter.
- `notes/`: Markdown working notes, roadmaps, and open questions.

## LaTeX Modules

- `tex/01-threshold-basics.tex`: definition of `\mathcal T_k`, compactness,
  right continuity, semialgebraicity, and algebraic branch data.
- `tex/02-first-thresholds.tex`: exact continuity for the first thresholds.
- `tex/03-exact-strip-ranges.tex`: exact all-threshold strip ranges and block
  lower bounds.
- `tex/04-local-squeezing.tex`: the main variational and squeezing material.
  This is still too large and should be the next target for finer splitting.
- `tex/05-grid-patterns-not-jumps.tex`: integer-grid and axis-parallel
  exclusions.
- `tex/06-width-two-stress-test.tex`: the width-two left-family test.
- `tex/07-open-problems-and-directions.tex`: summary of what remains open and
  the promising-direction list.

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
stabilizes, promote it back into the main book in a smaller, curated form.
Until then, prefer adding local Markdown notes here over expanding the main
chapter.

## Working Notes

- `notes/research-map.md`: current proof-strategy map.
- `notes/open-questions.md`: local open questions and abandoned leads.
- `notes/splitting-plan.md`: next TeX module split.
- `notes/literature-leads.md`: targeted literature pass and citation leads.
