---
name: square-facts-orientation
description: Repository orientation and guardrails for Square Facts. Use when Codex starts nontrivial work in this repo, needs a map of documentation, Lean proofs, atlas data, computational tools, build targets, validation commands, or repo-specific constraints before editing or exploratory work.
---

# Square Facts Orientation

Use this as the first-pass repo map. Keep it light: read only the local files needed for the task after orienting.

## Nonnegotiable Constraints

- Preserve the atlas boundary in `AGENTS.md`: `make atlas` and `scripts/bounds_atlas.py` must remain pure closure over persisted `atlas/bounds.csv` and `atlas/s_bounds.csv`.
- Do not add imports, searches, certificates, direct formulas, theorem recomputation, solver work, or witness scans to routine atlas closure.
- Put non-closure bound updates behind explicit opt-in paths such as `atlas-sources`, `atlas-lowers`, `atlas-direct`, `atlas-enrich`, or a clearly named one-off target.
- Commit intended repository changes in small coherent chunks before handing work back. Leave unrelated dirty work alone.

## Repository Map

- `doc/square_packing_book.tex`: main book entry point.
- `doc/chapters/*.tex`: exposition chapters.
- `SquareFacts/`: native Lean development for framework, score bound, elementary obstructions, lattice constructions, and sharpness.
- `CenterAreaLemma/` and `CenterAreaLemma.lean`: imported completed center-area lemma proof.
- `SquareFacts/CenterAreaBridge.lean`: bridge from imported center-area theorem to existing SquareFacts APIs.
- `atlas/bounds.csv`: persistent `N_max` atlas.
- `atlas/s_bounds.csv`: persistent `S_max` atlas.
- `scripts/bounds_atlas.py`: pure atlas closure.
- `scripts/update_atlas_bounds.py` and `scripts/atlas_bound_sources.py`: opt-in bound imports and direct bound families.
- `witnesses/` and `s_witnesses/`: committed candidates, certificates, campaign results, and contained-packing artifacts.
- `sat/certificates/`: legacy SAT-derived upper-bound provenance cited by existing `N_max` atlas rows.
- `tools/packing_search/`: Rust search and certification binaries.
- `OPEN_QUESTIONS.md`: current exploratory agenda and scope.

## First Checks

Run targeted inspections before editing:

```bash
git status --short
rg -n "term-or-file" .
sed -n '1,220p' Makefile
```

Prefer `rg` and `rg --files`. Use `make` targets rather than ad hoc commands when a target already exists.

## Validation Map

- Book/PDF: `make pdf`, then inspect `build/square_packing_book.log` for real warnings.
- Lean: `make lean`; use `make check` when placeholder scans matter.
- Rust tools: `make rust`.
- Python environment: `make python-env`.
- Atlas closure: `make atlas`, only after understanding whether input CSV changes are intentional.
- Figures: `make figures` or `make pdf`, since the PDF depends on generated figure inputs.
- Full repo confidence: `make all` or `make check`, depending on time.

## Working Style

- Scope edits to the workflow the user asked about.
- Read generated reports or source artifacts instead of guessing.
- If a command fails because of sandboxing, rerun it with the required approval rather than inventing a workaround that changes the workflow.
- Before final response, report changed files, validation commands, and commit id if a commit was created.
