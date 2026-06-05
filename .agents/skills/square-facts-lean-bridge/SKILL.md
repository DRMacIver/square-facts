---
name: square-facts-lean-bridge
description: Lean proof navigation and prose-bridge workflow for Square Facts. Use when Codex reads, changes, mines, or explains Lean files in SquareFacts or CenterAreaLemma, connects imported theorems to book exposition, checks theorem names, or compares formal proofs with informal arguments.
---

# Square Facts Lean Bridge

Use Lean to recover exact statements, dependencies, normalizations, and missing cases. Do not assume the informal TeX has every detail.

## Module Map

- `SquareFacts/Basic.lean`: finite score bookkeeping and integer-grid cardinality.
- `SquareFacts/OneSquareScore.lean`: algebraic core of the one-square score lemma.
- `SquareFacts/RegionBetween.lean`: measure bridge for explicit clipping regions.
- `SquareFacts/QuadrantGeometry.lean`: containment of clipping regions in normalized rotated squares.
- `SquareFacts/QuadrantScore.lean`: quadrant score lower bound.
- `SquareFacts/RectangleScore.lean`: rectangle score bookkeeping.
- `SquareFacts/RotatedSquare.lean`: open rotated square API and quadrant decomposition.
- `SquareFacts/CenterBound.lean`: final center-bound theorem assembly.
- `SquareFacts/ElementaryObstructions.lean`: geometric estimates and small obstruction reductions.
- `SquareFacts/ElementaryObstructions/Scalar.lean`: reusable scalar endpoint inequalities.
- `SquareFacts/LatticeConstructions.lean`: checked construction families.
- `SquareFacts/Sharpness.lean`: integer-grid sharpness construction.
- `CenterAreaLemma.lean` and `CenterAreaLemma/`: imported completed center-area lemma proof.
- `SquareFacts/CenterAreaBridge.lean`: bridge from imported closed-carrier theorem to SquareFacts open-square API.

## Navigation

Start with names, not whole files:

```bash
rg -n "theorem|lemma|def|structure|namespace|center_area|CenterArea" SquareFacts CenterAreaLemma CenterAreaLemma.lean
rg -n "target-name|key-constant" SquareFacts CenterAreaLemma
```

Use `sed -n` around relevant declarations. Avoid loading long generated proof blocks unless necessary.

## Mining Lean For Prose

- Identify the public theorem statement and all normalizations.
- Trace the proof skeleton by named lemmas and case splits.
- Translate the mathematical content of each case into prose.
- Include hypotheses that Lean needed but the informal proof might hide.
- Reconstruct inequalities and geometric implications explicitly; do not cite private theorem names as proof.
- If Lean uses a brittle algebraic certificate, summarize the certified inequality and its role rather than reproducing tactic noise.

## Editing Lean

- Prefer local module patterns and existing APIs.
- Keep theorem names stable when the book or other Lean modules depend on them.
- Search imports before adding new dependencies.
- Run `make lean` after meaningful Lean edits.
- Run `make check` when placeholder introduction is a concern.

## Bridging To The Book

When turning Lean into exposition:

- State the geometric normalization in book notation.
- Match strict versus non-strict hypotheses carefully.
- Preserve open-square versus closed-carrier distinctions.
- Explain symmetry reductions rather than only naming them.
- For imported theorem bridges, state what the bridge changes: carrier type, open/closed convention, center coordinates, or compact branch.

## Validation

Use:

```bash
make lean
rg -n "sorry|admit|axiom" SquareFacts CenterAreaLemma CenterAreaLemma.lean
```

For prose derived from Lean, also build the PDF if TeX changed.
