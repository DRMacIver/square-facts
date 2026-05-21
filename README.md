# Square Facts

Mathematics and formal proofs for square-packing questions.

See `TODO.md` for current follow-up tasks and verification commands.

## Current contents

- `doc/center_bound.tex` gives the first exposition note: if the centers of
  `N` interior-disjoint arbitrarily rotated unit squares lie in an `a` by `b`
  axis-parallel rectangle, then `N <= (a + 1)(b + 1)`, with equality for
  integer `a` and `b`.
- `SquareFacts/Basic.lean` contains the checked Lean formalization of the
  finite score bookkeeping lemma used by the note, plus the integer grid
  cardinality for the sharpness construction.
- `SquareFacts/OneSquareScore.lean` contains the checked algebraic core of the
  one-square score lemma: the first-quadrant rotated-square score certificate
  and the clipping inequalities used in its proof.
- `SquareFacts/RegionBetween.lean` contains the checked measure-theoretic bridge
  for the one-square lemma, using mathlib's `regionBetween` API to identify
  the explicit clipping and cap formulas with actual Lebesgue area plus
  boundary slice length.
- `SquareFacts/QuadrantGeometry.lean` proves that those explicit measured
  clipping regions lie inside the normalized first-quadrant rotated square in
  the corresponding cases.
- `SquareFacts/QuadrantScore.lean` defines the actual local first-quadrant
  score and proves the normalized quadrant lower bound, including the bridge
  from the explicit measured clipping and cap formulas into that score.
- `SquareFacts/RectangleScore.lean` contains the checked measure-theoretic
  bookkeeping for the rectangle score: pairwise-disjoint measurable sets whose
  individual scores are at least `1` have cardinality at most
  `(a + 1) * (b + 1)`.
- `SquareFacts/RotatedSquare.lean` defines the open interior of an arbitrarily
  rotated unit square, proves the centered score decomposition into four
  quadrant contributions, and handles the reflection/orientation normalization
  needed for arbitrary unit direction vectors.
- `SquareFacts/CenterBound.lean` contains the checked final assembly theorem
  for finite families of rotated-square interiors.
- `SquareFacts/Sharpness.lean` contains the checked integer-grid sharpness
  construction: the centers lie in the rectangle, the open interiors of the
  axis-parallel unit squares are pairwise disjoint, and the cardinality is
  `(a + 1) * (b + 1)`.

## Verification

The repository has a small `make`-based build system:

```bash
make pdf    # writes build/square_packing_book.pdf
make lean   # checks the Lean proofs
make all    # checks Lean and builds the PDF
make check  # also scans Lean files for sorry/admit/axiom placeholders
make atlas  # writes the current 0.01-grid bounds atlas under build/atlas/
```

The PDF build uses `latexmk` when it is available and otherwise falls back to
rerunning `pdflatex` until references settle.  The generated files live under
`build/`, which is ignored by git.

The atlas target records rigorous upper and lower bounds currently known to the
project.  Its lattice-construction lower bounds use finite sum-of-two-squares
search cutoffs, configurable with `D_MAX` for average coset bounds and
`EXACT_D_MAX` for exact sampled-coset counts, for example:

```bash
make atlas D_MAX=2500 EXACT_D_MAX=500
```

```bash
~/.elan/bin/lake build
```

There should be no `sorry`, `admit`, or `axiom` placeholders:

```bash
rg -n "sorry|admit|axiom" SquareFacts
```

## Formalization status

The center-bound theorem from `doc/center_bound.tex` is fully formalized.  The
main checked endpoint is:

```lean
SquareFacts.CenterBound.card_le_of_rotated_unit_square_centers
```

It proves that a finite family of pairwise-disjoint open interiors of
arbitrarily rotated unit squares, with centers in `RectangleScore.rectangle a b`
and unit direction vectors `c ^ 2 + s ^ 2 = 1`, has cardinality at most
`(a + 1) * (b + 1)`.

The per-square score lower bound is discharged in Lean through
`SquareFacts.RotatedSquare.centeredRectangleScoreMeasure_real_openUnitSquare_ge_one`.
The normalized first-quadrant theorem
`SquareFacts.QuadrantScore.quadrantScore_ge_quarter`, the four-quadrant centered
score decomposition, orientation normalization, finite summation bookkeeping,
rectangle measure bookkeeping, and integer-grid sharpness construction are all
checked.

## Continuation notes

The first center-bound theorem is complete.  Useful follow-up work is now
maintenance-oriented:

1. Keep `doc/center_bound.tex` aligned with theorem names and proof structure as
   Lean files are reorganized.
2. Optionally shorten or refactor the long measure-decomposition proofs in
   `SquareFacts/RotatedSquare.lean`.
3. Add new square-packing results on top of the checked center-bound theorem.
