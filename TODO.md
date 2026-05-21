# Formalization TODO

The first center-bound theorem is now formalized:

> If `N` interior-disjoint arbitrarily rotated unit squares have centers in an
> `a x b` rectangle, then `N <= (a + 1)(b + 1)`, with equality for integer
> `a,b`.

The main checked endpoint is:

```lean
SquareFacts.CenterBound.card_le_of_rotated_unit_square_centers
```

The supporting one-square score lower bound is also checked:

```lean
SquareFacts.RotatedSquare.centeredRectangleScoreMeasure_real_openUnitSquare_ge_one
```

## Checked Ingredients

- `SquareFacts.Basic.card_le_of_scores`: finite score bookkeeping.
- `SquareFacts.RectangleScore.card_le_of_score_ge_one`: rectangle area,
  boundary, and corner bookkeeping for pairwise-disjoint measurable sets.
- `SquareFacts.OneSquareScore.quadrantScoreCertificate_ge_quarter`: algebraic
  first-quadrant certificate lower bound.
- `SquareFacts.RegionBetween`: measure calculations for the explicit
  left-vertical and low-horizontal clipping formulas, plus the descending right
  cap, top cap, and peak-area decomposition.
- `SquareFacts.QuadrantGeometry`: containment of the explicit clipping regions
  in the normalized first-quadrant square.
- `SquareFacts.QuadrantScore.quadrantScore_ge_quarter`: normalized local
  first-quadrant score lower bound.
- `SquareFacts.RotatedSquare`: open rotated-square measurability, translation to
  centered score measure, four-quadrant decomposition, symmetry/reflection
  transport, and arbitrary-orientation normalization.
- `SquareFacts.CenterBound.card_le_of_rotated_unit_square_centers`: final
  cardinality bound for finite families of pairwise-disjoint rotated-square
  interiors.
- `SquareFacts.Sharpness`: integer-grid sharpness construction.

## Follow-Up Tasks

1. Keep `doc/center_bound.tex`, `README.md`, and this file synchronized with
   theorem names after future refactors.
2. Consider refactoring long proof blocks in `SquareFacts/RotatedSquare.lean`
   into smaller reusable measure/symmetry lemmas.
3. Consider adding a short public API section or examples showing how to apply
   `CenterBound.card_le_of_rotated_unit_square_centers`.
4. Use the completed center-bound theorem as a base for the next square-packing
   result.

## Computational Atlas Tasks

The new informal goal is to determine `N_max(a,b)` for `0 <= a,b <= 5`, with a
complete map on the `0.01` grid as the first concrete target.

1. Maintain `make atlas` as the reproducible current-bounds generator.  Its
   generated CSV and summaries live under gitignored `build/atlas/`.
2. Improve upper bounds for unresolved grid points, preferably by analytic
   families that cover regions rather than isolated points.
3. Improve lower bounds by adding explicit construction search, likely in Rust
   once the first Python atlas identifies the important unresolved regimes.
4. Promote any discovered general theorem into `doc/square_packing_book.tex`
   once the informal proof is stable.
5. Defer Lean formalization until the informal theorem statements and proof
   strategy have settled.

## Verification Commands

```bash
~/.elan/bin/lake build
rg -n "sorry|admit|axiom" SquareFacts
pdflatex -halt-on-error -interaction=nonstopmode -output-directory=/private/tmp center_bound.tex
```

Run the TeX command from `doc/`.  The generated PDF is written to
`/private/tmp/center_bound.pdf`.
