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

1. Maintain `make atlas` as the reproducible current-bounds updater.  The
   persistent working file is `atlas/bounds.csv`; derived summaries live under
   gitignored `build/atlas/`.
2. Improve upper bounds for unresolved grid points, preferably by analytic
   families that cover regions rather than isolated points.
3. Improve lower bounds with the Rust `packing-search` tool, starting from
   unresolved regimes identified by the atlas.
4. Keep numerical construction candidates in `witnesses/candidates/`, certify
   them with `make certify-packing`, and only promote lower bounds through
   committed certificates in `witnesses/certificates/`.
5. Promote any discovered general theorem into `doc/square_packing_book.tex`
   once the informal proof is stable.
6. Defer Lean formalization until the informal theorem statements and proof
   strategy have settled.
7. Continue improving the witness-tightening pass.  The current Rust tool can
   shrink a valid arrangement's enclosing center rectangle before
   certification; future work should tune its objective, try longer runs, and
   run it systematically over important saved witnesses.
8. Investigate the small-width strip recursion.  For small `s` and grid step
   `epsilon` with `sqrt(s^2 + epsilon^2) < 1/2`, either
   `N_max(s,t+epsilon) = N_max(s,t)` or a new square has center coordinate in
   `[t,t+epsilon]`; its inscribed circle covers a downward interval, giving a
   candidate recursion of the form
   `N_max(s,t+epsilon) <= max(N_max(s,t), N_max(s,t') + 1)` for the first grid
   level `t' < t` not fully covered by that circle.  Make this precise and
   turn it into atlas upper-bound propagation if sound.
9. Do focused work on small rectangles `(a,b)`: these look like the easiest
   source of impossibility results, they feed subadditivity and strip
   recursion, and they will provide pruning information for any future
   exhaustive search.
10. Generalize the new area-diameter obstruction for three squares.  The
    current rules prove `N_max(a,b) <= 2` from `ab < 1` plus
    `a^2 + b^2 < 2`, and from the sharper diagonal-sensitive area condition;
    look for analogous area, diameter, and angle arguments for four or more
    squares in small rectangles.
11. Sharpen strip obstructions beyond consecutive-center spacing.  The current
    ordered-strip rule proves
    `N_max(w,h) <= floor(h / sqrt(1 - w^2)) + 1` for `w < 1`; stronger
    arguments need to use more than adjacent vertical gaps.
12. Improve diameter-cover upper bounds.  The current atlas only tries small
    rectangular grids of diameter-`< 1` cells; triangular, staggered, or
    adaptive covers may close additional small-rectangle cells.

## Verification Commands

```bash
make check
make atlas
```

The atlas reports are written to `build/atlas/`; the persistent atlas itself is
`atlas/bounds.csv`.
