# Formalization TODO

This file tracks the remaining work needed to turn the current partial
formalization into the full theorem:

> If `N` interior-disjoint arbitrarily rotated unit squares have centers in an
> `a × b` rectangle, then `N ≤ (a + 1)(b + 1)`, with equality for integer
> `a,b`.

The current Lean build has no `sorry`, `admit`, or `axiom` placeholders.  The
main checked endpoint is still conditional:

```lean
SquareFacts.CenterBound.card_le_of_rotated_square_scores
```

It proves the cardinality bound assuming each square has rectangle score at
least `1`.

## Immediate Lean targets

1. Prove the full local first-quadrant score theorem in
   `SquareFacts/QuadrantScore.lean`.

   Target shape:

   ```lean
   theorem quadrantScore_ge_quarter
       {c s b d : ℝ}
       (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
       (hb0 : 0 ≤ b) (hd0 : 0 ≤ d) :
       (1 : ℝ) / 4 ≤ QuadrantScore.quadrantScore c s b d
   ```

2. Finish the middle-regime cap-covering assembly for the quadrant theorem.

   Existing algebraic helpers:

   - `OneSquareScore.descending_right_cap_covered`
   - `OneSquareScore.top_triangle_cap_covered`
   - `OneSquareScore.right_distance_le_one`
   - `OneSquareScore.top_distance_le_one`

   The measured descending right cap, measured top cap, and their boundary-slice
   coverage lemmas are now checked in `RegionBetween` and connected to the
   actual `verticalSlice`/`horizontalSlice` terms in `QuadrantScore`.  The
   remaining task is to assemble these cap estimates with the clipped area
   decomposition to prove the full middle-regime quadrant inequality.

3. Handle boundary equality cases carefully.

   The formal square is open.  Do not assume a boundary slice belongs to the
   square at equality.  The current bridge lemmas use hypotheses named
   `hb_strict_or_tilt` and `hd_strict_or_tilt` for this reason.  Axis-aligned
   equality cases such as `s = 0` at an intercept need a separate argument,
   probably using area/corner terms rather than the same slice containment.

4. Sum the four quadrant contributions to prove the one-square rectangle score
   lower bound for a normalized square centered at the origin.

5. Transport the origin-centered normalized statement to an arbitrary square
   center inside an axis-parallel rectangle.

6. Normalize an arbitrary orientation `(c,s)` with `c ^ 2 + s ^ 2 = 1` to the
   first-octant assumptions used by `OneSquareScore` and `QuadrantScore`:

   ```lean
   0 ≤ s
   s ≤ c
   c ^ 2 + s ^ 2 = 1
   ```

   This should use reflections, coordinate swaps, and square symmetries.  Be
   cautious about how these transformations interact with rectangle sides and
   boundary contributions.

7. Use the resulting per-square score theorem to discharge the `hscore`
   hypothesis in:

   ```lean
   SquareFacts.CenterBound.card_le_of_rotated_square_scores
   ```

   The desired final theorem should no longer assume `hscore`.

## Checked ingredients already available

- `SquareFacts.Basic.card_le_of_scores`: finite score bookkeeping.
- `SquareFacts.RectangleScore.card_le_of_score_ge_one`: rectangle area,
  boundary, and corner bookkeeping for pairwise-disjoint measurable sets.
- `SquareFacts.RotatedSquare.openUnitSquare`: open arbitrarily rotated unit
  square interior, with openness and measurability.
- `SquareFacts.OneSquareScore.quadrantScoreCertificate_ge_quarter`: algebraic
  first-quadrant certificate lower bound.
- `SquareFacts.RegionBetween`: measure calculations for the explicit
  left-vertical and low-horizontal clipping formulas, plus the descending
  right cap, top cap, and peak-area decomposition used by the middle-regime
  argument.
- `SquareFacts.QuadrantGeometry`: containment of the explicit clipping regions
  in the normalized first-quadrant square.
- `SquareFacts.QuadrantScore`: actual local quadrant score and checked bridges
  from the explicit left-vertical, low-horizontal, descending-right-cap, and
  top-cap measure certificates into that score.
- `SquareFacts.Sharpness`: integer-grid sharpness construction.

## Verification commands

```bash
~/.elan/bin/lake build
rg -n "sorry|admit|axiom" SquareFacts
```

No TeX build has been verified in this environment; the Lean build is the
authoritative formal check.
