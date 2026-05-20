# Square Facts

Mathematics and formal proofs for square-packing questions.

See `TODO.md` for the current formalization handoff and open Lean tasks.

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
- `SquareFacts/RegionBetween.lean` begins the checked measure-theoretic bridge
  for the one-square lemma, using mathlib's `regionBetween` API to identify
  the explicit clipping and cap formulas with actual Lebesgue area plus
  boundary slice length.
- `SquareFacts/QuadrantGeometry.lean` proves that those explicit measured
  clipping regions lie inside the normalized first-quadrant rotated square in
  the corresponding cases.
- `SquareFacts/QuadrantScore.lean` defines the actual local first-quadrant
  score and checks the bridge from the explicit measured clipping and cap
  formulas into that score, including the coordinate swaps needed for
  horizontal/top formulas.
- `SquareFacts/RectangleScore.lean` contains the checked measure-theoretic
  bookkeeping for the rectangle score: pairwise-disjoint measurable sets whose
  individual scores are at least `1` have cardinality at most
  `(a + 1) * (b + 1)`.
- `SquareFacts/RotatedSquare.lean` defines the open interior of an arbitrarily
  rotated unit square and proves the basic open/measurable facts needed to use
  it with the rectangle score.
- `SquareFacts/CenterBound.lean` contains the checked final assembly theorem
  for finite families of rotated-square interiors once the per-square score
  lower bound has been supplied.
- `SquareFacts/Sharpness.lean` contains the checked integer-grid sharpness
  construction: the centers lie in the rectangle, the open interiors of the
  axis-parallel unit squares are pairwise disjoint, and the cardinality is
  `(a + 1) * (b + 1)`.

## Verification

```bash
~/.elan/bin/lake build
```

There should be no `sorry`, `admit`, or `axiom` placeholders:

```bash
rg -n "sorry|admit|axiom" SquareFacts
```

## Formalization status

The theorem is not yet fully formalized.  The checked Lean endpoint is the
conditional assembly theorem
`SquareFacts.CenterBound.card_le_of_rotated_square_scores`: for a finite family
of pairwise-disjoint rotated-square interiors, if each individual square has
rectangle score at least `1`, then the number of squares is at most
`(a + 1) * (b + 1)`.

The main missing input is the per-square score theorem:

```lean
-- Informal target shape, not currently present as a theorem.
∀ center c s,
  center ∈ RectangleScore.rectangle a b →
  c ^ 2 + s ^ 2 = 1 →
  1 ≤ RectangleScore.score a b
    (RotatedSquare.openUnitSquare center c s)
```

The finite summation, rectangle measure, side measure, corner bookkeeping, and
integer-grid sharpness construction are checked.  The open rotated square is
defined and measurable.  The normalized first-quadrant algebraic inequalities
are checked.  The measure calculations for the explicit clipping and cap
formulas are checked.  `SquareFacts/QuadrantScore.lean` defines the actual
local first-quadrant score and proves that the left-vertical, low-horizontal,
descending right-cap, and top-cap measured certificates are bounded by the
corresponding local score terms in their checked regimes.

## Continuation notes

The next useful local target is a complete first-quadrant score theorem in
`SquareFacts/QuadrantScore.lean`, with a shape like:

```lean
theorem quadrantScore_ge_quarter
    {c s b d : ℝ}
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hb0 : 0 ≤ b) (hd0 : 0 ≤ d) :
    (1 : ℝ) / 4 ≤ QuadrantScore.quadrantScore c s b d
```

Useful checked ingredients for that theorem:

- `QuadrantScore.quadrantScore_ge_quarter_of_corner` handles the case where
  the clipping corner `(b,d)` lies inside the closed-axis quadrant square.
- `QuadrantScore.quadrantScore_ge_quarter_leftVertical` handles the
  left-of-peak vertical clipping case when the top of the clipping rectangle is
  strictly above the square slice.
- `QuadrantScore.quadrantScore_ge_quarter_lowHorizontal` handles the
  low-horizontal clipping case after swapping coordinates.
- `OneSquareScore.descending_right_cap_covered` and
  `OneSquareScore.top_triangle_cap_covered` are the algebraic cap-covering
  inequalities intended for the middle regime, but they are not yet connected
  to actual measured subsets.

Important subtlety: the formal square is the open interior.  Equality cases on
the boundary of the square cannot simply reuse the same boundary-slice subset
proofs.  This is why `QuadrantScore` has hypotheses named
`hb_strict_or_tilt` and `hd_strict_or_tilt`.  In the axis-aligned equality
cases, the would-be slice lies on the open square boundary and must be handled
by area/corner or by a separate limiting-free argument that respects strict
membership.

After the quadrant theorem is done, the remaining high-level tasks are:

1. Sum the four reflected quadrants to prove the one-square score lower bound
   for a normalized rotated square centered at the origin.
2. Transport that theorem to an arbitrary square center inside an
   axis-parallel rectangle.
3. Normalize arbitrary orientations to the first-octant parameters used by
   `OneSquareScore` and `QuadrantScore`.
4. Use the resulting per-square score theorem to discharge the `hscore`
   hypothesis in `CenterBound.card_le_of_rotated_square_scores`.
