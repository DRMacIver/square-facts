import SquareFacts.RotatedSquare

namespace SquareFacts

namespace CenterBound

open RectangleScore RotatedSquare

/--
The checked final assembly for arbitrarily rotated unit-square interiors.

The remaining geometric input is the per-square score lower bound `hscore`.
All summation, disjointness, boundary, corner, and rectangle-measure bookkeeping
is discharged by `RectangleScore.card_le_of_score_ge_one`.
-/
theorem card_le_of_rotated_square_scores
    {ι : Type*} [Fintype ι] {a b : ℝ}
    (center : ι → RectangleScore.Point) (cos sin : ι → ℝ)
    (hdisj :
      Pairwise
        (fun i j =>
          Disjoint (openUnitSquare (center i) (cos i) (sin i))
            (openUnitSquare (center j) (cos j) (sin j))))
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hscore :
      ∀ i,
        (1 : ℝ) ≤
          score a b (openUnitSquare (center i) (cos i) (sin i))) :
    (Fintype.card ι : ℝ) ≤ (a + 1) * (b + 1) := by
  exact RectangleScore.card_le_of_score_ge_one
    (a := a) (b := b)
    (sets := fun i => openUnitSquare (center i) (cos i) (sin i))
    (fun i => measurableSet_openUnitSquare (center i) (cos i) (sin i))
    hdisj
    ha hb
    hscore

/--
The finite rectangle-center bound when the per-square lower bound has already
been proved in centered coordinates.

This uses `RotatedSquare.score_openUnitSquare_eq_centeredScore` to discharge the
translation/product-measure bookkeeping for each square.
-/
theorem card_le_of_centered_rotated_square_scores
    {ι : Type*} [Fintype ι] {a b : ℝ}
    (center : ι → RectangleScore.Point) (cos sin : ι → ℝ)
    (hdisj :
      Pairwise
        (fun i j =>
          Disjoint (openUnitSquare (center i) (cos i) (sin i))
            (openUnitSquare (center j) (cos j) (sin j))))
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hscore :
      ∀ i,
        (1 : ℝ) ≤
          (centeredRectangleScoreMeasure a b (center i)).real
            (openUnitSquare (0, 0) (cos i) (sin i))) :
    (Fintype.card ι : ℝ) ≤ (a + 1) * (b + 1) := by
  exact card_le_of_rotated_square_scores
    (center := center) (cos := cos) (sin := sin)
    hdisj ha hb
    (fun i => by
      rw [score_openUnitSquare_eq_centeredScore]
      exact hscore i)

/--
The final rectangle-center bound, reduced to the formal one-square score lemma.

This is the theorem surface corresponding to the geometric statement in
`doc/center_bound.tex`: the hypotheses say that the square centers lie in the
rectangle, the local direction vector is unit length, and the open square
interiors are pairwise disjoint.  The only remaining input is the per-square
score theorem `hone_square_score`.
-/
theorem card_le_of_rotated_unit_square_centers
    {ι : Type*} [Fintype ι] {a b : ℝ}
    (center : ι → RectangleScore.Point) (cos sin : ι → ℝ)
    (hcenter : ∀ i, center i ∈ rectangle a b)
    (hunit : ∀ i, (cos i) ^ 2 + (sin i) ^ 2 = 1)
    (hdisj :
      Pairwise
        (fun i j =>
          Disjoint (openUnitSquare (center i) (cos i) (sin i))
            (openUnitSquare (center j) (cos j) (sin j))))
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hone_square_score :
      ∀ i,
        center i ∈ rectangle a b →
        (cos i) ^ 2 + (sin i) ^ 2 = 1 →
        (1 : ℝ) ≤
          score a b (openUnitSquare (center i) (cos i) (sin i))) :
    (Fintype.card ι : ℝ) ≤ (a + 1) * (b + 1) := by
  exact card_le_of_rotated_square_scores
    (center := center) (cos := cos) (sin := sin)
    hdisj ha hb
    (fun i => hone_square_score i (hcenter i) (hunit i))

/--
The final rectangle-center bound, reduced to the centered-coordinate
one-square score lemma.

Compared with `card_le_of_rotated_unit_square_centers`, this theorem has already
discharged the translation from the ambient rectangle score to the centered
product score measure.  The remaining input is the four-quadrant centered score
lower bound.
-/
theorem card_le_of_rotated_unit_square_centers_centered
    {ι : Type*} [Fintype ι] {a b : ℝ}
    (center : ι → RectangleScore.Point) (cos sin : ι → ℝ)
    (hcenter : ∀ i, center i ∈ rectangle a b)
    (hunit : ∀ i, (cos i) ^ 2 + (sin i) ^ 2 = 1)
    (hdisj :
      Pairwise
        (fun i j =>
          Disjoint (openUnitSquare (center i) (cos i) (sin i))
            (openUnitSquare (center j) (cos j) (sin j))))
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hone_centered_score :
      ∀ i,
        center i ∈ rectangle a b →
        (cos i) ^ 2 + (sin i) ^ 2 = 1 →
        (1 : ℝ) ≤
          (centeredRectangleScoreMeasure a b (center i)).real
            (openUnitSquare (0, 0) (cos i) (sin i))) :
    (Fintype.card ι : ℝ) ≤ (a + 1) * (b + 1) := by
  exact card_le_of_centered_rotated_square_scores
    (center := center) (cos := cos) (sin := sin)
    hdisj ha hb
    (fun i => hone_centered_score i (hcenter i) (hunit i))

end CenterBound

end SquareFacts
