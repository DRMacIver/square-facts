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

end CenterBound

end SquareFacts
