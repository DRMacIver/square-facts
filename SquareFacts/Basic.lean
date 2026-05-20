import Mathlib

open scoped BigOperators

namespace SquareFacts

/--
The finite bookkeeping lemma behind the rectangle bound.

Think of `area i`, `boundary i`, and `corner i` as the three contributions made
by the `i`th square to the rectangle score

`area + boundary / 2 + corner / 4`.

If every square has score at least `1`, and the total available area, boundary,
and corner scores are bounded by the corresponding scores of an `a` by `b`
rectangle, then the number of squares is at most `(a + 1) * (b + 1)`.
-/
theorem card_le_of_scores
    {ι : Type*} [Fintype ι] {a b : ℝ}
    (area boundary corner : ι → ℝ)
    (h_each :
      ∀ i, (1 : ℝ) ≤ area i + boundary i / 2 + corner i / 4)
    (h_area : (∑ i, area i) ≤ a * b)
    (h_boundary : (∑ i, boundary i) ≤ 2 * a + 2 * b)
    (h_corner : (∑ i, corner i) ≤ 4) :
    (Fintype.card ι : ℝ) ≤ (a + 1) * (b + 1) := by
  have h_sum_each :
      (∑ _i : ι, (1 : ℝ)) ≤
        ∑ i : ι, (area i + boundary i / 2 + corner i / 4) :=
    Finset.sum_le_sum (fun i _ => h_each i)
  have h_score :
      (Fintype.card ι : ℝ) ≤
        (∑ i, area i) + (∑ i, boundary i) / 2 + (∑ i, corner i) / 4 := by
    calc
      (Fintype.card ι : ℝ) = ∑ _i : ι, (1 : ℝ) := by simp
      _ ≤ ∑ i : ι, (area i + boundary i / 2 + corner i / 4) := h_sum_each
      _ =
          (∑ i, area i) + (∑ i, boundary i) / 2 + (∑ i, corner i) / 4 := by
        simp [Finset.sum_add_distrib, Finset.sum_div]
  have h_available :
      (∑ i, area i) + (∑ i, boundary i) / 2 + (∑ i, corner i) / 4
        ≤ a * b + (2 * a + 2 * b) / 2 + 4 / 4 := by
    nlinarith
  calc
    (Fintype.card ι : ℝ)
        ≤ (∑ i, area i) + (∑ i, boundary i) / 2 + (∑ i, corner i) / 4 :=
      h_score
    _ ≤ a * b + (2 * a + 2 * b) / 2 + 4 / 4 := h_available
    _ = (a + 1) * (b + 1) := by ring

/--
The rectangular integer grid has exactly `(a + 1) * (b + 1)` points.

This is the cardinality count for the sharpness construction: put axis-parallel
unit squares at the integer lattice points of `[0,a] × [0,b]`.
-/
theorem integer_grid_card (a b : ℕ) :
    Fintype.card (Fin (a + 1) × Fin (b + 1)) = (a + 1) * (b + 1) := by
  simp

end SquareFacts
