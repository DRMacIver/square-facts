import Mathlib

namespace SquareFacts

namespace ElementaryObstructions

/--
Two-dimensional endpoint lemma for the compact corner calculation.

Inside the first-quadrant disk `X ^ 2 + Y ^ 2 <= 2`, if a nonnegative unit
weight `(α, β)` sees the displacement `(X, Y)` at least as far as it sees
`(1, 1)`, then the elementary corner expression is already at least `1`.

Equivalently, the weighted hypothesis rules out `X < 1` and `Y < 1`, while the
disk bound prevents both coordinates from crossing `1` in the wrong direction.
-/
lemma one_le_x_add_y_sub_mul_of_weighted_unit_sum
    {α β X Y : ℝ}
    (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β)
    (hunit : α ^ 2 + β ^ 2 = 1)
    (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hweighted : α + β ≤ α * X + β * Y)
    (hdisk : X ^ 2 + Y ^ 2 ≤ 2) :
    1 ≤ X + Y - X * Y := by
  have hnot_both_lt : ¬ (X < 1 ∧ Y < 1) := by
    intro hlt
    have hlt_strict : α * X + β * Y < α + β := by
      have hdrop :
          α + β - (α * X + β * Y) = α * (1 - X) + β * (1 - Y) := by
        ring
      have hdiff_pos : 0 < α * (1 - X) + β * (1 - Y) := by
        by_cases hα_ne : α = 0
        · subst α
          have hβ_pos : 0 < β := by nlinarith
          have hterm_pos : 0 < β * (1 - Y) :=
            mul_pos hβ_pos (by linarith)
          nlinarith
        · have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hα_ne)
          have hterm_pos : 0 < α * (1 - X) :=
            mul_pos hα_pos (by linarith)
          have hterm_nonneg : 0 ≤ β * (1 - Y) :=
            mul_nonneg hβ0 (by linarith)
          nlinarith
      linarith
    linarith
  by_cases hX_lt : X < 1
  · have hY_ge : 1 ≤ Y := by
      by_contra hnot
      exact hnot_both_lt ⟨hX_lt, lt_of_not_ge hnot⟩
    have hcorner : 0 ≤ (1 - X) * (Y - 1) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  · have hX_ge : 1 ≤ X := le_of_not_gt hX_lt
    have hY_le : Y ≤ 1 := by
      have hX_sq_ge : 1 ≤ X ^ 2 := by
        have hsq : (1 : ℝ) ^ 2 ≤ X ^ 2 :=
          (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hX).2 hX_ge
        nlinarith
      have hY_sq_le' : Y ^ 2 ≤ (1 : ℝ) ^ 2 := by nlinarith
      exact (sq_le_sq₀ hY (by norm_num : (0 : ℝ) ≤ 1)).1 hY_sq_le'
    have hcorner : 0 ≤ (X - 1) * (1 - Y) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith

/--
Weighted endpoint form with larger corner supports.

If the two side-support coefficients `K` and `H` are at least `1`, the preceding
endpoint lemma immediately upgrades `X + Y - X * Y >= 1` to the determinant
lower bound used in the adjacent-corner branch.
-/
lemma weighted_unit_sum_cornerSupport_det_ge_one
    {α β H K X Y : ℝ}
    (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β)
    (hunit : α ^ 2 + β ^ 2 = 1)
    (hH : 1 ≤ H) (hK : 1 ≤ K)
    (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hweighted : α + β ≤ α * X + β * Y)
    (hdisk : X ^ 2 + Y ^ 2 ≤ 2) :
    1 ≤ K * X + H * Y - X * Y := by
  have hbase : 1 ≤ X + Y - X * Y :=
    one_le_x_add_y_sub_mul_of_weighted_unit_sum
      hα0 hβ0 hunit hX hY hweighted hdisk
  have hKextra : 0 ≤ (K - 1) * X := mul_nonneg (by linarith) hX
  have hHextra : 0 ≤ (H - 1) * Y := mul_nonneg (by linarith) hY
  have hrewrite :
      K * X + H * Y - X * Y =
        (X + Y - X * Y) + (K - 1) * X + (H - 1) * Y := by
    ring
  rw [hrewrite]
  nlinarith

end ElementaryObstructions

end SquareFacts
