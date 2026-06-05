import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section

namespace CenterAreaLemma

/-- If `p^2 <= 2`, then multiplying by a square preserves the endpoint
contradiction bound. -/
theorem mul_sq_le_two_mul_sq_of_sq_le_two
    (p C : ℝ)
    (hp_sq_le_two : p ^ 2 ≤ 2) :
    (p * C) ^ 2 ≤ 2 * C ^ 2 := by
  have hmul := mul_le_mul_of_nonneg_right hp_sq_le_two (sq_nonneg C)
  calc
    (p * C) ^ 2 = p ^ 2 * C ^ 2 := by ring
    _ ≤ 2 * C ^ 2 := hmul

/-- A small quadratic certificate used to keep endpoint-failure algebra out of
large `nlinarith` calls. -/
theorem two_mul_sq_sub_mul_add_nonneg_of_discriminant
    (X B C : ℝ)
    (hdisc : B ^ 2 ≤ 8 * C) :
    0 ≤ 2 * X ^ 2 - B * X + C := by
  have hidentity :
      8 * (2 * X ^ 2 - B * X + C) =
        (4 * X - B) ^ 2 + (8 * C - B ^ 2) := by
    ring
  have hscaled_nonneg :
      0 ≤ 8 * (2 * X ^ 2 - B * X + C) := by
    rw [hidentity]
    nlinarith [sq_nonneg (4 * X - B)]
  nlinarith

/-- General quadratic certificate from a nonpositive discriminant. -/
theorem quadratic_nonneg_of_discriminant
    (X a B C : ℝ)
    (ha_pos : 0 < a)
    (hdisc : B ^ 2 ≤ 4 * a * C) :
    0 ≤ a * X ^ 2 - B * X + C := by
  have hidentity :
      4 * a * (a * X ^ 2 - B * X + C) =
        (2 * a * X - B) ^ 2 + (4 * a * C - B ^ 2) := by
    ring
  have hscaled_nonneg :
      0 ≤ 4 * a * (a * X ^ 2 - B * X + C) := by
    rw [hidentity]
    nlinarith [sq_nonneg (2 * a * X - B)]
  nlinarith

/-- Linear-programming bridge for the first endpoint in the high-`x`
large-vertical branch. -/
theorem large_vertical_nonaxis_nw_steep_high_x_lp_first_endpoint_area
    (X Y ξ ν A r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hs_pos : 0 < s)
    (hξ_lower : max 0 (A - X) ≤ ξ)
    (hcorner : (1 / 2 : ℝ) ≤ r * ξ + s * ν)
    (hrX_le_sY : r * X ≤ s * Y)
    (hendpoint :
      1 ≤ (X + Y) / 2 + X / (2 * s) +
        (Y - r * X / s) * max 0 (A - X)) :
    1 ≤ ((1 / 2 : ℝ) + ν) * X + ((1 / 2 : ℝ) + ξ) * Y := by
  have hs0 : 0 ≤ s := le_of_lt hs_pos
  have hLambda_nonneg : 0 ≤ X / s := div_nonneg hX_nonneg hs0
  have hcoef_nonneg : 0 ≤ Y - r * X / s := by
    rw [sub_nonneg]
    rw [div_le_iff₀ hs_pos]
    nlinarith
  have hcorner_scaled :
      X / (2 * s) ≤ (X / s) * (r * ξ + s * ν) := by
    have hmul := mul_le_mul_of_nonneg_left hcorner hLambda_nonneg
    calc
      X / (2 * s) = (X / s) * (1 / 2 : ℝ) := by
        field_simp [ne_of_gt hs_pos]
      _ ≤ (X / s) * (r * ξ + s * ν) := hmul
  have hξ_scaled :
      (Y - r * X / s) * max 0 (A - X) ≤ (Y - r * X / s) * ξ :=
    mul_le_mul_of_nonneg_left hξ_lower hcoef_nonneg
  have hlower :
      (X + Y) / 2 + X / (2 * s) +
          (Y - r * X / s) * max 0 (A - X) ≤
        (X + Y) / 2 + X * ν + Y * ξ := by
    calc
      (X + Y) / 2 + X / (2 * s) +
          (Y - r * X / s) * max 0 (A - X)
          ≤ (X + Y) / 2 + (X / s) * (r * ξ + s * ν) +
              (Y - r * X / s) * ξ := by
            nlinarith
      _ = (X + Y) / 2 + X * ν + Y * ξ := by
            field_simp [ne_of_gt hs_pos]
            ring
  have harea_rewrite :
      ((1 / 2 : ℝ) + ν) * X + ((1 / 2 : ℝ) + ξ) * Y =
        (X + Y) / 2 + X * ν + Y * ξ := by
    ring
  rw [harea_rewrite]
  exact le_trans hendpoint hlower

/-- Linear-programming bridge for the second endpoint in the high-`x`
large-vertical branch. -/
theorem large_vertical_nonaxis_nw_steep_high_x_lp_second_endpoint_area
    (X Y ξ ν r s : ℝ)
    (hY_nonneg : 0 ≤ Y)
    (hr_pos : 0 < r)
    (hν_lower : max 0 (Y - 1) ≤ ν)
    (hcorner : (1 / 2 : ℝ) ≤ r * ξ + s * ν)
    (hsY_le_rX : s * Y ≤ r * X)
    (hendpoint :
      1 ≤ (X + Y) / 2 + Y / (2 * r) +
        (X - s * Y / r) * max 0 (Y - 1)) :
    1 ≤ ((1 / 2 : ℝ) + ν) * X + ((1 / 2 : ℝ) + ξ) * Y := by
  have hr0 : 0 ≤ r := le_of_lt hr_pos
  have hLambda_nonneg : 0 ≤ Y / r := div_nonneg hY_nonneg hr0
  have hcoef_nonneg : 0 ≤ X - s * Y / r := by
    rw [sub_nonneg]
    rw [div_le_iff₀ hr_pos]
    nlinarith
  have hcorner_scaled :
      Y / (2 * r) ≤ (Y / r) * (r * ξ + s * ν) := by
    have hmul := mul_le_mul_of_nonneg_left hcorner hLambda_nonneg
    calc
      Y / (2 * r) = (Y / r) * (1 / 2 : ℝ) := by
        field_simp [ne_of_gt hr_pos]
      _ ≤ (Y / r) * (r * ξ + s * ν) := hmul
  have hν_scaled :
      (X - s * Y / r) * max 0 (Y - 1) ≤ (X - s * Y / r) * ν :=
    mul_le_mul_of_nonneg_left hν_lower hcoef_nonneg
  have hlower :
      (X + Y) / 2 + Y / (2 * r) +
          (X - s * Y / r) * max 0 (Y - 1) ≤
        (X + Y) / 2 + X * ν + Y * ξ := by
    calc
      (X + Y) / 2 + Y / (2 * r) +
          (X - s * Y / r) * max 0 (Y - 1)
          ≤ (X + Y) / 2 + (Y / r) * (r * ξ + s * ν) +
              (X - s * Y / r) * ν := by
            nlinarith
      _ = (X + Y) / 2 + X * ν + Y * ξ := by
            field_simp [ne_of_gt hr_pos]
            ring
  have harea_rewrite :
      ((1 / 2 : ℝ) + ν) * X + ((1 / 2 : ℝ) + ξ) * Y =
        (X + Y) / 2 + X * ν + Y * ξ := by
    ring
  rw [harea_rewrite]
  exact le_trans hendpoint hlower

/-- Area lower bound in the `sY <= rX` branch of the high-`x`
large-vertical scalar core. -/
theorem large_vertical_nonaxis_nw_steep_high_x_large_r_area
    (X Y ξ ν r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hX_lt_two : X < 2)
    (hY_nonneg : 0 ≤ Y)
    (hcenter_endpoint : (1 : ℝ) ≤ X / 2 + Y)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hsY_le_rX : s * Y ≤ r * X)
    (hν_lower : max 0 (Y - 1) ≤ ν)
    (hcorner : (1 / 2 : ℝ) ≤ r * ξ + s * ν) :
    1 ≤ ((1 / 2 : ℝ) + ν) * X + ((1 / 2 : ℝ) + ξ) * Y := by
  have hY_pos : 0 < Y := by
    by_contra hnot
    have hY_le : Y ≤ 0 := le_of_not_gt hnot
    nlinarith
  have hr_pos : 0 < r := by
    by_contra hnot
    have hr_eq : r = 0 := le_antisymm (le_of_not_gt hnot) hr0
    have hs_pos : 0 < s := by
      by_contra hsnot
      have hs_eq : s = 0 := le_antisymm (le_of_not_gt hsnot) hs0
      nlinarith
    have hsY_pos : 0 < s * Y := mul_pos hs_pos hY_pos
    nlinarith
  have hr_le_one : r ≤ 1 := by
    nlinarith [hunit, hr0, sq_nonneg (r - 1)]
  have hY_over_ge : Y / (2 * r) ≥ Y / 2 := by
    have htwo_r_pos : 0 < 2 * r := by positivity
    rw [ge_iff_le, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) htwo_r_pos]
    nlinarith
  have hendpoint :
      1 ≤ (X + Y) / 2 + Y / (2 * r) +
        (X - s * Y / r) * max 0 (Y - 1) := by
    have hbase :
        1 ≤ (X + Y) / 2 + Y / (2 * r) := by
      calc
        (1 : ℝ) ≤ X / 2 + Y := hcenter_endpoint
        _ = (X + Y) / 2 + Y / 2 := by ring
        _ ≤ (X + Y) / 2 + Y / (2 * r) := by linarith
    have hcoeff_nonneg : 0 ≤ X - s * Y / r := by
      rw [sub_nonneg]
      rw [div_le_iff₀ hr_pos]
      nlinarith
    have hmax_nonneg : 0 ≤ max 0 (Y - 1) := le_max_left 0 (Y - 1)
    have hterm_nonneg : 0 ≤ (X - s * Y / r) * max 0 (Y - 1) :=
      mul_nonneg hcoeff_nonneg hmax_nonneg
    linarith
  exact large_vertical_nonaxis_nw_steep_high_x_lp_second_endpoint_area
    X Y ξ ν r s hY_nonneg hr_pos hν_lower hcorner hsY_le_rX hendpoint

/-- First-endpoint inequality left after the LP reduction in the branch
`rX <= sY`, positive `c*s - a*r`, and `X - Y + r <= 0`: one-variable square
bound used after reducing to `D*(X+Y-s) < s+1-s^2`. -/
theorem large_vertical_nonaxis_nw_steep_high_x_endpoint_fail_S_nonneg_B_nonpos_s_bound
    (s : ℝ)
    (hs0 : 0 ≤ s)
    (hs_le_one : s ≤ 1)
    (hs_sq_ge_half : (1 / 2 : ℝ) ≤ s ^ 2) :
    2 * (s + 1 - s ^ 2) ^ 2 ≤ (s + 1) ^ 2 := by
  have hfactor :
      (s + 1) ^ 2 - 2 * (s + 1 - s ^ 2) ^ 2 =
        (2 * s ^ 2 - 1) * (-s ^ 2 + 2 * s + 1) := by
    ring
  have hleft : 0 ≤ 2 * s ^ 2 - 1 := by nlinarith
  have hs_sq_le_s : s ^ 2 ≤ s := by
    have hmul := mul_le_mul_of_nonneg_left hs_le_one hs0
    simpa [sq] using hmul
  have hright : 0 ≤ -s ^ 2 + 2 * s + 1 := by nlinarith
  have hdiff : 0 ≤ (s + 1) ^ 2 - 2 * (s + 1 - s ^ 2) ^ 2 := by
    rw [hfactor]
    exact mul_nonneg hleft hright
  linarith

/-- First-endpoint failure forces the denominator-scaled upper bound needed in
the positive `c*s - a*r`, `B <= 0` branch: core endpoint when
`s <= (s+1)X`. -/
theorem large_vertical_nonaxis_nw_steep_high_x_endpoint_fail_S_nonneg_B_nonpos_DA_core_high
    (X s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hX_le_half : X ≤ (1 / 2 : ℝ))
    (hthreshold : s ≤ (s + 1) * X) :
    0 ≤
      X * (1 - s - (1 + X - 2 * X) + 2 * (1 + X - 2 * X) * X) +
        2 * s * (X - X) * (1 - X) := by
  have hX_le_one : X ≤ 1 := by linarith
  have hs_mul : s * (1 - X) ≤ X := by nlinarith
  have hpoly_nonneg : 0 ≤ X * (1 - 2 * X) * (2 - X) := by
    exact mul_nonneg
      (mul_nonneg hX_nonneg (by linarith : 0 ≤ 1 - 2 * X))
      (by linarith : 0 ≤ 2 - X)
  have hbound : X ≤ (3 * X - 2 * X ^ 2) * (1 - X) := by
    nlinarith
  have hs_bound : s * (1 - X) ≤ (3 * X - 2 * X ^ 2) * (1 - X) :=
    le_trans hs_mul hbound
  have hmain : s ≤ 3 * X - 2 * X ^ 2 := by
    have hone_minus_pos : 0 < 1 - X := by linarith
    exact le_of_mul_le_mul_right hs_bound hone_minus_pos
  nlinarith

/-- First-endpoint failure forces the denominator-scaled upper bound needed in
the positive `c*s - a*r`, `B <= 0` branch: core endpoint when
`(s+1)X <= s`. -/
theorem large_vertical_nonaxis_nw_steep_high_x_endpoint_fail_S_nonneg_B_nonpos_DA_core_low
    (X s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hX_le_half : X ≤ (1 / 2 : ℝ))
    (hs0 : 0 ≤ s)
    (hs_le_one : s ≤ 1)
    (hs_sq_ge_half : (1 / 2 : ℝ) ≤ s ^ 2)
    (hthreshold_le : (s + 1) * X ≤ s) :
    0 ≤
      X * (1 - s - (1 + s / (s + 1) - 2 * X) +
          2 * (1 + s / (s + 1) - 2 * X) * X) +
        2 * s * (s / (s + 1) - X) * (1 - X) := by
  have hs1_pos : 0 < s + 1 := by linarith
  field_simp [ne_of_gt hs1_pos]
  nlinarith [sq_nonneg ((s + 1) * X - s), sq_nonneg (s - 1),
    sq_nonneg (2 * X - 1), sq_nonneg (s * (1 - X) - X)]

/-- First-endpoint failure forces the denominator-scaled upper bound needed in
the positive `c*s - a*r`, `B <= 0` branch: polynomial core after writing
`U = X + Y - 1` and replacing `r` by the upper bound `1 + U - 2X`. -/
theorem large_vertical_nonaxis_nw_steep_high_x_endpoint_fail_S_nonneg_B_nonpos_DA_core
    (X U s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hX_le_half : X ≤ (1 / 2 : ℝ))
    (hU_ge_X : X ≤ U)
    (hs0 : 0 ≤ s)
    (hs_le_one : s ≤ 1)
    (hs_sq_ge_half : (1 / 2 : ℝ) ≤ s ^ 2)
    (hU_lower : s ≤ (s + 1) * U) :
    0 ≤
      X * (1 - s - (1 + U - 2 * X) + 2 * (1 + U - 2 * X) * X) +
        2 * s * (U - X) * (1 - X) := by
  have hs_half : (1 / 2 : ℝ) ≤ s := by nlinarith
  have hderiv_nonneg : 0 ≤ X * (2 * X - 1) + 2 * s * (1 - X) := by
    nlinarith [sq_nonneg (2 * X - 1)]
  let E : ℝ → ℝ := fun Z =>
    X * (1 - s - (1 + Z - 2 * X) + 2 * (1 + Z - 2 * X) * X) +
      2 * s * (Z - X) * (1 - X)
  have hmono (Z W : ℝ) (hZW : Z ≤ W) : E Z ≤ E W := by
    have hdiff : E W - E Z = (W - Z) * (X * (2 * X - 1) + 2 * s * (1 - X)) := by
      dsimp [E]
      ring
    have hnonneg : 0 ≤ E W - E Z := by
      rw [hdiff]
      exact mul_nonneg (sub_nonneg.mpr hZW) hderiv_nonneg
    linarith
  by_cases hthreshold : s ≤ (s + 1) * X
  · have hbase : 0 ≤ E X := by
      exact
        large_vertical_nonaxis_nw_steep_high_x_endpoint_fail_S_nonneg_B_nonpos_DA_core_high
          X s hX_nonneg hX_le_half hthreshold
    have hle := hmono X U hU_ge_X
    dsimp [E] at hle hbase ⊢
    linarith
  · have hthreshold_le : (s + 1) * X ≤ s := le_of_not_ge hthreshold
    let T : ℝ := s / (s + 1)
    have hs1_pos : 0 < s + 1 := by linarith
    have hT_le_U : T ≤ U := by
      dsimp [T]
      rw [div_le_iff₀ hs1_pos]
      simpa [mul_comm] using hU_lower
    have hbase : 0 ≤ E T := by
      exact
        large_vertical_nonaxis_nw_steep_high_x_endpoint_fail_S_nonneg_B_nonpos_DA_core_low
          X s hX_nonneg hX_le_half hs0 hs_le_one hs_sq_ge_half hthreshold_le
    have hle := hmono T U hT_le_U
    dsimp [E] at hle ⊢
    linarith

/-- First-endpoint failure forces the denominator-scaled upper bound needed in
the positive `c*s - a*r`, `B <= 0` branch. -/
theorem large_vertical_nonaxis_nw_steep_high_x_endpoint_fail_S_nonneg_B_nonpos_DA_bound
    (X Y r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hnarrow : X + Y / 2 < 1)
    (hY_large : (1 : ℝ) ≤ Y)
    (hr0 : 0 ≤ r)
    (hs_pos : 0 < s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hr_le_s : r ≤ s)
    (hB_nonpos : X - Y + r ≤ 0)
    (hfail :
      X * (1 - r - s + 2 * r * X) + 2 * s * (Y - 1) * (1 - X) < 0) :
    (s + 1) * (X + Y - s) < s + 1 - s ^ 2 := by
  by_contra hnot
  rw [not_lt] at hnot
  let U : ℝ := X + Y - 1
  have hs0 : 0 ≤ s := le_of_lt hs_pos
  have hs_le_one : s ≤ 1 := by nlinarith [hunit_rs, hs0, sq_nonneg (s - 1)]
  have hr_sq_le_s_sq : r ^ 2 ≤ s ^ 2 :=
    (sq_le_sq₀ hr0 hs0).2 hr_le_s
  have hs_sq_ge_half : (1 / 2 : ℝ) ≤ s ^ 2 := by
    nlinarith [hunit_rs, hr_sq_le_s_sq]
  have hX_lt_half : X < (1 / 2 : ℝ) := by nlinarith
  have hX_le_half : X ≤ (1 / 2 : ℝ) := le_of_lt hX_lt_half
  have hU_ge_X : X ≤ U := by
    dsimp [U]
    linarith
  have hU_lower : s ≤ (s + 1) * U := by
    dsimp [U] at hnot ⊢
    nlinarith
  have hB_bound : r ≤ 1 + U - 2 * X := by
    dsimp [U]
    linarith
  have hcoef_nonpos : X * (2 * X - 1) ≤ 0 := by
    nlinarith
  have hreplace_r :
      X * (1 - s - (1 + U - 2 * X) + 2 * (1 + U - 2 * X) * X) ≤
        X * (1 - r - s + 2 * r * X) := by
    nlinarith
  have hcore :
      0 ≤
        X * (1 - s - (1 + U - 2 * X) + 2 * (1 + U - 2 * X) * X) +
          2 * s * (U - X) * (1 - X) :=
    large_vertical_nonaxis_nw_steep_high_x_endpoint_fail_S_nonneg_B_nonpos_DA_core
      X U s hX_nonneg hX_le_half hU_ge_X hs0 hs_le_one
      hs_sq_ge_half hU_lower
  have hfail_ge :
      0 ≤ X * (1 - r - s + 2 * r * X) + 2 * s * (Y - 1) * (1 - X) := by
    have hY_rewrite : Y - 1 = U - X := by
      dsimp [U]
      ring
    rw [hY_rewrite]
    linarith
  nlinarith

/-- First-endpoint inequality left after the LP reduction in the branch
`rX <= sY`, positive `c*s - a*r`, and `X - Y + r <= 0`, after assuming
the endpoint fails. -/
theorem large_vertical_nonaxis_nw_steep_high_x_endpoint_fail_S_nonneg_B_nonpos_square
    (X Y r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hnarrow : X + Y / 2 < 1)
    (hY_large : (1 : ℝ) ≤ Y)
    (hr0 : 0 ≤ r)
    (hs_pos : 0 < s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hr_le_s : r ≤ s)
    (hB_nonpos : X - Y + r ≤ 0)
    (hfail :
      X * (1 - r - s + 2 * r * X) + 2 * s * (Y - 1) * (1 - X) < 0) :
    2 * (X + Y - s) ^ 2 < 1 := by
  let A : ℝ := X + Y - s
  let D : ℝ := s + 1
  let N : ℝ := s + 1 - s ^ 2
  have hs0 : 0 ≤ s := le_of_lt hs_pos
  have hs_le_one : s ≤ 1 := by nlinarith [hunit_rs, hs0, sq_nonneg (s - 1)]
  have hr_sq_le_s_sq : r ^ 2 ≤ s ^ 2 :=
    (sq_le_sq₀ hr0 hs0).2 hr_le_s
  have hs_sq_ge_half : (1 / 2 : ℝ) ≤ s ^ 2 := by
    nlinarith [hunit_rs, hr_sq_le_s_sq]
  have hD_pos : 0 < D := by
    dsimp [D]
    linarith
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    nlinarith
  have hDA_lt : D * A < N := by
    dsimp [D, A, N]
    exact
      large_vertical_nonaxis_nw_steep_high_x_endpoint_fail_S_nonneg_B_nonpos_DA_bound
        X Y r s hX_nonneg hnarrow hY_large hr0 hs_pos hunit_rs
        hr_le_s hB_nonpos hfail
  have hN_pos : 0 < N := by
    have hDA_nonneg : 0 ≤ D * A := mul_nonneg (le_of_lt hD_pos) hA_nonneg
    exact lt_of_le_of_lt hDA_nonneg hDA_lt
  have hDA_sq_lt : (D * A) ^ 2 < N ^ 2 :=
    (sq_lt_sq₀ (mul_nonneg (le_of_lt hD_pos) hA_nonneg)
      (le_of_lt hN_pos)).2 hDA_lt
  have hN_sq_bound : 2 * N ^ 2 ≤ D ^ 2 := by
    dsimp [N, D]
    exact
      large_vertical_nonaxis_nw_steep_high_x_endpoint_fail_S_nonneg_B_nonpos_s_bound
        s hs0 hs_le_one hs_sq_ge_half
  have hscaled : 2 * (D * A) ^ 2 < D ^ 2 := by nlinarith
  have hD_sq_pos : 0 < D ^ 2 := sq_pos_of_pos hD_pos
  dsimp [A, D] at hscaled hD_sq_pos ⊢
  nlinarith

/-- In the positive `c*s - a*r` sign case, the `B > 0` branch is incompatible
with endpoint failure: the cleared endpoint expression is already
nonnegative. -/
theorem large_vertical_nonaxis_nw_steep_high_x_endpoint_fail_S_nonneg_B_pos_nonnegative
    (X Y r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hnarrow : X + Y / 2 < 1)
    (hY_large : (1 : ℝ) ≤ Y)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hr_le_s : r ≤ s)
    (hB_pos : 0 < X - Y + r) :
    0 ≤ X * (1 - r - s + 2 * r * X) +
      2 * s * (Y - 1) * (1 - X) := by
  have hr_gt_one_sub_X : 1 - X < r := by linarith
  have hr_pos : 0 < r := by linarith
  have hs0 : 0 ≤ s := le_trans (le_of_lt hr_pos) hr_le_s
  have hX_le_one : X ≤ 1 := by linarith
  have hsum_gt_one : 1 < s + r := by linarith
  have hbase_nonneg : 0 ≤ 1 + r - s - 2 * r ^ 2 := by
    have hfactor :
        1 + r - s - 2 * r ^ 2 = (s - r) * (s + r - 1) := by
      nlinarith [hunit_rs]
    rw [hfactor]
    exact mul_nonneg (by linarith) (by linarith)
  have hcoef_nonneg : 0 ≤ 1 - r - s + 2 * r * X := by
    have hcoef_ge :
        1 + r - s - 2 * r ^ 2 ≤ 1 - r - s + 2 * r * X := by
      nlinarith
    linarith
  have hfirst_nonneg : 0 ≤ X * (1 - r - s + 2 * r * X) :=
    mul_nonneg hX_nonneg hcoef_nonneg
  have hsecond_nonneg : 0 ≤ 2 * s * (Y - 1) * (1 - X) := by
    nlinarith [mul_nonneg hs0 (by linarith : 0 ≤ Y - 1),
      mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs0)
        (by linarith : 0 ≤ Y - 1)]
  linarith

/-- First-endpoint inequality left after the LP reduction in the branch
`rX <= sY`, in the positive `c*s - a*r` sign case. -/
theorem large_vertical_nonaxis_nw_steep_high_x_first_endpoint_S_nonneg
    (X Y a c r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : (1 : ℝ) ≤ X ^ 2 + Y ^ 2)
    (hnarrow : X + Y / 2 < 1)
    (hendpoint : (1 : ℝ) ≤ X / 2 + Y)
    (hY_large : (1 : ℝ) ≤ Y)
    (hX_lt : X < (3 / 5 : ℝ))
    (hq_lt : a * Y - c * X < 1)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hr0 : 0 ≤ r)
    (hs_pos : 0 < s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hrX_le_sY : r * X ≤ s * Y)
    (hS_nonneg : 0 ≤ c * s - a * r)
    (hlin :
      (1 : ℝ) + s * (a + c) + r * (c - a) ≤
        2 * (a * X + c * Y)) :
    (1 : ℝ) ≤ (X + Y) / 2 + X / (2 * s) +
      (Y - r * X / s) * max 0 ((1 / 2 : ℝ) - X) := by
  have hs0 : 0 ≤ s := le_of_lt hs_pos
  have hX_lt_half : X < (1 / 2 : ℝ) := by nlinarith
  have hX_le_half : X ≤ (1 / 2 : ℝ) := le_of_lt hX_lt_half
  have hmax : max 0 ((1 / 2 : ℝ) - X) = (1 / 2 : ℝ) - X :=
    max_eq_right (by linarith)
  have hr_le_s : r ≤ s := by
    by_contra hnot
    have hs_lt_r : s < r := lt_of_not_ge hnot
    have hr_pos : 0 < r := by linarith
    have hcs_lt_ar : c * s < a * r := by
      calc
        c * s ≤ c * r := by
          exact mul_le_mul_of_nonneg_left (le_of_lt hs_lt_r) hc0
        _ < a * r := by
          exact mul_lt_mul_of_pos_right hca hr_pos
    nlinarith
  by_contra hnot
  rw [not_le] at hnot
  rw [hmax] at hnot
  have hrewrite :
      (X + Y) / 2 + X / (2 * s) +
          (Y - r * X / s) * ((1 / 2 : ℝ) - X) =
        (s * (X + Y) + X +
            2 * s * (Y - r * X / s) * ((1 / 2 : ℝ) - X)) / (2 * s) := by
    field_simp [ne_of_gt hs_pos]
  rw [hrewrite] at hnot
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * s)] at hnot
  have hfail :
      X * (1 - r - s + 2 * r * X) + 2 * s * (Y - 1) * (1 - X) < 0 := by
    have hid :
        s * (X + Y) + X +
            2 * s * (Y - r * X / s) * ((1 / 2 : ℝ) - X) - 2 * s =
          X * (1 - r - s + 2 * r * X) + 2 * s * (Y - 1) * (1 - X) := by
      field_simp [ne_of_gt hs_pos]
      ring
    nlinarith
  let A : ℝ := X + Y - s
  let B : ℝ := X - Y + r
  let p : ℝ := a + c
  let d : ℝ := a - c
  have hd0 : 0 ≤ d := by
    dsimp [d]
    linarith
  have hp0 : 0 ≤ p := by
    dsimp [p]
    linarith
  have hp_sq_le_two : p ^ 2 ≤ 2 := by
    dsimp [p]
    nlinarith [hunit, mul_nonneg ha0 hc0]
  have hlin_pd : (1 : ℝ) ≤ p * A + d * B := by
    have hid :
        p * A + d * B =
          2 * (a * X + c * Y) - (s * (a + c) + r * (c - a)) := by
      dsimp [p, d, A, B]
      ring
    rw [hid]
    linarith
  by_cases hB_nonpos : B ≤ 0
  · have hA_sq_lt : 2 * A ^ 2 < 1 := by
      exact
        large_vertical_nonaxis_nw_steep_high_x_endpoint_fail_S_nonneg_B_nonpos_square
          X Y r s hX_nonneg hnarrow hY_large hr0
          hs_pos hunit_rs hr_le_s (by simpa [B] using hB_nonpos) hfail
    have hdB_nonpos : d * B ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd0 hB_nonpos
    have hone_le_pA : (1 : ℝ) ≤ p * A := by linarith
    have hpA_nonneg : 0 ≤ p * A := by linarith
    have hpA_sq_ge : (1 : ℝ) ≤ (p * A) ^ 2 := by
      have hsquares :=
        (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hpA_nonneg).2 hone_le_pA
      simpa using hsquares
    have hpA_sq_le : (p * A) ^ 2 ≤ 2 * A ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hp_sq_le_two (sq_nonneg A)
      calc
        (p * A) ^ 2 = p ^ 2 * A ^ 2 := by ring
        _ ≤ 2 * A ^ 2 := hmul
    have hpA_sq_lt_one : (p * A) ^ 2 < 1 :=
      lt_of_le_of_lt hpA_sq_le hA_sq_lt
    exact (not_lt_of_ge hpA_sq_ge hpA_sq_lt_one).elim
  · have hB_pos : 0 < B := lt_of_not_ge hB_nonpos
    have hfail_nonneg : 0 ≤
        X * (1 - r - s + 2 * r * X) + 2 * s * (Y - 1) * (1 - X) := by
      exact
        large_vertical_nonaxis_nw_steep_high_x_endpoint_fail_S_nonneg_B_pos_nonnegative
          X Y r s hX_nonneg hnarrow hY_large hunit_rs hr_le_s
          (by simpa [B] using hB_pos)
    nlinarith

/-- In the negative-`S` cone, the `r < s` branch bounds `p` by `s+r`. -/
theorem large_vertical_nonaxis_nw_steep_high_x_pd_S_nonpos_r_lt_s_p_le_sum
    (p d r s : ℝ)
    (hp0 : 0 ≤ p)
    (hd0 : 0 ≤ d)
    (hunit_pd : p ^ 2 + d ^ 2 = 2)
    (hr0 : 0 ≤ r)
    (hs_pos : 0 < s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hr_lt_s : r < s)
    (hcone : p * (s - r) ≤ d * (s + r)) :
    p ≤ s + r := by
  have hs0 : 0 ≤ s := le_of_lt hs_pos
  have hdiff_nonneg : 0 ≤ s - r := by linarith
  have hsum_nonneg : 0 ≤ s + r := by linarith
  have hleft_nonneg : 0 ≤ p * (s - r) :=
    mul_nonneg hp0 hdiff_nonneg
  have hright_nonneg : 0 ≤ d * (s + r) :=
    mul_nonneg hd0 hsum_nonneg
  have hsq_le :
      (p * (s - r)) ^ 2 ≤ (d * (s + r)) ^ 2 :=
    (sq_le_sq₀ hleft_nonneg hright_nonneg).2 hcone
  have hp_sq_le_sum_sq : p ^ 2 ≤ (s + r) ^ 2 := by
    nlinarith [hsq_le, hunit_pd, hunit_rs]
  exact (sq_le_sq₀ hp0 hsum_nonneg).1 hp_sq_le_sum_sq

/-- Pure unit-circle quadratic core for the negative-`S`, `r < s`
endpoint-failure branch. -/
theorem large_vertical_nonaxis_nw_steep_high_x_endpoint_fail_S_nonpos_r_lt_s_core_nonneg
    (X r s : ℝ)
    (hr0 : 0 ≤ r)
    (hs_pos : 0 < s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hr_lt_s : r < s) :
    0 ≤ 2 * s * (1 - X) * (1 - r - s * X) -
      r * X * (r + s - 1 - 2 * r * X) := by
  let B : ℝ := (s + 1) * (s + 1 - r)
  let C : ℝ := 2 * s * (1 - r)
  have hs0 : 0 ≤ s := le_of_lt hs_pos
  have hr_le_one : r ≤ 1 := by
    nlinarith [hunit_rs, hr0, sq_nonneg (r - 1)]
  have hs_le_one : s ≤ 1 := by
    nlinarith [hunit_rs, hs0, sq_nonneg (s - 1)]
  have hr_sq_lt_s_sq : r ^ 2 < s ^ 2 :=
    (sq_lt_sq₀ hr0 hs0).2 hr_lt_s
  have hs_sq_ge_half : (1 / 2 : ℝ) ≤ s ^ 2 := by
    nlinarith [hunit_rs, hr_sq_lt_s_sq]
  have hquad_nonneg : 0 ≤ s ^ 2 + 4 * s - 1 := by nlinarith
  have hdisc_nonpos :
      B ^ 2 - 8 * C ≤ 0 := by
    have hfactor :
        B ^ 2 - 8 * C =
          2 * (1 - r) * (s - 1) * (s ^ 2 + 4 * s - 1) := by
      dsimp [B, C]
      nlinarith [hunit_rs]
    rw [hfactor]
    rw [show 2 * (1 - r) * (s - 1) * (s ^ 2 + 4 * s - 1) =
        (2 * (1 - r) * (s ^ 2 + 4 * s - 1)) * (s - 1) by ring]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hquad_nonneg)
      (by linarith)
  have hdisc : B ^ 2 ≤ 8 * C := by linarith
  have hquad :
      0 ≤ 2 * X ^ 2 - B * X + C :=
    two_mul_sq_sub_mul_add_nonneg_of_discriminant X B C hdisc
  have hcoef :
      2 * s * (1 - r + s) + r * (r + s - 1) = B := by
    dsimp [B]
    nlinarith [hunit_rs]
  have hrewrite :
      2 * s * (1 - X) * (1 - r - s * X) -
          r * X * (r + s - 1 - 2 * r * X) =
        2 * X ^ 2 - B * X + C := by
    dsimp [C]
    rw [← hcoef]
    ring_nf
    nlinarith [hunit_rs]
  rw [hrewrite]
  exact hquad

/-- Large-vertical endpoint failure, negative `S`, `r < s`: the weighted
endpoint value is below one. -/
theorem large_vertical_nonaxis_nw_steep_high_x_endpoint_fail_S_nonpos_r_lt_s_weighted_lt_one
    (X Y r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (_hunit_dist : (1 : ℝ) ≤ X ^ 2 + Y ^ 2)
    (_hendpoint : (1 : ℝ) ≤ X / 2 + Y)
    (hnarrow : X + Y / 2 < 1)
    (hY_large : (1 : ℝ) ≤ Y)
    (_hX_lt : X < (3 / 5 : ℝ))
    (hr0 : 0 ≤ r)
    (hs_pos : 0 < s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hr_lt_s : r < s)
    (hrX_le_sY : r * X ≤ s * Y)
    (hfail :
      X * (1 - r - s + 2 * r * X) + 2 * s * (Y - 1) * (1 - X) < 0) :
    s * X + r * Y < 1 := by
  by_cases hr_pos : 0 < r
  · by_contra hnot
    rw [not_lt] at hnot
    have hX_lt_half : X < (1 / 2 : ℝ) := by nlinarith
    have hX_le_one : X ≤ 1 := by linarith
    have hscale_nonneg : 0 ≤ 2 * s * (1 - X) :=
      mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hs_pos)) (by linarith)
    have hgoal_lower : 1 - r - s * X ≤ r * (Y - 1) := by nlinarith
    have hscaled :=
      mul_le_mul_of_nonneg_left hgoal_lower hscale_nonneg
    have hscaled_rewrite :
        2 * s * (1 - X) * (1 - r - s * X) ≤
          r * (2 * s * (Y - 1) * (1 - X)) := by
      nlinarith [hscaled]
    have hfail_upper :
        2 * s * (Y - 1) * (1 - X) <
          X * (r + s - 1 - 2 * r * X) := by
      nlinarith [hfail]
    have hfail_scaled :
        r * (2 * s * (Y - 1) * (1 - X)) <
          r * (X * (r + s - 1 - 2 * r * X)) := by
      exact mul_lt_mul_of_pos_left hfail_upper hr_pos
    have hcore :
        0 ≤ 2 * s * (1 - X) * (1 - r - s * X) -
          r * X * (r + s - 1 - 2 * r * X) :=
      large_vertical_nonaxis_nw_steep_high_x_endpoint_fail_S_nonpos_r_lt_s_core_nonneg
        X r s hr0 hs_pos hunit_rs hr_lt_s
    nlinarith [hscaled_rewrite, hfail_scaled, hcore]
  · have hr_eq : r = 0 := le_antisymm (le_of_not_gt hr_pos) hr0
    have hs0 : 0 ≤ s := le_of_lt hs_pos
    have hs_le_one : s ≤ 1 := by
      nlinarith [hunit_rs, hs0, sq_nonneg (s - 1)]
    have hX_lt_one : X < 1 := by nlinarith
    nlinarith

/-- Discriminant bound for the pure unit-circle quadratic in the
negative-`S`, `s <= r` endpoint-failure branch. -/
theorem large_vertical_nonaxis_nw_steep_high_x_endpoint_fail_S_nonpos_s_le_r_discriminant
    (r s : ℝ)
    (hr0 : 0 ≤ r)
    (hs_pos : 0 < s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hs_le_r : s ≤ r) :
    (2 * s + (2 * s + 1) * (r + s - 1)) ^ 2 ≤
      16 * (r + s) * s * (r + s - 1) := by
  let A : ℝ := r + s - 1
  let T : ℝ := s * (r + s)
  have hs0 : 0 ≤ s := le_of_lt hs_pos
  have hr_le_one : r ≤ 1 := by
    nlinarith [hunit_rs, hr0, sq_nonneg (r - 1)]
  have hs_le_one : s ≤ 1 := by
    nlinarith [hunit_rs, hs0, sq_nonneg (s - 1)]
  have hsum_nonneg : 0 ≤ r + s := by linarith
  have hsum_sq_ge : (1 : ℝ) ≤ (r + s) ^ 2 := by
    nlinarith [hunit_rs, mul_nonneg hr0 hs0]
  have hsum_ge_one : (1 : ℝ) ≤ r + s :=
    (sq_le_sq₀ (by norm_num) hsum_nonneg).1 (by simpa using hsum_sq_ge)
  have hA0 : 0 ≤ A := by
    dsimp [A]
    linarith
  have hT0 : 0 ≤ T := by
    dsimp [T]
    exact mul_nonneg hs0 hsum_nonneg
  have hA_le_T : A ≤ T := by
    have hidentity : T - A = (1 - r) * (1 - s) + s ^ 2 := by
      dsimp [T, A]
      nlinarith [hunit_rs]
    have hnonneg : 0 ≤ T - A := by
      rw [hidentity]
      exact add_nonneg
        (mul_nonneg (by linarith) (by linarith))
        (sq_nonneg s)
    linarith
  have hfourT_le_elevenA : 4 * T ≤ 11 * A := by
    dsimp [T, A]
    nlinarith [hunit_rs, hr0, hs0, hs_le_r,
      sq_nonneg (r - s), sq_nonneg (r + s - 1),
      sq_nonneg (1 - r), sq_nonneg (1 - s)]
  have hA_sq_le_AT : A ^ 2 ≤ A * T := by
    nlinarith [mul_le_mul_of_nonneg_left hA_le_T hA0]
  have hfourT_sq_le_elevenAT : 4 * T ^ 2 ≤ 11 * A * T := by
    have hmul := mul_le_mul_of_nonneg_right hfourT_le_elevenA hT0
    nlinarith [hmul]
  have hB_rewrite : 2 * s + (2 * s + 1) * A = A + 2 * T := by
    dsimp [A, T]
    ring
  rw [hB_rewrite]
  dsimp [A, T]
  nlinarith [hA_sq_le_AT, hfourT_sq_le_elevenAT]

/-- Pure unit-circle quadratic core for the negative-`S`, `s <= r`
endpoint-failure branch. -/
theorem large_vertical_nonaxis_nw_steep_high_x_endpoint_fail_S_nonpos_s_le_r_core_nonneg
    (X r s : ℝ)
    (hr0 : 0 ≤ r)
    (hs_pos : 0 < s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hs_le_r : s ≤ r) :
    0 ≤ X * (1 - r - s + 2 * r * X) +
      2 * s * (r + s - 1 - X) * (1 - X) := by
  let A : ℝ := r + s - 1
  let B : ℝ := 2 * s + (2 * s + 1) * A
  let C : ℝ := 2 * s * A
  let q : ℝ := 2 * (r + s)
  have hs0 : 0 ≤ s := le_of_lt hs_pos
  have hsum_nonneg : 0 ≤ r + s := by linarith
  have hsum_sq_ge : (1 : ℝ) ≤ (r + s) ^ 2 := by
    nlinarith [hunit_rs, mul_nonneg hr0 hs0]
  have hsum_ge_one : (1 : ℝ) ≤ r + s :=
    (sq_le_sq₀ (by norm_num) hsum_nonneg).1 (by simpa using hsum_sq_ge)
  have hA0 : 0 ≤ A := by
    dsimp [A]
    linarith
  have hq_pos : 0 < q := by
    dsimp [q]
    linarith
  have hdisc : B ^ 2 ≤ 4 * q * C := by
    dsimp [B, C, q, A]
    have h :=
      large_vertical_nonaxis_nw_steep_high_x_endpoint_fail_S_nonpos_s_le_r_discriminant
        r s hr0 hs_pos hunit_rs hs_le_r
    nlinarith [h]
  have hquad :
      0 ≤ q * X ^ 2 - B * X + C :=
    quadratic_nonneg_of_discriminant X q B C hq_pos hdisc
  have hrewrite :
      X * (1 - r - s + 2 * r * X) +
          2 * s * (r + s - 1 - X) * (1 - X) =
        q * X ^ 2 - B * X + C := by
    dsimp [q, B, C, A]
    ring
  rw [hrewrite]
  exact hquad

/-- Large-vertical endpoint failure, negative `S`, `s <= r`: linear core of
the square contradiction. -/
theorem large_vertical_nonaxis_nw_steep_high_x_endpoint_fail_S_nonpos_s_le_r_C_lt_s
    (X Y r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (_hY_nonneg : 0 ≤ Y)
    (_hunit_dist : (1 : ℝ) ≤ X ^ 2 + Y ^ 2)
    (_hendpoint : (1 : ℝ) ≤ X / 2 + Y)
    (hnarrow : X + Y / 2 < 1)
    (hY_large : (1 : ℝ) ≤ Y)
    (_hX_lt : X < (3 / 5 : ℝ))
    (_hr0 : 0 ≤ r)
    (hs_pos : 0 < s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hs_le_r : s ≤ r)
    (_hrX_le_sY : r * X ≤ s * Y)
    (hfail :
      X * (1 - r - s + 2 * r * X) + 2 * s * (Y - 1) * (1 - X) < 0) :
    X + Y - r < s := by
  by_contra hnot
  rw [not_lt] at hnot
  have hX_lt_half : X < (1 / 2 : ℝ) := by nlinarith
  have hX_le_one : X ≤ 1 := by linarith
  have hA_minus_X_le : r + s - 1 - X ≤ Y - 1 := by
    linarith
  have hscale_nonneg : 0 ≤ 2 * s * (1 - X) :=
    mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hs_pos)) (by linarith)
  have hscaled :=
    mul_le_mul_of_nonneg_left hA_minus_X_le hscale_nonneg
  have hlower :
      X * (1 - r - s + 2 * r * X) +
          2 * s * (r + s - 1 - X) * (1 - X) ≤
        X * (1 - r - s + 2 * r * X) +
          2 * s * (Y - 1) * (1 - X) := by
    nlinarith [hscaled]
  have hcore :
      0 ≤ X * (1 - r - s + 2 * r * X) +
        2 * s * (r + s - 1 - X) * (1 - X) :=
    large_vertical_nonaxis_nw_steep_high_x_endpoint_fail_S_nonpos_s_le_r_core_nonneg
      X r s _hr0 hs_pos hunit_rs hs_le_r
  nlinarith [hlower, hcore, hfail]

/-- Large-vertical endpoint failure, negative `S`, `s <= r`: square
contradiction used after dropping the negative `d` term. -/
theorem large_vertical_nonaxis_nw_steep_high_x_endpoint_fail_S_nonpos_s_le_r_C_square
    (X Y r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : (1 : ℝ) ≤ X ^ 2 + Y ^ 2)
    (hendpoint : (1 : ℝ) ≤ X / 2 + Y)
    (hnarrow : X + Y / 2 < 1)
    (hY_large : (1 : ℝ) ≤ Y)
    (hX_lt : X < (3 / 5 : ℝ))
    (hr0 : 0 ≤ r)
    (hs_pos : 0 < s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hs_le_r : s ≤ r)
    (hrX_le_sY : r * X ≤ s * Y)
    (hfail :
      X * (1 - r - s + 2 * r * X) + 2 * s * (Y - 1) * (1 - X) < 0) :
    2 * (X + Y - r) ^ 2 < 1 := by
  let C : ℝ := X + Y - r
  have hs0 : 0 ≤ s := le_of_lt hs_pos
  have hr_le_one : r ≤ 1 := by
    nlinarith [hunit_rs, hr0, sq_nonneg (r - 1)]
  have hXY_nonneg : 0 ≤ X + Y := by linarith
  have hXY_sq_ge : (1 : ℝ) ≤ (X + Y) ^ 2 := by
    nlinarith [hunit_dist, mul_nonneg hX_nonneg hY_nonneg]
  have hXY_ge_one : (1 : ℝ) ≤ X + Y :=
    (sq_le_sq₀ (by norm_num) hXY_nonneg).1 (by simpa using hXY_sq_ge)
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    linarith
  have hr_sq_ge_s_sq : s ^ 2 ≤ r ^ 2 :=
    (sq_le_sq₀ hs0 hr0).2 hs_le_r
  have hs_sq_le_half : s ^ 2 ≤ (1 / 2 : ℝ) := by
    nlinarith [hunit_rs, hr_sq_ge_s_sq]
  have hC_lt_s : C < s := by
    dsimp [C]
    exact
      large_vertical_nonaxis_nw_steep_high_x_endpoint_fail_S_nonpos_s_le_r_C_lt_s
        X Y r s hX_nonneg hY_nonneg hunit_dist hendpoint hnarrow hY_large
        hX_lt hr0 hs_pos hunit_rs hs_le_r hrX_le_sY hfail
  have hC_sq_lt_s_sq : C ^ 2 < s ^ 2 :=
    (sq_lt_sq₀ hC_nonneg hs0).2 hC_lt_s
  dsimp [C] at hC_sq_lt_s_sq ⊢
  nlinarith

/-- Negative-`S` endpoint certificate in sum/difference coordinates
`p = a+c`, `d = a-c`.

The sign condition `c*s <= a*r` becomes the linear cone constraint
`p*(s-r) <= d*(s+r)`, and the sign-specific full-separation inequality becomes
`1 <= p*(X+Y-r)+d*(X-Y-s)`. -/
theorem large_vertical_nonaxis_nw_steep_high_x_first_endpoint_pd_S_nonpos
    (X Y p d r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : (1 : ℝ) ≤ X ^ 2 + Y ^ 2)
    (hendpoint : (1 : ℝ) ≤ X / 2 + Y)
    (hnarrow : X + Y / 2 < 1)
    (hY_large : (1 : ℝ) ≤ Y)
    (hX_lt : X < (3 / 5 : ℝ))
    (hp0 : 0 ≤ p)
    (hd0 : 0 ≤ d)
    (hunit_pd : p ^ 2 + d ^ 2 = 2)
    (hr0 : 0 ≤ r)
    (hs_pos : 0 < s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hcone : p * (s - r) ≤ d * (s + r))
    (hlin : (1 : ℝ) ≤ p * (X + Y - r) + d * (X - Y - s))
    (hrX_le_sY : r * X ≤ s * Y) :
    (1 : ℝ) ≤ (X + Y) / 2 + X / (2 * s) +
      (Y - r * X / s) * max 0 ((1 / 2 : ℝ) - X) := by
  have hX_lt_half : X < (1 / 2 : ℝ) := by nlinarith
  have hmax : max 0 ((1 / 2 : ℝ) - X) = (1 / 2 : ℝ) - X :=
    max_eq_right (by linarith)
  by_contra hnot
  rw [not_le] at hnot
  rw [hmax] at hnot
  have hrewrite :
      (X + Y) / 2 + X / (2 * s) +
          (Y - r * X / s) * ((1 / 2 : ℝ) - X) =
        (s * (X + Y) + X +
            2 * s * (Y - r * X / s) * ((1 / 2 : ℝ) - X)) / (2 * s) := by
    field_simp [ne_of_gt hs_pos]
  rw [hrewrite] at hnot
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * s)] at hnot
  have hfail :
      X * (1 - r - s + 2 * r * X) + 2 * s * (Y - 1) * (1 - X) < 0 := by
    have hid :
        s * (X + Y) + X +
            2 * s * (Y - r * X / s) * ((1 / 2 : ℝ) - X) - 2 * s =
          X * (1 - r - s + 2 * r * X) + 2 * s * (Y - 1) * (1 - X) := by
      field_simp [ne_of_gt hs_pos]
      ring
    nlinarith
  have hp_sq_le_two : p ^ 2 ≤ 2 := by nlinarith [hunit_pd, sq_nonneg d]
  have hE_neg : X - Y - s < 0 := by nlinarith
  by_cases hr_lt_s : r < s
  · let C : ℝ := X + Y - r
    let E : ℝ := X - Y - s
    let D : ℝ := (s + r) * C + (s - r) * E
    have hsum_pos : 0 < s + r := by linarith
    have hp_le_sum :
        p ≤ s + r :=
      large_vertical_nonaxis_nw_steep_high_x_pd_S_nonpos_r_lt_s_p_le_sum
        p d r s hp0 hd0 hunit_pd hr0 hs_pos hunit_rs hr_lt_s hcone
    have hD_eq : D = 2 * (s * X + r * Y) - 1 := by
      dsimp [D, C, E]
      nlinarith [hunit_rs]
    have hweighted_lt :
        s * X + r * Y < 1 :=
      large_vertical_nonaxis_nw_steep_high_x_endpoint_fail_S_nonpos_r_lt_s_weighted_lt_one
        X Y r s hX_nonneg hY_nonneg hunit_dist hendpoint hnarrow hY_large
        hX_lt hr0 hs_pos hunit_rs hr_lt_s hrX_le_sY hfail
    have hD_lt_one : D < 1 := by
      rw [hD_eq]
      linarith
    have hcone_E :
        d * (s + r) * E ≤ p * (s - r) * E := by
      have hmul := mul_le_mul_of_nonpos_right hcone (by
        change X - Y - s ≤ 0
        linarith)
      nlinarith
    have hupper :
        (s + r) * (p * C + d * E) ≤ p * D := by
      calc
        (s + r) * (p * C + d * E)
            = p * (s + r) * C + d * (s + r) * E := by ring
        _ ≤ p * (s + r) * C + p * (s - r) * E := by linarith
        _ = p * D := by
          dsimp [D]
          ring
    have hlin_scaled :
        s + r ≤ (s + r) * (p * C + d * E) := by
      have hmul := mul_le_mul_of_nonneg_left hlin (le_of_lt hsum_pos)
      calc
        s + r = (s + r) * (1 : ℝ) := by ring
        _ ≤ (s + r) * (p * C + d * E) := by
          exact hmul
    have hsum_le_pD : s + r ≤ p * D := le_trans hlin_scaled hupper
    have hp_pos : 0 < p := by
      by_contra hnot_pos
      have hp_nonpos : p ≤ 0 := le_of_not_gt hnot_pos
      have hp_eq : p = 0 := le_antisymm hp_nonpos hp0
      have hsum_nonpos : s + r ≤ 0 := by
        simpa [hp_eq] using hsum_le_pD
      linarith
    have hpD_lt_p : p * D < p := by
      have hmul := mul_lt_mul_of_pos_left hD_lt_one hp_pos
      simpa using hmul
    linarith [hp_le_sum, hsum_le_pD, hpD_lt_p]
  · have hs_le_r : s ≤ r := le_of_not_gt hr_lt_s
    let C : ℝ := X + Y - r
    let E : ℝ := X - Y - s
    have hCsq :
        2 * C ^ 2 < 1 := by
      dsimp [C]
      exact
        large_vertical_nonaxis_nw_steep_high_x_endpoint_fail_S_nonpos_s_le_r_C_square
          X Y r s hX_nonneg hY_nonneg hunit_dist hendpoint hnarrow
          hY_large hX_lt hr0 hs_pos hunit_rs hs_le_r hrX_le_sY hfail
    have hdE_nonpos : d * E ≤ 0 := by
      exact mul_nonpos_of_nonneg_of_nonpos hd0 (by
        dsimp [E]
        linarith)
    have hone_le_pC : (1 : ℝ) ≤ p * C := by
      dsimp [C, E] at hdE_nonpos
      linarith [hlin, hdE_nonpos]
    have hpC_nonneg : 0 ≤ p * C := by linarith [hone_le_pC]
    have hpC_sq_ge : (1 : ℝ) ≤ (p * C) ^ 2 := by
      have hsquares :=
        (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hpC_nonneg).2 hone_le_pC
      rw [show ((1 : ℝ) ^ 2) = 1 by norm_num] at hsquares
      exact hsquares
    have hpC_sq_le_twoC_sq : (p * C) ^ 2 ≤ 2 * C ^ 2 :=
      mul_sq_le_two_mul_sq_of_sq_le_two p C hp_sq_le_two
    have hpC_sq_lt_one : (p * C) ^ 2 < 1 := by
      exact lt_of_le_of_lt hpC_sq_le_twoC_sq hCsq
    exact (not_lt_of_ge hpC_sq_ge hpC_sq_lt_one).elim

/-- First-endpoint inequality left after the LP reduction in the branch
`rX <= sY`, in the nonpositive `c*s - a*r` sign case. -/
theorem large_vertical_nonaxis_nw_steep_high_x_first_endpoint_S_nonpos
    (X Y a c r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : (1 : ℝ) ≤ X ^ 2 + Y ^ 2)
    (hnarrow : X + Y / 2 < 1)
    (hendpoint : (1 : ℝ) ≤ X / 2 + Y)
    (hY_large : (1 : ℝ) ≤ Y)
    (hX_lt : X < (3 / 5 : ℝ))
    (hq_lt : a * Y - c * X < 1)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hr0 : 0 ≤ r)
    (hs_pos : 0 < s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hrX_le_sY : r * X ≤ s * Y)
    (hS_nonpos : c * s - a * r ≤ 0)
    (hlin :
      (1 : ℝ) + a * (s + r) + c * (r - s) ≤
        2 * (a * X + c * Y)) :
    (1 : ℝ) ≤ (X + Y) / 2 + X / (2 * s) +
      (Y - r * X / s) * max 0 ((1 / 2 : ℝ) - X) := by
  let p : ℝ := a + c
  let d : ℝ := a - c
  have hp0 : 0 ≤ p := by dsimp [p]; linarith
  have hd0 : 0 ≤ d := by dsimp [d]; linarith
  have hunit_pd : p ^ 2 + d ^ 2 = 2 := by
    have hid : p ^ 2 + d ^ 2 = 2 * (a ^ 2 + c ^ 2) := by
      dsimp [p, d]
      ring
    rw [hid, hunit]
    norm_num
  have hcone : p * (s - r) ≤ d * (s + r) := by
    have hid : d * (s + r) - p * (s - r) = 2 * (a * r - c * s) := by
      dsimp [p, d]
      ring
    have hnonneg : 0 ≤ d * (s + r) - p * (s - r) := by
      rw [hid]
      linarith
    linarith
  have hlin_pd : (1 : ℝ) ≤ p * (X + Y - r) + d * (X - Y - s) := by
    have hid :
        p * (X + Y - r) + d * (X - Y - s) =
          2 * (a * X + c * Y) - (a * (s + r) + c * (r - s)) := by
      dsimp [p, d]
      ring
    rw [hid]
    linarith
  exact
    large_vertical_nonaxis_nw_steep_high_x_first_endpoint_pd_S_nonpos
      X Y p d r s hX_nonneg hY_nonneg hunit_dist hendpoint hnarrow
      hY_large hX_lt hp0 hd0 hunit_pd hr0 hs_pos hunit_rs hcone
      hlin_pd hrX_le_sY

/-- First-endpoint inequality left after the LP reduction in the branch
`rX <= sY`. -/
theorem large_vertical_nonaxis_nw_steep_high_x_first_endpoint_of_full_separation
    (X Y a c r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : (1 : ℝ) ≤ X ^ 2 + Y ^ 2)
    (hnarrow : X + Y / 2 < 1)
    (hendpoint : (1 : ℝ) ≤ X / 2 + Y)
    (hY_large : (1 : ℝ) ≤ Y)
    (hX_lt : X < (3 / 5 : ℝ))
    (hq_lt : a * Y - c * X < 1)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hr0 : 0 ≤ r)
    (hs_pos : 0 < s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hfull :
      (1 / 2 : ℝ) + (|c * s - a * r| + (a * s + c * r)) / 2 ≤
        a * X + c * Y)
    (hrX_le_sY : r * X ≤ s * Y) :
    (1 : ℝ) ≤ (X + Y) / 2 + X / (2 * s) +
      (Y - r * X / s) * max 0 ((1 / 2 : ℝ) - X) := by
  by_cases hS_nonneg : 0 ≤ c * s - a * r
  · have habs : |c * s - a * r| = c * s - a * r :=
      abs_of_nonneg hS_nonneg
    have hlin :
        (1 : ℝ) + s * (a + c) + r * (c - a) ≤
          2 * (a * X + c * Y) := by
      rw [habs] at hfull
      linarith
    exact
      large_vertical_nonaxis_nw_steep_high_x_first_endpoint_S_nonneg
        X Y a c r s hX_nonneg hY_nonneg hunit_dist hnarrow hendpoint
        hY_large hX_lt hq_lt ha0 hc0 hca hunit hr0 hs_pos hunit_rs
        hrX_le_sY hS_nonneg hlin
  · have hS_nonpos : c * s - a * r ≤ 0 := le_of_not_ge hS_nonneg
    have habs : |c * s - a * r| = -(c * s - a * r) :=
      abs_of_nonpos hS_nonpos
    have hlin :
        (1 : ℝ) + a * (s + r) + c * (r - s) ≤
          2 * (a * X + c * Y) := by
      rw [habs] at hfull
      linarith
    exact
      large_vertical_nonaxis_nw_steep_high_x_first_endpoint_S_nonpos
        X Y a c r s hX_nonneg hY_nonneg hunit_dist hnarrow hendpoint
        hY_large hX_lt hq_lt ha0 hc0 hca hunit hr0 hs_pos hunit_rs
        hrX_le_sY hS_nonpos hlin

/-- Scalar core for the large-vertical steep northwest high-`x` branch after
full separation between the moving squares has been derived.

Here `X = B.x - C.x`, `Y = C.y - B.y`, `ξ = C.x - 1/2`, and
`ν = C.y - 1/2`.  The hypotheses are exactly the coordinate facts retained
from the right-lower/northeast-corner setup, the high-`x` interval for `S_B`,
the `aY - cX < 1` branch, full separation of `S_B` and `S_C`, and corner
clearance of `S_C` from the fixed square. -/
theorem large_vertical_nonaxis_nw_steep_high_x_full_separation_area_lower
    (X Y ξ ν a c r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : (1 : ℝ) ≤ X ^ 2 + Y ^ 2)
    (hnarrow : X + Y / 2 < 1)
    (hendpoint : (1 : ℝ) ≤ X / 2 + Y)
    (hY_large : (1 : ℝ) ≤ Y)
    (hX_lt : X < (3 / 5 : ℝ))
    (hξ_nonneg : 0 ≤ ξ)
    (hξ_X_lower : (1 / 2 : ℝ) ≤ ξ + X)
    (hν_lower : max 0 (Y - 1) ≤ ν)
    (hq_lt : a * Y - c * X < 1)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hfull :
      (1 / 2 : ℝ) + (|c * s - a * r| + (a * s + c * r)) / 2 ≤
        a * X + c * Y)
    (hcorner_clear : (1 / 2 : ℝ) ≤ r * ξ + s * ν) :
    (1 : ℝ) ≤ ((1 / 2 : ℝ) + ν) * X + ((1 / 2 : ℝ) + ξ) * Y := by
  have hX_lt_two : X < 2 := by linarith
  by_cases hlarge : s * Y ≤ r * X
  · exact large_vertical_nonaxis_nw_steep_high_x_large_r_area
      X Y ξ ν r s hX_nonneg hX_lt_two hY_nonneg hendpoint hr0 hs0 hunit_rs
      hlarge hν_lower hcorner_clear
  have hrX_le_sY : r * X ≤ s * Y := le_of_not_ge hlarge
  have hs_pos : 0 < s := by
    by_contra hnot
    have hs_eq : s = 0 := le_antisymm (le_of_not_gt hnot) hs0
    have hr_sq : r ^ 2 = 1 := by nlinarith
    have hr_eq_one : r = 1 := by
      have hsqr : r ^ 2 = (1 : ℝ) ^ 2 := by simpa using hr_sq
      exact (sq_eq_sq₀ hr0 (by norm_num)).mp hsqr
    have hX_nonpos : X ≤ 0 := by
      nlinarith
    have hX_eq_zero : X = 0 := le_antisymm hX_nonpos hX_nonneg
    nlinarith
  have hξ_lower : max 0 ((1 / 2 : ℝ) - X) ≤ ξ := by
    apply max_le
    · exact hξ_nonneg
    · linarith
  have hendpoint_first :
      (1 : ℝ) ≤ (X + Y) / 2 + X / (2 * s) +
        (Y - r * X / s) * max 0 ((1 / 2 : ℝ) - X) :=
    large_vertical_nonaxis_nw_steep_high_x_first_endpoint_of_full_separation
      X Y a c r s hX_nonneg hY_nonneg hunit_dist hnarrow hendpoint hY_large
      hX_lt hq_lt ha0 hc0 hca hunit hr0 hs_pos hunit_rs hfull hrX_le_sY
  exact large_vertical_nonaxis_nw_steep_high_x_lp_first_endpoint_area
    X Y ξ ν (1 / 2 : ℝ) r s hX_nonneg hs_pos hξ_lower hcorner_clear
    hrX_le_sY hendpoint_first

end CenterAreaLemma
