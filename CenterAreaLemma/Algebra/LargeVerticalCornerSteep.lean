import Mathlib.Data.Real.Basic
import Mathlib.Tactic

noncomputable section

namespace CenterAreaLemma

private theorem southeast_steep_oblique_mt_slack_le
    (m t Q : ℝ)
    (hm0 : 0 ≤ m)
    (hm1 : m ≤ 1)
    (ht0 : 0 ≤ t)
    (htQ : t ≤ Q)
    (hQ : Q = (1 / 2 : ℝ) - m / 5)
    (hmt_lt_one : m * t < 1) :
    m * t * (Q - t) / (1 - m * t) ≤ (1 / 16 : ℝ) := by
  have hden_pos : 0 < 1 - m * t := by linarith
  have hQ_nonneg : 0 ≤ Q := by
    rw [hQ]
    nlinarith
  have hmt_nonneg : 0 ≤ m * t := mul_nonneg hm0 ht0
  have hQt_nonneg : 0 ≤ Q - t := by linarith
  rw [div_le_iff₀ hden_pos]
  have ht_quad : t * (Q - t) ≤ Q ^ 2 / 4 := by
    nlinarith [sq_nonneg (t - Q / 2)]
  have hpart1 : 16 * (m * t * (Q - t)) ≤ 4 * m * Q ^ 2 := by
    nlinarith [mul_nonneg hm0 hQt_nonneg, mul_nonneg hm0 ht0]
  have hpart2 : m * t ≤ m * Q :=
    mul_le_mul_of_nonneg_left htQ hm0
  have hsum :
      16 * (m * t * (Q - t)) + m * t ≤ 4 * m * Q ^ 2 + m * Q := by
    linarith
  have hpoly : 4 * m * Q ^ 2 + m * Q ≤ 1 := by
    rw [hQ]
    nlinarith [sq_nonneg (m - (25 / 28 : ℝ)), hm0, hm1]
  nlinarith

private theorem southeast_steep_oblique_unit_a_gt_two_thirds
    (a c : ℝ)
    (hc_pos : 0 < c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1) :
    (2 / 3 : ℝ) < a := by
  by_contra hnot
  have ha_le : a ≤ (2 / 3 : ℝ) := le_of_not_gt hnot
  have ha_pos : 0 < a := lt_trans hc_pos hca
  nlinarith [sq_nonneg (a - c)]

private theorem southeast_steep_oblique_mQ_le_three_tenths
    (m Q : ℝ)
    (hm1 : m ≤ 1)
    (hQ : Q = (1 / 2 : ℝ) - m / 5) :
    m * Q ≤ (3 / 10 : ℝ) := by
  rw [hQ]
  nlinarith

private theorem southeast_steep_oblique_A_le_Q
    (a c : ℝ)
    (hc_pos : 0 < c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1) :
    (1 - (1 - a) / c) / 2 ≤ (1 / 2 : ℝ) - (c / a) / 5 := by
  have ha_pos : 0 < a := lt_trans hc_pos hca
  have ha_gt_two_thirds :
      (2 / 3 : ℝ) < a :=
    southeast_steep_oblique_unit_a_gt_two_thirds a c hc_pos hca hunit
  have ha_le_one : a ≤ (1 : ℝ) := by
    nlinarith [hunit, sq_nonneg c]
  have hcle :
      c / a / 5 ≤ (1 - a) / c / 2 := by
    have hpoly : 2 * c ^ 2 ≤ 5 * a * (1 - a) := by
      nlinarith
    field_simp [ne_of_gt ha_pos, ne_of_gt hc_pos]
    nlinarith
  nlinarith

private theorem southeast_steep_oblique_final_sq_lt_five_fourths
    (X Y : ℝ)
    (hX0 : 0 ≤ X)
    (hY0 : 0 ≤ Y)
    (hX : X < (3 / 10 : ℝ))
    (hY : Y < (17 / 16 : ℝ)) :
    X ^ 2 + Y ^ 2 < (5 / 4 : ℝ) := by
  have hXsq : X ^ 2 < (3 / 10 : ℝ) ^ 2 :=
    (sq_lt_sq₀ hX0 (by norm_num : (0 : ℝ) ≤ 3 / 10)).2 hX
  have hYsq : Y ^ 2 < (17 / 16 : ℝ) ^ 2 :=
    (sq_lt_sq₀ hY0 (by norm_num : (0 : ℝ) ≤ 17 / 16)).2 hY
  nlinarith

private theorem southeast_steep_oblique_active_branch_X_lt_one
    (X Y U V : ℝ)
    (hX0 : 0 ≤ X)
    (hY_large : (1 : ℝ) ≤ Y)
    (hU0 : 0 ≤ U)
    (hV0 : 0 ≤ V)
    (hD : (V + (1 / 2 : ℝ)) * X + (U + (1 / 2 : ℝ)) * Y < 1) :
    X < (1 : ℝ) := by
  have hVX_nonneg : 0 ≤ V * X := mul_nonneg hV0 hX0
  have hY0 : 0 ≤ Y := le_trans zero_le_one hY_large
  have hUY_nonneg : 0 ≤ U * Y := mul_nonneg hU0 hY0
  nlinarith

private theorem southeast_steep_oblique_active_branch_dual_lower
    (X Y U V a c : ℝ)
    (hX0 : 0 ≤ X)
    (hbeta : (1 / 2 : ℝ) ≤ U + X)
    (hc_pos : 0 < c)
    (hbranch : a * X < c * Y)
    (hoblique : (1 / 2 : ℝ) ≤ a * U + c * V) :
    (Y - a * X / c) * ((1 / 2 : ℝ) - X) + X / (2 * c) ≤
      Y * U + X * V := by
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  have hlambda_nonneg : 0 ≤ Y - a * X / c := by
    have hlt : a * X / c < Y := by
      rw [div_lt_iff₀ hc_pos]
      simpa [mul_comm, mul_left_comm, mul_assoc] using hbranch
    linarith
  have hU_lower : (1 / 2 : ℝ) - X ≤ U := by
    linarith
  have hpart1 :
      (Y - a * X / c) * ((1 / 2 : ℝ) - X) ≤
        (Y - a * X / c) * U :=
    mul_le_mul_of_nonneg_left hU_lower hlambda_nonneg
  have hcoef_nonneg : 0 ≤ X / c := div_nonneg hX0 (le_of_lt hc_pos)
  have hpart2 :
      X / (2 * c) ≤ (X / c) * (a * U + c * V) := by
    have hmul :=
      mul_le_mul_of_nonneg_left hoblique hcoef_nonneg
    convert hmul using 1
    field_simp [hc_ne]
  have hcombine :
      (Y - a * X / c) * U + (X / c) * (a * U + c * V) =
        Y * U + X * V := by
    field_simp [hc_ne]
    ring
  nlinarith

private theorem southeast_steep_oblique_active_branch_gap_of_dual
    (X Y U V a c : ℝ)
    (hc_pos : 0 < c)
    (hdual :
      (Y - a * X / c) * ((1 / 2 : ℝ) - X) + X / (2 * c) ≤
        Y * U + X * V)
    (hD : (V + (1 / 2 : ℝ)) * X + (U + (1 / 2 : ℝ)) * Y < 1) :
    (Y - 1) * (1 - X) <
      X * (((1 - (1 - a) / c) / 2) - a * X / c) := by
  have hstrict :
      (Y - a * X / c) * ((1 / 2 : ℝ) - X) + X / (2 * c) +
          (X + Y) / 2 < 1 := by
    nlinarith
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  field_simp [hc_ne] at hstrict ⊢
  nlinarith

private theorem southeast_steep_oblique_active_branch_gap
    (X Y U V a c : ℝ)
    (hX0 : 0 ≤ X)
    (hbeta : (1 / 2 : ℝ) ≤ U + X)
    (hc_pos : 0 < c)
    (hbranch : a * X < c * Y)
    (hoblique : (1 / 2 : ℝ) ≤ a * U + c * V)
    (hD : (V + (1 / 2 : ℝ)) * X + (U + (1 / 2 : ℝ)) * Y < 1) :
    (Y - 1) * (1 - X) <
      X * (((1 - (1 - a) / c) / 2) - a * X / c) := by
  have hdual :
      (Y - a * X / c) * ((1 / 2 : ℝ) - X) + X / (2 * c) ≤
        Y * U + X * V :=
    southeast_steep_oblique_active_branch_dual_lower
      X Y U V a c hX0 hbeta hc_pos hbranch hoblique
  exact southeast_steep_oblique_active_branch_gap_of_dual
    X Y U V a c hc_pos hdual hD

private theorem southeast_steep_oblique_active_branch_t_lt_A
    (X Y U V a c : ℝ)
    (hX0 : 0 ≤ X)
    (hY_large : (1 : ℝ) ≤ Y)
    (hU0 : 0 ≤ U)
    (hV0 : 0 ≤ V)
    (hbeta : (1 / 2 : ℝ) ≤ U + X)
    (hc_pos : 0 < c)
    (hbranch : a * X < c * Y)
    (hoblique : (1 / 2 : ℝ) ≤ a * U + c * V)
    (hD : (V + (1 / 2 : ℝ)) * X + (U + (1 / 2 : ℝ)) * Y < 1) :
    a * X / c < (1 - (1 - a) / c) / 2 := by
  have hX_lt_one : X < (1 : ℝ) :=
    southeast_steep_oblique_active_branch_X_lt_one X Y U V hX0 hY_large hU0
      hV0 hD
  have hgap :
      (Y - 1) * (1 - X) <
        X * (((1 - (1 - a) / c) / 2) - a * X / c) :=
    southeast_steep_oblique_active_branch_gap
      X Y U V a c hX0 hbeta hc_pos hbranch hoblique hD
  by_contra hnot
  have hA_le_t :
      (1 - (1 - a) / c) / 2 ≤ a * X / c := le_of_not_gt hnot
  have hleft_nonneg : 0 ≤ (Y - 1) * (1 - X) := by
    nlinarith [sub_nonneg.mpr hY_large]
  have hright_nonpos :
      X * (((1 - (1 - a) / c) / 2) - a * X / c) ≤ 0 := by
    have hdiff_nonpos :
        ((1 - (1 - a) / c) / 2) - a * X / c ≤ 0 := by
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos hX0 hdiff_nonpos
  linarith

private theorem southeast_steep_oblique_active_branch_t_lt_Q
    (X Y U V a c : ℝ)
    (hX0 : 0 ≤ X)
    (hY_large : (1 : ℝ) ≤ Y)
    (hU0 : 0 ≤ U)
    (hV0 : 0 ≤ V)
    (hbeta : (1 / 2 : ℝ) ≤ U + X)
    (hc_pos : 0 < c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hbranch : a * X < c * Y)
    (hoblique : (1 / 2 : ℝ) ≤ a * U + c * V)
    (hD : (V + (1 / 2 : ℝ)) * X + (U + (1 / 2 : ℝ)) * Y < 1) :
    a * X / c < (1 / 2 : ℝ) - (c / a) / 5 := by
  have htA :
      a * X / c < (1 - (1 - a) / c) / 2 :=
    southeast_steep_oblique_active_branch_t_lt_A
      X Y U V a c hX0 hY_large hU0 hV0 hbeta hc_pos hbranch hoblique hD
  have hAQ :
      (1 - (1 - a) / c) / 2 ≤ (1 / 2 : ℝ) - (c / a) / 5 :=
    southeast_steep_oblique_A_le_Q a c hc_pos hca hunit
  exact lt_of_lt_of_le htA hAQ

private theorem southeast_steep_oblique_active_branch_X_lt_three_tenths
    (X Y U V a c : ℝ)
    (hX0 : 0 ≤ X)
    (hY_large : (1 : ℝ) ≤ Y)
    (hU0 : 0 ≤ U)
    (hV0 : 0 ≤ V)
    (hbeta : (1 / 2 : ℝ) ≤ U + X)
    (hc_pos : 0 < c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hbranch : a * X < c * Y)
    (hoblique : (1 / 2 : ℝ) ≤ a * U + c * V)
    (hD : (V + (1 / 2 : ℝ)) * X + (U + (1 / 2 : ℝ)) * Y < 1) :
    X < (3 / 10 : ℝ) := by
  have ha_pos : 0 < a := lt_trans hc_pos hca
  have hm_pos : 0 < c / a := div_pos hc_pos ha_pos
  have hm_le_one : c / a ≤ (1 : ℝ) := by
    rw [div_le_iff₀ ha_pos]
    linarith
  have hX_eq : X = (c / a) * (a * X / c) := by
    field_simp [ne_of_gt ha_pos, ne_of_gt hc_pos]
  have ht_lt :
      a * X / c < (1 / 2 : ℝ) - (c / a) / 5 :=
    southeast_steep_oblique_active_branch_t_lt_Q
      X Y U V a c hX0 hY_large hU0 hV0 hbeta hc_pos hca hunit hbranch
      hoblique hD
  have hX_lt_mQ :
      X < (c / a) * ((1 / 2 : ℝ) - (c / a) / 5) := by
    have hmul :=
      mul_lt_mul_of_pos_left ht_lt hm_pos
    nlinarith
  have hmQ :
      (c / a) * ((1 / 2 : ℝ) - (c / a) / 5) ≤ (3 / 10 : ℝ) :=
    southeast_steep_oblique_mQ_le_three_tenths (c / a)
      ((1 / 2 : ℝ) - (c / a) / 5) hm_le_one rfl
  linarith

private theorem southeast_steep_oblique_active_branch_Y_lt_seventeen_sixteenths
    (X Y U V a c : ℝ)
    (hX0 : 0 ≤ X)
    (hY_large : (1 : ℝ) ≤ Y)
    (hU0 : 0 ≤ U)
    (hV0 : 0 ≤ V)
    (hbeta : (1 / 2 : ℝ) ≤ U + X)
    (hc_pos : 0 < c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hbranch : a * X < c * Y)
    (hoblique : (1 / 2 : ℝ) ≤ a * U + c * V)
    (hD : (V + (1 / 2 : ℝ)) * X + (U + (1 / 2 : ℝ)) * Y < 1) :
    Y < (17 / 16 : ℝ) := by
  have ha_pos : 0 < a := lt_trans hc_pos hca
  let m : ℝ := c / a
  let t : ℝ := a * X / c
  let Q : ℝ := (1 / 2 : ℝ) - m / 5
  let A : ℝ := (1 - (1 - a) / c) / 2
  have hm0 : 0 ≤ m := by
    dsimp [m]
    exact div_nonneg (le_of_lt hc_pos) (le_of_lt ha_pos)
  have hm1 : m ≤ (1 : ℝ) := by
    dsimp [m]
    rw [div_le_iff₀ ha_pos]
    linarith
  have ht0 : 0 ≤ t := by
    dsimp [t]
    exact div_nonneg (mul_nonneg (le_of_lt ha_pos) hX0) (le_of_lt hc_pos)
  have hX_eq : X = m * t := by
    dsimp [m, t]
    field_simp [ne_of_gt ha_pos, ne_of_gt hc_pos]
  have hX_lt_one : X < (1 : ℝ) :=
    southeast_steep_oblique_active_branch_X_lt_one X Y U V hX0 hY_large hU0
      hV0 hD
  have hden_pos : 0 < 1 - X := by linarith
  have hmt_lt_one : m * t < (1 : ℝ) := by
    nlinarith
  have htQ_lt : t < Q := by
    dsimp [t, Q, m]
    exact southeast_steep_oblique_active_branch_t_lt_Q
      X Y U V a c hX0 hY_large hU0 hV0 hbeta hc_pos hca hunit hbranch
      hoblique hD
  have htQ : t ≤ Q := le_of_lt htQ_lt
  have hgap :
      (Y - 1) * (1 - X) < X * (A - t) := by
    dsimp [A, t]
    exact southeast_steep_oblique_active_branch_gap
      X Y U V a c hX0 hbeta hc_pos hbranch hoblique hD
  have hAQ : A ≤ Q := by
    dsimp [A, Q, m]
    exact southeast_steep_oblique_A_le_Q a c hc_pos hca hunit
  have hgapQ :
      (Y - 1) * (1 - X) < X * (Q - t) := by
    have hright_le : X * (A - t) ≤ X * (Q - t) := by
      have hdiff_le : A - t ≤ Q - t := by linarith
      exact mul_le_mul_of_nonneg_left hdiff_le hX0
    exact lt_of_lt_of_le hgap hright_le
  have hslack :
      Y - 1 < X * (Q - t) / (1 - X) := by
    rw [lt_div_iff₀ hden_pos]
    exact hgapQ
  have hslack_mt :
      Y - 1 < m * t * (Q - t) / (1 - m * t) := by
    have hnum_eq : X * (Q - t) = m * t * (Q - t) := by
      nlinarith
    have hden_eq : 1 - X = 1 - m * t := by
      nlinarith
    simpa [hnum_eq, hden_eq] using hslack
  have hhelper :
      m * t * (Q - t) / (1 - m * t) ≤ (1 / 16 : ℝ) :=
    southeast_steep_oblique_mt_slack_le m t Q hm0 hm1 ht0 htQ rfl
      hmt_lt_one
  linarith

/-- Active scalar branch after excluding `c*Y ≤ a*X`.

The certificate uses the dual LP lower bound from `U+X ≥ 1/2` and
`a*U+c*V ≥ 1/2`, then changes variables to `m = c/a` and `t = aX/c`.
This is the only scalar branch left after the cheap oblique-transfer branch
is ruled out. -/
theorem southeast_steep_oblique_active_branch_sq_lt_five_fourths
    (X Y U V a c : ℝ)
    (hX0 : 0 ≤ X)
    (hY_large : (1 : ℝ) ≤ Y)
    (hU0 : 0 ≤ U)
    (hV0 : 0 ≤ V)
    (hbeta : (1 / 2 : ℝ) ≤ U + X)
    (hc_pos : 0 < c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hbranch : a * X < c * Y)
    (hoblique : (1 / 2 : ℝ) ≤ a * U + c * V)
    (hD : (V + (1 / 2 : ℝ)) * X + (U + (1 / 2 : ℝ)) * Y < 1) :
    X ^ 2 + Y ^ 2 < (5 / 4 : ℝ) := by
  have hY0 : 0 ≤ Y := le_trans zero_le_one hY_large
  exact southeast_steep_oblique_final_sq_lt_five_fourths X Y hX0 hY0
    (southeast_steep_oblique_active_branch_X_lt_three_tenths
      X Y U V a c hX0 hY_large hU0 hV0 hbeta hc_pos hca hunit hbranch
      hoblique hD)
    (southeast_steep_oblique_active_branch_Y_lt_seventeen_sixteenths
      X Y U V a c hX0 hY_large hU0 hV0 hbeta hc_pos hca hunit hbranch
      hoblique hD)

private theorem southeast_steep_oblique_cross_branch_impossible
    (X Y a c : ℝ)
    (hX0 : 0 ≤ X)
    (hY_large : (1 : ℝ) ≤ Y)
    (hc_pos : 0 < c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (U V : ℝ)
    (hV0 : 0 ≤ V)
    (hbranch : c * Y ≤ a * X)
    (hoblique : (1 / 2 : ℝ) ≤ a * U + c * V)
    (hD : (V + (1 / 2 : ℝ)) * X + (U + (1 / 2 : ℝ)) * Y < 1) :
    False := by
  have ha_pos : 0 < a := lt_trans hc_pos hca
  have ha_le_one : a ≤ 1 := by nlinarith [hunit, sq_nonneg c]
  have hcoef : c * Y / a ≤ X := by
    rw [div_le_iff₀ ha_pos]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hbranch
  have hoblique_scaled :
      Y / (2 * a) ≤ Y * U + (c * Y / a) * V := by
    have hY_nonneg : 0 ≤ Y := le_trans zero_le_one hY_large
    have hoblique_inv : (2⁻¹ : ℝ) ≤ a * U + c * V := by
      simpa [one_div] using hoblique
    have hmul : Y / 2 ≤ Y * (a * U + c * V) := by
      simpa [one_div] using mul_le_mul_of_nonneg_left hoblique_inv hY_nonneg
    have ha_ne : a ≠ 0 := ne_of_gt ha_pos
    calc
      Y / (2 * a) = (Y / 2) / a := by
        field_simp [ha_ne]
      _ ≤ (Y * (a * U + c * V)) / a :=
        div_le_div_of_nonneg_right hmul (le_of_lt ha_pos)
      _ = Y * U + (c * Y / a) * V := by
        field_simp [ha_ne]
  have htransfer : (c * Y / a) * V ≤ X * V :=
    mul_le_mul_of_nonneg_right hcoef hV0
  have hlower : Y / (2 * a) ≤ Y * U + X * V := by
    linarith
  have hD_lower :
      Y / (2 * a) + (X + Y) / 2 ≤
        (V + (1 / 2 : ℝ)) * X + (U + (1 / 2 : ℝ)) * Y := by
    nlinarith
  have hY_over_a_ge : Y / a ≥ Y := by
    have htmp : Y * a ≤ Y := by
      nlinarith
    exact (le_div_iff₀ ha_pos).2 htmp
  have hD_ge_one :
      (1 : ℝ) ≤ Y / (2 * a) + (X + Y) / 2 := by
    have hhalf : Y / 2 ≤ Y / (2 * a) := by
      have htmp : Y ≤ Y / a := hY_over_a_ge
      nlinarith
    nlinarith
  linarith

/-- Scalar distance bound for the steep southeast no-top/oblique branch.

This is the missing input for the arbitrary-`S_B`-frame nonseparation margin:
the full center facts, support inequality, top failure, and oblique clearance
force the displacement to have squared norm below `5/4`. -/
theorem southeast_steep_oblique_center_sq_lt_five_fourths
    (X Y U V a c : ℝ)
    (hX0 : 0 ≤ X)
    (hY_large : (1 : ℝ) ≤ Y)
    (hU0 : 0 ≤ U)
    (hV0 : 0 ≤ V)
    (hbeta : (1 / 2 : ℝ) ≤ U + X)
    (heta_low : Y ≤ V + 1)
    (hc0 : 0 ≤ c)
    (hc_pos : 0 < c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hsupport : (1 : ℝ) ≤ c * X + a * Y)
    (htop_fail : V < (a + c) / 2)
    (hoblique : (1 / 2 : ℝ) ≤ a * U + c * V)
    (hD : (V + (1 / 2 : ℝ)) * X + (U + (1 / 2 : ℝ)) * Y < 1) :
    X ^ 2 + Y ^ 2 < (5 / 4 : ℝ) := by
  by_cases hcross : c * Y ≤ a * X
  · exact False.elim
      (southeast_steep_oblique_cross_branch_impossible X Y a c hX0
        hY_large hc_pos hca hunit U V hV0 hcross hoblique hD)
  · have hbranch : a * X < c * Y := lt_of_not_ge hcross
    exact southeast_steep_oblique_active_branch_sq_lt_five_fourths
      X Y U V a c hX0 hY_large hU0 hV0 hbeta hc_pos hca hunit hbranch
      hoblique hD

end CenterAreaLemma
