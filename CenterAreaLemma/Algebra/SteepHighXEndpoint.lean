import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section

namespace CenterAreaLemma

/-- If `0 <= D < U/2`, then the doubled square is below `U^2/2`. -/
theorem two_sq_lt_half_sq_of_lt_half
    (D U : ℝ)
    (hD_nonneg : 0 ≤ D)
    (hU_pos : 0 < U)
    (hD_lt : D < U / 2) :
    2 * D ^ 2 < U ^ 2 / 2 := by
  have hU_half_pos : 0 < U / 2 := by positivity
  have hD_sq_lt : D ^ 2 < (U / 2) ^ 2 :=
    (sq_lt_sq₀ hD_nonneg (le_of_lt hU_half_pos)).2 hD_lt
  nlinarith

/-- If `0 <= U <= 2`, then `U^2/2 <= U`. -/
theorem half_sq_le_self_of_nonneg_of_le_two
    (U : ℝ)
    (hU_nonneg : 0 ≤ U)
    (hU_le_two : U ≤ 2) :
    U ^ 2 / 2 ≤ U := by
  have hmul := mul_le_mul_of_nonneg_left hU_le_two hU_nonneg
  nlinarith

/-- If `p^2 <= 2`, then multiplying by a square preserves the bound used in
endpoint contradictions. -/
theorem mul_sq_le_two_mul_sq_of_sq_le_two
    (p C : ℝ)
    (hp_sq_le_two : p ^ 2 ≤ 2) :
    (p * C) ^ 2 ≤ 2 * C ^ 2 := by
  have hmul := mul_le_mul_of_nonneg_right hp_sq_le_two (sq_nonneg C)
  calc
    (p * C) ^ 2 = p ^ 2 * C ^ 2 := by ring
    _ ≤ 2 * C ^ 2 := hmul

/-- In the positive-`S` cone, the support cone is nonempty only when `r <= s`. -/
theorem wrongHalf_steep_high_x_pd_S_nonneg_r_le_s
    (p d r s : ℝ)
    (hp0 : 0 ≤ p)
    (hd0 : 0 ≤ d)
    (hunit_pd : p ^ 2 + d ^ 2 = 2)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hcone : d * (s + r) ≤ p * (s - r)) :
    r ≤ s := by
  by_contra hnot
  have hsr_neg : s - r < 0 := by linarith
  have hsum_pos : 0 < s + r := by linarith
  have hleft_nonneg : 0 ≤ d * (s + r) :=
    mul_nonneg hd0 (le_of_lt hsum_pos)
  have hright_nonpos : p * (s - r) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hp0 (le_of_lt hsr_neg)
  have hleft_eq : d * (s + r) = 0 := by linarith
  have hd_eq : d = 0 := by nlinarith
  have hp_pos : 0 < p := by nlinarith
  have hright_neg : p * (s - r) < 0 :=
    mul_neg_of_pos_of_neg hp_pos hsr_neg
  nlinarith

/-- One-variable square bound used in the positive-`S`, `B <= 0` endpoint
failure branch. -/
theorem wrongHalf_steep_high_x_endpoint_fail_S_nonneg_B_nonpos_s_bound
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

/-- Core scalar inequality for the positive-`S`, `B <= 0` endpoint-failure
branch. -/
theorem wrongHalf_steep_high_x_endpoint_fail_S_nonneg_B_nonpos_core
    (X Y r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hY_lt : Y < 1)
    (hr0 : 0 ≤ r)
    (hr_le_s : r ≤ s)
    (hr_le_Y_sub_X : r ≤ Y - X)
    (hfail : s * (X + Y) + X < 2 * s) :
    2 * (X + Y - s) ^ 2 < 1 := by
  let A : ℝ := X + Y - s
  let D : ℝ := s + 1
  let N : ℝ := s + 1 - s ^ 2
  have hs0 : 0 ≤ s := le_trans hr0 hr_le_s
  have hs_pos : 0 < s := by nlinarith [hunit_rs, hr0, hs0]
  have hD_pos : 0 < D := by dsimp [D]; linarith
  have hs_le_one : s ≤ 1 := by nlinarith [hunit_rs, hs0, sq_nonneg (s - 1)]
  have hr_sq_le_s_sq : r ^ 2 ≤ s ^ 2 :=
    (sq_le_sq₀ hr0 hs0).2 hr_le_s
  have hs_sq_ge_half : (1 / 2 : ℝ) ≤ s ^ 2 := by
    nlinarith [hunit_rs, hr_sq_le_s_sq]
  have hXY_nonneg : 0 ≤ X + Y := by linarith
  have hXY_sq_ge : (1 : ℝ) ≤ (X + Y) ^ 2 := by
    nlinarith [hunit_dist, mul_nonneg hX_nonneg hY_nonneg]
  have hXY_ge_one : (1 : ℝ) ≤ X + Y :=
    (sq_le_sq₀ (by norm_num) hXY_nonneg).1 (by simpa using hXY_sq_ge)
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    linarith
  have hD_mul_A_nonneg : 0 ≤ D * A := mul_nonneg (le_of_lt hD_pos) hA_nonneg
  have hDXY_lt : D * (X + Y) < 2 * s + 1 := by
    dsimp [D]
    nlinarith [hfail, hY_lt]
  have hD_A_lt_N : D * A < N := by
    dsimp [A, D, N]
    nlinarith [hDXY_lt]
  have hN_pos : 0 < N := lt_of_le_of_lt hD_mul_A_nonneg hD_A_lt_N
  have hD_A_sq_lt : (D * A) ^ 2 < N ^ 2 :=
    (sq_lt_sq₀ hD_mul_A_nonneg (le_of_lt hN_pos)).2 hD_A_lt_N
  have hN_sq_bound : 2 * N ^ 2 ≤ D ^ 2 := by
    dsimp [N, D]
    exact wrongHalf_steep_high_x_endpoint_fail_S_nonneg_B_nonpos_s_bound
      s hs0 hs_le_one hs_sq_ge_half
  have hscaled : 2 * (D * A) ^ 2 < D ^ 2 := by
    nlinarith
  have hD_sq_pos : 0 < D ^ 2 := sq_pos_of_pos hD_pos
  dsimp [A, D] at hscaled hD_sq_pos ⊢
  nlinarith

/-- Scalar endpoint-failure bound for the positive-`S` cone when
`X - Y + r <= 0`. -/
theorem wrongHalf_steep_high_x_endpoint_fail_S_nonneg_B_nonpos_square
    (X Y r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hY_lt : Y < 1)
    (hr_le_s : r ≤ s)
    (hr0 : 0 ≤ r)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hfail : s * (X + Y) + X < 2 * s)
    (hB_nonpos : X - Y + r ≤ 0) :
    2 * (X + Y - s) ^ 2 < 1 := by
  have hB : r ≤ Y - X := by linarith
  exact wrongHalf_steep_high_x_endpoint_fail_S_nonneg_B_nonpos_core
    X Y r s hX_nonneg hY_nonneg hunit_dist hunit_rs hY_lt hr0 hr_le_s hB
    hfail

/-- Algebraic rewrite for the positive-`B` endpoint expression. -/
theorem wrongHalf_steep_high_x_endpoint_fail_S_nonneg_B_pos_rewrite
    (X Y r s : ℝ)
    (hunit_rs : r ^ 2 + s ^ 2 = 1) :
    (s + r) * (X + Y - s) + (s - r) * (X - Y + r) =
      2 * (s * X + r * Y) - 1 := by
  nlinarith

/-- Lower bound for the simplified positive-`B` endpoint expression. -/
theorem wrongHalf_steep_high_x_endpoint_fail_S_nonneg_B_pos_D_nonneg
    (X Y r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (_hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hendpoint : (1 : ℝ) ≤ X / 2 + Y)
    (_hnarrow : X + Y / 2 < 1)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (_hX_lt : X < (3 / 5 : ℝ))
    (hY_lt : Y < 1)
    (hr0 : 0 ≤ r)
    (hs_pos : 0 < s)
    (hr_le_s : r ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (_hrX_le_sY : r * X ≤ s * Y)
    (hfail : s * (X + Y) + X < 2 * s)
    (hB_pos : 0 < X - Y + r) :
    0 ≤ 2 * (s * X + r * Y) - 1 := by
  nlinarith

/-- Reduced positive-`B` upper bound at the lower endpoint `Y = 4/5`. -/
theorem wrongHalf_steep_high_x_endpoint_fail_S_nonneg_B_pos_reduced_upper_Y_min
    (r s : ℝ)
    (hr0 : 0 ≤ r)
    (hs_pos : 0 < s)
    (hr_le_s : r ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1) :
    2 * s ^ 2 * (2 - (4 / 5 : ℝ)) +
        (2 * r * (4 / 5 : ℝ) - 1) * (s + 1) ≤
      ((s + r) ^ 2 / 2) * (s + 1) := by
  have hs0 : 0 ≤ s := le_of_lt hs_pos
  have hr_sq_le_s_sq : r ^ 2 ≤ s ^ 2 :=
    (sq_le_sq₀ hr0 hs0).2 hr_le_s
  have hs_sq_ge_half : (1 / 2 : ℝ) ≤ s ^ 2 := by
    nlinarith [hunit_rs, hr_sq_le_s_sq]
  have hs_le_one : s ≤ 1 := by
    nlinarith [hunit_rs, hs0, sq_nonneg (s - 1)]
  nlinarith

/-- Reduced positive-`B` upper bound at the upper endpoint `Y = 1`. -/
theorem wrongHalf_steep_high_x_endpoint_fail_S_nonneg_B_pos_reduced_upper_Y_one
    (r s : ℝ)
    (hr0 : 0 ≤ r)
    (hs_pos : 0 < s)
    (hr_le_s : r ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1) :
    2 * s ^ 2 * (2 - (1 : ℝ)) + (2 * r * (1 : ℝ) - 1) * (s + 1) ≤
      ((s + r) ^ 2 / 2) * (s + 1) := by
  have hs0 : 0 ≤ s := le_of_lt hs_pos
  have hr_sq_le_s_sq : r ^ 2 ≤ s ^ 2 :=
    (sq_le_sq₀ hr0 hs0).2 hr_le_s
  have hs_sq_ge_half : (1 / 2 : ℝ) ≤ s ^ 2 := by
    nlinarith [hunit_rs, hr_sq_le_s_sq]
  have hs_le_one : s ≤ 1 := by
    nlinarith [hunit_rs, hs0, sq_nonneg (s - 1)]
  nlinarith

/-- Denominator-free endpoint upper bound after eliminating `X` using endpoint
failure in the positive-`B` branch. -/
theorem wrongHalf_steep_high_x_endpoint_fail_S_nonneg_B_pos_reduced_upper
    (Y r s : ℝ)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (hY_lt : Y < 1)
    (hr0 : 0 ≤ r)
    (hs_pos : 0 < s)
    (hr_le_s : r ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1) :
    2 * s ^ 2 * (2 - Y) + (2 * r * Y - 1) * (s + 1) ≤
      ((s + r) ^ 2 / 2) * (s + 1) := by
  let M : ℝ → ℝ := fun Z =>
    ((s + r) ^ 2 / 2) * (s + 1) -
      (2 * s ^ 2 * (2 - Z) + (2 * r * Z - 1) * (s + 1))
  have hM_min : 0 ≤ M (4 / 5) := by
    dsimp [M]
    have h :=
      wrongHalf_steep_high_x_endpoint_fail_S_nonneg_B_pos_reduced_upper_Y_min
        r s hr0 hs_pos hr_le_s hunit_rs
    linarith
  have hM_one : 0 ≤ M 1 := by
    dsimp [M]
    have h :=
      wrongHalf_steep_high_x_endpoint_fail_S_nonneg_B_pos_reduced_upper_Y_one
        r s hr0 hs_pos hr_le_s hunit_rs
    linarith
  let t : ℝ := 5 * (1 - Y)
  have ht_nonneg : 0 ≤ t := by
    dsimp [t]
    linarith
  have hone_sub_t_nonneg : 0 ≤ 1 - t := by
    dsimp [t]
    linarith
  have hM_affine : M Y = t * M (4 / 5) + (1 - t) * M 1 := by
    dsimp [M, t]
    ring
  have hM_nonneg : 0 ≤ M Y := by
    rw [hM_affine]
    exact add_nonneg (mul_nonneg ht_nonneg hM_min)
      (mul_nonneg hone_sub_t_nonneg hM_one)
  dsimp [M] at hM_nonneg
  linarith

/-- Upper bound for the simplified positive-`B` endpoint expression. -/
theorem wrongHalf_steep_high_x_endpoint_fail_S_nonneg_B_pos_D_lt_half_sum_sq
    (X Y r s : ℝ)
    (_hX_nonneg : 0 ≤ X)
    (_hY_nonneg : 0 ≤ Y)
    (_hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (_hendpoint : (1 : ℝ) ≤ X / 2 + Y)
    (_hnarrow : X + Y / 2 < 1)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (_hX_lt : X < (3 / 5 : ℝ))
    (hY_lt : Y < 1)
    (hr0 : 0 ≤ r)
    (hs_pos : 0 < s)
    (hr_le_s : r ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (_hrX_le_sY : r * X ≤ s * Y)
    (hfail : s * (X + Y) + X < 2 * s)
    (hB_pos : 0 < X - Y + r) :
    2 * (s * X + r * Y) - 1 < (s + r) ^ 2 / 2 := by
  have hs1_pos : 0 < s + 1 := by linarith
  have hX_mul_bound : X * (s + 1) < s * (2 - Y) := by
    nlinarith [hfail]
  have hX_scaled : 2 * s * (X * (s + 1)) < 2 * s * (s * (2 - Y)) :=
    mul_lt_mul_of_pos_left hX_mul_bound (by positivity)
  have hred :=
    wrongHalf_steep_high_x_endpoint_fail_S_nonneg_B_pos_reduced_upper
      Y r s hY_gt hY_lt hr0 hs_pos hr_le_s hunit_rs
  have hmul :
      (2 * (s * X + r * Y) - 1) * (s + 1) <
        ((s + r) ^ 2 / 2) * (s + 1) := by
    nlinarith
  exact lt_of_mul_lt_mul_right hmul (le_of_lt hs1_pos)

/-- Core scalar endpoint-failure bound for the positive-`S`, `B > 0` branch.

The surrounding cone proof supplies `r <= s`; without that hypothesis this
statement is false. -/
theorem wrongHalf_steep_high_x_endpoint_fail_S_nonneg_B_pos_core
    (X Y r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hendpoint : (1 : ℝ) ≤ X / 2 + Y)
    (hnarrow : X + Y / 2 < 1)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (hX_lt : X < (3 / 5 : ℝ))
    (hY_lt : Y < 1)
    (hr0 : 0 ≤ r)
    (hs_pos : 0 < s)
    (hr_le_s : r ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hrX_le_sY : r * X ≤ s * Y)
    (hfail : s * (X + Y) + X < 2 * s)
    (hB_pos : 0 < X - Y + r) :
    2 * (2 * (s * X + r * Y) - 1) ^ 2 < (s + r) ^ 2 := by
  let D : ℝ := 2 * (s * X + r * Y) - 1
  have hD_nonneg : 0 ≤ D := by
    dsimp [D]
    exact wrongHalf_steep_high_x_endpoint_fail_S_nonneg_B_pos_D_nonneg
      X Y r s hX_nonneg hY_nonneg hunit_dist hendpoint hnarrow hY_gt hX_lt
      hY_lt hr0 hs_pos hr_le_s hunit_rs hrX_le_sY hfail hB_pos
  have hD_lt : D < (s + r) ^ 2 / 2 := by
    dsimp [D]
    exact wrongHalf_steep_high_x_endpoint_fail_S_nonneg_B_pos_D_lt_half_sum_sq
      X Y r s hX_nonneg hY_nonneg hunit_dist hendpoint hnarrow hY_gt hX_lt
      hY_lt hr0 hs_pos hr_le_s hunit_rs hrX_le_sY hfail hB_pos
  let U : ℝ := (s + r) ^ 2
  have hsum_pos : 0 < s + r := by linarith
  have hU_pos : 0 < U := by
    dsimp [U]
    exact sq_pos_of_pos hsum_pos
  have hU_le_two : U ≤ 2 := by
    dsimp [U]
    nlinarith [hunit_rs]
  have hD_sq_scaled : 2 * D ^ 2 < U ^ 2 / 2 :=
    two_sq_lt_half_sq_of_lt_half D U hD_nonneg hU_pos hD_lt
  have hU_sq_half_le : U ^ 2 / 2 ≤ U :=
    half_sq_le_self_of_nonneg_of_le_two U (le_of_lt hU_pos) hU_le_two
  have hmain : 2 * D ^ 2 < U := by
    exact lt_of_lt_of_le hD_sq_scaled hU_sq_half_le
  dsimp [D, U] at hmain ⊢
  exact hmain

/-- Scalar endpoint-failure bound for the positive-`S` cone when
`0 < X - Y + r`. -/
theorem wrongHalf_steep_high_x_endpoint_fail_S_nonneg_B_pos_square
    (X Y r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hendpoint : (1 : ℝ) ≤ X / 2 + Y)
    (hnarrow : X + Y / 2 < 1)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (hX_lt : X < (3 / 5 : ℝ))
    (hY_lt : Y < 1)
    (hr0 : 0 ≤ r)
    (hs_pos : 0 < s)
    (hr_le_s : r ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hrX_le_sY : r * X ≤ s * Y)
    (hfail : s * (X + Y) + X < 2 * s)
    (hB_pos : 0 < X - Y + r) :
    2 * ((s + r) * (X + Y - s) + (s - r) * (X - Y + r)) ^ 2 <
      (s + r) ^ 2 := by
  rw [wrongHalf_steep_high_x_endpoint_fail_S_nonneg_B_pos_rewrite X Y r s
    hunit_rs]
  exact wrongHalf_steep_high_x_endpoint_fail_S_nonneg_B_pos_core
    X Y r s hX_nonneg hY_nonneg hunit_dist hendpoint hnarrow hY_gt hX_lt
    hY_lt hr0 hs_pos hr_le_s hunit_rs hrX_le_sY hfail hB_pos

/-- Positive-`S` endpoint certificate in sum/difference coordinates
`p = a+c`, `d = a-c`.

The sign condition `c*s >= a*r` becomes the linear cone constraint
`d*(s+r) <= p*(s-r)`, and the sign-specific full-separation inequality becomes
`1 <= p*(X+Y-s)+d*(X-Y+r)`. -/
theorem wrongHalf_steep_high_x_first_endpoint_pd_S_nonneg
    (X Y p d r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hendpoint : (1 : ℝ) ≤ X / 2 + Y)
    (hnarrow : X + Y / 2 < 1)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (hX_lt : X < (3 / 5 : ℝ))
    (hY_lt : Y < 1)
    (hp0 : 0 ≤ p)
    (hd0 : 0 ≤ d)
    (hunit_pd : p ^ 2 + d ^ 2 = 2)
    (hr0 : 0 ≤ r)
    (hs_pos : 0 < s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hcone : d * (s + r) ≤ p * (s - r))
    (hlin : (1 : ℝ) ≤ p * (X + Y - s) + d * (X - Y + r))
    (hrX_le_sY : r * X ≤ s * Y) :
    2 * s ≤ s * (X + Y) + X := by
  by_contra hnot
  have hfail : s * (X + Y) + X < 2 * s := lt_of_not_ge hnot
  have hp_sq_le_two : p ^ 2 ≤ 2 := by nlinarith [hunit_pd, sq_nonneg d]
  have hs0 : 0 ≤ s := le_of_lt hs_pos
  have hr_le_s : r ≤ s :=
    wrongHalf_steep_high_x_pd_S_nonneg_r_le_s p d r s hp0 hd0 hunit_pd
      hr0 hs0 hcone
  by_cases hB_nonpos : X - Y + r ≤ 0
  · have hAsq :=
      wrongHalf_steep_high_x_endpoint_fail_S_nonneg_B_nonpos_square
        X Y r s hX_nonneg hY_nonneg hunit_dist hY_lt hr_le_s hr0 hunit_rs
        hfail hB_nonpos
    have hdB_nonpos : d * (X - Y + r) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hd0 hB_nonpos
    have hone_le_pA : (1 : ℝ) ≤ p * (X + Y - s) := by
      linarith
    have hpA_nonneg : 0 ≤ p * (X + Y - s) := by linarith
    have hpA_sq_ge : (1 : ℝ) ≤ (p * (X + Y - s)) ^ 2 := by
      have hsquares :=
        (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hpA_nonneg).2 hone_le_pA
      simpa using hsquares
    nlinarith [hpA_sq_ge, hAsq, hp_sq_le_two, sq_nonneg (X + Y - s)]
  · have hB_pos : 0 < X - Y + r := lt_of_not_ge hB_nonpos
    let D : ℝ := (s + r) * (X + Y - s) + (s - r) * (X - Y + r)
    have hDsq :
        2 * D ^ 2 < (s + r) ^ 2 := by
      dsimp [D]
      exact wrongHalf_steep_high_x_endpoint_fail_S_nonneg_B_pos_square
        X Y r s hX_nonneg hY_nonneg hunit_dist hendpoint hnarrow hY_gt
        hX_lt hY_lt hr0 hs_pos hr_le_s hunit_rs hrX_le_sY hfail hB_pos
    have hsr_pos : 0 < s + r := by linarith
    have hcone_scaled :
        d * (X - Y + r) * (s + r) ≤ p * (s - r) * (X - Y + r) := by
      have hmul := mul_le_mul_of_nonneg_right hcone (le_of_lt hB_pos)
      nlinarith
    have hlin_scaled :
        s + r ≤ p * D := by
      have hmul := mul_le_mul_of_nonneg_left hlin (le_of_lt hsr_pos)
      dsimp [D]
      nlinarith
    have hpD_nonneg : 0 ≤ p * D := by linarith
    have hpD_sq_ge : (s + r) ^ 2 ≤ (p * D) ^ 2 := by
      have hsquares :=
        (sq_le_sq₀ (by linarith : 0 ≤ s + r) hpD_nonneg).2 hlin_scaled
      simpa using hsquares
    nlinarith [hpD_sq_ge, hDsq, hp_sq_le_two, sq_nonneg D]

/-- In the negative-`S`, `r < s` branch, the cone bounds the `p` coefficient
by the boundary value `s+r`. -/
theorem wrongHalf_steep_high_x_pd_S_nonpos_r_lt_s_p_le_sum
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

/-- Scalar bound for the negative-`S`, `r < s` branch after moving to the cone
boundary. -/
theorem wrongHalf_steep_high_x_endpoint_fail_S_nonpos_r_lt_s_weighted_lt_one
    (X Y r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (_hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (_hendpoint : (1 : ℝ) ≤ X / 2 + Y)
    (hnarrow : X + Y / 2 < 1)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (_hX_lt : X < (3 / 5 : ℝ))
    (hY_lt : Y < 1)
    (hr0 : 0 ≤ r)
    (hs_pos : 0 < s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hr_lt_s : r < s)
    (hrX_le_sY : r * X ≤ s * Y)
    (hfail : s * (X + Y) + X < 2 * s) :
    s * X + r * Y < 1 := by
  nlinarith

/-- Linear core of the negative-`S`, `s <= r` scalar branch. -/
theorem wrongHalf_steep_high_x_endpoint_fail_S_nonpos_s_le_r_C_lt_s
    (X Y r s : ℝ)
    (_hX_nonneg : 0 ≤ X)
    (_hY_nonneg : 0 ≤ Y)
    (_hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (_hendpoint : (1 : ℝ) ≤ X / 2 + Y)
    (_hnarrow : X + Y / 2 < 1)
    (_hY_gt : (4 / 5 : ℝ) < Y)
    (_hX_lt : X < (3 / 5 : ℝ))
    (hY_lt : Y < 1)
    (_hr0 : 0 ≤ r)
    (hs_pos : 0 < s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hs_le_r : s ≤ r)
    (_hrX_le_sY : r * X ≤ s * Y)
    (hfail : s * (X + Y) + X < 2 * s) :
    X + Y - r < s := by
  have hs1_pos : 0 < s + 1 := by linarith
  have hr_le_one : r ≤ 1 := by
    nlinarith [hunit_rs, sq_nonneg (r - 1)]
  have hX_bound : (s + 1) * X < s * (2 - Y) := by
    nlinarith [hfail]
  have hscaled_XY_lt : (s + 1) * (X + Y) < 2 * s + Y := by
    nlinarith [hX_bound]
  have hcoef_ge_one : (1 : ℝ) ≤ (s + 1) * (r + s) - 2 * s := by
    have hfactor :
        (s + 1) * (r + s) - 2 * s - 1 = (1 - r) * (r - s) := by
      nlinarith [hunit_rs]
    have hnonneg : 0 ≤ (1 - r) * (r - s) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hscaled_lt : (s + 1) * (X + Y) < (s + 1) * (r + s) := by
    nlinarith
  have hXY_lt : X + Y < r + s :=
    lt_of_mul_lt_mul_left hscaled_lt (le_of_lt hs1_pos)
  linarith

/-- Scalar square bound for the negative-`S`, `s <= r` branch. -/
theorem wrongHalf_steep_high_x_endpoint_fail_S_nonpos_s_le_r_C_square
    (X Y r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hendpoint : (1 : ℝ) ≤ X / 2 + Y)
    (hnarrow : X + Y / 2 < 1)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (hX_lt : X < (3 / 5 : ℝ))
    (hY_lt : Y < 1)
    (hr0 : 0 ≤ r)
    (hs_pos : 0 < s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hs_le_r : s ≤ r)
    (hrX_le_sY : r * X ≤ s * Y)
    (hfail : s * (X + Y) + X < 2 * s) :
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
    exact wrongHalf_steep_high_x_endpoint_fail_S_nonpos_s_le_r_C_lt_s
      X Y r s hX_nonneg hY_nonneg hunit_dist hendpoint hnarrow hY_gt
      hX_lt hY_lt hr0 hs_pos hunit_rs hs_le_r hrX_le_sY hfail
  have hC_sq_lt_s_sq : C ^ 2 < s ^ 2 :=
    (sq_lt_sq₀ hC_nonneg hs0).2 hC_lt_s
  dsimp [C] at hC_sq_lt_s_sq ⊢
  nlinarith

/-- Negative-`S` endpoint certificate in sum/difference coordinates
`p = a+c`, `d = a-c`.

The sign condition `c*s <= a*r` becomes the linear cone constraint
`p*(s-r) <= d*(s+r)`, and the sign-specific full-separation inequality becomes
`1 <= p*(X+Y-r)+d*(X-Y-s)`. -/
theorem wrongHalf_steep_high_x_first_endpoint_pd_S_nonpos
    (X Y p d r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hendpoint : (1 : ℝ) ≤ X / 2 + Y)
    (hnarrow : X + Y / 2 < 1)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (hX_lt : X < (3 / 5 : ℝ))
    (hY_lt : Y < 1)
    (hp0 : 0 ≤ p)
    (hd0 : 0 ≤ d)
    (hunit_pd : p ^ 2 + d ^ 2 = 2)
    (hr0 : 0 ≤ r)
    (hs_pos : 0 < s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hcone : p * (s - r) ≤ d * (s + r))
    (hlin : (1 : ℝ) ≤ p * (X + Y - r) + d * (X - Y - s))
    (hrX_le_sY : r * X ≤ s * Y) :
    2 * s ≤ s * (X + Y) + X := by
  by_contra hnot
  have hfail : s * (X + Y) + X < 2 * s := lt_of_not_ge hnot
  have hp_sq_le_two : p ^ 2 ≤ 2 := by nlinarith [hunit_pd, sq_nonneg d]
  have hE_neg : X - Y - s < 0 := by nlinarith
  by_cases hr_lt_s : r < s
  · let C : ℝ := X + Y - r
    let E : ℝ := X - Y - s
    let D : ℝ := (s + r) * C + (s - r) * E
    have hsum_pos : 0 < s + r := by linarith
    have hp_le_sum :
        p ≤ s + r :=
      wrongHalf_steep_high_x_pd_S_nonpos_r_lt_s_p_le_sum
        p d r s hp0 hd0 hunit_pd hr0 hs_pos hunit_rs hr_lt_s hcone
    have hD_eq : D = 2 * (s * X + r * Y) - 1 := by
      dsimp [D, C, E]
      nlinarith [hunit_rs]
    have hweighted_lt :
        s * X + r * Y < 1 :=
      wrongHalf_steep_high_x_endpoint_fail_S_nonpos_r_lt_s_weighted_lt_one
        X Y r s hX_nonneg hY_nonneg hunit_dist hendpoint hnarrow hY_gt
        hX_lt hY_lt hr0 hs_pos hunit_rs hr_lt_s hrX_le_sY hfail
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
      dsimp [D]
      nlinarith [hcone_E]
    have hlin_scaled :
        s + r ≤ (s + r) * (p * C + d * E) := by
      have hmul := mul_le_mul_of_nonneg_left hlin (le_of_lt hsum_pos)
      dsimp [C, E]
      nlinarith
    have hsum_le_pD : s + r ≤ p * D := le_trans hlin_scaled hupper
    have hp_pos : 0 < p := by
      by_contra hnot_pos
      have hp_nonpos : p ≤ 0 := le_of_not_gt hnot_pos
      have hp_eq : p = 0 := le_antisymm hp_nonpos hp0
      nlinarith [hp_eq, hsum_le_pD, hsum_pos]
    have hpD_lt_p : p * D < p := by
      have hmul := mul_lt_mul_of_pos_left hD_lt_one hp_pos
      simpa using hmul
    linarith
  · have hs_le_r : s ≤ r := le_of_not_gt hr_lt_s
    let C : ℝ := X + Y - r
    let E : ℝ := X - Y - s
    have hCsq :
        2 * C ^ 2 < 1 := by
      dsimp [C]
      exact wrongHalf_steep_high_x_endpoint_fail_S_nonpos_s_le_r_C_square
        X Y r s hX_nonneg hY_nonneg hunit_dist hendpoint hnarrow hY_gt
        hX_lt hY_lt hr0 hs_pos hunit_rs hs_le_r hrX_le_sY hfail
    have hdE_nonpos : d * E ≤ 0 := by
      exact mul_nonpos_of_nonneg_of_nonpos hd0 (by
        dsimp [E]
        linarith)
    have hone_le_pC : (1 : ℝ) ≤ p * C := by
      dsimp [C, E] at hdE_nonpos
      nlinarith
    have hpC_nonneg : 0 ≤ p * C := by linarith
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

/-- Positive-`S` endpoint certificate for the steep high-`x` first endpoint,
with the absolute value in full separation already removed and denominators
cleared. -/
theorem wrongHalf_steep_high_x_first_endpoint_cleared_S_nonneg
    (X Y a c r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hendpoint : (1 : ℝ) ≤ X / 2 + Y)
    (hnarrow : X + Y / 2 < 1)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (hX_lt : X < (3 / 5 : ℝ))
    (hY_lt : Y < 1)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit_ac : a ^ 2 + c ^ 2 = 1)
    (hr0 : 0 ≤ r)
    (hs_pos : 0 < s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hS_nonneg : 0 ≤ c * s - a * r)
    (hlin :
      (1 : ℝ) + s * (a + c) + r * (c - a) ≤ 2 * (a * X + c * Y))
    (hrX_le_sY : r * X ≤ s * Y) :
    2 * s ≤ s * (X + Y) + X := by
  let p : ℝ := a + c
  let d : ℝ := a - c
  have hp0 : 0 ≤ p := by dsimp [p]; linarith
  have hd0 : 0 ≤ d := by dsimp [d]; linarith
  have hunit_pd : p ^ 2 + d ^ 2 = 2 := by
    have hid : p ^ 2 + d ^ 2 = 2 * (a ^ 2 + c ^ 2) := by
      dsimp [p, d]
      ring
    rw [hid, hunit_ac]
    norm_num
  have hcone : d * (s + r) ≤ p * (s - r) := by
    have hid : p * (s - r) - d * (s + r) = 2 * (c * s - a * r) := by
      dsimp [p, d]
      ring
    have hnonneg : 0 ≤ p * (s - r) - d * (s + r) := by
      rw [hid]
      linarith
    linarith
  have hlin_pd : (1 : ℝ) ≤ p * (X + Y - s) + d * (X - Y + r) := by
    have hid :
        p * (X + Y - s) + d * (X - Y + r) =
          2 * (a * X + c * Y) - (s * (a + c) + r * (c - a)) := by
      dsimp [p, d]
      ring
    rw [hid]
    linarith
  exact wrongHalf_steep_high_x_first_endpoint_pd_S_nonneg
    X Y p d r s hX_nonneg hY_nonneg hunit_dist hendpoint hnarrow hY_gt
    hX_lt hY_lt hp0 hd0 hunit_pd hr0 hs_pos hunit_rs hcone hlin_pd
    hrX_le_sY

/-- Negative-`S` endpoint certificate for the steep high-`x` first endpoint,
with the absolute value in full separation already removed and denominators
cleared. -/
theorem wrongHalf_steep_high_x_first_endpoint_cleared_S_nonpos
    (X Y a c r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hendpoint : (1 : ℝ) ≤ X / 2 + Y)
    (hnarrow : X + Y / 2 < 1)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (hX_lt : X < (3 / 5 : ℝ))
    (hY_lt : Y < 1)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit_ac : a ^ 2 + c ^ 2 = 1)
    (hr0 : 0 ≤ r)
    (hs_pos : 0 < s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hS_nonpos : c * s - a * r ≤ 0)
    (hlin :
      (1 : ℝ) + a * (s + r) + c * (r - s) ≤ 2 * (a * X + c * Y))
    (hrX_le_sY : r * X ≤ s * Y) :
    2 * s ≤ s * (X + Y) + X := by
  let p : ℝ := a + c
  let d : ℝ := a - c
  have hp0 : 0 ≤ p := by dsimp [p]; linarith
  have hd0 : 0 ≤ d := by dsimp [d]; linarith
  have hunit_pd : p ^ 2 + d ^ 2 = 2 := by
    have hid : p ^ 2 + d ^ 2 = 2 * (a ^ 2 + c ^ 2) := by
      dsimp [p, d]
      ring
    rw [hid, hunit_ac]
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
  exact wrongHalf_steep_high_x_first_endpoint_pd_S_nonpos
    X Y p d r s hX_nonneg hY_nonneg hunit_dist hendpoint hnarrow hY_gt
    hX_lt hY_lt hp0 hd0 hunit_pd hr0 hs_pos hunit_rs hcone hlin_pd
    hrX_le_sY

/-- Remaining first-endpoint scalar inequality in the steep high-`x` branch.

This is the only nontrivial algebra left after the LP split: in the branch
`rX <= sY`, full separation should force the first endpoint
`(X+Y)/2 + X/(2s)` to be at least `1`. -/
theorem wrongHalf_steep_high_x_first_endpoint_of_full_separation
    (X Y a c r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hendpoint : (1 : ℝ) ≤ X / 2 + Y)
    (hnarrow : X + Y / 2 < 1)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (hX_lt : X < (3 / 5 : ℝ))
    (hY_lt : Y < 1)
    (_ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit_ac : a ^ 2 + c ^ 2 = 1)
    (hr0 : 0 ≤ r)
    (hs_pos : 0 < s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hfull :
      (1 / 2 : ℝ) + (|c * s - a * r| + (a * s + c * r)) / 2 ≤
        a * X + c * Y)
    (hrX_le_sY : r * X ≤ s * Y) :
    (1 : ℝ) ≤ (X + Y) / 2 + X / (2 * s) := by
  have hendpoint_cleared :
      2 * s ≤ s * (X + Y) + X := by
    by_cases hS_nonneg : 0 ≤ c * s - a * r
    · have habs : |c * s - a * r| = c * s - a * r :=
        abs_of_nonneg hS_nonneg
      have hlin :
          (1 : ℝ) + s * (a + c) + r * (c - a) ≤
            2 * (a * X + c * Y) := by
        rw [habs] at hfull
        linarith
      exact wrongHalf_steep_high_x_first_endpoint_cleared_S_nonneg
        X Y a c r s hX_nonneg hY_nonneg hunit_dist hendpoint hnarrow
        hY_gt hX_lt hY_lt hc0 hca hunit_ac hr0 hs_pos hunit_rs
        hS_nonneg hlin hrX_le_sY
    · have hS_nonpos : c * s - a * r ≤ 0 := le_of_not_ge hS_nonneg
      have habs : |c * s - a * r| = -(c * s - a * r) :=
        abs_of_nonpos hS_nonpos
      have hlin :
          (1 : ℝ) + a * (s + r) + c * (r - s) ≤
            2 * (a * X + c * Y) := by
        rw [habs] at hfull
        linarith
      exact wrongHalf_steep_high_x_first_endpoint_cleared_S_nonpos
        X Y a c r s hX_nonneg hY_nonneg hunit_dist hendpoint hnarrow
        hY_gt hX_lt hY_lt hc0 hca hunit_ac hr0 hs_pos hunit_rs
        hS_nonpos hlin hrX_le_sY
  rw [show (X + Y) / 2 + X / (2 * s) =
      (s * (X + Y) + X) / (2 * s) by
    field_simp [ne_of_gt hs_pos]]
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * s)]
  linarith

end CenterAreaLemma
