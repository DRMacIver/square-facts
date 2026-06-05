import CenterAreaLemma.Algebra.LargeVerticalHighX

noncomputable section

namespace CenterAreaLemma

/-- In the positive-`S` endpoint-failure branch with `B = X-Y+r <= 0`, the
weighted second-SAT coordinate `D = 2*(s*X+r*Y)-1` is strictly below `1`.

This isolates the square-to-linear estimate used when combining side support
with the second-SAT axis inequality. -/
theorem large_vertical_nonaxis_nw_steep_high_x_second_sat_D_lt_one_of_B_nonpos
    (X Y r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_large : (1 : ℝ) ≤ Y)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hr_le_s : r ≤ s)
    (hB_nonpos : X - Y + r ≤ 0)
    (hA_sq_lt : 2 * (X + Y - s) ^ 2 < 1) :
    2 * (s * X + r * Y) - 1 < 1 := by
  let A : ℝ := X + Y - s
  let B : ℝ := X - Y + r
  have hD_rewrite :
      (s + r) * A + (s - r) * B = 2 * (s * X + r * Y) - 1 := by
    calc
      (s + r) * A + (s - r) * B =
          2 * (s * X + r * Y) - (s ^ 2 + r ^ 2) := by
            dsimp [A, B]
            ring
      _ = 2 * (s * X + r * Y) - 1 := by
            rw [show s ^ 2 + r ^ 2 = 1 by
              rw [add_comm]
              exact hunit_rs]
  have hB_term_nonpos : (s - r) * B ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by simpa [B] using hB_nonpos)
  have hD_le : 2 * (s * X + r * Y) - 1 ≤ (s + r) * A := by
    calc
      2 * (s * X + r * Y) - 1 =
          (s + r) * A + (s - r) * B := hD_rewrite.symm
      _ ≤ (s + r) * A + 0 := add_le_add (le_refl ((s + r) * A)) hB_term_nonpos
      _ = (s + r) * A := by ring
  have hs_le_one : s ≤ 1 := by
    nlinarith [hunit_rs, hs0, sq_nonneg (s - 1)]
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    linarith
  have hsum_nonneg : 0 ≤ s + r := by linarith
  have hsum_sq_le_two : (s + r) ^ 2 ≤ 2 := by
    nlinarith [hunit_rs, sq_nonneg (s - r)]
  have hsumA_sq_lt_one : ((s + r) * A) ^ 2 < (1 : ℝ) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hsum_sq_le_two (sq_nonneg A)
    have hsq_le : ((s + r) * A) ^ 2 ≤ 2 * A ^ 2 := by
      calc
        ((s + r) * A) ^ 2 = (s + r) ^ 2 * A ^ 2 := by ring
        _ ≤ 2 * A ^ 2 := hmul
    nlinarith
  have hsumA_lt_one : (s + r) * A < 1 :=
    (sq_lt_sq₀ (mul_nonneg hsum_nonneg hA_nonneg)
      (by norm_num : (0 : ℝ) ≤ 1)).mp hsumA_sq_lt_one
  exact lt_of_le_of_lt hD_le hsumA_lt_one

/-- Positive-`S` first-endpoint certificate for the high-`x` second-SAT
residual, after removing the absolute value from the SAT inequality.

Here `S = c*s - a*r`; the hypothesis `hlin_axis` is the transported second-SAT
axis inequality in this sign cone. -/
theorem large_vertical_nonaxis_nw_steep_high_x_second_sat_first_endpoint_S_nonneg
    (X Y a c r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (_hY_nonneg : 0 ≤ Y)
    (_hunit_dist : (1 : ℝ) ≤ X ^ 2 + Y ^ 2)
    (hnarrow : X + Y / 2 < 1)
    (_hendpoint : (1 : ℝ) ≤ X / 2 + Y)
    (hY_large : (1 : ℝ) ≤ Y)
    (_hX_lt : X < (3 / 5 : ℝ))
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit_ac : a ^ 2 + c ^ 2 = 1)
    (hr0 : 0 ≤ r)
    (hs_pos : 0 < s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (_hrX_le_sY : r * X ≤ s * Y)
    (hBsupport : (1 : ℝ) ≤ a * X + c * Y)
    (hS_nonneg : 0 ≤ c * s - a * r)
    (hlin_axis :
      (1 : ℝ) + s * (a + c) + r * (c - a) ≤ 2 * (s * X + r * Y)) :
    (1 : ℝ) ≤ (X + Y) / 2 + X / (2 * s) +
      (Y - r * X / s) * max 0 ((1 / 2 : ℝ) - X) := by
  have hs0 : 0 ≤ s := le_of_lt hs_pos
  have hX_lt_half : X < (1 / 2 : ℝ) := by nlinarith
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
    nlinarith [hunit_ac, mul_nonneg ha0 hc0]
  have hsupport_pd : (2 : ℝ) ≤ p * (X + Y) + d * (X - Y) := by
    have hid :
        p * (X + Y) + d * (X - Y) = 2 * (a * X + c * Y) := by
      dsimp [p, d]
      ring
    rw [hid]
    nlinarith
  have haxis_loss_le :
      p * s - d * r ≤ 2 * (s * X + r * Y) - 1 := by
    have hid :
        (1 : ℝ) + s * (a + c) + r * (c - a) =
          1 + (p * s - d * r) := by
      dsimp [p, d]
      ring
    rw [hid] at hlin_axis
    linarith
  by_cases hB_nonpos : B ≤ 0
  · have hA_sq_lt : 2 * A ^ 2 < 1 := by
      exact
        large_vertical_nonaxis_nw_steep_high_x_endpoint_fail_S_nonneg_B_nonpos_square
          X Y r s hX_nonneg hnarrow hY_large hr0
          hs_pos hunit_rs hr_le_s (by simpa [B] using hB_nonpos) hfail
    have hD_lt_one : 2 * (s * X + r * Y) - 1 < 1 := by
      exact
        large_vertical_nonaxis_nw_steep_high_x_second_sat_D_lt_one_of_B_nonpos
          X Y r s hX_nonneg hY_large hr0 hs0 hunit_rs hr_le_s
          (by simpa [B] using hB_nonpos) (by simpa [A] using hA_sq_lt)
    have hlin_pd : (1 : ℝ) ≤ p * A + d * B := by
      have hid :
          p * A + d * B =
            p * (X + Y) + d * (X - Y) - (p * s - d * r) := by
        dsimp [A, B]
        ring
      have hloss_lt_one : p * s - d * r < 1 :=
        lt_of_le_of_lt haxis_loss_le hD_lt_one
      rw [hid]
      have htwo_sub_loss : (1 : ℝ) < 2 - (p * s - d * r) := by
        linarith
      have hsupport_sub_loss :
          2 - (p * s - d * r) ≤
            p * (X + Y) + d * (X - Y) - (p * s - d * r) := by
        linarith
      exact le_of_lt (lt_of_lt_of_le htwo_sub_loss hsupport_sub_loss)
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
    exact (not_lt_of_ge hfail_nonneg hfail).elim

/-- Nonpositive-`S`, `r < s` first-endpoint certificate for the high-`x`
second-SAT residual.

Here `S = c*s - a*r`; the hypothesis `hlin_axis` is the transported second-SAT
axis inequality in this sign cone.  Endpoint failure in this subbranch implies
`s*X+r*Y < 1`, so side support and the axis inequality recover the old `p,d`
linear lower bound. -/
theorem large_vertical_nonaxis_nw_steep_high_x_second_sat_first_endpoint_S_nonpos_r_lt_s
    (X Y a c r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : (1 : ℝ) ≤ X ^ 2 + Y ^ 2)
    (hnarrow : X + Y / 2 < 1)
    (hendpoint : (1 : ℝ) ≤ X / 2 + Y)
    (hY_large : (1 : ℝ) ≤ Y)
    (hX_lt : X < (3 / 5 : ℝ))
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit_ac : a ^ 2 + c ^ 2 = 1)
    (hr0 : 0 ≤ r)
    (hs_pos : 0 < s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hrX_le_sY : r * X ≤ s * Y)
    (hBsupport : (1 : ℝ) ≤ a * X + c * Y)
    (hS_nonpos : c * s - a * r ≤ 0)
    (hr_lt_s : r < s)
    (hlin_axis :
      (1 : ℝ) + a * (s + r) + c * (r - s) ≤ 2 * (s * X + r * Y)) :
    (1 : ℝ) ≤ (X + Y) / 2 + X / (2 * s) +
      (Y - r * X / s) * max 0 ((1 / 2 : ℝ) - X) := by
  let p : ℝ := a + c
  let d : ℝ := a - c
  have hp0 : 0 ≤ p := by
    dsimp [p]
    linarith
  have hd0 : 0 ≤ d := by
    dsimp [d]
    linarith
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
  by_contra hnot
  rw [not_le] at hnot
  have htarget_lt :
      (X + Y) / 2 + X / (2 * s) +
        (Y - r * X / s) * max 0 ((1 / 2 : ℝ) - X) < 1 := hnot
  have hX_lt_half : X < (1 / 2 : ℝ) := by nlinarith
  have hmax : max 0 ((1 / 2 : ℝ) - X) = (1 / 2 : ℝ) - X :=
    max_eq_right (by linarith)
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
  have hweighted_lt : s * X + r * Y < 1 :=
    large_vertical_nonaxis_nw_steep_high_x_endpoint_fail_S_nonpos_r_lt_s_weighted_lt_one
      X Y r s hX_nonneg hY_nonneg hunit_dist hendpoint hnarrow hY_large
      hX_lt hr0 hs_pos hunit_rs hr_lt_s hrX_le_sY hfail
  have haxis_loss_le :
      p * r + d * s ≤ 2 * (s * X + r * Y) - 1 := by
    have hid :
        (1 : ℝ) + a * (s + r) + c * (r - s) =
          1 + (p * r + d * s) := by
      dsimp [p, d]
      ring
    rw [hid] at hlin_axis
    linarith
  have hloss_lt_one : p * r + d * s < 1 := by
    have hD_lt_one : 2 * (s * X + r * Y) - 1 < 1 := by linarith
    exact lt_of_le_of_lt haxis_loss_le hD_lt_one
  have hsupport_pd : (2 : ℝ) ≤ p * (X + Y) + d * (X - Y) := by
    have hid :
        p * (X + Y) + d * (X - Y) = 2 * (a * X + c * Y) := by
      dsimp [p, d]
      ring
    rw [hid]
    nlinarith
  have hlin_pd : (1 : ℝ) ≤ p * (X + Y - r) + d * (X - Y - s) := by
    have hid :
        p * (X + Y - r) + d * (X - Y - s) =
          p * (X + Y) + d * (X - Y) - (p * r + d * s) := by
      ring
    rw [hid]
    have htwo_sub_loss : (1 : ℝ) < 2 - (p * r + d * s) := by
      linarith
    have hsupport_sub_loss :
        2 - (p * r + d * s) ≤
          p * (X + Y) + d * (X - Y) - (p * r + d * s) := by
      linarith
    exact le_of_lt (lt_of_lt_of_le htwo_sub_loss hsupport_sub_loss)
  have hendpoint_pd :
      (1 : ℝ) ≤ (X + Y) / 2 + X / (2 * s) +
        (Y - r * X / s) * max 0 ((1 / 2 : ℝ) - X) :=
    large_vertical_nonaxis_nw_steep_high_x_first_endpoint_pd_S_nonpos
      X Y p d r s hX_nonneg hY_nonneg hunit_dist hendpoint hnarrow
      hY_large hX_lt hp0 hd0 hunit_pd hr0 hs_pos hunit_rs hcone
      hlin_pd hrX_le_sY
  exact (not_lt_of_ge hendpoint_pd htarget_lt).elim

/-- In the negative-`S`, `s <= r` endpoint-failure branch, the small-`r`
condition forces the `B`-support value to be strictly less than one.

Write `A = X+Y`, `B = X-Y`, `p = a+c`, `d = a-c`, `k = r+s`, and
`q = r-s`.  Endpoint failure gives `A < k`; the hypothesis `rX <= sY` gives
`q*A + k*B <= 0`.  Therefore
`k * (2*(a*X+c*Y)) <= A * (p*k-d*q)`.  The last coefficient is
`2*(a*s+c*r) <= 2` by Cauchy, so the support value is strictly below one. -/
theorem large_vertical_nonaxis_nw_steep_high_x_second_sat_support_lt_one_S_nonpos_s_le_r
    (X Y a c r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : (1 : ℝ) ≤ X ^ 2 + Y ^ 2)
    (hnarrow : X + Y / 2 < 1)
    (hendpoint : (1 : ℝ) ≤ X / 2 + Y)
    (hY_large : (1 : ℝ) ≤ Y)
    (hX_lt : X < (3 / 5 : ℝ))
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit_ac : a ^ 2 + c ^ 2 = 1)
    (hr0 : 0 ≤ r)
    (hs_pos : 0 < s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hs_le_r : s ≤ r)
    (hrX_le_sY : r * X ≤ s * Y)
    (hfail :
      X * (1 - r - s + 2 * r * X) + 2 * s * (Y - 1) * (1 - X) < 0) :
    a * X + c * Y < 1 := by
  let p : ℝ := a + c
  let d : ℝ := a - c
  let A : ℝ := X + Y
  let B : ℝ := X - Y
  let k : ℝ := r + s
  let q : ℝ := r - s
  let N : ℝ := p * k - d * q
  have hs0 : 0 ≤ s := le_of_lt hs_pos
  have hd0 : 0 ≤ d := by
    dsimp [d]
    linarith
  have hA0 : 0 ≤ A := by
    dsimp [A]
    linarith
  have hk_pos : 0 < k := by
    dsimp [k]
    linarith
  have hC_lt_s :
      X + Y - r < s :=
    large_vertical_nonaxis_nw_steep_high_x_endpoint_fail_S_nonpos_s_le_r_C_lt_s
      X Y r s hX_nonneg hY_nonneg hunit_dist hendpoint hnarrow hY_large
      hX_lt hr0 hs_pos hunit_rs hs_le_r hrX_le_sY hfail
  have hA_lt_k : A < k := by
    dsimp [A, k]
    linarith
  have hrel :
      q * A + k * B ≤ 0 := by
    have hid :
        q * A + k * B = 2 * (r * X - s * Y) := by
      dsimp [q, A, k, B]
      ring
    rw [hid]
    nlinarith
  have hkB_le : k * B ≤ -(q * A) := by
    nlinarith
  have hd_kB_le : d * (k * B) ≤ d * (-(q * A)) :=
    mul_le_mul_of_nonneg_left hkB_le hd0
  have hM_scaled :
      k * (p * A + d * B) ≤ A * N := by
    calc
      k * (p * A + d * B) = p * k * A + d * (k * B) := by ring
      _ ≤ p * k * A + d * (-(q * A)) := by linarith
      _ = A * N := by
        dsimp [N]
        ring
  have hsupport_pd :
      2 * (a * X + c * Y) = p * A + d * B := by
    dsimp [p, d, A, B]
    ring
  have hN_eq : N = 2 * (a * s + c * r) := by
    dsimp [N, p, d, k, q]
    ring
  have hdot_nonneg : 0 ≤ a * s + c * r :=
    add_nonneg (mul_nonneg ha0 hs0) (mul_nonneg hc0 hr0)
  have hdot_sq_le_one : (a * s + c * r) ^ 2 ≤ (1 : ℝ) ^ 2 := by
    nlinarith [hunit_ac, hunit_rs, sq_nonneg (a * r - c * s)]
  have hdot_le_one : a * s + c * r ≤ 1 :=
    (sq_le_sq₀ hdot_nonneg (by norm_num : (0 : ℝ) ≤ 1)).1
      hdot_sq_le_one
  have hN_nonneg : 0 ≤ N := by
    rw [hN_eq]
    nlinarith
  have hN_le_two : N ≤ 2 := by
    rw [hN_eq]
    nlinarith
  have hAN_le_twoA : A * N ≤ A * 2 :=
    mul_le_mul_of_nonneg_left hN_le_two hA0
  have htwoA_lt_twok : A * 2 < k * 2 := by
    nlinarith
  have hAN_lt_twok : A * N < k * 2 :=
    lt_of_le_of_lt hAN_le_twoA htwoA_lt_twok
  have hsupport_scaled_lt :
      k * (2 * (a * X + c * Y)) < k * 2 := by
    have hscaled_rewrite :
        k * (2 * (a * X + c * Y)) = k * (p * A + d * B) := by
      rw [hsupport_pd]
    rw [hscaled_rewrite]
    exact lt_of_le_of_lt hM_scaled hAN_lt_twok
  have hsupport_lt_two : 2 * (a * X + c * Y) < 2 := by
    exact lt_of_mul_lt_mul_left hsupport_scaled_lt (le_of_lt hk_pos)
  linarith

/-- Remaining nonpositive-`S`, `s <= r` first-endpoint certificate for the
high-`x` second-SAT residual. -/
theorem large_vertical_nonaxis_nw_steep_high_x_second_sat_first_endpoint_S_nonpos_s_le_r
    (X Y a c r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : (1 : ℝ) ≤ X ^ 2 + Y ^ 2)
    (hnarrow : X + Y / 2 < 1)
    (hendpoint : (1 : ℝ) ≤ X / 2 + Y)
    (hY_large : (1 : ℝ) ≤ Y)
    (hX_lt : X < (3 / 5 : ℝ))
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit_ac : a ^ 2 + c ^ 2 = 1)
    (hr0 : 0 ≤ r)
    (hs_pos : 0 < s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hrX_le_sY : r * X ≤ s * Y)
    (hBsupport : (1 : ℝ) ≤ a * X + c * Y)
    (_hS_nonpos : c * s - a * r ≤ 0)
    (hs_le_r : s ≤ r)
    (_hlin_axis :
      (1 : ℝ) + a * (s + r) + c * (r - s) ≤ 2 * (s * X + r * Y)) :
    (1 : ℝ) ≤ (X + Y) / 2 + X / (2 * s) +
      (Y - r * X / s) * max 0 ((1 / 2 : ℝ) - X) := by
  by_contra hnot
  rw [not_le] at hnot
  have hX_lt_half : X < (1 / 2 : ℝ) := by nlinarith
  have hmax : max 0 ((1 / 2 : ℝ) - X) = (1 / 2 : ℝ) - X :=
    max_eq_right (by linarith)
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
  have hsupport_lt :
      a * X + c * Y < 1 :=
    large_vertical_nonaxis_nw_steep_high_x_second_sat_support_lt_one_S_nonpos_s_le_r
      X Y a c r s hX_nonneg hY_nonneg hunit_dist hnarrow hendpoint
      hY_large hX_lt ha0 hc0 hca hunit_ac hr0 hs_pos hunit_rs hs_le_r
      hrX_le_sY hfail
  exact (not_lt_of_ge hBsupport hsupport_lt).elim

/-- Nonpositive-`S` first-endpoint certificate for the high-`x` second-SAT
residual, after removing the absolute value from the SAT inequality.

Here `S = c*s - a*r`; the hypothesis `hlin_axis` is the transported second-SAT
axis inequality in this sign cone. -/
theorem large_vertical_nonaxis_nw_steep_high_x_second_sat_first_endpoint_S_nonpos
    (X Y a c r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : (1 : ℝ) ≤ X ^ 2 + Y ^ 2)
    (hnarrow : X + Y / 2 < 1)
    (hendpoint : (1 : ℝ) ≤ X / 2 + Y)
    (hY_large : (1 : ℝ) ≤ Y)
    (hX_lt : X < (3 / 5 : ℝ))
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit_ac : a ^ 2 + c ^ 2 = 1)
    (hr0 : 0 ≤ r)
    (hs_pos : 0 < s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hrX_le_sY : r * X ≤ s * Y)
    (hBsupport : (1 : ℝ) ≤ a * X + c * Y)
    (hS_nonpos : c * s - a * r ≤ 0)
    (hlin_axis :
      (1 : ℝ) + a * (s + r) + c * (r - s) ≤ 2 * (s * X + r * Y)) :
    (1 : ℝ) ≤ (X + Y) / 2 + X / (2 * s) +
      (Y - r * X / s) * max 0 ((1 / 2 : ℝ) - X) := by
  by_cases hr_lt_s : r < s
  · exact
      large_vertical_nonaxis_nw_steep_high_x_second_sat_first_endpoint_S_nonpos_r_lt_s
        X Y a c r s hX_nonneg hY_nonneg hunit_dist hnarrow hendpoint hY_large
        hX_lt ha0 hc0 hca hunit_ac hr0 hs_pos hunit_rs hrX_le_sY hBsupport
        hS_nonpos hr_lt_s hlin_axis
  · have hs_le_r : s ≤ r := le_of_not_gt hr_lt_s
    exact
      large_vertical_nonaxis_nw_steep_high_x_second_sat_first_endpoint_S_nonpos_s_le_r
        X Y a c r s hX_nonneg hY_nonneg hunit_dist hnarrow hendpoint hY_large
        hX_lt ha0 hc0 hca hunit_ac hr0 hs_pos hunit_rs hrX_le_sY hBsupport
        hS_nonpos hs_le_r hlin_axis

/-- First-endpoint scalar obligation left in the small-`r` branch of the
high-`x` second-SAT residual.

This is the remaining place where the second SAT axis must be converted into
the endpoint inequality needed by the existing high-`x` LP certificate. -/
theorem large_vertical_nonaxis_nw_steep_high_x_second_sat_first_endpoint
    (X Y a c r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : (1 : ℝ) ≤ X ^ 2 + Y ^ 2)
    (hnarrow : X + Y / 2 < 1)
    (hendpoint : (1 : ℝ) ≤ X / 2 + Y)
    (hY_large : (1 : ℝ) ≤ Y)
    (hX_lt : X < (3 / 5 : ℝ))
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit_ac : a ^ 2 + c ^ 2 = 1)
    (hr0 : 0 ≤ r)
    (hs_pos : 0 < s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hrX_le_sY : r * X ≤ s * Y)
    (hBsupport : (1 : ℝ) ≤ a * X + c * Y)
    (hsep :
      (1 / 2 : ℝ) + (c * r + a * s + |a * r - c * s|) / 2 ≤ s * X + r * Y) :
    (1 : ℝ) ≤ (X + Y) / 2 + X / (2 * s) +
      (Y - r * X / s) * max 0 ((1 / 2 : ℝ) - X) := by
  by_cases hS_nonneg : 0 ≤ c * s - a * r
  · have hS_arg_nonpos : a * r - c * s ≤ 0 := by linarith
    have habs : |a * r - c * s| = c * s - a * r := by
      rw [abs_of_nonpos hS_arg_nonpos]
      ring
    have hlin_axis :
        (1 : ℝ) + s * (a + c) + r * (c - a) ≤ 2 * (s * X + r * Y) := by
      rw [habs] at hsep
      linarith
    exact
      large_vertical_nonaxis_nw_steep_high_x_second_sat_first_endpoint_S_nonneg
        X Y a c r s hX_nonneg hY_nonneg hunit_dist hnarrow hendpoint
        hY_large hX_lt ha0 hc0 hca hunit_ac hr0 hs_pos hunit_rs hrX_le_sY
        hBsupport hS_nonneg hlin_axis
  · have hS_nonpos : c * s - a * r ≤ 0 := le_of_not_ge hS_nonneg
    have hS_arg_nonneg : 0 ≤ a * r - c * s := by linarith
    have habs : |a * r - c * s| = a * r - c * s :=
      abs_of_nonneg hS_arg_nonneg
    have hlin_axis :
        (1 : ℝ) + a * (s + r) + c * (r - s) ≤ 2 * (s * X + r * Y) := by
      rw [habs] at hsep
      linarith
    exact
      large_vertical_nonaxis_nw_steep_high_x_second_sat_first_endpoint_S_nonpos
        X Y a c r s hX_nonneg hY_nonneg hunit_dist hnarrow hendpoint
        hY_large hX_lt ha0 hc0 hca hunit_ac hr0 hs_pos hunit_rs hrX_le_sY
        hBsupport hS_nonpos hlin_axis

/-- Scalar high-`x` residual for the steep northwest/southeast second SAT
branch.

Here `(a,c)` is the steep northwest support frame of the side square and
`(r,s)` is the first-quadrant frame extracted from the southeast support of the
corner square.  The SAT branch is the corner-square perpendicular/support axis
`s*X + r*Y`.

This is deliberately stated in `X,Y,ξ,ν` coordinates so the geometric wrapper
only has to transport support, clearance, and determinant identities. -/
theorem large_vertical_nonaxis_nw_steep_high_x_second_sat_small_r_area_lower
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
    (_hξ_X_high : (a - c) / 2 < ξ + X)
    (_hξ_X_upper : ξ + X < (a + c) / 2)
    (hν_lower : max 0 (Y - 1) ≤ ν)
    (_hν_upper : ν ≤ Y - (1 / 2 : ℝ))
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit_ac : a ^ 2 + c ^ 2 = 1)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hrX_le_sY : r * X ≤ s * Y)
    (hBsupport : (1 : ℝ) ≤ a * X + c * Y)
    (hcorner_clear : (1 / 2 : ℝ) ≤ r * ξ + s * ν)
    (hsep :
      (1 / 2 : ℝ) + (c * r + a * s + |a * r - c * s|) / 2 ≤ s * X + r * Y) :
    (1 : ℝ) ≤ ((1 / 2 : ℝ) + ν) * X + ((1 / 2 : ℝ) + ξ) * Y := by
  by_cases hs_pos : 0 < s
  · have hξ_lower : max 0 ((1 / 2 : ℝ) - X) ≤ ξ := by
      rw [max_le_iff]
      constructor
      · exact hξ_nonneg
      · linarith
    have hfirst_endpoint :
        (1 : ℝ) ≤ (X + Y) / 2 + X / (2 * s) +
          (Y - r * X / s) * max 0 ((1 / 2 : ℝ) - X) :=
      large_vertical_nonaxis_nw_steep_high_x_second_sat_first_endpoint
        X Y a c r s hX_nonneg hY_nonneg hunit_dist hnarrow hendpoint
        hY_large hX_lt ha0 hc0 hca hunit_ac hr0 hs_pos hunit_rs hrX_le_sY
        hBsupport hsep
    exact
      large_vertical_nonaxis_nw_steep_high_x_lp_first_endpoint_area
        X Y ξ ν (1 / 2) r s hX_nonneg hs_pos hξ_lower hcorner_clear
        hrX_le_sY hfirst_endpoint
  · have hs_eq : s = 0 := le_antisymm (le_of_not_gt hs_pos) hs0
    have hr_le_one : r ≤ 1 := by
      nlinarith [hunit_rs, hs_eq, sq_nonneg (r - 1)]
    have hcorner_rξ : (1 / 2 : ℝ) ≤ r * ξ := by
      simpa [hs_eq] using hcorner_clear
    have hrξ_le_ξ : r * ξ ≤ ξ := by
      have hmul := mul_le_mul_of_nonneg_right hr_le_one hξ_nonneg
      simpa using hmul
    have hξ_ge_half : (1 / 2 : ℝ) ≤ ξ := le_trans hcorner_rξ hrξ_le_ξ
    have hν_nonneg : 0 ≤ ν :=
      le_trans (le_max_left 0 (Y - 1)) hν_lower
    have hfirst_nonneg : 0 ≤ ((1 / 2 : ℝ) + ν) * X :=
      mul_nonneg (by linarith) hX_nonneg
    have hsecond_ge_Y : Y ≤ ((1 / 2 : ℝ) + ξ) * Y := by
      have hcoeff : (1 : ℝ) ≤ (1 / 2 : ℝ) + ξ := by linarith
      simpa using mul_le_mul_of_nonneg_right hcoeff hY_nonneg
    nlinarith

/-- Scalar high-`x` second-SAT area lower.  The large-`r` branch
`s*Y <= r*X` is the existing high-`x` large-`r` area certificate; only the
small-`r` branch needs the second-SAT axis. -/
theorem large_vertical_nonaxis_nw_steep_high_x_second_sat_area_lower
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
    (hξ_X_high : (a - c) / 2 < ξ + X)
    (hξ_X_upper : ξ + X < (a + c) / 2)
    (hν_lower : max 0 (Y - 1) ≤ ν)
    (hν_upper : ν ≤ Y - (1 / 2 : ℝ))
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit_ac : a ^ 2 + c ^ 2 = 1)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hBsupport : (1 : ℝ) ≤ a * X + c * Y)
    (hcorner_clear : (1 / 2 : ℝ) ≤ r * ξ + s * ν)
    (hsep :
      (1 / 2 : ℝ) + (c * r + a * s + |a * r - c * s|) / 2 ≤ s * X + r * Y) :
    (1 : ℝ) ≤ ((1 / 2 : ℝ) + ν) * X + ((1 / 2 : ℝ) + ξ) * Y := by
  by_cases hlarge : s * Y ≤ r * X
  · have hX_lt_two : X < 2 := by linarith
    exact large_vertical_nonaxis_nw_steep_high_x_large_r_area
      X Y ξ ν r s hX_nonneg hX_lt_two hY_nonneg hendpoint hr0 hs0
      hunit_rs hlarge hν_lower hcorner_clear
  · have hrX_le_sY : r * X ≤ s * Y := le_of_not_ge hlarge
    exact large_vertical_nonaxis_nw_steep_high_x_second_sat_small_r_area_lower
      X Y ξ ν a c r s hX_nonneg hY_nonneg hunit_dist hnarrow hendpoint
      hY_large hX_lt hξ_nonneg hξ_X_lower hξ_X_high hξ_X_upper hν_lower
      hν_upper ha0 hc0 hca hunit_ac hr0 hs0 hunit_rs hrX_le_sY hBsupport
      hcorner_clear hsep

end CenterAreaLemma
