import CenterAreaLemma.Algebra.LargeVerticalThirdQuadratic
import CenterAreaLemma.Traps.LocalLargeVerticalNonaxisNEScalarDualLeft

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

/-- The mixed first-quadrant SAT threshold is at least one. -/
private theorem large_vertical_nonaxis_ne_frame_sat_third_threshold_ge_one
    (r s rC sC : ℝ)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1) :
    (1 : ℝ) ≤
      (1 / 2 : ℝ) +
        (r * rC + s * sC + |s * rC - r * sC|) / 2 := by
  let A : ℝ := r * rC + s * sC
  let K : ℝ := s * rC - r * sC
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    exact add_nonneg (mul_nonneg hr0 hrC0) (mul_nonneg hs0 hsC0)
  have hAK_unit : A ^ 2 + K ^ 2 = 1 := by
    calc
      A ^ 2 + K ^ 2 = (r ^ 2 + s ^ 2) * (rC ^ 2 + sC ^ 2) := by
        dsimp [A, K]
        ring
      _ = 1 := by
        rw [hunit, hunitC]
        norm_num
  have hA_abs_ge_one : (1 : ℝ) ≤ A + |K| := by
    have hsum_nonneg : 0 ≤ A + |K| := by positivity
    have hsum_sq : (1 : ℝ) ^ 2 ≤ (A + |K|) ^ 2 := by
      have hcross : 0 ≤ 2 * A * |K| :=
        mul_nonneg (mul_nonneg (by norm_num) hA_nonneg) (abs_nonneg K)
      calc
        (1 : ℝ) ^ 2 = A ^ 2 + K ^ 2 := by
          rw [hAK_unit]
          norm_num
        _ ≤ A ^ 2 + K ^ 2 + 2 * A * |K| := by linarith
        _ = (A + |K|) ^ 2 := by
          rw [← sq_abs K]
          ring
    exact (sq_le_sq₀ zero_le_one hsum_nonneg).mp hsum_sq
  have hraw :
      (1 : ℝ) ≤ r * rC + s * sC + |s * rC - r * sC| := by
    simpa [A, K] using hA_abs_ge_one
  linarith

/-- Third-axis dual-left scalar bound.

With `D = 1 - Y + X/2` and
`B = 1/2 - rC * (1/2-X) - sC * (Y-1)`, this is the missing certificate for
the branch where the LP weight comparison uses the `Y/rC` side. -/
theorem large_vertical_nonaxis_ne_frame_sat_third_lp_core_dual_left_bound
    (X Y r s rC sC : ℝ)
    (hX_nonneg : 0 ≤ X)
    (_hY_nonneg : 0 ≤ Y)
    (hnarrow : X + Y / 2 < 1)
    (hY_large : (1 : ℝ) ≤ Y)
    (_hendpoint : (1 : ℝ) ≤ X / 2 + Y)
    (_hr0 : 0 ≤ r)
    (_hr_pos : 0 < r)
    (_hs0 : 0 ≤ s)
    (_hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (_hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (_hsep :
      (1 / 2 : ℝ) + (r * rC + s * sC + |s * rC - r * sC|) / 2 ≤
        -r * X + s * Y)
    (hdual : Y * sC ≤ X * rC) :
    rC * ((1 : ℝ) - Y + X / 2) ≤
      Y * ((1 / 2 : ℝ) - rC * ((1 / 2 : ℝ) - X) - sC * (Y - 1)) := by
  exact
    large_vertical_nonaxis_ne_frame_sat_second_lp_core_dual_left_bound
      X Y rC sC hX_nonneg hnarrow hY_large hrC0 hunitC hdual

/-- The boundary factor
`Q = (1-rC)/2 + X*(rC-sC/2)` is nonnegative on the first-quadrant unit
side-frame for `0 <= X < 1`. -/
private theorem large_vertical_nonaxis_ne_frame_sat_third_boundary_Q_nonneg
    (X rC sC : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hX_lt_one : X < 1)
    (hrC0 : 0 ≤ rC)
    (_hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1) :
    0 ≤ ((1 : ℝ) - rC) / 2 + X * (rC - sC / 2) := by
  have hX_le_one : X ≤ 1 := le_of_lt hX_lt_one
  have hrC_le_one : rC ≤ 1 := by
    nlinarith [hunitC, hrC0, sq_nonneg sC, sq_nonneg (rC - 1)]
  have hsC_le_one : sC ≤ 1 := by
    nlinarith [hunitC, sq_nonneg rC, sq_nonneg (sC - 1)]
  by_cases hcoef_nonneg : 0 ≤ rC - sC / 2
  · have hbase_nonneg : 0 ≤ ((1 : ℝ) - rC) / 2 := by linarith
    exact add_nonneg hbase_nonneg (mul_nonneg hX_nonneg hcoef_nonneg)
  · have hcoef_nonpos : rC - sC / 2 ≤ 0 := le_of_not_ge hcoef_nonneg
    have hcoef_le_scaled : rC - sC / 2 ≤ X * (rC - sC / 2) := by
      have hmul := mul_le_mul_of_nonpos_right hX_le_one hcoef_nonpos
      simpa using hmul
    nlinarith

private theorem
    large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_nonneg_of_slope
    (X r s rC sC : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hX_lt_one : X < 1)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hK_nonneg : 0 ≤ s * rC - r * sC)
    (hslope_pos : 0 < s / 2 - r) :
    0 ≤
      s * X * (((1 : ℝ) - rC) / 2 + X * (rC - sC / 2)) -
        sC * ((1 : ℝ) - X) *
          (s * ((1 : ℝ) + X / 2) - r * X -
            ((1 / 2 : ℝ) + (r * rC + s * sC + (s * rC - r * sC)) / 2)) := by
  have hquad :
      0 ≤
        (s * rC - r * sC) * X ^ 2 +
          ((-sC / 2 + s / 2 + s * sC / 2 - s * sC ^ 2 / 2 -
                s * rC / 2 - s * rC * sC / 2 + r * sC +
                r * sC ^ 2 / 2 - r * rC * sC / 2) *
              X) +
            (sC / 2 - s * sC + s * sC ^ 2 / 2 + s * rC * sC / 2 -
              r * sC ^ 2 / 2 + r * rC * sC / 2) :=
    large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_quadratic_nonneg
      X r s rC sC hX_nonneg hX_lt_one hr0 hs0 hunit hrC0 hsC0 hunitC
      hK_nonneg hslope_pos
  have hgap_identity :
      s * X * (((1 : ℝ) - rC) / 2 + X * (rC - sC / 2)) -
          sC * ((1 : ℝ) - X) *
            (s * ((1 : ℝ) + X / 2) - r * X -
              ((1 / 2 : ℝ) + (r * rC + s * sC + (s * rC - r * sC)) / 2)) =
        (s * rC - r * sC) * X ^ 2 +
          ((-sC / 2 + s / 2 + s * sC / 2 - s * sC ^ 2 / 2 -
                s * rC / 2 - s * rC * sC / 2 + r * sC +
                r * sC ^ 2 / 2 - r * rC * sC / 2) *
              X) +
            (sC / 2 - s * sC + s * sC ^ 2 / 2 + s * rC * sC / 2 -
              r * sC ^ 2 / 2 + r * rC * sC / 2) := by
    ring
  rw [hgap_identity]
  exact hquad

/-- Positive-boundary-slack core for the third-axis dual-right margin.

The complementary `M <= 0` branch is closed directly from `Q >= 0`; this is
the only branch where the SAT threshold has to be used quantitatively. -/
private theorem
    large_vertical_nonaxis_ne_frame_sat_third_dual_right_boundary_margin_K_nonneg_of_slope
    (X r s rC sC : ℝ)
    (hX_nonneg : 0 ≤ X)
    (_hX_pos : 0 < X)
    (hX_lt_one : X < 1)
    (hr0 : 0 ≤ r)
    (_hr_pos : 0 < r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (_hdual_boundary : X * rC < ((1 : ℝ) + X / 2) * sC)
    (hK_nonneg : 0 ≤ s * rC - r * sC)
    (hslope_pos : 0 < s / 2 - r)
    (_hM_pos :
      0 <
        s * ((1 : ℝ) + X / 2) - r * X -
          ((1 / 2 : ℝ) + (r * rC + s * sC + (s * rC - r * sC)) / 2)) :
    sC * ((1 : ℝ) - X) *
        (s * ((1 : ℝ) + X / 2) - r * X -
          ((1 / 2 : ℝ) + (r * rC + s * sC + (s * rC - r * sC)) / 2)) ≤
      s * X * (((1 : ℝ) - rC) / 2 + X * (rC - sC / 2)) := by
  have hgap_nonneg :
      0 ≤
        s * X * (((1 : ℝ) - rC) / 2 + X * (rC - sC / 2)) -
          sC * ((1 : ℝ) - X) *
            (s * ((1 : ℝ) + X / 2) - r * X -
              ((1 / 2 : ℝ) + (r * rC + s * sC + (s * rC - r * sC)) / 2)) :=
    large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_nonneg_of_slope
      X r s rC sC hX_nonneg hX_lt_one hr0 hs0 hunit hrC0 hsC0 hunitC
      hK_nonneg hslope_pos
  linarith

private theorem large_vertical_nonaxis_ne_frame_sat_third_dual_right_boundary_margin_K_nonneg
    (X r s rC sC : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hX_lt_one : X < 1)
    (hr0 : 0 ≤ r)
    (hr_pos : 0 < r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hdual_boundary : X * rC < ((1 : ℝ) + X / 2) * sC)
    (hK_nonneg : 0 ≤ s * rC - r * sC)
    (hM_pos :
      0 <
        s * ((1 : ℝ) + X / 2) - r * X -
          ((1 / 2 : ℝ) + (r * rC + s * sC + (s * rC - r * sC)) / 2)) :
    sC * ((1 : ℝ) - X) *
        (s * ((1 : ℝ) + X / 2) - r * X -
          ((1 / 2 : ℝ) + (r * rC + s * sC + (s * rC - r * sC)) / 2)) ≤
      s * X * (((1 : ℝ) - rC) / 2 + X * (rC - sC / 2)) := by
  have hH_ge_one :
      (1 : ℝ) ≤
        (1 / 2 : ℝ) + (r * rC + s * sC + (s * rC - r * sC)) / 2 := by
    have h :=
      large_vertical_nonaxis_ne_frame_sat_third_threshold_ge_one
        r s rC sC hr0 hs0 hunit hrC0 hsC0 hunitC
    simpa [abs_of_nonneg hK_nonneg] using h
  have hs_le_one : s ≤ 1 := by
    nlinarith [hunit, hs0, sq_nonneg r, sq_nonneg (s - 1)]
  have hN_pos : 0 < s + X * (s / 2 - r) - 1 := by
    nlinarith
  have hslope_pos : 0 < s / 2 - r := by
    by_contra hnot
    have hslope_nonpos : s / 2 - r ≤ 0 := le_of_not_gt hnot
    have hprod_nonpos : X * (s / 2 - r) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hX_nonneg hslope_nonpos
    nlinarith
  have hX_pos : 0 < X := by
    by_contra hnot
    have hX_nonpos : X ≤ 0 := le_of_not_gt hnot
    have hX_eq : X = 0 := le_antisymm hX_nonpos hX_nonneg
    nlinarith
  exact
    large_vertical_nonaxis_ne_frame_sat_third_dual_right_boundary_margin_K_nonneg_of_slope
      X r s rC sC hX_nonneg hX_pos hX_lt_one hr0 hr_pos hs0 hunit hrC0
      hsC0 hunitC hdual_boundary hK_nonneg hslope_pos hM_pos

private theorem
    large_vertical_nonaxis_ne_frame_sat_third_K_neg_slope_factor_bound
    (X r s rC sC : ℝ)
    (hX_lt_one : X < 1)
    (hs0 : 0 ≤ s)
    (hrC0 : 0 ≤ rC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hK_neg : s * rC - r * sC < 0) :
    sC * ((1 : ℝ) - X) * (s / 2 - r) ≤
      s * (((1 : ℝ) - rC) / 2 + X * (rC - sC / 2)) := by
  let K : ℝ := s * rC - r * sC
  have hsC_le_one : sC ≤ 1 := by
    nlinarith [hunitC, sq_nonneg rC, sq_nonneg (sC - 1)]
  have hbase_nonneg : 0 ≤ s * ((1 : ℝ) + rC - sC) / 2 := by
    nlinarith
  have hK_scaled : K < X * K := by
    have hK_lt_zero : K < 0 := by
      dsimp [K]
      exact hK_neg
    have hmul := mul_lt_mul_of_neg_right hX_lt_one hK_lt_zero
    simpa [K] using hmul
  have hdelta_nonneg : 0 ≤ X * K - K := by
    linarith
  have hgap_identity :
      s * (((1 : ℝ) - rC) / 2 + X * (rC - sC / 2)) -
          sC * ((1 : ℝ) - X) * (s / 2 - r) =
        s * ((1 : ℝ) + rC - sC) / 2 + (X * K - K) := by
    dsimp [K]
    ring
  have hgap_nonneg :
      0 ≤
        s * (((1 : ℝ) - rC) / 2 + X * (rC - sC / 2)) -
          sC * ((1 : ℝ) - X) * (s / 2 - r) := by
    rw [hgap_identity]
    linarith
  linarith

private theorem large_vertical_nonaxis_ne_frame_sat_third_dual_right_boundary_margin_K_neg_of_slope
    (X r s rC sC : ℝ)
    (hX_nonneg : 0 ≤ X)
    (_hX_pos : 0 < X)
    (hX_lt_one : X < 1)
    (hr0 : 0 ≤ r)
    (_hr_pos : 0 < r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (_hdual_boundary : X * rC < ((1 : ℝ) + X / 2) * sC)
    (hK_neg : s * rC - r * sC < 0)
    (_hslope_pos : 0 < s / 2 - r)
    (_hM_pos :
      0 <
        s * ((1 : ℝ) + X / 2) - r * X -
          ((1 / 2 : ℝ) + (r * rC + s * sC + (r * sC - s * rC)) / 2)) :
    sC * ((1 : ℝ) - X) *
        (s * ((1 : ℝ) + X / 2) - r * X -
          ((1 / 2 : ℝ) + (r * rC + s * sC + (r * sC - s * rC)) / 2)) ≤
      s * X * (((1 : ℝ) - rC) / 2 + X * (rC - sC / 2)) := by
  let M : ℝ :=
    s * ((1 : ℝ) + X / 2) - r * X -
      ((1 / 2 : ℝ) + (r * rC + s * sC + (r * sC - s * rC)) / 2)
  let Q : ℝ := ((1 : ℝ) - rC) / 2 + X * (rC - sC / 2)
  have hH_ge_one :
      (1 : ℝ) ≤
        (1 / 2 : ℝ) + (r * rC + s * sC + (r * sC - s * rC)) / 2 := by
    have h :=
      large_vertical_nonaxis_ne_frame_sat_third_threshold_ge_one
        r s rC sC hr0 hs0 hunit hrC0 hsC0 hunitC
    have habs : |s * rC + -(r * sC)| = r * sC + -(s * rC) := by
      have h_abs := abs_of_neg hK_neg
      simpa [sub_eq_add_neg] using h_abs
    simpa [sub_eq_add_neg, habs] using h
  have hs_le_one : s ≤ 1 := by
    nlinarith [hunit, hs0, sq_nonneg r, sq_nonneg (s - 1)]
  have hM_le_slope : M ≤ X * (s / 2 - r) := by
    dsimp [M]
    nlinarith
  have hone_minus_X_nonneg : 0 ≤ (1 : ℝ) - X := by
    linarith
  have hscale_nonneg : 0 ≤ sC * ((1 : ℝ) - X) :=
    mul_nonneg hsC0 hone_minus_X_nonneg
  have hM_scaled :
      sC * ((1 : ℝ) - X) * M ≤
        sC * ((1 : ℝ) - X) * (X * (s / 2 - r)) :=
    mul_le_mul_of_nonneg_left hM_le_slope hscale_nonneg
  have hfactor :
      sC * ((1 : ℝ) - X) * (s / 2 - r) ≤ s * Q := by
    dsimp [Q]
    exact
      large_vertical_nonaxis_ne_frame_sat_third_K_neg_slope_factor_bound
        X r s rC sC hX_lt_one hs0 hrC0 hunitC hK_neg
  have hfactor_scaled :
      X * (sC * ((1 : ℝ) - X) * (s / 2 - r)) ≤ X * (s * Q) :=
    mul_le_mul_of_nonneg_left hfactor hX_nonneg
  dsimp [M, Q] at hM_scaled hfactor_scaled ⊢
  nlinarith

private theorem large_vertical_nonaxis_ne_frame_sat_third_dual_right_boundary_margin_K_neg
    (X r s rC sC : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hX_lt_one : X < 1)
    (hr0 : 0 ≤ r)
    (hr_pos : 0 < r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hdual_boundary : X * rC < ((1 : ℝ) + X / 2) * sC)
    (hK_neg : s * rC - r * sC < 0)
    (hM_pos :
      0 <
        s * ((1 : ℝ) + X / 2) - r * X -
          ((1 / 2 : ℝ) + (r * rC + s * sC + (r * sC - s * rC)) / 2)) :
    sC * ((1 : ℝ) - X) *
        (s * ((1 : ℝ) + X / 2) - r * X -
          ((1 / 2 : ℝ) + (r * rC + s * sC + (r * sC - s * rC)) / 2)) ≤
      s * X * (((1 : ℝ) - rC) / 2 + X * (rC - sC / 2)) := by
  have hH_ge_one :
      (1 : ℝ) ≤
        (1 / 2 : ℝ) + (r * rC + s * sC + (r * sC - s * rC)) / 2 := by
    have h :=
      large_vertical_nonaxis_ne_frame_sat_third_threshold_ge_one
        r s rC sC hr0 hs0 hunit hrC0 hsC0 hunitC
    have habs : |s * rC + -(r * sC)| = r * sC + -(s * rC) := by
      have h_abs := abs_of_neg hK_neg
      simpa [sub_eq_add_neg] using h_abs
    simpa [sub_eq_add_neg, habs] using h
  have hs_le_one : s ≤ 1 := by
    nlinarith [hunit, hs0, sq_nonneg r, sq_nonneg (s - 1)]
  have hN_pos : 0 < s + X * (s / 2 - r) - 1 := by
    nlinarith
  have hslope_pos : 0 < s / 2 - r := by
    by_contra hnot
    have hslope_nonpos : s / 2 - r ≤ 0 := le_of_not_gt hnot
    have hprod_nonpos : X * (s / 2 - r) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hX_nonneg hslope_nonpos
    nlinarith
  have hX_pos : 0 < X := by
    by_contra hnot
    have hX_nonpos : X ≤ 0 := le_of_not_gt hnot
    have hX_eq : X = 0 := le_antisymm hX_nonpos hX_nonneg
    nlinarith
  exact
    large_vertical_nonaxis_ne_frame_sat_third_dual_right_boundary_margin_K_neg_of_slope
      X r s rC sC hX_nonneg hX_pos hX_lt_one hr0 hr_pos hs0 hunit hrC0
      hsC0 hunitC hdual_boundary hK_neg hslope_pos hM_pos

private theorem large_vertical_nonaxis_ne_frame_sat_third_dual_right_boundary_margin_of_M_pos
    (X r s rC sC : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hX_lt_one : X < 1)
    (hr0 : 0 ≤ r)
    (hr_pos : 0 < r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hdual_boundary : X * rC < ((1 : ℝ) + X / 2) * sC)
    (hM_pos :
      0 <
        s * ((1 : ℝ) + X / 2) - r * X -
          ((1 / 2 : ℝ) + (r * rC + s * sC + |s * rC - r * sC|) / 2)) :
    sC * ((1 : ℝ) - X) *
        (s * ((1 : ℝ) + X / 2) - r * X -
          ((1 / 2 : ℝ) + (r * rC + s * sC + |s * rC - r * sC|) / 2)) ≤
      s * X * (((1 : ℝ) - rC) / 2 + X * (rC - sC / 2)) := by
  by_cases hK_nonneg : 0 ≤ s * rC - r * sC
  · have hM_pos_signed :
      0 <
        s * ((1 : ℝ) + X / 2) - r * X -
          ((1 / 2 : ℝ) + (r * rC + s * sC + (s * rC - r * sC)) / 2) := by
      simpa [abs_of_nonneg hK_nonneg] using hM_pos
    have hbound :
        sC * ((1 : ℝ) - X) *
            (s * ((1 : ℝ) + X / 2) - r * X -
              ((1 / 2 : ℝ) + (r * rC + s * sC + (s * rC - r * sC)) / 2)) ≤
          s * X * (((1 : ℝ) - rC) / 2 + X * (rC - sC / 2)) :=
      large_vertical_nonaxis_ne_frame_sat_third_dual_right_boundary_margin_K_nonneg
        X r s rC sC hX_nonneg hX_lt_one hr0 hr_pos hs0 hunit hrC0 hsC0
        hunitC hdual_boundary hK_nonneg hM_pos_signed
    simpa [abs_of_nonneg hK_nonneg] using hbound
  · have hK_neg : s * rC - r * sC < 0 := lt_of_not_ge hK_nonneg
    have hM_pos_signed :
      0 <
        s * ((1 : ℝ) + X / 2) - r * X -
          ((1 / 2 : ℝ) + (r * rC + s * sC + (r * sC - s * rC)) / 2) := by
      have habs : |s * rC + -(r * sC)| = r * sC + -(s * rC) := by
        have h := abs_of_neg hK_neg
        simpa [sub_eq_add_neg] using h
      simpa [sub_eq_add_neg, habs] using hM_pos
    have hbound :
        sC * ((1 : ℝ) - X) *
            (s * ((1 : ℝ) + X / 2) - r * X -
              ((1 / 2 : ℝ) + (r * rC + s * sC + (r * sC - s * rC)) / 2)) ≤
          s * X * (((1 : ℝ) - rC) / 2 + X * (rC - sC / 2)) :=
      large_vertical_nonaxis_ne_frame_sat_third_dual_right_boundary_margin_K_neg
        X r s rC sC hX_nonneg hX_lt_one hr0 hr_pos hs0 hunit hrC0 hsC0
        hunitC hdual_boundary hK_neg hM_pos_signed
    have habs : |s * rC + -(r * sC)| = r * sC + -(s * rC) := by
      have h := abs_of_neg hK_neg
      simpa [sub_eq_add_neg] using h
    simpa [sub_eq_add_neg, habs] using hbound

/-- Boundary margin for the third-axis dual-right scalar bound.

After writing `W = 1 - Y + X/2`, the third-axis SAT inequality gives
`s * W <= s*(1+X/2) - r*X - H`.  This theorem is the remaining pure boundary
certificate needed to turn that upper bound for `W` into
`sC * W <= X * B`. -/
private theorem large_vertical_nonaxis_ne_frame_sat_third_dual_right_boundary_margin
    (X r s rC sC : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hX_lt_one : X < 1)
    (hr0 : 0 ≤ r)
    (hr_pos : 0 < r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hdual_boundary : X * rC < ((1 : ℝ) + X / 2) * sC) :
    sC * ((1 : ℝ) - X) *
        (s * ((1 : ℝ) + X / 2) - r * X -
          ((1 / 2 : ℝ) + (r * rC + s * sC + |s * rC - r * sC|) / 2)) ≤
      s * X * (((1 : ℝ) - rC) / 2 + X * (rC - sC / 2)) := by
  let M : ℝ :=
    s * ((1 : ℝ) + X / 2) - r * X -
      ((1 / 2 : ℝ) + (r * rC + s * sC + |s * rC - r * sC|) / 2)
  let Q : ℝ := ((1 : ℝ) - rC) / 2 + X * (rC - sC / 2)
  have hQ_nonneg : 0 ≤ Q := by
    dsimp [Q]
    exact
      large_vertical_nonaxis_ne_frame_sat_third_boundary_Q_nonneg
        X rC sC hX_nonneg hX_lt_one hrC0 hsC0 hunitC
  by_cases hM_nonpos : M ≤ 0
  · have hone_minus_X_nonneg : 0 ≤ (1 : ℝ) - X := by linarith
    have hlhs_nonpos : sC * ((1 : ℝ) - X) * M ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hsC0 hone_minus_X_nonneg) hM_nonpos
    have hrhs_nonneg : 0 ≤ s * X * Q :=
      mul_nonneg (mul_nonneg hs0 hX_nonneg) hQ_nonneg
    dsimp [M, Q] at hlhs_nonpos hrhs_nonneg ⊢
    linarith
  · have hM_pos : 0 < M := lt_of_not_ge hM_nonpos
    dsimp [M, Q] at hM_pos ⊢
    exact
      large_vertical_nonaxis_ne_frame_sat_third_dual_right_boundary_margin_of_M_pos
        X r s rC sC hX_nonneg hX_lt_one hr0 hr_pos hs0 hunit hrC0 hsC0
        hunitC hdual_boundary hM_pos

/-- Third-axis dual-right scalar bound.

This is the complementary third-axis certificate for the branch where the LP
weight comparison uses the `X/sC` side.  The positive slack hypothesis is
derived in the wrapper from the strict determinant deficit. -/
theorem large_vertical_nonaxis_ne_frame_sat_third_lp_core_dual_right_bound
    (X Y r s rC sC : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hnarrow : X + Y / 2 < 1)
    (hY_large : (1 : ℝ) ≤ Y)
    (_hendpoint : (1 : ℝ) ≤ X / 2 + Y)
    (hr0 : 0 ≤ r)
    (hr_pos : 0 < r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hD_pos : 0 < (1 : ℝ) - Y + X / 2)
    (hsep :
      (1 / 2 : ℝ) + (r * rC + s * sC + |s * rC - r * sC|) / 2 ≤
        -r * X + s * Y)
    (hdual_gt : X * rC < Y * sC) :
    sC * ((1 : ℝ) - Y + X / 2) ≤
      X * ((1 / 2 : ℝ) - rC * ((1 / 2 : ℝ) - X) - sC * (Y - 1)) := by
  let W : ℝ := (1 : ℝ) - Y + X / 2
  let H : ℝ :=
    (1 / 2 : ℝ) + (r * rC + s * sC + |s * rC - r * sC|) / 2
  let Q : ℝ := ((1 : ℝ) - rC) / 2 + X * (rC - sC / 2)
  have hX_lt_one : X < 1 := by nlinarith
  have hone_minus_X_nonneg : 0 ≤ (1 : ℝ) - X := by linarith
  have hY_boundary : Y < (1 : ℝ) + X / 2 := by
    linarith
  have hdual_boundary : X * rC < ((1 : ℝ) + X / 2) * sC := by
    have hY_sC_le : Y * sC ≤ ((1 : ℝ) + X / 2) * sC :=
      mul_le_mul_of_nonneg_right (le_of_lt hY_boundary) hsC0
    exact lt_of_lt_of_le hdual_gt hY_sC_le
  have hboundary :
      sC * ((1 : ℝ) - X) *
          (s * ((1 : ℝ) + X / 2) - r * X - H) ≤
        s * X * Q := by
    exact
      large_vertical_nonaxis_ne_frame_sat_third_dual_right_boundary_margin
        X r s rC sC hX_nonneg hX_lt_one hr0 hr_pos hs0 hunit hrC0 hsC0
        hunitC hdual_boundary
  have hW_bound : s * W ≤ s * ((1 : ℝ) + X / 2) - r * X - H := by
    dsimp [W, H]
    nlinarith [hsep]
  have hscaled_W :
      sC * ((1 : ℝ) - X) * (s * W) ≤
        sC * ((1 : ℝ) - X) *
          (s * ((1 : ℝ) + X / 2) - r * X - H) := by
    exact mul_le_mul_of_nonneg_left hW_bound
      (mul_nonneg hsC0 hone_minus_X_nonneg)
  have hs_pos : 0 < s := by
    by_contra hnot
    have hs_nonpos : s ≤ 0 := le_of_not_gt hnot
    have hs_eq : s = 0 := le_antisymm hs_nonpos hs0
    have hH_pos : 0 < H := by
      have hA_nonneg : 0 ≤ r * rC + s * sC :=
        add_nonneg (mul_nonneg hr0 hrC0) (mul_nonneg hs0 hsC0)
      dsimp [H]
      positivity
    have hq_nonpos : -r * X + s * Y ≤ 0 := by
      have hrX_nonneg : 0 ≤ r * X := mul_nonneg hr0 hX_nonneg
      nlinarith
    have hsep_H : H ≤ -r * X + s * Y := by
      dsimp [H]
      exact hsep
    linarith
  have htarget_scaled :
      s * (sC * W) ≤
        s * (X * ((1 / 2 : ℝ) - rC * ((1 / 2 : ℝ) - X) - sC * (Y - 1))) := by
    have hgap_identity :
        X * ((1 / 2 : ℝ) - rC * ((1 / 2 : ℝ) - X) - sC * (Y - 1)) -
            sC * W =
          X * Q - sC * ((1 : ℝ) - X) * W := by
      dsimp [W, Q]
      ring
    have hnonneg_gap : 0 ≤ X * Q - sC * ((1 : ℝ) - X) * W := by
      nlinarith
    nlinarith
  have htarget :
      sC * W ≤
        X * ((1 / 2 : ℝ) - rC * ((1 / 2 : ℝ) - X) - sC * (Y - 1)) :=
    le_of_mul_le_mul_left htarget_scaled hs_pos
  simpa [W] using htarget

end CenterAreaLemma
