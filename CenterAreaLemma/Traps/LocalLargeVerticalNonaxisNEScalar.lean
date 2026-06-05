import CenterAreaLemma.Traps.LocalLargeVerticalNonaxisNEScalarDualRight
import CenterAreaLemma.Traps.LocalLargeVerticalNonaxisNEScalarThird

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

private theorem ne_frame_sat_threshold_ge_one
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

/-- First-axis dual-right scalar bound.  With
`D = 1 - Y + X/2` and
`B = 1/2 - rC*(1/2-X) - sC*(Y-1)`, this is the first-axis analogue of the
closed second-axis dual-right bound. -/
private theorem large_vertical_nonaxis_ne_frame_sat_first_lp_core_dual_right_bound
    (X Y r s rC sC : ℝ)
    (hX_nonneg : 0 ≤ X)
    (_hY_nonneg : 0 ≤ Y)
    (hnarrow : X + Y / 2 < 1)
    (_hsupport : (1 : ℝ) ≤ -r * X + s * Y)
    (hY_large : (1 : ℝ) ≤ Y)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hsep :
      (1 / 2 : ℝ) + (r * rC + s * sC + |s * rC - r * sC|) / 2 ≤
        -rC * X + sC * Y)
    (_hdual_gt : X * rC < Y * sC) :
    sC * ((1 : ℝ) - Y + X / 2) ≤
      X * ((1 / 2 : ℝ) - rC * ((1 / 2 : ℝ) - X) - sC * (Y - 1)) := by
  have hX_lt_one : X < 1 := by linarith
  have hone_minus_X_nonneg : 0 ≤ (1 : ℝ) - X := by linarith
  have hsC_le_one : sC ≤ 1 := by
    nlinarith [hunitC, sq_nonneg rC, sq_nonneg (sC - 1)]
  have hthreshold :
      (1 : ℝ) ≤
        (1 / 2 : ℝ) +
          (r * rC + s * sC + |s * rC - r * sC|) / 2 :=
    ne_frame_sat_threshold_ge_one r s rC sC hr0 hs0 hunit hrC0 hsC0 hunitC
  have hsC_le_axis : sC ≤ -rC * X + sC * Y :=
    le_trans (le_trans hsC_le_one hthreshold) hsep
  have haxis_scaled :
      ((1 : ℝ) - X) * sC ≤ ((1 : ℝ) - X) * (-rC * X + sC * Y) :=
    mul_le_mul_of_nonneg_left hsC_le_axis hone_minus_X_nonneg
  have htail_nonneg : 0 ≤ X / 2 * ((1 : ℝ) + rC - sC) := by
    have hbase_nonneg : 0 ≤ (1 : ℝ) + rC - sC := by linarith
    exact mul_nonneg (div_nonneg hX_nonneg (by norm_num)) hbase_nonneg
  have hgap_nonneg :
      0 ≤
        ((1 : ℝ) - X) * (-rC * X + sC * Y) - sC +
          X / 2 * ((1 : ℝ) + rC + sC) := by
    nlinarith
  have hgap_identity :
      X * ((1 / 2 : ℝ) - rC * ((1 / 2 : ℝ) - X) - sC * (Y - 1)) -
          sC * ((1 : ℝ) - Y + X / 2) =
        ((1 : ℝ) - X) * (-rC * X + sC * Y) - sC +
          X / 2 * ((1 : ℝ) + rC + sC) := by
    ring
  have htarget_nonneg :
      0 ≤
        X * ((1 / 2 : ℝ) - rC * ((1 / 2 : ℝ) - X) - sC * (Y - 1)) -
          sC * ((1 : ℝ) - Y + X / 2) := by
    rw [hgap_identity]
    exact hgap_nonneg
  linarith

private theorem large_vertical_nonaxis_ne_frame_sat_first_lp_core_contradiction
    (X Y r s rC sC u v : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hnarrow : X + Y / 2 < 1)
    (hsupport : (1 : ℝ) ≤ -r * X + s * Y)
    (hY_large : (1 : ℝ) ≤ Y)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hu_nonneg : 0 ≤ u)
    (hv_nonneg : 0 ≤ v)
    (hoblique_uv :
      (1 / 2 : ℝ) ≤
        rC * ((1 / 2 : ℝ) - X + u) + sC * (Y - 1 + v))
    (hsep :
      (1 / 2 : ℝ) + (r * rC + s * sC + |s * rC - r * sC|) / 2 ≤
        -rC * X + sC * Y)
    (hdeficit : Y * u + X * v < (1 : ℝ) - Y + X / 2) :
    False := by
  by_cases hdual : Y * sC ≤ X * rC
  · have hbound :
        rC * ((1 : ℝ) - Y + X / 2) ≤
          Y * ((1 / 2 : ℝ) - rC * ((1 / 2 : ℝ) - X) - sC * (Y - 1)) := by
      exact
        large_vertical_nonaxis_ne_frame_sat_second_lp_core_dual_left_bound
          X Y rC sC hX_nonneg hnarrow hY_large hrC0 hunitC hdual
    exact
      large_vertical_nonaxis_ne_frame_sat_second_lp_core_dual_left_lp_contradiction
        X Y rC sC u v hX_nonneg hY_nonneg hY_large hrC0 hsC0 hunitC
        hu_nonneg hv_nonneg hoblique_uv hdeficit hdual hbound
  · have hdual_gt : X * rC < Y * sC := lt_of_not_ge hdual
    have hbound :
        sC * ((1 : ℝ) - Y + X / 2) ≤
          X * ((1 / 2 : ℝ) - rC * ((1 / 2 : ℝ) - X) - sC * (Y - 1)) := by
      exact
        large_vertical_nonaxis_ne_frame_sat_first_lp_core_dual_right_bound
          X Y r s rC sC hX_nonneg hY_nonneg hnarrow hsupport hY_large
          hr0 hs0 hunit hrC0 hsC0 hunitC hsep hdual_gt
    exact
      large_vertical_nonaxis_ne_frame_sat_second_lp_core_dual_right_lp_contradiction
        X Y rC sC u v hX_nonneg hY_nonneg hrC0 hsC0 hu_nonneg hoblique_uv
        hdeficit hdual_gt hbound

/-- Signed first separating-axis scalar residual for the northeast
support-frame branch. -/
theorem large_vertical_nonaxis_ne_frame_oblique_clearance_sat_first_signed_contradiction
    (β η γ ζ X Y r s rC sC : ℝ)
    (hX_def : X = β - γ)
    (hY_def : Y = ζ - η)
    (hβ : 1 ≤ β)
    (hη_lower : -(1 / 2 : ℝ) ≤ η)
    (_hη_upper : η ≤ 0)
    (_hγ : (1 / 2 : ℝ) ≤ γ)
    (_hζ : (1 / 2 : ℝ) ≤ ζ)
    (_hcorner :
      (1 / 2 : ℝ) ^ 2 ≤ (γ - (1 / 2 : ℝ)) ^ 2 + (ζ - (1 / 2 : ℝ)) ^ 2)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (_hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hDlt_beta : β * Y + η * X < 1)
    (_hDlt_corner : ζ * X + γ * Y < 1)
    (hnarrow : X + Y / 2 < 1)
    (_hY_gt : (4 / 5 : ℝ) < Y)
    (_hX_lt : X < (3 / 5 : ℝ))
    (_hendpoint : 1 ≤ X / 2 + Y)
    (hr0 : 0 ≤ r)
    (_hr_pos : 0 < r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hsupport : (1 : ℝ) ≤ -r * X + s * Y)
    (hY_large : (1 : ℝ) ≤ Y)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hobliqueC :
      (1 / 2 : ℝ) ≤ rC * (γ - (1 / 2 : ℝ)) + sC * (ζ - (1 / 2 : ℝ)))
    (hsep :
      (1 / 2 : ℝ) + (r * rC + s * sC + |s * rC - r * sC|) / 2 ≤
        -rC * X + sC * Y) :
    False := by
  let u : ℝ := γ - (1 / 2 : ℝ) - ((1 / 2 : ℝ) - X)
  let v : ℝ := ζ - (1 / 2 : ℝ) - (Y - 1)
  have hu_nonneg : 0 ≤ u := by
    dsimp [u]
    rw [hX_def]
    linarith
  have hv_nonneg : 0 ≤ v := by
    dsimp [v]
    rw [hY_def]
    linarith
  have hoblique_uv :
      (1 / 2 : ℝ) ≤
        rC * ((1 / 2 : ℝ) - X + u) + sC * (Y - 1 + v) := by
    have heq :
        rC * ((1 / 2 : ℝ) - X + u) + sC * (Y - 1 + v) =
          rC * (γ - (1 / 2 : ℝ)) + sC * (ζ - (1 / 2 : ℝ)) := by
      dsimp [u, v]
      ring
    rwa [heq]
  have hD_eq :
      β * Y + η * X = Y - X / 2 + (Y * u + X * v) := by
    dsimp [u, v]
    rw [hX_def, hY_def]
    ring
  have hdeficit : Y * u + X * v < (1 : ℝ) - Y + X / 2 := by
    nlinarith
  exact
    large_vertical_nonaxis_ne_frame_sat_first_lp_core_contradiction
      X Y r s rC sC u v hX_nonneg hY_nonneg hnarrow hsupport hY_large
      hr0 hs0 hunit hrC0 hsC0 hunitC hu_nonneg hv_nonneg hoblique_uv hsep
      hdeficit

/-- First separating-axis scalar residual for the northeast support-frame
branch.  This is the `S_C` primary-frame axis
`|-rC * X + sC * Y|`. -/
theorem large_vertical_nonaxis_ne_frame_oblique_clearance_sat_first_contradiction
    (β η γ ζ X Y r s rC sC : ℝ)
    (hX_def : X = β - γ)
    (hY_def : Y = ζ - η)
    (hβ : 1 ≤ β)
    (hη_lower : -(1 / 2 : ℝ) ≤ η)
    (hη_upper : η ≤ 0)
    (hγ : (1 / 2 : ℝ) ≤ γ)
    (hζ : (1 / 2 : ℝ) ≤ ζ)
    (hcorner :
      (1 / 2 : ℝ) ^ 2 ≤ (γ - (1 / 2 : ℝ)) ^ 2 + (ζ - (1 / 2 : ℝ)) ^ 2)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hDlt_beta : β * Y + η * X < 1)
    (hDlt_corner : ζ * X + γ * Y < 1)
    (hnarrow : X + Y / 2 < 1)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (hX_lt : X < (3 / 5 : ℝ))
    (hendpoint : 1 ≤ X / 2 + Y)
    (hr0 : 0 ≤ r)
    (hr_pos : 0 < r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hsupport : (1 : ℝ) ≤ -r * X + s * Y)
    (hY_large : (1 : ℝ) ≤ Y)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hobliqueC :
      (1 / 2 : ℝ) ≤ rC * (γ - (1 / 2 : ℝ)) + sC * (ζ - (1 / 2 : ℝ)))
    (hsep :
      (1 / 2 : ℝ) + (r * rC + s * sC + |s * rC - r * sC|) / 2 ≤
        |-rC * X + sC * Y|) :
    False := by
  by_cases haxis_nonneg : 0 ≤ -rC * X + sC * Y
  · have hsep_signed :
        (1 / 2 : ℝ) + (r * rC + s * sC + |s * rC - r * sC|) / 2 ≤
          -rC * X + sC * Y := by
      have hsep_abs := hsep
      rw [abs_of_nonneg haxis_nonneg] at hsep_abs
      nlinarith
    exact
      large_vertical_nonaxis_ne_frame_oblique_clearance_sat_first_signed_contradiction
        β η γ ζ X Y r s rC sC hX_def hY_def hβ hη_lower hη_upper hγ hζ
        hcorner hX_nonneg hY_nonneg hunit_dist hDlt_beta hDlt_corner hnarrow
        hY_gt hX_lt hendpoint hr0 hr_pos hs0 hunit hsupport hY_large hrC0
        hsC0 hunitC hobliqueC hsep_signed
  · have haxis_neg : -rC * X + sC * Y < 0 := lt_of_not_ge haxis_nonneg
    have hthreshold :
        (1 : ℝ) ≤
          (1 / 2 : ℝ) +
            (r * rC + s * sC + |s * rC - r * sC|) / 2 :=
      ne_frame_sat_threshold_ge_one r s rC sC hr0 hs0 hunit hrC0 hsC0 hunitC
    have hsep_neg :
      (1 / 2 : ℝ) + (r * rC + s * sC + |s * rC - r * sC|) / 2 ≤
          rC * X - sC * Y := by
      have hrewrite :
          |-rC * X + sC * Y| = rC * X - sC * Y := by
        rw [abs_of_neg haxis_neg]
        ring
      have hsep_abs := hsep
      rwa [hrewrite] at hsep_abs
    have hrC_le_one : rC ≤ 1 := by
      nlinarith [hunitC, hrC0, sq_nonneg sC, sq_nonneg (rC - 1)]
    have hX_half : X < (1 / 2 : ℝ) := by
      linarith
    have haxis_lt_half : rC * X - sC * Y < (1 / 2 : ℝ) := by
      have hrCX_le_X : rC * X ≤ X := by
        exact mul_le_of_le_one_left hX_nonneg hrC_le_one
      have hneg_nonpos : -sC * Y ≤ 0 := by
        have hprod_nonneg : 0 ≤ sC * Y := mul_nonneg hsC0 hY_nonneg
        linarith
      linarith
    linarith

/-- LP core branch where the dual weight comparison allows the `Y/rC` side
of the certificate. -/
private theorem large_vertical_nonaxis_ne_frame_sat_second_lp_core_dual_left_contradiction
    (X Y r s rC sC u v : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hnarrow : X + Y / 2 < 1)
    (_hsupport : (1 : ℝ) ≤ -r * X + s * Y)
    (hY_large : (1 : ℝ) ≤ Y)
    (_hr0 : 0 ≤ r)
    (_hs0 : 0 ≤ s)
    (_hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hu_nonneg : 0 ≤ u)
    (hv_nonneg : 0 ≤ v)
    (hoblique_uv :
      (1 / 2 : ℝ) ≤
        rC * ((1 / 2 : ℝ) - X + u) + sC * (Y - 1 + v))
    (_hsep :
      (1 / 2 : ℝ) + (r * rC + s * sC + |s * rC - r * sC|) / 2 ≤
        sC * X + rC * Y)
    (hdeficit : Y * u + X * v < (1 : ℝ) - Y + X / 2)
    (hdual : Y * sC ≤ X * rC) :
    False := by
  have hbound :
      rC * ((1 : ℝ) - Y + X / 2) ≤
        Y * ((1 / 2 : ℝ) - rC * ((1 / 2 : ℝ) - X) - sC * (Y - 1)) := by
    exact
      large_vertical_nonaxis_ne_frame_sat_second_lp_core_dual_left_bound
        X Y rC sC hX_nonneg hnarrow hY_large hrC0 hunitC hdual
  exact
    large_vertical_nonaxis_ne_frame_sat_second_lp_core_dual_left_lp_contradiction
      X Y rC sC u v hX_nonneg hY_nonneg hY_large hrC0 hsC0 hunitC
      hu_nonneg hv_nonneg hoblique_uv hdeficit hdual hbound

/-- LP core branch where the dual weight comparison allows the `X/sC` side
of the certificate. -/
private theorem large_vertical_nonaxis_ne_frame_sat_second_lp_core_dual_right_contradiction
    (X Y r s rC sC u v : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hnarrow : X + Y / 2 < 1)
    (hsupport : (1 : ℝ) ≤ -r * X + s * Y)
    (hY_large : (1 : ℝ) ≤ Y)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hu_nonneg : 0 ≤ u)
    (hv_nonneg : 0 ≤ v)
    (hoblique_uv :
      (1 / 2 : ℝ) ≤
        rC * ((1 / 2 : ℝ) - X + u) + sC * (Y - 1 + v))
    (hsep :
      (1 / 2 : ℝ) + (r * rC + s * sC + |s * rC - r * sC|) / 2 ≤
        sC * X + rC * Y)
    (hdeficit : Y * u + X * v < (1 : ℝ) - Y + X / 2)
    (hdual_gt : X * rC < Y * sC) :
    False := by
  have hD_pos : 0 < (1 : ℝ) - Y + X / 2 := by
    have hres_nonneg : 0 ≤ Y * u + X * v :=
      add_nonneg (mul_nonneg hY_nonneg hu_nonneg) (mul_nonneg hX_nonneg hv_nonneg)
    linarith
  have hbound :
      sC * ((1 : ℝ) - Y + X / 2) ≤
        X * ((1 / 2 : ℝ) - rC * ((1 / 2 : ℝ) - X) - sC * (Y - 1)) := by
    exact
      large_vertical_nonaxis_ne_frame_sat_second_lp_core_dual_right_bound
        X Y r s rC sC hX_nonneg hY_nonneg hnarrow hsupport hY_large
        hr0 hs0 hunit hrC0 hsC0 hunitC hD_pos hsep hdual_gt
  exact
    large_vertical_nonaxis_ne_frame_sat_second_lp_core_dual_right_lp_contradiction
      X Y rC sC u v hX_nonneg hY_nonneg hrC0 hsC0 hu_nonneg
      hoblique_uv hdeficit hdual_gt hbound

/-- LP-style core isolated from the signed second SAT residual.

Here `u` and `v` are the residual corner offsets after the forced lower bounds
`γ - 1/2 ≥ 1/2 - X` and `ζ - 1/2 ≥ Y - 1`.  The conclusion says that the
`S_C` oblique clearance and the second separating axis cover the determinant
deficit `1 - Y + X / 2`. -/
private theorem large_vertical_nonaxis_ne_frame_sat_second_lp_core_contradiction
    (X Y r s rC sC u v : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hnarrow : X + Y / 2 < 1)
    (hsupport : (1 : ℝ) ≤ -r * X + s * Y)
    (hY_large : (1 : ℝ) ≤ Y)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hu_nonneg : 0 ≤ u)
    (hv_nonneg : 0 ≤ v)
    (hoblique_uv :
      (1 / 2 : ℝ) ≤
        rC * ((1 / 2 : ℝ) - X + u) + sC * (Y - 1 + v))
    (hsep :
      (1 / 2 : ℝ) + (r * rC + s * sC + |s * rC - r * sC|) / 2 ≤
        sC * X + rC * Y)
    (hdeficit : Y * u + X * v < (1 : ℝ) - Y + X / 2) :
    False := by
  by_cases hdual : Y * sC ≤ X * rC
  · exact
      large_vertical_nonaxis_ne_frame_sat_second_lp_core_dual_left_contradiction
        X Y r s rC sC u v hX_nonneg hY_nonneg hnarrow hsupport hY_large
        hr0 hs0 hunit hrC0 hsC0 hunitC hu_nonneg hv_nonneg hoblique_uv
        hsep hdeficit hdual
  · have hdual_gt : X * rC < Y * sC := lt_of_not_ge hdual
    exact
      large_vertical_nonaxis_ne_frame_sat_second_lp_core_dual_right_contradiction
        X Y r s rC sC u v hX_nonneg hY_nonneg hnarrow hsupport hY_large
        hr0 hs0 hunit hrC0 hsC0 hunitC hu_nonneg hv_nonneg hoblique_uv
        hsep hdeficit hdual_gt

/-- Signed second separating-axis scalar residual for the northeast
support-frame branch.  The axis `sC * X + rC * Y` is nonnegative from the
first-quadrant signs. -/
theorem large_vertical_nonaxis_ne_frame_oblique_clearance_sat_second_signed_contradiction
    (β η γ ζ X Y r s rC sC : ℝ)
    (hX_def : X = β - γ)
    (hY_def : Y = ζ - η)
    (hβ : 1 ≤ β)
    (hη_lower : -(1 / 2 : ℝ) ≤ η)
    (_hη_upper : η ≤ 0)
    (_hγ : (1 / 2 : ℝ) ≤ γ)
    (_hζ : (1 / 2 : ℝ) ≤ ζ)
    (_hcorner :
      (1 / 2 : ℝ) ^ 2 ≤ (γ - (1 / 2 : ℝ)) ^ 2 + (ζ - (1 / 2 : ℝ)) ^ 2)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (_hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hDlt_beta : β * Y + η * X < 1)
    (_hDlt_corner : ζ * X + γ * Y < 1)
    (hnarrow : X + Y / 2 < 1)
    (_hY_gt : (4 / 5 : ℝ) < Y)
    (_hX_lt : X < (3 / 5 : ℝ))
    (_hendpoint : 1 ≤ X / 2 + Y)
    (hr0 : 0 ≤ r)
    (_hr_pos : 0 < r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hsupport : (1 : ℝ) ≤ -r * X + s * Y)
    (hY_large : (1 : ℝ) ≤ Y)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hobliqueC :
      (1 / 2 : ℝ) ≤ rC * (γ - (1 / 2 : ℝ)) + sC * (ζ - (1 / 2 : ℝ)))
    (hsep :
      (1 / 2 : ℝ) + (r * rC + s * sC + |s * rC - r * sC|) / 2 ≤
        sC * X + rC * Y) :
    False := by
  let u : ℝ := γ - (1 / 2 : ℝ) - ((1 / 2 : ℝ) - X)
  let v : ℝ := ζ - (1 / 2 : ℝ) - (Y - 1)
  have hu_nonneg : 0 ≤ u := by
    dsimp [u]
    rw [hX_def]
    linarith
  have hv_nonneg : 0 ≤ v := by
    dsimp [v]
    rw [hY_def]
    linarith
  have hoblique_uv :
      (1 / 2 : ℝ) ≤
        rC * ((1 / 2 : ℝ) - X + u) + sC * (Y - 1 + v) := by
    have heq :
        rC * ((1 / 2 : ℝ) - X + u) + sC * (Y - 1 + v) =
          rC * (γ - (1 / 2 : ℝ)) + sC * (ζ - (1 / 2 : ℝ)) := by
      dsimp [u, v]
      ring
    rwa [heq]
  have hD_eq :
      β * Y + η * X = Y - X / 2 + (Y * u + X * v) := by
    dsimp [u, v]
    rw [hX_def, hY_def]
    ring
  have hdeficit : Y * u + X * v < (1 : ℝ) - Y + X / 2 := by
    nlinarith
  exact large_vertical_nonaxis_ne_frame_sat_second_lp_core_contradiction
    X Y r s rC sC u v hX_nonneg hY_nonneg hnarrow hsupport hY_large
    hr0 hs0 hunit hrC0 hsC0 hunitC hu_nonneg hv_nonneg hoblique_uv hsep
    hdeficit

/-- Second separating-axis scalar residual for the northeast support-frame
branch.  This is the `S_C` perpendicular-frame axis
`|sC * X + rC * Y|`. -/
theorem large_vertical_nonaxis_ne_frame_oblique_clearance_sat_second_contradiction
    (β η γ ζ X Y r s rC sC : ℝ)
    (hX_def : X = β - γ)
    (hY_def : Y = ζ - η)
    (hβ : 1 ≤ β)
    (hη_lower : -(1 / 2 : ℝ) ≤ η)
    (hη_upper : η ≤ 0)
    (hγ : (1 / 2 : ℝ) ≤ γ)
    (hζ : (1 / 2 : ℝ) ≤ ζ)
    (hcorner :
      (1 / 2 : ℝ) ^ 2 ≤ (γ - (1 / 2 : ℝ)) ^ 2 + (ζ - (1 / 2 : ℝ)) ^ 2)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hDlt_beta : β * Y + η * X < 1)
    (hDlt_corner : ζ * X + γ * Y < 1)
    (hnarrow : X + Y / 2 < 1)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (hX_lt : X < (3 / 5 : ℝ))
    (hendpoint : 1 ≤ X / 2 + Y)
    (hr0 : 0 ≤ r)
    (hr_pos : 0 < r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hsupport : (1 : ℝ) ≤ -r * X + s * Y)
    (hY_large : (1 : ℝ) ≤ Y)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hobliqueC :
      (1 / 2 : ℝ) ≤ rC * (γ - (1 / 2 : ℝ)) + sC * (ζ - (1 / 2 : ℝ)))
    (hsep :
      (1 / 2 : ℝ) + (r * rC + s * sC + |s * rC - r * sC|) / 2 ≤
        |sC * X + rC * Y|) :
    False := by
  have haxis_nonneg : 0 ≤ sC * X + rC * Y :=
    add_nonneg (mul_nonneg hsC0 hX_nonneg) (mul_nonneg hrC0 hY_nonneg)
  have hsep_signed :
      (1 / 2 : ℝ) + (r * rC + s * sC + |s * rC - r * sC|) / 2 ≤
        sC * X + rC * Y := by
    simpa [abs_of_nonneg haxis_nonneg] using hsep
  exact large_vertical_nonaxis_ne_frame_oblique_clearance_sat_second_signed_contradiction
    β η γ ζ X Y r s rC sC hX_def hY_def hβ hη_lower hη_upper hγ hζ
    hcorner hX_nonneg hY_nonneg hunit_dist hDlt_beta hDlt_corner hnarrow
    hY_gt hX_lt hendpoint hr0 hr_pos hs0 hunit hsupport hY_large hrC0
    hsC0 hunitC hobliqueC hsep_signed

/-- LP-style core isolated from the signed third SAT residual.

The third separating axis is the same `S_B` support axis
`-r * X + s * Y`.  After introducing the residual corner offsets, the only
missing mathematical content is the pair of dual scalar bounds above; the LP
monotonicity step is the same as in the second signed branch. -/
private theorem large_vertical_nonaxis_ne_frame_sat_third_lp_core_contradiction
    (X Y r s rC sC u v : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hnarrow : X + Y / 2 < 1)
    (_hsupport : (1 : ℝ) ≤ -r * X + s * Y)
    (hY_large : (1 : ℝ) ≤ Y)
    (hendpoint : (1 : ℝ) ≤ X / 2 + Y)
    (hr0 : 0 ≤ r)
    (hr_pos : 0 < r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hu_nonneg : 0 ≤ u)
    (hv_nonneg : 0 ≤ v)
    (hoblique_uv :
      (1 / 2 : ℝ) ≤
        rC * ((1 / 2 : ℝ) - X + u) + sC * (Y - 1 + v))
    (hsep :
      (1 / 2 : ℝ) + (r * rC + s * sC + |s * rC - r * sC|) / 2 ≤
        -r * X + s * Y)
    (hdeficit : Y * u + X * v < (1 : ℝ) - Y + X / 2) :
    False := by
  by_cases hdual : Y * sC ≤ X * rC
  · have hbound :
        rC * ((1 : ℝ) - Y + X / 2) ≤
          Y * ((1 / 2 : ℝ) - rC * ((1 / 2 : ℝ) - X) - sC * (Y - 1)) := by
      exact
        large_vertical_nonaxis_ne_frame_sat_third_lp_core_dual_left_bound
          X Y r s rC sC hX_nonneg hY_nonneg hnarrow hY_large hendpoint
          hr0 hr_pos hs0 hunit hrC0 hsC0 hunitC hsep hdual
    exact
      large_vertical_nonaxis_ne_frame_sat_second_lp_core_dual_left_lp_contradiction
        X Y rC sC u v hX_nonneg hY_nonneg hY_large hrC0 hsC0 hunitC
        hu_nonneg hv_nonneg hoblique_uv hdeficit hdual hbound
  · have hdual_gt : X * rC < Y * sC := lt_of_not_ge hdual
    have hD_pos : 0 < (1 : ℝ) - Y + X / 2 := by
      have hres_nonneg : 0 ≤ Y * u + X * v :=
        add_nonneg (mul_nonneg hY_nonneg hu_nonneg) (mul_nonneg hX_nonneg hv_nonneg)
      linarith
    have hbound :
        sC * ((1 : ℝ) - Y + X / 2) ≤
          X * ((1 / 2 : ℝ) - rC * ((1 / 2 : ℝ) - X) - sC * (Y - 1)) := by
      exact
        large_vertical_nonaxis_ne_frame_sat_third_lp_core_dual_right_bound
          X Y r s rC sC hX_nonneg hY_nonneg hnarrow hY_large hendpoint
          hr0 hr_pos hs0 hunit hrC0 hsC0 hunitC hD_pos hsep hdual_gt
    exact
      large_vertical_nonaxis_ne_frame_sat_second_lp_core_dual_right_lp_contradiction
        X Y rC sC u v hX_nonneg hY_nonneg hrC0 hsC0 hu_nonneg
        hoblique_uv hdeficit hdual_gt hbound

/-- Third separating-axis scalar residual for the northeast support-frame
branch.  This is the `S_B` support axis `|-r * X + s * Y|`. -/
theorem large_vertical_nonaxis_ne_frame_oblique_clearance_sat_third_signed_contradiction
    (β η γ ζ X Y r s rC sC : ℝ)
    (hX_def : X = β - γ)
    (hY_def : Y = ζ - η)
    (hβ : 1 ≤ β)
    (hη_lower : -(1 / 2 : ℝ) ≤ η)
    (_hη_upper : η ≤ 0)
    (_hγ : (1 / 2 : ℝ) ≤ γ)
    (_hζ : (1 / 2 : ℝ) ≤ ζ)
    (_hcorner :
      (1 / 2 : ℝ) ^ 2 ≤ (γ - (1 / 2 : ℝ)) ^ 2 + (ζ - (1 / 2 : ℝ)) ^ 2)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (_hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hDlt_beta : β * Y + η * X < 1)
    (_hDlt_corner : ζ * X + γ * Y < 1)
    (hnarrow : X + Y / 2 < 1)
    (_hY_gt : (4 / 5 : ℝ) < Y)
    (_hX_lt : X < (3 / 5 : ℝ))
    (hendpoint : 1 ≤ X / 2 + Y)
    (hr0 : 0 ≤ r)
    (hr_pos : 0 < r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hsupport : (1 : ℝ) ≤ -r * X + s * Y)
    (hY_large : (1 : ℝ) ≤ Y)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hobliqueC :
      (1 / 2 : ℝ) ≤ rC * (γ - (1 / 2 : ℝ)) + sC * (ζ - (1 / 2 : ℝ)))
    (hsep :
      (1 / 2 : ℝ) + (r * rC + s * sC + |s * rC - r * sC|) / 2 ≤
        -r * X + s * Y) :
    False := by
  let u : ℝ := γ - (1 / 2 : ℝ) - ((1 / 2 : ℝ) - X)
  let v : ℝ := ζ - (1 / 2 : ℝ) - (Y - 1)
  have hu_nonneg : 0 ≤ u := by
    dsimp [u]
    rw [hX_def]
    linarith
  have hv_nonneg : 0 ≤ v := by
    dsimp [v]
    rw [hY_def]
    linarith
  have hoblique_uv :
      (1 / 2 : ℝ) ≤
        rC * ((1 / 2 : ℝ) - X + u) + sC * (Y - 1 + v) := by
    have heq :
        rC * ((1 / 2 : ℝ) - X + u) + sC * (Y - 1 + v) =
          rC * (γ - (1 / 2 : ℝ)) + sC * (ζ - (1 / 2 : ℝ)) := by
      dsimp [u, v]
      ring
    rwa [heq]
  have hD_eq :
      β * Y + η * X = Y - X / 2 + (Y * u + X * v) := by
    dsimp [u, v]
    rw [hX_def, hY_def]
    ring
  have hdeficit : Y * u + X * v < (1 : ℝ) - Y + X / 2 := by
    nlinarith
  exact
    large_vertical_nonaxis_ne_frame_sat_third_lp_core_contradiction
      X Y r s rC sC u v hX_nonneg hY_nonneg hnarrow hsupport hY_large
      hendpoint hr0 hr_pos hs0 hunit hrC0 hsC0 hunitC hu_nonneg hv_nonneg
      hoblique_uv hsep hdeficit

/-- Third separating-axis scalar residual for the northeast support-frame
branch.  This is the `S_B` support axis `|-r * X + s * Y|`. -/
theorem large_vertical_nonaxis_ne_frame_oblique_clearance_sat_third_contradiction
    (β η γ ζ X Y r s rC sC : ℝ)
    (hX_def : X = β - γ)
    (hY_def : Y = ζ - η)
    (hβ : 1 ≤ β)
    (hη_lower : -(1 / 2 : ℝ) ≤ η)
    (hη_upper : η ≤ 0)
    (hγ : (1 / 2 : ℝ) ≤ γ)
    (hζ : (1 / 2 : ℝ) ≤ ζ)
    (hcorner :
      (1 / 2 : ℝ) ^ 2 ≤ (γ - (1 / 2 : ℝ)) ^ 2 + (ζ - (1 / 2 : ℝ)) ^ 2)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hDlt_beta : β * Y + η * X < 1)
    (hDlt_corner : ζ * X + γ * Y < 1)
    (hnarrow : X + Y / 2 < 1)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (hX_lt : X < (3 / 5 : ℝ))
    (hendpoint : 1 ≤ X / 2 + Y)
    (hr0 : 0 ≤ r)
    (hr_pos : 0 < r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hsupport : (1 : ℝ) ≤ -r * X + s * Y)
    (hY_large : (1 : ℝ) ≤ Y)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hobliqueC :
      (1 / 2 : ℝ) ≤ rC * (γ - (1 / 2 : ℝ)) + sC * (ζ - (1 / 2 : ℝ)))
    (hsep :
      (1 / 2 : ℝ) + (r * rC + s * sC + |s * rC - r * sC|) / 2 ≤
        |-r * X + s * Y|) :
    False := by
  have haxis_nonneg : 0 ≤ -r * X + s * Y := by
    linarith
  have hsep_signed :
      (1 / 2 : ℝ) + (r * rC + s * sC + |s * rC - r * sC|) / 2 ≤
        -r * X + s * Y := by
    have hsep_abs := hsep
    rw [abs_of_nonneg haxis_nonneg] at hsep_abs
    nlinarith
  exact large_vertical_nonaxis_ne_frame_oblique_clearance_sat_third_signed_contradiction
    β η γ ζ X Y r s rC sC hX_def hY_def hβ hη_lower hη_upper hγ hζ
    hcorner hX_nonneg hY_nonneg hunit_dist hDlt_beta hDlt_corner hnarrow
    hY_gt hX_lt hendpoint hr0 hr_pos hs0 hunit hsupport hY_large hrC0
    hsC0 hunitC hobliqueC hsep_signed

/-- Coordinate upper bound used in the fourth signed SAT branch. -/
private theorem large_vertical_nonaxis_ne_frame_sat_fourth_coordinate_sq_lt_two
    (X Y : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hX_half : X < (1 / 2 : ℝ))
    (hY_minus_lt : Y - X / 2 < (1 : ℝ)) :
    X ^ 2 + Y ^ 2 < (2 : ℝ) := by
  have hX_sq_lt : X ^ 2 < ((1 / 2 : ℝ) ^ 2) := by
    exact (sq_lt_sq₀ hX_nonneg (by norm_num)).mpr hX_half
  have hY_lt_five_fourths : Y < (5 / 4 : ℝ) := by
    linarith
  have hY_sq_lt : Y ^ 2 < ((5 / 4 : ℝ) ^ 2) := by
    exact (sq_lt_sq₀ hY_nonneg (by norm_num)).mpr hY_lt_five_fourths
  calc
    X ^ 2 + Y ^ 2 < (1 / 2 : ℝ) ^ 2 + (5 / 4 : ℝ) ^ 2 :=
      add_lt_add hX_sq_lt hY_sq_lt
    _ < 2 := by norm_num

/-- Fourth separating-axis scalar residual for the northeast support-frame
branch.  This is the `S_B` perpendicular-frame axis `|s * X + r * Y|`. -/
theorem large_vertical_nonaxis_ne_frame_oblique_clearance_sat_fourth_signed_contradiction
    (β η γ ζ X Y r s rC sC : ℝ)
    (_hX_def : X = β - γ)
    (_hY_def : Y = ζ - η)
    (hβ : 1 ≤ β)
    (hη_lower : -(1 / 2 : ℝ) ≤ η)
    (_hη_upper : η ≤ 0)
    (_hγ : (1 / 2 : ℝ) ≤ γ)
    (_hζ : (1 / 2 : ℝ) ≤ ζ)
    (_hcorner :
      (1 / 2 : ℝ) ^ 2 ≤ (γ - (1 / 2 : ℝ)) ^ 2 + (ζ - (1 / 2 : ℝ)) ^ 2)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (_hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hDlt_beta : β * Y + η * X < 1)
    (_hDlt_corner : ζ * X + γ * Y < 1)
    (hnarrow : X + Y / 2 < 1)
    (_hY_gt : (4 / 5 : ℝ) < Y)
    (_hX_lt : X < (3 / 5 : ℝ))
    (_hendpoint : 1 ≤ X / 2 + Y)
    (hr0 : 0 ≤ r)
    (hr_pos : 0 < r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hsupport : (1 : ℝ) ≤ -r * X + s * Y)
    (hY_large : (1 : ℝ) ≤ Y)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (_hobliqueC :
      (1 / 2 : ℝ) ≤ rC * (γ - (1 / 2 : ℝ)) + sC * (ζ - (1 / 2 : ℝ)))
    (hsep :
      (1 / 2 : ℝ) + (r * rC + s * sC + |s * rC - r * sC|) / 2 ≤
        s * X + r * Y) :
    False := by
  let p : ℝ := s * X + r * Y
  let q : ℝ := -r * X + s * Y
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
  have hH_ge_one :
      (1 : ℝ) ≤ (1 / 2 : ℝ) + (A + |K|) / 2 := by
    linarith
  have hp_ge_one : (1 : ℝ) ≤ p := by
    have hH_raw :
        (1 : ℝ) ≤
          (1 / 2 : ℝ) + (r * rC + s * sC + |s * rC - r * sC|) / 2 := by
      simpa [A, K] using hH_ge_one
    dsimp [p]
    exact le_trans hH_raw hsep
  have hq_ge_one : (1 : ℝ) ≤ q := by
    dsimp [q]
    exact hsupport
  have hpq_sq : p ^ 2 + q ^ 2 = X ^ 2 + Y ^ 2 := by
    calc
      p ^ 2 + q ^ 2 = (r ^ 2 + s ^ 2) * (X ^ 2 + Y ^ 2) := by
        dsimp [p, q]
        ring
      _ = X ^ 2 + Y ^ 2 := by
        rw [hunit]
        ring
  have htwo_le_sq : (2 : ℝ) ≤ X ^ 2 + Y ^ 2 := by
    have hp_nonneg : 0 ≤ p := le_trans zero_le_one hp_ge_one
    have hq_nonneg : 0 ≤ q := le_trans zero_le_one hq_ge_one
    have hp_sq : (1 : ℝ) ≤ p ^ 2 := by
      have hsquares : (1 : ℝ) ^ 2 ≤ p ^ 2 :=
        (sq_le_sq₀ zero_le_one hp_nonneg).mpr hp_ge_one
      simpa using hsquares
    have hq_sq : (1 : ℝ) ≤ q ^ 2 := by
      have hsquares : (1 : ℝ) ^ 2 ≤ q ^ 2 :=
        (sq_le_sq₀ zero_le_one hq_nonneg).mpr hq_ge_one
      simpa using hsquares
    calc
      (2 : ℝ) = 1 + 1 := by norm_num
      _ ≤ p ^ 2 + q ^ 2 := add_le_add hp_sq hq_sq
      _ = X ^ 2 + Y ^ 2 := hpq_sq
  have hY_minus_lt : Y - X / 2 < (1 : ℝ) := by
    have hY_le_betaY : Y ≤ β * Y := by
      simpa using mul_le_mul_of_nonneg_right hβ hY_nonneg
    have hnegX_le_etaX : -X / 2 ≤ η * X := by
      have hmul := mul_le_mul_of_nonneg_right hη_lower hX_nonneg
      linarith
    calc
      Y - X / 2 ≤ β * Y + η * X := by linarith
      _ < 1 := hDlt_beta
  have hX_half : X < (1 / 2 : ℝ) := by
    linarith [hnarrow, hY_large]
  have hsq_lt_two : X ^ 2 + Y ^ 2 < (2 : ℝ) := by
    exact large_vertical_nonaxis_ne_frame_sat_fourth_coordinate_sq_lt_two
      X Y hX_nonneg hY_nonneg hX_half hY_minus_lt
  exact (not_le_of_gt hsq_lt_two) htwo_le_sq

/-- Fourth separating-axis scalar residual for the northeast support-frame
branch.  This is the `S_B` perpendicular-frame axis `|s * X + r * Y|`. -/
theorem large_vertical_nonaxis_ne_frame_oblique_clearance_sat_fourth_contradiction
    (β η γ ζ X Y r s rC sC : ℝ)
    (hX_def : X = β - γ)
    (hY_def : Y = ζ - η)
    (hβ : 1 ≤ β)
    (hη_lower : -(1 / 2 : ℝ) ≤ η)
    (hη_upper : η ≤ 0)
    (hγ : (1 / 2 : ℝ) ≤ γ)
    (hζ : (1 / 2 : ℝ) ≤ ζ)
    (hcorner :
      (1 / 2 : ℝ) ^ 2 ≤ (γ - (1 / 2 : ℝ)) ^ 2 + (ζ - (1 / 2 : ℝ)) ^ 2)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hDlt_beta : β * Y + η * X < 1)
    (hDlt_corner : ζ * X + γ * Y < 1)
    (hnarrow : X + Y / 2 < 1)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (hX_lt : X < (3 / 5 : ℝ))
    (hendpoint : 1 ≤ X / 2 + Y)
    (hr0 : 0 ≤ r)
    (hr_pos : 0 < r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hsupport : (1 : ℝ) ≤ -r * X + s * Y)
    (hY_large : (1 : ℝ) ≤ Y)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hobliqueC :
      (1 / 2 : ℝ) ≤ rC * (γ - (1 / 2 : ℝ)) + sC * (ζ - (1 / 2 : ℝ)))
    (hsep :
      (1 / 2 : ℝ) + (r * rC + s * sC + |s * rC - r * sC|) / 2 ≤
        |s * X + r * Y|) :
    False := by
  have haxis_nonneg : 0 ≤ s * X + r * Y :=
    add_nonneg (mul_nonneg hs0 hX_nonneg) (mul_nonneg hr0 hY_nonneg)
  have hsep_signed :
      (1 / 2 : ℝ) + (r * rC + s * sC + |s * rC - r * sC|) / 2 ≤
        s * X + r * Y := by
    simpa [abs_of_nonneg haxis_nonneg] using hsep
  exact large_vertical_nonaxis_ne_frame_oblique_clearance_sat_fourth_signed_contradiction
    β η γ ζ X Y r s rC sC hX_def hY_def hβ hη_lower hη_upper hγ hζ
    hcorner hX_nonneg hY_nonneg hunit_dist hDlt_beta hDlt_corner hnarrow
    hY_gt hX_lt hendpoint hr0 hr_pos hs0 hunit hsupport hY_large hrC0
    hsC0 hunitC hobliqueC hsep_signed

theorem large_vertical_nonaxis_ne_frame_oblique_clearance_sat_scalar_contradiction
    (β η γ ζ X Y r s rC sC : ℝ)
    (hX_def : X = β - γ)
    (hY_def : Y = ζ - η)
    (hβ : 1 ≤ β)
    (hη_lower : -(1 / 2 : ℝ) ≤ η)
    (hη_upper : η ≤ 0)
    (hγ : (1 / 2 : ℝ) ≤ γ)
    (hζ : (1 / 2 : ℝ) ≤ ζ)
    (hcorner :
      (1 / 2 : ℝ) ^ 2 ≤ (γ - (1 / 2 : ℝ)) ^ 2 + (ζ - (1 / 2 : ℝ)) ^ 2)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hDlt_beta : β * Y + η * X < 1)
    (hDlt_corner : ζ * X + γ * Y < 1)
    (hnarrow : X + Y / 2 < 1)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (hX_lt : X < (3 / 5 : ℝ))
    (hendpoint : 1 ≤ X / 2 + Y)
    (hr0 : 0 ≤ r)
    (hr_pos : 0 < r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hsupport : (1 : ℝ) ≤ -r * X + s * Y)
    (hY_large : (1 : ℝ) ≤ Y)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hobliqueC :
      (1 / 2 : ℝ) ≤ rC * (γ - (1 / 2 : ℝ)) + sC * (ζ - (1 / 2 : ℝ)))
    (hsep :
      let A : ℝ := r * rC + s * sC
      let K : ℝ := s * rC - r * sC
      ((1 / 2 : ℝ) + (A + |K|) / 2 ≤ |-rC * X + sC * Y|) ∨
        ((1 / 2 : ℝ) + (A + |K|) / 2 ≤ |sC * X + rC * Y|) ∨
          ((1 / 2 : ℝ) + (A + |K|) / 2 ≤ |-r * X + s * Y|) ∨
            ((1 / 2 : ℝ) + (A + |K|) / 2 ≤ |s * X + r * Y|)) :
    False := by
  dsimp only at hsep
  rcases hsep with hsep1 | hrest
  · exact large_vertical_nonaxis_ne_frame_oblique_clearance_sat_first_contradiction
      β η γ ζ X Y r s rC sC hX_def hY_def hβ hη_lower hη_upper hγ hζ
      hcorner hX_nonneg hY_nonneg hunit_dist hDlt_beta hDlt_corner hnarrow
      hY_gt hX_lt hendpoint hr0 hr_pos hs0 hunit hsupport hY_large hrC0
      hsC0 hunitC hobliqueC hsep1
  · rcases hrest with hsep2 | hrest
    · exact large_vertical_nonaxis_ne_frame_oblique_clearance_sat_second_contradiction
        β η γ ζ X Y r s rC sC hX_def hY_def hβ hη_lower hη_upper hγ hζ
        hcorner hX_nonneg hY_nonneg hunit_dist hDlt_beta hDlt_corner hnarrow
        hY_gt hX_lt hendpoint hr0 hr_pos hs0 hunit hsupport hY_large hrC0
        hsC0 hunitC hobliqueC hsep2
    · rcases hrest with hsep3 | hsep4
      · exact large_vertical_nonaxis_ne_frame_oblique_clearance_sat_third_contradiction
          β η γ ζ X Y r s rC sC hX_def hY_def hβ hη_lower hη_upper hγ hζ
          hcorner hX_nonneg hY_nonneg hunit_dist hDlt_beta hDlt_corner hnarrow
          hY_gt hX_lt hendpoint hr0 hr_pos hs0 hunit hsupport hY_large hrC0
          hsC0 hunitC hobliqueC hsep3
      · exact large_vertical_nonaxis_ne_frame_oblique_clearance_sat_fourth_contradiction
          β η γ ζ X Y r s rC sC hX_def hY_def hβ hη_lower hη_upper hγ hζ
          hcorner hX_nonneg hY_nonneg hunit_dist hDlt_beta hDlt_corner hnarrow
          hY_gt hX_lt hendpoint hr0 hr_pos hs0 hunit hsupport hY_large hrC0
          hsC0 hunitC hobliqueC hsep4

end CenterAreaLemma
