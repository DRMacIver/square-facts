import CenterAreaLemma.Algebra.LargeVerticalNWSESecondBoundary
import CenterAreaLemma.Traps.LocalLargeVerticalNonaxisNEScalarDualRight

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

/-- Transport the northwest/southeast dual-right boundary-margin certificate
back from `Y = 1 + X / 2` to the original positive slack
`W = 1 - Y + X / 2`. -/
private theorem large_vertical_nw_se_second_dual_right_from_boundary_margin
    (X Y r s rC sC : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hnarrow : X + Y / 2 < 1)
    (hBsupport : (1 : ℝ) ≤ s * X + r * Y)
    (hY_large : (1 : ℝ) ≤ Y)
    (hr0 : 0 ≤ r)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hsC0 : 0 ≤ sC)
    (hmargin :
      sC * ((1 : ℝ) - X) * (r + X * (s + r / 2) - 1) ≤
        r * X * (((1 : ℝ) - rC) / 2 + X * (rC - sC / 2))) :
    sC * ((1 : ℝ) - Y + X / 2) ≤
      X * ((1 / 2 : ℝ) - rC * ((1 / 2 : ℝ) - X) - sC * (Y - 1)) := by
  let W : ℝ := (1 : ℝ) - Y + X / 2
  let M : ℝ := r + X * (s + r / 2) - 1
  let Q : ℝ := ((1 : ℝ) - rC) / 2 + X * (rC - sC / 2)
  have hX_lt_one : X < 1 := by linarith
  have hone_minus_X_nonneg : 0 ≤ (1 : ℝ) - X := by linarith
  have hr_pos : 0 < r := by
    by_contra hnot
    have hr_le : r ≤ 0 := le_of_not_gt hnot
    have hr_eq : r = 0 := le_antisymm hr_le hr0
    have hs_le_one : s ≤ 1 := by
      nlinarith [hunit, sq_nonneg r, sq_nonneg (s - 1)]
    have hsupport_X : (1 : ℝ) ≤ s * X := by
      nlinarith
    have hsX_le_X : s * X ≤ X := by
      simpa using mul_le_mul_of_nonneg_right hs_le_one hX_nonneg
    nlinarith
  have hsupport_boundary : r * W ≤ M := by
    have hsupport_nonneg : 0 ≤ s * X + r * Y - 1 := by
      linarith
    have hid : s * X + r * Y - 1 = M - r * W := by
      dsimp [M, W]
      ring
    rw [hid] at hsupport_nonneg
    linarith
  have hsupport_scaled :
      sC * ((1 : ℝ) - X) * (r * W) ≤ sC * ((1 : ℝ) - X) * M := by
    exact mul_le_mul_of_nonneg_left hsupport_boundary
      (mul_nonneg hsC0 hone_minus_X_nonneg)
  have hchain : sC * ((1 : ℝ) - X) * (r * W) ≤ r * X * Q := by
    exact le_trans hsupport_scaled hmargin
  have hdivide : sC * ((1 : ℝ) - X) * W ≤ X * Q := by
    have hchain' : r * (sC * ((1 : ℝ) - X) * W) ≤ r * (X * Q) := by
      have hleft :
          sC * ((1 : ℝ) - X) * (r * W) =
            r * (sC * ((1 : ℝ) - X) * W) := by
        ring
      have hright : r * X * Q = r * (X * Q) := by ring
      simpa [hleft, hright] using hchain
    exact le_of_mul_le_mul_left hchain' hr_pos
  have hresidual_nonneg :
      0 ≤
        X * ((1 / 2 : ℝ) - rC * ((1 / 2 : ℝ) - X) - sC * (Y - 1)) -
          sC * ((1 : ℝ) - Y + X / 2) := by
    have hid :
        X * ((1 / 2 : ℝ) - rC * ((1 / 2 : ℝ) - X) - sC * (Y - 1)) -
            sC * ((1 : ℝ) - Y + X / 2) =
          X * Q - sC * ((1 : ℝ) - X) * W := by
      dsimp [Q, W]
      ring
    rw [hid]
    linarith
  linarith

/-- Boundary-margin obligation for the dual-right side of the ordered
northwest/southeast second SAT residual.

This is the remaining scalar certificate after adding the vertical fixed-square
clearance of the `S_B` northwest frame.  It is deliberately stated separately:
the earlier center-only NW/SE second-branch abstraction was false without this
clearance package. -/
theorem large_vertical_nw_se_second_dual_right_boundary_margin
    (β η X Y r s rC sC : ℝ)
    (hβ : 1 ≤ β)
    (hη_lower : -(1 / 2 : ℝ) ≤ η)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hDlt_beta : β * Y + η * X < 1)
    (hnarrow : X + Y / 2 < 1)
    (hY_large : (1 : ℝ) ≤ Y)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hBsupport : (1 : ℝ) ≤ s * X + r * Y)
    (hverticalB : (1 + s + r) / 2 ≤ β)
    (hsep :
      (1 / 2 : ℝ) + (r * rC + s * sC + |s * rC - r * sC|) / 2 ≤
        sC * X + rC * Y)
    (hdual_gt : X * rC < Y * sC) :
    sC * ((1 : ℝ) - X) * (r + X * (s + r / 2) - 1) ≤
      r * X * (((1 : ℝ) - rC) / 2 + X * (rC - sC / 2)) := by
  have hY_minus_lt : Y - X / 2 < (1 : ℝ) := by
    have hY_le_betaY : Y ≤ β * Y := by
      simpa using mul_le_mul_of_nonneg_right hβ hY_nonneg
    have hnegX_le_etaX : -X / 2 ≤ η * X := by
      have hmul := mul_le_mul_of_nonneg_right hη_lower hX_nonneg
      linarith
    calc
      Y - X / 2 ≤ β * Y + η * X := by linarith
      _ < 1 := hDlt_beta
  have hW_pos : 0 < (1 : ℝ) - Y + X / 2 := by linarith
  have hY_boundary : Y ≤ (1 : ℝ) + X / 2 := by linarith
  have hX_lt_half : X < (1 / 2 : ℝ) := by linarith
  have hr_pos : 0 < r := by
    by_contra hnot
    have hr_le : r ≤ 0 := le_of_not_gt hnot
    have hr_eq : r = 0 := le_antisymm hr_le hr0
    have hs_le_one : s ≤ 1 := by
      nlinarith [hunit, sq_nonneg r, sq_nonneg (s - 1)]
    have hsX_le_X : s * X ≤ X := by
      simpa using mul_le_mul_of_nonneg_right hs_le_one hX_nonneg
    nlinarith
  have hβ_lt_boundary : β < (1 : ℝ) + X / 2 := by
    have hβ_nonneg : 0 ≤ β := by linarith
    have hβ_le_βY : β ≤ β * Y := by
      have hmul := mul_le_mul_of_nonneg_left hY_large hβ_nonneg
      simpa using hmul
    have hβY_lt_boundary : β * Y < (1 : ℝ) + X / 2 := by
      have hnegX_le_etaX : -X / 2 ≤ η * X := by
        have hmul := mul_le_mul_of_nonneg_right hη_lower hX_nonneg
        linarith
      nlinarith
    exact lt_of_le_of_lt hβ_le_βY hβY_lt_boundary
  have hvertical_margin : s + r - 1 < X := by
    nlinarith
  by_cases hK_nonneg : 0 ≤ s * rC - r * sC
  · have hsep_signed :
        (1 / 2 : ℝ) +
            (r * rC + s * sC + (s * rC - r * sC)) / 2 ≤
          sC * X + rC * Y := by
      simpa [abs_of_nonneg hK_nonneg] using hsep
    have hsep_boundary :
        (1 / 2 : ℝ) +
            (r * rC + s * sC + (s * rC - r * sC)) / 2 ≤
          sC * X + rC * ((1 : ℝ) + X / 2) := by
      have haxis_le : sC * X + rC * Y ≤ sC * X + rC * ((1 : ℝ) + X / 2) := by
        have hmul : rC * Y ≤ rC * ((1 : ℝ) + X / 2) :=
          mul_le_mul_of_nonneg_left hY_boundary hrC0
        nlinarith
      exact le_trans hsep_signed haxis_le
    exact
      large_vertical_nw_se_second_dual_right_boundary_margin_K_nonneg
        X r s rC sC hX_nonneg hX_lt_half hr0 hr_pos hs0 hunit hrC0 hsC0
        hunitC hvertical_margin hK_nonneg hsep_boundary
  · have hK_nonpos : s * rC - r * sC ≤ 0 := le_of_not_ge hK_nonneg
    have hsep_signed :
        (1 / 2 : ℝ) +
            (r * rC + s * sC - (s * rC - r * sC)) / 2 ≤
          sC * X + rC * Y := by
      have hsep_raw :
          (1 / 2 : ℝ) +
              (r * rC + s * sC + (r * sC - s * rC)) / 2 ≤
            sC * X + rC * Y := by
        simpa [abs_of_nonpos hK_nonpos] using hsep
      convert hsep_raw using 1
      ring
    exact
      large_vertical_nw_se_second_dual_right_boundary_margin_K_nonpos
        β η X Y r s rC sC hβ hη_lower hX_nonneg hY_nonneg hDlt_beta
        hnarrow hY_large hr0 hr_pos hs0 hunit hrC0 hsC0 hunitC hBsupport
        hverticalB hK_nonpos hsep_signed hdual_gt

/-- LP core for the ordered northwest/southeast second SAT residual.

The dual-left side reuses the existing northeast-frame LP inequality.  The
dual-right side is reduced to
`large_vertical_nw_se_second_dual_right_boundary_margin`, which is the
remaining scalar certificate carrying the new vertical-clearance information. -/
private theorem large_vertical_nw_se_frame_sat_second_lp_core_contradiction
    (β η X Y r s rC sC u v : ℝ)
    (hβ : 1 ≤ β)
    (hη_lower : -(1 / 2 : ℝ) ≤ η)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hDlt_beta : β * Y + η * X < 1)
    (hnarrow : X + Y / 2 < 1)
    (hBsupport : (1 : ℝ) ≤ s * X + r * Y)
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
    (hverticalB : (1 + s + r) / 2 ≤ β)
    (hsep :
      (1 / 2 : ℝ) + (r * rC + s * sC + |s * rC - r * sC|) / 2 ≤
        sC * X + rC * Y)
    (hdeficit : Y * u + X * v < (1 : ℝ) - Y + X / 2) :
    False := by
  by_cases hdual : Y * sC ≤ X * rC
  · have hbound :
        rC * ((1 : ℝ) - Y + X / 2) ≤
          Y * ((1 / 2 : ℝ) - rC * ((1 / 2 : ℝ) - X) - sC * (Y - 1)) :=
      large_vertical_nonaxis_ne_frame_sat_second_lp_core_dual_left_bound
        X Y rC sC hX_nonneg hnarrow hY_large hrC0 hunitC hdual
    exact
      large_vertical_nonaxis_ne_frame_sat_second_lp_core_dual_left_lp_contradiction
        X Y rC sC u v hX_nonneg hY_nonneg hY_large hrC0 hsC0 hunitC
        hu_nonneg hv_nonneg hoblique_uv hdeficit hdual hbound
  · have hdual_gt : X * rC < Y * sC := lt_of_not_ge hdual
    have hmargin :
        sC * ((1 : ℝ) - X) * (r + X * (s + r / 2) - 1) ≤
          r * X * (((1 : ℝ) - rC) / 2 + X * (rC - sC / 2)) :=
      large_vertical_nw_se_second_dual_right_boundary_margin
        β η X Y r s rC sC hβ hη_lower hX_nonneg hY_nonneg hDlt_beta
        hnarrow hY_large hr0 hs0 hunit hrC0 hsC0 hunitC hBsupport
        hverticalB hsep hdual_gt
    have hbound :
        sC * ((1 : ℝ) - Y + X / 2) ≤
          X * ((1 / 2 : ℝ) - rC * ((1 / 2 : ℝ) - X) - sC * (Y - 1)) :=
      large_vertical_nw_se_second_dual_right_from_boundary_margin
        X Y r s rC sC hX_nonneg hnarrow hBsupport hY_large hr0 hunit hsC0
        hmargin
    exact
      large_vertical_nonaxis_ne_frame_sat_second_lp_core_dual_right_lp_contradiction
        X Y rC sC u v hX_nonneg hY_nonneg hrC0 hsC0 hu_nonneg hoblique_uv
        hdeficit hdual_gt hbound

/-- Signed second SAT residual for the ordered northwest/southeast vertical
clearance branch. -/
theorem large_vertical_nonaxis_nw_se_frame_vertical_clearance_sat_second_signed_contradiction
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
    (_hendpoint : (1 : ℝ) ≤ X / 2 + Y)
    (hY_large : (1 : ℝ) ≤ Y)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hBsupport : (1 : ℝ) ≤ s * X + r * Y)
    (_hCsupport : (1 : ℝ) ≤ sC * X + rC * Y)
    (hobliqueC :
      (1 / 2 : ℝ) ≤ rC * (γ - (1 / 2 : ℝ)) + sC * (ζ - (1 / 2 : ℝ)))
    (hverticalB : (1 + s + r) / 2 ≤ β)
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
  exact
    large_vertical_nw_se_frame_sat_second_lp_core_contradiction
      β η X Y r s rC sC u v hβ hη_lower hX_nonneg hY_nonneg hDlt_beta
      hnarrow hBsupport hY_large hr0 hs0 hunit hrC0 hsC0 hunitC hu_nonneg
      hv_nonneg hoblique_uv hverticalB hsep hdeficit

/-- Second SAT residual for the ordered northwest/southeast vertical
clearance branch. -/
theorem large_vertical_nonaxis_nw_se_frame_vertical_clearance_sat_second_contradiction
    (β η γ ζ X Y r s rC sC : ℝ)
    (hX_def : X = β - γ)
    (hY_def : Y = ζ - η)
    (hβ : 1 ≤ β)
    (hη_lower : -(1 / 2 : ℝ) ≤ η)
    (hη_upper : η ≤ 0)
    (hγ : (1 / 2 : ℝ) ≤ γ)
    (hζ : (1 / 2 : ℝ) ≤ ζ)
    (hcorner : (1 / 2 : ℝ) ^ 2 ≤ (γ - (1 / 2 : ℝ)) ^ 2 + (ζ - (1 / 2 : ℝ)) ^ 2)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hDlt_beta : β * Y + η * X < 1)
    (hDlt_corner : ζ * X + γ * Y < 1)
    (hnarrow : X + Y / 2 < 1)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (hX_lt : X < (3 / 5 : ℝ))
    (hendpoint : (1 : ℝ) ≤ X / 2 + Y)
    (hY_large : (1 : ℝ) ≤ Y)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hBsupport : (1 : ℝ) ≤ s * X + r * Y)
    (hCsupport : (1 : ℝ) ≤ sC * X + rC * Y)
    (hobliqueC :
      (1 / 2 : ℝ) ≤ rC * (γ - (1 / 2 : ℝ)) + sC * (ζ - (1 / 2 : ℝ)))
    (hverticalB : (1 + s + r) / 2 ≤ β)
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
  exact
    large_vertical_nonaxis_nw_se_frame_vertical_clearance_sat_second_signed_contradiction
      β η γ ζ X Y r s rC sC hX_def hY_def hβ hη_lower hη_upper hγ hζ
      hcorner hX_nonneg hY_nonneg hunit_dist hDlt_beta hDlt_corner hnarrow
      hY_gt hX_lt hendpoint hY_large hr0 hs0 hunit hrC0 hsC0 hunitC
      hBsupport hCsupport hobliqueC hverticalB hsep_signed

end CenterAreaLemma
