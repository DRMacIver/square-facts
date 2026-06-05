import CenterAreaLemma.Traps.LocalPrepared
import CenterAreaLemma.Traps.LocalWrongHalf
import CenterAreaLemma.Traps.LocalFrame
import CenterAreaLemma.Traps.LocalOrderedVertical
import CenterAreaLemma.Traps.LocalLargeVerticalAxis
import CenterAreaLemma.Traps.LocalLargeVerticalNonaxisNW
import CenterAreaLemma.Traps.LocalLargeVerticalNWSEScalar
import CenterAreaLemma.Traps.LocalLargeVerticalNWSESecond
import CenterAreaLemma.Traps.LocalLargeVerticalNWNEObliqueScalar
import CenterAreaLemma.Algebra.LargeVerticalHighXSecond

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

/-- Remaining northwest/`S_C` northeast-frame support obstruction.

The `S_C` side normal facing `S_B` is the negative of the first-quadrant frame
axis `(rC,sC)`, so the transported support inequality is
`1 <= -rC*X+sC*Y`.  Fixed-square disjointness has already reduced the
first-quadrant `S_C` frame to the oblique-clearance alternative. -/
theorem actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_C_ne_oblique_support_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (aB cB rC sC : ℝ)
    (haB0 : 0 ≤ aB)
    (haB_pos : 0 < aB)
    (hcB0 : 0 ≤ cB)
    (hunitB : aB ^ 2 + cB ^ 2 = 1)
    (hcarrierB :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point cB aB)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-aB) cB)| ≤ (1 / 2 : ℝ)})
    (hfaceB : 0 ≤ inner ℝ (S_C.center - S_B.center) (point (-aB) cB))
    (hsupportB : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-aB) cB))
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hsC_pos : 0 < sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hcarrierC :
      S_C.carrier =
        {P : Point |
          |inner ℝ (P - S_C.center) (point rC sC)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_C.center) (point (-sC) rC)| ≤ (1 / 2 : ℝ)})
    (hsupportC :
      (1 : ℝ) ≤
        -rC * (xCoord S_B.center - xCoord S_C.center) +
          sC * (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center))
    (hobliqueC :
      (1 / 2 : ℝ) ≤
        rC * (xCoord S_C.center - (1 / 2 : ℝ)) +
          sC * (heightAboveXAxis S_C.center - (1 / 2 : ℝ)))
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) :
    False := by
  let β : ℝ := xCoord S_B.center
  let η : ℝ := heightAboveXAxis S_B.center
  let γ : ℝ := xCoord S_C.center
  let ζ : ℝ := heightAboveXAxis S_C.center
  let X : ℝ := β - γ
  let Y : ℝ := ζ - η
  have hdist : 1 ≤ dist S_B.center S_C.center :=
    disjoint_unit_squares_center_distance_ge_one S_B S_C hdisj.2.2
  have hfacts :=
    rightLower_neCorner_center_facts S_B.center S_C.center hdist hnonobtuse
      hpos harea hB hC
  rcases hfacts with
    ⟨hβ, hη_lower, hη_upper, hγ, hζ, hcorner,
      hX_nonneg, hY_nonneg, hunit_dist, hDlt_beta, hDlt_corner,
      hnarrow, hY_gt, hX_lt, hendpoint⟩
  have hunitB' : cB ^ 2 + aB ^ 2 = 1 := by
    nlinarith
  have hBsupport : (1 : ℝ) ≤ aB * X + cB * Y := by
    have hinner := inner_sub_left_eq_coords S_B.center S_C.center (point (-aB) cB)
    have hxdisp : xCoord S_C.center - xCoord S_B.center = -X := by
      dsimp [X, β, γ]
      ring
    have hydisp : heightAboveXAxis S_C.center - heightAboveXAxis S_B.center = Y := by
      dsimp [Y, η, ζ]
    rw [hinner, hxdisp, hydisp] at hsupportB
    simp [xCoord, heightAboveXAxis, point] at hsupportB
    nlinarith
  have hCsupport : (1 : ℝ) ≤ -rC * X + sC * Y := by
    simpa [X, Y, β, η, γ, ζ] using hsupportC
  have hY_large' : (1 : ℝ) ≤ Y := by
    simpa [Y, η, ζ] using hY_large
  have hsep :=
    ne_frame_oblique_disjoint_separating_axis_cases
      S_B S_C cB aB rC sC hcB0 haB0 hunitB' hrC0 hsC0 hunitC hcarrierB
      hcarrierC hdisj.2.2
  exact
    large_vertical_nonaxis_nw_ne_frame_oblique_clearance_sat_scalar_contradiction
      β η γ ζ X Y cB aB rC sC rfl rfl hβ hη_lower hη_upper hγ hζ hcorner
      hX_nonneg hY_nonneg hunit_dist hDlt_beta hDlt_corner hnarrow hY_gt
      hX_lt hendpoint hcB0 haB0 haB_pos hunitB' hBsupport hY_large' hrC0
      hsC0 hsC_pos hunitC hCsupport
      (by simpa [β, η, γ, ζ] using hobliqueC)
      (by simpa [X, Y, β, η, γ, ζ] using hsep)

/-- Northwest both-support branch, with the remaining `S_C` support
normal having nonpositive horizontal component and negative vertical component. -/
theorem actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_C_x_nonpos_yneg_support_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (a c : ℝ)
    (ha0 : 0 ≤ a)
    (ha_pos : 0 < a)
    (hc0 : 0 ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hcarrierB :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point c a)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-a) c)| ≤ (1 / 2 : ℝ)})
    (hfaceB : 0 ≤ inner ℝ (S_C.center - S_B.center) (point (-a) c))
    (hsupportB : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-a) c))
    (nC : Point)
    (hnC : IsSideNormalOf S_C nC)
    (hfaceC : 0 ≤ inner ℝ (S_B.center - S_C.center) nC)
    (hsupportC : (1 : ℝ) ≤ inner ℝ (S_B.center - S_C.center) nC)
    (hnC_x_nonpos : xCoord nC ≤ 0)
    (hnC_y_neg : heightAboveXAxis nC < 0)
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) :
    False := by
  let β : ℝ := xCoord S_B.center
  let η : ℝ := heightAboveXAxis S_B.center
  let γ : ℝ := xCoord S_C.center
  let ζ : ℝ := heightAboveXAxis S_C.center
  let X : ℝ := β - γ
  let Y : ℝ := ζ - η
  have hnC_neg : IsSideNormalOf S_C (-nC) :=
    isSideNormalOf_neg S_C nC hnC
  have hnC_neg_norm : ‖-nC‖ = (1 : ℝ) :=
    isSideNormalOf_norm_eq_one S_C (-nC) hnC_neg
  have hnx_neg_nonneg : 0 ≤ xCoord (-nC) := by
    simp [xCoord]
    exact hnC_x_nonpos
  have hny_neg_nonneg : 0 ≤ heightAboveXAxis (-nC) := by
    simp [heightAboveXAxis]
    exact le_of_lt hnC_y_neg
  rcases first_quadrant_side_normal_has_ordered_corner_frame
      S_C (-nC) hnC_neg hnx_neg_nonneg hny_neg_nonneg hnC_neg_norm with
    ⟨rC, sC, hrC0, hsC0, hunitC, hnC_neg_eq, hcarrierC⟩
  have hsC_pos : 0 < sC := by
    have hheight_neg : heightAboveXAxis (-nC) = -heightAboveXAxis nC := by
      simp [heightAboveXAxis]
    have hheight_frame : heightAboveXAxis (-nC) = sC := by
      rw [hnC_neg_eq]
      simp [heightAboveXAxis, point]
    linarith
  have hx_nC : xCoord nC = -rC := by
    have hx_neg : xCoord (-nC) = -xCoord nC := by
      simp [xCoord]
    have hx_frame : xCoord (-nC) = rC := by
      rw [hnC_neg_eq]
      simp [xCoord, point]
    linarith
  have hy_nC : heightAboveXAxis nC = -sC := by
    have hy_neg : heightAboveXAxis (-nC) = -heightAboveXAxis nC := by
      simp [heightAboveXAxis]
    have hy_frame : heightAboveXAxis (-nC) = sC := by
      rw [hnC_neg_eq]
      simp [heightAboveXAxis, point]
    linarith
  have hsupportC_coords :
      (1 : ℝ) ≤ -rC * X + sC * Y := by
    have hinner := inner_sub_left_eq_coords S_C.center S_B.center nC
    have hxdisp : xCoord S_B.center - xCoord S_C.center = X := by
      dsimp [X, β, γ]
    have hydisp :
        heightAboveXAxis S_B.center - heightAboveXAxis S_C.center = -Y := by
      dsimp [Y, η, ζ]
      ring
    rw [hinner, hxdisp, hydisp, hx_nC, hy_nC] at hsupportC
    nlinarith
  have hclear :=
    fixed_disjoint_ordered_ne_corner_frame_has_clearance
      S_A S_C hA hdisj.2.1 hC rC sC hrC0 hsC0 hunitC hcarrierC
  rcases hclear with hrightC | hrestC
  · exact rightLower_neCorner_firstQuadrant_right_clearance_contradiction
      S_B S_C hdisj.2.2 hnonobtuse hpos harea hB hC rC sC hrC0 hsC0
      hunitC hrightC
  · rcases hrestC with htopC | hobliqueC
    · exact rightLower_neCorner_firstQuadrant_top_clearance_contradiction
        S_B S_C hdisj.2.2 hnonobtuse hpos harea hB hC rC sC hrC0 hsC0
        hunitC htopC
    · exact
        actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_C_ne_oblique_support_contradiction
          S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
          a c rC sC ha0 ha_pos hc0 hunit hcarrierB hfaceB hsupportB
          hrC0 hsC0 hsC_pos hunitC hcarrierC
          (by simpa [X, Y, β, η, γ, ζ] using hsupportC_coords)
          hobliqueC hY_large

/-- Northwest ordered both-support branch, with the remaining `S_C` support
normal having nonpositive horizontal component and negative vertical component.
The order of the northwest frame is not part of the reduced obstruction. -/
theorem actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_ordered_C_x_nonpos_yneg_support_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (a c : ℝ)
    (ha0 : 0 ≤ a)
    (ha_pos : 0 < a)
    (hc0 : 0 ≤ c)
    (_hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hcarrierB :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point c a)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-a) c)| ≤ (1 / 2 : ℝ)})
    (hfaceB : 0 ≤ inner ℝ (S_C.center - S_B.center) (point (-a) c))
    (hsupportB : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-a) c))
    (nC : Point)
    (hnC : IsSideNormalOf S_C nC)
    (hfaceC : 0 ≤ inner ℝ (S_B.center - S_C.center) nC)
    (hsupportC : (1 : ℝ) ≤ inner ℝ (S_B.center - S_C.center) nC)
    (hnC_x_nonpos : xCoord nC ≤ 0)
    (hnC_y_neg : heightAboveXAxis nC < 0)
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) :
    False := by
  exact
    actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_C_x_nonpos_yneg_support_contradiction
      S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC a c ha0 ha_pos
      hc0 hunit hcarrierB hfaceB hsupportB nC hnC hfaceC hsupportC
      hnC_x_nonpos hnC_y_neg hY_large

/-- Coordinate conversion for the third raw SAT alternative in the
northwest/southeast support-frame residual. -/
theorem large_vertical_nonaxis_nw_se_frame_raw_third_sat_to_scalar
    (B C : Point) (X Y aB cB aC cC : ℝ)
    (hX : X = xCoord B - xCoord C)
    (hY : Y = heightAboveXAxis C - heightAboveXAxis B)
    (haB0 : 0 ≤ aB)
    (hcB0 : 0 ≤ cB)
    (haC0 : 0 ≤ aC)
    (hcC0 : 0 ≤ cC)
    (hsep :
      (1 / 2 : ℝ) +
            (|inner ℝ (point aC cC) (point cB aB)| +
              |inner ℝ (point (-cC) aC) (point cB aB)|) / 2 ≤
          |inner ℝ (C - B) (point cB aB)|) :
    let A : ℝ := cB * aC + aB * cC
    let K : ℝ := aB * aC - cB * cC
    (1 / 2 : ℝ) + (A + |K|) / 2 ≤ |-cB * X + aB * Y| := by
  have hdot₁ :
      |inner ℝ (point aC cC) (point cB aB)| = cB * aC + aB * cC := by
    have hdot :
        inner ℝ (point aC cC) (point cB aB) = aC * cB + cC * aB := by
      rw [inner_point_point]
    have hdot' : inner ℝ (point aC cC) (point cB aB) = cB * aC + aB * cC := by
      rw [hdot]
      ring
    rw [hdot']
    exact abs_of_nonneg
      (add_nonneg (mul_nonneg hcB0 haC0) (mul_nonneg haB0 hcC0))
  have hdot₂ :
      |inner ℝ (point (-cC) aC) (point cB aB)| = |aB * aC - cB * cC| := by
    have hdot :
        inner ℝ (point (-cC) aC) (point cB aB) = (-cC) * cB + aC * aB := by
      rw [inner_point_point]
    have hdot' :
        inner ℝ (point (-cC) aC) (point cB aB) = aB * aC - cB * cC := by
      rw [hdot]
      ring
    rw [hdot']
  have hx_axis : xCoord (point cB aB) = cB := by
    simp [xCoord, point]
  have hy_axis : heightAboveXAxis (point cB aB) = aB := by
    simp [heightAboveXAxis, point]
  have hxdisp : xCoord C - xCoord B = -X := by
    rw [hX]
    ring
  have hydisp : heightAboveXAxis C - heightAboveXAxis B = Y := by
    rw [hY]
  have haxis :
      |inner ℝ (C - B) (point cB aB)| = |-cB * X + aB * Y| := by
    have hinner := inner_sub_left_eq_coords B C (point cB aB)
    rw [hinner, hx_axis, hy_axis, hxdisp, hydisp]
    ring_nf
  have hsep' := hsep
  rw [hdot₁, hdot₂, haxis] at hsep'
  simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hsep'

/-- Coordinate conversion for the second raw SAT alternative in the
northwest/southeast support-frame residual. -/
theorem large_vertical_nonaxis_nw_se_frame_raw_second_sat_to_scalar
    (B C : Point) (X Y aB cB aC cC : ℝ)
    (hX : X = xCoord B - xCoord C)
    (hY : Y = heightAboveXAxis C - heightAboveXAxis B)
    (haB0 : 0 ≤ aB)
    (hcB0 : 0 ≤ cB)
    (haC0 : 0 ≤ aC)
    (hcC0 : 0 ≤ cC)
    (hsep :
      (|inner ℝ (point (-cC) aC) (point cB aB)| +
              |inner ℝ (point (-cC) aC) (point (-aB) cB)|) /
              2 + (1 / 2 : ℝ) ≤
            |inner ℝ (C - B) (point (-cC) aC)|) :
    let A : ℝ := cB * aC + aB * cC
    let K : ℝ := aB * aC - cB * cC
    (1 / 2 : ℝ) + (A + |K|) / 2 ≤ |cC * X + aC * Y| := by
  have hdot₁ :
      |inner ℝ (point (-cC) aC) (point cB aB)| = |aB * aC - cB * cC| := by
    have hdot :
        inner ℝ (point (-cC) aC) (point cB aB) = (-cC) * cB + aC * aB := by
      rw [inner_point_point]
    have hdot' :
        inner ℝ (point (-cC) aC) (point cB aB) = aB * aC - cB * cC := by
      rw [hdot]
      ring
    rw [hdot']
  have hdot₂ :
      |inner ℝ (point (-cC) aC) (point (-aB) cB)| = cB * aC + aB * cC := by
    have hdot :
        inner ℝ (point (-cC) aC) (point (-aB) cB) = (-cC) * (-aB) + aC * cB := by
      rw [inner_point_point]
    have hdot' :
        inner ℝ (point (-cC) aC) (point (-aB) cB) = cB * aC + aB * cC := by
      rw [hdot]
      ring
    rw [hdot']
    exact abs_of_nonneg
      (add_nonneg (mul_nonneg hcB0 haC0) (mul_nonneg haB0 hcC0))
  have hx_axis : xCoord (point (-cC) aC) = -cC := by
    simp [xCoord, point]
  have hy_axis : heightAboveXAxis (point (-cC) aC) = aC := by
    simp [heightAboveXAxis, point]
  have hxdisp : xCoord C - xCoord B = -X := by
    rw [hX]
    ring
  have hydisp : heightAboveXAxis C - heightAboveXAxis B = Y := by
    rw [hY]
  have haxis :
      |inner ℝ (C - B) (point (-cC) aC)| = |cC * X + aC * Y| := by
    have hinner := inner_sub_left_eq_coords B C (point (-cC) aC)
    rw [hinner, hx_axis, hy_axis, hxdisp, hydisp]
    ring_nf
  have hsep' := hsep
  rw [hdot₁, hdot₂, haxis] at hsep'
  simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hsep'

/-- Coordinate conversion for the fourth raw SAT alternative in the
northwest/southeast support-frame residual. -/
theorem large_vertical_nonaxis_nw_se_frame_raw_fourth_sat_to_scalar
    (B C : Point) (X Y aB cB aC cC : ℝ)
    (hX : X = xCoord B - xCoord C)
    (hY : Y = heightAboveXAxis C - heightAboveXAxis B)
    (haB0 : 0 ≤ aB)
    (hcB0 : 0 ≤ cB)
    (haC0 : 0 ≤ aC)
    (hcC0 : 0 ≤ cC)
    (hsep :
      (1 / 2 : ℝ) +
            (|inner ℝ (point aC cC) (point (-aB) cB)| +
              |inner ℝ (point (-cC) aC) (point (-aB) cB)|) / 2 ≤
          |inner ℝ (C - B) (point (-aB) cB)|) :
    let A : ℝ := cB * aC + aB * cC
    let K : ℝ := aB * aC - cB * cC
    (1 / 2 : ℝ) + (A + |K|) / 2 ≤ |aB * X + cB * Y| := by
  have hdot₁ :
      |inner ℝ (point aC cC) (point (-aB) cB)| = |aB * aC - cB * cC| := by
    have hdot :
        inner ℝ (point aC cC) (point (-aB) cB) = aC * (-aB) + cC * cB := by
      rw [inner_point_point]
    have hdot' :
        inner ℝ (point aC cC) (point (-aB) cB) = -(aB * aC - cB * cC) := by
      rw [hdot]
      ring
    rw [hdot', abs_neg]
  have hdot₂ :
      |inner ℝ (point (-cC) aC) (point (-aB) cB)| = cB * aC + aB * cC := by
    have hdot :
        inner ℝ (point (-cC) aC) (point (-aB) cB) = (-cC) * (-aB) + aC * cB := by
      rw [inner_point_point]
    have hdot' :
        inner ℝ (point (-cC) aC) (point (-aB) cB) = cB * aC + aB * cC := by
      rw [hdot]
      ring
    rw [hdot']
    exact abs_of_nonneg
      (add_nonneg (mul_nonneg hcB0 haC0) (mul_nonneg haB0 hcC0))
  have hx_axis : xCoord (point (-aB) cB) = -aB := by
    simp [xCoord, point]
  have hy_axis : heightAboveXAxis (point (-aB) cB) = cB := by
    simp [heightAboveXAxis, point]
  have hxdisp : xCoord C - xCoord B = -X := by
    rw [hX]
    ring
  have hydisp : heightAboveXAxis C - heightAboveXAxis B = Y := by
    rw [hY]
  have haxis :
      |inner ℝ (C - B) (point (-aB) cB)| = |aB * X + cB * Y| := by
    have hinner := inner_sub_left_eq_coords B C (point (-aB) cB)
    rw [hinner, hx_axis, hy_axis, hxdisp, hydisp]
    ring_nf
  have hsep' := hsep
  rw [hdot₁, hdot₂, haxis] at hsep'
  simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hsep'

/-- Coordinate conversion for the first raw SAT alternative in the
northwest/southeast support-frame residual. -/
theorem large_vertical_nonaxis_nw_se_frame_raw_first_sat_to_scalar
    (B C : Point) (X Y aB cB aC cC : ℝ)
    (hX : X = xCoord B - xCoord C)
    (hY : Y = heightAboveXAxis C - heightAboveXAxis B)
    (haB0 : 0 ≤ aB)
    (hcB0 : 0 ≤ cB)
    (haC0 : 0 ≤ aC)
    (hcC0 : 0 ≤ cC)
    (hsep :
      (|inner ℝ (point aC cC) (point cB aB)| +
            |inner ℝ (point aC cC) (point (-aB) cB)|) /
            2 + (1 / 2 : ℝ) ≤
          |inner ℝ (C - B) (point aC cC)|) :
    let A : ℝ := cB * aC + aB * cC
    let K : ℝ := aB * aC - cB * cC
    (1 / 2 : ℝ) + (A + |K|) / 2 ≤ |-aC * X + cC * Y| := by
  have hdot₁ :
      |inner ℝ (point aC cC) (point cB aB)| = cB * aC + aB * cC := by
    have hdot :
        inner ℝ (point aC cC) (point cB aB) = aC * cB + cC * aB := by
      rw [inner_point_point]
    have hdot' :
        inner ℝ (point aC cC) (point cB aB) = cB * aC + aB * cC := by
      rw [hdot]
      ring
    rw [hdot']
    exact abs_of_nonneg
      (add_nonneg (mul_nonneg hcB0 haC0) (mul_nonneg haB0 hcC0))
  have hdot₂ :
      |inner ℝ (point aC cC) (point (-aB) cB)| = |aB * aC - cB * cC| := by
    have hdot :
        inner ℝ (point aC cC) (point (-aB) cB) = aC * (-aB) + cC * cB := by
      rw [inner_point_point]
    have hdot' :
        inner ℝ (point aC cC) (point (-aB) cB) = -(aB * aC - cB * cC) := by
      rw [hdot]
      ring
    rw [hdot', abs_neg]
  have hx_axis : xCoord (point aC cC) = aC := by
    simp [xCoord, point]
  have hy_axis : heightAboveXAxis (point aC cC) = cC := by
    simp [heightAboveXAxis, point]
  have hxdisp : xCoord C - xCoord B = -X := by
    rw [hX]
    ring
  have hydisp : heightAboveXAxis C - heightAboveXAxis B = Y := by
    rw [hY]
  have haxis :
      |inner ℝ (C - B) (point aC cC)| = |-aC * X + cC * Y| := by
    have hinner := inner_sub_left_eq_coords B C (point aC cC)
    rw [hinner, hx_axis, hy_axis, hxdisp, hydisp]
    ring_nf
  have hsep' := hsep
  rw [hdot₁, hdot₂, haxis] at hsep'
  simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hsep'

/-- Oblique fixed-square clearance for a first-quadrant northwest support
frame implies the vertical clearance used by the existing vertical-clearance
branches. -/
private theorem large_vertical_nw_se_oblique_clearance_implies_vertical
    (β η r s : ℝ)
    (hβ : 1 ≤ β)
    (hη_upper : η ≤ 0)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hoblique : (1 + s + r) / 2 ≤ β * r + η * s) :
    (1 + s + r) / 2 ≤ β := by
  have hηs_nonpos : η * s ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hη_upper hs0
  have hthreshold_le_βr : (1 + s + r) / 2 ≤ β * r := by
    nlinarith
  have hr_le_one : r ≤ 1 := by
    nlinarith [sq_nonneg s, sq_nonneg (r - 1)]
  have hβ_nonneg : 0 ≤ β := by linarith
  have hβr_le_β : β * r ≤ β := by
    have hmul := mul_le_mul_of_nonneg_left hr_le_one hβ_nonneg
    nlinarith
  exact le_trans hthreshold_le_βr hβr_le_β

/-- Third raw SAT branch of the ordered northwest/southeast residual.  This is
the branch whose scalar content is the closed third orthogonal-coordinate
contradiction; it is kept as a named raw-coordinate obligation to keep the
geometric split fast and explicit. -/
theorem actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_ordered_C_se_vertical_clearance_sat_third_raw_contradiction
    (S_A S_B S_C : UnitSquare)
    (_hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (aB cB aC cC : ℝ)
    (haB0 : 0 ≤ aB)
    (_haB_pos : 0 < aB)
    (hcB0 : 0 ≤ cB)
    (_hB_ordered : aB ≤ cB)
    (hunitB : aB ^ 2 + cB ^ 2 = 1)
    (_hcarrierB :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point cB aB)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-aB) cB)| ≤ (1 / 2 : ℝ)})
    (_hfaceB : 0 ≤ inner ℝ (S_C.center - S_B.center) (point (-aB) cB))
    (hsupportB : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-aB) cB))
    (haC0 : 0 ≤ aC)
    (hcC0 : 0 ≤ cC)
    (_hcC_pos : 0 < cC)
    (hunitC : aC ^ 2 + cC ^ 2 = 1)
    (_hcarrierC_ne :
      S_C.carrier =
        {P : Point |
          |inner ℝ (P - S_C.center) (point aC cC)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_C.center) (point (-cC) aC)| ≤ (1 / 2 : ℝ)})
    (_hsupportC :
      (1 : ℝ) ≤
        cC * (xCoord S_B.center - xCoord S_C.center) +
          aC * (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center))
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center)
    (_hobliqueC :
      (1 / 2 : ℝ) ≤
        aC * (xCoord S_C.center - (1 / 2 : ℝ)) +
          cC * (heightAboveXAxis S_C.center - (1 / 2 : ℝ)))
    (_hverticalB :
      (1 + aB + cB) / 2 ≤ xCoord S_B.center)
    (hsep :
      (1 / 2 : ℝ) +
            (|inner ℝ (point aC cC) (point cB aB)| +
              |inner ℝ (point (-cC) aC) (point cB aB)|) / 2 ≤
          |inner ℝ (S_C.center - S_B.center) (point cB aB)|) :
    False := by
  let β : ℝ := xCoord S_B.center
  let η : ℝ := heightAboveXAxis S_B.center
  let γ : ℝ := xCoord S_C.center
  let ζ : ℝ := heightAboveXAxis S_C.center
  let X : ℝ := β - γ
  let Y : ℝ := ζ - η
  have hdist : 1 ≤ dist S_B.center S_C.center :=
    disjoint_unit_squares_center_distance_ge_one S_B S_C hdisj.2.2
  have hfacts :=
    rightLower_neCorner_center_facts S_B.center S_C.center hdist hnonobtuse
      hpos harea hB hC
  rcases hfacts with
    ⟨hβ, hη_lower, _hη_upper, _hγ, _hζ, _hcorner,
      hX_nonneg, hY_nonneg, _hunit_dist, hDlt_beta, _hDlt_corner,
      hnarrow, _hY_gt, _hX_lt, _hendpoint⟩
  have hBsupport : (1 : ℝ) ≤ aB * X + cB * Y := by
    have hinner := inner_sub_left_eq_coords S_B.center S_C.center (point (-aB) cB)
    have hxdisp : xCoord S_C.center - xCoord S_B.center = -X := by
      dsimp [X, β, γ]
      ring
    have hydisp :
        heightAboveXAxis S_C.center - heightAboveXAxis S_B.center = Y := by
      dsimp [Y, η, ζ]
    rw [hinner, hxdisp, hydisp] at hsupportB
    simp [point, xCoord, heightAboveXAxis] at hsupportB
    nlinarith
  have hY_large' : (1 : ℝ) ≤ Y := by
    simpa [Y, η, ζ] using hY_large
  have hunitB' : cB ^ 2 + aB ^ 2 = 1 := by
    nlinarith
  have hsep_scalar :
      let A : ℝ := cB * aC + aB * cC
      let K : ℝ := aB * aC - cB * cC
      (1 / 2 : ℝ) + (A + |K|) / 2 ≤ |-cB * X + aB * Y| :=
    large_vertical_nonaxis_nw_se_frame_raw_third_sat_to_scalar
      S_B.center S_C.center X Y aB cB aC cC rfl rfl
      haB0 hcB0 haC0 hcC0 hsep
  exact
    large_vertical_nonaxis_nw_se_frame_oblique_clearance_sat_third_contradiction
      β η X Y cB aB aC cC hβ hη_lower hX_nonneg hY_nonneg hDlt_beta
      hnarrow hY_large' hcB0 haB0 hunitB' haC0 hcC0 hunitC hBsupport
      hsep_scalar

/-- Fourth raw SAT branch of the ordered northwest/southeast residual, after
adding vertical fixed-square clearance for the `S_B` frame. -/
theorem actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_ordered_C_se_vertical_clearance_sat_fourth_raw_contradiction
    (S_A S_B S_C : UnitSquare)
    (_hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (aB cB aC cC : ℝ)
    (haB0 : 0 ≤ aB)
    (_haB_pos : 0 < aB)
    (hcB0 : 0 ≤ cB)
    (hB_ordered : aB ≤ cB)
    (hunitB : aB ^ 2 + cB ^ 2 = 1)
    (_hcarrierB :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point cB aB)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-aB) cB)| ≤ (1 / 2 : ℝ)})
    (_hfaceB : 0 ≤ inner ℝ (S_C.center - S_B.center) (point (-aB) cB))
    (hsupportB : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-aB) cB))
    (haC0 : 0 ≤ aC)
    (hcC0 : 0 ≤ cC)
    (_hcC_pos : 0 < cC)
    (hunitC : aC ^ 2 + cC ^ 2 = 1)
    (_hcarrierC_ne :
      S_C.carrier =
        {P : Point |
          |inner ℝ (P - S_C.center) (point aC cC)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_C.center) (point (-cC) aC)| ≤ (1 / 2 : ℝ)})
    (_hsupportC :
      (1 : ℝ) ≤
        cC * (xCoord S_B.center - xCoord S_C.center) +
          aC * (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center))
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center)
    (hobliqueC :
      (1 / 2 : ℝ) ≤
        aC * (xCoord S_C.center - (1 / 2 : ℝ)) +
          cC * (heightAboveXAxis S_C.center - (1 / 2 : ℝ)))
    (hverticalB :
      (1 + aB + cB) / 2 ≤ xCoord S_B.center)
    (hsep :
      (1 / 2 : ℝ) +
            (|inner ℝ (point aC cC) (point (-aB) cB)| +
              |inner ℝ (point (-cC) aC) (point (-aB) cB)|) / 2 ≤
          |inner ℝ (S_C.center - S_B.center) (point (-aB) cB)|) :
    False := by
  let β : ℝ := xCoord S_B.center
  let η : ℝ := heightAboveXAxis S_B.center
  let γ : ℝ := xCoord S_C.center
  let ζ : ℝ := heightAboveXAxis S_C.center
  let X : ℝ := β - γ
  let Y : ℝ := ζ - η
  let ξ : ℝ := γ - (1 / 2 : ℝ)
  let ν : ℝ := ζ - (1 / 2 : ℝ)
  have hdist : 1 ≤ dist S_B.center S_C.center :=
    disjoint_unit_squares_center_distance_ge_one S_B S_C hdisj.2.2
  have hfacts :=
    rightLower_neCorner_center_facts S_B.center S_C.center hdist hnonobtuse
      hpos harea hB hC
  rcases hfacts with
    ⟨_hβ, hη_lower, _hη_upper, hγ_half, hζ_half, _hcorner,
      hX_nonneg, hY_nonneg, hunit_dist, _hDlt_beta, _hDlt_corner,
      _hnarrow, _hY_gt, hX_lt, hendpoint⟩
  have hBsupport : (1 : ℝ) ≤ aB * X + cB * Y := by
    have hinner := inner_sub_left_eq_coords S_B.center S_C.center (point (-aB) cB)
    have hxdisp : xCoord S_C.center - xCoord S_B.center = -X := by
      dsimp [X, β, γ]
      ring
    have hydisp :
        heightAboveXAxis S_C.center - heightAboveXAxis S_B.center = Y := by
      dsimp [Y, η, ζ]
    rw [hinner, hxdisp, hydisp] at hsupportB
    simp [point, xCoord, heightAboveXAxis] at hsupportB
    nlinarith
  have haxis_nonneg : 0 ≤ aB * X + cB * Y := by
    linarith
  have hsep_scalar :
      let A : ℝ := cB * aC + aB * cC
      let K : ℝ := aB * aC - cB * cC
      (1 / 2 : ℝ) + (A + |K|) / 2 ≤ |aB * X + cB * Y| :=
    large_vertical_nonaxis_nw_se_frame_raw_fourth_sat_to_scalar
      S_B.center S_C.center X Y aB cB aC cC rfl rfl
      haB0 hcB0 haC0 hcC0 hsep
  dsimp at hsep_scalar
  have habs :
      |aB * aC - cB * cC| = |cB * cC - aB * aC| := by
    have hneg : aB * aC - cB * cC = -(cB * cC - aB * aC) := by
      ring
    rw [hneg, abs_neg]
  have hfull_abs :
      (1 / 2 : ℝ) + (|cB * cC - aB * aC| + (aB * cC + cB * aC)) / 2 ≤
        |aB * X + cB * Y| := by
    have hleft :
        (1 / 2 : ℝ) + (|cB * cC - aB * aC| + (aB * cC + cB * aC)) / 2 =
          (1 / 2 : ℝ) + (cB * aC + aB * cC + |aB * aC - cB * cC|) / 2 := by
      rw [habs]
      ring
    rw [hleft]
    exact hsep_scalar
  have hfull :
      (1 / 2 : ℝ) + (|cB * cC - aB * aC| + (aB * cC + cB * aC)) / 2 ≤
        aB * X + cB * Y := by
    simpa [abs_of_nonneg haxis_nonneg] using hfull_abs
  have hξ_lower : max 0 (((aB + cB) / 2) - X) ≤ ξ := by
    apply max_le
    · dsimp [ξ]
      linarith
    · dsimp [ξ, X, β, γ]
      linarith
  have hν_lower : max 0 (Y - 1) ≤ ν := by
    apply max_le
    · dsimp [ν]
      linarith
    · dsimp [ν, Y, η, ζ]
      linarith
  have hcorner_clear : (1 / 2 : ℝ) ≤ aC * ξ + cC * ν := by
    simpa [ξ, ν, γ, ζ] using hobliqueC
  have harea_scalar :
      (1 : ℝ) ≤ ((1 / 2 : ℝ) + ν) * X + ((1 / 2 : ℝ) + ξ) * Y :=
    wrongHalf_ordered_vertical_contact_area_lower X Y ξ ν aB cB aC cC
      hX_nonneg (by linarith) hY_nonneg hunit_dist hendpoint
      haB0 hB_ordered hunitB haC0 hcC0 hunitC hfull hξ_lower hν_lower
      hcorner_clear
  have hdet_eq :
      signedDoubleArea origin S_B.center S_C.center =
        ((1 / 2 : ℝ) + ν) * X + ((1 / 2 : ℝ) + ξ) * Y := by
    dsimp [β, η, γ, ζ, X, Y, ξ, ν, signedDoubleArea, origin, xCoord,
      heightAboveXAxis]
    ring
  have hdet_ge : (1 : ℝ) ≤ signedDoubleArea origin S_B.center S_C.center := by
    rw [hdet_eq]
    exact harea_scalar
  have hdet_lt :=
    signedDoubleArea_lt_one_of_pos_area_lt_half S_B.center S_C.center hpos harea
  exact not_lt_of_ge hdet_ge hdet_lt

/-- Ordered northwest/southeast both-support SAT branch when fixed-square
disjointness gives vertical clearance for the `S_B` northwest frame. -/
theorem actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_ordered_C_se_vertical_clearance_sat_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (aB cB aC cC : ℝ)
    (haB0 : 0 ≤ aB)
    (haB_pos : 0 < aB)
    (hcB0 : 0 ≤ cB)
    (hB_ordered : aB ≤ cB)
    (hunitB : aB ^ 2 + cB ^ 2 = 1)
    (hcarrierB :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point cB aB)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-aB) cB)| ≤ (1 / 2 : ℝ)})
    (hfaceB : 0 ≤ inner ℝ (S_C.center - S_B.center) (point (-aB) cB))
    (hsupportB : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-aB) cB))
    (haC0 : 0 ≤ aC)
    (hcC0 : 0 ≤ cC)
    (hcC_pos : 0 < cC)
    (hunitC : aC ^ 2 + cC ^ 2 = 1)
    (hcarrierC_ne :
      S_C.carrier =
        {P : Point |
          |inner ℝ (P - S_C.center) (point aC cC)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_C.center) (point (-cC) aC)| ≤ (1 / 2 : ℝ)})
    (hsupportC :
      (1 : ℝ) ≤
        cC * (xCoord S_B.center - xCoord S_C.center) +
          aC * (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center))
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center)
    (hobliqueC :
      (1 / 2 : ℝ) ≤
        aC * (xCoord S_C.center - (1 / 2 : ℝ)) +
          cC * (heightAboveXAxis S_C.center - (1 / 2 : ℝ)))
    (hverticalB :
      (1 + aB + cB) / 2 ≤ xCoord S_B.center)
    (hsep :
      ((|inner ℝ (point aC cC) (point cB aB)| +
            |inner ℝ (point aC cC) (point (-aB) cB)|) /
            2 + (1 / 2 : ℝ) ≤
          |inner ℝ (S_C.center - S_B.center) (point aC cC)|) ∨
        ((|inner ℝ (point (-cC) aC) (point cB aB)| +
              |inner ℝ (point (-cC) aC) (point (-aB) cB)|) /
              2 + (1 / 2 : ℝ) ≤
            |inner ℝ (S_C.center - S_B.center) (point (-cC) aC)|) ∨
          ((1 / 2 : ℝ) +
                (|inner ℝ (point aC cC) (point cB aB)| +
                  |inner ℝ (point (-cC) aC) (point cB aB)|) / 2 ≤
              |inner ℝ (S_C.center - S_B.center) (point cB aB)|) ∨
            ((1 / 2 : ℝ) +
                (|inner ℝ (point aC cC) (point (-aB) cB)| +
                  |inner ℝ (point (-cC) aC) (point (-aB) cB)|) / 2 ≤
              |inner ℝ (S_C.center - S_B.center) (point (-aB) cB)|)) :
    False := by
  let β : ℝ := xCoord S_B.center
  let η : ℝ := heightAboveXAxis S_B.center
  let γ : ℝ := xCoord S_C.center
  let ζ : ℝ := heightAboveXAxis S_C.center
  let X : ℝ := β - γ
  let Y : ℝ := ζ - η
  have hdist : 1 ≤ dist S_B.center S_C.center :=
    disjoint_unit_squares_center_distance_ge_one S_B S_C hdisj.2.2
  have hfacts :=
    rightLower_neCorner_center_facts S_B.center S_C.center hdist hnonobtuse
      hpos harea hB hC
  rcases hfacts with
    ⟨hβ, hη_lower, hη_upper, hγ, hζ, hcorner,
      hX_nonneg, hY_nonneg, hunit_dist, hDlt_beta, hDlt_corner,
      hnarrow, hY_gt, hX_lt, hendpoint⟩
  have hBsupport : (1 : ℝ) ≤ aB * X + cB * Y := by
    have hinner := inner_sub_left_eq_coords S_B.center S_C.center (point (-aB) cB)
    have hxdisp : xCoord S_C.center - xCoord S_B.center = -X := by
      dsimp [X, β, γ]
      ring
    have hydisp :
        heightAboveXAxis S_C.center - heightAboveXAxis S_B.center = Y := by
      dsimp [Y, η, ζ]
    rw [hinner, hxdisp, hydisp] at hsupportB
    simp [point, xCoord, heightAboveXAxis] at hsupportB
    nlinarith
  have hY_large' : (1 : ℝ) ≤ Y := by
    simpa [Y, η, ζ] using hY_large
  have hCsupport : (1 : ℝ) ≤ cC * X + aC * Y := by
    simpa [X, Y, β, η, γ, ζ] using hsupportC
  have hobliqueC' :
      (1 / 2 : ℝ) ≤ aC * (γ - (1 / 2 : ℝ)) + cC * (ζ - (1 / 2 : ℝ)) := by
    simpa [γ, ζ] using hobliqueC
  have hunitB' : cB ^ 2 + aB ^ 2 = 1 := by
    nlinarith
  have hA_nonneg' : 0 ≤ aB * cC + cB * aC :=
    add_nonneg (mul_nonneg haB0 hcC0) (mul_nonneg hcB0 haC0)
  have hK_abs :
      |cB * cC + -(aB * aC)| = |aB * aC + -(cB * cC)| := by
    have hneg : cB * cC + -(aB * aC) = -(aB * aC + -(cB * cC)) := by
      ring
    rw [hneg, abs_neg]
  have hverticalB' : (1 + aB + cB) / 2 ≤ β := by
    simpa [β] using hverticalB
  rcases hsep with hsep1_raw | hrest
  · exact
      large_vertical_nonaxis_nw_se_frame_oblique_clearance_sat_first_contradiction
        β η X Y cB aB aC cC hβ hη_lower hX_nonneg hY_nonneg hDlt_beta
        hnarrow hY_large' hcB0 haB0 hunitB' haC0 hcC0 hunitC hCsupport
        (by
          simpa [X, Y, β, η, γ, ζ, point, xCoord, heightAboveXAxis,
            real_inner_eq_re_inner, PiLp.inner_apply, Fin.sum_univ_two,
            abs_of_nonneg hA_nonneg', hK_abs, add_comm, add_left_comm,
            add_assoc, sub_eq_add_neg, mul_add, add_mul] using hsep1_raw)
  · rcases hrest with hsep2_raw | hrest
    · exact
        large_vertical_nonaxis_nw_se_frame_vertical_clearance_sat_second_contradiction
          β η γ ζ X Y cB aB aC cC rfl rfl hβ hη_lower hη_upper hγ hζ
          hcorner hX_nonneg hY_nonneg hunit_dist hDlt_beta hDlt_corner
          hnarrow hY_gt hX_lt hendpoint hY_large' hcB0 haB0 hunitB' haC0
          hcC0 hunitC hBsupport hCsupport hobliqueC' hverticalB'
          (by
            simpa [X, Y, β, η, γ, ζ, point, xCoord, heightAboveXAxis,
              real_inner_eq_re_inner, PiLp.inner_apply, Fin.sum_univ_two,
              abs_of_nonneg hA_nonneg', hK_abs, add_comm, add_left_comm,
              add_assoc, sub_eq_add_neg, mul_add, add_mul] using hsep2_raw)
    · rcases hrest with hsep3_raw | hsep4_raw
      · exact
          actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_ordered_C_se_vertical_clearance_sat_third_raw_contradiction
            S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
            aB cB aC cC haB0 haB_pos hcB0 hB_ordered hunitB hcarrierB
            hfaceB hsupportB haC0 hcC0 hcC_pos hunitC hcarrierC_ne hsupportC
            hY_large hobliqueC hverticalB hsep3_raw
      · exact
          actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_ordered_C_se_vertical_clearance_sat_fourth_raw_contradiction
            S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
            aB cB aC cC haB0 haB_pos hcB0 hB_ordered hunitB hcarrierB
            hfaceB hsupportB haC0 hcC0 hcC_pos hunitC hcarrierC_ne hsupportC
            hY_large hobliqueC hverticalB hsep4_raw

/-- Second SAT residual for the ordered northwest/southeast branch when
fixed-square disjointness gives oblique, rather than vertical, clearance for
the `S_B` northwest frame.  This is the same support-frame package as the
vertical-clearance second residual, except that the available fixed-square
clearance is `(1+s+r)/2 <= β*r+η*s`. -/
theorem large_vertical_nonaxis_nw_se_frame_oblique_clearance_sat_second_contradiction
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
    (hobliqueB : (1 + s + r) / 2 ≤ β * r + η * s)
    (hsep :
      (1 / 2 : ℝ) + (r * rC + s * sC + |s * rC - r * sC|) / 2 ≤
        |sC * X + rC * Y|) :
    False := by
  have hverticalB : (1 + s + r) / 2 ≤ β :=
    large_vertical_nw_se_oblique_clearance_implies_vertical
      β η r s hβ hη_upper hr0 hs0 hunit hobliqueB
  exact
    large_vertical_nonaxis_nw_se_frame_vertical_clearance_sat_second_contradiction
      β η γ ζ X Y r s rC sC hX_def hY_def hβ hη_lower hη_upper hγ hζ
      hcorner hX_nonneg hY_nonneg hunit_dist hDlt_beta hDlt_corner hnarrow
      hY_gt hX_lt hendpoint hY_large hr0 hs0 hunit hrC0 hsC0 hunitC
      hBsupport hCsupport hobliqueC hverticalB hsep

/-- Ordered northwest/southeast both-support SAT branch when fixed-square
disjointness gives oblique fixed-edge clearance for the `S_B` northwest
frame. -/
theorem actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_ordered_C_se_oblique_clearance_sat_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (aB cB aC cC : ℝ)
    (haB0 : 0 ≤ aB)
    (haB_pos : 0 < aB)
    (hcB0 : 0 ≤ cB)
    (hB_ordered : aB ≤ cB)
    (hunitB : aB ^ 2 + cB ^ 2 = 1)
    (hcarrierB :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point cB aB)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-aB) cB)| ≤ (1 / 2 : ℝ)})
    (hfaceB : 0 ≤ inner ℝ (S_C.center - S_B.center) (point (-aB) cB))
    (hsupportB : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-aB) cB))
    (haC0 : 0 ≤ aC)
    (hcC0 : 0 ≤ cC)
    (hcC_pos : 0 < cC)
    (hunitC : aC ^ 2 + cC ^ 2 = 1)
    (hcarrierC_ne :
      S_C.carrier =
        {P : Point |
          |inner ℝ (P - S_C.center) (point aC cC)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_C.center) (point (-cC) aC)| ≤ (1 / 2 : ℝ)})
    (hsupportC :
      (1 : ℝ) ≤
        cC * (xCoord S_B.center - xCoord S_C.center) +
          aC * (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center))
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center)
    (hobliqueC :
      (1 / 2 : ℝ) ≤
        aC * (xCoord S_C.center - (1 / 2 : ℝ)) +
          cC * (heightAboveXAxis S_C.center - (1 / 2 : ℝ)))
    (hobliqueB :
      (1 + aB + cB) / 2 ≤
        xCoord S_B.center * cB + heightAboveXAxis S_B.center * aB)
    (hsep :
      ((|inner ℝ (point aC cC) (point cB aB)| +
            |inner ℝ (point aC cC) (point (-aB) cB)|) /
            2 + (1 / 2 : ℝ) ≤
          |inner ℝ (S_C.center - S_B.center) (point aC cC)|) ∨
        ((|inner ℝ (point (-cC) aC) (point cB aB)| +
              |inner ℝ (point (-cC) aC) (point (-aB) cB)|) /
              2 + (1 / 2 : ℝ) ≤
            |inner ℝ (S_C.center - S_B.center) (point (-cC) aC)|) ∨
          ((1 / 2 : ℝ) +
                (|inner ℝ (point aC cC) (point cB aB)| +
                  |inner ℝ (point (-cC) aC) (point cB aB)|) / 2 ≤
              |inner ℝ (S_C.center - S_B.center) (point cB aB)|) ∨
            ((1 / 2 : ℝ) +
                  (|inner ℝ (point aC cC) (point (-aB) cB)| +
                    |inner ℝ (point (-cC) aC) (point (-aB) cB)|) / 2 ≤
                |inner ℝ (S_C.center - S_B.center) (point (-aB) cB)|)) :
    False := by
  let β : ℝ := xCoord S_B.center
  let η : ℝ := heightAboveXAxis S_B.center
  let γ : ℝ := xCoord S_C.center
  let ζ : ℝ := heightAboveXAxis S_C.center
  let X : ℝ := β - γ
  let Y : ℝ := ζ - η
  have hdist : 1 ≤ dist S_B.center S_C.center :=
    disjoint_unit_squares_center_distance_ge_one S_B S_C hdisj.2.2
  have hfacts :=
    rightLower_neCorner_center_facts S_B.center S_C.center hdist hnonobtuse
      hpos harea hB hC
  rcases hfacts with
    ⟨hβ, hη_lower, hη_upper, hγ, hζ, hcorner,
      hX_nonneg, hY_nonneg, hunit_dist, hDlt_beta, hDlt_corner,
      hnarrow, hY_gt, hX_lt, hendpoint⟩
  have hBsupport : (1 : ℝ) ≤ aB * X + cB * Y := by
    have hinner := inner_sub_left_eq_coords S_B.center S_C.center (point (-aB) cB)
    have hxdisp : xCoord S_C.center - xCoord S_B.center = -X := by
      dsimp [X, β, γ]
      ring
    have hydisp :
        heightAboveXAxis S_C.center - heightAboveXAxis S_B.center = Y := by
      dsimp [Y, η, ζ]
    rw [hinner, hxdisp, hydisp] at hsupportB
    simp [point, xCoord, heightAboveXAxis] at hsupportB
    nlinarith
  have hY_large' : (1 : ℝ) ≤ Y := by
    simpa [Y, η, ζ] using hY_large
  have hCsupport : (1 : ℝ) ≤ cC * X + aC * Y := by
    simpa [X, Y, β, η, γ, ζ] using hsupportC
  have hobliqueC' :
      (1 / 2 : ℝ) ≤ aC * (γ - (1 / 2 : ℝ)) + cC * (ζ - (1 / 2 : ℝ)) := by
    simpa [γ, ζ] using hobliqueC
  have hobliqueB' : (1 + aB + cB) / 2 ≤ β * cB + η * aB := by
    simpa [β, η] using hobliqueB
  have hunitB' : cB ^ 2 + aB ^ 2 = 1 := by
    nlinarith
  have hverticalB' : (1 + aB + cB) / 2 ≤ β :=
    large_vertical_nw_se_oblique_clearance_implies_vertical
      β η cB aB hβ hη_upper hcB0 haB0 hunitB' hobliqueB'
  have hverticalB : (1 + aB + cB) / 2 ≤ xCoord S_B.center := by
    simpa [β] using hverticalB'
  have hA_nonneg' : 0 ≤ aB * cC + cB * aC :=
    add_nonneg (mul_nonneg haB0 hcC0) (mul_nonneg hcB0 haC0)
  have hK_abs :
      |cB * cC + -(aB * aC)| = |aB * aC + -(cB * cC)| := by
    have hneg : cB * cC + -(aB * aC) = -(aB * aC + -(cB * cC)) := by
      ring
    rw [hneg, abs_neg]
  rcases hsep with hsep1_raw | hrest
  · exact
      large_vertical_nonaxis_nw_se_frame_oblique_clearance_sat_first_contradiction
        β η X Y cB aB aC cC hβ hη_lower hX_nonneg hY_nonneg hDlt_beta
        hnarrow hY_large' hcB0 haB0 hunitB' haC0 hcC0 hunitC hCsupport
        (by
          simpa [X, Y, β, η, γ, ζ, point, xCoord, heightAboveXAxis,
            real_inner_eq_re_inner, PiLp.inner_apply, Fin.sum_univ_two,
            abs_of_nonneg hA_nonneg', hK_abs, add_comm, add_left_comm,
            add_assoc, sub_eq_add_neg, mul_add, add_mul] using hsep1_raw)
  · rcases hrest with hsep2_raw | hrest
    · exact
        large_vertical_nonaxis_nw_se_frame_oblique_clearance_sat_second_contradiction
          β η γ ζ X Y cB aB aC cC rfl rfl hβ hη_lower hη_upper hγ hζ
          hcorner hX_nonneg hY_nonneg hunit_dist hDlt_beta hDlt_corner
          hnarrow hY_gt hX_lt hendpoint hY_large' hcB0 haB0 hunitB' haC0
          hcC0 hunitC hBsupport hCsupport hobliqueC' hobliqueB'
          (large_vertical_nonaxis_nw_se_frame_raw_second_sat_to_scalar
            S_B.center S_C.center X Y aB cB aC cC rfl rfl
            haB0 hcB0 haC0 hcC0 hsep2_raw)
    · rcases hrest with hsep3_raw | hsep4_raw
      · have hsep_scalar :
            let A : ℝ := cB * aC + aB * cC
            let K : ℝ := aB * aC - cB * cC
            (1 / 2 : ℝ) + (A + |K|) / 2 ≤ |-cB * X + aB * Y| :=
          large_vertical_nonaxis_nw_se_frame_raw_third_sat_to_scalar
            S_B.center S_C.center X Y aB cB aC cC rfl rfl
            haB0 hcB0 haC0 hcC0 hsep3_raw
        exact
          large_vertical_nonaxis_nw_se_frame_oblique_clearance_sat_third_contradiction
            β η X Y cB aB aC cC hβ hη_lower hX_nonneg hY_nonneg
            hDlt_beta hnarrow hY_large' hcB0 haB0 hunitB' haC0 hcC0
            hunitC hBsupport hsep_scalar
      · exact
          actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_ordered_C_se_vertical_clearance_sat_fourth_raw_contradiction
            S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
            aB cB aC cC haB0 haB_pos hcB0 hB_ordered hunitB hcarrierB
            hfaceB hsupportB haC0 hcC0 hcC_pos hunitC hcarrierC_ne hsupportC
            hY_large hobliqueC hverticalB hsep4_raw

/-- Ordered northwest/southeast both-support SAT branch after extracting the
fixed-square clearance alternatives for `S_B`. -/
theorem actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_ordered_C_se_oblique_sat_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (aB cB aC cC : ℝ)
    (haB0 : 0 ≤ aB)
    (haB_pos : 0 < aB)
    (hcB0 : 0 ≤ cB)
    (hB_ordered : aB ≤ cB)
    (hunitB : aB ^ 2 + cB ^ 2 = 1)
    (hcarrierB :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point cB aB)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-aB) cB)| ≤ (1 / 2 : ℝ)})
    (hfaceB : 0 ≤ inner ℝ (S_C.center - S_B.center) (point (-aB) cB))
    (hsupportB : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-aB) cB))
    (haC0 : 0 ≤ aC)
    (hcC0 : 0 ≤ cC)
    (hcC_pos : 0 < cC)
    (hunitC : aC ^ 2 + cC ^ 2 = 1)
    (hcarrierC_ne :
      S_C.carrier =
        {P : Point |
          |inner ℝ (P - S_C.center) (point aC cC)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_C.center) (point (-cC) aC)| ≤ (1 / 2 : ℝ)})
    (hsupportC :
      (1 : ℝ) ≤
        cC * (xCoord S_B.center - xCoord S_C.center) +
          aC * (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center))
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center)
    (hobliqueC :
      (1 / 2 : ℝ) ≤
        aC * (xCoord S_C.center - (1 / 2 : ℝ)) +
          cC * (heightAboveXAxis S_C.center - (1 / 2 : ℝ)))
    (hsep :
      ((|inner ℝ (point aC cC) (point cB aB)| +
            |inner ℝ (point aC cC) (point (-aB) cB)|) /
            2 + (1 / 2 : ℝ) ≤
          |inner ℝ (S_C.center - S_B.center) (point aC cC)|) ∨
        ((|inner ℝ (point (-cC) aC) (point cB aB)| +
              |inner ℝ (point (-cC) aC) (point (-aB) cB)|) /
              2 + (1 / 2 : ℝ) ≤
            |inner ℝ (S_C.center - S_B.center) (point (-cC) aC)|) ∨
          ((1 / 2 : ℝ) +
                (|inner ℝ (point aC cC) (point cB aB)| +
                  |inner ℝ (point (-cC) aC) (point cB aB)|) / 2 ≤
              |inner ℝ (S_C.center - S_B.center) (point cB aB)|) ∨
            ((1 / 2 : ℝ) +
                  (|inner ℝ (point aC cC) (point (-aB) cB)| +
                    |inner ℝ (point (-cC) aC) (point (-aB) cB)|) / 2 ≤
                |inner ℝ (S_C.center - S_B.center) (point (-aB) cB)|)) :
    False := by
  have hclear :=
    rightLower_side_ordered_clearance_of_disjoint
      S_A S_B hA hdisj.1 hB aB cB haB0 hB_ordered hunitB hcarrierB
  dsimp at hclear
  rcases hclear with hverticalB | hobliqueB
  · exact
      actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_ordered_C_se_vertical_clearance_sat_contradiction
        S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
        aB cB aC cC haB0 haB_pos hcB0 hB_ordered hunitB hcarrierB
        hfaceB hsupportB haC0 hcC0 hcC_pos hunitC hcarrierC_ne hsupportC
        hY_large hobliqueC hverticalB hsep
  · exact
      actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_ordered_C_se_oblique_clearance_sat_contradiction
        S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
        aB cB aC cC haB0 haB_pos hcB0 hB_ordered hunitB hcarrierB
        hfaceB hsupportB haC0 hcC0 hcC_pos hunitC hcarrierC_ne hsupportC
        hY_large hobliqueC hobliqueB hsep

/-- First raw SAT branch of the steep northwest/southeast residual.  This is
the same orthogonal-coordinate contradiction as the ordered first branch. -/
theorem actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_steep_C_se_sat_first_raw_contradiction
    (S_A S_B S_C : UnitSquare)
    (_hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (aB cB aC cC : ℝ)
    (haB0 : 0 ≤ aB)
    (_haB_pos : 0 < aB)
    (hcB0 : 0 ≤ cB)
    (_hB_steep : cB < aB)
    (hunitB : aB ^ 2 + cB ^ 2 = 1)
    (_hcarrierB :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point cB aB)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-aB) cB)| ≤ (1 / 2 : ℝ)})
    (_hfaceB : 0 ≤ inner ℝ (S_C.center - S_B.center) (point (-aB) cB))
    (_hsupportB : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-aB) cB))
    (haC0 : 0 ≤ aC)
    (hcC0 : 0 ≤ cC)
    (_hcC_pos : 0 < cC)
    (hunitC : aC ^ 2 + cC ^ 2 = 1)
    (_hcarrierC_ne :
      S_C.carrier =
        {P : Point |
          |inner ℝ (P - S_C.center) (point aC cC)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_C.center) (point (-cC) aC)| ≤ (1 / 2 : ℝ)})
    (hsupportC :
      (1 : ℝ) ≤
        cC * (xCoord S_B.center - xCoord S_C.center) +
          aC * (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center))
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center)
    (_hobliqueC :
      (1 / 2 : ℝ) ≤
        aC * (xCoord S_C.center - (1 / 2 : ℝ)) +
          cC * (heightAboveXAxis S_C.center - (1 / 2 : ℝ)))
    (hsep :
      (|inner ℝ (point aC cC) (point cB aB)| +
            |inner ℝ (point aC cC) (point (-aB) cB)|) /
            2 + (1 / 2 : ℝ) ≤
          |inner ℝ (S_C.center - S_B.center) (point aC cC)|) :
    False := by
  let β : ℝ := xCoord S_B.center
  let η : ℝ := heightAboveXAxis S_B.center
  let γ : ℝ := xCoord S_C.center
  let ζ : ℝ := heightAboveXAxis S_C.center
  let X : ℝ := β - γ
  let Y : ℝ := ζ - η
  have hdist : 1 ≤ dist S_B.center S_C.center :=
    disjoint_unit_squares_center_distance_ge_one S_B S_C hdisj.2.2
  have hfacts :=
    rightLower_neCorner_center_facts S_B.center S_C.center hdist hnonobtuse
      hpos harea hB hC
  rcases hfacts with
    ⟨hβ, hη_lower, _hη_upper, _hγ, _hζ, _hcorner,
      hX_nonneg, hY_nonneg, _hunit_dist, hDlt_beta, _hDlt_corner,
      hnarrow, _hY_gt, _hX_lt, _hendpoint⟩
  have hCsupport : (1 : ℝ) ≤ cC * X + aC * Y := by
    simpa [X, Y, β, η, γ, ζ] using hsupportC
  have hY_large' : (1 : ℝ) ≤ Y := by
    simpa [Y, η, ζ] using hY_large
  have hunitB' : cB ^ 2 + aB ^ 2 = 1 := by
    nlinarith
  have hsep_scalar :
      let A : ℝ := cB * aC + aB * cC
      let K : ℝ := aB * aC - cB * cC
      (1 / 2 : ℝ) + (A + |K|) / 2 ≤ |-aC * X + cC * Y| :=
    large_vertical_nonaxis_nw_se_frame_raw_first_sat_to_scalar
      S_B.center S_C.center X Y aB cB aC cC rfl rfl
      haB0 hcB0 haC0 hcC0 hsep
  exact
    large_vertical_nonaxis_nw_se_frame_oblique_clearance_sat_first_contradiction
      β η X Y cB aB aC cC hβ hη_lower hX_nonneg hY_nonneg hDlt_beta
      hnarrow hY_large' hcB0 haB0 hunitB' haC0 hcC0 hunitC hCsupport
      hsep_scalar

/-- High-`x` subcase of the second raw SAT branch of the steep
northwest/southeast residual.

The vertical fixed-square clearance subcase reduces to the existing ordered
NW/SE second-SAT certificate.  This theorem records the remaining high-`x`
support-frame package explicitly. -/
theorem actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_steep_C_se_sat_second_high_x_raw_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (aB cB aC cC : ℝ)
    (haB0 : 0 ≤ aB)
    (haB_pos : 0 < aB)
    (hcB0 : 0 ≤ cB)
    (hB_steep : cB < aB)
    (hunitB : aB ^ 2 + cB ^ 2 = 1)
    (hcarrierB :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point cB aB)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-aB) cB)| ≤ (1 / 2 : ℝ)})
    (hfaceB : 0 ≤ inner ℝ (S_C.center - S_B.center) (point (-aB) cB))
    (hsupportB : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-aB) cB))
    (haC0 : 0 ≤ aC)
    (hcC0 : 0 ≤ cC)
    (hcC_pos : 0 < cC)
    (hunitC : aC ^ 2 + cC ^ 2 = 1)
    (hcarrierC_ne :
      S_C.carrier =
        {P : Point |
          |inner ℝ (P - S_C.center) (point aC cC)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_C.center) (point (-cC) aC)| ≤ (1 / 2 : ℝ)})
    (hsupportC :
      (1 : ℝ) ≤
        cC * (xCoord S_B.center - xCoord S_C.center) +
          aC * (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center))
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center)
    (hobliqueC :
      (1 / 2 : ℝ) ≤
        aC * (xCoord S_C.center - (1 / 2 : ℝ)) +
          cC * (heightAboveXAxis S_C.center - (1 / 2 : ℝ)))
    (hvertical_fail : xCoord S_B.center < (1 + aB + cB) / 2)
    (hhigh : (1 + aB - cB) / 2 < xCoord S_B.center)
    (hsep :
      (|inner ℝ (point (-cC) aC) (point cB aB)| +
            |inner ℝ (point (-cC) aC) (point (-aB) cB)|) /
            2 + (1 / 2 : ℝ) ≤
          |inner ℝ (S_C.center - S_B.center) (point (-cC) aC)|) :
    False := by
  let β : ℝ := xCoord S_B.center
  let η : ℝ := heightAboveXAxis S_B.center
  let γ : ℝ := xCoord S_C.center
  let ζ : ℝ := heightAboveXAxis S_C.center
  let X : ℝ := β - γ
  let Y : ℝ := ζ - η
  let ξ : ℝ := γ - (1 / 2 : ℝ)
  let ν : ℝ := ζ - (1 / 2 : ℝ)
  have hdist : 1 ≤ dist S_B.center S_C.center :=
    disjoint_unit_squares_center_distance_ge_one S_B S_C hdisj.2.2
  have hfacts :=
    rightLower_neCorner_center_facts S_B.center S_C.center hdist hnonobtuse
      hpos harea hB hC
  rcases hfacts with
    ⟨hβ, hη_lower, hη_upper, hγ, hζ, _hcorner,
      hX_nonneg, hY_nonneg, hunit_dist, _hDlt_beta, _hDlt_corner,
      hnarrow, _hY_gt, hX_lt, hendpoint⟩
  have hBsupport : (1 : ℝ) ≤ aB * X + cB * Y := by
    have hinner := inner_sub_left_eq_coords S_B.center S_C.center (point (-aB) cB)
    have hxdisp : xCoord S_C.center - xCoord S_B.center = -X := by
      dsimp [X, β, γ]
      ring
    have hydisp :
        heightAboveXAxis S_C.center - heightAboveXAxis S_B.center = Y := by
      dsimp [Y, η, ζ]
    rw [hinner, hxdisp, hydisp] at hsupportB
    simp [point, xCoord, heightAboveXAxis] at hsupportB
    nlinarith
  have hY_large' : (1 : ℝ) ≤ Y := by
    simpa [Y, η, ζ] using hY_large
  have hξ_nonneg : 0 ≤ ξ := by
    dsimp [ξ]
    linarith
  have hξ_X_lower : (1 / 2 : ℝ) ≤ ξ + X := by
    dsimp [ξ, X, β, γ]
    linarith
  have hξ_X_high : (aB - cB) / 2 < ξ + X := by
    dsimp [ξ, X, β, γ] at hhigh ⊢
    linarith
  have hξ_X_upper : ξ + X < (aB + cB) / 2 := by
    dsimp [ξ, X, β, γ] at hvertical_fail ⊢
    linarith
  have hν_lower : max 0 (Y - 1) ≤ ν := by
    rw [max_le_iff]
    constructor
    · dsimp [ν]
      linarith
    · dsimp [ν, Y, η, ζ]
      linarith
  have hν_upper : ν ≤ Y - (1 / 2 : ℝ) := by
    dsimp [ν, Y, η, ζ]
    linarith
  have hcorner_clear : (1 / 2 : ℝ) ≤ aC * ξ + cC * ν := by
    simpa [ξ, ν, γ, ζ] using hobliqueC
  have hsep_scalar :
      let A : ℝ := cB * aC + aB * cC
      let K : ℝ := aB * aC - cB * cC
      (1 / 2 : ℝ) + (A + |K|) / 2 ≤ |cC * X + aC * Y| :=
    large_vertical_nonaxis_nw_se_frame_raw_second_sat_to_scalar
      S_B.center S_C.center X Y aB cB aC cC rfl rfl
      haB0 hcB0 haC0 hcC0 hsep
  have haxis_nonneg : 0 ≤ cC * X + aC * Y :=
    add_nonneg (mul_nonneg hcC0 hX_nonneg) (mul_nonneg haC0 hY_nonneg)
  have hsep_signed :
      (1 / 2 : ℝ) + (cB * aC + aB * cC + |aB * aC - cB * cC|) / 2 ≤
        cC * X + aC * Y := by
    simpa [abs_of_nonneg haxis_nonneg] using hsep_scalar
  have harea_lower :
      (1 : ℝ) ≤ ((1 / 2 : ℝ) + ν) * X + ((1 / 2 : ℝ) + ξ) * Y :=
    large_vertical_nonaxis_nw_steep_high_x_second_sat_area_lower
      X Y ξ ν aB cB aC cC hX_nonneg hY_nonneg hunit_dist hnarrow hendpoint
      hY_large' hX_lt hξ_nonneg hξ_X_lower hξ_X_high hξ_X_upper hν_lower
      hν_upper haB0 hcB0 hB_steep hunitB haC0 hcC0 hunitC hBsupport
      hcorner_clear hsep_signed
  have hdet_lt :
      signedDoubleArea origin S_B.center S_C.center < 1 :=
    signedDoubleArea_lt_one_of_pos_area_lt_half S_B.center S_C.center hpos harea
  have hdet_eq :
      signedDoubleArea origin S_B.center S_C.center =
        ((1 / 2 : ℝ) + ν) * X + ((1 / 2 : ℝ) + ξ) * Y := by
    dsimp [signedDoubleArea, origin, xCoord, heightAboveXAxis, X, Y, ξ, ν,
      β, η, γ, ζ]
    ring
  rw [hdet_eq] at hdet_lt
  exact not_lt_of_ge harea_lower hdet_lt

/-- Second raw SAT branch of the steep northwest/southeast residual.  The
vertical fixed-square clearance subcase is the same scalar package as the
ordered branch; only the steep high-`x` subcase remains. -/
theorem actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_steep_C_se_sat_second_raw_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (aB cB aC cC : ℝ)
    (haB0 : 0 ≤ aB)
    (haB_pos : 0 < aB)
    (hcB0 : 0 ≤ cB)
    (hB_steep : cB < aB)
    (hunitB : aB ^ 2 + cB ^ 2 = 1)
    (hcarrierB :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point cB aB)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-aB) cB)| ≤ (1 / 2 : ℝ)})
    (hfaceB : 0 ≤ inner ℝ (S_C.center - S_B.center) (point (-aB) cB))
    (hsupportB : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-aB) cB))
    (haC0 : 0 ≤ aC)
    (hcC0 : 0 ≤ cC)
    (hcC_pos : 0 < cC)
    (hunitC : aC ^ 2 + cC ^ 2 = 1)
    (hcarrierC_ne :
      S_C.carrier =
        {P : Point |
          |inner ℝ (P - S_C.center) (point aC cC)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_C.center) (point (-cC) aC)| ≤ (1 / 2 : ℝ)})
    (hsupportC :
      (1 : ℝ) ≤
        cC * (xCoord S_B.center - xCoord S_C.center) +
          aC * (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center))
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center)
    (hobliqueC :
      (1 / 2 : ℝ) ≤
        aC * (xCoord S_C.center - (1 / 2 : ℝ)) +
          cC * (heightAboveXAxis S_C.center - (1 / 2 : ℝ)))
    (hsep :
      (|inner ℝ (point (-cC) aC) (point cB aB)| +
            |inner ℝ (point (-cC) aC) (point (-aB) cB)|) /
            2 + (1 / 2 : ℝ) ≤
          |inner ℝ (S_C.center - S_B.center) (point (-cC) aC)|) :
    False := by
  let β : ℝ := xCoord S_B.center
  let η : ℝ := heightAboveXAxis S_B.center
  let γ : ℝ := xCoord S_C.center
  let ζ : ℝ := heightAboveXAxis S_C.center
  let X : ℝ := β - γ
  let Y : ℝ := ζ - η
  have hdist : 1 ≤ dist S_B.center S_C.center :=
    disjoint_unit_squares_center_distance_ge_one S_B S_C hdisj.2.2
  have hfacts :=
    rightLower_neCorner_center_facts S_B.center S_C.center hdist hnonobtuse
      hpos harea hB hC
  rcases hfacts with
    ⟨hβ, hη_lower, hη_upper, hγ, hζ, hcorner,
      hX_nonneg, hY_nonneg, hunit_dist, hDlt_beta, hDlt_corner,
      hnarrow, hY_gt, hX_lt, hendpoint⟩
  have hBsupport : (1 : ℝ) ≤ aB * X + cB * Y := by
    have hinner := inner_sub_left_eq_coords S_B.center S_C.center (point (-aB) cB)
    have hxdisp : xCoord S_C.center - xCoord S_B.center = -X := by
      dsimp [X, β, γ]
      ring
    have hydisp :
        heightAboveXAxis S_C.center - heightAboveXAxis S_B.center = Y := by
      dsimp [Y, η, ζ]
    rw [hinner, hxdisp, hydisp] at hsupportB
    simp [point, xCoord, heightAboveXAxis] at hsupportB
    nlinarith
  have hCsupport : (1 : ℝ) ≤ cC * X + aC * Y := by
    simpa [X, Y, β, η, γ, ζ] using hsupportC
  have hY_large' : (1 : ℝ) ≤ Y := by
    simpa [Y, η, ζ] using hY_large
  have hobliqueC' :
      (1 / 2 : ℝ) ≤ aC * (γ - (1 / 2 : ℝ)) + cC * (ζ - (1 / 2 : ℝ)) := by
    simpa [γ, ζ] using hobliqueC
  have hunitB' : cB ^ 2 + aB ^ 2 = 1 := by
    nlinarith
  have hsep_scalar :
      let A : ℝ := cB * aC + aB * cC
      let K : ℝ := aB * aC - cB * cC
      (1 / 2 : ℝ) + (A + |K|) / 2 ≤ |cC * X + aC * Y| :=
    large_vertical_nonaxis_nw_se_frame_raw_second_sat_to_scalar
      S_B.center S_C.center X Y aB cB aC cC rfl rfl
      haB0 hcB0 haC0 hcC0 hsep
  let h : ℝ := (1 + aB + cB) / 2
  have hclear_or_high :=
    rightLower_side_steep_clearance_or_high_x_of_disjoint
      S_A S_B hA hdisj.1 hB aB cB haB0 hcB0 hB_steep hunitB hcarrierB
  dsimp at hclear_or_high
  rcases hclear_or_high with hvertical | ⟨hhigh, hvertical_fail⟩
  · have hverticalB : (1 + aB + cB) / 2 ≤ β := by
      simpa [β] using hvertical
    exact
      large_vertical_nonaxis_nw_se_frame_vertical_clearance_sat_second_contradiction
        β η γ ζ X Y cB aB aC cC rfl rfl hβ hη_lower hη_upper hγ hζ
        hcorner hX_nonneg hY_nonneg hunit_dist hDlt_beta hDlt_corner
        hnarrow hY_gt hX_lt hendpoint hY_large' hcB0 haB0 hunitB' haC0
        hcC0 hunitC hBsupport hCsupport hobliqueC' hverticalB hsep_scalar
  · exact
      actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_steep_C_se_sat_second_high_x_raw_contradiction
        S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
        aB cB aC cC haB0 haB_pos hcB0 hB_steep hunitB hcarrierB hfaceB
        hsupportB haC0 hcC0 hcC_pos hunitC hcarrierC_ne hsupportC hY_large
        hobliqueC (by simpa [h] using hvertical_fail) hhigh hsep

/-- Third raw SAT branch of the steep northwest/southeast residual.  This is
the same orthogonal-coordinate contradiction as the ordered third branch. -/
theorem actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_steep_C_se_sat_third_raw_contradiction
    (S_A S_B S_C : UnitSquare)
    (_hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (aB cB aC cC : ℝ)
    (haB0 : 0 ≤ aB)
    (_haB_pos : 0 < aB)
    (hcB0 : 0 ≤ cB)
    (_hB_steep : cB < aB)
    (hunitB : aB ^ 2 + cB ^ 2 = 1)
    (_hcarrierB :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point cB aB)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-aB) cB)| ≤ (1 / 2 : ℝ)})
    (_hfaceB : 0 ≤ inner ℝ (S_C.center - S_B.center) (point (-aB) cB))
    (hsupportB : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-aB) cB))
    (haC0 : 0 ≤ aC)
    (hcC0 : 0 ≤ cC)
    (_hcC_pos : 0 < cC)
    (hunitC : aC ^ 2 + cC ^ 2 = 1)
    (_hcarrierC_ne :
      S_C.carrier =
        {P : Point |
          |inner ℝ (P - S_C.center) (point aC cC)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_C.center) (point (-cC) aC)| ≤ (1 / 2 : ℝ)})
    (_hsupportC :
      (1 : ℝ) ≤
        cC * (xCoord S_B.center - xCoord S_C.center) +
          aC * (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center))
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center)
    (_hobliqueC :
      (1 / 2 : ℝ) ≤
        aC * (xCoord S_C.center - (1 / 2 : ℝ)) +
          cC * (heightAboveXAxis S_C.center - (1 / 2 : ℝ)))
    (hsep :
      (1 / 2 : ℝ) +
            (|inner ℝ (point aC cC) (point cB aB)| +
              |inner ℝ (point (-cC) aC) (point cB aB)|) / 2 ≤
          |inner ℝ (S_C.center - S_B.center) (point cB aB)|) :
    False := by
  let β : ℝ := xCoord S_B.center
  let η : ℝ := heightAboveXAxis S_B.center
  let γ : ℝ := xCoord S_C.center
  let ζ : ℝ := heightAboveXAxis S_C.center
  let X : ℝ := β - γ
  let Y : ℝ := ζ - η
  have hdist : 1 ≤ dist S_B.center S_C.center :=
    disjoint_unit_squares_center_distance_ge_one S_B S_C hdisj.2.2
  have hfacts :=
    rightLower_neCorner_center_facts S_B.center S_C.center hdist hnonobtuse
      hpos harea hB hC
  rcases hfacts with
    ⟨hβ, hη_lower, _hη_upper, _hγ, _hζ, _hcorner,
      hX_nonneg, hY_nonneg, _hunit_dist, hDlt_beta, _hDlt_corner,
      hnarrow, _hY_gt, _hX_lt, _hendpoint⟩
  have hBsupport : (1 : ℝ) ≤ aB * X + cB * Y := by
    have hinner := inner_sub_left_eq_coords S_B.center S_C.center (point (-aB) cB)
    have hxdisp : xCoord S_C.center - xCoord S_B.center = -X := by
      dsimp [X, β, γ]
      ring
    have hydisp :
        heightAboveXAxis S_C.center - heightAboveXAxis S_B.center = Y := by
      dsimp [Y, η, ζ]
    rw [hinner, hxdisp, hydisp] at hsupportB
    simp [point, xCoord, heightAboveXAxis] at hsupportB
    nlinarith
  have hY_large' : (1 : ℝ) ≤ Y := by
    simpa [Y, η, ζ] using hY_large
  have hunitB' : cB ^ 2 + aB ^ 2 = 1 := by
    nlinarith
  have hsep_scalar :
      let A : ℝ := cB * aC + aB * cC
      let K : ℝ := aB * aC - cB * cC
      (1 / 2 : ℝ) + (A + |K|) / 2 ≤ |-cB * X + aB * Y| :=
    large_vertical_nonaxis_nw_se_frame_raw_third_sat_to_scalar
      S_B.center S_C.center X Y aB cB aC cC rfl rfl
      haB0 hcB0 haC0 hcC0 hsep
  exact
    large_vertical_nonaxis_nw_se_frame_oblique_clearance_sat_third_contradiction
      β η X Y cB aB aC cC hβ hη_lower hX_nonneg hY_nonneg hDlt_beta
      hnarrow hY_large' hcB0 haB0 hunitB' haC0 hcC0 hunitC hBsupport
      hsep_scalar

/-- Fourth raw SAT branch of the steep northwest/southeast residual.  The raw
SAT inequality supplies the full-separation hypothesis used by the existing
steep high-`x` certificate. -/
theorem actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_steep_C_se_sat_fourth_raw_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (aB cB aC cC : ℝ)
    (haB0 : 0 ≤ aB)
    (haB_pos : 0 < aB)
    (hcB0 : 0 ≤ cB)
    (hB_steep : cB < aB)
    (hunitB : aB ^ 2 + cB ^ 2 = 1)
    (hcarrierB :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point cB aB)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-aB) cB)| ≤ (1 / 2 : ℝ)})
    (hfaceB : 0 ≤ inner ℝ (S_C.center - S_B.center) (point (-aB) cB))
    (hsupportB : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-aB) cB))
    (haC0 : 0 ≤ aC)
    (hcC0 : 0 ≤ cC)
    (_hcC_pos : 0 < cC)
    (hunitC : aC ^ 2 + cC ^ 2 = 1)
    (_hcarrierC_ne :
      S_C.carrier =
        {P : Point |
          |inner ℝ (P - S_C.center) (point aC cC)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_C.center) (point (-cC) aC)| ≤ (1 / 2 : ℝ)})
    (_hsupportC :
      (1 : ℝ) ≤
        cC * (xCoord S_B.center - xCoord S_C.center) +
          aC * (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center))
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center)
    (hobliqueC :
      (1 / 2 : ℝ) ≤
        aC * (xCoord S_C.center - (1 / 2 : ℝ)) +
          cC * (heightAboveXAxis S_C.center - (1 / 2 : ℝ)))
    (hsep :
      (1 / 2 : ℝ) +
            (|inner ℝ (point aC cC) (point (-aB) cB)| +
              |inner ℝ (point (-cC) aC) (point (-aB) cB)|) / 2 ≤
          |inner ℝ (S_C.center - S_B.center) (point (-aB) cB)|) :
    False := by
  let β : ℝ := xCoord S_B.center
  let η : ℝ := heightAboveXAxis S_B.center
  let γ : ℝ := xCoord S_C.center
  let ζ : ℝ := heightAboveXAxis S_C.center
  let X : ℝ := β - γ
  let Y : ℝ := ζ - η
  have hdist : 1 ≤ dist S_B.center S_C.center :=
    disjoint_unit_squares_center_distance_ge_one S_B S_C hdisj.2.2
  have hfacts :=
    rightLower_neCorner_center_facts S_B.center S_C.center hdist hnonobtuse
      hpos harea hB hC
  rcases hfacts with
    ⟨_hβ, _hη_lower, _hη_upper, _hγ, _hζ, _hcorner,
      _hX_nonneg, _hY_nonneg, _hunit_dist, _hDlt_beta, _hDlt_corner,
      _hnarrow, _hY_gt, _hX_lt, _hendpoint⟩
  have hBsupport : (1 : ℝ) ≤ aB * X + cB * Y := by
    have hinner := inner_sub_left_eq_coords S_B.center S_C.center (point (-aB) cB)
    have hxdisp : xCoord S_C.center - xCoord S_B.center = -X := by
      dsimp [X, β, γ]
      ring
    have hydisp :
        heightAboveXAxis S_C.center - heightAboveXAxis S_B.center = Y := by
      dsimp [Y, η, ζ]
    rw [hinner, hxdisp, hydisp] at hsupportB
    simp [point, xCoord, heightAboveXAxis] at hsupportB
    nlinarith
  have haxis_nonneg : 0 ≤ aB * X + cB * Y := by
    linarith
  have hsep_scalar :
      let A : ℝ := cB * aC + aB * cC
      let K : ℝ := aB * aC - cB * cC
      (1 / 2 : ℝ) + (A + |K|) / 2 ≤ |aB * X + cB * Y| :=
    large_vertical_nonaxis_nw_se_frame_raw_fourth_sat_to_scalar
      S_B.center S_C.center X Y aB cB aC cC rfl rfl
      haB0 hcB0 haC0 hcC0 hsep
  dsimp at hsep_scalar
  have habs :
      |aB * aC - cB * cC| = |cB * cC - aB * aC| := by
    have hneg : aB * aC - cB * cC = -(cB * cC - aB * aC) := by
      ring
    rw [hneg, abs_neg]
  have hfull_abs :
      (1 / 2 : ℝ) + (|cB * cC - aB * aC| + (aB * cC + cB * aC)) / 2 ≤
        |aB * X + cB * Y| := by
    have hleft :
        (1 / 2 : ℝ) + (|cB * cC - aB * aC| + (aB * cC + cB * aC)) / 2 =
          (1 / 2 : ℝ) + (cB * aC + aB * cC + |aB * aC - cB * cC|) / 2 := by
      rw [habs]
      ring
    rw [hleft]
    exact hsep_scalar
  have hfull :
      (1 / 2 : ℝ) + (|cB * cC - aB * aC| + (aB * cC + cB * aC)) / 2 ≤
        aB * (xCoord S_B.center - xCoord S_C.center) +
          cB * (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) := by
    have hsigned :
        (1 / 2 : ℝ) + (|cB * cC - aB * aC| + (aB * cC + cB * aC)) / 2 ≤
          aB * X + cB * Y := by
      simpa [abs_of_nonneg haxis_nonneg] using hfull_abs
    simpa [X, Y, β, η, γ, ζ] using hsigned
  let h : ℝ := (1 + aB + cB) / 2
  have hclear_or_high :=
    rightLower_side_steep_clearance_or_high_x_of_disjoint
      S_A S_B hA hdisj.1 hB aB cB haB0 hcB0 hB_steep hunitB hcarrierB
  dsimp at hclear_or_high
  rcases hclear_or_high with hvertical | ⟨hhigh, hvertical_fail⟩
  · exact
      large_vertical_nonaxis_nw_steep_vertical_contact_support_contradiction
        S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
        aB cB h haB0 haB_pos hcB0 hB_steep hunitB rfl hcarrierB
        hvertical hfaceB hsupportB hY_large
  · have hq_coord :
        inner ℝ (S_C.center - S_B.center) (point cB aB) = aB * Y - cB * X := by
      rw [inner_sub_left_eq_coords]
      simp [point, xCoord, heightAboveXAxis, X, Y, β, η, γ, ζ]
      ring
    by_cases hq_support : (1 : ℝ) ≤ aB * Y - cB * X
    · have hsupport_ca :
          (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point cB aB) := by
        rw [hq_coord]
        exact hq_support
      exact
        large_vertical_nonaxis_nw_steep_high_x_q_support_contradiction
          S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
          aB cB haB0 haB_pos hcB0 hunitB hcarrierB hsupport_ca hY_large
    · have hq_lt : aB * Y - cB * X < 1 := lt_of_not_ge hq_support
      exact
        large_vertical_nonaxis_nw_steep_high_x_corner_full_separation_contradiction
          S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
          aB cB aC cC haB0 hcB0 hB_steep hunitB hY_large hq_lt
          haC0 hcC0 hunitC hfull hobliqueC

/-- Steep northwest/southeast both-support SAT branch.  This is the remaining
`S_B` fixed-clearance/high-`x` branch when the northwest frame has
`cB < aB`. -/
theorem actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_steep_C_se_oblique_sat_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (aB cB aC cC : ℝ)
    (haB0 : 0 ≤ aB)
    (haB_pos : 0 < aB)
    (hcB0 : 0 ≤ cB)
    (hB_steep : cB < aB)
    (hunitB : aB ^ 2 + cB ^ 2 = 1)
    (hcarrierB :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point cB aB)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-aB) cB)| ≤ (1 / 2 : ℝ)})
    (hfaceB : 0 ≤ inner ℝ (S_C.center - S_B.center) (point (-aB) cB))
    (hsupportB : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-aB) cB))
    (haC0 : 0 ≤ aC)
    (hcC0 : 0 ≤ cC)
    (hcC_pos : 0 < cC)
    (hunitC : aC ^ 2 + cC ^ 2 = 1)
    (hcarrierC_ne :
      S_C.carrier =
        {P : Point |
          |inner ℝ (P - S_C.center) (point aC cC)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_C.center) (point (-cC) aC)| ≤ (1 / 2 : ℝ)})
    (hsupportC :
      (1 : ℝ) ≤
        cC * (xCoord S_B.center - xCoord S_C.center) +
          aC * (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center))
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center)
    (hobliqueC :
      (1 / 2 : ℝ) ≤
        aC * (xCoord S_C.center - (1 / 2 : ℝ)) +
          cC * (heightAboveXAxis S_C.center - (1 / 2 : ℝ)))
    (hsep :
      ((|inner ℝ (point aC cC) (point cB aB)| +
            |inner ℝ (point aC cC) (point (-aB) cB)|) /
            2 + (1 / 2 : ℝ) ≤
          |inner ℝ (S_C.center - S_B.center) (point aC cC)|) ∨
        ((|inner ℝ (point (-cC) aC) (point cB aB)| +
              |inner ℝ (point (-cC) aC) (point (-aB) cB)|) /
              2 + (1 / 2 : ℝ) ≤
            |inner ℝ (S_C.center - S_B.center) (point (-cC) aC)|) ∨
          ((1 / 2 : ℝ) +
                (|inner ℝ (point aC cC) (point cB aB)| +
                  |inner ℝ (point (-cC) aC) (point cB aB)|) / 2 ≤
              |inner ℝ (S_C.center - S_B.center) (point cB aB)|) ∨
            ((1 / 2 : ℝ) +
                    (|inner ℝ (point aC cC) (point (-aB) cB)| +
                      |inner ℝ (point (-cC) aC) (point (-aB) cB)|) / 2 ≤
                  |inner ℝ (S_C.center - S_B.center) (point (-aB) cB)|)) :
      False := by
  rcases hsep with hsep1 | hrest
  · exact
      actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_steep_C_se_sat_first_raw_contradiction
        S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
        aB cB aC cC haB0 haB_pos hcB0 hB_steep hunitB hcarrierB
        hfaceB hsupportB haC0 hcC0 hcC_pos hunitC hcarrierC_ne hsupportC
        hY_large hobliqueC hsep1
  · rcases hrest with hsep2 | hrest
    · exact
        actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_steep_C_se_sat_second_raw_contradiction
          S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
          aB cB aC cC haB0 haB_pos hcB0 hB_steep hunitB hcarrierB
          hfaceB hsupportB haC0 hcC0 hcC_pos hunitC hcarrierC_ne hsupportC
          hY_large hobliqueC hsep2
    · rcases hrest with hsep3 | hsep4
      · exact
          actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_steep_C_se_sat_third_raw_contradiction
            S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
            aB cB aC cC haB0 haB_pos hcB0 hB_steep hunitB hcarrierB
            hfaceB hsupportB haC0 hcC0 hcC_pos hunitC hcarrierC_ne hsupportC
            hY_large hobliqueC hsep3
      · exact
          actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_steep_C_se_sat_fourth_raw_contradiction
            S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
            aB cB aC cC haB0 haB_pos hcB0 hB_steep hunitB hcarrierB
            hfaceB hsupportB haC0 hcC0 hcC_pos hunitC hcarrierC_ne hsupportC
            hY_large hobliqueC hsep4

/-- Remaining northwest/southeast both-support branch after the southeast
support frame of `S_C` has been reoriented as the first-quadrant corner frame
`(aC,cC),(-cC,aC)` and the fixed-square clearance of `S_C` has been reduced
to the oblique alternative.

The separating-axis hypothesis is deliberately stated in the raw form returned
by `unit_square_disjoint_separating_axis`; the next reduction should scalarize
these four alternatives in coordinates rather than redoing the fixed-square
clearance split. -/
theorem actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_C_se_oblique_sat_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (aB cB aC cC : ℝ)
    (haB0 : 0 ≤ aB)
    (haB_pos : 0 < aB)
    (hcB0 : 0 ≤ cB)
    (hunitB : aB ^ 2 + cB ^ 2 = 1)
    (hcarrierB :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point cB aB)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-aB) cB)| ≤ (1 / 2 : ℝ)})
    (hfaceB : 0 ≤ inner ℝ (S_C.center - S_B.center) (point (-aB) cB))
    (hsupportB : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-aB) cB))
    (haC0 : 0 ≤ aC)
    (hcC0 : 0 ≤ cC)
    (hcC_pos : 0 < cC)
    (hunitC : aC ^ 2 + cC ^ 2 = 1)
    (hcarrierC_ne :
      S_C.carrier =
        {P : Point |
          |inner ℝ (P - S_C.center) (point aC cC)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_C.center) (point (-cC) aC)| ≤ (1 / 2 : ℝ)})
    (hsupportC :
      (1 : ℝ) ≤
        cC * (xCoord S_B.center - xCoord S_C.center) +
          aC * (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center))
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center)
    (hobliqueC :
      (1 / 2 : ℝ) ≤
        aC * (xCoord S_C.center - (1 / 2 : ℝ)) +
          cC * (heightAboveXAxis S_C.center - (1 / 2 : ℝ)))
    (hsep :
      ((|inner ℝ (point aC cC) (point cB aB)| +
            |inner ℝ (point aC cC) (point (-aB) cB)|) /
            2 + (1 / 2 : ℝ) ≤
          |inner ℝ (S_C.center - S_B.center) (point aC cC)|) ∨
        ((|inner ℝ (point (-cC) aC) (point cB aB)| +
              |inner ℝ (point (-cC) aC) (point (-aB) cB)|) /
              2 + (1 / 2 : ℝ) ≤
            |inner ℝ (S_C.center - S_B.center) (point (-cC) aC)|) ∨
          ((1 / 2 : ℝ) +
                (|inner ℝ (point aC cC) (point cB aB)| +
                  |inner ℝ (point (-cC) aC) (point cB aB)|) / 2 ≤
              |inner ℝ (S_C.center - S_B.center) (point cB aB)|) ∨
            ((1 / 2 : ℝ) +
                  (|inner ℝ (point aC cC) (point (-aB) cB)| +
                    |inner ℝ (point (-cC) aC) (point (-aB) cB)|) / 2 ≤
                |inner ℝ (S_C.center - S_B.center) (point (-aB) cB)|)) :
    False := by
  let β : ℝ := xCoord S_B.center
  let η : ℝ := heightAboveXAxis S_B.center
  let γ : ℝ := xCoord S_C.center
  let ζ : ℝ := heightAboveXAxis S_C.center
  let X : ℝ := β - γ
  let Y : ℝ := ζ - η
  have hdist : 1 ≤ dist S_B.center S_C.center :=
    disjoint_unit_squares_center_distance_ge_one S_B S_C hdisj.2.2
  have hfacts :=
    rightLower_neCorner_center_facts S_B.center S_C.center hdist hnonobtuse
      hpos harea hB hC
  rcases hfacts with
    ⟨hβ, hη_lower, hη_upper, hγ, hζ, hcorner,
      hX_nonneg, hY_nonneg, hunit_dist, hDlt_beta, hDlt_corner,
      hnarrow, hY_gt, hX_lt, hendpoint⟩
  have hBsupport : (1 : ℝ) ≤ aB * X + cB * Y := by
    have hinner := inner_sub_left_eq_coords S_B.center S_C.center (point (-aB) cB)
    have hxdisp : xCoord S_C.center - xCoord S_B.center = -X := by
      dsimp [X, β, γ]
      ring
    have hydisp :
        heightAboveXAxis S_C.center - heightAboveXAxis S_B.center = Y := by
      dsimp [Y, η, ζ]
    rw [hinner, hxdisp, hydisp] at hsupportB
    simp [point, xCoord, heightAboveXAxis] at hsupportB
    nlinarith
  have hY_large' : (1 : ℝ) ≤ Y := by
    simpa [Y, η, ζ] using hY_large
  have hCsupport : (1 : ℝ) ≤ cC * X + aC * Y := by
    simpa [X, Y, β, η, γ, ζ] using hsupportC
  have hobliqueC' :
      (1 / 2 : ℝ) ≤ aC * (γ - (1 / 2 : ℝ)) + cC * (ζ - (1 / 2 : ℝ)) := by
    simpa [γ, ζ] using hobliqueC
  have hA_nonneg : 0 ≤ cB * aC + aB * cC :=
    add_nonneg (mul_nonneg hcB0 haC0) (mul_nonneg haB0 hcC0)
  have hA_nonneg' : 0 ≤ aB * cC + cB * aC :=
    add_nonneg (mul_nonneg haB0 hcC0) (mul_nonneg hcB0 haC0)
  have hK_abs :
      |cB * cC + -(aB * aC)| = |aB * aC + -(cB * cC)| := by
    have hneg : cB * cC + -(aB * aC) = -(aB * aC + -(cB * cC)) := by
      ring
    rw [hneg, abs_neg]
  have hsep' :
      let A : ℝ := cB * aC + aB * cC
      let K : ℝ := aB * aC - cB * cC
      ((1 / 2 : ℝ) + (A + |K|) / 2 ≤ |-aC * X + cC * Y|) ∨
        ((1 / 2 : ℝ) + (A + |K|) / 2 ≤ |cC * X + aC * Y|) ∨
          ((1 / 2 : ℝ) + (A + |K|) / 2 ≤ |-cB * X + aB * Y|) ∨
            ((1 / 2 : ℝ) + (A + |K|) / 2 ≤ |aB * X + cB * Y|) := by
    simpa [X, Y, β, η, γ, ζ, point, xCoord, heightAboveXAxis,
      real_inner_eq_re_inner, PiLp.inner_apply, Fin.sum_univ_two,
      abs_of_nonneg hA_nonneg, abs_of_nonneg hA_nonneg', abs_neg,
      hK_abs, add_comm, add_left_comm, add_assoc, sub_eq_add_neg, mul_add,
      add_mul] using hsep
  -- The center-only scalar reduction is false: there are feasible points
  -- satisfying `hBsupport`, `hCsupport`, `hobliqueC'`, and the raw SAT
  -- alternatives.  The remaining proof must use geometric data still present
  -- here, in particular the `S_B` carrier and fixed-square disjointness.
  by_cases hB_ordered : aB ≤ cB
  · exact
      actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_ordered_C_se_oblique_sat_contradiction
        S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
        aB cB aC cC haB0 haB_pos hcB0 hB_ordered hunitB hcarrierB
        hfaceB hsupportB haC0 hcC0 hcC_pos hunitC hcarrierC_ne hsupportC
        hY_large hobliqueC hsep
  · have hB_steep : cB < aB := lt_of_not_ge hB_ordered
    exact
      actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_steep_C_se_oblique_sat_contradiction
        S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
        aB cB aC cC haB0 haB_pos hcB0 hB_steep hunitB hcarrierB
        hfaceB hsupportB haC0 hcC0 hcC_pos hunitC hcarrierC_ne hsupportC
        hY_large hobliqueC hsep

/-- Northwest both-support branch after extracting a southeast
carrier frame for the `S_C` support normal. -/
theorem actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_C_se_support_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (aB cB aC cC : ℝ)
    (haB0 : 0 ≤ aB)
    (haB_pos : 0 < aB)
    (hcB0 : 0 ≤ cB)
    (hunitB : aB ^ 2 + cB ^ 2 = 1)
    (hcarrierB :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point cB aB)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-aB) cB)| ≤ (1 / 2 : ℝ)})
    (hfaceB : 0 ≤ inner ℝ (S_C.center - S_B.center) (point (-aB) cB))
    (hsupportB : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-aB) cB))
    (haC0 : 0 ≤ aC)
    (hcC0 : 0 ≤ cC)
    (hcC_pos : 0 < cC)
    (hunitC : aC ^ 2 + cC ^ 2 = 1)
    (hcarrierC :
      S_C.carrier =
        {P : Point |
          |inner ℝ (P - S_C.center) (point cC (-aC))| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_C.center) (point aC cC)| ≤ (1 / 2 : ℝ)})
    (hsupportC :
      (1 : ℝ) ≤
        cC * (xCoord S_B.center - xCoord S_C.center) +
          aC * (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center))
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) :
    False := by
  have hcarrierC_ne :
      S_C.carrier =
        {P : Point |
          |inner ℝ (P - S_C.center) (point aC cC)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_C.center) (point (-cC) aC)| ≤ (1 / 2 : ℝ)} := by
    rw [hcarrierC]
    ext P
    constructor
    · intro h
      constructor
      · exact h.2
      · have haxis : point (-cC) aC = -point cC (-aC) := by
          ext i
          fin_cases i <;> simp [point]
        rw [haxis, inner_neg_right, abs_neg]
        exact h.1
    · intro h
      constructor
      · have haxis : point (-cC) aC = -point cC (-aC) := by
          ext i
          fin_cases i <;> simp [point]
        have hperp :
            |inner ℝ (P - S_C.center) (point cC (-aC))| =
              |inner ℝ (P - S_C.center) (point (-cC) aC)| := by
          rw [haxis, inner_neg_right, abs_neg]
        rw [hperp]
        exact h.2
      · exact h.1
  have hclear :=
    fixed_disjoint_ordered_ne_corner_frame_has_clearance
      S_A S_C hA hdisj.2.1 hC aC cC haC0 hcC0 hunitC hcarrierC_ne
  rcases hclear with hrightC | hrestC
  · exact rightLower_neCorner_firstQuadrant_right_clearance_contradiction
      S_B S_C hdisj.2.2 hnonobtuse hpos harea hB hC aC cC haC0 hcC0
      hunitC hrightC
  · rcases hrestC with htopC | hobliqueC
    · exact rightLower_neCorner_firstQuadrant_top_clearance_contradiction
        S_B S_C hdisj.2.2 hnonobtuse hpos harea hB hC aC cC haC0 hcC0
        hunitC htopC
    · let eB : Point := point cB aB
      let fB : Point := point (-aB) cB
      let eC : Point := point aC cC
      let fC : Point := point (-cC) aC
      have heB_norm : ‖eB‖ = (1 : ℝ) := by
        have hsq : ‖eB‖ ^ 2 = (1 : ℝ) := by
          rw [EuclideanSpace.real_norm_sq_eq]
          simp [eB, point]
          nlinarith
        have hn : 0 ≤ ‖eB‖ := norm_nonneg _
        nlinarith
      have hfB_norm : ‖fB‖ = (1 : ℝ) := by
        have hsq : ‖fB‖ ^ 2 = (1 : ℝ) := by
          rw [EuclideanSpace.real_norm_sq_eq]
          simp [fB, point]
          nlinarith
        have hn : 0 ≤ ‖fB‖ := norm_nonneg _
        nlinarith
      have hB_orth : inner ℝ eB fB = 0 := by
        simp [eB, fB, point, real_inner_eq_re_inner, PiLp.inner_apply,
          Fin.sum_univ_two]
        ring
      have heC_norm : ‖eC‖ = (1 : ℝ) := by
        have hsq : ‖eC‖ ^ 2 = (1 : ℝ) := by
          rw [EuclideanSpace.real_norm_sq_eq]
          simp [eC, point]
          nlinarith
        have hn : 0 ≤ ‖eC‖ := norm_nonneg _
        nlinarith
      have hfC_norm : ‖fC‖ = (1 : ℝ) := by
        have hsq : ‖fC‖ ^ 2 = (1 : ℝ) := by
          rw [EuclideanSpace.real_norm_sq_eq]
          simp [fC, point]
          nlinarith
        have hn : 0 ≤ ‖fC‖ := norm_nonneg _
        nlinarith
      have hC_orth : inner ℝ eC fC = 0 := by
        simp [eC, fC, point, real_inner_eq_re_inner, PiLp.inner_apply,
          Fin.sum_univ_two]
        ring
      have hsep :=
        unit_square_disjoint_separating_axis
          S_B S_C eB fB eC fC
          heB_norm hfB_norm hB_orth hcarrierB
          heC_norm hfC_norm hC_orth hcarrierC_ne hdisj.2.2
      exact
        actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_C_se_oblique_sat_contradiction
          S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
          aB cB aC cC haB0 haB_pos hcB0 hunitB hcarrierB hfaceB hsupportB
          haC0 hcC0 hcC_pos hunitC hcarrierC_ne hsupportC hY_large hobliqueC
          hsep

/-- Northwest ordered both-support branch after extracting a southeast carrier
frame for the `S_C` support normal.  The order of the northwest frame is not
part of the reduced obstruction. -/
theorem actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_ordered_C_se_support_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (aB cB aC cC : ℝ)
    (haB0 : 0 ≤ aB)
    (haB_pos : 0 < aB)
    (hcB0 : 0 ≤ cB)
    (_hB_ordered : aB ≤ cB)
    (hunitB : aB ^ 2 + cB ^ 2 = 1)
    (hcarrierB :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point cB aB)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-aB) cB)| ≤ (1 / 2 : ℝ)})
    (hfaceB : 0 ≤ inner ℝ (S_C.center - S_B.center) (point (-aB) cB))
    (hsupportB : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-aB) cB))
    (haC0 : 0 ≤ aC)
    (hcC0 : 0 ≤ cC)
    (hcC_pos : 0 < cC)
    (hunitC : aC ^ 2 + cC ^ 2 = 1)
    (hcarrierC :
      S_C.carrier =
        {P : Point |
          |inner ℝ (P - S_C.center) (point cC (-aC))| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_C.center) (point aC cC)| ≤ (1 / 2 : ℝ)})
    (hsupportC :
      (1 : ℝ) ≤
        cC * (xCoord S_B.center - xCoord S_C.center) +
          aC * (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center))
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) :
    False := by
  exact
    actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_C_se_support_contradiction
      S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
      aB cB aC cC haB0 haB_pos hcB0 hunitB hcarrierB hfaceB hsupportB
      haC0 hcC0 hcC_pos hunitC hcarrierC hsupportC hY_large

/-- Northwest ordered both-support branch after extracting an ordered southeast
carrier frame for the `S_C` support normal.  The order of the southeast frame
is not part of the remaining scalar obstruction; this wrapper records the
reduction to the common southeast-support obligation. -/
theorem actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_ordered_C_se_ordered_support_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (aB cB aC cC : ℝ)
    (haB0 : 0 ≤ aB)
    (haB_pos : 0 < aB)
    (hcB0 : 0 ≤ cB)
    (hB_ordered : aB ≤ cB)
    (hunitB : aB ^ 2 + cB ^ 2 = 1)
    (hcarrierB :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point cB aB)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-aB) cB)| ≤ (1 / 2 : ℝ)})
    (hfaceB : 0 ≤ inner ℝ (S_C.center - S_B.center) (point (-aB) cB))
    (hsupportB : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-aB) cB))
    (haC0 : 0 ≤ aC)
    (hcC0 : 0 ≤ cC)
    (hcC_pos : 0 < cC)
    (_hC_ordered : aC ≤ cC)
    (hunitC : aC ^ 2 + cC ^ 2 = 1)
    (hcarrierC :
      S_C.carrier =
        {P : Point |
          |inner ℝ (P - S_C.center) (point cC (-aC))| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_C.center) (point aC cC)| ≤ (1 / 2 : ℝ)})
    (hsupportC :
      (1 : ℝ) ≤
        cC * (xCoord S_B.center - xCoord S_C.center) +
          aC * (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center))
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) :
    False := by
  exact
    actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_ordered_C_se_support_contradiction
      S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
      aB cB aC cC haB0 haB_pos hcB0 hB_ordered hunitB hcarrierB hfaceB
      hsupportB haC0 hcC0 hcC_pos hunitC hcarrierC hsupportC hY_large

/-- Northwest ordered both-support branch after extracting a steep southeast
carrier frame for the `S_C` support normal.  The steep/order split for this
support frame reduces to the same common southeast-support obligation. -/
theorem actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_ordered_C_se_steep_support_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (aB cB aC cC : ℝ)
    (haB0 : 0 ≤ aB)
    (haB_pos : 0 < aB)
    (hcB0 : 0 ≤ cB)
    (hB_ordered : aB ≤ cB)
    (hunitB : aB ^ 2 + cB ^ 2 = 1)
    (hcarrierB :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point cB aB)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-aB) cB)| ≤ (1 / 2 : ℝ)})
    (hfaceB : 0 ≤ inner ℝ (S_C.center - S_B.center) (point (-aB) cB))
    (hsupportB : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-aB) cB))
    (haC0 : 0 ≤ aC)
    (hcC0 : 0 ≤ cC)
    (hcC_pos : 0 < cC)
    (_hC_steep : cC < aC)
    (hunitC : aC ^ 2 + cC ^ 2 = 1)
    (hcarrierC :
      S_C.carrier =
        {P : Point |
          |inner ℝ (P - S_C.center) (point cC (-aC))| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_C.center) (point aC cC)| ≤ (1 / 2 : ℝ)})
    (hsupportC :
      (1 : ℝ) ≤
        cC * (xCoord S_B.center - xCoord S_C.center) +
          aC * (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center))
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) :
    False := by
  exact
    actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_ordered_C_se_support_contradiction
      S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
      aB cB aC cC haB0 haB_pos hcB0 hB_ordered hunitB hcarrierB hfaceB
      hsupportB haC0 hcC0 hcC_pos hunitC hcarrierC hsupportC hY_large

/-- Both-support large-vertical branch for a northwest support normal
`(-a,c)` of `S_B`, after forcing the `S_C` support normal to have negative
vertical component.  The ordered/steep split of this northwest frame is not
part of the reduced support obstruction. -/
theorem actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_yneg_support_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (a c : ℝ)
    (ha0 : 0 ≤ a)
    (ha_pos : 0 < a)
    (hc0 : 0 ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hcarrierB :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point c a)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-a) c)| ≤ (1 / 2 : ℝ)})
    (hfaceB : 0 ≤ inner ℝ (S_C.center - S_B.center) (point (-a) c))
    (hsupportB : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-a) c))
    (nC : Point)
    (hnC : IsSideNormalOf S_C nC)
    (hfaceC : 0 ≤ inner ℝ (S_B.center - S_C.center) nC)
    (hsupportC : (1 : ℝ) ≤ inner ℝ (S_B.center - S_C.center) nC)
    (hnC_y_neg : heightAboveXAxis nC < 0)
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) :
    False := by
  by_cases hnC_x_pos : 0 < xCoord nC
  · let β : ℝ := xCoord S_B.center
    let η : ℝ := heightAboveXAxis S_B.center
    let γ : ℝ := xCoord S_C.center
    let ζ : ℝ := heightAboveXAxis S_C.center
    let X : ℝ := β - γ
    let Y : ℝ := ζ - η
    let cC : ℝ := xCoord nC
    let aC : ℝ := -heightAboveXAxis nC
    have hsupportC_coords :
        (1 : ℝ) ≤ X * xCoord nC - Y * heightAboveXAxis nC := by
      have hinner := inner_sub_left_eq_coords S_C.center S_B.center nC
      have hxdisp : xCoord S_B.center - xCoord S_C.center = X := by
        dsimp [X, β, γ]
      have hydisp :
          heightAboveXAxis S_B.center - heightAboveXAxis S_C.center = -Y := by
        dsimp [Y, η, ζ]
        ring
      rw [hinner, hxdisp, hydisp] at hsupportC
      simpa [sub_eq_add_neg] using hsupportC
    have hcC0 : 0 ≤ cC := by
      dsimp [cC]
      exact le_of_lt hnC_x_pos
    have haC0 : 0 ≤ aC := by
      dsimp [aC]
      linarith
    have hunit_nC := isSideNormalOf_coord_sq_sum S_C nC hnC
    have hunitC : aC ^ 2 + cC ^ 2 = 1 := by
      dsimp [aC, cC]
      nlinarith
    have hnC_eq : nC = point cC (-aC) := by
      ext i
      fin_cases i <;> simp [aC, cC, point, xCoord, heightAboveXAxis]
    have hcarrierC :
        S_C.carrier =
          {P : Point |
            |inner ℝ (P - S_C.center) (point cC (-aC))| ≤ (1 / 2 : ℝ) ∧
              |inner ℝ (P - S_C.center) (point aC cC)| ≤ (1 / 2 : ℝ)} :=
      side_normal_southeast_carrier_rep S_C nC aC cC hnC hnC_eq hunitC
    have hsupportC' :
        (1 : ℝ) ≤ cC * (xCoord S_B.center - xCoord S_C.center) +
          aC * (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) := by
      dsimp [aC, cC, X, Y, β, η, γ, ζ] at hsupportC_coords ⊢
      nlinarith
    exact
      actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_C_se_support_contradiction
        S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
        a c aC cC ha0 ha_pos hc0 hunit hcarrierB hfaceB hsupportB
        haC0 hcC0 (by simpa [cC] using hnC_x_pos) hunitC hcarrierC
        hsupportC' hY_large
  · have hnC_x_nonpos : xCoord nC ≤ 0 := le_of_not_gt hnC_x_pos
    exact
      actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_C_x_nonpos_yneg_support_contradiction
        S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC a c ha0 ha_pos
        hc0 hunit hcarrierB hfaceB hsupportB nC hnC hfaceC hsupportC
        hnC_x_nonpos hnC_y_neg hY_large

/-- Both-support large-vertical branch for a northwest ordered support normal
`(-a,c)` of `S_B`, after forcing the `S_C` support normal to have negative
vertical component.  This is a wrapper around the order-free northwest
support obstruction. -/
theorem actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_ordered_yneg_support_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (a c : ℝ)
    (ha0 : 0 ≤ a)
    (ha_pos : 0 < a)
    (hc0 : 0 ≤ c)
    (_hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hcarrierB :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point c a)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-a) c)| ≤ (1 / 2 : ℝ)})
    (hfaceB : 0 ≤ inner ℝ (S_C.center - S_B.center) (point (-a) c))
    (hsupportB : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-a) c))
    (nC : Point)
    (hnC : IsSideNormalOf S_C nC)
    (hfaceC : 0 ≤ inner ℝ (S_B.center - S_C.center) nC)
    (hsupportC : (1 : ℝ) ≤ inner ℝ (S_B.center - S_C.center) nC)
    (hnC_y_neg : heightAboveXAxis nC < 0)
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) :
    False := by
  exact
    actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_yneg_support_contradiction
      S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC a c ha0 ha_pos hc0
      hunit hcarrierB hfaceB hsupportB nC hnC hfaceC hsupportC hnC_y_neg
      hY_large

/-- Both-support large-vertical branch for a northwest steep support normal
`(-a,c)` of `S_B`, after forcing the `S_C` support normal to have negative
vertical component. -/
theorem actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_steep_yneg_support_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (a c : ℝ)
    (ha0 : 0 ≤ a)
    (ha_pos : 0 < a)
    (hc0 : 0 ≤ c)
    (_hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hcarrierB :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point c a)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-a) c)| ≤ (1 / 2 : ℝ)})
    (hfaceB : 0 ≤ inner ℝ (S_C.center - S_B.center) (point (-a) c))
    (hsupportB : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-a) c))
    (nC : Point)
    (hnC : IsSideNormalOf S_C nC)
    (hfaceC : 0 ≤ inner ℝ (S_B.center - S_C.center) nC)
    (hsupportC : (1 : ℝ) ≤ inner ℝ (S_B.center - S_C.center) nC)
    (hnC_y_neg : heightAboveXAxis nC < 0)
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) :
    False := by
  exact
    actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_yneg_support_contradiction
      S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC a c ha0 ha_pos hc0
      hunit hcarrierB hfaceB hsupportB nC hnC hfaceC hsupportC hnC_y_neg
      hY_large

/-- Both-support large-vertical branch for a northeast support normal of `S_B`
after extracting a first-quadrant carrier frame and forcing the `S_C` support
normal to have negative vertical component. -/
theorem actual_rightLower_neCorner_both_large_vertical_nonaxis_ne_frame_yneg_support_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (r s : ℝ)
    (hr0 : 0 ≤ r)
    (hr_pos : 0 < r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hcarrierB :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point r s)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-s) r)| ≤ (1 / 2 : ℝ)})
    (hfaceB : 0 ≤ inner ℝ (S_C.center - S_B.center) (point r s))
    (hsupportB : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point r s))
    (nC : Point)
    (hnC : IsSideNormalOf S_C nC)
    (hfaceC : 0 ≤ inner ℝ (S_B.center - S_C.center) nC)
    (hsupportC : (1 : ℝ) ≤ inner ℝ (S_B.center - S_C.center) nC)
    (hnC_y_neg : heightAboveXAxis nC < 0)
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) :
    False := by
  by_cases hnC_x_pos : 0 < xCoord nC
  · let cC : ℝ := xCoord nC
    let aC : ℝ := -heightAboveXAxis nC
    have hcC0 : 0 ≤ cC := by
      dsimp [cC]
      exact le_of_lt hnC_x_pos
    have haC0 : 0 ≤ aC := by
      dsimp [aC]
      linarith
    have hunit_nC := isSideNormalOf_coord_sq_sum S_C nC hnC
    have hunitC : aC ^ 2 + cC ^ 2 = 1 := by
      dsimp [aC, cC]
      nlinarith
    have hnC_eq : nC = point cC (-aC) := by
      ext i
      fin_cases i <;> simp [aC, cC, point, xCoord, heightAboveXAxis]
    have hcarrierC_se :
        S_C.carrier =
          {P : Point |
            |inner ℝ (P - S_C.center) (point cC (-aC))| ≤ (1 / 2 : ℝ) ∧
              |inner ℝ (P - S_C.center) (point aC cC)| ≤ (1 / 2 : ℝ)} :=
      side_normal_southeast_carrier_rep S_C nC aC cC hnC hnC_eq hunitC
    have hcarrierC_ne :
        S_C.carrier =
          {P : Point |
            |inner ℝ (P - S_C.center) (point aC cC)| ≤ (1 / 2 : ℝ) ∧
              |inner ℝ (P - S_C.center) (point (-cC) aC)| ≤ (1 / 2 : ℝ)} := by
      rw [hcarrierC_se]
      ext P
      constructor
      · intro h
        constructor
        · exact h.2
        · have haxis : point (-cC) aC = -point cC (-aC) := by
            ext i
            fin_cases i <;> simp [point]
          rw [haxis, inner_neg_right, abs_neg]
          exact h.1
      · intro h
        constructor
        · have haxis : point (-cC) aC = -point cC (-aC) := by
            ext i
            fin_cases i <;> simp [point]
          have hperp :
              |inner ℝ (P - S_C.center) (point cC (-aC))| =
                |inner ℝ (P - S_C.center) (point (-cC) aC)| := by
            rw [haxis, inner_neg_right, abs_neg]
          rw [hperp]
          exact h.2
        · exact h.1
    have hclear :=
      fixed_disjoint_ordered_ne_corner_frame_has_clearance
        S_A S_C hA hdisj.2.1 hC aC cC haC0 hcC0 hunitC hcarrierC_ne
    rcases hclear with hrightC | hrestC
    · exact rightLower_neCorner_firstQuadrant_right_clearance_contradiction
        S_B S_C hdisj.2.2 hnonobtuse hpos harea hB hC aC cC haC0 hcC0
        hunitC hrightC
    · rcases hrestC with htopC | hobliqueC
      · exact rightLower_neCorner_firstQuadrant_top_clearance_contradiction
          S_B S_C hdisj.2.2 hnonobtuse hpos harea hB hC aC cC haC0 hcC0
          hunitC htopC
      · exact large_vertical_nonaxis_ne_frame_oblique_clearance_support_contradiction
          S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC r s hr0 hr_pos
          hs0 hunit hcarrierB hfaceB hsupportB hY_large aC cC haC0 hcC0
          hunitC hcarrierC_ne hobliqueC
  · have hnC_x_nonpos : xCoord nC ≤ 0 := le_of_not_gt hnC_x_pos
    have hnC_neg : IsSideNormalOf S_C (-nC) :=
      isSideNormalOf_neg S_C nC hnC
    have hnC_neg_norm : ‖-nC‖ = (1 : ℝ) :=
      isSideNormalOf_norm_eq_one S_C (-nC) hnC_neg
    have hnx_neg_nonneg : 0 ≤ xCoord (-nC) := by
      simp [xCoord]
      exact hnC_x_nonpos
    have hny_neg_nonneg : 0 ≤ heightAboveXAxis (-nC) := by
      simp [heightAboveXAxis]
      exact le_of_lt hnC_y_neg
    rcases first_quadrant_side_normal_has_ordered_corner_frame
        S_C (-nC) hnC_neg hnx_neg_nonneg hny_neg_nonneg hnC_neg_norm with
      ⟨rC, sC, hrC0, hsC0, hunitC, _hnC_neg_eq, hcarrierC⟩
    have hclear :=
      fixed_disjoint_ordered_ne_corner_frame_has_clearance
        S_A S_C hA hdisj.2.1 hC rC sC hrC0 hsC0 hunitC hcarrierC
    rcases hclear with hrightC | hrestC
    · exact rightLower_neCorner_firstQuadrant_right_clearance_contradiction
        S_B S_C hdisj.2.2 hnonobtuse hpos harea hB hC rC sC hrC0 hsC0
        hunitC hrightC
    · rcases hrestC with htopC | hobliqueC
      · exact rightLower_neCorner_firstQuadrant_top_clearance_contradiction
          S_B S_C hdisj.2.2 hnonobtuse hpos harea hB hC rC sC hrC0 hsC0
          hunitC htopC
      · exact large_vertical_nonaxis_ne_frame_oblique_clearance_support_contradiction
          S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC r s hr0 hr_pos
          hs0 hunit hcarrierB hfaceB hsupportB hY_large rC sC hrC0 hsC0
          hunitC hcarrierC hobliqueC

end CenterAreaLemma
