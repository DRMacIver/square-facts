import CenterAreaLemma.Traps.LocalPrepared
import CenterAreaLemma.Traps.LocalFrame
import CenterAreaLemma.Traps.LocalLargeVerticalBothNonaxisYneg

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

/-- In any both-support large-vertical branch, the `S_C` support normal facing
`S_B` must have negative vertical component.  If it is nonnegative, the
projection from `C` back to `B` is strictly less than one. -/
theorem actual_rightLower_neCorner_both_large_vertical_C_y_nonneg_support_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (nC : Point)
    (hnC : IsSideNormalOf S_C nC)
    (hsupportC : (1 : ℝ) ≤ inner ℝ (S_B.center - S_C.center) nC)
    (hnC_y_nonneg : 0 ≤ heightAboveXAxis nC) :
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
    ⟨_hβ, _hη_low, _hη0, _hγ_half, _hζ_half, _hcorner,
      hX_nonneg, hY_nonneg, _hunit_dist, _hDlt_beta, _hDlt_corner,
      _hnarrow, _hY_gt, hX_lt, _hendpoint⟩
  have hunit_n := isSideNormalOf_coord_sq_sum S_C nC hnC
  have hnx_le_one : xCoord nC ≤ 1 := by
    nlinarith [hunit_n, sq_nonneg (heightAboveXAxis nC),
      sq_nonneg (xCoord nC - 1)]
  have hsupport_coords :
      (1 : ℝ) ≤ X * xCoord nC - Y * heightAboveXAxis nC := by
    have hinner := inner_sub_left_eq_coords S_C.center S_B.center nC
    have hxdisp : xCoord S_B.center - xCoord S_C.center = X := by
      dsimp [X, β, γ]
    have hydisp :
        heightAboveXAxis S_B.center - heightAboveXAxis S_C.center = -Y := by
      dsimp [Y, η, ζ]
      ring
    rw [hinner, hxdisp, hydisp] at hsupportC
    nlinarith
  have hprojection_lt_one :
      X * xCoord nC - Y * heightAboveXAxis nC < 1 := by
    have hx_part : X * xCoord nC ≤ X * 1 :=
      mul_le_mul_of_nonneg_left hnx_le_one hX_nonneg
    have hy_part_nonneg : 0 ≤ Y * heightAboveXAxis nC :=
      mul_nonneg hY_nonneg hnC_y_nonneg
    nlinarith
  linarith

/-- Both-support large-vertical branch for a northwest ordered support normal
`(-a,c)` of `S_B`, with `a <= c`. -/
theorem actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_ordered_support_contradiction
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
    (hac : a ≤ c)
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
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) :
    False := by
  by_cases hnC_y_nonneg : 0 ≤ heightAboveXAxis nC
  · exact
      actual_rightLower_neCorner_both_large_vertical_C_y_nonneg_support_contradiction
        S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC nC hnC hsupportC
        hnC_y_nonneg
  · have hnC_y_neg : heightAboveXAxis nC < 0 := lt_of_not_ge hnC_y_nonneg
    exact
      actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_ordered_yneg_support_contradiction
        S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC a c ha0 ha_pos
        hc0 hac hunit hcarrierB hfaceB hsupportB nC hnC hfaceC hsupportC
        hnC_y_neg hY_large

/-- Both-support large-vertical branch for a northwest steep support normal
`(-a,c)` of `S_B`, with `c < a`. -/
theorem actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_steep_support_contradiction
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
    (hca : c < a)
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
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) :
    False := by
  by_cases hnC_y_nonneg : 0 ≤ heightAboveXAxis nC
  · exact
      actual_rightLower_neCorner_both_large_vertical_C_y_nonneg_support_contradiction
        S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC nC hnC hsupportC
        hnC_y_nonneg
  · have hnC_y_neg : heightAboveXAxis nC < 0 := lt_of_not_ge hnC_y_nonneg
    exact
      actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_steep_yneg_support_contradiction
        S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC a c ha0 ha_pos
        hc0 hca hunit hcarrierB hfaceB hsupportB nC hnC hfaceC hsupportC
        hnC_y_neg hY_large

/-- Both-support large-vertical branch when the support normal of `S_B` has
negative horizontal and negative vertical components. -/
theorem actual_rightLower_neCorner_both_large_vertical_nonaxis_sw_support_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (nB : Point)
    (hnB : IsSideNormalOf S_B nB)
    (hfaceB : 0 ≤ inner ℝ (S_C.center - S_B.center) nB)
    (hsupportB : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) nB)
    (hnB_x_neg : xCoord nB < 0)
    (hnB_y_neg : heightAboveXAxis nB < 0)
    (nC : Point)
    (hnC : IsSideNormalOf S_C nC)
    (hfaceC : 0 ≤ inner ℝ (S_B.center - S_C.center) nC)
    (hsupportC : (1 : ℝ) ≤ inner ℝ (S_B.center - S_C.center) nC)
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) :
    False := by
  let β : ℝ := xCoord S_B.center
  let η : ℝ := heightAboveXAxis S_B.center
  let γ : ℝ := xCoord S_C.center
  let ζ : ℝ := heightAboveXAxis S_C.center
  let X : ℝ := β - γ
  let Y : ℝ := ζ - η
  let a : ℝ := -xCoord nB
  let c : ℝ := -heightAboveXAxis nB
  have hdist : 1 ≤ dist S_B.center S_C.center :=
    disjoint_unit_squares_center_distance_ge_one S_B S_C hdisj.2.2
  have hfacts :=
    rightLower_neCorner_center_facts S_B.center S_C.center hdist hnonobtuse
      hpos harea hB hC
  rcases hfacts with
    ⟨_hβ, _hη_low, _hη0, _hγ_half, _hζ_half, _hcorner,
      hX_nonneg, hY_nonneg, _hunit_dist, _hDlt_beta, _hDlt_corner,
      _hnarrow, _hY_gt, hX_lt, _hendpoint⟩
  have ha0 : 0 ≤ a := by
    dsimp [a]
    linarith
  have hc0 : 0 ≤ c := by
    dsimp [c]
    linarith
  have hunit_n := isSideNormalOf_coord_sq_sum S_B nB hnB
  have hunit : a ^ 2 + c ^ 2 = 1 := by
    dsimp [a, c]
    nlinarith
  have ha_le_one : a ≤ 1 := by
    nlinarith [hunit, ha0, hc0, sq_nonneg (a - 1)]
  have hsupport_coords : (1 : ℝ) ≤ a * X - c * Y := by
    have hinner := inner_sub_left_eq_coords S_B.center S_C.center nB
    have hxdisp : xCoord S_C.center - xCoord S_B.center = -X := by
      dsimp [X, β, γ]
      ring
    have hydisp :
        heightAboveXAxis S_C.center - heightAboveXAxis S_B.center = Y := by
      dsimp [Y, η, ζ]
    have hnx : xCoord nB = -a := by
      dsimp [a]
      ring
    have hny : heightAboveXAxis nB = -c := by
      dsimp [c]
      ring
    rw [hinner, hxdisp, hydisp, hnx, hny] at hsupportB
    nlinarith
  have hsupport_lt_one : a * X - c * Y < 1 := by
    have haX_le_X : a * X ≤ 1 * X :=
      mul_le_mul_of_nonneg_right ha_le_one hX_nonneg
    have hcY_nonneg : 0 ≤ c * Y := mul_nonneg hc0 hY_nonneg
    nlinarith
  linarith

/-- Both-support large-vertical branch for a northeast support normal of `S_B`
after extracting a first-quadrant carrier frame. -/
theorem actual_rightLower_neCorner_both_large_vertical_nonaxis_ne_frame_support_contradiction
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
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) :
    False := by
  by_cases hnC_y_nonneg : 0 ≤ heightAboveXAxis nC
  · exact
      actual_rightLower_neCorner_both_large_vertical_C_y_nonneg_support_contradiction
        S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC nC hnC hsupportC
        hnC_y_nonneg
  · have hnC_y_neg : heightAboveXAxis nC < 0 := lt_of_not_ge hnC_y_nonneg
    exact
      actual_rightLower_neCorner_both_large_vertical_nonaxis_ne_frame_yneg_support_contradiction
        S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC r s hr0 hr_pos
        hs0 hunit hcarrierB hfaceB hsupportB nC hnC hfaceC hsupportC
        hnC_y_neg hY_large

/-- Both-support large-vertical branch for a southeast support normal `(c,-a)`
of `S_B`. -/
theorem actual_rightLower_neCorner_both_large_vertical_nonaxis_se_support_contradiction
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
    (hc0 : 0 ≤ c)
    (hc_pos : 0 < c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hcarrierB :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point c (-a))| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point a c)| ≤ (1 / 2 : ℝ)})
    (hfaceB : 0 ≤ inner ℝ (S_C.center - S_B.center) (point c (-a)))
    (hsupportB : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point c (-a)))
    (nC : Point)
    (hnC : IsSideNormalOf S_C nC)
    (hfaceC : 0 ≤ inner ℝ (S_B.center - S_C.center) nC)
    (hsupportC : (1 : ℝ) ≤ inner ℝ (S_B.center - S_C.center) nC)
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
    ⟨_hβ, _hη_low, _hη0, _hγ_half, _hζ_half, _hcorner,
      hX_nonneg, hY_nonneg, _hunit_dist, _hDlt_beta, _hDlt_corner,
      _hnarrow, _hY_gt, _hX_lt, _hendpoint⟩
  have hsupport_coords : (1 : ℝ) ≤ -(c * X + a * Y) := by
    have hinner := inner_sub_left_eq_coords S_B.center S_C.center (point c (-a))
    have hxdisp : xCoord S_C.center - xCoord S_B.center = -X := by
      dsimp [X, β, γ]
      ring
    have hydisp :
        heightAboveXAxis S_C.center - heightAboveXAxis S_B.center = Y := by
      dsimp [Y, η, ζ]
    rw [hinner, hxdisp, hydisp] at hsupportB
    simp [point, xCoord, heightAboveXAxis] at hsupportB
    nlinarith
  have hnonneg : 0 ≤ c * X + a * Y :=
    add_nonneg (mul_nonneg hc0 hX_nonneg) (mul_nonneg ha0 hY_nonneg)
  linarith

/-- Remaining both-support large-vertical non-axis obligation when the
right-side support normal has negative horizontal component. -/
theorem actual_rightLower_neCorner_both_large_vertical_nonaxis_xneg_support_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (nB : Point)
    (hnB : IsSideNormalOf S_B nB)
    (hfaceB : 0 ≤ inner ℝ (S_C.center - S_B.center) nB)
    (hsupportB : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) nB)
    (hnB_x_neg : xCoord nB < 0)
    (nC : Point)
    (hnC : IsSideNormalOf S_C nC)
    (hfaceC : 0 ≤ inner ℝ (S_B.center - S_C.center) nC)
    (hsupportC : (1 : ℝ) ≤ inner ℝ (S_B.center - S_C.center) nC)
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) :
    False := by
  by_cases hnB_y_nonneg : 0 ≤ heightAboveXAxis nB
  · let a : ℝ := -xCoord nB
    let c : ℝ := heightAboveXAxis nB
    have hunit_n := isSideNormalOf_coord_sq_sum S_B nB hnB
    have ha0 : 0 ≤ a := by
      dsimp [a]
      linarith
    have ha_pos : 0 < a := by
      dsimp [a]
      linarith
    have hc0 : 0 ≤ c := by
      dsimp [c]
      exact hnB_y_nonneg
    have hunit : a ^ 2 + c ^ 2 = 1 := by
      dsimp [a, c]
      nlinarith
    have hnB_eq : nB = point (-a) c := by
      ext i
      fin_cases i <;> simp [a, c, point, xCoord, heightAboveXAxis]
    have hcarrierB :
        S_B.carrier =
          {P : Point |
            |inner ℝ (P - S_B.center) (point c a)| ≤ (1 / 2 : ℝ) ∧
              |inner ℝ (P - S_B.center) (point (-a) c)| ≤ (1 / 2 : ℝ)} :=
      side_normal_northwest_carrier_rep S_B nB a c hnB hnB_eq hunit
    have hfaceB' : 0 ≤ inner ℝ (S_C.center - S_B.center) (point (-a) c) := by
      rwa [← hnB_eq]
    have hsupportB' :
        (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-a) c) := by
      rwa [← hnB_eq]
    by_cases hac : a ≤ c
    · exact
        actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_ordered_support_contradiction
          S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC a c ha0 ha_pos hc0
          hac hunit hcarrierB hfaceB' hsupportB' nC hnC hfaceC hsupportC
          hY_large
    · have hca : c < a := lt_of_not_ge hac
      exact
        actual_rightLower_neCorner_both_large_vertical_nonaxis_nw_steep_support_contradiction
          S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC a c ha0 ha_pos hc0
          hca hunit hcarrierB hfaceB' hsupportB' nC hnC hfaceC hsupportC hY_large
  · have hnB_y_neg : heightAboveXAxis nB < 0 := lt_of_not_ge hnB_y_nonneg
    exact
      actual_rightLower_neCorner_both_large_vertical_nonaxis_sw_support_contradiction
        S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC nB hnB hfaceB hsupportB
        hnB_x_neg hnB_y_neg nC hnC hfaceC hsupportC hY_large

/-- Remaining both-support large-vertical non-axis obligation when the
right-side support normal has positive horizontal component. -/
theorem actual_rightLower_neCorner_both_large_vertical_nonaxis_xpos_support_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (nB : Point)
    (hnB : IsSideNormalOf S_B nB)
    (hfaceB : 0 ≤ inner ℝ (S_C.center - S_B.center) nB)
    (hsupportB : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) nB)
    (hnB_x_pos : 0 < xCoord nB)
    (nC : Point)
    (hnC : IsSideNormalOf S_C nC)
    (hfaceC : 0 ≤ inner ℝ (S_B.center - S_C.center) nC)
    (hsupportC : (1 : ℝ) ≤ inner ℝ (S_B.center - S_C.center) nC)
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) :
    False := by
  by_cases hnB_y_nonneg : 0 ≤ heightAboveXAxis nB
  · have hnB_norm := isSideNormalOf_norm_eq_one S_B nB hnB
    rcases first_quadrant_side_normal_has_ordered_corner_frame
        S_B nB hnB (le_of_lt hnB_x_pos) hnB_y_nonneg hnB_norm with
      ⟨r, s, hr0, hs0, hunit, hnB_eq, hcarrierB⟩
    have hfaceB' : 0 ≤ inner ℝ (S_C.center - S_B.center) (point r s) := by
      rwa [← hnB_eq]
    have hsupportB' :
        (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point r s) := by
      rwa [← hnB_eq]
    have hr_pos : 0 < r := by
      simpa [hnB_eq, xCoord, point] using hnB_x_pos
    exact
      actual_rightLower_neCorner_both_large_vertical_nonaxis_ne_frame_support_contradiction
        S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC r s hr0 hr_pos hs0 hunit
        hcarrierB hfaceB' hsupportB' nC hnC hfaceC hsupportC hY_large
  · have hnB_y_neg : heightAboveXAxis nB < 0 := lt_of_not_ge hnB_y_nonneg
    let a : ℝ := -heightAboveXAxis nB
    let c : ℝ := xCoord nB
    have hunit_n := isSideNormalOf_coord_sq_sum S_B nB hnB
    have ha0 : 0 ≤ a := by
      dsimp [a]
      linarith
    have hc0 : 0 ≤ c := by
      dsimp [c]
      linarith
    have hunit : a ^ 2 + c ^ 2 = 1 := by
      dsimp [a, c]
      nlinarith
    have hnB_eq : nB = point c (-a) := by
      ext i
      fin_cases i <;> simp [a, c, point, xCoord, heightAboveXAxis]
    have hcarrierB :
        S_B.carrier =
          {P : Point |
            |inner ℝ (P - S_B.center) (point c (-a))| ≤ (1 / 2 : ℝ) ∧
              |inner ℝ (P - S_B.center) (point a c)| ≤ (1 / 2 : ℝ)} :=
      side_normal_southeast_carrier_rep S_B nB a c hnB hnB_eq hunit
    have hfaceB' : 0 ≤ inner ℝ (S_C.center - S_B.center) (point c (-a)) := by
      rwa [← hnB_eq]
    have hsupportB' :
        (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point c (-a)) := by
      rwa [← hnB_eq]
    exact
      actual_rightLower_neCorner_both_large_vertical_nonaxis_se_support_contradiction
        S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC a c ha0 hc0
        (by simpa [c] using hnB_x_pos) hunit hcarrierB hfaceB' hsupportB'
        nC hnC hfaceC hsupportC hY_large

end CenterAreaLemma
