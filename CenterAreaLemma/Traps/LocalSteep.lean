import CenterAreaLemma.Algebra.WrongHalfSteepSupport
import CenterAreaLemma.Traps.LocalSteepHighX
import CenterAreaLemma.Traps.LocalOrdered
import CenterAreaLemma.Traps.Adjacent
import CenterAreaLemma.Geometry

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

/-- The strict low-`x` steep branch is already impossible from the side-feature
location.  Since `a ≤ 1` and `0 ≤ c`, the bound
`x_B < (1 + a - c) / 2` contradicts `1 ≤ x_B`. -/
theorem rightLower_side_steep_negative_height_strict_low_x_impossible
    (S_B : UnitSquare)
    (hB : RightSideLowerHalf S_B.center)
    (a c : ℝ)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hcarrier :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point c a)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-a) c)| ≤ (1 / 2 : ℝ)})
    (hstrict : xCoord S_B.center < (1 + a - c) / 2) :
    False := by
  have ha_le_one : a ≤ 1 := by
    nlinarith [hunit, sq_nonneg c, sq_nonneg (a - 1)]
  have hthreshold_le_one : (1 + a - c) / 2 ≤ (1 : ℝ) := by
    linarith
  have hx_lt_one : xCoord S_B.center < (1 : ℝ) :=
    lt_of_lt_of_le hstrict hthreshold_le_one
  exact not_lt_of_ge hB.1 hx_lt_one

theorem rightLower_side_steep_negative_height_strict_low_x_contradiction
    (S_A S_B : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hAB : Disjoint (interior S_A.carrier) (interior S_B.carrier))
    (hB : RightSideLowerHalf S_B.center)
    (a c : ℝ)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hcarrier :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point c a)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-a) c)| ≤ (1 / 2 : ℝ)})
    (hneg : heightAboveXAxis S_B.center < 0)
    (hvertical_fail : xCoord S_B.center < (1 + a + c) / 2)
    (hstrict : xCoord S_B.center < (1 + a - c) / 2) :
    False := by
  exact rightLower_side_steep_negative_height_strict_low_x_impossible
    S_B hB a c ha0 hc0 hca hunit hcarrier hstrict

theorem rightLower_side_steep_negative_height_boundary_low_x_contradiction
    (S_A S_B : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hAB : Disjoint (interior S_A.carrier) (interior S_B.carrier))
    (hB : RightSideLowerHalf S_B.center)
    (a c : ℝ)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hcarrier :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point c a)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-a) c)| ≤ (1 / 2 : ℝ)})
    (hneg : heightAboveXAxis S_B.center < 0)
    (hvertical_fail : xCoord S_B.center < (1 + a + c) / 2)
    (heq : xCoord S_B.center = (1 + a - c) / 2) :
    False := by
  have ha_le_one : a ≤ 1 := by
    nlinarith [hunit, sq_nonneg c, sq_nonneg (a - 1)]
  have hthreshold_ge_one : (1 : ℝ) ≤ (1 + a - c) / 2 := by
    simpa [← heq] using hB.1
  have hc_le_zero : c ≤ 0 := by
    nlinarith
  have hc_eq_zero : c = 0 := le_antisymm hc_le_zero hc0
  have hfail_scalar : (1 + a - c) / 2 < (1 + a + c) / 2 := by
    simpa [heq] using hvertical_fail
  nlinarith

theorem rightLower_side_steep_negative_height_low_x_contradiction
    (S_A S_B : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hAB : Disjoint (interior S_A.carrier) (interior S_B.carrier))
    (hB : RightSideLowerHalf S_B.center)
    (a c : ℝ)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hcarrier :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point c a)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-a) c)| ≤ (1 / 2 : ℝ)})
    (hneg : heightAboveXAxis S_B.center < 0)
    (hvertical_fail : xCoord S_B.center < (1 + a + c) / 2)
    (hlow : xCoord S_B.center ≤ (1 + a - c) / 2) :
    False := by
  by_cases hstrict : xCoord S_B.center < (1 + a - c) / 2
  · exact rightLower_side_steep_negative_height_strict_low_x_contradiction
      S_A S_B hA hAB hB a c ha0 hc0 hca hunit hcarrier hneg
      hvertical_fail hstrict
  · have heq : xCoord S_B.center = (1 + a - c) / 2 :=
      le_antisymm hlow (le_of_not_gt hstrict)
    exact rightLower_side_steep_negative_height_boundary_low_x_contradiction
      S_A S_B hA hAB hB a c ha0 hc0 hca hunit hcarrier hneg
      hvertical_fail heq

/-- In the genuinely negative-height steep branch, disjointness from the fixed
square rules out the low-`x` part of vertical-clearance failure.  The remaining
failure mode is the high-`x` interval, which must be discharged using the
actual support data from `S_C`. -/
theorem rightLower_side_steep_negative_height_clearance_or_high_x
    (S_A S_B : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hAB : Disjoint (interior S_A.carrier) (interior S_B.carrier))
    (hB : RightSideLowerHalf S_B.center)
    (a c : ℝ)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hcarrier :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point c a)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-a) c)| ≤ (1 / 2 : ℝ)})
    (hneg : heightAboveXAxis S_B.center < 0) :
    let h : ℝ := (1 + a + c) / 2
    h ≤ xCoord S_B.center ∨
      ((1 + a - c) / 2 < xCoord S_B.center ∧ xCoord S_B.center < h) := by
  intro h
  by_cases hclear : h ≤ xCoord S_B.center
  · exact Or.inl hclear
  have hvertical_fail : xCoord S_B.center < (1 + a + c) / 2 := by
    dsimp [h] at hclear ⊢
    exact lt_of_not_ge hclear
  by_cases hlow : xCoord S_B.center ≤ (1 + a - c) / 2
  · exact False.elim <| rightLower_side_steep_negative_height_low_x_contradiction
      S_A S_B hA hAB hB a c ha0 hc0 hca hunit hcarrier hneg
      hvertical_fail hlow
  · exact Or.inr ⟨lt_of_not_ge hlow, by simpa [h] using hvertical_fail⟩

/-- Steep wrong-half side-square clearance from the fixed square, except for
the high-`x` negative-height interval that needs the later `S_C` support
hypotheses. -/
theorem rightLower_side_steep_clearance_or_high_x_of_disjoint
    (S_A S_B : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hAB : Disjoint (interior S_A.carrier) (interior S_B.carrier))
    (hB : RightSideLowerHalf S_B.center)
    (a c : ℝ)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hcarrier :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point c a)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-a) c)| ≤ (1 / 2 : ℝ)}) :
    let h : ℝ := (1 + a + c) / 2
    h ≤ xCoord S_B.center ∨
      ((1 + a - c) / 2 < xCoord S_B.center ∧ xCoord S_B.center < h) := by
  intro h
  let r : ℝ := (1 / 2 : ℝ) - heightAboveXAxis S_B.center
  by_cases hr_half : r ≤ (1 / 2 : ℝ)
  · have hB_strip : RightSideStrip S_B.center := by
      constructor
      · exact hB.1
      · constructor
        · dsimp [r] at hr_half
          linarith
        · linarith [hB.2.2]
    have hclear :=
      right_side_steep_vertical_clearance_of_disjoint
        S_A S_B hA hAB hB_strip a c ha0 hc0 hca hunit hcarrier
    dsimp at hclear
    dsimp [h]
    exact Or.inl (by linarith)
  · have hneg : heightAboveXAxis S_B.center < 0 := by
      dsimp [r] at hr_half
      linarith
    exact rightLower_side_steep_negative_height_clearance_or_high_x
      S_A S_B hA hAB hB a c ha0 hc0 hca hunit hcarrier hneg

/-- Point-coordinate steep vertical-contact obligation after the small-vertical
reduction.

The square-level wrapper below supplies only the center-distance hypothesis;
the remaining proof should use the wrong-half center facts, the steep support
inequality, and the vertical contact bound `h ≤ β`. -/
theorem rightLower_neCorner_steep_vertical_contact_coordinate_contradiction
    (B C : Point)
    (hdist : 1 ≤ dist B C)
    (hnonobtuse : NonObtuseTriangle origin B C)
    (hpos : 0 < signedDoubleArea origin B C)
    (harea : triangleArea origin B C < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf B)
    (hC : NECornerRegion C)
    (a c h : ℝ)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hh : h = (1 + a + c) / 2)
    (hcontact : h ≤ xCoord B)
    (hsupport : (1 : ℝ) ≤ inner ℝ (C - B) (point (-a) c))
    (hY_lt : heightAboveXAxis C - heightAboveXAxis B < (1 : ℝ)) :
    False := by
  let β : ℝ := xCoord B
  let η : ℝ := heightAboveXAxis B
  let γ : ℝ := xCoord C
  let ζ : ℝ := heightAboveXAxis C
  let X : ℝ := β - γ
  let Y : ℝ := ζ - η
  have hfacts :=
    rightLower_neCorner_center_facts B C hdist hnonobtuse hpos harea hB hC
  rcases hfacts with
    ⟨hβ, hη_low, hη0, hγ_half, hζ_half, hcorner,
      hX_nonneg, hY_nonneg, hunit_dist, hDlt_beta, hDlt_corner,
      hnarrow, hY_gt, hX_lt, hendpoint⟩
  have hsupport_coords : (1 : ℝ) ≤ a * X + c * Y := by
    have hinner := inner_sub_left_eq_coords B C (point (-a) c)
    have hxdisp : xCoord C - xCoord B = -X := by
      dsimp [X, β, γ]
      ring
    have hydisp : heightAboveXAxis C - heightAboveXAxis B = Y := by
      dsimp [Y, η, ζ]
    rw [hinner, hxdisp, hydisp] at hsupport
    simp [X, Y, point, xCoord, heightAboveXAxis] at hsupport
    nlinarith
  have hY_lt' : Y < 1 := by
    simpa [Y, η, ζ] using hY_lt
  exact wrongHalf_steep_vertical_contact_scalar_contradiction
    β η γ ζ X Y a c h rfl rfl hβ hη_low hη0 hγ_half hζ_half hcorner
    hX_nonneg hY_nonneg hunit_dist hDlt_beta hDlt_corner hnarrow hY_gt
    hX_lt hendpoint ha0 hc0 hca hunit hh hsupport_coords hY_lt'
    (by simpa [β] using hcontact)

/-- Steep side-support branch after vertical clearance of `S_B` from the fixed
square.  This is the steep analogue of the ordered vertical-contact wrapper. -/
theorem actual_rightLower_neCorner_side_steep_vertical_contact_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (hno_Csupport :
      ¬ ∃ n : Point,
        IsSideNormalOf S_C n ∧ 0 ≤ inner ℝ (S_B.center - S_C.center) n ∧
          (1 : ℝ) ≤ inner ℝ (S_B.center - S_C.center) n)
    (a c h : ℝ)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hh : h = (1 + a + c) / 2)
    (hcarrier :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point c a)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-a) c)| ≤ (1 / 2 : ℝ)})
    (hcontact : h ≤ xCoord S_B.center)
    (hsupport :
      (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-a) c))
    (hY_lt :
      heightAboveXAxis S_C.center - heightAboveXAxis S_B.center < (1 : ℝ)) :
    False := by
  have hdist : 1 ≤ dist S_B.center S_C.center :=
    disjoint_unit_squares_center_distance_ge_one S_B S_C hdisj.2.2
  exact rightLower_neCorner_steep_vertical_contact_coordinate_contradiction
    S_B.center S_C.center hdist hnonobtuse hpos harea hB hC
    a c h ha0 hc0 hca hunit hh hcontact hsupport hY_lt

/-- Steep northwest side-support branch after the small-vertical reduction.

This is the branch `0 ≤ c < a`.  The remaining work is the steep analogue of
the ordered side-support branch, including the axis-aligned boundary
alternative when the support side becomes effectively vertical. -/
theorem actual_rightLower_neCorner_side_steep_support_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (hno_Csupport :
      ¬ ∃ n : Point,
        IsSideNormalOf S_C n ∧ 0 ≤ inner ℝ (S_B.center - S_C.center) n ∧
          (1 : ℝ) ≤ inner ℝ (S_B.center - S_C.center) n)
    (a c : ℝ)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hcarrier :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point c a)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-a) c)| ≤ (1 / 2 : ℝ)})
    (hsupport :
      (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-a) c))
    (hY_lt :
      heightAboveXAxis S_C.center - heightAboveXAxis S_B.center < (1 : ℝ)) :
    False := by
  let h : ℝ := (1 + a + c) / 2
  have hclear_or_high :=
    rightLower_side_steep_clearance_or_high_x_of_disjoint
      S_A S_B hA hdisj.1 hB a c ha0 hc0 hca hunit hcarrier
  dsimp at hclear_or_high
  rcases hclear_or_high with hvertical | ⟨hhigh, hvertical_fail⟩
  · exact actual_rightLower_neCorner_side_steep_vertical_contact_contradiction
      S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC hno_Csupport
      a c h ha0 hc0 hca hunit rfl hcarrier hvertical hsupport hY_lt
  · exact actual_rightLower_neCorner_side_steep_high_x_support_contradiction
      S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC hno_Csupport
      a c h ha0 hc0 hca hunit rfl hcarrier hvertical_fail hhigh hsupport hY_lt

end CenterAreaLemma
