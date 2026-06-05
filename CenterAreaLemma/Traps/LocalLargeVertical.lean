import CenterAreaLemma.Traps.LocalPrepared
import CenterAreaLemma.Traps.LocalFrame
import CenterAreaLemma.Traps.LocalLargeVerticalAxis
import CenterAreaLemma.Traps.LocalLargeVerticalBothNonaxis
import CenterAreaLemma.Traps.LocalLargeVerticalNonaxis
import CenterAreaLemma.Traps.LocalLargeVerticalCorner

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

/-- Remaining both-support large-vertical obligation after excluding the
vertical top side of the right-side square. -/
theorem actual_rightLower_neCorner_both_large_vertical_nonaxis_support_contradiction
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
    (hnB_x_ne : xCoord nB ≠ 0)
    (nC : Point)
    (hnC : IsSideNormalOf S_C nC)
    (hfaceC : 0 ≤ inner ℝ (S_B.center - S_C.center) nC)
    (hsupportC : (1 : ℝ) ≤ inner ℝ (S_B.center - S_C.center) nC)
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) :
    False := by
  by_cases hnB_x_neg : xCoord nB < 0
  · exact
      actual_rightLower_neCorner_both_large_vertical_nonaxis_xneg_support_contradiction
        S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
        nB hnB hfaceB hsupportB hnB_x_neg nC hnC hfaceC hsupportC hY_large
  · have hnB_x_nonneg : 0 ≤ xCoord nB := le_of_not_gt hnB_x_neg
    have hnB_x_pos : 0 < xCoord nB :=
      lt_of_le_of_ne hnB_x_nonneg (Ne.symm hnB_x_ne)
    exact
      actual_rightLower_neCorner_both_large_vertical_nonaxis_xpos_support_contradiction
        S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
        nB hnB hfaceB hsupportB hnB_x_pos nC hnC hfaceC hsupportC hY_large

/-- Remaining actual-square obligation when both moving squares have midpoint
support witnesses in the large-vertical subcase. -/
theorem actual_rightLower_neCorner_both_large_vertical_support_contradiction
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
  by_cases hnx_zero : xCoord nB = 0
  · have hunit_n := isSideNormalOf_coord_sq_sum S_B nB hnB
    have hY_ge_one : (1 : ℝ) ≤ Y := by
      simpa [Y, η, ζ] using hY_large
    have hsupport_coords :
        (1 : ℝ) ≤ Y * heightAboveXAxis nB := by
      have hinner := inner_sub_left_eq_coords S_B.center S_C.center nB
      have hxdisp : xCoord S_C.center - xCoord S_B.center = -X := by
        dsimp [X, β, γ]
        ring
      have hydisp :
          heightAboveXAxis S_C.center - heightAboveXAxis S_B.center = Y := by
        dsimp [Y, η, ζ]
      rw [hinner, hxdisp, hydisp] at hsupportB
      simpa [X, Y, hnx_zero] using hsupportB
    have hny_pos : 0 < heightAboveXAxis nB := by
      by_contra hnot
      have hny_nonpos : heightAboveXAxis nB ≤ 0 := le_of_not_gt hnot
      have hprod_nonpos : Y * heightAboveXAxis nB ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) hny_nonpos
      linarith
    have hny_eq : heightAboveXAxis nB = 1 := by
      have hsq : heightAboveXAxis nB ^ 2 = (1 : ℝ) ^ 2 := by
        have hsq' : heightAboveXAxis nB ^ 2 = (1 : ℝ) := by
          simpa [hnx_zero] using hunit_n
        simpa using hsq'
      exact (sq_eq_sq₀ (le_of_lt hny_pos) (by norm_num : (0 : ℝ) ≤ 1)).mp hsq
    have hnB_eq : nB = point 0 1 := by
      ext i
      fin_cases i
      · change xCoord nB = 0
        exact hnx_zero
      · change heightAboveXAxis nB = 1
        exact hny_eq
    exact actual_rightLower_neCorner_side_large_vertical_axis_support_contradiction
      S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC nB hnB hnB_eq hY_large
  · exact actual_rightLower_neCorner_both_large_vertical_nonaxis_support_contradiction
      S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
      nB hnB hfaceB hsupportB hnx_zero nC hnC hfaceC hsupportC hY_large

/-- Remaining side-support obligation in the large-vertical subcase.

This contains the axis-aligned upper-side boundary case from `proof.tex`, and
any non-axis-aligned side-support alternatives that do not require the
`Y < 1` orientation lemma. -/
theorem actual_rightLower_neCorner_side_large_vertical_support_contradiction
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
    (n : Point)
    (hn : IsSideNormalOf S_B n)
    (_hface : 0 ≤ inner ℝ (S_C.center - S_B.center) n)
    (hsupport : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) n)
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) :
    False := by
  let β : ℝ := xCoord S_B.center
  let η : ℝ := heightAboveXAxis S_B.center
  let γ : ℝ := xCoord S_C.center
  let ζ : ℝ := heightAboveXAxis S_C.center
  let X : ℝ := β - γ
  let Y : ℝ := ζ - η
  by_cases hnx_zero : xCoord n = 0
  · have hunit_n := isSideNormalOf_coord_sq_sum S_B n hn
    have hY_ge_one : (1 : ℝ) ≤ Y := by
      simpa [Y, η, ζ] using hY_large
    have hsupport_coords :
        (1 : ℝ) ≤ Y * heightAboveXAxis n := by
      have hinner := inner_sub_left_eq_coords S_B.center S_C.center n
      have hxdisp : xCoord S_C.center - xCoord S_B.center = -X := by
        dsimp [X, β, γ]
        ring
      have hydisp :
          heightAboveXAxis S_C.center - heightAboveXAxis S_B.center = Y := by
        dsimp [Y, η, ζ]
      rw [hinner, hxdisp, hydisp] at hsupport
      simpa [X, Y, hnx_zero] using hsupport
    have hny_pos : 0 < heightAboveXAxis n := by
      by_contra hnot
      have hny_nonpos : heightAboveXAxis n ≤ 0 := le_of_not_gt hnot
      have hprod_nonpos : Y * heightAboveXAxis n ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) hny_nonpos
      linarith
    have hny_eq : heightAboveXAxis n = 1 := by
      have hsq : heightAboveXAxis n ^ 2 = (1 : ℝ) ^ 2 := by
        have hsq' : heightAboveXAxis n ^ 2 = (1 : ℝ) := by
          simpa [hnx_zero] using hunit_n
        simpa using hsq'
      exact (sq_eq_sq₀ (le_of_lt hny_pos) (by norm_num : (0 : ℝ) ≤ 1)).mp hsq
    have _hn_eq : n = point 0 1 := by
      ext i
      fin_cases i
      · change xCoord n = 0
        exact hnx_zero
      · change heightAboveXAxis n = 1
        exact hny_eq
    exact actual_rightLower_neCorner_side_large_vertical_axis_support_contradiction
      S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC n hn _hn_eq hY_large
  · exact actual_rightLower_neCorner_side_large_vertical_nonaxis_support_contradiction
      S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC hno_Csupport
      n hn _hface hsupport hnx_zero hY_large

end CenterAreaLemma
