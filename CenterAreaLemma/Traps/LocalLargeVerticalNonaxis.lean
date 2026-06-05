import CenterAreaLemma.Traps.LocalPrepared
import CenterAreaLemma.Traps.LocalFrame
import CenterAreaLemma.Traps.LocalLargeVerticalNonaxisNW
import CenterAreaLemma.Traps.LocalLargeVerticalNonaxisNE
import CenterAreaLemma.Traps.LocalLargeVerticalNonaxisSE

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

/-- Large-vertical non-axis side-support branch when the supporting normal of
`S_B` points northeast.  This branch cannot use the northwest side-frame
normalization directly and needs a separate support-side argument. -/
theorem actual_rightLower_neCorner_side_large_vertical_nonaxis_xpos_support_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (n : Point)
    (hn : IsSideNormalOf S_B n)
    (hface : 0 ≤ inner ℝ (S_C.center - S_B.center) n)
    (hsupport : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) n)
    (hnx_pos : 0 < xCoord n)
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) :
    False := by
  by_cases hny_nonneg : 0 ≤ heightAboveXAxis n
  · exact
      large_vertical_nonaxis_ne_support_contradiction
        S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC n hn hface
        hsupport hnx_pos hny_nonneg hY_large
  · have hny_neg : heightAboveXAxis n < 0 := lt_of_not_ge hny_nonneg
    let a : ℝ := -heightAboveXAxis n
    let c : ℝ := xCoord n
    have hunit_n := isSideNormalOf_coord_sq_sum S_B n hn
    have ha0 : 0 ≤ a := by
      dsimp [a]
      linarith
    have hc0 : 0 ≤ c := by
      dsimp [c]
      linarith
    have hunit : a ^ 2 + c ^ 2 = 1 := by
      dsimp [a, c]
      nlinarith
    have hn_eq : n = point c (-a) := by
      ext i
      fin_cases i <;> simp [a, c, point, xCoord, heightAboveXAxis]
    have hcarrier :
        S_B.carrier =
          {P : Point |
            |inner ℝ (P - S_B.center) (point c (-a))| ≤ (1 / 2 : ℝ) ∧
              |inner ℝ (P - S_B.center) (point a c)| ≤ (1 / 2 : ℝ)} :=
      side_normal_southeast_carrier_rep S_B n a c hn hn_eq hunit
    have hface' : 0 ≤ inner ℝ (S_C.center - S_B.center) (point c (-a)) := by
      rwa [← hn_eq]
    have hsupport' :
        (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point c (-a)) := by
      rwa [← hn_eq]
    exact
      large_vertical_nonaxis_se_support_contradiction
        S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC a c ha0 hc0
        (by simpa [c] using hnx_pos) hunit hcarrier hface' hsupport'
        hY_large

/-- Large-vertical side-support branch when the supporting side of `S_B` is
not the vertical top side.

The support normal is still arbitrary except for `xCoord n ≠ 0`; this isolates
the non-axis-aligned large-vertical obligation from the axis boundary case. -/
theorem actual_rightLower_neCorner_side_large_vertical_nonaxis_support_contradiction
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
    (hface : 0 ≤ inner ℝ (S_C.center - S_B.center) n)
    (hsupport : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) n)
    (hnx_ne : xCoord n ≠ 0)
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) :
    False := by
  by_cases hnx_neg : xCoord n < 0
  · exact
      actual_rightLower_neCorner_side_large_vertical_nonaxis_xneg_support_contradiction
        S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC hno_Csupport
        n hn hface hsupport hnx_neg hY_large
  · have hnx_nonneg : 0 ≤ xCoord n := le_of_not_gt hnx_neg
    have hnx_pos : 0 < xCoord n := lt_of_le_of_ne hnx_nonneg (Ne.symm hnx_ne)
    exact
      actual_rightLower_neCorner_side_large_vertical_nonaxis_xpos_support_contradiction
        S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC n hn hface
        hsupport hnx_pos hY_large

end CenterAreaLemma
