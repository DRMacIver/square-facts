import CenterAreaLemma.Traps.LocalPrepared
import CenterAreaLemma.Traps.LocalFrame

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

/-- Large-vertical non-axis side-support branch for a southeast support normal
`(c,-a)`. -/
theorem large_vertical_nonaxis_se_support_contradiction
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
    (hcarrier :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point c (-a))| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point a c)| ≤ (1 / 2 : ℝ)})
    (hface : 0 ≤ inner ℝ (S_C.center - S_B.center) (point c (-a)))
    (hsupport : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point c (-a)))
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
    rw [hinner, hxdisp, hydisp] at hsupport
    simp [point, xCoord, heightAboveXAxis] at hsupport
    nlinarith
  have hnonneg : 0 ≤ c * X + a * Y :=
    add_nonneg (mul_nonneg hc0 hX_nonneg) (mul_nonneg ha0 hY_nonneg)
  linarith

end CenterAreaLemma
