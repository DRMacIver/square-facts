import CenterAreaLemma.Traps.LocalSteep
import CenterAreaLemma.Traps.LocalSetup
import CenterAreaLemma.Traps.LocalBasics
import CenterAreaLemma.Traps.LocalCornerBasics
import CenterAreaLemma.Traps.LocalLargeVertical
import CenterAreaLemma.Traps.MixedSideCorner

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

/-- Remaining side-support obligation after excluding the large-vertical
subcase.  The hypothesis `Y < 1` is what lets the midpoint support normal of
`S_B` be oriented northwest, after which the branch must split into ordered
and steep side normals and use the vertical/oblique wrong-half estimates. -/
theorem actual_rightLower_neCorner_side_small_vertical_support_contradiction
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
    (hY_lt :
      heightAboveXAxis S_C.center - heightAboveXAxis S_B.center < (1 : ℝ)) :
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
  have hunit_n := isSideNormalOf_coord_sq_sum S_B n hn
  have hX_lt_one : X < 1 := by linarith
  have hY_lt' : Y < 1 := by
    simpa [Y, η, ζ] using hY_lt
  have hsupport_coords :
      (1 : ℝ) ≤ -X * xCoord n + Y * heightAboveXAxis n := by
    have hinner := inner_sub_left_eq_coords S_B.center S_C.center n
    have hxdisp : xCoord S_C.center - xCoord S_B.center = -X := by
      dsimp [X, β, γ]
      ring
    have hydisp : heightAboveXAxis S_C.center - heightAboveXAxis S_B.center = Y := by
      dsimp [Y, η, ζ]
    rw [hinner, hxdisp, hydisp] at hsupport
    simpa [X, Y] using hsupport
  rcases adjacent_support_normal_points_northwest X Y
      (xCoord n) (heightAboveXAxis n)
      hX_nonneg hX_lt_one hY_nonneg hY_lt' hunit_n hsupport_coords with
    ⟨hnx_neg, hny_pos⟩
  let a : ℝ := -xCoord n
  let c : ℝ := heightAboveXAxis n
  have ha0 : 0 ≤ a := by
    dsimp [a]
    linarith
  have hc0 : 0 ≤ c := by
    dsimp [c]
    linarith
  have hunit : a ^ 2 + c ^ 2 = 1 := by
    dsimp [a, c]
    nlinarith
  have hn_eq : n = point (-a) c := by
    ext i
    fin_cases i <;> simp [a, c, point, xCoord, heightAboveXAxis]
  have hcarrier :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point c a)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-a) c)| ≤ (1 / 2 : ℝ)} :=
    side_normal_northwest_carrier_rep S_B n a c hn hn_eq hunit
  have hsupport' :
      (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-a) c) := by
    rwa [← hn_eq]
  by_cases hac : a ≤ c
  · exact actual_rightLower_neCorner_side_ordered_support_contradiction
      S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC hno_Csupport
      a c ha0 hac hunit hcarrier hsupport'
  · have hca : c < a := lt_of_not_ge hac
    exact actual_rightLower_neCorner_side_steep_support_contradiction
      S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC hno_Csupport
      a c ha0 hc0 hca hunit hcarrier hsupport' hY_lt

/-- Ordered southeast corner-support branch after the small-vertical
reduction.  This is the branch where the support normal of `S_C` is
represented as `(c,-a)` with `0 ≤ a ≤ c`; the remaining proof is the ordered
corner-clearance split. -/
theorem actual_rightLower_neCorner_corner_ordered_support_contradiction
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
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hcarrier :
      S_C.carrier =
        {P : Point |
          |inner ℝ (P - S_C.center) (point c (-a))| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_C.center) (point a c)| ≤ (1 / 2 : ℝ)})
    (hsupport :
      (1 : ℝ) ≤ c * (xCoord S_B.center - xCoord S_C.center) +
        a * (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center)) :
    False := by
  let h : ℝ := (1 + a + c) / 2
  by_cases htop : h ≤ heightAboveXAxis S_C.center
  · exact rightLower_neCorner_corner_horizontal_support_contradiction
      S_B.center S_C.center
      (disjoint_unit_squares_center_distance_ge_one S_B S_C hdisj.2.2)
      hnonobtuse hpos harea hB hC a c h ha0 hac hunit rfl htop hsupport
  · by_cases hoblique :
      (1 / 2 : ℝ) ≤
        a * (xCoord S_C.center - (1 / 2 : ℝ)) +
          c * (heightAboveXAxis S_C.center - (1 / 2 : ℝ))
    · exact rightLower_neCorner_corner_ordered_oblique_support_contradiction
        S_B.center S_C.center
        (disjoint_unit_squares_center_distance_ge_one S_B S_C hdisj.2.2)
        hnonobtuse hpos harea hB hC a c ha0 hac hunit hoblique hsupport
    · by_cases hright : h ≤ xCoord S_C.center
      · have hc0 : 0 ≤ c := le_trans ha0 hac
        exact rightLower_neCorner_corner_vertical_coordinate_contradiction
          S_B.center S_C.center
          (disjoint_unit_squares_center_distance_ge_one S_B S_C hdisj.2.2)
          hnonobtuse hpos harea hB hC a c h ha0 hc0 hunit rfl hright
      · by_cases hgamma_one : (1 : ℝ) ≤ xCoord S_C.center
        · exact rightLower_neCorner_corner_gamma_ge_one_contradiction
            S_B.center S_C.center
            (disjoint_unit_squares_center_distance_ge_one S_B S_C hdisj.2.2)
            hnonobtuse hpos harea hB hC hgamma_one
        · have hgamma_lt_one : xCoord S_C.center < (1 : ℝ) :=
            lt_of_not_ge hgamma_one
          have hoblique_fail :
              a * (xCoord S_C.center - (1 / 2 : ℝ)) +
                  c * (heightAboveXAxis S_C.center - (1 / 2 : ℝ)) <
                (1 / 2 : ℝ) :=
            lt_of_not_ge hoblique
          exact corner_ordered_no_right_or_oblique_clearance_contradiction
            S_A S_C hA hdisj.2.1 hC a c ha0 hac hunit hcarrier
            hgamma_lt_one hoblique_fail

/-- Steep southeast corner-support branch after the small-vertical reduction.
This is the branch `0 ≤ c < a`; the remaining proof is the steep
corner-clearance split, including the midpoint-interior argument that uses
absence of side support. -/
theorem actual_rightLower_neCorner_corner_steep_support_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (hno_Bsupport :
      ¬ ∃ n : Point,
        IsSideNormalOf S_B n ∧ 0 ≤ inner ℝ (S_C.center - S_B.center) n ∧
          (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) n)
    (a c : ℝ)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hc_pos : 0 < c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hcarrier :
      S_C.carrier =
        {P : Point |
          |inner ℝ (P - S_C.center) (point c (-a))| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_C.center) (point a c)| ≤ (1 / 2 : ℝ)})
    (hsupport :
      (1 : ℝ) ≤ c * (xCoord S_B.center - xCoord S_C.center) +
        a * (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center)) :
    (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center < (1 : ℝ)) →
    False := by
  intro hY_lt
  let β : ℝ := xCoord S_B.center
  let η : ℝ := heightAboveXAxis S_B.center
  let γ : ℝ := xCoord S_C.center
  let ζ : ℝ := heightAboveXAxis S_C.center
  let X : ℝ := β - γ
  let Y : ℝ := ζ - η
  let h : ℝ := (1 + a + c) / 2
  have hdist : 1 ≤ dist S_B.center S_C.center :=
    disjoint_unit_squares_center_distance_ge_one S_B S_C hdisj.2.2
  have hfacts :=
    rightLower_neCorner_center_facts S_B.center S_C.center hdist hnonobtuse
      hpos harea hB hC
  rcases hfacts with
    ⟨_hβ, _hη_low, _hη0, hγ_half, hζ_half, _hcorner,
      hX_nonneg, hY_nonneg, hunit_dist, _hDlt_beta, hDlt_corner,
      hnarrow, _hY_gt, _hX_lt, _hendpoint⟩
  have hY_lt_one : Y < 1 := by
    simpa [Y, η, ζ] using hY_lt
  by_cases htop : h ≤ heightAboveXAxis S_C.center
  · by_cases hright : h ≤ xCoord S_C.center
    · exact rightLower_neCorner_corner_vertical_coordinate_contradiction
        S_B.center S_C.center hdist hnonobtuse hpos harea hB hC
        a c h ha0 hc0 hunit rfl hright
    · by_cases hgamma_one : (1 : ℝ) ≤ γ
      · exact rightLower_neCorner_corner_gamma_ge_one_contradiction
          S_B.center S_C.center hdist hnonobtuse hpos harea hB hC
          (by simpa [γ] using hgamma_one)
      · by_cases hX_half : (1 / 2 : ℝ) ≤ X
        · have hend : 1 ≤ h * X + Y / 2 :=
            mixed_steep_corner_top_large_X_endpoint X Y a c h
              hX_half hY_nonneg hc0 hca hunit rfl
              (by simpa [X, Y, β, η, γ, ζ] using hsupport)
          have hζX : h * X ≤ ζ * X :=
            mul_le_mul_of_nonneg_right (by simpa [ζ] using htop) hX_nonneg
          have hγY : Y / 2 ≤ γ * Y := by
            calc
              Y / 2 = (1 / 2 : ℝ) * Y := by ring
              _ ≤ γ * Y := mul_le_mul_of_nonneg_right hγ_half hY_nonneg
          have hcorner_area : (1 : ℝ) ≤ ζ * X + γ * Y := by
            linarith
          exact rightLower_neCorner_corner_area_ge_contradiction
            S_B.center S_C.center hdist hnonobtuse hpos harea hB hC
            (by simpa [X, Y, β, η, γ, ζ] using hcorner_area)
        · exact corner_steep_top_small_X_midpoint_support_contradiction
            S_A S_B S_C hA hdisj.1 hdisj.2.2 hC hno_Bsupport
            a c h hc0 hca hunit rfl hcarrier
            (by simpa [ζ] using htop)
            (by simpa [γ] using lt_of_not_ge hright)
            (by simpa [γ] using lt_of_not_ge hgamma_one)
            (by simpa [X, β, γ] using lt_of_not_ge hX_half)
            (by simpa [Y, η, ζ] using hY_lt_one)
            (by simpa [X, β, γ] using hX_nonneg)
            (by simpa [Y, η, ζ] using hY_nonneg)
            (by simpa [X, Y, β, η, γ, ζ] using hunit_dist)
            (by simpa [X, Y, β, η, γ, ζ] using hnarrow)
            (by simpa [X, Y, β, η, γ, ζ] using hDlt_corner)
            (by simpa [X, Y, β, η, γ, ζ] using hsupport)
  · have htop_fail : heightAboveXAxis S_C.center < h := lt_of_not_ge htop
    by_cases hoblique :
        (1 / 2 : ℝ) ≤
          a * (xCoord S_C.center - (1 / 2 : ℝ)) +
            c * (heightAboveXAxis S_C.center - (1 / 2 : ℝ))
    · by_cases hright : h ≤ xCoord S_C.center
      · exact rightLower_neCorner_corner_vertical_coordinate_contradiction
          S_B.center S_C.center hdist hnonobtuse hpos harea hB hC
          a c h ha0 hc0 hunit rfl hright
      · by_cases hgamma_one : (1 : ℝ) ≤ γ
        · exact rightLower_neCorner_corner_gamma_ge_one_contradiction
            S_B.center S_C.center hdist hnonobtuse hpos harea hB hC
            (by simpa [γ] using hgamma_one)
        · have hcorner_area :
              1 ≤ ζ * X + γ * Y :=
            mixed_steep_corner_oblique_support_forces_area γ ζ X Y a c h
              hγ_half hζ_half hX_nonneg hY_nonneg hunit_dist hnarrow
              hY_lt_one hc0 hca hunit rfl
              (by simpa [ζ] using htop_fail)
              (by simpa [γ, ζ] using hoblique)
              (by simpa [X, Y, β, η, γ, ζ] using hsupport)
          exact rightLower_neCorner_corner_area_ge_contradiction
            S_B.center S_C.center hdist hnonobtuse hpos harea hB hC
            (by simpa [X, Y, β, η, γ, ζ] using hcorner_area)
    · have hoblique_fail :
          a * (xCoord S_C.center - (1 / 2 : ℝ)) +
              c * (heightAboveXAxis S_C.center - (1 / 2 : ℝ)) < (1 / 2 : ℝ) :=
        lt_of_not_ge hoblique
      exact corner_steep_no_top_or_oblique_clearance_contradiction
        S_A S_C hA hdisj.2.1 hC a c
        (lt_of_le_of_lt hc0 hca) hc_pos hca hunit hcarrier
        (by simpa [h] using htop_fail)
        hoblique_fail

/-- Remaining corner-support obligation after excluding the large-vertical
subcase.  With `Y < 1`, the support normal of `S_C` points southeast; the
remaining proof is the corner-clearance case split adapted from the mixed
side/corner branch using the wrong-half point-level contradictions above. -/
theorem actual_rightLower_neCorner_corner_small_vertical_support_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (hno_Bsupport :
      ¬ ∃ n : Point,
        IsSideNormalOf S_B n ∧ 0 ≤ inner ℝ (S_C.center - S_B.center) n ∧
          (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) n)
    (n : Point)
    (hn : IsSideNormalOf S_C n)
    (_hface : 0 ≤ inner ℝ (S_B.center - S_C.center) n)
    (hsupport : (1 : ℝ) ≤ inner ℝ (S_B.center - S_C.center) n)
    (hY_lt :
      heightAboveXAxis S_C.center - heightAboveXAxis S_B.center < (1 : ℝ)) :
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
  have hunit_n := isSideNormalOf_coord_sq_sum S_C n hn
  have hX_lt_one : X < 1 := by linarith
  have hY_lt' : Y < 1 := by
    simpa [Y, η, ζ] using hY_lt
  have hsupport_coords :
      (1 : ℝ) ≤ X * xCoord n - Y * heightAboveXAxis n := by
    have hinner := inner_sub_left_eq_coords S_C.center S_B.center n
    have hxdisp : xCoord S_B.center - xCoord S_C.center = X := by
      dsimp [X, β, γ]
    have hydisp : heightAboveXAxis S_B.center - heightAboveXAxis S_C.center = -Y := by
      dsimp [Y, η, ζ]
      ring
    rw [hinner, hxdisp, hydisp] at hsupport
    simpa [sub_eq_add_neg] using hsupport
  rcases support_normal_points_southeast X Y
      (xCoord n) (heightAboveXAxis n)
      hX_nonneg hX_lt_one hY_nonneg hY_lt' hunit_n hsupport_coords with
    ⟨hnx_pos, hny_neg⟩
  let c : ℝ := xCoord n
  let a : ℝ := -heightAboveXAxis n
  have hc0 : 0 ≤ c := by
    dsimp [c]
    linarith
  have ha0 : 0 ≤ a := by
    dsimp [a]
    linarith
  have hunit : a ^ 2 + c ^ 2 = 1 := by
    dsimp [a, c]
    nlinarith
  have hn_eq : n = point c (-a) := by
    ext i
    fin_cases i <;> simp [a, c, point, xCoord, heightAboveXAxis]
  have hcarrier :
      S_C.carrier =
        {P : Point |
          |inner ℝ (P - S_C.center) (point c (-a))| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_C.center) (point a c)| ≤ (1 / 2 : ℝ)} :=
    side_normal_southeast_carrier_rep S_C n a c hn hn_eq hunit
  have hsupport' :
      1 ≤ c * X + a * Y := by
    dsimp [a, c]
    nlinarith
  by_cases hac : a ≤ c
  · exact actual_rightLower_neCorner_corner_ordered_support_contradiction
      S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
      a c ha0 hac hunit hcarrier
      (by simpa [X, Y, β, η, γ, ζ] using hsupport')
  · have hca : c < a := lt_of_not_ge hac
    exact actual_rightLower_neCorner_corner_steep_support_contradiction
      S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC hno_Bsupport
      a c ha0 hc0 (by simpa [c] using hnx_pos) hca hunit hcarrier
      (by simpa [X, Y, β, η, γ, ζ] using hsupport')
      hY_lt

end CenterAreaLemma
