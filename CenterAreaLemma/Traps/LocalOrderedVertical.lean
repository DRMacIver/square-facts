import CenterAreaLemma.Traps.LocalOrderedAxis
import CenterAreaLemma.Traps.LocalPrepared
import CenterAreaLemma.Traps.LocalCornerBasics

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

/-- Geometric extraction needed by the ordered side vertical-contact branch.

From absence of a corner-square midpoint support witness, disjointness of
`S_B` and `S_C`, and clearance of `S_C` from the fixed square, extract the
oriented corner-square normal `(r,s)`, its oblique clearance from `S_A`, and the
full-separation inequality `(WH4)` against the ordered side normal of `S_B`. -/
theorem actual_rightLower_neCorner_side_ordered_vertical_contact_clearance_data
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
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hh : h = (1 + a + c) / 2)
    (hcarrier :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point c a)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-a) c)| ≤ (1 / 2 : ℝ)})
    (hcontact : h ≤ xCoord S_B.center)
    (hsupport :
      (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-a) c)) :
    ∃ r s : ℝ,
      0 ≤ r ∧ 0 ≤ s ∧ r ^ 2 + s ^ 2 = 1 ∧
        (1 / 2 : ℝ) + (|c * s - a * r| + (a * s + c * r)) / 2 ≤
          a * (xCoord S_B.center - xCoord S_C.center) +
            c * (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) ∧
        (1 / 2 : ℝ) ≤
          r * (xCoord S_C.center - (1 / 2 : ℝ)) +
            s * (heightAboveXAxis S_C.center - (1 / 2 : ℝ)) := by
  rcases actual_rightLower_neCorner_side_ordered_vertical_contact_corner_axis_data
      S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC hno_Csupport
      a c h ha0 hac hunit hh hcarrier with
    ⟨r, s, hr0, hs0, hunit_rs, hcarrierC, hC_axis₁, hC_axis₂, hclear⟩
  have hfull :=
    actual_rightLower_neCorner_side_ordered_vertical_contact_full_separation
      S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
      a c h r s ha0 hac hunit hh hcarrier hsupport
      hr0 hs0 hunit_rs hcarrierC hC_axis₁ hC_axis₂
  rcases hclear with hright | hrest
  · exact False.elim
      (actual_rightLower_neCorner_side_ordered_right_clearance_contradiction
        S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
        r s hr0 hs0 hunit_rs hright)
  · rcases hrest with htop | hcorner_clear
    · exact False.elim
        (actual_rightLower_neCorner_side_ordered_top_clearance_contradiction
          S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
          r s hr0 hs0 hunit_rs htop)
    · exact ⟨r, s, hr0, hs0, hunit_rs, hfull, hcorner_clear⟩

/-- Scalar vertical-contact certificate for the ordered wrong-half side branch.

This is Sublemma `wrong-half-coupled-vertical` after all geometric data has
been expressed in the coordinates
`C = (1/2 + ξ, 1/2 + ν)`. -/
theorem wrongHalf_ordered_vertical_contact_area_lower
    (X Y ξ ν a c r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hX_lt_two : X < 2)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hcenter_endpoint : (1 : ℝ) ≤ X / 2 + Y)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit_ac : a ^ 2 + c ^ 2 = 1)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hfull :
      (1 / 2 : ℝ) + (|c * s - a * r| + (a * s + c * r)) / 2 ≤
        a * X + c * Y)
    (hξ_lower : max 0 (((a + c) / 2) - X) ≤ ξ)
    (hν_lower : max 0 (Y - 1) ≤ ν)
    (hcorner : (1 / 2 : ℝ) ≤ r * ξ + s * ν) :
    (1 : ℝ) ≤ ((1 / 2 : ℝ) + ν) * X + ((1 / 2 : ℝ) + ξ) * Y := by
  by_cases hlarge : s * Y ≤ r * X
  · exact wrongHalf_vertical_easy_area_of_full_separation
      X Y ξ ν a c r s hX_nonneg hX_lt_two hY_nonneg hunit_dist
      hcenter_endpoint ha0 hac hunit_ac hr0 hs0 hunit_rs hfull hξ_lower
      hν_lower hcorner (Or.inl hlarge)
  have hrX_lt_sY : r * X < s * Y := lt_of_not_ge hlarge
  have hrX_le_sY : r * X ≤ s * Y := le_of_lt hrX_lt_sY
  have hs_pos : 0 < s := by
    by_contra hnot
    have hs_eq_zero : s = 0 := le_antisymm (le_of_not_gt hnot) hs0
    have hrX_nonneg : 0 ≤ r * X := mul_nonneg hr0 hX_nonneg
    nlinarith
  by_cases hXgeA : (a + c) / 2 ≤ X
  · exact wrongHalf_vertical_easy_area_of_full_separation
      X Y ξ ν a c r s hX_nonneg hX_lt_two hY_nonneg hunit_dist
      hcenter_endpoint ha0 hac hunit_ac hr0 hs0 hunit_rs hfull hξ_lower
      hν_lower hcorner
      (Or.inr (Or.inl ⟨hs_pos, hrX_le_sY, hXgeA⟩))
  have hX_lt_A : X < (a + c) / 2 := lt_of_not_ge hXgeA
  by_cases hXges : s ≤ X
  · exact wrongHalf_vertical_easy_area_of_full_separation
      X Y ξ ν a c r s hX_nonneg hX_lt_two hY_nonneg hunit_dist
      hcenter_endpoint ha0 hac hunit_ac hr0 hs0 hunit_rs hfull hξ_lower
      hν_lower hcorner
      (Or.inr (Or.inr (Or.inl ⟨hs_pos, hrX_le_sY, hXges⟩)))
  have hX_lt_s : X < s := lt_of_not_ge hXges
  by_cases hcircle :
      X * ((3 / 4 : ℝ) - X / s) ≤
        ((a + c) / 2 - (1 / 2 : ℝ)) * (1 - X / s)
  · exact wrongHalf_vertical_easy_area_of_full_separation
      X Y ξ ν a c r s hX_nonneg hX_lt_two hY_nonneg hunit_dist
      hcenter_endpoint ha0 hac hunit_ac hr0 hs0 hunit_rs hfull hξ_lower
      hν_lower hcorner
      (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hs_pos, hrX_le_sY, hX_lt_s, le_of_lt hX_lt_A, hcircle⟩))))
  by_cases haxis : a = 0 ∧ c = 1
  · have hX_le_half : X ≤ (1 / 2 : ℝ) := by
      rcases haxis with ⟨ha_eq, hc_eq⟩
      subst a
      subst c
      simpa using le_of_lt hX_lt_A
    exact wrongHalf_vertical_easy_area_of_full_separation
      X Y ξ ν a c r s hX_nonneg hX_lt_two hY_nonneg hunit_dist
      hcenter_endpoint ha0 hac hunit_ac hr0 hs0 hunit_rs hfull hξ_lower
      hν_lower hcorner
      (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨haxis.1, haxis.2, hs_pos, hrX_le_sY, hX_le_half, hX_lt_s⟩))))
  exact wrongHalf_ordered_vertical_contact_positive_width_area_lower
    X Y ξ ν a c r s hX_nonneg hX_lt_two hY_nonneg hunit_dist
    hcenter_endpoint ha0 hac hunit_ac hr0 hs0 hunit_rs hfull hξ_lower
    hν_lower hcorner hs_pos hrX_le_sY hX_lt_s hX_lt_A hcircle haxis

/-- Area lower bound for the ordered side-support branch with vertical
clearance of `S_B` from the fixed square.

This is the actual-square form of the wrong-half vertical-contact algebra:
after extracting the full separation inequality and the northeast oblique
clearance data for `S_C`, the scalar proof should give `D ≥ 1`. -/
theorem actual_rightLower_neCorner_side_ordered_vertical_contact_area_lower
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
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hh : h = (1 + a + c) / 2)
    (hcarrier :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point c a)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-a) c)| ≤ (1 / 2 : ℝ)})
    (hcontact : h ≤ xCoord S_B.center)
    (hsupport :
      (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-a) c)) :
    (1 : ℝ) ≤ signedDoubleArea origin S_B.center S_C.center := by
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
    ⟨_hβ, hη_low, hη0, hγ_half, hζ_half, _hcorner,
      hX_nonneg, hY_nonneg, hunit_dist, _hDlt_beta, _hDlt_corner,
      _hnarrow, _hY_gt, hX_lt, hendpoint⟩
  rcases actual_rightLower_neCorner_side_ordered_vertical_contact_clearance_data
      S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC hno_Csupport
      a c h ha0 hac hunit hh hcarrier hcontact hsupport with
    ⟨r, s, hr0, hs0, hunit_rs, hfull_raw, hcorner_raw⟩
  have hfull :
      (1 / 2 : ℝ) + (|c * s - a * r| + (a * s + c * r)) / 2 ≤
        a * X + c * Y := by
    simpa [X, Y, β, η, γ, ζ] using hfull_raw
  have hcorner_clear :
      (1 / 2 : ℝ) ≤ r * ξ + s * ν := by
    simpa [ξ, ν, γ, ζ] using hcorner_raw
  have hξ_lower : max 0 (((a + c) / 2) - X) ≤ ξ := by
    apply max_le
    · dsimp [ξ]
      linarith
    · dsimp [ξ, X, β, γ]
      rw [hh] at hcontact
      linarith
  have hν_lower : max 0 (Y - 1) ≤ ν := by
    apply max_le
    · dsimp [ν]
      linarith
    · dsimp [ν, Y, η, ζ]
      linarith
  have harea_scalar :
      (1 : ℝ) ≤ ((1 / 2 : ℝ) + ν) * X + ((1 / 2 : ℝ) + ξ) * Y :=
    wrongHalf_ordered_vertical_contact_area_lower X Y ξ ν a c r s
      hX_nonneg (by linarith) hY_nonneg hunit_dist hendpoint
      ha0 hac hunit hr0 hs0 hunit_rs hfull hξ_lower hν_lower hcorner_clear
  have hdet_eq :
      signedDoubleArea origin S_B.center S_C.center =
        ((1 / 2 : ℝ) + ν) * X + ((1 / 2 : ℝ) + ξ) * Y := by
    dsimp [β, η, γ, ζ, X, Y, ξ, ν, signedDoubleArea, origin, xCoord,
      heightAboveXAxis]
    ring
  rwa [hdet_eq]

/-- Ordered side-support branch with vertical clearance of `S_B` from the
fixed square.  This is the contradiction wrapper around the wrong-half
vertical-contact area lower bound. -/
theorem actual_rightLower_neCorner_side_ordered_vertical_contact_contradiction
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
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hh : h = (1 + a + c) / 2)
    (hcarrier :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point c a)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-a) c)| ≤ (1 / 2 : ℝ)})
    (hcontact : h ≤ xCoord S_B.center)
    (hsupport :
      (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-a) c)) :
    False := by
  have hdet_ge :=
    actual_rightLower_neCorner_side_ordered_vertical_contact_area_lower
      S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC hno_Csupport
      a c h ha0 hac hunit hh hcarrier hcontact hsupport
  have hdet_lt :=
    signedDoubleArea_lt_one_of_pos_area_lt_half S_B.center S_C.center hpos harea
  exact not_lt_of_ge hdet_ge hdet_lt

end CenterAreaLemma
