import CenterAreaLemma.Traps.LocalOrderedVertical

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

/-- Geometric extraction needed by the ordered side oblique-contact branch.

This is the oblique-contact analogue of
`actual_rightLower_neCorner_side_ordered_vertical_contact_clearance_data`.
It should extract the oriented corner-square normal `(r,s)`, its northeast
clearance from `S_A`, and the full-separation inequality `(WH4)`; unlike the
vertical branch, the contact hypothesis is only used later to derive the
scalar oblique clearance inequality `1 / 2 - (cX-aY) ≤ cξ+aν`. -/
theorem actual_rightLower_neCorner_side_ordered_oblique_contact_clearance_data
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

/-- Area lower bound for the ordered side-support branch with oblique
clearance of `S_B` from the fixed square.

This is the actual-square form of the wrong-half oblique-contact algebra:
after extracting the full separation inequality and the northeast oblique
clearance data for `S_C`, the scalar proof should give `D ≥ 1`. -/
theorem actual_rightLower_neCorner_side_ordered_oblique_contact_area_lower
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
    (hcontact :
      h ≤ xCoord S_B.center * c + heightAboveXAxis S_B.center * a)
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
      hnarrow, hY_gt, hX_lt, hendpoint⟩
  rcases actual_rightLower_neCorner_side_ordered_oblique_contact_clearance_data
      S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC hno_Csupport
      a c h ha0 hac hunit hh hcarrier hsupport with
    ⟨r, s, hr0, hs0, hunit_rs, hfull_raw, hcorner_raw⟩
  have hfull :
      (1 / 2 : ℝ) + (|c * s - a * r| + (a * s + c * r)) / 2 ≤
        a * X + c * Y := by
    simpa [X, Y, β, η, γ, ζ] using hfull_raw
  have hcorner_clear :
      (1 / 2 : ℝ) ≤ r * ξ + s * ν := by
    simpa [ξ, ν, γ, ζ] using hcorner_raw
  have hξ_nonneg : 0 ≤ ξ := by
    dsimp [ξ, γ]
    linarith
  have hξ_X_lower : (1 / 2 : ℝ) ≤ ξ + X := by
    dsimp [ξ, X, β, γ]
    linarith
  have hν_lower : max 0 (Y - 1) ≤ ν := by
    apply max_le
    · dsimp [ν]
      linarith
    · dsimp [ν, Y, η, ζ]
      linarith
  have hν_upper : ν ≤ Y - (1 / 2 : ℝ) := by
    dsimp [ν, Y, η, ζ]
    linarith
  have hoblique_clear :
      (1 / 2 : ℝ) - (c * X - a * Y) ≤ c * ξ + a * ν := by
    have hcontact_coords : h ≤ β * c + η * a := by
      simpa [β, η] using hcontact
    rw [hh] at hcontact_coords
    have hsum_ge :
        (1 / 2 : ℝ) ≤ c * ξ + a * ν + (c * X - a * Y) := by
      have hsum_eq :
          c * ξ + a * ν + (c * X - a * Y) =
            β * c + η * a - (a + c) / 2 := by
        dsimp [β, η, γ, ζ, X, Y, ξ, ν]
        ring
      rw [hsum_eq]
      linarith
    linarith
  have harea_scalar :
      (1 : ℝ) ≤ ((1 / 2 : ℝ) + ν) * X + ((1 / 2 : ℝ) + ξ) * Y :=
    wrongHalf_ordered_oblique_contact_area_lower X Y ξ ν a c r s
      hX_nonneg hY_nonneg hunit_dist hendpoint hnarrow hY_gt hX_lt
      hξ_nonneg hξ_X_lower hν_lower hν_upper ha0 hac hunit hr0 hs0 hunit_rs hfull
      hoblique_clear hcorner_clear
  have hdet_eq :
      signedDoubleArea origin S_B.center S_C.center =
        ((1 / 2 : ℝ) + ν) * X + ((1 / 2 : ℝ) + ξ) * Y := by
    dsimp [β, η, γ, ζ, X, Y, ξ, ν, signedDoubleArea, origin, xCoord,
      heightAboveXAxis]
    ring
  rwa [hdet_eq]

/-- Ordered side-support branch with oblique clearance of `S_B` from the fixed
square.  This is the contradiction wrapper around the wrong-half oblique
contact area lower bound. -/
theorem actual_rightLower_neCorner_side_ordered_oblique_contact_contradiction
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
    (hcontact :
      h ≤ xCoord S_B.center * c + heightAboveXAxis S_B.center * a)
    (hsupport :
      (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-a) c)) :
    False := by
  have hdet_ge :=
    actual_rightLower_neCorner_side_ordered_oblique_contact_area_lower
      S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC hno_Csupport
      a c h ha0 hac hunit hh hcarrier hcontact hsupport
  have hdet_lt :=
    signedDoubleArea_lt_one_of_pos_area_lt_half S_B.center S_C.center hpos harea
  exact not_lt_of_ge hdet_ge hdet_lt

/-- Ordered northwest side-support branch after the small-vertical reduction.

This is the branch where the midpoint support normal of `S_B` is represented
as `(-a,c)` with `0 ≤ a ≤ c`.  The remaining work is to split the clearance of
`S_B` from the fixed square, establish the full-separation inequality from
the non-separating `S_C` axes, and invoke the vertical/oblique wrong-half
scalar estimates. -/
theorem actual_rightLower_neCorner_side_ordered_support_contradiction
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
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hcarrier :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point c a)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-a) c)| ≤ (1 / 2 : ℝ)})
    (hsupport :
      (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-a) c)) :
    False := by
  let h : ℝ := (1 + a + c) / 2
  have hclear :=
    rightLower_side_ordered_clearance_of_disjoint
      S_A S_B hA hdisj.1 hB a c ha0 hac hunit hcarrier
  dsimp at hclear
  rcases hclear with hvertical | hoblique
  · exact actual_rightLower_neCorner_side_ordered_vertical_contact_contradiction
      S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC hno_Csupport
      a c h ha0 hac hunit rfl hcarrier hvertical hsupport
  · exact actual_rightLower_neCorner_side_ordered_oblique_contact_contradiction
      S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC hno_Csupport
      a c h ha0 hac hunit rfl hcarrier hoblique hsupport

end CenterAreaLemma
