import CenterAreaLemma.Traps.LocalSmallVertical

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

/-- Remaining actual-square obligation when the midpoint obstruction is
witnessed by the right-side square.

Informally, this branch must extract the northwest side normal of `S_B`,
split the clearance of `S_B` from the fixed square into vertical/oblique
contact, use the corner-square non-separation alternatives to obtain `(WH4)`,
and then invoke the vertical or oblique wrong-half scalar estimates. -/
theorem actual_rightLower_neCorner_side_midpoint_support_contradiction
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
    (hsupport : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) n) :
    False := by
  by_cases hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center
  · exact actual_rightLower_neCorner_side_large_vertical_support_contradiction
      S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC hno_Csupport
      n hn _hface hsupport hY_large
  · exact actual_rightLower_neCorner_side_small_vertical_support_contradiction
      S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC hno_Csupport
      n hn _hface hsupport
      (lt_of_not_ge hY_large)

/-- Both-support small-vertical branch with ordered `S_B` and ordered `S_C`
support normals. -/
theorem actual_rightLower_neCorner_both_small_vertical_ordered_ordered_contradiction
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
    (haB_le_cB : aB ≤ cB)
    (hunitB : aB ^ 2 + cB ^ 2 = 1)
    (hcarrierB :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point cB aB)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-aB) cB)| ≤ (1 / 2 : ℝ)})
    (hsupportB :
      (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-aB) cB))
    (haC0 : 0 ≤ aC)
    (haC_le_cC : aC ≤ cC)
    (hunitC : aC ^ 2 + cC ^ 2 = 1)
    (hcarrierC :
      S_C.carrier =
        {P : Point |
          |inner ℝ (P - S_C.center) (point cC (-aC))| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_C.center) (point aC cC)| ≤ (1 / 2 : ℝ)})
    (hsupportC :
      (1 : ℝ) ≤ cC * (xCoord S_B.center - xCoord S_C.center) +
        aC * (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center)) :
    False := by
  exact actual_rightLower_neCorner_corner_ordered_support_contradiction
    S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
    aC cC haC0 haC_le_cC hunitC hcarrierC hsupportC

/-- A steep southeast corner normal cannot have top clearance in the small
vertical branch.

Indeed `0 < c < a` and `a^2+c^2=1` imply `1 < a+c`, hence
`1 < (1+a+c)/2`.  Top clearance gives `1 < ζ`, while `η ≤ 0` gives
`ζ ≤ Y = ζ-η`, contradicting `Y < 1`. -/
theorem wrongHalf_steepC_top_small_vertical_impossible
    (ζ Y aC cC h : ℝ)
    (hcC_pos : 0 < cC)
    (hcC_lt_aC : cC < aC)
    (hunitC : aC ^ 2 + cC ^ 2 = 1)
    (hh : h = (1 + aC + cC) / 2)
    (htop : h ≤ ζ)
    (hY_ge_zeta : ζ ≤ Y)
    (hY_lt : Y < (1 : ℝ)) :
    False := by
  have haC_pos : 0 < aC := lt_trans hcC_pos hcC_lt_aC
  have hsum_pos : 0 < aC + cC := by linarith
  have hsum_sq_gt_one : (1 : ℝ) < (aC + cC) ^ 2 := by
    nlinarith [hunitC, mul_pos haC_pos hcC_pos]
  have hsum_gt_one : (1 : ℝ) < aC + cC := by
    by_contra hnot
    have hsum_le_one : aC + cC ≤ (1 : ℝ) := le_of_not_gt hnot
    have habs_le_one : |aC + cC| ≤ (1 : ℝ) :=
      abs_le.mpr ⟨by linarith, hsum_le_one⟩
    have habs_le_abs_one : |aC + cC| ≤ |(1 : ℝ)| := by
      simpa using habs_le_one
    have hsq_le_one : (aC + cC) ^ 2 ≤ (1 : ℝ) ^ 2 :=
      sq_le_sq.mpr habs_le_abs_one
    nlinarith
  have h_gt_one : (1 : ℝ) < h := by
    rw [hh]
    linarith
  have hY_gt_one : (1 : ℝ) < Y :=
    lt_of_lt_of_le (lt_of_lt_of_le h_gt_one htop) hY_ge_zeta
  exact not_lt_of_ge (le_of_lt hY_gt_one) hY_lt

/-- The genuinely new both-support steep-corner subcase.

This is the only branch of the steep `S_C` clearance split where the existing
corner proof used absence of `S_B` support: `S_C` has top clearance, does not
have right clearance, its center is still left of `x = 1`, and the horizontal
displacement satisfies `X < 1/2`. -/
theorem actual_rightLower_neCorner_both_steepC_top_small_X_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (aB cB aC cC hCtop : ℝ)
    (haB0 : 0 ≤ aB)
    (hcB0 : 0 ≤ cB)
    (hunitB : aB ^ 2 + cB ^ 2 = 1)
    (hcarrierB :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point cB aB)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-aB) cB)| ≤ (1 / 2 : ℝ)})
    (hsupportB :
      (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-aB) cB))
    (haC0 : 0 ≤ aC)
    (hcC0 : 0 ≤ cC)
    (hcC_pos : 0 < cC)
    (hcC_lt_aC : cC < aC)
    (hunitC : aC ^ 2 + cC ^ 2 = 1)
    (hhCtop : hCtop = (1 + aC + cC) / 2)
    (hcarrierC :
      S_C.carrier =
        {P : Point |
          |inner ℝ (P - S_C.center) (point cC (-aC))| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_C.center) (point aC cC)| ≤ (1 / 2 : ℝ)})
    (hsupportC :
      (1 : ℝ) ≤ cC * (xCoord S_B.center - xCoord S_C.center) +
        aC * (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center))
    (htop : hCtop ≤ heightAboveXAxis S_C.center)
    (hright_fail : xCoord S_C.center < hCtop)
    (hgamma_lt_one : xCoord S_C.center < (1 : ℝ))
    (hX_lt_half :
      xCoord S_B.center - xCoord S_C.center < (1 / 2 : ℝ))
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
    ⟨_hβ, _hη_low, hη0, _hγ_half, _hζ_half, _hcorner,
      _hX_nonneg, _hY_nonneg, _hunit_dist, _hDlt_beta, _hDlt_corner,
      _hnarrow, _hY_gt, _hX_lt, _hendpoint⟩
  exact wrongHalf_steepC_top_small_vertical_impossible ζ Y aC cC hCtop
    hcC_pos hcC_lt_aC hunitC hhCtop
    (by simpa [ζ] using htop)
    (by
      dsimp [Y, η, ζ]
      linarith [hη0])
    (by simpa [Y, η, ζ] using hY_lt)

/-- Common clearance split for both-support branches with steep `S_C`.

The non-top or large-`X` branches are the existing steep corner-support
arguments.  The apparent top-clearance/small-`X` branch is impossible in the
small-vertical regime because steep top clearance forces `Y > 1`. -/
theorem actual_rightLower_neCorner_both_small_vertical_steepC_contradiction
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
    (hcB0 : 0 ≤ cB)
    (hunitB : aB ^ 2 + cB ^ 2 = 1)
    (hcarrierB :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point cB aB)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-aB) cB)| ≤ (1 / 2 : ℝ)})
    (hsupportB :
      (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-aB) cB))
    (haC0 : 0 ≤ aC)
    (hcC0 : 0 ≤ cC)
    (hcC_pos : 0 < cC)
    (hcC_lt_aC : cC < aC)
    (hunitC : aC ^ 2 + cC ^ 2 = 1)
    (hcarrierC :
      S_C.carrier =
        {P : Point |
          |inner ℝ (P - S_C.center) (point cC (-aC))| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_C.center) (point aC cC)| ≤ (1 / 2 : ℝ)})
    (hsupportC :
      (1 : ℝ) ≤ cC * (xCoord S_B.center - xCoord S_C.center) +
        aC * (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center))
    (hY_lt :
      heightAboveXAxis S_C.center - heightAboveXAxis S_B.center < (1 : ℝ)) :
    False := by
  let β : ℝ := xCoord S_B.center
  let η : ℝ := heightAboveXAxis S_B.center
  let γ : ℝ := xCoord S_C.center
  let ζ : ℝ := heightAboveXAxis S_C.center
  let X : ℝ := β - γ
  let Y : ℝ := ζ - η
  let h : ℝ := (1 + aC + cC) / 2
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
        aC cC h haC0 hcC0 hunitC rfl hright
    · by_cases hgamma_one : (1 : ℝ) ≤ γ
      · exact rightLower_neCorner_corner_gamma_ge_one_contradiction
          S_B.center S_C.center hdist hnonobtuse hpos harea hB hC
          (by simpa [γ] using hgamma_one)
      · by_cases hX_half : (1 / 2 : ℝ) ≤ X
        · have hend : 1 ≤ h * X + Y / 2 :=
            mixed_steep_corner_top_large_X_endpoint X Y aC cC h
              hX_half hY_nonneg hcC0 hcC_lt_aC hunitC rfl
              (by simpa [X, Y, β, η, γ, ζ] using hsupportC)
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
        · exact actual_rightLower_neCorner_both_steepC_top_small_X_contradiction
            S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
            aB cB aC cC h haB0 hcB0 hunitB hcarrierB hsupportB
            haC0 hcC0 hcC_pos hcC_lt_aC hunitC rfl hcarrierC hsupportC
            (by simpa [ζ] using htop)
            (by simpa [γ] using lt_of_not_ge hright)
            (by simpa [γ] using lt_of_not_ge hgamma_one)
            (by simpa [X, β, γ] using lt_of_not_ge hX_half)
            (by simpa [Y, η, ζ] using hY_lt_one)
  · have htop_fail : heightAboveXAxis S_C.center < h := lt_of_not_ge htop
    by_cases hoblique :
        (1 / 2 : ℝ) ≤
          aC * (xCoord S_C.center - (1 / 2 : ℝ)) +
            cC * (heightAboveXAxis S_C.center - (1 / 2 : ℝ))
    · by_cases hright : h ≤ xCoord S_C.center
      · exact rightLower_neCorner_corner_vertical_coordinate_contradiction
          S_B.center S_C.center hdist hnonobtuse hpos harea hB hC
          aC cC h haC0 hcC0 hunitC rfl hright
      · by_cases hgamma_one : (1 : ℝ) ≤ γ
        · exact rightLower_neCorner_corner_gamma_ge_one_contradiction
            S_B.center S_C.center hdist hnonobtuse hpos harea hB hC
            (by simpa [γ] using hgamma_one)
        · have hcorner_area :
              1 ≤ ζ * X + γ * Y :=
            mixed_steep_corner_oblique_support_forces_area γ ζ X Y aC cC h
              hγ_half hζ_half hX_nonneg hY_nonneg hunit_dist hnarrow
              hY_lt_one hcC0 hcC_lt_aC hunitC rfl
              (by simpa [ζ] using htop_fail)
              (by simpa [γ, ζ] using hoblique)
              (by simpa [X, Y, β, η, γ, ζ] using hsupportC)
          exact rightLower_neCorner_corner_area_ge_contradiction
            S_B.center S_C.center hdist hnonobtuse hpos harea hB hC
            (by simpa [X, Y, β, η, γ, ζ] using hcorner_area)
    · have hoblique_fail :
          aC * (xCoord S_C.center - (1 / 2 : ℝ)) +
              cC * (heightAboveXAxis S_C.center - (1 / 2 : ℝ)) < (1 / 2 : ℝ) :=
        lt_of_not_ge hoblique
      exact corner_steep_no_top_or_oblique_clearance_contradiction
        S_A S_C hA hdisj.2.1 hC aC cC
        (lt_of_le_of_lt hcC0 hcC_lt_aC) hcC_pos hcC_lt_aC hunitC hcarrierC
        (by simpa [h] using htop_fail)
        hoblique_fail

/-- Both-support small-vertical branch with ordered `S_B` and steep `S_C`
support normals. -/
theorem actual_rightLower_neCorner_both_small_vertical_ordered_steep_contradiction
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
    (haB_le_cB : aB ≤ cB)
    (hunitB : aB ^ 2 + cB ^ 2 = 1)
    (hcarrierB :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point cB aB)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-aB) cB)| ≤ (1 / 2 : ℝ)})
    (hsupportB :
      (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-aB) cB))
    (haC0 : 0 ≤ aC)
    (hcC0 : 0 ≤ cC)
    (hcC_pos : 0 < cC)
    (hcC_lt_aC : cC < aC)
    (hunitC : aC ^ 2 + cC ^ 2 = 1)
    (hcarrierC :
      S_C.carrier =
        {P : Point |
          |inner ℝ (P - S_C.center) (point cC (-aC))| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_C.center) (point aC cC)| ≤ (1 / 2 : ℝ)})
    (hsupportC :
      (1 : ℝ) ≤ cC * (xCoord S_B.center - xCoord S_C.center) +
        aC * (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center))
    (hY_lt :
      heightAboveXAxis S_C.center - heightAboveXAxis S_B.center < (1 : ℝ)) :
    False := by
  exact actual_rightLower_neCorner_both_small_vertical_steepC_contradiction
    S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
    aB cB aC cC haB0 (le_trans haB0 haB_le_cB) hunitB hcarrierB hsupportB
    haC0 hcC0 hcC_pos hcC_lt_aC hunitC hcarrierC hsupportC
    hY_lt

/-- Both-support small-vertical branch with steep `S_B` and ordered `S_C`
support normals. -/
theorem actual_rightLower_neCorner_both_small_vertical_steep_ordered_contradiction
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
    (hcB0 : 0 ≤ cB)
    (hcB_lt_aB : cB < aB)
    (hunitB : aB ^ 2 + cB ^ 2 = 1)
    (hcarrierB :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point cB aB)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-aB) cB)| ≤ (1 / 2 : ℝ)})
    (hsupportB :
      (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-aB) cB))
    (haC0 : 0 ≤ aC)
    (haC_le_cC : aC ≤ cC)
    (hunitC : aC ^ 2 + cC ^ 2 = 1)
    (hcarrierC :
      S_C.carrier =
        {P : Point |
          |inner ℝ (P - S_C.center) (point cC (-aC))| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_C.center) (point aC cC)| ≤ (1 / 2 : ℝ)})
    (hsupportC :
      (1 : ℝ) ≤ cC * (xCoord S_B.center - xCoord S_C.center) +
        aC * (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center)) :
    False := by
  exact actual_rightLower_neCorner_corner_ordered_support_contradiction
    S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
    aC cC haC0 haC_le_cC hunitC hcarrierC hsupportC

/-- Both-support small-vertical branch with steep `S_B` and steep `S_C`
support normals. -/
theorem actual_rightLower_neCorner_both_small_vertical_steep_steep_contradiction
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
    (hcB0 : 0 ≤ cB)
    (hcB_lt_aB : cB < aB)
    (hunitB : aB ^ 2 + cB ^ 2 = 1)
    (hcarrierB :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point cB aB)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-aB) cB)| ≤ (1 / 2 : ℝ)})
    (hsupportB :
      (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-aB) cB))
    (haC0 : 0 ≤ aC)
    (hcC0 : 0 ≤ cC)
    (hcC_pos : 0 < cC)
    (hcC_lt_aC : cC < aC)
    (hunitC : aC ^ 2 + cC ^ 2 = 1)
    (hcarrierC :
      S_C.carrier =
        {P : Point |
          |inner ℝ (P - S_C.center) (point cC (-aC))| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_C.center) (point aC cC)| ≤ (1 / 2 : ℝ)})
    (hsupportC :
      (1 : ℝ) ≤ cC * (xCoord S_B.center - xCoord S_C.center) +
        aC * (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center))
    (hY_lt :
      heightAboveXAxis S_C.center - heightAboveXAxis S_B.center < (1 : ℝ)) :
    False := by
  exact actual_rightLower_neCorner_both_small_vertical_steepC_contradiction
    S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
    aB cB aC cC haB0 hcB0 hunitB hcarrierB hsupportB
    haC0 hcC0 hcC_pos hcC_lt_aC hunitC hcarrierC hsupportC
    hY_lt

/-- Remaining both-support obligation after excluding the large-vertical
subcase.

With `Y < 1`, both support normals can be oriented: the `S_B` support points
northwest and the `S_C` support points southeast.  The remaining proof then
splits into ordered/steep alternatives for the two oriented support normals. -/
theorem actual_rightLower_neCorner_both_small_vertical_support_contradiction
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
  have hX_lt_one : X < 1 := by linarith
  have hY_lt_one : Y < 1 := by
    simpa [Y, η, ζ] using hY_lt
  have hunit_nB := isSideNormalOf_coord_sq_sum S_B nB hnB
  have hsupportB_coords :
      (1 : ℝ) ≤ -X * xCoord nB + Y * heightAboveXAxis nB := by
    have hinner := inner_sub_left_eq_coords S_B.center S_C.center nB
    have hxdisp : xCoord S_C.center - xCoord S_B.center = -X := by
      dsimp [X, β, γ]
      ring
    have hydisp : heightAboveXAxis S_C.center - heightAboveXAxis S_B.center = Y := by
      dsimp [Y, η, ζ]
    rw [hinner, hxdisp, hydisp] at hsupportB
    simpa [X, Y] using hsupportB
  rcases adjacent_support_normal_points_northwest X Y
      (xCoord nB) (heightAboveXAxis nB)
      hX_nonneg hX_lt_one hY_nonneg hY_lt_one hunit_nB hsupportB_coords with
    ⟨hnB_x_neg, hnB_y_pos⟩
  let aB : ℝ := -xCoord nB
  let cB : ℝ := heightAboveXAxis nB
  have haB0 : 0 ≤ aB := by
    dsimp [aB]
    linarith
  have hcB0 : 0 ≤ cB := by
    dsimp [cB]
    linarith
  have hunitB : aB ^ 2 + cB ^ 2 = 1 := by
    have hx_sq : (-xCoord nB) ^ 2 = xCoord nB ^ 2 := by ring
    dsimp [aB, cB]
    rw [hx_sq]
    exact hunit_nB
  have hnB_eq : nB = point (-aB) cB := by
    ext i
    fin_cases i <;> simp [aB, cB, point, xCoord, heightAboveXAxis]
  have hcarrierB :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point cB aB)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-aB) cB)| ≤ (1 / 2 : ℝ)} :=
    side_normal_northwest_carrier_rep S_B nB aB cB hnB hnB_eq hunitB
  have hsupportB' :
      (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-aB) cB) := by
    rwa [← hnB_eq]
  have hunit_nC := isSideNormalOf_coord_sq_sum S_C nC hnC
  have hsupportC_coords :
      (1 : ℝ) ≤ X * xCoord nC - Y * heightAboveXAxis nC := by
    have hinner := inner_sub_left_eq_coords S_C.center S_B.center nC
    have hxdisp : xCoord S_B.center - xCoord S_C.center = X := by
      dsimp [X, β, γ]
    have hydisp : heightAboveXAxis S_B.center - heightAboveXAxis S_C.center = -Y := by
      dsimp [Y, η, ζ]
      ring
    rw [hinner, hxdisp, hydisp] at hsupportC
    simpa [sub_eq_add_neg] using hsupportC
  rcases support_normal_points_southeast X Y
      (xCoord nC) (heightAboveXAxis nC)
      hX_nonneg hX_lt_one hY_nonneg hY_lt_one hunit_nC hsupportC_coords with
    ⟨hnC_x_pos, hnC_y_neg⟩
  let cC : ℝ := xCoord nC
  let aC : ℝ := -heightAboveXAxis nC
  have hcC0 : 0 ≤ cC := by
    dsimp [cC]
    linarith
  have haC0 : 0 ≤ aC := by
    dsimp [aC]
    linarith
  have hunitC : aC ^ 2 + cC ^ 2 = 1 := by
    have hy_sq : (-heightAboveXAxis nC) ^ 2 = heightAboveXAxis nC ^ 2 := by ring
    dsimp [aC, cC]
    rw [hy_sq, add_comm]
    exact hunit_nC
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
      1 ≤ cC * X + aC * Y := by
    dsimp [aC, cC]
    linarith
  by_cases hB_ordered : aB ≤ cB
  · by_cases hC_ordered : aC ≤ cC
    · exact actual_rightLower_neCorner_both_small_vertical_ordered_ordered_contradiction
        S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
        aB cB aC cC haB0 hB_ordered hunitB hcarrierB hsupportB'
        haC0 hC_ordered hunitC hcarrierC
        (by simpa [X, Y, β, η, γ, ζ] using hsupportC')
    · have hC_steep : cC < aC := lt_of_not_ge hC_ordered
      exact actual_rightLower_neCorner_both_small_vertical_ordered_steep_contradiction
        S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
        aB cB aC cC haB0 hB_ordered hunitB hcarrierB hsupportB'
        haC0 hcC0 (by simpa [cC] using hnC_x_pos) hC_steep hunitC hcarrierC
        (by simpa [X, Y, β, η, γ, ζ] using hsupportC')
        hY_lt
  · have hB_steep : cB < aB := lt_of_not_ge hB_ordered
    by_cases hC_ordered : aC ≤ cC
    · exact actual_rightLower_neCorner_both_small_vertical_steep_ordered_contradiction
        S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
        aB cB aC cC haB0 hcB0 hB_steep hunitB hcarrierB hsupportB'
        haC0 hC_ordered hunitC hcarrierC
        (by simpa [X, Y, β, η, γ, ζ] using hsupportC')
    · have hC_steep : cC < aC := lt_of_not_ge hC_ordered
      exact actual_rightLower_neCorner_both_small_vertical_steep_steep_contradiction
        S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
        aB cB aC cC haB0 hcB0 hB_steep hunitB hcarrierB hsupportB'
        haC0 hcC0 (by simpa [cC] using hnC_x_pos) hC_steep hunitC hcarrierC
        (by simpa [X, Y, β, η, γ, ζ] using hsupportC')
        hY_lt

/-- Remaining actual-square obligation when both moving squares have midpoint
support witnesses.

The informal proof of the side branch assumes the corner square does not also
exclude the midpoint in a supporting direction; if both supports are present,
one must first show that the existing side or corner estimates already
contradict the strict counterexample. -/
theorem actual_rightLower_neCorner_both_midpoint_support_contradiction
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
    (hsupportC : (1 : ℝ) ≤ inner ℝ (S_B.center - S_C.center) nC) :
    False := by
  by_cases hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center
  · exact actual_rightLower_neCorner_both_large_vertical_support_contradiction
      S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
      nB hnB hfaceB hsupportB nC hnC hfaceC hsupportC hY_large
  · exact actual_rightLower_neCorner_both_small_vertical_support_contradiction
      S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
      nB hnB hfaceB hsupportB nC hnC hfaceC hsupportC
      (lt_of_not_ge hY_large)

/-- Remaining actual-square obligation when the midpoint obstruction is
witnessed by the northeast-corner square.

Informally, this branch must extract the southeast side normal of `S_C` and
show that every possible clearance of `S_C` from the fixed square is already
ruled out by the existing point-level corner contradictions, or by the
non-separation alternatives needed by the side branch. -/
theorem actual_rightLower_neCorner_corner_midpoint_support_contradiction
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
    (hsupport : (1 : ℝ) ≤ inner ℝ (S_B.center - S_C.center) n) :
    False := by
  by_cases hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center
  · exact actual_rightLower_neCorner_corner_large_vertical_support_contradiction
      S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC hno_Bsupport
      n hn _hface hsupport hY_large
  · exact actual_rightLower_neCorner_corner_small_vertical_support_contradiction
      S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC hno_Bsupport
      n hn _hface hsupport (lt_of_not_ge hY_large)

/-- Actual-square wrong-half side/corner obligation with the side center on
the lower half of the right-side ray feature. -/
theorem actual_rightLower_neCorner_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center) :
    False := by
  by_cases hBsupport_exists :
      ∃ n : Point,
        IsSideNormalOf S_B n ∧ 0 ≤ inner ℝ (S_C.center - S_B.center) n ∧
          (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) n
  · rcases hBsupport_exists with ⟨n, hn, hface, hsupport⟩
    by_cases hCsupport_exists :
        ∃ n : Point,
          IsSideNormalOf S_C n ∧ 0 ≤ inner ℝ (S_B.center - S_C.center) n ∧
            (1 : ℝ) ≤ inner ℝ (S_B.center - S_C.center) n
    · rcases hCsupport_exists with ⟨nC, hnC, hfaceC, hsupportC⟩
      exact actual_rightLower_neCorner_both_midpoint_support_contradiction
        S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
        n hn hface hsupport nC hnC hfaceC hsupportC
    · exact actual_rightLower_neCorner_side_midpoint_support_contradiction
        S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC hCsupport_exists
        n hn hface hsupport
  · have hmid := midpoint_support_obstruction S_B S_C hdisj.2.2
    rcases hmid with hBsupport | hCsupport
    · exact False.elim (hBsupport_exists hBsupport)
    · rcases hCsupport with ⟨n, hn, hface, hsupport⟩
      exact actual_rightLower_neCorner_corner_midpoint_support_contradiction
        S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC hBsupport_exists
        n hn hface hsupport

end CenterAreaLemma
