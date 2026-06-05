import CenterAreaLemma.Traps.LocalPrepared
import CenterAreaLemma.Traps.LocalFrame
import CenterAreaLemma.Traps.LocalLargeVerticalAxis
import CenterAreaLemma.Traps.LocalLargeVerticalNonaxisNEScalar

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

/-- Separating-axis alternatives for the two oblique first-quadrant carrier
frames in the northeast support-frame residual.

The compass suffix here is a support-normal orientation: both centers are still
in the normalized `RightSideLowerHalf`/`NECornerRegion` geometry. -/
theorem ne_frame_oblique_disjoint_separating_axis_cases
    (S_B S_C : UnitSquare)
    (r s rC sC : ℝ)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hcarrierB :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point r s)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-s) r)| ≤ (1 / 2 : ℝ)})
    (hcarrierC :
      S_C.carrier =
        {P : Point |
          |inner ℝ (P - S_C.center) (point rC sC)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_C.center) (point (-sC) rC)| ≤ (1 / 2 : ℝ)})
    (hdisjBC : Disjoint (interior S_B.carrier) (interior S_C.carrier)) :
    let X : ℝ := xCoord S_B.center - xCoord S_C.center
    let Y : ℝ := heightAboveXAxis S_C.center - heightAboveXAxis S_B.center
    let A : ℝ := r * rC + s * sC
    let K : ℝ := s * rC - r * sC
    ((1 / 2 : ℝ) + (A + |K|) / 2 ≤ |-rC * X + sC * Y|) ∨
      ((1 / 2 : ℝ) + (A + |K|) / 2 ≤ |sC * X + rC * Y|) ∨
        ((1 / 2 : ℝ) + (A + |K|) / 2 ≤ |-r * X + s * Y|) ∨
          ((1 / 2 : ℝ) + (A + |K|) / 2 ≤ |s * X + r * Y|) := by
  intro X Y A K
  let eB : Point := point r s
  let fB : Point := point (-s) r
  let eC : Point := point rC sC
  let fC : Point := point (-sC) rC
  have heB_norm : ‖eB‖ = (1 : ℝ) := by
    have hsq : ‖eB‖ ^ 2 = (1 : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [eB, point, hunit]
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
      simp [eC, point, hunitC]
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
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    exact add_nonneg (mul_nonneg hr0 hrC0) (mul_nonneg hs0 hsC0)
  have hK_abs :
      |s * rC - r * sC| = |r * sC - s * rC| := by
    have hneg : s * rC - r * sC = -(r * sC - s * rC) := by ring
    rw [hneg, abs_neg]
  have hsep := unit_square_disjoint_separating_axis
    S_B S_C eB fB eC fC
    heB_norm hfB_norm hB_orth hcarrierB
    heC_norm hfC_norm hC_orth hcarrierC hdisjBC
  rcases hsep with hsep1 | hrest
  · left
    rw [hK_abs]
    simpa [X, Y, A, K, eB, fB, eC, fC, point, xCoord, heightAboveXAxis,
      real_inner_eq_re_inner, PiLp.inner_apply, Fin.sum_univ_two,
      abs_of_nonneg hA_nonneg, abs_neg, add_comm, add_left_comm, add_assoc,
      sub_eq_add_neg, mul_add, add_mul] using hsep1
  · rcases hrest with hsep2 | hrest
    · right
      left
      simpa [X, Y, A, K, eB, fB, eC, fC, point, xCoord, heightAboveXAxis,
        real_inner_eq_re_inner, PiLp.inner_apply, Fin.sum_univ_two,
        abs_of_nonneg hA_nonneg, abs_neg, add_comm, add_left_comm, add_assoc,
        sub_eq_add_neg, mul_add, add_mul]
        using hsep2
    · rcases hrest with hsep3 | hsep4
      · right
        right
        left
        simpa [X, Y, A, K, eB, fB, eC, fC, point, xCoord, heightAboveXAxis,
          real_inner_eq_re_inner, PiLp.inner_apply, Fin.sum_univ_two,
          abs_of_nonneg hA_nonneg, abs_neg, add_comm, add_left_comm, add_assoc,
          sub_eq_add_neg, mul_add, add_mul] using hsep3
      · right
        right
        right
        rw [hK_abs]
        simpa [X, Y, A, K, eB, fB, eC, fC, point, xCoord, heightAboveXAxis,
          real_inner_eq_re_inner, PiLp.inner_apply, Fin.sum_univ_two,
          abs_of_nonneg hA_nonneg, abs_neg, add_comm, add_left_comm, add_assoc,
          sub_eq_add_neg, mul_add, add_mul]
          using hsep4

theorem large_vertical_nonaxis_ne_frame_oblique_clearance_separating_axis_contradiction
    (B C : Point)
    (hdist : 1 ≤ dist B C)
    (hnonobtuse : NonObtuseTriangle origin B C)
    (hpos : 0 < signedDoubleArea origin B C)
    (harea : triangleArea origin B C < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf B)
    (hC : NECornerRegion C)
    (r s : ℝ)
    (hr0 : 0 ≤ r)
    (hr_pos : 0 < r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hsupport :
      let X : ℝ := xCoord B - xCoord C
      let Y : ℝ := heightAboveXAxis C - heightAboveXAxis B
      (1 : ℝ) ≤ -r * X + s * Y)
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis C - heightAboveXAxis B)
    (rC sC : ℝ)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hobliqueC :
      (1 / 2 : ℝ) ≤
        rC * (xCoord C - (1 / 2 : ℝ)) +
          sC * (heightAboveXAxis C - (1 / 2 : ℝ)))
    (hsep :
      let X : ℝ := xCoord B - xCoord C
      let Y : ℝ := heightAboveXAxis C - heightAboveXAxis B
      let A : ℝ := r * rC + s * sC
      let K : ℝ := s * rC - r * sC
      ((1 / 2 : ℝ) + (A + |K|) / 2 ≤ |-rC * X + sC * Y|) ∨
        ((1 / 2 : ℝ) + (A + |K|) / 2 ≤ |sC * X + rC * Y|) ∨
          ((1 / 2 : ℝ) + (A + |K|) / 2 ≤ |-r * X + s * Y|) ∨
            ((1 / 2 : ℝ) + (A + |K|) / 2 ≤ |s * X + r * Y|)) :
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
    ⟨hβ, hη_lower, hη_upper, hγ, hζ, hcorner,
      hX_nonneg, hY_nonneg, hunit_dist, hDlt_beta, hDlt_corner,
      hnarrow, hY_gt, hX_lt, hendpoint⟩
  have hsupport' : (1 : ℝ) ≤ -r * X + s * Y := by
    simpa [X, Y, β, η, γ, ζ] using hsupport
  have hY_large' : (1 : ℝ) ≤ Y := by
    simpa [Y, η, ζ] using hY_large
  have hobliqueC' :
      (1 / 2 : ℝ) ≤ rC * (γ - (1 / 2 : ℝ)) + sC * (ζ - (1 / 2 : ℝ)) := by
    simpa [γ, ζ] using hobliqueC
  have hsep' :
      let A : ℝ := r * rC + s * sC
      let K : ℝ := s * rC - r * sC
      ((1 / 2 : ℝ) + (A + |K|) / 2 ≤ |-rC * X + sC * Y|) ∨
        ((1 / 2 : ℝ) + (A + |K|) / 2 ≤ |sC * X + rC * Y|) ∨
          ((1 / 2 : ℝ) + (A + |K|) / 2 ≤ |-r * X + s * Y|) ∨
            ((1 / 2 : ℝ) + (A + |K|) / 2 ≤ |s * X + r * Y|) := by
    simpa [X, Y, β, η, γ, ζ] using hsep
  exact large_vertical_nonaxis_ne_frame_oblique_clearance_sat_scalar_contradiction
    β η γ ζ X Y r s rC sC rfl rfl hβ hη_lower hη_upper hγ hζ hcorner
    hX_nonneg hY_nonneg hunit_dist hDlt_beta hDlt_corner hnarrow hY_gt
    hX_lt hendpoint hr0 hr_pos hs0 hunit hsupport' hY_large' hrC0 hsC0
    hunitC hobliqueC' hsep'

/-- Residual large-vertical side-support obstruction after all geometry has
been rotated into the northeast corner and the corner square has been reduced
to its oblique fixed-square clearance alternative.

The `NE` in the theorem name refers to the support-frame orientation of
`S_B`, not to a second geometric corner case: the global corner localization is
already the normalized northeast corner in `hC`. -/
theorem large_vertical_nonaxis_ne_frame_oblique_clearance_support_contradiction
    (S_A S_B S_C : UnitSquare)
    (_hA : AxisAlignedANormalizedConfiguration S_A)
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
    (hcarrier :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point r s)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-s) r)| ≤ (1 / 2 : ℝ)})
    (_hface : 0 ≤ inner ℝ (S_C.center - S_B.center) (point r s))
    (hsupport : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point r s))
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center)
    (rC sC : ℝ)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hcarrierC :
      S_C.carrier =
        {P : Point |
          |inner ℝ (P - S_C.center) (point rC sC)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_C.center) (point (-sC) rC)| ≤ (1 / 2 : ℝ)})
    (hobliqueC :
      (1 / 2 : ℝ) ≤
        rC * (xCoord S_C.center - (1 / 2 : ℝ)) +
          sC * (heightAboveXAxis S_C.center - (1 / 2 : ℝ))) :
    False := by
  have hsep :=
    ne_frame_oblique_disjoint_separating_axis_cases
      S_B S_C r s rC sC hr0 hs0 hunit hrC0 hsC0 hunitC hcarrier
      hcarrierC hdisj.2.2
  have hsupport_coords :
      let X : ℝ := xCoord S_B.center - xCoord S_C.center
      let Y : ℝ := heightAboveXAxis S_C.center - heightAboveXAxis S_B.center
      (1 : ℝ) ≤ -r * X + s * Y := by
    intro X Y
    have hinner := inner_sub_left_eq_coords S_B.center S_C.center (point r s)
    have hxdisp : xCoord S_C.center - xCoord S_B.center = -X := by
      dsimp [X]
      ring
    have hydisp :
        heightAboveXAxis S_C.center - heightAboveXAxis S_B.center = Y := by
      dsimp [Y]
    rw [hinner, hxdisp, hydisp] at hsupport
    simp [point, xCoord, heightAboveXAxis] at hsupport
    nlinarith
  exact large_vertical_nonaxis_ne_frame_oblique_clearance_separating_axis_contradiction
    S_B.center S_C.center
    (disjoint_unit_squares_center_distance_ge_one S_B S_C hdisj.2.2)
    hnonobtuse hpos harea hB hC r s hr0 hr_pos hs0 hunit hsupport_coords
    hY_large rC sC hrC0 hsC0 hunitC hobliqueC hsep

/-- Large-vertical non-axis side-support branch for a northeast support normal
after extracting the ordered first-quadrant carrier frame. -/
theorem large_vertical_nonaxis_ne_frame_support_contradiction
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
    (hcarrier :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point r s)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-s) r)| ≤ (1 / 2 : ℝ)})
    (hface : 0 ≤ inner ℝ (S_C.center - S_B.center) (point r s))
    (hsupport : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point r s))
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) :
    False := by
  rcases actual_rightLower_neCorner_side_ordered_vertical_contact_corner_frame_data
      S_A S_B S_C hA hdisj hC with
    ⟨rC, sC, hrC0, hsC0, hunitC, hcarrierC, hclearC⟩
  rcases hclearC with hrightC | hrestC
  · exact rightLower_neCorner_firstQuadrant_right_clearance_contradiction
      S_B S_C hdisj.2.2 hnonobtuse hpos harea hB hC rC sC hrC0 hsC0
      hunitC hrightC
  · rcases hrestC with htopC | hobliqueC
    · exact rightLower_neCorner_firstQuadrant_top_clearance_contradiction
        S_B S_C hdisj.2.2 hnonobtuse hpos harea hB hC rC sC hrC0 hsC0
        hunitC htopC
    · exact large_vertical_nonaxis_ne_frame_oblique_clearance_support_contradiction
        S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC r s hr0 hr_pos
        hs0 hunit hcarrier hface hsupport hY_large rC sC hrC0 hsC0 hunitC
        hcarrierC hobliqueC

/-- Large-vertical non-axis side-support branch when the support normal has
positive horizontal and nonnegative vertical components. -/
theorem large_vertical_nonaxis_ne_support_contradiction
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
    (hny_nonneg : 0 ≤ heightAboveXAxis n)
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) :
    False := by
  have hn_norm := isSideNormalOf_norm_eq_one S_B n hn
  rcases first_quadrant_side_normal_has_ordered_corner_frame
      S_B n hn (le_of_lt hnx_pos) hny_nonneg hn_norm with
    ⟨r, s, hr0, hs0, hunit, hn_eq, hcarrier⟩
  have hface' : 0 ≤ inner ℝ (S_C.center - S_B.center) (point r s) := by
    rwa [← hn_eq]
  have hsupport' :
      (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point r s) := by
    rwa [← hn_eq]
  have hr_pos : 0 < r := by
    simpa [hn_eq, xCoord, point] using hnx_pos
  exact large_vertical_nonaxis_ne_frame_support_contradiction
    S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC r s hr0 hr_pos
    hs0 hunit hcarrier hface' hsupport' hY_large

end CenterAreaLemma
