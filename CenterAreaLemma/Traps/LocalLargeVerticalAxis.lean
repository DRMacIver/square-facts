import CenterAreaLemma.Traps.LocalLargeVerticalAxisScalar
import CenterAreaLemma.Traps.LocalFrame

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

/-- First-quadrant right clearance of the corner square already contradicts
the wrong-half counterexample. -/
theorem rightLower_neCorner_firstQuadrant_right_clearance_contradiction
    (S_B S_C : UnitSquare)
    (hdisj_BC : Disjoint (interior S_B.carrier) (interior S_C.carrier))
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (r s : ℝ)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hright :
      (1 / 2 : ℝ) + (r + s) / 2 ≤ xCoord S_C.center) :
    False := by
  have hdist : 1 ≤ dist S_B.center S_C.center :=
    disjoint_unit_squares_center_distance_ge_one S_B S_C hdisj_BC
  have hrs_ge_one : (1 : ℝ) ≤ r + s :=
    nonnegative_unit_sum_ge_one r s hr0 hs0 hunit_rs
  have hgamma_one : (1 : ℝ) ≤ xCoord S_C.center := by
    linarith
  exact rightLower_neCorner_corner_gamma_ge_one_contradiction
    S_B.center S_C.center hdist hnonobtuse hpos harea hB hC hgamma_one

/-- First-quadrant top clearance of the corner square already contradicts the
wrong-half counterexample. -/
theorem rightLower_neCorner_firstQuadrant_top_clearance_contradiction
    (S_B S_C : UnitSquare)
    (_hdisj_BC : Disjoint (interior S_B.carrier) (interior S_C.carrier))
    (_hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (r s : ℝ)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (htop :
      (1 / 2 : ℝ) + (r + s) / 2 ≤ heightAboveXAxis S_C.center) :
    False := by
  let β : ℝ := xCoord S_B.center
  let η : ℝ := heightAboveXAxis S_B.center
  let γ : ℝ := xCoord S_C.center
  let ζ : ℝ := heightAboveXAxis S_C.center
  have hrs_ge_one : (1 : ℝ) ≤ r + s :=
    nonnegative_unit_sum_ge_one r s hr0 hs0 hunit_rs
  have hζ_one : (1 : ℝ) ≤ ζ := by
    dsimp [ζ]
    linarith
  have hdet_lt :=
    signedDoubleArea_lt_one_of_pos_area_lt_half S_B.center S_C.center hpos harea
  have hdet_eq :
      signedDoubleArea origin S_B.center S_C.center = β * ζ - η * γ := by
    dsimp [β, η, γ, ζ, signedDoubleArea, origin, xCoord, heightAboveXAxis]
    ring
  have hβζ_ge : (1 : ℝ) ≤ β * ζ := by
    nlinarith [hB.1, hζ_one]
  have hnegηγ_nonneg : 0 ≤ -η * γ :=
    mul_nonneg (neg_nonneg.mpr hB.2.2) (by linarith [hC.1])
  rw [hdet_eq] at hdet_lt
  nlinarith

/-- If the upward vertical vector is a side normal of a unit square, then the
square has the ordinary axis-aligned carrier description around its center. -/
theorem side_normal_vertical_top_carrier_rep
    (S : UnitSquare)
    (n : Point)
    (hn : IsSideNormalOf S n)
    (hn_eq : n = point 0 1) :
    S.carrier =
      {P : Point |
        |inner ℝ (P - S.center) (point 1 0)| ≤ (1 / 2 : ℝ) ∧
          |inner ℝ (P - S.center) (point 0 1)| ≤ (1 / 2 : ℝ)} := by
  have hunit : (0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 = 1 := by norm_num
  have hrep := side_normal_northwest_carrier_rep S n 0 1 hn (by simpa using hn_eq) hunit
  simpa using hrep

/-- Separating-axis alternatives for the axis/oblique carrier configuration in
the large-vertical axis branch. -/
theorem axis_oblique_disjoint_separating_axis_cases
    (S_B S_C : UnitSquare)
    (r s : ℝ)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hcarrierB :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point 1 0)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point 0 1)| ≤ (1 / 2 : ℝ)})
    (hcarrierC :
      S_C.carrier =
        {P : Point |
          |inner ℝ (P - S_C.center) (point r s)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_C.center) (point (-s) r)| ≤ (1 / 2 : ℝ)})
    (hdisjBC : Disjoint (interior S_B.carrier) (interior S_C.carrier)) :
    let X : ℝ := xCoord S_B.center - xCoord S_C.center
    let Y : ℝ := heightAboveXAxis S_C.center - heightAboveXAxis S_B.center
    ((1 / 2 : ℝ) + (r + s) / 2 ≤ |s * Y - r * X|) ∨
      ((1 / 2 : ℝ) + (r + s) / 2 ≤ |s * X + r * Y|) ∨
        ((1 / 2 : ℝ) + (r + s) / 2 ≤ |X|) ∨
          ((1 / 2 : ℝ) + (r + s) / 2 ≤ |Y|) := by
  intro X Y
  have heB_norm : ‖(point 1 0)‖ = (1 : ℝ) := by
    have hsq : ‖(point 1 0)‖ ^ 2 = (1 : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      norm_num [point, Fin.sum_univ_two]
    have hn : 0 ≤ ‖(point 1 0)‖ := norm_nonneg _
    nlinarith
  have hfB_norm : ‖(point 0 1)‖ = (1 : ℝ) := by
    have hsq : ‖(point 0 1)‖ ^ 2 = (1 : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      norm_num [point, Fin.sum_univ_two]
    have hn : 0 ≤ ‖(point 0 1)‖ := norm_nonneg _
    nlinarith
  have hB_orth : inner ℝ (point 1 0) (point 0 1) = 0 := by
    simp [real_inner_eq_re_inner, PiLp.inner_apply, point]
  have heC_norm : ‖(point r s)‖ = (1 : ℝ) := by
    have hsq : ‖(point r s)‖ ^ 2 = (1 : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [point, hunit_rs]
    have hn : 0 ≤ ‖(point r s)‖ := norm_nonneg _
    nlinarith
  have hfC_norm : ‖(point (-s) r)‖ = (1 : ℝ) := by
    have hsq : ‖(point (-s) r)‖ ^ 2 = (1 : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [point]
      nlinarith
    have hn : 0 ≤ ‖(point (-s) r)‖ := norm_nonneg _
    nlinarith
  have hC_orth : inner ℝ (point r s) (point (-s) r) = 0 := by
    simp [real_inner_eq_re_inner, PiLp.inner_apply, point, Fin.sum_univ_two]
    ring
  have hsep := unit_square_disjoint_separating_axis
    S_B S_C (point 1 0) (point 0 1) (point r s) (point (-s) r)
    heB_norm hfB_norm hB_orth hcarrierB
    heC_norm hfC_norm hC_orth hcarrierC hdisjBC
  rcases hsep with hsep1 | hrest
  · left
    simpa [X, Y, xCoord, heightAboveXAxis, real_inner_eq_re_inner,
      PiLp.inner_apply, point, Fin.sum_univ_two, abs_of_nonneg hr0,
      abs_of_nonneg hs0, add_comm, add_left_comm, add_assoc,
      sub_eq_add_neg, mul_add, add_mul] using hsep1
  · rcases hrest with hsep2 | hrest
    · right
      left
      simpa [X, Y, xCoord, heightAboveXAxis, real_inner_eq_re_inner,
        PiLp.inner_apply, point, Fin.sum_univ_two, abs_of_nonneg hr0,
        abs_of_nonneg hs0, add_comm, add_left_comm, add_assoc,
        sub_eq_add_neg, mul_add, add_mul] using hsep2
    · rcases hrest with hsep3 | hsep4
      · right
        right
        left
        have hsep3' :
            (1 / 2 : ℝ) + (r + s) / 2 ≤
              |xCoord S_C.center - xCoord S_B.center| := by
          simpa [xCoord, heightAboveXAxis, real_inner_eq_re_inner,
            PiLp.inner_apply, point, Fin.sum_univ_two, abs_of_nonneg hr0,
            abs_of_nonneg hs0, add_comm, add_left_comm, add_assoc,
            sub_eq_add_neg, mul_add, add_mul] using hsep3
        simpa [X, abs_sub_comm] using hsep3'
      · right
        right
        right
        simpa [Y, xCoord, heightAboveXAxis, real_inner_eq_re_inner,
          PiLp.inner_apply, point, Fin.sum_univ_two, abs_of_nonneg hr0,
          abs_of_nonneg hs0, add_comm, add_left_comm, add_assoc,
          sub_eq_add_neg, mul_add, add_mul] using hsep4

/-- Point-level coordinate obligation left after extracting the concrete
axis/oblique separating-axis cases from `S_B` and `S_C`. -/
theorem rightLower_neCorner_large_vertical_axis_oblique_separating_axis_contradiction
    (B C : Point)
    (_hnonobtuse : NonObtuseTriangle origin B C)
    (hpos : 0 < signedDoubleArea origin B C)
    (harea : triangleArea origin B C < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf B)
    (hC : NECornerRegion C)
    (r s : ℝ)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hoblique :
      (1 / 2 : ℝ) ≤
        r * (xCoord C - (1 / 2 : ℝ)) +
          s * (heightAboveXAxis C - (1 / 2 : ℝ)))
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis C - heightAboveXAxis B)
    (hsep :
      let X : ℝ := xCoord B - xCoord C
      let Y : ℝ := heightAboveXAxis C - heightAboveXAxis B
      ((1 / 2 : ℝ) + (r + s) / 2 ≤ |s * Y - r * X|) ∨
        ((1 / 2 : ℝ) + (r + s) / 2 ≤ |s * X + r * Y|) ∨
          ((1 / 2 : ℝ) + (r + s) / 2 ≤ |X|) ∨
            ((1 / 2 : ℝ) + (r + s) / 2 ≤ |Y|)) :
    False := by
  let β : ℝ := xCoord B
  let η : ℝ := heightAboveXAxis B
  let γ : ℝ := xCoord C
  let ζ : ℝ := heightAboveXAxis C
  rcases hB with ⟨hβ, hη_lower, hη_upper⟩
  rcases hC with ⟨hγ, hζ, hcorner⟩
  have hdet_lt_abs := signedDoubleArea_lt_one_of_pos_area_lt_half B C hpos harea
  have hdet_eq : signedDoubleArea origin B C = β * ζ - η * γ := by
    dsimp [β, η, γ, ζ, signedDoubleArea, origin, xCoord, heightAboveXAxis]
    ring
  have hdet_pos : 0 < β * ζ - η * γ := by
    rwa [hdet_eq] at hpos
  have hdet_lt : β * ζ - η * γ < 1 := by
    rwa [hdet_eq] at hdet_lt_abs
  have hoblique' :
      (1 / 2 : ℝ) ≤ r * (γ - (1 / 2 : ℝ)) + s * (ζ - (1 / 2 : ℝ)) := by
    simpa [γ, ζ] using hoblique
  have hY_large' : (1 : ℝ) ≤ ζ - η := by
    simpa [η, ζ] using hY_large
  have hsep' :
      let X : ℝ := β - γ
      let Y : ℝ := ζ - η
      ((1 / 2 : ℝ) + (r + s) / 2 ≤ |s * Y - r * X|) ∨
        ((1 / 2 : ℝ) + (r + s) / 2 ≤ |s * X + r * Y|) ∨
          ((1 / 2 : ℝ) + (r + s) / 2 ≤ |X|) ∨
            ((1 / 2 : ℝ) + (r + s) / 2 ≤ |Y|) := by
    simpa [β, η, γ, ζ] using hsep
  exact large_vertical_axis_oblique_separating_axis_scalar_contradiction
    β η γ ζ r s hdet_pos hdet_lt hβ hη_lower hη_upper hγ hζ hcorner
    hr0 hs0 hunit_rs hoblique' hY_large' hsep'

/-- The remaining axis-oblique large-vertical contradiction after both square
carriers have been made explicit.

This is the real geometric obligation: the center-only version is false, so
future reductions must use at least one of these carrier/disjointness
hypotheses. -/
theorem actual_rightLower_neCorner_side_large_vertical_axis_oblique_carrier_contradiction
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
    (hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (_hcarrierB :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point 1 0)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point 0 1)| ≤ (1 / 2 : ℝ)})
    (_hcarrierC :
      S_C.carrier =
        {P : Point |
          |inner ℝ (P - S_C.center) (point r s)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_C.center) (point (-s) r)| ≤ (1 / 2 : ℝ)})
    (hoblique :
      (1 / 2 : ℝ) ≤
        r * (xCoord S_C.center - (1 / 2 : ℝ)) +
          s * (heightAboveXAxis S_C.center - (1 / 2 : ℝ)))
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) :
    False := by
  have hsep := axis_oblique_disjoint_separating_axis_cases
    S_B S_C r s hr0 hs0 hunit_rs _hcarrierB _hcarrierC hdisj.2.2
  exact rightLower_neCorner_large_vertical_axis_oblique_separating_axis_contradiction
    S_B.center S_C.center hnonobtuse hpos harea hB hC
    r s hr0 hs0 hunit_rs hoblique hY_large hsep

/-- Axis large-vertical branch after the corner square clears the fixed square
by its northeast oblique side.

The right- and top-clearance alternatives are handled directly by the general
coordinate contradiction lemmas; this is the only remaining axis-boundary
clearance mode.  The carrier hypothesis is essential: the center-coordinate
version with only `hoblique` is false. -/
theorem actual_rightLower_neCorner_side_large_vertical_axis_oblique_clearance_contradiction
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
    (hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hcarrierB :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point 1 0)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point 0 1)| ≤ (1 / 2 : ℝ)})
    (_hcarrierC :
      S_C.carrier =
        {P : Point |
          |inner ℝ (P - S_C.center) (point r s)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_C.center) (point (-s) r)| ≤ (1 / 2 : ℝ)})
    (hoblique :
      (1 / 2 : ℝ) ≤
        r * (xCoord S_C.center - (1 / 2 : ℝ)) +
          s * (heightAboveXAxis S_C.center - (1 / 2 : ℝ)))
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) :
    False := by
  exact actual_rightLower_neCorner_side_large_vertical_axis_oblique_carrier_contradiction
    S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
    r s hr0 hs0 hunit_rs hcarrierB _hcarrierC hoblique hY_large

/-- Large-vertical side-support branch when the supporting side of `S_B` is
the vertical top side.

This is the axis-aligned wrong-half boundary case from `proof.tex`; the
remaining proof must use the fixed-square clearance of `S_C` together with the
large vertical separation. -/
theorem actual_rightLower_neCorner_side_large_vertical_axis_support_contradiction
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
    (hn_eq : n = point 0 1)
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) :
    False := by
  have hcarrierB := side_normal_vertical_top_carrier_rep S_B n hn hn_eq
  rcases actual_rightLower_neCorner_side_ordered_vertical_contact_corner_frame_data
      S_A S_B S_C hA hdisj hC with
    ⟨r, s, hr0, hs0, hunit_rs, _hcarrierC, hclear⟩
  rcases hclear with hright | hrest
  · exact rightLower_neCorner_firstQuadrant_right_clearance_contradiction
      S_B S_C hdisj.2.2 hnonobtuse hpos harea hB hC
      r s hr0 hs0 hunit_rs hright
  · rcases hrest with htop | hoblique
    · exact rightLower_neCorner_firstQuadrant_top_clearance_contradiction
        S_B S_C hdisj.2.2 hnonobtuse hpos harea hB hC
        r s hr0 hs0 hunit_rs htop
    · exact actual_rightLower_neCorner_side_large_vertical_axis_oblique_clearance_contradiction
        S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
        r s hr0 hs0 hunit_rs hcarrierB _hcarrierC hoblique hY_large

end CenterAreaLemma
