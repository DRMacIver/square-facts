import CenterAreaLemma.Traps.MixedContact
import CenterAreaLemma.Traps.Adjacent

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

/-- Ordered-normal side-square contradiction in the mixed side/corner case.

If the right-side square `S_B` has ordered normals `(c,a)` and `(-a,c)`, and
the midpoint obstruction supplies the northwest side normal `(-a,c)`, then
disjointness from the fixed square gives either vertical contact or oblique
contact.  The two mixed contact wrappers rule out both alternatives. -/
theorem mixed_right_side_ordered_midpoint_support_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hAB : Disjoint (interior S_A.carrier) (interior S_B.carrier))
    (hBC : Disjoint (interior S_B.carrier) (interior S_C.carrier))
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (hB : RightSideStrip S_B.center)
    (hC : NECornerRegion S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (a c : ℝ)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hcarrier :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point c a)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-a) c)| ≤ (1 / 2 : ℝ)})
    (hsupport : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-a) c)) :
    False := by
  let β : ℝ := xCoord S_B.center
  let η : ℝ := heightAboveXAxis S_B.center
  let γ : ℝ := xCoord S_C.center
  let ζ : ℝ := heightAboveXAxis S_C.center
  let X : ℝ := β - γ
  let Y : ℝ := ζ - η
  let p : ℝ := xCoord S_B.center - (1 / 2 : ℝ)
  let r : ℝ := (1 / 2 : ℝ) - heightAboveXAxis S_B.center
  let h : ℝ := (1 + a + c) / 2
  have hdist : 1 ≤ dist S_B.center S_C.center :=
    disjoint_unit_squares_center_distance_ge_one S_B S_C hBC
  have hclear :
      p ≥ (a + c) / 2 ∨ p * c - r * a ≥ (1 / 2 : ℝ) := by
    have hclr := right_side_ordered_clearance_of_disjoint
      S_A S_B hA hAB hB a c ha0 hac hunit hcarrier
    dsimp [p, r] at hclr
    exact hclr
  have hmid_excluded :
      1 ≤ a * (xCoord S_B.center - xCoord S_C.center) +
        c * (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) := by
    have hinner := inner_sub_left_eq_coords S_B.center S_C.center (point (-a) c)
    rw [hinner] at hsupport
    simp [point, xCoord, heightAboveXAxis] at hsupport ⊢
    nlinarith
  rcases hclear with hvertical | hoblique
  · have hvertical_contact : h ≤ xCoord S_B.center := by
      dsimp [h, p] at hvertical ⊢
      linarith
    exact mixed_positive_contact_data_contradiction
      S_B.center S_C.center hnonobtuse hpos hB hC hdist harea
      a c h ha0 hac hunit rfl hvertical_contact hmid_excluded
  · have hoblique_contact :
        h ≤ xCoord S_B.center * c + heightAboveXAxis S_B.center * a := by
      dsimp [h, p, r] at hoblique ⊢
      nlinarith
    exact mixed_positive_oblique_contact_data_contradiction
      S_B.center S_C.center hnonobtuse hpos hB hC hdist harea
      a c h ha0 hac hunit rfl hoblique_contact hmid_excluded

/-- Right-side midpoint witness contradiction in the mixed side/corner case,
starting from an arbitrary side normal of `S_B`.

The strict mixed center inequalities first force any support normal for
`S_B` to point northwest.  If that northwest normal is ordered, the ordered
contact wrapper applies.  If it is steep, disjointness from the fixed square
forces vertical contact, and the steep scalar midpoint estimate pushes the
configuration into the already-contradictory large-`Y` branch. -/
theorem mixed_right_side_midpoint_support_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hAB : Disjoint (interior S_A.carrier) (interior S_B.carrier))
    (hBC : Disjoint (interior S_B.carrier) (interior S_C.carrier))
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (hB : RightSideStrip S_B.center)
    (hC : NECornerRegion S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (n : Point)
    (hn : IsSideNormalOf S_B n)
    (hsupport : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) n) :
    False := by
  let β : ℝ := xCoord S_B.center
  let η : ℝ := heightAboveXAxis S_B.center
  let γ : ℝ := xCoord S_C.center
  let ζ : ℝ := heightAboveXAxis S_C.center
  let X : ℝ := β - γ
  let Y : ℝ := ζ - η
  have hdist : 1 ≤ dist S_B.center S_C.center :=
    disjoint_unit_squares_center_distance_ge_one S_B S_C hBC
  have hfacts :=
    mixed_positive_center_facts S_B.center S_C.center
      hnonobtuse hB hC hpos hdist harea
  rcases hfacts with
    ⟨hbeta, heta_nonneg, _heta_half, hgamma_half, hzeta_half, hcorner,
      hX_nonneg, hY_nonneg, hunit_dist, hDlt, hnarrow⟩
  by_cases hY_large : 1 ≤ Y
  · exact mixed_positive_vertical_displacement_contradiction
      S_B.center S_C.center hnonobtuse hpos hB hC hdist harea
      (by simpa [Y, η, ζ])
  · have hY_lt_one : Y < 1 := lt_of_not_ge hY_large
    have hunit_n := isSideNormalOf_coord_sq_sum S_B n hn
    have hX_lt_one : X < 1 := by nlinarith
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
        hX_nonneg hX_lt_one hY_nonneg hY_lt_one hunit_n hsupport_coords with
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
    · exact mixed_right_side_ordered_midpoint_support_contradiction
        S_A S_B S_C hA hAB hBC hnonobtuse hpos hB hC harea
        a c ha0 hac hunit hcarrier hsupport'
    · have hca : c < a := lt_of_not_ge hac
      let h : ℝ := (1 + a + c) / 2
      let p : ℝ := xCoord S_B.center - (1 / 2 : ℝ)
      have hvertical_contact : h ≤ xCoord S_B.center := by
        have hclear := right_side_steep_vertical_clearance_of_disjoint
          S_A S_B hA hAB hB a c ha0 hc0 hca hunit hcarrier
        dsimp [h, p] at hclear ⊢
        linarith
      have hmid_excluded :
          1 ≤ a * X + c * Y := by
        have hinner := inner_sub_left_eq_coords S_B.center S_C.center (point (-a) c)
        rw [hinner] at hsupport'
        simp [point, xCoord, heightAboveXAxis, X, Y, β, η, γ, ζ] at hsupport' ⊢
        nlinarith
      have hlarge_hY : 1 ≤ h * Y :=
        mixed_steep_midpoint_exclusion_forces_large_hY X Y a c h
          hY_nonneg hc0 hca hunit rfl hnarrow hmid_excluded
      have harea_ge :
          1 ≤ η * X + β * Y :=
        mixed_vertical_contact_large_Y_forces_area β η X Y h
          heta_nonneg hX_nonneg hY_nonneg
          (by simpa [β] using hvertical_contact)
          hlarge_hY
      exact not_lt_of_ge harea_ge hDlt

end CenterAreaLemma
