import CenterAreaLemma.Algebra

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

/-- Center-level wrapper for the final mixed side/corner contradiction.

The remaining geometric bridge for the mixed trap is exactly to produce
ordered side-normal data `a,c`, the associated support level
`h = (1+a+c)/2`, vertical contact `h ≤ β`, and midpoint exclusion
`1 ≤ aX+cY`.  Once those data are available, the already-proved mixed algebra
contradicts the strict doubled-area bound. -/
theorem mixed_positive_contact_data_contradiction
    (B C : Point)
    (hnonobtuse : NonObtuseTriangle origin B C)
    (hpos : 0 < signedDoubleArea origin B C)
    (hB : RightSideStrip B)
    (hC : NECornerRegion C)
    (hdist : 1 ≤ dist B C)
    (harea : triangleArea origin B C < (1 / 2 : ℝ))
    (a c h : ℝ)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hh : h = (1 + a + c) / 2)
    (hvertical_contact : h ≤ xCoord B)
    (hmid_excluded :
      1 ≤ a * (xCoord B - xCoord C) +
        c * (heightAboveXAxis C - heightAboveXAxis B)) :
    False := by
  let β : ℝ := xCoord B
  let η : ℝ := heightAboveXAxis B
  let γ : ℝ := xCoord C
  let ζ : ℝ := heightAboveXAxis C
  let X : ℝ := β - γ
  let Y : ℝ := ζ - η
  have hfacts :=
    mixed_positive_center_facts B C hnonobtuse hB hC hpos hdist harea
  rcases hfacts with
    ⟨hbeta, heta_nonneg, _heta_half, hgamma_half, hzeta_half, hcorner,
      hX_nonneg, hY_nonneg, hunit_dist, hDlt, hnarrow⟩
  have harea_ge :
      1 ≤ η * X + β * Y :=
    mixed_right_corner_midpoint_exclusion_forces_area_algebra
      β η γ ζ X Y a c h
      rfl rfl hbeta heta_nonneg hgamma_half hzeta_half hcorner
      hX_nonneg hY_nonneg hunit_dist hnarrow ha0 hac hunit hh
      (by simpa [β] using hvertical_contact)
      (by simpa [β, η, γ, ζ, X, Y] using hmid_excluded)
  exact not_lt_of_ge harea_ge hDlt

/-- Center-level wrapper for the oblique-contact branch of the mixed
side/corner contradiction. -/
theorem mixed_positive_oblique_contact_data_contradiction
    (B C : Point)
    (hnonobtuse : NonObtuseTriangle origin B C)
    (hpos : 0 < signedDoubleArea origin B C)
    (hB : RightSideStrip B)
    (hC : NECornerRegion C)
    (hdist : 1 ≤ dist B C)
    (harea : triangleArea origin B C < (1 / 2 : ℝ))
    (a c h : ℝ)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hh : h = (1 + a + c) / 2)
    (hoblique_contact : h ≤ xCoord B * c + heightAboveXAxis B * a)
    (hmid_excluded :
      1 ≤ a * (xCoord B - xCoord C) +
        c * (heightAboveXAxis C - heightAboveXAxis B)) :
    False := by
  let β : ℝ := xCoord B
  let η : ℝ := heightAboveXAxis B
  let γ : ℝ := xCoord C
  let ζ : ℝ := heightAboveXAxis C
  let X : ℝ := β - γ
  let Y : ℝ := ζ - η
  have hfacts :=
    mixed_positive_center_facts B C hnonobtuse hB hC hpos hdist harea
  rcases hfacts with
    ⟨hbeta, heta_nonneg, heta_half, _hgamma_half, _hzeta_half, _hcorner,
      hX_nonneg, hY_nonneg, _hunit_dist, hDlt, hnarrow⟩
  have harea_ge :
      1 ≤ η * X + β * Y :=
    mixed_oblique_contact_forces_area_algebra β η X Y a c h
      hbeta heta_nonneg heta_half hX_nonneg hY_nonneg hnarrow
      ha0 hac hunit hh
      (by simpa [β, η] using hoblique_contact)
      (by simpa [β, η, γ, ζ, X, Y] using hmid_excluded)
  exact not_lt_of_ge harea_ge hDlt

/-- Easy mixed contradiction when the vertical separation from the side-strip
center to the corner center is already at least one.  This is the
`a = 0, c = 1` instance of the mixed contact-data contradiction. -/
theorem mixed_positive_vertical_displacement_contradiction
    (B C : Point)
    (hnonobtuse : NonObtuseTriangle origin B C)
    (hpos : 0 < signedDoubleArea origin B C)
    (hB : RightSideStrip B)
    (hC : NECornerRegion C)
    (hdist : 1 ≤ dist B C)
    (harea : triangleArea origin B C < (1 / 2 : ℝ))
    (hY : 1 ≤ heightAboveXAxis C - heightAboveXAxis B) :
    False := by
  exact mixed_positive_contact_data_contradiction B C
    hnonobtuse hpos hB hC hdist harea
    0 1 1
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num)
    hB.1
    (by nlinarith)
end CenterAreaLemma
