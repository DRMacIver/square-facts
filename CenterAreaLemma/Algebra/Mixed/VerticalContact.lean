import CenterAreaLemma.Algebra.Mixed.Corner

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

/-- Easy large-`Y` branch of the mixed vertical-contact estimate in
`proof.tex`: vertical contact and `hY ≥ 1` already force doubled area at
least `1`. -/
theorem mixed_vertical_contact_large_Y_forces_area
    (β η X Y h : ℝ)
    (heta_nonneg : 0 ≤ η)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hvertical_contact : h ≤ β)
    (hlargeY : 1 ≤ h * Y) :
    1 ≤ η * X + β * Y := by
  have h_etaX_nonneg : 0 ≤ η * X := mul_nonneg heta_nonneg hX_nonneg
  have hbetaY_ge : h * Y ≤ β * Y := by
    exact mul_le_mul_of_nonneg_right hvertical_contact hY_nonneg
  nlinarith

/-- Horizontal-clearance branch of the mixed vertical-contact estimate:
once `ζ ≥ 1` and the horizontal endpoint inequality gives `1 ≤ X + zY`,
the corner-center area expression is already at least `1`. -/
theorem mixed_vertical_contact_horizontal_clearance_forces_area
    (X Y γ ζ z : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hgamma_z : z ≤ γ)
    (hzeta_ge_one : 1 ≤ ζ)
    (hendpoint : 1 ≤ X + z * Y) :
    1 ≤ ζ * X + γ * Y := by
  have hζX : X ≤ ζ * X := by
    simpa using mul_le_mul_of_nonneg_right hzeta_ge_one hX_nonneg
  have hzY : z * Y ≤ γ * Y := by
    exact mul_le_mul_of_nonneg_right hgamma_z hY_nonneg
  nlinarith

/-- In mixed coordinates, the two determinant expressions used in `proof.tex`
agree: `D = ηX + βY = ζX + γY`. -/
theorem mixed_area_eta_beta_eq_zeta_gamma
    (β η γ ζ X Y : ℝ)
    (hXdef : X = β - γ)
    (hYdef : Y = ζ - η) :
    η * X + β * Y = ζ * X + γ * Y := by
  subst X
  subst Y
  ring

/-- In the vertical-contact branch of the mixed proof, `β = γ + X` and
`h ≤ β` imply `h - X ≤ γ`. -/
theorem mixed_vertical_contact_gamma_ge_h_sub_X
    (β γ X h : ℝ)
    (hXdef : X = β - γ)
    (hvertical_contact : h ≤ β) :
    h - X ≤ γ := by
  subst X
  linarith

set_option linter.style.maxHeartbeats false in
set_option maxHeartbeats 800000 in
/-- Inequality (19) from the mixed vertical-contact proof in `proof.tex`.

If the side square excludes the midpoint in the direction `(a,c)` and the
configuration is still in the narrow strict-counterexample region, then the
horizontal endpoint already gives `1 ≤ X + (h - X)Y`. -/
theorem mixed_horizontal_endpoint_forces_area
    (X Y a c h : ℝ)
    (hY_nonneg : 0 ≤ Y)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hh : h = (1 + a + c) / 2)
    (hnarrow : X + Y / 2 < 1)
    (hmid : 1 ≤ a * X + c * Y)
    (hsmallY : h * Y < 1) :
    1 ≤ X + (h - X) * Y := by
  have hc_nonneg : 0 ≤ c := le_trans ha0 hac
  have hc_pos : 0 < c := by nlinarith [hunit, ha0, hac]
  have htwoc_pos : 0 < 2 * c - a := by nlinarith [hc_pos, ha0, hac]
  have ha_pos : 0 < a := by
    by_contra hnot
    have ha_zero : a = 0 := by linarith
    have hc_one : c = 1 := by
      nlinarith [hunit, hc_nonneg, sq_nonneg (c - 1)]
    have hh_one : h = 1 := by
      rw [hh, ha_zero, hc_one]
      norm_num
    have hY_ge_one : 1 ≤ Y := by nlinarith [hmid, ha_zero, hc_one]
    have hY_lt_one : Y < 1 := by nlinarith [hsmallY, hh_one]
    linarith
  have hsum_ge_one : 1 ≤ a + c := by
    nlinarith [hunit, ha0, hac, sq_nonneg (a + c - 1)]
  have h_ge_one : 1 ≤ h := by
    rw [hh]
    linarith
  have hY_lt_one : Y < 1 := by nlinarith [hsmallY, h_ge_one, hY_nonneg]
  let Y0 : ℝ := 2 * (1 - a) / (2 * c - a)
  let Yv : ℝ := (1 + c - a * h) / (2 * c)
  have hY0_lt_Y : Y0 < Y := by
    have hX_lt : X < 1 - Y / 2 := by linarith
    have hstrict : 1 < a * (1 - Y / 2) + c * Y := by
      nlinarith
    dsimp [Y0]
    rw [div_lt_iff₀ htwoc_pos]
    nlinarith
  have hY0_le_Y : Y0 ≤ Y := le_of_lt hY0_lt_Y
  have hY0_sub_Yv :
      Y0 - Yv =
        (1 - c) * (c ^ 2 + 4 * c - 1 - a * (3 * c - 1)) /
          (4 * c * (2 * c - a)) := by
    dsimp [Y0, Yv]
    rw [hh]
    field_simp [ne_of_gt hc_pos, ne_of_gt htwoc_pos]
    nlinarith [hunit]
  have hYv_le_Y0 : Yv ≤ Y0 := by
    have hnonneg :=
      mixed_horizontal_endpoint_vertex_before_interval_ac a c ha0 hac hunit
    nlinarith [hY0_sub_Yv, hnonneg]
  let F : ℝ → ℝ := fun y => (1 - c * y) * (1 - y) - a * (1 - h * y)
  have hF_Y0_id :
      F Y0 =
        a * (1 - a) * (-a ^ 2 + a * c + 2 * c ^ 2 - 4 * c + 2) /
          (2 * c - a) ^ 2 := by
    have htwoc_ne : 2 * c - a ≠ 0 := ne_of_gt htwoc_pos
    have htwoc_ne' : c * 2 - a ≠ 0 := by linarith
    have htwoc_sq_ne : (2 * c - a) ^ 2 ≠ 0 := pow_ne_zero 2 htwoc_ne
    have hden_exp_ne : -(c * a * 4) + c ^ 2 * 4 + a ^ 2 ≠ 0 := by
      have hid : -(c * a * 4) + c ^ 2 * 4 + a ^ 2 = (2 * c - a) ^ 2 := by ring
      rw [hid]
      exact htwoc_sq_ne
    dsimp [F, Y0]
    rw [hh]
    field_simp [htwoc_ne, htwoc_ne', htwoc_sq_ne, hden_exp_ne]
    ring_nf
  have hF_Y0_nonneg : 0 ≤ F Y0 := by
    have hnonneg :=
      mixed_horizontal_endpoint_value_ac_nonneg a c ha0 hac hunit
    nlinarith [hF_Y0_id, hnonneg]
  have hF_diff :
      F Y - F Y0 = c * (Y - Y0) * (Y + Y0 - 2 * Yv) := by
    dsimp [F, Yv]
    rw [hh]
    field_simp [ne_of_gt hc_pos]
    ring
  have hY_plus : 0 ≤ Y + Y0 - 2 * Yv := by
    nlinarith [hY0_le_Y, hYv_le_Y0]
  have hF_Y_nonneg : 0 ≤ F Y := by
    have hdiff_nonneg : 0 ≤ F Y - F Y0 := by
      rw [hF_diff]
      exact mul_nonneg (mul_nonneg (le_of_lt hc_pos) (sub_nonneg.mpr hY0_le_Y)) hY_plus
    nlinarith
  have hX_lower : (1 - c * Y) / a ≤ X := by
    rw [div_le_iff₀ ha_pos]
    nlinarith
  have hbase_endpoint :
      1 ≤ h * Y + ((1 - c * Y) / a) * (1 - Y) := by
    have hFY_exp :
        0 ≤ (1 - c * Y) * (1 - Y) - a * (1 - h * Y) := by
      simpa [F] using hF_Y_nonneg
    have hmul : a * (1 - h * Y) ≤ (1 - c * Y) * (1 - Y) := by
      linarith
    have hmul' : (1 - h * Y) * a ≤ (1 - c * Y) * (1 - Y) := by
      linarith
    have hdiv : 1 - h * Y ≤ ((1 - c * Y) * (1 - Y)) / a := by
      exact (le_div_iff₀ ha_pos).2 hmul'
    have hrewrite :
        ((1 - c * Y) * (1 - Y)) / a = ((1 - c * Y) / a) * (1 - Y) := by
      field_simp [ne_of_gt ha_pos]
    rw [hrewrite] at hdiv
    linarith
  have hscaled :
      ((1 - c * Y) / a) * (1 - Y) ≤ X * (1 - Y) := by
    exact mul_le_mul_of_nonneg_right hX_lower (by linarith)
  have htarget_expr : X + (h - X) * Y = h * Y + X * (1 - Y) := by
    ring
  rw [htarget_expr]
  nlinarith

set_option linter.style.maxHeartbeats false in
set_option maxHeartbeats 800000 in
/-- Lower-endpoint scalar estimate in the residual mixed corner-arc branch.

After the arc is replaced by the line `ν = 1 / 2 - ξ / 2`, the endpoint
`ξ₀ = (a + c) / 2 - X` gives the displayed inequality. -/
theorem mixed_vertical_contact_lower_endpoint_line_forces_area
    (X Y a c h : ℝ)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hh : h = (1 + a + c) / 2)
    (hmid : 1 ≤ a * X + c * Y)
    (hsmallY : h * Y < 1) :
    1 ≤ X + Y / 2 + (((a + c) / 2 - X) / 2) := by
  have hc_nonneg : 0 ≤ c := le_trans ha0 hac
  have hc_pos : 0 < c := by nlinarith [hunit, ha0, hac]
  have ha_pos : 0 < a := by
    by_contra hnot
    have ha_zero : a = 0 := by linarith
    have hc_one : c = 1 := by nlinarith [hunit, hc_nonneg, sq_nonneg (c - 1)]
    have hh_one : h = 1 := by
      rw [hh, ha_zero, hc_one]
      norm_num
    have hmid' : 1 ≤ Y := by
      rw [ha_zero, hc_one] at hmid
      nlinarith
    have hY_ge_one : 1 ≤ Y := hmid'
    have hY_lt_one : Y < 1 := by nlinarith [hsmallY, hh_one]
    linarith
  have hsum_ge_one : 1 ≤ a + c := by
    nlinarith [hunit, ha0, hac, sq_nonneg (a + c - 1)]
  have h_pos : 0 < h := by
    rw [hh]
    nlinarith
  have hY_lt_inv : Y < 1 / h := by
    rw [lt_div_iff₀ h_pos]
    nlinarith
  have hX_lower : (1 - c * Y) / a ≤ X := by
    rw [div_le_iff₀ ha_pos]
    nlinarith
  have hslope_nonpos : 0 ≤ c / (2 * a) - (1 / 2 : ℝ) := by
    rw [sub_nonneg]
    rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 2) (mul_pos (by norm_num) ha_pos)]
    nlinarith
  have hlinear_Y :
      (1 - c * (1 / h)) / (2 * a) + (1 / h) / 2 + (a + c) / 4 - 1 ≤
        (1 - c * Y) / (2 * a) + Y / 2 + (a + c) / 4 - 1 := by
    have hcoeff_nonneg : 0 ≤ c / (2 * a) - (1 / 2 : ℝ) := hslope_nonpos
    have hprod := mul_nonneg (sub_nonneg.mpr (le_of_lt hY_lt_inv)) hcoeff_nonneg
    have hdiff :
        ((1 - c * Y) / (2 * a) + Y / 2 + (a + c) / 4 - 1) -
          ((1 - c * (1 / h)) / (2 * a) + (1 / h) / 2 + (a + c) / 4 - 1) =
            (1 / h - Y) * (c / (2 * a) - (1 / 2 : ℝ)) := by
      field_simp [ne_of_gt ha_pos, ne_of_gt h_pos]
      ring
    nlinarith
  have hendpoint_nonneg :
      0 ≤ (1 - c * (1 / h)) / (2 * a) + (1 / h) / 2 + (a + c) / 4 - 1 := by
    have hsign := mixed_corner_endpoint_deficit_ac_nonneg a c ha_pos hac hunit
    have hidentity :
        (1 - c * (1 / h)) / (2 * a) + (1 / h) / 2 + (a + c) / 4 - 1 =
          (1 - c) * (3 * a + 2 * c ^ 2 - c - 1) /
            (4 * a * (1 + a + c)) := by
      rw [hh]
      field_simp [ne_of_gt ha_pos, ne_of_gt h_pos]
      ring_nf
      nlinarith [hunit]
    nlinarith [hidentity, hsign]
  have hbase_nonneg :
      0 ≤ (1 - c * Y) / (2 * a) + Y / 2 + (a + c) / 4 - 1 := by
    linarith
  have htarget_nonneg :
      0 ≤ X / 2 + Y / 2 + (a + c) / 4 - 1 := by
    have hmul := mul_le_mul_of_nonneg_right hX_lower (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hmul' : (1 - c * Y) / (2 * a) ≤ X / 2 := by
      calc
        (1 - c * Y) / (2 * a) = ((1 - c * Y) / a) * (1 / 2) := by
          field_simp [ne_of_gt ha_pos]
        _ ≤ X * (1 / 2) := hmul
        _ = X / 2 := by ring
    linarith
  nlinarith

set_option linter.style.maxHeartbeats false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 800000 in
/-- Left part of the residual mixed corner-arc branch.

When the corner parameter `ξ = γ - 1 / 2` is at most `2 / 5`, the quarter
circle lies above the simple line `ν = 1 / 2 - ξ / 2`, and the lower-endpoint
scalar estimate finishes the area bound. -/
theorem mixed_vertical_contact_corner_arc_left_forces_area
    (X Y γ ζ a c h : ℝ)
    (hgamma_half : (1 / 2 : ℝ) ≤ γ)
    (hzeta_half : (1 / 2 : ℝ) ≤ ζ)
    (hcorner : (1 / 2 : ℝ) ^ 2 ≤ (γ - (1 / 2 : ℝ)) ^ 2 + (ζ - (1 / 2 : ℝ)) ^ 2)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hnarrow : X + Y / 2 < 1)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hh : h = (1 + a + c) / 2)
    (hmid_excluded : 1 ≤ a * X + c * Y)
    (hsmallY : h * Y < 1)
    (hz_half : (1 / 2 : ℝ) ≤ h - X)
    (hgamma_z : h - X ≤ γ)
    (hgamma_le_left : γ - (1 / 2 : ℝ) ≤ (2 / 5 : ℝ)) :
    1 ≤ ζ * X + γ * Y := by
  let ξ : ℝ := γ - (1 / 2 : ℝ)
  let ν : ℝ := ζ - (1 / 2 : ℝ)
  have hξ0 : 0 ≤ ξ := by dsimp [ξ]; linarith
  have hν0 : 0 ≤ ν := by dsimp [ν]; linarith
  have hξ1 : ξ ≤ (2 / 5 : ℝ) := by simpa [ξ] using hgamma_le_left
  have hinside_nonneg : 0 ≤ (1 / 2 : ℝ) ^ 2 - ξ ^ 2 := by
    nlinarith [hξ0, hξ1]
  have hν_sq : ((1 / 2 : ℝ) ^ 2 - ξ ^ 2) ≤ ν ^ 2 := by
    dsimp [ξ, ν] at *
    nlinarith [hcorner]
  have hsqrt_le_ν : Real.sqrt ((1 / 2 : ℝ) ^ 2 - ξ ^ 2) ≤ ν := by
    have hsqrt_nonneg : 0 ≤ Real.sqrt ((1 / 2 : ℝ) ^ 2 - ξ ^ 2) :=
      Real.sqrt_nonneg _
    exact (sq_le_sq₀ hsqrt_nonneg hν0).mp (by
      rw [Real.sq_sqrt hinside_nonneg]
      exact hν_sq)
  have hline_sqrt :
      (1 / 2 : ℝ) - ξ / 2 ≤ Real.sqrt ((1 / 2 : ℝ) ^ 2 - ξ ^ 2) :=
    quarter_circle_above_half_minus_half ξ hξ0 hξ1
  have hν_line : (1 / 2 : ℝ) - ξ / 2 ≤ ν := le_trans hline_sqrt hsqrt_le_ν
  have hnarrow_bounds := mixed_narrow_of_unit_distance_and_support_bound X Y
    hX_nonneg hY_nonneg hunit_dist hnarrow
  have hY_minus : (1 / 2 : ℝ) ≤ Y - X / 2 := by
    nlinarith [hnarrow_bounds.1, hnarrow_bounds.2]
  have hx0_le_ξ : (a + c) / 2 - X ≤ ξ := by
    dsimp [ξ]
    rw [hh] at hgamma_z
    nlinarith
  have hendpoint :
      1 ≤ X + Y / 2 + (((a + c) / 2 - X) / 2) :=
    mixed_vertical_contact_lower_endpoint_line_forces_area X Y a c h
      ha0 hac hunit hh hmid_excluded hsmallY
  have hD_lower :
      X + Y / 2 + (((a + c) / 2 - X) / 2) ≤ ζ * X + γ * Y := by
    have hζ_lower : 1 - ξ / 2 ≤ ζ := by
      dsimp [ν] at hν_line
      linarith [hν_line]
    have hγ_def : γ = ξ + (1 / 2 : ℝ) := by dsimp [ξ]; ring
    rw [hγ_def]
    have hζX := mul_le_mul_of_nonneg_right hζ_lower hX_nonneg
    have hξY : ((a + c) / 2 - X) / 2 ≤ ξ * (Y - X / 2) := by
      have hx0_nonneg : 0 ≤ (a + c) / 2 - X := by
        rw [hh] at hz_half
        nlinarith
      have h1 : ((a + c) / 2 - X) * (1 / 2 : ℝ) ≤ ξ * (Y - X / 2) := by
        have hmul1 := mul_le_mul hx0_le_ξ hY_minus (by norm_num : (0 : ℝ) ≤ 1 / 2) hξ0
        nlinarith
      nlinarith
    nlinarith
  exact le_trans hendpoint hD_lower

set_option linter.style.maxHeartbeats false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 800000 in
/-- Right part of the residual mixed corner-arc branch.

This is the remaining chord/concavity part of the one-dimensional arc
argument, after the left segment `γ - 1 / 2 ≤ 2 / 5` has been proved. -/
theorem mixed_vertical_contact_corner_arc_right_forces_area
    (X Y γ ζ a c h : ℝ)
    (hgamma_half : (1 / 2 : ℝ) ≤ γ)
    (hzeta_half : (1 / 2 : ℝ) ≤ ζ)
    (hcorner : (1 / 2 : ℝ) ^ 2 ≤ (γ - (1 / 2 : ℝ)) ^ 2 + (ζ - (1 / 2 : ℝ)) ^ 2)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hnarrow : X + Y / 2 < 1)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hh : h = (1 + a + c) / 2)
    (hmid_excluded : 1 ≤ a * X + c * Y)
    (hsmallY : h * Y < 1)
    (hz_half : (1 / 2 : ℝ) ≤ h - X)
    (hgamma_z : h - X ≤ γ)
    (hgamma_gt_left : (2 / 5 : ℝ) < γ - (1 / 2 : ℝ)) :
    1 ≤ ζ * X + γ * Y := by
  by_cases hγ_ge_one : 1 ≤ γ
  · have hnarrow_bounds := mixed_narrow_of_unit_distance_and_support_bound X Y
      hX_nonneg hY_nonneg hunit_dist hnarrow
    have hend : 1 ≤ X / 2 + Y :=
      mixed_corner_arc_right_endpoint_bound X Y hX_nonneg hY_nonneg hunit_dist hnarrow_bounds.2
    have hζX : X / 2 ≤ ζ * X := by
      calc
        X / 2 = (1 / 2 : ℝ) * X := by ring
        _ ≤ ζ * X := mul_le_mul_of_nonneg_right hzeta_half hX_nonneg
    have hγY : Y ≤ γ * Y := by
      simpa using mul_le_mul_of_nonneg_right hγ_ge_one hY_nonneg
    nlinarith
  · have hγ_lt_one : γ < 1 := lt_of_not_ge hγ_ge_one
    have hζ_chord : (3 / 2 : ℝ) - 3 * (γ - (1 / 2 : ℝ)) ≤ ζ - (1 / 2 : ℝ) := by
      -- The lower quarter-circle is above the chord from `ξ = 2 / 5` to `ξ = 1 / 2`.
      have hξ_gt : (2 / 5 : ℝ) < γ - (1 / 2 : ℝ) := hgamma_gt_left
      have hξ_lt : γ - (1 / 2 : ℝ) < (1 / 2 : ℝ) := by linarith
      have hν_nonneg : 0 ≤ ζ - (1 / 2 : ℝ) := by linarith
      have hline_nonneg : 0 ≤ (3 / 2 : ℝ) - 3 * (γ - (1 / 2 : ℝ)) := by linarith
      by_contra hnot
      have hlt : ζ - (1 / 2 : ℝ) < (3 / 2 : ℝ) - 3 * (γ - (1 / 2 : ℝ)) :=
        lt_of_not_ge hnot
      have hsquare_lt :
          (ζ - (1 / 2 : ℝ)) ^ 2 < ((3 / 2 : ℝ) - 3 * (γ - (1 / 2 : ℝ))) ^ 2 := by
        exact (sq_lt_sq₀ hν_nonneg hline_nonneg).2 hlt
      have hchord_circle :
          (γ - (1 / 2 : ℝ)) ^ 2 + ((3 / 2 : ℝ) - 3 * (γ - (1 / 2 : ℝ))) ^ 2 ≤
            (1 / 2 : ℝ) ^ 2 := by
        nlinarith [hξ_gt, hξ_lt]
      nlinarith
    have hζ_lower : (7 / 2 : ℝ) - 3 * γ ≤ ζ := by nlinarith [hζ_chord]
    have hζX := mul_le_mul_of_nonneg_right hζ_lower hX_nonneg
    by_cases hY_ge_3X : 3 * X ≤ Y
    · have hc_nonneg : 0 ≤ c := le_trans ha0 hac
      have hc_le_one : c ≤ 1 := by nlinarith [hunit, hc_nonneg, sq_nonneg (c - 1)]
      have hYc_lower : 1 ≤ Y * (c + a / 3) := by
        have hax_le : a * X ≤ a * (Y / 3) := by
          exact mul_le_mul_of_nonneg_left (by linarith) ha0
        nlinarith
      have hcoeff_nonneg : 0 ≤ c + a / 3 := by nlinarith
      have hupper_mul : Y * (c + a / 3) < (2 / (1 + a + c)) * (c + a / 3) := by
        have hden_pos : 0 < 1 + a + c := by nlinarith [ha0, hc_nonneg]
        have hY_upper : Y < 2 / (1 + a + c) := by
          rw [hh] at hsmallY
          rw [lt_div_iff₀ hden_pos]
          nlinarith
        exact mul_lt_mul_of_pos_right hY_upper
          (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (by nlinarith [hc_le_one]))
      have hfrac_le_one : (2 / (1 + a + c)) * (c + a / 3) ≤ 1 := by
        have hden_pos : 0 < 1 + a + c := by nlinarith [ha0, hc_nonneg]
        rw [div_mul_eq_mul_div]
        rw [div_le_iff₀ hden_pos]
        nlinarith [hc_le_one]
      nlinarith
    · have hY_lt_3X : Y < 3 * X := lt_of_not_ge hY_ge_3X
      have hnarrow_bounds := mixed_narrow_of_unit_distance_and_support_bound X Y
        hX_nonneg hY_nonneg hunit_dist hnarrow
      have hend : 1 ≤ X / 2 + Y :=
        mixed_corner_arc_right_endpoint_bound X Y hX_nonneg hY_nonneg hunit_dist hnarrow_bounds.2
      have hlower_endpoint :
          X / 2 + Y ≤ ((7 / 2 : ℝ) - 3 * γ) * X + γ * Y := by
        have hgap_nonneg : 0 ≤ (1 - γ) * (3 * X - Y) := by
          exact mul_nonneg (by linarith) (by linarith)
        have hidentity :
            ((7 / 2 : ℝ) - 3 * γ) * X + γ * Y - (X / 2 + Y) =
              (1 - γ) * (3 * X - Y) := by
          ring
        nlinarith
      have hline_le_actual :
          ((7 / 2 : ℝ) - 3 * γ) * X + γ * Y ≤ ζ * X + γ * Y := by
        linarith
      exact le_trans hend (le_trans hlower_endpoint hline_le_actual)

/-- Residual corner-arc branch of the small-`Y` mixed vertical-contact proof.

The horizontal-clearance branch is proved in
`mixed_vertical_contact_small_Y_endpoint_forces_area_algebra` using
`mixed_horizontal_endpoint_forces_area`; this theorem isolates the remaining
case `ζ < 1`, where `C` lies on the rounded northeast corner arc. -/
theorem mixed_vertical_contact_small_Y_corner_arc_forces_area_algebra
    (β η γ ζ X Y a c h : ℝ)
    (hXdef : X = β - γ)
    (hYdef : Y = ζ - η)
    (hgamma_half : (1 / 2 : ℝ) ≤ γ)
    (hzeta_half : (1 / 2 : ℝ) ≤ ζ)
    (hcorner : (1 / 2 : ℝ) ^ 2 ≤ (γ - (1 / 2 : ℝ)) ^ 2 + (ζ - (1 / 2 : ℝ)) ^ 2)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hnarrow : X + Y / 2 < 1)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hh : h = (1 + a + c) / 2)
    (_hvertical_contact : h ≤ β)
    (hmid_excluded : 1 ≤ a * X + c * Y)
    (hsmallY : h * Y < 1)
    (hz_half : (1 / 2 : ℝ) ≤ h - X)
    (hgamma_z : h - X ≤ γ)
    (_hzeta_lt_one : ζ < 1) :
    1 ≤ η * X + β * Y := by
  have hid :
      η * X + β * Y = ζ * X + γ * Y :=
    mixed_area_eta_beta_eq_zeta_gamma β η γ ζ X Y hXdef hYdef
  rw [hid]
  by_cases hleft : γ - (1 / 2 : ℝ) ≤ (2 / 5 : ℝ)
  · exact mixed_vertical_contact_corner_arc_left_forces_area X Y γ ζ a c h
      hgamma_half hzeta_half hcorner hX_nonneg hY_nonneg hunit_dist hnarrow
      ha0 hac hunit hh hmid_excluded hsmallY hz_half hgamma_z hleft
  · exact mixed_vertical_contact_corner_arc_right_forces_area X Y γ ζ a c h
      hgamma_half hzeta_half hcorner hX_nonneg hY_nonneg hunit_dist hnarrow
      ha0 hac hunit hh hmid_excluded hsmallY hz_half hgamma_z (lt_of_not_ge hleft)

/-- Remaining small-`Y` endpoint obligation in the mixed vertical-contact branch
of `proof.tex`.

The wrapper theorem below proves the large-`Y` branch, the determinant identity,
`h - X ≤ γ`, and the midpoint-exclusion z-bound `1 / 2 ≤ h - X`.  What remains
is the small-`Y` endpoint argument in `proof.tex`: horizontal clearance is
handled by inequality (19), and otherwise the lower rounded-corner arc is
reduced to the small parameter bound `0 ≤ ξ₀ ≤ U ≤ 2 / 5` plus the monotone
endpoint check at `Y = 1 / h` and `X = (1 - c / h) / a`. -/
theorem mixed_vertical_contact_small_Y_endpoint_forces_area_algebra
    (β η γ ζ X Y a c h : ℝ)
    (hXdef : X = β - γ)
    (hYdef : Y = ζ - η)
    (hgamma_half : (1 / 2 : ℝ) ≤ γ)
    (hzeta_half : (1 / 2 : ℝ) ≤ ζ)
    (hcorner : (1 / 2 : ℝ) ^ 2 ≤ (γ - (1 / 2 : ℝ)) ^ 2 + (ζ - (1 / 2 : ℝ)) ^ 2)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hnarrow : X + Y / 2 < 1)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hh : h = (1 + a + c) / 2)
    (hvertical_contact : h ≤ β)
    (hmid_excluded : 1 ≤ a * X + c * Y)
    (hsmallY : h * Y < 1)
    (hz_half : (1 / 2 : ℝ) ≤ h - X)
    (hgamma_z : h - X ≤ γ) :
    1 ≤ η * X + β * Y := by
  by_cases hzeta_ge_one : 1 ≤ ζ
  · have hendpoint :
        1 ≤ X + (h - X) * Y :=
      mixed_horizontal_endpoint_forces_area X Y a c h
        hY_nonneg ha0 hac hunit hh hnarrow hmid_excluded hsmallY
    have hcorner_area :
        1 ≤ ζ * X + γ * Y :=
      mixed_vertical_contact_horizontal_clearance_forces_area X Y γ ζ (h - X)
        hX_nonneg hY_nonneg hgamma_z hzeta_ge_one hendpoint
    have hid :
        η * X + β * Y = ζ * X + γ * Y :=
      mixed_area_eta_beta_eq_zeta_gamma β η γ ζ X Y hXdef hYdef
    rw [hid]
    exact hcorner_area
  · exact mixed_vertical_contact_small_Y_corner_arc_forces_area_algebra
      β η γ ζ X Y a c h
      hXdef hYdef hgamma_half hzeta_half hcorner hX_nonneg hY_nonneg hunit_dist
      hnarrow ha0 hac hunit hh hvertical_contact hmid_excluded hsmallY
      hz_half hgamma_z (lt_of_not_ge hzeta_ge_one)

/-- Algebraic target for the mixed right-side/corner case in `proof.tex`.

Here `B = (β, η)` is in the right-side cone, `C = (γ, ζ)` is in the northeast
corner cone, `X = β - γ`, and `Y = ζ - η`.  The condition
`a * X + c * Y ≥ 1` is exactly the statement that the chosen orientation of
`S_B` excludes the midpoint `(B + C) / 2` through the side facing `C`.

The TeX proof shows that the corner square cannot be the one that excludes the
midpoint; hence, in the remaining positive-tilt branch for `S_B`, the side
square must satisfy this midpoint-exclusion inequality.  The opposite tilt sign
is already an overlap case, and in the remaining vertical contact pattern this
midpoint-exclusion scenario forces the doubled area `D = η * X + β * Y` to be
at least `1`.
-/
theorem mixed_right_corner_midpoint_exclusion_forces_area_algebra
    (β η γ ζ X Y a c h : ℝ)
    (hXdef : X = β - γ)
    (hYdef : Y = ζ - η)
    (_hbeta : 1 ≤ β)
    (heta_nonneg : 0 ≤ η)
    (hgamma_half : (1 / 2 : ℝ) ≤ γ)
    (hzeta_half : (1 / 2 : ℝ) ≤ ζ)
    (hcorner : (1 / 2 : ℝ) ^ 2 ≤ (γ - (1 / 2 : ℝ)) ^ 2 + (ζ - (1 / 2 : ℝ)) ^ 2)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hnarrow : X + Y / 2 < 1)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hh : h = (1 + a + c) / 2)
    (hvertical_contact : h ≤ β)
    (hmid_excluded : 1 ≤ a * X + c * Y) :
    1 ≤ η * X + β * Y := by
  by_cases hlargeY : 1 ≤ h * Y
  · exact mixed_vertical_contact_large_Y_forces_area β η X Y h
      heta_nonneg hX_nonneg hY_nonneg hvertical_contact hlargeY
  · have hsmallY : h * Y < 1 := lt_of_not_ge hlargeY
    have hX_le : X ≤ (a + c) / 2 :=
      mixed_vertical_midpoint_exclusion_forces_X_le a c X Y
        ha0 hac hunit hnarrow hmid_excluded
    have hz_half : (1 / 2 : ℝ) ≤ h - X := by
      rw [hh]
      linarith
    have hgamma_z : h - X ≤ γ :=
      mixed_vertical_contact_gamma_ge_h_sub_X β γ X h hXdef hvertical_contact
    exact mixed_vertical_contact_small_Y_endpoint_forces_area_algebra
      β η γ ζ X Y a c h
      hXdef hYdef hgamma_half hzeta_half hcorner hX_nonneg hY_nonneg hunit_dist
      hnarrow ha0 hac hunit hh hvertical_contact hmid_excluded hsmallY
      hz_half hgamma_z


end CenterAreaLemma
