import CenterAreaLemma.Coordinates

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

/-- In normalized coordinates, the triangle with vertices `(0,0)`, `(t,0)`,
and `C` has area `t * height(C) / 2`.

The hypotheses `1 ≤ t` and `0 ≤ height(C)` are included because they are the
normalization facts that let us remove the absolute value in the determinant.
-/
theorem normalized_triangle_area_formula
    (t : ℝ) (C : Point)
    (ht : 1 ≤ t)
    (hC : 0 ≤ heightAboveXAxis C) :
    triangleArea origin (point t 0) C = t * heightAboveXAxis C / 2 := by
  have ht_nonneg : 0 ≤ t := by linarith
  have hCcoord : 0 ≤ C 1 := by
    simpa [heightAboveXAxis] using hC
  rw [triangleArea, signedDoubleArea]
  simp [origin, point, heightAboveXAxis, abs_of_nonneg ht_nonneg, abs_of_nonneg hCcoord]

/-- For `t ≥ 1`, the inequality `t * h / 2 ≥ 1 / 2` is equivalent to
`h ≥ 1 / t`. -/
theorem base_times_height_ge_half_iff_height_ge_inv
    (t h : ℝ)
    (ht : 1 ≤ t) :
    t * h / 2 ≥ (1 / 2 : ℝ) ↔ h ≥ 1 / t := by
  have htpos : 0 < t := by linarith
  have htne : t ≠ 0 := ne_of_gt htpos
  constructor
  · intro harea
    have hprod : 1 ≤ t * h := by nlinarith
    have hmul : t * (1 / t) ≤ t * h := by
      calc
        t * (1 / t) = 1 := by field_simp [htne]
        _ ≤ t * h := hprod
    exact le_of_mul_le_mul_left hmul htpos
  · intro hh
    have hmul : t * (1 / t) ≤ t * h :=
      mul_le_mul_of_nonneg_left hh (le_of_lt htpos)
    have hprod : 1 ≤ t * h := by
      calc
        1 = t * (1 / t) := by field_simp [htne]
        _ ≤ t * h := hmul
    nlinarith

/-- The center-area goal in normalized coordinates is exactly the height bound
`height(C) ≥ 1 / t`. -/
theorem normalized_area_goal_iff_height_bound
    (t : ℝ) (C : Point)
    (ht : 1 ≤ t)
    (hC : 0 ≤ heightAboveXAxis C) :
    triangleArea origin (point t 0) C ≥ (1 / 2 : ℝ) ↔
      heightAboveXAxis C ≥ 1 / t := by
  rw [normalized_triangle_area_formula t C ht hC]
  exact base_times_height_ge_half_iff_height_ge_inv t (heightAboveXAxis C) ht

/-- In the mixed straight/corner case of `proof.tex`, the relaxed corner
support bound gives `X + Y / 2 < 1` in a strict counterexample.  Together with
the actual center separation `X^2 + Y^2 ≥ 1`, this forces the displacement
from the right-side point to the corner point to be almost vertical. -/
theorem mixed_narrow_of_unit_distance_and_support_bound
    (X Y : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit : 1 ≤ X ^ 2 + Y ^ 2)
    (hsupport : X + Y / 2 < 1) :
    (4 / 5 : ℝ) < Y ∧ X < (3 / 5 : ℝ) := by
  have hY_pos : 0 < Y := by
    by_contra hnot
    have hY_le : Y ≤ 0 := le_of_not_gt hnot
    have hY_zero : Y = 0 := le_antisymm hY_le hY_nonneg
    have hX_lt_one : X < 1 := by nlinarith
    have hX_sq_lt_one : X ^ 2 < 1 := by nlinarith
    nlinarith
  have hX_lt_line : X < 1 - Y / 2 := by linarith
  have hline_pos : 0 < 1 - Y / 2 := lt_of_le_of_lt hX_nonneg hX_lt_line
  have hX_sq_lt : X ^ 2 < (1 - Y / 2) ^ 2 := by
    nlinarith
  have hcircle_lt : 1 < (1 - Y / 2) ^ 2 + Y ^ 2 := by
    nlinarith
  constructor
  · nlinarith
  · nlinarith

/-- The endpoint `γ = 1` in the mixed straight/corner arc check is harmless:
once the displacement has entered the narrow strip `X < 3 / 5`, the unit
distance condition already implies `X / 2 + Y ≥ 1`. -/
theorem mixed_corner_arc_right_endpoint_bound
    (X Y : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit : 1 ≤ X ^ 2 + Y ^ 2)
    (hX_lt : X < (3 / 5 : ℝ)) :
    1 ≤ X / 2 + Y := by
  by_contra hnot
  have hsum_lt : X / 2 + Y < 1 := lt_of_not_ge hnot
  have hY_lt_line : Y < 1 - X / 2 := by linarith
  have hline_pos : 0 < 1 - X / 2 := lt_of_le_of_lt hY_nonneg hY_lt_line
  have hY_sq_lt : Y ^ 2 < (1 - X / 2) ^ 2 := by
    nlinarith
  have hcircle_lt : X ^ 2 + Y ^ 2 < X ^ 2 + (1 - X / 2) ^ 2 := by
    nlinarith
  nlinarith

/-- The simplified support bound for the mixed straight/corner case in
`proof.tex`: the non-obtuse inequality at the corner point makes the level
line through `(1, 1 / 2)` support the allowed part of the rounded corner. -/
theorem mixed_corner_support_bound
    (X Y γ ζ : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hgamma_half : (1 / 2 : ℝ) ≤ γ)
    (hzeta_half : (1 / 2 : ℝ) ≤ ζ)
    (hcorner : (1 / 2 : ℝ) ^ 2 ≤ (γ - (1 / 2 : ℝ)) ^ 2 + (ζ - (1 / 2 : ℝ)) ^ 2)
    (hcorner_nonobtuse : γ * X ≤ ζ * Y) :
    X + Y / 2 ≤ ζ * X + γ * Y := by
  have hgamma_pos : 0 < γ := by linarith
  have hzeta_nonneg : 0 ≤ ζ := by linarith [hzeta_half]
  by_cases hzeta_one : 1 ≤ ζ
  · nlinarith [mul_le_mul_of_nonneg_right hzeta_one hX_nonneg,
      mul_le_mul_of_nonneg_right hgamma_half hY_nonneg]
  · have hzeta_lt_one : ζ < 1 := lt_of_not_ge hzeta_one
    have hX_bound : X ≤ (ζ / γ) * Y := by
      calc
        X = (γ * X) / γ := by field_simp [ne_of_gt hgamma_pos]
        _ ≤ (ζ * Y) / γ := by
          exact div_le_div_of_nonneg_right hcorner_nonobtuse (le_of_lt hgamma_pos)
        _ = (ζ / γ) * Y := by ring
    have hcorner_linear : 0 ≤ ζ * (ζ - 1) + γ * (γ - (1 / 2 : ℝ)) := by
      nlinarith [hcorner, hgamma_half, hzeta_nonneg]
    have hbracket :
        0 ≤ (ζ / γ) * (ζ - 1) + γ - (1 / 2 : ℝ) := by
      have hprod :
          0 ≤ γ * ((ζ / γ) * (ζ - 1) + γ - (1 / 2 : ℝ)) := by
        field_simp [ne_of_gt hgamma_pos]
        nlinarith [hcorner_linear]
      have hprod' :
          0 ≤ ((ζ / γ) * (ζ - 1) + γ - (1 / 2 : ℝ)) * γ := by
        rw [mul_comm]
        exact hprod
      exact nonneg_of_mul_nonneg_left hprod' hgamma_pos
    have hflip : ((ζ / γ) * Y) * (ζ - 1) ≤ X * (ζ - 1) := by
      exact mul_le_mul_of_nonpos_right hX_bound (by linarith)
    have hnonneg :
        0 ≤ Y * ((ζ / γ) * (ζ - 1) + γ - (1 / 2 : ℝ)) := by
      exact mul_nonneg hY_nonneg hbracket
    nlinarith

/-- First coordinate exclusion in the mixed straight/corner case: if the
right-side center has `η ≥ 1`, then the doubled area is already at least `1`.
This is used contrapositively in `proof.tex`. -/
theorem mixed_eta_lt_one_of_area_lt_one
    (β η X Y : ℝ)
    (hbeta : 1 ≤ β)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hDlt : η * X + β * Y < 1) :
    η < 1 := by
  by_contra hnot
  have heta_ge_one : 1 ≤ η := le_of_not_gt hnot
  have hsum_ge_one : 1 ≤ X + Y := by
    by_contra hsum_not
    have hsum_lt : X + Y < 1 := lt_of_not_ge hsum_not
    have hxy_nonneg : 0 ≤ X * Y := mul_nonneg hX_nonneg hY_nonneg
    nlinarith [hunit_dist, hsum_lt, hX_nonneg, hY_nonneg, hxy_nonneg]
  have hD_ge_sum : X + Y ≤ η * X + β * Y := by
    have hX_le : X ≤ η * X := by
      simpa using mul_le_mul_of_nonneg_right heta_ge_one hX_nonneg
    have hY_le : Y ≤ β * Y := by
      simpa using mul_le_mul_of_nonneg_right hbeta hY_nonneg
    nlinarith
  nlinarith

/-- In the narrow mixed region, strict doubled area gives the useful bound
`β < 5 / 4`. -/
theorem mixed_beta_lt_five_quarters_of_area_lt_one
    (β η X Y : ℝ)
    (heta_nonneg : 0 ≤ η)
    (hX_nonneg : 0 ≤ X)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (hDlt : η * X + β * Y < 1) :
    β < (5 / 4 : ℝ) := by
  have h_etaX_nonneg : 0 ≤ η * X := mul_nonneg heta_nonneg hX_nonneg
  have hbetaY_lt_one : β * Y < 1 := by nlinarith
  by_contra hnot
  have hbeta_ge : (5 / 4 : ℝ) ≤ β := le_of_not_gt hnot
  nlinarith

/-- Second coordinate exclusion in the mixed straight/corner case: the
corner-center coordinate `γ` is strictly below `1` in a strict counterexample.
This is the algebraic form of the argument using the non-obtuse inequality at
`C` in `proof.tex`. -/
theorem mixed_gamma_lt_one_of_area_lt_one
    (γ ζ X Y : ℝ)
    (hgamma_half : (1 / 2 : ℝ) ≤ γ)
    (hzeta_half : (1 / 2 : ℝ) ≤ ζ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hcorner_nonobtuse : γ * X ≤ ζ * Y)
    (hDlt : ζ * X + γ * Y < 1) :
    γ < 1 := by
  by_contra hnot
  have hgamma_ge_one : 1 ≤ γ := le_of_not_gt hnot
  have hgamma_pos : 0 < γ := by linarith
  have hzeta_nonneg : 0 ≤ ζ := by linarith
  by_cases hY_pos : 0 < Y
  · have hD_nonneg : 0 ≤ ζ * X + γ * Y := by
      nlinarith [mul_nonneg hzeta_nonneg hX_nonneg,
        mul_nonneg (le_of_lt hgamma_pos) hY_nonneg]
    have hzx_ge : γ * X ^ 2 ≤ ζ * Y * X := by
      have h := mul_le_mul_of_nonneg_right hcorner_nonobtuse hX_nonneg
      nlinarith
    have hDY_ge_one : 1 ≤ (ζ * X + γ * Y) * Y := by
      nlinarith [hunit_dist, hgamma_ge_one, hzx_ge]
    by_cases hY_le_one : Y ≤ 1
    · have hDY_lt_Y : (ζ * X + γ * Y) * Y < 1 * Y :=
        mul_lt_mul_of_pos_right hDlt hY_pos
      nlinarith
    · have hY_gt_one : 1 < Y := lt_of_not_ge hY_le_one
      have hD_ge_gammaY : γ * Y ≤ ζ * X + γ * Y := by
        nlinarith [mul_nonneg hzeta_nonneg hX_nonneg]
      have hgammaY_gt_one : 1 < γ * Y := by
        nlinarith
      nlinarith
  · have hY_zero : Y = 0 := le_antisymm (le_of_not_gt hY_pos) hY_nonneg
    have hX_zero : X = 0 := by
      nlinarith [hcorner_nonobtuse, hgamma_pos, hX_nonneg, hY_zero]
    nlinarith

end CenterAreaLemma
