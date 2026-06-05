import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

namespace CenterAreaLemma

/-- The positive quadrant outside the radius-`1/2` disk lies above the
line `u + v = 1/2`. -/
theorem large_vertical_nonaxis_nw_steep_quarter_disk_line_bound
    (u v : ℝ)
    (hu0 : 0 ≤ u)
    (hv0 : 0 ≤ v)
    (hradius : (1 / 2 : ℝ) ^ 2 ≤ u ^ 2 + v ^ 2) :
    (1 / 2 : ℝ) ≤ u + v := by
  nlinarith [sq_nonneg (u + v)]

/-- Polynomial lower bound left after replacing the quarter disk by the
supporting line `u + v >= 1/2` and using `u >= k`. -/
theorem large_vertical_nonaxis_nw_steep_k_nonneg_lower_bound
    (X Y a c : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hnarrow : X + Y / 2 < 1)
    (hY_large : (1 : ℝ) ≤ Y)
    (hk_nonneg : 0 ≤ (a + c) / 2 - X)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hsupport : (1 : ℝ) ≤ a * X + c * Y) :
    (1 : ℝ) ≤ X + Y / 2 + ((a + c) / 2 - X) * (Y - X) := by
  nlinarith [sq_nonneg (a + c - 1), mul_nonneg ha0 hc0]

/-- Remaining large-vertical quarter-disk scalar core for the steep
vertical-contact branch, after the easy `1/2 <= k` case has been removed. -/
theorem large_vertical_nonaxis_nw_steep_vertical_contact_k_lt_half_reparam_bound
    (X Y u v a c k : ℝ)
    (hk_def : k = (a + c) / 2 - X)
    (hX_nonneg : 0 ≤ X)
    (_hY_nonneg : 0 ≤ Y)
    (_hendpoint : (1 : ℝ) ≤ X / 2 + Y)
    (hnarrow : X + Y / 2 < 1)
    (hY_large : (1 : ℝ) ≤ Y)
    (hu0 : 0 ≤ u)
    (hv0 : 0 ≤ v)
    (hradius : (1 / 2 : ℝ) ^ 2 ≤ u ^ 2 + v ^ 2)
    (hk_le_u : k ≤ u)
    (_hv_large : Y - 1 ≤ v)
    (_hk_lt_half : k < (1 / 2 : ℝ))
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hsupport : (1 : ℝ) ≤ a * X + c * Y) :
    (1 : ℝ) ≤ X / 2 + Y / 2 + u * Y + v * X := by
  have hu_lower : (a + c) / 2 - X ≤ u := by
    simpa [hk_def] using hk_le_u
  have hline : (1 / 2 : ℝ) ≤ u + v :=
    large_vertical_nonaxis_nw_steep_quarter_disk_line_bound u v hu0 hv0 hradius
  have hX_le_Y : X ≤ Y := by nlinarith
  by_cases hk_nonneg : 0 ≤ (a + c) / 2 - X
  · have hpoly :
      (1 : ℝ) ≤ X + Y / 2 + ((a + c) / 2 - X) * (Y - X) :=
        large_vertical_nonaxis_nw_steep_k_nonneg_lower_bound
          X Y a c hX_nonneg hnarrow hY_large hk_nonneg ha0 hc0 hca hunit
          hsupport
    have hdot_lower :
        X / 2 + ((a + c) / 2 - X) * (Y - X) ≤ u * Y + v * X := by
      nlinarith
    nlinarith
  · have hsum_ge_one : (1 : ℝ) ≤ a + c := by
      nlinarith [sq_nonneg (a + c - 1), mul_nonneg ha0 hc0]
    have hX_half : (1 / 2 : ℝ) ≤ X := by
      nlinarith
    have hdot_lower : X / 2 ≤ u * Y + v * X := by
      nlinarith
    nlinarith

/-- Scalar core for the large-vertical steep northwest side-support branch
with vertical contact of `S_B` from the fixed square. -/
theorem large_vertical_nonaxis_nw_steep_vertical_contact_scalar_contradiction
    (β η γ ζ X Y a c h : ℝ)
    (hX_def : X = β - γ)
    (hY_def : Y = ζ - η)
    (hη_low : -(1 / 2 : ℝ) ≤ η)
    (hγ_half : (1 / 2 : ℝ) ≤ γ)
    (hζ_half : (1 / 2 : ℝ) ≤ ζ)
    (hX_nonneg : 0 ≤ X)
    (hDlt : β * Y + η * X < 1)
    (hcorner :
      (1 / 2 : ℝ) ^ 2 ≤ (γ - (1 / 2 : ℝ)) ^ 2 + (ζ - (1 / 2 : ℝ)) ^ 2)
    (hnarrow : X + Y / 2 < 1)
    (hendpoint : (1 : ℝ) ≤ X / 2 + Y)
    (hY_large : (1 : ℝ) ≤ Y)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hh : h = (1 + a + c) / 2)
    (hcontact : h ≤ β)
    (hsupport : (1 : ℝ) ≤ a * X + c * Y) :
    False := by
  let u : ℝ := γ - (1 / 2 : ℝ)
  let v : ℝ := ζ - (1 / 2 : ℝ)
  let k : ℝ := (a + c) / 2 - X
  have hY_nonneg : 0 ≤ Y := le_trans (by norm_num) hY_large
  have hu0 : 0 ≤ u := by
    dsimp [u]
    linarith
  have hv0 : 0 ≤ v := by
    dsimp [v]
    linarith
  have hradius : (1 / 2 : ℝ) ^ 2 ≤ u ^ 2 + v ^ 2 := by
    dsimp [u, v]
    exact hcorner
  have hk_le_u : k ≤ u := by
    dsimp [k, u]
    rw [hh] at hcontact
    linarith
  have hv_large : Y - 1 ≤ v := by
    dsimp [v]
    linarith
  have hcanonical :
      (1 : ℝ) ≤ X / 2 + Y / 2 + u * Y + v * X := by
    by_cases hk_half : (1 / 2 : ℝ) ≤ k
    · have hu_half : (1 / 2 : ℝ) ≤ u := le_trans hk_half hk_le_u
      have hvX_nonneg : 0 ≤ v * X := mul_nonneg hv0 hX_nonneg
      have hY_half_le : Y / 2 ≤ u * Y := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hu_half) hY_nonneg]
      nlinarith
    · have hk_lt_half : k < (1 / 2 : ℝ) := lt_of_not_ge hk_half
      exact
        large_vertical_nonaxis_nw_steep_vertical_contact_k_lt_half_reparam_bound
          X Y u v a c k rfl hX_nonneg hY_nonneg hendpoint hnarrow
          hY_large hu0 hv0 hradius hk_le_u hv_large hk_lt_half ha0 hc0 hca
          hunit hsupport
  have hdet_rewrite :
      β * Y + η * X = X / 2 + Y / 2 + u * Y + v * X := by
    have hβ : β = X + γ := by linarith
    have hη : η = ζ - Y := by linarith
    rw [hβ, hη]
    dsimp [u, v]
    ring
  rw [← hdet_rewrite] at hcanonical
  exact not_lt_of_ge hcanonical hDlt

end CenterAreaLemma
