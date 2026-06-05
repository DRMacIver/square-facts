import CenterAreaLemma.Algebra.LargeVerticalNWSESecondMarginCert
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

namespace CenterAreaLemma

/-- Transport wrapper for the target-root squared-margin certificate.

The intended proof substitutes
`p = 2*t/3` and
`X = (2*U + z*(D - 2*U))/(2*D)`, where
`D = large_vertical_nw_se_second_support_den p` and
`U = large_vertical_nw_se_second_support_num p`.  Exact SymPy checks on
2026-06-05 show that the transformed rational expression has positive
denominator
`8503056*(2*t+3)^6*(4*t^2-12*t-9)^6`, and that the negated numerator has a
nonnegative Bernstein expansion of bidegree `(30,6)` on `[0,1]^2` with 217
coefficients and 6 zero coefficients.  For the Lean transport wrapper, use the
scaled polynomial `-((2*D)^6 * margin_poly(Xsub,p))`; its Bernstein expansion
has bidegree `(36,6)`, 259 coefficients, no negative coefficients, and 6 zero
coefficients. -/
theorem large_vertical_nw_se_second_margin_poly_nonpos_of_support
    (X p : ℝ)
    (_hX_nonneg : 0 ≤ X)
    (hX_lt_half : X < (1 / 2 : ℝ))
    (hp0 : 0 ≤ p)
    (hp_lt_two_thirds : p < (2 / 3 : ℝ))
    (hsupport_num_pos :
      0 < X * large_vertical_nw_se_second_support_den p -
        large_vertical_nw_se_second_support_num p) :
    large_vertical_nw_se_second_margin_poly X p ≤ 0 := by
  let D : ℝ := large_vertical_nw_se_second_support_den p
  let U : ℝ := large_vertical_nw_se_second_support_num p
  let z : ℝ := 2 * (D * X - U) / (D - 2 * U)
  have hD_pos : 0 < D := by
    dsimp [D]
    exact large_vertical_nw_se_second_support_den_pos p hp0 hp_lt_two_thirds
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  have hboundary_lt_X :
      large_vertical_nw_se_second_support_boundary p < X := by
    dsimp [large_vertical_nw_se_second_support_boundary]
    rw [div_lt_iff₀ hD_pos]
    simpa [D, U, mul_comm] using hsupport_num_pos
  have hboundary_lt_half :
      large_vertical_nw_se_second_support_boundary p < (1 / 2 : ℝ) :=
    lt_trans hboundary_lt_X hX_lt_half
  have hboundary_lt_half' : U / D < (1 / 2 : ℝ) := by
    simpa [D, U, large_vertical_nw_se_second_support_boundary] using
      hboundary_lt_half
  have hden_z_pos : 0 < D - 2 * U := by
    rw [div_lt_iff₀ hD_pos] at hboundary_lt_half'
    nlinarith
  have hden_z_ne : D - 2 * U ≠ 0 := ne_of_gt hden_z_pos
  have hDX_minus_U_nonneg : 0 ≤ D * X - U := by
    nlinarith
  have hz0 : 0 ≤ z := by
    dsimp [z]
    exact div_nonneg
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hDX_minus_U_nonneg)
      (le_of_lt hden_z_pos)
  have hnum_le_den : 2 * (D * X - U) ≤ D - 2 * U := by
    have hDX_lt_halfD : D * X < D * (1 / 2 : ℝ) :=
      mul_lt_mul_of_pos_left hX_lt_half hD_pos
    nlinarith
  have hz1 : 0 ≤ (1 : ℝ) - z := by
    dsimp [z]
    have hle : 2 * (D * X - U) / (D - 2 * U) ≤ (1 : ℝ) := by
      rw [div_le_iff₀ hden_z_pos]
      simpa using hnum_le_den
    linarith
  have hsubst :
      (2 * large_vertical_nw_se_second_support_num p +
          z * (large_vertical_nw_se_second_support_den p -
            2 * large_vertical_nw_se_second_support_num p)) /
        (2 * large_vertical_nw_se_second_support_den p) = X := by
    change (2 * U + z * (D - 2 * U)) / (2 * D) = X
    dsimp [z]
    field_simp [hD_ne, hden_z_ne]
    ring
  have hmargin_subst :=
    large_vertical_nw_se_second_margin_poly_subst_nonpos
      p z hp0 hp_lt_two_thirds hz0 hz1
  rw [hsubst] at hmargin_subst
  exact hmargin_subst

end CenterAreaLemma
