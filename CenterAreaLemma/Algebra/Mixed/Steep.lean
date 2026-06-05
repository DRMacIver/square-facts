import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

namespace CenterAreaLemma

/-- Steep-normal midpoint exclusion in the mixed side/corner case forces the
large-vertical-displacement branch.  This is the complementary `c < a` case to
the ordered vertical-contact algebra: using `X + Y/2 < 1`, midpoint exclusion
can only hold if `hY ≥ 1`. -/
theorem mixed_steep_midpoint_exclusion_forces_large_hY
    (X Y a c h : ℝ)
    (hY_nonneg : 0 ≤ Y)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hh : h = (1 + a + c) / 2)
    (hnarrow : X + Y / 2 < 1)
    (hmid_excluded : 1 ≤ a * X + c * Y) :
    1 ≤ h * Y := by
  by_contra hnot
  have hsmall : h * Y < 1 := lt_of_not_ge hnot
  have hc_le_one : c ≤ 1 := by nlinarith [hunit, hc0, sq_nonneg (c - 1)]
  have ha0 : 0 ≤ a := le_trans hc0 (le_of_lt hca)
  have ha_le_one : a ≤ 1 := by nlinarith [hunit, ha0, sq_nonneg (a - 1)]
  have h_pos : 0 < h := by
    rw [hh]
    nlinarith
  have hY_upper : Y < 1 / h := by
    rw [lt_div_iff₀ h_pos]
    simpa [mul_comm] using hsmall
  have hX_upper : X < 1 - Y / 2 := by linarith
  have ha_pos : 0 < a := lt_of_le_of_lt hc0 hca
  have hmid_upper : a * X + c * Y < a * (1 - Y / 2) + c * Y := by
    simpa [add_comm, add_left_comm, add_assoc] using
      add_lt_add_right (mul_lt_mul_of_pos_left hX_upper ha_pos) (c * Y)
  have hendpoint :
      a + (c - a / 2) / h ≤ 1 := by
    have hidentity :
        h * (1 - a) - (c - a / 2) =
          ((1 - c) * (a - c)) / 2 := by
      rw [hh]
      ring_nf
      nlinarith [hunit]
    have hnonneg : 0 ≤ ((1 - c) * (a - c)) / 2 := by
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
    have hnum : c - a / 2 ≤ h * (1 - a) := by nlinarith
    have hnum' : c - a / 2 ≤ (1 - a) * h := by linarith
    have hdiv : (c - a / 2) / h ≤ 1 - a := (div_le_iff₀ h_pos).2 hnum'
    linarith
  have hmid_lt_one : a * X + c * Y < 1 := by
    have hcoeff : a * (1 - Y / 2) + c * Y = a + (c - a / 2) * Y := by ring
    have hlinear_le : a + (c - a / 2) * Y ≤ a + (c - a / 2) * (1 / h) := by
      by_cases hcoeff_nonneg : 0 ≤ c - a / 2
      · have hmul := mul_le_mul_of_nonneg_left (le_of_lt hY_upper) hcoeff_nonneg
        linarith
      · have hcoeff_neg : c - a / 2 < 0 := lt_of_not_ge hcoeff_nonneg
        have hmul_nonpos : (c - a / 2) * Y ≤ 0 := by
          exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hcoeff_neg) hY_nonneg
        linarith
    have hlinear_endpoint : a + (c - a / 2) * (1 / h) ≤ 1 := by
      have hrewrite : (c - a / 2) * (1 / h) = (c - a / 2) / h := by ring
      rwa [hrewrite]
    nlinarith
  nlinarith

end CenterAreaLemma
