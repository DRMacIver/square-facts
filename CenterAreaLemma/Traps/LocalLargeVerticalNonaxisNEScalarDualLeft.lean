import Mathlib

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

/-- Dual-left scalar bound for the second separating-axis LP core.

With `D = 1 - Y + X / 2` and
`B = 1/2 - rC * (1/2 - X) - sC * (Y - 1)`, this proves
`rC * D <= Y * B`.  The only geometric inputs that remain are the narrow
center inequality, `Y >= 1`, the first-quadrant unit data for `S_C`, and the
dual comparison `Y * sC <= X * rC`. -/
theorem large_vertical_nonaxis_ne_frame_sat_second_lp_core_dual_left_bound
    (X Y rC sC : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hnarrow : X + Y / 2 < 1)
    (hY_large : (1 : ℝ) ≤ Y)
    (_hrC0 : 0 ≤ rC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hdual : Y * sC ≤ X * rC) :
    rC * ((1 : ℝ) - Y + X / 2) ≤
      Y * ((1 / 2 : ℝ) - rC * ((1 / 2 : ℝ) - X) - sC * (Y - 1)) := by
  have hdual_nonneg : 0 ≤ X * rC - Y * sC := by
    linarith
  have hY_minus_nonneg : 0 ≤ Y - 1 := by
    linarith
  have hprod_nonneg : 0 ≤ (X * rC - Y * sC) * (Y - 1) :=
    mul_nonneg hdual_nonneg hY_minus_nonneg
  have hrC_le_one : rC ≤ 1 := by
    nlinarith [hunitC, _hrC0, sq_nonneg sC, sq_nonneg (rC - 1)]
  have hT_nonpos : (X + Y) / 2 - 1 ≤ 0 := by
    linarith
  have hT_le_scaled :
      (X + Y) / 2 - 1 ≤ rC * ((X + Y) / 2 - 1) := by
    have hmul :=
      mul_le_mul_of_nonpos_right hrC_le_one hT_nonpos
    simpa using hmul
  have hbase0 : 0 ≤ Y / 2 + ((X + Y) / 2 - 1) := by
    linarith
  have hbase_nonneg :
      0 ≤ Y / 2 + rC * ((X + Y) / 2 - 1) := by
    linarith
  have hid :
      Y * ((1 / 2 : ℝ) - rC * ((1 / 2 : ℝ) - X) - sC * (Y - 1)) -
          rC * ((1 : ℝ) - Y + X / 2) =
        Y / 2 + rC * ((X + Y) / 2 - 1) +
          (X * rC - Y * sC) * (Y - 1) := by
    ring
  have hdiff_nonneg :
      0 ≤
        Y * ((1 / 2 : ℝ) - rC * ((1 / 2 : ℝ) - X) - sC * (Y - 1)) -
          rC * ((1 : ℝ) - Y + X / 2) := by
    rw [hid]
    linarith
  linarith

/-- Once the dual-left scalar bound is known, the remaining contradiction is
the LP monotonicity step: oblique clearance gives a lower bound on
`rC * u + sC * v`, and the dual comparison transports it to
`Y * u + X * v`, contradicting the strict determinant deficit. -/
theorem large_vertical_nonaxis_ne_frame_sat_second_lp_core_dual_left_lp_contradiction
    (X Y rC sC u v : ℝ)
    (_hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hY_large : (1 : ℝ) ≤ Y)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (_hu_nonneg : 0 ≤ u)
    (hv_nonneg : 0 ≤ v)
    (hoblique_uv :
      (1 / 2 : ℝ) ≤
        rC * ((1 / 2 : ℝ) - X + u) + sC * (Y - 1 + v))
    (hdeficit : Y * u + X * v < (1 : ℝ) - Y + X / 2)
    (hdual : Y * sC ≤ X * rC)
    (hbound :
      rC * ((1 : ℝ) - Y + X / 2) ≤
        Y * ((1 / 2 : ℝ) - rC * ((1 / 2 : ℝ) - X) - sC * (Y - 1))) :
    False := by
  have hrC_pos : 0 < rC := by
    by_contra hnot
    have hrC_le : rC ≤ 0 := le_of_not_gt hnot
    have hrC_eq : rC = 0 := le_antisymm hrC_le hrC0
    have hsC_eq : sC = 0 := by
      nlinarith [hdual, hrC_eq, hY_large, hsC0]
    nlinarith [hunitC, hrC_eq, hsC_eq]
  have hB_le :
      (1 / 2 : ℝ) - rC * ((1 / 2 : ℝ) - X) - sC * (Y - 1) ≤
        rC * u + sC * v := by
    nlinarith [hoblique_uv]
  have hYB_le :
      Y * ((1 / 2 : ℝ) - rC * ((1 / 2 : ℝ) - X) - sC * (Y - 1)) ≤
        Y * (rC * u + sC * v) :=
    mul_le_mul_of_nonneg_left hB_le hY_nonneg
  have hdual_weight :
      Y * (rC * u + sC * v) ≤ rC * (Y * u + X * v) := by
    have hdual_v : Y * sC * v ≤ X * rC * v :=
      mul_le_mul_of_nonneg_right hdual hv_nonneg
    nlinarith
  have hlower :
      rC * ((1 : ℝ) - Y + X / 2) ≤ rC * (Y * u + X * v) := by
    calc
      rC * ((1 : ℝ) - Y + X / 2) ≤
          Y * ((1 / 2 : ℝ) - rC * ((1 / 2 : ℝ) - X) - sC * (Y - 1)) := hbound
      _ ≤ Y * (rC * u + sC * v) := hYB_le
      _ ≤ rC * (Y * u + X * v) := hdual_weight
  have hupper :
      rC * (Y * u + X * v) < rC * ((1 : ℝ) - Y + X / 2) :=
    mul_lt_mul_of_pos_left hdeficit hrC_pos
  exact (not_lt_of_ge hlower) hupper

end CenterAreaLemma
