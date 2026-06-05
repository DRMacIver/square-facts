import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CenterAreaLemma.Algebra.LargeVerticalNWSESecondMargin

noncomputable section

namespace CenterAreaLemma

private theorem large_vertical_nw_se_second_boundary_Q_nonneg
    (X rC sC : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hX_lt_half : X < (1 / 2 : ℝ))
    (_hrC0 : 0 ≤ rC)
    (_hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1) :
    0 ≤ ((1 : ℝ) - rC) / 2 + X * (rC - sC / 2) := by
  have hX_lt_one : X < 1 := by linarith
  have hX_le_one : X ≤ 1 := le_of_lt hX_lt_one
  have hrC_le_one : rC ≤ 1 := by
    nlinarith [hunitC, sq_nonneg sC, sq_nonneg (rC - 1)]
  have hsC_le_one : sC ≤ 1 := by
    nlinarith [hunitC, sq_nonneg rC, sq_nonneg (sC - 1)]
  by_cases hcoef_nonneg : 0 ≤ rC - sC / 2
  · have hbase_nonneg : 0 ≤ ((1 : ℝ) - rC) / 2 := by linarith
    exact add_nonneg hbase_nonneg (mul_nonneg hX_nonneg hcoef_nonneg)
  · have hcoef_nonpos : rC - sC / 2 ≤ 0 := le_of_not_ge hcoef_nonneg
    have hcoef_le_scaled : rC - sC / 2 ≤ X * (rC - sC / 2) := by
      have hmul := mul_le_mul_of_nonpos_right hX_le_one hcoef_nonpos
      simpa using hmul
    nlinarith

private theorem large_vertical_nw_se_second_K_nonneg_r_le_rC
    (r s rC sC : ℝ)
    (_hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hK_nonneg : 0 ≤ s * rC - r * sC) :
    r ≤ rC := by
  by_contra hnot
  have hrC_lt : rC < r := lt_of_not_ge hnot
  have hr_pos : 0 < r := lt_of_le_of_lt hrC0 hrC_lt
  have hrC_sq_lt : rC ^ 2 < r ^ 2 := by
    have hprod_pos : 0 < (r - rC) * (r + rC) := by
      exact mul_pos (sub_pos.mpr hrC_lt) (by positivity)
    nlinarith
  have hs_sq_lt : s ^ 2 < sC ^ 2 := by nlinarith
  have hs_lt_sC : s < sC := by
    by_contra hs_not
    have hsC_le_s : sC ≤ s := le_of_not_gt hs_not
    have hsC_sq_le : sC ^ 2 ≤ s ^ 2 := by
      have hprod_nonneg : 0 ≤ (s - sC) * (s + sC) := by
        exact mul_nonneg (sub_nonneg.mpr hsC_le_s) (add_nonneg hs0 hsC0)
      nlinarith
    nlinarith
  have hsC_pos : 0 < sC := lt_of_le_of_lt hs0 hs_lt_sC
  have hleft_le : s * rC ≤ s * r :=
    mul_le_mul_of_nonneg_left (le_of_lt hrC_lt) hs0
  have hright_lt : s * r < sC * r :=
    mul_lt_mul_of_pos_right hs_lt_sC hr_pos
  have hK_neg : s * rC - r * sC < 0 := by nlinarith
  nlinarith

private theorem large_vertical_nw_se_second_K_nonneg_sC_le_s
    (r s rC sC : ℝ)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hK_nonneg : 0 ≤ s * rC - r * sC) :
    sC ≤ s := by
  have hr_le_rC :=
    large_vertical_nw_se_second_K_nonneg_r_le_rC r s rC sC hr0 hs0 hunit hrC0
      hsC0 hunitC hK_nonneg
  have hr_sq_le : r ^ 2 ≤ rC ^ 2 := by
    have hprod_nonneg : 0 ≤ (rC - r) * (rC + r) := by
      exact mul_nonneg (sub_nonneg.mpr hr_le_rC) (add_nonneg hrC0 hr0)
    nlinarith
  by_contra hnot
  have hs_lt_sC : s < sC := lt_of_not_ge hnot
  have hs_sq_lt : s ^ 2 < sC ^ 2 := by
    have hprod_pos : 0 < (sC - s) * (sC + s) := by
      have hsC_pos : 0 < sC := lt_of_le_of_lt hs0 hs_lt_sC
      exact mul_pos (sub_pos.mpr hs_lt_sC) (add_pos_of_pos_of_nonneg hsC_pos hs0)
    nlinarith
  nlinarith

private theorem large_vertical_nw_se_second_unit_sum_ge_one
    (r s : ℝ)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1) :
    1 ≤ s + r := by
  nlinarith [hunit, mul_nonneg hr0 hs0, sq_nonneg (s + r - 1)]

private theorem large_vertical_nw_se_second_unit_sum_le_three_halves
    (r s : ℝ)
    (hunit : r ^ 2 + s ^ 2 = 1) :
    s + r ≤ (3 / 2 : ℝ) := by
  nlinarith [hunit, sq_nonneg (r - s), sq_nonneg (2 * (s + r) - 3)]

private theorem large_vertical_nw_se_second_unit_first_coord_le_one
    (r s : ℝ)
    (_hr0 : 0 ≤ r)
    (hunit : r ^ 2 + s ^ 2 = 1) :
    r ≤ 1 := by
  nlinarith [hunit, sq_nonneg s, sq_nonneg (r - 1)]

private theorem large_vertical_nw_se_second_quadrant_unit_param
    (r s : ℝ)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
      s = 2 * p / (1 + p ^ 2) ∧
      r = (1 - p ^ 2) / (1 + p ^ 2) := by
  let p : ℝ := s / (1 + r)
  have hden_pos : 0 < 1 + r := by linarith
  have hp0 : 0 ≤ p := div_nonneg hs0 (le_of_lt hden_pos)
  have hp1 : p ≤ 1 := by
    dsimp [p]
    rw [div_le_iff₀ hden_pos]
    have hs_le_one : s ≤ 1 := by nlinarith [hunit, hs0, sq_nonneg (s - 1)]
    linarith
  have hs_formula : s = 2 * p / (1 + p ^ 2) := by
    dsimp [p]
    field_simp [ne_of_gt hden_pos]
    nlinarith [hunit]
  have hr_formula : r = (1 - p ^ 2) / (1 + p ^ 2) := by
    dsimp [p]
    field_simp [ne_of_gt hden_pos]
    nlinarith [hunit]
  exact ⟨p, hp0, hp1, hs_formula, hr_formula⟩

private theorem large_vertical_nw_se_second_vertical_endpoint_floor_param_poly_nonneg
    (p : ℝ)
    (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    0 ≤
      (1 : ℝ) - 5 * p + 10 * p ^ 2 - 12 * p ^ 3 + 7 * p ^ 4 + 9 * p ^ 5 -
        2 * p ^ 6 := by
  have hone_minus_p_nonneg : 0 ≤ (1 : ℝ) - p := by linarith
  have hbern :
      (1 : ℝ) - 5 * p + 10 * p ^ 2 - 12 * p ^ 3 + 7 * p ^ 4 + 9 * p ^ 5 -
          2 * p ^ 6 =
        ((1 : ℝ) - p) ^ 20 +
          15 * p * ((1 : ℝ) - p) ^ 19 +
          105 * p ^ 2 * ((1 : ℝ) - p) ^ 18 +
          453 * p ^ 3 * ((1 : ℝ) - p) ^ 17 +
          1333 * p ^ 4 * ((1 : ℝ) - p) ^ 16 +
          2773 * p ^ 5 * ((1 : ℝ) - p) ^ 15 +
          4033 * p ^ 6 * ((1 : ℝ) - p) ^ 14 +
          3817 * p ^ 7 * ((1 : ℝ) - p) ^ 13 +
          2067 * p ^ 8 * ((1 : ℝ) - p) ^ 12 +
          1911 * p ^ 9 * ((1 : ℝ) - p) ^ 11 +
          8151 * p ^ 10 * ((1 : ℝ) - p) ^ 10 +
          21671 * p ^ 11 * ((1 : ℝ) - p) ^ 9 +
          35919 * p ^ 12 * ((1 : ℝ) - p) ^ 8 +
          41575 * p ^ 13 * ((1 : ℝ) - p) ^ 7 +
          35323 * p ^ 14 * ((1 : ℝ) - p) ^ 6 +
          22387 * p ^ 15 * ((1 : ℝ) - p) ^ 5 +
          10528 * p ^ 16 * ((1 : ℝ) - p) ^ 4 +
          3582 * p ^ 17 * ((1 : ℝ) - p) ^ 3 +
          836 * p ^ 18 * ((1 : ℝ) - p) ^ 2 +
          120 * p ^ 19 * ((1 : ℝ) - p) +
          8 * p ^ 20 := by
    ring
  rw [hbern]
  positivity

private theorem large_vertical_nw_se_second_K_nonneg_vertical_endpoint_B_nonpos_floor_nonneg
    (r s : ℝ)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1) :
    0 ≤
      r * (s + r - 1) ^ 2 +
        (2 + s - (5 / 2 : ℝ) * r - 3 * s ^ 2 - (5 / 2 : ℝ) * r * s +
          (1 / 2 : ℝ) * r ^ 2 + s ^ 3 + 2 * r * s ^ 2 + r ^ 2 * s) * s := by
  rcases large_vertical_nw_se_second_quadrant_unit_param r s hr0 hs0 hunit with
    ⟨p, hp0, hp1, hs, hr⟩
  let F : ℝ :=
    (1 : ℝ) - 5 * p + 10 * p ^ 2 - 12 * p ^ 3 + 7 * p ^ 4 + 9 * p ^ 5 -
      2 * p ^ 6
  have hF_nonneg : 0 ≤ F := by
    dsimp [F]
    exact large_vertical_nw_se_second_vertical_endpoint_floor_param_poly_nonneg p hp0 hp1
  have hden_pos : 0 < 1 + p ^ 2 := by positivity
  rw [hs, hr]
  have hidentity :
      (1 - p ^ 2) / (1 + p ^ 2) *
            (2 * p / (1 + p ^ 2) + (1 - p ^ 2) / (1 + p ^ 2) - 1) ^ 2 +
          (2 + 2 * p / (1 + p ^ 2) -
              (5 / 2 : ℝ) * ((1 - p ^ 2) / (1 + p ^ 2)) -
              3 * (2 * p / (1 + p ^ 2)) ^ 2 -
              (5 / 2 : ℝ) * ((1 - p ^ 2) / (1 + p ^ 2)) *
                (2 * p / (1 + p ^ 2)) +
              (1 / 2 : ℝ) * ((1 - p ^ 2) / (1 + p ^ 2)) ^ 2 +
              (2 * p / (1 + p ^ 2)) ^ 3 +
              2 * ((1 - p ^ 2) / (1 + p ^ 2)) *
                (2 * p / (1 + p ^ 2)) ^ 2 +
              ((1 - p ^ 2) / (1 + p ^ 2)) ^ 2 *
                (2 * p / (1 + p ^ 2))) *
            (2 * p / (1 + p ^ 2)) =
        2 * p ^ 2 * F / (1 + p ^ 2) ^ 4 := by
    dsimp [F]
    field_simp [ne_of_gt hden_pos]
    ring
  rw [hidentity]
  positivity

private theorem large_vertical_nw_se_second_middle_control_floor_param_poly_nonneg
    (p : ℝ)
    (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    0 ≤
      (3 / 4 : ℝ) - 3 * p + 4 * p ^ 2 - 4 * p ^ 3 +
        (21 / 4 : ℝ) * p ^ 4 + p ^ 5 := by
  have hone_minus_p_nonneg : 0 ≤ (1 : ℝ) - p := by linarith
  have hbern :
      (3 / 4 : ℝ) - 3 * p + 4 * p ^ 2 - 4 * p ^ 3 +
          (21 / 4 : ℝ) * p ^ 4 + p ^ 5 =
        (3 / 4 : ℝ) * ((1 : ℝ) - p) ^ 20 +
          12 * p * ((1 : ℝ) - p) ^ 19 +
          (179 / 2 : ℝ) * p ^ 2 * ((1 : ℝ) - p) ^ 18 +
          410 * p ^ 3 * ((1 : ℝ) - p) ^ 17 +
          1276 * p ^ 4 * ((1 : ℝ) - p) ^ 16 +
          2805 * p ^ 5 * ((1 : ℝ) - p) ^ 15 +
          4351 * p ^ 6 * ((1 : ℝ) - p) ^ 14 +
          4541 * p ^ 7 * ((1 : ℝ) - p) ^ 13 +
          (5655 / 2 : ℝ) * p ^ 8 * ((1 : ℝ) - p) ^ 12 +
          1313 * p ^ 9 * ((1 : ℝ) - p) ^ 11 +
          3718 * p ^ 10 * ((1 : ℝ) - p) ^ 10 +
          11141 * p ^ 11 * ((1 : ℝ) - p) ^ 9 +
          19526 * p ^ 12 * ((1 : ℝ) - p) ^ 8 +
          22975 * p ^ 13 * ((1 : ℝ) - p) ^ 7 +
          19473 * p ^ 14 * ((1 : ℝ) - p) ^ 6 +
          12199 * p ^ 15 * ((1 : ℝ) - p) ^ 5 +
          (22583 / 4 : ℝ) * p ^ 16 * ((1 : ℝ) - p) ^ 4 +
          1887 * p ^ 17 * ((1 : ℝ) - p) ^ 3 +
          (865 / 2 : ℝ) * p ^ 18 * ((1 : ℝ) - p) ^ 2 +
          61 * p ^ 19 * ((1 : ℝ) - p) +
          4 * p ^ 20 := by
    ring
  rw [hbern]
  positivity

private theorem large_vertical_nw_se_second_K_nonneg_middle_control_B_nonpos_floor_nonneg
    (r s : ℝ)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1) :
    0 ≤
      (-r / 2 + r * s / 2 + r ^ 2 / 2) +
        ((5 / 4 : ℝ) - 3 * s / 4 - 13 * r / 8 + r * s / 4 + r ^ 2 / 4) * s := by
  rcases large_vertical_nw_se_second_quadrant_unit_param r s hr0 hs0 hunit with
    ⟨p, hp0, hp1, hs, hr⟩
  let G : ℝ :=
    (3 / 4 : ℝ) - 3 * p + 4 * p ^ 2 - 4 * p ^ 3 +
      (21 / 4 : ℝ) * p ^ 4 + p ^ 5
  have hG_nonneg : 0 ≤ G := by
    dsimp [G]
    exact large_vertical_nw_se_second_middle_control_floor_param_poly_nonneg p hp0 hp1
  have hden_pos : 0 < 1 + p ^ 2 := by positivity
  rw [hs, hr]
  have hidentity :
      (-((1 - p ^ 2) / (1 + p ^ 2)) / 2 +
            ((1 - p ^ 2) / (1 + p ^ 2)) * (2 * p / (1 + p ^ 2)) / 2 +
            ((1 - p ^ 2) / (1 + p ^ 2)) ^ 2 / 2) +
          ((5 / 4 : ℝ) - 3 * (2 * p / (1 + p ^ 2)) / 4 -
              13 * ((1 - p ^ 2) / (1 + p ^ 2)) / 8 +
              ((1 - p ^ 2) / (1 + p ^ 2)) * (2 * p / (1 + p ^ 2)) / 4 +
              ((1 - p ^ 2) / (1 + p ^ 2)) ^ 2 / 4) *
            (2 * p / (1 + p ^ 2)) =
        p * G / (1 + p ^ 2) ^ 3 := by
    dsimp [G]
    field_simp [ne_of_gt hden_pos]
    ring
  rw [hidentity]
  positivity

private theorem large_vertical_nw_se_second_K_nonpos_V_threshold_gap_nonneg
    (r s : ℝ)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1) :
    (1 - r) * (r + s * (1 + s + r)) ≤
      (1 + s - r) * (1 + (s - r) / 2) := by
  rcases large_vertical_nw_se_second_quadrant_unit_param r s hr0 hs0 hunit with
    ⟨p, hp0, hp1, hs, hr⟩
  have hden_pos : 0 < 1 + p ^ 2 := by positivity
  have hpoly_nonneg : 0 ≤ (1 : ℝ) - 2 * p ^ 2 + 5 * p ^ 4 := by
    have hidentity :
        (1 : ℝ) - 2 * p ^ 2 + 5 * p ^ 4 =
          ((1 : ℝ) - p ^ 2) ^ 2 + 4 * p ^ 4 := by
      ring
    rw [hidentity]
    positivity
  rw [hs, hr]
  have hidentity :
      (1 + 2 * p / (1 + p ^ 2) - (1 - p ^ 2) / (1 + p ^ 2)) *
          (1 + (2 * p / (1 + p ^ 2) - (1 - p ^ 2) / (1 + p ^ 2)) / 2) -
        (1 - (1 - p ^ 2) / (1 + p ^ 2)) *
          ((1 - p ^ 2) / (1 + p ^ 2) +
            (2 * p / (1 + p ^ 2)) *
              (1 + 2 * p / (1 + p ^ 2) + (1 - p ^ 2) / (1 + p ^ 2))) =
        p * (1 + p) * ((1 : ℝ) - 2 * p ^ 2 + 5 * p ^ 4) /
          (1 + p ^ 2) ^ 3 := by
    field_simp [ne_of_gt hden_pos]
    ring
  have hdiff_nonneg :
      0 ≤
        (1 + 2 * p / (1 + p ^ 2) - (1 - p ^ 2) / (1 + p ^ 2)) *
            (1 + (2 * p / (1 + p ^ 2) - (1 - p ^ 2) / (1 + p ^ 2)) / 2) -
          (1 - (1 - p ^ 2) / (1 + p ^ 2)) *
            ((1 - p ^ 2) / (1 + p ^ 2) +
              (2 * p / (1 + p ^ 2)) *
                (1 + 2 * p / (1 + p ^ 2) + (1 - p ^ 2) / (1 + p ^ 2))) := by
    rw [hidentity]
    positivity
  exact sub_nonneg.mp hdiff_nonneg

private theorem large_vertical_nw_se_second_K_nonpos_V_coeff_nonneg
    (X r s : ℝ)
    (hr0 : 0 ≤ r)
    (hr_pos : 0 < r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hsupport_vertical :
      (1 + s + r) * ((1 : ℝ) - s * X) < r * (2 + X)) :
    0 ≤ r * (X * ((1 : ℝ) + (s - r) / 2) - ((1 : ℝ) - r)) := by
  let D : ℝ := 1 + s + r
  let A : ℝ := (1 : ℝ) + (s - r) / 2
  have hsum_ge : 1 ≤ s + r :=
    large_vertical_nw_se_second_unit_sum_ge_one r s hr0 hs0 hunit
  have hD_pos : 0 < D := by
    dsimp [D]
    linarith
  have hr_le_one : r ≤ 1 :=
    large_vertical_nw_se_second_unit_first_coord_le_one r s hr0 hunit
  have hA_pos : 0 < A := by
    dsimp [A]
    linarith
  have hden_pos : 0 < r + s * D := by
    exact add_pos_of_pos_of_nonneg hr_pos (mul_nonneg hs0 (le_of_lt hD_pos))
  have hsupport_lower : 1 + s - r < X * (r + s * D) := by
    have hid :
        r * (2 + X) - D * ((1 : ℝ) - s * X) =
          X * (r + s * D) - (1 + s - r) := by
      dsimp [D]
      ring
    have hpos : 0 < r * (2 + X) - D * ((1 : ℝ) - s * X) := by
      linarith
    linarith
  have hgap :=
    large_vertical_nw_se_second_K_nonpos_V_threshold_gap_nonneg r s hr0 hs0 hunit
  have hgap_lt : (1 - r) * (r + s * D) < X * (r + s * D) * A := by
    have hgap_D : (1 - r) * (r + s * D) ≤ (1 + s - r) * A := by
      simpa [D, A] using hgap
    have hmul_lt : (1 + s - r) * A < (X * (r + s * D)) * A :=
      mul_lt_mul_of_pos_right hsupport_lower hA_pos
    exact lt_of_le_of_lt hgap_D (by simpa [mul_assoc] using hmul_lt)
  have hbracket_nonneg : 0 ≤ X * A - ((1 : ℝ) - r) := by
    have hlt : (1 - r) < X * A := by
      have hlt_den : (1 - r) * (r + s * D) < (X * A) * (r + s * D) := by
        calc
          (1 - r) * (r + s * D) < X * (r + s * D) * A := hgap_lt
          _ = (X * A) * (r + s * D) := by ring
      by_contra hnot
      have hle : X * A ≤ 1 - r := le_of_not_gt hnot
      have hmul_le :
          (X * A) * (r + s * D) ≤ (1 - r) * (r + s * D) :=
        mul_le_mul_of_nonneg_right hle (le_of_lt hden_pos)
      linarith
    linarith
  exact mul_nonneg hr0 hbracket_nonneg

private theorem large_vertical_nw_se_second_K_nonpos_Scoeff_endpoint_param_poly_nonneg
    (p : ℝ)
    (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    0 ≤
      2 * p ^ 2 + 22 * p ^ 3 + 56 * p ^ 4 - 48 * p ^ 5 + 2 * p ^ 6 +
        158 * p ^ 7 + 128 * p ^ 8 + 480 * p ^ 9 + 246 * p ^ 10 +
        2 * p ^ 11 - 168 * p ^ 12 - 432 * p ^ 13 - 250 * p ^ 14 -
        182 * p ^ 15 - 16 * p ^ 16 := by
  have hone_minus_p_nonneg : 0 ≤ (1 : ℝ) - p := by linarith
  have hbern :
      2 * p ^ 2 + 22 * p ^ 3 + 56 * p ^ 4 - 48 * p ^ 5 + 2 * p ^ 6 +
          158 * p ^ 7 + 128 * p ^ 8 + 480 * p ^ 9 + 246 * p ^ 10 +
          2 * p ^ 11 - 168 * p ^ 12 - 432 * p ^ 13 - 250 * p ^ 14 -
          182 * p ^ 15 - 16 * p ^ 16 =
        2 * p ^ 2 * ((1 : ℝ) - p) ^ 14 +
          50 * p ^ 3 * ((1 : ℝ) - p) ^ 13 +
          524 * p ^ 4 * ((1 : ℝ) - p) ^ 12 +
          3068 * p ^ 5 * ((1 : ℝ) - p) ^ 11 +
          11464 * p ^ 6 * ((1 : ℝ) - p) ^ 10 +
          29592 * p ^ 7 * ((1 : ℝ) - p) ^ 9 +
          55760 * p ^ 8 * ((1 : ℝ) - p) ^ 8 +
          80560 * p ^ 9 * ((1 : ℝ) - p) ^ 7 +
          94208 * p ^ 10 * ((1 : ℝ) - p) ^ 6 +
          93632 * p ^ 11 * ((1 : ℝ) - p) ^ 5 +
          79232 * p ^ 12 * ((1 : ℝ) - p) ^ 4 +
          52736 * p ^ 13 * ((1 : ℝ) - p) ^ 3 +
          23552 * p ^ 14 * ((1 : ℝ) - p) ^ 2 +
          5120 * p ^ 15 * ((1 : ℝ) - p) := by
    ring
  rw [hbern]
  positivity

private theorem large_vertical_nw_se_second_K_nonpos_Scoeff_difference_C0_nonneg
    (p : ℝ)
    (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    0 ≤
      1 + 12 * p + 47 * p ^ 2 + 86 * p ^ 3 + 227 * p ^ 4 +
        374 * p ^ 5 + 301 * p ^ 6 + 580 * p ^ 7 + 7 * p ^ 8 +
        288 * p ^ 9 - 215 * p ^ 10 - 26 * p ^ 11 - 107 * p ^ 12 -
        34 * p ^ 13 - 5 * p ^ 14 := by
  have hone_minus_p_nonneg : 0 ≤ (1 : ℝ) - p := by linarith
  have hbern :
      1 + 12 * p + 47 * p ^ 2 + 86 * p ^ 3 + 227 * p ^ 4 +
          374 * p ^ 5 + 301 * p ^ 6 + 580 * p ^ 7 + 7 * p ^ 8 +
          288 * p ^ 9 - 215 * p ^ 10 - 26 * p ^ 11 - 107 * p ^ 12 -
          34 * p ^ 13 - 5 * p ^ 14 =
        ((1 : ℝ) - p) ^ 14 +
          26 * p * ((1 : ℝ) - p) ^ 13 +
          294 * p ^ 2 * ((1 : ℝ) - p) ^ 12 +
          1950 * p ^ 3 * ((1 : ℝ) - p) ^ 11 +
          8708 * p ^ 4 * ((1 : ℝ) - p) ^ 10 +
          28296 * p ^ 5 * ((1 : ℝ) - p) ^ 9 +
          69784 * p ^ 6 * ((1 : ℝ) - p) ^ 8 +
          133320 * p ^ 7 * ((1 : ℝ) - p) ^ 7 +
          198336 * p ^ 8 * ((1 : ℝ) - p) ^ 6 +
          228096 * p ^ 9 * ((1 : ℝ) - p) ^ 5 +
          198720 * p ^ 10 * ((1 : ℝ) - p) ^ 4 +
          126272 * p ^ 11 * ((1 : ℝ) - p) ^ 3 +
          54656 * p ^ 12 * ((1 : ℝ) - p) ^ 2 +
          14080 * p ^ 13 * ((1 : ℝ) - p) +
          1536 * p ^ 14 := by
    ring
  rw [hbern]
  positivity

private theorem large_vertical_nw_se_second_K_nonpos_Scoeff_difference_C1_nonneg
    (p : ℝ)
    (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    0 ≤
      (5 / 4 : ℝ) + 16 * p + (281 / 4 : ℝ) * p ^ 2 +
        149 * p ^ 3 + (1605 / 4 : ℝ) * p ^ 4 + 685 * p ^ 5 +
        (2281 / 4 : ℝ) * p ^ 6 + 1030 * p ^ 7 +
        (39 / 4 : ℝ) * p ^ 8 + 454 * p ^ 9 -
        (1757 / 4 : ℝ) * p ^ 10 - 91 * p ^ 11 -
        (881 / 4 : ℝ) * p ^ 12 - 67 * p ^ 13 -
        (37 / 4 : ℝ) * p ^ 14 := by
  have hone_minus_p_nonneg : 0 ≤ (1 : ℝ) - p := by linarith
  have hbern :
      (5 / 4 : ℝ) + 16 * p + (281 / 4 : ℝ) * p ^ 2 +
          149 * p ^ 3 + (1605 / 4 : ℝ) * p ^ 4 + 685 * p ^ 5 +
          (2281 / 4 : ℝ) * p ^ 6 + 1030 * p ^ 7 +
          (39 / 4 : ℝ) * p ^ 8 + 454 * p ^ 9 -
          (1757 / 4 : ℝ) * p ^ 10 - 91 * p ^ 11 -
          (881 / 4 : ℝ) * p ^ 12 - 67 * p ^ 13 -
          (37 / 4 : ℝ) * p ^ 14 =
        (5 / 4 : ℝ) * ((1 : ℝ) - p) ^ 14 +
          (67 / 2 : ℝ) * p * ((1 : ℝ) - p) ^ 13 +
          392 * p ^ 2 * ((1 : ℝ) - p) ^ 12 +
          2695 * p ^ 3 * ((1 : ℝ) - p) ^ 11 +
          12504 * p ^ 4 * ((1 : ℝ) - p) ^ 10 +
          42290 * p ^ 5 * ((1 : ℝ) - p) ^ 9 +
          108496 * p ^ 6 * ((1 : ℝ) - p) ^ 8 +
          214956 * p ^ 7 * ((1 : ℝ) - p) ^ 7 +
          329948 * p ^ 8 * ((1 : ℝ) - p) ^ 6 +
          389072 * p ^ 9 * ((1 : ℝ) - p) ^ 5 +
          345152 * p ^ 10 * ((1 : ℝ) - p) ^ 4 +
          221632 * p ^ 11 * ((1 : ℝ) - p) ^ 3 +
          96064 * p ^ 12 * ((1 : ℝ) - p) ^ 2 +
          24448 * p ^ 13 * ((1 : ℝ) - p) +
          2560 * p ^ 14 := by
    ring
  rw [hbern]
  positivity

private theorem large_vertical_nw_se_second_K_nonpos_Scoeff_difference_C2_nonneg
    (p : ℝ)
    (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    0 ≤
      (3 / 4 : ℝ) + 8 * p + (125 / 4 : ℝ) * p ^ 2 +
        66 * p ^ 3 + (723 / 4 : ℝ) * p ^ 4 + 286 * p ^ 5 +
        (1013 / 4 : ℝ) * p ^ 6 + 396 * p ^ 7 -
        (47 / 4 : ℝ) * p ^ 8 + 124 * p ^ 9 -
        (865 / 4 : ℝ) * p ^ 10 - 78 * p ^ 11 -
        (423 / 4 : ℝ) * p ^ 12 - 34 * p ^ 13 -
        (17 / 4 : ℝ) * p ^ 14 := by
  have hone_minus_p_nonneg : 0 ≤ (1 : ℝ) - p := by linarith
  have hbern :
      (3 / 4 : ℝ) + 8 * p + (125 / 4 : ℝ) * p ^ 2 +
          66 * p ^ 3 + (723 / 4 : ℝ) * p ^ 4 + 286 * p ^ 5 +
          (1013 / 4 : ℝ) * p ^ 6 + 396 * p ^ 7 -
          (47 / 4 : ℝ) * p ^ 8 + 124 * p ^ 9 -
          (865 / 4 : ℝ) * p ^ 10 - 78 * p ^ 11 -
          (423 / 4 : ℝ) * p ^ 12 - 34 * p ^ 13 -
          (17 / 4 : ℝ) * p ^ 14 =
        (3 / 4 : ℝ) * ((1 : ℝ) - p) ^ 14 +
          (37 / 2 : ℝ) * p * ((1 : ℝ) - p) ^ 13 +
          (407 / 2 : ℝ) * p ^ 2 * ((1 : ℝ) - p) ^ 12 +
          1338 * p ^ 3 * ((1 : ℝ) - p) ^ 11 +
          6008 * p ^ 4 * ((1 : ℝ) - p) ^ 10 +
          19820 * p ^ 5 * ((1 : ℝ) - p) ^ 9 +
          49868 * p ^ 6 * ((1 : ℝ) - p) ^ 8 +
          97240 * p ^ 7 * ((1 : ℝ) - p) ^ 7 +
          147180 * p ^ 8 * ((1 : ℝ) - p) ^ 6 +
          171176 * p ^ 9 * ((1 : ℝ) - p) ^ 5 +
          149528 * p ^ 10 * ((1 : ℝ) - p) ^ 4 +
          94144 * p ^ 11 * ((1 : ℝ) - p) ^ 3 +
          39648 * p ^ 12 * ((1 : ℝ) - p) ^ 2 +
          9600 * p ^ 13 * ((1 : ℝ) - p) +
          896 * p ^ 14 := by
    ring
  rw [hbern]
  positivity

private theorem large_vertical_nw_se_second_K_nonpos_Scoeff_difference_quotient_nonneg
    (X p : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hX_half : X ≤ (1 / 2 : ℝ))
    (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    0 ≤
      (let C0 : ℝ :=
        1 + 12 * p + 47 * p ^ 2 + 86 * p ^ 3 + 227 * p ^ 4 +
          374 * p ^ 5 + 301 * p ^ 6 + 580 * p ^ 7 + 7 * p ^ 8 +
          288 * p ^ 9 - 215 * p ^ 10 - 26 * p ^ 11 - 107 * p ^ 12 -
          34 * p ^ 13 - 5 * p ^ 14
       let C1 : ℝ :=
        (5 / 4 : ℝ) + 16 * p + (281 / 4 : ℝ) * p ^ 2 +
          149 * p ^ 3 + (1605 / 4 : ℝ) * p ^ 4 + 685 * p ^ 5 +
          (2281 / 4 : ℝ) * p ^ 6 + 1030 * p ^ 7 +
          (39 / 4 : ℝ) * p ^ 8 + 454 * p ^ 9 -
          (1757 / 4 : ℝ) * p ^ 10 - 91 * p ^ 11 -
          (881 / 4 : ℝ) * p ^ 12 - 67 * p ^ 13 -
          (37 / 4 : ℝ) * p ^ 14
       let C2 : ℝ :=
        (3 / 4 : ℝ) + 8 * p + (125 / 4 : ℝ) * p ^ 2 +
          66 * p ^ 3 + (723 / 4 : ℝ) * p ^ 4 + 286 * p ^ 5 +
          (1013 / 4 : ℝ) * p ^ 6 + 396 * p ^ 7 -
          (47 / 4 : ℝ) * p ^ 8 + 124 * p ^ 9 -
          (865 / 4 : ℝ) * p ^ 10 - 78 * p ^ 11 -
          (423 / 4 : ℝ) * p ^ 12 - 34 * p ^ 13 -
          (17 / 4 : ℝ) * p ^ 14
       C0 * ((1 : ℝ) - 2 * X) ^ 2 +
         C1 * (2 * X) * ((1 : ℝ) - 2 * X) +
         C2 * (2 * X) ^ 2) := by
  let C0 : ℝ :=
    1 + 12 * p + 47 * p ^ 2 + 86 * p ^ 3 + 227 * p ^ 4 +
      374 * p ^ 5 + 301 * p ^ 6 + 580 * p ^ 7 + 7 * p ^ 8 +
      288 * p ^ 9 - 215 * p ^ 10 - 26 * p ^ 11 - 107 * p ^ 12 -
      34 * p ^ 13 - 5 * p ^ 14
  let C1 : ℝ :=
    (5 / 4 : ℝ) + 16 * p + (281 / 4 : ℝ) * p ^ 2 +
      149 * p ^ 3 + (1605 / 4 : ℝ) * p ^ 4 + 685 * p ^ 5 +
      (2281 / 4 : ℝ) * p ^ 6 + 1030 * p ^ 7 +
      (39 / 4 : ℝ) * p ^ 8 + 454 * p ^ 9 -
      (1757 / 4 : ℝ) * p ^ 10 - 91 * p ^ 11 -
      (881 / 4 : ℝ) * p ^ 12 - 67 * p ^ 13 -
      (37 / 4 : ℝ) * p ^ 14
  let C2 : ℝ :=
    (3 / 4 : ℝ) + 8 * p + (125 / 4 : ℝ) * p ^ 2 +
      66 * p ^ 3 + (723 / 4 : ℝ) * p ^ 4 + 286 * p ^ 5 +
      (1013 / 4 : ℝ) * p ^ 6 + 396 * p ^ 7 -
      (47 / 4 : ℝ) * p ^ 8 + 124 * p ^ 9 -
      (865 / 4 : ℝ) * p ^ 10 - 78 * p ^ 11 -
      (423 / 4 : ℝ) * p ^ 12 - 34 * p ^ 13 -
      (17 / 4 : ℝ) * p ^ 14
  have hC0 : 0 ≤ C0 := by
    dsimp [C0]
    exact
      large_vertical_nw_se_second_K_nonpos_Scoeff_difference_C0_nonneg p hp0 hp1
  have hC1 : 0 ≤ C1 := by
    dsimp [C1]
    exact
      large_vertical_nw_se_second_K_nonpos_Scoeff_difference_C1_nonneg p hp0 hp1
  have hC2 : 0 ≤ C2 := by
    dsimp [C2]
    exact
      large_vertical_nw_se_second_K_nonpos_Scoeff_difference_C2_nonneg p hp0 hp1
  have htwoX_nonneg : 0 ≤ 2 * X := by nlinarith
  have hone_minus_twoX_nonneg : 0 ≤ (1 : ℝ) - 2 * X := by nlinarith
  have hterm0 : 0 ≤ C0 * ((1 : ℝ) - 2 * X) ^ 2 :=
    mul_nonneg hC0 (sq_nonneg _)
  have hterm1 : 0 ≤ C1 * (2 * X) * ((1 : ℝ) - 2 * X) :=
    mul_nonneg (mul_nonneg hC1 htwoX_nonneg) hone_minus_twoX_nonneg
  have hterm2 : 0 ≤ C2 * (2 * X) ^ 2 :=
    mul_nonneg hC2 (sq_nonneg _)
  dsimp
  exact add_nonneg (add_nonneg hterm0 hterm1) hterm2

private theorem large_vertical_nw_se_second_K_nonpos_Scoeff_param_num_nonneg
    (X p : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hX_half : X ≤ (1 / 2 : ℝ))
    (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1)
    (hM_scaled_pos : 0 < X * (1 + 4 * p - p ^ 2) - 4 * p ^ 2) :
    0 ≤
      -2 * p ^ 2 - 2 * p ^ 3 - 18 * p ^ 4 - 6 * p ^ 5 -
        34 * p ^ 6 - 6 * p ^ 7 - 22 * p ^ 8 - 2 * p ^ 9 -
        4 * p ^ 10 +
        X * (1 + 4 * p + 7 * p ^ 2 + 22 * p ^ 3 + 20 * p ^ 4 +
          38 * p ^ 5 + 24 * p ^ 6 + 26 * p ^ 7 + 11 * p ^ 8 +
          6 * p ^ 9 + p ^ 10) +
        X ^ 2 *
          (-(3 / 2 : ℝ) - 4 * p - (5 / 2 : ℝ) * p ^ 2 -
            14 * p ^ 3 + 3 * p ^ 4 - 18 * p ^ 5 + 9 * p ^ 6 -
            10 * p ^ 7 + (13 / 2 : ℝ) * p ^ 8 - 2 * p ^ 9 +
            (3 / 2 : ℝ) * p ^ 10) +
        X ^ 3 *
          (2 + 4 * p ^ 2 - 4 * p ^ 3 - 12 * p ^ 5 -
            4 * p ^ 6 - 12 * p ^ 7 - 2 * p ^ 8 - 4 * p ^ 9) := by
  let A : ℝ := 1 + 4 * p - p ^ 2
  let E : ℝ :=
    2 * p ^ 2 + 22 * p ^ 3 + 56 * p ^ 4 - 48 * p ^ 5 + 2 * p ^ 6 +
      158 * p ^ 7 + 128 * p ^ 8 + 480 * p ^ 9 + 246 * p ^ 10 +
      2 * p ^ 11 - 168 * p ^ 12 - 432 * p ^ 13 - 250 * p ^ 14 -
      182 * p ^ 15 - 16 * p ^ 16
  let Q : ℝ :=
    (let C0 : ℝ :=
      1 + 12 * p + 47 * p ^ 2 + 86 * p ^ 3 + 227 * p ^ 4 +
        374 * p ^ 5 + 301 * p ^ 6 + 580 * p ^ 7 + 7 * p ^ 8 +
        288 * p ^ 9 - 215 * p ^ 10 - 26 * p ^ 11 - 107 * p ^ 12 -
        34 * p ^ 13 - 5 * p ^ 14
     let C1 : ℝ :=
      (5 / 4 : ℝ) + 16 * p + (281 / 4 : ℝ) * p ^ 2 +
        149 * p ^ 3 + (1605 / 4 : ℝ) * p ^ 4 + 685 * p ^ 5 +
        (2281 / 4 : ℝ) * p ^ 6 + 1030 * p ^ 7 +
        (39 / 4 : ℝ) * p ^ 8 + 454 * p ^ 9 -
        (1757 / 4 : ℝ) * p ^ 10 - 91 * p ^ 11 -
        (881 / 4 : ℝ) * p ^ 12 - 67 * p ^ 13 -
        (37 / 4 : ℝ) * p ^ 14
     let C2 : ℝ :=
      (3 / 4 : ℝ) + 8 * p + (125 / 4 : ℝ) * p ^ 2 +
        66 * p ^ 3 + (723 / 4 : ℝ) * p ^ 4 + 286 * p ^ 5 +
        (1013 / 4 : ℝ) * p ^ 6 + 396 * p ^ 7 -
        (47 / 4 : ℝ) * p ^ 8 + 124 * p ^ 9 -
        (865 / 4 : ℝ) * p ^ 10 - 78 * p ^ 11 -
        (423 / 4 : ℝ) * p ^ 12 - 34 * p ^ 13 -
        (17 / 4 : ℝ) * p ^ 14
     C0 * ((1 : ℝ) - 2 * X) ^ 2 +
       C1 * (2 * X) * ((1 : ℝ) - 2 * X) +
       C2 * (2 * X) ^ 2)
  let F : ℝ :=
    -2 * p ^ 2 - 2 * p ^ 3 - 18 * p ^ 4 - 6 * p ^ 5 -
      34 * p ^ 6 - 6 * p ^ 7 - 22 * p ^ 8 - 2 * p ^ 9 -
      4 * p ^ 10 +
      X * (1 + 4 * p + 7 * p ^ 2 + 22 * p ^ 3 + 20 * p ^ 4 +
        38 * p ^ 5 + 24 * p ^ 6 + 26 * p ^ 7 + 11 * p ^ 8 +
        6 * p ^ 9 + p ^ 10) +
      X ^ 2 *
        (-(3 / 2 : ℝ) - 4 * p - (5 / 2 : ℝ) * p ^ 2 -
          14 * p ^ 3 + 3 * p ^ 4 - 18 * p ^ 5 + 9 * p ^ 6 -
          10 * p ^ 7 + (13 / 2 : ℝ) * p ^ 8 - 2 * p ^ 9 +
          (3 / 2 : ℝ) * p ^ 10) +
      X ^ 3 *
        (2 + 4 * p ^ 2 - 4 * p ^ 3 - 12 * p ^ 5 -
          4 * p ^ 6 - 12 * p ^ 7 - 2 * p ^ 8 - 4 * p ^ 9)
  have hp_sq_le_p : p ^ 2 ≤ p := by
    have hprod : 0 ≤ p * ((1 : ℝ) - p) :=
      mul_nonneg hp0 (by linarith)
    nlinarith
  have hA_pos : 0 < A := by
    dsimp [A]
    nlinarith
  have hE_nonneg : 0 ≤ E := by
    dsimp [E]
    exact large_vertical_nw_se_second_K_nonpos_Scoeff_endpoint_param_poly_nonneg p
      hp0 hp1
  have hQ_nonneg : 0 ≤ Q := by
    dsimp [Q]
    exact
      large_vertical_nw_se_second_K_nonpos_Scoeff_difference_quotient_nonneg
        X p hX_nonneg hX_half hp0 hp1
  have hscaled_identity : F * A ^ 3 = E + (X * A - 4 * p ^ 2) * Q := by
    dsimp [F, A, E, Q]
    ring
  have hscaled_nonneg : 0 ≤ F * A ^ 3 := by
    rw [hscaled_identity]
    exact add_nonneg hE_nonneg (mul_nonneg (le_of_lt hM_scaled_pos) hQ_nonneg)
  have hA_cube_pos : 0 < A ^ 3 := by positivity
  have hF_nonneg : 0 ≤ F := by
    by_contra hnot
    have hF_neg : F < 0 := lt_of_not_ge hnot
    have hprod_neg : F * A ^ 3 < 0 := mul_neg_of_neg_of_pos hF_neg hA_cube_pos
    linarith
  simpa [F] using hF_nonneg

private theorem large_vertical_nw_se_second_K_nonpos_Scoeff_nonpos
    (X r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hX_lt_half : X < (1 / 2 : ℝ))
    (hr0 : 0 ≤ r)
    (_hr_pos : 0 < r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (_hsupport_vertical :
      (1 + s + r) * ((1 : ℝ) - s * X) < r * (2 + X))
    (hM_pos : 0 < r + X * (s + r / 2) - 1) :
    (let D : ℝ := 1 + s + r
     let P : ℝ := (r + s) / 2 - X
     let H : ℝ := 2 + X - D * ((r - s) / 2)
     let M : ℝ := r + X * (s + r / 2) - 1
     let Bc : ℝ := r * H - D * s * P
     let Bu : ℝ := -s * H - D * r * P
     let Tc : ℝ := r * X * (r * (X - (1 / 2 : ℝ)) - X * s / 2) -
       s * ((1 : ℝ) - X) * M
     let Tu : ℝ := r * X * (s * ((1 / 2 : ℝ) - X) - X * r / 2) -
       r * ((1 : ℝ) - X) * M
     let W : ℝ := -Bu
     let V : ℝ := -Tu
     W * Tc - V * Bc) ≤ 0 := by
  rcases large_vertical_nw_se_second_quadrant_unit_param r s hr0 hs0 hunit with
    ⟨p, hp0, hp1, hs_eq, hr_eq⟩
  let F : ℝ :=
    -2 * p ^ 2 - 2 * p ^ 3 - 18 * p ^ 4 - 6 * p ^ 5 -
      34 * p ^ 6 - 6 * p ^ 7 - 22 * p ^ 8 - 2 * p ^ 9 -
      4 * p ^ 10 +
      X * (1 + 4 * p + 7 * p ^ 2 + 22 * p ^ 3 + 20 * p ^ 4 +
        38 * p ^ 5 + 24 * p ^ 6 + 26 * p ^ 7 + 11 * p ^ 8 +
        6 * p ^ 9 + p ^ 10) +
      X ^ 2 *
        (-(3 / 2 : ℝ) - 4 * p - (5 / 2 : ℝ) * p ^ 2 -
          14 * p ^ 3 + 3 * p ^ 4 - 18 * p ^ 5 + 9 * p ^ 6 -
          10 * p ^ 7 + (13 / 2 : ℝ) * p ^ 8 - 2 * p ^ 9 +
          (3 / 2 : ℝ) * p ^ 10) +
      X ^ 3 *
        (2 + 4 * p ^ 2 - 4 * p ^ 3 - 12 * p ^ 5 -
          4 * p ^ 6 - 12 * p ^ 7 - 2 * p ^ 8 - 4 * p ^ 9)
  have hden_pos : 0 < 1 + p ^ 2 := by positivity
  have hM_scaled_pos : 0 < X * (1 + 4 * p - p ^ 2) - 4 * p ^ 2 := by
    have hden2_pos : 0 < 2 * (1 + p ^ 2) := by positivity
    have hM_identity :
        r + X * (s + r / 2) - 1 =
          (X * (1 + 4 * p - p ^ 2) - 4 * p ^ 2) /
            (2 * (1 + p ^ 2)) := by
      rw [hr_eq, hs_eq]
      field_simp [ne_of_gt hden_pos]
      ring
    rw [hM_identity] at hM_pos
    have hmul_pos :
        0 <
          ((X * (1 + 4 * p - p ^ 2) - 4 * p ^ 2) /
              (2 * (1 + p ^ 2))) *
            (2 * (1 + p ^ 2)) :=
      mul_pos hM_pos hden2_pos
    have hmul_eq :
        ((X * (1 + 4 * p - p ^ 2) - 4 * p ^ 2) /
              (2 * (1 + p ^ 2))) *
            (2 * (1 + p ^ 2)) =
          X * (1 + 4 * p - p ^ 2) - 4 * p ^ 2 := by
      field_simp [ne_of_gt hden2_pos]
    rwa [hmul_eq] at hmul_pos
  have hF_nonneg : 0 ≤ F := by
    dsimp [F]
    exact
      large_vertical_nw_se_second_K_nonpos_Scoeff_param_num_nonneg
        X p hX_nonneg (le_of_lt hX_lt_half) hp0 hp1 hM_scaled_pos
  have htarget_identity :
      (let D : ℝ := 1 + s + r
       let P : ℝ := (r + s) / 2 - X
       let H : ℝ := 2 + X - D * ((r - s) / 2)
       let M : ℝ := r + X * (s + r / 2) - 1
       let Bc : ℝ := r * H - D * s * P
       let Bu : ℝ := -s * H - D * r * P
       let Tc : ℝ := r * X * (r * (X - (1 / 2 : ℝ)) - X * s / 2) -
         s * ((1 : ℝ) - X) * M
       let Tu : ℝ := r * X * (s * ((1 / 2 : ℝ) - X) - X * r / 2) -
         r * ((1 : ℝ) - X) * M
       let W : ℝ := -Bu
       let V : ℝ := -Tu
       W * Tc - V * Bc) = -F / (1 + p ^ 2) ^ 5 := by
    rw [hr_eq, hs_eq]
    dsimp [F]
    field_simp [ne_of_gt hden_pos]
    ring
  rw [htarget_identity]
  have hden5_nonneg : 0 ≤ (1 + p ^ 2) ^ 5 := by positivity
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden5_nonneg

private theorem large_vertical_nw_se_second_K_nonneg_vertical_endpoint_gap
    (r s rC sC : ℝ)
    (hr0 : 0 ≤ r)
    (_hr_pos : 0 < r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (_hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (_hK_nonneg : 0 ≤ s * rC - r * sC)
    (_hr_le_rC : r ≤ rC)
    (hsC_le_s : sC ≤ s) :
    0 ≤
      r * (s + r - 1) *
          (((1 : ℝ) - rC) / 2 + (s + r - 1) * (rC - sC / 2)) -
        sC * ((1 : ℝ) - (s + r - 1)) *
          (r + (s + r - 1) * (s + r / 2) - 1) := by
  let L : ℝ := s + r - 1
  let A : ℝ := r * L * (s + r - (3 / 2 : ℝ))
  let B : ℝ :=
    2 + s - (5 / 2 : ℝ) * r - 3 * s ^ 2 - (5 / 2 : ℝ) * r * s +
      (1 / 2 : ℝ) * r ^ 2 + s ^ 3 + 2 * r * s ^ 2 + r ^ 2 * s
  let C : ℝ := r * L / 2
  have hL_nonneg : 0 ≤ L := by
    dsimp [L]
    have hsum := large_vertical_nw_se_second_unit_sum_ge_one r s hr0 hs0 hunit
    linarith
  have hsum_le : s + r ≤ (3 / 2 : ℝ) :=
    large_vertical_nw_se_second_unit_sum_le_three_halves r s hunit
  have hA_nonpos : A ≤ 0 := by
    dsimp [A, L]
    nlinarith [mul_nonneg hr0 hL_nonneg]
  have hrC_le_one : rC ≤ 1 := by
    nlinarith [hunitC, sq_nonneg sC, sq_nonneg (rC - 1)]
  have hArC_ge_A : A ≤ A * rC := by
    have hprod : 0 ≤ A * (rC - 1) :=
      mul_nonneg_of_nonpos_of_nonpos hA_nonpos (sub_nonpos.mpr hrC_le_one)
    nlinarith
  have hbase : 0 ≤ C + A := by
    have hsq : 0 ≤ r * L ^ 2 := mul_nonneg hr0 (sq_nonneg L)
    have hid : C + A = r * L ^ 2 := by
      dsimp [C, A, L]
      ring
    linarith
  have hdecomp :
      r * (s + r - 1) *
            (((1 : ℝ) - rC) / 2 + (s + r - 1) * (rC - sC / 2)) -
          sC * ((1 : ℝ) - (s + r - 1)) *
            (r + (s + r - 1) * (s + r / 2) - 1) =
        C + A * rC + B * sC := by
    dsimp [C, A, B, L]
    ring
  rw [hdecomp]
  by_cases hB_nonneg : 0 ≤ B
  · have hBterm_nonneg : 0 ≤ B * sC := mul_nonneg hB_nonneg hsC0
    nlinarith
  · have hB_nonpos : B ≤ 0 := le_of_not_ge hB_nonneg
    have hB_s_le_sC : B * s ≤ B * sC :=
      mul_le_mul_of_nonpos_left hsC_le_s hB_nonpos
    have hfloor_raw : 0 ≤ r * (s + r - 1) ^ 2 + B * s := by
      dsimp [B]
      exact
        large_vertical_nw_se_second_K_nonneg_vertical_endpoint_B_nonpos_floor_nonneg
          r s hr0 hs0 hunit
    have hfloor : 0 ≤ C + A + B * s := by
      have hid : C + A = r * (s + r - 1) ^ 2 := by
        dsimp [C, A, L]
        ring
      nlinarith
    nlinarith

private theorem large_vertical_nw_se_second_K_nonneg_half_endpoint_gap
    (r s rC sC : ℝ)
    (hr0 : 0 ≤ r)
    (_hr_pos : 0 < r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (_hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (_hunitC : rC ^ 2 + sC ^ 2 = 1)
    (_hK_nonneg : 0 ≤ s * rC - r * sC)
    (_hr_le_rC : r ≤ rC)
    (hsC_le_s : sC ≤ s) :
    0 ≤
      r * (1 / 2 : ℝ) *
          (((1 : ℝ) - rC) / 2 + (1 / 2 : ℝ) * (rC - sC / 2)) -
        sC * ((1 : ℝ) - (1 / 2 : ℝ)) *
          (r + (1 / 2 : ℝ) * (s + r / 2) - 1) := by
  have hbase : 0 ≤ r + 2 * s - s ^ 2 - 3 * r * s := by
    nlinarith [hunit, sq_nonneg (3 * r + s - 2), sq_nonneg (r + 3 * s - 2),
      sq_nonneg (r - s), sq_nonneg (r + s - 1)]
  have hscaled : 0 ≤ r + 2 * sC - s * sC - 3 * r * sC := by
    by_cases hcoef_nonneg : 0 ≤ (2 : ℝ) - s - 3 * r
    · have hterm_nonneg : 0 ≤ sC * ((2 : ℝ) - s - 3 * r) := by
        exact mul_nonneg hsC0 hcoef_nonneg
      nlinarith
    · have hcoef_nonpos : (2 : ℝ) - s - 3 * r ≤ 0 := le_of_not_ge hcoef_nonneg
      have hmul := mul_le_mul_of_nonpos_right hsC_le_s hcoef_nonpos
      nlinarith
  have hidentity :
      4 *
          (r * (1 / 2 : ℝ) *
              (((1 : ℝ) - rC) / 2 + (1 / 2 : ℝ) * (rC - sC / 2)) -
            sC * ((1 : ℝ) - (1 / 2 : ℝ)) *
              (r + (1 / 2 : ℝ) * (s + r / 2) - 1)) =
        r + 2 * sC - s * sC - 3 * r * sC := by
    ring
  nlinarith

private theorem large_vertical_nw_se_second_K_nonneg_middle_control_gap
    (r s rC sC : ℝ)
    (hr0 : 0 ≤ r)
    (_hr_pos : 0 < r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (_hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (_hK_nonneg : 0 ≤ s * rC - r * sC)
    (_hr_le_rC : r ≤ rC)
    (hsC_le_s : sC ≤ s) :
    0 ≤
      (r * (s + r - 1) *
            (((1 : ℝ) - rC) / 2 + (s + r - 1) * (rC - sC / 2)) -
          sC * ((1 : ℝ) - (s + r - 1)) *
            (r + (s + r - 1) * (s + r / 2) - 1)) +
        (((1 / 2 : ℝ) - (s + r - 1)) / 2) *
          (2 * (r * rC + s * sC) * (s + r - 1) +
            (-sC + r / 2 - s * sC + r * sC / 2 - r * rC / 2)) := by
  let A : ℝ := -3 * r / 8 + r * s / 4 + r ^ 2 / 4
  let B : ℝ := (5 / 4 : ℝ) - 3 * s / 4 - 13 * r / 8 + r * s / 4 + r ^ 2 / 4
  let C : ℝ := -r / 8 + r * s / 4 + r ^ 2 / 4
  have hsum_le : s + r ≤ (3 / 2 : ℝ) :=
    large_vertical_nw_se_second_unit_sum_le_three_halves r s hunit
  have hsum_ge : 1 ≤ s + r :=
    large_vertical_nw_se_second_unit_sum_ge_one r s hr0 hs0 hunit
  have hA_nonpos : A ≤ 0 := by
    dsimp [A]
    nlinarith
  have hrC_le_one : rC ≤ 1 := by
    nlinarith [hunitC, sq_nonneg sC, sq_nonneg (rC - 1)]
  have hArC_ge_A : A ≤ A * rC := by
    have hprod : 0 ≤ A * (rC - 1) :=
      mul_nonneg_of_nonpos_of_nonpos hA_nonpos (sub_nonpos.mpr hrC_le_one)
    nlinarith
  have hbase : 0 ≤ C + A := by
    have hid : C + A = r * (s + r - 1) / 2 := by
      dsimp [C, A]
      ring
    have hprod : 0 ≤ r * (s + r - 1) := by
      exact mul_nonneg hr0 (by linarith)
    nlinarith
  have hdecomp :
      (r * (s + r - 1) *
            (((1 : ℝ) - rC) / 2 + (s + r - 1) * (rC - sC / 2)) -
          sC * ((1 : ℝ) - (s + r - 1)) *
            (r + (s + r - 1) * (s + r / 2) - 1)) +
        (((1 / 2 : ℝ) - (s + r - 1)) / 2) *
          (2 * (r * rC + s * sC) * (s + r - 1) +
            (-sC + r / 2 - s * sC + r * sC / 2 - r * rC / 2)) =
        C + A * rC + B * sC := by
    dsimp [C, A, B]
    ring
  rw [hdecomp]
  by_cases hB_nonneg : 0 ≤ B
  · have hBterm_nonneg : 0 ≤ B * sC := mul_nonneg hB_nonneg hsC0
    nlinarith
  · have hB_nonpos : B ≤ 0 := le_of_not_ge hB_nonneg
    have hB_s_le_sC : B * s ≤ B * sC :=
      mul_le_mul_of_nonpos_left hsC_le_s hB_nonpos
    have hfloor_raw : 0 ≤
        (-r / 2 + r * s / 2 + r ^ 2 / 2) + B * s := by
      dsimp [B]
      exact
        large_vertical_nw_se_second_K_nonneg_middle_control_B_nonpos_floor_nonneg
          r s hr0 hs0 hunit
    have hfloor : 0 ≤ C + A + B * s := by
      have hid : C + A = -r / 2 + r * s / 2 + r ^ 2 / 2 := by
        dsimp [C, A]
        ring
      nlinarith
    nlinarith

/-- Final positive-margin scalar core after extracting the first-quadrant angle
order from `K >= 0` and the endpoint angle bound from `M > 0`. -/
private theorem large_vertical_nw_se_second_dual_right_boundary_margin_K_nonneg_angle_core
    (X r s rC sC : ℝ)
    (_hX_nonneg : 0 ≤ X)
    (hX_lt_half : X < (1 / 2 : ℝ))
    (hr0 : 0 ≤ r)
    (hr_pos : 0 < r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hK_nonneg : 0 ≤ s * rC - r * sC)
    (hr_le_rC : r ≤ rC)
    (hsC_le_s : sC ≤ s)
    (hvertical_margin : s + r - 1 < X)
    (_hangle : (1 : ℝ) < 5 * r / 4 + s / 2)
    (_hsep_boundary :
      (1 / 2 : ℝ) +
          (r * rC + s * sC + (s * rC - r * sC)) / 2 ≤
        sC * X + rC * ((1 : ℝ) + X / 2))
    (_hM_pos : 0 < r + X * (s + r / 2) - 1) :
    sC * ((1 : ℝ) - X) * (r + X * (s + r / 2) - 1) ≤
      r * X * (((1 : ℝ) - rC) / 2 + X * (rC - sC / 2)) := by
  let L : ℝ := s + r - 1
  let U : ℝ := (1 / 2 : ℝ)
  let Gap : ℝ → ℝ := fun T =>
    r * T * (((1 : ℝ) - rC) / 2 + T * (rC - sC / 2)) -
      sC * ((1 : ℝ) - T) * (r + T * (s + r / 2) - 1)
  let A : ℝ := r * rC + s * sC
  let B : ℝ := -sC + r / 2 - s * sC + r * sC / 2 - r * rC / 2
  let z : ℝ := (X - L) / (U - L)
  have hL_le_X : L ≤ X := by
    dsimp [L]
    exact le_of_lt hvertical_margin
  have hX_le_U : X ≤ U := by
    dsimp [U]
    linarith
  have hL_lt_U : L < U := by
    dsimp [L, U]
    linarith
  have hden_pos : 0 < U - L := by linarith
  have hz0 : 0 ≤ z := by
    dsimp [z]
    exact div_nonneg (sub_nonneg.mpr hL_le_X) (le_of_lt hden_pos)
  have hz1 : z ≤ 1 := by
    dsimp [z]
    rw [div_le_one₀ hden_pos]
    linarith
  have hone_minus_z_nonneg : 0 ≤ (1 : ℝ) - z := by linarith
  have hGap_quad :
      ∀ T : ℝ, Gap T = A * T ^ 2 + B * T + sC * ((1 : ℝ) - r) := by
    intro T
    dsimp [Gap, A, B]
    ring
  have hX_affine : X = L + (U - L) * z := by
    dsimp [z]
    rw [mul_div_cancel₀ _ (ne_of_gt hden_pos)]
    ring
  have hB0 : 0 ≤ Gap L := by
    dsimp [Gap, L]
    exact
      large_vertical_nw_se_second_K_nonneg_vertical_endpoint_gap
        r s rC sC hr0 hr_pos hs0 hunit hrC0 hsC0 hunitC hK_nonneg hr_le_rC
        hsC_le_s
  have hB2 : 0 ≤ Gap U := by
    dsimp [Gap, U]
    exact
      large_vertical_nw_se_second_K_nonneg_half_endpoint_gap
        r s rC sC hr0 hr_pos hs0 hunit hrC0 hsC0 hunitC hK_nonneg hr_le_rC
        hsC_le_s
  have hB1 : 0 ≤ Gap L + ((U - L) / 2) * (2 * A * L + B) := by
    dsimp [Gap, L, U, A, B]
    exact
      large_vertical_nw_se_second_K_nonneg_middle_control_gap
        r s rC sC hr0 hr_pos hs0 hunit hrC0 hsC0 hunitC hK_nonneg hr_le_rC
        hsC_le_s
  have hbern :
      Gap X =
        ((1 : ℝ) - z) ^ 2 * Gap L +
          2 * z * ((1 : ℝ) - z) * (Gap L + ((U - L) / 2) * (2 * A * L + B)) +
            z ^ 2 * Gap U := by
    rw [hX_affine]
    rw [hGap_quad (L + (U - L) * z), hGap_quad L, hGap_quad U]
    dsimp [U]
    ring
  have hGap_nonneg : 0 ≤ Gap X := by
    rw [hbern]
    positivity
  dsimp [Gap] at hGap_nonneg
  linarith

/-- Positive-margin core of the boundary-only `K >= 0` residual.

The main theorem below dispatches the easy `M <= 0` case directly from
`Q >= 0`; this is the remaining quantitative case where the signed SAT
boundary inequality must be used. -/
private theorem large_vertical_nw_se_second_dual_right_boundary_margin_K_nonneg_of_M_pos
    (X r s rC sC : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hX_lt_half : X < (1 / 2 : ℝ))
    (hr0 : 0 ≤ r)
    (hr_pos : 0 < r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hvertical_margin : s + r - 1 < X)
    (hK_nonneg : 0 ≤ s * rC - r * sC)
    (hsep_boundary :
      (1 / 2 : ℝ) +
          (r * rC + s * sC + (s * rC - r * sC)) / 2 ≤
        sC * X + rC * ((1 : ℝ) + X / 2))
    (hM_pos : 0 < r + X * (s + r / 2) - 1) :
    sC * ((1 : ℝ) - X) * (r + X * (s + r / 2) - 1) ≤
      r * X * (((1 : ℝ) - rC) / 2 + X * (rC - sC / 2)) := by
  have hr_le_rC :=
    large_vertical_nw_se_second_K_nonneg_r_le_rC r s rC sC hr0 hs0 hunit hrC0
      hsC0 hunitC hK_nonneg
  have hsC_le_s :=
    large_vertical_nw_se_second_K_nonneg_sC_le_s r s rC sC hr0 hs0 hunit hrC0
      hsC0 hunitC hK_nonneg
  have hangle : (1 : ℝ) < 5 * r / 4 + s / 2 := by
    have hM_lt : r + X * (s + r / 2) - 1 < 5 * r / 4 + s / 2 - 1 := by
      have hs_plus_nonneg : 0 ≤ s + r / 2 := by positivity
      have hmul_le : X * (s + r / 2) < (1 / 2 : ℝ) * (s + r / 2) := by
        by_cases hterm_pos : 0 < s + r / 2
        · exact mul_lt_mul_of_pos_right hX_lt_half hterm_pos
        · have hterm_nonpos : s + r / 2 ≤ 0 := le_of_not_gt hterm_pos
          nlinarith
      nlinarith
    nlinarith
  exact
    large_vertical_nw_se_second_dual_right_boundary_margin_K_nonneg_angle_core
      X r s rC sC hX_nonneg hX_lt_half hr0 hr_pos hs0 hunit hrC0 hsC0 hunitC
      hK_nonneg hr_le_rC hsC_le_s hvertical_margin hangle hsep_boundary hM_pos

/-- Boundary-only `K >= 0` residual for the dual-right side of the ordered
northwest/southeast second SAT branch.

The original center variables have already been used to move to the support
boundary `Y = 1 + X/2`; this is the remaining pure scalar certificate. -/
theorem large_vertical_nw_se_second_dual_right_boundary_margin_K_nonneg
    (X r s rC sC : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hX_lt_half : X < (1 / 2 : ℝ))
    (hr0 : 0 ≤ r)
    (hr_pos : 0 < r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hvertical_margin : s + r - 1 < X)
    (hK_nonneg : 0 ≤ s * rC - r * sC)
    (hsep_boundary :
      (1 / 2 : ℝ) +
          (r * rC + s * sC + (s * rC - r * sC)) / 2 ≤
        sC * X + rC * ((1 : ℝ) + X / 2)) :
    sC * ((1 : ℝ) - X) * (r + X * (s + r / 2) - 1) ≤
      r * X * (((1 : ℝ) - rC) / 2 + X * (rC - sC / 2)) := by
  let M : ℝ := r + X * (s + r / 2) - 1
  let Q : ℝ := ((1 : ℝ) - rC) / 2 + X * (rC - sC / 2)
  have hQ_nonneg : 0 ≤ Q := by
    dsimp [Q]
    exact
      large_vertical_nw_se_second_boundary_Q_nonneg
        X rC sC hX_nonneg hX_lt_half hrC0 hsC0 hunitC
  by_cases hM_nonpos : M ≤ 0
  · have hone_minus_X_nonneg : 0 ≤ (1 : ℝ) - X := by linarith
    have hlhs_nonpos : sC * ((1 : ℝ) - X) * M ≤ 0 := by
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hsC0 hone_minus_X_nonneg) hM_nonpos
    have hrhs_nonneg : 0 ≤ r * X * Q := by
      exact mul_nonneg (mul_nonneg hr0 hX_nonneg) hQ_nonneg
    dsimp [M, Q] at hlhs_nonpos hrhs_nonneg
    linarith
  · have hM_pos : 0 < M := lt_of_not_ge hM_nonpos
    exact
      large_vertical_nw_se_second_dual_right_boundary_margin_K_nonneg_of_M_pos
        X r s rC sC hX_nonneg hX_lt_half hr0 hr_pos hs0 hunit hrC0 hsC0
        hunitC hvertical_margin hK_nonneg hsep_boundary (by simpa [M] using hM_pos)

private theorem large_vertical_nw_se_second_affine_sat_target_nonneg
    (B0 Bc Bu T0 Tc Tu W V Sconst Scoeff c u : ℝ)
    (hc_le_one : c ≤ 1)
    (hsep_affine : 0 < B0 + Bc * c + Bu * u)
    (hW_def : W = -Bu)
    (hV_def : V = -Tu)
    (hSconst_def : Sconst = W * T0 - V * B0)
    (hScoeff_def : Scoeff = W * Tc - V * Bc)
    (hW_pos : 0 < W)
    (hV_nonneg : 0 ≤ V)
    (hScoeff_nonpos : Scoeff ≤ 0)
    (hS1_nonneg : 0 ≤ Sconst + Scoeff) :
    0 ≤ T0 + Tc * c + Tu * u := by
  have hS_nonneg : 0 ≤ Sconst + Scoeff * c := by
    have hcoeff_c_ge : Scoeff ≤ Scoeff * c := by
      have hmul := mul_le_mul_of_nonpos_left hc_le_one hScoeff_nonpos
      simpa using hmul
    linarith
  have hWu_bound : W * u < B0 + Bc * c := by
    rw [hW_def]
    linarith
  have hVWu_bound : V * (W * u) ≤ V * (B0 + Bc * c) := by
    exact mul_le_mul_of_nonneg_left (le_of_lt hWu_bound) hV_nonneg
  have hscaled_nonneg : 0 ≤ W * (T0 + Tc * c + Tu * u) := by
    have hid :
        W * (T0 + Tc * c + Tu * u) =
          (Sconst + Scoeff * c) + V * (B0 + Bc * c) - V * (W * u) := by
      rw [hSconst_def, hScoeff_def, hV_def]
      ring
    rw [hid]
    linarith
  by_contra hnot
  have htarget_neg : T0 + Tc * c + Tu * u < 0 := lt_of_not_ge hnot
  have hscaled_neg : W * (T0 + Tc * c + Tu * u) < 0 :=
    mul_neg_of_pos_of_neg hW_pos htarget_neg
  linarith

private theorem large_vertical_nw_se_second_K_nonpos_ab_a_pos_of_sep
    (X r s a b : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hX_lt_half : X < (1 / 2 : ℝ))
    (hr0 : 0 ≤ r)
    (hr_pos : 0 < r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hb0 : 0 ≤ b)
    (hsep_vertical :
      (1 + s + r) * ((1 / 2 : ℝ) + b * ((r + s) / 2 - X)) <
        a * (2 + X - (1 + s + r) * ((r - s) / 2))) :
    0 < a := by
  let D : ℝ := 1 + s + r
  let P : ℝ := (r + s) / 2 - X
  let H : ℝ := 2 + X - D * ((r - s) / 2)
  have hsum_ge : 1 ≤ s + r :=
    large_vertical_nw_se_second_unit_sum_ge_one r s hr0 hs0 hunit
  have hP_pos : 0 < P := by
    dsimp [P]
    linarith
  have hD_pos : 0 < D := by
    dsimp [D]
    linarith
  have hr_le_one : r ≤ 1 := by
    nlinarith [hunit, sq_nonneg s, sq_nonneg (r - 1)]
  have hr_sq_le_one : r ^ 2 ≤ 1 := by
    nlinarith [hr0, hr_le_one]
  have hD_rs_le_two : D * (r - s) ≤ 2 := by
    dsimp [D]
    nlinarith [hunit, hr_le_one, hr_sq_le_one, hs0]
  have hD_half_rs_le_one : D * ((r - s) / 2) ≤ 1 := by
    have hhalf_id : D * ((r - s) / 2) = (D * (r - s)) / 2 := by ring
    rw [hhalf_id]
    linarith
  have hH_nonneg : 0 ≤ H := by
    dsimp [H]
    linarith
  have hbracket_pos : 0 < (1 / 2 : ℝ) + b * P := by
    have hbP_nonneg : 0 ≤ b * P := mul_nonneg hb0 (le_of_lt hP_pos)
    linarith
  have hleft_pos : 0 < D * ((1 / 2 : ℝ) + b * P) :=
    mul_pos hD_pos hbracket_pos
  by_contra hnot
  have ha_nonpos : a ≤ 0 := le_of_not_gt hnot
  have hrhs_nonpos : a * H ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha_nonpos hH_nonneg
  have hsep' :
      D * ((1 / 2 : ℝ) + b * P) < a * H := by
    simpa [D, P, H] using hsep_vertical
  linarith

private theorem large_vertical_nw_se_second_K_nonpos_pq_target_q0_nonneg
    (X p : ℝ)
    (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    0 ≤ X ^ 2 - p ^ 2 * X ^ 2 := by
  have hp_sq_le_one : p ^ 2 ≤ 1 := by nlinarith
  have hX_sq_nonneg : 0 ≤ X ^ 2 := sq_nonneg X
  have hid : X ^ 2 - p ^ 2 * X ^ 2 = X ^ 2 * (1 - p ^ 2) := by ring
  rw [hid]
  nlinarith

private theorem large_vertical_nw_se_second_K_nonpos_pq_target_q0_pos
    (X p : ℝ)
    (hX_pos : 0 < X)
    (hp0 : 0 ≤ p)
    (hp_lt_one : p < 1) :
    0 < X ^ 2 - p ^ 2 * X ^ 2 := by
  have hX_sq_pos : 0 < X ^ 2 := sq_pos_of_pos hX_pos
  have hone_minus_p_sq_pos : 0 < (1 : ℝ) - p ^ 2 := by nlinarith
  have hid : X ^ 2 - p ^ 2 * X ^ 2 = X ^ 2 * (1 - p ^ 2) := by ring
  rw [hid]
  exact mul_pos hX_sq_pos hone_minus_p_sq_pos

private theorem large_vertical_nw_se_second_K_nonpos_pq_target_q2_nonneg
    (X p : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hX_lt_half : X < (1 / 2 : ℝ))
    (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    0 ≤ X - X ^ 2 - p ^ 2 * X + p ^ 2 * X ^ 2 := by
  have hp_sq_le_one : p ^ 2 ≤ 1 := by nlinarith
  have hone_minus_p_sq_nonneg : 0 ≤ (1 : ℝ) - p ^ 2 := by nlinarith
  have hone_minus_X_nonneg : 0 ≤ (1 : ℝ) - X := by nlinarith
  have hid :
      X - X ^ 2 - p ^ 2 * X + p ^ 2 * X ^ 2 =
        X * ((1 : ℝ) - X) * ((1 : ℝ) - p ^ 2) := by
    ring
  rw [hid]
  exact mul_nonneg (mul_nonneg hX_nonneg hone_minus_X_nonneg)
    hone_minus_p_sq_nonneg

private theorem large_vertical_nw_se_second_K_nonpos_pq_sep_q2_neg
    (X p : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hp0 : 0 ≤ p) :
    (-2 - X - 2 * p - 8 * p ^ 2 - 2 * p ^ 2 * X -
      2 * p ^ 3 - 2 * p ^ 4 - p ^ 4 * X) < 0 := by
  nlinarith [sq_nonneg p, sq_nonneg (p ^ 2), mul_nonneg (sq_nonneg p) hX_nonneg,
    mul_nonneg (sq_nonneg (p ^ 2)) hX_nonneg]

private theorem large_vertical_nw_se_second_K_nonpos_pq_sep_q0_pos
    (X p : ℝ)
    (hX_pos : 0 < X)
    (_hp0 : 0 ≤ p) :
    0 < X + 6 * p ^ 2 + 2 * p ^ 2 * X + 2 * p ^ 4 + p ^ 4 * X := by
  nlinarith [sq_nonneg p, sq_nonneg (p ^ 2),
    mul_nonneg (sq_nonneg p) (le_of_lt hX_pos),
    mul_nonneg (sq_nonneg (p ^ 2)) (le_of_lt hX_pos)]

private theorem large_vertical_nw_se_second_K_nonpos_pq_X_pos_of_M
    (X p : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hM_num_pos : 0 < X * (1 + 4 * p - p ^ 2) - 4 * p ^ 2) :
    0 < X := by
  by_contra hnot
  have hX_nonpos : X ≤ 0 := le_of_not_gt hnot
  have hX_eq : X = 0 := le_antisymm hX_nonpos hX_nonneg
  rw [hX_eq] at hM_num_pos
  nlinarith [sq_nonneg p]

private theorem large_vertical_nw_se_second_K_nonpos_pq_q_pos_of_dual
    (X p q : ℝ)
    (hX_pos : 0 < X)
    (hp0 : 0 ≤ p)
    (hq0 : 0 ≤ q)
    (hdual_num_pos :
      0 < 2 * q * (2 + X) * (1 + p ^ 2) -
        2 * X * (1 + p) * (1 - q ^ 2)) :
    0 < q := by
  by_contra hnot
  have hq_nonpos : q ≤ 0 := le_of_not_gt hnot
  have hq_eq : q = 0 := le_antisymm hq_nonpos hq0
  rw [hq_eq] at hdual_num_pos
  nlinarith [sq_nonneg p]

private theorem large_vertical_nw_se_second_K_nonpos_pq_p_lt_one_of_hr_pos
    (p : ℝ)
    (hp0 : 0 ≤ p)
    (hr_pos : 0 < (1 - p ^ 2) / (1 + p ^ 2)) :
    p < 1 := by
  have hden_pos : 0 < 1 + p ^ 2 := by nlinarith [sq_nonneg p]
  have hnum_pos : 0 < 1 - p ^ 2 := by
    exact (div_pos_iff_of_pos_right hden_pos).mp hr_pos
  nlinarith

private theorem large_vertical_nw_se_second_K_nonpos_pq_target_q2_pos
    (X p : ℝ)
    (hX_pos : 0 < X)
    (hX_lt_half : X < (1 / 2 : ℝ))
    (hp0 : 0 ≤ p)
    (hp_lt_one : p < 1) :
    0 < X - X ^ 2 - p ^ 2 * X + p ^ 2 * X ^ 2 := by
  have hone_minus_X_pos : 0 < (1 : ℝ) - X := by linarith
  have hone_minus_p_sq_pos : 0 < (1 : ℝ) - p ^ 2 := by nlinarith
  have hid :
      X - X ^ 2 - p ^ 2 * X + p ^ 2 * X ^ 2 =
        X * ((1 : ℝ) - X) * ((1 : ℝ) - p ^ 2) := by
    ring
  rw [hid]
  exact mul_pos (mul_pos hX_pos hone_minus_X_pos) hone_minus_p_sq_pos

private theorem large_vertical_nw_se_second_K_nonpos_pq_p_lt_two_thirds_of_support
    (X p : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hX_lt_half : X < (1 / 2 : ℝ))
    (hp0 : 0 ≤ p)
    (hsupport_num_pos :
      0 < X * (1 + 4 * p + 4 * p ^ 2 - p ^ 4) -
        2 * p * (1 + p + p ^ 2 + p ^ 3)) :
    p < (2 / 3 : ℝ) := by
  let A : ℝ := 1 + 4 * p + 4 * p ^ 2 - p ^ 4
  let B : ℝ := 1 + p + p ^ 2 + p ^ 3
  have hB_nonneg : 0 ≤ B := by
    dsimp [B]
    nlinarith [sq_nonneg p, mul_nonneg (sq_nonneg p) hp0]
  have hpB_nonneg : 0 ≤ p * B := mul_nonneg hp0 hB_nonneg
  have hsupport_AB_pos : 0 < X * A - 2 * p * B := by
    simpa [A, B] using hsupport_num_pos
  have hXA_pos : 0 < X * A := by
    nlinarith
  have hX_pos : 0 < X := by
    by_contra hnot
    have hX_nonpos : X ≤ 0 := le_of_not_gt hnot
    have hX_eq : X = 0 := le_antisymm hX_nonpos hX_nonneg
    rw [hX_eq] at hXA_pos
    nlinarith
  have hAX_pos : 0 < A * X := by
    rwa [mul_comm] at hXA_pos
  have hA_pos : 0 < A := pos_of_mul_pos_left hAX_pos (le_of_lt hX_pos)
  have hsupport_AB : 2 * p * B < X * A := by
    linarith
  have hXA_lt : X * A < (1 / 2 : ℝ) * A := by
    exact mul_lt_mul_of_pos_right hX_lt_half hA_pos
  have hAB_lt : 4 * p * B < A := by
    nlinarith
  have hpoly_pos : 0 < 1 - 4 * p ^ 3 - 5 * p ^ 4 := by
    dsimp [A, B] at hAB_lt
    nlinarith
  by_contra hnot
  have hp_ge : (2 / 3 : ℝ) ≤ p := le_of_not_gt hnot
  nlinarith [hpoly_pos, sq_nonneg p]

private theorem large_vertical_nw_se_second_K_nonpos_pq_target_q1_neg
    (X p : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hX_lt_half : X < (1 / 2 : ℝ))
    (hp0 : 0 ≤ p)
    (hsupport_num_pos :
      0 < X * (1 + 4 * p + 4 * p ^ 2 - p ^ 4) -
        2 * p * (1 + p + p ^ 2 + p ^ 3)) :
    -X - 4 * p * X + 4 * p * X ^ 2 + 4 * p ^ 2 -
        3 * p ^ 2 * X < 0 := by
  let A : ℝ := 1 + 4 * p + 4 * p ^ 2 - p ^ 4
  let B : ℝ := 1 + p + p ^ 2 + p ^ 3
  let C : ℝ := 1 + 2 * p + 3 * p ^ 2
  have hB_nonneg : 0 ≤ B := by
    dsimp [B]
    nlinarith [sq_nonneg p, mul_nonneg (sq_nonneg p) hp0]
  have hpB_nonneg : 0 ≤ p * B := mul_nonneg hp0 hB_nonneg
  have hsupport_AB_pos : 0 < X * A - 2 * p * B := by
    simpa [A, B] using hsupport_num_pos
  have hXA_pos : 0 < X * A := by
    nlinarith
  have hX_pos : 0 < X := by
    by_contra hnot
    have hX_nonpos : X ≤ 0 := le_of_not_gt hnot
    have hX_eq : X = 0 := le_antisymm hX_nonpos hX_nonneg
    rw [hX_eq] at hXA_pos
    nlinarith
  have hAX_pos : 0 < A * X := by
    rwa [mul_comm] at hXA_pos
  have hA_pos : 0 < A := pos_of_mul_pos_left hAX_pos (le_of_lt hX_pos)
  have hsupport_AB : 2 * p * B < X * A := by
    linarith
  have hC_pos : 0 < C := by
    dsimp [C]
    nlinarith [sq_nonneg p]
  have hsupport_times_C : (2 * p * B) * C < (X * A) * C :=
    mul_lt_mul_of_pos_right hsupport_AB hC_pos
  have hBC_bound : 2 * p * A ≤ B * C := by
    have hquad_nonneg : 0 ≤ 1 - 2 * p ^ 2 + 5 * p ^ 4 := by
      nlinarith [sq_nonneg (5 * p ^ 2 - 1)]
    have honep_nonneg : 0 ≤ 1 + p := by linarith
    have hprod_nonneg : 0 ≤ (1 + p) * (1 - 2 * p ^ 2 + 5 * p ^ 4) :=
      mul_nonneg honep_nonneg hquad_nonneg
    dsimp [A, B, C]
    nlinarith
  have htwop_nonneg : 0 ≤ 2 * p := by linarith
  have hBC_scaled : (2 * p) * (2 * p * A) ≤ (2 * p) * (B * C) :=
    mul_le_mul_of_nonneg_left hBC_bound htwop_nonneg
  have h4p2A_le : 4 * p ^ 2 * A ≤ (2 * p * B) * C := by
    nlinarith
  have h4p2A_lt : (4 * p ^ 2) * A < (X * C) * A := by
    nlinarith
  have hXC_gt : 4 * p ^ 2 < X * C :=
    lt_of_mul_lt_mul_right h4p2A_lt (le_of_lt hA_pos)
  have h4pX_sq_le : 4 * p * X ^ 2 ≤ 2 * p * X := by
    nlinarith [mul_nonneg hp0 hX_nonneg]
  have htarget_le :
      -X - 4 * p * X + 4 * p * X ^ 2 + 4 * p ^ 2 -
          3 * p ^ 2 * X ≤ 4 * p ^ 2 - X * C := by
    dsimp [C]
    nlinarith
  have htail_neg : 4 * p ^ 2 - X * C < 0 := by linarith
  linarith

private theorem large_vertical_nw_se_second_K_nonpos_pq_sep_q1_neg
    (X p : ℝ)
    (hX_lt_half : X < (1 / 2 : ℝ))
    (hp0 : 0 ≤ p)
    (hp_lt_two_thirds : p < (2 / 3 : ℝ)) :
    -2 + 4 * X - 6 * p + 4 * p * X - 2 * p ^ 2 +
        4 * p ^ 2 * X + 2 * p ^ 3 + 4 * p ^ 3 * X < 0 := by
  have hXm : 4 * X - 2 < 0 := by linarith
  have hp_le_one : p ≤ 1 := by linarith
  have hp_cube_le_p : p ^ 3 ≤ p := by
    nlinarith [hp0, hp_le_one, sq_nonneg p]
  have hp_sq_nonneg : 0 ≤ p ^ 2 := sq_nonneg p
  have hp_cube_nonneg : 0 ≤ p ^ 3 := by nlinarith [hp0, sq_nonneg p]
  have htail_nonpos : -4 * p + 4 * p ^ 3 ≤ 0 := by nlinarith
  have hcoeff_bound :
      -2 + 4 * X - 6 * p + 4 * p * X - 2 * p ^ 2 +
          4 * p ^ 2 * X + 2 * p ^ 3 + 4 * p ^ 3 * X ≤
        (-2 + 4 * X) + (-4 * p + 4 * p ^ 3) := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hp0 (le_of_lt hXm),
      mul_nonpos_of_nonneg_of_nonpos hp_sq_nonneg (le_of_lt hXm),
      mul_nonpos_of_nonneg_of_nonpos hp_cube_nonneg (le_of_lt hXm)]
  have hbase_neg : (-2 + 4 * X) + (-4 * p + 4 * p ^ 3) < 0 := by
    linarith
  exact lt_of_le_of_lt hcoeff_bound hbase_neg

private theorem large_vertical_nw_se_second_K_nonpos_pq_sep_deriv_neg
    (X p q : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hX_lt_half : X < (1 / 2 : ℝ))
    (hp0 : 0 ≤ p)
    (hp_lt_two_thirds : p < (2 / 3 : ℝ))
    (hq0 : 0 ≤ q) :
    -2 + 4 * X - 6 * p + 4 * p * X - 2 * p ^ 2 +
        4 * p ^ 2 * X + 2 * p ^ 3 + 4 * p ^ 3 * X +
      2 * q *
        (-2 - X - 2 * p - 8 * p ^ 2 - 2 * p ^ 2 * X -
          2 * p ^ 3 - 2 * p ^ 4 - p ^ 4 * X) < 0 := by
  have hq1_neg :
      -2 + 4 * X - 6 * p + 4 * p * X - 2 * p ^ 2 +
          4 * p ^ 2 * X + 2 * p ^ 3 + 4 * p ^ 3 * X < 0 :=
    large_vertical_nw_se_second_K_nonpos_pq_sep_q1_neg
      X p hX_lt_half hp0 hp_lt_two_thirds
  have hq2_neg :
      (-2 - X - 2 * p - 8 * p ^ 2 - 2 * p ^ 2 * X -
        2 * p ^ 3 - 2 * p ^ 4 - p ^ 4 * X) < 0 :=
    large_vertical_nw_se_second_K_nonpos_pq_sep_q2_neg X p hX_nonneg hp0
  have hquad_nonpos :
      2 * q *
        (-2 - X - 2 * p - 8 * p ^ 2 - 2 * p ^ 2 * X -
          2 * p ^ 3 - 2 * p ^ 4 - p ^ 4 * X) ≤ 0 := by
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_lt hq2_neg)
  linarith

private theorem large_vertical_nw_se_second_K_nonpos_pq_sep_linear_bound
    (X p q : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hp0 : 0 ≤ p)
    (hsep_num_pos :
      0 <
        X + 6 * p ^ 2 + 2 * p ^ 2 * X + 2 * p ^ 4 + p ^ 4 * X +
          q *
            (-2 + 4 * X - 6 * p + 4 * p * X - 2 * p ^ 2 +
              4 * p ^ 2 * X + 2 * p ^ 3 + 4 * p ^ 3 * X) +
            q ^ 2 *
              (-2 - X - 2 * p - 8 * p ^ 2 - 2 * p ^ 2 * X -
                2 * p ^ 3 - 2 * p ^ 4 - p ^ 4 * X)) :
    q *
        (2 - 4 * X + 6 * p - 4 * p * X + 2 * p ^ 2 -
          4 * p ^ 2 * X - 2 * p ^ 3 - 4 * p ^ 3 * X) <
      X + 6 * p ^ 2 + 2 * p ^ 2 * X + 2 * p ^ 4 + p ^ 4 * X := by
  have hq2_neg :
      (-2 - X - 2 * p - 8 * p ^ 2 - 2 * p ^ 2 * X -
        2 * p ^ 3 - 2 * p ^ 4 - p ^ 4 * X) < 0 :=
    large_vertical_nw_se_second_K_nonpos_pq_sep_q2_neg X p hX_nonneg hp0
  have hq2_term_nonpos :
      q ^ 2 *
        (-2 - X - 2 * p - 8 * p ^ 2 - 2 * p ^ 2 * X -
          2 * p ^ 3 - 2 * p ^ 4 - p ^ 4 * X) ≤ 0 := by
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg q) (le_of_lt hq2_neg)
  have hlinear_pos :
      0 <
        X + 6 * p ^ 2 + 2 * p ^ 2 * X + 2 * p ^ 4 + p ^ 4 * X +
          q *
            (-2 + 4 * X - 6 * p + 4 * p * X - 2 * p ^ 2 +
              4 * p ^ 2 * X + 2 * p ^ 3 + 4 * p ^ 3 * X) := by
    nlinarith
  nlinarith

private theorem concave_quadratic_discriminant_pos_of_endpoint_pos
    (a b c : ℝ)
    (ha_neg : a < 0)
    (hc_pos : 0 < c) :
    0 < b ^ 2 - 4 * a * c := by
  have hneg_ac_pos : 0 < -(4 * a * c) := by nlinarith
  nlinarith [sq_nonneg b]

private theorem concave_quadratic_positive_root_pos
    (a b c : ℝ)
    (ha_neg : a < 0)
    (hc_pos : 0 < c) :
    0 < (-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) := by
  have hdisc_pos : 0 < b ^ 2 - 4 * a * c :=
    concave_quadratic_discriminant_pos_of_endpoint_pos a b c ha_neg hc_pos
  have hdisc_nonneg : 0 ≤ b ^ 2 - 4 * a * c := le_of_lt hdisc_pos
  have hsqrt_nonneg : 0 ≤ Real.sqrt (b ^ 2 - 4 * a * c) :=
    Real.sqrt_nonneg _
  have hneg_b_lt_sqrt : -b < Real.sqrt (b ^ 2 - 4 * a * c) := by
    by_cases hb_nonneg : 0 ≤ -b
    · have hb_sq_lt :
          (-b) ^ 2 < (Real.sqrt (b ^ 2 - 4 * a * c)) ^ 2 := by
        rw [Real.sq_sqrt hdisc_nonneg]
        nlinarith
      exact (sq_lt_sq₀ hb_nonneg hsqrt_nonneg).1 hb_sq_lt
    · linarith
  have hnum_neg : -b - Real.sqrt (b ^ 2 - 4 * a * c) < 0 := by
    linarith
  have hden_neg : 2 * a < 0 := by linarith
  exact div_pos_of_neg_of_neg hnum_neg hden_neg

private theorem concave_quadratic_positive_root_eq_zero
    (a b c : ℝ)
    (ha_neg : a < 0)
    (hc_pos : 0 < c) :
    a * ((-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)) ^ 2 +
        b * ((-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)) + c = 0 := by
  have hdisc_pos : 0 < b ^ 2 - 4 * a * c :=
    concave_quadratic_discriminant_pos_of_endpoint_pos a b c ha_neg hc_pos
  have hdisc_nonneg : 0 ≤ b ^ 2 - 4 * a * c := le_of_lt hdisc_pos
  have hdisc_nonneg' : 0 ≤ b ^ 2 - a * c * 4 := by nlinarith
  have ha_ne : a ≠ 0 := by linarith
  field_simp [ha_ne]
  ring_nf
  rw [Real.sq_sqrt hdisc_nonneg']
  ring

private theorem concave_quadratic_q_lt_positive_root_of_pos
    (a b c q r : ℝ)
    (ha_neg : a < 0)
    (hb_neg : b < 0)
    (hr_pos : 0 < r)
    (hr_zero : a * r ^ 2 + b * r + c = 0)
    (hq_pos : 0 < a * q ^ 2 + b * q + c) :
    q < r := by
  by_contra hnot
  have hr_le_q : r ≤ q := le_of_not_gt hnot
  have hq_sub_r_nonneg : 0 ≤ q - r := by linarith
  have hsum_pos : 0 < q + r := by linarith
  have hfactor_neg : a * (q + r) + b < 0 := by
    have ha_sum_neg : a * (q + r) < 0 := mul_neg_of_neg_of_pos ha_neg hsum_pos
    linarith
  have hdiff_nonpos :
      (q - r) * (a * (q + r) + b) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hq_sub_r_nonneg (le_of_lt hfactor_neg)
  have hdiff_id :
      a * q ^ 2 + b * q + c - (a * r ^ 2 + b * r + c) =
        (q - r) * (a * (q + r) + b) := by
    ring
  have hdiff_pos :
      0 < a * q ^ 2 + b * q + c - (a * r ^ 2 + b * r + c) := by
    rw [hr_zero]
    simpa using hq_pos
  rw [hdiff_id] at hdiff_pos
  linarith

private theorem convex_quadratic_nonneg_of_le_root_deriv_nonpos
    (A B C q r : ℝ)
    (hA_pos : 0 < A)
    (hq_le_r : q ≤ r)
    (hderiv_r_nonpos : B + 2 * A * r ≤ 0)
    (hr_nonneg : 0 ≤ A * r ^ 2 + B * r + C) :
    0 ≤ A * q ^ 2 + B * q + C := by
  have hq_minus_r_nonpos : q - r ≤ 0 := by linarith
  have hsum_le : q + r ≤ 2 * r := by linarith
  have hA_sum_le : A * (q + r) ≤ A * (2 * r) :=
    mul_le_mul_of_nonneg_left hsum_le (le_of_lt hA_pos)
  have hfactor_nonpos : A * (q + r) + B ≤ 0 := by
    nlinarith
  have hdiff_nonneg :
      0 ≤ (q - r) * (A * (q + r) + B) :=
    mul_nonneg_of_nonpos_of_nonpos hq_minus_r_nonpos hfactor_nonpos
  have hdiff_id :
      A * q ^ 2 + B * q + C - (A * r ^ 2 + B * r + C) =
        (q - r) * (A * (q + r) + B) := by
    ring
  nlinarith

private theorem concave_quadratic_positive_root_le_of_eval_nonpos
    (a b c r v : ℝ)
    (ha_neg : a < 0)
    (hb_neg : b < 0)
    (hr_pos : 0 < r)
    (hr_zero : a * r ^ 2 + b * r + c = 0)
    (hv_nonneg : 0 ≤ v)
    (hv_nonpos : a * v ^ 2 + b * v + c ≤ 0) :
    r ≤ v := by
  by_contra hnot
  have hv_lt_r : v < r := lt_of_not_ge hnot
  have hv_minus_r_neg : v - r < 0 := by linarith
  have hv_plus_r_pos : 0 < v + r := by linarith
  have hfactor_neg : a * (v + r) + b < 0 := by
    have ha_sum_neg : a * (v + r) < 0 := mul_neg_of_neg_of_pos ha_neg hv_plus_r_pos
    linarith
  have hdiff_pos :
      0 < (v - r) * (a * (v + r) + b) :=
    mul_pos_of_neg_of_neg hv_minus_r_neg hfactor_neg
  have hdiff_id :
      a * v ^ 2 + b * v + c - (a * r ^ 2 + b * r + c) =
        (v - r) * (a * (v + r) + b) := by
    ring
  have hval_pos : 0 < a * v ^ 2 + b * v + c := by
    rw [← hdiff_id] at hdiff_pos
    nlinarith
  linarith

private noncomputable def large_vertical_nw_se_second_K_nonpos_pq_sep_root
    (X p : ℝ) : ℝ :=
  (-(-2 + 4 * X - 6 * p + 4 * p * X - 2 * p ^ 2 +
        4 * p ^ 2 * X + 2 * p ^ 3 + 4 * p ^ 3 * X) -
      Real.sqrt
        ((-2 + 4 * X - 6 * p + 4 * p * X - 2 * p ^ 2 +
            4 * p ^ 2 * X + 2 * p ^ 3 + 4 * p ^ 3 * X) ^ 2 -
          4 *
            (-2 - X - 2 * p - 8 * p ^ 2 - 2 * p ^ 2 * X -
              2 * p ^ 3 - 2 * p ^ 4 - p ^ 4 * X) *
            (X + 6 * p ^ 2 + 2 * p ^ 2 * X + 2 * p ^ 4 + p ^ 4 * X))) /
    (2 *
      (-2 - X - 2 * p - 8 * p ^ 2 - 2 * p ^ 2 * X -
        2 * p ^ 3 - 2 * p ^ 4 - p ^ 4 * X))

private theorem sqrt_linear_nonneg_of_sq_margin
    (P Q D : ℝ)
    (hD_nonneg : 0 ≤ D)
    (hP_nonneg : 0 ≤ P)
    (hQ_nonpos : Q ≤ 0)
    (hmargin : 0 ≤ P ^ 2 - Q ^ 2 * D) :
    0 ≤ P + Q * Real.sqrt D := by
  have hsqrt_nonneg : 0 ≤ Real.sqrt D := Real.sqrt_nonneg D
  have hminusQ_nonneg : 0 ≤ -Q := by linarith
  have hleft_nonneg : 0 ≤ (-Q) * Real.sqrt D :=
    mul_nonneg hminusQ_nonneg hsqrt_nonneg
  have hsq_bound : ((-Q) * Real.sqrt D) ^ 2 ≤ P ^ 2 := by
    have hsqrt_sq : (Real.sqrt D) ^ 2 = D := Real.sq_sqrt hD_nonneg
    rw [mul_pow, hsqrt_sq]
    nlinarith
  have hleft_le_P : (-Q) * Real.sqrt D ≤ P :=
    (sq_le_sq₀ hleft_nonneg hP_nonneg).mp hsq_bound
  nlinarith

private theorem quadratic_at_sqrt_root_scaled_identity
    (A B C Sa Sb D : ℝ)
    (hD_nonneg : 0 ≤ D)
    (hSa_ne : Sa ≠ 0) :
    (4 * Sa ^ 2) *
        (A * ((-Sb - Real.sqrt D) / (2 * Sa)) ^ 2 +
          B * ((-Sb - Real.sqrt D) / (2 * Sa)) + C) =
      A * (Sb ^ 2 + D) - 2 * B * Sa * Sb + 4 * C * Sa ^ 2 +
        (2 * A * Sb - 2 * B * Sa) * Real.sqrt D := by
  field_simp [hSa_ne]
  ring_nf
  rw [Real.sq_sqrt hD_nonneg]
  ring

private theorem target_at_sep_root_rat_nonneg_of_signs
    (A B C Sa Sb D : ℝ)
    (hA_nonneg : 0 ≤ A)
    (hC_nonneg : 0 ≤ C)
    (hB_neg : B < 0)
    (hSa_neg : Sa < 0)
    (hSb_neg : Sb < 0)
    (hD_nonneg : 0 ≤ D) :
    0 ≤ A * (Sb ^ 2 + D) - 2 * B * Sa * Sb + 4 * C * Sa ^ 2 := by
  have hfirst_nonneg : 0 ≤ A * (Sb ^ 2 + D) :=
    mul_nonneg hA_nonneg (add_nonneg (sq_nonneg Sb) hD_nonneg)
  have hmiddle_nonneg : 0 ≤ -2 * B * Sa * Sb := by
    have hB_Sa_pos : 0 < B * Sa := mul_pos_of_neg_of_neg hB_neg hSa_neg
    have hB_Sa_Sb_neg : B * Sa * Sb < 0 := mul_neg_of_pos_of_neg hB_Sa_pos hSb_neg
    nlinarith
  have hlast_nonneg : 0 ≤ 4 * C * Sa ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) hC_nonneg) (sq_nonneg Sa)
  nlinarith

private theorem large_vertical_nw_se_second_K_nonpos_pq_target_at_sep_root_rat_nonneg
    (X p : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hX_lt_half : X < (1 / 2 : ℝ))
    (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1)
    (_hr_pos : 0 < (1 - p ^ 2) / (1 + p ^ 2))
    (hsupport_num_pos :
      0 < X * (1 + 4 * p + 4 * p ^ 2 - p ^ 4) -
        2 * p * (1 + p + p ^ 2 + p ^ 3))
    (hM_num_pos : 0 < X * (1 + 4 * p - p ^ 2) - 4 * p ^ 2) :
    let A : ℝ := X - X ^ 2 - p ^ 2 * X + p ^ 2 * X ^ 2
    let B : ℝ := -X - 4 * p * X + 4 * p * X ^ 2 + 4 * p ^ 2 -
      3 * p ^ 2 * X
    let C : ℝ := X ^ 2 - p ^ 2 * X ^ 2
    let Sa : ℝ := -2 - X - 2 * p - 8 * p ^ 2 - 2 * p ^ 2 * X -
      2 * p ^ 3 - 2 * p ^ 4 - p ^ 4 * X
    let Sb : ℝ := -2 + 4 * X - 6 * p + 4 * p * X - 2 * p ^ 2 +
      4 * p ^ 2 * X + 2 * p ^ 3 + 4 * p ^ 3 * X
    let Sc : ℝ := X + 6 * p ^ 2 + 2 * p ^ 2 * X + 2 * p ^ 4 + p ^ 4 * X
    let D : ℝ := Sb ^ 2 - 4 * Sa * Sc
    0 ≤ A * (Sb ^ 2 + D) - 2 * B * Sa * Sb + 4 * C * Sa ^ 2 := by
  let A : ℝ := X - X ^ 2 - p ^ 2 * X + p ^ 2 * X ^ 2
  let B : ℝ := -X - 4 * p * X + 4 * p * X ^ 2 + 4 * p ^ 2 -
    3 * p ^ 2 * X
  let C : ℝ := X ^ 2 - p ^ 2 * X ^ 2
  let Sa : ℝ := -2 - X - 2 * p - 8 * p ^ 2 - 2 * p ^ 2 * X -
    2 * p ^ 3 - 2 * p ^ 4 - p ^ 4 * X
  let Sb : ℝ := -2 + 4 * X - 6 * p + 4 * p * X - 2 * p ^ 2 +
    4 * p ^ 2 * X + 2 * p ^ 3 + 4 * p ^ 3 * X
  let Sc : ℝ := X + 6 * p ^ 2 + 2 * p ^ 2 * X + 2 * p ^ 4 + p ^ 4 * X
  let D : ℝ := Sb ^ 2 - 4 * Sa * Sc
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    exact large_vertical_nw_se_second_K_nonpos_pq_target_q2_nonneg
      X p hX_nonneg hX_lt_half hp0 hp1
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    exact large_vertical_nw_se_second_K_nonpos_pq_target_q0_nonneg X p hp0 hp1
  have hB_neg : B < 0 := by
    dsimp [B]
    exact large_vertical_nw_se_second_K_nonpos_pq_target_q1_neg
      X p hX_nonneg hX_lt_half hp0 hsupport_num_pos
  have hSa_neg : Sa < 0 := by
    dsimp [Sa]
    exact large_vertical_nw_se_second_K_nonpos_pq_sep_q2_neg X p hX_nonneg hp0
  have hX_pos : 0 < X :=
    large_vertical_nw_se_second_K_nonpos_pq_X_pos_of_M X p hX_nonneg hM_num_pos
  have hSc_pos : 0 < Sc := by
    dsimp [Sc]
    exact large_vertical_nw_se_second_K_nonpos_pq_sep_q0_pos X p hX_pos hp0
  have hp_lt_two_thirds : p < (2 / 3 : ℝ) :=
    large_vertical_nw_se_second_K_nonpos_pq_p_lt_two_thirds_of_support
      X p hX_nonneg hX_lt_half hp0 hsupport_num_pos
  have hSb_neg : Sb < 0 := by
    dsimp [Sb]
    exact large_vertical_nw_se_second_K_nonpos_pq_sep_q1_neg
      X p hX_lt_half hp0 hp_lt_two_thirds
  have hD_nonneg : 0 ≤ D := by
    dsimp [D]
    have hSaSc_nonpos : Sa * Sc ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_lt hSa_neg) (le_of_lt hSc_pos)
    nlinarith [sq_nonneg Sb, hSaSc_nonpos]
  exact target_at_sep_root_rat_nonneg_of_signs
    A B C Sa Sb D hA_nonneg hC_nonneg hB_neg hSa_neg hSb_neg hD_nonneg

private theorem large_vertical_nw_se_second_K_nonpos_pq_target_at_sep_root_sqrt_coeff_nonpos
    (X p : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hX_lt_half : X < (1 / 2 : ℝ))
    (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1)
    (_hr_pos : 0 < (1 - p ^ 2) / (1 + p ^ 2))
    (hsupport_num_pos :
      0 < X * (1 + 4 * p + 4 * p ^ 2 - p ^ 4) -
        2 * p * (1 + p + p ^ 2 + p ^ 3))
    (_hM_num_pos : 0 < X * (1 + 4 * p - p ^ 2) - 4 * p ^ 2) :
    let A : ℝ := X - X ^ 2 - p ^ 2 * X + p ^ 2 * X ^ 2
    let B : ℝ := -X - 4 * p * X + 4 * p * X ^ 2 + 4 * p ^ 2 -
      3 * p ^ 2 * X
    let Sa : ℝ := -2 - X - 2 * p - 8 * p ^ 2 - 2 * p ^ 2 * X -
      2 * p ^ 3 - 2 * p ^ 4 - p ^ 4 * X
    let Sb : ℝ := -2 + 4 * X - 6 * p + 4 * p * X - 2 * p ^ 2 +
      4 * p ^ 2 * X + 2 * p ^ 3 + 4 * p ^ 3 * X
    2 * A * Sb - 2 * B * Sa ≤ 0 := by
  let A : ℝ := X - X ^ 2 - p ^ 2 * X + p ^ 2 * X ^ 2
  let B : ℝ := -X - 4 * p * X + 4 * p * X ^ 2 + 4 * p ^ 2 -
    3 * p ^ 2 * X
  let Sa : ℝ := -2 - X - 2 * p - 8 * p ^ 2 - 2 * p ^ 2 * X -
    2 * p ^ 3 - 2 * p ^ 4 - p ^ 4 * X
  let Sb : ℝ := -2 + 4 * X - 6 * p + 4 * p * X - 2 * p ^ 2 +
    4 * p ^ 2 * X + 2 * p ^ 3 + 4 * p ^ 3 * X
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    exact large_vertical_nw_se_second_K_nonpos_pq_target_q2_nonneg
      X p hX_nonneg hX_lt_half hp0 hp1
  have hB_neg : B < 0 := by
    dsimp [B]
    exact large_vertical_nw_se_second_K_nonpos_pq_target_q1_neg
      X p hX_nonneg hX_lt_half hp0 hsupport_num_pos
  have hSa_neg : Sa < 0 := by
    dsimp [Sa]
    exact large_vertical_nw_se_second_K_nonpos_pq_sep_q2_neg X p hX_nonneg hp0
  have hp_lt_two_thirds : p < (2 / 3 : ℝ) :=
    large_vertical_nw_se_second_K_nonpos_pq_p_lt_two_thirds_of_support
      X p hX_nonneg hX_lt_half hp0 hsupport_num_pos
  have hSb_neg : Sb < 0 := by
    dsimp [Sb]
    exact large_vertical_nw_se_second_K_nonpos_pq_sep_q1_neg
      X p hX_lt_half hp0 hp_lt_two_thirds
  have hterm1_nonpos : 2 * A * Sb ≤ 0 := by
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by norm_num) hA_nonneg) (le_of_lt hSb_neg)
  have hB_Sa_pos : 0 < B * Sa := mul_pos_of_neg_of_neg hB_neg hSa_neg
  have hterm2_nonpos : -(2 * B * Sa) ≤ 0 := by
    nlinarith
  nlinarith

private theorem large_vertical_nw_se_second_K_nonpos_pq_target_at_sep_root_margin_nonneg
    (X p : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hX_lt_half : X < (1 / 2 : ℝ))
    (hp0 : 0 ≤ p)
    (_hp1 : p ≤ 1)
    (_hr_pos : 0 < (1 - p ^ 2) / (1 + p ^ 2))
    (hsupport_num_pos :
      0 < X * (1 + 4 * p + 4 * p ^ 2 - p ^ 4) -
        2 * p * (1 + p + p ^ 2 + p ^ 3))
    (_hM_num_pos : 0 < X * (1 + 4 * p - p ^ 2) - 4 * p ^ 2) :
    let A : ℝ := X - X ^ 2 - p ^ 2 * X + p ^ 2 * X ^ 2
    let B : ℝ := -X - 4 * p * X + 4 * p * X ^ 2 + 4 * p ^ 2 -
      3 * p ^ 2 * X
    let C : ℝ := X ^ 2 - p ^ 2 * X ^ 2
    let Sa : ℝ := -2 - X - 2 * p - 8 * p ^ 2 - 2 * p ^ 2 * X -
      2 * p ^ 3 - 2 * p ^ 4 - p ^ 4 * X
    let Sb : ℝ := -2 + 4 * X - 6 * p + 4 * p * X - 2 * p ^ 2 +
      4 * p ^ 2 * X + 2 * p ^ 3 + 4 * p ^ 3 * X
    let Sc : ℝ := X + 6 * p ^ 2 + 2 * p ^ 2 * X + 2 * p ^ 4 + p ^ 4 * X
    let D : ℝ := Sb ^ 2 - 4 * Sa * Sc
    let P : ℝ := A * (Sb ^ 2 + D) - 2 * B * Sa * Sb + 4 * C * Sa ^ 2
    let Q : ℝ := 2 * A * Sb - 2 * B * Sa
    0 ≤ P ^ 2 - Q ^ 2 * D := by
  change 0 ≤ large_vertical_nw_se_second_margin_expr X p
  rw [large_vertical_nw_se_second_margin_factor_identity]
  have hp_lt_two_thirds : p < (2 / 3 : ℝ) :=
    large_vertical_nw_se_second_K_nonpos_pq_p_lt_two_thirds_of_support
      X p hX_nonneg hX_lt_half hp0 hsupport_num_pos
  have hsupport_num_pos' :
      0 < X * large_vertical_nw_se_second_support_den p -
        large_vertical_nw_se_second_support_num p := by
    simpa [large_vertical_nw_se_second_support_den,
      large_vertical_nw_se_second_support_num] using hsupport_num_pos
  have hR_nonpos :
      large_vertical_nw_se_second_margin_poly X p ≤ 0 :=
    large_vertical_nw_se_second_margin_poly_nonpos_of_support
      X p hX_nonneg hX_lt_half hp0 hp_lt_two_thirds hsupport_num_pos'
  have hscale_nonpos :
      -64 * large_vertical_nw_se_second_vertex_sep_q2 X p ^ 2 ≤ 0 := by
    nlinarith [sq_nonneg (large_vertical_nw_se_second_vertex_sep_q2 X p)]
  exact mul_nonneg_of_nonpos_of_nonpos hscale_nonpos hR_nonpos

private theorem large_vertical_nw_se_second_K_nonpos_pq_target_at_sep_root_nonneg
    (X p : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hX_lt_half : X < (1 / 2 : ℝ))
    (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1)
    (hr_pos : 0 < (1 - p ^ 2) / (1 + p ^ 2))
    (hsupport_num_pos :
      0 < X * (1 + 4 * p + 4 * p ^ 2 - p ^ 4) -
        2 * p * (1 + p + p ^ 2 + p ^ 3))
    (hM_num_pos : 0 < X * (1 + 4 * p - p ^ 2) - 4 * p ^ 2) :
    0 ≤
      (X - X ^ 2 - p ^ 2 * X + p ^ 2 * X ^ 2) *
          large_vertical_nw_se_second_K_nonpos_pq_sep_root X p ^ 2 +
        (-X - 4 * p * X + 4 * p * X ^ 2 + 4 * p ^ 2 -
            3 * p ^ 2 * X) *
        large_vertical_nw_se_second_K_nonpos_pq_sep_root X p +
        (X ^ 2 - p ^ 2 * X ^ 2) := by
  let A : ℝ := X - X ^ 2 - p ^ 2 * X + p ^ 2 * X ^ 2
  let B : ℝ := -X - 4 * p * X + 4 * p * X ^ 2 + 4 * p ^ 2 -
    3 * p ^ 2 * X
  let C : ℝ := X ^ 2 - p ^ 2 * X ^ 2
  let Sa : ℝ := -2 - X - 2 * p - 8 * p ^ 2 - 2 * p ^ 2 * X -
    2 * p ^ 3 - 2 * p ^ 4 - p ^ 4 * X
  let Sb : ℝ := -2 + 4 * X - 6 * p + 4 * p * X - 2 * p ^ 2 +
    4 * p ^ 2 * X + 2 * p ^ 3 + 4 * p ^ 3 * X
  let Sc : ℝ := X + 6 * p ^ 2 + 2 * p ^ 2 * X + 2 * p ^ 4 + p ^ 4 * X
  let D : ℝ := Sb ^ 2 - 4 * Sa * Sc
  let P : ℝ := A * (Sb ^ 2 + D) - 2 * B * Sa * Sb + 4 * C * Sa ^ 2
  let Q : ℝ := 2 * A * Sb - 2 * B * Sa
  let sep_root : ℝ := large_vertical_nw_se_second_K_nonpos_pq_sep_root X p
  let T : ℝ := A * sep_root ^ 2 + B * sep_root + C
  have hX_pos : 0 < X :=
    large_vertical_nw_se_second_K_nonpos_pq_X_pos_of_M X p hX_nonneg hM_num_pos
  have hSa_neg : Sa < 0 := by
    dsimp [Sa]
    exact large_vertical_nw_se_second_K_nonpos_pq_sep_q2_neg X p hX_nonneg hp0
  have hSc_pos : 0 < Sc := by
    dsimp [Sc]
    exact large_vertical_nw_se_second_K_nonpos_pq_sep_q0_pos X p hX_pos hp0
  have hD_pos : 0 < D := by
    dsimp [D, Sa, Sb, Sc]
    exact
      concave_quadratic_discriminant_pos_of_endpoint_pos
        (-2 - X - 2 * p - 8 * p ^ 2 - 2 * p ^ 2 * X -
          2 * p ^ 3 - 2 * p ^ 4 - p ^ 4 * X)
        (-2 + 4 * X - 6 * p + 4 * p * X - 2 * p ^ 2 +
          4 * p ^ 2 * X + 2 * p ^ 3 + 4 * p ^ 3 * X)
        (X + 6 * p ^ 2 + 2 * p ^ 2 * X + 2 * p ^ 4 + p ^ 4 * X)
        (large_vertical_nw_se_second_K_nonpos_pq_sep_q2_neg X p hX_nonneg hp0)
        (large_vertical_nw_se_second_K_nonpos_pq_sep_q0_pos X p hX_pos hp0)
  have hD_nonneg : 0 ≤ D := le_of_lt hD_pos
  have hP_nonneg : 0 ≤ P := by
    simpa [A, B, C, Sa, Sb, Sc, D, P] using
      large_vertical_nw_se_second_K_nonpos_pq_target_at_sep_root_rat_nonneg
        X p hX_nonneg hX_lt_half hp0 hp1 hr_pos hsupport_num_pos hM_num_pos
  have hQ_nonpos : Q ≤ 0 := by
    simpa [A, B, Sa, Sb, Q] using
      large_vertical_nw_se_second_K_nonpos_pq_target_at_sep_root_sqrt_coeff_nonpos
        X p hX_nonneg hX_lt_half hp0 hp1 hr_pos hsupport_num_pos hM_num_pos
  have hmargin : 0 ≤ P ^ 2 - Q ^ 2 * D := by
    simpa [A, B, C, Sa, Sb, Sc, D, P, Q] using
      large_vertical_nw_se_second_K_nonpos_pq_target_at_sep_root_margin_nonneg
        X p hX_nonneg hX_lt_half hp0 hp1 hr_pos hsupport_num_pos hM_num_pos
  have hroot_scaled_nonneg : 0 ≤ P + Q * Real.sqrt D :=
    sqrt_linear_nonneg_of_sq_margin P Q D hD_nonneg hP_nonneg hQ_nonpos hmargin
  have hSa_ne : Sa ≠ 0 := by linarith
  have hscale_pos : 0 < 4 * Sa ^ 2 :=
    mul_pos (by norm_num) (sq_pos_of_ne_zero hSa_ne)
  have hscaled_identity : (4 * Sa ^ 2) * T = P + Q * Real.sqrt D := by
    have hsep_root_eq :
        sep_root = (-Sb - Real.sqrt D) / (2 * Sa) := by
      dsimp [sep_root, large_vertical_nw_se_second_K_nonpos_pq_sep_root,
        D, Sa, Sb, Sc]
    dsimp [T, P, Q]
    rw [hsep_root_eq]
    have hid :=
      quadratic_at_sqrt_root_scaled_identity A B C Sa Sb D hD_nonneg hSa_ne
    exact hid
  have hscaled_nonneg : 0 ≤ (4 * Sa ^ 2) * T := by
    rw [hscaled_identity]
    exact hroot_scaled_nonneg
  have hT_nonneg : 0 ≤ T := by
    by_contra hnot
    have hT_neg : T < 0 := lt_of_not_ge hnot
    have hscaled_neg : (4 * Sa ^ 2) * T < 0 :=
      mul_neg_of_pos_of_neg hscale_pos hT_neg
    linarith
  simpa [T, sep_root, A, B, C] using hT_nonneg

private theorem large_vertical_nw_se_second_K_nonpos_pq_sep_at_target_vertex_num_nonpos
    (X p : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hX_lt_half : X < (1 / 2 : ℝ))
    (hp0 : 0 ≤ p)
    (_hp1 : p ≤ 1)
    (_hr_pos : 0 < (1 - p ^ 2) / (1 + p ^ 2))
    (hsupport_num_pos :
      0 < X * (1 + 4 * p + 4 * p ^ 2 - p ^ 4) -
        2 * p * (1 + p + p ^ 2 + p ^ 3))
    (_hM_num_pos : 0 < X * (1 + 4 * p - p ^ 2) - 4 * p ^ 2) :
    let A : ℝ := X - X ^ 2 - p ^ 2 * X + p ^ 2 * X ^ 2
    let B : ℝ := -X - 4 * p * X + 4 * p * X ^ 2 + 4 * p ^ 2 -
      3 * p ^ 2 * X
    let Sa : ℝ := -2 - X - 2 * p - 8 * p ^ 2 - 2 * p ^ 2 * X -
      2 * p ^ 3 - 2 * p ^ 4 - p ^ 4 * X
    let Sb : ℝ := -2 + 4 * X - 6 * p + 4 * p * X - 2 * p ^ 2 +
      4 * p ^ 2 * X + 2 * p ^ 3 + 4 * p ^ 3 * X
    let Sc : ℝ := X + 6 * p ^ 2 + 2 * p ^ 2 * X + 2 * p ^ 4 + p ^ 4 * X
    Sa * B ^ 2 - 2 * Sb * B * A + 4 * Sc * A ^ 2 ≤ 0 := by
  have hp_lt_two_thirds : p < (2 / 3 : ℝ) :=
    large_vertical_nw_se_second_K_nonpos_pq_p_lt_two_thirds_of_support
      X p hX_nonneg hX_lt_half hp0 hsupport_num_pos
  have hvertex_nonpos :
      large_vertical_nw_se_second_vertex_num X p ≤ 0 :=
    large_vertical_nw_se_second_vertex_num_nonpos_of_support
      X p hX_lt_half hp0 hp_lt_two_thirds
      (by
        simpa [large_vertical_nw_se_second_support_den,
          large_vertical_nw_se_second_support_num] using hsupport_num_pos)
  simpa [large_vertical_nw_se_second_vertex_num,
    large_vertical_nw_se_second_vertex_target_q2,
    large_vertical_nw_se_second_vertex_target_q1,
    large_vertical_nw_se_second_vertex_sep_q2,
    large_vertical_nw_se_second_vertex_sep_q1,
    large_vertical_nw_se_second_vertex_sep_q0]
    using hvertex_nonpos

private theorem large_vertical_nw_se_second_K_nonpos_pq_target_deriv_at_sep_root_nonpos
    (X p : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hX_lt_half : X < (1 / 2 : ℝ))
    (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1)
    (hr_pos : 0 < (1 - p ^ 2) / (1 + p ^ 2))
    (hsupport_num_pos :
      0 < X * (1 + 4 * p + 4 * p ^ 2 - p ^ 4) -
        2 * p * (1 + p + p ^ 2 + p ^ 3))
    (hM_num_pos : 0 < X * (1 + 4 * p - p ^ 2) - 4 * p ^ 2) :
    -X - 4 * p * X + 4 * p * X ^ 2 + 4 * p ^ 2 -
        3 * p ^ 2 * X +
      2 * (X - X ^ 2 - p ^ 2 * X + p ^ 2 * X ^ 2) *
        large_vertical_nw_se_second_K_nonpos_pq_sep_root X p ≤ 0 := by
  let A : ℝ := X - X ^ 2 - p ^ 2 * X + p ^ 2 * X ^ 2
  let B : ℝ := -X - 4 * p * X + 4 * p * X ^ 2 + 4 * p ^ 2 -
    3 * p ^ 2 * X
  let Sa : ℝ := -2 - X - 2 * p - 8 * p ^ 2 - 2 * p ^ 2 * X -
    2 * p ^ 3 - 2 * p ^ 4 - p ^ 4 * X
  let Sb : ℝ := -2 + 4 * X - 6 * p + 4 * p * X - 2 * p ^ 2 +
    4 * p ^ 2 * X + 2 * p ^ 3 + 4 * p ^ 3 * X
  let Sc : ℝ := X + 6 * p ^ 2 + 2 * p ^ 2 * X + 2 * p ^ 4 + p ^ 4 * X
  let sep_root : ℝ := large_vertical_nw_se_second_K_nonpos_pq_sep_root X p
  have hX_pos : 0 < X :=
    large_vertical_nw_se_second_K_nonpos_pq_X_pos_of_M X p hX_nonneg hM_num_pos
  have hp_lt_one : p < 1 :=
    large_vertical_nw_se_second_K_nonpos_pq_p_lt_one_of_hr_pos p hp0 hr_pos
  have hA_pos : 0 < A := by
    dsimp [A]
    exact
      large_vertical_nw_se_second_K_nonpos_pq_target_q2_pos
        X p hX_pos hX_lt_half hp0 hp_lt_one
  have hB_neg : B < 0 := by
    dsimp [B]
    exact
      large_vertical_nw_se_second_K_nonpos_pq_target_q1_neg
        X p hX_nonneg hX_lt_half hp0 hsupport_num_pos
  have hSa_neg : Sa < 0 := by
    dsimp [Sa]
    exact large_vertical_nw_se_second_K_nonpos_pq_sep_q2_neg X p hX_nonneg hp0
  have hSc_pos : 0 < Sc := by
    dsimp [Sc]
    exact large_vertical_nw_se_second_K_nonpos_pq_sep_q0_pos X p hX_pos hp0
  have hp_lt_two_thirds : p < (2 / 3 : ℝ) :=
    large_vertical_nw_se_second_K_nonpos_pq_p_lt_two_thirds_of_support
      X p hX_nonneg hX_lt_half hp0 hsupport_num_pos
  have hSb_neg : Sb < 0 := by
    dsimp [Sb]
    exact
      large_vertical_nw_se_second_K_nonpos_pq_sep_q1_neg
        X p hX_lt_half hp0 hp_lt_two_thirds
  have hsep_root_pos : 0 < sep_root := by
    dsimp [sep_root, large_vertical_nw_se_second_K_nonpos_pq_sep_root, Sa, Sb, Sc]
    exact concave_quadratic_positive_root_pos Sa Sb Sc hSa_neg hSc_pos
  have hsep_root_eq_zero :
      Sa * sep_root ^ 2 + Sb * sep_root + Sc = 0 := by
    dsimp [sep_root, large_vertical_nw_se_second_K_nonpos_pq_sep_root, Sa, Sb, Sc]
    exact concave_quadratic_positive_root_eq_zero Sa Sb Sc hSa_neg hSc_pos
  let vertex : ℝ := -B / (2 * A)
  have hvertex_nonneg : 0 ≤ vertex := by
    dsimp [vertex]
    exact div_nonneg (by linarith) (le_of_lt (mul_pos zero_lt_two hA_pos))
  have hA_ne : A ≠ 0 := ne_of_gt hA_pos
  have hvertex_eval_num_nonpos :
      Sa * B ^ 2 - 2 * Sb * B * A + 4 * Sc * A ^ 2 ≤ 0 := by
    simpa [A, B, Sa, Sb, Sc] using
      large_vertical_nw_se_second_K_nonpos_pq_sep_at_target_vertex_num_nonpos
        X p hX_nonneg hX_lt_half hp0 hp1 hr_pos hsupport_num_pos hM_num_pos
  have hvertex_eval_scaled :
      (4 * A ^ 2) * (Sa * vertex ^ 2 + Sb * vertex + Sc) =
        Sa * B ^ 2 - 2 * Sb * B * A + 4 * Sc * A ^ 2 := by
    dsimp [vertex]
    field_simp [hA_ne]
    ring
  have hvertex_eval_nonpos : Sa * vertex ^ 2 + Sb * vertex + Sc ≤ 0 := by
    let E : ℝ := Sa * vertex ^ 2 + Sb * vertex + Sc
    have hscale_pos : 0 < 4 * A ^ 2 :=
      mul_pos (by norm_num) (sq_pos_of_ne_zero hA_ne)
    have hscaled_left_nonpos : (4 * A ^ 2) * E ≤ (4 * A ^ 2) * 0 := by
      dsimp [E]
      rw [mul_zero]
      rw [← hvertex_eval_scaled] at hvertex_eval_num_nonpos
      exact hvertex_eval_num_nonpos
    have hE_nonpos : E ≤ 0 :=
      (mul_le_mul_iff_right₀ hscale_pos).mp hscaled_left_nonpos
    simpa [E] using hE_nonpos
  have hroot_le_vertex : sep_root ≤ vertex :=
    concave_quadratic_positive_root_le_of_eval_nonpos
      Sa Sb Sc sep_root vertex hSa_neg hSb_neg hsep_root_pos hsep_root_eq_zero
      hvertex_nonneg hvertex_eval_nonpos
  have hderiv_nonpos : B + 2 * A * sep_root ≤ 0 := by
    have hscale_nonneg : 0 ≤ 2 * A := le_of_lt (mul_pos zero_lt_two hA_pos)
    have hscaled := mul_le_mul_of_nonneg_left hroot_le_vertex hscale_nonneg
    have hvertex_scaled : 2 * A * vertex = -B := by
      dsimp [vertex]
      field_simp [hA_ne]
    rw [hvertex_scaled] at hscaled
    have hadd := add_le_add_left hscaled B
    simpa [add_comm, add_left_comm, add_assoc] using hadd
  simpa [A, B, sep_root] using hderiv_nonpos

private theorem large_vertical_nw_se_second_K_nonpos_pq_sep_discriminant_pos
    (X p : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hp0 : 0 ≤ p)
    (hsep_q0_pos :
      0 < X + 6 * p ^ 2 + 2 * p ^ 2 * X + 2 * p ^ 4 + p ^ 4 * X) :
    0 <
      (-2 + 4 * X - 6 * p + 4 * p * X - 2 * p ^ 2 +
          4 * p ^ 2 * X + 2 * p ^ 3 + 4 * p ^ 3 * X) ^ 2 -
        4 *
          (-2 - X - 2 * p - 8 * p ^ 2 - 2 * p ^ 2 * X -
            2 * p ^ 3 - 2 * p ^ 4 - p ^ 4 * X) *
          (X + 6 * p ^ 2 + 2 * p ^ 2 * X + 2 * p ^ 4 + p ^ 4 * X) := by
  exact concave_quadratic_discriminant_pos_of_endpoint_pos
    (-2 - X - 2 * p - 8 * p ^ 2 - 2 * p ^ 2 * X -
      2 * p ^ 3 - 2 * p ^ 4 - p ^ 4 * X)
    (-2 + 4 * X - 6 * p + 4 * p * X - 2 * p ^ 2 +
      4 * p ^ 2 * X + 2 * p ^ 3 + 4 * p ^ 3 * X)
    (X + 6 * p ^ 2 + 2 * p ^ 2 * X + 2 * p ^ 4 + p ^ 4 * X)
    (large_vertical_nw_se_second_K_nonpos_pq_sep_q2_neg X p hX_nonneg hp0)
    hsep_q0_pos

private theorem large_vertical_nw_se_second_K_nonpos_pq_target_num_nonneg_of_poly_data
    (X p q : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hX_lt_half : X < (1 / 2 : ℝ))
    (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1)
    (hr_pos : 0 < (1 - p ^ 2) / (1 + p ^ 2))
    (hq0 : 0 ≤ q)
    (_hq1 : q ≤ 1)
    (hsupport_num_pos :
      0 < X * (1 + 4 * p + 4 * p ^ 2 - p ^ 4) -
        2 * p * (1 + p + p ^ 2 + p ^ 3))
    (hsep_num_pos :
      0 <
        X + 6 * p ^ 2 + 2 * p ^ 2 * X + 2 * p ^ 4 + p ^ 4 * X +
          q *
            (-2 + 4 * X - 6 * p + 4 * p * X - 2 * p ^ 2 +
              4 * p ^ 2 * X + 2 * p ^ 3 + 4 * p ^ 3 * X) +
            q ^ 2 *
              (-2 - X - 2 * p - 8 * p ^ 2 - 2 * p ^ 2 * X -
                2 * p ^ 3 - 2 * p ^ 4 - p ^ 4 * X))
    (hdual_num_pos :
      0 < 2 * q * (2 + X) * (1 + p ^ 2) -
        2 * X * (1 + p) * (1 - q ^ 2))
    (hM_num_pos : 0 < X * (1 + 4 * p - p ^ 2) - 4 * p ^ 2) :
    0 ≤
      X ^ 2 - p ^ 2 * X ^ 2 +
        q *
          (-X - 4 * p * X + 4 * p * X ^ 2 + 4 * p ^ 2 -
            3 * p ^ 2 * X) +
          q ^ 2 * (X - X ^ 2 - p ^ 2 * X + p ^ 2 * X ^ 2) := by
  have htarget_q0_nonneg :
      0 ≤ X ^ 2 - p ^ 2 * X ^ 2 :=
    large_vertical_nw_se_second_K_nonpos_pq_target_q0_nonneg X p hp0 hp1
  have htarget_q2_nonneg :
      0 ≤ X - X ^ 2 - p ^ 2 * X + p ^ 2 * X ^ 2 :=
    large_vertical_nw_se_second_K_nonpos_pq_target_q2_nonneg
      X p hX_nonneg hX_lt_half hp0 hp1
  have hsep_q2_neg :
      (-2 - X - 2 * p - 8 * p ^ 2 - 2 * p ^ 2 * X -
        2 * p ^ 3 - 2 * p ^ 4 - p ^ 4 * X) < 0 :=
    large_vertical_nw_se_second_K_nonpos_pq_sep_q2_neg X p hX_nonneg hp0
  have hX_pos : 0 < X :=
    large_vertical_nw_se_second_K_nonpos_pq_X_pos_of_M X p hX_nonneg hM_num_pos
  have hq_pos : 0 < q :=
    large_vertical_nw_se_second_K_nonpos_pq_q_pos_of_dual
      X p q hX_pos hp0 hq0 hdual_num_pos
  have hp_lt_one : p < 1 :=
    large_vertical_nw_se_second_K_nonpos_pq_p_lt_one_of_hr_pos p hp0 hr_pos
  have htarget_q2_pos :
      0 < X - X ^ 2 - p ^ 2 * X + p ^ 2 * X ^ 2 :=
    large_vertical_nw_se_second_K_nonpos_pq_target_q2_pos
      X p hX_pos hX_lt_half hp0 hp_lt_one
  have htarget_q0_pos :
      0 < X ^ 2 - p ^ 2 * X ^ 2 :=
    large_vertical_nw_se_second_K_nonpos_pq_target_q0_pos
      X p hX_pos hp0 hp_lt_one
  have hsep_q0_pos :
      0 < X + 6 * p ^ 2 + 2 * p ^ 2 * X + 2 * p ^ 4 + p ^ 4 * X :=
    large_vertical_nw_se_second_K_nonpos_pq_sep_q0_pos X p hX_pos hp0
  have hp_lt_two_thirds : p < (2 / 3 : ℝ) :=
    large_vertical_nw_se_second_K_nonpos_pq_p_lt_two_thirds_of_support
      X p hX_nonneg hX_lt_half hp0 hsupport_num_pos
  have htarget_q1_neg :
      -X - 4 * p * X + 4 * p * X ^ 2 + 4 * p ^ 2 -
          3 * p ^ 2 * X < 0 :=
    large_vertical_nw_se_second_K_nonpos_pq_target_q1_neg
      X p hX_nonneg hX_lt_half hp0 hsupport_num_pos
  have hsep_q1_neg :
      -2 + 4 * X - 6 * p + 4 * p * X - 2 * p ^ 2 +
          4 * p ^ 2 * X + 2 * p ^ 3 + 4 * p ^ 3 * X < 0 :=
    large_vertical_nw_se_second_K_nonpos_pq_sep_q1_neg
      X p hX_lt_half hp0 hp_lt_two_thirds
  have hsep_deriv_neg :
      -2 + 4 * X - 6 * p + 4 * p * X - 2 * p ^ 2 +
          4 * p ^ 2 * X + 2 * p ^ 3 + 4 * p ^ 3 * X +
        2 * q *
          (-2 - X - 2 * p - 8 * p ^ 2 - 2 * p ^ 2 * X -
            2 * p ^ 3 - 2 * p ^ 4 - p ^ 4 * X) < 0 :=
    large_vertical_nw_se_second_K_nonpos_pq_sep_deriv_neg
      X p q hX_nonneg hX_lt_half hp0 hp_lt_two_thirds hq0
  have hsep_linear_bound :
      q *
          (2 - 4 * X + 6 * p - 4 * p * X + 2 * p ^ 2 -
            4 * p ^ 2 * X - 2 * p ^ 3 - 4 * p ^ 3 * X) <
        X + 6 * p ^ 2 + 2 * p ^ 2 * X + 2 * p ^ 4 + p ^ 4 * X :=
    large_vertical_nw_se_second_K_nonpos_pq_sep_linear_bound
      X p q hX_nonneg hp0 hsep_num_pos
  have hsep_discriminant_pos :
      0 <
        (-2 + 4 * X - 6 * p + 4 * p * X - 2 * p ^ 2 +
            4 * p ^ 2 * X + 2 * p ^ 3 + 4 * p ^ 3 * X) ^ 2 -
          4 *
            (-2 - X - 2 * p - 8 * p ^ 2 - 2 * p ^ 2 * X -
              2 * p ^ 3 - 2 * p ^ 4 - p ^ 4 * X) *
            (X + 6 * p ^ 2 + 2 * p ^ 2 * X + 2 * p ^ 4 + p ^ 4 * X) :=
    large_vertical_nw_se_second_K_nonpos_pq_sep_discriminant_pos
      X p hX_nonneg hp0 hsep_q0_pos
  let sep_root : ℝ := large_vertical_nw_se_second_K_nonpos_pq_sep_root X p
  have hsep_root_pos : 0 < sep_root := by
    dsimp [sep_root, large_vertical_nw_se_second_K_nonpos_pq_sep_root]
    exact concave_quadratic_positive_root_pos
      (-2 - X - 2 * p - 8 * p ^ 2 - 2 * p ^ 2 * X -
        2 * p ^ 3 - 2 * p ^ 4 - p ^ 4 * X)
      (-2 + 4 * X - 6 * p + 4 * p * X - 2 * p ^ 2 +
        4 * p ^ 2 * X + 2 * p ^ 3 + 4 * p ^ 3 * X)
      (X + 6 * p ^ 2 + 2 * p ^ 2 * X + 2 * p ^ 4 + p ^ 4 * X)
      hsep_q2_neg
      hsep_q0_pos
  have hsep_root_eq_zero :
      (-2 - X - 2 * p - 8 * p ^ 2 - 2 * p ^ 2 * X -
          2 * p ^ 3 - 2 * p ^ 4 - p ^ 4 * X) * sep_root ^ 2 +
        (-2 + 4 * X - 6 * p + 4 * p * X - 2 * p ^ 2 +
          4 * p ^ 2 * X + 2 * p ^ 3 + 4 * p ^ 3 * X) * sep_root +
        (X + 6 * p ^ 2 + 2 * p ^ 2 * X + 2 * p ^ 4 + p ^ 4 * X) = 0 := by
    dsimp [sep_root, large_vertical_nw_se_second_K_nonpos_pq_sep_root]
    exact concave_quadratic_positive_root_eq_zero
      (-2 - X - 2 * p - 8 * p ^ 2 - 2 * p ^ 2 * X -
        2 * p ^ 3 - 2 * p ^ 4 - p ^ 4 * X)
      (-2 + 4 * X - 6 * p + 4 * p * X - 2 * p ^ 2 +
        4 * p ^ 2 * X + 2 * p ^ 3 + 4 * p ^ 3 * X)
      (X + 6 * p ^ 2 + 2 * p ^ 2 * X + 2 * p ^ 4 + p ^ 4 * X)
      hsep_q2_neg
      hsep_q0_pos
  have hsep_at_q_pos :
      (-2 - X - 2 * p - 8 * p ^ 2 - 2 * p ^ 2 * X -
          2 * p ^ 3 - 2 * p ^ 4 - p ^ 4 * X) * q ^ 2 +
        (-2 + 4 * X - 6 * p + 4 * p * X - 2 * p ^ 2 +
          4 * p ^ 2 * X + 2 * p ^ 3 + 4 * p ^ 3 * X) * q +
        (X + 6 * p ^ 2 + 2 * p ^ 2 * X + 2 * p ^ 4 + p ^ 4 * X) > 0 := by
    nlinarith
  have hq_lt_sep_root : q < sep_root :=
    concave_quadratic_q_lt_positive_root_of_pos
      (-2 - X - 2 * p - 8 * p ^ 2 - 2 * p ^ 2 * X -
        2 * p ^ 3 - 2 * p ^ 4 - p ^ 4 * X)
      (-2 + 4 * X - 6 * p + 4 * p * X - 2 * p ^ 2 +
        4 * p ^ 2 * X + 2 * p ^ 3 + 4 * p ^ 3 * X)
      (X + 6 * p ^ 2 + 2 * p ^ 2 * X + 2 * p ^ 4 + p ^ 4 * X)
      q sep_root
      hsep_q2_neg
      hsep_q1_neg
      hsep_root_pos
      hsep_root_eq_zero
      hsep_at_q_pos
  have htarget_at_sep_root_nonneg :
      0 ≤
        (X - X ^ 2 - p ^ 2 * X + p ^ 2 * X ^ 2) * sep_root ^ 2 +
          (-X - 4 * p * X + 4 * p * X ^ 2 + 4 * p ^ 2 -
              3 * p ^ 2 * X) * sep_root +
          (X ^ 2 - p ^ 2 * X ^ 2) := by
    simpa [sep_root] using
      large_vertical_nw_se_second_K_nonpos_pq_target_at_sep_root_nonneg
        X p hX_nonneg hX_lt_half hp0 hp1 hr_pos hsupport_num_pos hM_num_pos
  have htarget_deriv_at_sep_root_nonpos :
      -X - 4 * p * X + 4 * p * X ^ 2 + 4 * p ^ 2 -
          3 * p ^ 2 * X +
        2 * (X - X ^ 2 - p ^ 2 * X + p ^ 2 * X ^ 2) * sep_root ≤ 0 := by
    simpa [sep_root] using
      large_vertical_nw_se_second_K_nonpos_pq_target_deriv_at_sep_root_nonpos
        X p hX_nonneg hX_lt_half hp0 hp1 hr_pos hsupport_num_pos hM_num_pos
  have htarget_core_nonneg :
      0 ≤
        (X - X ^ 2 - p ^ 2 * X + p ^ 2 * X ^ 2) * q ^ 2 +
          (-X - 4 * p * X + 4 * p * X ^ 2 + 4 * p ^ 2 -
              3 * p ^ 2 * X) * q +
          (X ^ 2 - p ^ 2 * X ^ 2) :=
    convex_quadratic_nonneg_of_le_root_deriv_nonpos
      (X - X ^ 2 - p ^ 2 * X + p ^ 2 * X ^ 2)
      (-X - 4 * p * X + 4 * p * X ^ 2 + 4 * p ^ 2 -
        3 * p ^ 2 * X)
      (X ^ 2 - p ^ 2 * X ^ 2)
      q sep_root
      htarget_q2_pos
      (le_of_lt hq_lt_sep_root)
      htarget_deriv_at_sep_root_nonpos
      htarget_at_sep_root_nonneg
  simpa [add_comm, add_left_comm, add_assoc, mul_comm, mul_left_comm, mul_assoc]
    using htarget_core_nonneg

private theorem large_vertical_nw_se_second_K_nonpos_pq_target_num_nonneg_of_dual
    (X p q : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hX_lt_half : X < (1 / 2 : ℝ))
    (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1)
    (hr_pos : 0 < (1 - p ^ 2) / (1 + p ^ 2))
    (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1)
    (hsupport_vertical :
      (1 + 2 * p / (1 + p ^ 2) + (1 - p ^ 2) / (1 + p ^ 2)) *
          ((1 : ℝ) - (2 * p / (1 + p ^ 2)) * X) <
        ((1 - p ^ 2) / (1 + p ^ 2)) * (2 + X))
    (hsep_vertical :
      (1 + 2 * p / (1 + p ^ 2) + (1 - p ^ 2) / (1 + p ^ 2)) *
          ((1 / 2 : ℝ) +
            (2 * q / (1 + q ^ 2)) *
              (((1 - p ^ 2) / (1 + p ^ 2) + 2 * p / (1 + p ^ 2)) / 2 - X)) <
        ((1 - q ^ 2) / (1 + q ^ 2)) *
          (2 + X -
            (1 + 2 * p / (1 + p ^ 2) + (1 - p ^ 2) / (1 + p ^ 2)) *
              (((1 - p ^ 2) / (1 + p ^ 2) - 2 * p / (1 + p ^ 2)) / 2)))
    (hdual_vertical :
      (1 + 2 * p / (1 + p ^ 2) + (1 - p ^ 2) / (1 + p ^ 2)) *
          (X * ((1 - q ^ 2) / (1 + q ^ 2))) <
        (2 + X) * (2 * q / (1 + q ^ 2)))
    (hM_pos :
      0 < (1 - p ^ 2) / (1 + p ^ 2) +
        X * (2 * p / (1 + p ^ 2) + ((1 - p ^ 2) / (1 + p ^ 2)) / 2) - 1) :
    0 ≤
      X ^ 2 - p ^ 2 * X ^ 2 +
        q *
          (-X - 4 * p * X + 4 * p * X ^ 2 + 4 * p ^ 2 -
            3 * p ^ 2 * X) +
          q ^ 2 * (X - X ^ 2 - p ^ 2 * X + p ^ 2 * X ^ 2) := by
  have hpden_pos : 0 < 1 + p ^ 2 := by nlinarith [sq_nonneg p]
  have hsupport_diff_pos :
      0 <
        ((1 - p ^ 2) / (1 + p ^ 2)) * (2 + X) -
          (1 + 2 * p / (1 + p ^ 2) + (1 - p ^ 2) / (1 + p ^ 2)) *
            ((1 : ℝ) - (2 * p / (1 + p ^ 2)) * X) := by
    linarith [hsupport_vertical]
  have hsupport_id :
      ((1 - p ^ 2) / (1 + p ^ 2)) * (2 + X) -
          (1 + 2 * p / (1 + p ^ 2) + (1 - p ^ 2) / (1 + p ^ 2)) *
            ((1 : ℝ) - (2 * p / (1 + p ^ 2)) * X) =
        (X * (1 + 4 * p + 4 * p ^ 2 - p ^ 4) -
          2 * p * (1 + p + p ^ 2 + p ^ 3)) / (1 + p ^ 2) ^ 2 := by
    field_simp [ne_of_gt hpden_pos]
    ring
  have hsupport_num_pos :
      0 < X * (1 + 4 * p + 4 * p ^ 2 - p ^ 4) -
        2 * p * (1 + p + p ^ 2 + p ^ 3) := by
    have hden_sq_pos : 0 < (1 + p ^ 2) ^ 2 := sq_pos_of_pos hpden_pos
    have hmul_pos := mul_pos hsupport_diff_pos hden_sq_pos
    rw [hsupport_id] at hmul_pos
    field_simp [ne_of_gt hden_sq_pos] at hmul_pos
    simpa [mul_comm, mul_left_comm, mul_assoc] using hmul_pos
  have hM_id :
      (1 - p ^ 2) / (1 + p ^ 2) +
          X * (2 * p / (1 + p ^ 2) + ((1 - p ^ 2) / (1 + p ^ 2)) / 2) - 1 =
        (X * (1 + 4 * p - p ^ 2) - 4 * p ^ 2) / (2 * (1 + p ^ 2)) := by
    field_simp [ne_of_gt hpden_pos]
    ring
  have hM_num_pos : 0 < X * (1 + 4 * p - p ^ 2) - 4 * p ^ 2 := by
    have hden_pos : 0 < 2 * (1 + p ^ 2) := by nlinarith
    have hmul_pos := mul_pos hM_pos hden_pos
    rw [hM_id] at hmul_pos
    field_simp [ne_of_gt hden_pos] at hmul_pos
    exact hmul_pos
  have hqden_pos : 0 < 1 + q ^ 2 := by nlinarith [sq_nonneg q]
  have hdual_diff_pos :
      0 <
        (2 + X) * (2 * q / (1 + q ^ 2)) -
          (1 + 2 * p / (1 + p ^ 2) + (1 - p ^ 2) / (1 + p ^ 2)) *
            (X * ((1 - q ^ 2) / (1 + q ^ 2))) := by
    linarith [hdual_vertical]
  have hdual_id :
      (2 + X) * (2 * q / (1 + q ^ 2)) -
          (1 + 2 * p / (1 + p ^ 2) + (1 - p ^ 2) / (1 + p ^ 2)) *
            (X * ((1 - q ^ 2) / (1 + q ^ 2))) =
        (2 * q * (2 + X) * (1 + p ^ 2) -
          2 * X * (1 + p) * (1 - q ^ 2)) /
          ((1 + p ^ 2) * (1 + q ^ 2)) := by
    field_simp [ne_of_gt hpden_pos, ne_of_gt hqden_pos]
    ring
  have hdual_num_pos :
      0 < 2 * q * (2 + X) * (1 + p ^ 2) -
        2 * X * (1 + p) * (1 - q ^ 2) := by
    have hden_pos : 0 < (1 + p ^ 2) * (1 + q ^ 2) :=
      mul_pos hpden_pos hqden_pos
    have hmul_pos := mul_pos hdual_diff_pos hden_pos
    rw [hdual_id] at hmul_pos
    field_simp [ne_of_gt hden_pos] at hmul_pos
    have hdual_num_expand :
        2 * (q * (2 + X) * (1 + p ^ 2) - X * (1 + p) * (1 - q ^ 2)) =
          2 * q * (2 + X) * (1 + p ^ 2) -
            2 * X * (1 + p) * (1 - q ^ 2) := by
      ring
    rw [hdual_num_expand] at hmul_pos
    exact hmul_pos
  have hsep_diff_pos :
      0 <
        ((1 - q ^ 2) / (1 + q ^ 2)) *
            (2 + X -
              (1 + 2 * p / (1 + p ^ 2) + (1 - p ^ 2) / (1 + p ^ 2)) *
                (((1 - p ^ 2) / (1 + p ^ 2) - 2 * p / (1 + p ^ 2)) / 2)) -
          (1 + 2 * p / (1 + p ^ 2) + (1 - p ^ 2) / (1 + p ^ 2)) *
            ((1 / 2 : ℝ) +
              (2 * q / (1 + q ^ 2)) *
                (((1 - p ^ 2) / (1 + p ^ 2) + 2 * p / (1 + p ^ 2)) / 2 - X)) := by
    linarith [hsep_vertical]
  have hsep_id :
      ((1 - q ^ 2) / (1 + q ^ 2)) *
            (2 + X -
              (1 + 2 * p / (1 + p ^ 2) + (1 - p ^ 2) / (1 + p ^ 2)) *
                (((1 - p ^ 2) / (1 + p ^ 2) - 2 * p / (1 + p ^ 2)) / 2)) -
          (1 + 2 * p / (1 + p ^ 2) + (1 - p ^ 2) / (1 + p ^ 2)) *
            ((1 / 2 : ℝ) +
              (2 * q / (1 + q ^ 2)) *
                (((1 - p ^ 2) / (1 + p ^ 2) + 2 * p / (1 + p ^ 2)) / 2 - X)) =
        (X + 6 * p ^ 2 + 2 * p ^ 2 * X + 2 * p ^ 4 + p ^ 4 * X +
            q *
              (-2 + 4 * X - 6 * p + 4 * p * X - 2 * p ^ 2 +
                4 * p ^ 2 * X + 2 * p ^ 3 + 4 * p ^ 3 * X) +
              q ^ 2 *
                (-2 - X - 2 * p - 8 * p ^ 2 - 2 * p ^ 2 * X -
                  2 * p ^ 3 - 2 * p ^ 4 - p ^ 4 * X)) /
          ((1 + p ^ 2) ^ 2 * (1 + q ^ 2)) := by
    field_simp [ne_of_gt hpden_pos, ne_of_gt hqden_pos]
    ring
  have hsep_num_pos :
      0 <
        X + 6 * p ^ 2 + 2 * p ^ 2 * X + 2 * p ^ 4 + p ^ 4 * X +
          q *
            (-2 + 4 * X - 6 * p + 4 * p * X - 2 * p ^ 2 +
              4 * p ^ 2 * X + 2 * p ^ 3 + 4 * p ^ 3 * X) +
            q ^ 2 *
              (-2 - X - 2 * p - 8 * p ^ 2 - 2 * p ^ 2 * X -
                2 * p ^ 3 - 2 * p ^ 4 - p ^ 4 * X) := by
    have hden_pos : 0 < (1 + p ^ 2) ^ 2 * (1 + q ^ 2) :=
      mul_pos (sq_pos_of_pos hpden_pos) hqden_pos
    have hmul_pos := mul_pos hsep_diff_pos hden_pos
    rw [hsep_id] at hmul_pos
    field_simp [ne_of_gt hden_pos] at hmul_pos
    simpa [mul_comm, mul_left_comm, mul_assoc] using hmul_pos
  exact
    large_vertical_nw_se_second_K_nonpos_pq_target_num_nonneg_of_poly_data
      X p q hX_nonneg hX_lt_half hp0 hp1 hr_pos hq0 hq1 hsupport_num_pos
      hsep_num_pos hdual_num_pos hM_num_pos

private theorem large_vertical_nw_se_second_K_nonpos_pq_target_nonneg_of_dual
    (X p q : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hX_lt_half : X < (1 / 2 : ℝ))
    (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1)
    (hr_pos : 0 < (1 - p ^ 2) / (1 + p ^ 2))
    (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1)
    (hsupport_vertical :
      (1 + 2 * p / (1 + p ^ 2) + (1 - p ^ 2) / (1 + p ^ 2)) *
          ((1 : ℝ) - (2 * p / (1 + p ^ 2)) * X) <
        ((1 - p ^ 2) / (1 + p ^ 2)) * (2 + X))
    (hsep_vertical :
      (1 + 2 * p / (1 + p ^ 2) + (1 - p ^ 2) / (1 + p ^ 2)) *
          ((1 / 2 : ℝ) +
            (2 * q / (1 + q ^ 2)) *
              (((1 - p ^ 2) / (1 + p ^ 2) + 2 * p / (1 + p ^ 2)) / 2 - X)) <
        ((1 - q ^ 2) / (1 + q ^ 2)) *
          (2 + X -
            (1 + 2 * p / (1 + p ^ 2) + (1 - p ^ 2) / (1 + p ^ 2)) *
              (((1 - p ^ 2) / (1 + p ^ 2) - 2 * p / (1 + p ^ 2)) / 2)))
    (hdual_vertical :
      (1 + 2 * p / (1 + p ^ 2) + (1 - p ^ 2) / (1 + p ^ 2)) *
          (X * ((1 - q ^ 2) / (1 + q ^ 2))) <
        (2 + X) * (2 * q / (1 + q ^ 2)))
    (hM_pos :
      0 < (1 - p ^ 2) / (1 + p ^ 2) +
        X * (2 * p / (1 + p ^ 2) + ((1 - p ^ 2) / (1 + p ^ 2)) / 2) - 1) :
    (2 * q / (1 + q ^ 2)) * ((1 : ℝ) - X) *
        ((1 - p ^ 2) / (1 + p ^ 2) +
          X * (2 * p / (1 + p ^ 2) + ((1 - p ^ 2) / (1 + p ^ 2)) / 2) - 1) ≤
      ((1 - p ^ 2) / (1 + p ^ 2)) * X *
        (((1 : ℝ) - ((1 - q ^ 2) / (1 + q ^ 2))) / 2 +
          X * (((1 - q ^ 2) / (1 + q ^ 2)) -
            (2 * q / (1 + q ^ 2)) / 2)) := by
  let Tnum : ℝ :=
    X ^ 2 - p ^ 2 * X ^ 2 +
      q *
        (-X - 4 * p * X + 4 * p * X ^ 2 + 4 * p ^ 2 -
          3 * p ^ 2 * X) +
        q ^ 2 * (X - X ^ 2 - p ^ 2 * X + p ^ 2 * X ^ 2)
  have hTnum_nonneg : 0 ≤ Tnum := by
    simpa [Tnum] using
      large_vertical_nw_se_second_K_nonpos_pq_target_num_nonneg_of_dual
        X p q hX_nonneg hX_lt_half hp0 hp1 hr_pos hq0 hq1
        hsupport_vertical hsep_vertical hdual_vertical hM_pos
  have hpden_pos : 0 < 1 + p ^ 2 := by nlinarith [sq_nonneg p]
  have hqden_pos : 0 < 1 + q ^ 2 := by nlinarith [sq_nonneg q]
  have hden_pos : 0 < (1 + p ^ 2) * (1 + q ^ 2) :=
    mul_pos hpden_pos hqden_pos
  have htarget_diff :
      ((1 - p ^ 2) / (1 + p ^ 2)) * X *
          (((1 : ℝ) - ((1 - q ^ 2) / (1 + q ^ 2))) / 2 +
            X * (((1 - q ^ 2) / (1 + q ^ 2)) -
              (2 * q / (1 + q ^ 2)) / 2)) -
        (2 * q / (1 + q ^ 2)) * ((1 : ℝ) - X) *
          ((1 - p ^ 2) / (1 + p ^ 2) +
            X * (2 * p / (1 + p ^ 2) + ((1 - p ^ 2) / (1 + p ^ 2)) / 2) - 1) =
        Tnum / ((1 + p ^ 2) * (1 + q ^ 2)) := by
    dsimp [Tnum]
    field_simp [ne_of_gt hpden_pos, ne_of_gt hqden_pos]
    ring
  have hdiff_nonneg :
      0 ≤
        ((1 - p ^ 2) / (1 + p ^ 2)) * X *
            (((1 : ℝ) - ((1 - q ^ 2) / (1 + q ^ 2))) / 2 +
              X * (((1 - q ^ 2) / (1 + q ^ 2)) -
                (2 * q / (1 + q ^ 2)) / 2)) -
          (2 * q / (1 + q ^ 2)) * ((1 : ℝ) - X) *
            ((1 - p ^ 2) / (1 + p ^ 2) +
              X * (2 * p / (1 + p ^ 2) + ((1 - p ^ 2) / (1 + p ^ 2)) / 2) - 1) := by
    rw [htarget_diff]
    exact div_nonneg hTnum_nonneg (le_of_lt hden_pos)
  exact sub_nonneg.mp hdiff_nonneg

private theorem large_vertical_nw_se_second_K_nonpos_q_target_nonneg_of_dual
    (X r s q : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hX_lt_half : X < (1 / 2 : ℝ))
    (hr0 : 0 ≤ r)
    (hr_pos : 0 < r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1)
    (hsupport_vertical :
      (1 + s + r) * ((1 : ℝ) - s * X) < r * (2 + X))
    (hsep_vertical :
      (1 + s + r) *
          ((1 / 2 : ℝ) +
            (2 * q / (1 + q ^ 2)) * ((r + s) / 2 - X)) <
        ((1 - q ^ 2) / (1 + q ^ 2)) *
          (2 + X - (1 + s + r) * ((r - s) / 2)))
    (hdual_vertical :
      (1 + s + r) * (X * ((1 - q ^ 2) / (1 + q ^ 2))) <
        (2 + X) * (2 * q / (1 + q ^ 2)))
    (hM_pos : 0 < r + X * (s + r / 2) - 1) :
    (2 * q / (1 + q ^ 2)) * ((1 : ℝ) - X) *
        (r + X * (s + r / 2) - 1) ≤
      r * X *
        (((1 : ℝ) - ((1 - q ^ 2) / (1 + q ^ 2))) / 2 +
          X * (((1 - q ^ 2) / (1 + q ^ 2)) -
            (2 * q / (1 + q ^ 2)) / 2)) := by
  rcases large_vertical_nw_se_second_quadrant_unit_param r s hr0 hs0 hunit with
    ⟨p, hp0, hp1, hs_formula, hr_formula⟩
  have hpq_target :
      (2 * q / (1 + q ^ 2)) * ((1 : ℝ) - X) *
          ((1 - p ^ 2) / (1 + p ^ 2) +
            X * (2 * p / (1 + p ^ 2) + ((1 - p ^ 2) / (1 + p ^ 2)) / 2) - 1) ≤
        ((1 - p ^ 2) / (1 + p ^ 2)) * X *
          (((1 : ℝ) - ((1 - q ^ 2) / (1 + q ^ 2))) / 2 +
            X * (((1 - q ^ 2) / (1 + q ^ 2)) -
              (2 * q / (1 + q ^ 2)) / 2)) :=
    large_vertical_nw_se_second_K_nonpos_pq_target_nonneg_of_dual
      X p q hX_nonneg hX_lt_half hp0 hp1 (by simpa [← hr_formula] using hr_pos)
      hq0 hq1
      (by simpa [← hr_formula, ← hs_formula] using hsupport_vertical)
      (by simpa [← hr_formula, ← hs_formula] using hsep_vertical)
      (by simpa [← hr_formula, ← hs_formula] using hdual_vertical)
      (by simpa [← hr_formula, ← hs_formula] using hM_pos)
  simpa [← hr_formula, ← hs_formula] using hpq_target

private theorem large_vertical_nw_se_second_K_nonpos_ab_target_nonneg_of_dual
    (X r s a b : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hX_lt_half : X < (1 / 2 : ℝ))
    (hr0 : 0 ≤ r)
    (hr_pos : 0 < r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hb0 : 0 ≤ b)
    (hab_unit : a ^ 2 + b ^ 2 = 1)
    (hsupport_vertical :
      (1 + s + r) * ((1 : ℝ) - s * X) < r * (2 + X))
    (hsep_vertical :
      (1 + s + r) * ((1 / 2 : ℝ) + b * ((r + s) / 2 - X)) <
        a * (2 + X - (1 + s + r) * ((r - s) / 2)))
    (hdual_vertical :
      (1 + s + r) * (X * a) < (2 + X) * b)
    (hM_pos : 0 < r + X * (s + r / 2) - 1) :
    b * ((1 : ℝ) - X) * (r + X * (s + r / 2) - 1) ≤
      r * X *
        (((1 : ℝ) - a) / 2 + X * (a - b / 2)) := by
  have ha_pos : 0 < a :=
    large_vertical_nw_se_second_K_nonpos_ab_a_pos_of_sep
      X r s a b hX_nonneg hX_lt_half hr0 hr_pos hs0 hunit hb0 hsep_vertical
  rcases large_vertical_nw_se_second_quadrant_unit_param a b
      (le_of_lt ha_pos) hb0 hab_unit with
    ⟨q, hq0, hq1, hb_formula, ha_formula⟩
  have hq_target :
      (2 * q / (1 + q ^ 2)) * ((1 : ℝ) - X) *
          (r + X * (s + r / 2) - 1) ≤
        r * X *
          (((1 : ℝ) - ((1 - q ^ 2) / (1 + q ^ 2))) / 2 +
            X * (((1 - q ^ 2) / (1 + q ^ 2)) -
              (2 * q / (1 + q ^ 2)) / 2)) :=
    large_vertical_nw_se_second_K_nonpos_q_target_nonneg_of_dual
      X r s q hX_nonneg hX_lt_half hr0 hr_pos hs0 hunit hq0 hq1
      hsupport_vertical
      (by simpa [ha_formula, hb_formula] using hsep_vertical)
      (by simpa [ha_formula, hb_formula] using hdual_vertical)
      hM_pos
  simpa [ha_formula, hb_formula] using hq_target

private theorem large_vertical_nw_se_second_K_nonpos_angle_target_nonneg_of_dual
    (X r s c u : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hX_lt_half : X < (1 / 2 : ℝ))
    (hr0 : 0 ≤ r)
    (hr_pos : 0 < r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hc0 : 0 ≤ c)
    (hu0 : 0 ≤ u)
    (_hc_le_one : c ≤ 1)
    (hcu_unit : c ^ 2 + u ^ 2 = 1)
    (hsupport_vertical :
      (1 + s + r) * ((1 : ℝ) - s * X) < r * (2 + X))
    (hsep_vertical :
      (1 + s + r) * ((1 / 2 : ℝ) + (s * c + r * u) * ((r + s) / 2 - X)) <
        (r * c - s * u) * (2 + X - (1 + s + r) * ((r - s) / 2)))
    (hdual_vertical :
      (1 + s + r) * (X * (r * c - s * u)) < (2 + X) * (s * c + r * u))
    (hM_pos : 0 < r + X * (s + r / 2) - 1) :
    (let M : ℝ := r + X * (s + r / 2) - 1
     let T0 : ℝ := r * X / 2
     let Tc : ℝ := r * X * (r * (X - (1 / 2 : ℝ)) - X * s / 2) -
       s * ((1 : ℝ) - X) * M
     let Tu : ℝ := r * X * (s * ((1 / 2 : ℝ) - X) - X * r / 2) -
       r * ((1 : ℝ) - X) * M
     0 ≤ T0 + Tc * c + Tu * u) := by
  let a : ℝ := r * c - s * u
  let b : ℝ := s * c + r * u
  have hb0 : 0 ≤ b := by
    dsimp [b]
    nlinarith [mul_nonneg hs0 hc0, mul_nonneg hr0 hu0]
  have hab_unit : a ^ 2 + b ^ 2 = 1 := by
    dsimp [a, b]
    nlinarith
  have hbound :
      b * ((1 : ℝ) - X) * (r + X * (s + r / 2) - 1) ≤
        r * X *
          (((1 : ℝ) - a) / 2 + X * (a - b / 2)) :=
    large_vertical_nw_se_second_K_nonpos_ab_target_nonneg_of_dual
      X r s a b hX_nonneg hX_lt_half hr0 hr_pos hs0 hunit hb0 hab_unit
      hsupport_vertical
      (by simpa [a, b] using hsep_vertical)
      (by simpa [a, b] using hdual_vertical)
      hM_pos
  have htarget_id :
      (let M : ℝ := r + X * (s + r / 2) - 1
       let T0 : ℝ := r * X / 2
       let Tc : ℝ := r * X * (r * (X - (1 / 2 : ℝ)) - X * s / 2) -
         s * ((1 : ℝ) - X) * M
       let Tu : ℝ := r * X * (s * ((1 / 2 : ℝ) - X) - X * r / 2) -
         r * ((1 : ℝ) - X) * M
       T0 + Tc * c + Tu * u) =
        r * X *
            (((1 : ℝ) - a) / 2 + X * (a - b / 2)) -
          b * ((1 : ℝ) - X) * (r + X * (s + r / 2) - 1) := by
    dsimp [a, b]
    ring
  calc
    0 ≤ r * X *
          (((1 : ℝ) - a) / 2 + X * (a - b / 2)) -
        b * ((1 : ℝ) - X) * (r + X * (s + r / 2) - 1) :=
      sub_nonneg.mpr hbound
    _ = (let M : ℝ := r + X * (s + r / 2) - 1
         let T0 : ℝ := r * X / 2
         let Tc : ℝ := r * X * (r * (X - (1 / 2 : ℝ)) - X * s / 2) -
           s * ((1 : ℝ) - X) * M
         let Tu : ℝ := r * X * (s * ((1 / 2 : ℝ) - X) - X * r / 2) -
           r * ((1 : ℝ) - X) * M
         T0 + Tc * c + Tu * u) := htarget_id.symm

private theorem large_vertical_nw_se_second_dual_right_boundary_margin_K_nonpos_angle_core
    (X r s c u : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hX_lt_half : X < (1 / 2 : ℝ))
    (hr0 : 0 ≤ r)
    (hr_pos : 0 < r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hc0 : 0 ≤ c)
    (hu0 : 0 ≤ u)
    (hc_le_one : c ≤ 1)
    (hcu_unit : c ^ 2 + u ^ 2 = 1)
    (hsupport_vertical :
      (1 + s + r) * ((1 : ℝ) - s * X) < r * (2 + X))
    (hsep_vertical :
      (1 + s + r) * ((1 / 2 : ℝ) + (s * c + r * u) * ((r + s) / 2 - X)) <
        (r * c - s * u) * (2 + X - (1 + s + r) * ((r - s) / 2)))
    (hdual_vertical :
      (1 + s + r) * (X * (r * c - s * u)) < (2 + X) * (s * c + r * u))
    (hM_pos : 0 < r + X * (s + r / 2) - 1) :
    (s * c + r * u) * ((1 : ℝ) - X) * (r + X * (s + r / 2) - 1) ≤
      r * X *
        (((1 : ℝ) - (r * c - s * u)) / 2 +
          X * ((r * c - s * u) - (s * c + r * u) / 2)) := by
  let D : ℝ := 1 + s + r
  let P : ℝ := (r + s) / 2 - X
  let H : ℝ := 2 + X - D * ((r - s) / 2)
  let M : ℝ := r + X * (s + r / 2) - 1
  let B0 : ℝ := -D / 2
  let Bc : ℝ := r * H - D * s * P
  let Bu : ℝ := -s * H - D * r * P
  let T0 : ℝ := r * X / 2
  let Tc : ℝ := r * X * (r * (X - (1 / 2 : ℝ)) - X * s / 2) -
    s * ((1 : ℝ) - X) * M
  let Tu : ℝ := r * X * (s * ((1 / 2 : ℝ) - X) - X * r / 2) -
    r * ((1 : ℝ) - X) * M
  let W : ℝ := -Bu
  let V : ℝ := -Tu
  let Sconst : ℝ := W * T0 - V * B0
  let Scoeff : ℝ := W * Tc - V * Bc
  have hsep_affine : 0 < B0 + Bc * c + Bu * u := by
    have hid :
        B0 + Bc * c + Bu * u =
          (r * c - s * u) * H -
            D * ((1 / 2 : ℝ) + (s * c + r * u) * P) := by
      dsimp [B0, Bc, Bu, H, P, D]
      ring
    rw [hid]
    dsimp [H, P, D]
    nlinarith [hsep_vertical]
  have htarget_affine :
      r * X *
            (((1 : ℝ) - (r * c - s * u)) / 2 +
              X * ((r * c - s * u) - (s * c + r * u) / 2)) -
          (s * c + r * u) * ((1 : ℝ) - X) * M =
        T0 + Tc * c + Tu * u := by
    dsimp [T0, Tc, Tu, M]
    ring
  have hW_pos : 0 < W := by
    have hsum_ge : 1 ≤ s + r :=
      large_vertical_nw_se_second_unit_sum_ge_one r s hr0 hs0 hunit
    have hP_pos : 0 < P := by
      dsimp [P]
      linarith
    have hD_pos : 0 < D := by
      dsimp [D]
      linarith
    have hr_le_one : r ≤ 1 := by
      nlinarith [hunit, sq_nonneg s, sq_nonneg (r - 1)]
    have hr_sq_le_one : r ^ 2 ≤ 1 := by
      nlinarith [hr0, hr_le_one]
    have hD_rs_le_two : D * (r - s) ≤ 2 := by
      dsimp [D]
      nlinarith [hunit, hr_le_one, hr_sq_le_one, hs0]
    have hD_half_rs_le_one : D * ((r - s) / 2) ≤ 1 := by
      have hhalf_id : D * ((r - s) / 2) = (D * (r - s)) / 2 := by ring
      rw [hhalf_id]
      linarith
    have hH_nonneg : 0 ≤ H := by
      dsimp [H]
      linarith
    have hsH_nonneg : 0 ≤ s * H := mul_nonneg hs0 hH_nonneg
    have hDr_pos : 0 < D * r := mul_pos hD_pos hr_pos
    have hDrP_pos : 0 < D * r * P := mul_pos hDr_pos hP_pos
    have hW_id : W = s * H + D * r * P := by
      dsimp [W, Bu]
      ring
    rw [hW_id]
    linarith
  have hV_nonneg : 0 ≤ V := by
    let A : ℝ := (1 : ℝ) + (s - r) / 2
    have hV_id : V = r * (X * A - ((1 : ℝ) - r)) := by
      dsimp [V, Tu, M, A]
      ring
    rw [hV_id]
    exact
      large_vertical_nw_se_second_K_nonpos_V_coeff_nonneg X r s hr0 hr_pos hs0
        hunit hsupport_vertical
  have hScoeff_nonpos : Scoeff ≤ 0 := by
    simpa [Scoeff, W, V, Tc, Tu, Bc, Bu, H, P, D, M] using
      large_vertical_nw_se_second_K_nonpos_Scoeff_nonpos X r s hX_nonneg
        hX_lt_half hr0 hr_pos hs0 hunit hsupport_vertical hM_pos
  have htarget_nonneg : 0 ≤ T0 + Tc * c + Tu * u := by
    simpa [M, T0, Tc, Tu] using
      large_vertical_nw_se_second_K_nonpos_angle_target_nonneg_of_dual
        X r s c u hX_nonneg hX_lt_half hr0 hr_pos hs0 hunit hc0 hu0
        hc_le_one hcu_unit hsupport_vertical hsep_vertical hdual_vertical
        hM_pos
  have hgoal_with_M :
      (s * c + r * u) * ((1 : ℝ) - X) * M ≤
        r * X *
          (((1 : ℝ) - (r * c - s * u)) / 2 +
            X * ((r * c - s * u) - (s * c + r * u) / 2)) := by
    exact sub_nonneg.mp (by rwa [htarget_affine])
  dsimp [M] at hgoal_with_M
  exact hgoal_with_M

private theorem large_vertical_nw_se_second_dual_right_boundary_margin_K_nonpos_order_core
    (X r s rC sC : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hX_lt_half : X < (1 / 2 : ℝ))
    (hr0 : 0 ≤ r)
    (hr_pos : 0 < r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hsupport_vertical :
      (1 + s + r) * ((1 : ℝ) - s * X) < r * (2 + X))
    (hrC_le_r : rC ≤ r)
    (hs_le_sC : s ≤ sC)
    (hsep_vertical :
      (1 + s + r) * ((1 / 2 : ℝ) + sC * ((r + s) / 2 - X)) <
        rC * (2 + X - (1 + s + r) * ((r - s) / 2)))
    (hdual_vertical :
      (1 + s + r) * (X * rC) < (2 + X) * sC)
    (hM_pos : 0 < r + X * (s + r / 2) - 1) :
    sC * ((1 : ℝ) - X) * (r + X * (s + r / 2) - 1) ≤
      r * X * (((1 : ℝ) - rC) / 2 + X * (rC - sC / 2)) := by
  let c : ℝ := r * rC + s * sC
  let u : ℝ := r * sC - s * rC
  have hc0 : 0 ≤ c := by
    dsimp [c]
    positivity
  have hu0 : 0 ≤ u := by
    have hs_part : r * s ≤ r * sC :=
      mul_le_mul_of_nonneg_left hs_le_sC hr0
    have hr_part : s * rC ≤ s * r :=
      mul_le_mul_of_nonneg_left hrC_le_r hs0
    dsimp [u]
    nlinarith
  have hcu_unit : c ^ 2 + u ^ 2 = 1 := by
    dsimp [c, u]
    nlinarith [hunit, hunitC]
  have hc_le_one : c ≤ 1 := by
    have hsq_le : c ^ 2 ≤ 1 := by
      nlinarith [hcu_unit, sq_nonneg u]
    have hsq_nonneg : 0 ≤ (c - 1) ^ 2 := sq_nonneg (c - 1)
    nlinarith
  have hrC_repr : rC = r * c - s * u := by
    dsimp [c, u]
    nlinarith [hunit]
  have hsC_repr : sC = s * c + r * u := by
    dsimp [c, u]
    nlinarith [hunit]
  rw [hrC_repr, hsC_repr] at hsep_vertical hdual_vertical ⊢
  exact
    large_vertical_nw_se_second_dual_right_boundary_margin_K_nonpos_angle_core
      X r s c u hX_nonneg hX_lt_half hr0 hr_pos hs0 hunit hc0 hu0 hc_le_one
      hcu_unit hsupport_vertical hsep_vertical hdual_vertical hM_pos

private theorem large_vertical_nw_se_second_dual_right_boundary_margin_K_nonpos_linear_core
    (X r s rC sC : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hX_lt_half : X < (1 / 2 : ℝ))
    (hr0 : 0 ≤ r)
    (hr_pos : 0 < r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hsupport_vertical :
      (1 + s + r) * ((1 : ℝ) - s * X) < r * (2 + X))
    (hK_nonpos : s * rC - r * sC ≤ 0)
    (hsep_vertical :
      (1 + s + r) * ((1 / 2 : ℝ) + sC * ((r + s) / 2 - X)) <
        rC * (2 + X - (1 + s + r) * ((r - s) / 2)))
    (hdual_vertical :
      (1 + s + r) * (X * rC) < (2 + X) * sC)
    (hM_pos : 0 < r + X * (s + r / 2) - 1) :
    sC * ((1 : ℝ) - X) * (r + X * (s + r / 2) - 1) ≤
      r * X * (((1 : ℝ) - rC) / 2 + X * (rC - sC / 2)) := by
  have hK_swapped : 0 ≤ sC * r - rC * s := by nlinarith
  have hrC_le_r :=
    large_vertical_nw_se_second_K_nonneg_r_le_rC rC sC r s hrC0 hsC0 hunitC hr0
      hs0 hunit hK_swapped
  have hs_le_sC :=
    large_vertical_nw_se_second_K_nonneg_sC_le_s rC sC r s hrC0 hsC0 hunitC hr0
      hs0 hunit hK_swapped
  exact
    large_vertical_nw_se_second_dual_right_boundary_margin_K_nonpos_order_core
      X r s rC sC hX_nonneg hX_lt_half hr0 hr_pos hs0 hunit hrC0 hsC0
      hunitC hsupport_vertical hrC_le_r hs_le_sC hsep_vertical hdual_vertical
      hM_pos

private theorem large_vertical_nw_se_second_dual_right_boundary_margin_K_nonpos_Y_core
    (X Y r s rC sC : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hX_lt_half : X < (1 / 2 : ℝ))
    (hY_nonneg : 0 ≤ Y)
    (hY_large : (1 : ℝ) ≤ Y)
    (hvertical_slack : (1 + s + r) * Y < 2 + X)
    (hr0 : 0 ≤ r)
    (hr_pos : 0 < r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hBsupport : (1 : ℝ) ≤ s * X + r * Y)
    (hK_nonpos : s * rC - r * sC ≤ 0)
    (hsep_linear :
      sC * ((r + s) / 2 - X) ≤ rC * (Y - (r - s) / 2) - (1 / 2 : ℝ))
    (hdual_le : X * rC ≤ Y * sC)
    (hM_pos : 0 < r + X * (s + r / 2) - 1) :
    sC * ((1 : ℝ) - X) * (r + X * (s + r / 2) - 1) ≤
      r * X * (((1 : ℝ) - rC) / 2 + X * (rC - sC / 2)) := by
  let D : ℝ := 1 + s + r
  let P : ℝ := (r + s) / 2 - X
  have hsum_ge : 1 ≤ s + r :=
    large_vertical_nw_se_second_unit_sum_ge_one r s hr0 hs0 hunit
  have hD_pos : 0 < D := by
    dsimp [D]
    linarith
  have hP_pos : 0 < P := by
    dsimp [P]
    nlinarith
  have hrC_pos : 0 < rC := by
    by_contra hnot
    have hrC_le : rC ≤ 0 := le_of_not_gt hnot
    have hrC_eq : rC = 0 := le_antisymm hrC_le hrC0
    have hlhs_nonneg : 0 ≤ sC * P := mul_nonneg hsC0 (le_of_lt hP_pos)
    nlinarith [hsep_linear]
  have hsC_pos : 0 < sC := by
    by_contra hnot
    have hsC_le : sC ≤ 0 := le_of_not_gt hnot
    have hsC_eq : sC = 0 := le_antisymm hsC_le hsC0
    have hXrC_nonpos : X * rC ≤ 0 := by
      simpa [hsC_eq] using hdual_le
    have hrCX_nonpos : rC * X ≤ 0 := by
      nlinarith
    have hX_nonpos : X ≤ 0 :=
      nonpos_of_mul_nonpos_right hrCX_nonpos hrC_pos
    have hX_eq : X = 0 := le_antisymm hX_nonpos hX_nonneg
    have hr_le_one : r ≤ 1 := by
      nlinarith [hunit, sq_nonneg s, sq_nonneg (r - 1)]
    nlinarith
  have hsupport_vertical :
      (1 + s + r) * ((1 : ℝ) - s * X) < r * (2 + X) := by
    have hsupport_lower : (1 : ℝ) - s * X ≤ r * Y := by
      nlinarith [hBsupport]
    have hsupport_scaled :
        D * ((1 : ℝ) - s * X) ≤ D * (r * Y) :=
      mul_le_mul_of_nonneg_left hsupport_lower (le_of_lt hD_pos)
    have hvertical_scaled : D * Y * r < (2 + X) * r := by
      exact mul_lt_mul_of_pos_right hvertical_slack hr_pos
    dsimp [D] at hsupport_scaled hvertical_scaled
    nlinarith
  have hsep_vertical :
      (1 + s + r) * ((1 / 2 : ℝ) + sC * ((r + s) / 2 - X)) <
        rC * (2 + X - (1 + s + r) * ((r - s) / 2)) := by
    have hsep_lower :
        (1 / 2 : ℝ) + sC * P ≤ rC * (Y - (r - s) / 2) := by
      dsimp [P]
      nlinarith [hsep_linear]
    have hsep_scaled :
        D * ((1 / 2 : ℝ) + sC * P) ≤ D * (rC * (Y - (r - s) / 2)) :=
      mul_le_mul_of_nonneg_left hsep_lower (le_of_lt hD_pos)
    have hvertical_scaled : D * Y * rC < (2 + X) * rC := by
      exact mul_lt_mul_of_pos_right hvertical_slack hrC_pos
    dsimp [D, P] at hsep_scaled hvertical_scaled
    nlinarith
  have hdual_vertical :
      (1 + s + r) * (X * rC) < (2 + X) * sC := by
    have hdual_scaled : D * (X * rC) ≤ D * (Y * sC) :=
      mul_le_mul_of_nonneg_left hdual_le (le_of_lt hD_pos)
    have hvertical_scaled : D * Y * sC < (2 + X) * sC := by
      exact mul_lt_mul_of_pos_right hvertical_slack hsC_pos
    dsimp [D] at hdual_scaled hvertical_scaled
    nlinarith
  exact
    large_vertical_nw_se_second_dual_right_boundary_margin_K_nonpos_linear_core
      X r s rC sC hX_nonneg hX_lt_half hr0 hr_pos hs0 hunit hrC0 hsC0
      hunitC hsupport_vertical hK_nonpos hsep_vertical hdual_vertical hM_pos

private theorem large_vertical_nw_se_second_dual_right_boundary_margin_K_nonpos_core
    (X Y r s rC sC : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hnarrow : X + Y / 2 < 1)
    (hY_large : (1 : ℝ) ≤ Y)
    (hvertical_slack : (1 + s + r) * Y < 2 + X)
    (hr0 : 0 ≤ r)
    (hr_pos : 0 < r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hBsupport : (1 : ℝ) ≤ s * X + r * Y)
    (hK_nonpos : s * rC - r * sC ≤ 0)
    (hsep :
      (1 / 2 : ℝ) +
          (r * rC + s * sC - (s * rC - r * sC)) / 2 ≤
        sC * X + rC * Y)
    (hdual_gt : X * rC < Y * sC)
    (hM_pos : 0 < r + X * (s + r / 2) - 1) :
    sC * ((1 : ℝ) - X) * (r + X * (s + r / 2) - 1) ≤
      r * X * (((1 : ℝ) - rC) / 2 + X * (rC - sC / 2)) := by
  have hX_lt_half : X < (1 / 2 : ℝ) := by linarith
  have hsep_linear :
      sC * ((r + s) / 2 - X) ≤ rC * (Y - (r - s) / 2) - (1 / 2 : ℝ) := by
    nlinarith [hsep]
  have hdual_le : X * rC ≤ Y * sC := le_of_lt hdual_gt
  exact
    large_vertical_nw_se_second_dual_right_boundary_margin_K_nonpos_Y_core
      X Y r s rC sC hX_nonneg hX_lt_half hY_nonneg hY_large hvertical_slack
      hr0 hr_pos hs0 hunit hrC0 hsC0 hunitC hBsupport hK_nonpos hsep_linear
      hdual_le hM_pos

private theorem large_vertical_nw_se_second_dual_right_boundary_margin_K_nonpos_of_M_pos
    (β η X Y r s rC sC : ℝ)
    (_hβ : 1 ≤ β)
    (hη_lower : -(1 / 2 : ℝ) ≤ η)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hDlt_beta : β * Y + η * X < 1)
    (hnarrow : X + Y / 2 < 1)
    (hY_large : (1 : ℝ) ≤ Y)
    (hr0 : 0 ≤ r)
    (hr_pos : 0 < r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hBsupport : (1 : ℝ) ≤ s * X + r * Y)
    (hverticalB : (1 + s + r) / 2 ≤ β)
    (hK_nonpos : s * rC - r * sC ≤ 0)
    (hsep :
      (1 / 2 : ℝ) +
          (r * rC + s * sC - (s * rC - r * sC)) / 2 ≤
        sC * X + rC * Y)
    (hdual_gt : X * rC < Y * sC)
    (hM_pos : 0 < r + X * (s + r / 2) - 1) :
    sC * ((1 : ℝ) - X) * (r + X * (s + r / 2) - 1) ≤
      r * X * (((1 : ℝ) - rC) / 2 + X * (rC - sC / 2)) := by
  have hvertical_slack : (1 + s + r) * Y < 2 + X := by
    have hverticalY : ((1 + s + r) / 2) * Y ≤ β * Y := by
      exact mul_le_mul_of_nonneg_right hverticalB hY_nonneg
    have hnegX_le_etaX : -X / 2 ≤ η * X := by
      have hmul := mul_le_mul_of_nonneg_right hη_lower hX_nonneg
      linarith
    have hcore : ((1 + s + r) / 2) * Y - X / 2 < 1 := by
      nlinarith
    nlinarith
  exact
    large_vertical_nw_se_second_dual_right_boundary_margin_K_nonpos_core
      X Y r s rC sC hX_nonneg hY_nonneg hnarrow hY_large hvertical_slack
      hr0 hr_pos hs0 hunit hrC0 hsC0 hunitC hBsupport hK_nonpos hsep hdual_gt
      hM_pos

/-- Original-slack `K <= 0` residual for the dual-right side of the ordered
northwest/southeast second SAT branch.

The corresponding boundary-only statement is false: the original center
deficit and vertical fixed-square clearance must be retained in this sign
branch. -/
theorem large_vertical_nw_se_second_dual_right_boundary_margin_K_nonpos
    (β η X Y r s rC sC : ℝ)
    (hβ : 1 ≤ β)
    (hη_lower : -(1 / 2 : ℝ) ≤ η)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hDlt_beta : β * Y + η * X < 1)
    (hnarrow : X + Y / 2 < 1)
    (hY_large : (1 : ℝ) ≤ Y)
    (hr0 : 0 ≤ r)
    (hr_pos : 0 < r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hBsupport : (1 : ℝ) ≤ s * X + r * Y)
    (hverticalB : (1 + s + r) / 2 ≤ β)
    (hK_nonpos : s * rC - r * sC ≤ 0)
    (hsep :
      (1 / 2 : ℝ) +
          (r * rC + s * sC - (s * rC - r * sC)) / 2 ≤
        sC * X + rC * Y)
    (hdual_gt : X * rC < Y * sC) :
    sC * ((1 : ℝ) - X) * (r + X * (s + r / 2) - 1) ≤
      r * X * (((1 : ℝ) - rC) / 2 + X * (rC - sC / 2)) := by
  let M : ℝ := r + X * (s + r / 2) - 1
  let Q : ℝ := ((1 : ℝ) - rC) / 2 + X * (rC - sC / 2)
  have hX_lt_half : X < (1 / 2 : ℝ) := by linarith
  have hQ_nonneg : 0 ≤ Q := by
    dsimp [Q]
    exact
      large_vertical_nw_se_second_boundary_Q_nonneg
        X rC sC hX_nonneg hX_lt_half hrC0 hsC0 hunitC
  by_cases hM_nonpos : M ≤ 0
  · have hone_minus_X_nonneg : 0 ≤ (1 : ℝ) - X := by linarith
    have hlhs_nonpos : sC * ((1 : ℝ) - X) * M ≤ 0 := by
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hsC0 hone_minus_X_nonneg) hM_nonpos
    have hrhs_nonneg : 0 ≤ r * X * Q := by
      exact mul_nonneg (mul_nonneg hr0 hX_nonneg) hQ_nonneg
    dsimp [M, Q] at hlhs_nonpos hrhs_nonneg
    linarith
  · have hM_pos : 0 < M := lt_of_not_ge hM_nonpos
    exact
      large_vertical_nw_se_second_dual_right_boundary_margin_K_nonpos_of_M_pos
        β η X Y r s rC sC hβ hη_lower hX_nonneg hY_nonneg hDlt_beta hnarrow
        hY_large hr0 hr_pos hs0 hunit hrC0 hsC0 hunitC hBsupport hverticalB
        hK_nonpos hsep hdual_gt (by simpa [M] using hM_pos)

end CenterAreaLemma
