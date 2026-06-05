import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section

namespace CenterAreaLemma

private theorem large_vertical_nw_se_coordinate_sq_lt_two
    (β η X Y : ℝ)
    (hβ : 1 ≤ β)
    (hη_lower : -(1 / 2 : ℝ) ≤ η)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hDlt_beta : β * Y + η * X < 1)
    (hnarrow : X + Y / 2 < 1)
    (hY_large : (1 : ℝ) ≤ Y) :
    X ^ 2 + Y ^ 2 < (2 : ℝ) := by
  have hY_minus_lt : Y - X / 2 < (1 : ℝ) := by
    have hY_le_betaY : Y ≤ β * Y := by
      simpa using mul_le_mul_of_nonneg_right hβ hY_nonneg
    have hnegX_le_etaX : -X / 2 ≤ η * X := by
      have hmul := mul_le_mul_of_nonneg_right hη_lower hX_nonneg
      linarith
    calc
      Y - X / 2 ≤ β * Y + η * X := by linarith
      _ < 1 := hDlt_beta
  have hX_half : X < (1 / 2 : ℝ) := by
    linarith
  have hX_sq_lt : X ^ 2 < ((1 / 2 : ℝ) ^ 2) := by
    exact (sq_lt_sq₀ hX_nonneg (by norm_num)).mpr hX_half
  have hY_lt_five_fourths : Y < (5 / 4 : ℝ) := by
    linarith
  have hY_sq_lt : Y ^ 2 < ((5 / 4 : ℝ) ^ 2) := by
    exact (sq_lt_sq₀ hY_nonneg (by norm_num)).mpr hY_lt_five_fourths
  calc
    X ^ 2 + Y ^ 2 < (1 / 2 : ℝ) ^ 2 + (5 / 4 : ℝ) ^ 2 :=
      add_lt_add hX_sq_lt hY_sq_lt
    _ < 2 := by norm_num

private theorem large_vertical_nw_se_sat_threshold_ge_one
    (r s rC sC : ℝ)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1) :
    (1 : ℝ) ≤
      (1 / 2 : ℝ) +
        (r * rC + s * sC + |s * rC - r * sC|) / 2 := by
  let A : ℝ := r * rC + s * sC
  let K : ℝ := s * rC - r * sC
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    exact add_nonneg (mul_nonneg hr0 hrC0) (mul_nonneg hs0 hsC0)
  have hAK_unit : A ^ 2 + K ^ 2 = 1 := by
    calc
      A ^ 2 + K ^ 2 = (r ^ 2 + s ^ 2) * (rC ^ 2 + sC ^ 2) := by
        dsimp [A, K]
        ring
      _ = 1 := by
        rw [hunit, hunitC]
        norm_num
  have hA_abs_ge_one : (1 : ℝ) ≤ A + |K| := by
    have hsum_nonneg : 0 ≤ A + |K| := by positivity
    have hsum_sq : (1 : ℝ) ^ 2 ≤ (A + |K|) ^ 2 := by
      have hcross : 0 ≤ 2 * A * |K| :=
        mul_nonneg (mul_nonneg (by norm_num) hA_nonneg) (abs_nonneg K)
      calc
        (1 : ℝ) ^ 2 = A ^ 2 + K ^ 2 := by
          rw [hAK_unit]
          norm_num
        _ ≤ A ^ 2 + K ^ 2 + 2 * A * |K| := by linarith
        _ = (A + |K|) ^ 2 := by
          rw [← sq_abs K]
          ring
    exact (sq_le_sq₀ zero_le_one hsum_nonneg).mp hsum_sq
  have hraw :
      (1 : ℝ) ≤ r * rC + s * sC + |s * rC - r * sC| := by
    simpa [A, K] using hA_abs_ge_one
  linarith

/-- First SAT branch of the northwest/southeast scalar residual.

The `S_C` support gives one coordinate of the `S_C` frame at least one, while
the first SAT branch forces the perpendicular coordinate to have absolute value
at least one.  This contradicts the narrow-strip square-distance bound. -/
theorem large_vertical_nonaxis_nw_se_frame_oblique_clearance_sat_first_contradiction
    (β η X Y r s rC sC : ℝ)
    (hβ : 1 ≤ β)
    (hη_lower : -(1 / 2 : ℝ) ≤ η)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hDlt_beta : β * Y + η * X < 1)
    (hnarrow : X + Y / 2 < 1)
    (hY_large : (1 : ℝ) ≤ Y)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hCsupport : (1 : ℝ) ≤ sC * X + rC * Y)
    (hsep :
      let A : ℝ := r * rC + s * sC
      let K : ℝ := s * rC - r * sC
      (1 / 2 : ℝ) + (A + |K|) / 2 ≤ |-rC * X + sC * Y|) :
    False := by
  let p : ℝ := sC * X + rC * Y
  let q : ℝ := -rC * X + sC * Y
  have hp_ge_one : (1 : ℝ) ≤ p := by
    dsimp [p]
    exact hCsupport
  have hH_ge_one :
      (1 : ℝ) ≤
        (1 / 2 : ℝ) + (r * rC + s * sC + |s * rC - r * sC|) / 2 :=
    large_vertical_nw_se_sat_threshold_ge_one r s rC sC hr0 hs0 hunit hrC0
      hsC0 hunitC
  have hq_abs_ge_one : (1 : ℝ) ≤ |q| := by
    exact le_trans hH_ge_one (by simpa [q] using hsep)
  have hpq_sq : p ^ 2 + q ^ 2 = X ^ 2 + Y ^ 2 := by
    calc
      p ^ 2 + q ^ 2 = (rC ^ 2 + sC ^ 2) * (X ^ 2 + Y ^ 2) := by
        dsimp [p, q]
        ring
      _ = X ^ 2 + Y ^ 2 := by
        rw [hunitC]
        ring
  have htwo_le_sq : (2 : ℝ) ≤ X ^ 2 + Y ^ 2 := by
    have hp_nonneg : 0 ≤ p := le_trans zero_le_one hp_ge_one
    have hp_sq : (1 : ℝ) ≤ p ^ 2 := by
      have hsquares : (1 : ℝ) ^ 2 ≤ p ^ 2 :=
        (sq_le_sq₀ zero_le_one hp_nonneg).mpr hp_ge_one
      simpa using hsquares
    have hq_sq : (1 : ℝ) ≤ q ^ 2 := by
      rw [← sq_abs]
      have habs_nonneg : 0 ≤ |q| := abs_nonneg q
      have hsquares : (1 : ℝ) ^ 2 ≤ |q| ^ 2 :=
        (sq_le_sq₀ zero_le_one habs_nonneg).mpr hq_abs_ge_one
      simpa using hsquares
    calc
      (2 : ℝ) = 1 + 1 := by norm_num
      _ ≤ p ^ 2 + q ^ 2 := add_le_add hp_sq hq_sq
      _ = X ^ 2 + Y ^ 2 := hpq_sq
  have hsq_lt_two : X ^ 2 + Y ^ 2 < (2 : ℝ) :=
    large_vertical_nw_se_coordinate_sq_lt_two β η X Y hβ hη_lower hX_nonneg
      hY_nonneg hDlt_beta hnarrow hY_large
  exact (not_le_of_gt hsq_lt_two) htwo_le_sq

/-- Third SAT branch of the northwest/southeast scalar residual.

This is the same orthogonal-coordinate contradiction as the first branch, using
the `S_B` frame and the `S_B` support coordinate. -/
theorem large_vertical_nonaxis_nw_se_frame_oblique_clearance_sat_third_contradiction
    (β η X Y r s rC sC : ℝ)
    (hβ : 1 ≤ β)
    (hη_lower : -(1 / 2 : ℝ) ≤ η)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hDlt_beta : β * Y + η * X < 1)
    (hnarrow : X + Y / 2 < 1)
    (hY_large : (1 : ℝ) ≤ Y)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hBsupport : (1 : ℝ) ≤ s * X + r * Y)
    (hsep :
      let A : ℝ := r * rC + s * sC
      let K : ℝ := s * rC - r * sC
      (1 / 2 : ℝ) + (A + |K|) / 2 ≤ |-r * X + s * Y|) :
    False := by
  let p : ℝ := s * X + r * Y
  let q : ℝ := -r * X + s * Y
  have hp_ge_one : (1 : ℝ) ≤ p := by
    dsimp [p]
    exact hBsupport
  have hH_ge_one :
      (1 : ℝ) ≤
        (1 / 2 : ℝ) + (r * rC + s * sC + |s * rC - r * sC|) / 2 :=
    large_vertical_nw_se_sat_threshold_ge_one r s rC sC hr0 hs0 hunit hrC0
      hsC0 hunitC
  have hq_abs_ge_one : (1 : ℝ) ≤ |q| := by
    exact le_trans hH_ge_one (by simpa [q] using hsep)
  have hpq_sq : p ^ 2 + q ^ 2 = X ^ 2 + Y ^ 2 := by
    calc
      p ^ 2 + q ^ 2 = (r ^ 2 + s ^ 2) * (X ^ 2 + Y ^ 2) := by
        dsimp [p, q]
        ring
      _ = X ^ 2 + Y ^ 2 := by
        rw [hunit]
        ring
  have htwo_le_sq : (2 : ℝ) ≤ X ^ 2 + Y ^ 2 := by
    have hp_nonneg : 0 ≤ p := le_trans zero_le_one hp_ge_one
    have hp_sq : (1 : ℝ) ≤ p ^ 2 := by
      have hsquares : (1 : ℝ) ^ 2 ≤ p ^ 2 :=
        (sq_le_sq₀ zero_le_one hp_nonneg).mpr hp_ge_one
      simpa using hsquares
    have hq_sq : (1 : ℝ) ≤ q ^ 2 := by
      rw [← sq_abs]
      have habs_nonneg : 0 ≤ |q| := abs_nonneg q
      have hsquares : (1 : ℝ) ^ 2 ≤ |q| ^ 2 :=
        (sq_le_sq₀ zero_le_one habs_nonneg).mpr hq_abs_ge_one
      simpa using hsquares
    calc
      (2 : ℝ) = 1 + 1 := by norm_num
      _ ≤ p ^ 2 + q ^ 2 := add_le_add hp_sq hq_sq
      _ = X ^ 2 + Y ^ 2 := hpq_sq
  have hsq_lt_two : X ^ 2 + Y ^ 2 < (2 : ℝ) :=
    large_vertical_nw_se_coordinate_sq_lt_two β η X Y hβ hη_lower hX_nonneg
      hY_nonneg hDlt_beta hnarrow hY_large
  exact (not_le_of_gt hsq_lt_two) htwo_le_sq

end CenterAreaLemma
