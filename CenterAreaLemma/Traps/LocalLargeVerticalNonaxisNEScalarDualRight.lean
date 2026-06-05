import CenterAreaLemma.Algebra.LargeVerticalDualRightDiscriminant
import CenterAreaLemma.Traps.LocalLargeVerticalNonaxisNEScalarDualLeft

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

private theorem quadratic_nonneg_of_discriminant
    (a b c x : ℝ)
    (ha : 0 < a)
    (hdisc : b ^ 2 ≤ 4 * a * c) :
    0 ≤ a * x ^ 2 + b * x + c := by
  have hsum_nonneg :
      0 ≤ (2 * a * x + b) ^ 2 + (4 * a * c - b ^ 2) := by
    have hdisc_nonneg : 0 ≤ 4 * a * c - b ^ 2 := by linarith
    exact add_nonneg (sq_nonneg _) hdisc_nonneg
  have hid :
      (2 * a * x + b) ^ 2 + (4 * a * c - b ^ 2) =
        4 * a * (a * x ^ 2 + b * x + c) := by
    ring
  rw [hid] at hsum_nonneg
  have hfoura_pos : 0 < 4 * a := by positivity
  exact (mul_nonneg_iff_of_pos_left hfoura_pos).mp hsum_nonneg

/-- Transport the boundary-margin certificate back from
`Y = 1 + X / 2` to the original positive slack
`W = 1 - Y + X / 2`. -/
private theorem dual_right_from_boundary_margin
    (X Y r s rC sC : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hnarrow : X + Y / 2 < 1)
    (hsupport : (1 : ℝ) ≤ -r * X + s * Y)
    (hY_large : (1 : ℝ) ≤ Y)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (_hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hD_pos : 0 < (1 : ℝ) - Y + X / 2)
    (hmargin :
      sC * ((1 : ℝ) - X) * (s + X * (s / 2 - r) - 1) ≤
        s * X * (((1 : ℝ) - rC) / 2 + X * (rC - sC / 2))) :
    sC * ((1 : ℝ) - Y + X / 2) ≤
      X * ((1 / 2 : ℝ) - rC * ((1 / 2 : ℝ) - X) - sC * (Y - 1)) := by
  let W : ℝ := (1 : ℝ) - Y + X / 2
  let N : ℝ := s + X * (s / 2 - r) - 1
  let Q : ℝ := ((1 : ℝ) - rC) / 2 + X * (rC - sC / 2)
  have hX_lt_one : X < 1 := by linarith
  have hone_minus_X_nonneg : 0 ≤ (1 : ℝ) - X := by linarith
  have hs_pos : 0 < s := by
    by_contra hnot
    have hs_le : s ≤ 0 := le_of_not_gt hnot
    have hs_eq : s = 0 := le_antisymm hs_le hs0
    have hrX_nonneg : 0 ≤ r * X := mul_nonneg hr0 hX_nonneg
    nlinarith
  have hsupport_boundary : s * W ≤ N := by
    have hsupport_nonneg : 0 ≤ -r * X + s * Y - 1 := by
      linarith
    have hid : -r * X + s * Y - 1 = N - s * W := by
      dsimp [N, W]
      ring
    rw [hid] at hsupport_nonneg
    linarith
  have hsupport_scaled :
      sC * ((1 : ℝ) - X) * (s * W) ≤ sC * ((1 : ℝ) - X) * N := by
    exact mul_le_mul_of_nonneg_left hsupport_boundary
      (mul_nonneg hsC0 hone_minus_X_nonneg)
  have hchain : sC * ((1 : ℝ) - X) * (s * W) ≤ s * X * Q := by
    exact le_trans hsupport_scaled hmargin
  have hdivide : sC * ((1 : ℝ) - X) * W ≤ X * Q := by
    have hchain' : s * (sC * ((1 : ℝ) - X) * W) ≤ s * (X * Q) := by
      have hleft :
          sC * ((1 : ℝ) - X) * (s * W) =
            s * (sC * ((1 : ℝ) - X) * W) := by
        ring
      have hright : s * X * Q = s * (X * Q) := by ring
      simpa [hleft, hright] using hchain
    exact le_of_mul_le_mul_left hchain' hs_pos
  have hresidual_nonneg :
      0 ≤
        X * ((1 / 2 : ℝ) - rC * ((1 / 2 : ℝ) - X) - sC * (Y - 1)) -
          sC * ((1 : ℝ) - Y + X / 2) := by
    have hid :
        X * ((1 / 2 : ℝ) - rC * ((1 / 2 : ℝ) - X) - sC * (Y - 1)) -
            sC * ((1 : ℝ) - Y + X / 2) =
          X * Q - sC * ((1 : ℝ) - X) * W := by
      dsimp [Q, W]
      ring
    rw [hid]
    linarith
  linarith

/-- Boundary-margin form of the `K >= 0` branch, derived from the original
signed SAT inequality and positive deficit slack. -/
private theorem dual_right_boundary_Q_nonneg
    (X rC sC : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hX_lt_one : X < 1)
    (hrC0 : 0 ≤ rC)
    (_hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1) :
    0 ≤ ((1 : ℝ) - rC) / 2 + X * (rC - sC / 2) := by
  have hX_le_one : X ≤ 1 := le_of_lt hX_lt_one
  have hrC_le_one : rC ≤ 1 := by
    nlinarith [hunitC, hrC0, sq_nonneg sC, sq_nonneg (rC - 1)]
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

private theorem dual_right_boundary_slope_q2_pos
    (r s rC sC : ℝ)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (_hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hK_nonneg : 0 ≤ s * rC - r * sC)
    (hslope_pos : 0 < s / 2 - r) :
    0 < rC * sC + rC * s - sC * r + 2 * sC ^ 2 := by
  have hq2_eq :
      rC * sC + rC * s - sC * r + 2 * sC ^ 2 =
        (s * rC - r * sC) + rC * sC + 2 * sC ^ 2 := by
    ring
  rw [hq2_eq]
  have hterm2 : 0 ≤ rC * sC := mul_nonneg hrC0 hsC0
  have hterm3 : 0 ≤ 2 * sC ^ 2 := by nlinarith [sq_nonneg sC]
  by_contra hnot
  have hsum_nonpos :
      (s * rC - r * sC) + rC * sC + 2 * sC ^ 2 ≤ 0 := le_of_not_gt hnot
  have hK_eq : s * rC - r * sC = 0 := by nlinarith
  have hsC_sq_eq : sC ^ 2 = 0 := by nlinarith
  have hsC_eq : sC = 0 := by nlinarith
  have hrC_sq_eq : rC ^ 2 = 1 := by nlinarith
  have hrC_eq : rC = 1 := by
    have hsq : rC ^ 2 = (1 : ℝ) ^ 2 := by simpa using hrC_sq_eq
    exact (sq_eq_sq₀ hrC0 (by norm_num : (0 : ℝ) ≤ 1)).mp hsq
  have hs_eq : s = 0 := by nlinarith
  nlinarith

private theorem dual_right_quadrant_unit_param
    (r s : ℝ)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
      s = 2 * p / (1 + p ^ 2) ∧
      r = ((1 : ℝ) - p ^ 2) / (1 + p ^ 2) := by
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
  have hr_formula : r = ((1 : ℝ) - p ^ 2) / (1 + p ^ 2) := by
    dsimp [p]
    field_simp [ne_of_gt hden_pos]
    nlinarith [hunit]
  exact ⟨p, hp0, hp1, hs_formula, hr_formula⟩

private theorem dual_right_unit_slope_half_angle_param
    (r s : ℝ)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hslope_pos : 0 < s / 2 - r) :
    ∃ t : ℝ, 0 ≤ t ∧ t < (1 / 4 : ℝ) ∧
      r = 2 * t / (1 + t ^ 2) ∧
      s = ((1 : ℝ) - t ^ 2) / (1 + t ^ 2) := by
  rcases dual_right_quadrant_unit_param s r hs0 hr0 (by simpa [add_comm] using hunit) with
    ⟨t, ht0, _ht1, hr, hs⟩
  have hden_pos : 0 < 1 + t ^ 2 := by positivity
  have hslope_t : 0 < ((1 : ℝ) - t ^ 2) / (1 + t ^ 2) / 2 -
      (2 * t / (1 + t ^ 2)) := by
    simpa [hr, hs] using hslope_pos
  have hpoly : 0 < (1 : ℝ) - t ^ 2 - 4 * t := by
    have hscaled :
        0 < (2 * (1 + t ^ 2)) *
          (((1 : ℝ) - t ^ 2) / (1 + t ^ 2) / 2 -
            (2 * t / (1 + t ^ 2))) := by
      exact mul_pos (by positivity) hslope_t
    field_simp [ne_of_gt hden_pos] at hscaled
    nlinarith
  have ht_quarter : t < (1 / 4 : ℝ) := by
    nlinarith [sq_nonneg t]
  exact ⟨t, ht0, ht_quarter, hr, hs⟩

private theorem dual_right_unit_positive_half_angle_param
    (r s : ℝ)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hs_pos : 0 < s) :
    ∃ t : ℝ, 0 ≤ t ∧ t < (1 : ℝ) ∧
      r = 2 * t / (1 + t ^ 2) ∧
      s = ((1 : ℝ) - t ^ 2) / (1 + t ^ 2) := by
  rcases dual_right_quadrant_unit_param s r hs0 hr0 (by simpa [add_comm] using hunit) with
    ⟨t, ht0, _ht1, hr, hs⟩
  have hden_pos : 0 < 1 + t ^ 2 := by positivity
  have hs_t : 0 < ((1 : ℝ) - t ^ 2) / (1 + t ^ 2) := by
    simpa [hs] using hs_pos
  have hnum_pos : 0 < (1 : ℝ) - t ^ 2 := by
    have hscaled : 0 < (1 + t ^ 2) * (((1 : ℝ) - t ^ 2) / (1 + t ^ 2)) := by
      exact mul_pos hden_pos hs_t
    field_simp [ne_of_gt hden_pos] at hscaled
    nlinarith
  have ht_lt_one : t < (1 : ℝ) := by
    nlinarith [sq_nonneg t]
  exact ⟨t, ht0, ht_lt_one, hr, hs⟩

private abbrev dual_right_boundary_slope_quadratic_discriminant_R :
    ℝ → ℝ → ℝ :=
  largeVerticalDualRightDiscriminantR

private theorem dual_right_boundary_slope_quadratic_discriminant_R_nonneg
    (t z : ℝ)
    (ht0 : 0 ≤ t)
    (ht_quarter : t < (1 / 4 : ℝ))
    (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1) :
    0 ≤ dual_right_boundary_slope_quadratic_discriminant_R t z := by
  exact largeVerticalDualRightDiscriminantR_nonneg t z ht0 ht_quarter hz0 hz1

private theorem dual_right_boundary_slope_quadratic_discriminant_tz_cleared_identity
    (t z : ℝ) :
    let u : ℝ := t + ((1 : ℝ) - t) * z
    let r : ℝ := 2 * t / (1 + t ^ 2)
    let s : ℝ := ((1 : ℝ) - t ^ 2) / (1 + t ^ 2)
    let rC : ℝ := 2 * u / (1 + u ^ 2)
    let sC : ℝ := ((1 : ℝ) - u ^ 2) / (1 + u ^ 2)
    let A : ℝ := r * rC + s * sC
    let K : ℝ := s * rC - r * sC
    let q2 : ℝ := K + sC * (rC + 2 * sC)
    let q1 : ℝ :=
      s * ((1 : ℝ) - rC) / 2 +
        sC * (r + s / 2 - 2 + rC * ((1 : ℝ) - r - s) + sC * (r - s - 2))
    let q0 : ℝ := sC * (2 - 2 * rC - s + A + K)
    ((1 + t ^ 2) ^ 2 * (1 + u ^ 2) ^ 4) * (4 * q2 * q0 - q1 ^ 2) =
      u * ((1 : ℝ) - u) *
        dual_right_boundary_slope_quadratic_discriminant_R t z := by
  let u : ℝ := t + ((1 : ℝ) - t) * z
  have htden : 1 + t ^ 2 ≠ 0 := by positivity
  have huden : 1 + u ^ 2 ≠ 0 := by positivity
  dsimp [u, dual_right_boundary_slope_quadratic_discriminant_R,
    largeVerticalDualRightDiscriminantR]
  field_simp [htden, huden]
  ring_nf

private theorem dual_right_boundary_slope_quadratic_discriminant_tz
    (t z : ℝ)
    (ht0 : 0 ≤ t)
    (ht_quarter : t < (1 / 4 : ℝ))
    (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1) :
    let u : ℝ := t + ((1 : ℝ) - t) * z
    let r : ℝ := 2 * t / (1 + t ^ 2)
    let s : ℝ := ((1 : ℝ) - t ^ 2) / (1 + t ^ 2)
    let rC : ℝ := 2 * u / (1 + u ^ 2)
    let sC : ℝ := ((1 : ℝ) - u ^ 2) / (1 + u ^ 2)
    let A : ℝ := r * rC + s * sC
    let K : ℝ := s * rC - r * sC
    let q2 : ℝ := K + sC * (rC + 2 * sC)
    let q1 : ℝ :=
      s * ((1 : ℝ) - rC) / 2 +
        sC * (r + s / 2 - 2 + rC * ((1 : ℝ) - r - s) + sC * (r - s - 2))
    let q0 : ℝ := sC * (2 - 2 * rC - s + A + K)
    q1 ^ 2 ≤ 4 * q2 * q0 := by
  let u : ℝ := t + ((1 : ℝ) - t) * z
  have ht_lt_one : t < (1 : ℝ) := by linarith
  have hone_minus_t_nonneg : 0 ≤ (1 : ℝ) - t := by linarith
  have hu_nonneg : 0 ≤ u := by
    dsimp [u]
    exact add_nonneg ht0 (mul_nonneg hone_minus_t_nonneg hz0)
  have hu_le_one : u ≤ (1 : ℝ) := by
    dsimp [u]
    have hmul_le : ((1 : ℝ) - t) * z ≤ ((1 : ℝ) - t) * 1 :=
      mul_le_mul_of_nonneg_left hz1 hone_minus_t_nonneg
    linarith
  have hR_nonneg :
      0 ≤ dual_right_boundary_slope_quadratic_discriminant_R t z :=
    dual_right_boundary_slope_quadratic_discriminant_R_nonneg
      t z ht0 ht_quarter hz0 hz1
  have hfactor_nonneg :
      0 ≤
        u * ((1 : ℝ) - u) *
          dual_right_boundary_slope_quadratic_discriminant_R t z := by
    exact mul_nonneg
      (mul_nonneg hu_nonneg (sub_nonneg.mpr hu_le_one))
      hR_nonneg
  have hcleared :=
    dual_right_boundary_slope_quadratic_discriminant_tz_cleared_identity t z
  dsimp at hcleared ⊢
  have hden_pos :
      0 < (1 + t ^ 2) ^ 2 * (1 + u ^ 2) ^ 4 := by positivity
  rw [← hcleared] at hfactor_nonneg
  have hdisc_nonneg :=
    (mul_nonneg_iff_of_pos_left hden_pos).mp hfactor_nonneg
  linarith

private theorem dual_right_boundary_slope_quadratic_discriminant_half_angle
    (t u : ℝ)
    (ht0 : 0 ≤ t)
    (ht_quarter : t < (1 / 4 : ℝ))
    (_hu0 : 0 ≤ u)
    (hu_lt_one : u < (1 : ℝ))
    (htu : t ≤ u) :
    let r : ℝ := 2 * t / (1 + t ^ 2)
    let s : ℝ := ((1 : ℝ) - t ^ 2) / (1 + t ^ 2)
    let rC : ℝ := 2 * u / (1 + u ^ 2)
    let sC : ℝ := ((1 : ℝ) - u ^ 2) / (1 + u ^ 2)
    let A : ℝ := r * rC + s * sC
    let K : ℝ := s * rC - r * sC
    let q2 : ℝ := K + sC * (rC + 2 * sC)
    let q1 : ℝ :=
      s * ((1 : ℝ) - rC) / 2 +
        sC * (r + s / 2 - 2 + rC * ((1 : ℝ) - r - s) + sC * (r - s - 2))
    let q0 : ℝ := sC * (2 - 2 * rC - s + A + K)
    q1 ^ 2 ≤ 4 * q2 * q0 := by
  have ht_lt_one : t < (1 : ℝ) := by linarith
  have hone_minus_t_pos : 0 < (1 : ℝ) - t := by linarith
  let z : ℝ := (u - t) / ((1 : ℝ) - t)
  have hz0 : 0 ≤ z := by
    dsimp [z]
    exact div_nonneg (sub_nonneg.mpr htu) (le_of_lt hone_minus_t_pos)
  have hz1 : z ≤ 1 := by
    dsimp [z]
    rw [div_le_iff₀ hone_minus_t_pos]
    linarith
  have hu_eq : u = t + ((1 : ℝ) - t) * z := by
    dsimp [z]
    field_simp [ne_of_gt hone_minus_t_pos]
    ring
  have hcore :=
    dual_right_boundary_slope_quadratic_discriminant_tz
      t z ht0 ht_quarter hz0 hz1
  dsimp at hcore ⊢
  rw [hu_eq]
  exact hcore

private theorem dual_right_boundary_slope_quadratic_discriminant_AK_rC_pos
    (r s rC sC : ℝ)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hK_nonneg : 0 ≤ s * rC - r * sC)
    (hslope_pos : 0 < s / 2 - r)
    (_hrC_pos : 0 < rC)
    (hsC_pos : 0 < sC) :
    let A : ℝ := r * rC + s * sC
    let K : ℝ := s * rC - r * sC
    let q2 : ℝ := K + sC * (rC + 2 * sC)
    let q1 : ℝ :=
      s * ((1 : ℝ) - rC) / 2 +
        sC * (r + s / 2 - 2 + rC * ((1 : ℝ) - r - s) + sC * (r - s - 2))
    let q0 : ℝ := sC * (2 - 2 * rC - s + A + K)
    q1 ^ 2 ≤ 4 * q2 * q0 := by
  rcases dual_right_unit_slope_half_angle_param r s hr0 hs0 hunit hslope_pos with
    ⟨t, ht0, ht_quarter, hr, hs⟩
  rcases dual_right_unit_positive_half_angle_param rC sC hrC0 hsC0 hunitC hsC_pos with
    ⟨u, hu0, hu_lt_one, hrC, hsC⟩
  have hK_formula :
      s * rC - r * sC =
        2 * (u - t) * (1 + t * u) / ((1 + t ^ 2) * (1 + u ^ 2)) := by
    rw [hr, hs, hrC, hsC]
    have htden_pos : 0 < 1 + t ^ 2 := by positivity
    have huden_pos : 0 < 1 + u ^ 2 := by positivity
    field_simp [ne_of_gt htden_pos, ne_of_gt huden_pos]
    ring
  have htu : t ≤ u := by
    have hden_pos : 0 < (1 + t ^ 2) * (1 + u ^ 2) := by positivity
    have hnum_nonneg : 0 ≤ 2 * (u - t) * (1 + t * u) := by
      rw [hK_formula] at hK_nonneg
      have hmul := mul_nonneg hK_nonneg (le_of_lt hden_pos)
      have hnum_eq :
          (2 * (u - t) * (1 + t * u) / ((1 + t ^ 2) * (1 + u ^ 2))) *
              ((1 + t ^ 2) * (1 + u ^ 2)) =
            2 * (u - t) * (1 + t * u) := by
        field_simp [ne_of_gt hden_pos]
      rwa [hnum_eq] at hmul
    have hfactor_pos : 0 < 2 * (1 + t * u) := by
      have htu_nonneg : 0 ≤ t * u := mul_nonneg ht0 hu0
      nlinarith
    nlinarith
  have hcore :=
    dual_right_boundary_slope_quadratic_discriminant_half_angle
      t u ht0 ht_quarter hu0 hu_lt_one htu
  dsimp at hcore ⊢
  rw [hr, hs, hrC, hsC]
  exact hcore

private theorem dual_right_boundary_slope_quadratic_discriminant_AK
    (r s rC sC : ℝ)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hK_nonneg : 0 ≤ s * rC - r * sC)
    (hslope_pos : 0 < s / 2 - r)
    (hsC_pos : 0 < sC) :
    let A : ℝ := r * rC + s * sC
    let K : ℝ := s * rC - r * sC
    let q2 : ℝ := K + sC * (rC + 2 * sC)
    let q1 : ℝ :=
      s * ((1 : ℝ) - rC) / 2 +
        sC * (r + s / 2 - 2 + rC * ((1 : ℝ) - r - s) + sC * (r - s - 2))
    let q0 : ℝ := sC * (2 - 2 * rC - s + A + K)
    q1 ^ 2 ≤ 4 * q2 * q0 := by
  by_cases hrC_zero : rC = 0
  · have hsC_sq_eq : sC ^ 2 = 1 := by nlinarith
    have hsC_eq : sC = 1 := by
      have hsq : sC ^ 2 = (1 : ℝ) ^ 2 := by simpa using hsC_sq_eq
      exact (sq_eq_sq₀ hsC0 (by norm_num : (0 : ℝ) ≤ 1)).mp hsq
    have hr_eq : r = 0 := by nlinarith
    have hs_sq_eq : s ^ 2 = 1 := by nlinarith
    have hs_eq : s = 1 := by
      have hsq : s ^ 2 = (1 : ℝ) ^ 2 := by simpa using hs_sq_eq
      exact (sq_eq_sq₀ hs0 (by norm_num : (0 : ℝ) ≤ 1)).mp hsq
    simp [hrC_zero, hsC_eq, hr_eq, hs_eq]
    norm_num
  · have hrC_pos : 0 < rC := lt_of_le_of_ne hrC0 (Ne.symm hrC_zero)
    exact
      dual_right_boundary_slope_quadratic_discriminant_AK_rC_pos
        r s rC sC hr0 hs0 hunit hrC0 hsC0 hunitC hK_nonneg hslope_pos
        hrC_pos hsC_pos

private theorem dual_right_boundary_slope_quadratic_discriminant_pos_sC
    (r s rC sC : ℝ)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hK_nonneg : 0 ≤ s * rC - r * sC)
    (hslope_pos : 0 < s / 2 - r)
    (hsC_pos : 0 < sC) :
    let q2 : ℝ := rC * sC + rC * s - sC * r + 2 * sC ^ 2
    let q1 : ℝ :=
      -2 * sC + s / 2 + rC * sC - rC * s / 2 + sC * r + sC * s / 2 -
        2 * sC ^ 2 - rC * sC * r - rC * sC * s + sC ^ 2 * r - sC ^ 2 * s
    let q0 : ℝ :=
      sC * (2 - 2 * rC - s + rC * r + rC * s - sC * r + sC * s)
    q1 ^ 2 ≤ 4 * q2 * q0 := by
  let A : ℝ := r * rC + s * sC
  let K : ℝ := s * rC - r * sC
  let q2' : ℝ := K + sC * (rC + 2 * sC)
  let q1' : ℝ :=
    s * ((1 : ℝ) - rC) / 2 +
      sC * (r + s / 2 - 2 + rC * ((1 : ℝ) - r - s) + sC * (r - s - 2))
  let q0' : ℝ := sC * (2 - 2 * rC - s + A + K)
  have hcore : q1' ^ 2 ≤ 4 * q2' * q0' :=
    dual_right_boundary_slope_quadratic_discriminant_AK
      r s rC sC hr0 hs0 hunit hrC0 hsC0 hunitC hK_nonneg hslope_pos hsC_pos
  have hq2 :
      rC * sC + rC * s - sC * r + 2 * sC ^ 2 = q2' := by
    dsimp [q2', K]
    ring
  have hq1 :
      -2 * sC + s / 2 + rC * sC - rC * s / 2 + sC * r + sC * s / 2 -
          2 * sC ^ 2 - rC * sC * r - rC * sC * s + sC ^ 2 * r -
            sC ^ 2 * s =
        q1' := by
    dsimp [q1']
    ring
  have hq0 :
      sC * (2 - 2 * rC - s + rC * r + rC * s - sC * r + sC * s) = q0' := by
    dsimp [q0', A, K]
    ring
  dsimp
  rw [hq2, hq1, hq0]
  exact hcore

private theorem dual_right_boundary_slope_quadratic_discriminant
    (r s rC sC : ℝ)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hK_nonneg : 0 ≤ s * rC - r * sC)
    (hslope_pos : 0 < s / 2 - r) :
    let q2 : ℝ := rC * sC + rC * s - sC * r + 2 * sC ^ 2
    let q1 : ℝ :=
      -2 * sC + s / 2 + rC * sC - rC * s / 2 + sC * r + sC * s / 2 -
        2 * sC ^ 2 - rC * sC * r - rC * sC * s + sC ^ 2 * r - sC ^ 2 * s
    let q0 : ℝ :=
      sC * (2 - 2 * rC - s + rC * r + rC * s - sC * r + sC * s)
    q1 ^ 2 ≤ 4 * q2 * q0 := by
  by_cases hsC_zero : sC = 0
  · have hrC_sq_eq : rC ^ 2 = 1 := by nlinarith
    have hrC_eq : rC = 1 := by
      have hsq : rC ^ 2 = (1 : ℝ) ^ 2 := by simpa using hrC_sq_eq
      exact (sq_eq_sq₀ hrC0 (by norm_num : (0 : ℝ) ≤ 1)).mp hsq
    simp [hsC_zero, hrC_eq]
  · have hsC_pos : 0 < sC := lt_of_le_of_ne hsC0 (Ne.symm hsC_zero)
    exact
      dual_right_boundary_slope_quadratic_discriminant_pos_sC
        r s rC sC hr0 hs0 hunit hrC0 hsC0 hunitC hK_nonneg hslope_pos hsC_pos

private theorem dual_right_boundary_slope_quadratic_certificate
    (r s rC sC : ℝ)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hK_nonneg : 0 ≤ s * rC - r * sC)
    (hslope_pos : 0 < s / 2 - r) :
    let q2 : ℝ := rC * sC + rC * s - sC * r + 2 * sC ^ 2
    let q1 : ℝ :=
      -2 * sC + s / 2 + rC * sC - rC * s / 2 + sC * r + sC * s / 2 -
        2 * sC ^ 2 - rC * sC * r - rC * sC * s + sC ^ 2 * r - sC ^ 2 * s
    let q0 : ℝ :=
      sC * (2 - 2 * rC - s + rC * r + rC * s - sC * r + sC * s)
    0 < q2 ∧ q1 ^ 2 ≤ 4 * q2 * q0 := by
  constructor
  · exact
      dual_right_boundary_slope_q2_pos
        r s rC sC hr0 hs0 hunit hrC0 hsC0 hunitC hK_nonneg hslope_pos
  · exact
      dual_right_boundary_slope_quadratic_discriminant
        r s rC sC hr0 hs0 hunit hrC0 hsC0 hunitC hK_nonneg hslope_pos

private theorem dual_right_boundary_residual_nonneg_of_slope
    (X r s rC sC : ℝ)
    (_hX_nonneg : 0 ≤ X)
    (_hX_lt_one : X < 1)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hK_nonneg : 0 ≤ s * rC - r * sC)
    (hslope_pos : 0 < s / 2 - r) :
    let N : ℝ := s + X * (s / 2 - r) - 1
    let Q : ℝ := ((1 : ℝ) - rC) / 2 + X * (rC - sC / 2)
    let D : ℝ :=
      2 *
        (sC * X + rC * ((1 : ℝ) + X / 2) -
          ((1 / 2 : ℝ) +
            (r * rC + s * sC + (s * rC - r * sC)) / 2))
    0 ≤ s * X * Q - sC * ((1 : ℝ) - X) * N - sC * ((1 : ℝ) - X) * D := by
  let q2 : ℝ := rC * sC + rC * s - sC * r + 2 * sC ^ 2
  let q1 : ℝ :=
    -2 * sC + s / 2 + rC * sC - rC * s / 2 + sC * r + sC * s / 2 -
      2 * sC ^ 2 - rC * sC * r - rC * sC * s + sC ^ 2 * r - sC ^ 2 * s
  let q0 : ℝ :=
    sC * (2 - 2 * rC - s + rC * r + rC * s - sC * r + sC * s)
  have hcert :
      0 < q2 ∧ q1 ^ 2 ≤ 4 * q2 * q0 := by
    dsimp [q2, q1, q0]
    exact
      dual_right_boundary_slope_quadratic_certificate
        r s rC sC hr0 hs0 hunit hrC0 hsC0 hunitC hK_nonneg hslope_pos
  have hquad : 0 ≤ q2 * X ^ 2 + q1 * X + q0 :=
    quadratic_nonneg_of_discriminant q2 q1 q0 X hcert.1 hcert.2
  dsimp [q2, q1, q0] at hquad
  dsimp
  have hid :
      s * X * (((1 : ℝ) - rC) / 2 + X * (rC - sC / 2)) -
          sC * ((1 : ℝ) - X) * (s + X * (s / 2 - r) - 1) -
            sC * ((1 : ℝ) - X) *
              (2 *
                (sC * X + rC * ((1 : ℝ) + X / 2) -
                  ((1 / 2 : ℝ) +
                    (r * rC + s * sC + (s * rC - r * sC)) / 2))) =
        (rC * sC + rC * s - sC * r + 2 * sC ^ 2) * X ^ 2 +
          (-2 * sC + s / 2 + rC * sC - rC * s / 2 + sC * r + sC * s / 2 -
            2 * sC ^ 2 - rC * sC * r - rC * sC * s + sC ^ 2 * r -
              sC ^ 2 * s) * X +
            sC * (2 - 2 * rC - s + rC * r + rC * s - sC * r + sC * s) := by
    ring
  rw [hid]
  exact hquad

private theorem dual_right_boundary_residual_nonneg_of_N_pos
    (X r s rC sC : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hX_lt_one : X < 1)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hK_nonneg : 0 ≤ s * rC - r * sC)
    (hN_pos : 0 < s + X * (s / 2 - r) - 1) :
    let N : ℝ := s + X * (s / 2 - r) - 1
    let Q : ℝ := ((1 : ℝ) - rC) / 2 + X * (rC - sC / 2)
    let D : ℝ :=
      2 *
        (sC * X + rC * ((1 : ℝ) + X / 2) -
          ((1 / 2 : ℝ) +
            (r * rC + s * sC + (s * rC - r * sC)) / 2))
    0 ≤ s * X * Q - sC * ((1 : ℝ) - X) * N - sC * ((1 : ℝ) - X) * D := by
  have hs_le_one : s ≤ 1 := by
    nlinarith [hunit, hs0, sq_nonneg r, sq_nonneg (s - 1)]
  have hslope_pos : 0 < s / 2 - r := by
    by_contra hnot
    have hslope_nonpos : s / 2 - r ≤ 0 := le_of_not_gt hnot
    have hprod_nonpos : X * (s / 2 - r) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hX_nonneg hslope_nonpos
    nlinarith
  exact
    dual_right_boundary_residual_nonneg_of_slope
      X r s rC sC hX_nonneg hX_lt_one hr0 hs0 hunit hrC0 hsC0 hunitC
      hK_nonneg hslope_pos

private theorem dual_right_boundary_margin_K_nonneg_of_N_pos
    (X r s rC sC : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hX_lt_one : X < 1)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hK_nonneg : 0 ≤ s * rC - r * sC)
    (hsep :
      (1 / 2 : ℝ) + (r * rC + s * sC + (s * rC - r * sC)) / 2 ≤
        sC * X + rC * ((1 : ℝ) + X / 2))
    (hN_pos : 0 < s + X * (s / 2 - r) - 1) :
    sC * ((1 : ℝ) - X) * (s + X * (s / 2 - r) - 1) ≤
      s * X * (((1 : ℝ) - rC) / 2 + X * (rC - sC / 2)) := by
  let N : ℝ := s + X * (s / 2 - r) - 1
  let Q : ℝ := ((1 : ℝ) - rC) / 2 + X * (rC - sC / 2)
  let D : ℝ :=
    2 *
      (sC * X + rC * ((1 : ℝ) + X / 2) -
        ((1 / 2 : ℝ) +
          (r * rC + s * sC + (s * rC - r * sC)) / 2))
  have hD_nonneg : 0 ≤ D := by
    dsimp [D]
    linarith
  have hone_minus_X_nonneg : 0 ≤ (1 : ℝ) - X := by linarith
  have hscale_nonneg : 0 ≤ sC * ((1 : ℝ) - X) * D := by
    exact mul_nonneg (mul_nonneg hsC0 hone_minus_X_nonneg) hD_nonneg
  have hresid :
      0 ≤ s * X * Q - sC * ((1 : ℝ) - X) * N -
        sC * ((1 : ℝ) - X) * D := by
    dsimp [N, Q, D]
    exact
      dual_right_boundary_residual_nonneg_of_N_pos
        X r s rC sC hX_nonneg hX_lt_one hr0 hs0 hunit hrC0 hsC0 hunitC
        hK_nonneg hN_pos
  dsimp [N, Q] at hresid hscale_nonneg ⊢
  linarith

private theorem dual_right_boundary_margin_K_nonneg
    (X r s rC sC : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hX_lt_one : X < 1)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hK_nonneg : 0 ≤ s * rC - r * sC)
    (hsep :
      (1 / 2 : ℝ) + (r * rC + s * sC + (s * rC - r * sC)) / 2 ≤
        sC * X + rC * ((1 : ℝ) + X / 2)) :
    sC * ((1 : ℝ) - X) * (s + X * (s / 2 - r) - 1) ≤
      s * X * (((1 : ℝ) - rC) / 2 + X * (rC - sC / 2)) := by
  let N : ℝ := s + X * (s / 2 - r) - 1
  let Q : ℝ := ((1 : ℝ) - rC) / 2 + X * (rC - sC / 2)
  have hQ_nonneg : 0 ≤ Q := by
    dsimp [Q]
    exact dual_right_boundary_Q_nonneg X rC sC hX_nonneg hX_lt_one hrC0 hsC0 hunitC
  by_cases hN_nonpos : N ≤ 0
  · have hone_minus_X_nonneg : 0 ≤ (1 : ℝ) - X := by linarith
    have hlhs_nonpos : sC * ((1 : ℝ) - X) * N ≤ 0 := by
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hsC0 hone_minus_X_nonneg) hN_nonpos
    have hrhs_nonneg : 0 ≤ s * X * Q := by
      exact mul_nonneg (mul_nonneg hs0 hX_nonneg) hQ_nonneg
    dsimp [N, Q] at hlhs_nonpos hrhs_nonneg
    linarith
  · have hN_pos : 0 < N := lt_of_not_ge hN_nonpos
    exact
      dual_right_boundary_margin_K_nonneg_of_N_pos
        X r s rC sC hX_nonneg hX_lt_one hr0 hs0 hunit hrC0 hsC0 hunitC
        hK_nonneg hsep (by simpa [N] using hN_pos)

/-- Move the signed SAT inequality to the support boundary
`Y = 1 + X / 2` before applying the pure boundary-margin certificate. -/
private theorem dual_right_boundary_margin_K_nonneg_from_original
    (X Y r s rC sC : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hnarrow : X + Y / 2 < 1)
    (hY_large : (1 : ℝ) ≤ Y)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hD_pos : 0 < (1 : ℝ) - Y + X / 2)
    (hK_nonneg : 0 ≤ s * rC - r * sC)
    (hsep :
      (1 / 2 : ℝ) + (r * rC + s * sC + (s * rC - r * sC)) / 2 ≤
        sC * X + rC * Y) :
    sC * ((1 : ℝ) - X) * (s + X * (s / 2 - r) - 1) ≤
      s * X * (((1 : ℝ) - rC) / 2 + X * (rC - sC / 2)) := by
  have hX_lt_one : X < 1 := by linarith
  have hY_boundary : Y < (1 : ℝ) + X / 2 := by
    linarith
  have hsep_boundary :
      (1 / 2 : ℝ) + (r * rC + s * sC + (s * rC - r * sC)) / 2 ≤
        sC * X + rC * ((1 : ℝ) + X / 2) := by
    have hY_le_boundary : Y ≤ (1 : ℝ) + X / 2 := le_of_lt hY_boundary
    have hrCY_le : rC * Y ≤ rC * ((1 : ℝ) + X / 2) :=
      mul_le_mul_of_nonneg_left hY_le_boundary hrC0
    linarith
  exact
    dual_right_boundary_margin_K_nonneg
      X r s rC sC hX_nonneg hX_lt_one hr0 hs0 hunit hrC0 hsC0 hunitC
      hK_nonneg hsep_boundary

private theorem dual_right_K_nonpos_rC_le_r
    (r s rC sC : ℝ)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (_hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hK_nonpos : s * rC - r * sC ≤ 0) :
    rC ≤ r := by
  by_contra hnot
  have hr_lt : r < rC := lt_of_not_ge hnot
  have hrC_pos : 0 < rC := lt_of_le_of_lt hr0 hr_lt
  have hr_sq_lt : r ^ 2 < rC ^ 2 := by
    have hprod_pos : 0 < (rC - r) * (rC + r) := by
      exact mul_pos (sub_pos.mpr hr_lt) (by positivity)
    nlinarith
  have hsC_sq_lt : sC ^ 2 < s ^ 2 := by nlinarith
  have hsC_lt_s : sC < s := by
    by_contra hs_not
    have hs_le_sC : s ≤ sC := le_of_not_gt hs_not
    have hs_sq_le : s ^ 2 ≤ sC ^ 2 := by
      have hprod_nonneg : 0 ≤ (sC - s) * (sC + s) := by
        exact mul_nonneg (sub_nonneg.mpr hs_le_sC) (add_nonneg hsC0 hs0)
      nlinarith
    nlinarith
  have hs_pos : 0 < s := lt_of_le_of_lt hsC0 hsC_lt_s
  have hleft_le : r * sC ≤ r * s :=
    mul_le_mul_of_nonneg_left (le_of_lt hsC_lt_s) hr0
  have hright_lt : r * s < rC * s :=
    mul_lt_mul_of_pos_right hr_lt hs_pos
  have hK_pos : 0 < s * rC - r * sC := by nlinarith
  nlinarith

private theorem dual_right_K_nonpos_s_le_sC
    (r s rC sC : ℝ)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hK_nonpos : s * rC - r * sC ≤ 0) :
    s ≤ sC := by
  have hrC_le_r :=
    dual_right_K_nonpos_rC_le_r r s rC sC hr0 hs0 hunit hrC0 hsC0 hunitC
      hK_nonpos
  have hrC_sq_le : rC ^ 2 ≤ r ^ 2 := by
    have hprod_nonneg : 0 ≤ (r - rC) * (r + rC) := by
      exact mul_nonneg (sub_nonneg.mpr hrC_le_r) (add_nonneg hr0 hrC0)
    nlinarith
  by_contra hnot
  have hsC_lt_s : sC < s := lt_of_not_ge hnot
  have hsC_sq_lt : sC ^ 2 < s ^ 2 := by
    have hprod_pos : 0 < (s - sC) * (s + sC) := by
      have hs_pos : 0 < s := lt_of_le_of_lt hsC0 hsC_lt_s
      exact mul_pos (sub_pos.mpr hsC_lt_s) (add_pos_of_pos_of_nonneg hs_pos hsC0)
    nlinarith
  nlinarith

private theorem dual_right_K_nonpos_boundary_gap
    (r s rC sC : ℝ)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hK_nonpos : s * rC - r * sC ≤ 0)
    (hangle : (1 : ℝ) < 5 * s / 4 - r / 2) :
    sC / 2 + 5 * rC / 4 <
      (1 / 2 : ℝ) + (r * rC + s * sC - (s * rC - r * sC)) / 2 := by
  have hrC_le_r :=
    dual_right_K_nonpos_rC_le_r r s rC sC hr0 hs0 hunit hrC0 hsC0 hunitC
      hK_nonpos
  have hs_le_sC :=
    dual_right_K_nonpos_s_le_sC r s rC sC hr0 hs0 hunit hrC0 hsC0 hunitC
      hK_nonpos
  have hsum_ge_one : (1 : ℝ) ≤ s + r := by
    by_contra hnot
    have hsum_lt : s + r < (1 : ℝ) := lt_of_not_ge hnot
    have hsq_lt : (s + r) ^ 2 < (1 : ℝ) := by
      nlinarith [sq_pos_of_pos (sub_pos.mpr hsum_lt)]
    nlinarith [mul_nonneg hs0 hr0]
  have hcoef1 : 0 ≤ s + r - 1 := by linarith
  have hcoef2 : r - s - (5 / 2 : ℝ) ≤ 0 := by
    nlinarith [hunit, hr0, sq_nonneg (r - 1)]
  have horder_nonneg :
      0 ≤ (sC - s) * (s + r - 1) + (rC - r) * (r - s - (5 / 2 : ℝ)) := by
    exact add_nonneg
      (mul_nonneg (sub_nonneg.mpr hs_le_sC) hcoef1)
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hrC_le_r) hcoef2)
  have hangle4 : (4 : ℝ) < 5 * s - 2 * r := by nlinarith
  have hA_sq : (16 : ℝ) < (5 * s - 2 * r) ^ 2 := by
    nlinarith [sq_pos_of_pos (sub_pos.mpr hangle4)]
  have hB_lt : 2 * s + 5 * r < (4 : ℝ) := by
    by_contra hnot
    have hB_ge : (4 : ℝ) ≤ 2 * s + 5 * r := le_of_not_gt hnot
    have hB_sq : (16 : ℝ) ≤ (2 * s + 5 * r) ^ 2 := by
      nlinarith [sq_nonneg (2 * s + 5 * r - 4)]
    have hsum_sq :
        (5 * s - 2 * r) ^ 2 + (2 * s + 5 * r) ^ 2 = (29 : ℝ) := by
      nlinarith
    nlinarith
  have hbase_pos : 0 < (2 : ℝ) - s - 5 * r / 2 := by
    nlinarith
  have hgap_identity :
      ((1 / 2 : ℝ) + (r * rC + s * sC - (s * rC - r * sC)) / 2) -
          (sC / 2 + 5 * rC / 4) =
        ((2 : ℝ) - s - 5 * r / 2 +
          ((sC - s) * (s + r - 1) + (rC - r) * (r - s - (5 / 2 : ℝ)))) / 2 := by
    nlinarith
  have hgap_pos :
      0 <
        ((1 / 2 : ℝ) + (r * rC + s * sC - (s * rC - r * sC)) / 2) -
          (sC / 2 + 5 * rC / 4) := by
    rw [hgap_identity]
    positivity
  linarith

/-- Dual-right scalar bound when the SAT cross term
`K = s * rC - r * sC` is nonnegative. -/
private theorem large_vertical_nonaxis_ne_frame_sat_second_lp_core_dual_right_bound_K_nonneg
    (X Y r s rC sC : ℝ)
    (hX_nonneg : 0 ≤ X)
    (_hY_nonneg : 0 ≤ Y)
    (hnarrow : X + Y / 2 < 1)
    (hsupport : (1 : ℝ) ≤ -r * X + s * Y)
    (hY_large : (1 : ℝ) ≤ Y)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hD_pos : 0 < (1 : ℝ) - Y + X / 2)
    (hK_nonneg : 0 ≤ s * rC - r * sC)
    (hsep :
      (1 / 2 : ℝ) + (r * rC + s * sC + (s * rC - r * sC)) / 2 ≤
        sC * X + rC * Y)
    (_hdual_gt : X * rC < Y * sC) :
    sC * ((1 : ℝ) - Y + X / 2) ≤
      X * ((1 / 2 : ℝ) - rC * ((1 / 2 : ℝ) - X) - sC * (Y - 1)) := by
  have hmargin :
      sC * ((1 : ℝ) - X) * (s + X * (s / 2 - r) - 1) ≤
        s * X * (((1 : ℝ) - rC) / 2 + X * (rC - sC / 2)) :=
    dual_right_boundary_margin_K_nonneg_from_original
      X Y r s rC sC hX_nonneg hnarrow hY_large hr0 hs0 hunit hrC0 hsC0
      hunitC hD_pos hK_nonneg hsep
  exact
    dual_right_from_boundary_margin
      X Y r s rC sC hX_nonneg hnarrow hsupport hY_large hr0 hs0 hrC0 hsC0
      hD_pos hmargin

/-- Dual-right scalar bound when the SAT cross term
`K = s * rC - r * sC` is nonpositive. -/
private theorem large_vertical_nonaxis_ne_frame_sat_second_lp_core_dual_right_bound_K_nonpos
    (X Y r s rC sC : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hnarrow : X + Y / 2 < 1)
    (hsupport : (1 : ℝ) ≤ -r * X + s * Y)
    (hY_large : (1 : ℝ) ≤ Y)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hD_pos : 0 < (1 : ℝ) - Y + X / 2)
    (hK_nonpos : s * rC - r * sC ≤ 0)
    (hsep :
      (1 / 2 : ℝ) + (r * rC + s * sC - (s * rC - r * sC)) / 2 ≤
        sC * X + rC * Y)
    (_hdual_gt : X * rC < Y * sC) :
    sC * ((1 : ℝ) - Y + X / 2) ≤
      X * ((1 / 2 : ℝ) - rC * ((1 / 2 : ℝ) - X) - sC * (Y - 1)) := by
  have hX_lt_half : X < (1 / 2 : ℝ) := by nlinarith
  have hY_boundary : Y < (1 : ℝ) + X / 2 := by nlinarith
  have hsep_boundary :
      (1 / 2 : ℝ) + (r * rC + s * sC - (s * rC - r * sC)) / 2 ≤
        sC * X + rC * ((1 : ℝ) + X / 2) := by
    have hY_le_boundary : Y ≤ (1 : ℝ) + X / 2 := le_of_lt hY_boundary
    have hrCY_le : rC * Y ≤ rC * ((1 : ℝ) + X / 2) :=
      mul_le_mul_of_nonneg_left hY_le_boundary hrC0
    nlinarith
  have hs_pos : 0 < s := by
    by_contra hnot
    have hs_le : s ≤ 0 := le_of_not_gt hnot
    have hs_eq : s = 0 := le_antisymm hs_le hs0
    have hrX_nonneg : 0 ≤ r * X := mul_nonneg hr0 hX_nonneg
    nlinarith
  let W : ℝ := (1 : ℝ) - Y + X / 2
  let N : ℝ := s + X * (s / 2 - r) - 1
  have hsupport_boundary : s * W ≤ N := by
    have hsupport_nonneg : 0 ≤ -r * X + s * Y - 1 := by linarith
    have hid : -r * X + s * Y - 1 = N - s * W := by
      dsimp [N, W]
      ring
    rw [hid] at hsupport_nonneg
    linarith
  have hN_pos : 0 < N := by
    have hsW_pos : 0 < s * W := mul_pos hs_pos hD_pos
    exact lt_of_lt_of_le hsW_pos hsupport_boundary
  have hs_le_one : s ≤ 1 := by
    nlinarith [hunit, hs0, sq_nonneg (s - 1)]
  have hslope_pos : 0 < s / 2 - r := by
    by_contra hnot
    have hslope_nonpos : s / 2 - r ≤ 0 := le_of_not_gt hnot
    have hX_mul_nonpos : X * (s / 2 - r) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hX_nonneg hslope_nonpos
    dsimp [N] at hN_pos
    nlinarith
  have hangle : (1 : ℝ) < 5 * s / 4 - r / 2 := by
    have hN_lt : N < 5 * s / 4 - r / 2 - 1 := by
      dsimp [N]
      have hmul_lt : X * (s / 2 - r) < (1 / 2 : ℝ) * (s / 2 - r) :=
        mul_lt_mul_of_pos_right hX_lt_half hslope_pos
      nlinarith
    nlinarith
  have hgap :
      sC / 2 + 5 * rC / 4 <
        (1 / 2 : ℝ) + (r * rC + s * sC - (s * rC - r * sC)) / 2 :=
    dual_right_K_nonpos_boundary_gap r s rC sC hr0 hs0 hunit hrC0 hsC0 hunitC
      hK_nonpos hangle
  have hM_pos : 0 < sC + rC / 2 := by
    by_contra hnot
    have hM_nonpos : sC + rC / 2 ≤ 0 := le_of_not_gt hnot
    nlinarith
  have haxis_boundary_lt :
      sC * X + rC * ((1 : ℝ) + X / 2) < sC / 2 + 5 * rC / 4 := by
    have hscaled : X * (sC + rC / 2) < (1 / 2 : ℝ) * (sC + rC / 2) :=
      mul_lt_mul_of_pos_right hX_lt_half hM_pos
    nlinarith
  have hsat_lt :
      sC * X + rC * ((1 : ℝ) + X / 2) <
        (1 / 2 : ℝ) + (r * rC + s * sC - (s * rC - r * sC)) / 2 :=
    lt_trans haxis_boundary_lt hgap
  exact False.elim ((not_lt_of_ge hsep_boundary) hsat_lt)

/-- Dual-right scalar bound for the second separating-axis LP core.

With `D = 1 - Y + X / 2` and
`B = 1/2 - rC * (1/2 - X) - sC * (Y - 1)`, this is the right-branch analogue
of the closed dual-left bound.  Unlike the left bound, numerical search shows
that the simplified statement without the `S_B` support and SAT lower bound is
false, so those hypotheses are retained here. -/
theorem large_vertical_nonaxis_ne_frame_sat_second_lp_core_dual_right_bound
    (X Y r s rC sC : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hnarrow : X + Y / 2 < 1)
    (hsupport : (1 : ℝ) ≤ -r * X + s * Y)
    (hY_large : (1 : ℝ) ≤ Y)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hD_pos : 0 < (1 : ℝ) - Y + X / 2)
    (hsep :
      (1 / 2 : ℝ) + (r * rC + s * sC + |s * rC - r * sC|) / 2 ≤
        sC * X + rC * Y)
    (hdual_gt : X * rC < Y * sC) :
    sC * ((1 : ℝ) - Y + X / 2) ≤
      X * ((1 / 2 : ℝ) - rC * ((1 / 2 : ℝ) - X) - sC * (Y - 1)) := by
  by_cases hK_nonneg : 0 ≤ s * rC - r * sC
  · have hsep_signed :
        (1 / 2 : ℝ) + (r * rC + s * sC + (s * rC - r * sC)) / 2 ≤
          sC * X + rC * Y := by
      simpa [abs_of_nonneg hK_nonneg] using hsep
    exact
      large_vertical_nonaxis_ne_frame_sat_second_lp_core_dual_right_bound_K_nonneg
        X Y r s rC sC hX_nonneg hY_nonneg hnarrow hsupport hY_large
        hr0 hs0 hunit hrC0 hsC0 hunitC hD_pos hK_nonneg hsep_signed hdual_gt
  · have hK_nonpos : s * rC - r * sC ≤ 0 := le_of_not_ge hK_nonneg
    have hsep_signed :
        (1 / 2 : ℝ) + (r * rC + s * sC - (s * rC - r * sC)) / 2 ≤
          sC * X + rC * Y := by
      have hsep' :
          (1 / 2 : ℝ) + (r * rC + s * sC + (r * sC - s * rC)) / 2 ≤
            sC * X + rC * Y := by
        simpa [abs_of_nonpos hK_nonpos] using hsep
      have heq :
          (1 / 2 : ℝ) + (r * rC + s * sC + (r * sC - s * rC)) / 2 =
            (1 / 2 : ℝ) + (r * rC + s * sC - (s * rC - r * sC)) / 2 := by
        ring
      rwa [← heq]
    exact
      large_vertical_nonaxis_ne_frame_sat_second_lp_core_dual_right_bound_K_nonpos
        X Y r s rC sC hX_nonneg hY_nonneg hnarrow hsupport hY_large
        hr0 hs0 hunit hrC0 hsC0 hunitC hD_pos hK_nonpos hsep_signed hdual_gt

/-- Once the dual-right scalar bound is known, the remaining contradiction is
the LP monotonicity step using the `X/sC` weight. -/
theorem large_vertical_nonaxis_ne_frame_sat_second_lp_core_dual_right_lp_contradiction
    (X Y rC sC u v : ℝ)
    (hX_nonneg : 0 ≤ X)
    (_hY_nonneg : 0 ≤ Y)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hu_nonneg : 0 ≤ u)
    (hoblique_uv :
      (1 / 2 : ℝ) ≤
        rC * ((1 / 2 : ℝ) - X + u) + sC * (Y - 1 + v))
    (hdeficit : Y * u + X * v < (1 : ℝ) - Y + X / 2)
    (hdual_gt : X * rC < Y * sC)
    (hbound :
      sC * ((1 : ℝ) - Y + X / 2) ≤
        X * ((1 / 2 : ℝ) - rC * ((1 / 2 : ℝ) - X) - sC * (Y - 1))) :
    False := by
  have hsC_pos : 0 < sC := by
    by_contra hnot
    have hsC_le : sC ≤ 0 := le_of_not_gt hnot
    have hsC_eq : sC = 0 := le_antisymm hsC_le hsC0
    have hXrC_nonneg : 0 ≤ X * rC := mul_nonneg hX_nonneg hrC0
    nlinarith
  have hB_le :
      (1 / 2 : ℝ) - rC * ((1 / 2 : ℝ) - X) - sC * (Y - 1) ≤
        rC * u + sC * v := by
    nlinarith [hoblique_uv]
  have hXB_le :
      X * ((1 / 2 : ℝ) - rC * ((1 / 2 : ℝ) - X) - sC * (Y - 1)) ≤
        X * (rC * u + sC * v) :=
    mul_le_mul_of_nonneg_left hB_le hX_nonneg
  have hdual_weight :
      X * (rC * u + sC * v) ≤ sC * (Y * u + X * v) := by
    have hdual_u : X * rC * u ≤ Y * sC * u :=
      mul_le_mul_of_nonneg_right (le_of_lt hdual_gt) hu_nonneg
    nlinarith
  have hlower :
      sC * ((1 : ℝ) - Y + X / 2) ≤ sC * (Y * u + X * v) := by
    calc
      sC * ((1 : ℝ) - Y + X / 2) ≤
          X * ((1 / 2 : ℝ) - rC * ((1 / 2 : ℝ) - X) - sC * (Y - 1)) := hbound
      _ ≤ X * (rC * u + sC * v) := hXB_le
      _ ≤ sC * (Y * u + X * v) := hdual_weight
  have hupper :
      sC * (Y * u + X * v) < sC * ((1 : ℝ) - Y + X / 2) :=
    mul_lt_mul_of_pos_left hdeficit hsC_pos
  exact (not_lt_of_ge hlower) hupper

end CenterAreaLemma
