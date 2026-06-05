import CenterAreaLemma.Traps.LocalPrepared

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

/-- Bounded-quadrant algebra for the vertical separating-axis core. -/
theorem large_vertical_axis_oblique_vertical_bounded_core
    (u v r s : ℝ)
    (hu0 : 0 ≤ u)
    (hv0 : 0 ≤ v)
    (hu_le_half : u ≤ (1 / 2 : ℝ))
    (hv_le_half : v ≤ (1 / 2 : ℝ))
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (_hcorner : (1 / 2 : ℝ) ^ 2 ≤ u ^ 2 + v ^ 2)
    (hoblique : (1 / 2 : ℝ) ≤ r * u + s * v) :
    (1 / 2 : ℝ) ≤
      ((1 / 2 : ℝ) + u) * ((r + s) / 2) + v * ((1 / 2 : ℝ) - u) := by
  have hs_le_one : s ≤ 1 := by
    nlinarith [hunit_rs, sq_nonneg r, sq_nonneg (s - 1)]
  let C : ℝ := (1 / 4 : ℝ) + u / 2 - v
  have hr_coeff_nonneg : 0 ≤ (1 / 4 : ℝ) - u / 2 := by
    linarith
  have hvr_coeff_nonneg : 0 ≤ (1 / 2 : ℝ) - u := by
    linarith
  have hterm_r_nonneg : 0 ≤ r * ((1 / 4 : ℝ) - u / 2) :=
    mul_nonneg hr0 hr_coeff_nonneg
  have hterm_v_nonneg : 0 ≤ v * ((1 / 2 : ℝ) - u) :=
    mul_nonneg hv0 hvr_coeff_nonneg
  have hK_ge_dot :
      r * u + s * v ≤
        ((1 / 2 : ℝ) + u) * ((r + s) / 2) + v * ((1 / 2 : ℝ) - u) := by
    by_cases hC_nonneg : 0 ≤ C
    · have hterm_s_nonneg : 0 ≤ s * C := mul_nonneg hs0 hC_nonneg
      dsimp [C] at hterm_s_nonneg ⊢
      nlinarith
    · have hC_nonpos : C ≤ 0 := le_of_not_ge hC_nonneg
      have hC_le_sC : C ≤ s * C := by
        simpa [mul_comm] using mul_le_mul_of_nonpos_right hs_le_one hC_nonpos
      have hC_plus_v_nonneg : 0 ≤ C + v * ((1 / 2 : ℝ) - u) := by
        dsimp [C]
        nlinarith
      dsimp [C] at hC_le_sC hC_plus_v_nonneg ⊢
      nlinarith
  exact le_trans hoblique hK_ge_dot

/-- Scalar core of the vertical separating-axis case.  Here
`u = γ - 1/2`, `v = ζ - 1/2`, and `t = -η`. -/
theorem large_vertical_axis_oblique_vertical_core
    (u v t r s : ℝ)
    (hu0 : 0 ≤ u)
    (hv0 : 0 ≤ v)
    (ht0 : 0 ≤ t)
    (_ht_le_half : t ≤ (1 / 2 : ℝ))
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hcorner : (1 / 2 : ℝ) ^ 2 ≤ u ^ 2 + v ^ 2)
    (hoblique : (1 / 2 : ℝ) ≤ r * u + s * v)
    (hvertical : (1 / 2 : ℝ) + (r + s) / 2 ≤ (1 / 2 : ℝ) + v + t) :
    (1 : ℝ) ≤ (1 / 2 : ℝ) + v + ((1 / 2 : ℝ) + u) * t := by
  have hrs_ge_one : (1 : ℝ) ≤ r + s :=
    nonnegative_unit_sum_ge_one r s hr0 hs0 hunit_rs
  have hcoef_nonneg : 0 ≤ (1 / 2 : ℝ) + u := by linarith
  by_cases hu_half : (1 / 2 : ℝ) ≤ u
  · have hv_t_ge_half : (1 / 2 : ℝ) ≤ v + t := by
      linarith
    have ht_le_coef_t : t ≤ ((1 / 2 : ℝ) + u) * t := by
      have hcoef_ge_one : (1 : ℝ) ≤ (1 / 2 : ℝ) + u := by linarith
      simpa using mul_le_mul_of_nonneg_right hcoef_ge_one ht0
    nlinarith
  · by_cases hv_half : (1 / 2 : ℝ) ≤ v
    · have hnonneg_term : 0 ≤ ((1 / 2 : ℝ) + u) * t :=
        mul_nonneg hcoef_nonneg ht0
      linarith
    · have hu_lt_half : u < (1 / 2 : ℝ) := lt_of_not_ge hu_half
      have hv_lt_half : v < (1 / 2 : ℝ) := lt_of_not_ge hv_half
      have ht_lower : (r + s) / 2 - v ≤ t := by
        linarith
      have hterm_lower :
          ((1 / 2 : ℝ) + u) * ((r + s) / 2 - v) ≤
            ((1 / 2 : ℝ) + u) * t :=
        mul_le_mul_of_nonneg_left ht_lower hcoef_nonneg
      have hK :
          (1 / 2 : ℝ) ≤
            ((1 / 2 : ℝ) + u) * ((r + s) / 2) + v * ((1 / 2 : ℝ) - u) := by
        exact large_vertical_axis_oblique_vertical_bounded_core
          u v r s hu0 hv0 (le_of_lt hu_lt_half) (le_of_lt hv_lt_half)
          hr0 hs0 hunit_rs hcorner hoblique
      nlinarith

/-- Scalar obligation for the nonnegative sign of the first oblique separating
axis in the large-vertical axis branch. -/
theorem large_vertical_axis_oblique_sep_first_nonneg_contradiction
    (β η γ ζ r s : ℝ)
    (_hdet_pos : 0 < β * ζ - η * γ)
    (hdet_lt : β * ζ - η * γ < 1)
    (hβ : 1 ≤ β)
    (hη_lower : -(1 / 2 : ℝ) ≤ η)
    (hη_upper : η ≤ 0)
    (hγ : (1 / 2 : ℝ) ≤ γ)
    (hζ : (1 / 2 : ℝ) ≤ ζ)
    (hcorner :
      (1 / 2 : ℝ) ^ 2 ≤ (γ - (1 / 2 : ℝ)) ^ 2 + (ζ - (1 / 2 : ℝ)) ^ 2)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hoblique :
      (1 / 2 : ℝ) ≤ r * (γ - (1 / 2 : ℝ)) + s * (ζ - (1 / 2 : ℝ)))
    (hY_large : (1 : ℝ) ≤ ζ - η)
    (hsep :
      (1 / 2 : ℝ) + (r + s) / 2 ≤ s * (ζ - η) - r * (β - γ)) :
    False := by
  let X : ℝ := β - γ
  let Y : ℝ := ζ - η
  let u : ℝ := γ - (1 / 2 : ℝ)
  let v : ℝ := ζ - (1 / 2 : ℝ)
  let t : ℝ := -η
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hv0 : 0 ≤ v := by dsimp [v]; linarith
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht_le_half : t ≤ (1 / 2 : ℝ) := by dsimp [t]; linarith
  have hY_ge_one : (1 : ℝ) ≤ Y := by
    simpa [Y] using hY_large
  have hY_nonneg : 0 ≤ Y := by linarith
  have hζ_nonneg : 0 ≤ ζ := by linarith
  have hX_lower : (1 / 2 : ℝ) - u ≤ X := by
    dsimp [X, u]
    linarith
  have hdet_decomp : β * ζ - η * γ = ζ * X + γ * Y := by
    change β * ζ - η * γ = ζ * (β - γ) + γ * (ζ - η)
    ring
  have hdet_ge_base :
      (1 / 2 : ℝ) + v + ((1 / 2 : ℝ) + u) * t ≤ β * ζ - η * γ := by
    have hζX_lower : ζ * ((1 / 2 : ℝ) - u) ≤ ζ * X :=
      mul_le_mul_of_nonneg_left hX_lower hζ_nonneg
    rw [hdet_decomp]
    dsimp [X, Y, u, v, t] at hζX_lower ⊢
    nlinarith
  by_cases hu_half : (1 / 2 : ℝ) ≤ u
  · have hcoef_ge_one : (1 : ℝ) ≤ (1 / 2 : ℝ) + u := by
      linarith
    have ht_le_coef_t : t ≤ ((1 / 2 : ℝ) + u) * t := by
      simpa using mul_le_mul_of_nonneg_right hcoef_ge_one ht0
    have hv_t_ge_half : (1 / 2 : ℝ) ≤ v + t := by
      dsimp [v, t]
      linarith
    have hbase_ge_one :
        (1 : ℝ) ≤ (1 / 2 : ℝ) + v + ((1 / 2 : ℝ) + u) * t := by
      nlinarith
    exact not_lt_of_ge (le_trans hbase_ge_one hdet_ge_base) hdet_lt
  · by_cases hv_half : (1 / 2 : ℝ) ≤ v
    · have hcoef_nonneg : 0 ≤ (1 / 2 : ℝ) + u := by
        linarith
      have hnonneg_term : 0 ≤ ((1 / 2 : ℝ) + u) * t :=
        mul_nonneg hcoef_nonneg ht0
      have hbase_ge_one :
          (1 : ℝ) ≤ (1 / 2 : ℝ) + v + ((1 / 2 : ℝ) + u) * t := by
        linarith
      exact not_lt_of_ge (le_trans hbase_ge_one hdet_ge_base) hdet_lt
    · have hu_lt_half : u < (1 / 2 : ℝ) := lt_of_not_ge hu_half
      have hv_lt_half : v < (1 / 2 : ℝ) := lt_of_not_ge hv_half
      have hX_nonneg : 0 ≤ X := by
        dsimp [X, u] at hu_lt_half ⊢
        linarith
      have hrX_nonneg : 0 ≤ r * X := mul_nonneg hr0 hX_nonneg
      have hsep_sY : (1 / 2 : ℝ) + (r + s) / 2 ≤ s * Y := by
        dsimp [Y, X] at hsep ⊢
        nlinarith
      have hs_le_one : s ≤ 1 := by
        nlinarith [hunit_rs, sq_nonneg r, sq_nonneg (s - 1)]
      have hsY_le_Y : s * Y ≤ Y := by
        simpa using mul_le_mul_of_nonneg_right hs_le_one hY_nonneg
      have hvertical :
          (1 / 2 : ℝ) + (r + s) / 2 ≤ (1 / 2 : ℝ) + v + t := by
        dsimp [Y, v, t] at hsep_sY hsY_le_Y ⊢
        linarith
      have hcorner' : (1 / 2 : ℝ) ^ 2 ≤ u ^ 2 + v ^ 2 := by
        simpa [u, v] using hcorner
      have hoblique' : (1 / 2 : ℝ) ≤ r * u + s * v := by
        simpa [u, v] using hoblique
      have hcore := large_vertical_axis_oblique_vertical_core
        u v t r s hu0 hv0 ht0 ht_le_half hr0 hs0 hunit_rs hcorner'
        hoblique' hvertical
      exact not_lt_of_ge (le_trans hcore hdet_ge_base) hdet_lt

theorem large_vertical_axis_oblique_sep_first_nonpos_contradiction
    (β η γ ζ r s : ℝ)
    (_hdet_pos : 0 < β * ζ - η * γ)
    (hdet_lt : β * ζ - η * γ < 1)
    (hβ : 1 ≤ β)
    (_hη_lower : -(1 / 2 : ℝ) ≤ η)
    (hη_upper : η ≤ 0)
    (hγ : (1 / 2 : ℝ) ≤ γ)
    (hζ : (1 / 2 : ℝ) ≤ ζ)
    (_hcorner :
      (1 / 2 : ℝ) ^ 2 ≤ (γ - (1 / 2 : ℝ)) ^ 2 + (ζ - (1 / 2 : ℝ)) ^ 2)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (_hoblique :
      (1 / 2 : ℝ) ≤ r * (γ - (1 / 2 : ℝ)) + s * (ζ - (1 / 2 : ℝ)))
    (hY_large : (1 : ℝ) ≤ ζ - η)
    (hsep :
      (1 / 2 : ℝ) + (r + s) / 2 ≤ -(s * (ζ - η) - r * (β - γ))) :
    False := by
  let X : ℝ := β - γ
  let Y : ℝ := ζ - η
  have hY_ge_one : (1 : ℝ) ≤ Y := by
    simpa [Y] using hY_large
  have hY_nonneg : 0 ≤ Y := by linarith
  have hζ_nonneg : 0 ≤ ζ := by linarith
  have hγ_nonneg : 0 ≤ γ := by linarith
  have hr_le_one : r ≤ 1 := by
    nlinarith [hunit_rs, sq_nonneg s, sq_nonneg (r - 1)]
  have hsep' : (1 / 2 : ℝ) + (r + s) / 2 + s * Y ≤ r * X := by
    dsimp [X, Y]
    linarith
  have hdet_decomp : β * ζ - η * γ = ζ * X + γ * Y := by
    change β * ζ - η * γ = ζ * (β - γ) + γ * (ζ - η)
    ring
  by_cases hr_eq_zero : r = 0
  · subst r
    nlinarith [hsep, hY_large, hs0]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_eq_zero)
    have hleft :
        ζ * ((1 / 2 : ℝ) + (r + s) / 2 + s * Y) ≤ ζ * (r * X) :=
      mul_le_mul_of_nonneg_left hsep' hζ_nonneg
    have hdet_r_ge :
        r ≤ r * (β * ζ - η * γ) := by
      rw [hdet_decomp]
      nlinarith
    have hdet_ge_one : (1 : ℝ) ≤ β * ζ - η * γ := by
      nlinarith
    nlinarith

theorem large_vertical_axis_oblique_sep_first_contradiction
    (β η γ ζ r s : ℝ)
    (hdet_pos : 0 < β * ζ - η * γ)
    (hdet_lt : β * ζ - η * γ < 1)
    (hβ : 1 ≤ β)
    (hη_lower : -(1 / 2 : ℝ) ≤ η)
    (hη_upper : η ≤ 0)
    (hγ : (1 / 2 : ℝ) ≤ γ)
    (hζ : (1 / 2 : ℝ) ≤ ζ)
    (hcorner :
      (1 / 2 : ℝ) ^ 2 ≤ (γ - (1 / 2 : ℝ)) ^ 2 + (ζ - (1 / 2 : ℝ)) ^ 2)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hoblique :
      (1 / 2 : ℝ) ≤ r * (γ - (1 / 2 : ℝ)) + s * (ζ - (1 / 2 : ℝ)))
    (hY_large : (1 : ℝ) ≤ ζ - η)
    (hsep :
      (1 / 2 : ℝ) + (r + s) / 2 ≤ |s * (ζ - η) - r * (β - γ)|) :
    False := by
  by_cases hA_nonneg : 0 ≤ s * (ζ - η) - r * (β - γ)
  · have hsep' :
        (1 / 2 : ℝ) + (r + s) / 2 ≤ s * (ζ - η) - r * (β - γ) := by
      simpa [abs_of_nonneg hA_nonneg] using hsep
    exact large_vertical_axis_oblique_sep_first_nonneg_contradiction
      β η γ ζ r s hdet_pos hdet_lt hβ hη_lower hη_upper hγ hζ hcorner
      hr0 hs0 hunit_rs hoblique hY_large hsep'
  · have hA_neg : s * (ζ - η) - r * (β - γ) < 0 := lt_of_not_ge hA_nonneg
    have hsep' :
        (1 / 2 : ℝ) + (r + s) / 2 ≤ -(s * (ζ - η) - r * (β - γ)) := by
      simpa [abs_of_neg hA_neg] using hsep
    exact large_vertical_axis_oblique_sep_first_nonpos_contradiction
      β η γ ζ r s hdet_pos hdet_lt hβ hη_lower hη_upper hγ hζ hcorner
      hr0 hs0 hunit_rs hoblique hY_large hsep'

theorem large_vertical_axis_oblique_sep_horizontal_contradiction
    (β η γ ζ r s : ℝ)
    (_hdet_pos : 0 < β * ζ - η * γ)
    (hdet_lt : β * ζ - η * γ < 1)
    (hβ : 1 ≤ β)
    (_hη_lower : -(1 / 2 : ℝ) ≤ η)
    (hη_upper : η ≤ 0)
    (hγ : (1 / 2 : ℝ) ≤ γ)
    (hζ : (1 / 2 : ℝ) ≤ ζ)
    (_hcorner :
      (1 / 2 : ℝ) ^ 2 ≤ (γ - (1 / 2 : ℝ)) ^ 2 + (ζ - (1 / 2 : ℝ)) ^ 2)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (_hoblique :
      (1 / 2 : ℝ) ≤ r * (γ - (1 / 2 : ℝ)) + s * (ζ - (1 / 2 : ℝ)))
    (hY_large : (1 : ℝ) ≤ ζ - η)
    (hsep : (1 / 2 : ℝ) + (r + s) / 2 ≤ |β - γ|) :
    False := by
  have hrs_ge_one : (1 : ℝ) ≤ r + s :=
    nonnegative_unit_sum_ge_one r s hr0 hs0 hunit_rs
  have hL_ge_one : (1 : ℝ) ≤ (1 / 2 : ℝ) + (r + s) / 2 := by
    linarith
  by_cases hX_nonneg : 0 ≤ β - γ
  · have hX_ge_one : (1 : ℝ) ≤ β - γ := by
      have hsep' : (1 / 2 : ℝ) + (r + s) / 2 ≤ β - γ := by
        simpa [abs_of_nonneg hX_nonneg] using hsep
      exact le_trans hL_ge_one hsep'
    have hY_nonneg : 0 ≤ ζ - η := by linarith
    have hterm1 : (1 / 2 : ℝ) ≤ ζ * (β - γ) := by
      have hprod : 0 ≤ (ζ - (1 / 2 : ℝ)) * ((β - γ) - 1) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    have hterm2 : (1 / 2 : ℝ) ≤ γ * (ζ - η) := by
      have hprod : 0 ≤ (γ - (1 / 2 : ℝ)) * ((ζ - η) - 1) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    have hdet_decomp : β * ζ - η * γ = ζ * (β - γ) + γ * (ζ - η) := by
      ring
    nlinarith
  · have hX_neg : β - γ < 0 := lt_of_not_ge hX_nonneg
    have hgamma_sub_beta_ge_one : (1 : ℝ) ≤ γ - β := by
      have hsep' : (1 / 2 : ℝ) + (r + s) / 2 ≤ -(β - γ) := by
        simpa [abs_of_neg hX_neg] using hsep
      linarith
    have hγ_ge_two : (2 : ℝ) ≤ γ := by
      linarith
    have hnegη_nonneg : 0 ≤ -η := by
      linarith
    have hζ_nonneg : 0 ≤ ζ := by
      linarith
    have hβζ_ge_ζ : ζ ≤ β * ζ := by
      have hprod : 0 ≤ (β - 1) * ζ := mul_nonneg (by linarith) hζ_nonneg
      nlinarith
    have hγη_ge : (2 : ℝ) * (-η) ≤ γ * (-η) := by
      have hprod : 0 ≤ (γ - 2) * (-η) := mul_nonneg (by linarith) hnegη_nonneg
      nlinarith
    have hζ_two_negη_ge_one : (1 : ℝ) ≤ ζ + 2 * (-η) := by
      nlinarith
    nlinarith

theorem large_vertical_axis_oblique_sep_second_nonpos_contradiction
    (β η γ ζ r s : ℝ)
    (_hdet_pos : 0 < β * ζ - η * γ)
    (hdet_lt : β * ζ - η * γ < 1)
    (hβ : 1 ≤ β)
    (_hη_lower : -(1 / 2 : ℝ) ≤ η)
    (hη_upper : η ≤ 0)
    (_hγ : (1 / 2 : ℝ) ≤ γ)
    (hζ : (1 / 2 : ℝ) ≤ ζ)
    (_hcorner :
      (1 / 2 : ℝ) ^ 2 ≤ (γ - (1 / 2 : ℝ)) ^ 2 + (ζ - (1 / 2 : ℝ)) ^ 2)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (_hunit_rs : r ^ 2 + s ^ 2 = 1)
    (_hoblique :
      (1 / 2 : ℝ) ≤ r * (γ - (1 / 2 : ℝ)) + s * (ζ - (1 / 2 : ℝ)))
    (hY_large : (1 : ℝ) ≤ ζ - η)
    (hsep :
      (1 / 2 : ℝ) + (r + s) / 2 ≤ -(s * (β - γ) + r * (ζ - η))) :
    False := by
  let X : ℝ := β - γ
  let Y : ℝ := ζ - η
  let u : ℝ := γ - (1 / 2 : ℝ)
  let v : ℝ := ζ - (1 / 2 : ℝ)
  let t : ℝ := -η
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have hY_ge_one : (1 : ℝ) ≤ Y := by
    simpa [Y] using hY_large
  have hY_nonneg : 0 ≤ Y := by linarith
  have hζ_nonneg : 0 ≤ ζ := by linarith
  have hX_lower : (1 / 2 : ℝ) - u ≤ X := by
    dsimp [X, u]
    linarith
  have hdet_decomp : β * ζ - η * γ = ζ * X + γ * Y := by
    change β * ζ - η * γ = ζ * (β - γ) + γ * (ζ - η)
    ring
  have hdet_ge_base :
      (1 / 2 : ℝ) + v + ((1 / 2 : ℝ) + u) * t ≤ β * ζ - η * γ := by
    have hζX_lower : ζ * ((1 / 2 : ℝ) - u) ≤ ζ * X :=
      mul_le_mul_of_nonneg_left hX_lower hζ_nonneg
    rw [hdet_decomp]
    dsimp [X, Y, u, v, t] at hζX_lower ⊢
    nlinarith
  have hL_pos : 0 < (1 / 2 : ℝ) + (r + s) / 2 := by
    nlinarith [hr0, hs0]
  have hX_neg : X < 0 := by
    by_contra hnot
    have hX_nonneg : 0 ≤ X := le_of_not_gt hnot
    have hsX_nonneg : 0 ≤ s * X := mul_nonneg hs0 hX_nonneg
    have hrY_nonneg : 0 ≤ r * Y := mul_nonneg hr0 hY_nonneg
    have hA_nonneg : 0 ≤ s * X + r * Y := by
      linarith
    dsimp [X, Y] at hA_nonneg
    nlinarith
  have hu_half : (1 / 2 : ℝ) ≤ u := by
    dsimp [X, u] at hX_neg ⊢
    linarith
  have hbase_ge_one :
      (1 : ℝ) ≤ (1 / 2 : ℝ) + v + ((1 / 2 : ℝ) + u) * t := by
    have hcoef_ge_one : (1 : ℝ) ≤ (1 / 2 : ℝ) + u := by
      linarith
    have ht_le_coef_t : t ≤ ((1 / 2 : ℝ) + u) * t := by
      simpa using mul_le_mul_of_nonneg_right hcoef_ge_one ht0
    dsimp [Y, v, t] at hY_ge_one
    nlinarith
  exact not_lt_of_ge (le_trans hbase_ge_one hdet_ge_base) hdet_lt

theorem large_vertical_axis_oblique_sep_vertical_contradiction
    (β η γ ζ r s : ℝ)
    (_hdet_pos : 0 < β * ζ - η * γ)
    (hdet_lt : β * ζ - η * γ < 1)
    (hβ : 1 ≤ β)
    (hη_lower : -(1 / 2 : ℝ) ≤ η)
    (hη_upper : η ≤ 0)
    (hγ : (1 / 2 : ℝ) ≤ γ)
    (hζ : (1 / 2 : ℝ) ≤ ζ)
    (hcorner :
      (1 / 2 : ℝ) ^ 2 ≤ (γ - (1 / 2 : ℝ)) ^ 2 + (ζ - (1 / 2 : ℝ)) ^ 2)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hoblique :
      (1 / 2 : ℝ) ≤ r * (γ - (1 / 2 : ℝ)) + s * (ζ - (1 / 2 : ℝ)))
    (_hY_large : (1 : ℝ) ≤ ζ - η)
    (hsep : (1 / 2 : ℝ) + (r + s) / 2 ≤ |ζ - η|) :
    False := by
  have hY_nonneg : 0 ≤ ζ - η := by linarith
  have hsepY : (1 / 2 : ℝ) + (r + s) / 2 ≤ ζ - η := by
    simpa [abs_of_nonneg hY_nonneg] using hsep
  have hζ_nonneg : 0 ≤ ζ := by linarith
  have hnegη_nonneg : 0 ≤ -η := by linarith
  have hβζ_ge_ζ : ζ ≤ β * ζ := by
    have hprod : 0 ≤ (β - 1) * ζ := mul_nonneg (by linarith) hζ_nonneg
    nlinarith
  have hdet_ge_base : ζ + γ * (-η) ≤ β * ζ - η * γ := by
    nlinarith
  have hbase_ge_one : (1 : ℝ) ≤ ζ + γ * (-η) := by
    let u : ℝ := γ - (1 / 2 : ℝ)
    let v : ℝ := ζ - (1 / 2 : ℝ)
    let t : ℝ := -η
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hv0 : 0 ≤ v := by dsimp [v]; linarith
    have ht0 : 0 ≤ t := by dsimp [t]; linarith
    have ht_le_half : t ≤ (1 / 2 : ℝ) := by dsimp [t]; linarith
    have hcorner' : (1 / 2 : ℝ) ^ 2 ≤ u ^ 2 + v ^ 2 := by
      simpa [u, v] using hcorner
    have hoblique' : (1 / 2 : ℝ) ≤ r * u + s * v := by
      simpa [u, v] using hoblique
    have hvertical' :
        (1 / 2 : ℝ) + (r + s) / 2 ≤ (1 / 2 : ℝ) + v + t := by
      dsimp [v, t]
      linarith
    have hcore := large_vertical_axis_oblique_vertical_core
      u v t r s hu0 hv0 ht0 ht_le_half hr0 hs0 hunit_rs hcorner'
      hoblique' hvertical'
    simpa [u, v, t, add_comm, add_left_comm, add_assoc, mul_add, add_mul] using hcore
  nlinarith


end CenterAreaLemma
