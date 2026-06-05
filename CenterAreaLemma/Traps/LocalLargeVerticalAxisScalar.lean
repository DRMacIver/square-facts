import CenterAreaLemma.Traps.LocalLargeVerticalAxisScalarCore

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

theorem large_vertical_axis_oblique_sep_second_nonneg_bounded_ratio_le_endpoint
    (u v r s : ℝ)
    (_hu0 : 0 ≤ u)
    (_hv0 : 0 ≤ v)
    (hu_le_half : u ≤ (1 / 2 : ℝ))
    (_hv_le_half : v ≤ (1 / 2 : ℝ))
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (_hcorner : (1 / 2 : ℝ) ^ 2 ≤ u ^ 2 + v ^ 2)
    (hoblique : (1 / 2 : ℝ) ≤ r * u + s * v)
    (_hratio : r * ((1 / 2 : ℝ) + v) ≤ s * ((1 / 2 : ℝ) + u)) :
    s ≤ ((1 / 2 : ℝ) + v) * ((1 / 2 : ℝ) + (r + s) / 2) := by
  have hru_le : r * u ≤ r * (1 / 2 : ℝ) :=
    mul_le_mul_of_nonneg_left hu_le_half hr0
  have hsv_lower : (1 / 2 : ℝ) - r * (1 / 2 : ℝ) ≤ s * v := by
    nlinarith [hoblique, hru_le]
  have hsa_lower :
      (s + 1 - r) / 2 ≤ s * ((1 / 2 : ℝ) + v) := by
    nlinarith
  have hL_nonneg : 0 ≤ (1 / 2 : ℝ) + (r + s) / 2 := by
    nlinarith
  have hprod_lower :
      ((s + 1 - r) / 2) * ((1 / 2 : ℝ) + (r + s) / 2) ≤
        (s * ((1 / 2 : ℝ) + v)) * ((1 / 2 : ℝ) + (r + s) / 2) :=
    mul_le_mul_of_nonneg_right hsa_lower hL_nonneg
  have hbase_ge :
      s ^ 2 ≤ ((s + 1 - r) / 2) * ((1 / 2 : ℝ) + (r + s) / 2) := by
    nlinarith [hunit_rs, hr0, hs0]
  have hsq_le :
      s ^ 2 ≤ s * (((1 / 2 : ℝ) + v) * ((1 / 2 : ℝ) + (r + s) / 2)) := by
    nlinarith
  by_cases hs_pos : 0 < s
  · by_contra hnot
    have hlt : ((1 / 2 : ℝ) + v) * ((1 / 2 : ℝ) + (r + s) / 2) < s :=
      lt_of_not_ge hnot
    have hmul_lt :
        s * (((1 / 2 : ℝ) + v) * ((1 / 2 : ℝ) + (r + s) / 2)) < s * s :=
      mul_lt_mul_of_pos_left hlt hs_pos
    nlinarith
  · have hs_eq : s = 0 := le_antisymm (le_of_not_gt hs_pos) hs0
    subst s
    nlinarith

theorem large_vertical_axis_oblique_sep_second_nonneg_bounded_ratio_le_core
    (X Y u v r s : ℝ)
    (hu0 : 0 ≤ u)
    (hv0 : 0 ≤ v)
    (hu_le_half : u ≤ (1 / 2 : ℝ))
    (hv_le_half : v ≤ (1 / 2 : ℝ))
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hcorner : (1 / 2 : ℝ) ^ 2 ≤ u ^ 2 + v ^ 2)
    (hoblique : (1 / 2 : ℝ) ≤ r * u + s * v)
    (_hX_lower : (1 / 2 : ℝ) - u ≤ X)
    (hY_ge_one : (1 : ℝ) ≤ Y)
    (hsep : (1 / 2 : ℝ) + (r + s) / 2 ≤ s * X + r * Y)
    (hdet_lt : ((1 / 2 : ℝ) + v) * X + ((1 / 2 : ℝ) + u) * Y < 1)
    (hratio : r * ((1 / 2 : ℝ) + v) ≤ s * ((1 / 2 : ℝ) + u)) :
    False := by
  let a : ℝ := (1 / 2 : ℝ) + v
  let b : ℝ := (1 / 2 : ℝ) + u
  let L : ℝ := (1 / 2 : ℝ) + (r + s) / 2
  have ha_nonneg : 0 ≤ a := by dsimp [a]; linarith
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hY_nonneg : 0 ≤ Y := by linarith
  have hratio' : r * a ≤ s * b := by
    simpa [a, b] using hratio
  have hdet_lt' : a * X + b * Y < 1 := by
    simpa [a, b] using hdet_lt
  have hpart : r * a * Y ≤ s * b * Y := by
    exact mul_le_mul_of_nonneg_right hratio' hY_nonneg
  have hs_pos : 0 < s := by
    by_contra hs_not_pos
    have hs_nonpos : s ≤ 0 := le_of_not_gt hs_not_pos
    have hs_eq : s = 0 := le_antisymm hs_nonpos hs0
    subst s
    have hr_nonpos : r ≤ 0 := by
      nlinarith
    have hr_eq : r = 0 := le_antisymm hr_nonpos hr0
    subst r
    norm_num at hunit_rs
  have hscaled_expand :
      a * (s * X + r * Y) = s * (a * X) + r * a * Y := by
    ring
  have hscaled_le_weight : a * (s * X + r * Y) ≤ s * (a * X + b * Y) := by
    rw [hscaled_expand]
    nlinarith
  have hweight_lt_s : s * (a * X + b * Y) < s := by
    nlinarith [mul_lt_mul_of_pos_left hdet_lt' hs_pos]
  have hscaled_A_lt_s : a * (s * X + r * Y) < s := by
    exact lt_of_le_of_lt hscaled_le_weight hweight_lt_s
  have hs_le_aL : s ≤ a * L := by
    simpa [a, L] using
      large_vertical_axis_oblique_sep_second_nonneg_bounded_ratio_le_endpoint
        u v r s hu0 hv0 hu_le_half hv_le_half hr0 hs0 hunit_rs hcorner
        hoblique hratio
  have hscaled_sep : a * L ≤ a * (s * X + r * Y) := by
    exact mul_le_mul_of_nonneg_left hsep ha_nonneg
  nlinarith

theorem large_vertical_axis_oblique_sep_second_nonneg_bounded_ratio_gt_core
    (X Y u v r s : ℝ)
    (hu0 : 0 ≤ u)
    (hv0 : 0 ≤ v)
    (hu_le_half : u ≤ (1 / 2 : ℝ))
    (hv_le_half : v ≤ (1 / 2 : ℝ))
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hcorner : (1 / 2 : ℝ) ^ 2 ≤ u ^ 2 + v ^ 2)
    (hoblique : (1 / 2 : ℝ) ≤ r * u + s * v)
    (hX_lower : (1 / 2 : ℝ) - u ≤ X)
    (_hY_ge_one : (1 : ℝ) ≤ Y)
    (hsep : (1 / 2 : ℝ) + (r + s) / 2 ≤ s * X + r * Y)
    (hdet_lt : ((1 / 2 : ℝ) + v) * X + ((1 / 2 : ℝ) + u) * Y < 1)
    (hratio : s * ((1 / 2 : ℝ) + u) < r * ((1 / 2 : ℝ) + v)) :
    False := by
  let a : ℝ := (1 / 2 : ℝ) + v
  let b : ℝ := (1 / 2 : ℝ) + u
  let L : ℝ := (1 / 2 : ℝ) + (r + s) / 2
  have hb_nonneg : 0 ≤ b := by dsimp [b]; linarith
  have hb_pos : 0 < b := by dsimp [b]; linarith
  have hX_base_nonneg : 0 ≤ (1 / 2 : ℝ) - u := by linarith
  have hX_nonneg : 0 ≤ X := le_trans hX_base_nonneg hX_lower
  have hratio' : s * b < r * a := by
    simpa [a, b] using hratio
  have hdet_lt' : a * X + b * Y < 1 := by
    simpa [a, b] using hdet_lt
  have hpart : s * b * X ≤ r * a * X := by
    exact mul_le_mul_of_nonneg_right (le_of_lt hratio') hX_nonneg
  have hr_pos : 0 < r := by
    by_contra hr_not_pos
    have hr_nonpos : r ≤ 0 := le_of_not_gt hr_not_pos
    have hr_eq : r = 0 := le_antisymm hr_nonpos hr0
    subst r
    nlinarith
  have hscaled_expand :
      b * (s * X + r * Y) = s * b * X + r * (b * Y) := by
    ring
  have hscaled_le_weight : b * (s * X + r * Y) ≤ r * (a * X + b * Y) := by
    rw [hscaled_expand]
    nlinarith
  have hweight_lt_r : r * (a * X + b * Y) < r := by
    nlinarith [mul_lt_mul_of_pos_left hdet_lt' hr_pos]
  have hscaled_A_lt_r : b * (s * X + r * Y) < r := by
    exact lt_of_le_of_lt hscaled_le_weight hweight_lt_r
  have hr_le_bL : r ≤ b * L := by
    have hunit_sr : s ^ 2 + r ^ 2 = 1 := by
      nlinarith [hunit_rs]
    have hcorner_vu : (1 / 2 : ℝ) ^ 2 ≤ v ^ 2 + u ^ 2 := by
      nlinarith [hcorner]
    have hoblique_sr : (1 / 2 : ℝ) ≤ s * v + r * u := by
      nlinarith [hoblique]
    have hratio_le : s * ((1 / 2 : ℝ) + u) ≤ r * ((1 / 2 : ℝ) + v) :=
      le_of_lt hratio
    have hendpoint :=
      large_vertical_axis_oblique_sep_second_nonneg_bounded_ratio_le_endpoint
        v u s r hv0 hu0 hv_le_half hu_le_half hs0 hr0 hunit_sr hcorner_vu
        hoblique_sr hratio_le
    dsimp [b, L]
    nlinarith [hendpoint]
  have hscaled_sep : b * L ≤ b * (s * X + r * Y) := by
    exact mul_le_mul_of_nonneg_left hsep hb_nonneg
  nlinarith

theorem large_vertical_axis_oblique_sep_second_nonneg_bounded_core
    (X Y u v r s : ℝ)
    (hu0 : 0 ≤ u)
    (hv0 : 0 ≤ v)
    (hu_le_half : u ≤ (1 / 2 : ℝ))
    (hv_le_half : v ≤ (1 / 2 : ℝ))
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hcorner : (1 / 2 : ℝ) ^ 2 ≤ u ^ 2 + v ^ 2)
    (hoblique : (1 / 2 : ℝ) ≤ r * u + s * v)
    (hX_lower : (1 / 2 : ℝ) - u ≤ X)
    (hY_ge_one : (1 : ℝ) ≤ Y)
    (hsep : (1 / 2 : ℝ) + (r + s) / 2 ≤ s * X + r * Y)
    (hdet_lt : ((1 / 2 : ℝ) + v) * X + ((1 / 2 : ℝ) + u) * Y < 1) :
    False := by
  by_cases hratio : r * ((1 / 2 : ℝ) + v) ≤ s * ((1 / 2 : ℝ) + u)
  · exact large_vertical_axis_oblique_sep_second_nonneg_bounded_ratio_le_core
      X Y u v r s hu0 hv0 hu_le_half hv_le_half hr0 hs0 hunit_rs hcorner
      hoblique hX_lower hY_ge_one hsep hdet_lt hratio
  · have hratio' : s * ((1 / 2 : ℝ) + u) < r * ((1 / 2 : ℝ) + v) := by
      linarith
    exact large_vertical_axis_oblique_sep_second_nonneg_bounded_ratio_gt_core
      X Y u v r s hu0 hv0 hu_le_half hv_le_half hr0 hs0 hunit_rs hcorner
      hoblique hX_lower hY_ge_one hsep hdet_lt hratio'

theorem large_vertical_axis_oblique_sep_second_nonneg_contradiction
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
      (1 / 2 : ℝ) + (r + s) / 2 ≤ s * (β - γ) + r * (ζ - η)) :
    False := by
  let X : ℝ := β - γ
  let Y : ℝ := ζ - η
  let u : ℝ := γ - (1 / 2 : ℝ)
  let v : ℝ := ζ - (1 / 2 : ℝ)
  let t : ℝ := -η
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hv0 : 0 ≤ v := by dsimp [v]; linarith
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have hY_ge_one : (1 : ℝ) ≤ Y := by
    simpa [Y] using hY_large
  have hY_nonneg : 0 ≤ Y := by linarith
  have hζ_nonneg : 0 ≤ ζ := by linarith
  have hX_lower : (1 / 2 : ℝ) - u ≤ X := by
    dsimp [X, u]
    linarith
  have hdet_decomp :
      β * ζ - η * γ = ((1 / 2 : ℝ) + v) * X + ((1 / 2 : ℝ) + u) * Y := by
    change β * ζ - η * γ =
      ((1 / 2 : ℝ) + (ζ - (1 / 2 : ℝ))) * (β - γ) +
        ((1 / 2 : ℝ) + (γ - (1 / 2 : ℝ))) * (ζ - η)
    ring
  have hdet_ge_base :
      (1 / 2 : ℝ) + v + ((1 / 2 : ℝ) + u) * t ≤ β * ζ - η * γ := by
    have hζX_lower : ζ * ((1 / 2 : ℝ) - u) ≤ ζ * X :=
      mul_le_mul_of_nonneg_left hX_lower hζ_nonneg
    have hdet_decomp' : β * ζ - η * γ = ζ * X + γ * Y := by
      change β * ζ - η * γ = ζ * (β - γ) + γ * (ζ - η)
      ring
    rw [hdet_decomp']
    dsimp [X, Y, u, v, t] at hζX_lower ⊢
    nlinarith
  by_cases hu_half : (1 / 2 : ℝ) ≤ u
  · have hcoef_ge_one : (1 : ℝ) ≤ (1 / 2 : ℝ) + u := by
      linarith
    have ht_le_coef_t : t ≤ ((1 / 2 : ℝ) + u) * t := by
      simpa using mul_le_mul_of_nonneg_right hcoef_ge_one ht0
    have hbase_ge_one :
        (1 : ℝ) ≤ (1 / 2 : ℝ) + v + ((1 / 2 : ℝ) + u) * t := by
      dsimp [Y, v, t] at hY_ge_one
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
    · have hu_le_half : u ≤ (1 / 2 : ℝ) := le_of_lt (lt_of_not_ge hu_half)
      have hv_le_half : v ≤ (1 / 2 : ℝ) := le_of_lt (lt_of_not_ge hv_half)
      have hcorner' : (1 / 2 : ℝ) ^ 2 ≤ u ^ 2 + v ^ 2 := by
        simpa [u, v] using hcorner
      have hoblique' : (1 / 2 : ℝ) ≤ r * u + s * v := by
        simpa [u, v] using hoblique
      have hsep' :
          (1 / 2 : ℝ) + (r + s) / 2 ≤ s * X + r * Y := by
        simpa [X, Y] using hsep
      have hdet_lt' :
          ((1 / 2 : ℝ) + v) * X + ((1 / 2 : ℝ) + u) * Y < 1 := by
        rwa [hdet_decomp] at hdet_lt
      exact large_vertical_axis_oblique_sep_second_nonneg_bounded_core
        X Y u v r s hu0 hv0 hu_le_half hv_le_half hr0 hs0 hunit_rs hcorner'
        hoblique' hX_lower hY_ge_one hsep' hdet_lt'

/-- Scalar obligation for the second oblique separating axis in the
large-vertical axis branch. -/
theorem large_vertical_axis_oblique_sep_second_contradiction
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
      (1 / 2 : ℝ) + (r + s) / 2 ≤ |s * (β - γ) + r * (ζ - η)|) :
    False := by
  by_cases hA_nonneg : 0 ≤ s * (β - γ) + r * (ζ - η)
  · have hsep' :
        (1 / 2 : ℝ) + (r + s) / 2 ≤ s * (β - γ) + r * (ζ - η) := by
      simpa [abs_of_nonneg hA_nonneg] using hsep
    exact large_vertical_axis_oblique_sep_second_nonneg_contradiction
      β η γ ζ r s hdet_pos hdet_lt hβ hη_lower hη_upper hγ hζ hcorner
      hr0 hs0 hunit_rs hoblique hY_large hsep'
  · have hA_neg : s * (β - γ) + r * (ζ - η) < 0 := lt_of_not_ge hA_nonneg
    have hsep' :
        (1 / 2 : ℝ) + (r + s) / 2 ≤ -(s * (β - γ) + r * (ζ - η)) := by
      simpa [abs_of_neg hA_neg] using hsep
    exact large_vertical_axis_oblique_sep_second_nonpos_contradiction
      β η γ ζ r s hdet_pos hdet_lt hβ hη_lower hη_upper hγ hζ hcorner
      hr0 hs0 hunit_rs hoblique hY_large hsep'

theorem large_vertical_axis_oblique_separating_axis_scalar_contradiction
    (β η γ ζ r s : ℝ)
    (hdet_pos : 0 < β * ζ - η * γ)
    (hdet_lt : β * ζ - η * γ < 1)
    (hβ : 1 ≤ β)
    (hη_lower : -(1 / 2 : ℝ) ≤ η)
    (hη_upper : η ≤ 0)
    (hγ : (1 / 2 : ℝ) ≤ γ)
    (hζ : (1 / 2 : ℝ) ≤ ζ)
    (hcorner : (1 / 2 : ℝ) ^ 2 ≤ (γ - (1 / 2 : ℝ)) ^ 2 + (ζ - (1 / 2 : ℝ)) ^ 2)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hoblique :
      (1 / 2 : ℝ) ≤ r * (γ - (1 / 2 : ℝ)) + s * (ζ - (1 / 2 : ℝ)))
    (hY_large : (1 : ℝ) ≤ ζ - η)
    (hsep :
      let X : ℝ := β - γ
      let Y : ℝ := ζ - η
      ((1 / 2 : ℝ) + (r + s) / 2 ≤ |s * Y - r * X|) ∨
        ((1 / 2 : ℝ) + (r + s) / 2 ≤ |s * X + r * Y|) ∨
          ((1 / 2 : ℝ) + (r + s) / 2 ≤ |X|) ∨
            ((1 / 2 : ℝ) + (r + s) / 2 ≤ |Y|)) :
    False := by
  dsimp only at hsep
  rcases hsep with hsep1 | hrest
  · exact large_vertical_axis_oblique_sep_first_contradiction
      β η γ ζ r s hdet_pos hdet_lt hβ hη_lower hη_upper hγ hζ hcorner
      hr0 hs0 hunit_rs hoblique hY_large hsep1
  · rcases hrest with hsep2 | hrest
    · exact large_vertical_axis_oblique_sep_second_contradiction
        β η γ ζ r s hdet_pos hdet_lt hβ hη_lower hη_upper hγ hζ hcorner
        hr0 hs0 hunit_rs hoblique hY_large hsep2
    · rcases hrest with hsep3 | hsep4
      · exact large_vertical_axis_oblique_sep_horizontal_contradiction
          β η γ ζ r s hdet_pos hdet_lt hβ hη_lower hη_upper hγ hζ hcorner
          hr0 hs0 hunit_rs hoblique hY_large hsep3
      · exact large_vertical_axis_oblique_sep_vertical_contradiction
          β η γ ζ r s hdet_pos hdet_lt hβ hη_lower hη_upper hγ hζ hcorner
          hr0 hs0 hunit_rs hoblique hY_large hsep4

end CenterAreaLemma
