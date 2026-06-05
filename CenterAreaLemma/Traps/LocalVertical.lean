import CenterAreaLemma.Traps.LocalOblique

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

/-- The `rX ≥ sY` endpoint in the wrong-half vertical-contact branch.  This
is Sublemma `wrong-half-vertical-large-r` in scalar form. -/
theorem wrongHalf_vertical_large_r_endpoint
    (X Y r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hX_lt_two : X < 2)
    (hY_nonneg : 0 ≤ Y)
    (hendpoint : (1 : ℝ) ≤ X / 2 + Y)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrX_ge_sY : s * Y ≤ r * X) :
    1 ≤ (X + Y) / 2 + Y / (2 * r) +
      (X - s * Y / r) * max 0 (Y - 1) := by
  have hY_pos : 0 < Y := by
    by_contra hnot
    have hY_le : Y ≤ 0 := le_of_not_gt hnot
    nlinarith
  have hr_pos : 0 < r := by
    by_contra hnot
    have hr_eq : r = 0 := le_antisymm (le_of_not_gt hnot) hr0
    have hs_pos : 0 < s := by
      by_contra hsnot
      have hs_eq : s = 0 := le_antisymm (le_of_not_gt hsnot) hs0
      nlinarith
    have hsY_pos : 0 < s * Y := mul_pos hs_pos hY_pos
    nlinarith
  have hr_le_one : r ≤ 1 := by
    nlinarith [hunit, hr0, sq_nonneg (r - 1)]
  have hY_over_ge : Y / (2 * r) ≥ Y / 2 := by
    have htwo_r_pos : 0 < 2 * r := by positivity
    rw [ge_iff_le, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) htwo_r_pos]
    nlinarith
  have hbase :
      1 ≤ (X + Y) / 2 + Y / (2 * r) := by
    calc
      (1 : ℝ) ≤ X / 2 + Y := hendpoint
      _ = (X + Y) / 2 + Y / 2 := by ring
      _ ≤ (X + Y) / 2 + Y / (2 * r) := by linarith
  have hcoeff_nonneg : 0 ≤ X - s * Y / r := by
    rw [sub_nonneg]
    rw [div_le_iff₀ hr_pos]
    nlinarith
  have hmax_nonneg : 0 ≤ max 0 (Y - 1) := le_max_left 0 (Y - 1)
  have hterm_nonneg : 0 ≤ (X - s * Y / r) * max 0 (Y - 1) :=
    mul_nonneg hcoeff_nonneg hmax_nonneg
  linarith

/-- Support lower bound extracted from WH4 in the wrong-half vertical branch.
This is the scalar `(V3)` step in `proof.tex`. -/
theorem wrongHalf_vertical_support_lower_of_full_separation
    (X Y a c r s : ℝ)
    (_ha0 : 0 ≤ a)
    (_hac : a ≤ c)
    (_hr0 : 0 ≤ r)
    (_hs0 : 0 ≤ s)
    (hfull :
      (1 / 2 : ℝ) + (|c * s - a * r| + (a * s + c * r)) / 2 ≤
        a * X + c * Y) :
    (1 / 2 : ℝ) + s * ((a + c) / 2) + r * ((c - a) / 2) ≤
      a * X + c * Y := by
  have hcs_ar_le_abs : c * s - a * r ≤ |c * s - a * r| := le_abs_self _
  have hlinear :
      s * (a + c) + r * (c - a) ≤
        |c * s - a * r| + (a * s + c * r) := by
    linarith
  have hhalf :
      (1 / 2 : ℝ) + (s * (a + c) + r * (c - a)) / 2 ≤
        (1 / 2 : ℝ) + (|c * s - a * r| + (a * s + c * r)) / 2 := by
    linarith
  have hrewrite :
      (1 / 2 : ℝ) + s * ((a + c) / 2) + r * ((c - a) / 2) =
        (1 / 2 : ℝ) + (s * (a + c) + r * (c - a)) / 2 := by
    ring
  rw [hrewrite]
  exact le_trans hhalf hfull

/-- Division form `(V4)` of the wrong-half vertical support lower bound. -/
theorem wrongHalf_vertical_Y_lower_of_full_separation
    (X Y a c r s : ℝ)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit_ac : a ^ 2 + c ^ 2 = 1)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hfull :
      (1 / 2 : ℝ) + (|c * s - a * r| + (a * s + c * r)) / 2 ≤
        a * X + c * Y) :
    ((1 / 2 : ℝ) + s * ((a + c) / 2) + r * ((c - a) / 2) - a * X) / c ≤
      Y := by
  have hc0 : 0 ≤ c := le_trans ha0 hac
  have hc_pos : 0 < c := by
    by_contra hnot
    have hc_eq : c = 0 := le_antisymm (le_of_not_gt hnot) hc0
    have ha_eq : a = 0 := le_antisymm (by simpa [hc_eq] using hac) ha0
    nlinarith
  have hlower :=
    wrongHalf_vertical_support_lower_of_full_separation X Y a c r s
      ha0 hac hr0 hs0 hfull
  rw [div_le_iff₀ hc_pos]
  linarith

/-- The `X ≥ s` endpoint in the remaining wrong-half vertical branch.  This
is Sublemma `wrong-half-vertical-X-ge-s` in scalar form. -/
theorem wrongHalf_vertical_X_ge_s_endpoint
    (X Y A r s : ℝ)
    (hr0 : 0 ≤ r)
    (hs_pos : 0 < s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hX_ge_s : s ≤ X)
    (hrX_le_sY : r * X ≤ s * Y) :
    1 ≤ (X + Y) / 2 + X / (2 * s) +
      (Y - r * X / s) * max 0 (A - X) := by
  have hs0 : 0 ≤ s := le_of_lt hs_pos
  have hrs_nonneg : 0 ≤ r + s := by linarith
  have hrs_sq_ge_one : (1 : ℝ) ^ 2 ≤ (r + s) ^ 2 := by
    nlinarith [hunit, mul_nonneg hr0 hs0]
  have hrs_ge_one : (1 : ℝ) ≤ r + s :=
    (sq_le_sq₀ (by norm_num) hrs_nonneg).1 hrs_sq_ge_one
  have hY_ge : r * X / s ≤ Y := by
    rw [div_le_iff₀ hs_pos]
    nlinarith
  have hcoeff_nonneg : 0 ≤ Y - r * X / s := sub_nonneg.mpr hY_ge
  have hmax_nonneg : 0 ≤ max 0 (A - X) := le_max_left 0 (A - X)
  have hterm_nonneg : 0 ≤ (Y - r * X / s) * max 0 (A - X) :=
    mul_nonneg hcoeff_nonneg hmax_nonneg
  have hbase_ge :
      (X + r * X / s) / 2 + X / (2 * s) ≤
        (X + Y) / 2 + X / (2 * s) := by
    linarith
  have hleft_ge :
      (1 + r + s) / 2 ≤ (X + r * X / s) / 2 + X / (2 * s) := by
    have hdiv_ge_one : 1 ≤ X / s := by
      rw [le_div_iff₀ hs_pos]
      simpa using hX_ge_s
    have hs_half_le : s / 2 ≤ X / 2 := by linarith
    have hone_half_le : (1 / 2 : ℝ) ≤ X / (2 * s) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * s)]
      nlinarith
    have hr_half_le : r / 2 ≤ r * X / (2 * s) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * s)]
      nlinarith [mul_le_mul_of_nonneg_left hX_ge_s hr0]
    calc
      (1 + r + s) / 2 = s / 2 + 1 / 2 + r / 2 := by ring
      _ ≤ X / 2 + X / (2 * s) + r * X / (2 * s) := by linarith
      _ = (X + r * X / s) / 2 + X / (2 * s) := by
        field_simp [ne_of_gt hs_pos]
        ring
  have hone_le_left : 1 ≤ (X + r * X / s) / 2 + X / (2 * s) := by
    calc
      (1 : ℝ) ≤ (1 + r + s) / 2 := by linarith
      _ ≤ (X + r * X / s) / 2 + X / (2 * s) := hleft_ge
  linarith

/-- Base scalar inequality used at the `X = A` endpoint of the wrong-half
vertical branch. -/
theorem wrongHalf_vertical_X_ge_A_base
    (a c s : ℝ)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hs_pos : 0 < s) :
    2 ≤ c + ((a + c) / 2) / s + s * ((a + c) / 2) / c := by
  have hc0 : 0 ≤ c := le_trans ha0 hac
  have hc_pos : 0 < c := by nlinarith [hunit, ha0, hac]
  have hc_le_one : c ≤ 1 := by nlinarith [hunit, hc0, sq_nonneg (c - 1)]
  have hsqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
  have hsqrt_le_one : Real.sqrt c ≤ 1 := by
    rw [Real.sqrt_le_one]
    exact hc_le_one
  have htwo_minus_c_nonneg : 0 ≤ 2 - c := by linarith
  have hdeficit : 2 * (1 - c) ≤ a :=
    ordered_unit_two_corner_deficit_le_a a c ha0 hac hunit
  have hsum_ge : 2 - c ≤ a + c := by linarith
  have hsqrt_target : (2 - c) * Real.sqrt c ≤ a + c := by
    calc
      (2 - c) * Real.sqrt c ≤ (2 - c) * 1 :=
        mul_le_mul_of_nonneg_left hsqrt_le_one htwo_minus_c_nonneg
      _ = 2 - c := by ring
      _ ≤ a + c := hsum_ge
  have htwo_le_sqrt :
      2 ≤ c + (a + c) / Real.sqrt c := by
    have hdiv : 2 - c ≤ (a + c) / Real.sqrt c := by
      rw [le_div_iff₀ hsqrt_pos]
      exact hsqrt_target
    linarith
  have hA_nonneg : 0 ≤ (a + c) / 2 := by linarith
  have hamgm :
      (a + c) / Real.sqrt c ≤ ((a + c) / 2) / s + s * ((a + c) / 2) / c := by
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    have hc_ne : c ≠ 0 := ne_of_gt hc_pos
    have hsqrt_ne : Real.sqrt c ≠ 0 := ne_of_gt hsqrt_pos
    have hbracket_eq :
        1 / s + s / c - 2 / Real.sqrt c =
          (Real.sqrt c - s) ^ 2 / (s * c) := by
      field_simp [hs_ne, hc_ne, hsqrt_ne]
      nlinarith [Real.sq_sqrt hc0]
    have hbracket_nonneg :
        0 ≤ 1 / s + s / c - 2 / Real.sqrt c := by
      rw [hbracket_eq]
      exact div_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt hs_pos) hc0)
    have hscaled :
        0 ≤ ((a + c) / 2) * (1 / s + s / c - 2 / Real.sqrt c) :=
      mul_nonneg hA_nonneg hbracket_nonneg
    have hscaled_eq :
        ((a + c) / 2) * (1 / s + s / c - 2 / Real.sqrt c) =
          ((a + c) / 2) / s + s * ((a + c) / 2) / c -
            (a + c) / Real.sqrt c := by
      field_simp [hs_ne, hc_ne, hsqrt_ne]
    rw [hscaled_eq] at hscaled
    linarith
  exact le_trans htwo_le_sqrt (by linarith)

/-- The `X ≥ A` endpoint in the remaining wrong-half vertical branch.  This
is Sublemma `wrong-half-vertical-X-large` in scalar form. -/
theorem wrongHalf_vertical_X_ge_A_endpoint
    (X Y a c r s : ℝ)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit_ac : a ^ 2 + c ^ 2 = 1)
    (hr0 : 0 ≤ r)
    (hs_pos : 0 < s)
    (hX_ge_A : (a + c) / 2 ≤ X)
    (hY_lower :
      ((1 / 2 : ℝ) + s * ((a + c) / 2) + r * ((c - a) / 2) - a * X) / c ≤
        Y) :
    1 ≤ (X + Y) / 2 + X / (2 * s) +
      (Y - r * X / s) * max 0 (((a + c) / 2) - X) := by
  let A : ℝ := (a + c) / 2
  let B : ℝ := (c - a) / 2
  have hc0 : 0 ≤ c := le_trans ha0 hac
  have hc_pos : 0 < c := by nlinarith [hunit_ac, ha0, hac]
  have hB_nonneg : 0 ≤ B := by dsimp [B]; linarith
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  have hA_le_X : A ≤ X := by
    simpa [A] using hX_ge_A
  have hmax_zero : max 0 (A - X) = 0 := by
    exact max_eq_left (by linarith)
  have hcoef_nonneg : 0 ≤ (1 / 2 : ℝ) + 1 / (2 * s) - a / (2 * c) := by
    have ha_over_le_half : a / (2 * c) ≤ (1 / 2 : ℝ) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * c)]
      nlinarith
    have hinv_nonneg : 0 ≤ 1 / (2 * s) := by positivity
    linarith
  have hC_lower :
      A / 2 + A / (2 * s) +
          (((1 / 2 : ℝ) + s * A + r * B - a * A) / c) / 2 ≤
        X / 2 + X / (2 * s) +
          (((1 / 2 : ℝ) + s * A + r * B - a * X) / c) / 2 := by
    have hdiff :
        X / 2 + X / (2 * s) +
            (((1 / 2 : ℝ) + s * A + r * B - a * X) / c) / 2 -
          (A / 2 + A / (2 * s) +
            (((1 / 2 : ℝ) + s * A + r * B - a * A) / c) / 2) =
          (X - A) * ((1 / 2 : ℝ) + 1 / (2 * s) - a / (2 * c)) := by
      field_simp [hs_ne, hc_ne]
      ring
    have hdiff_nonneg :
        0 ≤
          X / 2 + X / (2 * s) +
              (((1 / 2 : ℝ) + s * A + r * B - a * X) / c) / 2 -
            (A / 2 + A / (2 * s) +
              (((1 / 2 : ℝ) + s * A + r * B - a * A) / c) / 2) := by
      rw [hdiff]
      exact mul_nonneg (sub_nonneg.mpr hA_le_X) hcoef_nonneg
    linarith
  have hY_half_lower :
      (((1 / 2 : ℝ) + s * A + r * B - a * X) / c) / 2 ≤ Y / 2 := by
    have hY_lower' : ((1 / 2 : ℝ) + s * A + r * B - a * X) / c ≤ Y := by
      simpa [A, B] using hY_lower
    linarith
  have hactual_lower :
      X / 2 + X / (2 * s) +
          (((1 / 2 : ℝ) + s * A + r * B - a * X) / c) / 2 ≤
        (X + Y) / 2 + X / (2 * s) := by
    linarith
  have hbase :
      2 ≤ c + A / s + s * A / c := by
    simpa [A] using wrongHalf_vertical_X_ge_A_base a c s ha0 hac hunit_ac hs_pos
  have hendpoint_A :
      1 ≤ A / 2 + A / (2 * s) +
          (((1 / 2 : ℝ) + s * A + r * B - a * A) / c) / 2 := by
    have hid : (1 / 2 : ℝ) - a * A = B * c := by
      dsimp [A, B]
      nlinarith [hunit_ac]
    have hrB_nonneg : 0 ≤ r * B / c := by
      exact div_nonneg (mul_nonneg hr0 hB_nonneg) hc0
    have hrewrite :
        A / 2 + A / (2 * s) +
            (((1 / 2 : ℝ) + s * A + r * B - a * A) / c) / 2 =
          (c + A / s + s * A / c + r * B / c) / 2 := by
      rw [show (1 / 2 : ℝ) + s * A + r * B - a * A =
          B * c + s * A + r * B by linarith [hid]]
      field_simp [hs_ne, hc_ne]
      ring
    rw [hrewrite]
    nlinarith
  have hmain :
      1 ≤ (X + Y) / 2 + X / (2 * s) := by
    exact le_trans hendpoint_A (le_trans hC_lower hactual_lower)
  dsimp [A] at hmax_zero
  rw [hmax_zero]
  nlinarith

/-- Final linear step in the circle-dominated wrong-half vertical endpoint.
Once the square-root comparison supplies `1 - X/s ≤ Y - rX/s`, condition
`(V9)` implies the endpoint estimate `(V5)`. -/
theorem wrongHalf_vertical_circle_endpoint_of_gap
    (X Y A r s : ℝ)
    (hs_pos : 0 < s)
    (hX_le_A : X ≤ A)
    (hendpoint : (1 : ℝ) ≤ X / 2 + Y)
    (hgap : 1 - X / s ≤ Y - r * X / s)
    (hV9 : X * ((3 / 4 : ℝ) - X / s) ≤ (A - (1 / 2 : ℝ)) * (1 - X / s)) :
    1 ≤ (X + Y) / 2 + X / (2 * s) +
      (Y - r * X / s) * max 0 (A - X) := by
  have hmax : max 0 (A - X) = A - X := by
    exact max_eq_right (sub_nonneg.mpr hX_le_A)
  have hY_lower : 1 - X / 2 ≤ Y := by
    linarith
  have hA_minus_nonneg : 0 ≤ A - X := sub_nonneg.mpr hX_le_A
  have hgap_scaled :
      (1 - X / s) * (A - X) ≤ (Y - r * X / s) * (A - X) :=
    mul_le_mul_of_nonneg_right hgap hA_minus_nonneg
  rw [hmax]
  have hbase :
      1 + (A - (1 / 2 : ℝ)) * (1 - X / s) -
          X * ((3 / 4 : ℝ) - X / s) ≤
        (X + Y) / 2 + X / (2 * s) +
          (Y - r * X / s) * (A - X) := by
    calc
      1 + (A - (1 / 2 : ℝ)) * (1 - X / s) -
          X * ((3 / 4 : ℝ) - X / s)
          = X / 2 + (1 - X / 2) / 2 + X / (2 * s) +
              (1 - X / s) * (A - X) := by
            field_simp [ne_of_gt hs_pos]
            ring
      _ ≤ X / 2 + Y / 2 + X / (2 * s) +
            (Y - r * X / s) * (A - X) := by
            nlinarith
      _ = (X + Y) / 2 + X / (2 * s) +
            (Y - r * X / s) * (A - X) := by ring
  have hleft_ge_one :
      1 ≤ 1 + (A - (1 / 2 : ℝ)) * (1 - X / s) -
          X * ((3 / 4 : ℝ) - X / s) := by
    linarith
  exact le_trans hleft_ge_one hbase

/-- In the circle-dominated vertical endpoint, `t ≥ 3/4` makes `(V9)`
automatic. -/
theorem wrongHalf_vertical_circle_V9_of_t_ge_three_quarters
    (X A s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hA_half : (1 / 2 : ℝ) ≤ A)
    (ht : (3 / 4 : ℝ) ≤ X / s)
    (ht_le_one : X / s ≤ 1) :
    X * ((3 / 4 : ℝ) - X / s) ≤ (A - (1 / 2 : ℝ)) * (1 - X / s) := by
  have hleft_nonpos : X * ((3 / 4 : ℝ) - X / s) ≤ 0 := by
    exact mul_nonpos_of_nonneg_of_nonpos hX_nonneg (by linarith)
  have hright_nonneg : 0 ≤ (A - (1 / 2 : ℝ)) * (1 - X / s) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

/-- Square-root comparison used in the circle-dominated wrong-half vertical
endpoint.  This is the scalar inequality behind `(V8)` in `proof.tex`. -/
theorem wrongHalf_vertical_circle_sqrt_gap
    (t s : ℝ)
    (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1)
    (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) :
    1 - t ≤ Real.sqrt (1 - t ^ 2 * s ^ 2) -
      t * Real.sqrt (1 - s ^ 2) := by
  let u : ℝ := Real.sqrt (1 - t ^ 2 * s ^ 2)
  let v : ℝ := Real.sqrt (1 - s ^ 2)
  have hs_inside : 0 ≤ 1 - s ^ 2 := by nlinarith [hs0, hs1]
  have ht_inside : 0 ≤ 1 - t ^ 2 * s ^ 2 := by
    nlinarith [ht0, ht1, hs0, hs1, mul_nonneg (sq_nonneg t) (sq_nonneg s)]
  have hv_nonneg : 0 ≤ v := by exact Real.sqrt_nonneg _
  have hv_le_one : v ≤ 1 := by
    dsimp [v]
    rw [Real.sqrt_le_one]
    nlinarith [hs_inside]
  have hright_nonneg : 0 ≤ 1 - t + t * v := by
    have htv_nonneg : 0 ≤ t * v := mul_nonneg ht0 hv_nonneg
    linarith
  have hsquare :
      (1 - t + t * v) ^ 2 ≤ u ^ 2 := by
    have hu_sq : u ^ 2 = 1 - t ^ 2 * s ^ 2 := by
      dsimp [u]
      exact Real.sq_sqrt ht_inside
    have hv_sq : v ^ 2 = 1 - s ^ 2 := by
      dsimp [v]
      exact Real.sq_sqrt hs_inside
    have hnonneg_factor : 0 ≤ 2 * t * (1 - t) * (1 - v) := by
      have h1 : 0 ≤ 1 - t := by linarith
      have h2 : 0 ≤ 1 - v := by linarith
      positivity
    nlinarith [hnonneg_factor, hu_sq, hv_sq]
  have hright_le_u : 1 - t + t * v ≤ u := by
    have hu_nonneg : 0 ≤ u := by exact Real.sqrt_nonneg _
    exact (sq_le_sq₀ hright_nonneg hu_nonneg).1 hsquare
  dsimp [u, v] at hright_le_u ⊢
  linarith

/-- Coordinate form of `(V8)` in the circle-dominated wrong-half vertical
endpoint. -/
theorem wrongHalf_vertical_circle_gap
    (X Y r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (_hr0 : 0 ≤ r)
    (hs_pos : 0 < s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hX_lt_s : X < s) :
    1 - X / s ≤ Y - r * X / s := by
  let t : ℝ := X / s
  have hs0 : 0 ≤ s := le_of_lt hs_pos
  have hs_le_one : s ≤ 1 := by
    nlinarith [hunit_rs, hs0, sq_nonneg (s - 1)]
  have hr_le_sqrt : r ≤ Real.sqrt (1 - s ^ 2) := by
    have hrsq : r ^ 2 ≤ 1 - s ^ 2 := by nlinarith [hunit_rs]
    exact Real.le_sqrt_of_sq_le hrsq
  have ht0 : 0 ≤ t := div_nonneg hX_nonneg hs0
  have ht1 : t ≤ 1 := by
    dsimp [t]
    rw [div_le_iff₀ hs_pos]
    linarith
  have hsqrt_gap :=
    wrongHalf_vertical_circle_sqrt_gap t s ht0 ht1 hs0 hs_le_one
  have hY_ge_sqrt : Real.sqrt (1 - X ^ 2) ≤ Y := by
    have hinside : 0 ≤ 1 - X ^ 2 := by
      have hX_le_one : X ≤ 1 := by linarith
      nlinarith [hX_nonneg, hX_le_one]
    have hsquare : 1 - X ^ 2 ≤ Y ^ 2 := by nlinarith
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) hY_nonneg).mp (by
      rw [Real.sq_sqrt hinside]
      exact hsquare)
  have hsqrtrewrite :
      Real.sqrt (1 - t ^ 2 * s ^ 2) = Real.sqrt (1 - X ^ 2) := by
    dsimp [t]
    have harg : 1 - (X / s) ^ 2 * s ^ 2 = 1 - X ^ 2 := by
      field_simp [ne_of_gt hs_pos]
    rw [harg]
  have hright_le :
      Real.sqrt (1 - t ^ 2 * s ^ 2) - t * Real.sqrt (1 - s ^ 2) ≤
        Y - r * X / s := by
    rw [hsqrtrewrite]
    have hmul_le : r * X / s ≤ (X / s) * Real.sqrt (1 - s ^ 2) := by
      have hX_div_nonneg : 0 ≤ X / s := div_nonneg hX_nonneg hs0
      have hmul := mul_le_mul_of_nonneg_left hr_le_sqrt hX_div_nonneg
      calc
        r * X / s = r * (X / s) := by ring
        _ = (X / s) * r := by ring
        _ ≤ (X / s) * Real.sqrt (1 - s ^ 2) := hmul
    nlinarith
  exact le_trans hsqrt_gap hright_le

/-- The `A = 1/2` endpoint in the remaining wrong-half vertical branch.  This
is Sublemma `wrong-half-vertical-A-half` in scalar form. -/
theorem wrongHalf_vertical_A_half_endpoint
    (X Y r s t : ℝ)
    (hX_eq : X = t * s)
    (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1)
    (hr0 : 0 ≤ r)
    (hs_pos : 0 < s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hX_le_half : X ≤ (1 / 2 : ℝ))
    (hY_lower : ((1 : ℝ) + r + s) / 2 ≤ Y) :
    1 ≤ (X + Y) / 2 + X / (2 * s) +
      (Y - r * X / s) * max 0 ((1 / 2 : ℝ) - X) := by
  have hs0 : 0 ≤ s := le_of_lt hs_pos
  have hs_le_one : s ≤ 1 := by
    nlinarith [hunit, hs0, sq_nonneg (s - 1)]
  have hr_le_one : r ≤ 1 := by
    nlinarith [hunit, hr0, sq_nonneg (r - 1)]
  have hrs_nonneg : 0 ≤ r + s := by linarith
  have hrs_ge_one : 1 ≤ r + s := by
    have hsquares : (1 : ℝ) ^ 2 ≤ (r + s) ^ 2 := by
      nlinarith [hunit, mul_nonneg hr0 hs0]
    exact (sq_le_sq₀ (by norm_num) hrs_nonneg).1 hsquares
  have hmax : max 0 ((1 / 2 : ℝ) - X) = (1 / 2 : ℝ) - X := by
    exact max_eq_right (by linarith)
  have hX_div : X / s = t := by
    rw [hX_eq]
    field_simp [ne_of_gt hs_pos]
  have hX_div_two : X / (2 * s) = t / 2 := by
    calc
      X / (2 * s) = (X / s) / 2 := by field_simp [ne_of_gt hs_pos]
      _ = t / 2 := by rw [hX_div]
  have htr_div : r * X / s = t * r := by
    calc
      r * X / s = r * (X / s) := by ring
      _ = r * t := by rw [hX_div]
      _ = t * r := by ring
  have hbase_le :
      X / 2 + t / 2 + (((1 : ℝ) + r + s) / 2) * (1 - X) -
          t * r * ((1 / 2 : ℝ) - X) ≤
        (X + Y) / 2 + X / (2 * s) +
          (Y - r * X / s) * max 0 ((1 / 2 : ℝ) - X) := by
    rw [hmax, hX_div_two, htr_div]
    have hYdiff_nonneg : 0 ≤ Y - ((1 : ℝ) + r + s) / 2 := by linarith
    have hcoef_nonneg : 0 ≤ 1 - X := by linarith
    have hprod : 0 ≤ (Y - ((1 : ℝ) + r + s) / 2) * (1 - X) :=
      mul_nonneg hYdiff_nonneg hcoef_nonneg
    nlinarith
  have hG_nonneg :
      0 ≤ s + r - 1 - t * r * (1 + s - r) + 2 * t ^ 2 * s * r := by
    have hG0 : 0 ≤ s + r - 1 := by linarith
    have hG2 : 0 ≤ s * (1 - s + r) := by
      have hright_nonneg : 0 ≤ 1 - s + r := by linarith
      exact mul_nonneg hs0 hright_nonneg
    have hG1 : 0 ≤ s + r - 1 - r * (1 + s - r) / 2 := by
      have htarget : r * (1 + s - r) ≤ 2 * (s + r - 1) := by
        nlinarith [hunit, hs0, hr0, hs_le_one, hr_le_one, hrs_ge_one,
          sq_nonneg (s - r), sq_nonneg (1 - r), sq_nonneg (1 - s)]
      nlinarith
    have hbern :
        s + r - 1 - t * r * (1 + s - r) + 2 * t ^ 2 * s * r =
          (1 - t) ^ 2 * (s + r - 1) +
            2 * t * (1 - t) *
              (s + r - 1 - r * (1 + s - r) / 2) +
            t ^ 2 * (s * (1 - s + r)) := by
      nlinarith [hunit]
    rw [hbern]
    have ht1_nonneg : 0 ≤ 1 - t := by linarith
    have hterm0 : 0 ≤ (1 - t) ^ 2 * (s + r - 1) :=
      mul_nonneg (sq_nonneg _) hG0
    have hterm1 :
        0 ≤ 2 * t * (1 - t) *
          (s + r - 1 - r * (1 + s - r) / 2) := by
      exact mul_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) ht0) ht1_nonneg) hG1
    have hterm2 : 0 ≤ t ^ 2 * (s * (1 - s + r)) :=
      mul_nonneg (sq_nonneg _) hG2
    linarith
  have hbase_ge_one :
      1 ≤ X / 2 + t / 2 + (((1 : ℝ) + r + s) / 2) * (1 - X) -
          t * r * ((1 / 2 : ℝ) - X) := by
    have htwice :
        2 *
          (X / 2 + t / 2 + (((1 : ℝ) + r + s) / 2) * (1 - X) -
            t * r * ((1 / 2 : ℝ) - X) - 1) =
          s + r - 1 - t * r * (1 + s - r) + 2 * t ^ 2 * s * r := by
      rw [hX_eq]
      ring_nf
      nlinarith [hunit]
    have hnonneg_twice :
        0 ≤
          2 *
            (X / 2 + t / 2 + (((1 : ℝ) + r + s) / 2) * (1 - X) -
              t * r * ((1 / 2 : ℝ) - X) - 1) := by
      rw [htwice]
      exact hG_nonneg
    linarith
  exact le_trans hbase_ge_one hbase_le

/-- Packaged circle-dominated vertical endpoint. -/
theorem wrongHalf_vertical_circle_endpoint
    (X Y A r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hr0 : 0 ≤ r)
    (hs_pos : 0 < s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hX_lt_s : X < s)
    (hX_le_A : X ≤ A)
    (hendpoint : (1 : ℝ) ≤ X / 2 + Y)
    (hV9 : X * ((3 / 4 : ℝ) - X / s) ≤
      (A - (1 / 2 : ℝ)) * (1 - X / s)) :
    1 ≤ (X + Y) / 2 + X / (2 * s) +
      (Y - r * X / s) * max 0 (A - X) := by
  have hgap :=
    wrongHalf_vertical_circle_gap X Y r s hX_nonneg hY_nonneg hunit_dist
      hr0 hs_pos hunit_rs hX_lt_s
  exact wrongHalf_vertical_circle_endpoint_of_gap X Y A r s hs_pos hX_le_A
    hendpoint hgap hV9

/-- Packaged `A = 1/2` vertical endpoint with `t = X/s`. -/
theorem wrongHalf_vertical_A_half_endpoint_of_X_lt_s
    (X Y r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hr0 : 0 ≤ r)
    (hs_pos : 0 < s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hX_le_half : X ≤ (1 / 2 : ℝ))
    (hX_lt_s : X < s)
    (hY_lower : ((1 : ℝ) + r + s) / 2 ≤ Y) :
    1 ≤ (X + Y) / 2 + X / (2 * s) +
      (Y - r * X / s) * max 0 ((1 / 2 : ℝ) - X) := by
  let t : ℝ := X / s
  have hX_eq : X = t * s := by
    dsimp [t]
    field_simp [ne_of_gt hs_pos]
  have ht0 : 0 ≤ t := div_nonneg hX_nonneg (le_of_lt hs_pos)
  have ht1 : t ≤ 1 := by
    dsimp [t]
    rw [div_le_iff₀ hs_pos]
    linarith
  exact wrongHalf_vertical_A_half_endpoint X Y r s t hX_eq ht0 ht1 hr0 hs_pos
    hunit hX_le_half hY_lower

/-- Linear-programming bridge for the first endpoint in the remaining
wrong-half vertical branch.  This is the `λ = X/s` lower bound from
Sublemma `wrong-half-vertical-lp`. -/
theorem wrongHalf_vertical_lp_first_endpoint_area
    (X Y ξ ν A r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hs_pos : 0 < s)
    (hξ_lower : max 0 (A - X) ≤ ξ)
    (hcorner : (1 / 2 : ℝ) ≤ r * ξ + s * ν)
    (hrX_le_sY : r * X ≤ s * Y)
    (hendpoint :
      1 ≤ (X + Y) / 2 + X / (2 * s) +
        (Y - r * X / s) * max 0 (A - X)) :
    1 ≤ ((1 / 2 : ℝ) + ν) * X + ((1 / 2 : ℝ) + ξ) * Y := by
  have hs0 : 0 ≤ s := le_of_lt hs_pos
  have hLambda_nonneg : 0 ≤ X / s := div_nonneg hX_nonneg hs0
  have hcoef_nonneg : 0 ≤ Y - r * X / s := by
    rw [sub_nonneg]
    rw [div_le_iff₀ hs_pos]
    nlinarith
  have hcorner_scaled :
      X / (2 * s) ≤ (X / s) * (r * ξ + s * ν) := by
    have hmul := mul_le_mul_of_nonneg_left hcorner hLambda_nonneg
    calc
      X / (2 * s) = (X / s) * (1 / 2 : ℝ) := by field_simp [ne_of_gt hs_pos]
      _ ≤ (X / s) * (r * ξ + s * ν) := hmul
  have hξ_scaled :
      (Y - r * X / s) * max 0 (A - X) ≤ (Y - r * X / s) * ξ :=
    mul_le_mul_of_nonneg_left hξ_lower hcoef_nonneg
  have hlower :
      (X + Y) / 2 + X / (2 * s) +
          (Y - r * X / s) * max 0 (A - X) ≤
        (X + Y) / 2 + X * ν + Y * ξ := by
    calc
      (X + Y) / 2 + X / (2 * s) +
          (Y - r * X / s) * max 0 (A - X)
          ≤ (X + Y) / 2 + (X / s) * (r * ξ + s * ν) +
              (Y - r * X / s) * ξ := by
            nlinarith
      _ = (X + Y) / 2 + X * ν + Y * ξ := by
            field_simp [ne_of_gt hs_pos]
            ring
  have harea_rewrite :
      ((1 / 2 : ℝ) + ν) * X + ((1 / 2 : ℝ) + ξ) * Y =
        (X + Y) / 2 + X * ν + Y * ξ := by ring
  rw [harea_rewrite]
  exact le_trans hendpoint hlower

/-- Linear-programming bridge for the second endpoint in the wrong-half
vertical branch.  This is the `λ = Y/r` lower bound from
Sublemma `wrong-half-vertical-lp`. -/
theorem wrongHalf_vertical_lp_second_endpoint_area
    (X Y ξ ν r s : ℝ)
    (hY_nonneg : 0 ≤ Y)
    (hr_pos : 0 < r)
    (hν_lower : max 0 (Y - 1) ≤ ν)
    (hcorner : (1 / 2 : ℝ) ≤ r * ξ + s * ν)
    (hsY_le_rX : s * Y ≤ r * X)
    (hendpoint :
      1 ≤ (X + Y) / 2 + Y / (2 * r) +
        (X - s * Y / r) * max 0 (Y - 1)) :
    1 ≤ ((1 / 2 : ℝ) + ν) * X + ((1 / 2 : ℝ) + ξ) * Y := by
  have hr0 : 0 ≤ r := le_of_lt hr_pos
  have hLambda_nonneg : 0 ≤ Y / r := div_nonneg hY_nonneg hr0
  have hcoef_nonneg : 0 ≤ X - s * Y / r := by
    rw [sub_nonneg]
    rw [div_le_iff₀ hr_pos]
    nlinarith
  have hcorner_scaled :
      Y / (2 * r) ≤ (Y / r) * (r * ξ + s * ν) := by
    have hmul := mul_le_mul_of_nonneg_left hcorner hLambda_nonneg
    calc
      Y / (2 * r) = (Y / r) * (1 / 2 : ℝ) := by field_simp [ne_of_gt hr_pos]
      _ ≤ (Y / r) * (r * ξ + s * ν) := hmul
  have hν_scaled :
      (X - s * Y / r) * max 0 (Y - 1) ≤ (X - s * Y / r) * ν :=
    mul_le_mul_of_nonneg_left hν_lower hcoef_nonneg
  have hlower :
      (X + Y) / 2 + Y / (2 * r) +
          (X - s * Y / r) * max 0 (Y - 1) ≤
        (X + Y) / 2 + X * ν + Y * ξ := by
    calc
      (X + Y) / 2 + Y / (2 * r) +
          (X - s * Y / r) * max 0 (Y - 1)
          ≤ (X + Y) / 2 + (Y / r) * (r * ξ + s * ν) +
              (X - s * Y / r) * ν := by
            nlinarith
      _ = (X + Y) / 2 + X * ν + Y * ξ := by
            field_simp [ne_of_gt hr_pos]
            ring
  have harea_rewrite :
      ((1 / 2 : ℝ) + ν) * X + ((1 / 2 : ℝ) + ξ) * Y =
        (X + Y) / 2 + X * ν + Y * ξ := by ring
  rw [harea_rewrite]
  exact le_trans hendpoint hlower

/-- Area lower bound in the `rX ≥ sY` vertical subcase. -/
theorem wrongHalf_vertical_large_r_area
    (X Y ξ ν r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hX_lt_two : X < 2)
    (hY_nonneg : 0 ≤ Y)
    (hcenter_endpoint : (1 : ℝ) ≤ X / 2 + Y)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hsY_le_rX : s * Y ≤ r * X)
    (hν_lower : max 0 (Y - 1) ≤ ν)
    (hcorner : (1 / 2 : ℝ) ≤ r * ξ + s * ν) :
    1 ≤ ((1 / 2 : ℝ) + ν) * X + ((1 / 2 : ℝ) + ξ) * Y := by
  have hY_pos : 0 < Y := by
    by_contra hnot
    have hY_le : Y ≤ 0 := le_of_not_gt hnot
    nlinarith
  have hr_pos : 0 < r := by
    by_contra hnot
    have hr_eq : r = 0 := le_antisymm (le_of_not_gt hnot) hr0
    have hs_pos : 0 < s := by
      by_contra hsnot
      have hs_eq : s = 0 := le_antisymm (le_of_not_gt hsnot) hs0
      nlinarith
    have hsY_pos : 0 < s * Y := mul_pos hs_pos hY_pos
    nlinarith
  have hendpoint :=
    wrongHalf_vertical_large_r_endpoint X Y r s hX_nonneg hX_lt_two hY_nonneg
      hcenter_endpoint hr0 hs0 hunit hsY_le_rX
  exact wrongHalf_vertical_lp_second_endpoint_area X Y ξ ν r s hY_nonneg hr_pos
    hν_lower hcorner hsY_le_rX hendpoint

/-- Area lower bound for the `X ≥ A` first-endpoint vertical subcase. -/
theorem wrongHalf_vertical_X_ge_A_area
    (X Y ξ ν a c r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit_ac : a ^ 2 + c ^ 2 = 1)
    (hr0 : 0 ≤ r)
    (hs_pos : 0 < s)
    (hX_ge_A : (a + c) / 2 ≤ X)
    (hY_lower :
      ((1 / 2 : ℝ) + s * ((a + c) / 2) + r * ((c - a) / 2) - a * X) / c ≤
        Y)
    (hξ_lower : max 0 (((a + c) / 2) - X) ≤ ξ)
    (hcorner : (1 / 2 : ℝ) ≤ r * ξ + s * ν)
    (hrX_le_sY : r * X ≤ s * Y) :
    1 ≤ ((1 / 2 : ℝ) + ν) * X + ((1 / 2 : ℝ) + ξ) * Y := by
  have hendpoint :=
    wrongHalf_vertical_X_ge_A_endpoint X Y a c r s ha0 hac hunit_ac hr0
      hs_pos hX_ge_A hY_lower
  exact wrongHalf_vertical_lp_first_endpoint_area X Y ξ ν ((a + c) / 2) r s
    hX_nonneg hs_pos hξ_lower hcorner hrX_le_sY hendpoint

/-- Area lower bound for the `X ≥ s` first-endpoint vertical subcase. -/
theorem wrongHalf_vertical_X_ge_s_area
    (X Y ξ ν A r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hr0 : 0 ≤ r)
    (hs_pos : 0 < s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hX_ge_s : s ≤ X)
    (hrX_le_sY : r * X ≤ s * Y)
    (hξ_lower : max 0 (A - X) ≤ ξ)
    (hcorner : (1 / 2 : ℝ) ≤ r * ξ + s * ν) :
    1 ≤ ((1 / 2 : ℝ) + ν) * X + ((1 / 2 : ℝ) + ξ) * Y := by
  have hendpoint :=
    wrongHalf_vertical_X_ge_s_endpoint X Y A r s hr0 hs_pos hunit hX_ge_s
      hrX_le_sY
  exact wrongHalf_vertical_lp_first_endpoint_area X Y ξ ν A r s hX_nonneg
    hs_pos hξ_lower hcorner hrX_le_sY hendpoint

/-- Area lower bound for the circle-dominated first-endpoint vertical subcase. -/
theorem wrongHalf_vertical_circle_area
    (X Y ξ ν A r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hr0 : 0 ≤ r)
    (hs_pos : 0 < s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hX_lt_s : X < s)
    (hX_le_A : X ≤ A)
    (hcenter_endpoint : (1 : ℝ) ≤ X / 2 + Y)
    (hV9 : X * ((3 / 4 : ℝ) - X / s) ≤
      (A - (1 / 2 : ℝ)) * (1 - X / s))
    (hrX_le_sY : r * X ≤ s * Y)
    (hξ_lower : max 0 (A - X) ≤ ξ)
    (hcorner : (1 / 2 : ℝ) ≤ r * ξ + s * ν) :
    1 ≤ ((1 / 2 : ℝ) + ν) * X + ((1 / 2 : ℝ) + ξ) * Y := by
  have hendpoint :=
    wrongHalf_vertical_circle_endpoint X Y A r s hX_nonneg hY_nonneg hunit_dist
      hr0 hs_pos hunit_rs hX_lt_s hX_le_A hcenter_endpoint hV9
  exact wrongHalf_vertical_lp_first_endpoint_area X Y ξ ν A r s hX_nonneg
    hs_pos hξ_lower hcorner hrX_le_sY hendpoint

/-- Area lower bound for the `A = 1/2` first-endpoint vertical subcase. -/
theorem wrongHalf_vertical_A_half_area
    (X Y ξ ν r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hr0 : 0 ≤ r)
    (hs_pos : 0 < s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hX_le_half : X ≤ (1 / 2 : ℝ))
    (hX_lt_s : X < s)
    (hY_lower : ((1 : ℝ) + r + s) / 2 ≤ Y)
    (hrX_le_sY : r * X ≤ s * Y)
    (hξ_lower : max 0 ((1 / 2 : ℝ) - X) ≤ ξ)
    (hcorner : (1 / 2 : ℝ) ≤ r * ξ + s * ν) :
    1 ≤ ((1 / 2 : ℝ) + ν) * X + ((1 / 2 : ℝ) + ξ) * Y := by
  have hendpoint :=
    wrongHalf_vertical_A_half_endpoint_of_X_lt_s X Y r s hX_nonneg hr0 hs_pos
      hunit hX_le_half hX_lt_s hY_lower
  exact wrongHalf_vertical_lp_first_endpoint_area X Y ξ ν (1 / 2 : ℝ) r s
    hX_nonneg hs_pos hξ_lower hcorner hrX_le_sY hendpoint

/-- `X ≥ A` vertical area branch, with the `Y` lower bound extracted directly
from full separation `(WH4)`. -/
theorem wrongHalf_vertical_X_ge_A_area_of_full_separation
    (X Y ξ ν a c r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit_ac : a ^ 2 + c ^ 2 = 1)
    (hr0 : 0 ≤ r)
    (hs_pos : 0 < s)
    (hfull :
      (1 / 2 : ℝ) + (|c * s - a * r| + (a * s + c * r)) / 2 ≤
        a * X + c * Y)
    (hX_ge_A : (a + c) / 2 ≤ X)
    (hξ_lower : max 0 (((a + c) / 2) - X) ≤ ξ)
    (hcorner : (1 / 2 : ℝ) ≤ r * ξ + s * ν)
    (hrX_le_sY : r * X ≤ s * Y) :
    1 ≤ ((1 / 2 : ℝ) + ν) * X + ((1 / 2 : ℝ) + ξ) * Y := by
  have hY_lower :=
    wrongHalf_vertical_Y_lower_of_full_separation X Y a c r s ha0 hac hunit_ac
      hr0 (le_of_lt hs_pos) hfull
  exact wrongHalf_vertical_X_ge_A_area X Y ξ ν a c r s hX_nonneg ha0 hac
    hunit_ac hr0 hs_pos hX_ge_A hY_lower hξ_lower hcorner hrX_le_sY

/-- `A=1/2` vertical area branch, with the `Y` lower bound extracted directly
from full separation specialized to `a=0,c=1`. -/
theorem wrongHalf_vertical_A_half_area_of_full_separation
    (X Y ξ ν r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hr0 : 0 ≤ r)
    (hs_pos : 0 < s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hfull :
      (1 / 2 : ℝ) + (|s| + r) / 2 ≤ Y)
    (hX_le_half : X ≤ (1 / 2 : ℝ))
    (hX_lt_s : X < s)
    (hrX_le_sY : r * X ≤ s * Y)
    (hξ_lower : max 0 ((1 / 2 : ℝ) - X) ≤ ξ)
    (hcorner : (1 / 2 : ℝ) ≤ r * ξ + s * ν) :
    1 ≤ ((1 / 2 : ℝ) + ν) * X + ((1 / 2 : ℝ) + ξ) * Y := by
  have hs0 : 0 ≤ s := le_of_lt hs_pos
  have hY_lower : ((1 : ℝ) + r + s) / 2 ≤ Y := by
    rw [abs_of_nonneg hs0] at hfull
    linarith
  exact wrongHalf_vertical_A_half_area X Y ξ ν r s hX_nonneg hr0 hs_pos hunit
    hX_le_half hX_lt_s hY_lower hrX_le_sY hξ_lower hcorner


end CenterAreaLemma
