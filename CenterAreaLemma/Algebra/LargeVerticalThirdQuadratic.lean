import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section

namespace CenterAreaLemma

/-- Quadratic coefficient of the remaining `K >= 0` third-axis gap. -/
abbrev large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_q2
    (r s rC sC : ℝ) : ℝ :=
  s * rC - r * sC

/-- Linear coefficient of the remaining `K >= 0` third-axis gap. -/
abbrev large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_q1
    (r s rC sC : ℝ) : ℝ :=
  -sC / 2 + s / 2 + s * sC / 2 - s * sC ^ 2 / 2 -
    s * rC / 2 - s * rC * sC / 2 + r * sC +
    r * sC ^ 2 / 2 - r * rC * sC / 2

/-- Constant coefficient of the remaining `K >= 0` third-axis gap. -/
abbrev large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_q0
    (r s rC sC : ℝ) : ℝ :=
  sC / 2 - s * sC + s * sC ^ 2 / 2 + s * rC * sC / 2 -
    r * sC ^ 2 / 2 + r * rC * sC / 2

/-- Dot-product coefficient used in the endpoint form of the third-axis gap. -/
abbrev large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_A
    (r s rC sC : ℝ) : ℝ :=
  r * rC + s * sC

/-- Signed SAT threshold in the `K >= 0` endpoint form. -/
abbrev large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_H
    (r s rC sC : ℝ) : ℝ :=
  (1 / 2 : ℝ) +
    (large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_A r s rC sC +
      large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_q2 r s rC sC) / 2

/-- Left endpoint value of the remaining `K >= 0` third-axis gap. -/
abbrev large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_C0
    (r s rC sC : ℝ) : ℝ :=
  sC * (large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_H r s rC sC - s)

/-- Right endpoint value of the remaining `K >= 0` third-axis gap. -/
abbrev large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_D0
    (_r s rC sC : ℝ) : ℝ :=
  s * ((1 + rC - sC) / 2)

/-- Middle coefficient of the endpoint form of the remaining third-axis gap. -/
abbrev large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_E0
    (r s rC sC : ℝ) : ℝ :=
  large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_C0 r s rC sC +
    large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_D0 r s rC sC -
      large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_q2 r s rC sC

abbrev large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_a
    (t : ℝ) : ℝ :=
  1 + t ^ 2

abbrev large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_c
    (w : ℝ) : ℝ :=
  1 + w ^ 2

abbrev large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_U
    (t w : ℝ) : ℝ :=
  1 - t - w - t * w

abbrev large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_V
    (t w : ℝ) : ℝ :=
  1 + t + w - t * w

abbrev large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_L
    (t w : ℝ) : ℝ :=
  w * (1 - w) + t ^ 2 * (2 + w + w ^ 2)

abbrev large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_R
    (t w : ℝ) : ℝ :=
  t * (1 + t) ^ 2 - (1 - t) ^ 2 * w

abbrev large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_F
    (t w : ℝ) : ℝ :=
  large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_V t w *
      large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_L t w +
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_R t w *
      large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_c w

abbrev large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_scale
    (t w : ℝ) : ℝ :=
  large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_a t ^ 2 *
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_c w ^ 2

private theorem large_vertical_nonaxis_ne_frame_sat_third_quadratic_nonneg_of_discriminant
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

private theorem large_vertical_nonaxis_ne_frame_sat_third_quadratic_nonneg_of_coeff_split
    (a b c x : ℝ)
    (hx0 : 0 ≤ x)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hdisc_of_b_neg : b < 0 -> b ^ 2 ≤ 4 * a * c) :
    0 ≤ a * x ^ 2 + b * x + c := by
  by_cases hb0 : 0 ≤ b
  · have hquad_nonneg : 0 ≤ a * x ^ 2 := mul_nonneg ha0 (sq_nonneg x)
    have hlin_nonneg : 0 ≤ b * x := mul_nonneg hb0 hx0
    linarith
  · have hb_neg : b < 0 := lt_of_not_ge hb0
    have hdisc : b ^ 2 ≤ 4 * a * c := hdisc_of_b_neg hb_neg
    have ha_pos : 0 < a := by
      by_contra hnot
      have ha_nonpos : a ≤ 0 := le_of_not_gt hnot
      have ha_eq : a = 0 := le_antisymm ha_nonpos ha0
      have hb_sq_nonpos : b ^ 2 ≤ 0 := by nlinarith
      have hb_eq : b = 0 := by nlinarith
      linarith
    exact
      large_vertical_nonaxis_ne_frame_sat_third_quadratic_nonneg_of_discriminant
        a b c x ha_pos hdisc

private theorem large_vertical_nonaxis_ne_frame_sat_third_endpoint_quadratic_identity
    (C D K X : ℝ) :
    C * (1 - X) ^ 2 + D * X ^ 2 + (C + D - K) * X * (1 - X) =
      K * X ^ 2 + (D - C - K) * X + C := by
  ring

private theorem large_vertical_nonaxis_ne_frame_sat_third_endpoint_quadratic_nonneg
    (C D K X : ℝ)
    (hX0 : 0 ≤ X)
    (hX1 : X ≤ 1)
    (hC : 0 ≤ C)
    (hD : 0 ≤ D)
    (hcap_of_E_neg : C + D - K < 0 -> (K - C - D) ^ 2 ≤ 4 * C * D) :
    0 ≤ C * (1 - X) ^ 2 + D * X ^ 2 + (C + D - K) * X * (1 - X) := by
  by_cases hE_nonneg : 0 ≤ C + D - K
  · have h1X : 0 ≤ 1 - X := by linarith
    have hleft : 0 ≤ C * (1 - X) ^ 2 := mul_nonneg hC (sq_nonneg _)
    have hright : 0 ≤ D * X ^ 2 := mul_nonneg hD (sq_nonneg _)
    have hmiddle : 0 ≤ (C + D - K) * X * (1 - X) := by
      exact mul_nonneg (mul_nonneg hE_nonneg hX0) h1X
    linarith
  · have hE_neg : C + D - K < 0 := lt_of_not_ge hE_nonneg
    have hK_pos : 0 < K := by nlinarith [hC, hD, hE_neg]
    have hcap : (K - C - D) ^ 2 ≤ 4 * C * D := hcap_of_E_neg hE_neg
    have hdisc : (D - C - K) ^ 2 ≤ 4 * K * C := by
      have hnonneg : 0 ≤ 4 * C * D - (K - C - D) ^ 2 := by linarith
      have hid :
          4 * C * D - (K - C - D) ^ 2 =
            4 * K * C - (D - C - K) ^ 2 := by
        ring
      rw [hid] at hnonneg
      linarith
    have hpoly :
        0 ≤ K * X ^ 2 + (D - C - K) * X + C :=
      large_vertical_nonaxis_ne_frame_sat_third_quadratic_nonneg_of_discriminant
        K (D - C - K) C X hK_pos hdisc
    have hid :=
      large_vertical_nonaxis_ne_frame_sat_third_endpoint_quadratic_identity C D K X
    rwa [hid]

theorem large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_C0_eq_q0
    (r s rC sC : ℝ) :
    large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_C0 r s rC sC =
      large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_q0 r s rC sC := by
  dsimp [large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_C0,
    large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_H,
    large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_A,
    large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_q2,
    large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_q0]
  ring

theorem large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_q1_endpoint_identity
    (r s rC sC : ℝ) :
    large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_q1 r s rC sC =
      large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_D0 r s rC sC -
        large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_C0 r s rC sC -
          large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_q2 r s rC sC := by
  dsimp [large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_D0,
    large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_C0,
    large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_H,
    large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_A,
    large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_q2,
    large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_q1]
  ring

/-- Constant-term certificate for the remaining `K >= 0` third-axis gap. -/
theorem large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_q0_nonneg
    (r s rC sC : ℝ)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hK_nonneg : 0 ≤ s * rC - r * sC)
    (_hslope_pos : 0 < s / 2 - r) :
    0 ≤ large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_q0 r s rC sC := by
  let A : ℝ := r * rC + s * sC
  let K : ℝ := s * rC - r * sC
  let H : ℝ := (1 / 2 : ℝ) + (A + K) / 2
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    exact add_nonneg (mul_nonneg hr0 hrC0) (mul_nonneg hs0 hsC0)
  have hK_nonneg' : 0 ≤ K := by
    simpa [K] using hK_nonneg
  have hAK_unit : A ^ 2 + K ^ 2 = 1 := by
    calc
      A ^ 2 + K ^ 2 = (r ^ 2 + s ^ 2) * (rC ^ 2 + sC ^ 2) := by
        dsimp [A, K]
        ring
      _ = 1 := by
        rw [hunit, hunitC]
        norm_num
  have hA_K_ge_one : (1 : ℝ) ≤ A + K := by
    have hsum_nonneg : 0 ≤ A + K := add_nonneg hA_nonneg hK_nonneg'
    have hsum_sq : (1 : ℝ) ^ 2 ≤ (A + K) ^ 2 := by
      have hcross : 0 ≤ 2 * A * K :=
        mul_nonneg (mul_nonneg (by norm_num) hA_nonneg) hK_nonneg'
      calc
        (1 : ℝ) ^ 2 = A ^ 2 + K ^ 2 := by
          rw [hAK_unit]
          norm_num
        _ ≤ A ^ 2 + K ^ 2 + 2 * A * K := by linarith
        _ = (A + K) ^ 2 := by ring
    exact (sq_le_sq₀ zero_le_one hsum_nonneg).mp hsum_sq
  have hH_ge_one : (1 : ℝ) ≤ H := by
    dsimp [H]
    linarith
  have hs_le_one : s ≤ 1 := by
    nlinarith [hunit, hs0, sq_nonneg r, sq_nonneg (s - 1)]
  have hH_minus_s_nonneg : 0 ≤ H - s := by
    linarith
  have hq0_identity :
      large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_q0 r s rC sC =
        sC * (H - s) := by
    dsimp [large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_q0, H, A, K]
    ring
  rw [hq0_identity]
  exact mul_nonneg hsC0 hH_minus_s_nonneg

private theorem large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_of_scaled_half_angle
    (K C D E P U V L F c t w : ℝ)
    (hP_pos : 0 < P)
    (hU0 : 0 ≤ U)
    (hC_scaled : C * P = U * V * L)
    (hD_scaled : D * P = (1 - t ^ 2) * (t + w) * V * c)
    (hE_scaled : E * P = U * F)
    (hKCD : K - C - D = -E)
    (hcore :
      U * F ^ 2 ≤ 4 * (1 - t ^ 2) * (t + w) * V ^ 2 * L * c) :
    (K - C - D) ^ 2 ≤ 4 * C * D := by
  have hcoreU :
      U * (U * F ^ 2) ≤
        U * (4 * (1 - t ^ 2) * (t + w) * V ^ 2 * L * c) :=
    mul_le_mul_of_nonneg_left hcore hU0
  have hscaled :
      (E * P) ^ 2 ≤ 4 * (C * P) * (D * P) := by
    rw [hE_scaled, hC_scaled, hD_scaled]
    nlinarith [hcoreU]
  have hscaled' :
      E ^ 2 * P ^ 2 ≤ 4 * C * D * P ^ 2 := by
    nlinarith [hscaled]
  have hP_sq_pos : 0 < P ^ 2 := by positivity
  have hE_cap : E ^ 2 ≤ 4 * C * D := by
    by_contra hnot
    have hlt : 4 * C * D < E ^ 2 := lt_of_not_ge hnot
    have hmul_lt : 4 * C * D * P ^ 2 < E ^ 2 * P ^ 2 :=
      mul_lt_mul_of_pos_right hlt hP_sq_pos
    nlinarith
  rw [hKCD]
  simpa using hE_cap

private theorem large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_core_chain
    (U V L R F c B : ℝ)
    (hU0 : 0 ≤ U)
    (hV0 : 0 ≤ V)
    (hV_sq_ge_one : (1 : ℝ) ≤ V ^ 2)
    (hL0 : 0 ≤ L)
    (hc0 : 0 ≤ c)
    (hB0 : 0 ≤ B)
    (hF_def : F = V * L + R * c)
    (hF_neg : F < 0)
    (hm0 : 0 ≤ -R)
    (hbase : U * (-R) ^ 2 * c ≤ L * B) :
    U * F ^ 2 ≤ B * V ^ 2 * L * c := by
  have hVL0 : 0 ≤ V * L := mul_nonneg hV0 hL0
  have hminusF_nonneg : 0 ≤ -F := by linarith
  have hmcc0 : 0 ≤ (-R) * c := mul_nonneg hm0 hc0
  have hminusF_le : -F ≤ (-R) * c := by
    have hstep : -(V * L) + (-R) * c ≤ (-R) * c := by
      simpa [add_comm] using add_le_add_right (neg_nonpos.mpr hVL0) ((-R) * c)
    calc
      -F = -(V * L) + (-R) * c := by
        rw [hF_def]
        ring
      _ ≤ (-R) * c := hstep
  have hF_sq_le : F ^ 2 ≤ ((-R) * c) ^ 2 := by
    have hs := (sq_le_sq₀ hminusF_nonneg hmcc0).2 hminusF_le
    calc
      F ^ 2 = (-F) ^ 2 := (neg_sq F).symm
      _ ≤ ((-R) * c) ^ 2 := hs
  have hUF_sq_le : U * F ^ 2 ≤ U * (-R) ^ 2 * c ^ 2 := by
    have htmp : U * F ^ 2 ≤ U * (((-R) * c) ^ 2) :=
      mul_le_mul_of_nonneg_left hF_sq_le hU0
    calc
      U * F ^ 2 ≤ U * ((-R) * c) ^ 2 := htmp
      _ = U * (-R) ^ 2 * c ^ 2 := by ring
  have hbase_c : U * (-R) ^ 2 * c ^ 2 ≤ L * B * c := by
    have htmp : (U * (-R) ^ 2 * c) * c ≤ (L * B) * c :=
      mul_le_mul_of_nonneg_right hbase hc0
    calc
      U * (-R) ^ 2 * c ^ 2 = (U * (-R) ^ 2 * c) * c := by ring
      _ ≤ (L * B) * c := htmp
      _ = L * B * c := by ring
  have hwithV : L * B * c ≤ B * V ^ 2 * L * c := by
    have hBLc0 : 0 ≤ B * L * c := mul_nonneg (mul_nonneg hB0 hL0) hc0
    have htmp : B * L * c * 1 ≤ B * L * c * V ^ 2 :=
      mul_le_mul_of_nonneg_left hV_sq_ge_one hBLc0
    calc
      L * B * c = B * L * c * 1 := by ring
      _ ≤ B * L * c * V ^ 2 := htmp
      _ = B * V ^ 2 * L * c := by ring
  exact le_trans hUF_sq_le (le_trans hbase_c hwithV)

private theorem large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_V_sq_ge_one
    (t w V : ℝ)
    (ht0 : 0 ≤ t)
    (ht_half : t < (1 / 2 : ℝ))
    (hw0 : 0 ≤ w)
    (hV_def : V = 1 + t + w - t * w) :
    (1 : ℝ) ≤ V ^ 2 := by
  have h1mt0 : 0 ≤ 1 - t := by linarith
  have hw1mt0 : 0 ≤ w * (1 - t) := mul_nonneg hw0 h1mt0
  have hV_ge_one : (1 : ℝ) ≤ V := by
    rw [hV_def]
    nlinarith
  have hsq := (sq_le_sq₀ zero_le_one (le_trans zero_le_one hV_ge_one)).mpr hV_ge_one
  norm_num at hsq ⊢
  exact hsq

private theorem large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_L_nonneg
    (t w L : ℝ)
    (_ht0 : 0 ≤ t)
    (hw0 : 0 ≤ w)
    (hw1 : w ≤ 1)
    (hL_def : L = w * (1 - w) + t ^ 2 * (2 + w + w ^ 2)) :
    0 ≤ L := by
  have h1mw0 : 0 ≤ 1 - w := by linarith
  have hleft : 0 ≤ w * (1 - w) := mul_nonneg hw0 h1mw0
  have ht_sq0 : 0 ≤ t ^ 2 := sq_nonneg t
  have hright_factor : 0 ≤ 2 + w + w ^ 2 := by nlinarith [hw0, sq_nonneg w]
  have hright : 0 ≤ t ^ 2 * (2 + w + w ^ 2) :=
    mul_nonneg ht_sq0 hright_factor
  rw [hL_def]
  exact add_nonneg hleft hright

private theorem large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_neg_R_nonneg
    (V L R F c : ℝ)
    (hV0 : 0 ≤ V)
    (hL0 : 0 ≤ L)
    (hc_pos : 0 < c)
    (hF_def : F = V * L + R * c)
    (hF_neg : F < 0) :
    0 ≤ -R := by
  have hVL0 : 0 ≤ V * L := mul_nonneg hV0 hL0
  by_contra hnot
  have hR_pos : 0 < R := by linarith
  have hRc0 : 0 ≤ R * c := le_of_lt (mul_pos hR_pos hc_pos)
  have hF0 : 0 ≤ F := by
    rw [hF_def]
    exact add_nonneg hVL0 hRc0
  linarith

private theorem large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_neg_R_le_w
    (t w R : ℝ)
    (ht0 : 0 ≤ t)
    (ht_half : t < (1 / 2 : ℝ))
    (hw0 : 0 ≤ w)
    (hR_def : R = t * (1 + t) ^ 2 - (1 - t) ^ 2 * w) :
    -R ≤ w := by
  have hsq_le_one : (1 - t) ^ 2 ≤ 1 := by nlinarith
  have hpart_le : (1 - t) ^ 2 * w ≤ 1 * w :=
    mul_le_mul_of_nonneg_right hsq_le_one hw0
  have ht_term0 : 0 ≤ t * (1 + t) ^ 2 :=
    mul_nonneg ht0 (sq_nonneg (1 + t))
  calc
    -R = (1 - t) ^ 2 * w - t * (1 + t) ^ 2 := by
      rw [hR_def]
      ring
    _ ≤ (1 - t) ^ 2 * w := by linarith
    _ ≤ w := by simpa using hpart_le

private theorem large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_base_bound
    (t w U L R c B : ℝ)
    (ht0 : 0 ≤ t)
    (ht_half : t < (1 / 2 : ℝ))
    (hw0 : 0 ≤ w)
    (hw1 : w ≤ 1)
    (hU0 : 0 ≤ U)
    (hm0 : 0 ≤ -R)
    (hU_def : U = 1 - t - w - t * w)
    (hL_def : L = w * (1 - w) + t ^ 2 * (2 + w + w ^ 2))
    (hR_def : R = t * (1 + t) ^ 2 - (1 - t) ^ 2 * w)
    (hc_def : c = 1 + w ^ 2)
    (hB_def : B = 4 * (1 - t ^ 2) * (t + w)) :
    U * (-R) ^ 2 * c ≤ L * B := by
  have h1mw0 : 0 ≤ 1 - w := by linarith
  have h1pw0 : 0 ≤ 1 + w := by linarith
  have ht1pw0 : 0 ≤ t * (1 + w) := mul_nonneg ht0 h1pw0
  have hU_le : U ≤ 1 - w := by
    rw [hU_def]
    nlinarith
  have hm_le_w :
      -R ≤ w :=
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_neg_R_le_w
      t w R ht0 ht_half hw0 hR_def
  have hm_sq_le : (-R) ^ 2 ≤ w ^ 2 :=
    (sq_le_sq₀ hm0 hw0).mpr hm_le_w
  have hc0 : 0 ≤ c := by
    rw [hc_def]
    nlinarith [sq_nonneg w]
  have hL0 : 0 ≤ L :=
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_L_nonneg
      t w L ht0 hw0 hw1 hL_def
  have hU_m_sq_le : U * (-R) ^ 2 ≤ (1 - w) * w ^ 2 := by
    calc
      U * (-R) ^ 2 ≤ (1 - w) * (-R) ^ 2 :=
        mul_le_mul_of_nonneg_right hU_le (sq_nonneg (-R))
      _ ≤ (1 - w) * w ^ 2 :=
        mul_le_mul_of_nonneg_left hm_sq_le h1mw0
  have hpre : U * (-R) ^ 2 * c ≤ (1 - w) * w ^ 2 * c :=
    mul_le_mul_of_nonneg_right hU_m_sq_le hc0
  have hL_lower : w * (1 - w) ≤ L := by
    have hright_factor : 0 ≤ 2 + w + w ^ 2 := by nlinarith [hw0, sq_nonneg w]
    have hright : 0 ≤ t ^ 2 * (2 + w + w ^ 2) :=
      mul_nonneg (sq_nonneg t) hright_factor
    rw [hL_def]
    linarith
  have hwc_nonneg : 0 ≤ w * c := mul_nonneg hw0 hc0
  have hwc_le_B : w * c ≤ B := by
    have hw_sq_le_one : w ^ 2 ≤ 1 := by nlinarith
    have hw_cube_le_w : w * w ^ 2 ≤ w * 1 :=
      mul_le_mul_of_nonneg_left hw_sq_le_one hw0
    have hwc_le_two_w : w * c ≤ 2 * w := by
      rw [hc_def]
      nlinarith
    have hfactor : (3 : ℝ) ≤ 4 * (1 - t ^ 2) := by nlinarith
    have htw0 : 0 ≤ t + w := by linarith
    have hfactor_mul : 3 * (t + w) ≤ 4 * (1 - t ^ 2) * (t + w) :=
      mul_le_mul_of_nonneg_right hfactor htw0
    have htwo_w_le : 2 * w ≤ 3 * (t + w) := by nlinarith
    rw [hB_def]
    linarith
  have hprod :
      w * (1 - w) * (w * c) ≤ L * B :=
    mul_le_mul hL_lower hwc_le_B hwc_nonneg hL0
  calc
    U * (-R) ^ 2 * c ≤ (1 - w) * w ^ 2 * c := hpre
    _ = w * (1 - w) * (w * c) := by ring
    _ ≤ L * B := hprod

private theorem large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_half_angle_core
    (t w : ℝ)
    (ht0 : 0 ≤ t)
    (ht_half : t < (1 / 2 : ℝ))
    (hw0 : 0 ≤ w)
    (hw1 : w ≤ 1)
    (hU0 :
      0 ≤ large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_U t w)
    (hF_neg :
      large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_F t w < 0) :
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_U t w *
        large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_F t w ^ 2 ≤
      4 * (1 - t ^ 2) * (t + w) *
        large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_V t w ^ 2 *
          large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_L t w *
            large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_c w := by
  let U : ℝ := large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_U t w
  let V : ℝ := large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_V t w
  let L : ℝ := large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_L t w
  let R : ℝ := large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_R t w
  let F : ℝ := large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_F t w
  let c : ℝ := large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_c w
  let B : ℝ := 4 * (1 - t ^ 2) * (t + w)
  have hV_sq_ge_one : (1 : ℝ) ≤ V ^ 2 :=
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_V_sq_ge_one
      t w V ht0 ht_half hw0 rfl
  have hV0 : 0 ≤ V := by
    have hV_ge_one : (1 : ℝ) ≤ V := by
      have h1mt0 : 0 ≤ 1 - t := by linarith
      have hw1mt0 : 0 ≤ w * (1 - t) := mul_nonneg hw0 h1mt0
      dsimp [V, large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_V]
      nlinarith
    linarith
  have hL0 : 0 ≤ L :=
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_L_nonneg
      t w L ht0 hw0 hw1 rfl
  have hc_pos : 0 < c := by
    dsimp [c, large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_c]
    nlinarith [sq_nonneg w]
  have hc0 : 0 ≤ c := le_of_lt hc_pos
  have hB0 : 0 ≤ B := by
    have hone_minus_t_sq : 0 ≤ 1 - t ^ 2 := by nlinarith
    have htw0 : 0 ≤ t + w := by linarith
    dsimp [B]
    positivity
  have hF_def : F = V * L + R * c := rfl
  have hF_neg' : F < 0 := by
    simpa [F] using hF_neg
  have hm0 : 0 ≤ -R :=
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_neg_R_nonneg
      V L R F c hV0 hL0 hc_pos hF_def hF_neg'
  have hU0' : 0 ≤ U := by
    simpa [U] using hU0
  have hbase : U * (-R) ^ 2 * c ≤ L * B :=
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_base_bound
      t w U L R c B ht0 ht_half hw0 hw1 hU0' hm0 rfl rfl rfl rfl rfl
  have hchain :
      U * F ^ 2 ≤ B * V ^ 2 * L * c :=
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_core_chain
      U V L R F c B hU0' hV0 hV_sq_ge_one hL0 hc0 hB0 hF_def hF_neg'
      hm0 hbase
  simpa [U, V, L, R, F, c, B] using hchain

private theorem large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_F_neg_of_scaled_E
    (E P U F : ℝ)
    (hE_neg : E < 0)
    (hP_pos : 0 < P)
    (hU0 : 0 ≤ U)
    (hE_scaled : E * P = U * F) :
    F < 0 := by
  have hEP_neg : E * P < 0 := mul_neg_of_neg_of_pos hE_neg hP_pos
  have hUF_neg : U * F < 0 := by
    rw [← hE_scaled]
    exact hEP_neg
  have hU_pos : 0 < U := by
    by_contra hnot
    have hU_eq : U = 0 := le_antisymm (le_of_not_gt hnot) hU0
    rw [hU_eq] at hUF_neg
    norm_num at hUF_neg
  by_contra hnot
  have hF0 : 0 ≤ F := le_of_not_gt hnot
  have hUF0 : 0 ≤ U * F := mul_nonneg (le_of_lt hU_pos) hF0
  linarith

private theorem large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_half_angle_basic_params
    (r s rC sC : ℝ)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hK_nonneg : 0 ≤ s * rC - r * sC)
    (hslope_pos : 0 < s / 2 - r) :
    ∃ t w : ℝ,
      t = r / (1 + s) ∧
      w =
        (s * rC - r * sC) /
          (1 + (r * rC + s * sC)) ∧
      0 ≤ t ∧ t < (1 / 2 : ℝ) ∧ 0 ≤ w ∧ w ≤ 1 ∧
      0 < large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_scale t w := by
  let A : ℝ := r * rC + s * sC
  let K : ℝ := s * rC - r * sC
  let t : ℝ := r / (1 + s)
  let w : ℝ := K / (1 + A)
  have hs_pos : 0 < s := by linarith
  have hs_le_one : s ≤ 1 := by
    nlinarith [hunit, hs0, sq_nonneg r, sq_nonneg (s - 1)]
  have hden_t_pos : 0 < 1 + s := by linarith
  have ht0 : 0 ≤ t := by
    dsimp [t]
    exact div_nonneg hr0 (le_of_lt hden_t_pos)
  have ht_half : t < (1 / 2 : ℝ) := by
    dsimp [t]
    rw [div_lt_iff₀ hden_t_pos]
    nlinarith [hslope_pos]
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    exact add_nonneg (mul_nonneg hr0 hrC0) (mul_nonneg hs0 hsC0)
  have hden_w_pos : 0 < 1 + A := by linarith
  have hK_nonneg' : 0 ≤ K := by
    simpa [K] using hK_nonneg
  have hw0 : 0 ≤ w := by
    dsimp [w]
    exact div_nonneg hK_nonneg' (le_of_lt hden_w_pos)
  have hAK_unit : A ^ 2 + K ^ 2 = 1 := by
    calc
      A ^ 2 + K ^ 2 = (r ^ 2 + s ^ 2) * (rC ^ 2 + sC ^ 2) := by
        dsimp [A, K]
        ring
      _ = 1 := by
        rw [hunit, hunitC]
        norm_num
  have hK_le_one : K ≤ 1 := by
    nlinarith [hAK_unit, hK_nonneg', sq_nonneg A, sq_nonneg (K - 1)]
  have hK_le_one_plus_A : K ≤ 1 + A := by linarith
  have hw1 : w ≤ 1 := by
    dsimp [w]
    rw [div_le_iff₀ hden_w_pos]
    linarith
  have hscale_pos :
      0 < large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_scale t w := by
    dsimp [large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_scale,
      large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_a,
      large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_c]
    positivity
  exact ⟨t, w, rfl, rfl, ht0, ht_half, hw0, hw1, hscale_pos⟩

private theorem large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_rs_of_t
    (r s t : ℝ)
    (ht_def : t = r / (1 + s))
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1) :
    r = 2 * t / (1 + t ^ 2) ∧
      s = (1 - t ^ 2) / (1 + t ^ 2) := by
  have hden_s_pos : 0 < 1 + s := by linarith
  constructor
  · rw [ht_def]
    field_simp [ne_of_gt hden_s_pos]
    have hden_eq : (1 + s) ^ 2 + r ^ 2 = 2 * (1 + s) := by
      nlinarith [hunit]
    rw [hden_eq]
    ring
  · rw [ht_def]
    field_simp [ne_of_gt hden_s_pos]
    have hden_eq : (1 + s) ^ 2 + r ^ 2 = 2 * (1 + s) := by
      nlinarith [hunit]
    rw [hden_eq]
    nlinarith [hunit]

private theorem large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_AK_of_w
    (A K w : ℝ)
    (hw_def : w = K / (1 + A))
    (hA0 : 0 ≤ A)
    (hAK_unit : A ^ 2 + K ^ 2 = 1) :
    K = 2 * w / (1 + w ^ 2) ∧
      A = (1 - w ^ 2) / (1 + w ^ 2) := by
  have hden_A_pos : 0 < 1 + A := by linarith
  constructor
  · rw [hw_def]
    field_simp [ne_of_gt hden_A_pos]
    have hden_eq : (1 + A) ^ 2 + K ^ 2 = 2 * (1 + A) := by
      nlinarith [hAK_unit]
    rw [hden_eq]
    ring
  · rw [hw_def]
    field_simp [ne_of_gt hden_A_pos]
    have hden_eq : (1 + A) ^ 2 + K ^ 2 = 2 * (1 + A) := by
      nlinarith [hAK_unit]
    rw [hden_eq]
    nlinarith [hAK_unit]

private theorem large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_rC_sC_of_AK
    (r s rC sC A K : ℝ)
    (hA_def : A = r * rC + s * sC)
    (hK_def : K = s * rC - r * sC)
    (hunit : r ^ 2 + s ^ 2 = 1) :
    rC = r * A + s * K ∧
      sC = s * A - r * K := by
  constructor
  · rw [hA_def, hK_def]
    calc
      rC = rC * (r ^ 2 + s ^ 2) := by
        rw [hunit]
        ring
      _ = r * (r * rC + s * sC) + s * (s * rC - r * sC) := by ring
  · rw [hA_def, hK_def]
    calc
      sC = sC * (r ^ 2 + s ^ 2) := by
        rw [hunit]
        ring
      _ = s * (r * rC + s * sC) - r * (s * rC - r * sC) := by ring

private theorem large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_D_scaled_identity_model
    (t w : ℝ) :
    let a : ℝ := 1 + t ^ 2
    let c : ℝ := 1 + w ^ 2
    let r : ℝ := 2 * t / a
    let s : ℝ := (1 - t ^ 2) / a
    let A : ℝ := (1 - w ^ 2) / c
    let K : ℝ := 2 * w / c
    let rC : ℝ := r * A + s * K
    let sC : ℝ := s * A - r * K
    large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_D0 r s rC sC *
        large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_scale t w =
      (1 - t ^ 2) * (t + w) *
        large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_V t w *
          large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_c w := by
  intro a c r s A K rC sC
  have ha_ne : a ≠ 0 := by positivity
  have hc_ne : c ≠ 0 := by positivity
  dsimp [large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_D0,
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_scale,
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_a,
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_c,
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_V,
    a, c, r, s, A, K, rC, sC]
  field_simp [ha_ne, hc_ne]
  ring

private theorem large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_D_scaled_identity
    (r s rC sC t w : ℝ)
    (ht_def : t = r / (1 + s))
    (hw_def :
      w =
        (s * rC - r * sC) /
          (1 + (r * rC + s * sC)))
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1) :
    large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_D0 r s rC sC *
        large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_scale t w =
      (1 - t ^ 2) * (t + w) *
        large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_V t w *
          large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_c w := by
  let A : ℝ := r * rC + s * sC
  let K : ℝ := s * rC - r * sC
  have hrs :=
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_rs_of_t
      r s t ht_def hs0 hunit
  have hA0 : 0 ≤ A := by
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
  have hAK :=
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_AK_of_w
      A K w (by simpa [A, K] using hw_def) hA0 hAK_unit
  have hframe :=
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_rC_sC_of_AK
      r s rC sC A K rfl rfl hunit
  simpa [A, K, hrs.1, hrs.2, hAK.1, hAK.2, hframe.1, hframe.2] using
    (large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_D_scaled_identity_model t w)

private theorem large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_sC_scaled_identity_model
    (t w : ℝ) :
    let a : ℝ := 1 + t ^ 2
    let c : ℝ := 1 + w ^ 2
    let r : ℝ := 2 * t / a
    let s : ℝ := (1 - t ^ 2) / a
    let A : ℝ := (1 - w ^ 2) / c
    let K : ℝ := 2 * w / c
    let sC : ℝ := s * A - r * K
    sC * a * c = (1 - t ^ 2) * (1 - w ^ 2) - 4 * t * w := by
  intro a c r s A K sC
  have ha_ne : a ≠ 0 := by positivity
  have hc_ne : c ≠ 0 := by positivity
  dsimp [a, c, r, s, A, K, sC]
  field_simp [ha_ne, hc_ne]
  ring

private theorem large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_U_nonneg_of_sC_num
    (t w : ℝ)
    (ht0 : 0 ≤ t)
    (ht_half : t < (1 / 2 : ℝ))
    (hw0 : 0 ≤ w)
    (hnum :
      0 ≤ (1 - t ^ 2) * (1 - w ^ 2) - 4 * t * w) :
    0 ≤ large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_U t w := by
  let U : ℝ := large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_U t w
  let V : ℝ := large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_V t w
  have hV_pos : 0 < V := by
    have h1mt0 : 0 ≤ 1 - t := by linarith
    have hw1mt0 : 0 ≤ w * (1 - t) := mul_nonneg hw0 h1mt0
    dsimp [V, large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_V]
    nlinarith
  have hfactor :
      (1 - t ^ 2) * (1 - w ^ 2) - 4 * t * w = U * V := by
    dsimp [U, V, large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_U,
      large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_V]
    ring
  have hUV : 0 ≤ U * V := by
    rwa [hfactor] at hnum
  exact (mul_nonneg_iff_of_pos_right hV_pos).mp hUV

private theorem large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_U_nonneg
    (r s rC sC t w : ℝ)
    (ht_def : t = r / (1 + s))
    (hw_def :
      w =
        (s * rC - r * sC) /
          (1 + (r * rC + s * sC)))
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hK_nonneg : 0 ≤ s * rC - r * sC)
    (hslope_pos : 0 < s / 2 - r)
    (_hE0_neg :
      large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_E0 r s rC sC < 0) :
    0 ≤ large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_U t w := by
  obtain ⟨t0, w0, ht0_def, hw0_def, ht0_nonneg, ht0_half, hw0_nonneg,
      _hw0_le_one, _hscale_pos⟩ :=
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_half_angle_basic_params
      r s rC sC hr0 hs0 hunit hrC0 hsC0 hunitC hK_nonneg hslope_pos
  have ht0_eq : t0 = t := by
    rw [ht0_def, ← ht_def]
  have hw0_eq : w0 = w := by
    rw [hw0_def, ← hw_def]
  have ht_nonneg : 0 ≤ t := by
    simpa [ht0_eq] using ht0_nonneg
  have ht_half : t < (1 / 2 : ℝ) := by
    simpa [ht0_eq] using ht0_half
  have hw_nonneg : 0 ≤ w := by
    simpa [hw0_eq] using hw0_nonneg
  let A : ℝ := r * rC + s * sC
  let K : ℝ := s * rC - r * sC
  have hrs :=
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_rs_of_t
      r s t ht_def hs0 hunit
  have hA0 : 0 ≤ A := by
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
  have hAK :=
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_AK_of_w
      A K w (by simpa [A, K] using hw_def) hA0 hAK_unit
  have hframe :=
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_rC_sC_of_AK
      r s rC sC A K rfl rfl hunit
  have hsC_scaled :
      sC * (1 + t ^ 2) * (1 + w ^ 2) =
        (1 - t ^ 2) * (1 - w ^ 2) - 4 * t * w := by
    simpa [A, K, hrs.1, hrs.2, hAK.1, hAK.2, hframe.2] using
      (large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_sC_scaled_identity_model t w)
  have hsC_scaled_nonneg : 0 ≤ sC * (1 + t ^ 2) * (1 + w ^ 2) := by
    exact mul_nonneg (mul_nonneg hsC0 (by positivity)) (by positivity)
  have hnum :
      0 ≤ (1 - t ^ 2) * (1 - w ^ 2) - 4 * t * w := by
    rwa [hsC_scaled] at hsC_scaled_nonneg
  exact
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_U_nonneg_of_sC_num
      t w ht_nonneg ht_half hw_nonneg hnum

private theorem large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_C_scaled_identity_model
    (t w : ℝ) :
    let a : ℝ := 1 + t ^ 2
    let c : ℝ := 1 + w ^ 2
    let r : ℝ := 2 * t / a
    let s : ℝ := (1 - t ^ 2) / a
    let A : ℝ := (1 - w ^ 2) / c
    let K : ℝ := 2 * w / c
    let rC : ℝ := r * A + s * K
    let sC : ℝ := s * A - r * K
    large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_C0 r s rC sC *
        large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_scale t w =
      large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_U t w *
        large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_V t w *
          large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_L t w := by
  intro a c r s A K rC sC
  have ha_ne : a ≠ 0 := by positivity
  have hc_ne : c ≠ 0 := by positivity
  dsimp [large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_C0,
    large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_H,
    large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_A,
    large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_q2,
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_scale,
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_a,
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_c,
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_U,
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_V,
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_L,
    a, c, r, s, A, K, rC, sC]
  field_simp [ha_ne, hc_ne]
  ring

private theorem large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_C_scaled_identity
    (r s rC sC t w : ℝ)
    (ht_def : t = r / (1 + s))
    (hw_def :
      w =
        (s * rC - r * sC) /
          (1 + (r * rC + s * sC)))
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1) :
    large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_C0 r s rC sC *
        large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_scale t w =
      large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_U t w *
        large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_V t w *
          large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_L t w := by
  let A : ℝ := r * rC + s * sC
  let K : ℝ := s * rC - r * sC
  have hrs :=
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_rs_of_t
      r s t ht_def hs0 hunit
  have hA0 : 0 ≤ A := by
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
  have hAK :=
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_AK_of_w
      A K w (by simpa [A, K] using hw_def) hA0 hAK_unit
  have hframe :=
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_rC_sC_of_AK
      r s rC sC A K rfl rfl hunit
  simpa [A, K, hrs.1, hrs.2, hAK.1, hAK.2, hframe.1, hframe.2] using
    (large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_C_scaled_identity_model t w)

private theorem large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_E_scaled_identity_model
    (t w : ℝ) :
    let a : ℝ := 1 + t ^ 2
    let c : ℝ := 1 + w ^ 2
    let r : ℝ := 2 * t / a
    let s : ℝ := (1 - t ^ 2) / a
    let A : ℝ := (1 - w ^ 2) / c
    let K : ℝ := 2 * w / c
    let rC : ℝ := r * A + s * K
    let sC : ℝ := s * A - r * K
    large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_E0 r s rC sC *
        large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_scale t w =
      large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_U t w *
        large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_F t w := by
  intro a c r s A K rC sC
  have ha_ne : a ≠ 0 := by positivity
  have hc_ne : c ≠ 0 := by positivity
  dsimp [large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_E0,
    large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_C0,
    large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_D0,
    large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_H,
    large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_A,
    large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_q2,
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_scale,
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_a,
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_c,
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_U,
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_V,
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_L,
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_R,
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_F,
    a, c, r, s, A, K, rC, sC]
  field_simp [ha_ne, hc_ne]
  ring

private theorem large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_E_scaled_identity
    (r s rC sC t w : ℝ)
    (ht_def : t = r / (1 + s))
    (hw_def :
      w =
        (s * rC - r * sC) /
          (1 + (r * rC + s * sC)))
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1) :
    large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_E0 r s rC sC *
        large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_scale t w =
      large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_U t w *
        large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_F t w := by
  let A : ℝ := r * rC + s * sC
  let K : ℝ := s * rC - r * sC
  have hrs :=
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_rs_of_t
      r s t ht_def hs0 hunit
  have hA0 : 0 ≤ A := by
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
  have hAK :=
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_AK_of_w
      A K w (by simpa [A, K] using hw_def) hA0 hAK_unit
  have hframe :=
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_rC_sC_of_AK
      r s rC sC A K rfl rfl hunit
  simpa [A, K, hrs.1, hrs.2, hAK.1, hAK.2, hframe.1, hframe.2] using
    (large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_E_scaled_identity_model t w)

private theorem large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_half_angle_identity_data_core
    (r s rC sC t w : ℝ)
    (ht_def : t = r / (1 + s))
    (hw_def :
      w =
        (s * rC - r * sC) /
          (1 + (r * rC + s * sC)))
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hK_nonneg : 0 ≤ s * rC - r * sC)
    (hslope_pos : 0 < s / 2 - r)
    (hE0_neg :
      large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_E0 r s rC sC < 0) :
      0 ≤ large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_U t w ∧
      large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_C0 r s rC sC *
          large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_scale t w =
        large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_U t w *
          large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_V t w *
            large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_L t w ∧
      large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_D0 r s rC sC *
          large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_scale t w =
        (1 - t ^ 2) * (t + w) *
          large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_V t w *
            large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_c w ∧
      large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_E0 r s rC sC *
          large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_scale t w =
        large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_U t w *
          large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_F t w := by
  have hU0 :=
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_U_nonneg
      r s rC sC t w ht_def hw_def hr0 hs0 hunit hrC0 hsC0 hunitC hK_nonneg
      hslope_pos hE0_neg
  have hC_scaled :=
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_C_scaled_identity
      r s rC sC t w ht_def hw_def hr0 hs0 hunit hrC0 hsC0 hunitC
  have hD_scaled :=
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_D_scaled_identity
      r s rC sC t w ht_def hw_def hr0 hs0 hunit hrC0 hsC0 hunitC
  have hE_scaled :=
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_E_scaled_identity
      r s rC sC t w ht_def hw_def hr0 hs0 hunit hrC0 hsC0 hunitC
  exact ⟨hU0, hC_scaled, hD_scaled, hE_scaled⟩

private theorem large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_half_angle_identity_data
    (r s rC sC : ℝ)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hK_nonneg : 0 ≤ s * rC - r * sC)
    (hslope_pos : 0 < s / 2 - r)
    (hE0_neg :
      large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_E0 r s rC sC < 0) :
    ∃ t w : ℝ,
      0 ≤ t ∧ t < (1 / 2 : ℝ) ∧ 0 ≤ w ∧ w ≤ 1 ∧
      0 ≤ large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_U t w ∧
      0 < large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_scale t w ∧
      large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_C0 r s rC sC *
          large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_scale t w =
        large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_U t w *
          large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_V t w *
            large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_L t w ∧
      large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_D0 r s rC sC *
          large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_scale t w =
        (1 - t ^ 2) * (t + w) *
          large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_V t w *
            large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_c w ∧
      large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_E0 r s rC sC *
          large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_scale t w =
        large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_U t w *
          large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_F t w := by
  obtain ⟨t, w, ht_def, hw_def, ht0, ht_half, hw0, hw1, hscale_pos⟩ :=
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_half_angle_basic_params
      r s rC sC hr0 hs0 hunit hrC0 hsC0 hunitC hK_nonneg hslope_pos
  obtain ⟨hU0, hC_scaled, hD_scaled, hE_scaled⟩ :=
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_half_angle_identity_data_core
      r s rC sC t w ht_def hw_def hr0 hs0 hunit hrC0 hsC0 hunitC hK_nonneg
      hslope_pos hE0_neg
  exact ⟨t, w, ht0, ht_half, hw0, hw1, hU0, hscale_pos,
    hC_scaled, hD_scaled, hE_scaled⟩

private theorem large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_half_angle_data
    (r s rC sC : ℝ)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hK_nonneg : 0 ≤ s * rC - r * sC)
    (hslope_pos : 0 < s / 2 - r)
    (hE0_neg :
      large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_E0 r s rC sC < 0) :
    ∃ t w : ℝ,
      0 ≤ t ∧ t < (1 / 2 : ℝ) ∧ 0 ≤ w ∧ w ≤ 1 ∧
      0 ≤ large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_U t w ∧
      large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_F t w < 0 ∧
      0 < large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_scale t w ∧
      large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_C0 r s rC sC *
          large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_scale t w =
        large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_U t w *
          large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_V t w *
            large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_L t w ∧
      large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_D0 r s rC sC *
          large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_scale t w =
        (1 - t ^ 2) * (t + w) *
          large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_V t w *
            large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_c w ∧
      large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_E0 r s rC sC *
          large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_scale t w =
        large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_U t w *
          large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_F t w := by
  obtain ⟨t, w, ht0, ht_half, hw0, hw1, hU0, hscale_pos,
      hC_scaled, hD_scaled, hE_scaled⟩ :=
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_half_angle_identity_data
      r s rC sC hr0 hs0 hunit hrC0 hsC0 hunitC hK_nonneg hslope_pos hE0_neg
  have hF_neg :
      large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_F t w < 0 :=
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_F_neg_of_scaled_E
      (large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_E0 r s rC sC)
      (large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_scale t w)
      (large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_U t w)
      (large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_F t w)
      hE0_neg hscale_pos hU0 hE_scaled
  exact
    ⟨t, w, ht0, ht_half, hw0, hw1, hU0, hF_neg, hscale_pos,
      hC_scaled, hD_scaled, hE_scaled⟩

/-- Middle-coefficient cap for the endpoint form of the remaining `K >= 0`
third-axis gap.

Together with nonnegativity of the two endpoint values, this is exactly the
remaining no-`X` certificate needed when the middle endpoint coefficient is
negative. -/
theorem large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_endpoint_cap_of_E0_neg
    (r s rC sC : ℝ)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hK_nonneg : 0 ≤ s * rC - r * sC)
    (hslope_pos : 0 < s / 2 - r)
    (hE0_neg :
      large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_E0 r s rC sC < 0) :
    (large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_q2 r s rC sC -
        large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_C0 r s rC sC -
          large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_D0 r s rC sC) ^ 2 ≤
      4 *
        large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_C0 r s rC sC *
          large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_D0 r s rC sC := by
  obtain ⟨t, w, ht0, ht_half, hw0, hw1, hU0, hF_neg, hscale_pos,
      hC_scaled, hD_scaled, hE_scaled⟩ :=
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_half_angle_data
      r s rC sC hr0 hs0 hunit hrC0 hsC0 hunitC hK_nonneg hslope_pos hE0_neg
  let K : ℝ := large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_q2 r s rC sC
  let C : ℝ := large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_C0 r s rC sC
  let D : ℝ := large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_D0 r s rC sC
  let E : ℝ := large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_E0 r s rC sC
  let P : ℝ := large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_scale t w
  let U : ℝ := large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_U t w
  let V : ℝ := large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_V t w
  let L : ℝ := large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_L t w
  let F : ℝ := large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_F t w
  let c : ℝ := large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_c w
  have hcore :
      U * F ^ 2 ≤ 4 * (1 - t ^ 2) * (t + w) * V ^ 2 * L * c := by
    exact
      large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_half_angle_core
        t w ht0 ht_half hw0 hw1 (by simpa [U] using hU0) (by simpa [F] using hF_neg)
  have hKCD : K - C - D = -E := by
    dsimp [K, C, D, E, large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_E0]
    ring
  exact
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_cap_of_scaled_half_angle
      K C D E P U V L F c t w hscale_pos (by simpa [U] using hU0)
      (by simpa [C, P, U, V, L] using hC_scaled)
      (by simpa [D, P, V, c] using hD_scaled)
      (by simpa [E, P, U, F] using hE_scaled)
      hKCD hcore

/-- Pure quadratic certificate for the remaining `K >= 0` third-axis boundary
gap after expanding in `X`.

The target is exactly the gap
`s*X*Q - sC*(1-X)*M`, with `M` and `Q` expanded and collected as a quadratic
in `X`. -/
theorem large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_quadratic_nonneg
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
    (hslope_pos : 0 < s / 2 - r) :
    0 ≤
      large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_q2 r s rC sC *
          X ^ 2 +
        large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_q1 r s rC sC *
          X +
        large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_q0 r s rC sC := by
  let K : ℝ := large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_q2 r s rC sC
  let C0 : ℝ := large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_C0 r s rC sC
  let D0 : ℝ := large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_D0 r s rC sC
  have hC0_nonneg : 0 ≤ C0 := by
    have hq0 :=
      large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_q0_nonneg
        r s rC sC hr0 hs0 hunit hrC0 hsC0 hunitC hK_nonneg hslope_pos
    have hC0_eq :
        C0 = large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_q0 r s rC sC := by
      simpa [C0] using
        large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_C0_eq_q0 r s rC sC
    rw [hC0_eq]
    exact hq0
  have hD0_nonneg : 0 ≤ D0 := by
    have hsC_le_one : sC ≤ 1 := by
      nlinarith [hunitC, hsC0, sq_nonneg rC, sq_nonneg (sC - 1)]
    have hfactor : 0 ≤ (1 + rC - sC) / 2 := by
      nlinarith [hrC0, hsC_le_one]
    dsimp [D0, large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_D0]
    exact mul_nonneg hs0 hfactor
  have hcap_of_E_neg : C0 + D0 - K < 0 -> (K - C0 - D0) ^ 2 ≤ 4 * C0 * D0 := by
    intro hE_neg
    have hcap :=
      large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_endpoint_cap_of_E0_neg
        r s rC sC hr0 hs0 hunit hrC0 hsC0 hunitC hK_nonneg hslope_pos
    exact hcap (by simpa [K, C0, D0,
      large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_E0] using hE_neg)
  have hendpoint :
      0 ≤
        C0 * (1 - X) ^ 2 + D0 * X ^ 2 + (C0 + D0 - K) * X * (1 - X) :=
    large_vertical_nonaxis_ne_frame_sat_third_endpoint_quadratic_nonneg
      C0 D0 K X hX_nonneg (le_of_lt hX_lt_one) hC0_nonneg hD0_nonneg
      hcap_of_E_neg
  have hendpoint_poly :
      0 ≤ K * X ^ 2 + (D0 - C0 - K) * X + C0 := by
    rw [← large_vertical_nonaxis_ne_frame_sat_third_endpoint_quadratic_identity]
    exact hendpoint
  have hq1 :
      large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_q1 r s rC sC =
        D0 - C0 - K := by
    simpa [K, C0, D0] using
      large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_q1_endpoint_identity
        r s rC sC
  have hq0 :
      large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_q0 r s rC sC = C0 := by
    simpa [C0] using
      (large_vertical_nonaxis_ne_frame_sat_third_K_nonneg_gap_C0_eq_q0
        r s rC sC).symm
  simpa [K, hq1, hq0] using hendpoint_poly

end CenterAreaLemma
