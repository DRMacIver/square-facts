import CenterAreaLemma.Traps.LocalVertical
import CenterAreaLemma.Algebra.WrongHalfVerticalPositiveWidth

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

/-- Combined easy vertical-contact cases after full separation.  This packages
the branches already formalized above; the only vertical-contact region not
covered here is the positive-width complementary interval handled by the
denominator-free certificates. -/
theorem wrongHalf_vertical_easy_area_of_full_separation
    (X Y ξ ν a c r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hX_lt_two : X < 2)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hcenter_endpoint : (1 : ℝ) ≤ X / 2 + Y)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit_ac : a ^ 2 + c ^ 2 = 1)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hfull :
      (1 / 2 : ℝ) + (|c * s - a * r| + (a * s + c * r)) / 2 ≤
        a * X + c * Y)
    (hξ_lower : max 0 (((a + c) / 2) - X) ≤ ξ)
    (hν_lower : max 0 (Y - 1) ≤ ν)
    (hcorner : (1 / 2 : ℝ) ≤ r * ξ + s * ν)
    (hcase :
      s * Y ≤ r * X ∨
        ((0 < s ∧ r * X ≤ s * Y ∧ (a + c) / 2 ≤ X) ∨
          (0 < s ∧ r * X ≤ s * Y ∧ s ≤ X) ∨
          (0 < s ∧ r * X ≤ s * Y ∧ X < s ∧ X ≤ (a + c) / 2 ∧
            X * ((3 / 4 : ℝ) - X / s) ≤
              ((a + c) / 2 - (1 / 2 : ℝ)) * (1 - X / s)) ∨
          (a = 0 ∧ c = 1 ∧ 0 < s ∧ r * X ≤ s * Y ∧
            X ≤ (1 / 2 : ℝ) ∧ X < s))) :
    1 ≤ ((1 / 2 : ℝ) + ν) * X + ((1 / 2 : ℝ) + ξ) * Y := by
  rcases hcase with hlarge | hrest
  · exact wrongHalf_vertical_large_r_area X Y ξ ν r s hX_nonneg hX_lt_two
      hY_nonneg hcenter_endpoint hr0 hs0 hunit_rs hlarge hν_lower hcorner
  · rcases hrest with hXgeA | hrest
    · rcases hXgeA with ⟨hs_pos, hrX_le_sY, hXgeA⟩
      exact wrongHalf_vertical_X_ge_A_area_of_full_separation
        X Y ξ ν a c r s hX_nonneg ha0 hac hunit_ac hr0 hs_pos hfull
        hXgeA hξ_lower hcorner hrX_le_sY
    · rcases hrest with hXges | hrest
      · rcases hXges with ⟨hs_pos, hrX_le_sY, hXges⟩
        exact wrongHalf_vertical_X_ge_s_area X Y ξ ν ((a + c) / 2) r s
          hX_nonneg hr0 hs_pos hunit_rs hXges hrX_le_sY hξ_lower hcorner
      · rcases hrest with hcircle | hAhalf
        · rcases hcircle with
            ⟨hs_pos, hrX_le_sY, hXlt_s, hXleA, hV9⟩
          exact wrongHalf_vertical_circle_area X Y ξ ν ((a + c) / 2) r s
            hX_nonneg hY_nonneg hunit_dist hr0 hs_pos hunit_rs hXlt_s
            hXleA hcenter_endpoint hV9 hrX_le_sY hξ_lower hcorner
        · rcases hAhalf with
            ⟨ha_eq, hc_eq, hs_pos, hrX_le_sY, hX_le_half, hX_lt_s⟩
          have hfull_A :
              (1 / 2 : ℝ) + (|s| + r) / 2 ≤ Y := by
            subst a
            subst c
            simpa using hfull
          have hξ_lower_A : max 0 ((1 / 2 : ℝ) - X) ≤ ξ := by
            subst a
            subst c
            simpa using hξ_lower
          exact wrongHalf_vertical_A_half_area_of_full_separation X Y ξ ν r s
            hX_nonneg hr0 hs_pos hunit_rs hfull_A hX_le_half hX_lt_s
            hrX_le_sY hξ_lower_A hcorner

/-- Denominator-free identity for the remaining wrong-half vertical support
endpoint.  This is the algebraic identity `(V16)` from `proof.tex`, stated
with `B` as an explicit nonnegative square-root parameter. -/
theorem wrongHalf_vertical_denominator_free_identity
    (X t A B r s : ℝ)
    (hAB_ne : A + B ≠ 0) :
    let P₀ : ℝ := X / 2 + t / 2 - 1 + t * r * X
    let K : ℝ := (1 / 2 : ℝ) + A - X
    let U : ℝ := A * (P₀ - t * r * A) + K * ((1 / 2 : ℝ) + A * (s - X))
    let V : ℝ := P₀ - t * r * A + K * (r + X)
    let E : ℝ :=
      P₀ - t * r * A +
        K * (((1 / 2 : ℝ) + A * (s - X) + B * (r + X)) / (A + B))
    (A + B) * E = U + B * V := by
  intro P₀ K U V E
  dsimp [P₀, K, U, V, E]
  field_simp [hAB_ne]
  ring

/-- Squared branch of the denominator-free endpoint reduction.  If `U ≥ 0`
and the negative `V` branch satisfies `U^2 ≥ B^2 V^2`, then `U + B V ≥ 0`. -/
theorem wrongHalf_vertical_denominator_free_square_branch
    (U V B : ℝ)
    (hU_nonneg : 0 ≤ U)
    (hB_nonneg : 0 ≤ B)
    (hV_neg : V < 0)
    (hsq : B ^ 2 * V ^ 2 ≤ U ^ 2) :
    0 ≤ U + B * V := by
  have hBV_nonpos : B * V ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hB_nonneg (le_of_lt hV_neg)
  have hnegBV_nonneg : 0 ≤ -(B * V) := by linarith
  have hsq' : (-(B * V)) ^ 2 ≤ U ^ 2 := by
    nlinarith
  have hnegBV_le_U : -(B * V) ≤ U :=
    (sq_le_sq₀ hnegBV_nonneg hU_nonneg).1 hsq'
  linarith

/-- Nonnegative `V` branch of the denominator-free endpoint reduction. -/
theorem wrongHalf_vertical_denominator_free_nonnegative_branch
    (U V B : ℝ)
    (hU_nonneg : 0 ≤ U)
    (hB_nonneg : 0 ≤ B)
    (hV_nonneg : 0 ≤ V) :
    0 ≤ U + B * V := by
  exact add_nonneg hU_nonneg (mul_nonneg hB_nonneg hV_nonneg)

/-- Denominator-free nonnegativity for the positive-width vertical-contact
endpoint, split into the `V ≥ 0` and `V < 0` branches. -/
theorem wrongHalf_vertical_positive_width_denominator_free_nonnegative
    (X a c r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit_ac : a ^ 2 + c ^ 2 = 1)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hs_pos : 0 < s)
    (hX_lt_s : X < s)
    (hX_lt_A : X < (a + c) / 2)
    (hcircle_fail :
      ¬ X * ((3 / 4 : ℝ) - X / s) ≤
        ((a + c) / 2 - (1 / 2 : ℝ)) * (1 - X / s))
    (hnot_axis : ¬ (a = 0 ∧ c = 1)) :
    let A : ℝ := (a + c) / 2
    let B : ℝ := (c - a) / 2
    let t : ℝ := X / s
    let P₀ : ℝ := X / 2 + t / 2 - 1 + t * r * X
    let K : ℝ := (1 / 2 : ℝ) + A - X
    let U : ℝ := A * (P₀ - t * r * A) + K * ((1 / 2 : ℝ) + A * (s - X))
    let V : ℝ := P₀ - t * r * A + K * (r + X)
    0 ≤ U + B * V := by
  intro A B t P₀ K U V
  have hB_nonneg : 0 ≤ B := by
    dsimp [B]
    linarith
  have hU_nonneg : 0 ≤ U := by
    have hU :=
      wrongHalf_vertical_positive_width_U_nonnegative X a c r s hX_nonneg
        ha0 hac hunit_ac hr0 hs0 hunit_rs hs_pos hX_lt_s hX_lt_A
        hcircle_fail hnot_axis
    simpa [A, B, t, P₀, K, U] using hU
  by_cases hV_nonneg : 0 ≤ V
  · exact wrongHalf_vertical_denominator_free_nonnegative_branch U V B
      hU_nonneg hB_nonneg hV_nonneg
  · have hV_neg : V < 0 := lt_of_not_ge hV_nonneg
    have hsq : B ^ 2 * V ^ 2 ≤ U ^ 2 := by
      have hsq' :=
        wrongHalf_vertical_positive_width_square_branch X a c r s hX_nonneg
          ha0 hac hunit_ac hr0 hs0 hunit_rs hs_pos hX_lt_s hX_lt_A
          hcircle_fail hnot_axis
      exact (by simpa [A, B, t, P₀, K, U, V] using hsq' hV_neg)
    exact wrongHalf_vertical_denominator_free_square_branch U V B
      hU_nonneg hB_nonneg hV_neg hsq

/-- Endpoint estimate for the positive-width vertical-contact branch, assuming
the denominator-free nonnegativity `U + B V ≥ 0`. -/
theorem wrongHalf_vertical_positive_width_endpoint_of_denominator_free
    (X Y a c r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit_ac : a ^ 2 + c ^ 2 = 1)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hfull :
      (1 / 2 : ℝ) + (|c * s - a * r| + (a * s + c * r)) / 2 ≤
        a * X + c * Y)
    (hs_pos : 0 < s)
    (hX_lt_A : X < (a + c) / 2)
    (hdenom :
      let A : ℝ := (a + c) / 2
      let B : ℝ := (c - a) / 2
      let t : ℝ := X / s
      let P₀ : ℝ := X / 2 + t / 2 - 1 + t * r * X
      let K : ℝ := (1 / 2 : ℝ) + A - X
      let U : ℝ := A * (P₀ - t * r * A) + K * ((1 / 2 : ℝ) + A * (s - X))
      let V : ℝ := P₀ - t * r * A + K * (r + X)
      0 ≤ U + B * V) :
    1 ≤ (X + Y) / 2 + X / (2 * s) +
      (Y - r * X / s) * max 0 (((a + c) / 2) - X) := by
  let A : ℝ := (a + c) / 2
  let B : ℝ := (c - a) / 2
  let t : ℝ := X / s
  let P₀ : ℝ := X / 2 + t / 2 - 1 + t * r * X
  let K : ℝ := (1 / 2 : ℝ) + A - X
  let U : ℝ := A * (P₀ - t * r * A) + K * ((1 / 2 : ℝ) + A * (s - X))
  let V : ℝ := P₀ - t * r * A + K * (r + X)
  let R : ℝ := ((1 / 2 : ℝ) + A * (s - X) + B * (r + X)) / (A + B)
  have hc0 : 0 ≤ c := le_trans ha0 hac
  have hc_pos : 0 < c := by nlinarith [hunit_ac, ha0, hac]
  have hAB_eq_c : A + B = c := by
    dsimp [A, B]
    ring
  have hAB_pos : 0 < A + B := by
    rw [hAB_eq_c]
    exact hc_pos
  have hY_lower_raw :=
    wrongHalf_vertical_Y_lower_of_full_separation X Y a c r s ha0 hac hunit_ac
      hr0 hs0 hfull
  have hR_le_Y : R ≤ Y := by
    dsimp [R]
    rw [hAB_eq_c]
    convert hY_lower_raw using 1
    dsimp [A, B]
    ring
  have hK_nonneg : 0 ≤ K := by
    dsimp [K, A]
    linarith
  have hidentity :=
    wrongHalf_vertical_denominator_free_identity X t A B r s (ne_of_gt hAB_pos)
  dsimp [P₀, K, U, V] at hidentity
  have hE_nonneg :
      0 ≤ P₀ - t * r * A + K * R := by
    have hmul_nonneg : 0 ≤ (A + B) * (P₀ - t * r * A + K * R) := by
      rw [hidentity]
      exact hdenom
    exact nonneg_of_mul_nonneg_left (by simpa [mul_comm] using hmul_nonneg) hAB_pos
  have hmax : max 0 (((a + c) / 2) - X) = A - X := by
    dsimp [A]
    exact max_eq_right (by linarith)
  rw [hmax]
  have hactual_ge_E :
      P₀ - t * r * A + K * R ≤
        (X + Y) / 2 + X / (2 * s) + (Y - r * X / s) * (A - X) - 1 := by
    have hscaled : K * R ≤ K * Y := mul_le_mul_of_nonneg_left hR_le_Y hK_nonneg
    have hactual_eq :
        (X + Y) / 2 + X / (2 * s) + (Y - r * X / s) * (A - X) - 1 =
          P₀ - t * r * A + K * Y := by
      dsimp [P₀, K, t]
      field_simp [ne_of_gt hs_pos]
      ring
    rw [hactual_eq]
    linarith
  linarith

/-- The positive-width complementary interval in the ordered vertical-contact
branch.

This is the only scalar vertical-contact case not covered by
`wrongHalf_vertical_easy_area_of_full_separation`: `rX ≤ sY`, `X < s`,
`X < (a+c)/2`, the circle-dominated certificate fails, and the ordered side
normal is not the axis-aligned endpoint `a=0,c=1`. -/
theorem wrongHalf_ordered_vertical_contact_positive_width_area_lower
    (X Y ξ ν a c r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hX_lt_two : X < 2)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hcenter_endpoint : (1 : ℝ) ≤ X / 2 + Y)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit_ac : a ^ 2 + c ^ 2 = 1)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hfull :
      (1 / 2 : ℝ) + (|c * s - a * r| + (a * s + c * r)) / 2 ≤
        a * X + c * Y)
    (hξ_lower : max 0 (((a + c) / 2) - X) ≤ ξ)
    (hν_lower : max 0 (Y - 1) ≤ ν)
    (hcorner : (1 / 2 : ℝ) ≤ r * ξ + s * ν)
    (hs_pos : 0 < s)
    (hrX_le_sY : r * X ≤ s * Y)
    (hX_lt_s : X < s)
    (hX_lt_A : X < (a + c) / 2)
    (hcircle_fail :
      ¬ X * ((3 / 4 : ℝ) - X / s) ≤
        ((a + c) / 2 - (1 / 2 : ℝ)) * (1 - X / s))
    (hnot_axis : ¬ (a = 0 ∧ c = 1)) :
    (1 : ℝ) ≤ ((1 / 2 : ℝ) + ν) * X + ((1 / 2 : ℝ) + ξ) * Y := by
  have hdenom :=
    wrongHalf_vertical_positive_width_denominator_free_nonnegative X a c r s
      hX_nonneg ha0 hac hunit_ac hr0 hs0 hunit_rs hs_pos hX_lt_s hX_lt_A
      hcircle_fail hnot_axis
  have hendpoint :=
    wrongHalf_vertical_positive_width_endpoint_of_denominator_free X Y a c r s
      hX_nonneg ha0 hac hunit_ac hr0 hs0 hfull hs_pos hX_lt_A hdenom
  exact wrongHalf_vertical_lp_first_endpoint_area X Y ξ ν ((a + c) / 2) r s
    hX_nonneg hs_pos hξ_lower hcorner hrX_le_sY hendpoint


end CenterAreaLemma
