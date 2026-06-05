import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CenterAreaLemma.Algebra.WrongHalfVerticalSquare

noncomputable section

namespace CenterAreaLemma

/-- Normalize `0 ≤ t ≤ 3/4` to the unit interval by writing `t = 3z/4`.

This is duplicated locally, rather than imported from the generated certificate
module, so the positive-width endpoint file stays cheap to rebuild. -/
theorem wrongHalf_vertical_positive_width_three_quarters_param
    (t : ℝ)
    (ht0 : 0 ≤ t)
    (ht_le : t ≤ (3 / 4 : ℝ)) :
    ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧ t = 3 * z / 4 := by
  let z : ℝ := 4 * t / 3
  have hz0 : 0 ≤ z := by
    dsimp [z]
    positivity
  have hz1 : z ≤ 1 := by
    dsimp [z]
    nlinarith
  have ht : t = 3 * z / 4 := by
    dsimp [z]
    ring
  exact ⟨z, hz0, hz1, ht⟩

/-- Normalize a nonnegative value below a positive upper bound to the unit
interval.  This is the `u` parameter in the complementary vertical branch. -/
theorem wrongHalf_vertical_positive_width_interval_upper_param
    (δ M : ℝ)
    (hδ0 : 0 ≤ δ)
    (hM_pos : 0 < M)
    (hδ_le : δ ≤ M) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ δ = u * M := by
  let u : ℝ := δ / M
  have hu0 : 0 ≤ u := div_nonneg hδ0 (le_of_lt hM_pos)
  have hu1 : u ≤ 1 := by
    dsimp [u]
    rw [div_le_iff₀ hM_pos]
    simpa using hδ_le
  have hδ : δ = u * M := by
    dsimp [u]
    field_simp [ne_of_gt hM_pos]
  exact ⟨u, hu0, hu1, hδ⟩

/-- Rational parametrization of the first-quadrant unit semicircle used in the
square-comparison certificate. -/
theorem wrongHalf_vertical_positive_width_quadrant_unit_param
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

/-- Cleared polynomial `(1 - t)^2 U₁` after substituting `t = 3z/4`
and `δ = u * s * t * (3/4 - t) / (1 - t)`. -/
def wrongHalf_vertical_positive_width_U_lower_cleared (s z u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * s
    + (-21 / 16 : ℝ) * s * z
    + (-9 / 32 : ℝ) * s * z * u
    + (45 / 32 : ℝ) * s * z ^ 2
    + (9 / 32 : ℝ) * s * z ^ 2 * u
    + (-189 / 256 : ℝ) * s * z ^ 3
    + (81 / 512 : ℝ) * s * z ^ 3 * u
    + (81 / 512 : ℝ) * s * z ^ 4
    + (-81 / 512 : ℝ) * s * z ^ 4 * u
    + (-3 / 8 : ℝ) * s ^ 2 * z
    + (27 / 32 : ℝ) * s ^ 2 * z * u
    + (27 / 32 : ℝ) * s ^ 2 * z ^ 2
    + (-243 / 128 : ℝ) * s ^ 2 * z ^ 2 * u
    + (-81 / 128 : ℝ) * s ^ 2 * z ^ 3
    + (27 / 16 : ℝ) * s ^ 2 * z ^ 3 * u
    + (-243 / 1024 : ℝ) * s ^ 2 * z ^ 3 * u ^ 2
    + (81 / 512 : ℝ) * s ^ 2 * z ^ 4
    + (-891 / 1024 : ℝ) * s ^ 2 * z ^ 4 * u
    + (243 / 512 : ℝ) * s ^ 2 * z ^ 4 * u ^ 2
    + (243 / 1024 : ℝ) * s ^ 2 * z ^ 5 * u
    + (-243 / 1024 : ℝ) * s ^ 2 * z ^ 5 * u ^ 2
    + (-27 / 64 : ℝ) * s ^ 3 * z ^ 2 * u
    + (81 / 256 : ℝ) * s ^ 3 * z ^ 2 * u ^ 2
    + (135 / 128 : ℝ) * s ^ 3 * z ^ 3 * u
    + (-891 / 1024 : ℝ) * s ^ 3 * z ^ 3 * u ^ 2
    + (-891 / 1024 : ℝ) * s ^ 3 * z ^ 4 * u
    + (405 / 512 : ℝ) * s ^ 3 * z ^ 4 * u ^ 2
    + (243 / 1024 : ℝ) * s ^ 3 * z ^ 5 * u
    + (-243 / 1024 : ℝ) * s ^ 3 * z ^ 5 * u ^ 2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
-- Required to elaborate the generated compact Bernstein expansion.
/-- Compact Bernstein expansion of
`wrongHalf_vertical_positive_width_U_lower_cleared` in tridegree `(3,8,2)`. -/
def wrongHalf_vertical_positive_width_U_lower_cleared_bern (s z u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * s * (1 - s) ^ 2 * (1 - z) ^ 8 * (1 - u) ^ 2
    + s * (1 - s) ^ 2 * (1 - z) ^ 8 * u * (1 - u)
    + (1 / 2 : ℝ) * s * (1 - s) ^ 2 * (1 - z) ^ 8 * u ^ 2
    + (43 / 16 : ℝ) * s * (1 - s) ^ 2 * z * (1 - z) ^ 7 * (1 - u) ^ 2
    + (163 / 32 : ℝ) * s * (1 - s) ^ 2 * z * (1 - z) ^ 7 * u * (1 - u)
    + (77 / 32 : ℝ) * s * (1 - s) ^ 2 * z * (1 - z) ^ 7 * u ^ 2
    + (199 / 32 : ℝ) * s * (1 - s) ^ 2 * z ^ 2 * (1 - z) ^ 6 * (1 - u) ^ 2
    + (43 / 4 : ℝ) * s * (1 - s) ^ 2 * z ^ 2 * (1 - z) ^ 6 * u * (1 - u)
    + (145 / 32 : ℝ) * s * (1 - s) ^ 2 * z ^ 2 * (1 - z) ^ 6 * u ^ 2
    + (2083 / 256 : ℝ) * s * (1 - s) ^ 2 * z ^ 3 * (1 - z) ^ 5 * (1 - u) ^ 2
    + (6253 / 512 : ℝ) * s * (1 - s) ^ 2 * z ^ 3 * (1 - z) ^ 5 * u * (1 - u)
    + (2087 / 512 : ℝ) * s * (1 - s) ^ 2 * z ^ 3 * (1 - z) ^ 5 * u ^ 2
    + (3391 / 512 : ℝ) * s * (1 - s) ^ 2 * z ^ 4 * (1 - z) ^ 4 * (1 - u) ^ 2
    + (2113 / 256 : ℝ) * s * (1 - s) ^ 2 * z ^ 4 * (1 - z) ^ 4 * u * (1 - u)
    + (835 / 512 : ℝ) * s * (1 - s) ^ 2 * z ^ 4 * (1 - z) ^ 4 * u ^ 2
    + (55 / 16 : ℝ) * s * (1 - s) ^ 2 * z ^ 5 * (1 - z) ^ 3 * (1 - u) ^ 2
    + (923 / 256 : ℝ) * s * (1 - s) ^ 2 * z ^ 5 * (1 - z) ^ 3 * u * (1 - u)
    + (43 / 256 : ℝ) * s * (1 - s) ^ 2 * z ^ 5 * (1 - z) ^ 3 * u ^ 2
    + (281 / 256 : ℝ) * s * (1 - s) ^ 2 * z ^ 6 * (1 - z) ^ 2 * (1 - u) ^ 2
    + (73 / 64 : ℝ) * s * (1 - s) ^ 2 * z ^ 6 * (1 - z) ^ 2 * u * (1 - u)
    + (11 / 256 : ℝ) * s * (1 - s) ^ 2 * z ^ 6 * (1 - z) ^ 2 * u ^ 2
    + (49 / 256 : ℝ) * s * (1 - s) ^ 2 * z ^ 7 * (1 - z) * (1 - u) ^ 2
    + (133 / 512 : ℝ) * s * (1 - s) ^ 2 * z ^ 7 * (1 - z) * u * (1 - u)
    + (35 / 512 : ℝ) * s * (1 - s) ^ 2 * z ^ 7 * (1 - z) * u ^ 2
    + (7 / 512 : ℝ) * s * (1 - s) ^ 2 * z ^ 8 * (1 - u) ^ 2
    + (7 / 256 : ℝ) * s * (1 - s) ^ 2 * z ^ 8 * u * (1 - u)
    + (7 / 512 : ℝ) * s * (1 - s) ^ 2 * z ^ 8 * u ^ 2
    + s ^ 2 * (1 - s) * (1 - z) ^ 8 * (1 - u) ^ 2
    + 2 * s ^ 2 * (1 - s) * (1 - z) ^ 8 * u * (1 - u)
    + s ^ 2 * (1 - s) * (1 - z) ^ 8 * u ^ 2
    + 5 * s ^ 2 * (1 - s) * z * (1 - z) ^ 7 * (1 - u) ^ 2
    + (329 / 32 : ℝ) * s ^ 2 * (1 - s) * z * (1 - z) ^ 7 * u * (1 - u)
    + (169 / 32 : ℝ) * s ^ 2 * (1 - s) * z * (1 - z) ^ 7 * u ^ 2
    + (341 / 32 : ℝ) * s ^ 2 * (1 - s) * z ^ 2 * (1 - z) ^ 6 * (1 - u) ^ 2
    + (2809 / 128 : ℝ) * s ^ 2 * (1 - s) * z ^ 2 * (1 - z) ^ 6 * u * (1 - u)
    + (1445 / 128 : ℝ) * s ^ 2 * (1 - s) * z ^ 2 * (1 - z) ^ 6 * u ^ 2
    + (821 / 64 : ℝ) * s ^ 2 * (1 - s) * z ^ 3 * (1 - z) ^ 5 * (1 - u) ^ 2
    + (6541 / 256 : ℝ) * s ^ 2 * (1 - s) * z ^ 3 * (1 - z) ^ 5 * u * (1 - u)
    + (12785 / 1024 : ℝ) * s ^ 2 * (1 - s) * z ^ 3 * (1 - z) ^ 5 * u ^ 2
    + (5003 / 512 : ℝ) * s ^ 2 * (1 - s) * z ^ 4 * (1 - z) ^ 4 * (1 - u) ^ 2
    + (18617 / 1024 : ℝ) * s ^ 2 * (1 - s) * z ^ 4 * (1 - z) ^ 4 * u * (1 - u)
    + (3941 / 512 : ℝ) * s ^ 2 * (1 - s) * z ^ 4 * (1 - z) ^ 4 * u ^ 2
    + (631 / 128 : ℝ) * s ^ 2 * (1 - s) * z ^ 5 * (1 - z) ^ 3 * (1 - u) ^ 2
    + (8719 / 1024 : ℝ) * s ^ 2 * (1 - s) * z ^ 5 * (1 - z) ^ 3 * u * (1 - u)
    + (1471 / 512 : ℝ) * s ^ 2 * (1 - s) * z ^ 5 * (1 - z) ^ 3 * u ^ 2
    + (409 / 256 : ℝ) * s ^ 2 * (1 - s) * z ^ 6 * (1 - z) ^ 2 * (1 - u) ^ 2
    + (2759 / 1024 : ℝ) * s ^ 2 * (1 - s) * z ^ 6 * (1 - z) ^ 2 * u * (1 - u)
    + (55 / 64 : ℝ) * s ^ 2 * (1 - s) * z ^ 6 * (1 - z) ^ 2 * u ^ 2
    + (37 / 128 : ℝ) * s ^ 2 * (1 - s) * z ^ 7 * (1 - z) * (1 - u) ^ 2
    + (529 / 1024 : ℝ) * s ^ 2 * (1 - s) * z ^ 7 * (1 - z) * u * (1 - u)
    + (233 / 1024 : ℝ) * s ^ 2 * (1 - s) * z ^ 7 * (1 - z) * u ^ 2
    + (11 / 512 : ℝ) * s ^ 2 * (1 - s) * z ^ 8 * (1 - u) ^ 2
    + (11 / 256 : ℝ) * s ^ 2 * (1 - s) * z ^ 8 * u * (1 - u)
    + (11 / 512 : ℝ) * s ^ 2 * (1 - s) * z ^ 8 * u ^ 2
    + (1 / 2 : ℝ) * s ^ 3 * (1 - z) ^ 8 * (1 - u) ^ 2
    + s ^ 3 * (1 - z) ^ 8 * u * (1 - u)
    + (1 / 2 : ℝ) * s ^ 3 * (1 - z) ^ 8 * u ^ 2
    + (37 / 16 : ℝ) * s ^ 3 * z * (1 - z) ^ 7 * (1 - u) ^ 2
    + (83 / 16 : ℝ) * s ^ 3 * z * (1 - z) ^ 7 * u * (1 - u)
    + (23 / 8 : ℝ) * s ^ 3 * z * (1 - z) ^ 7 * u ^ 2
    + (71 / 16 : ℝ) * s ^ 3 * z ^ 2 * (1 - z) ^ 6 * (1 - u) ^ 2
    + (1379 / 128 : ℝ) * s ^ 3 * z ^ 2 * (1 - z) ^ 6 * u * (1 - u)
    + (1703 / 256 : ℝ) * s ^ 3 * z ^ 2 * (1 - z) ^ 6 * u ^ 2
    + (1201 / 256 : ℝ) * s ^ 3 * z ^ 3 * (1 - z) ^ 5 * (1 - u) ^ 2
    + (6073 / 512 : ℝ) * s ^ 3 * z ^ 3 * (1 - z) ^ 5 * u * (1 - u)
    + (1019 / 128 : ℝ) * s ^ 3 * z ^ 3 * (1 - z) ^ 5 * u ^ 2
    + (403 / 128 : ℝ) * s ^ 3 * z ^ 4 * (1 - z) ^ 4 * (1 - u) ^ 2
    + (4097 / 512 : ℝ) * s ^ 3 * z ^ 4 * (1 - z) ^ 4 * u * (1 - u)
    + (341 / 64 : ℝ) * s ^ 3 * z ^ 4 * (1 - z) ^ 4 * u ^ 2
    + (191 / 128 : ℝ) * s ^ 3 * z ^ 5 * (1 - z) ^ 3 * (1 - u) ^ 2
    + (1933 / 512 : ℝ) * s ^ 3 * z ^ 5 * (1 - z) ^ 3 * u * (1 - u)
    + (17 / 8 : ℝ) * s ^ 3 * z ^ 5 * (1 - z) ^ 3 * u ^ 2
    + (1 / 2 : ℝ) * s ^ 3 * z ^ 6 * (1 - z) ^ 2 * (1 - u) ^ 2
    + (647 / 512 : ℝ) * s ^ 3 * z ^ 6 * (1 - z) ^ 2 * u * (1 - u)
    + (155 / 256 : ℝ) * s ^ 3 * z ^ 6 * (1 - z) ^ 2 * u ^ 2
    + (25 / 256 : ℝ) * s ^ 3 * z ^ 7 * (1 - z) * (1 - u) ^ 2
    + (59 / 256 : ℝ) * s ^ 3 * z ^ 7 * (1 - z) * u * (1 - u)
    + (17 / 128 : ℝ) * s ^ 3 * z ^ 7 * (1 - z) * u ^ 2
    + (1 / 128 : ℝ) * s ^ 3 * z ^ 8 * (1 - u) ^ 2
    + (1 / 64 : ℝ) * s ^ 3 * z ^ 8 * u * (1 - u)
    + (1 / 128 : ℝ) * s ^ 3 * z ^ 8 * u ^ 2

set_option maxHeartbeats 600000 in
-- Required for the compact Bernstein identity in the U lower-bound certificate.
theorem wrongHalf_vertical_positive_width_U_lower_cleared_nonnegative
    (s z u : ℝ)
    (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1)
    (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1)
    (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) :
    0 ≤ wrongHalf_vertical_positive_width_U_lower_cleared s z u := by
  have hs01 : 0 ≤ 1 - s := by linarith
  have hz01 : 0 ≤ 1 - z := by linarith
  have hu01 : 0 ≤ 1 - u := by linarith
  have hbern :
      wrongHalf_vertical_positive_width_U_lower_cleared s z u =
        wrongHalf_vertical_positive_width_U_lower_cleared_bern s z u := by
    dsimp [wrongHalf_vertical_positive_width_U_lower_cleared,
      wrongHalf_vertical_positive_width_U_lower_cleared_bern]
    ring_nf
  rw [hbern]
  dsimp [wrongHalf_vertical_positive_width_U_lower_cleared_bern]
  positivity

/-- Parameterized certificate obligation for nonnegativity of the `U` term.

The geometric wrapper below proves that the positive-width hypotheses supply
parameters `z,u ∈ [0,1]` satisfying these substitutions.  The remaining work is
the generated Bernstein certificate itself; keeping it as this explicit
obligation avoids importing the slow generated certificate module here. -/
theorem wrongHalf_vertical_positive_width_U_certificate_param
    (A δ X t r s z u : ℝ)
    (hA_def : A = (1 / 2 : ℝ) + δ)
    (hX_def : X = t * s)
    (ht_def : t = 3 * z / 4)
    (hδ_def : δ = u * s * t * ((3 / 4 : ℝ) - t) / (1 - t))
    (hA_nonneg : 0 ≤ A)
    (hX_le_A : X ≤ A)
    (_hr0 : 0 ≤ r)
    (hr_le_one : r ≤ 1)
    (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1)
    (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1)
    (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) :
    let P₀ : ℝ := X / 2 + t / 2 - 1 + t * r * X
    let K : ℝ := (1 / 2 : ℝ) + A - X
    let U : ℝ := A * (P₀ - t * r * A) + K * ((1 / 2 : ℝ) + A * (s - X))
    0 ≤ U := by
  intro P₀ K U
  let P₁ : ℝ := X / 2 + t / 2 - 1 + t * X
  let U₁ : ℝ := A * (P₁ - t * A) + K * ((1 / 2 : ℝ) + A * (s - X))
  have ht_nonneg : 0 ≤ t := by
    rw [ht_def]
    positivity
  have ht_le_three_quarters : t ≤ (3 / 4 : ℝ) := by
    rw [ht_def]
    nlinarith
  have hden_pos : 0 < 1 - t := by linarith
  have hU₁_le_U : U₁ ≤ U := by
    have hdiff : U - U₁ = A * t * (X - A) * (r - 1) := by
      dsimp [U₁, P₁, U, P₀]
      ring
    have hdiff_nonneg : 0 ≤ A * t * (X - A) * (r - 1) := by
      have hAt_nonneg : 0 ≤ A * t := mul_nonneg hA_nonneg ht_nonneg
      have htail_eq : (X - A) * (r - 1) = (A - X) * (1 - r) := by ring
      have htail_nonneg : 0 ≤ (X - A) * (r - 1) := by
        rw [htail_eq]
        exact mul_nonneg (by linarith) (by linarith)
      nlinarith [hAt_nonneg, htail_nonneg]
    linarith
  have hcleared_nonneg :=
    wrongHalf_vertical_positive_width_U_lower_cleared_nonnegative s z u
      hs0 hs1 hz0 hz1 hu0 hu1
  have hcleared_eq :
      wrongHalf_vertical_positive_width_U_lower_cleared s z u =
        (1 - t) ^ 2 * U₁ := by
    have hden_ne : 1 - t ≠ 0 := ne_of_gt hden_pos
    have hden_z_ne : 4 - 3 * z ≠ 0 := by nlinarith
    have hden_z_ne' : 4 - z * 3 ≠ 0 := by nlinarith
    dsimp [wrongHalf_vertical_positive_width_U_lower_cleared, U₁, P₁, K]
    rw [hA_def, hX_def, hδ_def, ht_def]
    field_simp [hden_ne, hden_z_ne, hden_z_ne']
    ring_nf
  have hfactor_pos : 0 < (1 - t) ^ 2 := sq_pos_of_ne_zero (ne_of_gt hden_pos)
  have hmul_nonneg : 0 ≤ (1 - t) ^ 2 * U₁ := by
    rwa [← hcleared_eq]
  have hmul_nonneg' : 0 ≤ U₁ * (1 - t) ^ 2 := by
    rwa [mul_comm]
  have hU₁_nonneg : 0 ≤ U₁ :=
    nonneg_of_mul_nonneg_left hmul_nonneg' hfactor_pos
  linarith

/-- Remaining certificate-transport obligation for nonnegativity of the `U`
term in the denominator-free positive-width vertical-contact endpoint.

This is the Lean scalar obligation corresponding to
Sublemma `wrong-half-vertical-U-nonnegative` in `proof.tex`, connecting the
complementary interval hypotheses to the parameterized certificate
`wrongHalf_vertical_positive_width_U_certificate_param`. -/
theorem wrongHalf_vertical_positive_width_U_certificate_geometric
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
    (_hnot_axis : ¬ (a = 0 ∧ c = 1)) :
    let A : ℝ := (a + c) / 2
    let t : ℝ := X / s
    let P₀ : ℝ := X / 2 + t / 2 - 1 + t * r * X
    let K : ℝ := (1 / 2 : ℝ) + A - X
    let U : ℝ := A * (P₀ - t * r * A) + K * ((1 / 2 : ℝ) + A * (s - X))
    0 ≤ U := by
  let A : ℝ := (a + c) / 2
  let δ : ℝ := A - (1 / 2 : ℝ)
  let t : ℝ := X / s
  have hA_def : A = (1 / 2 : ℝ) + δ := by dsimp [δ]; ring
  have hX_def : X = t * s := by
    dsimp [t]
    field_simp [ne_of_gt hs_pos]
  have hc0 : 0 ≤ c := le_trans ha0 hac
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    linarith
  have hA_ge_half : (1 / 2 : ℝ) ≤ A := by
    dsimp [A]
    nlinarith [hunit_ac, ha0, hc0]
  have hδ0 : 0 ≤ δ := by
    dsimp [δ]
    linarith
  have hs_le_one : s ≤ 1 := by
    nlinarith [hunit_rs, sq_nonneg r, sq_nonneg (s - 1)]
  have hr_le_one : r ≤ 1 := by
    nlinarith [hunit_rs, sq_nonneg s, sq_nonneg (r - 1)]
  have ht_nonneg : 0 ≤ t := by
    dsimp [t]
    positivity
  have ht_lt_one : t < 1 := by
    dsimp [t]
    rw [div_lt_one hs_pos]
    exact hX_lt_s
  have hX_pos : 0 < X := by
    by_contra hnot
    have hX_le_zero : X ≤ 0 := le_of_not_gt hnot
    have hX_eq_zero : X = 0 := by linarith
    have hcircle_true :
        X * ((3 / 4 : ℝ) - X / s) ≤
          (A - (1 / 2 : ℝ)) * (1 - X / s) := by
      rw [hX_eq_zero]
      have hδ_nonneg : 0 ≤ A - (1 / 2 : ℝ) := by linarith
      have hfactor : (0 : ℝ) ≤ 1 - 0 / s := by norm_num
      nlinarith
    exact hcircle_fail (by simpa [A] using hcircle_true)
  have ht_pos : 0 < t := by
    dsimp [t]
    exact div_pos hX_pos hs_pos
  have hfail_lt :
      δ * (1 - t) < X * ((3 / 4 : ℝ) - t) := by
    have hlt := lt_of_not_ge hcircle_fail
    simpa [A, δ, t] using hlt
  have ht_lt_three_quarters : t < (3 / 4 : ℝ) := by
    have hleft_nonneg : 0 ≤ δ * (1 - t) :=
      mul_nonneg hδ0 (by linarith)
    have hprod_pos : 0 < X * ((3 / 4 : ℝ) - t) := by
      exact lt_of_le_of_lt hleft_nonneg hfail_lt
    nlinarith [hX_pos]
  have ht_le_three_quarters : t ≤ (3 / 4 : ℝ) := le_of_lt ht_lt_three_quarters
  rcases
    wrongHalf_vertical_positive_width_three_quarters_param t ht_nonneg
      ht_le_three_quarters
  with
    ⟨z, hz0, hz1, ht_def⟩
  let M : ℝ := s * t * ((3 / 4 : ℝ) - t) / (1 - t)
  have hM_pos : 0 < M := by
    have hthree_pos : 0 < (3 / 4 : ℝ) - t := by linarith
    have hden_pos : 0 < 1 - t := by linarith
    dsimp [M]
    exact div_pos (mul_pos (mul_pos hs_pos ht_pos) hthree_pos) hden_pos
  have hδ_le_M : δ ≤ M := by
    have hden_pos : 0 < 1 - t := by linarith
    have hdiv_lt : δ < X * ((3 / 4 : ℝ) - t) / (1 - t) := by
      rw [lt_div_iff₀ hden_pos]
      exact hfail_lt
    have hM_eq : M = X * ((3 / 4 : ℝ) - t) / (1 - t) := by
      dsimp [M]
      rw [hX_def]
      ring
    linarith
  rcases wrongHalf_vertical_positive_width_interval_upper_param δ M hδ0 hM_pos hδ_le_M with
    ⟨u, hu0, hu1, hδ_def_raw⟩
  have hδ_def :
      δ = u * s * t * ((3 / 4 : ℝ) - t) / (1 - t) := by
    rw [hδ_def_raw]
    dsimp [M]
    ring
  have hU :=
    wrongHalf_vertical_positive_width_U_certificate_param A δ X t r s z u
      hA_def hX_def ht_def hδ_def hA_nonneg (le_of_lt hX_lt_A)
      hr0 hr_le_one hs0 hs_le_one hz0 hz1 hu0 hu1
  simpa [A, t] using hU

/-- Nonnegativity of the `U` term in the denominator-free positive-width
vertical-contact endpoint. -/
theorem wrongHalf_vertical_positive_width_U_nonnegative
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
    let t : ℝ := X / s
    let P₀ : ℝ := X / 2 + t / 2 - 1 + t * r * X
    let K : ℝ := (1 / 2 : ℝ) + A - X
    let U : ℝ := A * (P₀ - t * r * A) + K * ((1 / 2 : ℝ) + A * (s - X))
    0 ≤ U :=
  wrongHalf_vertical_positive_width_U_certificate_geometric X a c r s
    hX_nonneg ha0 hac hunit_ac hr0 hs0 hunit_rs hs_pos hX_lt_s hX_lt_A
    hcircle_fail hnot_axis

/-- Compact cleared form of the square-comparison certificate after the
substitutions
`s = 2p/(1+p^2)`, `r = (1-p^2)/(1+p^2)`, `t = 3z/4`, and
`δ = u*s*t*(3/4-t)/(1-t)`.

The positive factor `(1+p^2)^6*(1-t)^4` clears the denominators.  This is the
same rational certificate checked by
`scripts/check_wrong_half_vertical_support.py`, up to the harmless positive
constant converting `(1-t)^4` to `(4-3z)^4`. -/
def wrongHalf_vertical_positive_width_square_cleared (p z u : ℝ) : ℝ :=
  let s : ℝ := 2 * p / (1 + p ^ 2)
  let r : ℝ := (1 - p ^ 2) / (1 + p ^ 2)
  let t : ℝ := 3 * z / 4
  let δ : ℝ := u * s * t * ((3 / 4 : ℝ) - t) / (1 - t)
  let A : ℝ := (1 / 2 : ℝ) + δ
  let X : ℝ := t * s
  let P₀ : ℝ := X / 2 + t / 2 - 1 + t * r * X
  let K : ℝ := (1 / 2 : ℝ) + A - X
  let U : ℝ := A * (P₀ - t * r * A) + K * ((1 / 2 : ℝ) + A * (s - X))
  let V : ℝ := P₀ - t * r * A + K * (r + X)
  ((1 + p ^ 2) ^ 6 * (1 - t) ^ 4) *
    ((U ^ 2 - ((1 / 2 : ℝ) - A ^ 2) * V ^ 2) +
      (1 / 8 : ℝ) * (1 - s) * V)

/-- Generated square-comparison certificate on the unit cube.

This is now the single algebraic obligation for the negative-`V`
square-comparison branch.  The dependency-free checker
`scripts/check_wrong_half_vertical_support.py` verifies the corresponding
Bernstein coefficients in degree `(12,10,4)`. -/
theorem wrongHalf_vertical_positive_width_square_cleared_nonnegative
    (p z u : ℝ)
    (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1)
    (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1)
    (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) :
    0 ≤ wrongHalf_vertical_positive_width_square_cleared p z u := by
  have hExpr :=
    wrongHalf_vertical_square_expression_nonnegative_of_param p z u
      hp0 hp1 hz0 hz1 hu0 hu1
  have ht_nonneg : 0 ≤ 1 - 3 * z / 4 := by
    nlinarith
  have hfactor_nonneg :
      0 ≤ (1 + p ^ 2) ^ 6 * (1 - 3 * z / 4) ^ 4 :=
    mul_nonneg (by positivity) (pow_nonneg ht_nonneg 4)
  dsimp [wrongHalf_vertical_positive_width_square_cleared]
  exact mul_nonneg hfactor_nonneg hExpr

/-- Parameterized certificate obligation for the square-comparison part of the
denominator-free positive-width vertical-contact endpoint. -/
theorem wrongHalf_vertical_positive_width_square_certificate_param
    (A δ X t r s p z u : ℝ)
    (hA_def : A = (1 / 2 : ℝ) + δ)
    (hX_def : X = t * s)
    (hs_def : s = 2 * p / (1 + p ^ 2))
    (hr_def : r = (1 - p ^ 2) / (1 + p ^ 2))
    (ht_def : t = 3 * z / 4)
    (hδ_def : δ = u * s * t * ((3 / 4 : ℝ) - t) / (1 - t))
    (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1)
    (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1)
    (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) :
    let P₀ : ℝ := X / 2 + t / 2 - 1 + t * r * X
    let K : ℝ := (1 / 2 : ℝ) + A - X
    let U : ℝ := A * (P₀ - t * r * A) + K * ((1 / 2 : ℝ) + A * (s - X))
    let V : ℝ := P₀ - t * r * A + K * (r + X)
    0 ≤
      (U ^ 2 - ((1 / 2 : ℝ) - A ^ 2) * V ^ 2) +
        (1 / 8 : ℝ) * (1 - s) * V := by
  intro P₀ K U V
  have ht_nonneg : 0 ≤ t := by
    rw [ht_def]
    positivity
  have ht_le_three_quarters : t ≤ (3 / 4 : ℝ) := by
    rw [ht_def]
    nlinarith
  have hden_t_pos : 0 < 1 - t := by linarith
  have hfactor_pos : 0 < (1 + p ^ 2) ^ 6 * (1 - t) ^ 4 := by positivity
  have hcleared :=
    wrongHalf_vertical_positive_width_square_cleared_nonnegative
      p z u hp0 hp1 hz0 hz1 hu0 hu1
  have hcleared_eq :
      wrongHalf_vertical_positive_width_square_cleared p z u =
        ((1 + p ^ 2) ^ 6 * (1 - t) ^ 4) *
          ((U ^ 2 - ((1 / 2 : ℝ) - A ^ 2) * V ^ 2) +
            (1 / 8 : ℝ) * (1 - s) * V) := by
    dsimp [wrongHalf_vertical_positive_width_square_cleared, P₀, K, U, V]
    rw [← hs_def, ← hr_def, ← ht_def, ← hδ_def, ← hA_def, ← hX_def]
  have hmul_nonneg :
      0 ≤
        ((1 + p ^ 2) ^ 6 * (1 - t) ^ 4) *
          ((U ^ 2 - ((1 / 2 : ℝ) - A ^ 2) * V ^ 2) +
            (1 / 8 : ℝ) * (1 - s) * V) := by
    rwa [← hcleared_eq]
  exact nonneg_of_mul_nonneg_left (by simpa [mul_comm] using hmul_nonneg)
    hfactor_pos

/-- Remaining certificate-transport obligation for the square-comparison part
of the denominator-free positive-width vertical-contact endpoint.

This is the Lean scalar obligation corresponding to
Sublemma `wrong-half-vertical-square-branch` in `proof.tex`.  It is the step
which transports the generated square-comparison certificate from its
parameterized form back to the geometric variables. -/
theorem wrongHalf_vertical_positive_width_square_certificate_geometric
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
    (_hX_lt_A : X < (a + c) / 2)
    (hcircle_fail :
      ¬ X * ((3 / 4 : ℝ) - X / s) ≤
        ((a + c) / 2 - (1 / 2 : ℝ)) * (1 - X / s))
    (_hnot_axis : ¬ (a = 0 ∧ c = 1)) :
    let A : ℝ := (a + c) / 2
    let t : ℝ := X / s
    let P₀ : ℝ := X / 2 + t / 2 - 1 + t * r * X
    let K : ℝ := (1 / 2 : ℝ) + A - X
    let U : ℝ := A * (P₀ - t * r * A) + K * ((1 / 2 : ℝ) + A * (s - X))
    let V : ℝ := P₀ - t * r * A + K * (r + X)
    0 ≤
      (U ^ 2 - ((1 / 2 : ℝ) - A ^ 2) * V ^ 2) +
        (1 / 8 : ℝ) * (1 - s) * V := by
  let A : ℝ := (a + c) / 2
  let δ : ℝ := A - (1 / 2 : ℝ)
  let t : ℝ := X / s
  have hA_def : A = (1 / 2 : ℝ) + δ := by dsimp [δ]; ring
  have hX_def : X = t * s := by
    dsimp [t]
    field_simp [ne_of_gt hs_pos]
  have hc0 : 0 ≤ c := le_trans ha0 hac
  have hA_ge_half : (1 / 2 : ℝ) ≤ A := by
    dsimp [A]
    nlinarith [hunit_ac, ha0, hc0]
  have hδ0 : 0 ≤ δ := by
    dsimp [δ]
    linarith
  have ht_nonneg : 0 ≤ t := by
    dsimp [t]
    positivity
  have ht_lt_one : t < 1 := by
    dsimp [t]
    rw [div_lt_one hs_pos]
    exact hX_lt_s
  have hX_pos : 0 < X := by
    by_contra hnot
    have hX_le_zero : X ≤ 0 := le_of_not_gt hnot
    have hX_eq_zero : X = 0 := by linarith
    have hcircle_true :
        X * ((3 / 4 : ℝ) - X / s) ≤
          (A - (1 / 2 : ℝ)) * (1 - X / s) := by
      rw [hX_eq_zero]
      have hδ_nonneg : 0 ≤ A - (1 / 2 : ℝ) := by linarith
      have hfactor : (0 : ℝ) ≤ 1 - 0 / s := by norm_num
      nlinarith
    exact hcircle_fail (by simpa [A] using hcircle_true)
  have ht_pos : 0 < t := by
    dsimp [t]
    exact div_pos hX_pos hs_pos
  have hfail_lt :
      δ * (1 - t) < X * ((3 / 4 : ℝ) - t) := by
    have hlt := lt_of_not_ge hcircle_fail
    simpa [A, δ, t] using hlt
  have ht_lt_three_quarters : t < (3 / 4 : ℝ) := by
    have hleft_nonneg : 0 ≤ δ * (1 - t) :=
      mul_nonneg hδ0 (by linarith)
    have hprod_pos : 0 < X * ((3 / 4 : ℝ) - t) := by
      exact lt_of_le_of_lt hleft_nonneg hfail_lt
    nlinarith [hX_pos]
  have ht_le_three_quarters : t ≤ (3 / 4 : ℝ) := le_of_lt ht_lt_three_quarters
  rcases
    wrongHalf_vertical_positive_width_three_quarters_param t ht_nonneg
      ht_le_three_quarters
  with
    ⟨z, hz0, hz1, ht_def⟩
  let M : ℝ := s * t * ((3 / 4 : ℝ) - t) / (1 - t)
  have hM_pos : 0 < M := by
    have hthree_pos : 0 < (3 / 4 : ℝ) - t := by linarith
    have hden_pos : 0 < 1 - t := by linarith
    dsimp [M]
    exact div_pos (mul_pos (mul_pos hs_pos ht_pos) hthree_pos) hden_pos
  have hδ_le_M : δ ≤ M := by
    have hden_pos : 0 < 1 - t := by linarith
    have hdiv_lt : δ < X * ((3 / 4 : ℝ) - t) / (1 - t) := by
      rw [lt_div_iff₀ hden_pos]
      exact hfail_lt
    have hM_eq : M = X * ((3 / 4 : ℝ) - t) / (1 - t) := by
      dsimp [M]
      rw [hX_def]
      ring
    linarith
  rcases wrongHalf_vertical_positive_width_interval_upper_param δ M hδ0 hM_pos hδ_le_M with
    ⟨u, hu0, hu1, hδ_def_raw⟩
  have hδ_def :
      δ = u * s * t * ((3 / 4 : ℝ) - t) / (1 - t) := by
    rw [hδ_def_raw]
    dsimp [M]
    ring
  rcases wrongHalf_vertical_positive_width_quadrant_unit_param r s hr0 hs0 hunit_rs with
    ⟨p, hp0, hp1, hs_def, hr_def⟩
  have hcert :=
    wrongHalf_vertical_positive_width_square_certificate_param A δ X t r s p z u
      hA_def hX_def hs_def hr_def ht_def hδ_def hp0 hp1 hz0 hz1 hu0 hu1
  simpa [A, t] using hcert

/-- Square-comparison branch for the denominator-free positive-width
vertical-contact endpoint.

This extracts the desired inequality from the explicit certificate-transport
obligation
`wrongHalf_vertical_positive_width_square_certificate_geometric`. -/
theorem wrongHalf_vertical_positive_width_square_branch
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
    V < 0 → B ^ 2 * V ^ 2 ≤ U ^ 2 := by
  intro A B t P₀ K U V hV_neg
  have hB_sq : B ^ 2 = (1 / 2 : ℝ) - A ^ 2 := by
    dsimp [A, B]
    nlinarith [hunit_ac]
  have hs_le_one : s ≤ 1 := by
    nlinarith [hunit_rs, sq_nonneg r, sq_nonneg (s - 1)]
  have hcert :=
    wrongHalf_vertical_positive_width_square_certificate_geometric X a c r s
      hX_nonneg ha0 hac hunit_ac hr0 hs0 hunit_rs hs_pos hX_lt_s hX_lt_A
      hcircle_fail hnot_axis
  have hcert_local :
      0 ≤
        (U ^ 2 - ((1 / 2 : ℝ) - A ^ 2) * V ^ 2) +
          (1 / 8 : ℝ) * (1 - s) * V := by
    simpa [A, B, t, P₀, K, U, V] using hcert
  have htail_nonpos : (1 / 8 : ℝ) * (1 - s) * V ≤ 0 := by
    have hfactor_nonneg : 0 ≤ (1 / 8 : ℝ) * (1 - s) := by
      linarith [hs_le_one]
    exact mul_nonpos_of_nonneg_of_nonpos hfactor_nonneg (le_of_lt hV_neg)
  have hcore_nonneg : 0 ≤ U ^ 2 - B ^ 2 * V ^ 2 := by
    rw [hB_sq]
    linarith [hcert_local, htail_nonpos]
  linarith [hcore_nonneg]

end CenterAreaLemma
