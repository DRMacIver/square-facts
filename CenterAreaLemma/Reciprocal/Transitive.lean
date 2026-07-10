import Mathlib

noncomputable section

namespace CenterAreaLemma.Reciprocal

/-! Scalar inequalities for the transitive-owner branch of the
reciprocal-force proof. -/

/-- A concave function that vanishes at zero is subadditive on nonnegative
arguments whenever the whole segment from zero to their sum lies in its
concavity domain. -/
theorem ConcaveOn.subadd_of_nonneg
    {s : Set ℝ} {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ s f)
    (hzero_mem : 0 ∈ s)
    (hf_zero : f 0 = 0)
    {x y : ℝ}
    (hx : 0 ≤ x)
    (hy : 0 ≤ y)
    (hsum_mem : x + y ∈ s) :
    f (x + y) ≤ f x + f y := by
  by_cases hsum_zero : x + y = 0
  · have hx_zero : x = 0 := by linarith
    have hy_zero : y = 0 := by linarith
    simp [hx_zero, hy_zero, hf_zero]
  · have hsum_pos : 0 < x + y := lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm hsum_zero)
    let a := x / (x + y)
    let b := y / (x + y)
    have ha : 0 ≤ a := div_nonneg hx (le_of_lt hsum_pos)
    have hb : 0 ≤ b := div_nonneg hy (le_of_lt hsum_pos)
    have hab : a + b = 1 := by
      dsimp [a, b]
      field_simp [ne_of_gt hsum_pos]
    have hax : a * (x + y) = x := by
      dsimp [a]
      field_simp [ne_of_gt hsum_pos]
    have hby : b * (x + y) = y := by
      dsimp [b]
      field_simp [ne_of_gt hsum_pos]
    have hx_concave := hf.2 hsum_mem hzero_mem ha hb hab
    have hy_concave := hf.2 hsum_mem hzero_mem hb ha (by linarith)
    have hx_bound : a * f (x + y) ≤ f x := by
      simpa [smul_eq_mul, hf_zero, hax] using hx_concave
    have hy_bound : b * f (x + y) ≤ f y := by
      simpa [smul_eq_mul, hf_zero, hby] using hy_concave
    calc
      f (x + y) = (a + b) * f (x + y) := by rw [hab, one_mul]
      _ = a * f (x + y) + b * f (x + y) := by ring
      _ ≤ f x + f y := add_le_add hx_bound hy_bound

/-- The cosine of an angle with half-angle tangent `r`. -/
def halfAngleCos (r : ℝ) : ℝ :=
  (1 - r ^ 2) / (1 + r ^ 2)

/-- The sine of an angle with half-angle tangent `r`. -/
def halfAngleSin (r : ℝ) : ℝ :=
  2 * r / (1 + r ^ 2)

/-- The contact threshold between the source and middle frames. -/
def transitiveA (r : ℝ) : ℝ :=
  (1 + halfAngleCos r + halfAngleSin r) / 2

/-- First coefficient in the transitive identity. -/
def transitiveAlpha (r : ℝ) : ℝ :=
  r / ((1 + r) * (1 + r ^ 2))

/-- Second coefficient in the transitive identity. -/
def transitiveBeta (r : ℝ) : ℝ :=
  (1 + r + r ^ 2) / (2 * (1 + r))

/-- Constant remainder in the transitive identity. -/
def transitiveRemainder (r : ℝ) : ℝ :=
  r * (1 - r) * (3 - 2 * r + 2 * r ^ 2 - r ^ 3) /
    (2 * (1 + r ^ 2) ^ 2)

theorem transitiveAlpha_nonneg (r : ℝ) (hr : 0 ≤ r) :
    0 ≤ transitiveAlpha r := by
  unfold transitiveAlpha
  positivity

theorem transitiveBeta_nonneg (r : ℝ) (hr : 0 ≤ r) :
    0 ≤ transitiveBeta r := by
  unfold transitiveBeta
  positivity

theorem transitiveRemainder_nonneg
    (r : ℝ) (hr_pos : 0 < r) (hr_lt : r < 1) :
    0 ≤ transitiveRemainder r := by
  have hr_nonneg : 0 ≤ r := le_of_lt hr_pos
  have hr_sq_le_one : r ^ 2 ≤ 1 := by nlinarith
  have hr_cube_le_r : r ^ 3 ≤ r := by
    calc
      r ^ 3 = r * r ^ 2 := by ring
      _ ≤ r * 1 := mul_le_mul_of_nonneg_left hr_sq_le_one hr_nonneg
      _ = r := by ring
  have hpoly : 0 ≤ 3 - 2 * r + 2 * r ^ 2 - r ^ 3 := by
    nlinarith [sq_nonneg r]
  unfold transitiveRemainder
  exact div_nonneg
    (mul_nonneg (mul_nonneg hr_nonneg (by linarith)) hpoly)
    (by positivity)

/-- Equation (18) of the reciprocal-force proof, after the tangent half-angle
substitution. The other two equations of the transitive system are used here
as definitions of `B` and `C`. -/
theorem transitive_identity
    (r l1 l2 l3 B C : ℝ)
    (hr : 0 < r)
    (hA : transitiveA r = halfAngleCos r * l2 + l3)
    (hB : B = halfAngleCos r * l1 + halfAngleSin r * l3)
    (hC : C = l1 + halfAngleSin r * l2) :
    transitiveA r * l1 + l2 + l3 - 2 =
      transitiveAlpha r * (C - 1) +
        transitiveBeta r * (B + C - transitiveA r - 1) +
          transitiveRemainder r := by
  subst B
  subst C
  have hr_one_ne : 1 + r ≠ 0 := by positivity
  have hr_sq_ne : 1 + r ^ 2 ≠ 0 := by positivity
  dsimp [transitiveA, halfAngleCos, halfAngleSin, transitiveAlpha,
    transitiveBeta, transitiveRemainder] at hA ⊢
  field_simp [hr_one_ne, hr_sq_ne] at hA ⊢
  nlinarith [hA]

/-- The scalar conclusion of the transitive-owner branch. -/
theorem transitive_weighted_sum_ge_two
    (r l1 l2 l3 B C : ℝ)
    (hr_pos : 0 < r)
    (hr_lt : r < 1)
    (hA : transitiveA r = halfAngleCos r * l2 + l3)
    (hB : B = halfAngleCos r * l1 + halfAngleSin r * l3)
    (hC : C = l1 + halfAngleSin r * l2)
    (hC_one : 1 ≤ C)
    (hframe : transitiveA r + 1 ≤ B + C) :
    2 ≤ transitiveA r * l1 + l2 + l3 := by
  have halpha := transitiveAlpha_nonneg r (le_of_lt hr_pos)
  have hbeta := transitiveBeta_nonneg r (le_of_lt hr_pos)
  have hremainder := transitiveRemainder_nonneg r hr_pos hr_lt
  have halpha_term : 0 ≤ transitiveAlpha r * (C - 1) :=
    mul_nonneg halpha (sub_nonneg.mpr hC_one)
  have hbeta_term :
      0 ≤ transitiveBeta r * (B + C - transitiveA r - 1) :=
    mul_nonneg hbeta (by linarith)
  have hid := transitive_identity r l1 l2 l3 B C hr_pos hA hB hC
  linarith

/-- Assembly form of the transitive scalar argument. The hypotheses are the
three reciprocal-force equations, the frame-excess triangle inequality, and
the elementary lower bounds on frame thresholds. -/
theorem transitive_system_bounds
    (r c s A B C l1 l2 l3 : ℝ)
    (hr_pos : 0 < r)
    (hr_lt : r < 1)
    (hc : c = halfAngleCos r)
    (hs : s = halfAngleSin r)
    (hA_def : A = (1 + c + s) / 2)
    (hA_system : A = c * l2 + l3)
    (hB_system : B = c * l1 + s * l3)
    (hC_system : C = l1 + s * l2)
    (hl : 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3)
    (hB_one : 1 ≤ B)
    (hC_one : 1 ≤ C)
    (hframe : A + 1 ≤ B + C) :
    2 ≤ A * l1 + l2 + l3 ∧
      2 ≤ A * l1 + B * l2 + C * l3 := by
  rcases hl with ⟨_, hl2, hl3⟩
  have hA_eq : A = transitiveA r := by
    simp [transitiveA, hA_def, hc, hs]
  have hA_system' :
      transitiveA r = halfAngleCos r * l2 + l3 := by
    simpa [← hA_eq, ← hc] using hA_system
  have hB_system' :
      B = halfAngleCos r * l1 + halfAngleSin r * l3 := by
    simpa [hc, hs] using hB_system
  have hC_system' : C = l1 + halfAngleSin r * l2 := by
    simpa [hs] using hC_system
  have hfirst' := transitive_weighted_sum_ge_two
    r l1 l2 l3 B C hr_pos hr_lt hA_system' hB_system' hC_system' hC_one
      (by simpa [← hA_eq] using hframe)
  have hfirst : 2 ≤ A * l1 + l2 + l3 := by simpa [hA_eq] using hfirst'
  have hB_mul : l2 ≤ B * l2 := by
    simpa using mul_le_mul_of_nonneg_right hB_one hl2
  have hC_mul : l3 ≤ C * l3 := by
    simpa using mul_le_mul_of_nonneg_right hC_one hl3
  exact ⟨hfirst, by linarith⟩

end CenterAreaLemma.Reciprocal
