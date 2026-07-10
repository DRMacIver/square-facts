import Mathlib

noncomputable section

namespace CenterAreaLemma.Reciprocal

/-- The scalar system obtained by taking the three contact equations against
the corresponding unit normals in a reciprocal-force triangle. -/
def SineSystem
    (lambda₁ lambda₂ lambda₃ H₁ H₂ H₃ s₁ s₂ s₃ : ℝ) : Prop :=
  H₁ = lambda₂ * s₁ + lambda₃ * s₃ ∧
    H₂ = lambda₃ * s₂ + lambda₁ * s₁ ∧
      H₃ = lambda₁ * s₃ + lambda₂ * s₂

/-- If one oriented sine in the reciprocal-force system is nonpositive, the
two adjacent equations already force total multiplier mass at least two. -/
theorem multiplier_sum_ge_two_of_s₃_nonpos
    (lambda₁ lambda₂ lambda₃ H₁ H₂ H₃ s₁ s₂ s₃ : ℝ)
    (hlambda₁ : 0 ≤ lambda₁)
    (hlambda₂ : 0 ≤ lambda₂)
    (hlambda₃ : 0 ≤ lambda₃)
    (hH₁ : 1 ≤ H₁)
    (hH₂ : 1 ≤ H₂)
    (hs₁ : s₁ ≤ 1)
    (hs₂ : s₂ ≤ 1)
    (hs₃ : s₃ ≤ 0)
    (hsystem : SineSystem lambda₁ lambda₂ lambda₃ H₁ H₂ H₃ s₁ s₂ s₃) :
    2 ≤ lambda₁ + lambda₂ + lambda₃ := by
  rcases hsystem with ⟨heq₁, heq₂, _heq₃⟩
  have hterm₁ : lambda₂ * s₁ ≤ lambda₂ := by
    nlinarith [mul_nonneg hlambda₂ (sub_nonneg.mpr hs₁)]
  have hterm₃ : lambda₃ * s₃ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlambda₃ hs₃
  have hlambda₂_one : 1 ≤ lambda₂ := by
    rw [heq₁] at hH₁
    linarith
  have hterm₂ : lambda₃ * s₂ ≤ lambda₃ := by
    nlinarith [mul_nonneg hlambda₃ (sub_nonneg.mpr hs₂)]
  have hterm₁' : lambda₁ * s₁ ≤ lambda₁ := by
    nlinarith [mul_nonneg hlambda₁ (sub_nonneg.mpr hs₁)]
  have hremaining : 1 ≤ lambda₁ + lambda₃ := by
    rw [heq₂] at hH₂
    linarith
  linarith

/-- Cyclically symmetric version of the easy-sign reciprocal-force bound. -/
theorem multiplier_sum_ge_two_of_nonpositive_sine
    (lambda₁ lambda₂ lambda₃ H₁ H₂ H₃ s₁ s₂ s₃ : ℝ)
    (hlambda₁ : 0 ≤ lambda₁)
    (hlambda₂ : 0 ≤ lambda₂)
    (hlambda₃ : 0 ≤ lambda₃)
    (hH₁ : 1 ≤ H₁)
    (hH₂ : 1 ≤ H₂)
    (hH₃ : 1 ≤ H₃)
    (hs₁_le : s₁ ≤ 1)
    (hs₂_le : s₂ ≤ 1)
    (hs₃_le : s₃ ≤ 1)
    (hnonpos : s₁ ≤ 0 ∨ s₂ ≤ 0 ∨ s₃ ≤ 0)
    (hsystem : SineSystem lambda₁ lambda₂ lambda₃ H₁ H₂ H₃ s₁ s₂ s₃) :
    2 ≤ lambda₁ + lambda₂ + lambda₃ := by
  rcases hnonpos with hs₁ | hs₂ | hs₃
  · have hrotated :
        SineSystem lambda₂ lambda₃ lambda₁ H₂ H₃ H₁ s₂ s₃ s₁ := by
      rcases hsystem with ⟨h₁, h₂, h₃⟩
      exact ⟨h₂, h₃, h₁⟩
    have h := multiplier_sum_ge_two_of_s₃_nonpos
      lambda₂ lambda₃ lambda₁ H₂ H₃ H₁ s₂ s₃ s₁
      hlambda₂ hlambda₃ hlambda₁ hH₂ hH₃ hs₂_le hs₃_le hs₁ hrotated
    linarith
  · have hrotated :
        SineSystem lambda₃ lambda₁ lambda₂ H₃ H₁ H₂ s₃ s₁ s₂ := by
      rcases hsystem with ⟨h₁, h₂, h₃⟩
      exact ⟨h₃, h₁, h₂⟩
    have h := multiplier_sum_ge_two_of_s₃_nonpos
      lambda₃ lambda₁ lambda₂ H₃ H₁ H₂ s₃ s₁ s₂
      hlambda₃ hlambda₁ hlambda₂ hH₃ hH₁ hs₃_le hs₁_le hs₂ hrotated
    linarith
  · exact multiplier_sum_ge_two_of_s₃_nonpos
      lambda₁ lambda₂ lambda₃ H₁ H₂ H₃ s₁ s₂ s₃
      hlambda₁ hlambda₂ hlambda₃ hH₁ hH₂ hs₁_le hs₂_le hs₃ hsystem

/-- Multiplier mass at least two and thresholds at least one imply the
weighted Euler contact sum is at least two. -/
theorem weighted_contact_sum_ge_two
    (lambda₁ lambda₂ lambda₃ H₁ H₂ H₃ : ℝ)
    (hlambda₁ : 0 ≤ lambda₁)
    (hlambda₂ : 0 ≤ lambda₂)
    (hlambda₃ : 0 ≤ lambda₃)
    (hH₁ : 1 ≤ H₁)
    (hH₂ : 1 ≤ H₂)
    (hH₃ : 1 ≤ H₃)
    (hsum : 2 ≤ lambda₁ + lambda₂ + lambda₃) :
    2 ≤ lambda₁ * H₁ + lambda₂ * H₂ + lambda₃ * H₃ := by
  have h₁ : lambda₁ ≤ lambda₁ * H₁ := by nlinarith
  have h₂ : lambda₂ ≤ lambda₂ * H₂ := by nlinarith
  have h₃ : lambda₃ ≤ lambda₃ * H₃ := by nlinarith
  linarith

end CenterAreaLemma.Reciprocal
