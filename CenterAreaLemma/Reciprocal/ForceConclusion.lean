import CenterAreaLemma.Reciprocal.CompleteContact
import CenterAreaLemma.Reciprocal.Forces

noncomputable section

open Module
open scoped EuclideanGeometry

namespace CenterAreaLemma.Reciprocal

/-- An oriented determinant of two unit vectors is at most one. -/
theorem oriented_planarDet_le_one
    (sigma : ℝ) (u v : Point)
    (hsigma : sigma ^ 2 = 1)
    (hu : ‖u‖ = (1 : ℝ)) (hv : ‖v‖ = (1 : ℝ)) :
    sigma * planarDet u v ≤ 1 := by
  calc
    sigma * planarDet u v = inner ℝ (quarterTurn sigma u) v := by
      rw [inner_quarterTurn_left]
    _ ≤ ‖quarterTurn sigma u‖ * ‖v‖ := real_inner_le_norm _ _
    _ = 1 := by rw [norm_quarterTurn sigma u hsigma, hu, hv, one_mul]

/-- The reciprocal equations, contacts, and a lower bound on total multiplier
mass imply doubled area at least one. -/
theorem reciprocal_area_ge_one_of_lambda_sum
    (sigma : ℝ) (B C : Point) (n : Fin 3 → Point) (H lambda : Fin 3 → ℝ)
    (hsigma : sigma ^ 2 = 1)
    (hlambda : ∀ i, 0 ≤ lambda i)
    (hH : ∀ i, 1 ≤ H i)
    (hcontact : ∀ i, inner ℝ (centerEdge B C i) (n i) = H i)
    (hbalance₁ :
      B = quarterTurn sigma (lambda 2 • n 2 - lambda 1 • n 1))
    (hbalance₂ :
      C - B = quarterTurn sigma (lambda 0 • n 0 - lambda 2 • n 2))
    (hbalance₃ :
      -C = quarterTurn sigma (lambda 1 • n 1 - lambda 0 • n 0))
    (hlambda_sum : 2 ≤ lambda 0 + lambda 1 + lambda 2) :
    1 ≤ sigma * planarDet B (C - B) := by
  obtain ⟨_hsystem, heuler⟩ :=
    force_balance_scalar_system_and_euler
      sigma (lambda 0) (lambda 1) (lambda 2)
      (H 0) (H 1) (H 2)
      B (C - B) (-C) (n 0) (n 1) (n 2)
      hsigma hbalance₁ hbalance₂ hbalance₃
      (hcontact 0) (hcontact 1) (hcontact 2)
  have hweighted := weighted_contact_sum_ge_two
    (lambda 0) (lambda 1) (lambda 2) (H 0) (H 1) (H 2)
    (hlambda 0) (hlambda 1) (hlambda 2)
    (hH 0) (hH 1) (hH 2) hlambda_sum
  linarith

/-- Easy-sign branch of the reciprocal proof: if one oriented sine is
nonpositive, the sine system already forces enough multiplier mass. -/
theorem reciprocal_area_ge_one_of_nonpositive_sine
    (sigma : ℝ) (B C : Point) (n : Fin 3 → Point) (H lambda : Fin 3 → ℝ)
    (hsigma : sigma ^ 2 = 1)
    (hn : ∀ i, ‖n i‖ = (1 : ℝ))
    (hlambda : ∀ i, 0 ≤ lambda i)
    (hH : ∀ i, 1 ≤ H i)
    (hcontact : ∀ i, inner ℝ (centerEdge B C i) (n i) = H i)
    (hbalance₁ :
      B = quarterTurn sigma (lambda 2 • n 2 - lambda 1 • n 1))
    (hbalance₂ :
      C - B = quarterTurn sigma (lambda 0 • n 0 - lambda 2 • n 2))
    (hbalance₃ :
      -C = quarterTurn sigma (lambda 1 • n 1 - lambda 0 • n 0))
    (hnonpos :
      sigma * planarDet (n 0) (n 1) ≤ 0 ∨
      sigma * planarDet (n 1) (n 2) ≤ 0 ∨
      sigma * planarDet (n 2) (n 0) ≤ 0) :
    1 ≤ sigma * planarDet B (C - B) := by
  obtain ⟨hsystem, _heuler⟩ :=
    force_balance_scalar_system_and_euler
      sigma (lambda 0) (lambda 1) (lambda 2)
      (H 0) (H 1) (H 2)
      B (C - B) (-C) (n 0) (n 1) (n 2)
      hsigma hbalance₁ hbalance₂ hbalance₃
      (hcontact 0) (hcontact 1) (hcontact 2)
  have hsum := multiplier_sum_ge_two_of_nonpositive_sine
    (lambda 0) (lambda 1) (lambda 2)
    (H 0) (H 1) (H 2)
    (sigma * planarDet (n 0) (n 1))
    (sigma * planarDet (n 1) (n 2))
    (sigma * planarDet (n 2) (n 0))
    (hlambda 0) (hlambda 1) (hlambda 2)
    (hH 0) (hH 1) (hH 2)
    (oriented_planarDet_le_one sigma (n 0) (n 1) hsigma (hn 0) (hn 1))
    (oriented_planarDet_le_one sigma (n 1) (n 2) hsigma (hn 1) (hn 2))
    (oriented_planarDet_le_one sigma (n 2) (n 0) hsigma (hn 2) (hn 0))
    hnonpos hsystem
  exact reciprocal_area_ge_one_of_lambda_sum sigma B C n H lambda hsigma
    hlambda hH hcontact hbalance₁ hbalance₂ hbalance₃ hsum

end CenterAreaLemma.Reciprocal
