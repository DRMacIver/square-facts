import SquareFacts.RectangleScore

open scoped BigOperators
open Set

namespace SquareFacts

namespace Sharpness

abbrev Point := RectangleScore.Point

/-- The open interval which is the interior of a unit interval centered at `n`. -/
def unitOpenInterval (n : ℕ) : Set ℝ :=
  Ioo ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2)

/-- The open interior of the axis-parallel unit square centered at an integer grid point. -/
def integerGridOpenSquare {a b : ℕ} (p : Fin (a + 1) × Fin (b + 1)) : Set Point :=
  unitOpenInterval p.1.val ×ˢ unitOpenInterval p.2.val

/-- The center of the grid square indexed by `p`. -/
def integerGridCenter {a b : ℕ} (p : Fin (a + 1) × Fin (b + 1)) : Point :=
  ((p.1.val : ℝ), (p.2.val : ℝ))

lemma disjoint_unitOpenInterval_of_ne {m n : ℕ} (hmn : m ≠ n) :
    Disjoint (unitOpenInterval m) (unitOpenInterval n) := by
  rw [unitOpenInterval, unitOpenInterval, Set.Ioo_disjoint_Ioo]
  by_cases hlt : m < n
  · have hsucc : m + 1 ≤ n := Nat.succ_le_iff.mpr hlt
    have hsuccR : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hsucc
    have hsep : (m : ℝ) + 1 / 2 ≤ (n : ℝ) - 1 / 2 := by nlinarith
    exact le_trans (min_le_left _ _) (le_trans hsep (le_max_right _ _))
  · have hnle : n ≤ m := Nat.le_of_not_gt hlt
    have hlt' : n < m := lt_of_le_of_ne hnle hmn.symm
    have hsucc : n + 1 ≤ m := Nat.succ_le_iff.mpr hlt'
    have hsuccR : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hsucc
    have hsep : (n : ℝ) + 1 / 2 ≤ (m : ℝ) - 1 / 2 := by nlinarith
    exact le_trans (min_le_right _ _) (le_trans hsep (le_max_left _ _))

theorem integerGridCenter_mem_rectangle (a b : ℕ)
    (p : Fin (a + 1) × Fin (b + 1)) :
    integerGridCenter p ∈ RectangleScore.rectangle (a : ℝ) (b : ℝ) := by
  dsimp [integerGridCenter, RectangleScore.rectangle]
  constructor
  · constructor
    · change (0 : ℝ) ≤ (p.1.val : ℝ)
      exact_mod_cast Nat.zero_le p.1.val
    · have hp : p.1.val ≤ a := Nat.lt_succ_iff.mp p.1.isLt
      change (p.1.val : ℝ) ≤ (a : ℝ)
      exact_mod_cast hp
  · constructor
    · change (0 : ℝ) ≤ (p.2.val : ℝ)
      exact_mod_cast Nat.zero_le p.2.val
    · have hp : p.2.val ≤ b := Nat.lt_succ_iff.mp p.2.isLt
      change (p.2.val : ℝ) ≤ (b : ℝ)
      exact_mod_cast hp

theorem integerGridOpenSquare_pairwiseDisjoint (a b : ℕ) :
    Pairwise
      (fun p q : Fin (a + 1) × Fin (b + 1) =>
        Disjoint (integerGridOpenSquare p) (integerGridOpenSquare q)) := by
  intro p q hpq
  have hcoord : p.1.val ≠ q.1.val ∨ p.2.val ≠ q.2.val := by
    by_contra h
    push Not at h
    apply hpq
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  unfold integerGridOpenSquare
  rw [Set.disjoint_prod]
  exact hcoord.imp disjoint_unitOpenInterval_of_ne disjoint_unitOpenInterval_of_ne

theorem integerGridCard (a b : ℕ) :
    Fintype.card (Fin (a + 1) × Fin (b + 1)) = (a + 1) * (b + 1) :=
  SquareFacts.integer_grid_card a b

end Sharpness

end SquareFacts
