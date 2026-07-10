import CenterAreaLemma.Reciprocal.Farkas
import CenterAreaLemma.Reciprocal.ForceGeometry

noncomputable section

open Module
open scoped EuclideanGeometry

namespace CenterAreaLemma.Reciprocal

/-- A normalized center configuration has its first center at the origin and
records the other two centers. -/
abbrev CenterPair := WithLp 2 (Point × Point)

/-- Package two free centers in the Hilbert-space `L²` product. -/
def centerPair (B C : Point) : CenterPair :=
  WithLp.toLp 2 (B, C)

/-- The three cyclic edge vectors of the triangle with centers `0, B, C`. -/
def centerEdge (B C : Point) : Fin 3 → Point
  | 0 => B
  | 1 => C - B
  | 2 => -C

/-- Gradient, in the two free centers, of the `i`th fixed separating-branch
functional. -/
def contactGenerator (n : Fin 3 → Point) : Fin 3 → CenterPair
  | 0 => centerPair (n 0) 0
  | 1 => centerPair (-n 1) (n 1)
  | 2 => centerPair 0 (-n 2)

/-- Gradient of `sigma * det(B,C)` in the two free centers. -/
def areaGradient (sigma : ℝ) (B C : Point) : CenterPair :=
  centerPair (-quarterTurn sigma C) (quarterTurn sigma B)

theorem inner_contactGenerator
    (n : Fin 3 → Point) (i : Fin 3) (v : CenterPair) :
    inner ℝ (contactGenerator n i) v =
      inner ℝ (centerEdge v.ofLp.1 v.ofLp.2 i) (n i) := by
  fin_cases i <;>
    simp [contactGenerator, centerPair, centerEdge, WithLp.prod_inner_apply,
      inner_sub_left, real_inner_comm] <;> abel

theorem inner_contactGenerator_dilation
    (n : Fin 3 → Point) (B C : Point) (i : Fin 3) :
    inner ℝ (contactGenerator n i) (centerPair B C) =
      inner ℝ (centerEdge B C i) (n i) :=
  inner_contactGenerator n i (centerPair B C)

theorem inner_areaGradient
    (sigma : ℝ) (B C : Point) (v : CenterPair) :
    inner ℝ (areaGradient sigma B C) v =
      sigma * (planarDet v.ofLp.1 C + planarDet B v.ofLp.2) := by
  rw [areaGradient, centerPair, WithLp.prod_inner_apply, inner_neg_left,
    inner_quarterTurn_left, inner_quarterTurn_left, planarDet_swap]
  ring

theorem quarterTurn_sub (sigma : ℝ) (u v : Point) :
    quarterTurn sigma (u - v) = quarterTurn sigma u - quarterTurn sigma v := by
  ext i
  fin_cases i <;> simp [quarterTurn, point, xCoord, heightAboveXAxis] <;> ring

theorem quarterTurn_smul (sigma a : ℝ) (v : Point) :
    quarterTurn sigma (a • v) = a • quarterTurn sigma v := by
  ext i
  fin_cases i <;> simp [quarterTurn, point, xCoord, heightAboveXAxis] <;> ring

theorem quarterTurn_neg (sigma : ℝ) (v : Point) :
    quarterTurn sigma (-v) = -quarterTurn sigma v := by
  simpa using quarterTurn_smul sigma (-1) v

theorem quarterTurn_quarterTurn
    (sigma : ℝ) (v : Point) (hsigma : sigma ^ 2 = 1) :
    quarterTurn sigma (quarterTurn sigma v) = -v := by
  have hsigma_mul : sigma * sigma = 1 := by
    simpa [pow_two] using hsigma
  ext i
  fin_cases i <;>
    simp [quarterTurn, point, xCoord, heightAboveXAxis] <;>
    rw [← mul_assoc, hsigma_mul, one_mul]

/-- The first-order multiplier rule, specialized to the three fixed contact
branches. The hypothesis says precisely that every infinitesimal motion which
weakly relaxes all three contacts has nonnegative area derivative. -/
theorem exists_reciprocal_forces_of_firstOrder
    (sigma : ℝ) (B C : Point) (n : Fin 3 → Point) (H : Fin 3 → ℝ)
    (hsigma : sigma ^ 2 = 1)
    (hH : ∀ i, 0 < H i)
    (hcontact : ∀ i, inner ℝ (centerEdge B C i) (n i) = H i)
    (hfirst : ∀ v : CenterPair,
      (∀ i, 0 ≤ inner ℝ (contactGenerator n i) v) →
        0 ≤ inner ℝ (areaGradient sigma B C) v) :
    ∃ lambda : Fin 3 → ℝ,
      (∀ i, 0 ≤ lambda i) ∧
        B = quarterTurn sigma (lambda 2 • n 2 - lambda 1 • n 1) ∧
        C - B = quarterTurn sigma (lambda 0 • n 0 - lambda 2 • n 2) ∧
        -C = quarterTurn sigma (lambda 1 • n 1 - lambda 0 • n 0) := by
  have hstrict : ∀ i,
      0 < inner ℝ (contactGenerator n i) (centerPair B C) := by
    intro i
    rw [inner_contactGenerator_dilation, hcontact i]
    exact hH i
  obtain ⟨lambda, hlambda, hgradient⟩ :=
    exists_nonnegative_generator_coefficients
      (contactGenerator n) (areaGradient sigma B C) (centerPair B C)
      hstrict hfirst
  have hcomponent₀ :
      -quarterTurn sigma C = lambda 0 • n 0 - lambda 1 • n 1 := by
    have h := congrArg WithLp.fst hgradient
    simpa [areaGradient, centerPair, contactGenerator, Fin.sum_univ_succ] using h
  have hcomponent₁ :
      quarterTurn sigma B = lambda 1 • n 1 - lambda 2 • n 2 := by
    have h := congrArg WithLp.snd hgradient
    simpa [areaGradient, centerPair, contactGenerator, Fin.sum_univ_succ] using h
  refine ⟨lambda, hlambda, ?_, ?_, ?_⟩
  · rw [show lambda 2 • n 2 - lambda 1 • n 1 =
        -(lambda 1 • n 1 - lambda 2 • n 2) by module]
    rw [← hcomponent₁, quarterTurn_neg,
      quarterTurn_quarterTurn sigma B hsigma, neg_neg]
  · have hsum :
        quarterTurn sigma (C - B) = lambda 2 • n 2 - lambda 0 • n 0 := by
      rw [quarterTurn_sub,
        show quarterTurn sigma C = -(-quarterTurn sigma C) by simp,
        hcomponent₀, hcomponent₁]
      module
    rw [show lambda 0 • n 0 - lambda 2 • n 2 =
        -(lambda 2 • n 2 - lambda 0 • n 0) by module]
    rw [← hsum, quarterTurn_neg,
      quarterTurn_quarterTurn sigma (C - B) hsigma, neg_neg]
  · have hJC :
        quarterTurn sigma C = lambda 1 • n 1 - lambda 0 • n 0 := by
      rw [show quarterTurn sigma C = -(-quarterTurn sigma C) by simp,
        hcomponent₀]
      module
    rw [← hJC, quarterTurn_quarterTurn sigma C hsigma]

end CenterAreaLemma.Reciprocal
