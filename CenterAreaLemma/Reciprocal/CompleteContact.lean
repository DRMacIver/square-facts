import CenterAreaLemma.Reciprocal.Stationarity

noncomputable section

open Module
open scoped EuclideanGeometry

namespace CenterAreaLemma.Reciprocal

/-- First-order minimality with respect to the currently active fixed
separating branches. -/
def ActiveFirstOrder
    (sigma : ℝ) (B C : Point) (n : Fin 3 → Point) (H : Fin 3 → ℝ) : Prop :=
  ∀ v : CenterPair,
    (∀ i, inner ℝ (centerEdge B C i) (n i) = H i →
      0 ≤ inner ℝ (contactGenerator n i) v) →
    0 ≤ inner ℝ (areaGradient sigma B C) v

/-- The dual of a single closed half-space is its nonnegative normal ray. -/
theorem eq_nonnegative_smul_of_halfspace
    (n g : Point) (hn : ‖n‖ = (1 : ℝ))
    (h : ∀ u : Point, 0 ≤ inner ℝ n u → 0 ≤ inner ℝ g u) :
    ∃ lambda : ℝ, 0 ≤ lambda ∧ g = lambda • n := by
  let lambda : ℝ := inner ℝ g n
  have hnn : inner ℝ n n = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hn]
    norm_num
  have hlambda : 0 ≤ lambda := by
    exact h n (by rw [hnn]; norm_num)
  let u : Point := g - lambda • n
  have hnu : inner ℝ n u = 0 := by
    dsimp [u, lambda]
    rw [inner_sub_right, inner_smul_right, real_inner_comm g n, hnn]
    ring
  have hgu_nonneg : 0 ≤ inner ℝ g u := h u (le_of_eq hnu.symm)
  have hgu_nonpos : inner ℝ g u ≤ 0 := by
    have hneg := h (-u) (by simp [hnu])
    simpa using hneg
  have hgu : inner ℝ g u = 0 := le_antisymm hgu_nonpos hgu_nonneg
  have huu : inner ℝ u u = 0 := by
    calc
      inner ℝ u u = inner ℝ (g - lambda • n) u := rfl
      _ = inner ℝ g u - inner ℝ (lambda • n) u := inner_sub_left _ _ _
      _ = 0 := by simp [hgu, real_inner_smul_left, hnu]
  have hu : u = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    exact huu
  refine ⟨lambda, hlambda, ?_⟩
  dsimp [u] at hu
  exact sub_eq_zero.mp hu

theorem eq_zero_of_unconstrained_firstOrder
    (g : Point) (h : ∀ u : Point, 0 ≤ inner ℝ g u) :
    g = 0 := by
  have hneg := h (-g)
  have hself : inner ℝ g g = 0 := by
    have hnonneg : 0 ≤ inner ℝ g g := real_inner_self_nonneg
    simpa using le_antisymm (by simpa using hneg) hnonneg
  exact inner_self_eq_zero.mp hself

theorem norm_quarterTurn
    (sigma : ℝ) (v : Point) (hsigma : sigma ^ 2 = 1) :
    ‖quarterTurn sigma v‖ = ‖v‖ := by
  have hsq : ‖quarterTurn sigma v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp [quarterTurn, point, xCoord, heightAboveXAxis, Fin.sum_univ_two]
    nlinarith
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem contradiction_of_one_contact
    (D H lambda : ℝ) (g n r : Point)
    (hn : ‖n‖ = (1 : ℝ))
    (hlambda : 0 ≤ lambda)
    (hg : g = lambda • n)
    (hgr : inner ℝ g r = D)
    (hnr : inner ℝ n r = H)
    (hH : 1 ≤ H)
    (hg_norm : 1 ≤ ‖g‖)
    (hD : D < 1) : False := by
  have hnorm_lambda : ‖g‖ = lambda := by
    rw [hg, norm_smul, Real.norm_eq_abs, hn, mul_one, abs_of_nonneg hlambda]
  have hlambda_one : 1 ≤ lambda := by linarith
  have hDH : D = lambda * H := by
    rw [← hgr, hg, real_inner_smul_left, hnr]
  nlinarith [mul_nonneg hlambda (sub_nonneg.mpr hH)]

/-- At a positive-area local minimizer below doubled area one, all three fixed
separating branches are active. This is the formal complete-contact lemma.

The proof only uses first-order minimality. If a branch were inactive, one of
its endpoints would have zero or one active incident branch. Zero branches
would force the opposite-side area gradient to vanish; one branch would make
that gradient a nonnegative multiple of its unit normal, forcing `D ≥ 1`. -/
theorem complete_contact_of_activeFirstOrder
    (sigma D : ℝ) (B C : Point) (n : Fin 3 → Point) (H : Fin 3 → ℝ)
    (hsigma : sigma ^ 2 = 1)
    (hD_def : D = sigma * planarDet B C)
    (hD_pos : 0 < D)
    (hD_lt : D < 1)
    (hn : ∀ i, ‖n i‖ = (1 : ℝ))
    (hH : ∀ i, 1 ≤ H i)
    (hside : ∀ i, 1 ≤ ‖centerEdge B C i‖)
    (hfirst : ActiveFirstOrder sigma B C n H) :
    ∀ i, inner ℝ (centerEdge B C i) (n i) = H i := by
  have harea_vertex₀ (u : Point) :
      inner ℝ (areaGradient sigma B C) (centerPair (-u) (-u)) =
        inner ℝ (quarterTurn sigma (C - B)) u := by
    rw [inner_areaGradient, inner_quarterTurn_left]
    simp only [centerPair]
    congr 1
    unfold planarDet
    simp [xCoord, heightAboveXAxis]
    ring
  have harea_vertex₁ (u : Point) :
      inner ℝ (areaGradient sigma B C) (centerPair u 0) =
        inner ℝ (-quarterTurn sigma C) u := by
    rw [inner_areaGradient, inner_neg_left, inner_quarterTurn_left]
    simp only [centerPair]
    unfold planarDet
    simp [xCoord, heightAboveXAxis]
    ring
  have harea_vertex₂ (u : Point) :
      inner ℝ (areaGradient sigma B C) (centerPair 0 u) =
        inner ℝ (quarterTurn sigma B) u := by
    rw [inner_areaGradient, inner_quarterTurn_left]
    simp only [centerPair]
    unfold planarDet
    simp [xCoord, heightAboveXAxis]
  have hdet_vertex₀ :
      inner ℝ (quarterTurn sigma (C - B)) (-C) = D := by
    rw [inner_quarterTurn_left, hD_def]
    congr 1
    unfold planarDet
    simp [xCoord, heightAboveXAxis]
    ring
  have hdet_vertex₁ : inner ℝ (-quarterTurn sigma C) B = D := by
    rw [inner_neg_left, inner_quarterTurn_left, hD_def]
    unfold planarDet
    simp [xCoord, heightAboveXAxis]
    ring
  have hdet_vertex₂ :
      inner ℝ (quarterTurn sigma B) (C - B) = D := by
    rw [inner_quarterTurn_left, hD_def]
    congr 1
    unfold planarDet
    simp [xCoord, heightAboveXAxis]
    ring
  by_contra hnot
  push Not at hnot
  obtain ⟨i, hi⟩ := hnot
  fin_cases i
  · by_cases hactive₂ : inner ℝ (centerEdge B C 2) (n 2) = H 2
    · have hhalf : ∀ u : Point, 0 ≤ inner ℝ (n 2) u →
          0 ≤ inner ℝ (quarterTurn sigma (C - B)) u := by
        intro u hu
        rw [← harea_vertex₀]
        apply hfirst
        intro j hj
        fin_cases j
        · exact False.elim (hi hj)
        · rw [inner_contactGenerator]
          simp [centerPair, centerEdge]
        · rw [inner_contactGenerator]
          simpa [centerPair, centerEdge, real_inner_comm] using hu
      obtain ⟨lambda, hlambda, hg⟩ :=
        eq_nonnegative_smul_of_halfspace (n 2)
          (quarterTurn sigma (C - B)) (hn 2) hhalf
      exact contradiction_of_one_contact D (H 2) lambda
        (quarterTurn sigma (C - B)) (n 2) (-C) (hn 2)
        hlambda hg hdet_vertex₀
        (by simpa [centerEdge, real_inner_comm] using hactive₂) (hH 2)
        (by rw [norm_quarterTurn sigma (C - B) hsigma]; exact hside 1) hD_lt
    · have hall : ∀ u : Point,
          0 ≤ inner ℝ (quarterTurn sigma (C - B)) u := by
        intro u
        rw [← harea_vertex₀]
        apply hfirst
        intro j hj
        fin_cases j
        · exact False.elim (hi hj)
        · rw [inner_contactGenerator]
          simp [centerPair, centerEdge]
        · exact False.elim (hactive₂ hj)
      have hzero := eq_zero_of_unconstrained_firstOrder _ hall
      have hnorm : ‖quarterTurn sigma (C - B)‖ = 0 := by rw [hzero, norm_zero]
      rw [norm_quarterTurn sigma (C - B) hsigma] at hnorm
      have hs : 1 ≤ ‖C - B‖ := by simpa [centerEdge] using hside 1
      linarith
  · by_cases hactive₀ : inner ℝ (centerEdge B C 0) (n 0) = H 0
    · have hhalf : ∀ u : Point, 0 ≤ inner ℝ (n 0) u →
          0 ≤ inner ℝ (-quarterTurn sigma C) u := by
        intro u hu
        rw [← harea_vertex₁]
        apply hfirst
        intro j hj
        fin_cases j
        · rw [inner_contactGenerator]
          simpa [centerPair, centerEdge, real_inner_comm] using hu
        · exact False.elim (hi hj)
        · rw [inner_contactGenerator]
          simp [centerPair, centerEdge]
      obtain ⟨lambda, hlambda, hg⟩ :=
        eq_nonnegative_smul_of_halfspace (n 0) (-quarterTurn sigma C)
          (hn 0) hhalf
      exact contradiction_of_one_contact D (H 0) lambda
        (-quarterTurn sigma C) (n 0) B (hn 0)
        hlambda hg hdet_vertex₁
        (by simpa [centerEdge, real_inner_comm] using hactive₀) (hH 0)
        (by rw [norm_neg, norm_quarterTurn sigma C hsigma];
            simpa [centerEdge] using hside 2) hD_lt
    · have hall : ∀ u : Point, 0 ≤ inner ℝ (-quarterTurn sigma C) u := by
        intro u
        rw [← harea_vertex₁]
        apply hfirst
        intro j hj
        fin_cases j
        · exact False.elim (hactive₀ hj)
        · exact False.elim (hi hj)
        · rw [inner_contactGenerator]
          simp [centerPair, centerEdge]
      have hzero := eq_zero_of_unconstrained_firstOrder _ hall
      have hnorm : ‖-quarterTurn sigma C‖ = 0 := by rw [hzero, norm_zero]
      rw [norm_neg, norm_quarterTurn sigma C hsigma] at hnorm
      have := hside 2
      simp [centerEdge] at this
      linarith
  · by_cases hactive₁ : inner ℝ (centerEdge B C 1) (n 1) = H 1
    · have hhalf : ∀ u : Point, 0 ≤ inner ℝ (n 1) u →
          0 ≤ inner ℝ (quarterTurn sigma B) u := by
        intro u hu
        rw [← harea_vertex₂]
        apply hfirst
        intro j hj
        fin_cases j
        · rw [inner_contactGenerator]
          simp [centerPair, centerEdge]
        · rw [inner_contactGenerator]
          simpa [centerPair, centerEdge, real_inner_comm] using hu
        · exact False.elim (hi hj)
      obtain ⟨lambda, hlambda, hg⟩ :=
        eq_nonnegative_smul_of_halfspace (n 1) (quarterTurn sigma B)
          (hn 1) hhalf
      exact contradiction_of_one_contact D (H 1) lambda
        (quarterTurn sigma B) (n 1) (C - B) (hn 1)
        hlambda hg hdet_vertex₂
        (by simpa [centerEdge, real_inner_comm] using hactive₁) (hH 1)
        (by rw [norm_quarterTurn sigma B hsigma];
            simpa [centerEdge] using hside 0) hD_lt
    · have hall : ∀ u : Point, 0 ≤ inner ℝ (quarterTurn sigma B) u := by
        intro u
        rw [← harea_vertex₂]
        apply hfirst
        intro j hj
        fin_cases j
        · rw [inner_contactGenerator]
          simp [centerPair, centerEdge]
        · exact False.elim (hactive₁ hj)
        · exact False.elim (hi hj)
      have hzero := eq_zero_of_unconstrained_firstOrder _ hall
      have hnorm : ‖quarterTurn sigma B‖ = 0 := by rw [hzero, norm_zero]
      rw [norm_quarterTurn sigma B hsigma] at hnorm
      have hs : 1 ≤ ‖B‖ := by simpa [centerEdge] using hside 0
      linarith

end CenterAreaLemma.Reciprocal
