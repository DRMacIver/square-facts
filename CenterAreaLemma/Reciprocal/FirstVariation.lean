import CenterAreaLemma.Reciprocal.Extremal
import CenterAreaLemma.Reciprocal.CompleteContact

noncomputable section

open Set Module Filter
open scoped EuclideanGeometry Topology

namespace CenterAreaLemma.Reciprocal

private theorem inner_centerEdge_ray
    (B C : Point) (v : CenterPair) (n : Fin 3 → Point) (i : Fin 3) (t : ℝ) :
    inner ℝ
        (centerEdge (B + t • v.ofLp.1) (C + t • v.ofLp.2) i) (n i) =
      inner ℝ (centerEdge B C i) (n i) +
        t * inner ℝ (contactGenerator n i) v := by
  rw [inner_contactGenerator]
  fin_cases i <;>
    simp [centerEdge, inner_add_left, inner_sub_left, real_inner_smul_left] <;>
    ring

private theorem signedDoubleArea_ray
    (B C vB vC : Point) (t : ℝ) :
    signedDoubleArea origin (B + t • vB) (C + t • vC) =
      signedDoubleArea origin B C +
        t * inner ℝ (areaGradient 1 B C) (centerPair vB vC) +
          t ^ 2 * planarDet vB vC := by
  rw [inner_areaGradient]
  simp [signedDoubleArea, origin, planarDet, xCoord, heightAboveXAxis, centerPair]
  ring

/-- A fixed-branch area minimizer satisfies first-order minimality on its active constraints. -/
theorem FixedBranchMinimum.activeFirstOrder
    {n₁ n₂ n₃ : Point} {H₁ H₂ H₃ D₀ : ℝ}
    (m : FixedBranchMinimum n₁ n₂ n₃ H₁ H₂ H₃ D₀) :
    ActiveFirstOrder 1 m.B m.C
      (fun | 0 => n₁ | 1 => n₂ | 2 => n₃)
      (fun | 0 => H₁ | 1 => H₂ | 2 => H₃) := by
  let n : Fin 3 → Point := fun | 0 => n₁ | 1 => n₂ | 2 => n₃
  let H : Fin 3 → ℝ := fun | 0 => H₁ | 1 => H₂ | 2 => H₃
  change ActiveFirstOrder 1 m.B m.C n H
  intro v hdirection
  let B' : ℝ → Point := fun t => m.B + t • v.ofLp.1
  let C' : ℝ → Point := fun t => m.C + t • v.ofLp.2
  have hbase : ∀ i, H i ≤ inner ℝ (centerEdge m.B m.C i) (n i) := by
    rcases m.constraints with ⟨h₁, h₂, h₃⟩
    intro i
    fin_cases i
    · simpa [H, n, centerEdge] using h₁
    · simpa [H, n, centerEdge] using h₂
    · simpa [H, n, centerEdge] using h₃
  have hconstraint_event (i : Fin 3) :
      ∀ᶠ t in 𝓝 0,
        0 < t → H i ≤ inner ℝ (centerEdge (B' t) (C' t) i) (n i) := by
    by_cases hactive : inner ℝ (centerEdge m.B m.C i) (n i) = H i
    · apply Filter.Eventually.of_forall
      intro t ht
      rw [show B' t = m.B + t • v.ofLp.1 by rfl,
        show C' t = m.C + t • v.ofLp.2 by rfl,
        inner_centerEdge_ray, hactive]
      have hmul := mul_nonneg ht.le (hdirection i hactive)
      linarith
    · have hstrict : H i < inner ℝ (centerEdge m.B m.C i) (n i) :=
        lt_of_le_of_ne (hbase i) (Ne.symm hactive)
      have hcontinuous : ContinuousAt
          (fun t : ℝ => inner ℝ (centerEdge (B' t) (C' t) i) (n i)) 0 := by
        have heq :
            (fun t : ℝ => inner ℝ (centerEdge (B' t) (C' t) i) (n i)) =
              fun t => inner ℝ (centerEdge m.B m.C i) (n i) +
                t * inner ℝ (contactGenerator n i) v := by
          funext t
          simpa [B', C'] using inner_centerEdge_ray m.B m.C v n i t
        rw [heq]
        fun_prop
      have hevent : ∀ᶠ t in 𝓝 0,
          H i < inner ℝ (centerEdge (B' t) (C' t) i) (n i) := by
        apply continuous_const.continuousAt.eventually_lt hcontinuous
        simpa [B', C'] using hstrict
      exact hevent.mono fun _ ht _ => ht.le
  have hconstraints : ∀ᶠ t in 𝓝 0,
      0 < t → FixedBranchConstraints n₁ n₂ n₃ H₁ H₂ H₃ (B' t) (C' t) := by
    filter_upwards [hconstraint_event 0, hconstraint_event 1, hconstraint_event 2]
      with t ht₀ ht₁ ht₂
    intro ht
    exact ⟨by simpa [H, n, centerEdge] using ht₀ ht,
      by simpa [H, n, centerEdge] using ht₁ ht,
      by simpa [H, n, centerEdge] using ht₂ ht⟩
  have hacute₁ : ∀ᶠ t in 𝓝 0,
      dist (B' t) (C' t) ^ 2 <
        dist origin (B' t) ^ 2 + dist origin (C' t) ^ 2 := by
    apply (show ContinuousAt (fun t : ℝ => dist (B' t) (C' t) ^ 2) 0 by
      dsimp [B', C']; fun_prop).eventually_lt
        (show ContinuousAt
          (fun t : ℝ => dist origin (B' t) ^ 2 + dist origin (C' t) ^ 2) 0 by
            dsimp [B', C']; fun_prop)
    simpa [B', C'] using m.acute.1
  have hacute₂ : ∀ᶠ t in 𝓝 0,
      dist origin (C' t) ^ 2 <
        dist origin (B' t) ^ 2 + dist (B' t) (C' t) ^ 2 := by
    apply (show ContinuousAt (fun t : ℝ => dist origin (C' t) ^ 2) 0 by
      dsimp [C']; fun_prop).eventually_lt
        (show ContinuousAt
          (fun t : ℝ => dist origin (B' t) ^ 2 + dist (B' t) (C' t) ^ 2) 0 by
            dsimp [B', C']; fun_prop)
    simpa [B', C'] using m.acute.2.1
  have hacute₃ : ∀ᶠ t in 𝓝 0,
      dist origin (B' t) ^ 2 <
        dist origin (C' t) ^ 2 + dist (B' t) (C' t) ^ 2 := by
    apply (show ContinuousAt (fun t : ℝ => dist origin (B' t) ^ 2) 0 by
      dsimp [B']; fun_prop).eventually_lt
        (show ContinuousAt
          (fun t : ℝ => dist origin (C' t) ^ 2 + dist (B' t) (C' t) ^ 2) 0 by
            dsimp [B', C']; fun_prop)
    simpa [B', C'] using m.acute.2.2
  have hacute : ∀ᶠ t in 𝓝 0, StrictlyAcuteTriangle origin (B' t) (C' t) := by
    filter_upwards [hacute₁, hacute₂, hacute₃] with t ht₁ ht₂ ht₃
    exact ⟨ht₁, ht₂, ht₃⟩
  have harea_continuous : ContinuousAt
      (fun t : ℝ => signedDoubleArea origin (B' t) (C' t)) 0 := by
    dsimp [B', C']
    simp only [signedDoubleArea, origin]
    fun_prop
  have harea_pos : ∀ᶠ t in 𝓝 0,
      0 < signedDoubleArea origin (B' t) (C' t) := by
    apply continuous_const.continuousAt.eventually_lt harea_continuous
    simpa [B', C'] using m.area_pos
  have harea_lt_one : ∀ᶠ t in 𝓝 0,
      signedDoubleArea origin (B' t) (C' t) < 1 := by
    apply harea_continuous.eventually_lt continuous_const.continuousAt
    simpa [B', C'] using m.area_lt_one
  by_contra hnot
  have hderivative_neg : inner ℝ (areaGradient 1 m.B m.C) v < 0 :=
    lt_of_not_ge hnot
  let d : ℝ := inner ℝ (areaGradient 1 m.B m.C) v
  let q : ℝ := planarDet v.ofLp.1 v.ofLp.2
  have hfactor : ∀ᶠ t in 𝓝 0, d + t * q < 0 := by
    apply (show ContinuousAt (fun t : ℝ => d + t * q) 0 by fun_prop).eventually_lt
      continuous_const.continuousAt
    simpa [d] using hderivative_neg
  have hall : ∀ᶠ t in 𝓝 0,
      (0 < t →
        FixedBranchConstraints n₁ n₂ n₃ H₁ H₂ H₃ (B' t) (C' t)) ∧
      StrictlyAcuteTriangle origin (B' t) (C' t) ∧
      0 < signedDoubleArea origin (B' t) (C' t) ∧
      signedDoubleArea origin (B' t) (C' t) < 1 ∧
      d + t * q < 0 := by
    filter_upwards [hconstraints, hacute, harea_pos, harea_lt_one, hfactor]
      with t htconstraints htacute htarea_pos htarea_lt htfactor
    exact ⟨htconstraints, htacute, htarea_pos, htarea_lt, htfactor⟩
  obtain ⟨t, ht, htconstraints, htacute, htarea_pos, htarea_lt, htfactor⟩ :=
    hall.exists_gt
  have hnonobtuse : NonObtuseTriangle origin (B' t) (C' t) :=
    ⟨htacute.1.le, htacute.2.1.le, htacute.2.2.le⟩
  have harea_expansion :
      signedDoubleArea origin (B' t) (C' t) =
        signedDoubleArea origin m.B m.C + t * d + t ^ 2 * q := by
    dsimp [B', C', d, q]
    simpa [centerPair] using
      signedDoubleArea_ray m.B m.C v.ofLp.1 v.ofLp.2 t
  have harea_decrease :
      signedDoubleArea origin (B' t) (C' t) <
        signedDoubleArea origin m.B m.C := by
    rw [harea_expansion]
    have hproduct : t * (d + t * q) < 0 := mul_neg_of_pos_of_neg ht htfactor
    nlinarith
  have hminimal := m.minimal (B' t) (C' t)
    ⟨htconstraints ht, hnonobtuse, htarea_pos, htarea_lt⟩
  linarith

/-- The first-variation argument and complete-contact lemma force all three branches tight. -/
theorem FixedBranchMinimum.completeContact
    {n₁ n₂ n₃ : Point} {H₁ H₂ H₃ D₀ : ℝ}
    (m : FixedBranchMinimum n₁ n₂ n₃ H₁ H₂ H₃ D₀)
    (hn₁ : ‖n₁‖ = (1 : ℝ))
    (hn₂ : ‖n₂‖ = (1 : ℝ))
    (hn₃ : ‖n₃‖ = (1 : ℝ))
    (hH₁ : 1 ≤ H₁) (hH₂ : 1 ≤ H₂) (hH₃ : 1 ≤ H₃) :
    inner ℝ m.B n₁ = H₁ ∧
      inner ℝ (m.C - m.B) n₂ = H₂ ∧
        inner ℝ (-m.C) n₃ = H₃ := by
  let n : Fin 3 → Point := fun | 0 => n₁ | 1 => n₂ | 2 => n₃
  let H : Fin 3 → ℝ := fun | 0 => H₁ | 1 => H₂ | 2 => H₃
  let D : ℝ := signedDoubleArea origin m.B m.C
  have hD_def : D = 1 * planarDet m.B m.C := by
    dsimp [D, signedDoubleArea, origin, planarDet, xCoord, heightAboveXAxis]
    ring
  have hn : ∀ i, ‖n i‖ = (1 : ℝ) := by
    intro i
    fin_cases i
    · exact hn₁
    · exact hn₂
    · exact hn₃
  have hH : ∀ i, 1 ≤ H i := by
    intro i
    fin_cases i
    · exact hH₁
    · exact hH₂
    · exact hH₃
  have hside : ∀ i, 1 ≤ ‖centerEdge m.B m.C i‖ := by
    rcases m.side_ge_one with ⟨hB, hBC, hC⟩
    intro i
    fin_cases i
    · simpa [centerEdge, origin, dist_eq_norm] using hB
    · simpa [centerEdge, dist_eq_norm, norm_sub_rev] using hBC
    · simpa [centerEdge, origin, dist_eq_norm] using hC
  have hcontact := complete_contact_of_activeFirstOrder
    1 D m.B m.C n H (by norm_num) hD_def m.area_pos m.area_lt_one
      hn hH hside m.activeFirstOrder
  exact ⟨by simpa [n, H, centerEdge] using hcontact 0,
    by simpa [n, H, centerEdge] using hcontact 1,
    by simpa [n, H, centerEdge] using hcontact 2⟩

end CenterAreaLemma.Reciprocal
