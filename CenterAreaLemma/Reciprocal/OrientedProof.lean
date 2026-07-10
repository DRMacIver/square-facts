import CenterAreaLemma.Reciprocal.FirstVariation
import CenterAreaLemma.Reciprocal.OwnerConclusion
import CenterAreaLemma.Reciprocal.Preparation

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma.Reciprocal

/-- There is no positively oriented, nonobtuse fixed-square configuration with
signed doubled center area below one. This is the assembled reciprocal-force
contradiction. -/
theorem no_positive_subcritical_configuration
    (S0 S1 S2 : UnitSquare)
    (hdisj : PairwiseInteriorDisjoint S0 S1 S2)
    (hnonobtuse : NonObtuseTriangle S0.center S1.center S2.center)
    (harea_pos : 0 < signedDoubleArea S0.center S1.center S2.center)
    (harea_lt : signedDoubleArea S0.center S1.center S2.center < 1) :
    False := by
  obtain ⟨p⟩ := exists_preparedMinimum
    S0 S1 S2 hdisj hnonobtuse harea_pos harea_lt
  let n : Fin 3 → Point := fun
    | 0 => p.b0.normal
    | 1 => p.b1.normal
    | 2 => p.b2.normal
  let H : Fin 3 → ℝ := fun
    | 0 => frameThreshold p.F0 p.F1 p.b0.normal
    | 1 => frameThreshold p.F1 p.F2 p.b1.normal
    | 2 => frameThreshold p.F2 p.F0 p.b2.normal
  let m := p.minimum
  have hn : ∀ i, ‖n i‖ = (1 : ℝ) := by
    intro i
    fin_cases i
    · exact p.b0.normal_norm
    · exact p.b1.normal_norm
    · exact p.b2.normal_norm
  have hH : ∀ i, 1 ≤ H i := by
    intro i
    fin_cases i
    · exact p.b0.threshold_ge_one
    · exact p.b1.threshold_ge_one
    · exact p.b2.threshold_ge_one
  have hcontact_raw := m.completeContact
    p.b0.normal_norm p.b1.normal_norm p.b2.normal_norm
    p.b0.threshold_ge_one p.b1.threshold_ge_one p.b2.threshold_ge_one
  have hcontact : ∀ i, inner ℝ (centerEdge m.B m.C i) (n i) = H i := by
    intro i
    fin_cases i
    · simpa [n, H, centerEdge] using hcontact_raw.1
    · simpa [n, H, centerEdge] using hcontact_raw.2.1
    · simpa [n, H, centerEdge] using hcontact_raw.2.2
  have hactive : ActiveFirstOrder 1 m.B m.C n H := by
    simpa [n, H] using m.activeFirstOrder
  have hfirst : ∀ v : CenterPair,
      (∀ i, 0 ≤ inner ℝ (contactGenerator n i) v) →
        0 ≤ inner ℝ (areaGradient 1 m.B m.C) v := by
    intro v hv
    apply hactive v
    intro i _hi
    exact hv i
  have hHpos : ∀ i, 0 < H i := fun i => lt_of_lt_of_le (by norm_num) (hH i)
  obtain ⟨lambda, hlambda, hbalance0, hbalance1, hbalance2⟩ :=
    exists_reciprocal_forces_of_firstOrder
      1 m.B m.C n H (by norm_num) hHpos hcontact hfirst
  obtain ⟨hsystem, heuler⟩ :=
    force_balance_scalar_system_and_euler
      1 (lambda 0) (lambda 1) (lambda 2)
      (H 0) (H 1) (H 2)
      m.B (m.C - m.B) (-m.C) (n 0) (n 1) (n 2)
      (by norm_num) hbalance0 hbalance1 hbalance2
      (hcontact 0) (hcontact 1) (hcontact 2)
  have harea_edge :
      signedDoubleArea origin m.B m.C = planarDet m.B (m.C - m.B) := by
    calc
      signedDoubleArea origin m.B m.C =
          planarDet (m.B - origin) (m.C - origin) :=
        signedDoubleArea_eq_planarDet_sub origin m.B m.C
      _ = planarDet m.B m.C := by simp [origin]
      _ = planarDet m.B (m.C - m.B) := by
        rw [planarDet_sub_right, planarDet_self, sub_zero]
  have finish_nonpositive
      (hsign :
        1 * planarDet (n 0) (n 1) ≤ 0 ∨
        1 * planarDet (n 1) (n 2) ≤ 0 ∨
        1 * planarDet (n 2) (n 0) ≤ 0) : False := by
    have hge := reciprocal_area_ge_one_of_nonpositive_sine
      1 m.B m.C n H lambda (by norm_num) hn hlambda hH hcontact
      hbalance0 hbalance1 hbalance2 hsign
    rw [← harea_edge] at hge
    linarith [m.area_lt_one]
  by_cases hs0 : 0 < planarDet (n 0) (n 1)
  · by_cases hs1 : 0 < planarDet (n 1) (n 2)
    · by_cases hs2 : 0 < planarDet (n 2) (n 0)
      · have hsystem' : SineSystem (lambda 0) (lambda 1) (lambda 2)
            (frameThreshold p.F0 p.F1 p.b0.normal)
            (frameThreshold p.F1 p.F2 p.b1.normal)
            (frameThreshold p.F2 p.F0 p.b2.normal)
            (1 * planarDet p.b0.normal p.b1.normal)
            (1 * planarDet p.b1.normal p.b2.normal)
            (1 * planarDet p.b2.normal p.b0.normal) := by
          simpa [n, H] using hsystem
        have hweighted := weighted_sum_ge_two_of_owned_branches
          p.F0 p.F1 p.F2 p.b0 p.b1 p.b2
          (sigma := 1) (l0 := lambda 0) (l1 := lambda 1) (l2 := lambda 2)
          (by norm_num) (by simpa [n] using hs0) (by simpa [n] using hs1)
          (by simpa [n] using hs2) (hlambda 0) (hlambda 1) (hlambda 2)
          hsystem'
        have hge : 1 ≤ planarDet m.B (m.C - m.B) := by
          dsimp [H] at heuler
          nlinarith
        rw [← harea_edge] at hge
        linarith [m.area_lt_one]
      · apply finish_nonpositive
        exact Or.inr (Or.inr (by simpa using le_of_not_gt hs2))
    · apply finish_nonpositive
      exact Or.inr (Or.inl (by simpa using le_of_not_gt hs1))
  · apply finish_nonpositive
    exact Or.inl (by simpa using le_of_not_gt hs0)

end CenterAreaLemma.Reciprocal
