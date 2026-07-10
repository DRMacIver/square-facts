import CenterAreaLemma.Reciprocal.TransitiveGeometry

noncomputable section

open Module
open scoped EuclideanGeometry

namespace CenterAreaLemma.Reciprocal

/--
Assembly of the canonical transitive owner case. The first and third normals
are axes of the source frame, while the middle normal is an axis of the middle
frame; the sink frame supplies no selected normal in this owner pattern.
-/
theorem weighted_sum_ge_two_of_transitive_owner_system
    {source middle sink : Frame} {n0 n1 n2 : Point}
    {sigma l0 l1 l2 A B C : ℝ}
    (hn0 : source.IsAxis n0)
    (hn1 : middle.IsAxis n1)
    (hn2 : source.IsAxis n2)
    (hsigma : sigma ^ 2 = 1)
    (hs0 : 0 < sigma * planarDet n0 n1)
    (hs1 : 0 < sigma * planarDet n1 n2)
    (hs2 : 0 < sigma * planarDet n2 n0)
    (hl0 : 0 ≤ l0)
    (hl1 : 0 ≤ l1)
    (hl2 : 0 ≤ l2)
    (hsystem : SineSystem l0 l1 l2 A B C
      (sigma * planarDet n0 n1)
      (sigma * planarDet n1 n2)
      (sigma * planarDet n2 n0))
    (hA : A = frameThreshold source middle n0)
    (hB : B = frameThreshold middle sink n1)
    (hC : C = frameThreshold sink source n2) :
    2 ≤ A * l0 + B * l1 + C * l2 := by
  obtain ⟨hs2_one, _horth, hcircle, hc_pos, hs_pos⟩ :=
    transitive_source_geometry hn0 hn2 hn1.norm_eq_one
      hsigma hs0 hs1 hs2
  obtain ⟨r, hr_pos, hr_lt, hc, hs⟩ :=
    exists_halfAngle_parameter hc_pos hs_pos hcircle
  have hA_def :
      A = (1 + sigma * planarDet n0 n1 +
        sigma * planarDet n1 n2) / 2 := by
    calc
      A = frameThreshold source middle n0 := hA
      _ = (1 + sigma * planarDet n0 n1 +
          sigma * planarDet n1 n2) / 2 :=
        transitive_source_middle_threshold hn0 hn1 hn2
          hsigma hs0 hs1 hs2
  rcases hsystem with ⟨hA_raw, hB_raw, hC_raw⟩
  have hA_system :
      A = (sigma * planarDet n0 n1) * l1 + l2 := by
    rw [hA_raw, hs2_one]
    ring
  have hB_system :
      B = (sigma * planarDet n0 n1) * l0 +
        (sigma * planarDet n1 n2) * l2 := by
    rw [hB_raw]
    ring
  have hC_system :
      C = l0 + (sigma * planarDet n1 n2) * l1 := by
    rw [hC_raw, hs2_one]
    ring
  have hB_one : 1 ≤ B := by
    rw [hB]
    exact one_le_frameThreshold middle sink n1 hn1.norm_eq_one
  have hC_one : 1 ≤ C := by
    rw [hC]
    exact one_le_frameThreshold sink source n2 hn2.norm_eq_one
  have hframe : A + 1 ≤ B + C := by
    have hframe' := frameThreshold_add_one_le_via
      hn0 hn1 sink.isAxis_e
    have hswap := frameThreshold_eq_swap_axes sink.isAxis_e hn2
    rw [← hA, ← hB, hswap, ← hC] at hframe'
    exact hframe'
  exact (transitive_system_bounds
    r (sigma * planarDet n0 n1) (sigma * planarDet n1 n2)
      A B C l0 l1 l2 hr_pos hr_lt hc hs hA_def
      hA_system hB_system hC_system ⟨hl0, hl1, hl2⟩
      hB_one hC_one hframe).2

end CenterAreaLemma.Reciprocal
