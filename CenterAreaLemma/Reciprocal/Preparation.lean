import CenterAreaLemma.Reciprocal.Extremal
import CenterAreaLemma.Reciprocal.Normalization

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma.Reciprocal

/-- Frames, oriented separating branches, and the subcritical minimum obtained
from one positively oriented counterexample. -/
structure PreparedMinimum where
  F0 : Frame
  F1 : Frame
  F2 : Frame
  b0 : OwnedBranch F0 F1
  b1 : OwnedBranch F1 F2
  b2 : OwnedBranch F2 F0
  D0 : ℝ
  minimum : FixedBranchMinimum
    b0.normal b1.normal b2.normal
    (frameThreshold F0 F1 b0.normal)
    (frameThreshold F1 F2 b1.normal)
    (frameThreshold F2 F0 b2.normal)
    D0

/-- Select one separating-axis branch for each pair, freeze those branches,
translate the first center to the origin, and perform compact minimization. -/
theorem exists_preparedMinimum
    (S0 S1 S2 : UnitSquare)
    (hdisj : PairwiseInteriorDisjoint S0 S1 S2)
    (hnonobtuse : NonObtuseTriangle S0.center S1.center S2.center)
    (harea_pos : 0 < signedDoubleArea S0.center S1.center S2.center)
    (harea_lt : signedDoubleArea S0.center S1.center S2.center < 1) :
    Nonempty PreparedMinimum := by
  obtain ⟨F0, hF0⟩ := UnitSquare.exists_frame S0
  obtain ⟨F1, hF1⟩ := UnitSquare.exists_frame S1
  obtain ⟨F2, hF2⟩ := UnitSquare.exists_frame S2
  obtain ⟨b0, hb0⟩ := exists_ownedBranch_of_disjoint
    S0 S1 F0 F1 hF0 hF1 hdisj.1
  obtain ⟨b1, hb1⟩ := exists_ownedBranch_of_disjoint
    S1 S2 F1 F2 hF1 hF2 hdisj.2.2
  obtain ⟨b2, hb2⟩ := exists_ownedBranch_of_disjoint
    S2 S0 F2 F0 hF2 hF0 hdisj.2.1.symm
  let B0 : Point := S1.center - S0.center
  let C0 : Point := S2.center - S0.center
  have hconstraints : FixedBranchConstraints
      b0.normal b1.normal b2.normal
      (frameThreshold F0 F1 b0.normal)
      (frameThreshold F1 F2 b1.normal)
      (frameThreshold F2 F0 b2.normal) B0 C0 := by
    refine ⟨?_, ?_, ?_⟩
    · simpa [OwnedBranch.Holds, B0] using hb0
    · have hdiff : C0 - B0 = S2.center - S1.center := by
        dsimp [B0, C0]
        module
      simpa [OwnedBranch.Holds, hdiff] using hb1
    · have hneg : -C0 = S0.center - S2.center := by
        dsimp [C0]
        module
      simpa [OwnedBranch.Holds, hneg] using hb2
  have hnonobtuse0 : NonObtuseTriangle origin B0 C0 := by
    exact (nonObtuseTriangle_translate_first
      S0.center S1.center S2.center).mp hnonobtuse
  have harea_eq :
      signedDoubleArea origin B0 C0 =
        signedDoubleArea S0.center S1.center S2.center := by
    rw [signedDoubleArea_eq_planarDet_sub,
      signedDoubleArea_eq_planarDet_sub]
    simp [origin, B0, C0]
  have hminimum := exists_fixedBranchMinimum
    b0.normal b1.normal b2.normal
    (frameThreshold F0 F1 b0.normal)
    (frameThreshold F1 F2 b1.normal)
    (frameThreshold F2 F0 b2.normal)
    B0 C0 b0.normal_norm b1.normal_norm b2.normal_norm
    b0.threshold_ge_one b1.threshold_ge_one b2.threshold_ge_one
    hconstraints hnonobtuse0
    (by rw [harea_eq]; exact harea_pos)
    (by rw [harea_eq]; exact harea_lt)
  exact hminimum.map fun minimum ↦
    { F0 := F0
      F1 := F1
      F2 := F2
      b0 := b0
      b1 := b1
      b2 := b2
      D0 := signedDoubleArea origin B0 C0
      minimum := minimum }

end CenterAreaLemma.Reciprocal
