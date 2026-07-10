import CenterAreaLemma.Reciprocal.OrientedProof
import CenterAreaLemma.Reciprocal.SignReduction

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma.Reciprocal

/-- Center-area lemma at the packaged square centers, proved by the
reciprocal-force argument. -/
theorem center_area_lemma_reciprocal_centers
    (S_A S_B S_C : UnitSquare)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle S_A.center S_B.center S_C.center) :
    triangleArea S_A.center S_B.center S_C.center ≥ (1 / 2 : ℝ) := by
  apply triangleArea_ge_half_of_positive_subcritical_impossible
    no_positive_subcritical_configuration S_A S_B S_C hdisj hnonobtuse

/-- Center-area lemma, with explicit names for the three centers. This theorem
has the same public statement as `CenterAreaLemma.center_area_lemma`, but its
proof does not import or invoke that existing theorem. -/
theorem center_area_lemma_reciprocal
    (S_A S_B S_C : UnitSquare)
    (A B C : Point)
    (hA : S_A.center = A)
    (hB : S_B.center = B)
    (hC : S_C.center = C)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle A B C) :
    triangleArea A B C ≥ (1 / 2 : ℝ) := by
  have hnonobtuse' :
      NonObtuseTriangle S_A.center S_B.center S_C.center := by
    simpa [hA, hB, hC] using hnonobtuse
  have hmain := center_area_lemma_reciprocal_centers
    S_A S_B S_C hdisj hnonobtuse'
  simpa [hA, hB, hC] using hmain

end CenterAreaLemma.Reciprocal
