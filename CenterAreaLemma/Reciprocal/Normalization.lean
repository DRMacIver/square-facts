import CenterAreaLemma.Reciprocal.ForceGeometry

noncomputable section

open Module
open scoped EuclideanGeometry

namespace CenterAreaLemma.Reciprocal

/-- Translating the first vertex to the origin turns signed doubled area into
the planar determinant of the two translated centers. -/
theorem signedDoubleArea_eq_planarDet_sub (A B C : Point) :
    signedDoubleArea A B C = planarDet (B - A) (C - A) := by
  simp [signedDoubleArea, planarDet, xCoord, heightAboveXAxis]

/-- Nonobtuseness is invariant under translating the first vertex to the
origin. -/
theorem nonObtuseTriangle_translate_first (A B C : Point) :
    NonObtuseTriangle A B C ↔
      NonObtuseTriangle origin (B - A) (C - A) := by
  simp only [NonObtuseTriangle]
  simp [origin, dist_eq_norm]

/-- Swapping the last two vertices reverses signed doubled area. -/
theorem signedDoubleArea_swap_last (A B C : Point) :
    signedDoubleArea A C B = -signedDoubleArea A B C := by
  rw [signedDoubleArea_eq_planarDet_sub, signedDoubleArea_eq_planarDet_sub,
    planarDet_swap]

end CenterAreaLemma.Reciprocal
