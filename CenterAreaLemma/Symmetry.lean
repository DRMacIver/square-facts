import CenterAreaLemma.Core

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

/-- Rotation by `90` degrees about the origin in coordinates. -/
def rotate90 (P : Point) : Point :=
  point (-(heightAboveXAxis P)) (xCoord P)

/-- Rotation by `180` degrees about the origin in coordinates. -/
def rotate180 (P : Point) : Point :=
  point (-(xCoord P)) (-(heightAboveXAxis P))

/-- Rotation by `270` degrees about the origin in coordinates. -/
def rotate270 (P : Point) : Point :=
  point (heightAboveXAxis P) (-(xCoord P))

/-- Coordinate formula for rotation by `90` degrees. -/
theorem xCoord_rotate90 (P : Point) :
    xCoord (rotate90 P) = -heightAboveXAxis P := by
  simp [rotate90, point, xCoord, heightAboveXAxis]

/-- Coordinate formula for rotation by `90` degrees. -/
theorem heightAboveXAxis_rotate90 (P : Point) :
    heightAboveXAxis (rotate90 P) = xCoord P := by
  simp [rotate90, point, xCoord, heightAboveXAxis]

/-- Coordinate formula for rotation by `180` degrees. -/
theorem xCoord_rotate180 (P : Point) :
    xCoord (rotate180 P) = -xCoord P := by
  simp [rotate180, point, xCoord, heightAboveXAxis]

/-- Coordinate formula for rotation by `180` degrees. -/
theorem heightAboveXAxis_rotate180 (P : Point) :
    heightAboveXAxis (rotate180 P) = -heightAboveXAxis P := by
  simp [rotate180, point, xCoord, heightAboveXAxis]

/-- Coordinate formula for rotation by `270` degrees. -/
theorem xCoord_rotate270 (P : Point) :
    xCoord (rotate270 P) = heightAboveXAxis P := by
  simp [rotate270, point, xCoord, heightAboveXAxis]

/-- Coordinate formula for rotation by `270` degrees. -/
theorem heightAboveXAxis_rotate270 (P : Point) :
    heightAboveXAxis (rotate270 P) = -xCoord P := by
  simp [rotate270, point, xCoord, heightAboveXAxis]

/-- Rotating both moving vertices by `90` degrees preserves signed double
area around the origin. -/
theorem signedDoubleArea_origin_rotate90 (B C : Point) :
    signedDoubleArea origin (rotate90 B) (rotate90 C) =
      signedDoubleArea origin B C := by
  simp [signedDoubleArea, origin, rotate90, point, xCoord, heightAboveXAxis]
  ring

/-- Rotating both moving vertices by `180` degrees preserves signed double
area around the origin. -/
theorem signedDoubleArea_origin_rotate180 (B C : Point) :
    signedDoubleArea origin (rotate180 B) (rotate180 C) =
      signedDoubleArea origin B C := by
  simp [signedDoubleArea, origin, rotate180, point, xCoord, heightAboveXAxis]

/-- Rotating both moving vertices by `270` degrees preserves signed double
area around the origin. -/
theorem signedDoubleArea_origin_rotate270 (B C : Point) :
    signedDoubleArea origin (rotate270 B) (rotate270 C) =
      signedDoubleArea origin B C := by
  simp [signedDoubleArea, origin, rotate270, point, xCoord, heightAboveXAxis]
  ring

/-- Rotating both moving vertices by `90` degrees preserves triangle area
around the origin. -/
theorem triangleArea_origin_rotate90 (B C : Point) :
    triangleArea origin (rotate90 B) (rotate90 C) =
      triangleArea origin B C := by
  simp [triangleArea, signedDoubleArea_origin_rotate90]

/-- Rotating both moving vertices by `180` degrees preserves triangle area
around the origin. -/
theorem triangleArea_origin_rotate180 (B C : Point) :
    triangleArea origin (rotate180 B) (rotate180 C) =
      triangleArea origin B C := by
  simp [triangleArea, signedDoubleArea_origin_rotate180]

/-- Rotating both moving vertices by `270` degrees preserves triangle area
around the origin. -/
theorem triangleArea_origin_rotate270 (B C : Point) :
    triangleArea origin (rotate270 B) (rotate270 C) =
      triangleArea origin B C := by
  simp [triangleArea, signedDoubleArea_origin_rotate270]

/-- Rotation by `90` sends the origin to itself. -/
theorem rotate90_origin :
    rotate90 origin = origin := by
  ext i
  fin_cases i <;> simp [rotate90, origin, point, xCoord, heightAboveXAxis]

/-- Rotation by `180` sends the origin to itself. -/
theorem rotate180_origin :
    rotate180 origin = origin := by
  ext i
  fin_cases i <;> simp [rotate180, origin, point, xCoord, heightAboveXAxis]

/-- Rotation by `270` sends the origin to itself. -/
theorem rotate270_origin :
    rotate270 origin = origin := by
  ext i
  fin_cases i <;> simp [rotate270, origin, point, xCoord, heightAboveXAxis]

theorem rotate270_rotate90 (P : Point) :
    rotate270 (rotate90 P) = P := by
  ext i
  fin_cases i <;> simp [rotate270, rotate90, point, xCoord, heightAboveXAxis]

theorem rotate90_rotate270 (P : Point) :
    rotate90 (rotate270 P) = P := by
  ext i
  fin_cases i <;> simp [rotate90, rotate270, point, xCoord, heightAboveXAxis]

theorem rotate90_rotate90 (P : Point) :
    rotate90 (rotate90 P) = rotate180 P := by
  ext i
  fin_cases i <;> simp [rotate90, rotate180, point, xCoord, heightAboveXAxis]

theorem rotate90_rotate180 (P : Point) :
    rotate90 (rotate180 P) = rotate270 P := by
  ext i
  fin_cases i <;> simp [rotate90, rotate180, rotate270, point, xCoord,
    heightAboveXAxis]

theorem rotate180_rotate90 (P : Point) :
    rotate180 (rotate90 P) = rotate270 P := by
  ext i
  fin_cases i <;> simp [rotate90, rotate180, rotate270, point, xCoord,
    heightAboveXAxis]

theorem rotate180_rotate180 (P : Point) :
    rotate180 (rotate180 P) = P := by
  ext i
  fin_cases i <;> simp [rotate180, point, xCoord, heightAboveXAxis]

theorem rotate180_rotate270 (P : Point) :
    rotate180 (rotate270 P) = rotate90 P := by
  ext i
  fin_cases i <;> simp [rotate90, rotate180, rotate270, point, xCoord,
    heightAboveXAxis]

theorem rotate270_rotate180 (P : Point) :
    rotate270 (rotate180 P) = rotate90 P := by
  ext i
  fin_cases i <;> simp [rotate90, rotate180, rotate270, point, xCoord,
    heightAboveXAxis]

theorem rotate270_rotate270 (P : Point) :
    rotate270 (rotate270 P) = rotate180 P := by
  ext i
  fin_cases i <;> simp [rotate270, rotate180, point, xCoord, heightAboveXAxis]

/-- Rotation by `90` as a linear isometry equivalence. -/
def rotate90Linear : Point ≃ₗᵢ[ℝ] Point where
  toFun := rotate90
  invFun := rotate270
  left_inv := rotate270_rotate90
  right_inv := rotate90_rotate270
  map_add' := by
    intro P Q
    ext i
    fin_cases i <;> simp [rotate90, point, xCoord, heightAboveXAxis]
    all_goals ring
  map_smul' := by
    intro a P
    ext i
    fin_cases i <;> simp [rotate90, point, xCoord, heightAboveXAxis]
  norm_map' := by
    intro P
    change ‖rotate90 P‖ = ‖P‖
    have hsq : ‖rotate90 P‖ ^ 2 = ‖P‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      simp [rotate90, point, Fin.sum_univ_two, xCoord, heightAboveXAxis]
      ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact h
    · have hp0 : ‖P‖ = 0 := by
        have h1 : 0 ≤ ‖rotate90 P‖ := norm_nonneg _
        have h2 : 0 ≤ ‖P‖ := norm_nonneg _
        nlinarith
      have hr0 : ‖rotate90 P‖ = 0 := by nlinarith
      rw [hr0, hp0]

/-- Rotation by `180` as a linear isometry equivalence. -/
def rotate180Linear : Point ≃ₗᵢ[ℝ] Point where
  toFun := rotate180
  invFun := rotate180
  left_inv := rotate180_rotate180
  right_inv := rotate180_rotate180
  map_add' := by
    intro P Q
    ext i
    fin_cases i <;> simp [rotate180, point, xCoord, heightAboveXAxis]
    all_goals ring
  map_smul' := by
    intro a P
    ext i
    fin_cases i <;> simp [rotate180, point, xCoord, heightAboveXAxis]
  norm_map' := by
    intro P
    change ‖rotate180 P‖ = ‖P‖
    have hsq : ‖rotate180 P‖ ^ 2 = ‖P‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      simp [rotate180, point, Fin.sum_univ_two, xCoord, heightAboveXAxis]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact h
    · have hp0 : ‖P‖ = 0 := by
        have h1 : 0 ≤ ‖rotate180 P‖ := norm_nonneg _
        have h2 : 0 ≤ ‖P‖ := norm_nonneg _
        nlinarith
      have hr0 : ‖rotate180 P‖ = 0 := by nlinarith
      rw [hr0, hp0]

/-- Rotation by `270` as a linear isometry equivalence. -/
def rotate270Linear : Point ≃ₗᵢ[ℝ] Point where
  toFun := rotate270
  invFun := rotate90
  left_inv := rotate90_rotate270
  right_inv := rotate270_rotate90
  map_add' := by
    intro P Q
    ext i
    fin_cases i <;> simp [rotate270, point, xCoord, heightAboveXAxis]
    all_goals ring
  map_smul' := by
    intro a P
    ext i
    fin_cases i <;> simp [rotate270, point, xCoord, heightAboveXAxis]
  norm_map' := by
    intro P
    change ‖rotate270 P‖ = ‖P‖
    have hsq : ‖rotate270 P‖ ^ 2 = ‖P‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      simp [rotate270, point, Fin.sum_univ_two, xCoord, heightAboveXAxis]
      ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact h
    · have hp0 : ‖P‖ = 0 := by
        have h1 : 0 ≤ ‖rotate270 P‖ := norm_nonneg _
        have h2 : 0 ≤ ‖P‖ := norm_nonneg _
        nlinarith
      have hr0 : ‖rotate270 P‖ = 0 := by nlinarith
      rw [hr0, hp0]

theorem rotate90_axisAlignedUnitSquareAtOrigin :
    rotate90 '' axisAlignedUnitSquareAtOrigin = axisAlignedUnitSquareAtOrigin := by
  ext P
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    rcases hQ with ⟨hx, hy⟩
    exact ⟨by simpa [xCoord_rotate90] using hy,
      by simpa [heightAboveXAxis_rotate90] using hx⟩
  · intro hP
    refine ⟨rotate270 P, ?_, ?_⟩
    · rcases hP with ⟨hx, hy⟩
      exact ⟨by simpa [xCoord_rotate270] using hy,
        by simpa [heightAboveXAxis_rotate270] using hx⟩
    · exact rotate90_rotate270 P

theorem rotate180_axisAlignedUnitSquareAtOrigin :
    rotate180 '' axisAlignedUnitSquareAtOrigin = axisAlignedUnitSquareAtOrigin := by
  ext P
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    rcases hQ with ⟨hx, hy⟩
    exact ⟨by simpa [xCoord_rotate180] using hx,
      by simpa [heightAboveXAxis_rotate180] using hy⟩
  · intro hP
    refine ⟨rotate180 P, ?_, ?_⟩
    · rcases hP with ⟨hx, hy⟩
      exact ⟨by simpa [xCoord_rotate180] using hx,
        by simpa [heightAboveXAxis_rotate180] using hy⟩
    · exact rotate180_rotate180 P

theorem rotate270_axisAlignedUnitSquareAtOrigin :
    rotate270 '' axisAlignedUnitSquareAtOrigin = axisAlignedUnitSquareAtOrigin := by
  ext P
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    rcases hQ with ⟨hx, hy⟩
    exact ⟨by simpa [xCoord_rotate270] using hy,
      by simpa [heightAboveXAxis_rotate270] using hx⟩
  · intro hP
    refine ⟨rotate90 P, ?_, ?_⟩
    · rcases hP with ⟨hx, hy⟩
      exact ⟨by simpa [xCoord_rotate90] using hy,
        by simpa [heightAboveXAxis_rotate90] using hx⟩
    · exact rotate270_rotate90 P

/-- Swapping the last two vertices changes signed double area by a sign. -/
theorem signedDoubleArea_swap (A B C : Point) :
    signedDoubleArea A C B = -signedDoubleArea A B C := by
  simp [signedDoubleArea]
  ring

/-- Triangle area is symmetric in the last two vertices. -/
theorem triangleArea_swap (A B C : Point) :
    triangleArea A C B = triangleArea A B C := by
  rw [triangleArea, triangleArea, signedDoubleArea_swap, abs_neg]

/-- Reflection in the diagonal line `x = y`. -/
def reflectDiag (P : Point) : Point :=
  point (heightAboveXAxis P) (xCoord P)

theorem xCoord_reflectDiag (P : Point) :
    xCoord (reflectDiag P) = heightAboveXAxis P := by
  simp [reflectDiag, point, xCoord, heightAboveXAxis]

theorem heightAboveXAxis_reflectDiag (P : Point) :
    heightAboveXAxis (reflectDiag P) = xCoord P := by
  simp [reflectDiag, point, xCoord, heightAboveXAxis]

theorem reflectDiag_reflectDiag (P : Point) :
    reflectDiag (reflectDiag P) = P := by
  ext i
  fin_cases i <;> simp [reflectDiag, point, xCoord, heightAboveXAxis]

/-- Reflection in `x = y` as a linear isometry equivalence. -/
def reflectDiagLinear : Point ≃ₗᵢ[ℝ] Point where
  toFun := reflectDiag
  invFun := reflectDiag
  left_inv := reflectDiag_reflectDiag
  right_inv := reflectDiag_reflectDiag
  map_add' := by
    intro P Q
    ext i
    fin_cases i <;> simp [reflectDiag, point, xCoord, heightAboveXAxis]
  map_smul' := by
    intro a P
    ext i
    fin_cases i <;> simp [reflectDiag, point, xCoord, heightAboveXAxis]
  norm_map' := by
    intro P
    change ‖reflectDiag P‖ = ‖P‖
    have hsq : ‖reflectDiag P‖ ^ 2 = ‖P‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      simp [reflectDiag, point, Fin.sum_univ_two, xCoord, heightAboveXAxis]
      ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact h
    · have h1 : 0 ≤ ‖reflectDiag P‖ := norm_nonneg _
      have h2 : 0 ≤ ‖P‖ := norm_nonneg _
      have hp0 : ‖P‖ = 0 := by nlinarith
      have hr0 : ‖reflectDiag P‖ = 0 := by nlinarith
      rw [hr0, hp0]

theorem reflectDiag_origin :
    reflectDiag origin = origin := by
  ext i
  fin_cases i <;> simp [reflectDiag, origin, point, xCoord, heightAboveXAxis]

theorem signedDoubleArea_origin_reflectDiag (B C : Point) :
    signedDoubleArea origin (reflectDiag B) (reflectDiag C) =
      -signedDoubleArea origin B C := by
  simp [signedDoubleArea, origin, reflectDiag, point, xCoord, heightAboveXAxis]

theorem triangleArea_origin_reflectDiag (B C : Point) :
    triangleArea origin (reflectDiag B) (reflectDiag C) =
      triangleArea origin B C := by
  rw [triangleArea, triangleArea, signedDoubleArea_origin_reflectDiag, abs_neg]

theorem topSideStrip_reflectDiag_rightSideStrip
    (P : Point) (hP : TopSideStrip P) :
    RightSideStrip (reflectDiag P) := by
  rcases hP with ⟨hx0, hx1, hy1⟩
  exact ⟨by simpa [xCoord_reflectDiag] using hy1,
    by simpa [heightAboveXAxis_reflectDiag] using hx0,
    by simpa [heightAboveXAxis_reflectDiag] using hx1⟩

/-- Reflection in `x = y` sends the top ray feature to the right ray
feature. -/
theorem topSideFeature_reflectDiag_rightSideFeature
    (P : Point) (hP : TopSideFeature P) :
    RightSideFeature (reflectDiag P) := by
  rcases hP with ⟨hxabs, hy1⟩
  exact ⟨by simpa [xCoord_reflectDiag] using hy1,
    by simpa [heightAboveXAxis_reflectDiag] using hxabs⟩

/-- Reflection in `x = y` sends the wrong left half of the top ray feature to
the wrong lower half of the right ray feature. -/
theorem topSideLeftHalf_reflectDiag_rightSideLowerHalf
    (P : Point) (hP : TopSideLeftHalf P) :
    RightSideLowerHalf (reflectDiag P) := by
  rcases hP with ⟨hx_low, hx0, hy1⟩
  exact ⟨by simpa [xCoord_reflectDiag] using hy1,
    by simpa [heightAboveXAxis_reflectDiag] using hx_low,
    by simpa [heightAboveXAxis_reflectDiag] using hx0⟩

/-- Reflection in `x = y` sends the right ray feature to the top ray
feature. -/
theorem rightSideFeature_reflectDiag_topSideFeature
    (P : Point) (hP : RightSideFeature P) :
    TopSideFeature (reflectDiag P) := by
  rcases hP with ⟨hx1, hyabs⟩
  exact ⟨by simpa [xCoord_reflectDiag] using hyabs,
    by simpa [heightAboveXAxis_reflectDiag] using hx1⟩

theorem rightSideFeature_rotate90_topSideFeature
    (P : Point) (hP : RightSideFeature P) :
    TopSideFeature (rotate90 P) := by
  rcases hP with ⟨hx1, hyabs⟩
  exact ⟨by simpa [xCoord_rotate90, abs_neg] using hyabs,
    by simpa [heightAboveXAxis_rotate90] using hx1⟩

theorem topSideFeature_rotate270_rightSideFeature
    (P : Point) (hP : TopSideFeature P) :
    RightSideFeature (rotate270 P) := by
  rcases hP with ⟨hxabs, hy1⟩
  exact ⟨by simpa [xCoord_rotate270] using hy1,
    by simpa [heightAboveXAxis_rotate270, abs_neg] using hxabs⟩

theorem neCornerRegion_reflectDiag
    (P : Point) (hP : NECornerRegion P) :
    NECornerRegion (reflectDiag P) := by
  rcases hP with ⟨hx, hy, hcorner⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa [xCoord_reflectDiag] using hy
  · simpa [heightAboveXAxis_reflectDiag] using hx
  · simpa [xCoord_reflectDiag, heightAboveXAxis_reflectDiag, add_comm] using hcorner

theorem reflectDiag_axisAlignedUnitSquareAtOrigin :
    reflectDiag '' axisAlignedUnitSquareAtOrigin = axisAlignedUnitSquareAtOrigin := by
  ext P
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    rcases hQ with ⟨hx, hy⟩
    exact ⟨by simpa [xCoord_reflectDiag] using hy,
      by simpa [heightAboveXAxis_reflectDiag] using hx⟩
  · intro hP
    refine ⟨reflectDiag P, ?_, ?_⟩
    · rcases hP with ⟨hx, hy⟩
      exact ⟨by simpa [xCoord_reflectDiag] using hy,
        by simpa [heightAboveXAxis_reflectDiag] using hx⟩
    · exact reflectDiag_reflectDiag P

/-- Being in a local side--corner--side block after a symmetry of the fixed
axis-aligned square and, if necessary, interchanging the two moving centers. -/
def LocalCornerBlockUpToSymmetry (B C : Point) : Prop :=
  LocalNEBlock B C ∨ LocalNEBlock C B ∨
    LocalNEBlock (rotate90 B) (rotate90 C) ∨
    LocalNEBlock (rotate90 C) (rotate90 B) ∨
    LocalNEBlock (rotate180 B) (rotate180 C) ∨
    LocalNEBlock (rotate180 C) (rotate180 B) ∨
    LocalNEBlock (rotate270 B) (rotate270 C) ∨
    LocalNEBlock (rotate270 C) (rotate270 B)

/-- Being in a ray-feature side--corner--side block after a symmetry of the
fixed axis-aligned square and, if necessary, interchanging the two moving
centers.  This is the correct output of the relaxed center-only
classification. -/
def RayLocalCornerBlockUpToSymmetry (B C : Point) : Prop :=
  RayLocalNEBlock B C ∨ RayLocalNEBlock C B ∨
    RayLocalNEBlock (rotate90 B) (rotate90 C) ∨
    RayLocalNEBlock (rotate90 C) (rotate90 B) ∨
    RayLocalNEBlock (rotate180 B) (rotate180 C) ∨
    RayLocalNEBlock (rotate180 C) (rotate180 B) ∨
    RayLocalNEBlock (rotate270 B) (rotate270 C) ∨
    RayLocalNEBlock (rotate270 C) (rotate270 B)

/-- Constructor for the unrotated ray-local case. -/
theorem rayLocalCornerBlockUpToSymmetry_of_ne
    (B C : Point) (h : RayLocalNEBlock B C) :
    RayLocalCornerBlockUpToSymmetry B C :=
  Or.inl h

/-- Constructor for the swapped unrotated ray-local case. -/
theorem rayLocalCornerBlockUpToSymmetry_of_ne_swap
    (B C : Point) (h : RayLocalNEBlock C B) :
    RayLocalCornerBlockUpToSymmetry B C :=
  Or.inr (Or.inl h)

/-- Constructor for the `90`-degree rotated ray-local case. -/
theorem rayLocalCornerBlockUpToSymmetry_of_rotate90
    (B C : Point) (h : RayLocalNEBlock (rotate90 B) (rotate90 C)) :
    RayLocalCornerBlockUpToSymmetry B C :=
  Or.inr <| Or.inr <| Or.inl h

/-- Constructor for the swapped `90`-degree rotated ray-local case. -/
theorem rayLocalCornerBlockUpToSymmetry_of_rotate90_swap
    (B C : Point) (h : RayLocalNEBlock (rotate90 C) (rotate90 B)) :
    RayLocalCornerBlockUpToSymmetry B C :=
  Or.inr <| Or.inr <| Or.inr <| Or.inl h

/-- Constructor for the `180`-degree rotated ray-local case. -/
theorem rayLocalCornerBlockUpToSymmetry_of_rotate180
    (B C : Point) (h : RayLocalNEBlock (rotate180 B) (rotate180 C)) :
    RayLocalCornerBlockUpToSymmetry B C :=
  Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl h

/-- Constructor for the swapped `180`-degree rotated ray-local case. -/
theorem rayLocalCornerBlockUpToSymmetry_of_rotate180_swap
    (B C : Point) (h : RayLocalNEBlock (rotate180 C) (rotate180 B)) :
    RayLocalCornerBlockUpToSymmetry B C :=
  Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl h

/-- Constructor for the `270`-degree rotated ray-local case. -/
theorem rayLocalCornerBlockUpToSymmetry_of_rotate270
    (B C : Point) (h : RayLocalNEBlock (rotate270 B) (rotate270 C)) :
    RayLocalCornerBlockUpToSymmetry B C :=
  Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl h

/-- Constructor for the swapped `270`-degree rotated ray-local case. -/
theorem rayLocalCornerBlockUpToSymmetry_of_rotate270_swap
    (B C : Point) (h : RayLocalNEBlock (rotate270 C) (rotate270 B)) :
    RayLocalCornerBlockUpToSymmetry B C :=
  Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr h

/-- Ray-locality up to square symmetry is symmetric in the two moving
centers. -/
theorem rayLocalCornerBlockUpToSymmetry_swap
    (B C : Point)
    (h : RayLocalCornerBlockUpToSymmetry B C) :
    RayLocalCornerBlockUpToSymmetry C B := by
  rcases h with hNE | hNEswap | h90 | h90swap | h180 | h180swap | h270 | h270swap
  · exact rayLocalCornerBlockUpToSymmetry_of_ne_swap C B hNE
  · exact rayLocalCornerBlockUpToSymmetry_of_ne C B hNEswap
  · exact rayLocalCornerBlockUpToSymmetry_of_rotate90_swap C B h90
  · exact rayLocalCornerBlockUpToSymmetry_of_rotate90 C B h90swap
  · exact rayLocalCornerBlockUpToSymmetry_of_rotate180_swap C B h180
  · exact rayLocalCornerBlockUpToSymmetry_of_rotate180 C B h180swap
  · exact rayLocalCornerBlockUpToSymmetry_of_rotate270_swap C B h270
  · exact rayLocalCornerBlockUpToSymmetry_of_rotate270 C B h270swap

/-- If the `90`-degree rotated pair is ray-local up to symmetry, then so is
the original pair. -/
theorem rayLocalCornerBlockUpToSymmetry_of_rotated90_pair
    (B C : Point)
    (h : RayLocalCornerBlockUpToSymmetry (rotate90 B) (rotate90 C)) :
    RayLocalCornerBlockUpToSymmetry B C := by
  rcases h with hNE | hNEswap | h90 | h90swap | h180 | h180swap | h270 | h270swap
  · exact rayLocalCornerBlockUpToSymmetry_of_rotate90 B C hNE
  · exact rayLocalCornerBlockUpToSymmetry_of_rotate90_swap B C hNEswap
  · exact rayLocalCornerBlockUpToSymmetry_of_rotate180 B C
      (by simpa [rotate90_rotate90] using h90)
  · exact rayLocalCornerBlockUpToSymmetry_of_rotate180_swap B C
      (by simpa [rotate90_rotate90] using h90swap)
  · exact rayLocalCornerBlockUpToSymmetry_of_rotate270 B C
      (by simpa [rotate180_rotate90] using h180)
  · exact rayLocalCornerBlockUpToSymmetry_of_rotate270_swap B C
      (by simpa [rotate180_rotate90] using h180swap)
  · exact rayLocalCornerBlockUpToSymmetry_of_ne B C
      (by simpa [rotate270_rotate90] using h270)
  · exact rayLocalCornerBlockUpToSymmetry_of_ne_swap B C
      (by simpa [rotate270_rotate90] using h270swap)

/-- If the `180`-degree rotated pair is ray-local up to symmetry, then so is
the original pair. -/
theorem rayLocalCornerBlockUpToSymmetry_of_rotated180_pair
    (B C : Point)
    (h : RayLocalCornerBlockUpToSymmetry (rotate180 B) (rotate180 C)) :
    RayLocalCornerBlockUpToSymmetry B C := by
  rcases h with hNE | hNEswap | h90 | h90swap | h180 | h180swap | h270 | h270swap
  · exact rayLocalCornerBlockUpToSymmetry_of_rotate180 B C hNE
  · exact rayLocalCornerBlockUpToSymmetry_of_rotate180_swap B C hNEswap
  · exact rayLocalCornerBlockUpToSymmetry_of_rotate270 B C
      (by simpa [rotate90_rotate180] using h90)
  · exact rayLocalCornerBlockUpToSymmetry_of_rotate270_swap B C
      (by simpa [rotate90_rotate180] using h90swap)
  · exact rayLocalCornerBlockUpToSymmetry_of_ne B C
      (by simpa [rotate180_rotate180] using h180)
  · exact rayLocalCornerBlockUpToSymmetry_of_ne_swap B C
      (by simpa [rotate180_rotate180] using h180swap)
  · exact rayLocalCornerBlockUpToSymmetry_of_rotate90 B C
      (by simpa [rotate270_rotate180] using h270)
  · exact rayLocalCornerBlockUpToSymmetry_of_rotate90_swap B C
      (by simpa [rotate270_rotate180] using h270swap)

/-- If the `270`-degree rotated pair is ray-local up to symmetry, then so is
the original pair. -/
theorem rayLocalCornerBlockUpToSymmetry_of_rotated270_pair
    (B C : Point)
    (h : RayLocalCornerBlockUpToSymmetry (rotate270 B) (rotate270 C)) :
    RayLocalCornerBlockUpToSymmetry B C := by
  rcases h with hNE | hNEswap | h90 | h90swap | h180 | h180swap | h270 | h270swap
  · exact rayLocalCornerBlockUpToSymmetry_of_rotate270 B C hNE
  · exact rayLocalCornerBlockUpToSymmetry_of_rotate270_swap B C hNEswap
  · exact rayLocalCornerBlockUpToSymmetry_of_ne B C
      (by simpa [rotate90_rotate270] using h90)
  · exact rayLocalCornerBlockUpToSymmetry_of_ne_swap B C
      (by simpa [rotate90_rotate270] using h90swap)
  · exact rayLocalCornerBlockUpToSymmetry_of_rotate90 B C
      (by simpa [rotate180_rotate270] using h180)
  · exact rayLocalCornerBlockUpToSymmetry_of_rotate90_swap B C
      (by simpa [rotate180_rotate270] using h180swap)
  · exact rayLocalCornerBlockUpToSymmetry_of_rotate180 B C
      (by simpa [rotate270_rotate270] using h270)
  · exact rayLocalCornerBlockUpToSymmetry_of_rotate180_swap B C
      (by simpa [rotate270_rotate270] using h270swap)

/-- Coordinate-locality up to symmetry implies ray-feature locality up to
symmetry. -/
theorem localCornerBlockUpToSymmetry_rayLocalCornerBlockUpToSymmetry
    (B C : Point) (hlocal : LocalCornerBlockUpToSymmetry B C) :
    RayLocalCornerBlockUpToSymmetry B C := by
  rcases hlocal with hNE | hNEswap | h90 | h90swap | h180 | h180swap | h270 | h270swap
  · exact Or.inl (localNEBlock_rayLocalNEBlock B C hNE)
  · exact Or.inr (Or.inl (localNEBlock_rayLocalNEBlock C B hNEswap))
  · exact Or.inr <| Or.inr <| Or.inl
      (localNEBlock_rayLocalNEBlock (rotate90 B) (rotate90 C) h90)
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl
      (localNEBlock_rayLocalNEBlock (rotate90 C) (rotate90 B) h90swap)
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      (localNEBlock_rayLocalNEBlock (rotate180 B) (rotate180 C) h180)
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      (localNEBlock_rayLocalNEBlock (rotate180 C) (rotate180 B) h180swap)
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      (localNEBlock_rayLocalNEBlock (rotate270 B) (rotate270 C) h270)
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
      (localNEBlock_rayLocalNEBlock (rotate270 C) (rotate270 B) h270swap)

/-- A relaxed strict bad pair of centers for the axis-aligned fixed square. -/
def RelaxedStrictBadPair (B C : Point) : Prop :=
  ¬ AxisAlignedExclusionInterior B ∧
    ¬ AxisAlignedExclusionInterior C ∧
      1 ≤ dist B C ∧
        NonObtuseTriangle origin B C ∧
          triangleArea origin B C < (1 / 2 : ℝ)

end CenterAreaLemma
