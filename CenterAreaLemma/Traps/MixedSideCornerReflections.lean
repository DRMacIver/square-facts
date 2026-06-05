import CenterAreaLemma.Traps.MixedSideCorner

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

/-- Opposite-orientation mixed side/corner trap.  These cases are not handled
by the positive-orientation mixed algebra directly; nonobtuseness is part of
the geometric input that rules them out. -/
theorem mixed_side_corner_opposite_orientation_trap
    (S_A S_B S_C : UnitSquare)
    (_hA : AxisAlignedANormalizedConfiguration S_A)
    (_hAB : Disjoint (interior S_A.carrier) (interior S_B.carrier))
    (_hAC : Disjoint (interior S_A.carrier) (interior S_C.carrier))
    (_hBC : Disjoint (interior S_B.carrier) (interior S_C.carrier))
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hneg : signedDoubleArea origin S_B.center S_C.center < 0)
    (hB : RightSideStrip S_B.center)
    (hC : NECornerRegion S_C.center)
    (_harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ)) :
    False := by
  let β : ℝ := xCoord S_B.center
  let η : ℝ := heightAboveXAxis S_B.center
  let γ : ℝ := xCoord S_C.center
  let ζ : ℝ := heightAboveXAxis S_C.center
  rcases hB with ⟨hβ1, hη0, hηhalf⟩
  rcases hC with ⟨_hγhalf, hζhalf, _hcorner⟩
  have hβpos : 0 < β := by linarith
  have hζpos : 0 < ζ := by linarith
  have hη_le_ζ : η ≤ ζ := by linarith
  have hdet_lt : β * ζ - η * γ < 0 := by
    simpa [β, η, γ, ζ, signedDoubleArea, origin, xCoord, heightAboveXAxis] using hneg
  have hβζ_lt_ηγ : β * ζ < η * γ := by linarith
  have hηpos : 0 < η := by
    by_contra hnot
    have hηle0 : η ≤ 0 := le_of_not_gt hnot
    nlinarith
  have hβ_lt_γ : β < γ := by
    have hβη_le_βζ : β * η ≤ β * ζ :=
      mul_le_mul_of_nonneg_left hη_le_ζ (le_of_lt hβpos)
    have hηβ_lt_ηγ : η * β < η * γ := by nlinarith
    exact lt_of_mul_lt_mul_left hηβ_lt_ηγ (le_of_lt hηpos)
  have hangleB := hnonobtuse.2.1
  have hBC_sq :
      dist S_B.center S_C.center ^ 2 = (β - γ) ^ 2 + (η - ζ) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    simp [β, η, γ, ζ, xCoord, heightAboveXAxis, Fin.sum_univ_two,
      Real.dist_eq, sq_abs]
  have hangleB_coords : β * γ + η * ζ ≤ β ^ 2 + η ^ 2 := by
    have hineq :
        β ^ 2 + η ^ 2 + ((β - γ) ^ 2 + (η - ζ) ^ 2) ≥ γ ^ 2 + ζ ^ 2 := by
      simpa [β, η, γ, ζ, dist_origin_sq, hBC_sq] using hangleB
    nlinarith
  have hstrict : β ^ 2 + η ^ 2 < β * γ + η * ζ := by
    have hβsq_lt : β ^ 2 < β * γ := by nlinarith
    have hηsq_le : η ^ 2 ≤ η * ζ := by nlinarith
    nlinarith
  nlinarith

/-- Reflected version of the mixed side/corner trap, with the side square in
the top side-strip instead of the right side-strip, for positive orientation. -/
theorem top_side_corner_positive_orientation_trap
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hAB : Disjoint (interior S_A.carrier) (interior S_B.carrier))
    (hAC : Disjoint (interior S_A.carrier) (interior S_C.carrier))
    (hBC : Disjoint (interior S_B.carrier) (interior S_C.carrier))
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (hB : TopSideStrip S_B.center)
    (hC : NECornerRegion S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ)) :
    False := by
  let φ : Point ≃ᵃⁱ[ℝ] Point := reflectDiagLinear.toAffineIsometryEquiv
  let S_A' : UnitSquare := affineImageUnitSquare φ S_A
  let S_B' : UnitSquare := affineImageUnitSquare φ S_B
  let S_C' : UnitSquare := affineImageUnitSquare φ S_C
  have hdisj' : PairwiseInteriorDisjoint S_A' S_B' S_C' :=
    affine_image_pairwiseInteriorDisjoint φ S_A S_B S_C ⟨hAB, hAC, hBC⟩
  have hA' : AxisAlignedANormalizedConfiguration S_A' := by
    constructor
    · dsimp [S_A', affineImageUnitSquare, φ]
      rw [hA.1]
      exact reflectDiag_origin
    · dsimp [S_A', affineImageUnitSquare, φ]
      rw [hA.2]
      exact reflectDiag_axisAlignedUnitSquareAtOrigin
  have hB' : RightSideStrip S_B'.center := by
    dsimp [S_B', affineImageUnitSquare, φ]
    exact topSideStrip_reflectDiag_rightSideStrip S_B.center hB
  have hC' : NECornerRegion S_C'.center := by
    dsimp [S_C', affineImageUnitSquare, φ]
    exact neCornerRegion_reflectDiag S_C.center hC
  have hnonobtuse' : NonObtuseTriangle origin S_B'.center S_C'.center := by
    have hφ := affine_image_nonobtuse φ origin S_B.center S_C.center hnonobtuse
    have hφorigin : φ origin = origin := by
      dsimp [φ]
      exact reflectDiag_origin
    dsimp [S_B', S_C', affineImageUnitSquare, φ]
    simpa [hφorigin] using hφ
  have hneg' : signedDoubleArea origin S_B'.center S_C'.center < 0 := by
    dsimp [S_B', S_C', affineImageUnitSquare, φ]
    change signedDoubleArea origin (reflectDiag S_B.center) (reflectDiag S_C.center) < 0
    rw [signedDoubleArea_origin_reflectDiag]
    linarith
  have harea' : triangleArea origin S_B'.center S_C'.center < (1 / 2 : ℝ) := by
    dsimp [S_B', S_C', affineImageUnitSquare, φ]
    change triangleArea origin (reflectDiag S_B.center) (reflectDiag S_C.center) < (1 / 2 : ℝ)
    simpa [triangleArea_origin_reflectDiag] using harea
  exact mixed_side_corner_opposite_orientation_trap
    S_A' S_B' S_C' hA' hdisj'.1 hdisj'.2.1 hdisj'.2.2
    hnonobtuse' hneg' hB' hC' harea'

/-- Reflected top side/corner trap for negative orientation. -/
theorem top_side_corner_negative_orientation_trap
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hAB : Disjoint (interior S_A.carrier) (interior S_B.carrier))
    (hAC : Disjoint (interior S_A.carrier) (interior S_C.carrier))
    (hBC : Disjoint (interior S_B.carrier) (interior S_C.carrier))
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hneg : signedDoubleArea origin S_B.center S_C.center < 0)
    (hB : TopSideStrip S_B.center)
    (hC : NECornerRegion S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ)) :
    False := by
  let φ : Point ≃ᵃⁱ[ℝ] Point := reflectDiagLinear.toAffineIsometryEquiv
  let S_A' : UnitSquare := affineImageUnitSquare φ S_A
  let S_B' : UnitSquare := affineImageUnitSquare φ S_B
  let S_C' : UnitSquare := affineImageUnitSquare φ S_C
  have hdisj' : PairwiseInteriorDisjoint S_A' S_B' S_C' :=
    affine_image_pairwiseInteriorDisjoint φ S_A S_B S_C ⟨hAB, hAC, hBC⟩
  have hA' : AxisAlignedANormalizedConfiguration S_A' := by
    constructor
    · dsimp [S_A', affineImageUnitSquare, φ]
      rw [hA.1]
      exact reflectDiag_origin
    · dsimp [S_A', affineImageUnitSquare, φ]
      rw [hA.2]
      exact reflectDiag_axisAlignedUnitSquareAtOrigin
  have hB' : RightSideStrip S_B'.center := by
    dsimp [S_B', affineImageUnitSquare, φ]
    exact topSideStrip_reflectDiag_rightSideStrip S_B.center hB
  have hC' : NECornerRegion S_C'.center := by
    dsimp [S_C', affineImageUnitSquare, φ]
    exact neCornerRegion_reflectDiag S_C.center hC
  have hnonobtuse' : NonObtuseTriangle origin S_B'.center S_C'.center := by
    have hφ := affine_image_nonobtuse φ origin S_B.center S_C.center hnonobtuse
    have hφorigin : φ origin = origin := by
      dsimp [φ]
      exact reflectDiag_origin
    dsimp [S_B', S_C', affineImageUnitSquare, φ]
    simpa [hφorigin] using hφ
  have hpos' : 0 < signedDoubleArea origin S_B'.center S_C'.center := by
    dsimp [S_B', S_C', affineImageUnitSquare, φ]
    change 0 < signedDoubleArea origin (reflectDiag S_B.center) (reflectDiag S_C.center)
    rw [signedDoubleArea_origin_reflectDiag]
    linarith
  have harea' : triangleArea origin S_B'.center S_C'.center < (1 / 2 : ℝ) := by
    dsimp [S_B', S_C', affineImageUnitSquare, φ]
    change triangleArea origin (reflectDiag S_B.center) (reflectDiag S_C.center) < (1 / 2 : ℝ)
    simpa [triangleArea_origin_reflectDiag] using harea
  exact mixed_side_corner_trap
    S_A' S_B' S_C' hA' hdisj'.1 hdisj'.2.1 hdisj'.2.2
    hnonobtuse' hpos' hB' hC' harea'
end CenterAreaLemma
