import CenterAreaLemma.Traps.MixedSideCornerReflections

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

/-- The unrotated northeast local block has no strict counterexample, assuming
the adjacent side-strip trap and the two side/corner trap orientations. -/
theorem local_ne_block_no_strict_counterexample_of_localNE
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hlocal : LocalNEBlock S_B.center S_C.center) :
    ¬ triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ) := by
  intro harea
  rcases hlocal with ⟨hpos, hcases⟩
  have hnonobtuse_swap : NonObtuseTriangle origin S_C.center S_B.center :=
    nonObtuse_swap origin S_B.center S_C.center hnonobtuse
  have hneg_swap : signedDoubleArea origin S_C.center S_B.center < 0 := by
    rw [signedDoubleArea_swap]
    linarith
  rcases hcases with hRT | hRC | hCT | hTR | hCR | hTC
  · exact adjacent_side_strip_trap S_A S_B S_C hA hdisj.1 hdisj.2.1 hdisj.2.2
      hRT.1 hRT.2 harea
  · exact mixed_side_corner_trap S_A S_B S_C hA hdisj.1 hdisj.2.1 hdisj.2.2
      hnonobtuse hpos hRC.1 hRC.2 harea
  · have harea' : triangleArea origin S_C.center S_B.center < (1 / 2 : ℝ) := by
      rwa [← triangleArea_swap origin S_C.center S_B.center]
    exact top_side_corner_negative_orientation_trap
      S_A S_C S_B hA hdisj.2.1 hdisj.1 hdisj.2.2.symm
      hnonobtuse_swap hneg_swap hCT.2 hCT.1 harea'
  · have harea' : triangleArea origin S_C.center S_B.center < (1 / 2 : ℝ) := by
      rwa [← triangleArea_swap origin S_C.center S_B.center]
    exact adjacent_side_strip_trap S_A S_C S_B hA hdisj.2.1 hdisj.1 hdisj.2.2.symm
      hTR.1 hTR.2 harea'
  · have harea' : triangleArea origin S_C.center S_B.center < (1 / 2 : ℝ) := by
      rwa [← triangleArea_swap origin S_C.center S_B.center]
    exact mixed_side_corner_opposite_orientation_trap
      S_A S_C S_B hA hdisj.2.1 hdisj.1 hdisj.2.2.symm
      hnonobtuse_swap hneg_swap hCR.1 hCR.2 harea'
  · exact top_side_corner_positive_orientation_trap
      S_A S_B S_C hA hdisj.1 hdisj.2.1 hdisj.2.2
      hnonobtuse hpos hTC.2 hTC.1 harea

/-- If an affine isometry preserves the fixed axis-aligned square and area from
the origin, a local northeast block after applying that isometry also rules out
a strict counterexample in the original coordinates. -/
theorem local_ne_block_no_strict_counterexample_of_transformed_localNE
    (S_A S_B S_C : UnitSquare)
    (φ : Point ≃ᵃⁱ[ℝ] Point)
    (hφ_origin : φ origin = origin)
    (hφ_square : φ '' axisAlignedUnitSquareAtOrigin = axisAlignedUnitSquareAtOrigin)
    (hφ_area :
      triangleArea origin (φ S_B.center) (φ S_C.center) =
        triangleArea origin S_B.center S_C.center)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hlocal : LocalNEBlock (φ S_B.center) (φ S_C.center)) :
    ¬ triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ) := by
  intro harea
  let S_A' : UnitSquare := affineImageUnitSquare φ S_A
  let S_B' : UnitSquare := affineImageUnitSquare φ S_B
  let S_C' : UnitSquare := affineImageUnitSquare φ S_C
  have hdisj' : PairwiseInteriorDisjoint S_A' S_B' S_C' :=
    affine_image_pairwiseInteriorDisjoint φ S_A S_B S_C hdisj
  have hA' : AxisAlignedANormalizedConfiguration S_A' := by
    constructor
    · dsimp [S_A', affineImageUnitSquare]
      rw [hA.1]
      exact hφ_origin
    · dsimp [S_A', affineImageUnitSquare]
      rw [hA.2]
      exact hφ_square
  have hlocal' : LocalNEBlock S_B'.center S_C'.center := by
    dsimp [S_B', S_C', affineImageUnitSquare]
    exact hlocal
  have hnonobtuse' : NonObtuseTriangle origin S_B'.center S_C'.center := by
    have hφ := affine_image_nonobtuse φ origin S_B.center S_C.center hnonobtuse
    dsimp [S_B', S_C', affineImageUnitSquare]
    simpa [hφ_origin] using hφ
  have harea' : triangleArea origin S_B'.center S_C'.center < (1 / 2 : ℝ) := by
    dsimp [S_B', S_C', affineImageUnitSquare]
    rw [hφ_area]
    exact harea
  exact local_ne_block_no_strict_counterexample_of_localNE
    S_A' S_B' S_C' hA' hdisj' hnonobtuse' hlocal' harea'

/-- The local corner theorem in the normalized axis-aligned setting. -/
theorem local_ne_block_no_strict_counterexample
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hlocal : LocalCornerBlockUpToSymmetry S_B.center S_C.center) :
    ¬ triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ) := by
  intro harea
  let φ90 : Point ≃ᵃⁱ[ℝ] Point := rotate90Linear.toAffineIsometryEquiv
  let φ180 : Point ≃ᵃⁱ[ℝ] Point := rotate180Linear.toAffineIsometryEquiv
  let φ270 : Point ≃ᵃⁱ[ℝ] Point := rotate270Linear.toAffineIsometryEquiv
  have hdisj_swap : PairwiseInteriorDisjoint S_A S_C S_B :=
    ⟨hdisj.2.1, hdisj.1, hdisj.2.2.symm⟩
  have harea_swap : triangleArea origin S_C.center S_B.center < (1 / 2 : ℝ) := by
    rwa [← triangleArea_swap origin S_C.center S_B.center]
  have hnonobtuse_swap : NonObtuseTriangle origin S_C.center S_B.center :=
    nonObtuse_swap origin S_B.center S_C.center hnonobtuse
  rcases hlocal with hNE | hNEswap | h90 | h90swap | h180 | h180swap | h270 | h270swap
  · exact local_ne_block_no_strict_counterexample_of_localNE
      S_A S_B S_C hA hdisj hnonobtuse hNE harea
  · exact local_ne_block_no_strict_counterexample_of_localNE
      S_A S_C S_B hA hdisj_swap hnonobtuse_swap hNEswap harea_swap
  · exact local_ne_block_no_strict_counterexample_of_transformed_localNE
      S_A S_B S_C φ90
      (by change rotate90 origin = origin; exact rotate90_origin)
      (by change rotate90 '' axisAlignedUnitSquareAtOrigin = axisAlignedUnitSquareAtOrigin
          exact rotate90_axisAlignedUnitSquareAtOrigin)
      (by change triangleArea origin (rotate90 S_B.center) (rotate90 S_C.center) =
            triangleArea origin S_B.center S_C.center
          exact triangleArea_origin_rotate90 S_B.center S_C.center)
      hA hdisj hnonobtuse (by simpa [φ90] using h90) harea
  · exact local_ne_block_no_strict_counterexample_of_transformed_localNE
      S_A S_C S_B φ90
      (by change rotate90 origin = origin; exact rotate90_origin)
      (by change rotate90 '' axisAlignedUnitSquareAtOrigin = axisAlignedUnitSquareAtOrigin
          exact rotate90_axisAlignedUnitSquareAtOrigin)
      (by change triangleArea origin (rotate90 S_C.center) (rotate90 S_B.center) =
            triangleArea origin S_C.center S_B.center
          exact triangleArea_origin_rotate90 S_C.center S_B.center)
      hA hdisj_swap hnonobtuse_swap (by simpa [φ90] using h90swap) harea_swap
  · exact local_ne_block_no_strict_counterexample_of_transformed_localNE
      S_A S_B S_C φ180
      (by change rotate180 origin = origin; exact rotate180_origin)
      (by change rotate180 '' axisAlignedUnitSquareAtOrigin = axisAlignedUnitSquareAtOrigin
          exact rotate180_axisAlignedUnitSquareAtOrigin)
      (by change triangleArea origin (rotate180 S_B.center) (rotate180 S_C.center) =
            triangleArea origin S_B.center S_C.center
          exact triangleArea_origin_rotate180 S_B.center S_C.center)
      hA hdisj hnonobtuse (by simpa [φ180] using h180) harea
  · exact local_ne_block_no_strict_counterexample_of_transformed_localNE
      S_A S_C S_B φ180
      (by change rotate180 origin = origin; exact rotate180_origin)
      (by change rotate180 '' axisAlignedUnitSquareAtOrigin = axisAlignedUnitSquareAtOrigin
          exact rotate180_axisAlignedUnitSquareAtOrigin)
      (by change triangleArea origin (rotate180 S_C.center) (rotate180 S_B.center) =
            triangleArea origin S_C.center S_B.center
          exact triangleArea_origin_rotate180 S_C.center S_B.center)
      hA hdisj_swap hnonobtuse_swap (by simpa [φ180] using h180swap) harea_swap
  · exact local_ne_block_no_strict_counterexample_of_transformed_localNE
      S_A S_B S_C φ270
      (by change rotate270 origin = origin; exact rotate270_origin)
      (by change rotate270 '' axisAlignedUnitSquareAtOrigin = axisAlignedUnitSquareAtOrigin
          exact rotate270_axisAlignedUnitSquareAtOrigin)
      (by change triangleArea origin (rotate270 S_B.center) (rotate270 S_C.center) =
            triangleArea origin S_B.center S_C.center
          exact triangleArea_origin_rotate270 S_B.center S_C.center)
      hA hdisj hnonobtuse (by simpa [φ270] using h270) harea
  · exact local_ne_block_no_strict_counterexample_of_transformed_localNE
      S_A S_C S_B φ270
      (by change rotate270 origin = origin; exact rotate270_origin)
      (by change rotate270 '' axisAlignedUnitSquareAtOrigin = axisAlignedUnitSquareAtOrigin
          exact rotate270_axisAlignedUnitSquareAtOrigin)
      (by change triangleArea origin (rotate270 S_C.center) (rotate270 S_B.center) =
            triangleArea origin S_C.center S_B.center
          exact triangleArea_origin_rotate270 S_C.center S_B.center)
      hA hdisj_swap hnonobtuse_swap (by simpa [φ270] using h270swap) harea_swap

end CenterAreaLemma
