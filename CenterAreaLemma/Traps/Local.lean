import CenterAreaLemma.Traps.LocalMidpoint

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

/-- Actual-square wrong-half side/corner obligation with the side center on
the left half of the top-side ray feature. -/
theorem actual_neCorner_topLeft_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : NECornerRegion S_B.center)
    (hC : TopSideLeftHalf S_C.center) :
    False := by
  let φ : Point ≃ᵃⁱ[ℝ] Point := reflectDiagLinear.toAffineIsometryEquiv
  let S_A' : UnitSquare := affineImageUnitSquare φ S_A
  let S_B' : UnitSquare := affineImageUnitSquare φ S_C
  let S_C' : UnitSquare := affineImageUnitSquare φ S_B
  have hdisj_swap : PairwiseInteriorDisjoint S_A S_C S_B :=
    ⟨hdisj.2.1, hdisj.1, hdisj.2.2.symm⟩
  have hdisj' : PairwiseInteriorDisjoint S_A' S_B' S_C' :=
    affine_image_pairwiseInteriorDisjoint φ S_A S_C S_B hdisj_swap
  have hA' : AxisAlignedANormalizedConfiguration S_A' := by
    constructor
    · dsimp [S_A', affineImageUnitSquare, φ]
      rw [hA.1]
      exact reflectDiag_origin
    · dsimp [S_A', affineImageUnitSquare, φ]
      rw [hA.2]
      exact reflectDiag_axisAlignedUnitSquareAtOrigin
  have hnonobtuse_swap : NonObtuseTriangle origin S_C.center S_B.center :=
    nonObtuse_swap origin S_B.center S_C.center hnonobtuse
  have hnonobtuse' : NonObtuseTriangle origin S_B'.center S_C'.center := by
    have hφ := affine_image_nonobtuse φ origin S_C.center S_B.center hnonobtuse_swap
    have hφ_origin : φ origin = origin := by
      change reflectDiag origin = origin
      exact reflectDiag_origin
    rw [hφ_origin] at hφ
    dsimp [S_B', S_C', affineImageUnitSquare]
    exact hφ
  have hpos' : 0 < signedDoubleArea origin S_B'.center S_C'.center := by
    dsimp [S_B', S_C', affineImageUnitSquare, φ]
    change 0 < signedDoubleArea origin (reflectDiag S_C.center) (reflectDiag S_B.center)
    rw [signedDoubleArea_origin_reflectDiag, signedDoubleArea_swap]
    simpa using hpos
  have harea' : triangleArea origin S_B'.center S_C'.center < (1 / 2 : ℝ) := by
    dsimp [S_B', S_C', affineImageUnitSquare, φ]
    change triangleArea origin (reflectDiag S_C.center) (reflectDiag S_B.center) < (1 / 2 : ℝ)
    rw [triangleArea_origin_reflectDiag]
    rwa [← triangleArea_swap origin S_C.center S_B.center]
  have hB' : RightSideLowerHalf S_B'.center := by
    dsimp [S_B', affineImageUnitSquare, φ]
    exact topSideLeftHalf_reflectDiag_rightSideLowerHalf S_C.center hC
  have hC' : NECornerRegion S_C'.center := by
    dsimp [S_C', affineImageUnitSquare, φ]
    exact neCornerRegion_reflectDiag S_B.center hB
  exact actual_rightLower_neCorner_contradiction
    S_A' S_B' S_C' hA' hdisj' hnonobtuse' hpos' harea' hB' hC'

/-- The genuine unrotated wrong-half obligation.

In northeast coordinates, a ray-local side--corner--side block that is not
coordinate-local must contain a side-feature center on the wrong half of its
side.  The repaired exposition's non-adjacent side/corner analysis rules this
out using the actual square hypotheses.
-/
theorem actual_rayLocalNE_noncoordinate_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hray : RayLocalNEBlock S_B.center S_C.center)
    (hnotlocal : ¬ LocalNEBlock S_B.center S_C.center) :
    False := by
  rcases hray with ⟨hpos, hcases⟩
  have hnonobtuse_swap : NonObtuseTriangle origin S_C.center S_B.center :=
    nonObtuse_swap origin S_B.center S_C.center hnonobtuse
  rcases hcases with hRT | hRC | hNT | hTR | hCR | hTN
  · rcases rightSideFeature_cases S_B.center hRT.1 with hB_strip | hB_lower
    · rcases topSideFeature_cases S_C.center hRT.2 with hC_strip | hC_left
      · exact hnotlocal ⟨hpos, Or.inl ⟨hB_strip, hC_strip⟩⟩
      · exact rightStrip_topLeft_area_contradiction
          S_B.center S_C.center hpos harea hB_strip hC_left
    · rcases topSideFeature_cases S_C.center hRT.2 with hC_strip | hC_left
      · exact rightLower_topStrip_area_contradiction
          S_B.center S_C.center hpos harea hB_lower hC_strip
      · rcases rightLower_topLeft_forces_local_side_strips
            S_B.center S_C.center hnonobtuse hB_lower hC_left with
          ⟨hB_strip, hC_strip⟩
        exact hnotlocal ⟨hpos, Or.inl ⟨hB_strip, hC_strip⟩⟩
  · rcases rightSideFeature_cases S_B.center hRC.1 with hB_strip | hB_lower
    · exact hnotlocal ⟨hpos, Or.inr (Or.inl ⟨hB_strip, hRC.2⟩)⟩
    · exact actual_rightLower_neCorner_contradiction
        S_A S_B S_C hA hdisj hnonobtuse hpos harea hB_lower hRC.2
  · rcases topSideFeature_cases S_C.center hNT.2 with hC_strip | hC_left
    · exact hnotlocal ⟨hpos, Or.inr (Or.inr (Or.inl ⟨hNT.1, hC_strip⟩))⟩
    · exact actual_neCorner_topLeft_contradiction
        S_A S_B S_C hA hdisj hnonobtuse hpos harea hNT.1 hC_left
  · rcases rightSideFeature_cases S_C.center hTR.1 with hC_strip | hC_lower
    · rcases topSideFeature_cases S_B.center hTR.2 with hB_strip | hB_left
      · exact hnotlocal
          ⟨hpos, Or.inr (Or.inr (Or.inr (Or.inl ⟨hC_strip, hB_strip⟩)))⟩
      · have hdet_neg :
            signedDoubleArea origin S_B.center S_C.center < 0 := by
          rcases hB_left with ⟨_hBx_low, hBx0, hBy1⟩
          rcases hC_strip with ⟨hCx1, hCy0, _hCy_half⟩
          have hdet_eq :
              signedDoubleArea origin S_B.center S_C.center =
                xCoord S_B.center * heightAboveXAxis S_C.center -
                  heightAboveXAxis S_B.center * xCoord S_C.center := by
            dsimp [signedDoubleArea, origin, xCoord, heightAboveXAxis]
            ring
          rw [hdet_eq]
          have hxByC_nonpos :
              xCoord S_B.center * heightAboveXAxis S_C.center ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hBx0 hCy0
          have hyBxC_ge_one :
              1 ≤ heightAboveXAxis S_B.center * xCoord S_C.center := by
            have hBy_nonneg : 0 ≤ heightAboveXAxis S_B.center := by
              linarith
            have hmul :
                (1 : ℝ) * 1 ≤
                  heightAboveXAxis S_B.center * xCoord S_C.center :=
              mul_le_mul hBy1 hCx1 (by norm_num) hBy_nonneg
            simpa using hmul
          linarith
        linarith
    · rcases topSideFeature_cases S_B.center hTR.2 with hB_strip | hB_left
      · have hdet_neg :
            signedDoubleArea origin S_B.center S_C.center < 0 := by
          rcases hB_strip with ⟨hBx0, _hBxhalf, hBy1⟩
          rcases hC_lower with ⟨hCx1, _hCy_low, hCy0⟩
          have hdet_eq :
              signedDoubleArea origin S_B.center S_C.center =
                xCoord S_B.center * heightAboveXAxis S_C.center -
                  heightAboveXAxis S_B.center * xCoord S_C.center := by
            dsimp [signedDoubleArea, origin, xCoord, heightAboveXAxis]
            ring
          rw [hdet_eq]
          have hxByC_nonpos :
              xCoord S_B.center * heightAboveXAxis S_C.center ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hBx0 hCy0
          have hyBxC_ge_one :
              1 ≤ heightAboveXAxis S_B.center * xCoord S_C.center := by
            have hBy_nonneg : 0 ≤ heightAboveXAxis S_B.center := by
              linarith
            have hmul :
                (1 : ℝ) * 1 ≤
                  heightAboveXAxis S_B.center * xCoord S_C.center :=
              mul_le_mul hBy1 hCx1 (by norm_num) hBy_nonneg
            simpa using hmul
          linarith
        linarith
      · rcases rightLower_topLeft_forces_local_side_strips
            S_C.center S_B.center hnonobtuse_swap hC_lower hB_left with
          ⟨hC_strip, hB_strip⟩
        exact hnotlocal
          ⟨hpos, Or.inr (Or.inr (Or.inr (Or.inl ⟨hC_strip, hB_strip⟩)))⟩
  · rcases rightSideFeature_cases S_C.center hCR.1 with hC_strip | hC_lower
    · exact hnotlocal
        ⟨hpos, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hC_strip, hCR.2⟩))))⟩
    · have hdet_neg :
          signedDoubleArea origin S_B.center S_C.center < 0 := by
        rcases hCR.2 with ⟨hBx_half, hBy_half, _hcorner⟩
        rcases hC_lower with ⟨hCx1, _hCy_low, hCy0⟩
        have hdet_eq :
            signedDoubleArea origin S_B.center S_C.center =
              xCoord S_B.center * heightAboveXAxis S_C.center -
                heightAboveXAxis S_B.center * xCoord S_C.center := by
          dsimp [signedDoubleArea, origin, xCoord, heightAboveXAxis]
          ring
        rw [hdet_eq]
        have hxByC_nonpos :
            xCoord S_B.center * heightAboveXAxis S_C.center ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos
            (le_trans (by norm_num) hBx_half) hCy0
        have hyBxC_ge_half :
            (1 / 2 : ℝ) ≤
              heightAboveXAxis S_B.center * xCoord S_C.center := by
          have hBy_nonneg : 0 ≤ heightAboveXAxis S_B.center := by
            linarith
          have hmul :
              (1 / 2 : ℝ) * 1 ≤
                heightAboveXAxis S_B.center * xCoord S_C.center :=
            mul_le_mul hBy_half hCx1 (by norm_num) hBy_nonneg
          simpa using hmul
        linarith
      linarith
  · rcases topSideFeature_cases S_B.center hTN.2 with hB_strip | hB_left
    · exact hnotlocal
        ⟨hpos, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hTN.1, hB_strip⟩))))⟩
    · have hdet_neg :
          signedDoubleArea origin S_B.center S_C.center < 0 := by
        rcases hB_left with ⟨_hBx_low, hBx0, hBy1⟩
        rcases hTN.1 with ⟨hCx_half, hCy_half, _hcorner⟩
        have hdet_eq :
            signedDoubleArea origin S_B.center S_C.center =
              xCoord S_B.center * heightAboveXAxis S_C.center -
                heightAboveXAxis S_B.center * xCoord S_C.center := by
          dsimp [signedDoubleArea, origin, xCoord, heightAboveXAxis]
          ring
        rw [hdet_eq]
        have hxByC_nonpos :
            xCoord S_B.center * heightAboveXAxis S_C.center ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hBx0
            (le_trans (by norm_num) hCy_half)
        have hyBxC_ge_half :
            (1 / 2 : ℝ) ≤
              heightAboveXAxis S_B.center * xCoord S_C.center := by
          have hBy_nonneg : 0 ≤ heightAboveXAxis S_B.center := by
            linarith
          have hmul :
              (1 : ℝ) * (1 / 2 : ℝ) ≤
                heightAboveXAxis S_B.center * xCoord S_C.center :=
            mul_le_mul hBy1 hCx_half (by norm_num) hBy_nonneg
          simpa using hmul
        linarith
      linarith

/-- Transport the unrotated wrong-half obligation through an affine isometry
that preserves the normalized fixed square and area from the origin. -/
theorem actual_rayLocalNE_noncoordinate_contradiction_of_transformed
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
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hray : RayLocalNEBlock (φ S_B.center) (φ S_C.center))
    (hnotlocal : ¬ LocalNEBlock (φ S_B.center) (φ S_C.center)) :
    False := by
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
  have hnonobtuse' : NonObtuseTriangle origin S_B'.center S_C'.center := by
    have hφ := affine_image_nonobtuse φ origin S_B.center S_C.center hnonobtuse
    dsimp [S_B', S_C', affineImageUnitSquare]
    simpa [hφ_origin] using hφ
  have harea' : triangleArea origin S_B'.center S_C'.center < (1 / 2 : ℝ) := by
    dsimp [S_B', S_C', affineImageUnitSquare]
    rw [hφ_area]
    exact harea
  have hray' : RayLocalNEBlock S_B'.center S_C'.center := by
    dsimp [S_B', S_C', affineImageUnitSquare]
    exact hray
  have hnotlocal' : ¬ LocalNEBlock S_B'.center S_C'.center := by
    dsimp [S_B', S_C', affineImageUnitSquare]
    exact hnotlocal
  exact actual_rayLocalNE_noncoordinate_contradiction
    S_A' S_B' S_C' hA' hdisj' hnonobtuse' harea' hray' hnotlocal'

/-- Actual-square wrong-half contradiction.

Given a strict actual counterexample whose centers are already localized to a
ray-feature side--corner--side block, the wrong-half side/corner analysis from
the repaired exposition rules out the possibility that it is not
coordinate-local.
-/
theorem actual_ray_local_noncoordinate_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hray : RayLocalCornerBlockUpToSymmetry S_B.center S_C.center)
    (hnotlocal : ¬ LocalCornerBlockUpToSymmetry S_B.center S_C.center) :
    False := by
  let φ90 : Point ≃ᵃⁱ[ℝ] Point := rotate90Linear.toAffineIsometryEquiv
  let φ180 : Point ≃ᵃⁱ[ℝ] Point := rotate180Linear.toAffineIsometryEquiv
  let φ270 : Point ≃ᵃⁱ[ℝ] Point := rotate270Linear.toAffineIsometryEquiv
  have hdisj_swap : PairwiseInteriorDisjoint S_A S_C S_B :=
    ⟨hdisj.2.1, hdisj.1, hdisj.2.2.symm⟩
  have harea_swap : triangleArea origin S_C.center S_B.center < (1 / 2 : ℝ) := by
    rwa [← triangleArea_swap origin S_C.center S_B.center]
  have hnonobtuse_swap : NonObtuseTriangle origin S_C.center S_B.center :=
    nonObtuse_swap origin S_B.center S_C.center hnonobtuse
  rcases hray with hNE | hNEswap | h90 | h90swap | h180 | h180swap | h270 | h270swap
  · exact actual_rayLocalNE_noncoordinate_contradiction
      S_A S_B S_C hA hdisj hnonobtuse harea hNE
      (fun hlocal => hnotlocal (Or.inl hlocal))
  · exact actual_rayLocalNE_noncoordinate_contradiction
      S_A S_C S_B hA hdisj_swap hnonobtuse_swap harea_swap hNEswap
      (fun hlocal => hnotlocal (Or.inr (Or.inl hlocal)))
  · exact actual_rayLocalNE_noncoordinate_contradiction_of_transformed
      S_A S_B S_C φ90
      (by change rotate90 origin = origin; exact rotate90_origin)
      (by change rotate90 '' axisAlignedUnitSquareAtOrigin = axisAlignedUnitSquareAtOrigin
          exact rotate90_axisAlignedUnitSquareAtOrigin)
      (by change triangleArea origin (rotate90 S_B.center) (rotate90 S_C.center) =
            triangleArea origin S_B.center S_C.center
          exact triangleArea_origin_rotate90 S_B.center S_C.center)
      hA hdisj hnonobtuse harea
      (by simpa [φ90] using h90)
      (fun hlocal => hnotlocal (Or.inr (Or.inr (Or.inl hlocal))))
  · exact actual_rayLocalNE_noncoordinate_contradiction_of_transformed
      S_A S_C S_B φ90
      (by change rotate90 origin = origin; exact rotate90_origin)
      (by change rotate90 '' axisAlignedUnitSquareAtOrigin = axisAlignedUnitSquareAtOrigin
          exact rotate90_axisAlignedUnitSquareAtOrigin)
      (by change triangleArea origin (rotate90 S_C.center) (rotate90 S_B.center) =
            triangleArea origin S_C.center S_B.center
          exact triangleArea_origin_rotate90 S_C.center S_B.center)
      hA hdisj_swap hnonobtuse_swap harea_swap
      (by simpa [φ90] using h90swap)
      (fun hlocal => hnotlocal (Or.inr (Or.inr (Or.inr (Or.inl hlocal)))))
  · exact actual_rayLocalNE_noncoordinate_contradiction_of_transformed
      S_A S_B S_C φ180
      (by change rotate180 origin = origin; exact rotate180_origin)
      (by change rotate180 '' axisAlignedUnitSquareAtOrigin = axisAlignedUnitSquareAtOrigin
          exact rotate180_axisAlignedUnitSquareAtOrigin)
      (by change triangleArea origin (rotate180 S_B.center) (rotate180 S_C.center) =
            triangleArea origin S_B.center S_C.center
          exact triangleArea_origin_rotate180 S_B.center S_C.center)
      hA hdisj hnonobtuse harea
      (by simpa [φ180] using h180)
      (fun hlocal => hnotlocal (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hlocal))))))
  · exact actual_rayLocalNE_noncoordinate_contradiction_of_transformed
      S_A S_C S_B φ180
      (by change rotate180 origin = origin; exact rotate180_origin)
      (by change rotate180 '' axisAlignedUnitSquareAtOrigin = axisAlignedUnitSquareAtOrigin
          exact rotate180_axisAlignedUnitSquareAtOrigin)
      (by change triangleArea origin (rotate180 S_C.center) (rotate180 S_B.center) =
            triangleArea origin S_C.center S_B.center
          exact triangleArea_origin_rotate180 S_C.center S_B.center)
      hA hdisj_swap hnonobtuse_swap harea_swap
      (by simpa [φ180] using h180swap)
      (fun hlocal => hnotlocal
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hlocal)))))))
  · exact actual_rayLocalNE_noncoordinate_contradiction_of_transformed
      S_A S_B S_C φ270
      (by change rotate270 origin = origin; exact rotate270_origin)
      (by change rotate270 '' axisAlignedUnitSquareAtOrigin = axisAlignedUnitSquareAtOrigin
          exact rotate270_axisAlignedUnitSquareAtOrigin)
      (by change triangleArea origin (rotate270 S_B.center) (rotate270 S_C.center) =
            triangleArea origin S_B.center S_C.center
          exact triangleArea_origin_rotate270 S_B.center S_C.center)
      hA hdisj hnonobtuse harea
      (by simpa [φ270] using h270)
      (fun hlocal => hnotlocal
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hlocal))))))))
  · exact actual_rayLocalNE_noncoordinate_contradiction_of_transformed
      S_A S_C S_B φ270
      (by change rotate270 origin = origin; exact rotate270_origin)
      (by change rotate270 '' axisAlignedUnitSquareAtOrigin = axisAlignedUnitSquareAtOrigin
          exact rotate270_axisAlignedUnitSquareAtOrigin)
      (by change triangleArea origin (rotate270 S_C.center) (rotate270 S_B.center) =
            triangleArea origin S_C.center S_B.center
          exact triangleArea_origin_rotate270 S_C.center S_B.center)
      hA hdisj_swap hnonobtuse_swap harea_swap
      (by simpa [φ270] using h270swap)
      (fun hlocal => hnotlocal
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hlocal))))))))

/-- Actual-square wrong-half bridge.

Given a strict actual counterexample whose centers are already localized to a
ray-feature side--corner--side block, the wrong-half contradiction rules out
all non-coordinate-local alternatives.  What remains is one of the
`LocalCornerBlockUpToSymmetry` coordinate cases handled above.
-/
theorem actual_ray_local_bad_pair_localizes_to_coordinate_block
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hray : RayLocalCornerBlockUpToSymmetry S_B.center S_C.center) :
    LocalCornerBlockUpToSymmetry S_B.center S_C.center := by
  by_contra hnotlocal
  exact actual_ray_local_noncoordinate_contradiction
    S_A S_B S_C hA hdisj hnonobtuse harea hray hnotlocal

/-- Actual-square localization from the repaired exposition.

The relaxed center-only classification only places the two rays in a local
side--corner--side block.  It does not by itself imply
`LocalCornerBlockUpToSymmetry`: wrong-half side/corner configurations are
relaxed counterexamples to that stronger coordinate-local conclusion.  The
extra hypotheses here are exactly the actual square hypotheses needed to rule
out those wrong-half cases and convert any strict counterexample into the
coordinate-local alternatives handled by
`local_ne_block_no_strict_counterexample`.
-/
theorem actual_strict_bad_pair_localizes_to_corner_block
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ)) :
    LocalCornerBlockUpToSymmetry S_B.center S_C.center := by
  have hB_out : ¬ AxisAlignedExclusionInterior S_B.center :=
    center_not_in_axis_aligned_exclusion_of_disjoint S_A S_B hA hdisj.1
  have hC_out : ¬ AxisAlignedExclusionInterior S_C.center :=
    center_not_in_axis_aligned_exclusion_of_disjoint S_A S_C hA hdisj.2.1
  have hBCdist : 1 ≤ dist S_B.center S_C.center :=
    disjoint_unit_squares_center_distance_ge_one S_B S_C hdisj.2.2
  have hbad : RelaxedStrictBadPair S_B.center S_C.center :=
    ⟨hB_out, hC_out, hBCdist, hnonobtuse, harea⟩
  have hray : RayLocalCornerBlockUpToSymmetry S_B.center S_C.center :=
    relaxed_strict_bad_pair_localizes_to_ray_corner_block
      S_B.center S_C.center hbad
  exact actual_ray_local_bad_pair_localizes_to_coordinate_block
    S_A S_B S_C hA hdisj hnonobtuse harea hray

end CenterAreaLemma
