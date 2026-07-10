import CenterAreaLemma.Traps
import CenterAreaLemma.Reciprocal.Proof

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

/-- Axis-aligned normalized form of the center-area lemma, using the actual
localization theorem and the local corner theorem. -/
theorem center_area_lemma_axis_aligned_A_normalized_from_exposition
    (S_A S_B S_C : UnitSquare)
    (hnorm : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center) :
    triangleArea origin S_B.center S_C.center ≥ (1 / 2 : ℝ) := by
  by_contra hnot
  have harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ) :=
    lt_of_not_ge hnot
  have hlocal : LocalCornerBlockUpToSymmetry S_B.center S_C.center :=
    actual_strict_bad_pair_localizes_to_corner_block
      S_A S_B S_C hnorm hdisj hnonobtuse harea
  have hno :
      ¬ triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ) :=
    local_ne_block_no_strict_counterexample S_A S_B S_C hnorm hdisj hnonobtuse hlocal
  exact hno harea

/-- Rigid-motion reduction from arbitrary concrete unit squares to the
axis-aligned normalized form. -/
theorem center_area_lemma_from_axis_aligned_normalized
    (S_A S_B S_C : UnitSquare)
    (A B C : Point)
    (hA : S_A.center = A)
    (hB : S_B.center = B)
    (hC : S_C.center = C)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle A B C) :
    triangleArea A B C ≥ (1 / 2 : ℝ) := by
  rcases S_A.isUnitSquare with ⟨e, f, he, hf, hef, hcarrier⟩
  let φ : Point ≃ᵃⁱ[ℝ] Point := squareNormalizer S_A.center e f he hf hef
  let S_A' : UnitSquare := affineImageUnitSquare φ S_A
  let S_B' : UnitSquare := affineImageUnitSquare φ S_B
  let S_C' : UnitSquare := affineImageUnitSquare φ S_C
  have hnorm : AxisAlignedANormalizedConfiguration S_A' := by
    constructor
    · dsimp [S_A', affineImageUnitSquare, φ]
      exact squareNormalizer_center S_A.center e f he hf hef
    · dsimp [S_A', affineImageUnitSquare, φ]
      exact squareNormalizer_image_carrier S_A.carrier S_A.center e f he hf hef hcarrier
  have hdisj' : PairwiseInteriorDisjoint S_A' S_B' S_C' :=
    affine_image_pairwiseInteriorDisjoint φ S_A S_B S_C hdisj
  have hnonobtuse' : NonObtuseTriangle origin S_B'.center S_C'.center := by
    have hφ := affine_image_nonobtuse φ A B C hnonobtuse
    dsimp [S_B', S_C', affineImageUnitSquare]
    have hφA : φ A = origin := by
      rw [← hA]
      dsimp [φ]
      exact squareNormalizer_center S_A.center e f he hf hef
    simpa [hφA, ← hB, ← hC] using hφ
  have hmain : triangleArea origin S_B'.center S_C'.center ≥ (1 / 2 : ℝ) :=
    center_area_lemma_axis_aligned_A_normalized_from_exposition S_A' S_B' S_C'
      hnorm hdisj' hnonobtuse'
  have harea_eq : triangleArea origin S_B'.center S_C'.center = triangleArea A B C := by
    dsimp [S_B', S_C', affineImageUnitSquare]
    have hφA : φ A = origin := by
      rw [← hA]
      dsimp [φ]
      exact squareNormalizer_center S_A.center e f he hf hef
    have hinv := triangleArea_affine_isometry φ A B C
    simpa [hφA, ← hB, ← hC] using hinv
  rwa [harea_eq] at hmain

/-- Center-area lemma: centers of three pairwise interior-disjoint unit squares
forming a non-obtuse triangle span area at least `1 / 2`. -/
theorem center_area_lemma
    (S_A S_B S_C : UnitSquare)
    (A B C : Point)
    (hA : S_A.center = A)
    (hB : S_B.center = B)
    (hC : S_C.center = C)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle A B C) :
    triangleArea A B C ≥ (1 / 2 : ℝ) := by
  exact Reciprocal.center_area_lemma_reciprocal
    S_A S_B S_C A B C hA hB hC hdisj hnonobtuse

/-- The center-area lemma in the valid `AB`-normalized coordinates. -/
theorem center_area_lemma_AB_normalized
    (S_A S_B S_C : UnitSquare)
    (_hnorm : ABNormalizedConfiguration S_A S_B S_C)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle S_A.center S_B.center S_C.center) :
    triangleArea S_A.center S_B.center S_C.center ≥ (1 / 2 : ℝ) := by
  exact center_area_lemma S_A S_B S_C
    S_A.center S_B.center S_C.center rfl rfl rfl hdisj hnonobtuse

/-- The center-area lemma in the current axis-aligned-`S_A` normalization used
by `proof.tex`.
-/
theorem center_area_lemma_axis_aligned_A_normalized
    (S_A S_B S_C : UnitSquare)
    (_hnorm : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle S_A.center S_B.center S_C.center) :
    triangleArea S_A.center S_B.center S_C.center ≥ (1 / 2 : ℝ) := by
  have hcenter : S_A.center = origin := _hnorm.1
  have hmain :
      triangleArea origin S_B.center S_C.center ≥ (1 / 2 : ℝ) :=
    center_area_lemma_axis_aligned_A_normalized_from_exposition
      S_A S_B S_C _hnorm hdisj (by simpa [hcenter] using hnonobtuse)
  simpa [hcenter] using hmain

end CenterAreaLemma
