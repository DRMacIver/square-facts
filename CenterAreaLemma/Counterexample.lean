import CenterAreaLemma.Geometry

noncomputable section
open Set Module
open scoped EuclideanGeometry
namespace CenterAreaLemma

/-- A relaxed bad pair that exposes a gap in the attempted coordinate-local
classification.  It is bad for the center-only rounded-square relaxation, but
it is not in any of the current `LocalNEBlock` positions up to square symmetry
and exchange of the two moving centers. -/
private def B0 : Point := point (1 / 20 : ℝ) 1
private def C0 : Point := point (-(19 / 20) : ℝ) (4 / 5)

private theorem B0_not_exclusion : ¬ AxisAlignedExclusionInterior B0 := by
  rintro ⟨Q, hQint, hdist⟩
  have hQcar : Q ∈ axisAlignedUnitSquareAtOrigin := interior_subset hQint
  have hQy_abs : |heightAboveXAxis Q| ≤ (1 / 2 : ℝ) := hQcar.2
  have hQy_le : heightAboveXAxis Q ≤ (1 / 2 : ℝ) := le_trans (le_abs_self _) hQy_abs
  have hdist_sq : dist B0 Q ^ 2 =
      ((1 / 20 : ℝ) - xCoord Q) ^ 2 + (1 - heightAboveXAxis Q) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    simp [B0, point, xCoord, heightAboveXAxis, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  have hdist_sq_ge : (1 / 2 : ℝ) ^ 2 ≤ dist B0 Q ^ 2 := by
    rw [hdist_sq]
    nlinarith [sq_nonneg ((1 / 20 : ℝ) - xCoord Q), hQy_le]
  have hdist_ge : (1 / 2 : ℝ) ≤ dist B0 Q := by
    have hdist_nonneg : 0 ≤ dist B0 Q := dist_nonneg
    exact (sq_le_sq₀ (by norm_num) hdist_nonneg).mp hdist_sq_ge
  linarith

private theorem C0_not_exclusion : ¬ AxisAlignedExclusionInterior C0 := by
  rintro ⟨Q, hQint, hdist⟩
  have hQcar : Q ∈ axisAlignedUnitSquareAtOrigin := interior_subset hQint
  have hQx_abs : |xCoord Q| ≤ (1 / 2 : ℝ) := hQcar.1
  have hQy_abs : |heightAboveXAxis Q| ≤ (1 / 2 : ℝ) := hQcar.2
  have hQx_ge : (-(1 / 2 : ℝ)) ≤ xCoord Q := by
    have h := abs_le.mp hQx_abs
    exact h.1
  have hQy_le : heightAboveXAxis Q ≤ (1 / 2 : ℝ) := le_trans (le_abs_self _) hQy_abs
  have hdist_sq : dist C0 Q ^ 2 =
      ((-(19 / 20) : ℝ) - xCoord Q) ^ 2 + ((4 / 5 : ℝ) - heightAboveXAxis Q) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    simp [C0, point, xCoord, heightAboveXAxis, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  have hx_sq : ((9 / 20 : ℝ) ^ 2) ≤ ((-(19 / 20) : ℝ) - xCoord Q) ^ 2 := by
    have hdiff_le : (-(19 / 20) : ℝ) - xCoord Q ≤ -(9 / 20 : ℝ) := by linarith
    have h_abs_ge : (9 / 20 : ℝ) ≤ |(-(19 / 20) : ℝ) - xCoord Q| := by
      rw [le_abs]
      right
      linarith
    have h_nonneg : 0 ≤ (9 / 20 : ℝ) := by norm_num
    have hs := (sq_le_sq₀ h_nonneg (abs_nonneg _)).mpr h_abs_ge
    simpa [sq_abs] using hs
  have hy_sq : ((3 / 10 : ℝ) ^ 2) ≤ ((4 / 5 : ℝ) - heightAboveXAxis Q) ^ 2 := by
    have hdiff_ge : (3 / 10 : ℝ) ≤ (4 / 5 : ℝ) - heightAboveXAxis Q := by linarith
    have h_nonneg : 0 ≤ (3 / 10 : ℝ) := by norm_num
    have hdiff_nonneg : 0 ≤ (4 / 5 : ℝ) - heightAboveXAxis Q := by linarith
    exact (sq_le_sq₀ h_nonneg hdiff_nonneg).mpr hdiff_ge
  have hdist_sq_ge : (1 / 2 : ℝ) ^ 2 < dist C0 Q ^ 2 := by
    rw [hdist_sq]
    nlinarith [hx_sq, hy_sq]
  have hdist_gt : (1 / 2 : ℝ) < dist C0 Q := by
    have hdist_nonneg : 0 ≤ dist C0 Q := dist_nonneg
    by_contra hnot
    have hle : dist C0 Q ≤ (1 / 2 : ℝ) := le_of_not_gt hnot
    have hsquare_le : dist C0 Q ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
      (sq_le_sq₀ hdist_nonneg (by norm_num)).mpr hle
    nlinarith
  linarith

private theorem relaxed_bad_counterexample : RelaxedStrictBadPair B0 C0 := by
  refine ⟨B0_not_exclusion, C0_not_exclusion, ?_, ?_, ?_⟩
  · have hdist_sq : dist B0 C0 ^ 2 = (26 / 25 : ℝ) := by
      rw [EuclideanSpace.dist_sq_eq]
      simp [B0, C0, point, Fin.sum_univ_two, Real.dist_eq, sq_abs]
      norm_num
    have hdist_nonneg : 0 ≤ dist B0 C0 := dist_nonneg
    have hsq : (1 : ℝ) ^ 2 ≤ dist B0 C0 ^ 2 := by rw [hdist_sq]; norm_num
    exact (sq_le_sq₀ (by norm_num) hdist_nonneg).mp hsq
  · have hOB : dist origin B0 ^ 2 = (401 / 400 : ℝ) := by
      rw [dist_origin_sq]
      norm_num [B0, point, xCoord, heightAboveXAxis]
    have hOC : dist origin C0 ^ 2 = (617 / 400 : ℝ) := by
      rw [dist_origin_sq]
      norm_num [C0, point, xCoord, heightAboveXAxis]
    have hBC : dist B0 C0 ^ 2 = (26 / 25 : ℝ) := by
      rw [dist_sq_eq_coords]
      norm_num [B0, C0, point, xCoord, heightAboveXAxis]
    dsimp [NonObtuseTriangle]
    constructor
    · nlinarith [hOB, hOC, hBC]
    constructor
    · nlinarith [hOB, hOC, hBC]
    · nlinarith [hOB, hOC, hBC]
  · dsimp [triangleArea, signedDoubleArea, B0, C0, origin]
    norm_num [point, xCoord, heightAboveXAxis]

private theorem counterexample_not_local : ¬ LocalCornerBlockUpToSymmetry B0 C0 := by
  simp [LocalCornerBlockUpToSymmetry, LocalNEBlock, RightSideStrip, TopSideStrip,
    NECornerRegion, rotate90, rotate180, rotate270, signedDoubleArea, origin,
    B0, C0, point, xCoord, heightAboveXAxis]
  norm_num

theorem relaxedStrictBadPair_not_forces_localCornerBlockUpToSymmetry :
    ∃ B C : Point, RelaxedStrictBadPair B C ∧ ¬ LocalCornerBlockUpToSymmetry B C := by
  exact ⟨B0, C0, relaxed_bad_counterexample, counterexample_not_local⟩

end CenterAreaLemma
