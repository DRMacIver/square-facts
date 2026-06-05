import CenterAreaLemma.Symmetry

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

/-- Affine isometry equivalences carry interiors to interiors.  This is used
both in the final normalization step and in the relaxed symmetry reduction. -/
theorem affine_image_interior
    (φ : Point ≃ᵃⁱ[ℝ] Point) (s : Set Point) :
    interior (φ '' s) = φ '' interior s := by
  simpa using (φ.toHomeomorph.image_interior s).symm

/-- Nonobtuseness depends only on distances, so it is invariant under affine
isometry equivalences. -/
theorem affine_image_nonobtuse
    (φ : Point ≃ᵃⁱ[ℝ] Point) (A B C : Point)
    (h : NonObtuseTriangle A B C) :
    NonObtuseTriangle (φ A) (φ B) (φ C) := by
  dsimp [NonObtuseTriangle] at h ⊢
  simpa using h

/-- A concrete unit square contains the closed center-to-side-width tests
encoded by its side normals.  This theorem is mainly a convenience bridge from
the concrete definition to later separating-axis arguments. -/
theorem unit_square_has_side_normal_witness
    (S : UnitSquare) :
    ∃ e f : Point,
      ‖e‖ = (1 : ℝ) ∧ ‖f‖ = (1 : ℝ) ∧ inner ℝ e f = 0 ∧
        S.carrier = {P : Point | |inner ℝ (P - S.center) e| ≤ (1 / 2 : ℝ) ∧
          |inner ℝ (P - S.center) f| ≤ (1 / 2 : ℝ)} := by
  simpa [IsUnitSquare] using S.isUnitSquare

/-- Every concrete unit square contains the open disk of radius `1 / 2` about
its center.  This is the first geometric fact used to build the fixed
rounded-square exclusion zone. -/
theorem ball_subset_unit_square_interior
    (S : UnitSquare) :
    Metric.ball S.center (1 / 2 : ℝ) ⊆ interior S.carrier := by
  intro P hP
  rcases S.isUnitSquare with ⟨e, f, he_norm, hf_norm, _hef, hcarrier⟩
  let U : Set Point :=
    {Q : Point | |inner ℝ (Q - S.center) e| < (1 / 2 : ℝ) ∧
      |inner ℝ (Q - S.center) f| < (1 / 2 : ℝ)}
  have hU_subset : U ⊆ S.carrier := by
    intro Q hQ
    rw [hcarrier]
    exact ⟨le_of_lt hQ.1, le_of_lt hQ.2⟩
  have hU_open : IsOpen U := by
    have hcont_e : Continuous fun Q : Point => |inner ℝ (Q - S.center) e| :=
      (Continuous.inner (continuous_id.sub continuous_const) continuous_const).abs
    have hcont_f : Continuous fun Q : Point => |inner ℝ (Q - S.center) f| :=
      (Continuous.inner (continuous_id.sub continuous_const) continuous_const).abs
    have hopen_e : IsOpen {Q : Point | |inner ℝ (Q - S.center) e| < (1 / 2 : ℝ)} :=
      isOpen_lt hcont_e continuous_const
    have hopen_f : IsOpen {Q : Point | |inner ℝ (Q - S.center) f| < (1 / 2 : ℝ)} :=
      isOpen_lt hcont_f continuous_const
    simpa [U, setOf_and] using hopen_e.inter hopen_f
  have hP_mem_U : P ∈ U := by
    have hnorm : ‖P - S.center‖ < (1 / 2 : ℝ) := by
      simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hP
    have he_bound :
        |inner ℝ (P - S.center) e| ≤ ‖P - S.center‖ * ‖e‖ :=
      abs_real_inner_le_norm (P - S.center) e
    have hf_bound :
        |inner ℝ (P - S.center) f| ≤ ‖P - S.center‖ * ‖f‖ :=
      abs_real_inner_le_norm (P - S.center) f
    dsimp [U]
    constructor
    · nlinarith [he_bound, he_norm]
    · nlinarith [hf_bound, hf_norm]
  exact interior_maximal hU_subset hU_open hP_mem_U

/-- Strict coordinate inequalities put a point in the interior of a concrete
unit square. -/
theorem unit_square_mem_interior_of_abs_inner_lt
    (S : UnitSquare) (P e f : Point)
    (_he_norm : ‖e‖ = (1 : ℝ))
    (_hf_norm : ‖f‖ = (1 : ℝ))
    (_hef : inner ℝ e f = 0)
    (hcarrier :
      S.carrier = {Q : Point | |inner ℝ (Q - S.center) e| ≤ (1 / 2 : ℝ) ∧
        |inner ℝ (Q - S.center) f| ≤ (1 / 2 : ℝ)})
    (he_lt : |inner ℝ (P - S.center) e| < (1 / 2 : ℝ))
    (hf_lt : |inner ℝ (P - S.center) f| < (1 / 2 : ℝ)) :
    P ∈ interior S.carrier := by
  let U : Set Point :=
    {Q : Point | |inner ℝ (Q - S.center) e| < (1 / 2 : ℝ) ∧
      |inner ℝ (Q - S.center) f| < (1 / 2 : ℝ)}
  have hU_subset : U ⊆ S.carrier := by
    intro Q hQ
    rw [hcarrier]
    exact ⟨le_of_lt hQ.1, le_of_lt hQ.2⟩
  have hU_open : IsOpen U := by
    have hcont_e : Continuous fun Q : Point => |inner ℝ (Q - S.center) e| :=
      (Continuous.inner (continuous_id.sub continuous_const) continuous_const).abs
    have hcont_f : Continuous fun Q : Point => |inner ℝ (Q - S.center) f| :=
      (Continuous.inner (continuous_id.sub continuous_const) continuous_const).abs
    have hopen_e : IsOpen {Q : Point | |inner ℝ (Q - S.center) e| < (1 / 2 : ℝ)} :=
      isOpen_lt hcont_e continuous_const
    have hopen_f : IsOpen {Q : Point | |inner ℝ (Q - S.center) f| < (1 / 2 : ℝ)} :=
      isOpen_lt hcont_f continuous_const
    simpa [U, setOf_and] using hopen_e.inter hopen_f
  exact interior_maximal hU_subset hU_open ⟨he_lt, hf_lt⟩

/-- Strict coordinate inequalities put a point in the interior of the fixed
axis-aligned unit square. -/
theorem axisAlignedUnitSquareAtOrigin_mem_interior_of_abs_lt
    (P : Point)
    (hx : |xCoord P| < (1 / 2 : ℝ))
    (hy : |heightAboveXAxis P| < (1 / 2 : ℝ)) :
    P ∈ interior axisAlignedUnitSquareAtOrigin := by
  exact unit_square_mem_interior_of_abs_inner_lt axisAlignedUnitSquare
    P (point 1 0) (point 0 1)
    (by
      have hsq : ‖(point 1 0)‖ ^ 2 = (1 : ℝ) := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp [point]
      have hn : 0 ≤ ‖(point 1 0)‖ := norm_nonneg _
      nlinarith)
    (by
      have hsq : ‖(point 0 1)‖ ^ 2 = (1 : ℝ) := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp [point]
      have hn : 0 ≤ ‖(point 0 1)‖ := norm_nonneg _
      nlinarith)
    (by simp [real_inner_eq_re_inner, PiLp.inner_apply, point])
    (by
      dsimp [axisAlignedUnitSquare]
      ext Q
      simp [axisAlignedUnitSquareAtOrigin, origin, xCoord, heightAboveXAxis,
        real_inner_eq_re_inner, PiLp.inner_apply, point])
    (by
      simpa [axisAlignedUnitSquare, origin, xCoord, real_inner_eq_re_inner,
        PiLp.inner_apply, point, Fin.sum_univ_two]
        using hx)
    (by
      simpa [axisAlignedUnitSquare, origin, heightAboveXAxis, real_inner_eq_re_inner,
        PiLp.inner_apply, point, Fin.sum_univ_two]
        using hy)

/-- A moving square interior cannot touch the relative interior of the fixed
square's right side if the two square interiors are disjoint: perturb the
point slightly left into the fixed square while staying inside the open moving
square interior. -/
theorem no_moving_interior_on_fixed_right_edge_of_disjoint
    (S_A S : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : Disjoint (interior S_A.carrier) (interior S.carrier))
    (P : Point)
    (hP : P ∈ interior S.carrier)
    (hx : xCoord P = (1 / 2 : ℝ))
    (hy : |heightAboveXAxis P| < (1 / 2 : ℝ)) :
    False := by
  rcases Metric.isOpen_iff.mp isOpen_interior P hP with ⟨ε, hεpos, hεball⟩
  let δ : ℝ := min (ε / 2) (1 / 4 : ℝ)
  let P' : Point := point ((1 / 2 : ℝ) - δ) (heightAboveXAxis P)
  have hδpos : 0 < δ := by
    dsimp [δ]
    exact lt_min (by linarith) (by norm_num)
  have hδ_lt_ε : δ < ε := by
    have hδ_le : δ ≤ ε / 2 := min_le_left _ _
    linarith
  have hδ_le_quarter : δ ≤ (1 / 4 : ℝ) := min_le_right _ _
  have hxP' : xCoord P' = (1 / 2 : ℝ) - δ := by
    simp [P', point, xCoord]
  have hyP' : heightAboveXAxis P' = heightAboveXAxis P := by
    simp [P', point, heightAboveXAxis]
  have hP'_fixed : P' ∈ interior axisAlignedUnitSquareAtOrigin := by
    apply axisAlignedUnitSquareAtOrigin_mem_interior_of_abs_lt
    · rw [hxP']
      have hleft : (-(1 / 2 : ℝ)) < (1 / 2 : ℝ) - δ := by linarith
      have hright : (1 / 2 : ℝ) - δ < (1 / 2 : ℝ) := by linarith
      exact abs_lt.mpr ⟨hleft, hright⟩
    · simpa [hyP'] using hy
  have hdist_sq : dist P' P ^ 2 = δ ^ 2 := by
    have hx0 : P 0 = (1 / 2 : ℝ) := by
      simpa [xCoord] using hx
    rw [EuclideanSpace.dist_sq_eq]
    simp [P', point, heightAboveXAxis, hx0, Fin.sum_univ_two,
      Real.dist_eq, sq_abs]
  have hdist : dist P' P = δ := by
    have hdist_nonneg : 0 ≤ dist P' P := dist_nonneg
    have hδ_nonneg : 0 ≤ δ := le_of_lt hδpos
    exact (sq_eq_sq₀ hdist_nonneg hδ_nonneg).mp hdist_sq
  have hP'_ball : P' ∈ Metric.ball P ε := by
    rw [Metric.mem_ball]
    rw [hdist]
    exact hδ_lt_ε
  have hP'_S : P' ∈ interior S.carrier := hεball hP'_ball
  have hP'_A : P' ∈ interior S_A.carrier := by
    simpa [hA.2] using hP'_fixed
  rw [Set.disjoint_left] at hdisj
  exact hdisj hP'_A hP'_S

/-- Top-edge analogue of
`no_moving_interior_on_fixed_right_edge_of_disjoint`. -/
theorem no_moving_interior_on_fixed_top_edge_of_disjoint
    (S_A S : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : Disjoint (interior S_A.carrier) (interior S.carrier))
    (P : Point)
    (hP : P ∈ interior S.carrier)
    (hy : heightAboveXAxis P = (1 / 2 : ℝ))
    (hx : |xCoord P| < (1 / 2 : ℝ)) :
    False := by
  rcases Metric.isOpen_iff.mp isOpen_interior P hP with ⟨ε, hεpos, hεball⟩
  let δ : ℝ := min (ε / 2) (1 / 4 : ℝ)
  let P' : Point := point (xCoord P) ((1 / 2 : ℝ) - δ)
  have hδpos : 0 < δ := by
    dsimp [δ]
    exact lt_min (by linarith) (by norm_num)
  have hδ_lt_ε : δ < ε := by
    have hδ_le : δ ≤ ε / 2 := min_le_left _ _
    linarith
  have hδ_le_quarter : δ ≤ (1 / 4 : ℝ) := min_le_right _ _
  have hxP' : xCoord P' = xCoord P := by
    simp [P', point, xCoord]
  have hyP' : heightAboveXAxis P' = (1 / 2 : ℝ) - δ := by
    simp [P', point, heightAboveXAxis]
  have hP'_fixed : P' ∈ interior axisAlignedUnitSquareAtOrigin := by
    apply axisAlignedUnitSquareAtOrigin_mem_interior_of_abs_lt
    · simpa [hxP'] using hx
    · rw [hyP']
      have hbelow : (1 / 2 : ℝ) - δ < (1 / 2 : ℝ) := by linarith
      have habove : (-(1 / 2 : ℝ)) < (1 / 2 : ℝ) - δ := by linarith
      exact abs_lt.mpr ⟨habove, hbelow⟩
  have hdist_sq : dist P' P ^ 2 = δ ^ 2 := by
    have hy0 : P 1 = (1 / 2 : ℝ) := by
      simpa [heightAboveXAxis] using hy
    rw [EuclideanSpace.dist_sq_eq]
    simp [P', point, xCoord, hy0, Fin.sum_univ_two,
      Real.dist_eq, sq_abs]
  have hdist : dist P' P = δ := by
    have hdist_nonneg : 0 ≤ dist P' P := dist_nonneg
    have hδ_nonneg : 0 ≤ δ := le_of_lt hδpos
    exact (sq_eq_sq₀ hdist_nonneg hδ_nonneg).mp hdist_sq
  have hP'_ball : P' ∈ Metric.ball P ε := by
    rw [Metric.mem_ball]
    rw [hdist]
    exact hδ_lt_ε
  have hP'_S : P' ∈ interior S.carrier := hεball hP'_ball
  have hP'_A : P' ∈ interior S_A.carrier := by
    simpa [hA.2] using hP'_fixed
  rw [Set.disjoint_left] at hdisj
  exact hdisj hP'_A hP'_S

/-- If two concrete unit squares have disjoint interiors, their centers are at
least unit distance apart. -/
theorem disjoint_unit_squares_center_distance_ge_one
    (S T : UnitSquare)
    (hdisj : Disjoint (interior S.carrier) (interior T.carrier)) :
    1 ≤ dist S.center T.center := by
  by_contra hnot
  have hlt : dist S.center T.center < 1 := lt_of_not_ge hnot
  let M : Point := midpoint ℝ S.center T.center
  have hdistS : dist M S.center = (1 / 2 : ℝ) * dist S.center T.center := by
    calc
      dist M S.center = ‖(2 : ℝ)‖⁻¹ * dist S.center T.center := by
        simp [M, dist_midpoint_left]
      _ = (1 / 2 : ℝ) * dist S.center T.center := by
        norm_num
  have hdistT : dist M T.center = (1 / 2 : ℝ) * dist S.center T.center := by
    calc
      dist M T.center = ‖(2 : ℝ)‖⁻¹ * dist S.center T.center := by
        simp [M, dist_midpoint_right]
      _ = (1 / 2 : ℝ) * dist S.center T.center := by
        norm_num
  have hM_ball_S : M ∈ Metric.ball S.center (1 / 2 : ℝ) := by
    rw [Metric.mem_ball]
    rw [hdistS]
    nlinarith
  have hM_ball_T : M ∈ Metric.ball T.center (1 / 2 : ℝ) := by
    rw [Metric.mem_ball]
    rw [hdistT]
    nlinarith
  have hM_S : M ∈ interior S.carrier :=
    ball_subset_unit_square_interior S hM_ball_S
  have hM_T : M ∈ interior T.carrier :=
    ball_subset_unit_square_interior T hM_ball_T
  rw [Set.disjoint_left] at hdisj
  exact hdisj hM_S hM_T

/-- If a concrete square is disjoint from the fixed axis-aligned square, its
center is outside the interior of the fixed rounded-square exclusion zone. -/
theorem center_not_in_axis_aligned_exclusion_of_disjoint
    (S_A S : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : Disjoint (interior S_A.carrier) (interior S.carrier)) :
    ¬ AxisAlignedExclusionInterior S.center := by
  rintro ⟨Q, hQ_fixed, hQ_dist⟩
  have hQ_A : Q ∈ interior S_A.carrier := by
    simpa [hA.2] using hQ_fixed
  have hQ_ball : Q ∈ Metric.ball S.center (1 / 2 : ℝ) := by
    rw [Metric.mem_ball]
    simpa [dist_comm] using hQ_dist
  have hQ_S : Q ∈ interior S.carrier :=
    ball_subset_unit_square_interior S hQ_ball
  rw [Set.disjoint_left] at hdisj
  exact hdisj hQ_A hQ_S

/-- A point in the interior of the fixed square is automatically in the
interior of the rounded-square exclusion zone, using itself as the witness. -/
theorem axisAlignedInterior_subset_exclusionInterior
    (P : Point)
    (hP : P ∈ interior axisAlignedUnitSquareAtOrigin) :
    AxisAlignedExclusionInterior P := by
  refine ⟨P, hP, ?_⟩
  simp

/-- Therefore any point outside the rounded-square exclusion zone is outside
the interior of the fixed square itself. -/
theorem not_axisAlignedExclusionInterior_not_fixedInterior
    (P : Point)
    (hP : ¬ AxisAlignedExclusionInterior P) :
    P ∉ interior axisAlignedUnitSquareAtOrigin := by
  intro hfixed
  exact hP (axisAlignedInterior_subset_exclusionInterior P hfixed)

/-- A point outside the rounded-square exclusion zone cannot be the origin:
equivalently, its coordinate square-sum is positive. -/
theorem coords_sq_sum_pos_of_not_axisAlignedExclusionInterior
    (P : Point)
    (hP : ¬ AxisAlignedExclusionInterior P) :
    0 < xCoord P ^ 2 + heightAboveXAxis P ^ 2 := by
  by_contra hnot
  have hsum_nonpos : xCoord P ^ 2 + heightAboveXAxis P ^ 2 ≤ 0 :=
    le_of_not_gt hnot
  have hx_sq_zero : xCoord P ^ 2 = 0 := by
    apply le_antisymm
    · linarith [sq_nonneg (heightAboveXAxis P)]
    · exact sq_nonneg (xCoord P)
  have hy_sq_zero : heightAboveXAxis P ^ 2 = 0 := by
    apply le_antisymm
    · linarith [sq_nonneg (xCoord P)]
    · exact sq_nonneg (heightAboveXAxis P)
  have hx_zero : xCoord P = 0 := sq_eq_zero_iff.mp hx_sq_zero
  have hy_zero : heightAboveXAxis P = 0 := sq_eq_zero_iff.mp hy_sq_zero
  have hfixed : P ∈ interior axisAlignedUnitSquareAtOrigin :=
    axisAlignedUnitSquareAtOrigin_mem_interior_of_abs_lt P
      (by rw [hx_zero]; norm_num)
      (by rw [hy_zero]; norm_num)
  exact hP (axisAlignedInterior_subset_exclusionInterior P hfixed)

/-- In the first quadrant, points with `0 ≤ y ≤ 1/2` and `x < 1` are still
inside the open rounded-square exclusion zone.  This is the constructive
side-band witness used in the relaxed localization proof. -/
theorem axisAlignedExclusionInterior_of_first_quadrant_right_band
    (P : Point)
    (hx0 : 0 ≤ xCoord P)
    (hx1 : xCoord P < (1 : ℝ))
    (hy0 : 0 ≤ heightAboveXAxis P)
    (hy1 : heightAboveXAxis P ≤ (1 / 2 : ℝ)) :
    AxisAlignedExclusionInterior P := by
  let δ : ℝ := min ((1 - xCoord P) / 4) (1 / 8 : ℝ)
  let Q : Point := point ((1 / 2 : ℝ) - δ) (heightAboveXAxis P - δ)
  have hδpos : 0 < δ := by
    dsimp [δ]
    exact lt_min (by linarith) (by norm_num)
  have hδ_le_gap : δ ≤ (1 - xCoord P) / 4 := min_le_left _ _
  have hδ_le_eighth : δ ≤ (1 / 8 : ℝ) := min_le_right _ _
  have hQx : xCoord Q = (1 / 2 : ℝ) - δ := by
    simp [Q, point, xCoord]
  have hQy : heightAboveXAxis Q = heightAboveXAxis P - δ := by
    simp [Q, point, heightAboveXAxis]
  have hQ_fixed : Q ∈ interior axisAlignedUnitSquareAtOrigin := by
    apply axisAlignedUnitSquareAtOrigin_mem_interior_of_abs_lt
    · rw [hQx]
      exact abs_lt.mpr ⟨by nlinarith [hδ_le_eighth], by linarith⟩
    · rw [hQy]
      exact abs_lt.mpr ⟨by nlinarith [hy0, hδ_le_eighth], by nlinarith [hy1, hδpos]⟩
  have hdist_sq :
      dist P Q ^ 2 =
        (xCoord P - ((1 / 2 : ℝ) - δ)) ^ 2 + δ ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    simp [Q, point, xCoord, heightAboveXAxis, Fin.sum_univ_two,
      Real.dist_eq, sq_abs]
  have hdx_upper : xCoord P - ((1 / 2 : ℝ) - δ) ≤ (1 / 2 : ℝ) - 3 * δ := by
    nlinarith [hδ_le_gap]
  have hdx_lower : -(1 / 2 : ℝ) + δ ≤ xCoord P - ((1 / 2 : ℝ) - δ) := by
    nlinarith [hx0]
  have hdist_sq_lt : dist P Q ^ 2 < (1 / 2 : ℝ) ^ 2 := by
    have hdx_abs : |xCoord P - ((1 / 2 : ℝ) - δ)| ≤ (1 / 2 : ℝ) - δ := by
      rw [abs_le]
      constructor
      · linarith
      · nlinarith [hdx_upper, hδpos]
    have hdx_sq :
        (xCoord P - ((1 / 2 : ℝ) - δ)) ^ 2 ≤ ((1 / 2 : ℝ) - δ) ^ 2 := by
      have hnonneg : 0 ≤ (1 / 2 : ℝ) - δ := by nlinarith [hδ_le_eighth]
      have hdx_abs' :
          |xCoord P - ((1 / 2 : ℝ) - δ)| ≤ |(1 / 2 : ℝ) - δ| := by
        rw [abs_of_nonneg hnonneg]
        exact hdx_abs
      exact sq_le_sq.mpr hdx_abs'
    rw [hdist_sq]
    nlinarith [hdx_sq, hδpos]
  have hdist : dist P Q < (1 / 2 : ℝ) := by
    have hdist_nonneg : 0 ≤ dist P Q := dist_nonneg
    nlinarith
  exact ⟨Q, hQ_fixed, hdist⟩

/-- First-quadrant top-band analogue of
`axisAlignedExclusionInterior_of_first_quadrant_right_band`. -/
theorem axisAlignedExclusionInterior_of_first_quadrant_top_band
    (P : Point)
    (hx0 : 0 ≤ xCoord P)
    (hx1 : xCoord P ≤ (1 / 2 : ℝ))
    (hy0 : 0 ≤ heightAboveXAxis P)
    (hy1 : heightAboveXAxis P < (1 : ℝ)) :
    AxisAlignedExclusionInterior P := by
  let δ : ℝ := min ((1 - heightAboveXAxis P) / 4) (1 / 8 : ℝ)
  let Q : Point := point (xCoord P - δ) ((1 / 2 : ℝ) - δ)
  have hδpos : 0 < δ := by
    dsimp [δ]
    exact lt_min (by linarith) (by norm_num)
  have hδ_le_gap : δ ≤ (1 - heightAboveXAxis P) / 4 := min_le_left _ _
  have hδ_le_eighth : δ ≤ (1 / 8 : ℝ) := min_le_right _ _
  have hQx : xCoord Q = xCoord P - δ := by
    simp [Q, point, xCoord]
  have hQy : heightAboveXAxis Q = (1 / 2 : ℝ) - δ := by
    simp [Q, point, heightAboveXAxis]
  have hQ_fixed : Q ∈ interior axisAlignedUnitSquareAtOrigin := by
    apply axisAlignedUnitSquareAtOrigin_mem_interior_of_abs_lt
    · rw [hQx]
      exact abs_lt.mpr ⟨by nlinarith [hx0, hδ_le_eighth], by nlinarith [hx1, hδpos]⟩
    · rw [hQy]
      exact abs_lt.mpr ⟨by nlinarith [hδ_le_eighth], by linarith⟩
  have hdist_sq :
      dist P Q ^ 2 =
        δ ^ 2 + (heightAboveXAxis P - ((1 / 2 : ℝ) - δ)) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    simp [Q, point, xCoord, heightAboveXAxis, Fin.sum_univ_two,
      Real.dist_eq, sq_abs]
  have hdy_upper :
      heightAboveXAxis P - ((1 / 2 : ℝ) - δ) ≤ (1 / 2 : ℝ) - 3 * δ := by
    nlinarith [hδ_le_gap]
  have hdy_lower :
      -(1 / 2 : ℝ) + δ ≤ heightAboveXAxis P - ((1 / 2 : ℝ) - δ) := by
    nlinarith [hy0]
  have hdist_sq_lt : dist P Q ^ 2 < (1 / 2 : ℝ) ^ 2 := by
    have hdy_abs :
        |heightAboveXAxis P - ((1 / 2 : ℝ) - δ)| ≤ (1 / 2 : ℝ) - δ := by
      rw [abs_le]
      constructor
      · linarith
      · nlinarith [hdy_upper, hδpos]
    have hdy_sq :
        (heightAboveXAxis P - ((1 / 2 : ℝ) - δ)) ^ 2 ≤ ((1 / 2 : ℝ) - δ) ^ 2 := by
      have hnonneg : 0 ≤ (1 / 2 : ℝ) - δ := by nlinarith [hδ_le_eighth]
      have hdy_abs' :
          |heightAboveXAxis P - ((1 / 2 : ℝ) - δ)| ≤ |(1 / 2 : ℝ) - δ| := by
        rw [abs_of_nonneg hnonneg]
        exact hdy_abs
      exact sq_le_sq.mpr hdy_abs'
    rw [hdist_sq]
    nlinarith [hdy_sq, hδpos]
  have hdist : dist P Q < (1 / 2 : ℝ) := by
    have hdist_nonneg : 0 ≤ dist P Q := dist_nonneg
    nlinarith
  exact ⟨Q, hQ_fixed, hdist⟩

/-- Contrapositive side-band form: in the first-quadrant horizontal band,
being outside the rounded-square interior forces the right side-strip
inequality. -/
theorem one_le_xCoord_of_not_axisAlignedExclusionInterior_first_quadrant_right_band
    (P : Point)
    (hP : ¬ AxisAlignedExclusionInterior P)
    (hx0 : 0 ≤ xCoord P)
    (hy0 : 0 ≤ heightAboveXAxis P)
    (hy1 : heightAboveXAxis P ≤ (1 / 2 : ℝ)) :
    1 ≤ xCoord P := by
  by_contra hnot
  exact hP
    (axisAlignedExclusionInterior_of_first_quadrant_right_band
      P hx0 (lt_of_not_ge hnot) hy0 hy1)

/-- Contrapositive top-band form: in the first-quadrant vertical band, being
outside the rounded-square interior forces the top side-strip inequality. -/
theorem one_le_heightAboveXAxis_of_not_axisAlignedExclusionInterior_first_quadrant_top_band
    (P : Point)
    (hP : ¬ AxisAlignedExclusionInterior P)
    (hx0 : 0 ≤ xCoord P)
    (hx1 : xCoord P ≤ (1 / 2 : ℝ))
    (hy0 : 0 ≤ heightAboveXAxis P) :
    1 ≤ heightAboveXAxis P := by
  by_contra hnot
  exact hP
    (axisAlignedExclusionInterior_of_first_quadrant_top_band
      P hx0 hx1 hy0 (lt_of_not_ge hnot))

/-- The northeast corner of the fixed square is a limit point of the open
fixed square. -/
theorem ne_corner_mem_closure_axisAlignedInterior :
    point (1 / 2 : ℝ) (1 / 2 : ℝ) ∈
      closure (interior axisAlignedUnitSquareAtOrigin) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ : ℝ := min (ε / 4) (1 / 8 : ℝ)
  let Q : Point := point ((1 / 2 : ℝ) - δ) ((1 / 2 : ℝ) - δ)
  have hδpos : 0 < δ := by
    dsimp [δ]
    exact lt_min (by linarith) (by norm_num)
  have hδ_le_eps : δ ≤ ε / 4 := min_le_left _ _
  have hδ_le_eighth : δ ≤ (1 / 8 : ℝ) := min_le_right _ _
  have hQ_int : Q ∈ interior axisAlignedUnitSquareAtOrigin := by
    apply axisAlignedUnitSquareAtOrigin_mem_interior_of_abs_lt
    · simp [Q, point, xCoord]
      exact abs_lt.mpr ⟨by nlinarith [hδ_le_eighth], by linarith⟩
    · simp [Q, point, heightAboveXAxis]
      exact abs_lt.mpr ⟨by nlinarith [hδ_le_eighth], by linarith⟩
  have hdist_sq :
      dist (point (1 / 2 : ℝ) (1 / 2 : ℝ)) Q ^ 2 = 2 * δ ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    simp [Q, point, sq_abs]
  have hdist_lt : dist (point (1 / 2 : ℝ) (1 / 2 : ℝ)) Q < ε := by
    have hdist_nonneg : 0 ≤ dist (point (1 / 2 : ℝ) (1 / 2 : ℝ)) Q := dist_nonneg
    have hdist_sq_lt :
        dist (point (1 / 2 : ℝ) (1 / 2 : ℝ)) Q ^ 2 < ε ^ 2 := by
      nlinarith [hdist_sq, hδ_le_eps, hδpos, hε]
    nlinarith
  exact ⟨Q, hQ_int, hdist_lt⟩

/-- First-quadrant corner-band witness: if a point is strictly within radius
`1/2` of the northeast corner, then it lies in the open rounded-square
exclusion zone. -/
theorem axisAlignedExclusionInterior_of_first_quadrant_near_ne_corner
    (P : Point)
    (hnear :
      (xCoord P - (1 / 2 : ℝ)) ^ 2 +
          (heightAboveXAxis P - (1 / 2 : ℝ)) ^ 2 <
        (1 / 2 : ℝ) ^ 2) :
    AxisAlignedExclusionInterior P := by
  let K : Point := point (1 / 2 : ℝ) (1 / 2 : ℝ)
  have hdist_sq :
      dist P K ^ 2 =
        (xCoord P - (1 / 2 : ℝ)) ^ 2 +
          (heightAboveXAxis P - (1 / 2 : ℝ)) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    simp [K, point, xCoord, heightAboveXAxis, Fin.sum_univ_two,
      Real.dist_eq, sq_abs]
  have hK_ball : K ∈ Metric.ball P (1 / 2 : ℝ) := by
    rw [Metric.mem_ball]
    have hdist_nonneg : 0 ≤ dist K P := dist_nonneg
    have hdist_sq' :
        dist K P ^ 2 =
          (xCoord P - (1 / 2 : ℝ)) ^ 2 +
            (heightAboveXAxis P - (1 / 2 : ℝ)) ^ 2 := by
      rw [dist_comm]
      exact hdist_sq
    nlinarith [hdist_sq', hnear]
  have hK_closure :
      K ∈ closure (interior axisAlignedUnitSquareAtOrigin) := by
    simpa [K] using ne_corner_mem_closure_axisAlignedInterior
  rcases (mem_closure_iff.mp hK_closure)
      (Metric.ball P (1 / 2 : ℝ)) Metric.isOpen_ball hK_ball with
    ⟨Q, hQ_ball, hQ_int⟩
  exact ⟨Q, hQ_int, by simpa [Metric.mem_ball, dist_comm] using hQ_ball⟩

/-- Contrapositive corner-band form: in the first-quadrant corner band,
outside the rounded-square interior is exactly the closed `NECornerRegion`
quadratic inequality. -/
theorem neCornerRegion_of_not_axisAlignedExclusionInterior_first_quadrant_corner_band
    (P : Point)
    (hP : ¬ AxisAlignedExclusionInterior P)
    (hx : (1 / 2 : ℝ) ≤ xCoord P)
    (hy : (1 / 2 : ℝ) ≤ heightAboveXAxis P) :
    NECornerRegion P := by
  refine ⟨hx, hy, ?_⟩
  by_contra hnot
  exact hP
    (axisAlignedExclusionInterior_of_first_quadrant_near_ne_corner P
      (lt_of_not_ge hnot))

/-- Point-level first-quadrant classification for centers outside the open
rounded-square exclusion zone. -/
theorem first_quadrant_not_axisAlignedExclusionInterior_feature_cases
    (P : Point)
    (hP : ¬ AxisAlignedExclusionInterior P)
    (hx0 : 0 ≤ xCoord P)
    (hy0 : 0 ≤ heightAboveXAxis P) :
    RightSideStrip P ∨ TopSideStrip P ∨ NECornerRegion P := by
  by_cases hy_le : heightAboveXAxis P ≤ (1 / 2 : ℝ)
  · left
    exact ⟨
      one_le_xCoord_of_not_axisAlignedExclusionInterior_first_quadrant_right_band
        P hP hx0 hy0 hy_le,
      hy0,
      hy_le⟩
  · have hy_half : (1 / 2 : ℝ) ≤ heightAboveXAxis P := by linarith
    by_cases hx_le : xCoord P ≤ (1 / 2 : ℝ)
    · right
      left
      exact ⟨
        hx0,
        hx_le,
        one_le_heightAboveXAxis_of_not_axisAlignedExclusionInterior_first_quadrant_top_band
          P hP hx0 hx_le hy0⟩
    · right
      right
      have hx_half : (1 / 2 : ℝ) ≤ xCoord P := by linarith
      exact neCornerRegion_of_not_axisAlignedExclusionInterior_first_quadrant_corner_band
        P hP hx_half hy_half

/-- Constructor helper: two first-quadrant local features are a local NE
block once their orientation is positive, except for the same-feature pairs
that are ruled out separately in the relaxed classification. -/
theorem localNEBlock_of_feature_cases
    (B C : Point)
    (hpos : 0 < signedDoubleArea origin B C)
    (hB : RightSideStrip B ∨ TopSideStrip B ∨ NECornerRegion B)
    (hC : RightSideStrip C ∨ TopSideStrip C ∨ NECornerRegion C)
    (hnot_RR : ¬ (RightSideStrip B ∧ RightSideStrip C))
    (hnot_TT : ¬ (TopSideStrip B ∧ TopSideStrip C))
    (hnot_NN : ¬ (NECornerRegion B ∧ NECornerRegion C)) :
    LocalNEBlock B C := by
  refine ⟨hpos, ?_⟩
  rcases hB with hBR | hBrest
  · rcases hC with hCR | hCrest
    · exact False.elim (hnot_RR ⟨hBR, hCR⟩)
    · rcases hCrest with hCT | hCN
      · exact Or.inl ⟨hBR, hCT⟩
      · exact Or.inr (Or.inl ⟨hBR, hCN⟩)
  · rcases hBrest with hBT | hBN
    · rcases hC with hCR | hCrest
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hCR, hBT⟩)))
      · rcases hCrest with hCT | hCN
        · exact False.elim (hnot_TT ⟨hBT, hCT⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hCN, hBT⟩))))
    · rcases hC with hCR | hCrest
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hCR, hBN⟩))))
      · rcases hCrest with hCT | hCN
        · exact Or.inr (Or.inr (Or.inl ⟨hBN, hCT⟩))
        · exact False.elim (hnot_NN ⟨hBN, hCN⟩)

/-- Constructor helper for the ray-feature northeast block.  Two ray features
in the right--northeast--top block give a ray-local block once their
orientation is positive, except for the same-feature pairs that are ruled out
separately in the relaxed classification. -/
theorem rayLocalNEBlock_of_feature_cases
    (B C : Point)
    (hpos : 0 < signedDoubleArea origin B C)
    (hB : RightSideFeature B ∨ TopSideFeature B ∨ NECornerRegion B)
    (hC : RightSideFeature C ∨ TopSideFeature C ∨ NECornerRegion C)
    (hnot_RR : ¬ (RightSideFeature B ∧ RightSideFeature C))
    (hnot_TT : ¬ (TopSideFeature B ∧ TopSideFeature C))
    (hnot_NN : ¬ (NECornerRegion B ∧ NECornerRegion C)) :
    RayLocalNEBlock B C := by
  refine ⟨hpos, ?_⟩
  rcases hB with hBR | hBrest
  · rcases hC with hCR | hCrest
    · exact False.elim (hnot_RR ⟨hBR, hCR⟩)
    · rcases hCrest with hCT | hCN
      · exact Or.inl ⟨hBR, hCT⟩
      · exact Or.inr (Or.inl ⟨hBR, hCN⟩)
  · rcases hBrest with hBT | hBN
    · rcases hC with hCR | hCrest
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hCR, hBT⟩)))
      · rcases hCrest with hCT | hCN
        · exact False.elim (hnot_TT ⟨hBT, hCT⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hCN, hBT⟩))))
    · rcases hC with hCR | hCrest
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hCR, hBN⟩))))
      · rcases hCrest with hCT | hCN
        · exact Or.inr (Or.inr (Or.inl ⟨hBN, hCT⟩))
        · exact False.elim (hnot_NN ⟨hBN, hCN⟩)

/-- First-quadrant local block criterion, reducing the relaxed localization
proof to ruling out the three same-feature cases. -/
theorem localNEBlock_of_first_quadrant_not_exclusion
    (B C : Point)
    (hpos : 0 < signedDoubleArea origin B C)
    (hB_out : ¬ AxisAlignedExclusionInterior B)
    (hC_out : ¬ AxisAlignedExclusionInterior C)
    (hBx0 : 0 ≤ xCoord B)
    (hBy0 : 0 ≤ heightAboveXAxis B)
    (hCx0 : 0 ≤ xCoord C)
    (hCy0 : 0 ≤ heightAboveXAxis C)
    (hnot_RR : ¬ (RightSideStrip B ∧ RightSideStrip C))
    (hnot_TT : ¬ (TopSideStrip B ∧ TopSideStrip C))
    (hnot_NN : ¬ (NECornerRegion B ∧ NECornerRegion C)) :
    LocalNEBlock B C := by
  exact localNEBlock_of_feature_cases B C hpos
    (first_quadrant_not_axisAlignedExclusionInterior_feature_cases
      B hB_out hBx0 hBy0)
    (first_quadrant_not_axisAlignedExclusionInterior_feature_cases
      C hC_out hCx0 hCy0)
    hnot_RR hnot_TT hnot_NN

/-- Coordinate expansion of squared distance between two arbitrary points. -/
theorem dist_sq_eq_coords (P Q : Point) :
    dist P Q ^ 2 =
      (xCoord P - xCoord Q) ^ 2 +
        (heightAboveXAxis P - heightAboveXAxis Q) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [xCoord, heightAboveXAxis, Fin.sum_univ_two, Real.dist_eq, sq_abs]

set_option maxHeartbeats 800000 in
-- Projection algebra for the same-side exclusion.  The explicit foot
-- coordinates introduce divisions by the squared side length, so the final
-- determinant identity needs more arithmetic normalization than the default.
/-- Pure coordinate form of the projection argument for same-side feature
pairs.  If the perpendicular foot from the origin to the line through the two
points lies between them and both points have `x ≥ 1`, then the determinant is
at least the side length. -/
theorem same_right_side_projection_det_sq_ge_dist_sq_coords
    (xb yb xc yc : ℝ)
    (hxb : 1 ≤ xb)
    (hxc : 1 ≤ xc)
    (hd2_pos : 0 < (xb - xc) ^ 2 + (yb - yc) ^ 2)
    (hB :
      xb ^ 2 + yb ^ 2 + ((xb - xc) ^ 2 + (yb - yc) ^ 2) ≥
        xc ^ 2 + yc ^ 2)
    (hC :
      xc ^ 2 + yc ^ 2 + ((xb - xc) ^ 2 + (yb - yc) ^ 2) ≥
        xb ^ 2 + yb ^ 2) :
    (xb * yc - yb * xc) ^ 2 ≥
      (xb - xc) ^ 2 + (yb - yc) ^ 2 := by
  let d2 : ℝ := (xb - xc) ^ 2 + (yb - yc) ^ 2
  let dot : ℝ := xb * (xb - xc) + yb * (yb - yc)
  let t : ℝ := dot / d2
  let fx : ℝ := xb - t * (xb - xc)
  let fy : ℝ := yb - t * (yb - yc)
  have hd2_pos' : 0 < d2 := by simpa [d2] using hd2_pos
  have hd2_ne : d2 ≠ 0 := ne_of_gt hd2_pos'
  have hdot_nonneg : 0 ≤ dot := by
    dsimp [dot, d2] at *
    nlinarith [hB]
  have hdot_le_d2 : dot ≤ d2 := by
    dsimp [dot, d2] at *
    nlinarith [hC]
  have ht_nonneg : 0 ≤ t := by
    dsimp [t]
    exact div_nonneg hdot_nonneg hd2_pos'.le
  have ht_le_one : t ≤ 1 := by
    dsimp [t]
    rw [div_le_iff₀ hd2_pos']
    simpa using hdot_le_d2
  have hfx_conv : fx = (1 - t) * xb + t * xc := by
    dsimp [fx]
    ring
  have hfy_conv : fy = (1 - t) * yb + t * yc := by
    dsimp [fy]
    ring
  have hfx_ge_one : 1 ≤ fx := by
    rw [hfx_conv]
    nlinarith
  have hnorm_ge_one : 1 ≤ fx ^ 2 + fy ^ 2 := by
    nlinarith [sq_nonneg fy, sq_nonneg (fx - 1)]
  have hdet_identity :
      (xb * yc - yb * xc) ^ 2 = d2 * (fx ^ 2 + fy ^ 2) := by
    dsimp [fx, fy, t, dot, d2]
    field_simp [hd2_ne]
    ring
  rw [hdet_identity]
  nlinarith

/-- Same right-side feature pairs are already safe in the relaxed problem:
non-obtuseness and center distance at least one force area at least `1/2`. -/
theorem not_relaxed_bad_same_rightSideStrip
    (B C : Point)
    (hB : RightSideStrip B)
    (hC : RightSideStrip C)
    (hdist : 1 ≤ dist B C)
    (hnonobtuse : NonObtuseTriangle origin B C)
    (harea : triangleArea origin B C < (1 / 2 : ℝ)) :
    False := by
  rcases hB with ⟨hBx, _hBy0, _hBy1⟩
  rcases hC with ⟨hCx, _hCy0, _hCy1⟩
  rcases hnonobtuse with ⟨_hA, hBangle, hCangle⟩
  let xb : ℝ := xCoord B
  let yb : ℝ := heightAboveXAxis B
  let xc : ℝ := xCoord C
  let yc : ℝ := heightAboveXAxis C
  have hdist_sq := dist_sq_eq_coords B C
  have hOB := dist_origin_sq B
  have hOC := dist_origin_sq C
  have hdist_sq_ge_one :
      1 ≤ (xb - xc) ^ 2 + (yb - yc) ^ 2 := by
    have hdist_nonneg : 0 ≤ dist B C := dist_nonneg
    dsimp [xb, yb, xc, yc]
    nlinarith [hdist_sq, hdist]
  have hd2_pos :
      0 < (xb - xc) ^ 2 + (yb - yc) ^ 2 := by
    nlinarith [hdist_sq_ge_one]
  have hBcoord :
      xb ^ 2 + yb ^ 2 + ((xb - xc) ^ 2 + (yb - yc) ^ 2) ≥
        xc ^ 2 + yc ^ 2 := by
    dsimp [xb, yb, xc, yc]
    nlinarith [hOB, hOC, hdist_sq, hBangle]
  have hCcoord :
      xc ^ 2 + yc ^ 2 + ((xb - xc) ^ 2 + (yb - yc) ^ 2) ≥
        xb ^ 2 + yb ^ 2 := by
    dsimp [xb, yb, xc, yc]
    nlinarith [hOB, hOC, hdist_sq, hCangle]
  have hdet_sq_ge_dist_sq :
      (xb * yc - yb * xc) ^ 2 ≥
        (xb - xc) ^ 2 + (yb - yc) ^ 2 :=
    same_right_side_projection_det_sq_ge_dist_sq_coords
      xb yb xc yc
      (by simpa [xb] using hBx)
      (by simpa [xc] using hCx)
      hd2_pos hBcoord hCcoord
  have hdet_sq_ge_one : 1 ≤ (xb * yc - yb * xc) ^ 2 := by
    nlinarith
  have hdet_eq :
      signedDoubleArea origin B C = xb * yc - yb * xc := by
    dsimp [xb, yb, xc, yc, signedDoubleArea, origin, xCoord, heightAboveXAxis]
    ring
  have hdet_abs_ge_one : 1 ≤ |signedDoubleArea origin B C| := by
    rw [hdet_eq]
    have habs_sq : 1 ≤ |xb * yc - yb * xc| ^ 2 := by
      simpa [sq_abs] using hdet_sq_ge_one
    have habs_nonneg : 0 ≤ |xb * yc - yb * xc| := abs_nonneg _
    by_contra hnot
    have habs_lt_one : |xb * yc - yb * xc| < 1 := lt_of_not_ge hnot
    have hsquare_lt : |xb * yc - yb * xc| ^ 2 < (1 : ℝ) ^ 2 :=
      (sq_lt_sq₀ habs_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr habs_lt_one
    have hsquare_lt_one : |xb * yc - yb * xc| ^ 2 < 1 := by
      norm_num at hsquare_lt ⊢
      exact hsquare_lt
    linarith
  have harea_ge : (1 / 2 : ℝ) ≤ triangleArea origin B C := by
    rw [triangleArea]
    nlinarith
  linarith

/-- Same full right-side ray-feature pairs are already safe in the relaxed
problem.  The proof only uses the common support inequality `x ≥ 1`, so it
also covers the lower half of the right-side feature. -/
theorem not_relaxed_bad_same_rightSideFeature
    (B C : Point)
    (hB : RightSideFeature B)
    (hC : RightSideFeature C)
    (hdist : 1 ≤ dist B C)
    (hnonobtuse : NonObtuseTriangle origin B C)
    (harea : triangleArea origin B C < (1 / 2 : ℝ)) :
    False := by
  rcases hB with ⟨hBx, _hBy⟩
  rcases hC with ⟨hCx, _hCy⟩
  rcases hnonobtuse with ⟨_hA, hBangle, hCangle⟩
  let xb : ℝ := xCoord B
  let yb : ℝ := heightAboveXAxis B
  let xc : ℝ := xCoord C
  let yc : ℝ := heightAboveXAxis C
  have hdist_sq := dist_sq_eq_coords B C
  have hOB := dist_origin_sq B
  have hOC := dist_origin_sq C
  have hdist_sq_ge_one :
      1 ≤ (xb - xc) ^ 2 + (yb - yc) ^ 2 := by
    have hdist_nonneg : 0 ≤ dist B C := dist_nonneg
    dsimp [xb, yb, xc, yc]
    nlinarith [hdist_sq, hdist]
  have hd2_pos :
      0 < (xb - xc) ^ 2 + (yb - yc) ^ 2 := by
    nlinarith [hdist_sq_ge_one]
  have hBcoord :
      xb ^ 2 + yb ^ 2 + ((xb - xc) ^ 2 + (yb - yc) ^ 2) ≥
        xc ^ 2 + yc ^ 2 := by
    dsimp [xb, yb, xc, yc]
    nlinarith [hOB, hOC, hdist_sq, hBangle]
  have hCcoord :
      xc ^ 2 + yc ^ 2 + ((xb - xc) ^ 2 + (yb - yc) ^ 2) ≥
        xb ^ 2 + yb ^ 2 := by
    dsimp [xb, yb, xc, yc]
    nlinarith [hOB, hOC, hdist_sq, hCangle]
  have hdet_sq_ge_dist_sq :
      (xb * yc - yb * xc) ^ 2 ≥
        (xb - xc) ^ 2 + (yb - yc) ^ 2 :=
    same_right_side_projection_det_sq_ge_dist_sq_coords
      xb yb xc yc
      (by simpa [xb] using hBx)
      (by simpa [xc] using hCx)
      hd2_pos hBcoord hCcoord
  have hdet_sq_ge_one : 1 ≤ (xb * yc - yb * xc) ^ 2 := by
    nlinarith
  have hdet_eq :
      signedDoubleArea origin B C = xb * yc - yb * xc := by
    dsimp [xb, yb, xc, yc, signedDoubleArea, origin, xCoord, heightAboveXAxis]
    ring
  have hdet_abs_ge_one : 1 ≤ |signedDoubleArea origin B C| := by
    rw [hdet_eq]
    have habs_sq : 1 ≤ |xb * yc - yb * xc| ^ 2 := by
      simpa [sq_abs] using hdet_sq_ge_one
    have habs_nonneg : 0 ≤ |xb * yc - yb * xc| := abs_nonneg _
    by_contra hnot
    have habs_lt_one : |xb * yc - yb * xc| < 1 := lt_of_not_ge hnot
    have hsquare_lt : |xb * yc - yb * xc| ^ 2 < (1 : ℝ) ^ 2 :=
      (sq_lt_sq₀ habs_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr habs_lt_one
    have hsquare_lt_one : |xb * yc - yb * xc| ^ 2 < 1 := by
      norm_num at hsquare_lt ⊢
      exact hsquare_lt
    linarith
  have harea_ge : (1 / 2 : ℝ) ≤ triangleArea origin B C := by
    rw [triangleArea]
    nlinarith
  linarith

/-- Same top-side feature pairs are already safe in the relaxed problem.  This
is the coordinate-swapped analogue of
`not_relaxed_bad_same_rightSideStrip`. -/
theorem not_relaxed_bad_same_topSideStrip
    (B C : Point)
    (hB : TopSideStrip B)
    (hC : TopSideStrip C)
    (hdist : 1 ≤ dist B C)
    (hnonobtuse : NonObtuseTriangle origin B C)
    (harea : triangleArea origin B C < (1 / 2 : ℝ)) :
    False := by
  rcases hB with ⟨_hBx0, _hBx1, hBy⟩
  rcases hC with ⟨_hCx0, _hCx1, hCy⟩
  rcases hnonobtuse with ⟨_hA, hBangle, hCangle⟩
  let xb : ℝ := xCoord B
  let yb : ℝ := heightAboveXAxis B
  let xc : ℝ := xCoord C
  let yc : ℝ := heightAboveXAxis C
  have hdist_sq := dist_sq_eq_coords B C
  have hOB := dist_origin_sq B
  have hOC := dist_origin_sq C
  have hdist_sq_ge_one :
      1 ≤ (yb - yc) ^ 2 + (xb - xc) ^ 2 := by
    have hdist_nonneg : 0 ≤ dist B C := dist_nonneg
    dsimp [xb, yb, xc, yc]
    nlinarith [hdist_sq, hdist]
  have hd2_pos :
      0 < (yb - yc) ^ 2 + (xb - xc) ^ 2 := by
    nlinarith [hdist_sq_ge_one]
  have hBcoord :
      yb ^ 2 + xb ^ 2 + ((yb - yc) ^ 2 + (xb - xc) ^ 2) ≥
        yc ^ 2 + xc ^ 2 := by
    dsimp [xb, yb, xc, yc]
    nlinarith [hOB, hOC, hdist_sq, hBangle]
  have hCcoord :
      yc ^ 2 + xc ^ 2 + ((yb - yc) ^ 2 + (xb - xc) ^ 2) ≥
        yb ^ 2 + xb ^ 2 := by
    dsimp [xb, yb, xc, yc]
    nlinarith [hOB, hOC, hdist_sq, hCangle]
  have hdet_sq_ge_dist_sq :
      (yb * xc - xb * yc) ^ 2 ≥
        (yb - yc) ^ 2 + (xb - xc) ^ 2 :=
    same_right_side_projection_det_sq_ge_dist_sq_coords
      yb xb yc xc
      (by simpa [yb] using hBy)
      (by simpa [yc] using hCy)
      hd2_pos hBcoord hCcoord
  have hdet_sq_ge_one : 1 ≤ (yb * xc - xb * yc) ^ 2 := by
    nlinarith
  have hdet_eq :
      signedDoubleArea origin B C = -(yb * xc - xb * yc) := by
    dsimp [xb, yb, xc, yc, signedDoubleArea, origin, xCoord, heightAboveXAxis]
    ring
  have hdet_abs_ge_one : 1 ≤ |signedDoubleArea origin B C| := by
    rw [hdet_eq, abs_neg]
    have habs_sq : 1 ≤ |yb * xc - xb * yc| ^ 2 := by
      simpa [sq_abs] using hdet_sq_ge_one
    have habs_nonneg : 0 ≤ |yb * xc - xb * yc| := abs_nonneg _
    by_contra hnot
    have habs_lt_one : |yb * xc - xb * yc| < 1 := lt_of_not_ge hnot
    have hsquare_lt : |yb * xc - xb * yc| ^ 2 < (1 : ℝ) ^ 2 :=
      (sq_lt_sq₀ habs_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr habs_lt_one
    have hsquare_lt_one : |yb * xc - xb * yc| ^ 2 < 1 := by
      norm_num at hsquare_lt ⊢
      exact hsquare_lt
    linarith
  have harea_ge : (1 / 2 : ℝ) ≤ triangleArea origin B C := by
    rw [triangleArea]
    nlinarith
  linarith

/-- Same full top-side ray-feature pairs are already safe in the relaxed
problem.  This is the coordinate-swapped analogue of
`not_relaxed_bad_same_rightSideFeature`. -/
theorem not_relaxed_bad_same_topSideFeature
    (B C : Point)
    (hB : TopSideFeature B)
    (hC : TopSideFeature C)
    (hdist : 1 ≤ dist B C)
    (hnonobtuse : NonObtuseTriangle origin B C)
    (harea : triangleArea origin B C < (1 / 2 : ℝ)) :
    False := by
  rcases hB with ⟨_hBx, hBy⟩
  rcases hC with ⟨_hCx, hCy⟩
  rcases hnonobtuse with ⟨_hA, hBangle, hCangle⟩
  let xb : ℝ := xCoord B
  let yb : ℝ := heightAboveXAxis B
  let xc : ℝ := xCoord C
  let yc : ℝ := heightAboveXAxis C
  have hdist_sq := dist_sq_eq_coords B C
  have hOB := dist_origin_sq B
  have hOC := dist_origin_sq C
  have hdist_sq_ge_one :
      1 ≤ (yb - yc) ^ 2 + (xb - xc) ^ 2 := by
    have hdist_nonneg : 0 ≤ dist B C := dist_nonneg
    dsimp [xb, yb, xc, yc]
    nlinarith [hdist_sq, hdist]
  have hd2_pos :
      0 < (yb - yc) ^ 2 + (xb - xc) ^ 2 := by
    nlinarith [hdist_sq_ge_one]
  have hBcoord :
      yb ^ 2 + xb ^ 2 + ((yb - yc) ^ 2 + (xb - xc) ^ 2) ≥
        yc ^ 2 + xc ^ 2 := by
    dsimp [xb, yb, xc, yc]
    nlinarith [hOB, hOC, hdist_sq, hBangle]
  have hCcoord :
      yc ^ 2 + xc ^ 2 + ((yb - yc) ^ 2 + (xb - xc) ^ 2) ≥
        yb ^ 2 + xb ^ 2 := by
    dsimp [xb, yb, xc, yc]
    nlinarith [hOB, hOC, hdist_sq, hCangle]
  have hdet_sq_ge_dist_sq :
      (yb * xc - xb * yc) ^ 2 ≥
        (yb - yc) ^ 2 + (xb - xc) ^ 2 :=
    same_right_side_projection_det_sq_ge_dist_sq_coords
      yb xb yc xc
      (by simpa [yb] using hBy)
      (by simpa [yc] using hCy)
      hd2_pos hBcoord hCcoord
  have hdet_sq_ge_one : 1 ≤ (yb * xc - xb * yc) ^ 2 := by
    nlinarith
  have hdet_eq :
      signedDoubleArea origin B C = -(yb * xc - xb * yc) := by
    dsimp [xb, yb, xc, yc, signedDoubleArea, origin, xCoord, heightAboveXAxis]
    ring
  have hdet_abs_ge_one : 1 ≤ |signedDoubleArea origin B C| := by
    rw [hdet_eq, abs_neg]
    have habs_sq : 1 ≤ |yb * xc - xb * yc| ^ 2 := by
      simpa [sq_abs] using hdet_sq_ge_one
    have habs_nonneg : 0 ≤ |yb * xc - xb * yc| := abs_nonneg _
    by_contra hnot
    have habs_lt_one : |yb * xc - xb * yc| < 1 := lt_of_not_ge hnot
    have hsquare_lt : |yb * xc - xb * yc| ^ 2 < (1 : ℝ) ^ 2 :=
      (sq_lt_sq₀ habs_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr habs_lt_one
    have hsquare_lt_one : |yb * xc - xb * yc| ^ 2 < 1 := by
      norm_num at hsquare_lt ⊢
      exact hsquare_lt
    linarith
  have harea_ge : (1 / 2 : ℝ) ≤ triangleArea origin B C := by
    rw [triangleArea]
    nlinarith
  linarith

/-- The northeast corner region lies in the half-plane `x + y ≥ 3/2`. -/
theorem neCornerRegion_sum_ge_three_halves
    (P : Point)
    (hP : NECornerRegion P) :
    (3 / 2 : ℝ) ≤ xCoord P + heightAboveXAxis P := by
  rcases hP with ⟨hx, hy, hrad⟩
  by_contra hnot
  have hsum_lt : xCoord P + heightAboveXAxis P < (3 / 2 : ℝ) := lt_of_not_ge hnot
  let u : ℝ := xCoord P - (1 / 2 : ℝ)
  let v : ℝ := heightAboveXAxis P - (1 / 2 : ℝ)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hv0 : 0 ≤ v := by dsimp [v]; linarith
  have hsum_uv : u + v < (1 / 2 : ℝ) := by
    dsimp [u, v]
    linarith
  have hsquares_le : u ^ 2 + v ^ 2 ≤ (u + v) ^ 2 := by
    nlinarith [hu0, hv0]
  have hsquares_lt : u ^ 2 + v ^ 2 < (1 / 2 : ℝ) ^ 2 := by
    have hsum_nonneg : 0 ≤ u + v := by nlinarith
    have hsum_sq_lt : (u + v) ^ 2 < (1 / 2 : ℝ) ^ 2 :=
      (sq_lt_sq₀ hsum_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr hsum_uv
    nlinarith
  dsimp [u, v] at hsquares_lt
  nlinarith

set_option maxHeartbeats 800000 in
-- Same-corner projection algebra is the same foot-of-perpendicular
-- calculation as the same-side case, with the supporting linear functional
-- `x + y` instead of `x`.
/-- Pure coordinate form of the same northeast-corner exclusion.  If the
perpendicular foot from the origin lies between the two points and both points
satisfy `x + y ≥ 3/2`, then the determinant is larger than the side length. -/
theorem same_ne_corner_projection_det_sq_ge_dist_sq_coords
    (xb yb xc yc : ℝ)
    (hBsum : (3 / 2 : ℝ) ≤ xb + yb)
    (hCsum : (3 / 2 : ℝ) ≤ xc + yc)
    (hd2_pos : 0 < (xb - xc) ^ 2 + (yb - yc) ^ 2)
    (hB :
      xb ^ 2 + yb ^ 2 + ((xb - xc) ^ 2 + (yb - yc) ^ 2) ≥
        xc ^ 2 + yc ^ 2)
    (hC :
      xc ^ 2 + yc ^ 2 + ((xb - xc) ^ 2 + (yb - yc) ^ 2) ≥
        xb ^ 2 + yb ^ 2) :
    (xb * yc - yb * xc) ^ 2 ≥
      (9 / 8 : ℝ) * ((xb - xc) ^ 2 + (yb - yc) ^ 2) := by
  let d2 : ℝ := (xb - xc) ^ 2 + (yb - yc) ^ 2
  let dot : ℝ := xb * (xb - xc) + yb * (yb - yc)
  let t : ℝ := dot / d2
  let fx : ℝ := xb - t * (xb - xc)
  let fy : ℝ := yb - t * (yb - yc)
  have hd2_pos' : 0 < d2 := by simpa [d2] using hd2_pos
  have hd2_ne : d2 ≠ 0 := ne_of_gt hd2_pos'
  have hdot_nonneg : 0 ≤ dot := by
    dsimp [dot, d2] at *
    nlinarith [hB]
  have hdot_le_d2 : dot ≤ d2 := by
    dsimp [dot, d2] at *
    nlinarith [hC]
  have ht_nonneg : 0 ≤ t := by
    dsimp [t]
    exact div_nonneg hdot_nonneg hd2_pos'.le
  have ht_le_one : t ≤ 1 := by
    dsimp [t]
    rw [div_le_iff₀ hd2_pos']
    simpa using hdot_le_d2
  have hfx_conv : fx = (1 - t) * xb + t * xc := by
    dsimp [fx]
    ring
  have hfy_conv : fy = (1 - t) * yb + t * yc := by
    dsimp [fy]
    ring
  have hsum_ge : (3 / 2 : ℝ) ≤ fx + fy := by
    rw [hfx_conv, hfy_conv]
    nlinarith
  have hnorm_ge : (9 / 8 : ℝ) ≤ fx ^ 2 + fy ^ 2 := by
    have hcs : (fx + fy) ^ 2 ≤ 2 * (fx ^ 2 + fy ^ 2) := by nlinarith [sq_nonneg (fx - fy)]
    have hsum_sq : (9 / 4 : ℝ) ≤ (fx + fy) ^ 2 := by
      have hsum_nonneg : 0 ≤ fx + fy := by nlinarith
      have htarget_nonneg : 0 ≤ (3 / 2 : ℝ) := by norm_num
      have h := (sq_le_sq₀ htarget_nonneg hsum_nonneg).mpr hsum_ge
      norm_num at h ⊢
      exact h
    nlinarith
  have hdet_identity :
      (xb * yc - yb * xc) ^ 2 = d2 * (fx ^ 2 + fy ^ 2) := by
    dsimp [fx, fy, t, dot, d2]
    field_simp [hd2_ne]
    ring
  rw [hdet_identity]
  nlinarith

/-- Same northeast-corner feature pairs are already safe in the relaxed
problem. -/
theorem not_relaxed_bad_same_neCornerRegion
    (B C : Point)
    (hB : NECornerRegion B)
    (hC : NECornerRegion C)
    (hdist : 1 ≤ dist B C)
    (hnonobtuse : NonObtuseTriangle origin B C)
    (harea : triangleArea origin B C < (1 / 2 : ℝ)) :
    False := by
  rcases hnonobtuse with ⟨_hA, hBangle, hCangle⟩
  let xb : ℝ := xCoord B
  let yb : ℝ := heightAboveXAxis B
  let xc : ℝ := xCoord C
  let yc : ℝ := heightAboveXAxis C
  have hBsum : (3 / 2 : ℝ) ≤ xb + yb := by
    simpa [xb, yb] using neCornerRegion_sum_ge_three_halves B hB
  have hCsum : (3 / 2 : ℝ) ≤ xc + yc := by
    simpa [xc, yc] using neCornerRegion_sum_ge_three_halves C hC
  have hdist_sq := dist_sq_eq_coords B C
  have hOB := dist_origin_sq B
  have hOC := dist_origin_sq C
  have hdist_sq_ge_one :
      1 ≤ (xb - xc) ^ 2 + (yb - yc) ^ 2 := by
    have hdist_nonneg : 0 ≤ dist B C := dist_nonneg
    dsimp [xb, yb, xc, yc]
    nlinarith [hdist_sq, hdist]
  have hd2_pos :
      0 < (xb - xc) ^ 2 + (yb - yc) ^ 2 := by
    nlinarith [hdist_sq_ge_one]
  have hBcoord :
      xb ^ 2 + yb ^ 2 + ((xb - xc) ^ 2 + (yb - yc) ^ 2) ≥
        xc ^ 2 + yc ^ 2 := by
    dsimp [xb, yb, xc, yc]
    nlinarith [hOB, hOC, hdist_sq, hBangle]
  have hCcoord :
      xc ^ 2 + yc ^ 2 + ((xb - xc) ^ 2 + (yb - yc) ^ 2) ≥
        xb ^ 2 + yb ^ 2 := by
    dsimp [xb, yb, xc, yc]
    nlinarith [hOB, hOC, hdist_sq, hCangle]
  have hdet_sq_ge :
      (xb * yc - yb * xc) ^ 2 ≥
        (9 / 8 : ℝ) * ((xb - xc) ^ 2 + (yb - yc) ^ 2) :=
    same_ne_corner_projection_det_sq_ge_dist_sq_coords
      xb yb xc yc hBsum hCsum hd2_pos hBcoord hCcoord
  have hdet_sq_gt_one : (1 : ℝ) < (xb * yc - yb * xc) ^ 2 := by
    nlinarith
  have hdet_eq :
      signedDoubleArea origin B C = xb * yc - yb * xc := by
    dsimp [xb, yb, xc, yc, signedDoubleArea, origin, xCoord, heightAboveXAxis]
    ring
  have hdet_abs_gt_one : 1 < |signedDoubleArea origin B C| := by
    rw [hdet_eq]
    have habs_sq_gt : (1 : ℝ) < |xb * yc - yb * xc| ^ 2 := by
      simpa [sq_abs] using hdet_sq_gt_one
    have habs_nonneg : 0 ≤ |xb * yc - yb * xc| := abs_nonneg _
    by_contra hnot
    have habs_le_one : |xb * yc - yb * xc| ≤ 1 := le_of_not_gt hnot
    have hsquare_le : |xb * yc - yb * xc| ^ 2 ≤ (1 : ℝ) ^ 2 :=
      (sq_le_sq₀ habs_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr habs_le_one
    have hsquare_le_one : |xb * yc - yb * xc| ^ 2 ≤ 1 := by
      norm_num at hsquare_le ⊢
      exact hsquare_le
    linarith
  have harea_gt : (1 / 2 : ℝ) < triangleArea origin B C := by
    rw [triangleArea]
    nlinarith
  linarith

/-- Algebra for two curved corners adjacent to the same side.  If
`B = (x,y)` is in the northeast corner cone and `C = (-v,u)` is in the
northwest corner cone, then the determinant is already at least one. -/
theorem adjacent_top_corners_det_ge_one_coords
    (x y u v : ℝ)
    (hx : (1 / 2 : ℝ) ≤ x)
    (hy : (1 / 2 : ℝ) ≤ y)
    (hxy : (3 / 2 : ℝ) ≤ x + y)
    (hu : (1 / 2 : ℝ) ≤ u)
    (hv : (1 / 2 : ℝ) ≤ v)
    (huv : (3 / 2 : ℝ) ≤ u + v) :
    1 ≤ x * u + y * v := by
  let p : ℝ := x - (1 / 2 : ℝ)
  let q : ℝ := y - (1 / 2 : ℝ)
  let r : ℝ := u - (1 / 2 : ℝ)
  let s : ℝ := v - (1 / 2 : ℝ)
  have hp : 0 ≤ p := by dsimp [p]; linarith
  have hq : 0 ≤ q := by dsimp [q]; linarith
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hs : 0 ≤ s := by dsimp [s]; linarith
  have hpq : (1 / 2 : ℝ) ≤ p + q := by dsimp [p, q]; linarith
  have hrs : (1 / 2 : ℝ) ≤ r + s := by dsimp [r, s]; linarith
  have hnonneg_pr : 0 ≤ p * r := mul_nonneg hp hr
  have hnonneg_qs : 0 ≤ q * s := mul_nonneg hq hs
  have hdecomp :
      x * u + y * v =
        (1 / 2 : ℝ) + (p + q + r + s) / 2 + p * r + q * s := by
    dsimp [p, q, r, s]
    ring
  rw [hdecomp]
  nlinarith

/-- The adjacent northeast/northwest corner pair is already safe in the
relaxed problem: its doubled area is at least one. -/
theorem not_relaxed_bad_adjacent_ne_nwCornerRegion
    (B C : Point)
    (hB : NECornerRegion B)
    (hC : NECornerRegion (rotate270 C))
    (harea : triangleArea origin B C < (1 / 2 : ℝ)) :
    False := by
  let x : ℝ := xCoord B
  let y : ℝ := heightAboveXAxis B
  let u : ℝ := xCoord (rotate270 C)
  let v : ℝ := heightAboveXAxis (rotate270 C)
  have hB' := hB
  have hC' := hC
  rcases hB with ⟨hx, hy, _hcornerB⟩
  rcases hC with ⟨hu, hv, _hcornerC⟩
  have hxy : (3 / 2 : ℝ) ≤ x + y := by
    simpa [x, y] using neCornerRegion_sum_ge_three_halves B hB'
  have huv : (3 / 2 : ℝ) ≤ u + v := by
    simpa [u, v] using neCornerRegion_sum_ge_three_halves (rotate270 C) hC'
  have hdet_ge :
      1 ≤ x * u + y * v :=
    adjacent_top_corners_det_ge_one_coords x y u v
      (by simpa [x] using hx)
      (by simpa [y] using hy)
      hxy
      (by simpa [u] using hu)
      (by simpa [v] using hv)
      huv
  have hdet_eq :
      signedDoubleArea origin B C = x * u + y * v := by
    dsimp [x, y, u, v, signedDoubleArea, origin, xCoord, heightAboveXAxis,
      rotate270, point]
    ring
  have harea_ge : (1 / 2 : ℝ) ≤ triangleArea origin B C := by
    rw [triangleArea, hdet_eq]
    have hnonneg : 0 ≤ x * u + y * v := by linarith
    rw [abs_of_nonneg hnonneg]
    nlinarith
  linarith

/-- The adjacent northeast/southeast corner pair is already safe in the
relaxed problem.  This is the rotated-swapped form of
`not_relaxed_bad_adjacent_ne_nwCornerRegion`. -/
theorem not_relaxed_bad_adjacent_ne_seCornerRegion
    (B C : Point)
    (hB : NECornerRegion B)
    (hC : NECornerRegion (rotate90 C))
    (harea : triangleArea origin B C < (1 / 2 : ℝ)) :
    False := by
  have harea' :
      triangleArea origin (rotate90 C) (rotate90 B) < (1 / 2 : ℝ) := by
    rw [triangleArea_origin_rotate90 C B]
    rwa [← triangleArea_swap origin C B]
  exact not_relaxed_bad_adjacent_ne_nwCornerRegion
    (rotate90 C) (rotate90 B) hC
    (by simpa [rotate270_rotate90] using hB)
    harea'

/-- The adjacent northwest/southwest corner pair is already safe in the
relaxed problem. -/
theorem not_relaxed_bad_adjacent_nw_swCornerRegion
    (B C : Point)
    (hB : NECornerRegion (rotate270 B))
    (hC : NECornerRegion (rotate180 C))
    (harea : triangleArea origin B C < (1 / 2 : ℝ)) :
    False := by
  have harea' :
      triangleArea origin (rotate270 B) (rotate270 C) < (1 / 2 : ℝ) := by
    rwa [triangleArea_origin_rotate270 B C]
  exact not_relaxed_bad_adjacent_ne_nwCornerRegion
    (rotate270 B) (rotate270 C) hB
    (by
      simpa [rotate270, rotate180, point, xCoord, heightAboveXAxis] using hC)
    harea'

/-- Coordinate estimate for the nonlocal lower-side/northeast-corner feature
pair.  If `B = (x,-r)` is on the lower side feature with `x ≥ 0` and
`C = (u,v)` is in the northeast corner support region, nonnegative dot product
already forces the determinant to be at least one. -/
theorem bottom_side_ne_corner_det_ge_one_of_dot_nonneg_coords
    (x r u v : ℝ)
    (hx0 : 0 ≤ x)
    (hxhalf : x ≤ (1 / 2 : ℝ))
    (hr : 1 ≤ r)
    (hu : (1 / 2 : ℝ) ≤ u)
    (hv : (1 / 2 : ℝ) ≤ v)
    (huv : (3 / 2 : ℝ) ≤ u + v)
    (hdot : 0 ≤ x * u - r * v) :
    1 ≤ x * v + r * u := by
  by_cases hu1 : 1 ≤ u
  · have hxv_nonneg : 0 ≤ x * v := mul_nonneg hx0 (by linarith)
    have hru_ge_one : 1 ≤ r * u := by nlinarith
    nlinarith
  · have hu_lt_one : u < 1 := lt_of_not_ge hu1
    have hv_nonneg : 0 ≤ v := by linarith
    have hrv_ge_v : v ≤ r * v := by nlinarith
    have hv_le_xu : v ≤ x * u := by nlinarith
    have hxu_lt_half : x * u < (1 / 2 : ℝ) := by nlinarith
    linarith

/-- A lower-side feature point and a northeast-corner point in the right
half-plane are already safe in the relaxed problem once the origin angle is
non-obtuse. -/
theorem not_relaxed_bad_bottom_side_neCornerRegion
    (B C : Point)
    (hBx0 : 0 ≤ xCoord B)
    (hB : RightSideFeature (rotate90 B))
    (hC : NECornerRegion C)
    (hdot_nonneg :
      0 ≤ xCoord B * xCoord C + heightAboveXAxis B * heightAboveXAxis C)
    (harea : triangleArea origin B C < (1 / 2 : ℝ)) :
    False := by
  let x : ℝ := xCoord B
  let r : ℝ := -heightAboveXAxis B
  let u : ℝ := xCoord C
  let v : ℝ := heightAboveXAxis C
  rcases hB with ⟨hBside, hBabs⟩
  rcases hC with ⟨hCu, hCv, hCcorner⟩
  have hxhalf : x ≤ (1 / 2 : ℝ) := by
    have h := (abs_le.mp hBabs).2
    simpa [x, heightAboveXAxis_rotate90] using h
  have hr : 1 ≤ r := by
    simpa [r, xCoord_rotate90] using hBside
  have huv : (3 / 2 : ℝ) ≤ u + v := by
    simpa [u, v] using neCornerRegion_sum_ge_three_halves C
      ⟨hCu, hCv, hCcorner⟩
  have hdet_ge :
      1 ≤ x * v + r * u :=
    bottom_side_ne_corner_det_ge_one_of_dot_nonneg_coords
      x r u v
      (by simpa [x] using hBx0)
      hxhalf
      hr
      (by simpa [u] using hCu)
      (by simpa [v] using hCv)
      huv
      (by
        dsimp [x, r, u, v]
        nlinarith [hdot_nonneg])
  have hdet_eq :
      signedDoubleArea origin B C = x * v + r * u := by
    dsimp [x, r, u, v, signedDoubleArea, origin, xCoord, heightAboveXAxis]
    ring
  have harea_ge : (1 / 2 : ℝ) ≤ triangleArea origin B C := by
    rw [triangleArea, hdet_eq]
    have hdet_nonneg : 0 ≤ x * v + r * u := by linarith
    rw [abs_of_nonneg hdet_nonneg]
    nlinarith
  linarith

/-- The symmetric nonlocal southeast-corner/top-side feature pair is also
already safe in the relaxed problem when the dot product is nonnegative. -/
theorem not_relaxed_bad_seCornerRegion_top_side
    (B C : Point)
    (hB : NECornerRegion (rotate90 B))
    (hCx0 : 0 ≤ xCoord C)
    (hC : TopSideFeature C)
    (hdot_nonneg :
      0 ≤ xCoord B * xCoord C + heightAboveXAxis B * heightAboveXAxis C)
    (harea : triangleArea origin B C < (1 / 2 : ℝ)) :
    False := by
  let x : ℝ := xCoord C
  let r : ℝ := heightAboveXAxis C
  let u : ℝ := xCoord B
  let v : ℝ := -heightAboveXAxis B
  rcases hB with ⟨hBv, hBu, hBcorner⟩
  rcases hC with ⟨hCabs, hCr⟩
  have hxhalf : x ≤ (1 / 2 : ℝ) := by
    exact (abs_le.mp hCabs).2
  have huv : (3 / 2 : ℝ) ≤ u + v := by
    have hsum :=
      neCornerRegion_sum_ge_three_halves (rotate90 B)
        ⟨hBv, hBu, hBcorner⟩
    dsimp [u, v]
    simpa [xCoord_rotate90, heightAboveXAxis_rotate90, add_comm] using hsum
  have hdet_ge :
      1 ≤ x * v + r * u :=
    bottom_side_ne_corner_det_ge_one_of_dot_nonneg_coords
      x r u v
      (by simpa [x] using hCx0)
      hxhalf
      (by simpa [r] using hCr)
      (by simpa [u, heightAboveXAxis_rotate90] using hBu)
      (by simpa [v, xCoord_rotate90] using hBv)
      huv
      (by
        dsimp [x, r, u, v]
        nlinarith [hdot_nonneg])
  have hdet_eq :
      signedDoubleArea origin B C = x * v + r * u := by
    dsimp [x, r, u, v, signedDoubleArea, origin, xCoord, heightAboveXAxis]
    ring
  have harea_ge : (1 / 2 : ℝ) ≤ triangleArea origin B C := by
    rw [triangleArea, hdet_eq]
    have hdet_nonneg : 0 ≤ x * v + r * u := by linarith
    rw [abs_of_nonneg hdet_nonneg]
    nlinarith
  linarith

/-- First-quadrant local block criterion after the same straight-side pairs
have been ruled out by the projection argument. -/
theorem localNEBlock_of_first_quadrant_relaxed_bad
    (B C : Point)
    (hbad : RelaxedStrictBadPair B C)
    (hpos : 0 < signedDoubleArea origin B C)
    (hBx0 : 0 ≤ xCoord B)
    (hBy0 : 0 ≤ heightAboveXAxis B)
    (hCx0 : 0 ≤ xCoord C)
    (hCy0 : 0 ≤ heightAboveXAxis C) :
    LocalNEBlock B C := by
  rcases hbad with ⟨hB_out, hC_out, hdist, hnonobtuse, harea⟩
  exact localNEBlock_of_first_quadrant_not_exclusion B C hpos
    hB_out hC_out hBx0 hBy0 hCx0 hCy0
    (by
      intro hRR
      exact not_relaxed_bad_same_rightSideStrip B C
        hRR.1 hRR.2 hdist hnonobtuse harea)
    (by
      intro hTT
      exact not_relaxed_bad_same_topSideStrip B C
        hTT.1 hTT.2 hdist hnonobtuse harea)
    (by
      intro hNN
      exact not_relaxed_bad_same_neCornerRegion B C
        hNN.1 hNN.2 hdist hnonobtuse harea)

/-- First-quadrant relaxed bad pairs are ray-local in the northeast block. -/
theorem rayLocalNEBlock_of_first_quadrant_relaxed_bad
    (B C : Point)
    (hbad : RelaxedStrictBadPair B C)
    (hpos : 0 < signedDoubleArea origin B C)
    (hBx0 : 0 ≤ xCoord B)
    (hBy0 : 0 ≤ heightAboveXAxis B)
    (hCx0 : 0 ≤ xCoord C)
    (hCy0 : 0 ≤ heightAboveXAxis C) :
    RayLocalNEBlock B C :=
  localNEBlock_rayLocalNEBlock B C
    (localNEBlock_of_first_quadrant_relaxed_bad
      B C hbad hpos hBx0 hBy0 hCx0 hCy0)

/-- The relaxed bad-pair hypotheses are symmetric in the two moving centers. -/
theorem relaxedStrictBadPair_swap
    (B C : Point)
    (hbad : RelaxedStrictBadPair B C) :
    RelaxedStrictBadPair C B := by
  rcases hbad with ⟨hB_out, hC_out, hdist, hnonobtuse, harea⟩
  have hnonobtuse_swap : NonObtuseTriangle origin C B := by
    rcases hnonobtuse with ⟨hA, hBangle, hCangle⟩
    dsimp [NonObtuseTriangle]
    constructor
    · simpa [dist_comm, add_comm] using hA
    constructor
    · simpa [dist_comm, add_comm] using hCangle
    · simpa [dist_comm, add_comm] using hBangle
  exact ⟨hC_out, hB_out, by simpa [dist_comm] using hdist,
    hnonobtuse_swap,
    by simpa [triangleArea_swap origin B C] using harea⟩

/-- If a relaxed bad pair is already in the first quadrant with positive
orientation, then it is local to the northeast block. -/
theorem localCornerBlockUpToSymmetry_of_first_quadrant_pos
    (B C : Point)
    (hbad : RelaxedStrictBadPair B C)
    (hpos : 0 < signedDoubleArea origin B C)
    (hBx0 : 0 ≤ xCoord B)
    (hBy0 : 0 ≤ heightAboveXAxis B)
    (hCx0 : 0 ≤ xCoord C)
    (hCy0 : 0 ≤ heightAboveXAxis C) :
    LocalCornerBlockUpToSymmetry B C := by
  exact Or.inl
    (localNEBlock_of_first_quadrant_relaxed_bad B C hbad hpos
      hBx0 hBy0 hCx0 hCy0)

/-- First-quadrant negative orientation is handled by interchanging the two
moving centers. -/
theorem localCornerBlockUpToSymmetry_of_first_quadrant_neg
    (B C : Point)
    (hbad : RelaxedStrictBadPair B C)
    (hneg : signedDoubleArea origin B C < 0)
    (hBx0 : 0 ≤ xCoord B)
    (hBy0 : 0 ≤ heightAboveXAxis B)
    (hCx0 : 0 ≤ xCoord C)
    (hCy0 : 0 ≤ heightAboveXAxis C) :
    LocalCornerBlockUpToSymmetry B C := by
  have hpos_swap : 0 < signedDoubleArea origin C B := by
    rw [signedDoubleArea_swap]
    linarith
  exact Or.inr (Or.inl
    (localNEBlock_of_first_quadrant_relaxed_bad C B
      (relaxedStrictBadPair_swap B C hbad) hpos_swap
      hCx0 hCy0 hBx0 hBy0))

/-- Rotation by `90` preserves the interior of the fixed axis-aligned square. -/
theorem rotate90_axisAlignedUnitSquareAtOrigin_interior :
    rotate90 '' interior axisAlignedUnitSquareAtOrigin =
      interior axisAlignedUnitSquareAtOrigin := by
  let φ : Point ≃ᵃⁱ[ℝ] Point := rotate90Linear.toAffineIsometryEquiv
  have h := affine_image_interior φ axisAlignedUnitSquareAtOrigin
  change interior (rotate90 '' axisAlignedUnitSquareAtOrigin) =
    rotate90 '' interior axisAlignedUnitSquareAtOrigin at h
  rw [rotate90_axisAlignedUnitSquareAtOrigin] at h
  exact h.symm

/-- Rotation by `180` preserves the interior of the fixed axis-aligned square. -/
theorem rotate180_axisAlignedUnitSquareAtOrigin_interior :
    rotate180 '' interior axisAlignedUnitSquareAtOrigin =
      interior axisAlignedUnitSquareAtOrigin := by
  let φ : Point ≃ᵃⁱ[ℝ] Point := rotate180Linear.toAffineIsometryEquiv
  have h := affine_image_interior φ axisAlignedUnitSquareAtOrigin
  change interior (rotate180 '' axisAlignedUnitSquareAtOrigin) =
    rotate180 '' interior axisAlignedUnitSquareAtOrigin at h
  rw [rotate180_axisAlignedUnitSquareAtOrigin] at h
  exact h.symm

/-- Rotation by `270` preserves the interior of the fixed axis-aligned square. -/
theorem rotate270_axisAlignedUnitSquareAtOrigin_interior :
    rotate270 '' interior axisAlignedUnitSquareAtOrigin =
      interior axisAlignedUnitSquareAtOrigin := by
  let φ : Point ≃ᵃⁱ[ℝ] Point := rotate270Linear.toAffineIsometryEquiv
  have h := affine_image_interior φ axisAlignedUnitSquareAtOrigin
  change interior (rotate270 '' axisAlignedUnitSquareAtOrigin) =
    rotate270 '' interior axisAlignedUnitSquareAtOrigin at h
  rw [rotate270_axisAlignedUnitSquareAtOrigin] at h
  exact h.symm

/-- The rounded-square exclusion relation is invariant under rotation by
`90` degrees. -/
theorem axisAlignedExclusionInterior_rotate90_iff
    (P : Point) :
    AxisAlignedExclusionInterior (rotate90 P) ↔
      AxisAlignedExclusionInterior P := by
  constructor
  · rintro ⟨Q, hQ, hdist⟩
    refine ⟨rotate270 Q, ?_, ?_⟩
    · have hQ_image : Q ∈ rotate90 '' interior axisAlignedUnitSquareAtOrigin := by
        rw [rotate90_axisAlignedUnitSquareAtOrigin_interior]
        exact hQ
      rcases hQ_image with ⟨R, hR, hRQ⟩
      rw [← hRQ, rotate270_rotate90]
      exact hR
    · have hdist_eq :
          dist P (rotate270 Q) = dist (rotate90 P) Q := by
        have h := rotate90Linear.dist_map P (rotate270 Q)
        change dist (rotate90 P) (rotate90 (rotate270 Q)) =
          dist P (rotate270 Q) at h
        rw [rotate90_rotate270] at h
        exact h.symm
      rw [hdist_eq]
      exact hdist
  · rintro ⟨Q, hQ, hdist⟩
    refine ⟨rotate90 Q, ?_, ?_⟩
    · rw [← rotate90_axisAlignedUnitSquareAtOrigin_interior]
      exact ⟨Q, hQ, rfl⟩
    · have hdist_eq :
          dist (rotate90 P) (rotate90 Q) = dist P Q := by
        exact rotate90Linear.dist_map P Q
      rw [hdist_eq]
      exact hdist

/-- The rounded-square exclusion relation is invariant under rotation by
`180` degrees. -/
theorem axisAlignedExclusionInterior_rotate180_iff
    (P : Point) :
    AxisAlignedExclusionInterior (rotate180 P) ↔
      AxisAlignedExclusionInterior P := by
  constructor
  · rintro ⟨Q, hQ, hdist⟩
    refine ⟨rotate180 Q, ?_, ?_⟩
    · have hQ_image : Q ∈ rotate180 '' interior axisAlignedUnitSquareAtOrigin := by
        rw [rotate180_axisAlignedUnitSquareAtOrigin_interior]
        exact hQ
      rcases hQ_image with ⟨R, hR, hRQ⟩
      rw [← hRQ, rotate180_rotate180]
      exact hR
    · have hdist_eq :
          dist P (rotate180 Q) = dist (rotate180 P) Q := by
        have h := rotate180Linear.dist_map P (rotate180 Q)
        change dist (rotate180 P) (rotate180 (rotate180 Q)) =
          dist P (rotate180 Q) at h
        rw [rotate180_rotate180] at h
        exact h.symm
      rw [hdist_eq]
      exact hdist
  · rintro ⟨Q, hQ, hdist⟩
    refine ⟨rotate180 Q, ?_, ?_⟩
    · rw [← rotate180_axisAlignedUnitSquareAtOrigin_interior]
      exact ⟨Q, hQ, rfl⟩
    · have hdist_eq :
          dist (rotate180 P) (rotate180 Q) = dist P Q := by
        exact rotate180Linear.dist_map P Q
      rw [hdist_eq]
      exact hdist

/-- The rounded-square exclusion relation is invariant under rotation by
`270` degrees. -/
theorem axisAlignedExclusionInterior_rotate270_iff
    (P : Point) :
    AxisAlignedExclusionInterior (rotate270 P) ↔
      AxisAlignedExclusionInterior P := by
  constructor
  · rintro ⟨Q, hQ, hdist⟩
    refine ⟨rotate90 Q, ?_, ?_⟩
    · have hQ_image : Q ∈ rotate270 '' interior axisAlignedUnitSquareAtOrigin := by
        rw [rotate270_axisAlignedUnitSquareAtOrigin_interior]
        exact hQ
      rcases hQ_image with ⟨R, hR, hRQ⟩
      rw [← hRQ, rotate90_rotate270]
      exact hR
    · have hdist_eq :
          dist P (rotate90 Q) = dist (rotate270 P) Q := by
        have h := rotate270Linear.dist_map P (rotate90 Q)
        change dist (rotate270 P) (rotate270 (rotate90 Q)) =
          dist P (rotate90 Q) at h
        rw [rotate270_rotate90] at h
        exact h.symm
      rw [hdist_eq]
      exact hdist
  · rintro ⟨Q, hQ, hdist⟩
    refine ⟨rotate270 Q, ?_, ?_⟩
    · rw [← rotate270_axisAlignedUnitSquareAtOrigin_interior]
      exact ⟨Q, hQ, rfl⟩
    · have hdist_eq :
          dist (rotate270 P) (rotate270 Q) = dist P Q := by
        exact rotate270Linear.dist_map P Q
      rw [hdist_eq]
      exact hdist

/-- In the first quadrant, every point outside the rounded-square exclusion
zone has distance at least one from the origin. -/
theorem first_quadrant_norm_sq_ge_one_of_not_axisAlignedExclusionInterior
    (P : Point)
    (hP : ¬ AxisAlignedExclusionInterior P)
    (hx0 : 0 ≤ xCoord P)
    (hy0 : 0 ≤ heightAboveXAxis P) :
    1 ≤ xCoord P ^ 2 + heightAboveXAxis P ^ 2 := by
  rcases first_quadrant_not_axisAlignedExclusionInterior_feature_cases
      P hP hx0 hy0 with hR | hrest
  · rcases hR with ⟨hx1, _hy0, _hyhalf⟩
    nlinarith [sq_nonneg (xCoord P - 1), sq_nonneg (heightAboveXAxis P)]
  · rcases hrest with hT | hNE
    · rcases hT with ⟨_hx0, _hxhalf, hy1⟩
      nlinarith [sq_nonneg (heightAboveXAxis P - 1), sq_nonneg (xCoord P)]
    · have hsum : (3 / 2 : ℝ) ≤ xCoord P + heightAboveXAxis P :=
        neCornerRegion_sum_ge_three_halves P hNE
      have hcs :
          (xCoord P + heightAboveXAxis P) ^ 2 ≤
            2 * (xCoord P ^ 2 + heightAboveXAxis P ^ 2) := by
        nlinarith [sq_nonneg (xCoord P - heightAboveXAxis P)]
      have hsum_sq : (9 / 4 : ℝ) ≤ (xCoord P + heightAboveXAxis P) ^ 2 := by
        have hsum_nonneg : 0 ≤ xCoord P + heightAboveXAxis P := by nlinarith
        have htarget_nonneg : 0 ≤ (3 / 2 : ℝ) := by norm_num
        have h := (sq_le_sq₀ htarget_nonneg hsum_nonneg).mpr hsum
        norm_num at h ⊢
        exact h
      nlinarith

/-- Every point outside the rounded-square exclusion zone has distance at
least one from the origin. -/
theorem norm_sq_ge_one_of_not_axisAlignedExclusionInterior
    (P : Point)
    (hP : ¬ AxisAlignedExclusionInterior P) :
    1 ≤ xCoord P ^ 2 + heightAboveXAxis P ^ 2 := by
  by_cases hx0 : 0 ≤ xCoord P
  · by_cases hy0 : 0 ≤ heightAboveXAxis P
    · exact first_quadrant_norm_sq_ge_one_of_not_axisAlignedExclusionInterior
        P hP hx0 hy0
    · have hrot_out : ¬ AxisAlignedExclusionInterior (rotate90 P) := by
        intro h
        exact hP ((axisAlignedExclusionInterior_rotate90_iff P).mp h)
      have hrot :=
        first_quadrant_norm_sq_ge_one_of_not_axisAlignedExclusionInterior
          (rotate90 P) hrot_out
          (by simpa [xCoord_rotate90] using neg_nonneg.mpr (le_of_not_ge hy0))
          (by simpa [heightAboveXAxis_rotate90] using hx0)
      have hrot_coords :
          1 ≤ (-heightAboveXAxis P) ^ 2 + xCoord P ^ 2 := by
        simpa [xCoord_rotate90, heightAboveXAxis_rotate90] using hrot
      nlinarith
  · by_cases hy0 : 0 ≤ heightAboveXAxis P
    · have hrot_out : ¬ AxisAlignedExclusionInterior (rotate270 P) := by
        intro h
        exact hP ((axisAlignedExclusionInterior_rotate270_iff P).mp h)
      have hrot :=
        first_quadrant_norm_sq_ge_one_of_not_axisAlignedExclusionInterior
          (rotate270 P) hrot_out
          (by simpa [xCoord_rotate270] using hy0)
          (by simpa [heightAboveXAxis_rotate270] using neg_nonneg.mpr (le_of_not_ge hx0))
      have hrot_coords :
          1 ≤ heightAboveXAxis P ^ 2 + (-xCoord P) ^ 2 := by
        simpa [xCoord_rotate270, heightAboveXAxis_rotate270] using hrot
      nlinarith
    · have hrot_out : ¬ AxisAlignedExclusionInterior (rotate180 P) := by
        intro h
        exact hP ((axisAlignedExclusionInterior_rotate180_iff P).mp h)
      have hrot :=
        first_quadrant_norm_sq_ge_one_of_not_axisAlignedExclusionInterior
          (rotate180 P) hrot_out
          (by simpa [xCoord_rotate180] using neg_nonneg.mpr (le_of_not_ge hx0))
          (by simpa [heightAboveXAxis_rotate180] using neg_nonneg.mpr (le_of_not_ge hy0))
      have hrot_coords :
          1 ≤ (-xCoord P) ^ 2 + (-heightAboveXAxis P) ^ 2 := by
        simpa [xCoord_rotate180, heightAboveXAxis_rotate180] using hrot
      nlinarith

/-- A strict relaxed bad pair cannot have nonpositive dot product from the
origin.  A negative dot product violates non-obtuseness at the origin; if the
dot product is zero, both centers are at distance at least one from the origin
and the perpendicular-ray area is already at least `1 / 2`. -/
theorem not_relaxed_bad_dot_nonpos
    (B C : Point)
    (hbad : RelaxedStrictBadPair B C)
    (hdot_nonpos :
      xCoord B * xCoord C + heightAboveXAxis B * heightAboveXAxis C ≤ 0) :
    False := by
  rcases hbad with ⟨hB_out, hC_out, _hdist, hnonobtuse, harea⟩
  let xb : ℝ := xCoord B
  let yb : ℝ := heightAboveXAxis B
  let xc : ℝ := xCoord C
  let yc : ℝ := heightAboveXAxis C
  let dot : ℝ := xb * xc + yb * yc
  let det : ℝ := xb * yc - yb * xc
  let nb : ℝ := xb ^ 2 + yb ^ 2
  let nc : ℝ := xc ^ 2 + yc ^ 2
  have hOB := dist_origin_sq B
  have hOC := dist_origin_sq C
  have hBC := dist_sq_eq_coords B C
  have hdot_nonneg : 0 ≤ dot := by
    dsimp [dot, xb, yb, xc, yc]
    nlinarith [hOB, hOC, hBC, hnonobtuse.1]
  have hdot_zero : dot = 0 := by
    dsimp [dot, xb, yb, xc, yc]
    nlinarith
  have hnb_ge : 1 ≤ nb := by
    simpa [nb, xb, yb] using norm_sq_ge_one_of_not_axisAlignedExclusionInterior B hB_out
  have hnc_ge : 1 ≤ nc := by
    simpa [nc, xc, yc] using norm_sq_ge_one_of_not_axisAlignedExclusionInterior C hC_out
  have hdet_identity : det ^ 2 = nb * nc - dot ^ 2 := by
    dsimp [det, nb, nc, dot]
    ring
  have hdet_sq_ge_one : 1 ≤ det ^ 2 := by
    rw [hdet_identity, hdot_zero]
    nlinarith
  have hdet_eq : signedDoubleArea origin B C = det := by
    dsimp [det, xb, yb, xc, yc, signedDoubleArea, origin, xCoord, heightAboveXAxis]
    ring
  have hdet_abs_ge_one : 1 ≤ |signedDoubleArea origin B C| := by
    rw [hdet_eq]
    have habs_sq : 1 ≤ |det| ^ 2 := by
      simpa [sq_abs] using hdet_sq_ge_one
    have habs_nonneg : 0 ≤ |det| := abs_nonneg _
    by_contra hnot
    have habs_lt_one : |det| < 1 := lt_of_not_ge hnot
    have hsquare_lt : |det| ^ 2 < (1 : ℝ) ^ 2 :=
      (sq_lt_sq₀ habs_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr habs_lt_one
    have hsquare_lt_one : |det| ^ 2 < 1 := by
      norm_num at hsquare_lt ⊢
      exact hsquare_lt
    linarith
  have harea_ge : (1 / 2 : ℝ) ≤ triangleArea origin B C := by
    rw [triangleArea]
    nlinarith
  linarith

/-- Positive dot product rules out the two centers lying in opposite closed
coordinate quadrants. -/
theorem positive_dot_not_opposite_closed_quadrants
    (B C : Point)
    (hdot_pos :
      0 < xCoord B * xCoord C + heightAboveXAxis B * heightAboveXAxis C) :
    ¬ ((0 ≤ xCoord B ∧ 0 ≤ heightAboveXAxis B ∧
          xCoord C ≤ 0 ∧ heightAboveXAxis C ≤ 0) ∨
        (xCoord B ≤ 0 ∧ 0 ≤ heightAboveXAxis B ∧
          0 ≤ xCoord C ∧ heightAboveXAxis C ≤ 0) ∨
        (xCoord B ≤ 0 ∧ heightAboveXAxis B ≤ 0 ∧
          0 ≤ xCoord C ∧ 0 ≤ heightAboveXAxis C) ∨
        (0 ≤ xCoord B ∧ heightAboveXAxis B ≤ 0 ∧
          xCoord C ≤ 0 ∧ 0 ≤ heightAboveXAxis C)) := by
  intro h
  rcases h with hI_III | hII_IV | hIII_I | hIV_II
  · rcases hI_III with ⟨hBx, hBy, hCx, hCy⟩
    have hxprod : xCoord B * xCoord C ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hBx hCx
    have hyprod : heightAboveXAxis B * heightAboveXAxis C ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hBy hCy
    nlinarith
  · rcases hII_IV with ⟨hBx, hBy, hCx, hCy⟩
    have hxprod : xCoord B * xCoord C ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hBx hCx
    have hyprod : heightAboveXAxis B * heightAboveXAxis C ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hBy hCy
    nlinarith
  · rcases hIII_I with ⟨hBx, hBy, hCx, hCy⟩
    have hxprod : xCoord B * xCoord C ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hBx hCx
    have hyprod : heightAboveXAxis B * heightAboveXAxis C ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hBy hCy
    nlinarith
  · rcases hIV_II with ⟨hBx, hBy, hCx, hCy⟩
    have hxprod : xCoord B * xCoord C ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hBx hCx
    have hyprod : heightAboveXAxis B * heightAboveXAxis C ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hBy hCy
    nlinarith

/-- If two points are neither in a common closed quadrant nor in opposite
closed quadrants, then they share one coordinate half-plane. -/
theorem not_common_not_opposite_closed_quadrants_share_coordinate_halfplane
    (B C : Point)
    (_hnot_common :
      ¬ ((0 ≤ xCoord B ∧ 0 ≤ heightAboveXAxis B ∧
          0 ≤ xCoord C ∧ 0 ≤ heightAboveXAxis C) ∨
        (xCoord B ≤ 0 ∧ 0 ≤ heightAboveXAxis B ∧
          xCoord C ≤ 0 ∧ 0 ≤ heightAboveXAxis C) ∨
        (xCoord B ≤ 0 ∧ heightAboveXAxis B ≤ 0 ∧
          xCoord C ≤ 0 ∧ heightAboveXAxis C ≤ 0) ∨
        (0 ≤ xCoord B ∧ heightAboveXAxis B ≤ 0 ∧
          0 ≤ xCoord C ∧ heightAboveXAxis C ≤ 0)))
    (hnot_opp :
      ¬ ((0 ≤ xCoord B ∧ 0 ≤ heightAboveXAxis B ∧
            xCoord C ≤ 0 ∧ heightAboveXAxis C ≤ 0) ∨
          (xCoord B ≤ 0 ∧ 0 ≤ heightAboveXAxis B ∧
            0 ≤ xCoord C ∧ heightAboveXAxis C ≤ 0) ∨
          (xCoord B ≤ 0 ∧ heightAboveXAxis B ≤ 0 ∧
            0 ≤ xCoord C ∧ 0 ≤ heightAboveXAxis C) ∨
          (0 ≤ xCoord B ∧ heightAboveXAxis B ≤ 0 ∧
            xCoord C ≤ 0 ∧ 0 ≤ heightAboveXAxis C))) :
    (0 ≤ xCoord B ∧ 0 ≤ xCoord C) ∨
      (xCoord B ≤ 0 ∧ xCoord C ≤ 0) ∨
      (0 ≤ heightAboveXAxis B ∧ 0 ≤ heightAboveXAxis C) ∨
      (heightAboveXAxis B ≤ 0 ∧ heightAboveXAxis C ≤ 0) := by
  by_cases hBx : 0 ≤ xCoord B
  · by_cases hCx : 0 ≤ xCoord C
    · exact Or.inl ⟨hBx, hCx⟩
    · have hCxle : xCoord C ≤ 0 := le_of_not_ge hCx
      by_cases hBy : 0 ≤ heightAboveXAxis B
      · by_cases hCy : 0 ≤ heightAboveXAxis C
        · exact Or.inr (Or.inr (Or.inl ⟨hBy, hCy⟩))
        · have hCyle : heightAboveXAxis C ≤ 0 := le_of_not_ge hCy
          exact False.elim (hnot_opp (Or.inl ⟨hBx, hBy, hCxle, hCyle⟩))
      · have hByle : heightAboveXAxis B ≤ 0 := le_of_not_ge hBy
        by_cases hCy : 0 ≤ heightAboveXAxis C
        · exact False.elim
            (hnot_opp (Or.inr (Or.inr (Or.inr ⟨hBx, hByle, hCxle, hCy⟩))))
        · have hCyle : heightAboveXAxis C ≤ 0 := le_of_not_ge hCy
          exact Or.inr (Or.inr (Or.inr ⟨hByle, hCyle⟩))
  · have hBxle : xCoord B ≤ 0 := le_of_not_ge hBx
    by_cases hCx : 0 ≤ xCoord C
    · by_cases hBy : 0 ≤ heightAboveXAxis B
      · by_cases hCy : 0 ≤ heightAboveXAxis C
        · exact Or.inr (Or.inr (Or.inl ⟨hBy, hCy⟩))
        · have hCyle : heightAboveXAxis C ≤ 0 := le_of_not_ge hCy
          exact False.elim
            (hnot_opp (Or.inr (Or.inl ⟨hBxle, hBy, hCx, hCyle⟩)))
      · have hByle : heightAboveXAxis B ≤ 0 := le_of_not_ge hBy
        by_cases hCy : 0 ≤ heightAboveXAxis C
        · exact False.elim
            (hnot_opp (Or.inr (Or.inr (Or.inl ⟨hBxle, hByle, hCx, hCy⟩))))
        · have hCyle : heightAboveXAxis C ≤ 0 := le_of_not_ge hCy
          exact Or.inr (Or.inr (Or.inr ⟨hByle, hCyle⟩))
    · have hCxle : xCoord C ≤ 0 := le_of_not_ge hCx
      exact Or.inr (Or.inl ⟨hBxle, hCxle⟩)

/-- The relaxed bad-pair hypotheses are invariant under rotation by `90`
degrees. -/
theorem relaxedStrictBadPair_rotate90
    (B C : Point)
    (hbad : RelaxedStrictBadPair B C) :
    RelaxedStrictBadPair (rotate90 B) (rotate90 C) := by
  rcases hbad with ⟨hB_out, hC_out, hdist, hnonobtuse, harea⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact hB_out ((axisAlignedExclusionInterior_rotate90_iff B).mp h)
  · intro h
    exact hC_out ((axisAlignedExclusionInterior_rotate90_iff C).mp h)
  · have hdist_eq : dist (rotate90 B) (rotate90 C) = dist B C := by
      change dist (rotate90Linear B) (rotate90Linear C) = dist B C
      exact rotate90Linear.dist_map B C
    rw [hdist_eq]
    exact hdist
  · have hφ := affine_image_nonobtuse
      rotate90Linear.toAffineIsometryEquiv origin B C hnonobtuse
    change NonObtuseTriangle (rotate90 origin) (rotate90 B) (rotate90 C) at hφ
    simpa [rotate90_origin] using hφ
  · rwa [triangleArea_origin_rotate90]

/-- The relaxed bad-pair hypotheses are invariant under rotation by `180`
degrees. -/
theorem relaxedStrictBadPair_rotate180
    (B C : Point)
    (hbad : RelaxedStrictBadPair B C) :
    RelaxedStrictBadPair (rotate180 B) (rotate180 C) := by
  rcases hbad with ⟨hB_out, hC_out, hdist, hnonobtuse, harea⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact hB_out ((axisAlignedExclusionInterior_rotate180_iff B).mp h)
  · intro h
    exact hC_out ((axisAlignedExclusionInterior_rotate180_iff C).mp h)
  · have hdist_eq : dist (rotate180 B) (rotate180 C) = dist B C := by
      change dist (rotate180Linear B) (rotate180Linear C) = dist B C
      exact rotate180Linear.dist_map B C
    rw [hdist_eq]
    exact hdist
  · have hφ := affine_image_nonobtuse
      rotate180Linear.toAffineIsometryEquiv origin B C hnonobtuse
    change NonObtuseTriangle (rotate180 origin) (rotate180 B) (rotate180 C) at hφ
    simpa [rotate180_origin] using hφ
  · rwa [triangleArea_origin_rotate180]

/-- The relaxed bad-pair hypotheses are invariant under rotation by `270`
degrees. -/
theorem relaxedStrictBadPair_rotate270
    (B C : Point)
    (hbad : RelaxedStrictBadPair B C) :
    RelaxedStrictBadPair (rotate270 B) (rotate270 C) := by
  rcases hbad with ⟨hB_out, hC_out, hdist, hnonobtuse, harea⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact hB_out ((axisAlignedExclusionInterior_rotate270_iff B).mp h)
  · intro h
    exact hC_out ((axisAlignedExclusionInterior_rotate270_iff C).mp h)
  · have hdist_eq : dist (rotate270 B) (rotate270 C) = dist B C := by
      change dist (rotate270Linear B) (rotate270Linear C) = dist B C
      exact rotate270Linear.dist_map B C
    rw [hdist_eq]
    exact hdist
  · have hφ := affine_image_nonobtuse
      rotate270Linear.toAffineIsometryEquiv origin B C hnonobtuse
    change NonObtuseTriangle (rotate270 origin) (rotate270 B) (rotate270 C) at hφ
    simpa [rotate270_origin] using hφ
  · rwa [triangleArea_origin_rotate270]

/-- If the `90`-degree rotated pair is a positive first-quadrant bad pair,
then the original pair is local up to square symmetry. -/
theorem localCornerBlockUpToSymmetry_of_rotate90_first_quadrant_pos
    (B C : Point)
    (hbad : RelaxedStrictBadPair B C)
    (hpos : 0 < signedDoubleArea origin (rotate90 B) (rotate90 C))
    (hBx0 : 0 ≤ xCoord (rotate90 B))
    (hBy0 : 0 ≤ heightAboveXAxis (rotate90 B))
    (hCx0 : 0 ≤ xCoord (rotate90 C))
    (hCy0 : 0 ≤ heightAboveXAxis (rotate90 C)) :
    LocalCornerBlockUpToSymmetry B C := by
  exact Or.inr (Or.inr (Or.inl
    (localNEBlock_of_first_quadrant_relaxed_bad
      (rotate90 B) (rotate90 C)
      (relaxedStrictBadPair_rotate90 B C hbad) hpos
      hBx0 hBy0 hCx0 hCy0)))

/-- Negative orientation in the `90`-degree rotated first quadrant is handled
by swapping the moving centers. -/
theorem localCornerBlockUpToSymmetry_of_rotate90_first_quadrant_neg
    (B C : Point)
    (hbad : RelaxedStrictBadPair B C)
    (hneg : signedDoubleArea origin (rotate90 B) (rotate90 C) < 0)
    (hBx0 : 0 ≤ xCoord (rotate90 B))
    (hBy0 : 0 ≤ heightAboveXAxis (rotate90 B))
    (hCx0 : 0 ≤ xCoord (rotate90 C))
    (hCy0 : 0 ≤ heightAboveXAxis (rotate90 C)) :
    LocalCornerBlockUpToSymmetry B C := by
  have hpos_swap :
      0 < signedDoubleArea origin (rotate90 C) (rotate90 B) := by
    rw [signedDoubleArea_swap]
    linarith
  exact Or.inr (Or.inr (Or.inr (Or.inl
    (localNEBlock_of_first_quadrant_relaxed_bad
      (rotate90 C) (rotate90 B)
      (relaxedStrictBadPair_swap (rotate90 B) (rotate90 C)
        (relaxedStrictBadPair_rotate90 B C hbad))
      hpos_swap hCx0 hCy0 hBx0 hBy0))))

/-- If the `180`-degree rotated pair is a positive first-quadrant bad pair,
then the original pair is local up to square symmetry. -/
theorem localCornerBlockUpToSymmetry_of_rotate180_first_quadrant_pos
    (B C : Point)
    (hbad : RelaxedStrictBadPair B C)
    (hpos : 0 < signedDoubleArea origin (rotate180 B) (rotate180 C))
    (hBx0 : 0 ≤ xCoord (rotate180 B))
    (hBy0 : 0 ≤ heightAboveXAxis (rotate180 B))
    (hCx0 : 0 ≤ xCoord (rotate180 C))
    (hCy0 : 0 ≤ heightAboveXAxis (rotate180 C)) :
    LocalCornerBlockUpToSymmetry B C := by
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    (localNEBlock_of_first_quadrant_relaxed_bad
      (rotate180 B) (rotate180 C)
      (relaxedStrictBadPair_rotate180 B C hbad) hpos
      hBx0 hBy0 hCx0 hCy0)))))

/-- Negative orientation in the `180`-degree rotated first quadrant is handled
by swapping the moving centers. -/
theorem localCornerBlockUpToSymmetry_of_rotate180_first_quadrant_neg
    (B C : Point)
    (hbad : RelaxedStrictBadPair B C)
    (hneg : signedDoubleArea origin (rotate180 B) (rotate180 C) < 0)
    (hBx0 : 0 ≤ xCoord (rotate180 B))
    (hBy0 : 0 ≤ heightAboveXAxis (rotate180 B))
    (hCx0 : 0 ≤ xCoord (rotate180 C))
    (hCy0 : 0 ≤ heightAboveXAxis (rotate180 C)) :
    LocalCornerBlockUpToSymmetry B C := by
  have hpos_swap :
      0 < signedDoubleArea origin (rotate180 C) (rotate180 B) := by
    rw [signedDoubleArea_swap]
    linarith
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    (localNEBlock_of_first_quadrant_relaxed_bad
      (rotate180 C) (rotate180 B)
      (relaxedStrictBadPair_swap (rotate180 B) (rotate180 C)
        (relaxedStrictBadPair_rotate180 B C hbad))
      hpos_swap hCx0 hCy0 hBx0 hBy0))))))

/-- If the `270`-degree rotated pair is a positive first-quadrant bad pair,
then the original pair is local up to square symmetry. -/
theorem localCornerBlockUpToSymmetry_of_rotate270_first_quadrant_pos
    (B C : Point)
    (hbad : RelaxedStrictBadPair B C)
    (hpos : 0 < signedDoubleArea origin (rotate270 B) (rotate270 C))
    (hBx0 : 0 ≤ xCoord (rotate270 B))
    (hBy0 : 0 ≤ heightAboveXAxis (rotate270 B))
    (hCx0 : 0 ≤ xCoord (rotate270 C))
    (hCy0 : 0 ≤ heightAboveXAxis (rotate270 C)) :
    LocalCornerBlockUpToSymmetry B C := by
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    (localNEBlock_of_first_quadrant_relaxed_bad
      (rotate270 B) (rotate270 C)
      (relaxedStrictBadPair_rotate270 B C hbad) hpos
      hBx0 hBy0 hCx0 hCy0)))))))

/-- Negative orientation in the `270`-degree rotated first quadrant is handled
by swapping the moving centers. -/
theorem localCornerBlockUpToSymmetry_of_rotate270_first_quadrant_neg
    (B C : Point)
    (hbad : RelaxedStrictBadPair B C)
    (hneg : signedDoubleArea origin (rotate270 B) (rotate270 C) < 0)
    (hBx0 : 0 ≤ xCoord (rotate270 B))
    (hBy0 : 0 ≤ heightAboveXAxis (rotate270 B))
    (hCx0 : 0 ≤ xCoord (rotate270 C))
    (hCy0 : 0 ≤ heightAboveXAxis (rotate270 C)) :
    LocalCornerBlockUpToSymmetry B C := by
  have hpos_swap :
      0 < signedDoubleArea origin (rotate270 C) (rotate270 B) := by
    rw [signedDoubleArea_swap]
    linarith
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (localNEBlock_of_first_quadrant_relaxed_bad
      (rotate270 C) (rotate270 B)
      (relaxedStrictBadPair_swap (rotate270 B) (rotate270 C)
        (relaxedStrictBadPair_rotate270 B C hbad))
      hpos_swap hCx0 hCy0 hBx0 hBy0)))))))

/-- Once a relaxed bad pair lies in one closed coordinate quadrant and has
nonzero signed area, the first-quadrant local theorem applies after a
quarter-turn symmetry and, if necessary, swapping the two centers. -/
theorem localCornerBlockUpToSymmetry_of_common_closed_quadrant
    (B C : Point)
    (hbad : RelaxedStrictBadPair B C)
    (hdet_ne : signedDoubleArea origin B C ≠ 0)
    (hquad :
      (0 ≤ xCoord B ∧ 0 ≤ heightAboveXAxis B ∧
        0 ≤ xCoord C ∧ 0 ≤ heightAboveXAxis C) ∨
      (xCoord B ≤ 0 ∧ 0 ≤ heightAboveXAxis B ∧
        xCoord C ≤ 0 ∧ 0 ≤ heightAboveXAxis C) ∨
      (xCoord B ≤ 0 ∧ heightAboveXAxis B ≤ 0 ∧
        xCoord C ≤ 0 ∧ heightAboveXAxis C ≤ 0) ∨
      (0 ≤ xCoord B ∧ heightAboveXAxis B ≤ 0 ∧
        0 ≤ xCoord C ∧ heightAboveXAxis C ≤ 0)) :
    LocalCornerBlockUpToSymmetry B C := by
  rcases hquad with hQI | hQII | hQIII | hQIV
  · rcases hQI with ⟨hBx, hBy, hCx, hCy⟩
    by_cases hpos : 0 < signedDoubleArea origin B C
    · exact localCornerBlockUpToSymmetry_of_first_quadrant_pos
        B C hbad hpos hBx hBy hCx hCy
    · have hneg : signedDoubleArea origin B C < 0 :=
        lt_of_le_of_ne (le_of_not_gt hpos) hdet_ne
      exact localCornerBlockUpToSymmetry_of_first_quadrant_neg
        B C hbad hneg hBx hBy hCx hCy
  · rcases hQII with ⟨hBx, hBy, hCx, hCy⟩
    have hdet_ne_rot :
        signedDoubleArea origin (rotate270 B) (rotate270 C) ≠ 0 := by
      rw [signedDoubleArea_origin_rotate270]
      exact hdet_ne
    by_cases hpos : 0 < signedDoubleArea origin (rotate270 B) (rotate270 C)
    · exact localCornerBlockUpToSymmetry_of_rotate270_first_quadrant_pos
        B C hbad hpos
        (by simpa [xCoord_rotate270] using hBy)
        (by simpa [heightAboveXAxis_rotate270] using neg_nonneg.mpr hBx)
        (by simpa [xCoord_rotate270] using hCy)
        (by simpa [heightAboveXAxis_rotate270] using neg_nonneg.mpr hCx)
    · have hneg : signedDoubleArea origin (rotate270 B) (rotate270 C) < 0 :=
        lt_of_le_of_ne (le_of_not_gt hpos) hdet_ne_rot
      exact localCornerBlockUpToSymmetry_of_rotate270_first_quadrant_neg
        B C hbad hneg
        (by simpa [xCoord_rotate270] using hBy)
        (by simpa [heightAboveXAxis_rotate270] using neg_nonneg.mpr hBx)
        (by simpa [xCoord_rotate270] using hCy)
        (by simpa [heightAboveXAxis_rotate270] using neg_nonneg.mpr hCx)
  · rcases hQIII with ⟨hBx, hBy, hCx, hCy⟩
    have hdet_ne_rot :
        signedDoubleArea origin (rotate180 B) (rotate180 C) ≠ 0 := by
      rw [signedDoubleArea_origin_rotate180]
      exact hdet_ne
    by_cases hpos : 0 < signedDoubleArea origin (rotate180 B) (rotate180 C)
    · exact localCornerBlockUpToSymmetry_of_rotate180_first_quadrant_pos
        B C hbad hpos
        (by simpa [xCoord_rotate180] using neg_nonneg.mpr hBx)
        (by simpa [heightAboveXAxis_rotate180] using neg_nonneg.mpr hBy)
        (by simpa [xCoord_rotate180] using neg_nonneg.mpr hCx)
        (by simpa [heightAboveXAxis_rotate180] using neg_nonneg.mpr hCy)
    · have hneg : signedDoubleArea origin (rotate180 B) (rotate180 C) < 0 :=
        lt_of_le_of_ne (le_of_not_gt hpos) hdet_ne_rot
      exact localCornerBlockUpToSymmetry_of_rotate180_first_quadrant_neg
        B C hbad hneg
        (by simpa [xCoord_rotate180] using neg_nonneg.mpr hBx)
        (by simpa [heightAboveXAxis_rotate180] using neg_nonneg.mpr hBy)
        (by simpa [xCoord_rotate180] using neg_nonneg.mpr hCx)
        (by simpa [heightAboveXAxis_rotate180] using neg_nonneg.mpr hCy)
  · rcases hQIV with ⟨hBx, hBy, hCx, hCy⟩
    have hdet_ne_rot :
        signedDoubleArea origin (rotate90 B) (rotate90 C) ≠ 0 := by
      rw [signedDoubleArea_origin_rotate90]
      exact hdet_ne
    by_cases hpos : 0 < signedDoubleArea origin (rotate90 B) (rotate90 C)
    · exact localCornerBlockUpToSymmetry_of_rotate90_first_quadrant_pos
        B C hbad hpos
        (by simpa [xCoord_rotate90] using neg_nonneg.mpr hBy)
        (by simpa [heightAboveXAxis_rotate90] using hBx)
        (by simpa [xCoord_rotate90] using neg_nonneg.mpr hCy)
        (by simpa [heightAboveXAxis_rotate90] using hCx)
    · have hneg : signedDoubleArea origin (rotate90 B) (rotate90 C) < 0 :=
        lt_of_le_of_ne (le_of_not_gt hpos) hdet_ne_rot
      exact localCornerBlockUpToSymmetry_of_rotate90_first_quadrant_neg
        B C hbad hneg
        (by simpa [xCoord_rotate90] using neg_nonneg.mpr hBy)
        (by simpa [heightAboveXAxis_rotate90] using hBx)
        (by simpa [xCoord_rotate90] using neg_nonneg.mpr hCy)
        (by simpa [heightAboveXAxis_rotate90] using hCx)

/-- The already-formalized common-quadrant part of the relaxed classification,
viewed at the weaker ray-feature level. -/
theorem rayLocalCornerBlockUpToSymmetry_of_common_closed_quadrant
    (B C : Point)
    (hbad : RelaxedStrictBadPair B C)
    (hdet_ne : signedDoubleArea origin B C ≠ 0)
    (hquad :
      (0 ≤ xCoord B ∧ 0 ≤ heightAboveXAxis B ∧
        0 ≤ xCoord C ∧ 0 ≤ heightAboveXAxis C) ∨
      (xCoord B ≤ 0 ∧ 0 ≤ heightAboveXAxis B ∧
        xCoord C ≤ 0 ∧ 0 ≤ heightAboveXAxis C) ∨
      (xCoord B ≤ 0 ∧ heightAboveXAxis B ≤ 0 ∧
        xCoord C ≤ 0 ∧ heightAboveXAxis C ≤ 0) ∨
      (0 ≤ xCoord B ∧ heightAboveXAxis B ≤ 0 ∧
        0 ≤ xCoord C ∧ heightAboveXAxis C ≤ 0)) :
    RayLocalCornerBlockUpToSymmetry B C :=
  localCornerBlockUpToSymmetry_rayLocalCornerBlockUpToSymmetry B C
    (localCornerBlockUpToSymmetry_of_common_closed_quadrant
      B C hbad hdet_ne hquad)

/-- A relaxed strict bad pair has nonzero signed area.  If the signed area
were zero, the three non-obtuse inequalities force the two center vectors to
coincide, contradicting the unit lower bound on their distance. -/
theorem relaxedStrictBadPair_signedDoubleArea_ne_zero
    (B C : Point)
    (hbad : RelaxedStrictBadPair B C) :
    signedDoubleArea origin B C ≠ 0 := by
  rcases hbad with ⟨hB_out, hC_out, hdist, hnonobtuse, _harea⟩
  intro hdet_zero
  let xb : ℝ := xCoord B
  let yb : ℝ := heightAboveXAxis B
  let xc : ℝ := xCoord C
  let yc : ℝ := heightAboveXAxis C
  let u : ℝ := xb ^ 2 + yb ^ 2
  let v : ℝ := xc ^ 2 + yc ^ 2
  let w : ℝ := xb * xc + yb * yc
  let d : ℝ := (xb - xc) ^ 2 + (yb - yc) ^ 2
  have hdet_coord : xb * yc - yb * xc = 0 := by
    have hdet_eq :
        signedDoubleArea origin B C = xb * yc - yb * xc := by
      dsimp [xb, yb, xc, yc, signedDoubleArea, origin, xCoord, heightAboveXAxis]
      ring
    simpa [hdet_eq] using hdet_zero
  have hprod : u * v = w ^ 2 := by
    dsimp [u, v, w]
    nlinarith [hdet_coord]
  have hdist_sq := dist_sq_eq_coords B C
  have hOB := dist_origin_sq B
  have hOC := dist_origin_sq C
  have hd_def :
      dist B C ^ 2 = d := by
    simpa [d, xb, yb, xc, yc] using hdist_sq
  have hO_B :
      dist origin B ^ 2 = u := by
    simpa [u, xb, yb] using hOB
  have hO_C :
      dist origin C ^ 2 = v := by
    simpa [v, xc, yc] using hOC
  have hd_expand : d = u + v - 2 * w := by
    dsimp [d, u, v, w]
    ring
  have hd_ge_one : 1 ≤ d := by
    have hdist_nonneg : 0 ≤ dist B C := dist_nonneg
    nlinarith [hd_def, hdist]
  have hangleA : u + v ≥ d := by
    simpa [hO_B, hO_C, hd_def] using hnonobtuse.1
  have hangleB : u + d ≥ v := by
    simpa [hO_B, hO_C, hd_def] using hnonobtuse.2.1
  have hangleC : v + d ≥ u := by
    simpa [hO_B, hO_C, hd_def] using hnonobtuse.2.2
  have hw_nonneg : 0 ≤ w := by
    nlinarith
  have hw_le_u : w ≤ u := by
    nlinarith
  have hw_le_v : w ≤ v := by
    nlinarith
  have hu_pos : 0 < u := by
    simpa [u, xb, yb] using
      coords_sq_sum_pos_of_not_axisAlignedExclusionInterior B hB_out
  have hv_pos : 0 < v := by
    simpa [v, xc, yc] using
      coords_sq_sum_pos_of_not_axisAlignedExclusionInterior C hC_out
  have hu_nonneg : 0 ≤ u := le_of_lt hu_pos
  have hv_nonneg : 0 ≤ v := le_of_lt hv_pos
  have hw_sq_le_u_sq : w ^ 2 ≤ u ^ 2 :=
    (sq_le_sq₀ hw_nonneg hu_nonneg).mpr hw_le_u
  have hw_sq_le_v_sq : w ^ 2 ≤ v ^ 2 :=
    (sq_le_sq₀ hw_nonneg hv_nonneg).mpr hw_le_v
  have hv_le_u : v ≤ u := by
    have hmul : u * v ≤ u * u := by
      nlinarith [hprod, hw_sq_le_u_sq]
    exact le_of_mul_le_mul_left (by simpa [pow_two] using hmul) hu_pos
  have hu_le_v : u ≤ v := by
    have hmul : v * u ≤ v * v := by
      nlinarith [hprod, hw_sq_le_v_sq]
    exact le_of_mul_le_mul_left (by simpa [mul_comm, pow_two] using hmul) hv_pos
  have hu_eq_v : u = v := le_antisymm hu_le_v hv_le_u
  have hw_eq_u : w = u := by
    have hw_sq_eq_u_sq : w ^ 2 = u ^ 2 := by
      rw [← hprod, ← hu_eq_v]
      ring
    exact (sq_eq_sq₀ hw_nonneg hu_nonneg).mp hw_sq_eq_u_sq
  have hd_zero : d = 0 := by
    rw [hd_expand, ← hu_eq_v, hw_eq_u]
    ring
  have hle_zero : (1 : ℝ) ≤ 0 := by
    simpa [hd_zero] using hd_ge_one
  norm_num at hle_zero

/-- Right shared half-plane, with `B` above and `C` below the `x`-axis.  This
is the local angular subcase around the right side of the rounded square. -/
theorem rayLocalCornerBlockUpToSymmetry_of_right_halfplane_up_down_relaxed_bad
    (B C : Point)
    (hbad : RelaxedStrictBadPair B C)
    (hBx0 : 0 ≤ xCoord B)
    (hBy0 : 0 ≤ heightAboveXAxis B)
    (hCx0 : 0 ≤ xCoord C)
    (hCy0 : heightAboveXAxis C ≤ 0)
    (hdot_nonneg :
      0 ≤ xCoord B * xCoord C + heightAboveXAxis B * heightAboveXAxis C) :
    RayLocalCornerBlockUpToSymmetry B C := by
  rcases hbad with ⟨hB_out, hC_out, hdist, hnonobtuse, harea⟩
  have hdet_ne :
      signedDoubleArea origin B C ≠ 0 :=
    relaxedStrictBadPair_signedDoubleArea_ne_zero B C
      ⟨hB_out, hC_out, hdist, hnonobtuse, harea⟩
  have hdet_le : signedDoubleArea origin B C ≤ 0 := by
    have hxy_nonpos :
        xCoord B * heightAboveXAxis C ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hBx0 hCy0
    have hyx_nonneg :
        0 ≤ heightAboveXAxis B * xCoord C :=
      mul_nonneg hBy0 hCx0
    have hdet_eq :
        signedDoubleArea origin B C =
          xCoord B * heightAboveXAxis C -
            heightAboveXAxis B * xCoord C := by
      dsimp [signedDoubleArea, origin, xCoord, heightAboveXAxis]
      ring
    rw [hdet_eq]
    nlinarith
  have hdet_neg : signedDoubleArea origin B C < 0 :=
    lt_of_le_of_ne hdet_le hdet_ne
  have hpos_swap : 0 < signedDoubleArea origin C B := by
    rw [signedDoubleArea_swap]
    linarith
  have hpos_rot_swap :
      0 < signedDoubleArea origin (rotate90 C) (rotate90 B) := by
    rw [signedDoubleArea_origin_rotate90 C B, signedDoubleArea_swap]
    linarith
  have hCrot_out : ¬ AxisAlignedExclusionInterior (rotate90 C) := by
    intro h
    exact hC_out ((axisAlignedExclusionInterior_rotate90_iff C).mp h)
  have hB_cases :
      RightSideStrip B ∨ TopSideStrip B ∨ NECornerRegion B :=
    first_quadrant_not_axisAlignedExclusionInterior_feature_cases
      B hB_out hBx0 hBy0
  have hCrot_cases :
      RightSideStrip (rotate90 C) ∨
        TopSideStrip (rotate90 C) ∨ NECornerRegion (rotate90 C) :=
    first_quadrant_not_axisAlignedExclusionInterior_feature_cases
      (rotate90 C) hCrot_out
      (by simpa [xCoord_rotate90] using neg_nonneg.mpr hCy0)
      (by simpa [heightAboveXAxis_rotate90] using hCx0)
  rcases hB_cases with hBRs | hBrest
  · have hBR : RightSideFeature B :=
      rightSideStrip_rightSideFeature B hBRs
    have hBrotT : TopSideFeature (rotate90 B) :=
      rightSideFeature_rotate90_topSideFeature B hBR
    rcases hCrot_cases with hCRs | hCrest
    · have hCR : RightSideFeature (rotate90 C) :=
        rightSideStrip_rightSideFeature (rotate90 C) hCRs
      exact rayLocalCornerBlockUpToSymmetry_of_rotate90_swap B C
        ⟨hpos_rot_swap, Or.inl ⟨hCR, hBrotT⟩⟩
    · rcases hCrest with hCTs | hCNE
      · have hCT : TopSideFeature (rotate90 C) :=
          topSideStrip_topSideFeature (rotate90 C) hCTs
        have hCright : RightSideFeature C := by
          have h := topSideFeature_rotate270_rightSideFeature (rotate90 C) hCT
          simpa [rotate270_rotate90] using h
        exact False.elim
          (not_relaxed_bad_same_rightSideFeature B C
            hBR hCright hdist hnonobtuse harea)
      · exact rayLocalCornerBlockUpToSymmetry_of_rotate90_swap B C
          ⟨hpos_rot_swap,
            Or.inr (Or.inr (Or.inl ⟨hCNE, hBrotT⟩))⟩
  · rcases hBrest with hBTs | hBNE
    · have hBT : TopSideFeature B :=
        topSideStrip_topSideFeature B hBTs
      rcases hCrot_cases with hCRs | hCrest
      · have hCR : RightSideFeature (rotate90 C) :=
          rightSideStrip_rightSideFeature (rotate90 C) hCRs
        exact False.elim
          (by
            rcases hBT with ⟨hBxabs, hBy1⟩
            rcases hCR with ⟨hCy_neg, hCxabs⟩
            have hBx_half : xCoord B ≤ (1 / 2 : ℝ) :=
              (abs_le.mp hBxabs).2
            have hCx_half : xCoord C ≤ (1 / 2 : ℝ) := by
              have h := (abs_le.mp hCxabs).2
              simpa [heightAboveXAxis_rotate90] using h
            have hCy_le_neg_one : heightAboveXAxis C ≤ -1 := by
              have h : 1 ≤ -heightAboveXAxis C := by
                simpa [xCoord_rotate90] using hCy_neg
              linarith
            nlinarith [hdot_nonneg])
      · rcases hCrest with hCTs | hCNE
        · have hCT : TopSideFeature (rotate90 C) :=
            topSideStrip_topSideFeature (rotate90 C) hCTs
          have hCright : RightSideFeature C := by
            have h := topSideFeature_rotate270_rightSideFeature (rotate90 C) hCT
            simpa [rotate270_rotate90] using h
          exact rayLocalCornerBlockUpToSymmetry_of_ne_swap B C
            ⟨hpos_swap, Or.inl ⟨hCright, hBT⟩⟩
        · exact False.elim
            (not_relaxed_bad_seCornerRegion_top_side C B
              hCNE hBx0 hBT
              (by nlinarith [hdot_nonneg])
              (by simpa [triangleArea_swap origin C B] using harea))
    · rcases hCrot_cases with hCRs | hCrest
      · have hCR : RightSideFeature (rotate90 C) :=
          rightSideStrip_rightSideFeature (rotate90 C) hCRs
        exact False.elim
          (not_relaxed_bad_bottom_side_neCornerRegion C B
            hCx0 hCR hBNE
            (by nlinarith [hdot_nonneg])
            (by simpa [triangleArea_swap origin C B] using harea))
      · rcases hCrest with hCTs | hCNE
        · have hCT : TopSideFeature (rotate90 C) :=
            topSideStrip_topSideFeature (rotate90 C) hCTs
          have hCright : RightSideFeature C := by
            have h := topSideFeature_rotate270_rightSideFeature (rotate90 C) hCT
            simpa [rotate270_rotate90] using h
          exact rayLocalCornerBlockUpToSymmetry_of_ne_swap B C
            ⟨hpos_swap,
              Or.inr (Or.inl ⟨hCright, hBNE⟩)⟩
        · exact False.elim
            (not_relaxed_bad_adjacent_ne_seCornerRegion B C
              hBNE hCNE harea)

/-- The shared right half-plane case of the relaxed angular classification. -/
theorem relaxedStrictBadPair_right_shared_halfplane_localizes_to_ray_corner_block
    (B C : Point)
    (hbad : RelaxedStrictBadPair B C)
    (hBx0 : 0 ≤ xCoord B)
    (hCx0 : 0 ≤ xCoord C)
    (hdot_nonneg :
      0 ≤ xCoord B * xCoord C + heightAboveXAxis B * heightAboveXAxis C)
    (hnot_quad :
      ¬ ((0 ≤ xCoord B ∧ 0 ≤ heightAboveXAxis B ∧
          0 ≤ xCoord C ∧ 0 ≤ heightAboveXAxis C) ∨
        (xCoord B ≤ 0 ∧ 0 ≤ heightAboveXAxis B ∧
          xCoord C ≤ 0 ∧ 0 ≤ heightAboveXAxis C) ∨
        (xCoord B ≤ 0 ∧ heightAboveXAxis B ≤ 0 ∧
          xCoord C ≤ 0 ∧ heightAboveXAxis C ≤ 0) ∨
        (0 ≤ xCoord B ∧ heightAboveXAxis B ≤ 0 ∧
          0 ≤ xCoord C ∧ heightAboveXAxis C ≤ 0))) :
    RayLocalCornerBlockUpToSymmetry B C := by
  by_cases hBy0 : 0 ≤ heightAboveXAxis B
  · by_cases hCy0 : 0 ≤ heightAboveXAxis C
    · exact False.elim
        (hnot_quad (Or.inl ⟨hBx0, hBy0, hCx0, hCy0⟩))
    · exact
        rayLocalCornerBlockUpToSymmetry_of_right_halfplane_up_down_relaxed_bad
          B C hbad hBx0 hBy0 hCx0 (le_of_not_ge hCy0) hdot_nonneg
  · have hByle : heightAboveXAxis B ≤ 0 := le_of_not_ge hBy0
    by_cases hCy0 : 0 ≤ heightAboveXAxis C
    · have hdot_nonneg_swap :
          0 ≤ xCoord C * xCoord B + heightAboveXAxis C * heightAboveXAxis B := by
        nlinarith [hdot_nonneg]
      exact rayLocalCornerBlockUpToSymmetry_swap C B
        (rayLocalCornerBlockUpToSymmetry_of_right_halfplane_up_down_relaxed_bad
          C B (relaxedStrictBadPair_swap B C hbad)
          hCx0 hCy0 hBx0 hByle hdot_nonneg_swap)
    · have hCyle : heightAboveXAxis C ≤ 0 := le_of_not_ge hCy0
      exact False.elim
        (hnot_quad
          (Or.inr (Or.inr (Or.inr ⟨hBx0, hByle, hCx0, hCyle⟩))))

/-- Non-common-closed-quadrant hypotheses transport through a `180` degree
rotation. -/
theorem not_common_closed_quadrant_rotate180
    (B C : Point)
    (hnot_quad :
      ¬ ((0 ≤ xCoord B ∧ 0 ≤ heightAboveXAxis B ∧
          0 ≤ xCoord C ∧ 0 ≤ heightAboveXAxis C) ∨
        (xCoord B ≤ 0 ∧ 0 ≤ heightAboveXAxis B ∧
          xCoord C ≤ 0 ∧ 0 ≤ heightAboveXAxis C) ∨
        (xCoord B ≤ 0 ∧ heightAboveXAxis B ≤ 0 ∧
          xCoord C ≤ 0 ∧ heightAboveXAxis C ≤ 0) ∨
        (0 ≤ xCoord B ∧ heightAboveXAxis B ≤ 0 ∧
          0 ≤ xCoord C ∧ heightAboveXAxis C ≤ 0))) :
      ¬ ((0 ≤ xCoord (rotate180 B) ∧ 0 ≤ heightAboveXAxis (rotate180 B) ∧
          0 ≤ xCoord (rotate180 C) ∧ 0 ≤ heightAboveXAxis (rotate180 C)) ∨
        (xCoord (rotate180 B) ≤ 0 ∧ 0 ≤ heightAboveXAxis (rotate180 B) ∧
          xCoord (rotate180 C) ≤ 0 ∧ 0 ≤ heightAboveXAxis (rotate180 C)) ∨
        (xCoord (rotate180 B) ≤ 0 ∧ heightAboveXAxis (rotate180 B) ≤ 0 ∧
          xCoord (rotate180 C) ≤ 0 ∧ heightAboveXAxis (rotate180 C) ≤ 0) ∨
        (0 ≤ xCoord (rotate180 B) ∧ heightAboveXAxis (rotate180 B) ≤ 0 ∧
          0 ≤ xCoord (rotate180 C) ∧ heightAboveXAxis (rotate180 C) ≤ 0)) := by
  intro hquad
  apply hnot_quad
  rcases hquad with hI | hII | hIII | hIV
  · rcases hI with ⟨hBx, hBy, hCx, hCy⟩
    exact Or.inr (Or.inr (Or.inl
      ⟨by simpa [xCoord_rotate180] using hBx,
        by simpa [heightAboveXAxis_rotate180] using hBy,
        by simpa [xCoord_rotate180] using hCx,
        by simpa [heightAboveXAxis_rotate180] using hCy⟩))
  · rcases hII with ⟨hBx, hBy, hCx, hCy⟩
    exact Or.inr (Or.inr (Or.inr
      ⟨by simpa [xCoord_rotate180] using hBx,
        by simpa [heightAboveXAxis_rotate180] using hBy,
        by simpa [xCoord_rotate180] using hCx,
        by simpa [heightAboveXAxis_rotate180] using hCy⟩))
  · rcases hIII with ⟨hBx, hBy, hCx, hCy⟩
    exact Or.inl
      ⟨by simpa [xCoord_rotate180] using hBx,
        by simpa [heightAboveXAxis_rotate180] using hBy,
        by simpa [xCoord_rotate180] using hCx,
        by simpa [heightAboveXAxis_rotate180] using hCy⟩
  · rcases hIV with ⟨hBx, hBy, hCx, hCy⟩
    exact Or.inr (Or.inl
      ⟨by simpa [xCoord_rotate180] using hBx,
        by simpa [heightAboveXAxis_rotate180] using hBy,
        by simpa [xCoord_rotate180] using hCx,
        by simpa [heightAboveXAxis_rotate180] using hCy⟩)

/-- Non-common-closed-quadrant hypotheses transport through a `270` degree
rotation. -/
theorem not_common_closed_quadrant_rotate270
    (B C : Point)
    (hnot_quad :
      ¬ ((0 ≤ xCoord B ∧ 0 ≤ heightAboveXAxis B ∧
          0 ≤ xCoord C ∧ 0 ≤ heightAboveXAxis C) ∨
        (xCoord B ≤ 0 ∧ 0 ≤ heightAboveXAxis B ∧
          xCoord C ≤ 0 ∧ 0 ≤ heightAboveXAxis C) ∨
        (xCoord B ≤ 0 ∧ heightAboveXAxis B ≤ 0 ∧
          xCoord C ≤ 0 ∧ heightAboveXAxis C ≤ 0) ∨
        (0 ≤ xCoord B ∧ heightAboveXAxis B ≤ 0 ∧
          0 ≤ xCoord C ∧ heightAboveXAxis C ≤ 0))) :
      ¬ ((0 ≤ xCoord (rotate270 B) ∧ 0 ≤ heightAboveXAxis (rotate270 B) ∧
          0 ≤ xCoord (rotate270 C) ∧ 0 ≤ heightAboveXAxis (rotate270 C)) ∨
        (xCoord (rotate270 B) ≤ 0 ∧ 0 ≤ heightAboveXAxis (rotate270 B) ∧
          xCoord (rotate270 C) ≤ 0 ∧ 0 ≤ heightAboveXAxis (rotate270 C)) ∨
        (xCoord (rotate270 B) ≤ 0 ∧ heightAboveXAxis (rotate270 B) ≤ 0 ∧
          xCoord (rotate270 C) ≤ 0 ∧ heightAboveXAxis (rotate270 C) ≤ 0) ∨
        (0 ≤ xCoord (rotate270 B) ∧ heightAboveXAxis (rotate270 B) ≤ 0 ∧
          0 ≤ xCoord (rotate270 C) ∧ heightAboveXAxis (rotate270 C) ≤ 0)) := by
  intro hquad
  apply hnot_quad
  rcases hquad with hI | hII | hIII | hIV
  · rcases hI with ⟨hBx, hBy, hCx, hCy⟩
    exact Or.inr (Or.inl
      ⟨by simpa [heightAboveXAxis_rotate270] using hBy,
        by simpa [xCoord_rotate270] using hBx,
        by simpa [heightAboveXAxis_rotate270] using hCy,
        by simpa [xCoord_rotate270] using hCx⟩)
  · rcases hII with ⟨hBx, hBy, hCx, hCy⟩
    exact Or.inr (Or.inr (Or.inl
      ⟨by simpa [heightAboveXAxis_rotate270] using hBy,
        by simpa [xCoord_rotate270] using hBx,
        by simpa [heightAboveXAxis_rotate270] using hCy,
        by simpa [xCoord_rotate270] using hCx⟩))
  · rcases hIII with ⟨hBx, hBy, hCx, hCy⟩
    exact Or.inr (Or.inr (Or.inr
      ⟨by simpa [heightAboveXAxis_rotate270] using hBy,
        by simpa [xCoord_rotate270] using hBx,
        by simpa [heightAboveXAxis_rotate270] using hCy,
        by simpa [xCoord_rotate270] using hCx⟩))
  · rcases hIV with ⟨hBx, hBy, hCx, hCy⟩
    exact Or.inl
      ⟨by simpa [heightAboveXAxis_rotate270] using hBy,
        by simpa [xCoord_rotate270] using hBx,
        by simpa [heightAboveXAxis_rotate270] using hCy,
        by simpa [xCoord_rotate270] using hCx⟩

/-- Non-common-closed-quadrant hypotheses transport through a `90` degree
rotation. -/
theorem not_common_closed_quadrant_rotate90
    (B C : Point)
    (hnot_quad :
      ¬ ((0 ≤ xCoord B ∧ 0 ≤ heightAboveXAxis B ∧
          0 ≤ xCoord C ∧ 0 ≤ heightAboveXAxis C) ∨
        (xCoord B ≤ 0 ∧ 0 ≤ heightAboveXAxis B ∧
          xCoord C ≤ 0 ∧ 0 ≤ heightAboveXAxis C) ∨
        (xCoord B ≤ 0 ∧ heightAboveXAxis B ≤ 0 ∧
          xCoord C ≤ 0 ∧ heightAboveXAxis C ≤ 0) ∨
        (0 ≤ xCoord B ∧ heightAboveXAxis B ≤ 0 ∧
          0 ≤ xCoord C ∧ heightAboveXAxis C ≤ 0))) :
      ¬ ((0 ≤ xCoord (rotate90 B) ∧ 0 ≤ heightAboveXAxis (rotate90 B) ∧
          0 ≤ xCoord (rotate90 C) ∧ 0 ≤ heightAboveXAxis (rotate90 C)) ∨
        (xCoord (rotate90 B) ≤ 0 ∧ 0 ≤ heightAboveXAxis (rotate90 B) ∧
          xCoord (rotate90 C) ≤ 0 ∧ 0 ≤ heightAboveXAxis (rotate90 C)) ∨
        (xCoord (rotate90 B) ≤ 0 ∧ heightAboveXAxis (rotate90 B) ≤ 0 ∧
          xCoord (rotate90 C) ≤ 0 ∧ heightAboveXAxis (rotate90 C) ≤ 0) ∨
        (0 ≤ xCoord (rotate90 B) ∧ heightAboveXAxis (rotate90 B) ≤ 0 ∧
          0 ≤ xCoord (rotate90 C) ∧ heightAboveXAxis (rotate90 C) ≤ 0)) := by
  intro hquad
  apply hnot_quad
  rcases hquad with hI | hII | hIII | hIV
  · rcases hI with ⟨hBx, hBy, hCx, hCy⟩
    exact Or.inr (Or.inr (Or.inr
      ⟨by simpa [heightAboveXAxis_rotate90] using hBy,
        by simpa [xCoord_rotate90] using hBx,
        by simpa [heightAboveXAxis_rotate90] using hCy,
        by simpa [xCoord_rotate90] using hCx⟩))
  · rcases hII with ⟨hBx, hBy, hCx, hCy⟩
    exact Or.inl
      ⟨by simpa [heightAboveXAxis_rotate90] using hBy,
        by simpa [xCoord_rotate90] using hBx,
        by simpa [heightAboveXAxis_rotate90] using hCy,
        by simpa [xCoord_rotate90] using hCx⟩
  · rcases hIII with ⟨hBx, hBy, hCx, hCy⟩
    exact Or.inr (Or.inl
      ⟨by simpa [heightAboveXAxis_rotate90] using hBy,
        by simpa [xCoord_rotate90] using hBx,
        by simpa [heightAboveXAxis_rotate90] using hCy,
        by simpa [xCoord_rotate90] using hCx⟩)
  · rcases hIV with ⟨hBx, hBy, hCx, hCy⟩
    exact Or.inr (Or.inr (Or.inl
      ⟨by simpa [heightAboveXAxis_rotate90] using hBy,
        by simpa [xCoord_rotate90] using hBx,
        by simpa [heightAboveXAxis_rotate90] using hCy,
        by simpa [xCoord_rotate90] using hCx⟩))

/-- The shared-half-plane remaining angular part of the relaxed classification.

After the nonpositive-dot and opposite-quadrant cases have been ruled out, the
remaining angular classification consists of adjacent-quadrant feature pairs,
expressed here by the fact that the two centers share one coordinate
half-plane.  Same straight-side and same-corner pairs were already handled by
projection estimates, and adjacent corners along a common side have determinant
at least one.  What remains is a single side--corner--side block at the level
of ray features, up to square symmetry and interchange of the two moving
centers.
-/
theorem relaxedStrictBadPair_shared_halfplane_localizes_to_ray_corner_block
    (B C : Point)
    (hbad : RelaxedStrictBadPair B C)
    (hshare :
      (0 ≤ xCoord B ∧ 0 ≤ xCoord C) ∨
        (xCoord B ≤ 0 ∧ xCoord C ≤ 0) ∨
        (0 ≤ heightAboveXAxis B ∧ 0 ≤ heightAboveXAxis C) ∨
        (heightAboveXAxis B ≤ 0 ∧ heightAboveXAxis C ≤ 0))
    (hnot_quad :
      ¬ ((0 ≤ xCoord B ∧ 0 ≤ heightAboveXAxis B ∧
          0 ≤ xCoord C ∧ 0 ≤ heightAboveXAxis C) ∨
        (xCoord B ≤ 0 ∧ 0 ≤ heightAboveXAxis B ∧
          xCoord C ≤ 0 ∧ 0 ≤ heightAboveXAxis C) ∨
        (xCoord B ≤ 0 ∧ heightAboveXAxis B ≤ 0 ∧
          xCoord C ≤ 0 ∧ heightAboveXAxis C ≤ 0) ∨
        (0 ≤ xCoord B ∧ heightAboveXAxis B ≤ 0 ∧
          0 ≤ xCoord C ∧ heightAboveXAxis C ≤ 0))) :
    RayLocalCornerBlockUpToSymmetry B C := by
  by_cases hdot_nonpos :
      xCoord B * xCoord C + heightAboveXAxis B * heightAboveXAxis C ≤ 0
  · exact False.elim (not_relaxed_bad_dot_nonpos B C hbad hdot_nonpos)
  have hdot_nonneg :
      0 ≤ xCoord B * xCoord C + heightAboveXAxis B * heightAboveXAxis C :=
    le_of_lt (lt_of_not_ge hdot_nonpos)
  rcases hshare with hright | hleft | htop | hbottom
  · exact relaxedStrictBadPair_right_shared_halfplane_localizes_to_ray_corner_block
      B C hbad hright.1 hright.2 hdot_nonneg hnot_quad
  · have hlocal_rot :
        RayLocalCornerBlockUpToSymmetry (rotate180 B) (rotate180 C) :=
      relaxedStrictBadPair_right_shared_halfplane_localizes_to_ray_corner_block
        (rotate180 B) (rotate180 C)
        (relaxedStrictBadPair_rotate180 B C hbad)
        (by simpa [xCoord_rotate180] using hleft.1)
        (by simpa [xCoord_rotate180] using hleft.2)
        (by
          rw [xCoord_rotate180, xCoord_rotate180,
            heightAboveXAxis_rotate180, heightAboveXAxis_rotate180]
          nlinarith [hdot_nonneg])
        (not_common_closed_quadrant_rotate180 B C hnot_quad)
    exact rayLocalCornerBlockUpToSymmetry_of_rotated180_pair B C hlocal_rot
  · have hlocal_rot :
        RayLocalCornerBlockUpToSymmetry (rotate270 B) (rotate270 C) :=
      relaxedStrictBadPair_right_shared_halfplane_localizes_to_ray_corner_block
        (rotate270 B) (rotate270 C)
        (relaxedStrictBadPair_rotate270 B C hbad)
        (by simpa [xCoord_rotate270] using htop.1)
        (by simpa [xCoord_rotate270] using htop.2)
        (by
          rw [xCoord_rotate270, xCoord_rotate270,
            heightAboveXAxis_rotate270, heightAboveXAxis_rotate270]
          nlinarith [hdot_nonneg])
        (not_common_closed_quadrant_rotate270 B C hnot_quad)
    exact rayLocalCornerBlockUpToSymmetry_of_rotated270_pair B C hlocal_rot
  · have hlocal_rot :
        RayLocalCornerBlockUpToSymmetry (rotate90 B) (rotate90 C) :=
      relaxedStrictBadPair_right_shared_halfplane_localizes_to_ray_corner_block
        (rotate90 B) (rotate90 C)
        (relaxedStrictBadPair_rotate90 B C hbad)
        (by simpa [xCoord_rotate90] using neg_nonneg.mpr hbottom.1)
        (by simpa [xCoord_rotate90] using neg_nonneg.mpr hbottom.2)
        (by
          rw [xCoord_rotate90, xCoord_rotate90,
            heightAboveXAxis_rotate90, heightAboveXAxis_rotate90]
          nlinarith [hdot_nonneg])
        (not_common_closed_quadrant_rotate90 B C hnot_quad)
    exact rayLocalCornerBlockUpToSymmetry_of_rotated90_pair B C hlocal_rot

/-- The positive-dot remaining angular part of the relaxed classification.

After the nonpositive-dot case has been ruled out, positive dot product rules
out opposite closed quadrants.  The remaining sign configurations share one
coordinate half-plane, which is the structured angular obligation isolated
above.
-/
theorem relaxedStrictBadPair_pos_dot_not_common_closed_quadrant_localizes_to_ray_corner_block
    (B C : Point)
    (hbad : RelaxedStrictBadPair B C)
    (hdot_pos :
      0 < xCoord B * xCoord C + heightAboveXAxis B * heightAboveXAxis C)
    (hnot_quad :
      ¬ ((0 ≤ xCoord B ∧ 0 ≤ heightAboveXAxis B ∧
          0 ≤ xCoord C ∧ 0 ≤ heightAboveXAxis C) ∨
        (xCoord B ≤ 0 ∧ 0 ≤ heightAboveXAxis B ∧
          xCoord C ≤ 0 ∧ 0 ≤ heightAboveXAxis C) ∨
        (xCoord B ≤ 0 ∧ heightAboveXAxis B ≤ 0 ∧
          xCoord C ≤ 0 ∧ heightAboveXAxis C ≤ 0) ∨
        (0 ≤ xCoord B ∧ heightAboveXAxis B ≤ 0 ∧
          0 ≤ xCoord C ∧ heightAboveXAxis C ≤ 0))) :
    RayLocalCornerBlockUpToSymmetry B C := by
  have hnot_opp :=
    positive_dot_not_opposite_closed_quadrants B C hdot_pos
  have hshare :=
    not_common_not_opposite_closed_quadrants_share_coordinate_halfplane
      B C hnot_quad hnot_opp
  exact
    relaxedStrictBadPair_shared_halfplane_localizes_to_ray_corner_block
      B C hbad hshare hnot_quad

/-- The remaining angular part of the relaxed classification.

Once the two centers are not in a common closed coordinate quadrant, the
informal proof rules out the nonlocal feature pairs: opposite feature
intervals are covered by the nonpositive-dot exclusion, same straight-side and
same-corner pairs were already handled by projection estimates, and adjacent
corners along a common side have determinant at least one.  What remains is a
single side--corner--side block at the level of ray features, up to square
symmetry and interchange of the two moving centers.
-/
theorem relaxedStrictBadPair_not_common_closed_quadrant_localizes_to_ray_corner_block
    (B C : Point)
    (hbad : RelaxedStrictBadPair B C)
    (_hdet_ne : signedDoubleArea origin B C ≠ 0)
    (hnot_quad :
      ¬ ((0 ≤ xCoord B ∧ 0 ≤ heightAboveXAxis B ∧
          0 ≤ xCoord C ∧ 0 ≤ heightAboveXAxis C) ∨
        (xCoord B ≤ 0 ∧ 0 ≤ heightAboveXAxis B ∧
          xCoord C ≤ 0 ∧ 0 ≤ heightAboveXAxis C) ∨
        (xCoord B ≤ 0 ∧ heightAboveXAxis B ≤ 0 ∧
          xCoord C ≤ 0 ∧ heightAboveXAxis C ≤ 0) ∨
        (0 ≤ xCoord B ∧ heightAboveXAxis B ≤ 0 ∧
          0 ≤ xCoord C ∧ heightAboveXAxis C ≤ 0))) :
    RayLocalCornerBlockUpToSymmetry B C := by
  by_cases hdot_nonpos :
      xCoord B * xCoord C + heightAboveXAxis B * heightAboveXAxis C ≤ 0
  · exact False.elim (not_relaxed_bad_dot_nonpos B C hbad hdot_nonpos)
  · exact
      relaxedStrictBadPair_pos_dot_not_common_closed_quadrant_localizes_to_ray_corner_block
        B C hbad (lt_of_not_ge hdot_nonpos) hnot_quad

/-- The origin lies in the open rounded-square exclusion zone. -/
theorem axisAlignedExclusionInterior_origin :
    AxisAlignedExclusionInterior origin := by
  refine ⟨origin, ?_, ?_⟩
  · apply axisAlignedUnitSquareAtOrigin_mem_interior_of_abs_lt
    · simp [origin, xCoord]
    · simp [origin, heightAboveXAxis]
  · simp

/-- If no side of `S` has full unit support in the direction of `T.center`,
then the midpoint of the two centers lies in the interior of `S`.

This is the contrapositive form of the quantitative midpoint obstruction for
one fixed square: every side-coordinate of the midpoint is strictly smaller
than `1 / 2` in absolute value. -/
theorem midpoint_mem_interior_of_no_support
    (S T : UnitSquare)
    (hno_support :
      ¬ ∃ n : Point,
        IsSideNormalOf S n ∧ 0 ≤ inner ℝ (T.center - S.center) n ∧
          (1 : ℝ) ≤ inner ℝ (T.center - S.center) n) :
    let M : Point := (1 / 2 : ℝ) • (S.center + T.center)
    M ∈ interior S.carrier := by
  intro M
  have hsupport_lt (n : Point)
      (hn : IsSideNormalOf S n)
      (hface : 0 ≤ inner ℝ (T.center - S.center) n) :
      inner ℝ (T.center - S.center) n < (1 : ℝ) := by
    by_contra hnot
    exact hno_support ⟨n, hn, hface, le_of_not_gt hnot⟩
  rcases S.isUnitSquare with ⟨e, f, he_norm, hf_norm, hef, hcarrier⟩
  have hside_e : IsSideNormalOf S e :=
    ⟨e, f, he_norm, hf_norm, hef, hcarrier, Or.inl rfl⟩
  have hside_f : IsSideNormalOf S f :=
    ⟨e, f, he_norm, hf_norm, hef, hcarrier, Or.inr (Or.inr (Or.inl rfl))⟩
  have hmid (n : Point) :
      inner ℝ (M - S.center) n =
        (1 / 2 : ℝ) * inner ℝ (T.center - S.center) n := by
    dsimp [M]
    rw [show ((1 / 2 : ℝ) • (S.center + T.center)) - S.center =
        (1 / 2 : ℝ) • (T.center - S.center) by
      ext i
      simp
      ring]
    rw [real_inner_smul_left]
  have hcoord_lt (n : Point) (hn : IsSideNormalOf S n) :
      |inner ℝ (M - S.center) n| < (1 / 2 : ℝ) := by
    by_cases hface : 0 ≤ inner ℝ (T.center - S.center) n
    · have hsup_lt := hsupport_lt n hn hface
      have hmid_nonneg : 0 ≤ inner ℝ (M - S.center) n := by
        rw [hmid]
        nlinarith
      rw [abs_of_nonneg hmid_nonneg]
      rw [hmid]
      nlinarith
    · have hface_neg : 0 ≤ inner ℝ (T.center - S.center) (-n) := by
        simpa using neg_nonneg.mpr (le_of_not_ge hface)
      have hn_neg : IsSideNormalOf S (-n) := isSideNormalOf_neg S n hn
      have hsup_neg_lt := hsupport_lt (-n) hn_neg hface_neg
      have hmid_nonpos : inner ℝ (M - S.center) n ≤ 0 := by
        rw [hmid]
        nlinarith [le_of_not_ge hface]
      rw [abs_of_nonpos hmid_nonpos]
      have hmid_neg :
          inner ℝ (M - S.center) (-n) =
            -inner ℝ (M - S.center) n := by
        rw [inner_neg_right]
      rw [← hmid_neg]
      rw [hmid]
      nlinarith
  exact unit_square_mem_interior_of_abs_inner_lt S M e f
    he_norm hf_norm hef hcarrier
    (hcoord_lt e hside_e) (hcoord_lt f hside_f)

/-- The relaxed center-only classification from the exposition: every strict
relaxed bad pair is local to one corner at the level of ray features, after a
square symmetry and possibly interchanging the two moving centers. -/
theorem relaxed_strict_bad_pair_localizes_to_ray_corner_block
    (B C : Point)
    (hbad : RelaxedStrictBadPair B C) :
    RayLocalCornerBlockUpToSymmetry B C := by
  classical
  have hdet_ne := relaxedStrictBadPair_signedDoubleArea_ne_zero B C hbad
  by_cases hquad :
      (0 ≤ xCoord B ∧ 0 ≤ heightAboveXAxis B ∧
        0 ≤ xCoord C ∧ 0 ≤ heightAboveXAxis C) ∨
      (xCoord B ≤ 0 ∧ 0 ≤ heightAboveXAxis B ∧
        xCoord C ≤ 0 ∧ 0 ≤ heightAboveXAxis C) ∨
      (xCoord B ≤ 0 ∧ heightAboveXAxis B ≤ 0 ∧
        xCoord C ≤ 0 ∧ heightAboveXAxis C ≤ 0) ∨
      (0 ≤ xCoord B ∧ heightAboveXAxis B ≤ 0 ∧
        0 ≤ xCoord C ∧ heightAboveXAxis C ≤ 0)
  · exact rayLocalCornerBlockUpToSymmetry_of_common_closed_quadrant
      B C hbad hdet_ne hquad
  · exact relaxedStrictBadPair_not_common_closed_quadrant_localizes_to_ray_corner_block
      B C hbad hdet_ne hquad

/-- The determinant of a real `2 × 2` matrix with orthonormal rows has square
one.  This is the scalar orientation split used in the square-overlap
algebra. -/
theorem orthonormal_rows_det_sq
    (α β γ δ : ℝ)
    (hrow1 : α ^ 2 + β ^ 2 = 1)
    (hrow2 : γ ^ 2 + δ ^ 2 = 1)
    (horth : α * γ + β * δ = 0) :
    (α * δ - β * γ) ^ 2 = 1 := by
  have hidentity :
      (α * δ - β * γ) ^ 2 + (α * γ + β * δ) ^ 2 =
        (α ^ 2 + β ^ 2) * (γ ^ 2 + δ ^ 2) := by
    ring
  nlinarith

/-- An orthonormal `2 × 2` row frame is either positively or negatively
oriented. -/
theorem orthonormal_rows_det_eq_or
    (α β γ δ : ℝ)
    (hrow1 : α ^ 2 + β ^ 2 = 1)
    (hrow2 : γ ^ 2 + δ ^ 2 = 1)
    (horth : α * γ + β * δ = 0) :
    α * δ - β * γ = 1 ∨ α * δ - β * γ = -1 := by
  exact sq_eq_one_iff.mp (orthonormal_rows_det_sq α β γ δ hrow1 hrow2 horth)

/-- Positive orientation turns the second row into the left rotation of the
first row. -/
theorem orthonormal_rows_pos_orientation
    (α β γ δ : ℝ)
    (hrow1 : α ^ 2 + β ^ 2 = 1)
    (horth : α * γ + β * δ = 0)
    (hdet : α * δ - β * γ = 1) :
    γ = -β ∧ δ = α := by
  have hγ :
      (α ^ 2 + β ^ 2) * γ = -β := by
    calc
      (α ^ 2 + β ^ 2) * γ =
          α * (α * γ + β * δ) - β * (α * δ - β * γ) := by ring
      _ = -β := by rw [horth, hdet]; ring
  have hδ :
      (α ^ 2 + β ^ 2) * δ = α := by
    calc
      (α ^ 2 + β ^ 2) * δ =
          β * (α * γ + β * δ) + α * (α * δ - β * γ) := by ring
      _ = α := by rw [horth, hdet]; ring
  rw [hrow1] at hγ hδ
  exact ⟨by simpa using hγ, by simpa using hδ⟩

/-- Negative orientation turns the second row into the right rotation of the
first row. -/
theorem orthonormal_rows_neg_orientation
    (α β γ δ : ℝ)
    (hrow1 : α ^ 2 + β ^ 2 = 1)
    (horth : α * γ + β * δ = 0)
    (hdet : α * δ - β * γ = -1) :
    γ = β ∧ δ = -α := by
  have hγ :
      (α ^ 2 + β ^ 2) * γ = β := by
    calc
      (α ^ 2 + β ^ 2) * γ =
          α * (α * γ + β * δ) - β * (α * δ - β * γ) := by ring
      _ = β := by rw [horth, hdet]; ring
  have hδ :
      (α ^ 2 + β ^ 2) * δ = -α := by
    calc
      (α ^ 2 + β ^ 2) * δ =
          β * (α * γ + β * δ) + α * (α * δ - β * γ) := by ring
      _ = -α := by rw [horth, hdet]; ring
  rw [hrow1] at hγ hδ
  exact ⟨by simpa using hγ, by simpa using hδ⟩

/-- A strict scalar margin remains non-strict after multiplying by some
factor greater than one. -/
theorem exists_one_lt_mul_abs_le_of_abs_lt
    (z B : ℝ) (h : |z| < B) :
    ∃ lam : ℝ, 1 < lam ∧ lam * |z| ≤ B := by
  have hBpos : 0 < B := lt_of_le_of_lt (abs_nonneg z) h
  by_cases hz : |z| = 0
  · refine ⟨2, by norm_num, ?_⟩
    rw [hz]
    linarith
  · have hzpos : 0 < |z| := lt_of_le_of_ne (abs_nonneg z) (Ne.symm hz)
    let lam : ℝ := (1 + B / |z|) / 2
    refine ⟨lam, ?_, ?_⟩
    · dsimp [lam]
      have hratio : 1 < B / |z| := by
        rw [one_lt_div hzpos]
        simpa using h
      linarith
    · dsimp [lam]
      have hmul :
          ((1 + B / |z|) / 2) * |z| = (|z| + B) / 2 := by
        field_simp [hz]
      rw [hmul]
      linarith

/-- Four strict scalar margins have a common scale factor greater than one
which preserves all four margins non-strictly. -/
theorem exists_common_one_lt_mul_abs_le_four
    (z₁ z₂ z₃ z₄ B₁ B₂ B₃ B₄ : ℝ)
    (h₁ : |z₁| < B₁)
    (h₂ : |z₂| < B₂)
    (h₃ : |z₃| < B₃)
    (h₄ : |z₄| < B₄) :
    ∃ lam : ℝ, 1 < lam ∧
      lam * |z₁| ≤ B₁ ∧ lam * |z₂| ≤ B₂ ∧
        lam * |z₃| ≤ B₃ ∧ lam * |z₄| ≤ B₄ := by
  rcases exists_one_lt_mul_abs_le_of_abs_lt z₁ B₁ h₁ with ⟨lam₁, hlam₁, hz₁⟩
  rcases exists_one_lt_mul_abs_le_of_abs_lt z₂ B₂ h₂ with ⟨lam₂, hlam₂, hz₂⟩
  rcases exists_one_lt_mul_abs_le_of_abs_lt z₃ B₃ h₃ with ⟨lam₃, hlam₃, hz₃⟩
  rcases exists_one_lt_mul_abs_le_of_abs_lt z₄ B₄ h₄ with ⟨lam₄, hlam₄, hz₄⟩
  let lam : ℝ := min (min lam₁ lam₂) (min lam₃ lam₄)
  have hlam : 1 < lam := by
    dsimp [lam]
    exact lt_min (lt_min hlam₁ hlam₂) (lt_min hlam₃ hlam₄)
  refine ⟨lam, hlam, ?_, ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (min_le_of_left_le (min_le_left _ _))
      (abs_nonneg z₁)).trans hz₁
  · exact (mul_le_mul_of_nonneg_right (min_le_of_left_le (min_le_right _ _))
      (abs_nonneg z₂)).trans hz₂
  · exact (mul_le_mul_of_nonneg_right (min_le_of_right_le (min_le_left _ _))
      (abs_nonneg z₃)).trans hz₃
  · exact (mul_le_mul_of_nonneg_right (min_le_of_right_le (min_le_right _ _))
      (abs_nonneg z₄)).trans hz₄

/-- Coordinates of a first-quadrant unit vector are at most one. -/
theorem nonneg_unit_coord_le_one
    (a b : ℝ)
    (_ha0 : 0 ≤ a)
    (_hb0 : 0 ≤ b)
    (hunit : a ^ 2 + b ^ 2 = 1) :
    a ≤ 1 ∧ b ≤ 1 := by
  constructor
  · nlinarith [sq_nonneg b, sq_nonneg (a - 1)]
  · nlinarith [sq_nonneg a, sq_nonneg (b - 1)]

/-- A finite closed-interval intersection helper for three lower and three
upper bounds. -/
theorem exists_between_three_lowers_uppers
    (L₀ L₁ L₂ U₀ U₁ U₂ : ℝ)
    (h00 : L₀ ≤ U₀) (h01 : L₀ ≤ U₁) (h02 : L₀ ≤ U₂)
    (h10 : L₁ ≤ U₀) (h11 : L₁ ≤ U₁) (h12 : L₁ ≤ U₂)
    (h20 : L₂ ≤ U₀) (h21 : L₂ ≤ U₁) (h22 : L₂ ≤ U₂) :
    ∃ x : ℝ,
      L₀ ≤ x ∧ L₁ ≤ x ∧ L₂ ≤ x ∧
        x ≤ U₀ ∧ x ≤ U₁ ∧ x ≤ U₂ := by
  let x : ℝ := max (max L₀ L₁) L₂
  refine ⟨x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_trans (le_max_left L₀ L₁) (le_max_left (max L₀ L₁) L₂)
  · exact le_trans (le_max_right L₀ L₁) (le_max_left (max L₀ L₁) L₂)
  · exact le_max_right (max L₀ L₁) L₂
  · dsimp [x]
    exact max_le (max_le h00 h10) h20
  · dsimp [x]
    exact max_le (max_le h01 h11) h21
  · dsimp [x]
    exact max_le (max_le h02 h12) h22

/-- A finite closed-interval intersection helper for four lower and four upper
bounds. -/
theorem exists_between_four_lowers_uppers
    (L₀ L₁ L₂ L₃ U₀ U₁ U₂ U₃ : ℝ)
    (h00 : L₀ ≤ U₀) (h01 : L₀ ≤ U₁) (h02 : L₀ ≤ U₂) (h03 : L₀ ≤ U₃)
    (h10 : L₁ ≤ U₀) (h11 : L₁ ≤ U₁) (h12 : L₁ ≤ U₂) (h13 : L₁ ≤ U₃)
    (h20 : L₂ ≤ U₀) (h21 : L₂ ≤ U₁) (h22 : L₂ ≤ U₂) (h23 : L₂ ≤ U₃)
    (h30 : L₃ ≤ U₀) (h31 : L₃ ≤ U₁) (h32 : L₃ ≤ U₂) (h33 : L₃ ≤ U₃) :
    ∃ x : ℝ,
      L₀ ≤ x ∧ L₁ ≤ x ∧ L₂ ≤ x ∧ L₃ ≤ x ∧
        x ≤ U₀ ∧ x ≤ U₁ ∧ x ≤ U₂ ∧ x ≤ U₃ := by
  let x : ℝ := max (max (max L₀ L₁) L₂) L₃
  refine ⟨x, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_trans (le_trans (le_max_left L₀ L₁)
      (le_max_left (max L₀ L₁) L₂)) (le_max_left (max (max L₀ L₁) L₂) L₃)
  · exact le_trans (le_trans (le_max_right L₀ L₁)
      (le_max_left (max L₀ L₁) L₂)) (le_max_left (max (max L₀ L₁) L₂) L₃)
  · exact le_trans (le_max_right (max L₀ L₁) L₂)
      (le_max_left (max (max L₀ L₁) L₂) L₃)
  · exact le_max_right (max (max L₀ L₁) L₂) L₃
  · dsimp [x]
    exact max_le (max_le (max_le h00 h10) h20) h30
  · dsimp [x]
    exact max_le (max_le (max_le h01 h11) h21) h31
  · dsimp [x]
    exact max_le (max_le (max_le h02 h12) h22) h32
  · dsimp [x]
    exact max_le (max_le (max_le h03 h13) h23) h33

set_option maxHeartbeats 1000000 in
-- The interval proof below repeatedly clears positive denominators in a
-- four-by-four SAT grid; the default heartbeat limit is too small for this
-- local arithmetic normalization.
/-- Displacement-space form of the closed first-quadrant rectangle SAT
statement.  The intervals of admissible `(dx,dy)` for the fixed square and
the rotated square intersect. -/
lemma closed_rotation_rectangles_intersect_of_sat_nonneg
    (a b X Y : ℝ)
    (ha0 : 0 ≤ a)
    (hb0 : 0 ≤ b)
    (hunit : a ^ 2 + b ^ 2 = 1)
    (hT1 : |a * X + b * Y| ≤ (a + b) / 2 + (1 / 2 : ℝ))
    (hT2 : |-b * X + a * Y| ≤ (b + a) / 2 + (1 / 2 : ℝ))
    (hS1 : |X| ≤ (1 / 2 : ℝ) + (a + b) / 2)
    (hS2 : |Y| ≤ (1 / 2 : ℝ) + (b + a) / 2) :
    ∃ dx dy : ℝ,
      |X + dx| ≤ (1 / 2 : ℝ) ∧ |Y + dy| ≤ (1 / 2 : ℝ) ∧
        |a * dx + b * dy| ≤ (1 / 2 : ℝ) ∧
          |-b * dx + a * dy| ≤ (1 / 2 : ℝ) := by
  by_cases hb_eq : b = 0
  · have ha_sq : a ^ 2 = 1 := by nlinarith
    have ha_eq : a = 1 := by
      rcases sq_eq_one_iff.mp ha_sq with ha | ha
      · exact ha
      · nlinarith
    have hX_le_one : |X| ≤ (1 : ℝ) := by
      have h := hS1
      rw [ha_eq, hb_eq] at h
      norm_num at h ⊢
      exact h
    have hY_le_one : |Y| ≤ (1 : ℝ) := by
      have h := hS2
      rw [ha_eq, hb_eq] at h
      norm_num at h ⊢
      exact h
    refine ⟨-X / 2, -Y / 2, ?_, ?_, ?_, ?_⟩
    · rw [abs_le] at hX_le_one ⊢
      constructor <;> nlinarith
    · rw [abs_le] at hY_le_one ⊢
      constructor <;> nlinarith
    · simpa [ha_eq, hb_eq, abs_neg, abs_div] using
        (div_le_div_of_nonneg_right hX_le_one (by norm_num : (0 : ℝ) ≤ 2))
    · simpa [ha_eq, hb_eq, abs_neg, abs_div] using
        (div_le_div_of_nonneg_right hY_le_one (by norm_num : (0 : ℝ) ≤ 2))
  · by_cases ha_eq_zero : a = 0
    · have hb_sq : b ^ 2 = 1 := by nlinarith
      have hb_eq_one : b = 1 := by
        rcases sq_eq_one_iff.mp hb_sq with hb | hb
        · exact hb
        · nlinarith
      have hX_le_one : |X| ≤ (1 : ℝ) := by
        have h := hS1
        rw [ha_eq_zero, hb_eq_one] at h
        norm_num at h ⊢
        exact h
      have hY_le_one : |Y| ≤ (1 : ℝ) := by
        have h := hS2
        rw [ha_eq_zero, hb_eq_one] at h
        norm_num at h ⊢
        exact h
      refine ⟨-X / 2, -Y / 2, ?_, ?_, ?_, ?_⟩
      · rw [abs_le] at hX_le_one ⊢
        constructor <;> nlinarith
      · rw [abs_le] at hY_le_one ⊢
        constructor <;> nlinarith
      · simpa [ha_eq_zero, hb_eq_one, abs_neg, abs_div] using
          (div_le_div_of_nonneg_right hY_le_one (by norm_num : (0 : ℝ) ≤ 2))
      · simpa [ha_eq_zero, hb_eq_one, abs_neg, abs_div] using
          (div_le_div_of_nonneg_right hX_le_one (by norm_num : (0 : ℝ) ≤ 2))
    · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_eq_zero)
      have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb_eq)
      rcases abs_le.mp hT1 with ⟨hT1lo, hT1hi⟩
      rcases abs_le.mp hT2 with ⟨hT2lo, hT2hi⟩
      rcases abs_le.mp hS1 with ⟨hS1lo, hS1hi⟩
      rcases abs_le.mp hS2 with ⟨hS2lo, hS2hi⟩
      let L₀ : ℝ := -(1 / 2 : ℝ) - X
      let L₁ : ℝ := (-(1 / 2 : ℝ) - b / 2 + b * Y) / a
      let L₂ : ℝ := (-a / 2 - a * Y - (1 / 2 : ℝ)) / b
      let L₃ : ℝ := -(a + b) / 2
      let U₀ : ℝ := (1 / 2 : ℝ) - X
      let U₁ : ℝ := ((1 / 2 : ℝ) + b / 2 + b * Y) / a
      let U₂ : ℝ := (a / 2 - a * Y + (1 / 2 : ℝ)) / b
      let U₃ : ℝ := (a + b) / 2
      rcases exists_between_four_lowers_uppers L₀ L₁ L₂ L₃ U₀ U₁ U₂ U₃
          (by dsimp [L₀, U₀]; linarith)
          (by
            dsimp [L₀, U₁]
            field_simp [ha_pos.ne']
            nlinarith [hT1lo])
          (by
            dsimp [L₀, U₂]
            field_simp [hb_pos.ne']
            nlinarith [hT2hi])
          (by
            dsimp [L₀, U₃]
            nlinarith [hS1lo])
          (by
            dsimp [L₁, U₀]
            field_simp [ha_pos.ne']
            nlinarith [hT1hi])
          (by
            dsimp [L₁, U₁]
            change (-(1 / 2 : ℝ) - b / 2 + b * Y) * a⁻¹ ≤
              ((1 / 2 : ℝ) + b / 2 + b * Y) * a⁻¹
            exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr ha_pos.le))
          (by
            dsimp [L₁, U₂]
            field_simp [ha_pos.ne', hb_pos.ne']
            nlinarith [hS2lo, hunit])
          (by
            dsimp [L₁, U₃]
            field_simp [ha_pos.ne']
            nlinarith [hS2hi, hunit])
          (by
            dsimp [L₂, U₀]
            field_simp [hb_pos.ne']
            nlinarith [hT2lo])
          (by
            dsimp [L₂, U₁]
            field_simp [ha_pos.ne', hb_pos.ne']
            nlinarith [hS2hi, hunit])
          (by
            dsimp [L₂, U₂]
            change (-a / 2 - a * Y - (1 / 2 : ℝ)) * b⁻¹ ≤
              (a / 2 - a * Y + (1 / 2 : ℝ)) * b⁻¹
            exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hb_pos.le))
          (by
            dsimp [L₂, U₃]
            field_simp [hb_pos.ne']
            nlinarith [hS2lo, hunit])
          (by
            dsimp [L₃, U₀]
            nlinarith [hS1hi])
          (by
            dsimp [L₃, U₁]
            field_simp [ha_pos.ne']
            nlinarith [hS2lo, hunit])
          (by
            dsimp [L₃, U₂]
            field_simp [hb_pos.ne']
            nlinarith [hS2hi, hunit])
          (by
            dsimp [L₃, U₃]
            linarith)
        with ⟨dx, hL₀dx, hL₁dx, hL₂dx, hL₃dx, hdxU₀, hdxU₁, hdxU₂, hdxU₃⟩
      have hL₁dx_mul : (-(1 / 2 : ℝ) - b / 2 + b * Y) ≤ a * dx := by
        have h := mul_le_mul_of_nonneg_left hL₁dx ha_pos.le
        dsimp [L₁] at h
        field_simp [ha_pos.ne'] at h
        linarith
      have hdxU₁_mul : a * dx ≤ (1 / 2 : ℝ) + b / 2 + b * Y := by
        have h := mul_le_mul_of_nonneg_left hdxU₁ ha_pos.le
        dsimp [U₁] at h
        field_simp [ha_pos.ne'] at h
        linarith
      have hL₂dx_mul : (-a / 2 - a * Y - (1 / 2 : ℝ)) ≤ b * dx := by
        have h := mul_le_mul_of_nonneg_left hL₂dx hb_pos.le
        dsimp [L₂] at h
        field_simp [hb_pos.ne'] at h
        linarith
      have hdxU₂_mul : b * dx ≤ a / 2 - a * Y + (1 / 2 : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hdxU₂ hb_pos.le
        dsimp [U₂] at h
        field_simp [hb_pos.ne'] at h
        linarith
      let M₀ : ℝ := -(1 / 2 : ℝ) - Y
      let M₁ : ℝ := (-(1 / 2 : ℝ) - a * dx) / b
      let M₂ : ℝ := (-(1 / 2 : ℝ) + b * dx) / a
      let N₀ : ℝ := (1 / 2 : ℝ) - Y
      let N₁ : ℝ := ((1 / 2 : ℝ) - a * dx) / b
      let N₂ : ℝ := ((1 / 2 : ℝ) + b * dx) / a
      rcases exists_between_three_lowers_uppers M₀ M₁ M₂ N₀ N₁ N₂
          (by dsimp [M₀, N₀]; linarith)
          (by
            dsimp [M₀, N₁]
            field_simp [hb_pos.ne']
            nlinarith [hdxU₁_mul])
          (by
            dsimp [M₀, N₂]
            field_simp [ha_pos.ne']
            nlinarith [hL₂dx_mul])
          (by
            dsimp [M₁, N₀]
            field_simp [hb_pos.ne']
            nlinarith [hL₁dx_mul])
          (by
            dsimp [M₁, N₁]
            change (-(1 / 2 : ℝ) - a * dx) * b⁻¹ ≤
              ((1 / 2 : ℝ) - a * dx) * b⁻¹
            exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hb_pos.le))
          (by
            dsimp [M₁, N₂]
            field_simp [ha_pos.ne', hb_pos.ne']
            have hL₃dx' : -(a + b) / 2 ≤ dx := by simpa [L₃] using hL₃dx
            nlinarith [hL₃dx', hunit])
          (by
            dsimp [M₂, N₀]
            field_simp [ha_pos.ne']
            nlinarith [hdxU₂_mul])
          (by
            dsimp [M₂, N₁]
            field_simp [ha_pos.ne', hb_pos.ne']
            have hdxU₃' : dx ≤ (a + b) / 2 := by simpa [U₃] using hdxU₃
            nlinarith [hdxU₃', hunit])
          (by
            dsimp [M₂, N₂]
            change (-(1 / 2 : ℝ) + b * dx) * a⁻¹ ≤
              ((1 / 2 : ℝ) + b * dx) * a⁻¹
            exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr ha_pos.le))
        with ⟨dy, hM₀dy, hM₁dy, hM₂dy, hdyN₀, hdyN₁, hdyN₂⟩
      refine ⟨dx, dy, ?_, ?_, ?_, ?_⟩
      · rw [abs_le]
        dsimp [L₀, U₀] at hL₀dx hdxU₀
        constructor <;> linarith
      · rw [abs_le]
        dsimp [M₀, N₀] at hM₀dy hdyN₀
        constructor <;> linarith
      · rw [abs_le]
        dsimp [M₁, N₁] at hM₁dy hdyN₁
        constructor
        · have h := mul_le_mul_of_nonneg_left hM₁dy hb_pos.le
          field_simp [hb_pos.ne'] at h
          nlinarith
        · have h := mul_le_mul_of_nonneg_left hdyN₁ hb_pos.le
          field_simp [hb_pos.ne'] at h
          nlinarith
      · rw [abs_le]
        dsimp [M₂, N₂] at hM₂dy hdyN₂
        constructor
        · have h := mul_le_mul_of_nonneg_left hM₂dy ha_pos.le
          field_simp [ha_pos.ne'] at h
          nlinarith
        · have h := mul_le_mul_of_nonneg_left hdyN₂ ha_pos.le
          field_simp [ha_pos.ne'] at h
          nlinarith

/-- Closed scalar two-coordinate core for one oriented rotation frame.  This
is the normalized remaining polytope statement after splitting an orthonormal
`2 × 2` matrix by determinant and reducing to the first quadrant. -/
theorem square_minkowski_witness_closed_rotation_nonneg_algebra
    (a b X Y : ℝ)
    (ha0 : 0 ≤ a)
    (hb0 : 0 ≤ b)
    (hunit : a ^ 2 + b ^ 2 = 1)
    (hT1 : |a * X + b * Y| ≤ (a + b) / 2 + (1 / 2 : ℝ))
    (hT2 : |-b * X + a * Y| ≤ (b + a) / 2 + (1 / 2 : ℝ))
    (hS1 : |X| ≤ (1 / 2 : ℝ) + (a + b) / 2)
    (hS2 : |Y| ≤ (1 / 2 : ℝ) + (b + a) / 2) :
    ∃ xS yS xT yT : ℝ,
      |xS| ≤ (1 / 2 : ℝ) ∧ |yS| ≤ (1 / 2 : ℝ) ∧
        |xT| ≤ (1 / 2 : ℝ) ∧ |yT| ≤ (1 / 2 : ℝ) ∧
          X = xS - (xT * a + yT * (-b)) ∧
            Y = yS - (xT * b + yT * a) := by
  rcases closed_rotation_rectangles_intersect_of_sat_nonneg a b X Y
      ha0 hb0 hunit hT1 hT2 hS1 hS2 with
    ⟨dx, dy, hSx, hSy, hTx, hTy⟩
  let xS : ℝ := X + dx
  let yS : ℝ := Y + dy
  let xT : ℝ := a * dx + b * dy
  let yT : ℝ := -b * dx + a * dy
  refine ⟨xS, yS, xT, yT, hSx, hSy, hTx, hTy, ?_, ?_⟩
  · dsimp [xS, xT, yT]
    have hdx :
        (a * dx + b * dy) * a + (-b * dx + a * dy) * -b =
          dx * (a ^ 2 + b ^ 2) := by ring
    rw [hdx, hunit]
    ring
  · dsimp [yS, xT, yT]
    have hdy :
        (a * dx + b * dy) * b + (-b * dx + a * dy) * a =
          dy * (a ^ 2 + b ^ 2) := by ring
    rw [hdy, hunit]
    ring

/-- Closed scalar two-coordinate core for one oriented rotation frame.  This
reduces arbitrary signs of the rotation coordinates to the first-quadrant
statement by reflecting the displacement and the witness coordinates. -/
theorem square_minkowski_witness_closed_rotation_algebra
    (a b X Y : ℝ)
    (hunit : a ^ 2 + b ^ 2 = 1)
    (hT1 : |a * X + b * Y| ≤ (|a| + |b|) / 2 + (1 / 2 : ℝ))
    (hT2 : |-b * X + a * Y| ≤ (|b| + |a|) / 2 + (1 / 2 : ℝ))
    (hS1 : |X| ≤ (1 / 2 : ℝ) + (|a| + |b|) / 2)
    (hS2 : |Y| ≤ (1 / 2 : ℝ) + (|b| + |a|) / 2) :
    ∃ xS yS xT yT : ℝ,
      |xS| ≤ (1 / 2 : ℝ) ∧ |yS| ≤ (1 / 2 : ℝ) ∧
        |xT| ≤ (1 / 2 : ℝ) ∧ |yT| ≤ (1 / 2 : ℝ) ∧
          X = xS - (xT * a + yT * (-b)) ∧
            Y = yS - (xT * b + yT * a) := by
  by_cases ha0 : 0 ≤ a
  · by_cases hb0 : 0 ≤ b
    · exact square_minkowski_witness_closed_rotation_nonneg_algebra a b X Y
        ha0 hb0 hunit
        (by simpa [abs_of_nonneg ha0, abs_of_nonneg hb0] using hT1)
        (by simpa [abs_of_nonneg ha0, abs_of_nonneg hb0] using hT2)
        (by simpa [abs_of_nonneg ha0, abs_of_nonneg hb0] using hS1)
        (by simpa [abs_of_nonneg ha0, abs_of_nonneg hb0] using hS2)
    · have hb0' : 0 ≤ -b := by linarith
      have hb_nonpos : b ≤ 0 := le_of_not_ge hb0
      rcases square_minkowski_witness_closed_rotation_nonneg_algebra a (-b) X (-Y)
          ha0 hb0'
          (by simpa using hunit)
          (by
            have hrewrite : a * X + (-b) * (-Y) = a * X + b * Y := by ring
            simpa [hrewrite, abs_of_nonneg ha0, abs_of_nonpos hb_nonpos] using hT1)
          (by
            have hrewrite : -(-b) * X + a * (-Y) = -( -b * X + a * Y) := by ring
            have hflip : |b * X - a * Y| = |-b * X + a * Y| := by
              rw [show b * X - a * Y = -(-b * X + a * Y) by ring, abs_neg]
            have hT2' : |b * X - a * Y| ≤ (a + -b) / 2 + (1 / 2 : ℝ) := by
              rw [hflip]
              simpa [abs_of_nonneg ha0, abs_of_nonpos hb_nonpos,
                add_comm] using hT2
            simpa [hrewrite, abs_neg, abs_of_nonneg ha0, abs_of_nonpos hb_nonpos,
              add_comm] using hT2')
          (by simpa [abs_of_nonneg ha0, abs_of_nonpos hb_nonpos] using hS1)
          (by simpa [abs_of_nonneg ha0, abs_of_nonpos hb_nonpos] using hS2) with
        ⟨xS, yS, xT, yT, hxS, hyS, hxT, hyT, hX, hYneg⟩
      refine ⟨xS, -yS, xT, -yT, hxS, ?_, hxT, ?_, ?_, ?_⟩
      · simpa [abs_neg] using hyS
      · simpa [abs_neg] using hyT
      · simpa [sub_eq_add_neg, add_comm, mul_comm, mul_left_comm, mul_assoc] using hX
      · have hY := congrArg Neg.neg hYneg
        simpa [sub_eq_add_neg, add_comm, mul_comm, mul_left_comm, mul_assoc] using hY
  · have ha0' : 0 ≤ -a := by linarith
    have ha_nonpos : a ≤ 0 := le_of_not_ge ha0
    by_cases hb0 : 0 ≤ b
    · rcases square_minkowski_witness_closed_rotation_nonneg_algebra (-a) b (-X) Y
          ha0' hb0
          (by simpa using hunit)
          (by
            have hrewrite : (-a) * (-X) + b * Y = a * X + b * Y := by ring
            simpa [hrewrite, abs_of_nonpos ha_nonpos, abs_of_nonneg hb0] using hT1)
          (by
            have hrewrite : -b * (-X) + (-a) * Y = -( -b * X + a * Y) := by ring
            have hflip : |b * X - a * Y| = |-b * X + a * Y| := by
              rw [show b * X - a * Y = -(-b * X + a * Y) by ring, abs_neg]
            have hT2' : |b * X - a * Y| ≤ (b + -a) / 2 + (1 / 2 : ℝ) := by
              rw [hflip]
              simpa [abs_of_nonpos ha_nonpos, abs_of_nonneg hb0,
                add_comm] using hT2
            simpa [hrewrite, abs_neg, abs_of_nonpos ha_nonpos, abs_of_nonneg hb0,
              add_comm] using hT2')
          (by simpa [abs_of_nonpos ha_nonpos, abs_of_nonneg hb0] using hS1)
          (by simpa [abs_of_nonpos ha_nonpos, abs_of_nonneg hb0] using hS2) with
        ⟨xS, yS, xT, yT, hxS, hyS, hxT, hyT, hXneg, hY⟩
      refine ⟨-xS, yS, xT, -yT, ?_, hyS, hxT, ?_, ?_, ?_⟩
      · simpa [abs_neg] using hxS
      · simpa [abs_neg] using hyT
      · have hX := congrArg Neg.neg hXneg
        simpa [sub_eq_add_neg, add_comm, mul_comm, mul_left_comm, mul_assoc] using hX
      · simpa [sub_eq_add_neg, add_comm, mul_comm, mul_left_comm, mul_assoc] using hY
    · have hb0' : 0 ≤ -b := by linarith
      have hb_nonpos : b ≤ 0 := le_of_not_ge hb0
      rcases square_minkowski_witness_closed_rotation_nonneg_algebra (-a) (-b) (-X) (-Y)
          ha0' hb0'
          (by simpa using hunit)
          (by
            have hrewrite : (-a) * (-X) + (-b) * (-Y) = a * X + b * Y := by ring
            simpa [hrewrite, abs_of_nonpos ha_nonpos, abs_of_nonpos hb_nonpos] using hT1)
          (by
            have hrewrite : -(-b) * (-X) + (-a) * (-Y) = -b * X + a * Y := by ring
            simpa [hrewrite, abs_of_nonpos ha_nonpos, abs_of_nonpos hb_nonpos] using hT2)
          (by simpa [abs_of_nonpos ha_nonpos, abs_of_nonpos hb_nonpos] using hS1)
          (by simpa [abs_of_nonpos ha_nonpos, abs_of_nonpos hb_nonpos] using hS2) with
        ⟨xS, yS, xT, yT, hxS, hyS, hxT, hyT, hXneg, hYneg⟩
      refine ⟨-xS, -yS, xT, yT, ?_, ?_, hxT, hyT, ?_, ?_⟩
      · simpa [abs_neg] using hxS
      · simpa [abs_neg] using hyS
      · have hX := congrArg Neg.neg hXneg
        simpa [sub_eq_add_neg, add_comm, mul_comm, mul_left_comm, mul_assoc] using hX
      · have hY := congrArg Neg.neg hYneg
        simpa [sub_eq_add_neg, add_comm, mul_comm, mul_left_comm, mul_assoc] using hY

/-- Closed scalar two-coordinate core of the strict square separating-axis
theorem.  This is the remaining non-strict polytope statement: the four
closed non-separation inequalities put `(X,Y)` in the closed Minkowski sum of
the two closed coordinate squares. -/
theorem square_minkowski_witness_closed_algebra
    (α β γ δ X Y : ℝ)
    (hrow1 : α ^ 2 + β ^ 2 = 1)
    (hrow2 : γ ^ 2 + δ ^ 2 = 1)
    (horth : α * γ + β * δ = 0)
    (hT1 : |α * X + β * Y| ≤ (|α| + |β|) / 2 + (1 / 2 : ℝ))
    (hT2 : |γ * X + δ * Y| ≤ (|γ| + |δ|) / 2 + (1 / 2 : ℝ))
    (hS1 : |X| ≤ (1 / 2 : ℝ) + (|α| + |γ|) / 2)
    (hS2 : |Y| ≤ (1 / 2 : ℝ) + (|β| + |δ|) / 2) :
    ∃ xS yS xT yT : ℝ,
      |xS| ≤ (1 / 2 : ℝ) ∧ |yS| ≤ (1 / 2 : ℝ) ∧
        |xT| ≤ (1 / 2 : ℝ) ∧ |yT| ≤ (1 / 2 : ℝ) ∧
          X = xS - (xT * α + yT * γ) ∧
            Y = yS - (xT * β + yT * δ) := by
  rcases orthonormal_rows_det_eq_or α β γ δ hrow1 hrow2 horth with hdet | hdet
  · rcases orthonormal_rows_pos_orientation α β γ δ hrow1 horth hdet with
      ⟨hγ, hδ⟩
    subst γ
    subst δ
    exact square_minkowski_witness_closed_rotation_algebra α β X Y hrow1
      (by simpa using hT1)
      (by simpa [add_comm, mul_comm, mul_left_comm, mul_assoc] using hT2)
      (by simpa [add_comm] using hS1)
      (by simpa [add_comm] using hS2)
  · rcases orthonormal_rows_neg_orientation α β γ δ hrow1 horth hdet with
      ⟨hγ, hδ⟩
    subst γ
    subst δ
    rcases square_minkowski_witness_closed_rotation_algebra α (-β) X (-Y)
        (by simpa using hrow1)
        (by
          have hrewrite : α * X + -β * -Y = α * X + β * Y := by ring
          simpa [hrewrite] using hT1)
        (by
          have hrewrite : -(-β) * X + α * -Y = β * X - α * Y := by ring
          have hT2' : |β * X - α * Y| ≤ (|β| + |α|) / 2 + (1 / 2 : ℝ) := by
            simpa [sub_eq_add_neg, add_comm, mul_comm, mul_left_comm, mul_assoc]
              using hT2
          simpa [hrewrite] using hT2')
        (by simpa [abs_neg, add_comm] using hS1)
        (by simpa [abs_neg, add_comm] using hS2) with
      ⟨xS, yS, xT, yT, hxS, hyS, hxT, hyT, hX, hYneg⟩
    refine ⟨xS, -yS, xT, yT, hxS, ?_, hxT, hyT, ?_, ?_⟩
    · simpa [abs_neg] using hyS
    · simpa using hX
    · have hY := congrArg Neg.neg hYneg
      simpa [sub_eq_add_neg, add_comm, mul_comm, mul_left_comm, mul_assoc] using hY

/-- Scalar two-coordinate core of the strict square separating-axis theorem.

The matrix rows `(α,β)` and `(γ,δ)` are an orthonormal frame expressed in the
first square's frame.  The four strict non-separation inequalities imply that
the displacement `(X,Y)` decomposes as the difference of two points strictly
inside the two open coordinate squares.
-/
theorem square_minkowski_witness_algebra
    (α β γ δ X Y : ℝ)
    (hrow1 : α ^ 2 + β ^ 2 = 1)
    (hrow2 : γ ^ 2 + δ ^ 2 = 1)
    (horth : α * γ + β * δ = 0)
    (hT1 : |α * X + β * Y| < (|α| + |β|) / 2 + (1 / 2 : ℝ))
    (hT2 : |γ * X + δ * Y| < (|γ| + |δ|) / 2 + (1 / 2 : ℝ))
    (hS1 : |X| < (1 / 2 : ℝ) + (|α| + |γ|) / 2)
    (hS2 : |Y| < (1 / 2 : ℝ) + (|β| + |δ|) / 2) :
    ∃ xS yS xT yT : ℝ,
      |xS| < (1 / 2 : ℝ) ∧ |yS| < (1 / 2 : ℝ) ∧
        |xT| < (1 / 2 : ℝ) ∧ |yT| < (1 / 2 : ℝ) ∧
          X = xS - (xT * α + yT * γ) ∧
            Y = yS - (xT * β + yT * δ) := by
  let B₁ : ℝ := (|α| + |β|) / 2 + (1 / 2 : ℝ)
  let B₂ : ℝ := (|γ| + |δ|) / 2 + (1 / 2 : ℝ)
  let B₃ : ℝ := (1 / 2 : ℝ) + (|α| + |γ|) / 2
  let B₄ : ℝ := (1 / 2 : ℝ) + (|β| + |δ|) / 2
  rcases exists_common_one_lt_mul_abs_le_four
      (α * X + β * Y) (γ * X + δ * Y) X Y
      B₁ B₂ B₃ B₄
      (by simpa [B₁] using hT1)
      (by simpa [B₂] using hT2)
      (by simpa [B₃] using hS1)
      (by simpa [B₄] using hS2) with
    ⟨lam, hlam, hlamT1, hlamT2, hlamS1, hlamS2⟩
  have hlampos : 0 < lam := lt_trans zero_lt_one hlam
  have hT1_closed :
      |α * (lam * X) + β * (lam * Y)| ≤ B₁ := by
    rw [show α * (lam * X) + β * (lam * Y) = lam * (α * X + β * Y) by ring]
    rw [abs_mul, abs_of_pos hlampos]
    exact hlamT1
  have hT2_closed :
      |γ * (lam * X) + δ * (lam * Y)| ≤ B₂ := by
    rw [show γ * (lam * X) + δ * (lam * Y) = lam * (γ * X + δ * Y) by ring]
    rw [abs_mul, abs_of_pos hlampos]
    exact hlamT2
  have hS1_closed : |lam * X| ≤ B₃ := by
    rw [abs_mul, abs_of_pos hlampos]
    exact hlamS1
  have hS2_closed : |lam * Y| ≤ B₄ := by
    rw [abs_mul, abs_of_pos hlampos]
    exact hlamS2
  rcases square_minkowski_witness_closed_algebra α β γ δ (lam * X) (lam * Y)
      hrow1 hrow2 horth
      (by simpa [B₁] using hT1_closed)
      (by simpa [B₂] using hT2_closed)
      (by simpa [B₃] using hS1_closed)
      (by simpa [B₄] using hS2_closed) with
    ⟨xS, yS, xT, yT, hxS, hyS, hxT, hyT, hX, hY⟩
  refine ⟨xS / lam, yS / lam, xT / lam, yT / lam, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hlampos]
    have hhalf_div_lt : (1 / 2 : ℝ) / lam < (1 / 2 : ℝ) := by
      rw [div_lt_iff₀ hlampos]
      nlinarith
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right hxS (le_of_lt hlampos)) hhalf_div_lt
  · rw [abs_div, abs_of_pos hlampos]
    have hhalf_div_lt : (1 / 2 : ℝ) / lam < (1 / 2 : ℝ) := by
      rw [div_lt_iff₀ hlampos]
      nlinarith
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right hyS (le_of_lt hlampos)) hhalf_div_lt
  · rw [abs_div, abs_of_pos hlampos]
    have hhalf_div_lt : (1 / 2 : ℝ) / lam < (1 / 2 : ℝ) := by
      rw [div_lt_iff₀ hlampos]
      nlinarith
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right hxT (le_of_lt hlampos)) hhalf_div_lt
  · rw [abs_div, abs_of_pos hlampos]
    have hhalf_div_lt : (1 / 2 : ℝ) / lam < (1 / 2 : ℝ) := by
      rw [div_lt_iff₀ hlampos]
      nlinarith
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right hyT (le_of_lt hlampos)) hhalf_div_lt
  · apply (mul_right_inj' (ne_of_gt hlampos)).mp
    calc
        lam * X = xS - (xT * α + yT * γ) := hX
        _ = lam * (xS / lam - ((xT / lam) * α + (yT / lam) * γ)) := by
          field_simp [hlampos.ne']
  · apply (mul_right_inj' (ne_of_gt hlampos)).mp
    calc
        lam * Y = yS - (xT * β + yT * δ) := hY
        _ = lam * (yS / lam - ((xT / lam) * β + (yT / lam) * δ)) := by
          field_simp [hlampos.ne']

/-- Pure algebraic core of the strict square separating-axis theorem.

In two dimensions, the strict non-separation inequalities for the four side
normal directions of two orthonormal square frames put the center displacement
in the interior of the Minkowski sum of the two open unit squares.  The
returned scalars are the two open coordinates in each square frame.
-/
theorem square_minkowski_witness_of_strict_nonseparating_axes
    (eS fS eT fT d : Point)
    (heS_norm : ‖eS‖ = (1 : ℝ))
    (hfS_norm : ‖fS‖ = (1 : ℝ))
    (hefS : inner ℝ eS fS = 0)
    (heT_norm : ‖eT‖ = (1 : ℝ))
    (hfT_norm : ‖fT‖ = (1 : ℝ))
    (hefT : inner ℝ eT fT = 0)
    (hT_eT :
      |inner ℝ d eT| <
        (|inner ℝ eT eS| + |inner ℝ eT fS|) / 2 + (1 / 2 : ℝ))
    (hT_fT :
      |inner ℝ d fT| <
        (|inner ℝ fT eS| + |inner ℝ fT fS|) / 2 + (1 / 2 : ℝ))
    (hS_eS :
      |inner ℝ d eS| <
        (1 / 2 : ℝ) + (|inner ℝ eT eS| + |inner ℝ fT eS|) / 2)
    (hS_fS :
      |inner ℝ d fS| <
        (1 / 2 : ℝ) + (|inner ℝ eT fS| + |inner ℝ fT fS|) / 2) :
    ∃ xS yS xT yT : ℝ,
      |xS| < (1 / 2 : ℝ) ∧ |yS| < (1 / 2 : ℝ) ∧
        |xT| < (1 / 2 : ℝ) ∧ |yT| < (1 / 2 : ℝ) ∧
          d = xS • eS + yS • fS - (xT • eT + yT • fT) := by
  let α : ℝ := inner ℝ eT eS
  let β : ℝ := inner ℝ eT fS
  let γ : ℝ := inner ℝ fT eS
  let δ : ℝ := inner ℝ fT fS
  let X : ℝ := inner ℝ d eS
  let Y : ℝ := inner ℝ d fS
  have hrow1 : α ^ 2 + β ^ 2 = 1 := by
    have hparse := orthonormalPair_inner_sq_sum eS fS eT heS_norm hfS_norm hefS
    simpa [α, β, heT_norm, real_inner_comm] using hparse
  have hrow2 : γ ^ 2 + δ ^ 2 = 1 := by
    have hparse := orthonormalPair_inner_sq_sum eS fS fT heS_norm hfS_norm hefS
    simpa [γ, δ, hfT_norm, real_inner_comm] using hparse
  have horth : α * γ + β * δ = 0 := by
    have hinner := orthonormalPair_inner_eq_sum eS fS eT fT
      heS_norm hfS_norm hefS
    rw [hefT] at hinner
    simpa [α, β, γ, δ, real_inner_comm] using hinner.symm
  have hT1' : |α * X + β * Y| < (|α| + |β|) / 2 + (1 / 2 : ℝ) := by
    have hinner := orthonormalPair_inner_eq_sum eS fS d eT
      heS_norm hfS_norm hefS
    have hrewrite : inner ℝ d eT = α * X + β * Y := by
      rw [hinner]
      simp [α, β, X, Y, real_inner_comm]
      ring
    rwa [← hrewrite]
  have hT2' : |γ * X + δ * Y| < (|γ| + |δ|) / 2 + (1 / 2 : ℝ) := by
    have hinner := orthonormalPair_inner_eq_sum eS fS d fT
      heS_norm hfS_norm hefS
    have hrewrite : inner ℝ d fT = γ * X + δ * Y := by
      rw [hinner]
      simp [γ, δ, X, Y, real_inner_comm]
      ring
    rwa [← hrewrite]
  rcases square_minkowski_witness_algebra α β γ δ X Y
      hrow1 hrow2 horth hT1' hT2'
      (by simpa [α, γ, X] using hS_eS)
      (by simpa [β, δ, Y] using hS_fS) with
    ⟨xS, yS, xT, yT, hxS, hyS, hxT, hyT, hX, hY⟩
  refine ⟨xS, yS, xT, yT, hxS, hyS, hxT, hyT, ?_⟩
  let rhs : Point := xS • eS + yS • fS - (xT • eT + yT • fT)
  have hcoord_e : inner ℝ (d - rhs) eS = 0 := by
    have heT_eS : inner ℝ eT eS = α := rfl
    have hfT_eS : inner ℝ fT eS = γ := rfl
    dsimp [rhs, X] at hX ⊢
    rw [inner_sub_left, inner_sub_left, inner_add_left, inner_add_left,
      inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left]
    have heS_self : inner ℝ eS eS = 1 := by
      simp [inner_self_eq_norm_sq_to_K, heS_norm]
    have hfS_eS : inner ℝ fS eS = 0 := by
      simpa [real_inner_comm] using hefS
    rw [heS_self, hfS_eS, heT_eS, hfT_eS]
    simp
    linarith
  have hcoord_f : inner ℝ (d - rhs) fS = 0 := by
    have heT_fS : inner ℝ eT fS = β := rfl
    have hfT_fS : inner ℝ fT fS = δ := rfl
    dsimp [rhs, Y] at hY ⊢
    rw [inner_sub_left, inner_sub_left, inner_add_left, inner_add_left,
      inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left]
    have heS_fS : inner ℝ eS fS = 0 := hefS
    have hfS_self : inner ℝ fS fS = 1 := by
      simp [inner_self_eq_norm_sq_to_K, hfS_norm]
    rw [heS_fS, hfS_self, heT_fS, hfT_fS]
    simp
    linarith
  have hnorm_sq := orthonormalPair_inner_sq_sum eS fS (d - rhs)
    heS_norm hfS_norm hefS
  have hnorm_zero : ‖d - rhs‖ = 0 := by
    have hcoord_e' : inner ℝ eS (d - rhs) = 0 := by
      simpa [real_inner_comm] using hcoord_e
    have hcoord_f' : inner ℝ fS (d - rhs) = 0 := by
      simpa [real_inner_comm] using hcoord_f
    have hsq : ‖d - rhs‖ ^ 2 = 0 := by
      rw [hcoord_e', hcoord_f'] at hnorm_sq
      nlinarith
    exact sq_eq_zero_iff.mp hsq
  have hdiff : d - rhs = 0 := by
    simpa using norm_eq_zero.mp hnorm_zero
  dsimp [rhs] at hdiff ⊢
  exact sub_eq_zero.mp hdiff

/-- Strict separating-axis overlap criterion for two concrete unit squares.

The two squares are given by side-normal coordinate frames `(eS,fS)` and
`(eT,fT)`.  If the center displacement is strictly smaller than the sum of
the two half-width supports in each of the four side-normal directions, then
the square interiors intersect.

This is the standard two-dimensional separating-axis theorem specialized to
open unit-square interiors. -/
theorem unit_square_interiors_intersect_of_strict_nonseparating_axes
    (S T : UnitSquare)
    (eS fS eT fT : Point)
    (heS_norm : ‖eS‖ = (1 : ℝ))
    (hfS_norm : ‖fS‖ = (1 : ℝ))
    (hefS : inner ℝ eS fS = 0)
    (hcarrierS :
      S.carrier =
        {P : Point | |inner ℝ (P - S.center) eS| ≤ (1 / 2 : ℝ) ∧
          |inner ℝ (P - S.center) fS| ≤ (1 / 2 : ℝ)})
    (heT_norm : ‖eT‖ = (1 : ℝ))
    (hfT_norm : ‖fT‖ = (1 : ℝ))
    (hefT : inner ℝ eT fT = 0)
    (hcarrierT :
      T.carrier =
        {P : Point | |inner ℝ (P - T.center) eT| ≤ (1 / 2 : ℝ) ∧
          |inner ℝ (P - T.center) fT| ≤ (1 / 2 : ℝ)})
    (hT_eT :
      |inner ℝ (T.center - S.center) eT| <
        (|inner ℝ eT eS| + |inner ℝ eT fS|) / 2 + (1 / 2 : ℝ))
    (hT_fT :
      |inner ℝ (T.center - S.center) fT| <
        (|inner ℝ fT eS| + |inner ℝ fT fS|) / 2 + (1 / 2 : ℝ))
    (hS_eS :
      |inner ℝ (T.center - S.center) eS| <
        (1 / 2 : ℝ) + (|inner ℝ eT eS| + |inner ℝ fT eS|) / 2)
    (hS_fS :
      |inner ℝ (T.center - S.center) fS| <
        (1 / 2 : ℝ) + (|inner ℝ eT fS| + |inner ℝ fT fS|) / 2) :
    ∃ P : Point, P ∈ interior S.carrier ∧ P ∈ interior T.carrier := by
  let d : Point := T.center - S.center
  rcases square_minkowski_witness_of_strict_nonseparating_axes
      eS fS eT fT d
      heS_norm hfS_norm hefS heT_norm hfT_norm hefT
      (by simpa [d] using hT_eT)
      (by simpa [d] using hT_fT)
      (by simpa [d] using hS_eS)
      (by simpa [d] using hS_fS) with
    ⟨xS, yS, xT, yT, hxS, hyS, hxT, hyT, hd⟩
  let P : Point := S.center + xS • eS + yS • fS
  have hP_S_e :
      inner ℝ (P - S.center) eS = xS := by
    have hvec : P - S.center = xS • eS + yS • fS := by
      dsimp [P]
      abel
    have hself : inner ℝ eS eS = 1 := by
      simp [inner_self_eq_norm_sq_to_K, heS_norm]
    have hfse : inner ℝ fS eS = 0 := by
      simpa [real_inner_comm] using hefS
    rw [hvec, inner_add_left, inner_smul_left, inner_smul_left, hself, hfse]
    simp
  have hP_S_f :
      inner ℝ (P - S.center) fS = yS := by
    have hvec : P - S.center = xS • eS + yS • fS := by
      dsimp [P]
      abel
    have hfeS : inner ℝ fS eS = 0 := by
      simpa [real_inner_comm] using hefS
    have hself : inner ℝ fS fS = 1 := by
      simp [inner_self_eq_norm_sq_to_K, hfS_norm]
    rw [hvec, inner_add_left, inner_smul_left, inner_smul_left, hefS, hself]
    simp
  have hP_T_vec :
      P - T.center = xT • eT + yT • fT := by
    have hTcenter : T.center = S.center + d := by
      dsimp [d]
      abel
    dsimp [P]
    rw [hTcenter, hd]
    abel
  have hP_T_e :
      inner ℝ (P - T.center) eT = xT := by
    rw [hP_T_vec]
    have hself : inner ℝ eT eT = 1 := by
      simp [inner_self_eq_norm_sq_to_K, heT_norm]
    have hfTeT : inner ℝ fT eT = 0 := by
      simpa [real_inner_comm] using hefT
    rw [inner_add_left, inner_smul_left, inner_smul_left, hself, hfTeT]
    simp
  have hP_T_f :
      inner ℝ (P - T.center) fT = yT := by
    rw [hP_T_vec]
    have hself : inner ℝ fT fT = 1 := by
      simp [inner_self_eq_norm_sq_to_K, hfT_norm]
    rw [inner_add_left, inner_smul_left, inner_smul_left, hefT, hself]
    simp
  refine ⟨P, ?_, ?_⟩
  · exact unit_square_mem_interior_of_abs_inner_lt S P eS fS
      heS_norm hfS_norm hefS hcarrierS
      (by simpa [hP_S_e] using hxS)
      (by simpa [hP_S_f] using hyS)
  · exact unit_square_mem_interior_of_abs_inner_lt T P eT fT
      heT_norm hfT_norm hefT hcarrierT
      (by simpa [hP_T_e] using hxT)
      (by simpa [hP_T_f] using hyT)

/-- Contrapositive separating-axis form for two concrete disjoint unit
squares.  If the interiors are disjoint, at least one of the four side-normal
directions reaches the closed sum of half-widths. -/
theorem unit_square_disjoint_separating_axis
    (S T : UnitSquare)
    (eS fS eT fT : Point)
    (heS_norm : ‖eS‖ = (1 : ℝ))
    (hfS_norm : ‖fS‖ = (1 : ℝ))
    (hefS : inner ℝ eS fS = 0)
    (hcarrierS :
      S.carrier =
        {P : Point | |inner ℝ (P - S.center) eS| ≤ (1 / 2 : ℝ) ∧
          |inner ℝ (P - S.center) fS| ≤ (1 / 2 : ℝ)})
    (heT_norm : ‖eT‖ = (1 : ℝ))
    (hfT_norm : ‖fT‖ = (1 : ℝ))
    (hefT : inner ℝ eT fT = 0)
    (hcarrierT :
      T.carrier =
        {P : Point | |inner ℝ (P - T.center) eT| ≤ (1 / 2 : ℝ) ∧
          |inner ℝ (P - T.center) fT| ≤ (1 / 2 : ℝ)})
    (hdisj : Disjoint (interior S.carrier) (interior T.carrier)) :
    ((|inner ℝ eT eS| + |inner ℝ eT fS|) / 2 + (1 / 2 : ℝ) ≤
        |inner ℝ (T.center - S.center) eT|) ∨
      ((|inner ℝ fT eS| + |inner ℝ fT fS|) / 2 + (1 / 2 : ℝ) ≤
        |inner ℝ (T.center - S.center) fT|) ∨
      ((1 / 2 : ℝ) + (|inner ℝ eT eS| + |inner ℝ fT eS|) / 2 ≤
        |inner ℝ (T.center - S.center) eS|) ∨
      ((1 / 2 : ℝ) + (|inner ℝ eT fS| + |inner ℝ fT fS|) / 2 ≤
        |inner ℝ (T.center - S.center) fS|) := by
  by_contra hnone
  have hT_eT :
      |inner ℝ (T.center - S.center) eT| <
        (|inner ℝ eT eS| + |inner ℝ eT fS|) / 2 + (1 / 2 : ℝ) := by
    exact lt_of_not_ge (fun hsep => hnone (Or.inl hsep))
  have hT_fT :
      |inner ℝ (T.center - S.center) fT| <
        (|inner ℝ fT eS| + |inner ℝ fT fS|) / 2 + (1 / 2 : ℝ) := by
    exact lt_of_not_ge (fun hsep => hnone (Or.inr (Or.inl hsep)))
  have hS_eS :
      |inner ℝ (T.center - S.center) eS| <
        (1 / 2 : ℝ) + (|inner ℝ eT eS| + |inner ℝ fT eS|) / 2 := by
    exact lt_of_not_ge (fun hsep => hnone (Or.inr (Or.inr (Or.inl hsep))))
  have hS_fS :
      |inner ℝ (T.center - S.center) fS| <
        (1 / 2 : ℝ) + (|inner ℝ eT fS| + |inner ℝ fT fS|) / 2 := by
    exact lt_of_not_ge (fun hsep => hnone (Or.inr (Or.inr (Or.inr hsep))))
  rcases unit_square_interiors_intersect_of_strict_nonseparating_axes
      S T eS fS eT fT heS_norm hfS_norm hefS hcarrierS
      heT_norm hfT_norm hefT hcarrierT hT_eT hT_fT hS_eS hS_fS with
    ⟨P, hPS, hPT⟩
  rw [Set.disjoint_left] at hdisj
  exact hdisj hPS hPT

/-- Directional midpoint obstruction for two concrete disjoint unit squares. -/
theorem midpoint_obstruction
    (S T : UnitSquare)
    (hdisj : Disjoint (interior S.carrier) (interior T.carrier)) :
    let M : Point := (1 / 2 : ℝ) • (S.center + T.center)
    ExcludesThroughSideFacing S M T.center ∨
      ExcludesThroughSideFacing T M S.center := by
  classical
  let M : Point := (1 / 2 : ℝ) • (S.center + T.center)
  by_contra hnone
  have hnotS : ¬ ExcludesThroughSideFacing S M T.center := by
    intro hS
    exact hnone (Or.inl hS)
  have hnotT : ¬ ExcludesThroughSideFacing T M S.center := by
    intro hT
    exact hnone (Or.inr hT)
  rcases S.isUnitSquare with ⟨eS, fS, heS_norm, hfS_norm, hefS, hcarrierS⟩
  rcases T.isUnitSquare with ⟨eT, fT, heT_norm, hfT_norm, hefT, hcarrierT⟩
  have hmidS (n : Point) :
      inner ℝ (M - S.center) n =
        (1 / 2 : ℝ) * inner ℝ (T.center - S.center) n := by
    dsimp [M]
    rw [show ((1 / 2 : ℝ) • (S.center + T.center)) - S.center =
        (1 / 2 : ℝ) • (T.center - S.center) by
      ext i
      simp
      ring]
    rw [real_inner_smul_left]
  have hmidT (n : Point) :
      inner ℝ (M - T.center) n =
        (1 / 2 : ℝ) * inner ℝ (S.center - T.center) n := by
    dsimp [M]
    rw [show ((1 / 2 : ℝ) • (S.center + T.center)) - T.center =
        (1 / 2 : ℝ) • (S.center - T.center) by
      ext i
      simp
      ring]
    rw [real_inner_smul_left]
  have hsideS_e : IsSideNormalOf S eS :=
    ⟨eS, fS, heS_norm, hfS_norm, hefS, hcarrierS, Or.inl rfl⟩
  have hsideS_neg_e : IsSideNormalOf S (-eS) :=
    ⟨eS, fS, heS_norm, hfS_norm, hefS, hcarrierS, Or.inr (Or.inl rfl)⟩
  have hsideS_f : IsSideNormalOf S fS :=
    ⟨eS, fS, heS_norm, hfS_norm, hefS, hcarrierS, Or.inr (Or.inr (Or.inl rfl))⟩
  have hsideS_neg_f : IsSideNormalOf S (-fS) :=
    ⟨eS, fS, heS_norm, hfS_norm, hefS, hcarrierS, Or.inr (Or.inr (Or.inr rfl))⟩
  have hsideT_e : IsSideNormalOf T eT :=
    ⟨eT, fT, heT_norm, hfT_norm, hefT, hcarrierT, Or.inl rfl⟩
  have hsideT_neg_e : IsSideNormalOf T (-eT) :=
    ⟨eT, fT, heT_norm, hfT_norm, hefT, hcarrierT, Or.inr (Or.inl rfl)⟩
  have hsideT_f : IsSideNormalOf T fT :=
    ⟨eT, fT, heT_norm, hfT_norm, hefT, hcarrierT, Or.inr (Or.inr (Or.inl rfl))⟩
  have hsideT_neg_f : IsSideNormalOf T (-fT) :=
    ⟨eT, fT, heT_norm, hfT_norm, hefT, hcarrierT, Or.inr (Or.inr (Or.inr rfl))⟩
  have hS_e_lt : |inner ℝ (M - S.center) eS| < (1 / 2 : ℝ) := by
    by_cases hface : 0 ≤ inner ℝ (T.center - S.center) eS
    · have hcoord_not : ¬ (1 / 2 : ℝ) ≤ inner ℝ (M - S.center) eS := by
        intro hcoord
        exact hnotS ⟨eS, hsideS_e, hface, hcoord⟩
      have hcoord_lt : inner ℝ (M - S.center) eS < (1 / 2 : ℝ) :=
        lt_of_not_ge hcoord_not
      have hcoord_nonneg : 0 ≤ inner ℝ (M - S.center) eS := by
        rw [hmidS]
        nlinarith
      rwa [abs_of_nonneg hcoord_nonneg]
    · have hface_neg : 0 ≤ inner ℝ (T.center - S.center) (-eS) := by
        simpa using neg_nonneg.mpr (le_of_not_ge hface)
      have hcoord_not : ¬ (1 / 2 : ℝ) ≤ inner ℝ (M - S.center) (-eS) := by
        intro hcoord
        exact hnotS ⟨-eS, hsideS_neg_e, hface_neg, hcoord⟩
      have hcoord_neg_lt : inner ℝ (M - S.center) (-eS) < (1 / 2 : ℝ) :=
        lt_of_not_ge hcoord_not
      have hcoord_nonpos : inner ℝ (M - S.center) eS ≤ 0 := by
        rw [hmidS]
        nlinarith [le_of_not_ge hface]
      rw [abs_of_nonpos hcoord_nonpos]
      simpa using hcoord_neg_lt
  have hS_f_lt : |inner ℝ (M - S.center) fS| < (1 / 2 : ℝ) := by
    by_cases hface : 0 ≤ inner ℝ (T.center - S.center) fS
    · have hcoord_not : ¬ (1 / 2 : ℝ) ≤ inner ℝ (M - S.center) fS := by
        intro hcoord
        exact hnotS ⟨fS, hsideS_f, hface, hcoord⟩
      have hcoord_lt : inner ℝ (M - S.center) fS < (1 / 2 : ℝ) :=
        lt_of_not_ge hcoord_not
      have hcoord_nonneg : 0 ≤ inner ℝ (M - S.center) fS := by
        rw [hmidS]
        nlinarith
      rwa [abs_of_nonneg hcoord_nonneg]
    · have hface_neg : 0 ≤ inner ℝ (T.center - S.center) (-fS) := by
        simpa using neg_nonneg.mpr (le_of_not_ge hface)
      have hcoord_not : ¬ (1 / 2 : ℝ) ≤ inner ℝ (M - S.center) (-fS) := by
        intro hcoord
        exact hnotS ⟨-fS, hsideS_neg_f, hface_neg, hcoord⟩
      have hcoord_neg_lt : inner ℝ (M - S.center) (-fS) < (1 / 2 : ℝ) :=
        lt_of_not_ge hcoord_not
      have hcoord_nonpos : inner ℝ (M - S.center) fS ≤ 0 := by
        rw [hmidS]
        nlinarith [le_of_not_ge hface]
      rw [abs_of_nonpos hcoord_nonpos]
      simpa using hcoord_neg_lt
  have hT_e_lt : |inner ℝ (M - T.center) eT| < (1 / 2 : ℝ) := by
    by_cases hface : 0 ≤ inner ℝ (S.center - T.center) eT
    · have hcoord_not : ¬ (1 / 2 : ℝ) ≤ inner ℝ (M - T.center) eT := by
        intro hcoord
        exact hnotT ⟨eT, hsideT_e, hface, hcoord⟩
      have hcoord_lt : inner ℝ (M - T.center) eT < (1 / 2 : ℝ) :=
        lt_of_not_ge hcoord_not
      have hcoord_nonneg : 0 ≤ inner ℝ (M - T.center) eT := by
        rw [hmidT]
        nlinarith
      rwa [abs_of_nonneg hcoord_nonneg]
    · have hface_neg : 0 ≤ inner ℝ (S.center - T.center) (-eT) := by
        simpa using neg_nonneg.mpr (le_of_not_ge hface)
      have hcoord_not : ¬ (1 / 2 : ℝ) ≤ inner ℝ (M - T.center) (-eT) := by
        intro hcoord
        exact hnotT ⟨-eT, hsideT_neg_e, hface_neg, hcoord⟩
      have hcoord_neg_lt : inner ℝ (M - T.center) (-eT) < (1 / 2 : ℝ) :=
        lt_of_not_ge hcoord_not
      have hcoord_nonpos : inner ℝ (M - T.center) eT ≤ 0 := by
        rw [hmidT]
        nlinarith [le_of_not_ge hface]
      rw [abs_of_nonpos hcoord_nonpos]
      simpa using hcoord_neg_lt
  have hT_f_lt : |inner ℝ (M - T.center) fT| < (1 / 2 : ℝ) := by
    by_cases hface : 0 ≤ inner ℝ (S.center - T.center) fT
    · have hcoord_not : ¬ (1 / 2 : ℝ) ≤ inner ℝ (M - T.center) fT := by
        intro hcoord
        exact hnotT ⟨fT, hsideT_f, hface, hcoord⟩
      have hcoord_lt : inner ℝ (M - T.center) fT < (1 / 2 : ℝ) :=
        lt_of_not_ge hcoord_not
      have hcoord_nonneg : 0 ≤ inner ℝ (M - T.center) fT := by
        rw [hmidT]
        nlinarith
      rwa [abs_of_nonneg hcoord_nonneg]
    · have hface_neg : 0 ≤ inner ℝ (S.center - T.center) (-fT) := by
        simpa using neg_nonneg.mpr (le_of_not_ge hface)
      have hcoord_not : ¬ (1 / 2 : ℝ) ≤ inner ℝ (M - T.center) (-fT) := by
        intro hcoord
        exact hnotT ⟨-fT, hsideT_neg_f, hface_neg, hcoord⟩
      have hcoord_neg_lt : inner ℝ (M - T.center) (-fT) < (1 / 2 : ℝ) :=
        lt_of_not_ge hcoord_not
      have hcoord_nonpos : inner ℝ (M - T.center) fT ≤ 0 := by
        rw [hmidT]
        nlinarith [le_of_not_ge hface]
      rw [abs_of_nonpos hcoord_nonpos]
      simpa using hcoord_neg_lt
  have hM_S : M ∈ interior S.carrier :=
    unit_square_mem_interior_of_abs_inner_lt S M eS fS
      heS_norm hfS_norm hefS hcarrierS hS_e_lt hS_f_lt
  have hM_T : M ∈ interior T.carrier :=
    unit_square_mem_interior_of_abs_inner_lt T M eT fT
      heT_norm hfT_norm hefT hcarrierT hT_e_lt hT_f_lt
  rw [Set.disjoint_left] at hdisj
  exact hdisj hM_S hM_T

/-- Quantitative form of midpoint exclusion: if `S` excludes the midpoint
between its center and `T.center` through a side facing `T.center`, then the
full center-to-center displacement has support at least `1` in that side
normal. -/
theorem support_ge_one_of_excludes_midpoint
    (S T : UnitSquare)
    (h :
      let M : Point := (1 / 2 : ℝ) • (S.center + T.center)
      ExcludesThroughSideFacing S M T.center) :
    ∃ n : Point,
      IsSideNormalOf S n ∧ 0 ≤ inner ℝ (T.center - S.center) n ∧
        (1 : ℝ) ≤ inner ℝ (T.center - S.center) n := by
  let M : Point := (1 / 2 : ℝ) • (S.center + T.center)
  rcases h with ⟨n, hn, hface, hcoord⟩
  refine ⟨n, hn, hface, ?_⟩
  have hmid :
      inner ℝ (M - S.center) n =
        (1 / 2 : ℝ) * inner ℝ (T.center - S.center) n := by
    dsimp [M]
    rw [show ((1 / 2 : ℝ) • (S.center + T.center)) - S.center =
        (1 / 2 : ℝ) • (T.center - S.center) by
      ext i
      simp
      ring]
    rw [real_inner_smul_left]
  nlinarith

/-- Midpoint obstruction expressed directly as a support-at-least-one
alternative for one of the two moving squares. -/
theorem midpoint_support_obstruction
    (S T : UnitSquare)
    (hdisj : Disjoint (interior S.carrier) (interior T.carrier)) :
    (∃ n : Point,
      IsSideNormalOf S n ∧ 0 ≤ inner ℝ (T.center - S.center) n ∧
        (1 : ℝ) ≤ inner ℝ (T.center - S.center) n) ∨
      (∃ n : Point,
        IsSideNormalOf T n ∧ 0 ≤ inner ℝ (S.center - T.center) n ∧
          (1 : ℝ) ≤ inner ℝ (S.center - T.center) n) := by
  have hmid := midpoint_obstruction S T hdisj
  rcases hmid with hS | hT
  · exact Or.inl (support_ge_one_of_excludes_midpoint S T hS)
  · have hT' :
        let M : Point := (1 / 2 : ℝ) • (T.center + S.center)
        ExcludesThroughSideFacing T M S.center := by
      simpa [add_comm] using hT
    exact Or.inr (support_ge_one_of_excludes_midpoint T S hT')

/-- Affine isometry equivalences preserve the concrete unit-square predicate.
The side normals are transported by the linear isometry part of the affine map. -/
theorem affine_image_is_unit_square
    (φ : Point ≃ᵃⁱ[ℝ] Point) (S : UnitSquare) :
    IsUnitSquare (φ '' S.carrier) (φ S.center) := by
  rcases S.isUnitSquare with ⟨e, f, he, hf, hef, hcarrier⟩
  refine ⟨φ.linearIsometryEquiv e, φ.linearIsometryEquiv f, ?_, ?_, ?_, ?_⟩
  · calc
      ‖φ.linearIsometryEquiv e‖ = ‖e‖ := φ.linearIsometryEquiv.norm_map e
      _ = (1 : ℝ) := he
  · calc
      ‖φ.linearIsometryEquiv f‖ = ‖f‖ := φ.linearIsometryEquiv.norm_map f
      _ = (1 : ℝ) := hf
  · calc
      inner ℝ (φ.linearIsometryEquiv e) (φ.linearIsometryEquiv f) = inner ℝ e f :=
        φ.linearIsometryEquiv.inner_map_map e f
      _ = 0 := hef
  · ext P
    constructor
    · rintro ⟨Q, hQ, rfl⟩
      rw [hcarrier] at hQ
      rw [Set.mem_setOf_eq]
      have hsub : φ Q - φ S.center = φ.linearIsometryEquiv (Q - S.center) := by
        simpa using (φ.map_vsub Q S.center).symm
      rw [hsub]
      have he_inner :
          inner ℝ (φ.linearIsometryEquiv (Q - S.center)) (φ.linearIsometryEquiv e) =
            inner ℝ (Q - S.center) e := by
        exact φ.linearIsometryEquiv.inner_map_map (Q - S.center) e
      have hf_inner :
          inner ℝ (φ.linearIsometryEquiv (Q - S.center)) (φ.linearIsometryEquiv f) =
            inner ℝ (Q - S.center) f := by
        exact φ.linearIsometryEquiv.inner_map_map (Q - S.center) f
      rw [he_inner, hf_inner]
      exact hQ
    · intro hP
      refine ⟨φ.symm P, ?_, ?_⟩
      · rw [hcarrier]
        rw [Set.mem_setOf_eq] at hP
        have hsub : P - φ S.center = φ.linearIsometryEquiv (φ.symm P - S.center) := by
          simpa using (φ.map_vsub (φ.symm P) S.center).symm
        rw [hsub] at hP
        have he_inner :
            inner ℝ (φ.linearIsometryEquiv (φ.symm P - S.center)) (φ.linearIsometryEquiv e) =
              inner ℝ (φ.symm P - S.center) e := by
          exact φ.linearIsometryEquiv.inner_map_map (φ.symm P - S.center) e
        have hf_inner :
            inner ℝ (φ.linearIsometryEquiv (φ.symm P - S.center)) (φ.linearIsometryEquiv f) =
              inner ℝ (φ.symm P - S.center) f := by
          exact φ.linearIsometryEquiv.inner_map_map (φ.symm P - S.center) f
        rw [he_inner, hf_inner] at hP
        exact hP
      · simp

/-- Image of a packaged unit square under an affine isometry equivalence. -/
def affineImageUnitSquare (φ : Point ≃ᵃⁱ[ℝ] Point) (S : UnitSquare) : UnitSquare where
  carrier := φ '' S.carrier
  center := φ S.center
  isUnitSquare := affine_image_is_unit_square φ S

/-- Side normals transport through affine isometries in the same way as the
unit-square carrier representation. -/
theorem affine_image_isSideNormalOf
    (φ : Point ≃ᵃⁱ[ℝ] Point) (S : UnitSquare) (n : Point)
    (hn : IsSideNormalOf S n) :
    IsSideNormalOf (affineImageUnitSquare φ S) (φ.linearIsometryEquiv n) := by
  rcases hn with ⟨e, f, he, hf, hef, hcarrier, hwhich⟩
  refine ⟨φ.linearIsometryEquiv e, φ.linearIsometryEquiv f, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      ‖φ.linearIsometryEquiv e‖ = ‖e‖ := φ.linearIsometryEquiv.norm_map e
      _ = (1 : ℝ) := he
  · calc
      ‖φ.linearIsometryEquiv f‖ = ‖f‖ := φ.linearIsometryEquiv.norm_map f
      _ = (1 : ℝ) := hf
  · calc
      inner ℝ (φ.linearIsometryEquiv e) (φ.linearIsometryEquiv f) = inner ℝ e f :=
        φ.linearIsometryEquiv.inner_map_map e f
      _ = 0 := hef
  · dsimp [affineImageUnitSquare]
    ext P
    constructor
    · rintro ⟨Q, hQ, rfl⟩
      rw [hcarrier] at hQ
      rw [Set.mem_setOf_eq]
      have hsub : φ Q - φ S.center = φ.linearIsometryEquiv (Q - S.center) := by
        simpa using (φ.map_vsub Q S.center).symm
      rw [hsub]
      have he_inner :
          inner ℝ (φ.linearIsometryEquiv (Q - S.center)) (φ.linearIsometryEquiv e) =
            inner ℝ (Q - S.center) e := by
        exact φ.linearIsometryEquiv.inner_map_map (Q - S.center) e
      have hf_inner :
          inner ℝ (φ.linearIsometryEquiv (Q - S.center)) (φ.linearIsometryEquiv f) =
            inner ℝ (Q - S.center) f := by
        exact φ.linearIsometryEquiv.inner_map_map (Q - S.center) f
      rw [he_inner, hf_inner]
      exact hQ
    · intro hP
      refine ⟨φ.symm P, ?_, ?_⟩
      · rw [hcarrier]
        rw [Set.mem_setOf_eq] at hP
        have hsub : P - φ S.center = φ.linearIsometryEquiv (φ.symm P - S.center) := by
          simpa using (φ.map_vsub (φ.symm P) S.center).symm
        rw [hsub] at hP
        have he_inner :
            inner ℝ (φ.linearIsometryEquiv (φ.symm P - S.center)) (φ.linearIsometryEquiv e) =
              inner ℝ (φ.symm P - S.center) e := by
          exact φ.linearIsometryEquiv.inner_map_map (φ.symm P - S.center) e
        have hf_inner :
            inner ℝ (φ.linearIsometryEquiv (φ.symm P - S.center)) (φ.linearIsometryEquiv f) =
              inner ℝ (φ.symm P - S.center) f := by
          exact φ.linearIsometryEquiv.inner_map_map (φ.symm P - S.center) f
        rw [he_inner, hf_inner] at hP
        exact hP
      · simp
  · rcases hwhich with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (by simp))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (by simp)))

theorem disjoint_image_of_injective
    {α β : Type*} {s t : Set α} {f : α → β}
    (hf : Function.Injective f) (h : Disjoint s t) :
    Disjoint (f '' s) (f '' t) := by
  rw [Set.disjoint_left] at h ⊢
  rintro y ⟨x, hx, rfl⟩ ⟨x', hx', heq⟩
  have hxx : x = x' := hf heq.symm
  subst hxx
  exact h hx hx'

/-- Pairwise interior-disjointness transports through affine isometry
equivalences. -/
theorem affine_image_pairwiseInteriorDisjoint
    (φ : Point ≃ᵃⁱ[ℝ] Point) (S_A S_B S_C : UnitSquare)
    (h : PairwiseInteriorDisjoint S_A S_B S_C) :
    PairwiseInteriorDisjoint
      (affineImageUnitSquare φ S_A)
      (affineImageUnitSquare φ S_B)
      (affineImageUnitSquare φ S_C) := by
  dsimp [PairwiseInteriorDisjoint, affineImageUnitSquare] at h ⊢
  simpa [affine_image_interior] using
    ⟨disjoint_image_of_injective φ.injective h.1,
      disjoint_image_of_injective φ.injective h.2.1,
      disjoint_image_of_injective φ.injective h.2.2⟩

/-- Nonobtuseness is symmetric in the last two vertices. -/
theorem nonObtuse_swap
    (A B C : Point)
    (h : NonObtuseTriangle A B C) :
    NonObtuseTriangle A C B := by
  rcases h with ⟨hA, hB, hC⟩
  dsimp [NonObtuseTriangle]
  constructor
  · simpa [dist_comm, add_comm] using hA
  constructor
  · simpa [dist_comm, add_comm] using hC
  · simpa [dist_comm, add_comm] using hB

end CenterAreaLemma
