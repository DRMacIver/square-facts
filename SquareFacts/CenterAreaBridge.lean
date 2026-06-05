import CenterAreaLemma
import SquareFacts.ElementaryObstructions

noncomputable section

open Set
open scoped EuclideanGeometry

namespace SquareFacts
namespace ElementaryObstructions

open RotatedSquare

private abbrev ImportedPoint : Type := _root_.CenterAreaLemma.Point

private def toImportedPoint (P : Point) : ImportedPoint :=
  _root_.CenterAreaLemma.point P.1 P.2

private def fromImportedPoint (P : ImportedPoint) : Point :=
  (P 0, P 1)

private lemma from_toImportedPoint (P : Point) :
    fromImportedPoint (toImportedPoint P) = P := by
  ext <;> simp [fromImportedPoint, toImportedPoint, _root_.CenterAreaLemma.point]

private lemma toImportedPoint_apply_zero (P : Point) :
    toImportedPoint P 0 = P.1 := by
  simp [toImportedPoint, _root_.CenterAreaLemma.point]

private lemma toImportedPoint_apply_one (P : Point) :
    toImportedPoint P 1 = P.2 := by
  simp [toImportedPoint, _root_.CenterAreaLemma.point]

private lemma to_fromImportedPoint (P : ImportedPoint) :
    toImportedPoint (fromImportedPoint P) = P := by
  ext i
  fin_cases i <;>
    simp [fromImportedPoint, toImportedPoint, _root_.CenterAreaLemma.point]

private lemma importedPoint_norm_point_sq (x y : ℝ) :
    ‖(_root_.CenterAreaLemma.point x y)‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [_root_.CenterAreaLemma.point, Fin.sum_univ_two]

private lemma importedPoint_norm_point_of_sq_add_eq_one {x y : ℝ}
    (h : x ^ 2 + y ^ 2 = 1) :
    ‖(_root_.CenterAreaLemma.point x y)‖ = (1 : ℝ) := by
  have hsq : ‖(_root_.CenterAreaLemma.point x y)‖ ^ 2 = (1 : ℝ) := by
    rw [importedPoint_norm_point_sq x y, h]
  have hn : 0 ≤ ‖(_root_.CenterAreaLemma.point x y)‖ := norm_nonneg _
  nlinarith

private lemma importedPoint_inner_point_left (P : ImportedPoint) (x y : ℝ) :
    inner ℝ P (_root_.CenterAreaLemma.point x y) = P 0 * x + P 1 * y := by
  simp [real_inner_eq_re_inner, PiLp.inner_apply, _root_.CenterAreaLemma.point,
    Fin.sum_univ_two]
  ring

private lemma importedPoint_inner_point_right (x y : ℝ) (P : ImportedPoint) :
    inner ℝ (_root_.CenterAreaLemma.point x y) P = x * P 0 + y * P 1 := by
  rw [real_inner_comm]
  rw [importedPoint_inner_point_left]
  ring

private def importedClosedUnitSquareCarrier (p : Point) (c s : ℝ) :
    Set ImportedPoint :=
  {Q : ImportedPoint |
    |inner ℝ (Q - toImportedPoint p) (_root_.CenterAreaLemma.point c s)| ≤ (1 : ℝ) / 2 ∧
      |inner ℝ (Q - toImportedPoint p) (_root_.CenterAreaLemma.point (-s) c)|
        ≤ (1 : ℝ) / 2}

private def importedUnitSquare (p : Point) (c s : ℝ)
    (hcircle : c ^ 2 + s ^ 2 = 1) :
    _root_.CenterAreaLemma.UnitSquare where
  carrier := importedClosedUnitSquareCarrier p c s
  center := toImportedPoint p
  isUnitSquare := by
    refine ⟨_root_.CenterAreaLemma.point c s,
      _root_.CenterAreaLemma.point (-s) c, ?_, ?_, ?_, rfl⟩
    · exact importedPoint_norm_point_of_sq_add_eq_one hcircle
    · apply importedPoint_norm_point_of_sq_add_eq_one
      nlinarith [hcircle]
    · simp [real_inner_eq_re_inner, PiLp.inner_apply, _root_.CenterAreaLemma.point,
        Fin.sum_univ_two]
      ring

private lemma not_mem_interior_axisAlignedUnitSquareAtOrigin_of_x_eq_half
    {P : ImportedPoint}
    (hP : P ∈ interior _root_.CenterAreaLemma.axisAlignedUnitSquareAtOrigin)
    (hx : P 0 = (1 : ℝ) / 2) :
    False := by
  rcases Metric.isOpen_iff.mp isOpen_interior P hP with ⟨ε, hεpos, hεball⟩
  let δ : ℝ := min (ε / 2) (1 / 4 : ℝ)
  have hδpos : 0 < δ := by
    dsimp [δ]
    exact lt_min (by linarith) (by norm_num)
  have hδ_lt_ε : δ < ε := by
    have hδ_le : δ ≤ ε / 2 := min_le_left _ _
    linarith
  let P' : ImportedPoint := _root_.CenterAreaLemma.point ((1 : ℝ) / 2 + δ) (P 1)
  have hdist_sq : dist P' P ^ 2 = δ ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    simp [P', _root_.CenterAreaLemma.point, hx, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  have hdist : dist P' P = δ := by
    exact (sq_eq_sq₀ dist_nonneg (le_of_lt hδpos)).mp hdist_sq
  have hP'_int : P' ∈ interior _root_.CenterAreaLemma.axisAlignedUnitSquareAtOrigin := by
    apply hεball
    rw [Metric.mem_ball, hdist]
    exact hδ_lt_ε
  have hP'_car := interior_subset hP'_int
  have hxle : |_root_.CenterAreaLemma.xCoord P'| ≤ (1 : ℝ) / 2 := by
    simpa [_root_.CenterAreaLemma.axisAlignedUnitSquareAtOrigin] using hP'_car.1
  have hxP' : _root_.CenterAreaLemma.xCoord P' = (1 : ℝ) / 2 + δ := by
    simp [P', _root_.CenterAreaLemma.xCoord, _root_.CenterAreaLemma.point]
  have habs : |(1 : ℝ) / 2 + δ| = (1 : ℝ) / 2 + δ := by
    exact abs_of_nonneg (by nlinarith [hδpos])
  rw [hxP', habs] at hxle
  nlinarith [hδpos]

private lemma not_mem_interior_axisAlignedUnitSquareAtOrigin_of_x_eq_neg_half
    {P : ImportedPoint}
    (hP : P ∈ interior _root_.CenterAreaLemma.axisAlignedUnitSquareAtOrigin)
    (hx : P 0 = -(1 : ℝ) / 2) :
    False := by
  rcases Metric.isOpen_iff.mp isOpen_interior P hP with ⟨ε, hεpos, hεball⟩
  let δ : ℝ := min (ε / 2) (1 / 4 : ℝ)
  have hδpos : 0 < δ := by
    dsimp [δ]
    exact lt_min (by linarith) (by norm_num)
  have hδ_lt_ε : δ < ε := by
    have hδ_le : δ ≤ ε / 2 := min_le_left _ _
    linarith
  let P' : ImportedPoint := _root_.CenterAreaLemma.point (-(1 : ℝ) / 2 - δ) (P 1)
  have hdist_sq : dist P' P ^ 2 = δ ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    simp [P', _root_.CenterAreaLemma.point, hx, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  have hdist : dist P' P = δ := by
    exact (sq_eq_sq₀ dist_nonneg (le_of_lt hδpos)).mp hdist_sq
  have hP'_int : P' ∈ interior _root_.CenterAreaLemma.axisAlignedUnitSquareAtOrigin := by
    apply hεball
    rw [Metric.mem_ball, hdist]
    exact hδ_lt_ε
  have hP'_car := interior_subset hP'_int
  have hxle : |_root_.CenterAreaLemma.xCoord P'| ≤ (1 : ℝ) / 2 := by
    simpa [_root_.CenterAreaLemma.axisAlignedUnitSquareAtOrigin] using hP'_car.1
  have hxP' : _root_.CenterAreaLemma.xCoord P' = -(1 : ℝ) / 2 - δ := by
    simp [P', _root_.CenterAreaLemma.xCoord, _root_.CenterAreaLemma.point]
  have habs : |-(1 : ℝ) / 2 - δ| = (1 : ℝ) / 2 + δ := by
    rw [abs_of_nonpos]
    · ring
    · nlinarith [hδpos]
  rw [hxP', habs] at hxle
  nlinarith [hδpos]

private lemma not_mem_interior_axisAlignedUnitSquareAtOrigin_of_y_eq_half
    {P : ImportedPoint}
    (hP : P ∈ interior _root_.CenterAreaLemma.axisAlignedUnitSquareAtOrigin)
    (hy : P 1 = (1 : ℝ) / 2) :
    False := by
  rcases Metric.isOpen_iff.mp isOpen_interior P hP with ⟨ε, hεpos, hεball⟩
  let δ : ℝ := min (ε / 2) (1 / 4 : ℝ)
  have hδpos : 0 < δ := by
    dsimp [δ]
    exact lt_min (by linarith) (by norm_num)
  have hδ_lt_ε : δ < ε := by
    have hδ_le : δ ≤ ε / 2 := min_le_left _ _
    linarith
  let P' : ImportedPoint := _root_.CenterAreaLemma.point (P 0) ((1 : ℝ) / 2 + δ)
  have hdist_sq : dist P' P ^ 2 = δ ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    simp [P', _root_.CenterAreaLemma.point, hy, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  have hdist : dist P' P = δ := by
    exact (sq_eq_sq₀ dist_nonneg (le_of_lt hδpos)).mp hdist_sq
  have hP'_int : P' ∈ interior _root_.CenterAreaLemma.axisAlignedUnitSquareAtOrigin := by
    apply hεball
    rw [Metric.mem_ball, hdist]
    exact hδ_lt_ε
  have hP'_car := interior_subset hP'_int
  have hyle : |_root_.CenterAreaLemma.heightAboveXAxis P'| ≤ (1 : ℝ) / 2 := by
    simpa [_root_.CenterAreaLemma.axisAlignedUnitSquareAtOrigin] using hP'_car.2
  have hyP' : _root_.CenterAreaLemma.heightAboveXAxis P' = (1 : ℝ) / 2 + δ := by
    simp [P', _root_.CenterAreaLemma.heightAboveXAxis, _root_.CenterAreaLemma.point]
  have habs : |(1 : ℝ) / 2 + δ| = (1 : ℝ) / 2 + δ := by
    exact abs_of_nonneg (by nlinarith [hδpos])
  rw [hyP', habs] at hyle
  nlinarith [hδpos]

private lemma not_mem_interior_axisAlignedUnitSquareAtOrigin_of_y_eq_neg_half
    {P : ImportedPoint}
    (hP : P ∈ interior _root_.CenterAreaLemma.axisAlignedUnitSquareAtOrigin)
    (hy : P 1 = -(1 : ℝ) / 2) :
    False := by
  rcases Metric.isOpen_iff.mp isOpen_interior P hP with ⟨ε, hεpos, hεball⟩
  let δ : ℝ := min (ε / 2) (1 / 4 : ℝ)
  have hδpos : 0 < δ := by
    dsimp [δ]
    exact lt_min (by linarith) (by norm_num)
  have hδ_lt_ε : δ < ε := by
    have hδ_le : δ ≤ ε / 2 := min_le_left _ _
    linarith
  let P' : ImportedPoint := _root_.CenterAreaLemma.point (P 0) (-(1 : ℝ) / 2 - δ)
  have hdist_sq : dist P' P ^ 2 = δ ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    simp [P', _root_.CenterAreaLemma.point, hy, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  have hdist : dist P' P = δ := by
    exact (sq_eq_sq₀ dist_nonneg (le_of_lt hδpos)).mp hdist_sq
  have hP'_int : P' ∈ interior _root_.CenterAreaLemma.axisAlignedUnitSquareAtOrigin := by
    apply hεball
    rw [Metric.mem_ball, hdist]
    exact hδ_lt_ε
  have hP'_car := interior_subset hP'_int
  have hyle : |_root_.CenterAreaLemma.heightAboveXAxis P'| ≤ (1 : ℝ) / 2 := by
    simpa [_root_.CenterAreaLemma.axisAlignedUnitSquareAtOrigin] using hP'_car.2
  have hyP' : _root_.CenterAreaLemma.heightAboveXAxis P' = -(1 : ℝ) / 2 - δ := by
    simp [P', _root_.CenterAreaLemma.heightAboveXAxis, _root_.CenterAreaLemma.point]
  have habs : |-(1 : ℝ) / 2 - δ| = (1 : ℝ) / 2 + δ := by
    rw [abs_of_nonpos]
    · ring
    · nlinarith [hδpos]
  rw [hyP', habs] at hyle
  nlinarith [hδpos]

private lemma mem_interior_axisAlignedUnitSquareAtOrigin_strict
    {P : ImportedPoint}
    (hP : P ∈ interior _root_.CenterAreaLemma.axisAlignedUnitSquareAtOrigin) :
    |P 0| < (1 : ℝ) / 2 ∧ |P 1| < (1 : ℝ) / 2 := by
  have hcar := interior_subset hP
  have hxle : |P 0| ≤ (1 : ℝ) / 2 := by
    simpa [_root_.CenterAreaLemma.axisAlignedUnitSquareAtOrigin,
      _root_.CenterAreaLemma.xCoord] using hcar.1
  have hyle : |P 1| ≤ (1 : ℝ) / 2 := by
    simpa [_root_.CenterAreaLemma.axisAlignedUnitSquareAtOrigin,
      _root_.CenterAreaLemma.heightAboveXAxis] using hcar.2
  constructor
  · by_contra hxnot
    have hxabs : |P 0| = (1 : ℝ) / 2 :=
      le_antisymm hxle (le_of_not_gt hxnot)
    have hx_sq : (P 0) ^ 2 = ((1 : ℝ) / 2) ^ 2 := by
      calc
        (P 0) ^ 2 = |P 0| ^ 2 := by rw [sq_abs]
        _ = ((1 : ℝ) / 2) ^ 2 := by rw [hxabs]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx_sq with hx | hx
    · exact not_mem_interior_axisAlignedUnitSquareAtOrigin_of_x_eq_half hP hx
    · have hx' : P 0 = -(1 : ℝ) / 2 := by
        rw [hx]
        norm_num
      exact not_mem_interior_axisAlignedUnitSquareAtOrigin_of_x_eq_neg_half hP hx'
  · by_contra hynot
    have hyabs : |P 1| = (1 : ℝ) / 2 :=
      le_antisymm hyle (le_of_not_gt hynot)
    have hy_sq : (P 1) ^ 2 = ((1 : ℝ) / 2) ^ 2 := by
      calc
        (P 1) ^ 2 = |P 1| ^ 2 := by rw [sq_abs]
        _ = ((1 : ℝ) / 2) ^ 2 := by rw [hyabs]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq with hy | hy
    · exact not_mem_interior_axisAlignedUnitSquareAtOrigin_of_y_eq_half hP hy
    · have hy' : P 1 = -(1 : ℝ) / 2 := by
        rw [hy]
        norm_num
      exact not_mem_interior_axisAlignedUnitSquareAtOrigin_of_y_eq_neg_half hP hy'

private lemma imported_interior_subset_openUnitSquare
    {p : Point} {c s : ℝ} (hcircle : c ^ 2 + s ^ 2 = 1)
    {Q : ImportedPoint}
    (hQ : Q ∈ interior (importedUnitSquare p c s hcircle).carrier) :
    fromImportedPoint Q ∈ openUnitSquare p c s := by
  let e : ImportedPoint := _root_.CenterAreaLemma.point c s
  let f : ImportedPoint := _root_.CenterAreaLemma.point (-s) c
  have he : ‖e‖ = (1 : ℝ) := by
    exact importedPoint_norm_point_of_sq_add_eq_one hcircle
  have hf : ‖f‖ = (1 : ℝ) := by
    apply importedPoint_norm_point_of_sq_add_eq_one
    nlinarith [hcircle]
  have hef : inner ℝ e f = 0 := by
    simp [e, f, real_inner_eq_re_inner, PiLp.inner_apply,
      _root_.CenterAreaLemma.point, Fin.sum_univ_two]
    ring
  let φ : ImportedPoint ≃ᵃⁱ[ℝ] ImportedPoint :=
    _root_.CenterAreaLemma.squareNormalizer (toImportedPoint p) e f he hf hef
  have hcarrier :
      (importedUnitSquare p c s hcircle).carrier =
        {P : ImportedPoint |
          |inner ℝ (P - toImportedPoint p) e| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - toImportedPoint p) f| ≤ (1 / 2 : ℝ)} := by
    rfl
  have himage :
      φ '' (importedUnitSquare p c s hcircle).carrier =
        _root_.CenterAreaLemma.axisAlignedUnitSquareAtOrigin := by
    simpa [φ, e, f] using
      _root_.CenterAreaLemma.squareNormalizer_image_carrier
        (importedUnitSquare p c s hcircle).carrier (toImportedPoint p) e f
        he hf hef hcarrier
  have hφQ_axis :
      φ Q ∈ interior _root_.CenterAreaLemma.axisAlignedUnitSquareAtOrigin := by
    have hφQ :
        φ Q ∈ interior (φ '' (importedUnitSquare p c s hcircle).carrier) := by
      rw [_root_.CenterAreaLemma.affine_image_interior]
      exact ⟨Q, hQ, rfl⟩
    simpa [himage] using hφQ
  have hstrict := mem_interior_axisAlignedUnitSquareAtOrigin_strict hφQ_axis
  have hfirst :
      |inner ℝ (Q - toImportedPoint p) e| < (1 : ℝ) / 2 := by
    have hx := _root_.CenterAreaLemma.xCoord_squareNormalizer
      (toImportedPoint p) e f Q he hf hef
    have hxstrict :
        |_root_.CenterAreaLemma.xCoord (φ Q)| < (1 : ℝ) / 2 := by
      simpa [φ, _root_.CenterAreaLemma.xCoord] using hstrict.1
    simpa [φ, hx] using hxstrict
  have hsecond :
      |inner ℝ (Q - toImportedPoint p) f| < (1 : ℝ) / 2 := by
    have hy := _root_.CenterAreaLemma.heightAboveXAxis_squareNormalizer
      (toImportedPoint p) e f Q he hf hef
    have hystrict :
        |_root_.CenterAreaLemma.heightAboveXAxis (φ Q)| < (1 : ℝ) / 2 := by
      simpa [φ, _root_.CenterAreaLemma.heightAboveXAxis] using hstrict.2
    simpa [φ, hy] using hystrict
  have hfirst_coord :
      inner ℝ (Q - toImportedPoint p) e =
        ((fromImportedPoint Q).1 - p.1) * c + ((fromImportedPoint Q).2 - p.2) * s := by
    simp [fromImportedPoint, toImportedPoint, e, _root_.CenterAreaLemma.point,
      real_inner_eq_re_inner, PiLp.inner_apply, Fin.sum_univ_two]
    ring
  have hsecond_coord :
      inner ℝ (Q - toImportedPoint p) f =
        -((fromImportedPoint Q).1 - p.1) * s + ((fromImportedPoint Q).2 - p.2) * c := by
    simp [fromImportedPoint, toImportedPoint, f, _root_.CenterAreaLemma.point,
      real_inner_eq_re_inner, PiLp.inner_apply, Fin.sum_univ_two]
    ring
  exact ⟨by simpa [openUnitSquare, hfirst_coord] using hfirst,
    by simpa [openUnitSquare, hsecond_coord] using hsecond⟩

private theorem imported_pairwiseInteriorDisjoint
    {A B C : Point} {cA sA cB sB cC sC : ℝ}
    (hcircleA : cA ^ 2 + sA ^ 2 = 1)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hAB : Disjoint (openUnitSquare A cA sA) (openUnitSquare B cB sB))
    (hAC : Disjoint (openUnitSquare A cA sA) (openUnitSquare C cC sC))
    (hBC : Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC)) :
    _root_.CenterAreaLemma.PairwiseInteriorDisjoint
      (importedUnitSquare A cA sA hcircleA)
      (importedUnitSquare B cB sB hcircleB)
      (importedUnitSquare C cC sC hcircleC) := by
  constructor
  · rw [Set.disjoint_left] at hAB ⊢
    intro Q hQA hQB
    exact hAB
      (imported_interior_subset_openUnitSquare hcircleA hQA)
      (imported_interior_subset_openUnitSquare hcircleB hQB)
  constructor
  · rw [Set.disjoint_left] at hAC ⊢
    intro Q hQA hQC
    exact hAC
      (imported_interior_subset_openUnitSquare hcircleA hQA)
      (imported_interior_subset_openUnitSquare hcircleC hQC)
  · rw [Set.disjoint_left] at hBC ⊢
    intro Q hQB hQC
    exact hBC
      (imported_interior_subset_openUnitSquare hcircleB hQB)
      (imported_interior_subset_openUnitSquare hcircleC hQC)

private lemma imported_triangleArea_eq (A B C : Point) :
    _root_.CenterAreaLemma.triangleArea
      (toImportedPoint A) (toImportedPoint B) (toImportedPoint C) =
      triangleArea A B C := by
  simp [_root_.CenterAreaLemma.triangleArea, _root_.CenterAreaLemma.signedDoubleArea,
    triangleArea, twiceTriangleArea, signedTwiceTriangleArea,
    toImportedPoint_apply_zero, toImportedPoint_apply_one]

private lemma imported_sqDistance_eq_dist_sq (A B : Point) :
    dist (toImportedPoint A) (toImportedPoint B) ^ 2 = sqDistance A B := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [sqDistance, toImportedPoint, _root_.CenterAreaLemma.point, Fin.sum_univ_two,
    Real.dist_eq, sq_abs]
  ring

private lemma imported_nonObtuse_of_nonobtuse {A B C : Point}
    (h : NonobtuseTriangle A B C) :
    _root_.CenterAreaLemma.NonObtuseTriangle
      (toImportedPoint A) (toImportedPoint B) (toImportedPoint C) := by
  dsimp [_root_.CenterAreaLemma.NonObtuseTriangle]
  rw [imported_sqDistance_eq_dist_sq, imported_sqDistance_eq_dist_sq,
    imported_sqDistance_eq_dist_sq]
  rcases h with ⟨hdotA, hdotB, hdotC⟩
  have hdistA :
      sqDistance B C =
        sqDistance A B + sqDistance A C - 2 * dotAt A B C := by
    simp [sqDistance, dotAt]
    ring
  have hdistB :
      sqDistance A C =
        sqDistance A B + sqDistance B C - 2 * dotAt B A C := by
    simp [sqDistance, dotAt]
    ring
  have hdistC :
      sqDistance A B =
        sqDistance A C + sqDistance B C - 2 * dotAt C A B := by
    simp [sqDistance, dotAt]
    ring
  constructor
  · rw [hdistA]
    nlinarith [hdotA]
  constructor
  · rw [hdistB]
    nlinarith [hdotB]
  · rw [hdistC]
    nlinarith [hdotC]

theorem centerAreaLemma_from_imported : CenterAreaLemma := by
  intro A B C cA sA cB sB cC sC hcircleA hcircleB hcircleC hAB hAC hBC hnonobtuse
  let S_A := importedUnitSquare A cA sA hcircleA
  let S_B := importedUnitSquare B cB sB hcircleB
  let S_C := importedUnitSquare C cC sC hcircleC
  have hdisj :
      _root_.CenterAreaLemma.PairwiseInteriorDisjoint S_A S_B S_C := by
    exact imported_pairwiseInteriorDisjoint hcircleA hcircleB hcircleC hAB hAC hBC
  have hnonobtuse' :
      _root_.CenterAreaLemma.NonObtuseTriangle
        (toImportedPoint A) (toImportedPoint B) (toImportedPoint C) :=
    imported_nonObtuse_of_nonobtuse hnonobtuse
  have hmain :
      _root_.CenterAreaLemma.triangleArea
        (toImportedPoint A) (toImportedPoint B) (toImportedPoint C)
          ≥ (1 / 2 : ℝ) :=
    _root_.CenterAreaLemma.center_area_lemma S_A S_B S_C
      (toImportedPoint A) (toImportedPoint B) (toImportedPoint C)
      rfl rfl rfl hdisj hnonobtuse'
  simpa [imported_triangleArea_eq] using hmain

theorem centerAreaCompactBranch_from_imported : CenterAreaCompactBranch :=
  centerAreaCompactBranch_of_centerAreaLemma centerAreaLemma_from_imported

theorem axisAlignedCentralCompactBranch_from_imported : AxisAlignedCentralCompactBranch := by
  intro B C cB sB cC sC hcircleB hcircleC hAB hAC hBC hnonobtuse hABlt hAClt hBClt
  exact centerAreaCompactBranch_from_imported
    (A := ((0, 0) : Point)) (B := B) (C := C)
    (cA := 1) (sA := 0) (cB := cB) (sB := sB) (cC := cC) (sC := sC)
    (by norm_num) hcircleB hcircleC hAB hAC hBC hnonobtuse hABlt hAClt hBClt

end ElementaryObstructions
end SquareFacts
