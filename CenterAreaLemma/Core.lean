import Mathlib

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

abbrev Point : Type := EuclideanSpace ℝ (Fin 2)

/-- `IsUnitSquare carrier center` means that `carrier` is a closed unit square
in the Euclidean plane whose center is `center`.

The square is represented by two orthonormal side normals `e` and `f`; a point
belongs to the square exactly when its two signed coordinates in these
directions have absolute value at most `1 / 2`.
-/
def IsUnitSquare (carrier : Set Point) (center : Point) : Prop :=
  ∃ e f : Point,
    ‖e‖ = (1 : ℝ) ∧ ‖f‖ = (1 : ℝ) ∧ inner ℝ e f = 0 ∧
      carrier = {P : Point | |inner ℝ (P - center) e| ≤ (1 / 2 : ℝ) ∧
        |inner ℝ (P - center) f| ≤ (1 / 2 : ℝ)}

/-- A unit square in the plane, packaged with its center. -/
structure UnitSquare where
  carrier : Set Point
  center : Point
  isUnitSquare : IsUnitSquare carrier center

/-- The three squares have pairwise disjoint interiors. -/
def PairwiseInteriorDisjoint (S_A S_B S_C : UnitSquare) : Prop :=
  Disjoint (interior S_A.carrier) (interior S_B.carrier) ∧
    Disjoint (interior S_A.carrier) (interior S_C.carrier) ∧
      Disjoint (interior S_B.carrier) (interior S_C.carrier)

/-- The squared side-length inequalities characterizing a non-obtuse triangle. -/
def NonObtuseTriangle (A B C : Point) : Prop :=
  dist A B ^ 2 + dist A C ^ 2 ≥ dist B C ^ 2 ∧
    dist A B ^ 2 + dist B C ^ 2 ≥ dist A C ^ 2 ∧
      dist A C ^ 2 + dist B C ^ 2 ≥ dist A B ^ 2

/-- Twice the signed area of the triangle `ABC`, computed by a determinant. -/
def signedDoubleArea (A B C : Point) : ℝ :=
  (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)

/-- The Euclidean area of the triangle `ABC`. -/
def triangleArea (A B C : Point) : ℝ :=
  |signedDoubleArea A B C| / 2

/-- The determinant formula for squared signed area, expressed as the Gram
determinant of the two edge vectors from `A`. -/
theorem signedDoubleArea_sq_eq_gram (A B C : Point) :
    signedDoubleArea A B C ^ 2 =
      ‖B - A‖ ^ 2 * ‖C - A‖ ^ 2 - inner ℝ (B - A) (C - A) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp [signedDoubleArea, real_inner_eq_re_inner, PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- Triangle area is invariant under affine isometry equivalences of the
plane.  This avoids having to track whether the isometry preserves or reverses
orientation. -/
theorem triangleArea_affine_isometry
    (φ : Point ≃ᵃⁱ[ℝ] Point) (A B C : Point) :
    triangleArea (φ A) (φ B) (φ C) = triangleArea A B C := by
  have hsq :
      signedDoubleArea (φ A) (φ B) (φ C) ^ 2 =
        signedDoubleArea A B C ^ 2 := by
    rw [signedDoubleArea_sq_eq_gram, signedDoubleArea_sq_eq_gram]
    have hBA : φ B - φ A = φ.linearIsometryEquiv (B - A) := by
      simpa using (φ.map_vsub B A).symm
    have hCA : φ C - φ A = φ.linearIsometryEquiv (C - A) := by
      simpa using (φ.map_vsub C A).symm
    rw [hBA, hCA]
    rw [φ.linearIsometryEquiv.norm_map, φ.linearIsometryEquiv.norm_map,
      φ.linearIsometryEquiv.inner_map_map]
  have habs :
      |signedDoubleArea (φ A) (φ B) (φ C)| = |signedDoubleArea A B C| := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · rw [h]
    · rw [h, abs_neg]
  simp [triangleArea, habs]

/-- The height of a point above the x-axis in the current coordinates. -/
def heightAboveXAxis (C : Point) : ℝ :=
  C 1

/-- The x-coordinate of a point. -/
def xCoord (C : Point) : ℝ :=
  C 0

/-- The origin in the plane. -/
def origin : Point :=
  0

/-- The point with coordinates `(x, y)`. -/
def point (x y : ℝ) : Point :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    (fun i : Fin 2 => if i = (0 : Fin 2) then x else y)

/-- The axis-aligned unit square centered at the origin. -/
def axisAlignedUnitSquareAtOrigin : Set Point :=
  {P : Point | |xCoord P| ≤ (1 / 2 : ℝ) ∧ |heightAboveXAxis P| ≤ (1 / 2 : ℝ)}

/-- The fixed axis-aligned square is a concrete unit square. -/
theorem axisAlignedUnitSquareAtOrigin_isUnitSquare :
    IsUnitSquare axisAlignedUnitSquareAtOrigin origin := by
  refine ⟨point 1 0, point 0 1, ?_, ?_, ?_, ?_⟩
  · have hsq : ‖(point 1 0)‖ ^ 2 = (1 : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [point]
    have hn : 0 ≤ ‖(point 1 0)‖ := norm_nonneg _
    nlinarith
  · have hsq : ‖(point 0 1)‖ ^ 2 = (1 : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [point]
    have hn : 0 ≤ ‖(point 0 1)‖ := norm_nonneg _
    nlinarith
  · simp [real_inner_eq_re_inner, PiLp.inner_apply, point]
  · ext P
    simp [axisAlignedUnitSquareAtOrigin, origin, xCoord, heightAboveXAxis,
      real_inner_eq_re_inner, PiLp.inner_apply, point]

/-- Packaged version of the fixed axis-aligned square. -/
def axisAlignedUnitSquare : UnitSquare where
  carrier := axisAlignedUnitSquareAtOrigin
  center := origin
  isUnitSquare := axisAlignedUnitSquareAtOrigin_isUnitSquare

/-- The ordered pair of side normals as a `Fin 2`-indexed family. -/
def orthonormalPairVec (e f : Point) (i : Fin 2) : Point :=
  if i = 0 then e else f

/-- Two unit perpendicular vectors in the plane form an orthonormal family. -/
theorem orthonormalPairVec_orthonormal
    (e f : Point)
    (he : ‖e‖ = (1 : ℝ)) (hf : ‖f‖ = (1 : ℝ)) (hef : inner ℝ e f = 0) :
    Orthonormal ℝ (orthonormalPairVec e f) := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [orthonormalPairVec, he, hf, hef, real_inner_comm, inner_self_eq_norm_sq_to_K]

/-- In the plane, a unit perpendicular pair is a basis. -/
def orthonormalPairBasis
    (e f : Point)
    (he : ‖e‖ = (1 : ℝ)) (hf : ‖f‖ = (1 : ℝ)) (hef : inner ℝ e f = 0) :
    Basis (Fin 2) ℝ Point :=
  basisOfOrthonormalOfCardEqFinrank
    (orthonormalPairVec_orthonormal e f he hf hef) (by simp)

theorem orthonormalPairBasis_orthonormal
    (e f : Point)
    (he : ‖e‖ = (1 : ℝ)) (hf : ‖f‖ = (1 : ℝ)) (hef : inner ℝ e f = 0) :
    Orthonormal ℝ (orthonormalPairBasis e f he hf hef) := by
  rw [show ((orthonormalPairBasis e f he hf hef : Basis (Fin 2) ℝ Point) : Fin 2 → Point) =
      orthonormalPairVec e f by
    exact coe_basisOfOrthonormalOfCardEqFinrank _ _]
  exact orthonormalPairVec_orthonormal e f he hf hef

/-- Coordinate representation in the orthonormal basis determined by a unit
perpendicular pair. -/
def orthonormalPairRepr
    (e f : Point)
    (he : ‖e‖ = (1 : ℝ)) (hf : ‖f‖ = (1 : ℝ)) (hef : inner ℝ e f = 0) :
    Point ≃ₗᵢ[ℝ] Point :=
  ((orthonormalPairBasis e f he hf hef).toOrthonormalBasis
    (orthonormalPairBasis_orthonormal e f he hf hef)).repr

theorem orthonormalPairRepr_coord0
    (e f v : Point)
    (he : ‖e‖ = (1 : ℝ)) (hf : ‖f‖ = (1 : ℝ)) (hef : inner ℝ e f = 0) :
    (orthonormalPairRepr e f he hf hef v) 0 = inner ℝ e v := by
  change ((((orthonormalPairBasis e f he hf hef).toOrthonormalBasis
    (orthonormalPairBasis_orthonormal e f he hf hef)).repr v) 0) = inner ℝ e v
  rw [OrthonormalBasis.repr_apply_apply]
  simp [orthonormalPairBasis, orthonormalPairVec]

theorem orthonormalPairRepr_coord1
    (e f v : Point)
    (he : ‖e‖ = (1 : ℝ)) (hf : ‖f‖ = (1 : ℝ)) (hef : inner ℝ e f = 0) :
    (orthonormalPairRepr e f he hf hef v) 1 = inner ℝ f v := by
  change ((((orthonormalPairBasis e f he hf hef).toOrthonormalBasis
    (orthonormalPairBasis_orthonormal e f he hf hef)).repr v) 1) = inner ℝ f v
  rw [OrthonormalBasis.repr_apply_apply]
  simp [orthonormalPairBasis, orthonormalPairVec]

/-- Parseval identity in the orthonormal coordinates determined by `e,f`. -/
theorem orthonormalPair_inner_sq_sum
    (e f v : Point)
    (he : ‖e‖ = (1 : ℝ)) (hf : ‖f‖ = (1 : ℝ)) (hef : inner ℝ e f = 0) :
    inner ℝ e v ^ 2 + inner ℝ f v ^ 2 = ‖v‖ ^ 2 := by
  let L : Point ≃ₗᵢ[ℝ] Point := orthonormalPairRepr e f he hf hef
  have hnorm : ‖L v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [L.norm_map]
  rw [EuclideanSpace.real_norm_sq_eq] at hnorm
  simpa [L, orthonormalPairRepr_coord0, orthonormalPairRepr_coord1,
    Fin.sum_univ_two] using hnorm

/-- Inner product in the orthonormal coordinates determined by `e,f`. -/
theorem orthonormalPair_inner_eq_sum
    (e f u v : Point)
    (he : ‖e‖ = (1 : ℝ)) (hf : ‖f‖ = (1 : ℝ)) (hef : inner ℝ e f = 0) :
    inner ℝ u v =
      inner ℝ e u * inner ℝ e v + inner ℝ f u * inner ℝ f v := by
  have hu := orthonormalPair_inner_sq_sum e f u he hf hef
  have hv := orthonormalPair_inner_sq_sum e f v he hf hef
  have huv := orthonormalPair_inner_sq_sum e f (u - v) he hf hef
  have huv' :
      (inner ℝ e u - inner ℝ e v) ^ 2 +
          (inner ℝ f u - inner ℝ f v) ^ 2 = ‖u - v‖ ^ 2 := by
    simpa [inner_sub_right] using huv
  rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two]
  nlinarith

/-- The affine isometry that normalizes a square with center `A` and
orthonormal side normals `e,f`: first translate `A` to the origin, then take
coordinates in the `e,f` basis. -/
def squareNormalizer
    (A e f : Point)
    (he : ‖e‖ = (1 : ℝ)) (hf : ‖f‖ = (1 : ℝ)) (hef : inner ℝ e f = 0) :
    Point ≃ᵃⁱ[ℝ] Point :=
  let L : Point ≃ₗᵢ[ℝ] Point := orthonormalPairRepr e f he hf hef
  AffineIsometryEquiv.mk' (fun P : Point => L (P - A)) L A (by
    intro P
    simp)

theorem squareNormalizer_apply
    (A e f P : Point)
    (he : ‖e‖ = (1 : ℝ)) (hf : ‖f‖ = (1 : ℝ)) (hef : inner ℝ e f = 0) :
    squareNormalizer A e f he hf hef P =
      orthonormalPairRepr e f he hf hef (P - A) := by
  rfl

theorem squareNormalizer_center
    (A e f : Point)
    (he : ‖e‖ = (1 : ℝ)) (hf : ‖f‖ = (1 : ℝ)) (hef : inner ℝ e f = 0) :
    squareNormalizer A e f he hf hef A = origin := by
  simp [squareNormalizer, origin]

theorem xCoord_squareNormalizer
    (A e f P : Point)
    (he : ‖e‖ = (1 : ℝ)) (hf : ‖f‖ = (1 : ℝ)) (hef : inner ℝ e f = 0) :
    xCoord (squareNormalizer A e f he hf hef P) = inner ℝ (P - A) e := by
  rw [squareNormalizer_apply]
  change (orthonormalPairRepr e f he hf hef (P - A)) 0 = inner ℝ (P - A) e
  rw [orthonormalPairRepr_coord0]
  exact (real_inner_comm e (P - A)).symm

theorem heightAboveXAxis_squareNormalizer
    (A e f P : Point)
    (he : ‖e‖ = (1 : ℝ)) (hf : ‖f‖ = (1 : ℝ)) (hef : inner ℝ e f = 0) :
    heightAboveXAxis (squareNormalizer A e f he hf hef P) = inner ℝ (P - A) f := by
  rw [squareNormalizer_apply]
  change (orthonormalPairRepr e f he hf hef (P - A)) 1 = inner ℝ (P - A) f
  rw [orthonormalPairRepr_coord1]
  exact (real_inner_comm f (P - A)).symm

/-- The square normalizer sends a square described by the corresponding
orthonormal side normals exactly to the fixed axis-aligned unit square. -/
theorem squareNormalizer_image_carrier
    (carrier : Set Point) (A e f : Point)
    (he : ‖e‖ = (1 : ℝ)) (hf : ‖f‖ = (1 : ℝ)) (hef : inner ℝ e f = 0)
    (hcarrier :
      carrier = {P : Point | |inner ℝ (P - A) e| ≤ (1 / 2 : ℝ) ∧
        |inner ℝ (P - A) f| ≤ (1 / 2 : ℝ)}) :
    squareNormalizer A e f he hf hef '' carrier = axisAlignedUnitSquareAtOrigin := by
  let φ := squareNormalizer A e f he hf hef
  ext P
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    rw [hcarrier] at hQ
    exact ⟨by simpa [φ, axisAlignedUnitSquareAtOrigin, xCoord_squareNormalizer] using hQ.1,
      by simpa [φ, axisAlignedUnitSquareAtOrigin, heightAboveXAxis_squareNormalizer] using hQ.2⟩
  · intro hP
    refine ⟨φ.symm P, ?_, ?_⟩
    · rw [hcarrier]
      constructor
      · have hxeq : xCoord P = inner ℝ (φ.symm P - A) e := by
          calc
            xCoord P = xCoord (φ (φ.symm P)) := by
              exact congrArg xCoord (φ.apply_symm_apply P).symm
            _ = inner ℝ (φ.symm P - A) e := by
              change xCoord (squareNormalizer A e f he hf hef (φ.symm P)) =
                inner ℝ (φ.symm P - A) e
              exact xCoord_squareNormalizer A e f (φ.symm P) he hf hef
        simpa [hxeq] using hP.1
      · have hyeq : heightAboveXAxis P = inner ℝ (φ.symm P - A) f := by
          calc
            heightAboveXAxis P = heightAboveXAxis (φ (φ.symm P)) := by
              exact congrArg heightAboveXAxis (φ.apply_symm_apply P).symm
            _ = inner ℝ (φ.symm P - A) f := by
              change heightAboveXAxis (squareNormalizer A e f he hf hef (φ.symm P)) =
                inner ℝ (φ.symm P - A) f
              exact heightAboveXAxis_squareNormalizer A e f (φ.symm P) he hf hef
        simpa [hyeq] using hP.2
    · simp [φ]

theorem dist_origin_sq (P : Point) :
    dist origin P ^ 2 = xCoord P ^ 2 + heightAboveXAxis P ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [origin, xCoord, heightAboveXAxis, Fin.sum_univ_two]

theorem dist_point_t_zero_sq (t : ℝ) (P : Point) :
    dist (point t 0) P ^ 2 = (xCoord P - t) ^ 2 + heightAboveXAxis P ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [point, xCoord, heightAboveXAxis, Fin.sum_univ_two, Real.dist_eq, sq_abs,
    sub_eq_add_neg]
  ring

theorem dist_origin_point_t_zero_sq (t : ℝ) :
    dist origin (point t 0) ^ 2 = t ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [origin, point]

/-- Coordinate expansion of the Euclidean inner product in the plane. -/
theorem inner_eq_coords (P Q : Point) :
    inner ℝ P Q =
      xCoord P * xCoord Q + heightAboveXAxis P * heightAboveXAxis Q := by
  simp [xCoord, heightAboveXAxis, real_inner_eq_re_inner, PiLp.inner_apply,
    Fin.sum_univ_two]
  ring

/-- Coordinate expansion for the displacement from `P` to `Q`. -/
theorem inner_sub_left_eq_coords (P Q n : Point) :
    inner ℝ (Q - P) n =
      (xCoord Q - xCoord P) * xCoord n +
        (heightAboveXAxis Q - heightAboveXAxis P) * heightAboveXAxis n := by
  rw [inner_eq_coords]
  simp [xCoord, heightAboveXAxis]

/-- In normalized coordinates, non-obtuseness forces the third center's
x-coordinate to lie between the first two centers. -/
theorem nonobtuse_forces_x_between
    (t : ℝ) (C : Point)
    (ht : 0 < t)
    (hnonobtuse : NonObtuseTriangle origin (point t 0) C) :
    0 ≤ xCoord C ∧ xCoord C ≤ t := by
  rcases hnonobtuse with ⟨hA, hB, _hC⟩
  have hAB := dist_origin_point_t_zero_sq t
  have hAC := dist_origin_sq C
  have hBC := dist_point_t_zero_sq t C
  constructor
  · have h : t ^ 2 + (xCoord C ^ 2 + heightAboveXAxis C ^ 2) ≥
        (xCoord C - t) ^ 2 + heightAboveXAxis C ^ 2 := by
      simpa [hAB, hAC, hBC] using hA
    nlinarith
  · have h : t ^ 2 + ((xCoord C - t) ^ 2 + heightAboveXAxis C ^ 2) ≥
        xCoord C ^ 2 + heightAboveXAxis C ^ 2 := by
      simpa [hAB, hAC, hBC] using hB
    nlinarith

/-- In normalized coordinates, the non-obtuse condition at `C` says
`height^2 ≥ x * (t - x)`. -/
theorem nonobtuse_forces_x_mul_t_sub_x_le_height_sq
    (t : ℝ) (C : Point)
    (hnonobtuse : NonObtuseTriangle origin (point t 0) C) :
    xCoord C * (t - xCoord C) ≤ heightAboveXAxis C ^ 2 := by
  rcases hnonobtuse with ⟨_hA, _hB, hC⟩
  have hAB := dist_origin_point_t_zero_sq t
  have hAC := dist_origin_sq C
  have hBC := dist_point_t_zero_sq t C
  have h : xCoord C ^ 2 + heightAboveXAxis C ^ 2 +
        ((xCoord C - t) ^ 2 + heightAboveXAxis C ^ 2) ≥ t ^ 2 := by
    simpa [hAB, hAC, hBC] using hC
  nlinarith

/-- A pure algebra lemma: if two points on the x-axis are at horizontal
distances `x` and `v` from a point of height `h`, the two distances are at
least `1`, and non-obtuseness gives `x * v ≤ h^2`, then `h^2 ≥ 1/2`. -/
theorem height_sq_ge_half_of_two_unit_distances_and_nonobtuse_algebra
    (x v h : ℝ)
    (hx : 0 ≤ x)
    (hv : 0 ≤ v)
    (hprod : x * v ≤ h ^ 2)
    (hA : 1 ≤ x ^ 2 + h ^ 2)
    (hB : 1 ≤ v ^ 2 + h ^ 2) :
    (1 / 2 : ℝ) ≤ h ^ 2 := by
  by_contra hnot
  have hh : h ^ 2 < (1 / 2 : ℝ) := lt_of_not_ge hnot
  have hx2 : (1 / 2 : ℝ) < x ^ 2 := by nlinarith
  have hv2 : (1 / 2 : ℝ) < v ^ 2 := by nlinarith
  have hx2pos : 0 < x ^ 2 - (1 / 2 : ℝ) := by linarith
  have hv2pos : 0 < v ^ 2 - (1 / 2 : ℝ) := by linarith
  have hprodpos : 0 < (x ^ 2 - (1 / 2 : ℝ)) * (v ^ 2 - (1 / 2 : ℝ)) :=
    mul_pos hx2pos hv2pos
  have hxy_sq_gt : (1 / 4 : ℝ) < (x * v) ^ 2 := by nlinarith
  have hxy_nonneg : 0 ≤ x * v := mul_nonneg hx hv
  have hxy_lt : x * v < (1 / 2 : ℝ) := lt_of_le_of_lt hprod hh
  have hxy_sq_lt : (x * v) ^ 2 < ((1 / 2 : ℝ) ^ 2) :=
    (sq_lt_sq₀ hxy_nonneg (by norm_num)).2 hxy_lt
  norm_num at hxy_sq_lt
  nlinarith

/-- With the extra information that `C` is at distance at least `1` from both
`A` and `B`, non-obtuseness forces height at least `1 / sqrt 2`.

The bound itself does not use `t ≥ sqrt 2`; that assumption is only useful
later for comparing `1 / sqrt 2` with `1 / t`.
-/
theorem nonobtuse_and_unit_distances_force_height_ge_inv_sqrt_two
    (t : ℝ) (C : Point)
    (ht : 0 < t)
    (hCnonneg : 0 ≤ heightAboveXAxis C)
    (hnonobtuse : NonObtuseTriangle origin (point t 0) C)
    (hAC : 1 ≤ dist origin C)
    (hBC : 1 ≤ dist (point t 0) C) :
    heightAboveXAxis C ≥ 1 / Real.sqrt 2 := by
  have hx_between := nonobtuse_forces_x_between t C ht hnonobtuse
  have hx : 0 ≤ xCoord C := hx_between.1
  have hv : 0 ≤ t - xCoord C := by linarith [hx_between.2]
  have hprod :=
    nonobtuse_forces_x_mul_t_sub_x_le_height_sq t C hnonobtuse
  have hACsq : 1 ≤ dist origin C ^ 2 := by nlinarith
  have hBCsq : 1 ≤ dist (point t 0) C ^ 2 := by nlinarith
  have hACcoord : 1 ≤ xCoord C ^ 2 + heightAboveXAxis C ^ 2 := by
    simpa [dist_origin_sq] using hACsq
  have hBCcoord : 1 ≤ (t - xCoord C) ^ 2 + heightAboveXAxis C ^ 2 := by
    have h : 1 ≤ (xCoord C - t) ^ 2 + heightAboveXAxis C ^ 2 := by
      simpa [dist_point_t_zero_sq] using hBCsq
    nlinarith
  have hsq : (1 / 2 : ℝ) ≤ heightAboveXAxis C ^ 2 :=
    height_sq_ge_half_of_two_unit_distances_and_nonobtuse_algebra
      (xCoord C) (t - xCoord C) (heightAboveXAxis C)
      hx hv hprod hACcoord hBCcoord
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos_of_pos (by norm_num)
  have htarget_nonneg : 0 ≤ 1 / Real.sqrt 2 := by positivity
  have htarget_sq : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hsq' : (1 / Real.sqrt 2) ^ 2 ≤ heightAboveXAxis C ^ 2 := by
    simpa [htarget_sq] using hsq
  exact (sq_le_sq₀ htarget_nonneg hCnonneg).mp hsq'

/-- Therefore, in the case `t ≥ sqrt 2`, the same hypotheses already imply
the height bound needed for the area goal, namely `height ≥ 1 / t`. -/
theorem nonobtuse_and_unit_distances_force_height_ge_inv_t_of_sqrt_two_le_t
    (t : ℝ) (C : Point)
    (htsqrt : Real.sqrt 2 ≤ t)
    (hCnonneg : 0 ≤ heightAboveXAxis C)
    (hnonobtuse : NonObtuseTriangle origin (point t 0) C)
    (hAC : 1 ≤ dist origin C)
    (hBC : 1 ≤ dist (point t 0) C) :
    heightAboveXAxis C ≥ 1 / t := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos_of_pos (by norm_num)
  have htpos : 0 < t := lt_of_lt_of_le hsqrt_pos htsqrt
  have hheight :=
    nonobtuse_and_unit_distances_force_height_ge_inv_sqrt_two
      t C htpos hCnonneg hnonobtuse hAC hBC
  have hinv : 1 / t ≤ 1 / Real.sqrt 2 := by
    exact one_div_le_one_div_of_le hsqrt_pos htsqrt
  exact hinv.trans hheight

/-- The valid coordinate normalization obtained by translating `A` to the
origin, rotating so that `B` lies on the positive x-axis, and reflecting across
the x-axis if necessary so that `C` has nonnegative y-coordinate.

This only constrains the centers.  The three unit squares may have arbitrary
orientations in these coordinates.
-/
def ABNormalizedConfiguration (S_A S_B S_C : UnitSquare) : Prop :=
  S_A.center = origin ∧
    ∃ t : ℝ, 1 ≤ t ∧ S_B.center = point t 0 ∧ 0 ≤ S_C.center 1

/-- The current primary normalization in the written proof: `S_A` is the
axis-aligned unit square centered at the origin, while `S_B` and `S_C` may
move freely and have arbitrary orientations.
-/
def AxisAlignedANormalizedConfiguration (S_A : UnitSquare) : Prop :=
  S_A.center = origin ∧ S_A.carrier = axisAlignedUnitSquareAtOrigin

/-- A side normal of a concrete unit square, extracted from one of the
orthonormal directions witnessing `IsUnitSquare`.  Both orientations of each
normal are allowed. -/
def IsSideNormalOf (S : UnitSquare) (n : Point) : Prop :=
  ∃ e f : Point,
    ‖e‖ = (1 : ℝ) ∧ ‖f‖ = (1 : ℝ) ∧ inner ℝ e f = 0 ∧
      S.carrier = {P : Point | |inner ℝ (P - S.center) e| ≤ (1 / 2 : ℝ) ∧
        |inner ℝ (P - S.center) f| ≤ (1 / 2 : ℝ)} ∧
      (n = e ∨ n = -e ∨ n = f ∨ n = -f)

/-- The directional content of the midpoint obstruction: `S` excludes `P`
through a side whose outward normal points toward `Q`. -/
def ExcludesThroughSideFacing (S : UnitSquare) (P Q : Point) : Prop :=
  ∃ n : Point,
    IsSideNormalOf S n ∧
      0 ≤ inner ℝ (Q - S.center) n ∧
        (1 / 2 : ℝ) ≤ inner ℝ (P - S.center) n

/-- Any side normal extracted from a concrete unit square has unit length. -/
theorem isSideNormalOf_norm_eq_one
    (S : UnitSquare) (n : Point)
    (hn : IsSideNormalOf S n) :
    ‖n‖ = (1 : ℝ) := by
  rcases hn with ⟨e, f, he, hf, _hef, _hcarrier, hwhich⟩
  rcases hwhich with rfl | rfl | rfl | rfl
  · exact he
  · simpa using he
  · exact hf
  · simpa using hf

/-- Coordinate form of `isSideNormalOf_norm_eq_one`. -/
theorem isSideNormalOf_coord_sq_sum
    (S : UnitSquare) (n : Point)
    (hn : IsSideNormalOf S n) :
    xCoord n ^ 2 + heightAboveXAxis n ^ 2 = (1 : ℝ) := by
  have hnorm := isSideNormalOf_norm_eq_one S n hn
  have hsq : ‖n‖ ^ 2 = (1 : ℝ) := by
    rw [hnorm]
    norm_num
  rw [EuclideanSpace.real_norm_sq_eq] at hsq
  simpa [xCoord, heightAboveXAxis, Fin.sum_univ_two] using hsq

/-- The negative of a side normal is again a side normal of the same square. -/
theorem isSideNormalOf_neg
    (S : UnitSquare) (n : Point)
    (hn : IsSideNormalOf S n) :
    IsSideNormalOf S (-n) := by
  rcases hn with ⟨e, f, he, hf, hef, hcarrier, hwhich⟩
  refine ⟨e, f, he, hf, hef, hcarrier, ?_⟩
  rcases hwhich with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl rfl)
  · simp
  · exact Or.inr (Or.inr (Or.inr rfl))
  · simp

/-- In the plane, the only unit vectors perpendicular to `(-a,c)` are
`(c,a)` and its negative, provided `(-a,c)` is itself unit. -/
theorem unit_orthogonal_to_northwest_eq_or_eq_neg
    (m : Point) (a c : ℝ)
    (hm_norm : ‖m‖ = (1 : ℝ))
    (hm_orth : inner ℝ m (point (-a) c) = 0)
    (hunit : a ^ 2 + c ^ 2 = 1) :
    m = point c a ∨ m = -point c a := by
  let mx : ℝ := xCoord m
  let my : ℝ := heightAboveXAxis m
  let lam : ℝ := mx * c + my * a
  have hm_sq : mx ^ 2 + my ^ 2 = 1 := by
    have hsq : ‖m‖ ^ 2 = (1 : ℝ) := by
      rw [hm_norm]
      norm_num
    rw [EuclideanSpace.real_norm_sq_eq] at hsq
    simpa [mx, my, xCoord, heightAboveXAxis, Fin.sum_univ_two] using hsq
  have horth_coords : -a * mx + c * my = 0 := by
    simpa [mx, my, xCoord, heightAboveXAxis, real_inner_eq_re_inner,
      PiLp.inner_apply, point, Fin.sum_univ_two] using hm_orth
  have hlam_sq : lam ^ 2 = 1 := by
    have hidentity :
        lam ^ 2 + (-a * mx + c * my) ^ 2 =
          (mx ^ 2 + my ^ 2) * (a ^ 2 + c ^ 2) := by
      dsimp [lam]
      ring
    nlinarith
  have hmx : mx = lam * c := by
    dsimp [lam]
    nlinarith
  have hmy : my = lam * a := by
    dsimp [lam]
    nlinarith
  rcases sq_eq_one_iff.mp hlam_sq with hlam | hlam
  · left
    ext i
    fin_cases i
    · simpa [mx, xCoord, point, hlam] using hmx
    · simpa [my, heightAboveXAxis, point, hlam] using hmy
  · right
    ext i
    fin_cases i
    · simpa [mx, xCoord, point, hlam] using hmx
    · simpa [my, heightAboveXAxis, point, hlam] using hmy

/-- A side normal can be used as one of the two coordinate normals in the
carrier description of its square; the other coordinate normal is returned
explicitly. -/
theorem side_normal_carrier_with_normal
    (S : UnitSquare) (n : Point)
    (hn : IsSideNormalOf S n) :
    ∃ m : Point,
      ‖m‖ = (1 : ℝ) ∧ inner ℝ m n = 0 ∧
        S.carrier =
          {P : Point | |inner ℝ (P - S.center) m| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S.center) n| ≤ (1 / 2 : ℝ)} := by
  rcases hn with ⟨e, f, he, hf, hef, hcarrier, hwhich⟩
  rcases hwhich with rfl | rfl | rfl | rfl
  · refine ⟨f, hf, ?_, ?_⟩
    · calc
        inner ℝ f n = inner ℝ n f := real_inner_comm n f
        _ = 0 := hef
    · rw [hcarrier]
      ext P
      constructor
      · intro h
        exact ⟨h.2, h.1⟩
      · intro h
        exact ⟨h.2, h.1⟩
  · refine ⟨f, hf, ?_, ?_⟩
    · have hfe : inner ℝ f e = 0 := by
        calc
          inner ℝ f e = inner ℝ e f := real_inner_comm e f
          _ = 0 := hef
      rw [inner_neg_right]
      simp [hfe]
    · rw [hcarrier]
      ext P
      constructor
      · intro h
        constructor
        · exact h.2
        · simpa using h.1
      · intro h
        constructor
        · simpa using h.2
        · exact h.1
  · refine ⟨e, he, hef, ?_⟩
    exact hcarrier
  · refine ⟨e, he, ?_, ?_⟩
    · rw [inner_neg_right]
      simp [hef]
    · rw [hcarrier]
      ext P
      constructor
      · intro h
        constructor
        · exact h.1
        · simpa using h.2
      · intro h
        constructor
        · exact h.1
        · simpa using h.2

/-- Concrete carrier representation when a side normal has northwest
coordinates `(-a,c)`.  The perpendicular side normal can be chosen as
`(c,a)` because changing its sign does not change the absolute-value carrier
inequality. -/
theorem side_normal_northwest_carrier_rep
    (S : UnitSquare) (n : Point) (a c : ℝ)
    (hn : IsSideNormalOf S n)
    (hn_eq : n = point (-a) c)
    (hunit : a ^ 2 + c ^ 2 = 1) :
    S.carrier =
      {P : Point | |inner ℝ (P - S.center) (point c a)| ≤ (1 / 2 : ℝ) ∧
        |inner ℝ (P - S.center) (point (-a) c)| ≤ (1 / 2 : ℝ)} := by
  subst n
  rcases side_normal_carrier_with_normal S (point (-a) c) hn with
    ⟨m, hm_norm, hm_orth, hcarrier⟩
  have hm := unit_orthogonal_to_northwest_eq_or_eq_neg m a c hm_norm hm_orth hunit
  rcases hm with hm | hm
  · simpa [hm] using hcarrier
  · rw [hcarrier]
    ext P
    simp [hm]

set_option linter.flexible false in
/-- Concrete carrier representation when a side normal has southeast
coordinates `(c,-a)`.  The perpendicular side normal can be chosen as
`(a,c)` because changing its sign does not change the absolute-value carrier
inequality. -/
theorem side_normal_southeast_carrier_rep
    (S : UnitSquare) (n : Point) (a c : ℝ)
    (hn : IsSideNormalOf S n)
    (hn_eq : n = point c (-a))
    (hunit : a ^ 2 + c ^ 2 = 1) :
    S.carrier =
      {P : Point | |inner ℝ (P - S.center) (point c (-a))| ≤ (1 / 2 : ℝ) ∧
        |inner ℝ (P - S.center) (point a c)| ≤ (1 / 2 : ℝ)} := by
  subst n
  rcases side_normal_carrier_with_normal S (point c (-a)) hn with
    ⟨m, hm_norm, hm_orth, hcarrier⟩
  have hm : m = point a c ∨ m = -point a c := by
    let mx : ℝ := xCoord m
    let my : ℝ := heightAboveXAxis m
    let lam : ℝ := mx * a + my * c
    have hm_sq : mx ^ 2 + my ^ 2 = 1 := by
      have hsq : ‖m‖ ^ 2 = (1 : ℝ) := by
        rw [hm_norm]
        norm_num
      rw [EuclideanSpace.real_norm_sq_eq] at hsq
      simpa [mx, my, xCoord, heightAboveXAxis, Fin.sum_univ_two] using hsq
    have horth_coords : c * mx - a * my = 0 := by
      simpa [mx, my, xCoord, heightAboveXAxis, real_inner_eq_re_inner,
        PiLp.inner_apply, point, Fin.sum_univ_two] using hm_orth
    have hlam_sq : lam ^ 2 = 1 := by
      have hidentity :
          lam ^ 2 + (c * mx - a * my) ^ 2 =
            (mx ^ 2 + my ^ 2) * (a ^ 2 + c ^ 2) := by
        dsimp [lam]
        ring
      nlinarith
    have hmx : mx = lam * a := by
      dsimp [lam]
      nlinarith
    have hmy : my = lam * c := by
      dsimp [lam]
      nlinarith
    rcases sq_eq_one_iff.mp hlam_sq with hlam | hlam
    · left
      ext i
      fin_cases i
      · simpa [mx, xCoord, point, hlam] using hmx
      · simpa [my, heightAboveXAxis, point, hlam] using hmy
    · right
      ext i
      fin_cases i
      · simpa [mx, xCoord, point, hlam] using hmx
      · simpa [my, heightAboveXAxis, point, hlam] using hmy
  rcases hm with hm | hm
  · rw [hcarrier]
    ext P
    simp [hm]
    constructor
    · intro h
      exact ⟨h.2, h.1⟩
    · intro h
      exact ⟨h.2, h.1⟩
  · rw [hcarrier]
    ext P
    simp [hm]
    constructor
    · intro h
      exact ⟨h.2, h.1⟩
    · intro h
      exact ⟨h.2, h.1⟩

/-- Interior of the rounded-square exclusion zone generated by the fixed
axis-aligned square. -/
def AxisAlignedExclusionInterior (P : Point) : Prop :=
  ∃ Q : Point, Q ∈ interior axisAlignedUnitSquareAtOrigin ∧ dist P Q < (1 / 2 : ℝ)

/-- The right side-strip region next to the northeast corner in the normalized
coordinates of `exposition.tex`. -/
def RightSideStrip (P : Point) : Prop :=
  1 ≤ xCoord P ∧ 0 ≤ heightAboveXAxis P ∧ heightAboveXAxis P ≤ (1 / 2 : ℝ)

/-- The top side-strip region next to the northeast corner in the normalized
coordinates of `exposition.tex`. -/
def TopSideStrip (P : Point) : Prop :=
  0 ≤ xCoord P ∧ xCoord P ≤ (1 / 2 : ℝ) ∧ 1 ≤ heightAboveXAxis P

/-- The full right-side ray feature next to the northeast corner.  Unlike
`RightSideStrip`, this includes the lower half of the side feature. -/
def RightSideFeature (P : Point) : Prop :=
  1 ≤ xCoord P ∧ |heightAboveXAxis P| ≤ (1 / 2 : ℝ)

/-- The lower, non-coordinate-local half of the right-side ray feature. -/
def RightSideLowerHalf (P : Point) : Prop :=
  1 ≤ xCoord P ∧ -(1 / 2 : ℝ) ≤ heightAboveXAxis P ∧
    heightAboveXAxis P ≤ 0

/-- The full top-side ray feature next to the northeast corner.  Unlike
`TopSideStrip`, this includes the left half of the side feature. -/
def TopSideFeature (P : Point) : Prop :=
  |xCoord P| ≤ (1 / 2 : ℝ) ∧ 1 ≤ heightAboveXAxis P

/-- The left, non-coordinate-local half of the top-side ray feature. -/
def TopSideLeftHalf (P : Point) : Prop :=
  -(1 / 2 : ℝ) ≤ xCoord P ∧ xCoord P ≤ 0 ∧
    1 ≤ heightAboveXAxis P

/-- A coordinate-local right side-strip point is also on the full right-side
ray feature. -/
theorem rightSideStrip_rightSideFeature
    (P : Point) (hP : RightSideStrip P) :
    RightSideFeature P := by
  rcases hP with ⟨hx, hy0, hyhalf⟩
  exact ⟨hx, abs_le.mpr ⟨by linarith, hyhalf⟩⟩

/-- A coordinate-local top side-strip point is also on the full top-side ray
feature. -/
theorem topSideStrip_topSideFeature
    (P : Point) (hP : TopSideStrip P) :
    TopSideFeature P := by
  rcases hP with ⟨hx0, hxhalf, hy⟩
  exact ⟨abs_le.mpr ⟨by linarith, hxhalf⟩, hy⟩

/-- A full right-side ray-feature point is either in the coordinate-local
right side-strip or in the lower wrong half. -/
theorem rightSideFeature_cases
    (P : Point) (hP : RightSideFeature P) :
    RightSideStrip P ∨ RightSideLowerHalf P := by
  rcases hP with ⟨hx, hyabs⟩
  rcases abs_le.mp hyabs with ⟨hy_low, hy_high⟩
  by_cases hy_nonneg : 0 ≤ heightAboveXAxis P
  · exact Or.inl ⟨hx, hy_nonneg, hy_high⟩
  · exact Or.inr ⟨hx, hy_low, le_of_not_ge hy_nonneg⟩

/-- A full top-side ray-feature point is either in the coordinate-local top
side-strip or in the left wrong half. -/
theorem topSideFeature_cases
    (P : Point) (hP : TopSideFeature P) :
    TopSideStrip P ∨ TopSideLeftHalf P := by
  rcases hP with ⟨hxabs, hy⟩
  rcases abs_le.mp hxabs with ⟨hx_low, hx_high⟩
  by_cases hx_nonneg : 0 ≤ xCoord P
  · exact Or.inl ⟨hx_nonneg, hx_high, hy⟩
  · exact Or.inr ⟨hx_low, le_of_not_ge hx_nonneg, hy⟩

/-- The northeast corner region of the rounded-square exclusion zone. -/
def NECornerRegion (P : Point) : Prop :=
  (1 / 2 : ℝ) ≤ xCoord P ∧ (1 / 2 : ℝ) ≤ heightAboveXAxis P ∧
    (1 / 2 : ℝ) ^ 2 ≤
      (xCoord P - (1 / 2 : ℝ)) ^ 2 + (heightAboveXAxis P - (1 / 2 : ℝ)) ^ 2

/-- The local side--corner--side block around the northeast corner, with
positive orientation.  This is the formal target of the relaxed
classification in the exposition. -/
def LocalNEBlock (B C : Point) : Prop :=
  0 < signedDoubleArea origin B C ∧
    ((RightSideStrip B ∧ TopSideStrip C) ∨
      (RightSideStrip B ∧ NECornerRegion C) ∨
      (NECornerRegion B ∧ TopSideStrip C) ∨
      (RightSideStrip C ∧ TopSideStrip B) ∨
      (RightSideStrip C ∧ NECornerRegion B) ∨
      (NECornerRegion C ∧ TopSideStrip B))

/-- The ray-feature side--corner--side block around the northeast corner, with
positive orientation.  This is what the relaxed center-only classification
actually gives; the actual-square wrong-half argument is needed to sharpen the
side features to `RightSideStrip` and `TopSideStrip`. -/
def RayLocalNEBlock (B C : Point) : Prop :=
  0 < signedDoubleArea origin B C ∧
    ((RightSideFeature B ∧ TopSideFeature C) ∨
      (RightSideFeature B ∧ NECornerRegion C) ∨
      (NECornerRegion B ∧ TopSideFeature C) ∨
      (RightSideFeature C ∧ TopSideFeature B) ∨
      (RightSideFeature C ∧ NECornerRegion B) ∨
      (NECornerRegion C ∧ TopSideFeature B))

/-- Coordinate-local northeast blocks are ray-feature northeast blocks. -/
theorem localNEBlock_rayLocalNEBlock
    (B C : Point) (hlocal : LocalNEBlock B C) :
    RayLocalNEBlock B C := by
  rcases hlocal with ⟨hpos, hcases⟩
  refine ⟨hpos, ?_⟩
  rcases hcases with hRT | hRC | hNT | hTR | hCR | hTN
  · exact Or.inl
      ⟨rightSideStrip_rightSideFeature B hRT.1,
        topSideStrip_topSideFeature C hRT.2⟩
  · exact Or.inr (Or.inl
      ⟨rightSideStrip_rightSideFeature B hRC.1, hRC.2⟩)
  · exact Or.inr (Or.inr (Or.inl
      ⟨hNT.1, topSideStrip_topSideFeature C hNT.2⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨rightSideStrip_rightSideFeature C hTR.1,
        topSideStrip_topSideFeature B hTR.2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨rightSideStrip_rightSideFeature C hCR.1, hCR.2⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hTN.1, topSideStrip_topSideFeature B hTN.2⟩))))

end CenterAreaLemma
