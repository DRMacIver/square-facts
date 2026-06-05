import CenterAreaLemma.Geometry

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

/-- Coordinates of a point in the right side-strip, in the notation used by
the adjacent side-strip algebra. -/
theorem rightSideStrip_params
    (P : Point) (hP : RightSideStrip P) :
    let p : ℝ := xCoord P - (1 / 2 : ℝ)
    let r : ℝ := (1 / 2 : ℝ) - heightAboveXAxis P
    (1 / 2 : ℝ) ≤ p ∧ 0 ≤ r ∧ r ≤ (1 / 2 : ℝ) ∧
      xCoord P = (1 / 2 : ℝ) + p ∧ heightAboveXAxis P = (1 / 2 : ℝ) - r := by
  intro p r
  rcases hP with ⟨hx, hy0, hy1⟩
  constructor
  · dsimp [p]
    linarith
  constructor
  · dsimp [r]
    linarith
  constructor
  · dsimp [r]
    linarith
  constructor <;> dsimp [p, r] <;> ring

/-- Coordinates of a point in the top side-strip, in the notation used by the
adjacent side-strip algebra. -/
theorem topSideStrip_params
    (P : Point) (hP : TopSideStrip P) :
    let q : ℝ := heightAboveXAxis P - (1 / 2 : ℝ)
    let s : ℝ := (1 / 2 : ℝ) - xCoord P
    (1 / 2 : ℝ) ≤ q ∧ 0 ≤ s ∧ s ≤ (1 / 2 : ℝ) ∧
      heightAboveXAxis P = (1 / 2 : ℝ) + q ∧ xCoord P = (1 / 2 : ℝ) - s := by
  intro q s
  rcases hP with ⟨hx0, hx1, hy⟩
  constructor
  · dsimp [q]
    linarith
  constructor
  · dsimp [s]
    linarith
  constructor
  · dsimp [s]
    linarith
  constructor <;> dsimp [q, s] <;> ring

/-- Determinant identity for adjacent side-strip coordinates:
`B=(1/2+p,1/2-r)` and `C=(1/2-s,1/2+q)`. -/
theorem signedDoubleArea_origin_adjacent_params
    (B C : Point) :
    let p : ℝ := xCoord B - (1 / 2 : ℝ)
    let r : ℝ := (1 / 2 : ℝ) - heightAboveXAxis B
    let q : ℝ := heightAboveXAxis C - (1 / 2 : ℝ)
    let s : ℝ := (1 / 2 : ℝ) - xCoord C
    signedDoubleArea origin B C =
      (1 / 2 : ℝ) * (p + q + r + s) + p * q - r * s := by
  intro p r q s
  dsimp [p, r, q, s, signedDoubleArea, origin, xCoord, heightAboveXAxis]
  ring

/-- A strict area counterexample in the adjacent side-strip coordinates gives
exactly the algebraic strict determinant bound used by
`adjacent_straight_side_midpoint_inside_B_algebra`. -/
theorem adjacent_side_strip_Dlt
    (B C : Point)
    (hB : RightSideStrip B)
    (hC : TopSideStrip C)
    (harea : triangleArea origin B C < (1 / 2 : ℝ)) :
    let p : ℝ := xCoord B - (1 / 2 : ℝ)
    let r : ℝ := (1 / 2 : ℝ) - heightAboveXAxis B
    let q : ℝ := heightAboveXAxis C - (1 / 2 : ℝ)
    let s : ℝ := (1 / 2 : ℝ) - xCoord C
    (1 / 2 : ℝ) * (p + q + r + s) + p * q - r * s < 1 := by
  intro p r q s
  have hdet_expr := signedDoubleArea_origin_adjacent_params B C
  dsimp [p, r, q, s] at hdet_expr
  have hdet_nonneg : 0 ≤ signedDoubleArea origin B C := by
    rcases rightSideStrip_params B hB with ⟨hp, hr0, hr1, _hxB, _hyB⟩
    rcases topSideStrip_params C hC with ⟨hq, hs0, hs1, _hyC, _hxC⟩
    rw [hdet_expr]
    nlinarith
  have hdet_lt : signedDoubleArea origin B C < 1 := by
    rw [triangleArea] at harea
    have habs_lt : |signedDoubleArea origin B C| < 1 := by
      linarith
    rwa [abs_of_nonneg hdet_nonneg] at habs_lt
  rw [← hdet_expr]
  exact hdet_lt

/-- In a strict adjacent side-strip counterexample, both coordinate
displacements from the right-side center to the top-side center are strictly
less than one. -/
theorem adjacent_side_strip_delta_lt_one
    (B C : Point)
    (hB : RightSideStrip B)
    (hC : TopSideStrip C)
    (harea : triangleArea origin B C < (1 / 2 : ℝ)) :
    let p : ℝ := xCoord B - (1 / 2 : ℝ)
    let r : ℝ := (1 / 2 : ℝ) - heightAboveXAxis B
    let q : ℝ := heightAboveXAxis C - (1 / 2 : ℝ)
    let s : ℝ := (1 / 2 : ℝ) - xCoord C
    p + s < 1 ∧ q + r < 1 := by
  intro p r q s
  rcases rightSideStrip_params B hB with ⟨hp, hr0, hr1, _hxB, _hyB⟩
  rcases topSideStrip_params C hC with ⟨hq, hs0, hs1, _hyC, _hxC⟩
  have hp' : (1 / 2 : ℝ) ≤ p := by simpa [p] using hp
  have hr0' : 0 ≤ r := by simpa [r] using hr0
  have hr1' : r ≤ (1 / 2 : ℝ) := by simpa [r] using hr1
  have hq' : (1 / 2 : ℝ) ≤ q := by simpa [q] using hq
  have hs0' : 0 ≤ s := by simpa [s] using hs0
  have hs1' : s ≤ (1 / 2 : ℝ) := by simpa [s] using hs1
  have hDlt := adjacent_side_strip_Dlt B C hB hC harea
  dsimp [p, r, q, s] at hDlt
  constructor
  · have hD_ge_X :
        p + s ≤ (1 / 2 : ℝ) * (p + q + r + s) + p * q - r * s := by
      have hidentity :
          (1 / 2 : ℝ) * (p + q + r + s) + p * q - r * s =
            ((1 / 2 : ℝ) + q) * (p + s) + ((1 / 2 : ℝ) - s) * (q + r) := by
        ring
      rw [hidentity]
      nlinarith [hp', hq', hr0', hr1', hs0', hs1']
    exact lt_of_le_of_lt hD_ge_X hDlt
  · have hD_ge_Y :
        q + r ≤ (1 / 2 : ℝ) * (p + q + r + s) + p * q - r * s := by
      have hidentity :
          (1 / 2 : ℝ) * (p + q + r + s) + p * q - r * s =
            ((1 / 2 : ℝ) - r) * (p + s) + ((1 / 2 : ℝ) + p) * (q + r) := by
        ring
      rw [hidentity]
      nlinarith [hp', hq', hr0', hr1', hs0', hs1']
    exact lt_of_le_of_lt hD_ge_Y hDlt

/-- Squared center-distance in coordinates.  This is the form needed by the
local algebra after the general center-distance obstruction supplies
`1 ≤ dist B C`. -/
theorem center_distance_ge_one_sq_coords
    (B C : Point) (h : 1 ≤ dist B C) :
    1 ≤ (xCoord B - xCoord C) ^ 2 +
      (heightAboveXAxis B - heightAboveXAxis C) ^ 2 := by
  have hsq_ge : (1 : ℝ) ≤ dist B C ^ 2 := by
    nlinarith [dist_nonneg (x := B) (y := C)]
  rw [EuclideanSpace.dist_sq_eq] at hsq_ge
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs] at hsq_ge
  simpa [xCoord, heightAboveXAxis] using hsq_ge

/-- Coordinates of a point in the northeast rounded-corner region. -/
theorem neCornerRegion_params
    (P : Point) (hP : NECornerRegion P) :
    let γ : ℝ := xCoord P
    let ζ : ℝ := heightAboveXAxis P
    (1 / 2 : ℝ) ≤ γ ∧ (1 / 2 : ℝ) ≤ ζ ∧
      (1 / 2 : ℝ) ^ 2 ≤ (γ - (1 / 2 : ℝ)) ^ 2 + (ζ - (1 / 2 : ℝ)) ^ 2 := by
  intro γ ζ
  simpa [γ, ζ, NECornerRegion] using hP

/-- Determinant identities for mixed side/corner coordinates. -/
theorem signedDoubleArea_origin_mixed_params
    (B C : Point) :
    let β : ℝ := xCoord B
    let η : ℝ := heightAboveXAxis B
    let γ : ℝ := xCoord C
    let ζ : ℝ := heightAboveXAxis C
    let X : ℝ := β - γ
    let Y : ℝ := ζ - η
    signedDoubleArea origin B C = η * X + β * Y ∧
      signedDoubleArea origin B C = ζ * X + γ * Y := by
  intro β η γ ζ X Y
  constructor <;>
    dsimp [β, η, γ, ζ, X, Y, signedDoubleArea, origin, xCoord, heightAboveXAxis] <;>
      ring

/-- A strict area bound plus nonnegative signed determinant gives the mixed
algebraic determinant bound. -/
theorem mixed_Dlt_of_signed_nonneg
    (B C : Point)
    (hpos : 0 ≤ signedDoubleArea origin B C)
    (harea : triangleArea origin B C < (1 / 2 : ℝ)) :
    let β : ℝ := xCoord B
    let η : ℝ := heightAboveXAxis B
    let γ : ℝ := xCoord C
    let ζ : ℝ := heightAboveXAxis C
    let X : ℝ := β - γ
    let Y : ℝ := ζ - η
    η * X + β * Y < 1 := by
  intro β η γ ζ X Y
  have hdet_expr := (signedDoubleArea_origin_mixed_params B C).1
  change signedDoubleArea origin B C = η * X + β * Y at hdet_expr
  have hdet_lt : signedDoubleArea origin B C < 1 := by
    rw [triangleArea] at harea
    have habs_lt : |signedDoubleArea origin B C| < 1 := by
      linarith
    rwa [abs_of_nonneg hpos] at habs_lt
  rw [← hdet_expr]
  exact hdet_lt

/-- Coordinate facts forced in the positive mixed right-side/northeast-corner
configuration before the square orientations are used. -/
theorem mixed_positive_center_facts
    (B C : Point)
    (hnonobtuse : NonObtuseTriangle origin B C)
    (hB : RightSideStrip B)
    (hC : NECornerRegion C)
    (hpos : 0 < signedDoubleArea origin B C)
    (hdist : 1 ≤ dist B C)
    (harea : triangleArea origin B C < (1 / 2 : ℝ)) :
    let β : ℝ := xCoord B
    let η : ℝ := heightAboveXAxis B
    let γ : ℝ := xCoord C
    let ζ : ℝ := heightAboveXAxis C
    let X : ℝ := β - γ
    let Y : ℝ := ζ - η
    1 ≤ β ∧ 0 ≤ η ∧ η ≤ (1 / 2 : ℝ) ∧
      (1 / 2 : ℝ) ≤ γ ∧ (1 / 2 : ℝ) ≤ ζ ∧
      (1 / 2 : ℝ) ^ 2 ≤ (γ - (1 / 2 : ℝ)) ^ 2 + (ζ - (1 / 2 : ℝ)) ^ 2 ∧
      0 ≤ X ∧ 0 ≤ Y ∧ 1 ≤ X ^ 2 + Y ^ 2 ∧
      η * X + β * Y < 1 ∧ X + Y / 2 < 1 := by
  intro β η γ ζ X Y
  rcases hB with ⟨hβ1, hη0, hηhalf⟩
  rcases hC with ⟨hγhalf, hζhalf, hcorner⟩
  have hβpos : 0 < β := by linarith
  have hY_nonneg : 0 ≤ Y := by
    dsimp [Y, ζ, η]
    linarith
  have hangleB := hnonobtuse.2.1
  have hBC_sq :
      dist B C ^ 2 = (β - γ) ^ 2 + (η - ζ) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    simp [β, η, γ, ζ, xCoord, heightAboveXAxis, Fin.sum_univ_two,
      Real.dist_eq, sq_abs]
  have hangleB_coords : β * γ + η * ζ ≤ β ^ 2 + η ^ 2 := by
    have hineq :
        β ^ 2 + η ^ 2 + ((β - γ) ^ 2 + (η - ζ) ^ 2) ≥ γ ^ 2 + ζ ^ 2 := by
      simpa [β, η, γ, ζ, dist_origin_sq, hBC_sq] using hangleB
    nlinarith
  have hX_nonneg : 0 ≤ X := by
    dsimp [X]
    by_contra hnot
    have hXneg : β - γ < 0 := lt_of_not_ge hnot
    have hηζ_ge : η * ζ ≥ η ^ 2 := by nlinarith
    have hβγ_gt : β * γ > β ^ 2 := by nlinarith
    nlinarith
  have hunit_dist : 1 ≤ X ^ 2 + Y ^ 2 := by
    have hcoords := center_distance_ge_one_sq_coords B C hdist
    dsimp [X, Y, β, η, γ, ζ]
    nlinarith
  have hDlt : η * X + β * Y < 1 := by
    exact mixed_Dlt_of_signed_nonneg B C (le_of_lt hpos) harea
  have hDlt_corner : ζ * X + γ * Y < 1 := by
    have hdet_expr := (signedDoubleArea_origin_mixed_params B C).2
    change signedDoubleArea origin B C = ζ * X + γ * Y at hdet_expr
    have hdet_lt : signedDoubleArea origin B C < 1 := by
      rw [triangleArea] at harea
      have habs_lt : |signedDoubleArea origin B C| < 1 := by
        linarith
      rwa [abs_of_nonneg (le_of_lt hpos)] at habs_lt
    rwa [← hdet_expr]
  have hcorner_nonobtuse : γ * X ≤ ζ * Y := by
    have hangleC := hnonobtuse.2.2
    have hineq :
        γ ^ 2 + ζ ^ 2 + ((β - γ) ^ 2 + (η - ζ) ^ 2) ≥ β ^ 2 + η ^ 2 := by
      simpa [β, η, γ, ζ, dist_origin_sq, hBC_sq] using hangleC
    dsimp [X, Y]
    nlinarith
  have hsupport :
      X + Y / 2 ≤ ζ * X + γ * Y := by
    have hgamma_pos : 0 < γ := by linarith
    have hzeta_nonneg : 0 ≤ ζ := by linarith
    by_cases hzeta_one : 1 ≤ ζ
    · nlinarith only [mul_le_mul_of_nonneg_right hzeta_one hX_nonneg,
        mul_le_mul_of_nonneg_right hγhalf hY_nonneg]
    · have hzeta_lt_one : ζ < 1 := lt_of_not_ge hzeta_one
      have hX_bound : X ≤ (ζ / γ) * Y := by
        calc
          X = (γ * X) / γ := by field_simp [ne_of_gt hgamma_pos]
          _ ≤ (ζ * Y) / γ := by
            exact div_le_div_of_nonneg_right hcorner_nonobtuse (le_of_lt hgamma_pos)
          _ = (ζ / γ) * Y := by ring
      have hcorner_linear : 0 ≤ ζ * (ζ - 1) + γ * (γ - (1 / 2 : ℝ)) := by
        nlinarith only [hcorner, hγhalf, hzeta_nonneg]
      have hbracket :
          0 ≤ (ζ / γ) * (ζ - 1) + γ - (1 / 2 : ℝ) := by
        have hprod :
            0 ≤ γ * ((ζ / γ) * (ζ - 1) + γ - (1 / 2 : ℝ)) := by
          field_simp [ne_of_gt hgamma_pos]
          nlinarith only [hcorner_linear]
        have hprod' :
            0 ≤ ((ζ / γ) * (ζ - 1) + γ - (1 / 2 : ℝ)) * γ := by
          rw [mul_comm]
          exact hprod
        exact nonneg_of_mul_nonneg_left hprod' hgamma_pos
      have hflip : ((ζ / γ) * Y) * (ζ - 1) ≤ X * (ζ - 1) := by
        exact mul_le_mul_of_nonpos_right hX_bound (by linarith)
      have hnonneg :
          0 ≤ Y * ((ζ / γ) * (ζ - 1) + γ - (1 / 2 : ℝ)) := by
        exact mul_nonneg hY_nonneg hbracket
      nlinarith only [hflip, hnonneg]
  exact ⟨hβ1, hη0, hηhalf, hγhalf, hζhalf, hcorner, hX_nonneg, hY_nonneg,
    hunit_dist, hDlt, lt_of_le_of_lt hsupport hDlt_corner⟩

end CenterAreaLemma
