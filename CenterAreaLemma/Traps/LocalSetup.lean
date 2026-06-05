import CenterAreaLemma.Geometry

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

/-- Coordinate expansion of the inner product of two explicit points. -/
theorem inner_point_point (x y u v : ℝ) :
    inner ℝ (point x y) (point u v) = x * u + y * v := by
  simp [real_inner_eq_re_inner, PiLp.inner_apply, point, Fin.sum_univ_two]
  ring

theorem signedDoubleArea_lt_one_of_pos_area_lt_half
    (B C : Point)
    (hpos : 0 < signedDoubleArea origin B C)
    (harea : triangleArea origin B C < (1 / 2 : ℝ)) :
    signedDoubleArea origin B C < 1 := by
  rw [triangleArea] at harea
  have habs : |signedDoubleArea origin B C| < 1 := by
    nlinarith
  rwa [abs_of_pos hpos] at habs

/-- Non-obtuseness at the origin, in coordinate dot-product form. -/
theorem dot_nonneg_of_nonobtuse_origin
    (B C : Point)
    (hnonobtuse : NonObtuseTriangle origin B C) :
    0 ≤ xCoord B * xCoord C + heightAboveXAxis B * heightAboveXAxis C := by
  let xb : ℝ := xCoord B
  let yb : ℝ := heightAboveXAxis B
  let xc : ℝ := xCoord C
  let yc : ℝ := heightAboveXAxis C
  let u : ℝ := xb ^ 2 + yb ^ 2
  let v : ℝ := xc ^ 2 + yc ^ 2
  let w : ℝ := xb * xc + yb * yc
  let d : ℝ := (xb - xc) ^ 2 + (yb - yc) ^ 2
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
  have hangleA : u + v ≥ d := by
    simpa [hO_B, hO_C, hd_def] using hnonobtuse.1
  have hw_nonneg : 0 ≤ w := by
    nlinarith
  simpa [w, xb, yb, xc, yc] using hw_nonneg

/-- A lower right-side feature and a genuine top strip already force signed
area at least one, contradicting strictness. -/
theorem rightLower_topStrip_area_contradiction
    (B C : Point)
    (hpos : 0 < signedDoubleArea origin B C)
    (harea : triangleArea origin B C < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf B)
    (hC : TopSideStrip C) :
    False := by
  let β : ℝ := xCoord B
  let η : ℝ := heightAboveXAxis B
  let γ : ℝ := xCoord C
  let ζ : ℝ := heightAboveXAxis C
  rcases hB with ⟨hβ1, _hηlow, hη0⟩
  rcases hC with ⟨hγ0, _hγhalf, hζ1⟩
  have hdet_lt := signedDoubleArea_lt_one_of_pos_area_lt_half B C hpos harea
  have hdet_eq :
      signedDoubleArea origin B C = β * ζ - η * γ := by
    dsimp [β, η, γ, ζ, signedDoubleArea, origin, xCoord, heightAboveXAxis]
    ring
  have hβζ_ge : 1 ≤ β * ζ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hβ1) (sub_nonneg.mpr hζ1)]
  have hnegηγ_ge : 0 ≤ -η * γ := mul_nonneg (neg_nonneg.mpr hη0) hγ0
  rw [hdet_eq] at hdet_lt
  nlinarith

/-- A genuine right strip and a left top-side feature already force signed
area at least one, contradicting strictness. -/
theorem rightStrip_topLeft_area_contradiction
    (B C : Point)
    (hpos : 0 < signedDoubleArea origin B C)
    (harea : triangleArea origin B C < (1 / 2 : ℝ))
    (hB : RightSideStrip B)
    (hC : TopSideLeftHalf C) :
    False := by
  let β : ℝ := xCoord B
  let η : ℝ := heightAboveXAxis B
  let γ : ℝ := xCoord C
  let ζ : ℝ := heightAboveXAxis C
  rcases hB with ⟨hβ1, hη0, _hηhalf⟩
  rcases hC with ⟨_hγlow, hγ0, hζ1⟩
  have hdet_lt := signedDoubleArea_lt_one_of_pos_area_lt_half B C hpos harea
  have hdet_eq :
      signedDoubleArea origin B C = β * ζ - η * γ := by
    dsimp [β, η, γ, ζ, signedDoubleArea, origin, xCoord, heightAboveXAxis]
    ring
  have hβζ_ge : 1 ≤ β * ζ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hβ1) (sub_nonneg.mpr hζ1)]
  have hnegηγ_ge : 0 ≤ -η * γ :=
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hη0) hγ0
  rw [hdet_eq] at hdet_lt
  nlinarith

/-- If both side features are on their wrong halves, non-obtuseness at the
origin forces both wrong-half coordinates to be zero, so the configuration is
actually coordinate-local. -/
theorem rightLower_topLeft_forces_local_side_strips
    (B C : Point)
    (hnonobtuse : NonObtuseTriangle origin B C)
    (hB : RightSideLowerHalf B)
    (hC : TopSideLeftHalf C) :
    RightSideStrip B ∧ TopSideStrip C := by
  rcases hB with ⟨hβ1, hηlow, hη0⟩
  rcases hC with ⟨hγlow, hγ0, hζ1⟩
  have hdot := dot_nonneg_of_nonobtuse_origin B C hnonobtuse
  have hβγ_nonpos : xCoord B * xCoord C ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_trans (by norm_num) hβ1) hγ0
  have hηζ_nonpos : heightAboveXAxis B * heightAboveXAxis C ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hη0 (le_trans (by norm_num) hζ1)
  have hβγ_zero : xCoord B * xCoord C = 0 := by nlinarith
  have hηζ_zero : heightAboveXAxis B * heightAboveXAxis C = 0 := by nlinarith
  have hγ_zero : xCoord C = 0 := by
    rcases mul_eq_zero.mp hβγ_zero with hβ_zero | hγ_zero
    · nlinarith
    · exact hγ_zero
  have hη_zero : heightAboveXAxis B = 0 := by
    rcases mul_eq_zero.mp hηζ_zero with hη_zero | hζ_zero
    · exact hη_zero
    · nlinarith
  constructor
  · exact ⟨hβ1, by rw [hη_zero], by linarith⟩
  · exact ⟨by rw [hγ_zero], by linarith, hζ1⟩


end CenterAreaLemma
