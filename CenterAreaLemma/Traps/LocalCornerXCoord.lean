import CenterAreaLemma.Traps.LocalSetup
import CenterAreaLemma.Coordinates

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

/-- Scalar core of the wrong-half `X ≥ 0` reduction.

Here `β,η` are the right-lower side coordinates, `γ,ζ` are the northeast
corner coordinates, `X = β - γ`, `Y = ζ - η`, and `m = -η`.  If `X < 0`,
non-obtuseness at the `B` vertex gives `β*(-X) ≤ m*Y`; together with
`X^2+Y^2 ≥ 1` this forces the determinant `β*Y + m*(-X)` above `1`,
contradicting the strict area bound. -/
theorem wrongHalf_xCoord_nonnegative_of_scalar
    (β m X Y : ℝ)
    (hβ_nonneg : 0 ≤ β)
    (hβ_ge_one : 1 ≤ β)
    (hm_nonneg : 0 ≤ m)
    (hX_neg : X < 0)
    (hY_pos : 0 < Y)
    (hdist : 1 ≤ (-X) ^ 2 + Y ^ 2)
    (hangle : β * (-X) ≤ m * Y)
    (hdet_lt : β * Y + m * (-X) < 1) :
    False := by
  let x : ℝ := -X
  have hx_pos : 0 < x := by dsimp [x]; linarith
  have hx_nonneg : 0 ≤ x := le_of_lt hx_pos
  have hdist_x : 1 ≤ x ^ 2 + Y ^ 2 := by simpa [x] using hdist
  have hangle_x : β * x ≤ m * Y := by simpa [x] using hangle
  by_cases hY_ge_one : 1 ≤ Y
  · have hβY_ge_one : 1 ≤ β * Y := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hβ_ge_one)
        (sub_nonneg.mpr hY_ge_one)]
    have hmx_nonneg : 0 ≤ m * x := mul_nonneg hm_nonneg hx_nonneg
    nlinarith
  · have hY_lt_one : Y < 1 := lt_of_not_ge hY_ge_one
    have hY_ne : Y ≠ 0 := ne_of_gt hY_pos
    have hm_ge : β * x / Y ≤ m := by
      rw [div_le_iff₀ hY_pos]
      simpa [mul_comm] using hangle_x
    have hunit_div : 1 / Y ≤ x ^ 2 / Y + Y := by
      have hunit_div' : 1 / Y ≤ (x ^ 2 + Y ^ 2) / Y :=
        div_le_div_of_nonneg_right hdist_x (le_of_lt hY_pos)
      refine le_trans hunit_div' ?_
      field_simp [hY_ne]
      exact le_rfl
    have hβ_unit_div :
        β / Y ≤ β * (x ^ 2 / Y + Y) := by
      simpa [mul_div_assoc] using
        mul_le_mul_of_nonneg_left hunit_div hβ_nonneg
    have hβx_over_le_mx : β * (x ^ 2 / Y) ≤ m * x := by
      have hmul := mul_le_mul_of_nonneg_right hm_ge hx_nonneg
      calc
        β * (x ^ 2 / Y) = (β * x / Y) * x := by
          field_simp [hY_ne]
        _ ≤ m * x := hmul
    have hdet_ge_beta_over_Y : β / Y ≤ β * Y + m * x := by
      calc
        β / Y ≤ β * (x ^ 2 / Y + Y) := hβ_unit_div
        _ = β * (x ^ 2 / Y) + β * Y := by ring
        _ ≤ m * x + β * Y := by linarith
        _ = β * Y + m * x := by ring
    have hβ_over_gt_one : 1 < β / Y := by
      rw [lt_div_iff₀ hY_pos]
      have hY_lt_beta : Y < β := lt_of_lt_of_le hY_lt_one hβ_ge_one
      simpa using hY_lt_beta
    have hdet_gt_one : 1 < β * Y + m * x :=
      lt_of_lt_of_le hβ_over_gt_one hdet_ge_beta_over_Y
    nlinarith

/-- First reduction in the wrong-half side/corner obligation: under the
strict counterexample hypotheses the horizontal displacement
`X = x_B - x_C` cannot be negative.

This is currently kept as an explicit obligation because the direct scalar
proof was dominating rebuild time while work continues on the later support
branches. -/
theorem rightLower_neCorner_xCoord_le_of_strict
    (B C : Point)
    (hdist : 1 ≤ dist B C)
    (hnonobtuse : NonObtuseTriangle origin B C)
    (hpos : 0 < signedDoubleArea origin B C)
    (harea : triangleArea origin B C < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf B)
    (hC : NECornerRegion C) :
    xCoord C ≤ xCoord B := by
  by_contra hnot
  let β : ℝ := xCoord B
  let η : ℝ := heightAboveXAxis B
  let γ : ℝ := xCoord C
  let ζ : ℝ := heightAboveXAxis C
  let X : ℝ := β - γ
  let Y : ℝ := ζ - η
  let m : ℝ := -η
  rcases hB with ⟨hβ1, _hη_low, hη0⟩
  rcases hC with ⟨_hγ_half, hζ_half, _hcorner⟩
  have hX_neg : X < 0 := by
    dsimp [X, β, γ]
    exact lt_of_not_ge (by
      intro hX_nonneg
      exact hnot (by linarith))
  have hβ_nonneg : 0 ≤ β := by dsimp [β]; linarith
  have hβ_ge_one : 1 ≤ β := by simpa [β] using hβ1
  have hm_nonneg : 0 ≤ m := by dsimp [m, η]; linarith
  have hY_pos : 0 < Y := by dsimp [Y, ζ, η]; linarith
  have hdist_scalar : 1 ≤ (-X) ^ 2 + Y ^ 2 := by
    have hcoords := center_distance_ge_one_sq_coords B C hdist
    dsimp [X, Y, β, η, γ, ζ] at hcoords ⊢
    nlinarith
  have hangle_scalar : β * (-X) ≤ m * Y := by
    have hBangle := hnonobtuse.2.1
    have hOB := dist_origin_sq B
    have hOC := dist_origin_sq C
    have hdist_coords := dist_sq_eq_coords B C
    have hOB_coord :
        dist origin B ^ 2 = β ^ 2 + η ^ 2 := by
      simpa [β, η] using hOB
    have hOC_coord :
        dist origin C ^ 2 = γ ^ 2 + ζ ^ 2 := by
      simpa [γ, ζ] using hOC
    have hdist_coord :
        dist B C ^ 2 = X ^ 2 + Y ^ 2 := by
      dsimp [X, Y, β, η, γ, ζ]
      rw [hdist_coords]
      ring
    dsimp [X, Y, m, β, η, γ, ζ]
    nlinarith [hBangle, hOB_coord, hOC_coord, hdist_coord]
  have hdet_lt_scalar : β * Y + m * (-X) < 1 := by
    have hdet_lt : signedDoubleArea origin B C < 1 :=
      signedDoubleArea_lt_one_of_pos_area_lt_half B C hpos harea
    have hdet_eq :
        signedDoubleArea origin B C = β * Y + m * (-X) := by
      dsimp [X, Y, m, β, η, γ, ζ, signedDoubleArea, origin, xCoord,
        heightAboveXAxis]
      ring
    linarith
  exact wrongHalf_xCoord_nonnegative_of_scalar β m X Y
    hβ_nonneg hβ_ge_one hm_nonneg hX_neg hY_pos hdist_scalar hangle_scalar
    hdet_lt_scalar

end CenterAreaLemma
