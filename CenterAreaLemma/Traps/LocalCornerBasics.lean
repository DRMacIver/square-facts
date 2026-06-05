import CenterAreaLemma.Traps.LocalCornerXCoord
import CenterAreaLemma.Coordinates
import CenterAreaLemma.Algebra.Mixed.Corner

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

/-- Coordinate package for the wrong-half side/corner obligation after the
first `X ≥ 0` reduction.  The strict counterexample hypotheses force the same
narrow displacement estimates used in the mixed straight/corner case. -/
theorem rightLower_neCorner_center_facts
    (B C : Point)
    (hdist : 1 ≤ dist B C)
    (hnonobtuse : NonObtuseTriangle origin B C)
    (hpos : 0 < signedDoubleArea origin B C)
    (harea : triangleArea origin B C < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf B)
    (hC : NECornerRegion C) :
    let β : ℝ := xCoord B
    let η : ℝ := heightAboveXAxis B
    let γ : ℝ := xCoord C
    let ζ : ℝ := heightAboveXAxis C
    let X : ℝ := β - γ
    let Y : ℝ := ζ - η
    1 ≤ β ∧ -(1 / 2 : ℝ) ≤ η ∧ η ≤ 0 ∧
      (1 / 2 : ℝ) ≤ γ ∧ (1 / 2 : ℝ) ≤ ζ ∧
      (1 / 2 : ℝ) ^ 2 ≤ (γ - (1 / 2 : ℝ)) ^ 2 + (ζ - (1 / 2 : ℝ)) ^ 2 ∧
      0 ≤ X ∧ 0 ≤ Y ∧ 1 ≤ X ^ 2 + Y ^ 2 ∧
      β * Y + η * X < 1 ∧ ζ * X + γ * Y < 1 ∧
      X + Y / 2 < 1 ∧ (4 / 5 : ℝ) < Y ∧ X < (3 / 5 : ℝ) ∧
      1 ≤ X / 2 + Y := by
  intro β η γ ζ X Y
  rcases hB with ⟨hβ1, hη_low, hη0⟩
  rcases hC with ⟨hγ_half, hζ_half, hcorner⟩
  have hX_nonneg : 0 ≤ X := by
    have hγ_le_β :=
      rightLower_neCorner_xCoord_le_of_strict B C hdist hnonobtuse hpos harea
        ⟨hβ1, hη_low, hη0⟩ ⟨hγ_half, hζ_half, hcorner⟩
    dsimp [X, β, γ]
    linarith
  have hY_nonneg : 0 ≤ Y := by
    dsimp [Y, ζ, η]
    linarith
  have hunit_dist : 1 ≤ X ^ 2 + Y ^ 2 := by
    have hcoords := center_distance_ge_one_sq_coords B C hdist
    dsimp [X, Y, β, η, γ, ζ]
    nlinarith
  have hdet_lt : signedDoubleArea origin B C < 1 :=
    signedDoubleArea_lt_one_of_pos_area_lt_half B C hpos harea
  have hDlt_beta : β * Y + η * X < 1 := by
    have hdet_expr := (signedDoubleArea_origin_mixed_params B C).1
    change signedDoubleArea origin B C = η * X + β * Y at hdet_expr
    have hsum : β * Y + η * X = η * X + β * Y := by ring
    rw [hsum, ← hdet_expr]
    exact hdet_lt
  have hDlt_corner : ζ * X + γ * Y < 1 := by
    have hdet_expr := (signedDoubleArea_origin_mixed_params B C).2
    change signedDoubleArea origin B C = ζ * X + γ * Y at hdet_expr
    rwa [← hdet_expr]
  have hcorner_nonobtuse : γ * X ≤ ζ * Y := by
    have hangleC := hnonobtuse.2.2
    have hBC_sq :
        dist B C ^ 2 = X ^ 2 + Y ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq]
      simp [X, Y, β, η, γ, ζ, xCoord, heightAboveXAxis, Fin.sum_univ_two,
        Real.dist_eq, sq_abs]
      ring
    have hOB_sq :
        dist origin B ^ 2 = β ^ 2 + η ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq]
      simp [origin, β, η, xCoord, heightAboveXAxis, Fin.sum_univ_two,
        Real.dist_eq, sq_abs]
    have hOC_sq :
        dist origin C ^ 2 = γ ^ 2 + ζ ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq]
      simp [origin, γ, ζ, xCoord, heightAboveXAxis, Fin.sum_univ_two,
        Real.dist_eq, sq_abs]
    have hineq :
        γ ^ 2 + ζ ^ 2 + (X ^ 2 + Y ^ 2) ≥ β ^ 2 + η ^ 2 := by
      simpa [hOB_sq, hOC_sq, hBC_sq] using hangleC
    have hβ_eq : β = γ + X := by dsimp [X, β, γ]; ring
    have hη_eq : η = ζ - Y := by dsimp [Y, η, ζ]; ring
    nlinarith
  have hsupport :
      X + Y / 2 ≤ ζ * X + γ * Y :=
    mixed_corner_support_bound X Y γ ζ hX_nonneg hY_nonneg
      hγ_half hζ_half hcorner hcorner_nonobtuse
  have hnarrow : X + Y / 2 < 1 := lt_of_le_of_lt hsupport hDlt_corner
  have hnarrow_bounds :=
    mixed_narrow_of_unit_distance_and_support_bound X Y
      hX_nonneg hY_nonneg hunit_dist hnarrow
  have hendpoint :
      1 ≤ X / 2 + Y :=
    mixed_corner_arc_right_endpoint_bound X Y hX_nonneg hY_nonneg hunit_dist
      hnarrow_bounds.2
  exact ⟨hβ1, hη_low, hη0, hγ_half, hζ_half, hcorner,
    hX_nonneg, hY_nonneg, hunit_dist, hDlt_beta, hDlt_corner, hnarrow,
    hnarrow_bounds.1, hnarrow_bounds.2, hendpoint⟩

/-- Point-level contradiction bridge for the wrong-half side/corner setup:
any proof of the corner-coordinate doubled area lower bound contradicts the
strict area hypothesis. -/
theorem rightLower_neCorner_corner_area_ge_contradiction
    (B C : Point)
    (hdist : 1 ≤ dist B C)
    (hnonobtuse : NonObtuseTriangle origin B C)
    (hpos : 0 < signedDoubleArea origin B C)
    (harea : triangleArea origin B C < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf B)
    (hC : NECornerRegion C)
    (hcorner_area :
      (1 : ℝ) ≤
        heightAboveXAxis C * (xCoord B - xCoord C) +
          xCoord C * (heightAboveXAxis C - heightAboveXAxis B)) :
    False := by
  let β : ℝ := xCoord B
  let η : ℝ := heightAboveXAxis B
  let γ : ℝ := xCoord C
  let ζ : ℝ := heightAboveXAxis C
  let X : ℝ := β - γ
  let Y : ℝ := ζ - η
  have hfacts :=
    rightLower_neCorner_center_facts B C hdist hnonobtuse hpos harea hB hC
  rcases hfacts with
    ⟨_hβ, _hη_low, _hη0, _hγ_half, _hζ_half, _hcorner,
      _hX_nonneg, _hY_nonneg, _hunit_dist, _hDlt_beta, hDlt_corner,
      _hnarrow, _hY_gt, _hX_lt, _hendpoint⟩
  have hcorner_area' : (1 : ℝ) ≤ ζ * X + γ * Y := by
    simpa [β, η, γ, ζ, X, Y] using hcorner_area
  linarith

/-- Wrong-half corner-square horizontal support branch.

Compared with the mixed side/corner scalar lemma, the wrong-half setup uses
the stronger relation `γ + X ≥ 1` coming from `β ≥ 1`, instead of requiring
`Y < 1`. -/
theorem wrongHalf_corner_horizontal_support_forces_area
    (γ ζ X Y a c h : ℝ)
    (hgamma_rel : (1 : ℝ) ≤ γ + X)
    (hzeta_h : h ≤ ζ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hnarrow : X + Y / 2 < 1)
    (hX_lt : X < (3 / 5 : ℝ))
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hh : h = (1 + a + c) / 2)
    (hsupport : 1 ≤ c * X + a * Y) :
    1 ≤ ζ * X + γ * Y := by
  have hc0 : 0 ≤ c := le_trans ha0 hac
  have hX_le_one : X ≤ 1 := by nlinarith
  have hγ_lower : 1 - X ≤ γ := by linarith
  have hζX : h * X ≤ ζ * X :=
    mul_le_mul_of_nonneg_right hzeta_h hX_nonneg
  have hγY : (1 - X) * Y ≤ γ * Y :=
    mul_le_mul_of_nonneg_right hγ_lower hY_nonneg
  have hcore : 1 ≤ h * X + (1 - X) * Y := by
    by_cases ha_pos : 0 < a
    · have hY_lower : (1 - c * X) / a ≤ Y := by
        rw [div_le_iff₀ ha_pos]
        nlinarith
      have hcoef_nonneg : 0 ≤ 1 - X := by linarith
      have hlower_scaled :
          (1 - X) * ((1 - c * X) / a) ≤ (1 - X) * Y :=
        mul_le_mul_of_nonneg_left hY_lower hcoef_nonneg
      have hreduced :
          1 ≤ h * X + (1 - X) * ((1 - c * X) / a) := by
        have hquad :
            0 ≤ a * (1 + a + c) * X + 2 * (1 - X) * (1 - c * X) - 2 * a := by
          let u : ℝ := (5 / 3 : ℝ) * X
          let b0 : ℝ := 2 - 2 * a
          let b1 : ℝ :=
            (7 / 5 : ℝ) - (17 / 10 : ℝ) * a + (3 / 10 : ℝ) * a ^ 2 +
              (3 / 10 : ℝ) * a * c - (3 / 5 : ℝ) * c
          let b2 : ℝ :=
            (4 / 5 : ℝ) - (12 / 25 : ℝ) * c - (7 / 5 : ℝ) * a +
              (3 / 5 : ℝ) * a ^ 2 + (3 / 5 : ℝ) * a * c
          have hu0 : 0 ≤ u := by dsimp [u]; nlinarith
          have hu1 : u ≤ 1 := by dsimp [u]; nlinarith
          have hb0 : 0 ≤ b0 := by
            dsimp [b0]
            nlinarith [hunit, ha0, sq_nonneg (a - 1)]
          have hb1 : 0 ≤ b1 := by
            dsimp [b1]
            nlinarith [hunit, ha0, hac, sq_nonneg (c - a),
              sq_nonneg (a - 1), sq_nonneg (c - 1)]
          have hb2 : 0 ≤ b2 := by
            dsimp [b2]
            nlinarith [hunit, ha0, hac, sq_nonneg (c - a),
              sq_nonneg (a - 1), sq_nonneg (c - 1)]
          have hbern :
              a * (1 + a + c) * X + 2 * (1 - X) * (1 - c * X) - 2 * a =
                (1 - u) ^ 2 * b0 + 2 * u * (1 - u) * b1 + u ^ 2 * b2 := by
            dsimp [u, b0, b1, b2]
            ring
          rw [hbern]
          have hterm0 : 0 ≤ (1 - u) ^ 2 * b0 :=
            mul_nonneg (sq_nonneg _) hb0
          have hterm1 : 0 ≤ 2 * u * (1 - u) * b1 := by
            exact mul_nonneg
              (mul_nonneg (mul_nonneg (by norm_num) hu0) (by linarith)) hb1
          have hterm2 : 0 ≤ u ^ 2 * b2 :=
            mul_nonneg (sq_nonneg _) hb2
          linarith
        rw [hh]
        field_simp [ne_of_gt ha_pos]
        nlinarith
      linarith
    · have ha_eq : a = 0 := le_antisymm (le_of_not_gt ha_pos) ha0
      have hc_eq : c = 1 := by
        have hc_sq : c ^ 2 = (1 : ℝ) ^ 2 := by nlinarith
        exact (sq_eq_sq₀ hc0 (by norm_num : (0 : ℝ) ≤ 1)).mp hc_sq
      subst a
      subst c
      nlinarith
  calc
    (1 : ℝ) ≤ h * X + (1 - X) * Y := hcore
    _ ≤ ζ * X + γ * Y := by nlinarith

/-- Point-level wrong-half corner-square horizontal support contradiction. -/
theorem rightLower_neCorner_corner_horizontal_support_contradiction
    (B C : Point)
    (hdist : 1 ≤ dist B C)
    (hnonobtuse : NonObtuseTriangle origin B C)
    (hpos : 0 < signedDoubleArea origin B C)
    (harea : triangleArea origin B C < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf B)
    (hC : NECornerRegion C)
    (a c h : ℝ)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hh : h = (1 + a + c) / 2)
    (htop : h ≤ heightAboveXAxis C)
    (hsupport :
      1 ≤ c * (xCoord B - xCoord C) +
        a * (heightAboveXAxis C - heightAboveXAxis B)) :
    False := by
  let β : ℝ := xCoord B
  let η : ℝ := heightAboveXAxis B
  let γ : ℝ := xCoord C
  let ζ : ℝ := heightAboveXAxis C
  let X : ℝ := β - γ
  let Y : ℝ := ζ - η
  have hfacts :=
    rightLower_neCorner_center_facts B C hdist hnonobtuse hpos harea hB hC
  rcases hfacts with
    ⟨hβ, _hη_low, _hη0, _hγ_half, _hζ_half, _hcorner,
      hX_nonneg, hY_nonneg, _hunit_dist, _hDlt_beta, _hDlt_corner,
      hnarrow, _hY_gt, hX_lt, _hendpoint⟩
  have hgamma_rel : (1 : ℝ) ≤ γ + X := by
    have hγX : γ + X = β := by dsimp [X, β, γ]; ring
    rwa [hγX]
  have hcorner_area :
      (1 : ℝ) ≤ ζ * X + γ * Y :=
    wrongHalf_corner_horizontal_support_forces_area γ ζ X Y a c h
      hgamma_rel (by simpa [ζ] using htop) hX_nonneg hY_nonneg hnarrow hX_lt
      ha0 hac hunit hh (by simpa [X, Y, β, η, γ, ζ] using hsupport)
  exact rightLower_neCorner_corner_area_ge_contradiction B C hdist hnonobtuse
    hpos harea hB hC (by simpa [X, Y, β, η, γ, ζ] using hcorner_area)

/-- Point-level wrong-half corner-square vertical coordinate support
contradiction. -/
theorem rightLower_neCorner_corner_vertical_coordinate_contradiction
    (B C : Point)
    (hdist : 1 ≤ dist B C)
    (hnonobtuse : NonObtuseTriangle origin B C)
    (hpos : 0 < signedDoubleArea origin B C)
    (harea : triangleArea origin B C < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf B)
    (hC : NECornerRegion C)
    (a c h : ℝ)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hh : h = (1 + a + c) / 2)
    (hright : h ≤ xCoord C) :
    False := by
  let β : ℝ := xCoord B
  let η : ℝ := heightAboveXAxis B
  let γ : ℝ := xCoord C
  let ζ : ℝ := heightAboveXAxis C
  let X : ℝ := β - γ
  let Y : ℝ := ζ - η
  have hfacts :=
    rightLower_neCorner_center_facts B C hdist hnonobtuse hpos harea hB hC
  rcases hfacts with
    ⟨_hβ, _hη_low, _hη0, _hγ_half, hζ_half, _hcorner,
      hX_nonneg, hY_nonneg, hunit_dist, _hDlt_beta, _hDlt_corner,
      hnarrow, _hY_gt, _hX_lt, _hendpoint⟩
  have hcorner_area :
      (1 : ℝ) ≤ ζ * X + γ * Y :=
    mixed_corner_vertical_coordinate_forces_area γ ζ X Y a c h
      (by simpa [γ] using hright) hζ_half hX_nonneg hY_nonneg hunit_dist
      hnarrow ha0 hc0 hunit hh
  exact rightLower_neCorner_corner_area_ge_contradiction B C hdist hnonobtuse
    hpos harea hB hC (by simpa [X, Y, β, η, γ, ζ] using hcorner_area)

/-- Point-level wrong-half corner-square `γ ≥ 1` contradiction. -/
theorem rightLower_neCorner_corner_gamma_ge_one_contradiction
    (B C : Point)
    (hdist : 1 ≤ dist B C)
    (hnonobtuse : NonObtuseTriangle origin B C)
    (hpos : 0 < signedDoubleArea origin B C)
    (harea : triangleArea origin B C < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf B)
    (hC : NECornerRegion C)
    (hgamma_one : (1 : ℝ) ≤ xCoord C) :
    False := by
  let β : ℝ := xCoord B
  let η : ℝ := heightAboveXAxis B
  let γ : ℝ := xCoord C
  let ζ : ℝ := heightAboveXAxis C
  let X : ℝ := β - γ
  let Y : ℝ := ζ - η
  have hfacts :=
    rightLower_neCorner_center_facts B C hdist hnonobtuse hpos harea hB hC
  rcases hfacts with
    ⟨_hβ, _hη_low, _hη0, _hγ_half, hζ_half, _hcorner,
      hX_nonneg, hY_nonneg, hunit_dist, _hDlt_beta, _hDlt_corner,
      hnarrow, _hY_gt, _hX_lt, _hendpoint⟩
  have hcorner_area :
      (1 : ℝ) ≤ ζ * X + γ * Y :=
    mixed_corner_gamma_ge_one_forces_area γ ζ X Y
      (by simpa [γ] using hgamma_one) hζ_half hX_nonneg hY_nonneg hunit_dist
      hnarrow
  exact rightLower_neCorner_corner_area_ge_contradiction B C hdist hnonobtuse
    hpos harea hB hC (by simpa [X, Y, β, η, γ, ζ] using hcorner_area)


end CenterAreaLemma
