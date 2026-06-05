import CenterAreaLemma.Traps.LocalCornerBasics

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

/-- Endpoint inequality for the ordered wrong-half corner-square oblique
support branch.  The split is according to
`max 0 (1/2-X)`. -/
theorem wrongHalf_corner_ordered_oblique_endpoint
    (X Y a c : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hnarrow : X + Y / 2 < 1)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (hX_lt : X < (3 / 5 : ℝ))
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hsupport : 1 ≤ c * X + a * Y) :
    1 ≤ X / 2 + Y / 2 +
      Y * max 0 ((1 / 2 : ℝ) - X) +
      X / c * ((1 / 2 : ℝ) - a * max 0 ((1 / 2 : ℝ) - X)) := by
  have hc0 : 0 ≤ c := le_trans ha0 hac
  have hc_pos : 0 < c := by
    by_contra hnot
    have hc_eq : c = 0 := le_antisymm (le_of_not_gt hnot) hc0
    have ha_eq : a = 0 := le_antisymm (by simpa [hc_eq] using hac) ha0
    nlinarith
  by_cases hX_half : X ≤ (1 / 2 : ℝ)
  · have hmax : max 0 ((1 / 2 : ℝ) - X) = (1 / 2 : ℝ) - X := by
      exact max_eq_right (by linarith)
    rw [hmax]
    have hineq :
        0 ≤
          2 * c *
            (X / 2 + Y / 2 + Y * ((1 / 2 : ℝ) - X) +
              X / c * ((1 / 2 : ℝ) - a * ((1 / 2 : ℝ) - X)) - 1) := by
      field_simp [ne_of_gt hc_pos]
      have ha_pos : 0 < a := by
        by_contra hnot
        have ha_eq : a = 0 := le_antisymm (le_of_not_gt hnot) ha0
        have hc_le_one : c ≤ 1 := by
          nlinarith only [hunit, sq_nonneg (c - 1)]
        nlinarith [hsupport, ha_eq, hX_half, hc_le_one, hX_nonneg, hc0]
      have hY_support : (1 - c * X) / a ≤ Y := by
        rw [div_le_iff₀ ha_pos]
        nlinarith only [hsupport]
      have hcoef_nonneg : 0 ≤ 2 * c * (1 - X) := by
        nlinarith only [hc_pos, hX_half]
      have hY_scaled :
          2 * c * (1 - X) * ((1 - c * X) / a) ≤
            2 * c * (1 - X) * Y :=
        mul_le_mul_of_nonneg_left hY_support hcoef_nonneg
      have hreduced :
          0 ≤ c * X + 2 * c * (1 - X) * ((1 - c * X) / a) +
              X - a * X * (1 - 2 * X) - 2 * c := by
        have hmul :
            0 ≤ a * (c * X + 2 * c * (1 - X) * ((1 - c * X) / a) +
                X - a * X * (1 - 2 * X) - 2 * c) := by
          let u : ℝ := 2 * X
          let b0 : ℝ := 2 * c * (1 - a)
          let b1 : ℝ :=
            (5 * c - (11 / 2) * a * c + a / 2 - a ^ 2 / 2 - c ^ 2) / 3
          let b2 : ℝ :=
            (4 * c - 5 * a * c + a - a ^ 2 - 2 * c ^ 2 + (1 / 2 : ℝ)) / 3
          let b3 : ℝ :=
            (1 / 2 : ℝ) + c - (3 / 2) * a * c + a / 2 - a ^ 2 / 2 - c ^ 2
          have hu0 : 0 ≤ u := by dsimp [u]; nlinarith only [hX_nonneg]
          have hu1 : u ≤ 1 := by dsimp [u]; nlinarith only [hX_half]
          have hb0 : 0 ≤ b0 := by
            dsimp [b0]
            nlinarith only [hunit, ha0, hac, sq_nonneg (a - 1)]
          have hb1 : 0 ≤ b1 := by
            dsimp [b1]
            nlinarith only [hunit, ha0, hac, sq_nonneg (c - a),
              sq_nonneg (a - 1), sq_nonneg (c - 1)]
          have hb2 : 0 ≤ b2 := by
            dsimp [b2]
            by_cases ha_half : a ≤ (1 / 2 : ℝ)
            · have hc_ge_three_fourths : (3 / 4 : ℝ) ≤ c := by
                have ha_sq_le : a ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
                  nlinarith only [ha0, ha_half]
                have hc_sq_ge : (3 / 4 : ℝ) ^ 2 ≤ c ^ 2 := by
                  calc
                    (3 / 4 : ℝ) ^ 2 ≤ 1 - (1 / 2 : ℝ) ^ 2 := by norm_num
                    _ ≤ 1 - a ^ 2 := by linarith only [ha_sq_le]
                    _ = c ^ 2 := by linarith only [hunit]
                exact le_of_sq_le_sq hc_sq_ge (le_of_lt hc_pos)
              nlinarith only [hunit, ha0, ha_half, hc_ge_three_fourths,
                sq_nonneg (c - (3 / 4 : ℝ)), sq_nonneg (c - 1)]
            · have ha_ge_half : (1 / 2 : ℝ) ≤ a := le_of_not_ge ha_half
              nlinarith only [hunit, ha_ge_half, hac, sq_nonneg (c - a),
                sq_nonneg (a - 1), sq_nonneg (c - 1)]
          have hb3 : 0 ≤ b3 := by
            dsimp [b3]
            nlinarith only [hunit, ha0, hac, sq_nonneg (c - a),
              sq_nonneg (a - 1), sq_nonneg (c - 1)]
          have hclear :
              a * (c * X + 2 * c * (1 - X) * ((1 - c * X) / a) +
                  X - a * X * (1 - 2 * X) - 2 * c) =
                a * c * X + 2 * c * (1 - X) * (1 - c * X) +
                  a * X - a ^ 2 * X * (1 - 2 * X) - 2 * a * c := by
            field_simp [ne_of_gt ha_pos]
          have hbern :
              a * c * X + 2 * c * (1 - X) * (1 - c * X) +
                  a * X - a ^ 2 * X * (1 - 2 * X) - 2 * a * c =
                (1 - u) ^ 3 * b0 + 3 * u * (1 - u) ^ 2 * b1 +
                  3 * u ^ 2 * (1 - u) * b2 + u ^ 3 * b3 := by
            dsimp [u, b0, b1, b2, b3]
            ring_nf
            nlinarith only [hunit]
          rw [hclear, hbern]
          have hterm0 : 0 ≤ (1 - u) ^ 3 * b0 :=
            mul_nonneg (pow_nonneg (by linarith) 3) hb0
          have hterm1 : 0 ≤ 3 * u * (1 - u) ^ 2 * b1 := by
            exact mul_nonneg
              (mul_nonneg (mul_nonneg (by norm_num) hu0) (sq_nonneg _)) hb1
          have hterm2 : 0 ≤ 3 * u ^ 2 * (1 - u) * b2 := by
            exact mul_nonneg
              (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith)) hb2
          have hterm3 : 0 ≤ u ^ 3 * b3 :=
            mul_nonneg (pow_nonneg hu0 3) hb3
          linarith only [hterm0, hterm1, hterm2, hterm3]
        exact nonneg_of_mul_nonneg_right hmul ha_pos
      nlinarith only [hreduced, hY_scaled]
    have hc2_pos : 0 < 2 * c := by positivity
    have hmain_nonneg :
        0 ≤
          X / 2 + Y / 2 + Y * ((1 / 2 : ℝ) - X) +
            X / c * ((1 / 2 : ℝ) - a * ((1 / 2 : ℝ) - X)) - 1 :=
      nonneg_of_mul_nonneg_right hineq hc2_pos
    linarith
  · have hX_ge_half : (1 / 2 : ℝ) ≤ X := le_of_not_ge hX_half
    have hmax : max 0 ((1 / 2 : ℝ) - X) = 0 := by
      exact max_eq_left (by linarith)
    rw [hmax]
    have hineq :
        0 ≤ 2 * c * (X / 2 + Y / 2 + X / c * (1 / 2 : ℝ) - 1) := by
      field_simp [ne_of_gt hc_pos]
      have ha_pos : 0 < a := by
        by_contra hnot
        have ha_eq : a = 0 := le_antisymm (le_of_not_gt hnot) ha0
        have hc_le_one : c ≤ 1 := by
          nlinarith only [hunit, sq_nonneg (c - 1)]
        nlinarith [hsupport, ha_eq, hX_lt, hc_le_one, hX_nonneg, hc0]
      have hY_support : (1 - c * X) / a ≤ Y := by
        rw [div_le_iff₀ ha_pos]
        nlinarith only [hsupport]
      have hY_scaled : c * ((1 - c * X) / a) ≤ c * Y :=
        mul_le_mul_of_nonneg_left hY_support hc0
      have hreduced :
          0 ≤ c * X + c * ((1 - c * X) / a) + X - 2 * c := by
        have hmul :
            0 ≤ a * (c * X + c * ((1 - c * X) / a) + X - 2 * c) := by
          field_simp [ne_of_gt ha_pos]
          let u : ℝ := 10 * (X - (1 / 2 : ℝ))
          let b0 : ℝ :=
            c + (1 / 2 : ℝ) * (a * c + a - c ^ 2) - 2 * a * c
          let b1 : ℝ :=
            c + (3 / 5 : ℝ) * (a * c + a - c ^ 2) - 2 * a * c
          have hu0 : 0 ≤ u := by dsimp [u]; nlinarith only [hX_ge_half]
          have hu1 : u ≤ 1 := by dsimp [u]; nlinarith only [hX_lt]
          have hb0 : 0 ≤ b0 := by
            dsimp [b0]
            nlinarith only [hunit, ha0, hac, sq_nonneg (c - a),
              sq_nonneg (a - 1), sq_nonneg (c - 1)]
          have hb1 : 0 ≤ b1 := by
            dsimp [b1]
            nlinarith only [hunit, ha0, hac, sq_nonneg (c - a),
              sq_nonneg (a - 1), sq_nonneg (c - 1)]
          have hbern :
              c * (a * X + (1 - c * X)) + a * X - a * c * 2 =
                (1 - u) * b0 + u * b1 := by
            dsimp [u, b0, b1]
            ring
          rw [hbern]
          have hterm0 : 0 ≤ (1 - u) * b0 := mul_nonneg (by linarith only [hu1]) hb0
          have hterm1 : 0 ≤ u * b1 := mul_nonneg hu0 hb1
          linarith only [hterm0, hterm1]
        exact nonneg_of_mul_nonneg_right hmul ha_pos
      nlinarith only [hreduced, hY_scaled]
    have hc2_pos : 0 < 2 * c := by nlinarith [hc_pos]
    have hmain_nonneg :
        0 ≤ X / 2 + Y / 2 + X / c * (1 / 2 : ℝ) - 1 :=
      nonneg_of_mul_nonneg_right hineq hc2_pos
    linarith only [hmain_nonneg]

/-- Ordered wrong-half corner-square oblique support branch.

The wrong-half relation `γ + X ≥ 1` supplies the endpoint lower bound
`max 0 (1/2-X) ≤ γ-1/2`, while the oblique support inequality supplies the
remaining corner displacement. -/
theorem wrongHalf_corner_ordered_oblique_support_forces_area
    (γ ζ X Y a c : ℝ)
    (hgamma_half : (1 / 2 : ℝ) ≤ γ)
    (hgamma_rel : (1 : ℝ) ≤ γ + X)
    (hzeta_half : (1 / 2 : ℝ) ≤ ζ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hnarrow : X + Y / 2 < 1)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (hX_lt : X < (3 / 5 : ℝ))
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hoblique : (1 / 2 : ℝ) ≤ a * (γ - 1 / 2) + c * (ζ - 1 / 2))
    (hsupport : 1 ≤ c * X + a * Y) :
    1 ≤ ζ * X + γ * Y := by
  let ξ : ℝ := γ - (1 / 2 : ℝ)
  let ν : ℝ := ζ - (1 / 2 : ℝ)
  let L : ℝ := max 0 ((1 / 2 : ℝ) - X)
  have hc0 : 0 ≤ c := le_trans ha0 hac
  have hc_pos : 0 < c := by
    by_contra hnot
    have hc_eq : c = 0 := le_antisymm (le_of_not_gt hnot) hc0
    have ha_eq : a = 0 := le_antisymm (by simpa [hc_eq] using hac) ha0
    nlinarith
  have hL_le_ξ : L ≤ ξ := by
    dsimp [L, ξ]
    apply max_le
    · linarith
    · linarith
  have hd_nonneg : 0 ≤ ξ - L := by linarith
  have hX_le_Y : X ≤ Y := by nlinarith
  have haX_le_cY : a * X ≤ c * Y := by
    calc
      a * X ≤ c * X := mul_le_mul_of_nonneg_right hac hX_nonneg
      _ ≤ c * Y := mul_le_mul_of_nonneg_left hX_le_Y hc0
  have haX_div_le_Y : a * X / c ≤ Y := by
    rw [div_le_iff₀ hc_pos]
    simpa [mul_comm] using haX_le_cY
  have hendpoint :
      1 ≤ X / 2 + Y / 2 + Y * L +
        X / c * ((1 / 2 : ℝ) - a * L) :=
    wrongHalf_corner_ordered_oblique_endpoint X Y a c
      hX_nonneg hY_nonneg hnarrow hY_gt hX_lt ha0 hac hunit hsupport
  have hoblique_tail :
      (1 / 2 : ℝ) - a * L ≤ a * (ξ - L) + c * ν := by
    dsimp [ξ, ν] at hoblique ⊢
    linarith
  have hscale_nonneg : 0 ≤ X / c := div_nonneg hX_nonneg (le_of_lt hc_pos)
  have hscaled :
      X / c * ((1 / 2 : ℝ) - a * L) ≤
        X / c * (a * (ξ - L) + c * ν) :=
    mul_le_mul_of_nonneg_left hoblique_tail hscale_nonneg
  have hscaled_eq :
      X / c * (a * (ξ - L) + c * ν) =
        (a * X / c) * (ξ - L) + X * ν := by
    field_simp [ne_of_gt hc_pos]
  have htail_piece :
      X / c * ((1 / 2 : ℝ) - a * L) ≤
        Y * (ξ - L) + X * ν := by
    calc
      X / c * ((1 / 2 : ℝ) - a * L)
          ≤ X / c * (a * (ξ - L) + c * ν) := hscaled
      _ = (a * X / c) * (ξ - L) + X * ν := hscaled_eq
      _ ≤ Y * (ξ - L) + X * ν := by
        have hprod :=
          mul_le_mul_of_nonneg_right haX_div_le_Y hd_nonneg
        simpa [add_comm, add_left_comm, add_assoc] using
          add_le_add_right hprod (X * ν)
  have htail :
      Y * L + X / c * ((1 / 2 : ℝ) - a * L) ≤ X * ν + Y * ξ := by
    calc
      Y * L + X / c * ((1 / 2 : ℝ) - a * L)
          ≤ Y * L + (Y * (ξ - L) + X * ν) := by
            simpa [add_comm, add_left_comm, add_assoc] using
              add_le_add_left htail_piece (Y * L)
      _ = X * ν + Y * ξ := by ring
  have harea_decomp :
      ζ * X + γ * Y = X / 2 + Y / 2 + (X * ν + Y * ξ) := by
    dsimp [ξ, ν]
    ring
  calc
    (1 : ℝ) ≤ X / 2 + Y / 2 + Y * L +
        X / c * ((1 / 2 : ℝ) - a * L) := hendpoint
    _ ≤ ζ * X + γ * Y := by
      rw [harea_decomp]
      linarith

/-- Point-level wrong-half ordered corner-square oblique support
contradiction. -/
theorem rightLower_neCorner_corner_ordered_oblique_support_contradiction
    (B C : Point)
    (hdist : 1 ≤ dist B C)
    (hnonobtuse : NonObtuseTriangle origin B C)
    (hpos : 0 < signedDoubleArea origin B C)
    (harea : triangleArea origin B C < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf B)
    (hC : NECornerRegion C)
    (a c : ℝ)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hoblique :
      (1 / 2 : ℝ) ≤
        a * (xCoord C - (1 / 2 : ℝ)) +
          c * (heightAboveXAxis C - (1 / 2 : ℝ)))
    (hsupport :
      (1 : ℝ) ≤
        c * (xCoord B - xCoord C) +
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
    ⟨hβ, _hη_low, _hη0, hγ_half, hζ_half, _hcorner,
      hX_nonneg, hY_nonneg, _hunit_dist, _hDlt_beta, _hDlt_corner,
      hnarrow, hY_gt, hX_lt, _hendpoint⟩
  have hγ_rel : (1 : ℝ) ≤ γ + X := by
    dsimp [γ, X, β]
    simpa using hβ
  have hcorner_area :
      (1 : ℝ) ≤ ζ * X + γ * Y :=
    wrongHalf_corner_ordered_oblique_support_forces_area γ ζ X Y a c
      hγ_half hγ_rel hζ_half hX_nonneg hY_nonneg hnarrow hY_gt hX_lt
      ha0 hac hunit
      (by simpa [γ, ζ] using hoblique)
      (by simpa [β, η, γ, ζ, X, Y] using hsupport)
  exact rightLower_neCorner_corner_area_ge_contradiction B C hdist hnonobtuse
    hpos harea hB hC (by simpa [X, Y, β, η, γ, ζ] using hcorner_area)

/-- In the wrong-half side-square midpoint branch, the side coordinate
orthogonal to the midpoint-excluding side cannot itself exclude the midpoint.
This is the scalar `|q| < 1` step in the full-separation reduction. -/
theorem wrongHalf_ordered_side_q_abs_lt_one
    (β m X Y a c : ℝ)
    (hβ : 1 ≤ β)
    (_hm_nonneg : 0 ≤ m)
    (hm_half : m ≤ (1 / 2 : ℝ))
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hX_lt_one : X < 1)
    (hDlt : β * Y - m * X < 1)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1) :
    |c * X - a * Y| < 1 := by
  have hc0 : 0 ≤ c := le_trans ha0 hac
  have ha_le_one : a ≤ 1 := by
    nlinarith [hunit, ha0, sq_nonneg (a - 1)]
  have hc_le_one : c ≤ 1 := by
    nlinarith [hunit, hc0, sq_nonneg (c - 1)]
  have hc_half : (1 / 2 : ℝ) ≤ c := by
    nlinarith [hunit, ha0, hac]
  have hright : c * X - a * Y < 1 := by
    have hcX_le_X : c * X ≤ X := by
      calc
        c * X ≤ 1 * X := mul_le_mul_of_nonneg_right hc_le_one hX_nonneg
        _ = X := by ring
    have haY_nonneg : 0 ≤ a * Y := mul_nonneg ha0 hY_nonneg
    nlinarith
  have hleft : -1 < c * X - a * Y := by
    by_contra hnot
    have hle : c * X - a * Y ≤ -1 := le_of_not_gt hnot
    have hmid : 1 ≤ a * Y - c * X := by linarith
    have hmid_le_line : a * Y - c * X ≤ Y - X / 2 := by
      have haY_le_Y : a * Y ≤ Y := by
        calc
          a * Y ≤ 1 * Y := mul_le_mul_of_nonneg_right ha_le_one hY_nonneg
          _ = Y := by ring
      have hhalfX_le_cX : X / 2 ≤ c * X := by
        calc
          X / 2 = (1 / 2 : ℝ) * X := by ring
          _ ≤ c * X := mul_le_mul_of_nonneg_right hc_half hX_nonneg
      nlinarith
    have hline_le_D : Y - X / 2 ≤ β * Y - m * X := by
      have hY_le_βY : Y ≤ β * Y := by
        calc
          Y = 1 * Y := by ring
          _ ≤ β * Y := mul_le_mul_of_nonneg_right hβ hY_nonneg
      have hneg_half_le_neg_m : -(X / 2) ≤ -m * X := by
        have hmX_le_halfX : m * X ≤ (1 / 2 : ℝ) * X :=
          mul_le_mul_of_nonneg_right hm_half hX_nonneg
        nlinarith
      nlinarith
    linarith
  exact abs_lt.mpr ⟨hleft, hright⟩

/-- Point-level form of `wrongHalf_ordered_side_q_abs_lt_one` for the
wrong-half side/corner setup. -/
theorem rightLower_neCorner_ordered_side_q_abs_lt_one
    (B C : Point)
    (hdist : 1 ≤ dist B C)
    (hnonobtuse : NonObtuseTriangle origin B C)
    (hpos : 0 < signedDoubleArea origin B C)
    (harea : triangleArea origin B C < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf B)
    (hC : NECornerRegion C)
    (a c : ℝ)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1) :
    |c * (xCoord B - xCoord C) -
        a * (heightAboveXAxis C - heightAboveXAxis B)| < 1 := by
  let β : ℝ := xCoord B
  let η : ℝ := heightAboveXAxis B
  let γ : ℝ := xCoord C
  let ζ : ℝ := heightAboveXAxis C
  let X : ℝ := β - γ
  let Y : ℝ := ζ - η
  let m : ℝ := -η
  have hfacts :=
    rightLower_neCorner_center_facts B C hdist hnonobtuse hpos harea hB hC
  rcases hfacts with
    ⟨hβ, hη_low, hη0, _hγ_half, _hζ_half, _hcorner,
      hX_nonneg, hY_nonneg, _hunit_dist, hDlt, _hDlt_corner, _hnarrow,
      _hY_gt, hX_lt, _hendpoint⟩
  have hm_nonneg : 0 ≤ m := by dsimp [m, η]; linarith
  have hm_half : m ≤ (1 / 2 : ℝ) := by dsimp [m, η]; linarith
  have hX_lt_one : X < 1 := by linarith
  have hDlt_m : β * Y - m * X < 1 := by
    dsimp [m]
    nlinarith
  simpa [β, η, γ, ζ, X, Y] using
    wrongHalf_ordered_side_q_abs_lt_one β m X Y a c
      hβ hm_nonneg hm_half hX_nonneg hY_nonneg hX_lt_one hDlt_m
      ha0 hac hunit


end CenterAreaLemma
