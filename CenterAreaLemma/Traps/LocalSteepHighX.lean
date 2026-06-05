import CenterAreaLemma.Algebra.WrongHalfSteepSupport
import CenterAreaLemma.Algebra.SteepHighXEndpoint
import CenterAreaLemma.Traps.LocalOrdered
import CenterAreaLemma.Traps.Adjacent
import CenterAreaLemma.Geometry

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

/-- In the steep high-`x` branch, the side-square axis orthogonal to the
supporting normal cannot be a separating axis. -/
theorem wrongHalf_steep_high_x_q_abs_lt_one
    (X Y a c : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hX_lt : X < (3 / 5 : ℝ))
    (hY_lt : Y < 1)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1) :
    |a * Y - c * X| < 1 := by
  have ha_le_one : a ≤ 1 := by
    nlinarith [hunit, sq_nonneg c, sq_nonneg (a - 1)]
  have hc_le_one : c ≤ 1 := by
    nlinarith [hunit, sq_nonneg a, sq_nonneg (c - 1)]
  have haY_nonneg : 0 ≤ a * Y := mul_nonneg ha0 hY_nonneg
  have hcX_nonneg : 0 ≤ c * X := mul_nonneg hc0 hX_nonneg
  have haY_le_Y : a * Y ≤ Y := by
    simpa using mul_le_mul_of_nonneg_right ha_le_one hY_nonneg
  have hcX_le_X : c * X ≤ X := by
    simpa using mul_le_mul_of_nonneg_right hc_le_one hX_nonneg
  have haY_lt_one : a * Y < 1 := lt_of_le_of_lt haY_le_Y hY_lt
  have hcX_lt_one : c * X < 1 := by linarith
  have hupper : a * Y - c * X < 1 := by linarith
  have hlower : -(1 : ℝ) < a * Y - c * X := by
    have hneg_upper : c * X - a * Y < 1 := by linarith
    linarith
  exact abs_lt.mpr ⟨hlower, hupper⟩

/-- Full separation in the steep high-`x` scalar branch implies the original
support inequality `1 <= aX + cY`. -/
theorem wrongHalf_steep_high_x_support_of_full_separation
    (X Y a c r s : ℝ)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit_ac : a ^ 2 + c ^ 2 = 1)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hfull :
      (1 / 2 : ℝ) + (|c * s - a * r| + (a * s + c * r)) / 2 ≤
        a * X + c * Y) :
    (1 : ℝ) ≤ a * X + c * Y := by
  let R : ℝ := a * s + c * r
  let S : ℝ := c * s - a * r
  have hR_nonneg : 0 ≤ R := by
    dsimp [R]
    exact add_nonneg (mul_nonneg ha0 hs0) (mul_nonneg hc0 hr0)
  have hsum_nonneg : 0 ≤ R + |S| := by positivity
  have hsq : R ^ 2 + S ^ 2 = 1 := by
    dsimp [R, S]
    nlinarith [hunit_ac, hunit_rs]
  have hsum_sq : (1 : ℝ) ≤ (R + |S|) ^ 2 := by
    nlinarith [hsq, abs_nonneg S, sq_abs S,
      mul_nonneg hR_nonneg (abs_nonneg S)]
  have hsum_ge : (1 : ℝ) ≤ R + |S| :=
    (sq_le_sq₀ (by norm_num) hsum_nonneg).1 (by simpa using hsum_sq)
  have hfull_one :
      (1 : ℝ) ≤
        (1 / 2 : ℝ) + (|c * s - a * r| + (a * s + c * r)) / 2 := by
    dsimp [R, S] at hsum_ge
    linarith
  exact le_trans hfull_one hfull

/-- In the steep high-`x` scalar branch, full separation and `Y < 1` force the
high-`x` lower endpoint `A = (a-c)/2` to lie at or below `X`. -/
theorem wrongHalf_steep_high_x_A_le_X_of_full_separation
    (X Y a c r s : ℝ)
    (hY_nonneg : 0 ≤ Y)
    (hY_lt : Y < 1)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit_ac : a ^ 2 + c ^ 2 = 1)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hfull :
      (1 / 2 : ℝ) + (|c * s - a * r| + (a * s + c * r)) / 2 ≤
        a * X + c * Y) :
    (a - c) / 2 ≤ X := by
  have ha_pos : 0 < a := lt_of_le_of_lt hc0 hca
  have hsupport :=
    wrongHalf_steep_high_x_support_of_full_separation X Y a c r s
      ha0 hc0 hr0 hs0 hunit_ac hunit_rs hfull
  have hcY_le_c : c * Y ≤ c := by
    have hY_le_one : Y ≤ 1 := le_of_lt hY_lt
    simpa using mul_le_mul_of_nonneg_left hY_le_one hc0
  have hone_sub_c_le_aX : 1 - c ≤ a * X := by
    nlinarith
  have hA_bound : a * ((a - c) / 2) ≤ 1 - c := by
    nlinarith [hunit_ac, mul_nonneg ha0 hc0]
  have hA_mul_le : a * ((a - c) / 2) ≤ a * X :=
    le_trans hA_bound hone_sub_c_le_aX
  nlinarith

/-- Geometric extraction needed by the steep high-`x` branch.

This is the steep analogue of the ordered vertical-contact clearance-data
extraction.  The center-only high-`x` branch is false, so this obligation keeps
the actual carriers and disjointness and should extract the northeast
corner-square clearance together with full separation `(WH4)` for the two
moving squares. -/
theorem actual_rightLower_neCorner_side_steep_high_x_clearance_data
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (hno_Csupport :
      ¬ ∃ n : Point,
        IsSideNormalOf S_C n ∧ 0 ≤ inner ℝ (S_B.center - S_C.center) n ∧
          (1 : ℝ) ≤ inner ℝ (S_B.center - S_C.center) n)
    (a c : ℝ)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hcarrier :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point c a)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-a) c)| ≤ (1 / 2 : ℝ)})
    (hsupport :
      (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-a) c))
    (hY_lt :
      heightAboveXAxis S_C.center - heightAboveXAxis S_B.center < (1 : ℝ)) :
    ∃ r s : ℝ,
      0 ≤ r ∧ 0 ≤ s ∧ r ^ 2 + s ^ 2 = 1 ∧
        (1 / 2 : ℝ) + (|c * s - a * r| + (a * s + c * r)) / 2 ≤
          a * (xCoord S_B.center - xCoord S_C.center) +
            c * (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) ∧
        (1 / 2 : ℝ) ≤
          r * (xCoord S_C.center - (1 / 2 : ℝ)) +
            s * (heightAboveXAxis S_C.center - (1 / 2 : ℝ)) := by
  let β : ℝ := xCoord S_B.center
  let η : ℝ := heightAboveXAxis S_B.center
  let γ : ℝ := xCoord S_C.center
  let ζ : ℝ := heightAboveXAxis S_C.center
  let X : ℝ := β - γ
  let Y : ℝ := ζ - η
  have hdist : 1 ≤ dist S_B.center S_C.center :=
    disjoint_unit_squares_center_distance_ge_one S_B S_C hdisj.2.2
  have hfacts :=
    rightLower_neCorner_center_facts S_B.center S_C.center hdist hnonobtuse
      hpos harea hB hC
  rcases hfacts with
    ⟨_hβ, _hη_low, _hη0, _hγ_half, _hζ_half, _hcorner,
      hX_nonneg, hY_nonneg, _hunit_dist, _hDlt_beta, _hDlt_corner,
      _hnarrow, _hY_gt, hX_lt, _hendpoint⟩
  rcases actual_rightLower_neCorner_side_ordered_vertical_contact_corner_frame_data
      S_A S_B S_C hA hdisj hC with
    ⟨r, s, hr0, hs0, hunit_rs, hcarrierC, hclear⟩
  have haxis₁ :=
    actual_rightLower_neCorner_side_ordered_vertical_contact_corner_axis₁
      S_B S_C hno_Csupport a c r s ha0 hc0 hunit hr0 hs0 hunit_rs hcarrier
      hcarrierC
  have haxis₂ :=
    actual_rightLower_neCorner_side_ordered_vertical_contact_corner_axis₂
      S_B S_C hno_Csupport a c r s ha0 hc0 hunit hr0 hs0 hunit_rs hcarrier
      hcarrierC
  have hY_lt' : Y < 1 := by
    simpa [Y, η, ζ] using hY_lt
  have hq_abs :
      |inner ℝ (S_C.center - S_B.center) (point c a)| < 1 := by
    have hcoord :
        inner ℝ (S_C.center - S_B.center) (point c a) = a * Y - c * X := by
      rw [inner_sub_left_eq_coords]
      simp [point, xCoord, heightAboveXAxis, X, Y, β, η, γ, ζ]
      ring
    rw [hcoord]
    exact wrongHalf_steep_high_x_q_abs_lt_one
      X Y a c hX_nonneg hY_nonneg hX_lt hY_lt' ha0 hc0 hunit
  have hfull_abs :=
    wrongHalf_full_separation_from_no_other_axes
      S_B S_C hdisj.2.2 a c r s ha0 hc0 hunit hr0 hs0 hunit_rs hcarrier
      hcarrierC haxis₁ haxis₂ hq_abs
  have hw_nonneg :
      0 ≤ inner ℝ (S_C.center - S_B.center) (point (-a) c) := by
    linarith
  have hw_coord :
      inner ℝ (S_C.center - S_B.center) (point (-a) c) =
        a * (xCoord S_B.center - xCoord S_C.center) +
          c * (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) := by
    rw [inner_sub_left_eq_coords]
    simp [point, xCoord, heightAboveXAxis]
    ring
  have hfull :
      (1 / 2 : ℝ) + (|c * s - a * r| + (a * s + c * r)) / 2 ≤
        a * (xCoord S_B.center - xCoord S_C.center) +
          c * (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) := by
    rwa [abs_of_nonneg hw_nonneg, hw_coord] at hfull_abs
  rcases hclear with hright | hrest
  · exact False.elim
      (actual_rightLower_neCorner_side_ordered_right_clearance_contradiction
        S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
        r s hr0 hs0 hunit_rs hright)
  · rcases hrest with htop | hcorner_clear
    · exact False.elim
        (actual_rightLower_neCorner_side_ordered_top_clearance_contradiction
          S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
          r s hr0 hs0 hunit_rs htop)
    · exact ⟨r, s, hr0, hs0, hunit_rs, hfull, hcorner_clear⟩

/-- Scalar high-`x` steep side-support obligation after extracting actual
full separation from the two moving squares.

The false center-only branch lacked `hfull` and `hcorner_clear`; those are the
actual-square data that must drive this inequality. -/
theorem wrongHalf_steep_high_x_area_lower
    (X Y ξ ν a c r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hendpoint : (1 : ℝ) ≤ X / 2 + Y)
    (hnarrow : X + Y / 2 < 1)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (hX_lt : X < (3 / 5 : ℝ))
    (hY_lt : Y < 1)
    (hξ_nonneg : 0 ≤ ξ)
    (hν_lower : max 0 (Y - 1) ≤ ν)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit_ac : a ^ 2 + c ^ 2 = 1)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hfull :
      (1 / 2 : ℝ) + (|c * s - a * r| + (a * s + c * r)) / 2 ≤
        a * X + c * Y)
    (hcorner_clear : (1 / 2 : ℝ) ≤ r * ξ + s * ν) :
    (1 : ℝ) ≤ ((1 / 2 : ℝ) + ν) * X + ((1 / 2 : ℝ) + ξ) * Y := by
  by_cases hlarge : s * Y ≤ r * X
  · exact wrongHalf_vertical_large_r_area X Y ξ ν r s
      hX_nonneg (by linarith) hY_nonneg hendpoint hr0 hs0 hunit_rs
      hlarge hν_lower hcorner_clear
  have hrX_le_sY : r * X ≤ s * Y := le_of_not_ge hlarge
  have hY_pos : 0 < Y := by linarith
  have hs_pos : 0 < s := by
    by_contra hnot
    have hs_eq : s = 0 := le_antisymm (le_of_not_gt hnot) hs0
    have hr_sq : r ^ 2 = 1 := by nlinarith
    have hr_eq_one : r = 1 := by
      have hsqr : r ^ 2 = (1 : ℝ) ^ 2 := by simpa using hr_sq
      exact (sq_eq_sq₀ hr0 (by norm_num)).mp hsqr
    have hX_nonpos : X ≤ 0 := by
      nlinarith
    have hX_eq_zero : X = 0 := le_antisymm hX_nonpos hX_nonneg
    nlinarith
  let A : ℝ := (a - c) / 2
  have hA_le_X : A ≤ X := by
    dsimp [A]
    exact wrongHalf_steep_high_x_A_le_X_of_full_separation
      X Y a c r s hY_nonneg hY_lt ha0 hc0 hca hunit_ac hr0 hs0 hunit_rs hfull
  have hξ_lower : max 0 (A - X) ≤ ξ := by
    apply max_le
    · exact hξ_nonneg
    · linarith
  have hendpoint_first :
      (1 : ℝ) ≤ (X + Y) / 2 + X / (2 * s) +
        (Y - r * X / s) * max 0 (A - X) := by
    have hfirst :=
      wrongHalf_steep_high_x_first_endpoint_of_full_separation
        X Y a c r s hX_nonneg hY_nonneg hunit_dist hendpoint hnarrow
        hY_gt hX_lt hY_lt ha0 hc0 hca hunit_ac hr0 hs_pos hunit_rs hfull
        hrX_le_sY
    have hmax_zero : max 0 (A - X) = 0 := by
      exact max_eq_left (by linarith)
    simpa [hmax_zero] using hfirst
  exact wrongHalf_vertical_lp_first_endpoint_area X Y ξ ν A r s
    hX_nonneg hs_pos hξ_lower hcorner_clear hrX_le_sY hendpoint_first

/-- Actual-square steep high-`x` branch after the small-vertical reduction.

The attempted point-coordinate reduction of this branch is false: the center
facts plus the high-`x` interval do not force the determinant lower bound.
This theorem must use the actual fixed-square disjointness and carrier data. -/
theorem actual_rightLower_neCorner_side_steep_high_x_support_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (hno_Csupport :
      ¬ ∃ n : Point,
        IsSideNormalOf S_C n ∧ 0 ≤ inner ℝ (S_B.center - S_C.center) n ∧
          (1 : ℝ) ≤ inner ℝ (S_B.center - S_C.center) n)
    (a c h : ℝ)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hh : h = (1 + a + c) / 2)
    (hcarrier :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point c a)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-a) c)| ≤ (1 / 2 : ℝ)})
    (hvertical_fail : xCoord S_B.center < h)
    (hhigh : (1 + a - c) / 2 < xCoord S_B.center)
    (hsupport :
      (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-a) c))
    (hY_lt :
      heightAboveXAxis S_C.center - heightAboveXAxis S_B.center < (1 : ℝ)) :
    False := by
  let β : ℝ := xCoord S_B.center
  let η : ℝ := heightAboveXAxis S_B.center
  let γ : ℝ := xCoord S_C.center
  let ζ : ℝ := heightAboveXAxis S_C.center
  let X : ℝ := β - γ
  let Y : ℝ := ζ - η
  let ξ : ℝ := γ - (1 / 2 : ℝ)
  let ν : ℝ := ζ - (1 / 2 : ℝ)
  have hdist : 1 ≤ dist S_B.center S_C.center :=
    disjoint_unit_squares_center_distance_ge_one S_B S_C hdisj.2.2
  have hfacts :=
    rightLower_neCorner_center_facts S_B.center S_C.center hdist hnonobtuse
      hpos harea hB hC
  rcases hfacts with
    ⟨_hβ, hη_low, hη0, hγ_half, hζ_half, _hcorner,
      hX_nonneg, hY_nonneg, hunit_dist, _hDlt_beta, _hDlt_corner,
      hnarrow, hY_gt, hX_lt, hendpoint⟩
  rcases actual_rightLower_neCorner_side_steep_high_x_clearance_data
      S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC hno_Csupport
      a c ha0 hc0 hunit hcarrier hsupport hY_lt with
    ⟨r, s, hr0, hs0, hunit_rs, hfull_raw, hcorner_raw⟩
  have hfull :
      (1 / 2 : ℝ) + (|c * s - a * r| + (a * s + c * r)) / 2 ≤
        a * X + c * Y := by
    simpa [X, Y, β, η, γ, ζ] using hfull_raw
  have hcorner_clear :
      (1 / 2 : ℝ) ≤ r * ξ + s * ν := by
    simpa [ξ, ν, γ, ζ] using hcorner_raw
  have hY_lt' : Y < 1 := by
    simpa [Y, η, ζ] using hY_lt
  have hξ_nonneg : 0 ≤ ξ := by
    dsimp [ξ, γ]
    linarith
  have hξ_high_lower : (a - c) / 2 - X ≤ ξ := by
    dsimp [ξ, X, β, γ]
    linarith
  have hξ_vertical_upper : ξ < (a + c) / 2 - X := by
    rw [hh] at hvertical_fail
    dsimp [ξ, X, β, γ]
    linarith
  have hν_lower : max 0 (Y - 1) ≤ ν := by
    apply max_le
    · dsimp [ν, ζ]
      linarith
    · dsimp [ν, Y, η, ζ]
      linarith
  have hν_upper : ν ≤ Y - (1 / 2 : ℝ) := by
    dsimp [ν, Y, η, ζ]
    linarith
  have hdet_ge :
      (1 : ℝ) ≤ ((1 / 2 : ℝ) + ν) * X + ((1 / 2 : ℝ) + ξ) * Y :=
    wrongHalf_steep_high_x_area_lower X Y ξ ν a c r s
      hX_nonneg hY_nonneg hunit_dist hendpoint hnarrow hY_gt hX_lt hY_lt'
      hξ_nonneg hν_lower ha0 hc0 hca hunit hr0 hs0 hunit_rs hfull hcorner_clear
  have hdet_eq :
      signedDoubleArea origin S_B.center S_C.center =
        ((1 / 2 : ℝ) + ν) * X + ((1 / 2 : ℝ) + ξ) * Y := by
    dsimp [β, η, γ, ζ, X, Y, ξ, ν, signedDoubleArea, origin, xCoord,
      heightAboveXAxis]
    ring
  have hdet_lt :=
    signedDoubleArea_lt_one_of_pos_area_lt_half S_B.center S_C.center hpos harea
  rw [hdet_eq] at hdet_lt
  exact not_lt_of_ge hdet_ge hdet_lt

end CenterAreaLemma
