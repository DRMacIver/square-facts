import CenterAreaLemma.Traps.MixedSideCornerSupport

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

set_option maxHeartbeats 800000 in
-- The proof constructs an explicit overlap point and checks four strict
-- coordinate inequalities with several positive-denominator comparisons.
/-- Steep corner-square orientation cannot have both top clearance and
northeast-oblique clearance fail.

In the steep case `c < a`, if `ζ < (1+a+c)/2` and
`a(γ-1/2)+c(ζ-1/2) < 1/2`, then a point on the relative interior of the fixed
top edge lies in the interior of the corner square.  This contradicts
disjointness from the fixed square. -/
theorem corner_steep_no_top_or_oblique_clearance_contradiction
    (S_A S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hAC : Disjoint (interior S_A.carrier) (interior S_C.carrier))
    (hC : NECornerRegion S_C.center)
    (a c : ℝ)
    (ha_pos : 0 < a)
    (hc_pos : 0 < c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hcarrier :
      S_C.carrier =
        {P : Point |
          |inner ℝ (P - S_C.center) (point c (-a))| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_C.center) (point a c)| ≤ (1 / 2 : ℝ)})
    (htop_fail : heightAboveXAxis S_C.center < (1 + a + c) / 2)
    (hoblique_fail :
      a * (xCoord S_C.center - (1 / 2 : ℝ)) +
          c * (heightAboveXAxis S_C.center - (1 / 2 : ℝ)) < (1 / 2 : ℝ)) :
    False := by
  let γ : ℝ := xCoord S_C.center
  let ζ : ℝ := heightAboveXAxis S_C.center
  let ξ : ℝ := γ - (1 / 2 : ℝ)
  let ν : ℝ := ζ - (1 / 2 : ℝ)
  let L : ℝ := γ + ((-(1 / 2 : ℝ)) + c * ν) / a
  let U : ℝ := γ + ((1 / 2 : ℝ) - a * ν) / c
  have hγ_half : (1 / 2 : ℝ) ≤ γ := by
    simpa [γ] using hC.1
  have hζ_half : (1 / 2 : ℝ) ≤ ζ := by
    simpa [ζ] using hC.2.1
  have hξ0 : 0 ≤ ξ := by dsimp [ξ]; linarith
  have hν0 : 0 ≤ ν := by dsimp [ν]; linarith
  have htopν : ν < (a + c) / 2 := by
    dsimp [ν, ζ] at htop_fail ⊢
    linarith
  have hL_lt_U : L < U := by
    have hmul :
        ((-(1 / 2 : ℝ)) + c * ν) * c < ((1 / 2 : ℝ) - a * ν) * a := by
      nlinarith
    have hdiv :
        ((-(1 / 2 : ℝ)) + c * ν) / a < ((1 / 2 : ℝ) - a * ν) / c :=
      (div_lt_div_iff₀ ha_pos hc_pos).2 hmul
    dsimp [L, U]
    linarith
  have hL_lt_half : L < (1 / 2 : ℝ) := by
    have hnum : (-(1 / 2 : ℝ)) + c * ν < -ξ * a := by
      have hξraw : ξ = xCoord S_C.center - (1 / 2 : ℝ) := rfl
      have hνraw : ν = heightAboveXAxis S_C.center - (1 / 2 : ℝ) := rfl
      nlinarith
    have hdiv : ((-(1 / 2 : ℝ)) + c * ν) / a < -ξ :=
      (div_lt_iff₀ ha_pos).2 hnum
    have hξdef : ξ = γ - (1 / 2 : ℝ) := rfl
    dsimp [L]
    nlinarith
  have hneg_half_lt_U : (-(1 / 2 : ℝ)) < U := by
    have ha_le_one : a ≤ 1 := by nlinarith [hunit, sq_nonneg (a - 1)]
    have haux : 0 < c * (1 + ξ) + (1 / 2 : ℝ) - a * ν := by
      have hν_mul : a * ν < a * ((a + c) / 2) :=
        mul_lt_mul_of_pos_left htopν ha_pos
      have hbase : 0 < c * (1 + (c - a) / 2) := by
        have hfactor : 0 < 1 + (c - a) / 2 := by nlinarith
        positivity
      have hidentity :
          c * (1 + (c - a) / 2) =
            c + (1 / 2 : ℝ) - a * ((a + c) / 2) := by
        nlinarith [hunit]
      nlinarith
    have hnum : (-(1 + ξ)) * c < (1 / 2 : ℝ) - a * ν := by
      nlinarith
    have hdiv : -(1 + ξ) < ((1 / 2 : ℝ) - a * ν) / c :=
      (lt_div_iff₀ hc_pos).2 hnum
    have hξdef : ξ = γ - (1 / 2 : ℝ) := rfl
    dsimp [U]
    nlinarith
  let lower : ℝ := max (-(1 / 2 : ℝ)) L
  let upper : ℝ := min (1 / 2 : ℝ) U
  have hlower_lt_upper : lower < upper := by
    dsimp [lower, upper]
    exact max_lt (lt_min (by norm_num) hneg_half_lt_U) (lt_min hL_lt_half hL_lt_U)
  rcases exists_between hlower_lt_upper with ⟨x, hlower_x, hx_upper⟩
  have hx_gt_neg : (-(1 / 2 : ℝ)) < x := by
    exact lt_of_le_of_lt (le_max_left _ _) hlower_x
  have hx_gt_L : L < x := by
    exact lt_of_le_of_lt (le_max_right _ _) hlower_x
  have hx_lt_half : x < (1 / 2 : ℝ) := by
    exact lt_of_lt_of_le hx_upper (min_le_left _ _)
  have hx_lt_U : x < U := by
    exact lt_of_lt_of_le hx_upper (min_le_right _ _)
  let P : Point := point x (1 / 2 : ℝ)
  have he_norm : ‖(point c (-a))‖ = (1 : ℝ) := by
    have hsq : ‖(point c (-a))‖ ^ 2 = (1 : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [point]
      nlinarith
    have hn : 0 ≤ ‖(point c (-a))‖ := norm_nonneg _
    nlinarith
  have hf_norm : ‖(point a c)‖ = (1 : ℝ) := by
    have hsq : ‖(point a c)‖ ^ 2 = (1 : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [point]
      nlinarith
    have hn : 0 ≤ ‖(point a c)‖ := norm_nonneg _
    nlinarith
  have hef : inner ℝ (point c (-a)) (point a c) = 0 := by
    simp [real_inner_eq_re_inner, PiLp.inner_apply, point, Fin.sum_univ_two]
    ring
  have hP_interior : P ∈ interior S_C.carrier := by
    apply unit_square_mem_interior_of_abs_inner_lt S_C P (point c (-a)) (point a c)
      he_norm hf_norm hef hcarrier
    · have hcoord :
          inner ℝ (P - S_C.center) (point c (-a)) =
            c * (x - γ) + a * ν := by
        dsimp [P, γ, ζ, ν]
        simp [inner_sub_left_eq_coords, point, xCoord, heightAboveXAxis]
        ring
      rw [hcoord]
      have hupper : c * (x - γ) + a * ν < (1 / 2 : ℝ) := by
        have hmul := mul_lt_mul_of_pos_left hx_lt_U hc_pos
        have hU_mul : c * U = c * γ + ((1 / 2 : ℝ) - a * ν) := by
          dsimp [U]
          field_simp [ne_of_gt hc_pos]
        nlinarith
      have hL_u : γ + ((-(1 / 2 : ℝ)) - a * ν) / c < x := by
        have hLu_lt_L : γ + ((-(1 / 2 : ℝ)) - a * ν) / c < L := by
          have hmul :
              ((-(1 / 2 : ℝ)) - a * ν) * a <
                ((-(1 / 2 : ℝ)) + c * ν) * c := by
            nlinarith
          have hdiv :
              ((-(1 / 2 : ℝ)) - a * ν) / c <
                ((-(1 / 2 : ℝ)) + c * ν) / a :=
            (div_lt_div_iff₀ hc_pos ha_pos).2 hmul
          dsimp [L]
          linarith
        exact lt_trans hLu_lt_L hx_gt_L
      have hlower : (-(1 / 2 : ℝ)) < c * (x - γ) + a * ν := by
        have hmul := mul_lt_mul_of_pos_left hL_u hc_pos
        have hLu_mul :
            c * (γ + ((-(1 / 2 : ℝ)) - a * ν) / c) =
              c * γ + ((-(1 / 2 : ℝ)) - a * ν) := by
          field_simp [ne_of_gt hc_pos]
        nlinarith
      exact abs_lt.mpr ⟨hlower, hupper⟩
    · have hcoord :
          inner ℝ (P - S_C.center) (point a c) =
            a * (x - γ) - c * ν := by
        dsimp [P, γ, ζ, ν]
        simp [inner_sub_left_eq_coords, point, xCoord, heightAboveXAxis]
        ring
      rw [hcoord]
      have hlower : (-(1 / 2 : ℝ)) < a * (x - γ) - c * ν := by
        have hmul := mul_lt_mul_of_pos_left hx_gt_L ha_pos
        have hL_mul : a * L = a * γ + ((-(1 / 2 : ℝ)) + c * ν) := by
          dsimp [L]
          field_simp [ne_of_gt ha_pos]
        nlinarith
      have hupper : a * (x - γ) - c * ν < (1 / 2 : ℝ) := by
        have hxγ : x - γ < -ξ := by
          dsimp [ξ, γ]
          linarith
        have hnonpos : a * (x - γ) - c * ν ≤ 0 := by
          have hmul := mul_lt_mul_of_pos_left hxγ ha_pos
          nlinarith
        linarith
      exact abs_lt.mpr ⟨hlower, hupper⟩
  have hx_abs : |x| < (1 / 2 : ℝ) := abs_lt.mpr ⟨hx_gt_neg, hx_lt_half⟩
  have hyP : heightAboveXAxis P = (1 / 2 : ℝ) := by
    simp [P, point, heightAboveXAxis]
  have hxP_abs : |xCoord P| < (1 / 2 : ℝ) := by
    simpa [P, point, xCoord] using hx_abs
  exact no_moving_interior_on_fixed_top_edge_of_disjoint
    S_A S_C hA hAC P hP_interior hyP hxP_abs

set_option maxHeartbeats 800000 in
-- The proof constructs an explicit right-edge overlap point and checks two
-- strict moving-square coordinates by denominator-clearing arithmetic.
/-- Ordered corner-square orientation cannot fail both right-coordinate and
northeast-oblique clearance while the center is still left of `γ = 1`.

The proof constructs a point on the relative interior of the fixed right edge.
The oblique-clearance failure leaves room to move downward from the corner
center until both moving-square coordinates are strictly inside `[-1/2,1/2]`.
-/
theorem corner_ordered_no_right_or_oblique_clearance_contradiction
    (S_A S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hAC : Disjoint (interior S_A.carrier) (interior S_C.carrier))
    (hC : NECornerRegion S_C.center)
    (a c : ℝ)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hcarrier :
      S_C.carrier =
        {P : Point |
          |inner ℝ (P - S_C.center) (point c (-a))| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_C.center) (point a c)| ≤ (1 / 2 : ℝ)})
    (hgamma_lt_one : xCoord S_C.center < (1 : ℝ))
    (hoblique_fail :
      a * (xCoord S_C.center - (1 / 2 : ℝ)) +
          c * (heightAboveXAxis S_C.center - (1 / 2 : ℝ)) < (1 / 2 : ℝ)) :
    False := by
  let γ : ℝ := xCoord S_C.center
  let ζ : ℝ := heightAboveXAxis S_C.center
  let ξ : ℝ := γ - (1 / 2 : ℝ)
  let ν : ℝ := ζ - (1 / 2 : ℝ)
  have hγ_half : (1 / 2 : ℝ) ≤ γ := by
    simpa [γ] using hC.1
  have hζ_half : (1 / 2 : ℝ) ≤ ζ := by
    simpa [ζ] using hC.2.1
  have hξ0 : 0 ≤ ξ := by dsimp [ξ]; linarith
  have hν0 : 0 ≤ ν := by dsimp [ν]; linarith
  have hξ_lt_half : ξ < (1 / 2 : ℝ) := by
    dsimp [ξ, γ]
    linarith
  have hc_nonneg : 0 ≤ c := le_trans ha0 hac
  have hc_pos : 0 < c := by nlinarith [hunit, ha0, hac]
  let U : ℝ := ((1 / 2 : ℝ) - a * ξ) / c
  have hν_lt_U : ν < U := by
    have hraw :
        a * ξ + c * ν < (1 / 2 : ℝ) := by
      dsimp [ξ, ν, γ, ζ] at hoblique_fail ⊢
      exact hoblique_fail
    rw [lt_div_iff₀ hc_pos]
    nlinarith
  let upper : ℝ := min U (1 + ν)
  have hν_lt_upper : ν < upper := by
    dsimp [upper]
    exact lt_min hν_lt_U (by linarith)
  rcases exists_between hν_lt_upper with ⟨s, hν_lt_s, hs_lt_upper⟩
  have hs_lt_U : s < U := lt_of_lt_of_le hs_lt_upper (min_le_left _ _)
  have hs_lt_one_plus : s < 1 + ν := lt_of_lt_of_le hs_lt_upper (min_le_right _ _)
  have hs_nonneg : 0 ≤ s := le_trans hν0 (le_of_lt hν_lt_s)
  let P : Point := point (1 / 2 : ℝ) (ζ - s)
  have he_norm : ‖(point c (-a))‖ = (1 : ℝ) := by
    have hsq : ‖(point c (-a))‖ ^ 2 = (1 : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [point]
      nlinarith
    have hn : 0 ≤ ‖(point c (-a))‖ := norm_nonneg _
    nlinarith
  have hf_norm : ‖(point a c)‖ = (1 : ℝ) := by
    have hsq : ‖(point a c)‖ ^ 2 = (1 : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [point]
      nlinarith
    have hn : 0 ≤ ‖(point a c)‖ := norm_nonneg _
    nlinarith
  have hef : inner ℝ (point c (-a)) (point a c) = 0 := by
    simp [real_inner_eq_re_inner, PiLp.inner_apply, point, Fin.sum_univ_two]
    ring
  have hP_interior : P ∈ interior S_C.carrier := by
    apply unit_square_mem_interior_of_abs_inner_lt S_C P (point c (-a)) (point a c)
      he_norm hf_norm hef hcarrier
    · have hcoord :
          inner ℝ (P - S_C.center) (point c (-a)) =
            a * s - c * ξ := by
        dsimp [P, ξ, γ, ζ]
        simp [inner_sub_left_eq_coords, point, xCoord, heightAboveXAxis]
        ring
      rw [hcoord]
      have hupper : a * s - c * ξ < (1 / 2 : ℝ) := by
        have hmul : c * s < (1 / 2 : ℝ) - a * ξ := by
          have htmp := (lt_div_iff₀ hc_pos).1 hs_lt_U
          simpa [U, mul_comm] using htmp
        have has_le_cs : a * s ≤ c * s := by
          exact mul_le_mul_of_nonneg_right hac hs_nonneg
        nlinarith
      have hlower : (-(1 / 2 : ℝ)) < a * s - c * ξ := by
        have hc_le_one : c ≤ 1 := by nlinarith [hunit, hc_nonneg, sq_nonneg (c - 1)]
        have hcξ_lt_half : c * ξ < (1 / 2 : ℝ) := by
          nlinarith
        nlinarith [mul_nonneg ha0 hs_nonneg]
      exact abs_lt.mpr ⟨hlower, hupper⟩
    · have hcoord :
          inner ℝ (P - S_C.center) (point a c) =
            -a * ξ - c * s := by
        dsimp [P, ξ, γ, ζ]
        simp [inner_sub_left_eq_coords, point, xCoord, heightAboveXAxis]
        ring
      rw [hcoord]
      have hlower : (-(1 / 2 : ℝ)) < -a * ξ - c * s := by
        have hmul : c * s < (1 / 2 : ℝ) - a * ξ := by
          have htmp := (lt_div_iff₀ hc_pos).1 hs_lt_U
          simpa [U, mul_comm] using htmp
        nlinarith
      have hupper : -a * ξ - c * s < (1 / 2 : ℝ) := by
        have haξ_nonneg : 0 ≤ a * ξ := mul_nonneg ha0 hξ0
        have hcs_nonneg : 0 ≤ c * s := mul_nonneg hc_nonneg hs_nonneg
        nlinarith
      exact abs_lt.mpr ⟨hlower, hupper⟩
  have hxP : xCoord P = (1 / 2 : ℝ) := by
    simp [P, point, xCoord]
  have hyP_abs : |heightAboveXAxis P| < (1 / 2 : ℝ) := by
    have hy_eq : heightAboveXAxis P = (1 / 2 : ℝ) + ν - s := by
      dsimp [P, ν, ζ]
      simp [point, heightAboveXAxis]
    rw [hy_eq]
    have hy_upper : (1 / 2 : ℝ) + ν - s < (1 / 2 : ℝ) := by linarith
    have hy_lower : (-(1 / 2 : ℝ)) < (1 / 2 : ℝ) + ν - s := by linarith
    exact abs_lt.mpr ⟨hy_lower, hy_upper⟩
  exact no_moving_interior_on_fixed_right_edge_of_disjoint
    S_A S_C hA hAC P hP_interior hxP hyP_abs

set_option maxHeartbeats 800000 in
-- The residual branch combines concrete square geometry with several
-- coordinate bridge lemmas; the local increase is for that assembly block.
/-- Remaining steep corner-midpoint obstruction in the mixed side/corner trap.

This is the only case where center-only algebra is insufficient: the scalar
center inequalities can hold with `ζ * X + γ * Y < 1`.  The missing input is
the actual square `S_B`, disjoint from both the fixed square and the steep
corner square `S_C`.  Geometrically, a right-side unit square in this narrow
position cannot avoid both. -/
theorem corner_steep_top_small_X_midpoint_support_contradiction
    (S_A S_B S_C : UnitSquare)
    (_hA : AxisAlignedANormalizedConfiguration S_A)
    (_hAB : Disjoint (interior S_A.carrier) (interior S_B.carrier))
    (hBC : Disjoint (interior S_B.carrier) (interior S_C.carrier))
    (_hC : NECornerRegion S_C.center)
    (hnoBsupport :
      ¬ ∃ n : Point,
        IsSideNormalOf S_B n ∧ 0 ≤ inner ℝ (S_C.center - S_B.center) n ∧
          (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) n)
    (a c h : ℝ)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (_hh : h = (1 + a + c) / 2)
    (hcarrier :
      S_C.carrier =
        {P : Point |
          |inner ℝ (P - S_C.center) (point c (-a))| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_C.center) (point a c)| ≤ (1 / 2 : ℝ)})
    (_htop : h ≤ heightAboveXAxis S_C.center)
    (_hright_fail : xCoord S_C.center < h)
    (_hgamma_lt_one : xCoord S_C.center < (1 : ℝ))
    (hX_lt_half :
      xCoord S_B.center - xCoord S_C.center < (1 / 2 : ℝ))
    (hY_lt_one :
      heightAboveXAxis S_C.center - heightAboveXAxis S_B.center < (1 : ℝ))
    (hX_nonneg : 0 ≤ xCoord S_B.center - xCoord S_C.center)
    (hY_nonneg : 0 ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center)
    (_hunit_dist :
      1 ≤ (xCoord S_B.center - xCoord S_C.center) ^ 2 +
        (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) ^ 2)
    (_hnarrow :
      xCoord S_B.center - xCoord S_C.center +
          (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) / 2 < 1)
    (_hDlt :
      heightAboveXAxis S_C.center * (xCoord S_B.center - xCoord S_C.center) +
          xCoord S_C.center *
            (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) < 1)
    (hsupport :
      1 ≤ c * (xCoord S_B.center - xCoord S_C.center) +
        a * (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center)) :
    False := by
  let M : Point := (1 / 2 : ℝ) • (S_B.center + S_C.center)
  have hM_B : M ∈ interior S_B.carrier := by
    simpa [M] using midpoint_mem_interior_of_no_support S_B S_C hnoBsupport
  let X : ℝ := xCoord S_B.center - xCoord S_C.center
  let Y : ℝ := heightAboveXAxis S_C.center - heightAboveXAxis S_B.center
  have ha0 : 0 ≤ a := le_trans hc0 (le_of_lt hca)
  have ha_le_one : a ≤ 1 := by
    nlinarith [hunit, ha0, sq_nonneg (a - 1)]
  have hc_le_one : c ≤ 1 := by
    nlinarith [hunit, hc0, sq_nonneg (c - 1)]
  have hM_C_other_coord :
      inner ℝ (M - S_C.center) (point a c) =
        (1 / 2 : ℝ) * (a * X - c * Y) := by
    dsimp [M, X, Y]
    simp [inner_sub_left_eq_coords, point, xCoord, heightAboveXAxis]
    ring
  have hM_C_other_abs :
      |inner ℝ (M - S_C.center) (point a c)| < (1 / 2 : ℝ) := by
    rw [hM_C_other_coord]
    have hX0 : 0 ≤ X := by
      simpa [X] using hX_nonneg
    have hY0 : 0 ≤ Y := by
      simpa [Y] using hY_nonneg
    have hXhalf : X < (1 / 2 : ℝ) := by
      simpa [X] using hX_lt_half
    have hYone : Y < 1 := by
      simpa [Y] using hY_lt_one
    have haX_nonneg : 0 ≤ a * X := mul_nonneg ha0 hX0
    have haX_lt_half : a * X < (1 / 2 : ℝ) := by
      nlinarith
    have hcY_nonneg : 0 ≤ c * Y := mul_nonneg hc0 hY0
    have hcY_lt_one : c * Y < 1 := by
      nlinarith
    have hlower : (-(1 / 2 : ℝ)) < (1 / 2 : ℝ) * (a * X - c * Y) := by
      nlinarith
    have hupper : (1 / 2 : ℝ) * (a * X - c * Y) < (1 / 2 : ℝ) := by
      nlinarith
    exact abs_lt.mpr ⟨hlower, hupper⟩
  have hM_not_C : M ∉ interior S_C.carrier := by
    intro hM_C
    rw [Set.disjoint_left] at hBC
    exact hBC hM_B hM_C
  have hC_e_norm : ‖(point c (-a))‖ = (1 : ℝ) := by
    have hsq : ‖(point c (-a))‖ ^ 2 = (1 : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simpa [point, add_comm] using hunit
    have hsq' : ‖(point c (-a))‖ ^ 2 = (1 : ℝ) ^ 2 := by
      simpa using hsq
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp hsq'
  have hC_f_norm : ‖(point a c)‖ = (1 : ℝ) := by
    have hsq : ‖(point a c)‖ ^ 2 = (1 : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simpa [point] using hunit
    have hsq' : ‖(point a c)‖ ^ 2 = (1 : ℝ) ^ 2 := by
      simpa using hsq
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp hsq'
  have hC_orth : inner ℝ (point c (-a)) (point a c) = 0 := by
    simp [real_inner_eq_re_inner, PiLp.inner_apply, point, Fin.sum_univ_two]
    ring
  have hM_C_first_not_abs :
      ¬ |inner ℝ (M - S_C.center) (point c (-a))| < (1 / 2 : ℝ) := by
    intro hfirst
    exact hM_not_C
      (unit_square_mem_interior_of_abs_inner_lt S_C M
        (point c (-a)) (point a c)
        hC_e_norm hC_f_norm hC_orth hcarrier hfirst hM_C_other_abs)
  have hM_C_first_coord :
      inner ℝ (M - S_C.center) (point c (-a)) =
        (1 / 2 : ℝ) * (c * X + a * Y) := by
    dsimp [M, X, Y]
    simp [inner_sub_left_eq_coords, point, xCoord, heightAboveXAxis]
    ring
  have hM_C_first_ge :
      (1 / 2 : ℝ) ≤ inner ℝ (M - S_C.center) (point c (-a)) := by
    rw [hM_C_first_coord]
    have hfirst_nonneg :
        0 ≤ (1 / 2 : ℝ) * (c * X + a * Y) := by
      have hX0 : 0 ≤ X := by
        simpa [X] using hX_nonneg
      have hY0 : 0 ≤ Y := by
        simpa [Y] using hY_nonneg
      nlinarith
    by_contra hlt_not
    have hlt : (1 / 2 : ℝ) * (c * X + a * Y) < (1 / 2 : ℝ) :=
      lt_of_not_ge hlt_not
    exact hM_C_first_not_abs (by
      rw [hM_C_first_coord]
      exact abs_lt.mpr
        ⟨lt_of_lt_of_le (by norm_num : (-(1 / 2 : ℝ)) < 0) hfirst_nonneg, hlt⟩)
  have hC_axis_not_separating :
      ∃ e f : Point,
        ‖e‖ = (1 : ℝ) ∧ ‖f‖ = (1 : ℝ) ∧ inner ℝ e f = 0 ∧
          S_B.carrier =
            {P : Point | |inner ℝ (P - S_B.center) e| ≤ (1 / 2 : ℝ) ∧
              |inner ℝ (P - S_B.center) f| ≤ (1 / 2 : ℝ)} ∧
          |inner ℝ (S_C.center - S_B.center) (point c (-a))| <
            (|inner ℝ (point c (-a)) e| + |inner ℝ (point c (-a)) f|) / 2 +
              (1 / 2 : ℝ) ∧
          |inner ℝ (S_C.center - S_B.center) (point a c)| <
            (|inner ℝ (point a c) e| + |inner ℝ (point a c) f|) / 2 +
              (1 / 2 : ℝ) ∧
          |inner ℝ (S_C.center - S_B.center) e| <
            (1 / 2 : ℝ) +
              (|inner ℝ (point c (-a)) e| + |inner ℝ (point a c) e|) / 2 ∧
          |inner ℝ (S_C.center - S_B.center) f| <
            (1 / 2 : ℝ) +
              (|inner ℝ (point c (-a)) f| + |inner ℝ (point a c) f|) / 2 := by
    rcases S_B.isUnitSquare with ⟨e, f, he_norm, hf_norm, hef, hcarrierB⟩
    let d : Point := S_C.center - S_B.center
    let nC : Point := point c (-a)
    let nD : Point := point a c
    let u : ℝ := inner ℝ d e
    let v : ℝ := inner ℝ d f
    let U : ℝ := |u|
    let V : ℝ := |v|
    have hside_e : IsSideNormalOf S_B e :=
      ⟨e, f, he_norm, hf_norm, hef, hcarrierB, Or.inl rfl⟩
    have hside_neg_e : IsSideNormalOf S_B (-e) := isSideNormalOf_neg S_B e hside_e
    have hside_f : IsSideNormalOf S_B f :=
      ⟨e, f, he_norm, hf_norm, hef, hcarrierB, Or.inr (Or.inr (Or.inl rfl))⟩
    have hside_neg_f : IsSideNormalOf S_B (-f) := isSideNormalOf_neg S_B f hside_f
    have hcoord_lt_one (m : Point) (hm : IsSideNormalOf S_B m) :
        |inner ℝ d m| < (1 : ℝ) := by
      by_cases hface : 0 ≤ inner ℝ d m
      · have hlt : inner ℝ d m < (1 : ℝ) := by
          by_contra hnot
          exact hnoBsupport ⟨m, hm, hface, le_of_not_gt hnot⟩
        rwa [abs_of_nonneg hface]
      · have hface_neg : 0 ≤ inner ℝ d (-m) := by
          simpa [d] using neg_nonneg.mpr (le_of_not_ge hface)
        have hm_neg : IsSideNormalOf S_B (-m) := isSideNormalOf_neg S_B m hm
        have hlt_neg : inner ℝ d (-m) < (1 : ℝ) := by
          by_contra hnot
          exact hnoBsupport ⟨-m, hm_neg, hface_neg, le_of_not_gt hnot⟩
        have hnonpos : inner ℝ d m ≤ 0 := le_of_not_ge hface
        rw [abs_of_nonpos hnonpos]
        simpa [inner_neg_right] using hlt_neg
    have hU_lt_one : U < 1 := by
      dsimp [U, u, d]
      exact hcoord_lt_one e hside_e
    have hV_lt_one : V < 1 := by
      dsimp [V, v, d]
      exact hcoord_lt_one f hside_f
    have hUV_sq_lt : U ^ 2 + V ^ 2 < (5 / 4 : ℝ) := by
      have hparse := orthonormalPair_inner_sq_sum e f d he_norm hf_norm hef
      have hnorm_sq :
          ‖d‖ ^ 2 = X ^ 2 + Y ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        dsimp [d, X, Y]
        simp [xCoord, heightAboveXAxis, Fin.sum_univ_two]
        ring
      have hXhalf : X < (1 / 2 : ℝ) := by
        simpa [X] using hX_lt_half
      have hX0 : 0 ≤ X := by
        simpa [X] using hX_nonneg
      have hYone : Y < 1 := by
        simpa [Y] using hY_lt_one
      have hY0 : 0 ≤ Y := by
        simpa [Y] using hY_nonneg
      have hparse' :
          inner ℝ d e ^ 2 + inner ℝ d f ^ 2 = ‖d‖ ^ 2 := by
        simpa [real_inner_comm] using hparse
      dsimp [U, V, u, v] at *
      rw [sq_abs, sq_abs, hparse', hnorm_sq]
      nlinarith [hXhalf, hX0, hYone, hY0]
    have haxis_margin (n : Point) (hn_norm : ‖n‖ = (1 : ℝ)) :
        |inner ℝ d n| <
          (|inner ℝ n e| + |inner ℝ n f|) / 2 + (1 / 2 : ℝ) := by
      let α : ℝ := inner ℝ n e
      let β : ℝ := inner ℝ n f
      let A : ℝ := |α|
      let B : ℝ := |β|
      have hA0 : 0 ≤ A := abs_nonneg _
      have hB0 : 0 ≤ B := abs_nonneg _
      have hAB_unit : A ^ 2 + B ^ 2 = 1 := by
        have hparse := orthonormalPair_inner_sq_sum e f n he_norm hf_norm hef
        have hparse' : α ^ 2 + β ^ 2 = 1 := by
          simpa [α, β, hn_norm, real_inner_comm] using hparse
        dsimp [A, B]
        rw [sq_abs, sq_abs]
        exact hparse'
      have hmargin :
          A * U + B * V < (A + B) / 2 + (1 / 2 : ℝ) :=
        two_coord_support_margin_lt A B U V hA0 hB0 hAB_unit hU_lt_one hV_lt_one
          hUV_sq_lt
      have hdot :
          inner ℝ d n = u * α + v * β := by
        rw [orthonormalPair_inner_eq_sum e f d n he_norm hf_norm hef]
        dsimp [u, v, α, β]
        rw [real_inner_comm d e, real_inner_comm d f, real_inner_comm n e,
          real_inner_comm n f]
      have habs_dot_le : |inner ℝ d n| ≤ A * U + B * V := by
        rw [hdot]
        calc
          |u * α + v * β| ≤ |u * α| + |v * β| := abs_add_le _ _
          _ = A * U + B * V := by
            dsimp [A, B, U, V]
            rw [abs_mul, abs_mul]
            ring
      exact lt_of_le_of_lt habs_dot_le hmargin
    have hC_l1_ge_one (m : Point) (hm_norm : ‖m‖ = (1 : ℝ)) :
        (1 : ℝ) ≤ |inner ℝ nC m| + |inner ℝ nD m| := by
      have hparse := orthonormalPair_inner_sq_sum nC nD m
        (by simpa [nC] using hC_e_norm)
        (by simpa [nD] using hC_f_norm)
        (by simpa [nC, nD] using hC_orth)
      have hsq_sum :
          |inner ℝ nC m| ^ 2 + |inner ℝ nD m| ^ 2 = 1 := by
        rw [sq_abs, sq_abs]
        simpa [hm_norm] using hparse
      have hnonneg : 0 ≤ |inner ℝ nC m| + |inner ℝ nD m| := by positivity
      have hsquare_ge :
          (1 : ℝ) ^ 2 ≤ (|inner ℝ nC m| + |inner ℝ nD m|) ^ 2 := by
        nlinarith [mul_nonneg (abs_nonneg (inner ℝ nC m))
          (abs_nonneg (inner ℝ nD m))]
      exact (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hnonneg).1 hsquare_ge
    have hB_axis_margin (m : Point) (hm : IsSideNormalOf S_B m) (hm_norm : ‖m‖ = (1 : ℝ)) :
        |inner ℝ d m| <
          (1 / 2 : ℝ) + (|inner ℝ nC m| + |inner ℝ nD m|) / 2 := by
      have hcoord := hcoord_lt_one m hm
      have hl1 := hC_l1_ge_one m hm_norm
      nlinarith
    refine ⟨e, f, he_norm, hf_norm, hef, hcarrierB, ?_, ?_, ?_, ?_⟩
    · simpa [d, nC] using haxis_margin nC (by simpa [nC] using hC_e_norm)
    · simpa [d, nD] using haxis_margin nD (by simpa [nD] using hC_f_norm)
    · simpa [d, nC, nD] using hB_axis_margin e hside_e he_norm
    · simpa [d, nC, nD] using hB_axis_margin f hside_f hf_norm
  rcases hC_axis_not_separating with
    ⟨e, f, he_norm, hf_norm, hef, hcarrierB,
      hsep_C_first, hsep_C_other, hsep_B_e, hsep_B_f⟩
  rcases unit_square_interiors_intersect_of_strict_nonseparating_axes
      S_B S_C e f (point c (-a)) (point a c)
      he_norm hf_norm hef hcarrierB
      hC_e_norm hC_f_norm hC_orth hcarrier
      hsep_C_first hsep_C_other hsep_B_e hsep_B_f with
    ⟨P, hP_B, hP_C⟩
  rw [Set.disjoint_left] at hBC
  exact hBC hP_B hP_C

/-- The mixed side/corner trap from the exposition, promoted from its algebraic
core to the concrete square statement. -/
theorem mixed_side_corner_trap
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hAB : Disjoint (interior S_A.carrier) (interior S_B.carrier))
    (hAC : Disjoint (interior S_A.carrier) (interior S_C.carrier))
    (hBC : Disjoint (interior S_B.carrier) (interior S_C.carrier))
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (hB : RightSideStrip S_B.center)
    (hC : NECornerRegion S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ)) :
    False := by
  by_cases hBsupport_exists :
      ∃ n : Point,
        IsSideNormalOf S_B n ∧ 0 ≤ inner ℝ (S_C.center - S_B.center) n ∧
          (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) n
  · rcases hBsupport_exists with ⟨n, hn, _hface, hsupport⟩
    exact mixed_right_side_midpoint_support_contradiction
      S_A S_B S_C hA hAB hBC hnonobtuse hpos hB hC harea n hn hsupport
  · have hmid := midpoint_support_obstruction S_B S_C hBC
    rcases hmid with hBsupport | hCsupport
    · exact False.elim (hBsupport_exists hBsupport)
    · rcases hCsupport with ⟨n, hn, _hface, hsupport⟩
      let β : ℝ := xCoord S_B.center
      let η : ℝ := heightAboveXAxis S_B.center
      let γ : ℝ := xCoord S_C.center
      let ζ : ℝ := heightAboveXAxis S_C.center
      let X : ℝ := β - γ
      let Y : ℝ := ζ - η
      have hdist : 1 ≤ dist S_B.center S_C.center :=
        disjoint_unit_squares_center_distance_ge_one S_B S_C hBC
      have hfacts :=
        mixed_positive_center_facts S_B.center S_C.center
          hnonobtuse hB hC hpos hdist harea
      rcases hfacts with
        ⟨hbeta, heta_nonneg, heta_half, hgamma_half, hzeta_half, hcorner,
          hX_nonneg, hY_nonneg, hunit_dist, hDlt, hnarrow⟩
      have hcorner_nonobtuse : γ * X ≤ ζ * Y := by
        have hangleC := hnonobtuse.2.2
        have hBC_sq :
            dist S_B.center S_C.center ^ 2 = X ^ 2 + Y ^ 2 := by
          rw [EuclideanSpace.dist_sq_eq]
          simp [X, Y, β, η, γ, ζ, xCoord, heightAboveXAxis, Fin.sum_univ_two,
            Real.dist_eq, sq_abs]
          ring
        have hOB_sq :
            dist origin S_B.center ^ 2 = β ^ 2 + η ^ 2 := by
          rw [EuclideanSpace.dist_sq_eq]
          simp [origin, β, η, xCoord, heightAboveXAxis, Fin.sum_univ_two,
            Real.dist_eq, sq_abs]
        have hOC_sq :
            dist origin S_C.center ^ 2 = γ ^ 2 + ζ ^ 2 := by
          rw [EuclideanSpace.dist_sq_eq]
          simp [origin, γ, ζ, xCoord, heightAboveXAxis, Fin.sum_univ_two,
            Real.dist_eq, sq_abs]
        have hineq :
            γ ^ 2 + ζ ^ 2 + (X ^ 2 + Y ^ 2) ≥ β ^ 2 + η ^ 2 := by
          simpa [hOB_sq, hOC_sq, hBC_sq] using hangleC
        have hβ_eq : β = γ + X := by dsimp [X, β, γ]; ring
        have hη_eq : η = ζ - Y := by dsimp [Y, η, ζ]; ring
        nlinarith
      have hcorner_support_line : X + Y / 2 ≤ ζ * X + γ * Y :=
        mixed_corner_support_bound X Y γ ζ hX_nonneg hY_nonneg
          hgamma_half hzeta_half hcorner hcorner_nonobtuse
      have hbeta_rel : 1 ≤ γ + X := by
        dsimp [X, β, γ] at hbeta ⊢
        linarith
      have heta_rel : Y ≤ ζ := by
        dsimp [Y, η, ζ] at heta_nonneg ⊢
        linarith
      have hnu_le_Y : ζ - (1 / 2 : ℝ) ≤ Y := by
        dsimp [Y, η, ζ] at heta_half ⊢
        linarith
      have hDlt_corner : ζ * X + γ * Y < 1 := by
        have hid := mixed_area_eta_beta_eq_zeta_gamma β η γ ζ X Y rfl rfl
        rwa [← hid]
      by_cases hY_large : 1 ≤ Y
      · exact mixed_positive_vertical_displacement_contradiction
          S_B.center S_C.center hnonobtuse hpos hB hC hdist harea
          (by simpa [Y, η, ζ])
      · have hY_lt_one : Y < 1 := lt_of_not_ge hY_large
        have hunit_n := isSideNormalOf_coord_sq_sum S_C n hn
        have hX_lt_one : X < 1 := by nlinarith
        have hsupport_coords :
            (1 : ℝ) ≤ X * xCoord n - Y * heightAboveXAxis n := by
          have hinner := inner_sub_left_eq_coords S_C.center S_B.center n
          have hxdisp : xCoord S_B.center - xCoord S_C.center = X := by
            dsimp [X, β, γ]
          have hydisp : heightAboveXAxis S_B.center - heightAboveXAxis S_C.center = -Y := by
            dsimp [Y, η, ζ]
            ring
          rw [hinner, hxdisp, hydisp] at hsupport
          simpa [sub_eq_add_neg] using hsupport
        rcases support_normal_points_southeast X Y
            (xCoord n) (heightAboveXAxis n)
            hX_nonneg hX_lt_one hY_nonneg hY_lt_one hunit_n hsupport_coords with
          ⟨hnx_pos, hny_neg⟩
        let c : ℝ := xCoord n
        let a : ℝ := -heightAboveXAxis n
        have hc0 : 0 ≤ c := by
          dsimp [c]
          linarith
        have ha0 : 0 ≤ a := by
          dsimp [a]
          linarith
        have hunit : a ^ 2 + c ^ 2 = 1 := by
          dsimp [a, c]
          nlinarith
        have hn_eq : n = point c (-a) := by
          ext i
          fin_cases i <;> simp [a, c, point, xCoord, heightAboveXAxis]
        have hcarrier :
            S_C.carrier =
              {P : Point |
                |inner ℝ (P - S_C.center) (point c (-a))| ≤ (1 / 2 : ℝ) ∧
                  |inner ℝ (P - S_C.center) (point a c)| ≤ (1 / 2 : ℝ)} :=
          side_normal_southeast_carrier_rep S_C n a c hn hn_eq hunit
        have hsupport' : 1 ≤ c * X + a * Y := by
          dsimp [a, c]
          nlinarith
        by_cases hac : a ≤ c
        · let h : ℝ := (1 + a + c) / 2
          by_cases htop : h ≤ heightAboveXAxis S_C.center
          · have hcorner_area :
                1 ≤ ζ * X + γ * Y :=
              mixed_corner_horizontal_support_forces_area γ ζ X Y a c h
                hgamma_half
                (by simpa [ζ] using htop)
                hX_nonneg hY_nonneg hY_lt_one ha0 hac hunit rfl hsupport'
            have harea_ge : 1 ≤ η * X + β * Y := by
              have hid := mixed_area_eta_beta_eq_zeta_gamma β η γ ζ X Y rfl rfl
              rwa [hid]
            exact not_lt_of_ge harea_ge hDlt
          · by_cases hoblique :
              (1 / 2 : ℝ) ≤
                a * (xCoord S_C.center - (1 / 2 : ℝ)) +
                  c * (heightAboveXAxis S_C.center - (1 / 2 : ℝ))
            · have hcorner_area :
                  1 ≤ ζ * X + γ * Y :=
                mixed_corner_oblique_support_forces_area γ ζ X Y a c
                  hgamma_half hzeta_half hX_nonneg hY_nonneg hunit_dist hnarrow
                  hY_lt_one ha0 hac hunit
                  (by simpa [γ, ζ] using hoblique)
                  hsupport'
              have harea_ge : 1 ≤ η * X + β * Y := by
                have hid := mixed_area_eta_beta_eq_zeta_gamma β η γ ζ X Y rfl rfl
                rwa [hid]
              exact not_lt_of_ge harea_ge hDlt
            · by_cases hright : h ≤ xCoord S_C.center
              · have hcorner_area :
                    1 ≤ ζ * X + γ * Y :=
                  mixed_corner_vertical_coordinate_forces_area γ ζ X Y a c h
                    (by simpa [γ] using hright)
                    hzeta_half hX_nonneg hY_nonneg hunit_dist hnarrow
                    ha0 hc0 hunit rfl
                exact not_lt_of_ge hcorner_area hDlt_corner
              · by_cases hgamma_one : (1 : ℝ) ≤ γ
                · have hcorner_area :
                      1 ≤ ζ * X + γ * Y :=
                    mixed_corner_gamma_ge_one_forces_area γ ζ X Y
                      hgamma_one hzeta_half hX_nonneg hY_nonneg
                      hunit_dist hnarrow
                  exact not_lt_of_ge hcorner_area hDlt_corner
                · have hgamma_lt_one : γ < (1 : ℝ) := lt_of_not_ge hgamma_one
                  have hoblique_fail :
                      a * (xCoord S_C.center - (1 / 2 : ℝ)) +
                          c * (heightAboveXAxis S_C.center - (1 / 2 : ℝ)) < (1 / 2 : ℝ) :=
                    lt_of_not_ge hoblique
                  exact corner_ordered_no_right_or_oblique_clearance_contradiction
                    S_A S_C hA hAC hC a c ha0 hac hunit hcarrier
                    (by simpa [γ] using hgamma_lt_one)
                    hoblique_fail
        · have hca : c < a := lt_of_not_ge hac
          let h : ℝ := (1 + a + c) / 2
          by_cases htop : h ≤ heightAboveXAxis S_C.center
          · by_cases hright : h ≤ xCoord S_C.center
            · have hcorner_area :
                  1 ≤ ζ * X + γ * Y :=
                mixed_corner_vertical_coordinate_forces_area γ ζ X Y a c h
                  (by simpa [γ] using hright)
                  hzeta_half hX_nonneg hY_nonneg hunit_dist hnarrow
                  ha0 hc0 hunit rfl
              exact not_lt_of_ge hcorner_area hDlt_corner
            · by_cases hgamma_one : (1 : ℝ) ≤ γ
              · have hcorner_area :
                    1 ≤ ζ * X + γ * Y :=
                  mixed_corner_gamma_ge_one_forces_area γ ζ X Y
                    hgamma_one hzeta_half hX_nonneg hY_nonneg
                    hunit_dist hnarrow
                exact not_lt_of_ge hcorner_area hDlt_corner
              · by_cases hX_half : (1 / 2 : ℝ) ≤ X
                · have hend : 1 ≤ h * X + Y / 2 :=
                    mixed_steep_corner_top_large_X_endpoint X Y a c h
                      hX_half hY_nonneg hc0 hca hunit rfl hsupport'
                  have hX0 : 0 ≤ X := by
                    simpa [X, β, γ] using hX_nonneg
                  have hζX : h * X ≤ ζ * X := by
                    exact mul_le_mul_of_nonneg_right (by simpa [ζ] using htop) hX0
                  have hγY : Y / 2 ≤ γ * Y := by
                    calc
                      Y / 2 = (1 / 2 : ℝ) * Y := by ring
                      _ ≤ γ * Y := mul_le_mul_of_nonneg_right hgamma_half hY_nonneg
                  linarith
                · exact corner_steep_top_small_X_midpoint_support_contradiction
                    S_A S_B S_C hA hAB hBC hC hBsupport_exists
                    a c h hc0 hca hunit rfl hcarrier
                    (by simpa [ζ] using htop)
                    (by simpa [γ] using lt_of_not_ge hright)
                    (by simpa [γ] using lt_of_not_ge hgamma_one)
                    (by simpa [X, β, γ] using lt_of_not_ge hX_half)
                    (by simpa [Y, η, ζ] using hY_lt_one)
                    (by simpa [X, β, γ] using hX_nonneg)
                    (by simpa [Y, η, ζ] using hY_nonneg)
                    (by simpa [X, Y, β, η, γ, ζ] using hunit_dist)
                    (by simpa [X, Y, β, η, γ, ζ] using hnarrow)
                    (by simpa [X, Y, β, η, γ, ζ] using hDlt_corner)
                    (by simpa [X, Y, β, η, γ, ζ] using hsupport')
          · have htop_fail : heightAboveXAxis S_C.center < h := lt_of_not_ge htop
            by_cases hoblique :
                (1 / 2 : ℝ) ≤
                  a * (xCoord S_C.center - (1 / 2 : ℝ)) +
                    c * (heightAboveXAxis S_C.center - (1 / 2 : ℝ))
            · by_cases hright : h ≤ xCoord S_C.center
              · have hcorner_area :
                    1 ≤ ζ * X + γ * Y :=
                  mixed_corner_vertical_coordinate_forces_area γ ζ X Y a c h
                    (by simpa [γ] using hright)
                    hzeta_half hX_nonneg hY_nonneg hunit_dist hnarrow
                    ha0 hc0 hunit rfl
                exact not_lt_of_ge hcorner_area hDlt_corner
              · by_cases hgamma_one : (1 : ℝ) ≤ γ
                · have hcorner_area :
                      1 ≤ ζ * X + γ * Y :=
                    mixed_corner_gamma_ge_one_forces_area γ ζ X Y
                      hgamma_one hzeta_half hX_nonneg hY_nonneg
                      hunit_dist hnarrow
                  exact not_lt_of_ge hcorner_area hDlt_corner
                · have hcorner_area :
                      1 ≤ ζ * X + γ * Y :=
                    mixed_steep_corner_oblique_support_forces_area γ ζ X Y a c h
                      hgamma_half hzeta_half hX_nonneg hY_nonneg
                      hunit_dist hnarrow hY_lt_one hc0 hca hunit rfl
                      (by simpa [ζ] using htop_fail)
                      (by simpa [γ, ζ] using hoblique)
                      hsupport'
                  exact not_lt_of_ge hcorner_area hDlt_corner
            · have hoblique_fail :
                  a * (xCoord S_C.center - (1 / 2 : ℝ)) +
                      c * (heightAboveXAxis S_C.center - (1 / 2 : ℝ)) < (1 / 2 : ℝ) :=
                lt_of_not_ge hoblique
              exact corner_steep_no_top_or_oblique_clearance_contradiction
                S_A S_C hA hAC hC a c
                (lt_of_le_of_lt hc0 hca) (by simpa [c] using hnx_pos) hca hunit hcarrier
                (by simpa [h] using htop_fail)
                hoblique_fail

end CenterAreaLemma
