import CenterAreaLemma.Algebra.LargeVerticalCornerSteep
import CenterAreaLemma.Traps.LocalLargeVerticalAxis
import CenterAreaLemma.Traps.LocalLargeVerticalNWNEObliqueScalar
import CenterAreaLemma.Traps.LocalPrepared
import CenterAreaLemma.Traps.LocalFrame
import CenterAreaLemma.Traps.MixedSideCorner

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

/-- In the steep southeast corner-support branch, top clearance is incompatible
with the large-vertical center facts: it forces the corner determinant lower
bound past one. -/
theorem rightLower_neCorner_corner_steep_top_large_vertical_contradiction
    (B C : Point)
    (hdist : 1 ≤ dist B C)
    (hnonobtuse : NonObtuseTriangle origin B C)
    (hpos : 0 < signedDoubleArea origin B C)
    (harea : triangleArea origin B C < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf B)
    (hC : NECornerRegion C)
    (a c h : ℝ)
    (hc0 : 0 ≤ c)
    (hc_pos : 0 < c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hh : h = (1 + a + c) / 2)
    (htop : h ≤ heightAboveXAxis C) :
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
    ⟨hβ, _hη_low, hη0, _hγ_half, _hζ_half, _hcorner,
      hX_nonneg, hY_nonneg, _hunit_dist, _hDlt_beta, hDlt_corner,
      hnarrow, _hY_gt, _hX_lt, _hendpoint⟩
  have ha_pos : 0 < a := lt_of_le_of_lt hc0 hca
  have hsum_sq_gt_one : (1 : ℝ) < (a + c) ^ 2 := by
    nlinarith [hunit, mul_pos ha_pos hc_pos]
  have hsum_gt_one : (1 : ℝ) < a + c := by
    by_contra hnot
    have hsum_le_one : a + c ≤ (1 : ℝ) := le_of_not_gt hnot
    have habs_le_one : |a + c| ≤ (1 : ℝ) :=
      abs_le.mpr ⟨by linarith, hsum_le_one⟩
    have habs_le_abs_one : |a + c| ≤ |(1 : ℝ)| := by
      simpa using habs_le_one
    have hsq_le_one : (a + c) ^ 2 ≤ (1 : ℝ) ^ 2 :=
      sq_le_sq.mpr habs_le_abs_one
    nlinarith
  have h_gt_one : (1 : ℝ) < h := by
    rw [hh]
    linarith
  have hζ_ge_h : h ≤ ζ := by
    simpa [ζ] using htop
  have hY_ge_ζ : ζ ≤ Y := by
    dsimp [Y, ζ, η]
    linarith
  have hY_ge_h : h ≤ Y := le_trans hζ_ge_h hY_ge_ζ
  have hγ_lower : 1 - X ≤ γ := by
    dsimp [X, β, γ]
    linarith
  have hX_bound : X < 1 - Y / 2 := by
    dsimp [X, Y, β, η, γ, ζ] at hnarrow ⊢
    linarith
  have hY_minus_h_nonneg : 0 ≤ Y - h := by linarith
  have hmul :
      X * (Y - h) ≤ (1 - Y / 2) * (Y - h) :=
    mul_le_mul_of_nonneg_right (le_of_lt hX_bound) hY_minus_h_nonneg
  have hcore : (1 : ℝ) < h * X + (1 - X) * Y := by
    nlinarith [hmul, mul_nonneg hY_nonneg hY_minus_h_nonneg]
  have hζX : h * X ≤ ζ * X :=
    mul_le_mul_of_nonneg_right hζ_ge_h hX_nonneg
  have hγY : (1 - X) * Y ≤ γ * Y :=
    mul_le_mul_of_nonneg_right hγ_lower hY_nonneg
  have hcorner_area : (1 : ℝ) < ζ * X + γ * Y := by
    nlinarith
  have hnot : ¬ ζ * X + γ * Y < (1 : ℝ) := not_lt_of_ge (le_of_lt hcorner_area)
  exact hnot hDlt_corner

/-- Ordered southeast corner-support branch in the large-vertical subcase.

This is the same clearance split as the ordered small-vertical branch; it does
not use the vertical-size hypothesis. -/
theorem actual_rightLower_neCorner_corner_large_vertical_southeast_ordered_support_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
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
    (hsupport :
      (1 : ℝ) ≤ c * (xCoord S_B.center - xCoord S_C.center) +
        a * (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center)) :
    False := by
  let h : ℝ := (1 + a + c) / 2
  by_cases htop : h ≤ heightAboveXAxis S_C.center
  · exact rightLower_neCorner_corner_horizontal_support_contradiction
      S_B.center S_C.center
      (disjoint_unit_squares_center_distance_ge_one S_B S_C hdisj.2.2)
      hnonobtuse hpos harea hB hC a c h ha0 hac hunit rfl htop hsupport
  · by_cases hoblique :
      (1 / 2 : ℝ) ≤
        a * (xCoord S_C.center - (1 / 2 : ℝ)) +
          c * (heightAboveXAxis S_C.center - (1 / 2 : ℝ))
    · exact rightLower_neCorner_corner_ordered_oblique_support_contradiction
        S_B.center S_C.center
        (disjoint_unit_squares_center_distance_ge_one S_B S_C hdisj.2.2)
        hnonobtuse hpos harea hB hC a c ha0 hac hunit hoblique hsupport
    · by_cases hright : h ≤ xCoord S_C.center
      · have hc0 : 0 ≤ c := le_trans ha0 hac
        exact rightLower_neCorner_corner_vertical_coordinate_contradiction
          S_B.center S_C.center
          (disjoint_unit_squares_center_distance_ge_one S_B S_C hdisj.2.2)
          hnonobtuse hpos harea hB hC a c h ha0 hc0 hunit rfl hright
      · by_cases hgamma_one : (1 : ℝ) ≤ xCoord S_C.center
        · exact rightLower_neCorner_corner_gamma_ge_one_contradiction
            S_B.center S_C.center
            (disjoint_unit_squares_center_distance_ge_one S_B S_C hdisj.2.2)
            hnonobtuse hpos harea hB hC hgamma_one
        · have hgamma_lt_one : xCoord S_C.center < (1 : ℝ) :=
            lt_of_not_ge hgamma_one
          have hoblique_fail :
              a * (xCoord S_C.center - (1 / 2 : ℝ)) +
                  c * (heightAboveXAxis S_C.center - (1 / 2 : ℝ)) <
                (1 / 2 : ℝ) :=
            lt_of_not_ge hoblique
          exact corner_ordered_no_right_or_oblique_clearance_contradiction
            S_A S_C hA hdisj.2.1 hC a c ha0 hac hunit hcarrier
            hgamma_lt_one hoblique_fail

/-- Absence of a support side for `S` in the direction of `T` bounds every
side-normal projection strictly below one in absolute value. -/
theorem no_support_side_normal_abs_inner_lt_one
    (S T : UnitSquare)
    (hno_support :
      ¬ ∃ n : Point,
        IsSideNormalOf S n ∧ 0 ≤ inner ℝ (T.center - S.center) n ∧
          (1 : ℝ) ≤ inner ℝ (T.center - S.center) n)
    (m : Point)
    (hm : IsSideNormalOf S m) :
    |inner ℝ (T.center - S.center) m| < (1 : ℝ) := by
  by_cases hface : 0 ≤ inner ℝ (T.center - S.center) m
  · have hlt : inner ℝ (T.center - S.center) m < (1 : ℝ) := by
      by_contra hnot
      exact hno_support ⟨m, hm, hface, le_of_not_gt hnot⟩
    rwa [abs_of_nonneg hface]
  · have hnonpos : inner ℝ (T.center - S.center) m ≤ 0 := le_of_not_ge hface
    have hface_neg : 0 ≤ inner ℝ (T.center - S.center) (-m) := by
      simpa [inner_neg_right] using neg_nonneg.mpr hnonpos
    have hm_neg : IsSideNormalOf S (-m) := isSideNormalOf_neg S m hm
    have hlt_neg : inner ℝ (T.center - S.center) (-m) < (1 : ℝ) := by
      by_contra hnot
      exact hno_support ⟨-m, hm_neg, hface_neg, le_of_not_gt hnot⟩
    rw [abs_of_nonpos hnonpos]
    simpa [inner_neg_right] using hlt_neg

/-- A unit vector has `ℓ¹` coordinate norm at least one in any orthonormal
coordinate frame. -/
theorem orthonormal_l1_projection_ge_one
    (e f m : Point)
    (he_norm : ‖e‖ = (1 : ℝ))
    (hf_norm : ‖f‖ = (1 : ℝ))
    (hef : inner ℝ e f = 0)
    (hm_norm : ‖m‖ = (1 : ℝ)) :
    (1 : ℝ) ≤ |inner ℝ m e| + |inner ℝ m f| := by
  have hparse := orthonormalPair_inner_sq_sum e f m he_norm hf_norm hef
  have hsq_sum :
      |inner ℝ m e| ^ 2 + |inner ℝ m f| ^ 2 = 1 := by
    rw [sq_abs, sq_abs]
    simpa [hm_norm, real_inner_comm] using hparse
  have hnonneg : 0 ≤ |inner ℝ m e| + |inner ℝ m f| := by positivity
  have hsquare_ge :
      (1 : ℝ) ^ 2 ≤ (|inner ℝ m e| + |inner ℝ m f|) ^ 2 := by
    nlinarith [mul_nonneg (abs_nonneg (inner ℝ m e))
      (abs_nonneg (inner ℝ m f))]
  exact (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hnonneg).1 hsquare_ge

/-- First `S_C`-axis SAT branch in the steep southeast no-top/oblique
large-vertical residual. -/
theorem actual_rightLower_neCorner_corner_large_vertical_southeast_steep_oblique_first_sat_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (a c : ℝ)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hc_pos : 0 < c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hsupport :
      (1 : ℝ) ≤ c * (xCoord S_B.center - xCoord S_C.center) +
        a * (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center))
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center)
    (htop_fail :
      heightAboveXAxis S_C.center < (1 + a + c) / 2)
    (hoblique :
      (1 / 2 : ℝ) ≤
        a * (xCoord S_C.center - (1 / 2 : ℝ)) +
          c * (heightAboveXAxis S_C.center - (1 / 2 : ℝ)))
    (e f : Point)
    (he_norm : ‖e‖ = (1 : ℝ))
    (hf_norm : ‖f‖ = (1 : ℝ))
    (hef : inner ℝ e f = 0)
    (he_abs_lt : |inner ℝ (S_C.center - S_B.center) e| < (1 : ℝ))
    (hf_abs_lt : |inner ℝ (S_C.center - S_B.center) f| < (1 : ℝ))
    (hsep :
      (|inner ℝ (point c (-a)) e| + |inner ℝ (point c (-a)) f|) / 2 +
          (1 / 2 : ℝ) ≤
        |inner ℝ (S_C.center - S_B.center) (point c (-a))|) :
    False := by
  let β : ℝ := xCoord S_B.center
  let η : ℝ := heightAboveXAxis S_B.center
  let γ : ℝ := xCoord S_C.center
  let ζ : ℝ := heightAboveXAxis S_C.center
  let X : ℝ := β - γ
  let Y : ℝ := ζ - η
  let U : ℝ := γ - (1 / 2 : ℝ)
  let V : ℝ := ζ - (1 / 2 : ℝ)
  let d : Point := S_C.center - S_B.center
  let nC : Point := point c (-a)
  have hdist : 1 ≤ dist S_B.center S_C.center :=
    disjoint_unit_squares_center_distance_ge_one S_B S_C hdisj.2.2
  have hfacts :=
    rightLower_neCorner_center_facts S_B.center S_C.center hdist hnonobtuse
      hpos harea hB hC
  rcases hfacts with
    ⟨hβ, hη_lower, _hη0, hγ_half, hζ_half, _hcorner,
      hX_nonneg, _hY_nonneg, _hunit_dist, _hDlt_beta, hDlt_corner,
      _hnarrow, _hY_gt, _hX_lt, _hendpoint⟩
  have hU0 : 0 ≤ U := by dsimp [U, γ]; linarith
  have hV0 : 0 ≤ V := by dsimp [V, ζ]; linarith
  have hbeta' : (1 / 2 : ℝ) ≤ U + X := by
    dsimp [U, X, β, γ]
    linarith
  have heta_low' : Y ≤ V + 1 := by
    dsimp [Y, V, ζ, η]
    linarith
  have hsupport' : (1 : ℝ) ≤ c * X + a * Y := by
    simpa [X, Y, β, η, γ, ζ] using hsupport
  have htop_fail' : V < (a + c) / 2 := by
    dsimp [V, ζ]
    linarith
  have hoblique' : (1 / 2 : ℝ) ≤ a * U + c * V := by
    simpa [U, V, γ, ζ] using hoblique
  have hD' :
      (V + (1 / 2 : ℝ)) * X + (U + (1 / 2 : ℝ)) * Y < 1 := by
    simpa [U, V, X, Y, β, η, γ, ζ] using hDlt_corner
  have hsq_lt :
      X ^ 2 + Y ^ 2 < (5 / 4 : ℝ) :=
    southeast_steep_oblique_center_sq_lt_five_fourths X Y U V a c
      hX_nonneg (by simpa [Y, η, ζ] using hY_large) hU0 hV0 hbeta'
      heta_low' hc0 hc_pos hca hunit hsupport' htop_fail' hoblique' hD'
  have hnC_norm : ‖nC‖ = (1 : ℝ) := by
    have hsq : ‖nC‖ ^ 2 = (1 : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simpa [nC, point, add_comm] using hunit
    have hsq' : ‖nC‖ ^ 2 = (1 : ℝ) ^ 2 := by
      simpa using hsq
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp hsq'
  let A : ℝ := |inner ℝ nC e|
  let B : ℝ := |inner ℝ nC f|
  let Ue : ℝ := |inner ℝ d e|
  let Vf : ℝ := |inner ℝ d f|
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hAB_unit : A ^ 2 + B ^ 2 = 1 := by
    have hparse := orthonormalPair_inner_sq_sum e f nC he_norm hf_norm hef
    dsimp [A, B]
    rw [sq_abs, sq_abs]
    simpa [hnC_norm, real_inner_comm] using hparse
  have hUe_lt_one : Ue < 1 := by
    simpa [Ue, d] using he_abs_lt
  have hVf_lt_one : Vf < 1 := by
    simpa [Vf, d] using hf_abs_lt
  have hUV_sq_lt : Ue ^ 2 + Vf ^ 2 < (5 / 4 : ℝ) := by
    have hparse := orthonormalPair_inner_sq_sum e f d he_norm hf_norm hef
    have hnorm_sq : ‖d‖ ^ 2 = X ^ 2 + Y ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      dsimp [d, X, Y, β, η, γ, ζ]
      simp [xCoord, heightAboveXAxis, Fin.sum_univ_two]
      ring
    dsimp [Ue, Vf]
    rw [sq_abs, sq_abs]
    have hparse' : inner ℝ d e ^ 2 + inner ℝ d f ^ 2 = ‖d‖ ^ 2 := by
      simpa [real_inner_comm] using hparse
    rw [hparse', hnorm_sq]
    exact hsq_lt
  have hmargin :
      A * Ue + B * Vf < (A + B) / 2 + (1 / 2 : ℝ) :=
    two_coord_support_margin_lt A B Ue Vf hA0 hB0 hAB_unit
      hUe_lt_one hVf_lt_one hUV_sq_lt
  have hdot :
      inner ℝ d nC = inner ℝ d e * inner ℝ nC e +
        inner ℝ d f * inner ℝ nC f := by
    rw [orthonormalPair_inner_eq_sum e f d nC he_norm hf_norm hef]
    simp [real_inner_comm]
  have habs_dot_le : |inner ℝ d nC| ≤ A * Ue + B * Vf := by
    rw [hdot]
    calc
      |inner ℝ d e * inner ℝ nC e + inner ℝ d f * inner ℝ nC f|
          ≤ |inner ℝ d e * inner ℝ nC e| +
              |inner ℝ d f * inner ℝ nC f| := abs_add_le _ _
      _ = A * Ue + B * Vf := by
        dsimp [A, B, Ue, Vf]
        rw [abs_mul, abs_mul]
        ring
  have hsep' : (A + B) / 2 + (1 / 2 : ℝ) ≤ |inner ℝ d nC| := by
    simpa [A, B, d, nC] using hsep
  linarith

/-- Second `S_C`-axis SAT branch in the steep southeast no-top/oblique
large-vertical residual. -/
theorem actual_rightLower_neCorner_corner_large_vertical_southeast_steep_oblique_second_sat_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (a c : ℝ)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hc_pos : 0 < c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hsupport :
      (1 : ℝ) ≤ c * (xCoord S_B.center - xCoord S_C.center) +
        a * (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center))
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center)
    (htop_fail :
      heightAboveXAxis S_C.center < (1 + a + c) / 2)
    (hoblique :
      (1 / 2 : ℝ) ≤
        a * (xCoord S_C.center - (1 / 2 : ℝ)) +
          c * (heightAboveXAxis S_C.center - (1 / 2 : ℝ)))
    (e f : Point)
    (he_norm : ‖e‖ = (1 : ℝ))
    (hf_norm : ‖f‖ = (1 : ℝ))
    (hef : inner ℝ e f = 0)
    (he_abs_lt : |inner ℝ (S_C.center - S_B.center) e| < (1 : ℝ))
    (hf_abs_lt : |inner ℝ (S_C.center - S_B.center) f| < (1 : ℝ))
    (hsep :
      (|inner ℝ (point a c) e| + |inner ℝ (point a c) f|) / 2 +
          (1 / 2 : ℝ) ≤
        |inner ℝ (S_C.center - S_B.center) (point a c)|) :
    False := by
  let β : ℝ := xCoord S_B.center
  let η : ℝ := heightAboveXAxis S_B.center
  let γ : ℝ := xCoord S_C.center
  let ζ : ℝ := heightAboveXAxis S_C.center
  let X : ℝ := β - γ
  let Y : ℝ := ζ - η
  let U : ℝ := γ - (1 / 2 : ℝ)
  let V : ℝ := ζ - (1 / 2 : ℝ)
  let d : Point := S_C.center - S_B.center
  let mC : Point := point a c
  have hdist : 1 ≤ dist S_B.center S_C.center :=
    disjoint_unit_squares_center_distance_ge_one S_B S_C hdisj.2.2
  have hfacts :=
    rightLower_neCorner_center_facts S_B.center S_C.center hdist hnonobtuse
      hpos harea hB hC
  rcases hfacts with
    ⟨hβ, hη_lower, _hη0, hγ_half, hζ_half, _hcorner,
      hX_nonneg, _hY_nonneg, _hunit_dist, _hDlt_beta, hDlt_corner,
      _hnarrow, _hY_gt, _hX_lt, _hendpoint⟩
  have hU0 : 0 ≤ U := by dsimp [U, γ]; linarith
  have hV0 : 0 ≤ V := by dsimp [V, ζ]; linarith
  have hbeta' : (1 / 2 : ℝ) ≤ U + X := by
    dsimp [U, X, β, γ]
    linarith
  have heta_low' : Y ≤ V + 1 := by
    dsimp [Y, V, ζ, η]
    linarith
  have hsupport' : (1 : ℝ) ≤ c * X + a * Y := by
    simpa [X, Y, β, η, γ, ζ] using hsupport
  have htop_fail' : V < (a + c) / 2 := by
    dsimp [V, ζ]
    linarith
  have hoblique' : (1 / 2 : ℝ) ≤ a * U + c * V := by
    simpa [U, V, γ, ζ] using hoblique
  have hD' :
      (V + (1 / 2 : ℝ)) * X + (U + (1 / 2 : ℝ)) * Y < 1 := by
    simpa [U, V, X, Y, β, η, γ, ζ] using hDlt_corner
  have hsq_lt :
      X ^ 2 + Y ^ 2 < (5 / 4 : ℝ) :=
    southeast_steep_oblique_center_sq_lt_five_fourths X Y U V a c
      hX_nonneg (by simpa [Y, η, ζ] using hY_large) hU0 hV0 hbeta'
      heta_low' hc0 hc_pos hca hunit hsupport' htop_fail' hoblique' hD'
  have hmC_norm : ‖mC‖ = (1 : ℝ) := by
    have hsq : ‖mC‖ ^ 2 = (1 : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simpa [mC, point] using hunit
    have hsq' : ‖mC‖ ^ 2 = (1 : ℝ) ^ 2 := by
      simpa using hsq
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp hsq'
  let A : ℝ := |inner ℝ mC e|
  let B : ℝ := |inner ℝ mC f|
  let Ue : ℝ := |inner ℝ d e|
  let Vf : ℝ := |inner ℝ d f|
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hAB_unit : A ^ 2 + B ^ 2 = 1 := by
    have hparse := orthonormalPair_inner_sq_sum e f mC he_norm hf_norm hef
    dsimp [A, B]
    rw [sq_abs, sq_abs]
    simpa [hmC_norm, real_inner_comm] using hparse
  have hUe_lt_one : Ue < 1 := by
    simpa [Ue, d] using he_abs_lt
  have hVf_lt_one : Vf < 1 := by
    simpa [Vf, d] using hf_abs_lt
  have hUV_sq_lt : Ue ^ 2 + Vf ^ 2 < (5 / 4 : ℝ) := by
    have hparse := orthonormalPair_inner_sq_sum e f d he_norm hf_norm hef
    have hnorm_sq : ‖d‖ ^ 2 = X ^ 2 + Y ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      dsimp [d, X, Y, β, η, γ, ζ]
      simp [xCoord, heightAboveXAxis, Fin.sum_univ_two]
      ring
    dsimp [Ue, Vf]
    rw [sq_abs, sq_abs]
    have hparse' : inner ℝ d e ^ 2 + inner ℝ d f ^ 2 = ‖d‖ ^ 2 := by
      simpa [real_inner_comm] using hparse
    rw [hparse', hnorm_sq]
    exact hsq_lt
  have hmargin :
      A * Ue + B * Vf < (A + B) / 2 + (1 / 2 : ℝ) :=
    two_coord_support_margin_lt A B Ue Vf hA0 hB0 hAB_unit
      hUe_lt_one hVf_lt_one hUV_sq_lt
  have hdot :
      inner ℝ d mC = inner ℝ d e * inner ℝ mC e +
        inner ℝ d f * inner ℝ mC f := by
    rw [orthonormalPair_inner_eq_sum e f d mC he_norm hf_norm hef]
    simp [real_inner_comm]
  have habs_dot_le : |inner ℝ d mC| ≤ A * Ue + B * Vf := by
    rw [hdot]
    calc
      |inner ℝ d e * inner ℝ mC e + inner ℝ d f * inner ℝ mC f|
          ≤ |inner ℝ d e * inner ℝ mC e| +
              |inner ℝ d f * inner ℝ mC f| := abs_add_le _ _
      _ = A * Ue + B * Vf := by
        dsimp [A, B, Ue, Vf]
        rw [abs_mul, abs_mul]
        ring
  have hsep' : (A + B) / 2 + (1 / 2 : ℝ) ≤ |inner ℝ d mC| := by
    simpa [A, B, d, mC] using hsep
  linarith

/-- Steep southeast corner-support branch after top clearance fails but the
northeast oblique fixed-square clearance holds.  This is the remaining
large-vertical steep southeast obligation; scalar center facts alone are
insufficient, so the proof must use the concrete `S_B` square together with
absence of `S_B` support. -/
theorem actual_rightLower_neCorner_corner_large_vertical_southeast_steep_oblique_support_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (hno_Bsupport :
      ¬ ∃ n : Point,
        IsSideNormalOf S_B n ∧ 0 ≤ inner ℝ (S_C.center - S_B.center) n ∧
          (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) n)
    (a c : ℝ)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hc_pos : 0 < c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hcarrier :
      S_C.carrier =
        {P : Point |
          |inner ℝ (P - S_C.center) (point c (-a))| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_C.center) (point a c)| ≤ (1 / 2 : ℝ)})
    (hsupport :
      (1 : ℝ) ≤ c * (xCoord S_B.center - xCoord S_C.center) +
        a * (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center))
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center)
    (htop_fail :
      heightAboveXAxis S_C.center < (1 + a + c) / 2)
    (hoblique :
      (1 / 2 : ℝ) ≤
        a * (xCoord S_C.center - (1 / 2 : ℝ)) +
          c * (heightAboveXAxis S_C.center - (1 / 2 : ℝ))) :
    False := by
  let nC : Point := point c (-a)
  let mC : Point := point a c
  have hnC_norm : ‖nC‖ = (1 : ℝ) := by
    have hsq : ‖nC‖ ^ 2 = (1 : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simpa [nC, point, add_comm] using hunit
    have hn : 0 ≤ ‖nC‖ := norm_nonneg _
    nlinarith
  have hmC_norm : ‖mC‖ = (1 : ℝ) := by
    have hsq : ‖mC‖ ^ 2 = (1 : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simpa [mC, point] using hunit
    have hn : 0 ≤ ‖mC‖ := norm_nonneg _
    nlinarith
  have hC_orth : inner ℝ nC mC = 0 := by
    simp [nC, mC, point, real_inner_eq_re_inner, PiLp.inner_apply,
      Fin.sum_univ_two]
    ring
  rcases S_B.isUnitSquare with ⟨e, f, he_norm, hf_norm, hef, hcarrierB⟩
  have hsep :=
    unit_square_disjoint_separating_axis
      S_B S_C e f nC mC he_norm hf_norm hef hcarrierB
      hnC_norm hmC_norm hC_orth hcarrier hdisj.2.2
  have hside_e : IsSideNormalOf S_B e :=
    ⟨e, f, he_norm, hf_norm, hef, hcarrierB, Or.inl rfl⟩
  have hside_f : IsSideNormalOf S_B f :=
    ⟨e, f, he_norm, hf_norm, hef, hcarrierB, Or.inr (Or.inr (Or.inl rfl))⟩
  have he_abs_lt :
      |inner ℝ (S_C.center - S_B.center) e| < (1 : ℝ) :=
    no_support_side_normal_abs_inner_lt_one S_B S_C hno_Bsupport e hside_e
  have hf_abs_lt :
      |inner ℝ (S_C.center - S_B.center) f| < (1 : ℝ) :=
    no_support_side_normal_abs_inner_lt_one S_B S_C hno_Bsupport f hside_f
  have he_threshold_ge :
      (1 : ℝ) ≤
        (1 / 2 : ℝ) + (|inner ℝ nC e| + |inner ℝ mC e|) / 2 := by
    have hl1 :=
      orthonormal_l1_projection_ge_one nC mC e hnC_norm hmC_norm hC_orth
        he_norm
    have hl1' : (1 : ℝ) ≤ |inner ℝ nC e| + |inner ℝ mC e| := by
      simpa [real_inner_comm] using hl1
    nlinarith
  have hf_threshold_ge :
      (1 : ℝ) ≤
        (1 / 2 : ℝ) + (|inner ℝ nC f| + |inner ℝ mC f|) / 2 := by
    have hl1 :=
      orthonormal_l1_projection_ge_one nC mC f hnC_norm hmC_norm hC_orth
        hf_norm
    have hl1' : (1 : ℝ) ≤ |inner ℝ nC f| + |inner ℝ mC f| := by
      simpa [real_inner_comm] using hl1
    nlinarith
  rcases hsep with hsep1 | hrest
  · exact
      actual_rightLower_neCorner_corner_large_vertical_southeast_steep_oblique_first_sat_contradiction
        S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
        a c ha0 hc0 hc_pos hca hunit hsupport hY_large htop_fail hoblique
        e f he_norm hf_norm hef he_abs_lt hf_abs_lt (by simpa [nC] using hsep1)
  · rcases hrest with hsep2 | hrest
    · exact
        actual_rightLower_neCorner_corner_large_vertical_southeast_steep_oblique_second_sat_contradiction
          S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
          a c ha0 hc0 hc_pos hca hunit hsupport hY_large htop_fail hoblique
          e f he_norm hf_norm hef he_abs_lt hf_abs_lt (by simpa [mC] using hsep2)
    · rcases hrest with hsep3 | hsep4
      · have hlt :
            |inner ℝ (S_C.center - S_B.center) e| <
              (1 / 2 : ℝ) + (|inner ℝ nC e| + |inner ℝ mC e|) / 2 := by
          exact lt_of_lt_of_le he_abs_lt he_threshold_ge
        exact not_le_of_gt hlt hsep3
      · have hlt :
            |inner ℝ (S_C.center - S_B.center) f| <
              (1 / 2 : ℝ) + (|inner ℝ nC f| + |inner ℝ mC f|) / 2 := by
          exact lt_of_lt_of_le hf_abs_lt hf_threshold_ge
        exact not_le_of_gt hlt hsep4

/-- Steep southeast corner-support branch in the large-vertical subcase. -/
theorem actual_rightLower_neCorner_corner_large_vertical_southeast_steep_support_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (hno_Bsupport :
      ¬ ∃ n : Point,
        IsSideNormalOf S_B n ∧ 0 ≤ inner ℝ (S_C.center - S_B.center) n ∧
          (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) n)
    (a c : ℝ)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hc_pos : 0 < c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hcarrier :
      S_C.carrier =
        {P : Point |
          |inner ℝ (P - S_C.center) (point c (-a))| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_C.center) (point a c)| ≤ (1 / 2 : ℝ)})
    (hsupport :
      (1 : ℝ) ≤ c * (xCoord S_B.center - xCoord S_C.center) +
        a * (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center))
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) :
    False := by
  let h : ℝ := (1 + a + c) / 2
  have hdist : 1 ≤ dist S_B.center S_C.center :=
    disjoint_unit_squares_center_distance_ge_one S_B S_C hdisj.2.2
  by_cases htop : h ≤ heightAboveXAxis S_C.center
  · exact rightLower_neCorner_corner_steep_top_large_vertical_contradiction
      S_B.center S_C.center hdist hnonobtuse hpos harea hB hC
      a c h hc0 hc_pos hca hunit rfl htop
  · have htop_fail : heightAboveXAxis S_C.center < h := lt_of_not_ge htop
    by_cases hoblique :
        (1 / 2 : ℝ) ≤
          a * (xCoord S_C.center - (1 / 2 : ℝ)) +
            c * (heightAboveXAxis S_C.center - (1 / 2 : ℝ))
    · exact
        actual_rightLower_neCorner_corner_large_vertical_southeast_steep_oblique_support_contradiction
          S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC hno_Bsupport
          a c ha0 hc0 hc_pos hca hunit hcarrier hsupport hY_large
          (by simpa [h] using htop_fail) hoblique
    · have hoblique_fail :
          a * (xCoord S_C.center - (1 / 2 : ℝ)) +
              c * (heightAboveXAxis S_C.center - (1 / 2 : ℝ)) < (1 / 2 : ℝ) :=
        lt_of_not_ge hoblique
      exact corner_steep_no_top_or_oblique_clearance_contradiction
        S_A S_C hA hdisj.2.1 hC a c
        (lt_of_le_of_lt hc0 hca) hc_pos hca hunit hcarrier
        (by simpa [h] using htop_fail)
        hoblique_fail

private theorem corner_large_vertical_neg_ne_oblique_support_scalar_contradiction
    (X Y U V r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_large : (1 : ℝ) ≤ Y)
    (hU_nonneg : 0 ≤ U)
    (hV_nonneg : 0 ≤ V)
    (hUX_lower : (1 / 2 : ℝ) ≤ U + X)
    (hcorner : (1 / 2 : ℝ) ^ 2 ≤ U ^ 2 + V ^ 2)
    (hDcorner : (V + (1 / 2 : ℝ)) * X + (U + (1 / 2 : ℝ)) * Y < 1)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hs_pos : 0 < s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hsupport : (1 : ℝ) ≤ -r * X + s * Y)
    (hoblique : (1 / 2 : ℝ) ≤ r * U + s * V) :
    False := by
  have hU_lt_half : U < (1 / 2 : ℝ) := by
    have hterm_nonneg : 0 ≤ (V + (1 / 2 : ℝ)) * X := by positivity
    have hUy_lt : (U + (1 / 2 : ℝ)) * Y < 1 := by nlinarith
    have hUhalf_nonneg : 0 ≤ U + (1 / 2 : ℝ) := by linarith
    have hUhalf_le : U + (1 / 2 : ℝ) ≤ (U + (1 / 2 : ℝ)) * Y := by
      simpa using mul_le_mul_of_nonneg_left hY_large hUhalf_nonneg
    nlinarith
  have hV_lt_half : V < (1 / 2 : ℝ) := by
    by_contra hnot
    have hV_ge : (1 / 2 : ℝ) ≤ V := le_of_not_gt hnot
    have hfactor_ge_one : (1 : ℝ) ≤ V + (1 / 2 : ℝ) := by linarith
    have htermX : X ≤ (V + (1 / 2 : ℝ)) * X := by
      simpa using mul_le_mul_of_nonneg_right hfactor_ge_one hX_nonneg
    have hUhalf_nonneg : 0 ≤ U + (1 / 2 : ℝ) := by linarith
    have htermY : U + (1 / 2 : ℝ) ≤ (U + (1 / 2 : ℝ)) * Y := by
      simpa using mul_le_mul_of_nonneg_left hY_large hUhalf_nonneg
    nlinarith
  have hs_gt_Uhalf : U + (1 / 2 : ℝ) < s := by
    have hUhalf_pos : 0 < U + (1 / 2 : ℝ) := by linarith
    have hsupp' : 1 + r * X ≤ s * Y := by nlinarith
    have hleft_le :
        (U + (1 / 2 : ℝ)) * (1 + r * X) ≤
          (U + (1 / 2 : ℝ)) * (s * Y) :=
      mul_le_mul_of_nonneg_left hsupp' (le_of_lt hUhalf_pos)
    have hD_upper :
        (U + (1 / 2 : ℝ)) * Y < 1 - (V + (1 / 2 : ℝ)) * X := by
      nlinarith
    have hmiddle_lt :
        (U + (1 / 2 : ℝ)) * (s * Y) <
          s * (1 - (V + (1 / 2 : ℝ)) * X) := by
      have hmul := mul_lt_mul_of_pos_left hD_upper hs_pos
      nlinarith
    have hright_le : s * (1 - (V + (1 / 2 : ℝ)) * X) ≤ s := by
      have hVX_nonneg : 0 ≤ (V + (1 / 2 : ℝ)) * X := by positivity
      have hone_le : 1 - (V + (1 / 2 : ℝ)) * X ≤ 1 := by linarith
      simpa using mul_le_mul_of_nonneg_left hone_le hs0
    have hUhalf_le_left :
        U + (1 / 2 : ℝ) ≤ (U + (1 / 2 : ℝ)) * (1 + r * X) := by
      have hfactor_ge : 1 ≤ 1 + r * X := by
        have hmul_nonneg : 0 ≤ r * X := mul_nonneg hr0 hX_nonneg
        linarith
      simpa using mul_le_mul_of_nonneg_left hfactor_ge (le_of_lt hUhalf_pos)
    nlinarith
  have hX_lower : (1 / 2 : ℝ) - U ≤ X := by
    linarith
  have hcoef_nonneg :
      0 ≤ r * (U + (1 / 2 : ℝ)) + s * (V + (1 / 2 : ℝ)) := by
    positivity
  have hstrongX :
      U + (1 / 2 : ℝ) +
          X * (r * (U + (1 / 2 : ℝ)) + s * (V + (1 / 2 : ℝ))) <
        s := by
    have hsupp' : 1 + r * X ≤ s * Y := by nlinarith
    have hUhalf_pos : 0 < U + (1 / 2 : ℝ) := by linarith
    have hleft_le :
        (U + (1 / 2 : ℝ)) * (1 + r * X) ≤
          (U + (1 / 2 : ℝ)) * (s * Y) :=
      mul_le_mul_of_nonneg_left hsupp' (le_of_lt hUhalf_pos)
    have hD_upper :
        (U + (1 / 2 : ℝ)) * Y < 1 - (V + (1 / 2 : ℝ)) * X := by
      nlinarith
    have hmiddle_lt :
        (U + (1 / 2 : ℝ)) * (s * Y) <
          s * (1 - (V + (1 / 2 : ℝ)) * X) := by
      have hmul := mul_lt_mul_of_pos_left hD_upper hs_pos
      nlinarith
    nlinarith
  have hstrong :
      U + (1 / 2 : ℝ) +
          ((1 / 2 : ℝ) - U) *
            (r * (U + (1 / 2 : ℝ)) + s * (V + (1 / 2 : ℝ))) <
        s := by
    have hlower_mul :
        ((1 / 2 : ℝ) - U) *
            (r * (U + (1 / 2 : ℝ)) + s * (V + (1 / 2 : ℝ))) ≤
          X * (r * (U + (1 / 2 : ℝ)) + s * (V + (1 / 2 : ℝ))) :=
      mul_le_mul_of_nonneg_right hX_lower hcoef_nonneg
    nlinarith
  exact
    large_vertical_nonaxis_nw_ne_frame_oblique_two_support_angle_core
      U V r s hU_nonneg hV_nonneg hcorner hr0 hs0 hunit hoblique
      hU_lt_half hV_lt_half hstrong

/-- Corner-support branch where the supporting `S_C` normal is the negative of
a first-quadrant northeast-frame side normal. -/
theorem actual_rightLower_neCorner_corner_large_vertical_neg_ne_support_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (_hno_Bsupport :
      ¬ ∃ n : Point,
        IsSideNormalOf S_B n ∧ 0 ≤ inner ℝ (S_C.center - S_B.center) n ∧
          (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) n)
    (r s : ℝ)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hcarrier :
      S_C.carrier =
        {P : Point |
          |inner ℝ (P - S_C.center) (point r s)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_C.center) (point (-s) r)| ≤ (1 / 2 : ℝ)})
    (hsupport :
      (1 : ℝ) ≤
        -r * (xCoord S_B.center - xCoord S_C.center) +
          s * (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center))
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) :
    False := by
  have hdist : 1 ≤ dist S_B.center S_C.center :=
    disjoint_unit_squares_center_distance_ge_one S_B S_C hdisj.2.2
  have hclear :=
    fixed_disjoint_ordered_ne_corner_frame_has_clearance
      S_A S_C hA hdisj.2.1 hC r s hr0 hs0 hunit hcarrier
  rcases hclear with hright | hrest
  · exact rightLower_neCorner_firstQuadrant_right_clearance_contradiction
      S_B S_C hdisj.2.2 hnonobtuse hpos harea hB hC r s hr0 hs0 hunit
      hright
  · rcases hrest with htop | hoblique
    · exact rightLower_neCorner_firstQuadrant_top_clearance_contradiction
        S_B S_C hdisj.2.2 hnonobtuse hpos harea hB hC r s hr0 hs0 hunit htop
    · let β : ℝ := xCoord S_B.center
      let η : ℝ := heightAboveXAxis S_B.center
      let γ : ℝ := xCoord S_C.center
      let ζ : ℝ := heightAboveXAxis S_C.center
      let X : ℝ := β - γ
      let Y : ℝ := ζ - η
      let U : ℝ := γ - (1 / 2 : ℝ)
      let V : ℝ := ζ - (1 / 2 : ℝ)
      have hfacts :=
        rightLower_neCorner_center_facts S_B.center S_C.center hdist
          hnonobtuse hpos harea hB hC
      rcases hfacts with
        ⟨hβ, _hη_lower, _hη0, hγ_half, hζ_half, hcorner,
          hX_nonneg, _hY_nonneg, _hunit_dist, _hDlt_beta, hDlt_corner,
          _hnarrow, _hY_gt, _hX_lt, _hendpoint⟩
      have hU0 : 0 ≤ U := by dsimp [U, γ]; linarith
      have hV0 : 0 ≤ V := by dsimp [V, ζ]; linarith
      have hUX_lower : (1 / 2 : ℝ) ≤ U + X := by
        dsimp [U, X, β, γ]
        linarith
      have hcornerUV : (1 / 2 : ℝ) ^ 2 ≤ U ^ 2 + V ^ 2 := by
        simpa [U, V, γ, ζ] using hcorner
      have hDcorner :
          (V + (1 / 2 : ℝ)) * X + (U + (1 / 2 : ℝ)) * Y < 1 := by
        simpa [U, V, X, Y, β, η, γ, ζ] using hDlt_corner
      have hsupport' : (1 : ℝ) ≤ -r * X + s * Y := by
        simpa [X, Y, β, η, γ, ζ] using hsupport
      have hs_pos : 0 < s := by
        by_contra hnot
        have hs_nonpos : s ≤ 0 := le_of_not_gt hnot
        have hs_eq_zero : s = 0 := le_antisymm hs_nonpos hs0
        have hnonpos : -r * X + s * Y ≤ 0 := by
          rw [hs_eq_zero]
          have hrX_nonneg : 0 ≤ r * X := mul_nonneg hr0 hX_nonneg
          nlinarith
        linarith
      have hoblique' : (1 / 2 : ℝ) ≤ r * U + s * V := by
        simpa [U, V, γ, ζ] using hoblique
      exact
        corner_large_vertical_neg_ne_oblique_support_scalar_contradiction
          X Y U V r s hX_nonneg (by simpa [Y, η, ζ] using hY_large)
          hU0 hV0 hUX_lower hcornerUV hDcorner hr0 hs0 hs_pos hunit
          hsupport' hoblique'

/-- Remaining corner-support large-vertical obligation when the supporting
normal of `S_C` has negative vertical component. -/
theorem actual_rightLower_neCorner_corner_large_vertical_yneg_support_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (hno_Bsupport :
      ¬ ∃ n : Point,
        IsSideNormalOf S_B n ∧ 0 ≤ inner ℝ (S_C.center - S_B.center) n ∧
          (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) n)
    (n : Point)
    (hn : IsSideNormalOf S_C n)
    (hface : 0 ≤ inner ℝ (S_B.center - S_C.center) n)
    (hsupport : (1 : ℝ) ≤ inner ℝ (S_B.center - S_C.center) n)
    (hny_neg : heightAboveXAxis n < 0)
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) :
    False := by
  by_cases hnx_pos : 0 < xCoord n
  · let β : ℝ := xCoord S_B.center
    let η : ℝ := heightAboveXAxis S_B.center
    let γ : ℝ := xCoord S_C.center
    let ζ : ℝ := heightAboveXAxis S_C.center
    let X : ℝ := β - γ
    let Y : ℝ := ζ - η
    let c : ℝ := xCoord n
    let a : ℝ := -heightAboveXAxis n
    have hc0 : 0 ≤ c := by
      dsimp [c]
      exact le_of_lt hnx_pos
    have hc_pos : 0 < c := by
      dsimp [c]
      exact hnx_pos
    have ha0 : 0 ≤ a := by
      dsimp [a]
      linarith
    have hunit_n := isSideNormalOf_coord_sq_sum S_C n hn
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
    have hsupport' :
        (1 : ℝ) ≤ c * (xCoord S_B.center - xCoord S_C.center) +
          a * (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) := by
      have hinner := inner_sub_left_eq_coords S_C.center S_B.center n
      have hxdisp : xCoord S_B.center - xCoord S_C.center = X := by
        dsimp [X, β, γ]
      have hydisp :
          heightAboveXAxis S_B.center - heightAboveXAxis S_C.center = -Y := by
        dsimp [Y, η, ζ]
        ring
      rw [hinner, hxdisp, hydisp, hn_eq] at hsupport
      simp [point, xCoord, heightAboveXAxis] at hsupport
      dsimp [a, c, X, Y, β, η, γ, ζ] at hsupport ⊢
      nlinarith
    by_cases hac : a ≤ c
    · exact
        actual_rightLower_neCorner_corner_large_vertical_southeast_ordered_support_contradiction
          S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
          a c ha0 hac hunit hcarrier hsupport'
    · have hca : c < a := lt_of_not_ge hac
      exact
        actual_rightLower_neCorner_corner_large_vertical_southeast_steep_support_contradiction
          S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC hno_Bsupport
          a c ha0 hc0 hc_pos hca hunit hcarrier hsupport' hY_large
  · have hnx_nonpos : xCoord n ≤ 0 := le_of_not_gt hnx_pos
    let β : ℝ := xCoord S_B.center
    let η : ℝ := heightAboveXAxis S_B.center
    let γ : ℝ := xCoord S_C.center
    let ζ : ℝ := heightAboveXAxis S_C.center
    let X : ℝ := β - γ
    let Y : ℝ := ζ - η
    have hn_neg : IsSideNormalOf S_C (-n) :=
      isSideNormalOf_neg S_C n hn
    have hn_neg_norm : ‖-n‖ = (1 : ℝ) :=
      isSideNormalOf_norm_eq_one S_C (-n) hn_neg
    have hnx_neg_nonneg : 0 ≤ xCoord (-n) := by
      simp [xCoord]
      exact hnx_nonpos
    have hny_neg_nonneg : 0 ≤ heightAboveXAxis (-n) := by
      simp [heightAboveXAxis]
      exact le_of_lt hny_neg
    rcases first_quadrant_side_normal_has_ordered_corner_frame
        S_C (-n) hn_neg hnx_neg_nonneg hny_neg_nonneg hn_neg_norm with
      ⟨r, s, hr0, hs0, hunit, hn_neg_eq, hcarrier⟩
    have hx_n : xCoord n = -r := by
      have hx_neg : xCoord (-n) = -xCoord n := by
        simp [xCoord]
      have hx_frame : xCoord (-n) = r := by
        rw [hn_neg_eq]
        simp [xCoord, point]
      linarith
    have hy_n : heightAboveXAxis n = -s := by
      have hy_neg : heightAboveXAxis (-n) = -heightAboveXAxis n := by
        simp [heightAboveXAxis]
      have hy_frame : heightAboveXAxis (-n) = s := by
        rw [hn_neg_eq]
        simp [heightAboveXAxis, point]
      linarith
    have hsupport' :
        (1 : ℝ) ≤
          -r * (xCoord S_B.center - xCoord S_C.center) +
            s * (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) := by
      have hinner := inner_sub_left_eq_coords S_C.center S_B.center n
      have hxdisp : xCoord S_B.center - xCoord S_C.center = X := by
        dsimp [X, β, γ]
      have hydisp :
          heightAboveXAxis S_B.center - heightAboveXAxis S_C.center = -Y := by
        dsimp [Y, η, ζ]
        ring
      rw [hinner, hxdisp, hydisp, hx_n, hy_n] at hsupport
      dsimp [X, Y, β, η, γ, ζ] at hsupport ⊢
      nlinarith
    exact
      actual_rightLower_neCorner_corner_large_vertical_neg_ne_support_contradiction
        S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC hno_Bsupport
        r s hr0 hs0 hunit hcarrier hsupport' hY_large

/-- Remaining corner-support obligation in the large-vertical subcase.

Unlike the mixed side-strip proof, this case is not a pure center-coordinate
contradiction; it still needs the concrete support side of the corner square. -/
theorem actual_rightLower_neCorner_corner_large_vertical_support_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (hno_Bsupport :
      ¬ ∃ n : Point,
        IsSideNormalOf S_B n ∧ 0 ≤ inner ℝ (S_C.center - S_B.center) n ∧
          (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) n)
    (n : Point)
    (hn : IsSideNormalOf S_C n)
    (hface : 0 ≤ inner ℝ (S_B.center - S_C.center) n)
    (hsupport : (1 : ℝ) ≤ inner ℝ (S_B.center - S_C.center) n)
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) :
    False := by
  by_cases hny_nonneg : 0 ≤ heightAboveXAxis n
  · let β : ℝ := xCoord S_B.center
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
    have hunit_n := isSideNormalOf_coord_sq_sum S_C n hn
    have hnx_le_one : xCoord n ≤ 1 := by
      nlinarith [hunit_n, sq_nonneg (heightAboveXAxis n),
        sq_nonneg (xCoord n - 1)]
    have hsupport_coords :
        (1 : ℝ) ≤ X * xCoord n - Y * heightAboveXAxis n := by
      have hinner := inner_sub_left_eq_coords S_C.center S_B.center n
      have hxdisp : xCoord S_B.center - xCoord S_C.center = X := by
        dsimp [X, β, γ]
      have hydisp :
          heightAboveXAxis S_B.center - heightAboveXAxis S_C.center = -Y := by
        dsimp [Y, η, ζ]
        ring
      rw [hinner, hxdisp, hydisp] at hsupport
      nlinarith
    have hprojection_lt_one :
        X * xCoord n - Y * heightAboveXAxis n < 1 := by
      have hx_part : X * xCoord n ≤ X * 1 :=
        mul_le_mul_of_nonneg_left hnx_le_one hX_nonneg
      have hy_part_nonneg : 0 ≤ Y * heightAboveXAxis n :=
        mul_nonneg hY_nonneg hny_nonneg
      nlinarith
    linarith
  · have hny_neg : heightAboveXAxis n < 0 := lt_of_not_ge hny_nonneg
    exact actual_rightLower_neCorner_corner_large_vertical_yneg_support_contradiction
      S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC hno_Bsupport
      n hn hface hsupport hny_neg hY_large

end CenterAreaLemma
