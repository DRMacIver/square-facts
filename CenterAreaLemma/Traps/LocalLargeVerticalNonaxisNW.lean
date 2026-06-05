import CenterAreaLemma.Algebra.LargeVerticalSteep
import CenterAreaLemma.Algebra.LargeVerticalHighX
import CenterAreaLemma.Traps.LocalPrepared
import CenterAreaLemma.Traps.LocalFrame
import CenterAreaLemma.Traps.LocalLargeVerticalAxis
import CenterAreaLemma.Traps.LocalLargeVerticalNonaxisNE
import CenterAreaLemma.Traps.LocalOrdered
import CenterAreaLemma.Traps.LocalSteep

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

/-- Large-vertical steep northwest side-support branch after vertical clearance
of `S_B` from the fixed square. -/
theorem large_vertical_nonaxis_nw_steep_vertical_contact_support_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (a c h : ℝ)
    (ha0 : 0 ≤ a)
    (ha_pos : 0 < a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hh : h = (1 + a + c) / 2)
    (hcarrier :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point c a)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-a) c)| ≤ (1 / 2 : ℝ)})
    (hcontact : h ≤ xCoord S_B.center)
    (hface : 0 ≤ inner ℝ (S_C.center - S_B.center) (point (-a) c))
    (hsupport : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-a) c))
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) :
    False := by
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
    ⟨_hβ, hη_low, hη0, _hγ_half, _hζ_half, hcorner,
      hX_nonneg, hY_nonneg, _hunit_dist, hDlt_beta, _hDlt_corner,
      hnarrow, _hY_gt, _hX_lt, hendpoint⟩
  have hsupport_coords : (1 : ℝ) ≤ a * X + c * Y := by
    have hinner := inner_sub_left_eq_coords S_B.center S_C.center (point (-a) c)
    have hxdisp : xCoord S_C.center - xCoord S_B.center = -X := by
      dsimp [X, β, γ]
      ring
    have hydisp :
        heightAboveXAxis S_C.center - heightAboveXAxis S_B.center = Y := by
      dsimp [Y, η, ζ]
    rw [hinner, hxdisp, hydisp] at hsupport
    simp [point, xCoord, heightAboveXAxis] at hsupport
    nlinarith
  have hY_large' : (1 : ℝ) ≤ Y := by
    simpa [Y, η, ζ] using hY_large
  have hcontact' : (1 + a + c) / 2 ≤ β := by
    rw [hh] at hcontact
    simpa [β] using hcontact
  exact large_vertical_nonaxis_nw_steep_vertical_contact_scalar_contradiction
    β η γ ζ X Y a c ((1 + a + c) / 2) rfl rfl hη_low _hγ_half _hζ_half
    hX_nonneg hDlt_beta hcorner hnarrow hendpoint hY_large' ha0 hc0 hca hunit
    rfl hcontact' hsupport_coords

/-- If the side of `S_B` perpendicular to the northwest support normal also
supports `S_C`, then the large-vertical branch reduces to the already isolated
northeast or axis side-support branches. -/
theorem large_vertical_nonaxis_nw_steep_high_x_q_support_contradiction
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
    (ha_pos : 0 < a)
    (hc0 : 0 ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hcarrier :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point c a)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-a) c)| ≤ (1 / 2 : ℝ)})
    (hsupport_ca :
      (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point c a))
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) :
    False := by
  by_cases hc_pos : 0 < c
  · have hunit_ca : c ^ 2 + a ^ 2 = 1 := by nlinarith
    have hface_ca : 0 ≤ inner ℝ (S_C.center - S_B.center) (point c a) := by
      linarith
    exact large_vertical_nonaxis_ne_frame_support_contradiction
      S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC c a hc0 hc_pos ha0
      hunit_ca hcarrier hface_ca hsupport_ca hY_large
  · have hc_eq : c = 0 := le_antisymm (le_of_not_gt hc_pos) hc0
    have ha_eq : a = 1 := by
      have ha_sq : a ^ 2 = (1 : ℝ) ^ 2 := by nlinarith
      exact (sq_eq_sq₀ ha0 (by norm_num : (0 : ℝ) ≤ 1)).mp ha_sq
    have hn_ca : IsSideNormalOf S_B (point c a) := by
      let e : Point := point c a
      let f : Point := point (-a) c
      have he_norm : ‖e‖ = (1 : ℝ) := by
        have hsq : ‖e‖ ^ 2 = (1 : ℝ) := by
          rw [EuclideanSpace.real_norm_sq_eq]
          simp [e, point, Fin.sum_univ_two]
          nlinarith
        have hsq' : ‖e‖ ^ 2 = (1 : ℝ) ^ 2 := by simpa using hsq
        exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq'
      have hf_norm : ‖f‖ = (1 : ℝ) := by
        have hsq : ‖f‖ ^ 2 = (1 : ℝ) := by
          rw [EuclideanSpace.real_norm_sq_eq]
          simp [f, point, Fin.sum_univ_two]
          nlinarith
        have hsq' : ‖f‖ ^ 2 = (1 : ℝ) ^ 2 := by simpa using hsq
        exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq'
      have hef : inner ℝ e f = 0 := by
        simp [e, f, real_inner_eq_re_inner, PiLp.inner_apply, point,
          Fin.sum_univ_two]
        ring
      exact ⟨e, f, he_norm, hf_norm, hef, by simpa [e, f] using hcarrier,
        Or.inl rfl⟩
    have hn_eq : point c a = point 0 1 := by
      ext i
      fin_cases i <;> simp [point, hc_eq, ha_eq]
    exact actual_rightLower_neCorner_side_large_vertical_axis_support_contradiction
      S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC (point c a) hn_ca
      hn_eq hY_large

/-- Large-vertical steep northwest high-`x` corner-clearance branch after
deriving full separation between the two moving squares. -/
theorem large_vertical_nonaxis_nw_steep_high_x_corner_full_separation_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (a c r s : ℝ)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center)
    (hq_lt :
      a * (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) -
          c * (xCoord S_B.center - xCoord S_C.center) <
        1)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hfull :
      (1 / 2 : ℝ) + (|c * s - a * r| + (a * s + c * r)) / 2 ≤
        a * (xCoord S_B.center - xCoord S_C.center) +
          c * (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center))
    (hcorner_clear :
      (1 / 2 : ℝ) ≤
        r * (xCoord S_C.center - (1 / 2 : ℝ)) +
          s * (heightAboveXAxis S_C.center - (1 / 2 : ℝ))) :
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
    ⟨hβ, hη_low, hη0, hγ_half, hζ_half, _hcorner,
      hX_nonneg, hY_nonneg, hunit_dist, _hDlt_beta, _hDlt_corner,
      hnarrow, _hY_gt, hX_lt, hendpoint⟩
  have hY_large' : (1 : ℝ) ≤ Y := by
    simpa [Y, η, ζ] using hY_large
  have hξ_nonneg : 0 ≤ ξ := by
    dsimp [ξ]
    linarith
  have hξ_X_lower : (1 / 2 : ℝ) ≤ ξ + X := by
    dsimp [ξ, X, β, γ]
    linarith
  have hν_lower : max 0 (Y - 1) ≤ ν := by
    rw [max_le_iff]
    constructor
    · dsimp [ν]
      linarith
    · dsimp [ν, Y, η, ζ]
      linarith
  have hq_lt' : a * Y - c * X < 1 := by
    simpa [X, Y, β, η, γ, ζ] using hq_lt
  have hfull_coords :
      (1 / 2 : ℝ) + (|c * s - a * r| + (a * s + c * r)) / 2 ≤
        a * X + c * Y := by
    simpa [X, Y, β, η, γ, ζ] using hfull
  have hcorner_clear_coords : (1 / 2 : ℝ) ≤ r * ξ + s * ν := by
    simpa [ξ, ν, γ, ζ] using hcorner_clear
  have harea_lower :
      (1 : ℝ) ≤ ((1 / 2 : ℝ) + ν) * X + ((1 / 2 : ℝ) + ξ) * Y :=
    large_vertical_nonaxis_nw_steep_high_x_full_separation_area_lower
      X Y ξ ν a c r s hX_nonneg hY_nonneg hunit_dist hnarrow hendpoint
      hY_large' hX_lt hξ_nonneg hξ_X_lower hν_lower hq_lt' ha0 hc0 hca
      hunit hr0 hs0 hunit_rs hfull_coords hcorner_clear_coords
  have hdet_lt :
      signedDoubleArea origin S_B.center S_C.center < 1 :=
    signedDoubleArea_lt_one_of_pos_area_lt_half S_B.center S_C.center hpos harea
  have hdet_eq :
      signedDoubleArea origin S_B.center S_C.center =
        ((1 / 2 : ℝ) + ν) * X + ((1 / 2 : ℝ) + ξ) * Y := by
    dsimp [signedDoubleArea, origin, xCoord, heightAboveXAxis, X, Y, ξ, ν,
      β, η, γ, ζ]
    ring
  rw [hdet_eq] at hdet_lt
  exact not_lt_of_ge harea_lower hdet_lt

/-- Large-vertical steep northwest high-`x` branch after extracting the
northeast-corner frame for `S_C` and reducing to the corner-clearance
alternative. -/
theorem large_vertical_nonaxis_nw_steep_high_x_corner_clearance_contradiction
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
    (a c h r s : ℝ)
    (ha0 : 0 ≤ a)
    (ha_pos : 0 < a)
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
    (hface : 0 ≤ inner ℝ (S_C.center - S_B.center) (point (-a) c))
    (hsupport : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-a) c))
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hcarrierC :
      S_C.carrier =
        {P : Point |
          |inner ℝ (P - S_C.center) (point r s)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_C.center) (point (-s) r)| ≤ (1 / 2 : ℝ)})
    (haxis₁ :
      |inner ℝ (S_C.center - S_B.center) (point r s)| <
        (|inner ℝ (point r s) (point c a)| +
            |inner ℝ (point r s) (point (-a) c)|) /
          2 +
          (1 / 2 : ℝ))
    (haxis₂ :
      |inner ℝ (S_C.center - S_B.center) (point (-s) r)| <
        (|inner ℝ (point (-s) r) (point c a)| +
            |inner ℝ (point (-s) r) (point (-a) c)|) /
          2 +
          (1 / 2 : ℝ))
    (hcorner_clear :
      (1 / 2 : ℝ) ≤
        r * (xCoord S_C.center - (1 / 2 : ℝ)) +
          s * (heightAboveXAxis S_C.center - (1 / 2 : ℝ))) :
    False := by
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
      hX_nonneg, _hY_nonneg, _hunit_dist, _hDlt_beta, _hDlt_corner,
      _hnarrow, _hY_gt, hX_lt, _hendpoint⟩
  have hY_large' : (1 : ℝ) ≤ Y := by
    simpa [Y, η, ζ] using hY_large
  have hq_coord :
      inner ℝ (S_C.center - S_B.center) (point c a) = a * Y - c * X := by
    rw [inner_sub_left_eq_coords]
    simp [point, xCoord, heightAboveXAxis, X, Y, β, η, γ, ζ]
    ring
  by_cases hq_support : (1 : ℝ) ≤ a * Y - c * X
  · have hsupport_ca :
        (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point c a) := by
      rw [hq_coord]
      exact hq_support
    exact large_vertical_nonaxis_nw_steep_high_x_q_support_contradiction
      S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC a c ha0 ha_pos hc0
      hunit hcarrier hsupport_ca hY_large
  · have hq_lt : a * Y - c * X < 1 := lt_of_not_ge hq_support
    have hX_le_one : X ≤ 1 := by linarith
    have ha_le_aY : a ≤ a * Y := by
      simpa using mul_le_mul_of_nonneg_left hY_large' ha0
    have hcX_le_c : c * X ≤ c := by
      simpa using mul_le_mul_of_nonneg_left hX_le_one hc0
    have hq_nonneg : 0 ≤ a * Y - c * X := by linarith
    have hq_abs :
        |inner ℝ (S_C.center - S_B.center) (point c a)| < 1 := by
      rw [hq_coord, abs_of_nonneg hq_nonneg]
      exact hq_lt
    have hfull_abs :=
      wrongHalf_full_separation_from_no_other_axes
        S_B S_C hdisj.2.2 a c r s ha0 hc0 hunit hr0 hs0 hunit_rs hcarrier
        hcarrierC haxis₁ haxis₂ hq_abs
    have hw_coord :
        inner ℝ (S_C.center - S_B.center) (point (-a) c) = a * X + c * Y := by
      rw [inner_sub_left_eq_coords]
      simp [point, xCoord, heightAboveXAxis, X, Y, β, η, γ, ζ]
      ring
    have hfull :
        (1 / 2 : ℝ) + (|c * s - a * r| + (a * s + c * r)) / 2 ≤
          a * (xCoord S_B.center - xCoord S_C.center) +
            c * (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) := by
      rw [abs_of_nonneg hface, hw_coord] at hfull_abs
      simpa [X, Y, β, η, γ, ζ] using hfull_abs
    exact
      large_vertical_nonaxis_nw_steep_high_x_corner_full_separation_contradiction
        S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC a c r s ha0
        hc0 hca hunit hY_large hq_lt hr0 hs0 hunit_rs hfull
        hcorner_clear

/-- Large-vertical steep northwest side-support branch in the high-`x` interval
where vertical clearance from the fixed square fails. -/
theorem large_vertical_nonaxis_nw_steep_high_x_support_contradiction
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
    (ha_pos : 0 < a)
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
    (hface : 0 ≤ inner ℝ (S_C.center - S_B.center) (point (-a) c))
    (hsupport : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-a) c))
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) :
    False := by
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
  rcases hclear with hright | hrest
  · exact actual_rightLower_neCorner_side_ordered_right_clearance_contradiction
      S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC r s hr0 hs0
      hunit_rs hright
  rcases hrest with htop | hcorner_clear
  · exact actual_rightLower_neCorner_side_ordered_top_clearance_contradiction
      S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC r s hr0 hs0
      hunit_rs htop
  exact
    large_vertical_nonaxis_nw_steep_high_x_corner_clearance_contradiction
      S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC hno_Csupport
      a c h r s ha0 ha_pos hc0 hca hunit hh hcarrier hvertical_fail hhigh
      hface hsupport hY_large hr0 hs0 hunit_rs hcarrierC haxis₁ haxis₂
      hcorner_clear

/-- Large-vertical non-axis side-support branch for a true northwest ordered
support normal `(-a,c)` with `a <= c`. -/
theorem large_vertical_nonaxis_nw_ordered_support_contradiction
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
    (ha_pos : 0 < a)
    (hc0 : 0 ≤ c)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hcarrier :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point c a)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-a) c)| ≤ (1 / 2 : ℝ)})
    (hface : 0 ≤ inner ℝ (S_C.center - S_B.center) (point (-a) c))
    (hsupport : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-a) c))
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) :
    False := by
  exact actual_rightLower_neCorner_side_ordered_support_contradiction
    S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC hno_Csupport
    a c ha0 hac hunit hcarrier hsupport

/-- Large-vertical non-axis side-support branch for a true northwest steep
support normal `(-a,c)` with `c < a`. -/
theorem large_vertical_nonaxis_nw_steep_support_contradiction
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
    (ha_pos : 0 < a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hcarrier :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point c a)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-a) c)| ≤ (1 / 2 : ℝ)})
    (hface : 0 ≤ inner ℝ (S_C.center - S_B.center) (point (-a) c))
    (hsupport : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-a) c))
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) :
    False := by
  let h : ℝ := (1 + a + c) / 2
  have hclear_or_high :=
    rightLower_side_steep_clearance_or_high_x_of_disjoint
      S_A S_B hA hdisj.1 hB a c ha0 hc0 hca hunit hcarrier
  dsimp at hclear_or_high
  rcases hclear_or_high with hvertical | ⟨hhigh, hvertical_fail⟩
  · exact large_vertical_nonaxis_nw_steep_vertical_contact_support_contradiction
      S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC
      a c h ha0 ha_pos hc0 hca hunit rfl hcarrier hvertical hface hsupport
      hY_large
  · exact large_vertical_nonaxis_nw_steep_high_x_support_contradiction
      S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC hno_Csupport
      a c h ha0 ha_pos hc0 hca hunit rfl hcarrier hvertical_fail hhigh hface
      hsupport hY_large

/-- Large-vertical non-axis side-support branch when the support normal has
negative horizontal and negative vertical components. -/
theorem large_vertical_nonaxis_sw_support_contradiction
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
    (n : Point)
    (hn : IsSideNormalOf S_B n)
    (hface : 0 ≤ inner ℝ (S_C.center - S_B.center) n)
    (hsupport : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) n)
    (hnx_neg : xCoord n < 0)
    (hny_neg : heightAboveXAxis n < 0)
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) :
    False := by
  let β : ℝ := xCoord S_B.center
  let η : ℝ := heightAboveXAxis S_B.center
  let γ : ℝ := xCoord S_C.center
  let ζ : ℝ := heightAboveXAxis S_C.center
  let X : ℝ := β - γ
  let Y : ℝ := ζ - η
  let a : ℝ := -xCoord n
  let c : ℝ := -heightAboveXAxis n
  have hdist : 1 ≤ dist S_B.center S_C.center :=
    disjoint_unit_squares_center_distance_ge_one S_B S_C hdisj.2.2
  have hfacts :=
    rightLower_neCorner_center_facts S_B.center S_C.center hdist hnonobtuse
      hpos harea hB hC
  rcases hfacts with
    ⟨_hβ, _hη_low, _hη0, _hγ_half, _hζ_half, _hcorner,
      hX_nonneg, hY_nonneg, _hunit_dist, _hDlt_beta, _hDlt_corner,
      _hnarrow, _hY_gt, hX_lt, _hendpoint⟩
  have ha0 : 0 ≤ a := by
    dsimp [a]
    linarith
  have hc0 : 0 ≤ c := by
    dsimp [c]
    linarith
  have hunit_n := isSideNormalOf_coord_sq_sum S_B n hn
  have hunit : a ^ 2 + c ^ 2 = 1 := by
    dsimp [a, c]
    nlinarith
  have ha_le_one : a ≤ 1 := by
    nlinarith [hunit, ha0, hc0, sq_nonneg (a - 1)]
  have hsupport_coords : (1 : ℝ) ≤ a * X - c * Y := by
    have hinner := inner_sub_left_eq_coords S_B.center S_C.center n
    have hxdisp : xCoord S_C.center - xCoord S_B.center = -X := by
      dsimp [X, β, γ]
      ring
    have hydisp :
        heightAboveXAxis S_C.center - heightAboveXAxis S_B.center = Y := by
      dsimp [Y, η, ζ]
    have hnx : xCoord n = -a := by
      dsimp [a]
      ring
    have hny : heightAboveXAxis n = -c := by
      dsimp [c]
      ring
    rw [hinner, hxdisp, hydisp, hnx, hny] at hsupport
    nlinarith
  have hsupport_lt_one : a * X - c * Y < 1 := by
    have haX_le_X : a * X ≤ 1 * X :=
      mul_le_mul_of_nonneg_right ha_le_one hX_nonneg
    have hcY_nonneg : 0 ≤ c * Y := mul_nonneg hc0 hY_nonneg
    nlinarith
  linarith

/-- Large-vertical non-axis side-support branch when the supporting normal of
`S_B` points northwest. -/
theorem actual_rightLower_neCorner_side_large_vertical_nonaxis_xneg_support_contradiction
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
    (n : Point)
    (hn : IsSideNormalOf S_B n)
    (hface : 0 ≤ inner ℝ (S_C.center - S_B.center) n)
    (hsupport : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) n)
    (hnx_neg : xCoord n < 0)
    (hY_large :
      (1 : ℝ) ≤ heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) :
    False := by
  by_cases hny_nonneg : 0 ≤ heightAboveXAxis n
  · let a : ℝ := -xCoord n
    let c : ℝ := heightAboveXAxis n
    have hunit_n := isSideNormalOf_coord_sq_sum S_B n hn
    have ha0 : 0 ≤ a := by
      dsimp [a]
      linarith
    have ha_pos : 0 < a := by
      dsimp [a]
      linarith
    have hc0 : 0 ≤ c := by
      dsimp [c]
      exact hny_nonneg
    have hunit : a ^ 2 + c ^ 2 = 1 := by
      dsimp [a, c]
      nlinarith
    have hn_eq : n = point (-a) c := by
      ext i
      fin_cases i <;> simp [a, c, point, xCoord, heightAboveXAxis]
    have hcarrier :
        S_B.carrier =
          {P : Point |
            |inner ℝ (P - S_B.center) (point c a)| ≤ (1 / 2 : ℝ) ∧
              |inner ℝ (P - S_B.center) (point (-a) c)| ≤ (1 / 2 : ℝ)} :=
      side_normal_northwest_carrier_rep S_B n a c hn hn_eq hunit
    have hface' : 0 ≤ inner ℝ (S_C.center - S_B.center) (point (-a) c) := by
      rwa [← hn_eq]
    have hsupport' :
        (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-a) c) := by
      rwa [← hn_eq]
    by_cases hac : a ≤ c
    · exact
        large_vertical_nonaxis_nw_ordered_support_contradiction
          S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC hno_Csupport a c ha0
          ha_pos hc0 hac hunit hcarrier hface' hsupport' hY_large
    · have hca : c < a := lt_of_not_ge hac
      exact
        large_vertical_nonaxis_nw_steep_support_contradiction
          S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC hno_Csupport a c ha0
          ha_pos hc0 hca hunit hcarrier hface' hsupport' hY_large
  · have hny_neg : heightAboveXAxis n < 0 := lt_of_not_ge hny_nonneg
    exact
      large_vertical_nonaxis_sw_support_contradiction
        S_A S_B S_C hA hdisj hnonobtuse hpos harea hB hC hno_Csupport
        n hn hface hsupport hnx_neg hny_neg hY_large

end CenterAreaLemma
