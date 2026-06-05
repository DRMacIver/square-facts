import CenterAreaLemma.Traps.LocalLargeVerticalNWSEScalar

noncomputable section

namespace CenterAreaLemma

private theorem large_vertical_nw_ne_coordinate_sq_lt_two
    (β η X Y : ℝ)
    (hβ : 1 ≤ β)
    (hη_lower : -(1 / 2 : ℝ) ≤ η)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hDlt_beta : β * Y + η * X < 1)
    (hnarrow : X + Y / 2 < 1)
    (hY_large : (1 : ℝ) ≤ Y) :
    X ^ 2 + Y ^ 2 < (2 : ℝ) := by
  have hY_minus_lt : Y - X / 2 < (1 : ℝ) := by
    have hY_le_betaY : Y ≤ β * Y := by
      simpa using mul_le_mul_of_nonneg_right hβ hY_nonneg
    have hnegX_le_etaX : -X / 2 ≤ η * X := by
      have hmul := mul_le_mul_of_nonneg_right hη_lower hX_nonneg
      linarith
    calc
      Y - X / 2 ≤ β * Y + η * X := by linarith
      _ < 1 := hDlt_beta
  have hX_half : X < (1 / 2 : ℝ) := by
    linarith
  have hX_sq_lt : X ^ 2 < ((1 / 2 : ℝ) ^ 2) := by
    exact (sq_lt_sq₀ hX_nonneg (by norm_num)).mpr hX_half
  have hY_lt_five_fourths : Y < (5 / 4 : ℝ) := by
    linarith
  have hY_sq_lt : Y ^ 2 < ((5 / 4 : ℝ) ^ 2) := by
    exact (sq_lt_sq₀ hY_nonneg (by norm_num)).mpr hY_lt_five_fourths
  calc
    X ^ 2 + Y ^ 2 < (1 / 2 : ℝ) ^ 2 + (5 / 4 : ℝ) ^ 2 :=
      add_lt_add hX_sq_lt hY_sq_lt
    _ < 2 := by norm_num

private theorem large_vertical_nw_ne_sat_threshold_ge_one
    (r s rC sC : ℝ)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1) :
    (1 : ℝ) ≤
      (1 / 2 : ℝ) +
        (r * rC + s * sC + |s * rC - r * sC|) / 2 := by
  let A : ℝ := r * rC + s * sC
  let K : ℝ := s * rC - r * sC
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    exact add_nonneg (mul_nonneg hr0 hrC0) (mul_nonneg hs0 hsC0)
  have hAK_unit : A ^ 2 + K ^ 2 = 1 := by
    calc
      A ^ 2 + K ^ 2 = (r ^ 2 + s ^ 2) * (rC ^ 2 + sC ^ 2) := by
        dsimp [A, K]
        ring
      _ = 1 := by
        rw [hunit, hunitC]
        norm_num
  have hA_abs_ge_one : (1 : ℝ) ≤ A + |K| := by
    have hsum_nonneg : 0 ≤ A + |K| := by positivity
    have hsum_sq : (1 : ℝ) ^ 2 ≤ (A + |K|) ^ 2 := by
      have hcross : 0 ≤ 2 * A * |K| :=
        mul_nonneg (mul_nonneg (by norm_num) hA_nonneg) (abs_nonneg K)
      calc
        (1 : ℝ) ^ 2 = A ^ 2 + K ^ 2 := by
          rw [hAK_unit]
          norm_num
        _ ≤ A ^ 2 + K ^ 2 + 2 * A * |K| := by linarith
        _ = (A + |K|) ^ 2 := by
          rw [← sq_abs K]
          ring
    exact (sq_le_sq₀ zero_le_one hsum_nonneg).mp hsum_sq
  have hraw :
      (1 : ℝ) ≤ r * rC + s * sC + |s * rC - r * sC| := by
    simpa [A, K] using hA_abs_ge_one
  linarith

/-- Reduced `U,V` scalar core after extracting the direct consequences of the
strict determinant deficit.

The added inequalities `U < 1/2`, `V < 1/2`, and `U+1/2 < sC` are all derived
in the wrapper below; this theorem isolates the remaining angle/radius
interaction. -/
theorem large_vertical_nonaxis_nw_ne_frame_oblique_two_support_angle_core
    (U V rC sC : ℝ)
    (hU_nonneg : 0 ≤ U)
    (hV_nonneg : 0 ≤ V)
    (hcorner : (1 / 2 : ℝ) ^ 2 ≤ U ^ 2 + V ^ 2)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hobliqueC : (1 / 2 : ℝ) ≤ rC * U + sC * V)
    (hU_lt_half : U < (1 / 2 : ℝ))
    (hV_lt_half : V < (1 / 2 : ℝ))
    (hstrong :
      U + (1 / 2 : ℝ) +
          ((1 / 2 : ℝ) - U) *
            (rC * (U + (1 / 2 : ℝ)) + sC * (V + (1 / 2 : ℝ))) <
        sC) :
    False := by
  let T : ℝ := rC * (U + (1 / 2 : ℝ)) + sC * (V + (1 / 2 : ℝ))
  have hsum_ge_one : (1 : ℝ) ≤ rC + sC := by
    nlinarith [hunitC, mul_nonneg hrC0 hsC0, sq_nonneg (rC + sC - 1)]
  have hT_ge_one : (1 : ℝ) ≤ T := by
    dsimp [T]
    nlinarith [hobliqueC, hsum_ge_one]
  have hdelta_nonneg : 0 ≤ (1 / 2 : ℝ) - U := by
    linarith
  have hleft_ge_one :
      (1 : ℝ) ≤ U + (1 / 2 : ℝ) + ((1 / 2 : ℝ) - U) * T := by
    nlinarith [hT_ge_one, hdelta_nonneg]
  have hsC_le_one : sC ≤ (1 : ℝ) := by
    nlinarith [hunitC, sq_nonneg rC, sq_nonneg (sC - 1)]
  have hstrongT :
      U + (1 / 2 : ℝ) + ((1 / 2 : ℝ) - U) * T < sC := by
    simpa [T] using hstrong
  nlinarith

/-- Reduced `U,V` scalar core after extracting the direct consequences of the
strict determinant deficit and the strengthened inequality from `S_C` support.

The final obstruction no longer involves `X`, `Y`, or the `S_B` support frame;
those hypotheses are only used to derive the strict angle inequality passed to
`large_vertical_nonaxis_nw_ne_frame_oblique_two_support_angle_core`. -/
theorem large_vertical_nonaxis_nw_ne_frame_oblique_two_support_uv_reduced_core
    (X Y U V r s rC sC : ℝ)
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
    (hBsupport : (1 : ℝ) ≤ s * X + r * Y)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hsC_pos : 0 < sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hCsupport : (1 : ℝ) ≤ -rC * X + sC * Y)
    (hobliqueC : (1 / 2 : ℝ) ≤ rC * U + sC * V)
    (hU_lt_half : U < (1 / 2 : ℝ))
    (hV_lt_half : V < (1 / 2 : ℝ))
    (hsC_gt_Uhalf : U + (1 / 2 : ℝ) < sC) :
    False := by
  have hX_lower : (1 / 2 : ℝ) - U ≤ X := by
    linarith
  have hA_pos : 0 < U + (1 / 2 : ℝ) := by
    linarith
  have hcoef_nonneg :
      0 ≤ rC * (U + (1 / 2 : ℝ)) + sC * (V + (1 / 2 : ℝ)) := by
    positivity
  have hstrongX :
      U + (1 / 2 : ℝ) +
          X * (rC * (U + (1 / 2 : ℝ)) + sC * (V + (1 / 2 : ℝ))) <
        sC := by
    have hsupp' : 1 + rC * X ≤ sC * Y := by nlinarith
    have hleft_le :
        (U + (1 / 2 : ℝ)) * (1 + rC * X) ≤
          (U + (1 / 2 : ℝ)) * (sC * Y) :=
      mul_le_mul_of_nonneg_left hsupp' (le_of_lt hA_pos)
    have hD_upper :
        (U + (1 / 2 : ℝ)) * Y < 1 - (V + (1 / 2 : ℝ)) * X := by
      nlinarith
    have hmiddle_lt :
        (U + (1 / 2 : ℝ)) * (sC * Y) <
          sC * (1 - (V + (1 / 2 : ℝ)) * X) := by
      have hmul := mul_lt_mul_of_pos_left hD_upper hsC_pos
      nlinarith
    nlinarith
  have hstrong :
      U + (1 / 2 : ℝ) +
          ((1 / 2 : ℝ) - U) *
            (rC * (U + (1 / 2 : ℝ)) + sC * (V + (1 / 2 : ℝ))) <
        sC := by
    have hlower_mul :
        ((1 / 2 : ℝ) - U) *
            (rC * (U + (1 / 2 : ℝ)) + sC * (V + (1 / 2 : ℝ))) ≤
          X * (rC * (U + (1 / 2 : ℝ)) + sC * (V + (1 / 2 : ℝ))) :=
      mul_le_mul_of_nonneg_right hX_lower hcoef_nonneg
    nlinarith
  exact
    large_vertical_nonaxis_nw_ne_frame_oblique_two_support_angle_core
      U V rC sC hU_nonneg hV_nonneg hcorner hrC0 hsC0 hunitC hobliqueC
      hU_lt_half hV_lt_half hstrong

/-- Reduced `U,V` scalar core for the northwest/`S_C` northeast-frame
two-support obstruction.

Here `U = γ - 1/2` and `V = ζ - 1/2`.  The center hypotheses have been reduced
to the right-side lower bound `1/2 <= U+X`, the NE-corner radius condition,
and the strict corner determinant deficit. -/
theorem large_vertical_nonaxis_nw_ne_frame_oblique_two_support_uv_core
    (X Y U V r s rC sC : ℝ)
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
    (hBsupport : (1 : ℝ) ≤ s * X + r * Y)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hsC_pos : 0 < sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hCsupport : (1 : ℝ) ≤ -rC * X + sC * Y)
    (hobliqueC : (1 / 2 : ℝ) ≤ rC * U + sC * V) :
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
  have hsC_gt_Uhalf : U + (1 / 2 : ℝ) < sC := by
    have hUhalf_pos : 0 < U + (1 / 2 : ℝ) := by linarith
    have hsupp' : 1 + rC * X ≤ sC * Y := by nlinarith
    have hleft_le :
        (U + (1 / 2 : ℝ)) * (1 + rC * X) ≤
          (U + (1 / 2 : ℝ)) * (sC * Y) :=
      mul_le_mul_of_nonneg_left hsupp' (le_of_lt hUhalf_pos)
    have hD_upper :
        (U + (1 / 2 : ℝ)) * Y < 1 - (V + (1 / 2 : ℝ)) * X := by
      nlinarith
    have hmiddle_lt :
        (U + (1 / 2 : ℝ)) * (sC * Y) <
          sC * (1 - (V + (1 / 2 : ℝ)) * X) := by
      have hmul := mul_lt_mul_of_pos_left hD_upper hsC_pos
      nlinarith
    have hright_le : sC * (1 - (V + (1 / 2 : ℝ)) * X) ≤ sC := by
      have hVX_nonneg : 0 ≤ (V + (1 / 2 : ℝ)) * X := by positivity
      have hone_le : 1 - (V + (1 / 2 : ℝ)) * X ≤ 1 := by linarith
      simpa using mul_le_mul_of_nonneg_left hone_le hsC0
    have hUhalf_le_left :
        U + (1 / 2 : ℝ) ≤ (U + (1 / 2 : ℝ)) * (1 + rC * X) := by
      have hfactor_ge : 1 ≤ 1 + rC * X := by
        have hmul_nonneg : 0 ≤ rC * X := mul_nonneg hrC0 hX_nonneg
        linarith
      simpa using mul_le_mul_of_nonneg_left hfactor_ge (le_of_lt hUhalf_pos)
    nlinarith
  exact
    large_vertical_nonaxis_nw_ne_frame_oblique_two_support_uv_reduced_core
      X Y U V r s rC sC hX_nonneg hY_large hU_nonneg hV_nonneg hUX_lower
      hcorner hDcorner hr0 hs0 hs_pos hunit hBsupport hrC0 hsC0 hsC_pos
      hunitC hCsupport hobliqueC hU_lt_half hV_lt_half hsC_gt_Uhalf

/-- Common scalar obstruction behind the first and fourth same-axis SAT branches.

The SAT inequality is not used here.  The reduced obstruction is that, under
the strict determinant upper bounds for the normalized right-lower/NE-corner
center configuration, the two transported support inequalities
`1 <= s*X+r*Y` and `1 <= -rC*X+sC*Y` are incompatible with the oblique
`S_C` fixed-square clearance. -/
theorem large_vertical_nonaxis_nw_ne_frame_oblique_two_support_contradiction
    (β η γ ζ X Y r s rC sC : ℝ)
    (hX_def : X = β - γ)
    (hY_def : Y = ζ - η)
    (hβ : 1 ≤ β)
    (hη_lower : -(1 / 2 : ℝ) ≤ η)
    (hη_upper : η ≤ 0)
    (hγ : (1 / 2 : ℝ) ≤ γ)
    (hζ : (1 / 2 : ℝ) ≤ ζ)
    (hcorner :
      (1 / 2 : ℝ) ^ 2 ≤ (γ - (1 / 2 : ℝ)) ^ 2 + (ζ - (1 / 2 : ℝ)) ^ 2)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hDlt_beta : β * Y + η * X < 1)
    (hDlt_corner : ζ * X + γ * Y < 1)
    (hnarrow : X + Y / 2 < 1)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (hX_lt : X < (3 / 5 : ℝ))
    (hendpoint : 1 ≤ X / 2 + Y)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hs_pos : 0 < s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hBsupport : (1 : ℝ) ≤ s * X + r * Y)
    (hY_large : (1 : ℝ) ≤ Y)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hsC_pos : 0 < sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hCsupport : (1 : ℝ) ≤ -rC * X + sC * Y)
    (hobliqueC :
      (1 / 2 : ℝ) ≤ rC * (γ - (1 / 2 : ℝ)) + sC * (ζ - (1 / 2 : ℝ))) :
    False := by
  let U : ℝ := γ - (1 / 2 : ℝ)
  let V : ℝ := ζ - (1 / 2 : ℝ)
  have hU_nonneg : 0 ≤ U := by
    dsimp [U]
    linarith
  have hV_nonneg : 0 ≤ V := by
    dsimp [V]
    linarith
  have hUX_lower : (1 / 2 : ℝ) ≤ U + X := by
    dsimp [U]
    rw [hX_def]
    linarith
  have hcornerUV : (1 / 2 : ℝ) ^ 2 ≤ U ^ 2 + V ^ 2 := by
    simpa [U, V] using hcorner
  have hDcornerUV :
      (V + (1 / 2 : ℝ)) * X + (U + (1 / 2 : ℝ)) * Y < 1 := by
    simpa [U, V, add_comm, add_left_comm, add_assoc] using hDlt_corner
  have hobliqueUV : (1 / 2 : ℝ) ≤ rC * U + sC * V := by
    simpa [U, V] using hobliqueC
  exact large_vertical_nonaxis_nw_ne_frame_oblique_two_support_uv_core
    X Y U V r s rC sC hX_nonneg hY_large hU_nonneg hV_nonneg hUX_lower
    hcornerUV hDcornerUV hr0 hs0 hs_pos hunit hBsupport hrC0 hsC0 hsC_pos
    hunitC hCsupport hobliqueUV

/-- First SAT branch of the northwest/`S_C` northeast-frame scalar residual.

This is a same-axis branch: the `S_C` support and SAT separation both constrain
`-rC*X+sC*Y`, so the orthogonal-coordinate square contradiction does not apply.
-/
theorem large_vertical_nonaxis_nw_ne_frame_oblique_clearance_sat_first_contradiction
    (β η γ ζ X Y r s rC sC : ℝ)
    (hX_def : X = β - γ)
    (hY_def : Y = ζ - η)
    (hβ : 1 ≤ β)
    (hη_lower : -(1 / 2 : ℝ) ≤ η)
    (hη_upper : η ≤ 0)
    (hγ : (1 / 2 : ℝ) ≤ γ)
    (hζ : (1 / 2 : ℝ) ≤ ζ)
    (hcorner :
      (1 / 2 : ℝ) ^ 2 ≤ (γ - (1 / 2 : ℝ)) ^ 2 + (ζ - (1 / 2 : ℝ)) ^ 2)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hDlt_beta : β * Y + η * X < 1)
    (hDlt_corner : ζ * X + γ * Y < 1)
    (hnarrow : X + Y / 2 < 1)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (hX_lt : X < (3 / 5 : ℝ))
    (hendpoint : 1 ≤ X / 2 + Y)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hs_pos : 0 < s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hBsupport : (1 : ℝ) ≤ s * X + r * Y)
    (hY_large : (1 : ℝ) ≤ Y)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hsC_pos : 0 < sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hCsupport : (1 : ℝ) ≤ -rC * X + sC * Y)
    (hobliqueC :
      (1 / 2 : ℝ) ≤ rC * (γ - (1 / 2 : ℝ)) + sC * (ζ - (1 / 2 : ℝ)))
    (hsep :
      (1 / 2 : ℝ) + (r * rC + s * sC + |s * rC - r * sC|) / 2 ≤
        |-rC * X + sC * Y|) :
    False := by
  exact large_vertical_nonaxis_nw_ne_frame_oblique_two_support_contradiction
    β η γ ζ X Y r s rC sC hX_def hY_def hβ hη_lower hη_upper hγ hζ
    hcorner hX_nonneg hY_nonneg hunit_dist hDlt_beta hDlt_corner hnarrow
    hY_gt hX_lt hendpoint hr0 hs0 hs_pos hunit hBsupport hY_large hrC0
    hsC0 hsC_pos hunitC hCsupport hobliqueC

/-- Second SAT branch of the northwest/`S_C` northeast-frame scalar residual.

The `S_C` support gives one coordinate of the `S_C` frame at least one, while
the second SAT branch forces the perpendicular coordinate to have absolute
value at least one. -/
theorem large_vertical_nonaxis_nw_ne_frame_oblique_clearance_sat_second_contradiction
    (β η X Y r s rC sC : ℝ)
    (hβ : 1 ≤ β)
    (hη_lower : -(1 / 2 : ℝ) ≤ η)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hDlt_beta : β * Y + η * X < 1)
    (hnarrow : X + Y / 2 < 1)
    (hY_large : (1 : ℝ) ≤ Y)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hCsupport : (1 : ℝ) ≤ -rC * X + sC * Y)
    (hsep :
      let A : ℝ := r * rC + s * sC
      let K : ℝ := s * rC - r * sC
      (1 / 2 : ℝ) + (A + |K|) / 2 ≤ |sC * X + rC * Y|) :
    False := by
  let p : ℝ := -rC * X + sC * Y
  let q : ℝ := sC * X + rC * Y
  have hp_ge_one : (1 : ℝ) ≤ p := by
    dsimp [p]
    exact hCsupport
  have hH_ge_one :
      (1 : ℝ) ≤
        (1 / 2 : ℝ) + (r * rC + s * sC + |s * rC - r * sC|) / 2 :=
    large_vertical_nw_ne_sat_threshold_ge_one r s rC sC hr0 hs0 hunit hrC0
      hsC0 hunitC
  have hq_abs_ge_one : (1 : ℝ) ≤ |q| := by
    exact le_trans hH_ge_one (by simpa [q] using hsep)
  have hpq_sq : p ^ 2 + q ^ 2 = X ^ 2 + Y ^ 2 := by
    calc
      p ^ 2 + q ^ 2 = (rC ^ 2 + sC ^ 2) * (X ^ 2 + Y ^ 2) := by
        dsimp [p, q]
        ring
      _ = X ^ 2 + Y ^ 2 := by
        rw [hunitC]
        ring
  have htwo_le_sq : (2 : ℝ) ≤ X ^ 2 + Y ^ 2 := by
    have hp_nonneg : 0 ≤ p := le_trans zero_le_one hp_ge_one
    have hp_sq : (1 : ℝ) ≤ p ^ 2 := by
      have hsquares : (1 : ℝ) ^ 2 ≤ p ^ 2 :=
        (sq_le_sq₀ zero_le_one hp_nonneg).mpr hp_ge_one
      simpa using hsquares
    have hq_sq : (1 : ℝ) ≤ q ^ 2 := by
      rw [← sq_abs]
      have habs_nonneg : 0 ≤ |q| := abs_nonneg q
      have hsquares : (1 : ℝ) ^ 2 ≤ |q| ^ 2 :=
        (sq_le_sq₀ zero_le_one habs_nonneg).mpr hq_abs_ge_one
      simpa using hsquares
    calc
      (2 : ℝ) = 1 + 1 := by norm_num
      _ ≤ p ^ 2 + q ^ 2 := add_le_add hp_sq hq_sq
      _ = X ^ 2 + Y ^ 2 := hpq_sq
  have hsq_lt_two : X ^ 2 + Y ^ 2 < (2 : ℝ) :=
    large_vertical_nw_ne_coordinate_sq_lt_two β η X Y hβ hη_lower hX_nonneg
      hY_nonneg hDlt_beta hnarrow hY_large
  exact (not_le_of_gt hsq_lt_two) htwo_le_sq

/-- Fourth SAT branch of the northwest/`S_C` northeast-frame scalar residual.

This is the other same-axis branch: the `S_B` support and SAT separation both
constrain `s*X+r*Y`. -/
theorem large_vertical_nonaxis_nw_ne_frame_oblique_clearance_sat_fourth_contradiction
    (β η γ ζ X Y r s rC sC : ℝ)
    (hX_def : X = β - γ)
    (hY_def : Y = ζ - η)
    (hβ : 1 ≤ β)
    (hη_lower : -(1 / 2 : ℝ) ≤ η)
    (hη_upper : η ≤ 0)
    (hγ : (1 / 2 : ℝ) ≤ γ)
    (hζ : (1 / 2 : ℝ) ≤ ζ)
    (hcorner :
      (1 / 2 : ℝ) ^ 2 ≤ (γ - (1 / 2 : ℝ)) ^ 2 + (ζ - (1 / 2 : ℝ)) ^ 2)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hDlt_beta : β * Y + η * X < 1)
    (hDlt_corner : ζ * X + γ * Y < 1)
    (hnarrow : X + Y / 2 < 1)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (hX_lt : X < (3 / 5 : ℝ))
    (hendpoint : 1 ≤ X / 2 + Y)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hs_pos : 0 < s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hBsupport : (1 : ℝ) ≤ s * X + r * Y)
    (hY_large : (1 : ℝ) ≤ Y)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hsC_pos : 0 < sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hCsupport : (1 : ℝ) ≤ -rC * X + sC * Y)
    (hobliqueC :
      (1 / 2 : ℝ) ≤ rC * (γ - (1 / 2 : ℝ)) + sC * (ζ - (1 / 2 : ℝ)))
    (hsep :
      (1 / 2 : ℝ) + (r * rC + s * sC + |s * rC - r * sC|) / 2 ≤
        |s * X + r * Y|) :
    False := by
  exact large_vertical_nonaxis_nw_ne_frame_oblique_two_support_contradiction
    β η γ ζ X Y r s rC sC hX_def hY_def hβ hη_lower hη_upper hγ hζ
    hcorner hX_nonneg hY_nonneg hunit_dist hDlt_beta hDlt_corner hnarrow
    hY_gt hX_lt hendpoint hr0 hs0 hs_pos hunit hBsupport hY_large hrC0
    hsC0 hsC_pos hunitC hCsupport hobliqueC

/-- Scalar dispatcher for the northwest/`S_C` northeast-frame oblique residual.

The second and third SAT alternatives close by orthogonal-coordinate square
contradictions.  The same-axis first and fourth alternatives remain as explicit
scalar obligations. -/
theorem large_vertical_nonaxis_nw_ne_frame_oblique_clearance_sat_scalar_contradiction
    (β η γ ζ X Y r s rC sC : ℝ)
    (hX_def : X = β - γ)
    (hY_def : Y = ζ - η)
    (hβ : 1 ≤ β)
    (hη_lower : -(1 / 2 : ℝ) ≤ η)
    (hη_upper : η ≤ 0)
    (hγ : (1 / 2 : ℝ) ≤ γ)
    (hζ : (1 / 2 : ℝ) ≤ ζ)
    (hcorner :
      (1 / 2 : ℝ) ^ 2 ≤ (γ - (1 / 2 : ℝ)) ^ 2 + (ζ - (1 / 2 : ℝ)) ^ 2)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hDlt_beta : β * Y + η * X < 1)
    (hDlt_corner : ζ * X + γ * Y < 1)
    (hnarrow : X + Y / 2 < 1)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (hX_lt : X < (3 / 5 : ℝ))
    (hendpoint : 1 ≤ X / 2 + Y)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hs_pos : 0 < s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hBsupport : (1 : ℝ) ≤ s * X + r * Y)
    (hY_large : (1 : ℝ) ≤ Y)
    (hrC0 : 0 ≤ rC)
    (hsC0 : 0 ≤ sC)
    (hsC_pos : 0 < sC)
    (hunitC : rC ^ 2 + sC ^ 2 = 1)
    (hCsupport : (1 : ℝ) ≤ -rC * X + sC * Y)
    (hobliqueC :
      (1 / 2 : ℝ) ≤ rC * (γ - (1 / 2 : ℝ)) + sC * (ζ - (1 / 2 : ℝ)))
    (hsep :
      let A : ℝ := r * rC + s * sC
      let K : ℝ := s * rC - r * sC
      ((1 / 2 : ℝ) + (A + |K|) / 2 ≤ |-rC * X + sC * Y|) ∨
        ((1 / 2 : ℝ) + (A + |K|) / 2 ≤ |sC * X + rC * Y|) ∨
          ((1 / 2 : ℝ) + (A + |K|) / 2 ≤ |-r * X + s * Y|) ∨
            ((1 / 2 : ℝ) + (A + |K|) / 2 ≤ |s * X + r * Y|)) :
    False := by
  rcases hsep with hfirst | hrest
  · exact large_vertical_nonaxis_nw_ne_frame_oblique_clearance_sat_first_contradiction
      β η γ ζ X Y r s rC sC hX_def hY_def hβ hη_lower hη_upper hγ hζ
      hcorner hX_nonneg hY_nonneg hunit_dist hDlt_beta hDlt_corner hnarrow
      hY_gt hX_lt hendpoint hr0 hs0 hs_pos hunit hBsupport hY_large hrC0
      hsC0 hsC_pos hunitC hCsupport hobliqueC hfirst
  · rcases hrest with hsecond | hrest
    · exact
        large_vertical_nonaxis_nw_ne_frame_oblique_clearance_sat_second_contradiction
          β η X Y r s rC sC hβ hη_lower hX_nonneg hY_nonneg hDlt_beta
          hnarrow hY_large hr0 hs0 hunit hrC0 hsC0 hunitC hCsupport
          hsecond
    · rcases hrest with hthird | hfourth
      · exact
          large_vertical_nonaxis_nw_se_frame_oblique_clearance_sat_third_contradiction
            β η X Y r s rC sC hβ hη_lower hX_nonneg hY_nonneg hDlt_beta
            hnarrow hY_large hr0 hs0 hunit hrC0 hsC0 hunitC hBsupport
            hthird
      · exact large_vertical_nonaxis_nw_ne_frame_oblique_clearance_sat_fourth_contradiction
          β η γ ζ X Y r s rC sC hX_def hY_def hβ hη_lower hη_upper hγ hζ
          hcorner hX_nonneg hY_nonneg hunit_dist hDlt_beta hDlt_corner hnarrow
          hY_gt hX_lt hendpoint hr0 hs0 hs_pos hunit hBsupport hY_large hrC0
          hsC0 hsC_pos hunitC hCsupport hobliqueC hfourth

end CenterAreaLemma
