import CenterAreaLemma.Algebra.Mixed.ObliqueContact
import CenterAreaLemma.Algebra.Mixed.Steep

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

/-- A two-coordinate support margin estimate.

Think of `(U,V)` as the absolute coordinates of the displacement between two
centers in the side coordinates of a square, and `(A,B)` as the absolute
coordinates of some unit direction in the same side coordinates.  If both
displacement coordinates are strictly below `1` and the displacement has
squared length below `5/4`, then the directional displacement is strictly less
than the square's support in that direction plus `1/2`.
-/
theorem two_coord_support_margin_lt
    (A B U V : ℝ)
    (hA0 : 0 ≤ A)
    (hB0 : 0 ≤ B)
    (hunit : A ^ 2 + B ^ 2 = 1)
    (hU_lt_one : U < 1)
    (hV_lt_one : V < 1)
    (hUV_sq_lt : U ^ 2 + V ^ 2 < (5 / 4 : ℝ)) :
    A * U + B * V < (A + B) / 2 + (1 / 2 : ℝ) := by
  have hA_le_one : A ≤ 1 := by nlinarith [sq_nonneg B, sq_nonneg (A - 1)]
  have hB_le_one : B ≤ 1 := by nlinarith [sq_nonneg A, sq_nonneg (B - 1)]
  by_cases hU_half : U < (1 / 2 : ℝ)
  · have hAU_le : A * U ≤ A / 2 := by
      have h := mul_le_mul_of_nonneg_left (le_of_lt hU_half) hA0
      nlinarith
    by_cases hBpos : 0 < B
    · have hBV_lt : B * V < B := by
        have h := mul_lt_mul_of_pos_left hV_lt_one hBpos
        simpa [mul_one] using h
      nlinarith
    · have hB_eq : B = 0 := le_antisymm (le_of_not_gt hBpos) hB0
      have hA_pos : 0 < A := by
        by_contra hnot
        have hA_eq : A = 0 := le_antisymm (le_of_not_gt hnot) hA0
        nlinarith
      have hAU_lt : A * U < A / 2 := by
        have h := mul_lt_mul_of_pos_left hU_half hA_pos
        nlinarith
      nlinarith
  · have hU_half_le : (1 / 2 : ℝ) ≤ U := le_of_not_gt hU_half
    by_cases hV_half : V < (1 / 2 : ℝ)
    · have hBV_le : B * V ≤ B / 2 := by
        have h := mul_le_mul_of_nonneg_left (le_of_lt hV_half) hB0
        nlinarith
      by_cases hApos : 0 < A
      · have hAU_lt : A * U < A := by
          have h := mul_lt_mul_of_pos_left hU_lt_one hApos
          simpa [mul_one] using h
        nlinarith
      · have hA_eq : A = 0 := le_antisymm (le_of_not_gt hApos) hA0
        have hB_pos : 0 < B := by
          by_contra hnot
          have hB_eq : B = 0 := le_antisymm (le_of_not_gt hnot) hB0
          nlinarith
        have hBV_lt : B * V < B / 2 := by
          have h := mul_lt_mul_of_pos_left hV_half hB_pos
          nlinarith
        nlinarith
    · have hV_half_le : (1 / 2 : ℝ) ≤ V := le_of_not_gt hV_half
      let P : ℝ := 2 * U - 1
      let Q : ℝ := 2 * V - 1
      have hP0 : 0 ≤ P := by dsimp [P]; nlinarith
      have hQ0 : 0 ≤ Q := by dsimp [Q]; nlinarith
      have hP_sq_Q_sq_lt : P ^ 2 + Q ^ 2 < 1 := by
        let p : ℝ := U - (1 / 2 : ℝ)
        let q : ℝ := V - (1 / 2 : ℝ)
        have hp0 : 0 ≤ p := by dsimp [p]; linarith
        have hq0 : 0 ≤ q := by dsimp [q]; linarith
        have hUV_pq : p ^ 2 + q ^ 2 + p + q < (3 / 4 : ℝ) := by
          dsimp [p, q] at *
          nlinarith
        have hpq_sq_lt : p ^ 2 + q ^ 2 < (1 / 4 : ℝ) := by
          by_contra hnot
          have hpq_sq_ge : (1 / 4 : ℝ) ≤ p ^ 2 + q ^ 2 := le_of_not_gt hnot
          have hsum_sq_ge : (1 / 2 : ℝ) ^ 2 ≤ (p + q) ^ 2 := by
            have hsquares : (1 / 2 : ℝ) ^ 2 ≤ p ^ 2 + q ^ 2 := by
              norm_num
              exact hpq_sq_ge
            have hpq_le_sum_sq : p ^ 2 + q ^ 2 ≤ (p + q) ^ 2 := by
              nlinarith [mul_nonneg hp0 hq0]
            exact le_trans hsquares hpq_le_sum_sq
          have hsum_ge : (1 / 2 : ℝ) ≤ p + q :=
            (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ))
              (by positivity : 0 ≤ p + q)).1 hsum_sq_ge
          nlinarith
        dsimp [P, Q, p, q] at *
        nlinarith
      have hdot_sq_le :
          (A * P + B * Q) ^ 2 ≤ P ^ 2 + Q ^ 2 := by
        have hidentity :
            (A * P + B * Q) ^ 2 + (A * Q - B * P) ^ 2 =
              (A ^ 2 + B ^ 2) * (P ^ 2 + Q ^ 2) := by
          ring
        have hnonneg : 0 ≤ (A * Q - B * P) ^ 2 := sq_nonneg _
        nlinarith
      have hdot_lt_one : A * P + B * Q < 1 := by
        have hdot_sq_lt_one : (A * P + B * Q) ^ 2 < 1 :=
          lt_of_le_of_lt hdot_sq_le hP_sq_Q_sq_lt
        by_contra hnot
        have hge : 1 ≤ A * P + B * Q := le_of_not_gt hnot
        have hsq_ge : 1 ≤ (A * P + B * Q) ^ 2 := by
          nlinarith [sq_nonneg (A * P + B * Q - 1)]
        linarith
      have hrewrite :
          A * U + B * V =
            (A + B) / 2 + (A * P + B * Q) / 2 := by
        dsimp [P, Q]
        ring
      rw [hrewrite]
      nlinarith

/-- Elementary ordered-unit estimate used in two mixed endpoint signs in
`proof.tex`: if `0 ≤ a ≤ c` and `a^2 + c^2 = 1`, then
`2 * (1 - c) ≤ a`. -/
theorem ordered_unit_two_corner_deficit_le_a
    (a c : ℝ)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1) :
    2 * (1 - c) ≤ a := by
  have hc_nonneg : 0 ≤ c := le_trans ha0 hac
  have hc_le_one : c ≤ 1 := by nlinarith [hunit, hc_nonneg, sq_nonneg (c - 1)]
  have hc_ge_three_fifths : (3 / 5 : ℝ) ≤ c := by nlinarith [hunit, ha0, hac]
  have htwo_one_minus_nonneg : 0 ≤ 2 * (1 - c) := by linarith
  have hsq :
      (2 * (1 - c)) ^ 2 ≤ a ^ 2 := by
    have hidentity :
        a ^ 2 - (2 * (1 - c)) ^ 2 = (1 - c) * (5 * c - 3) := by
      nlinarith [hunit]
    have hdiff_nonneg : 0 ≤ a ^ 2 - (2 * (1 - c)) ^ 2 := by
      rw [hidentity]
      have hone_minus_nonneg : 0 ≤ 1 - c := by linarith
      have hfive_nonneg : 0 ≤ 5 * c - 3 := by linarith
      exact mul_nonneg hone_minus_nonneg hfive_nonneg
    linarith
  have habs : |2 * (1 - c)| ≤ |a| := (sq_le_sq).1 hsq
  simpa [abs_of_nonneg htwo_one_minus_nonneg, abs_of_nonneg ha0] using habs

/-- Direct `a,c` endpoint sign for the mixed horizontal-endpoint estimate in
`proof.tex`.  This is the current written proof's sign check for `F(Y₀)`. -/
theorem mixed_horizontal_endpoint_value_ac_nonneg
    (a c : ℝ)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1) :
    0 ≤ a * (1 - a) * (-a ^ 2 + a * c + 2 * c ^ 2 - 4 * c + 2) /
      (2 * c - a) ^ 2 := by
  have hc_nonneg : 0 ≤ c := le_trans ha0 hac
  have hc_pos : 0 < c := by nlinarith [hunit, ha0, hac]
  have ha_le_one : a ≤ 1 := by nlinarith [hunit, ha0, sq_nonneg (a - 1)]
  have hone_minus_a : 0 ≤ 1 - a := by linarith
  have ha_ge_two : 2 * (1 - c) ≤ a :=
    ordered_unit_two_corner_deficit_le_a a c ha0 hac hunit
  have hfactor_nonneg : 0 ≤ -a ^ 2 + a * c + 2 * c ^ 2 - 4 * c + 2 := by
    have hidentity :
        -a ^ 2 + a * c + 2 * c ^ 2 - 4 * c + 2 =
          a * c + 3 * c ^ 2 - 4 * c + 1 := by
      nlinarith [hunit]
    rw [hidentity]
    nlinarith
  have hnum : 0 ≤ a * (1 - a) * (-a ^ 2 + a * c + 2 * c ^ 2 - 4 * c + 2) := by
    positivity
  have hden_nonneg : 0 ≤ (2 * c - a) ^ 2 := by positivity
  exact div_nonneg hnum hden_nonneg

/-- Direct `a,c` vertex sign for the mixed horizontal-endpoint estimate in
`proof.tex`.  This is the current written proof's sign check for `Y₀ ≥ Yᵥ`;
the displayed expression is the factored form of `Y₀ - Yᵥ`. -/
theorem mixed_horizontal_endpoint_vertex_before_interval_ac
    (a c : ℝ)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1) :
    0 ≤
      (1 - c) * (c ^ 2 + 4 * c - 1 - a * (3 * c - 1)) /
        (4 * c * (2 * c - a)) := by
  have hc_nonneg : 0 ≤ c := le_trans ha0 hac
  have hc_pos : 0 < c := by nlinarith [hunit, ha0, hac]
  have hc_le_one : c ≤ 1 := by nlinarith [hunit, hc_nonneg, sq_nonneg (c - 1)]
  have hc_ge_half : (1 / 2 : ℝ) ≤ c := by nlinarith [hunit, ha0, hac]
  have hthree_nonneg : 0 ≤ 3 * c - 1 := by nlinarith
  have hreplace :
      a * (3 * c - 1) ≤ c * (3 * c - 1) := by
    exact mul_le_mul_of_nonneg_right hac hthree_nonneg
  have hbracket_base :
      0 ≤ c ^ 2 + 4 * c - 1 - c * (3 * c - 1) := by
    nlinarith [hc_le_one, hc_ge_half]
  have hbracket_nonneg :
      0 ≤ c ^ 2 + 4 * c - 1 - a * (3 * c - 1) := by
    nlinarith
  have hnum_nonneg :
      0 ≤ (1 - c) * (c ^ 2 + 4 * c - 1 - a * (3 * c - 1)) := by
    exact mul_nonneg (by linarith) hbracket_nonneg
  have hden_pos : 0 < 4 * c * (2 * c - a) := by
    nlinarith
  exact div_nonneg hnum_nonneg (le_of_lt hden_pos)

/-- Direct `a,c` form of the vertical-contact z-bound in `proof.tex`: midpoint
exclusion together with `X + Y / 2 < 1` forces `X ≤ (a + c) / 2`.  The written
proof uses the identity
`((a + c) / 2) * (2 * c - a) - (2 * c - 1)
  = (a * (c - a) + 2 * (c - 1)^2) / 2`. -/
theorem mixed_vertical_midpoint_exclusion_forces_X_le
    (a c X Y : ℝ)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hnarrow : X + Y / 2 < 1)
    (hmid_excluded : 1 ≤ a * X + c * Y) :
    X ≤ (a + c) / 2 := by
  have hc_pos : 0 < c := by nlinarith [hunit, ha0, hac]
  have hden_pos : 0 < 2 * c - a := by nlinarith [hunit, ha0, hac]
  have hY_bound : Y < 2 * (1 - X) := by linarith
  have hstrict : 1 < a * X + 2 * c * (1 - X) := by
    have hmul := mul_lt_mul_of_pos_left hY_bound hc_pos
    nlinarith
  have hX_bound : X < (2 * c - 1) / (2 * c - a) := by
    rw [lt_div_iff₀ hden_pos]
    nlinarith
  have hthreshold : (2 * c - 1) / (2 * c - a) ≤ (a + c) / 2 := by
    rw [div_le_iff₀ hden_pos]
    have hidentity :
        (a + c) / 2 * (2 * c - a) - (2 * c - 1) =
          (a * (c - a) + 2 * (c - 1) ^ 2) / 2 := by
      ring
    have hnonneg : 0 ≤ (a * (c - a) + 2 * (c - 1) ^ 2) / 2 := by
      have hca : 0 ≤ c - a := by linarith
      have hprod : 0 ≤ a * (c - a) := mul_nonneg ha0 hca
      positivity
    nlinarith
  linarith

/-- Direct `a,c` upper bound on the corner parameter `U` used in the final
mixed corner endpoint estimate of `proof.tex`.  The quarter-circle line only
requires the weaker bound `U ≤ 2 / 5`, which has this short numerator proof. -/
theorem mixed_corner_U_le_two_fifths_ac
    (a c : ℝ)
    (ha_pos : 0 < a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1) :
    0 ≤
      (a * (9 - c) - (1 - c) * (10 * c ^ 2 + 11 * c - 9)) /
        (10 * a * (1 + a + c)) := by
  have ha_nonneg : 0 ≤ a := le_of_lt ha_pos
  have hc_nonneg : 0 ≤ c := le_trans ha_nonneg hac
  have hc_le_one : c ≤ 1 := by nlinarith [hunit, hc_nonneg, sq_nonneg (c - 1)]
  have ha_ge_two : 2 * (1 - c) ≤ a :=
    ordered_unit_two_corner_deficit_le_a a c ha_nonneg hac hunit
  have hfactor_nonneg : 0 ≤ 27 - 13 * c - 10 * c ^ 2 := by nlinarith [hc_nonneg, hc_le_one]
  have hnum : 0 ≤ a * (9 - c) - (1 - c) * (10 * c ^ 2 + 11 * c - 9) := by
    have hone_minus_nonneg : 0 ≤ 1 - c := by linarith
    have hnine_minus_nonneg : 0 ≤ 9 - c := by linarith
    have hmul :
        2 * (1 - c) * (9 - c) ≤ a * (9 - c) :=
      mul_le_mul_of_nonneg_right ha_ge_two hnine_minus_nonneg
    have hcompare :
        (1 - c) * (10 * c ^ 2 + 11 * c - 9) ≤ 2 * (1 - c) * (9 - c) := by
      nlinarith
    linarith
  have hden_pos : 0 < 10 * a * (1 + a + c) := by positivity
  exact div_nonneg hnum (le_of_lt hden_pos)

/-- On the small interval used in the final mixed corner estimate, the
quarter-circle lies above the line `ν = 1/2 - ξ/2`. -/
theorem quarter_circle_above_half_minus_half
    (ξ : ℝ)
    (hξ0 : 0 ≤ ξ)
    (hξ1 : ξ ≤ (2 / 5 : ℝ)) :
    (1 / 2 : ℝ) - ξ / 2 ≤ Real.sqrt ((1 / 2 : ℝ) ^ 2 - ξ ^ 2) := by
  have hline_nonneg : 0 ≤ (1 / 2 : ℝ) - ξ / 2 := by linarith
  have hinside_nonneg : 0 ≤ (1 / 2 : ℝ) ^ 2 - ξ ^ 2 := by
    nlinarith [hξ0, hξ1]
  rw [Real.le_sqrt hline_nonneg hinside_nonneg]
  nlinarith [hξ0, hξ1]

/-- Direct `a,c` endpoint sign in the mixed corner-circle deficit estimate of
`proof.tex`.  This is the current written proof's monotone endpoint check after
reducing to `Y = 1 / h` and `X = (1 - c / h) / a`. -/
theorem mixed_corner_endpoint_deficit_ac_nonneg
    (a c : ℝ)
    (ha_pos : 0 < a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1) :
    0 ≤ (1 - c) * (3 * a + 2 * c ^ 2 - c - 1) /
      (4 * a * (1 + a + c)) := by
  have ha_nonneg : 0 ≤ a := le_of_lt ha_pos
  have hc_nonneg : 0 ≤ c := le_trans ha_nonneg hac
  have hc_le_one : c ≤ 1 := by
    have hc_sq : c ^ 2 ≤ 1 := by nlinarith [sq_nonneg a]
    nlinarith [hc_sq, hc_nonneg, sq_nonneg (c - 1)]
  have hone_minus_nonneg : 0 ≤ 1 - c := by linarith
  have ha_ge_one_minus_c : 1 - c ≤ a := by
    have hsq : (1 - c) ^ 2 ≤ a ^ 2 := by
      nlinarith
    nlinarith [ha_nonneg, hone_minus_nonneg, hsq]
  have hcompare : (1 - c) * (2 * c + 1) ≤ 3 * a := by
    have htwo_le : 2 * c + 1 ≤ 3 := by linarith
    nlinarith [hone_minus_nonneg, ha_ge_one_minus_c, htwo_le]
  have hlast : 0 ≤ 3 * a + 2 * c ^ 2 - c - 1 := by
    have hidentity :
        3 * a + 2 * c ^ 2 - c - 1 = 3 * a - (1 - c) * (2 * c + 1) := by
      ring
    rw [hidentity]
    linarith
  have hnum : 0 ≤ (1 - c) * (3 * a + 2 * c ^ 2 - c - 1) := by
    exact mul_nonneg hone_minus_nonneg hlast
  have hden_pos : 0 < 4 * a * (1 + a + c) := by positivity
  exact div_nonneg hnum (le_of_lt hden_pos)

/-- Direct `a,c` circular-excess sign for the opposite-tilt shadow vertex in
`proof.tex`.

In the circular-cap subcase, the preceding argument gives `a ≤ 1 / 2`.  After
using `a ^ 2 + c ^ 2 = 1`, the circular excess is
`(9 - B) / (2 * (1 + a + c)^2)`, where
`B = a(4c^2 + 3c + 1) + 4c^3 + 4c^2 + c`.  The proof below is the direct
estimate from the written proof: `a ≥ 3(1-c)`, hence
`B - 9 ≥ (1-c)(8c^2 + c - 6) ≥ 0`. -/
theorem mixed_opposite_tilt_vertex_circular_excess_ac_nonpos
    (a c : ℝ)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (ha_half : a ≤ (1 / 2 : ℝ))
    (hunit : a ^ 2 + c ^ 2 = 1) :
    (9 - (a * (4 * c ^ 2 + 3 * c + 1) + 4 * c ^ 3 + 4 * c ^ 2 + c)) /
      (2 * (1 + a + c) ^ 2) ≤ 0 := by
  have hc_nonneg : 0 ≤ c := le_trans ha0 hac
  have hc_le_one : c ≤ 1 := by nlinarith [hunit, hc_nonneg, sq_nonneg (c - 1)]
  have hc_sq_ge : (3 / 4 : ℝ) ≤ c ^ 2 := by nlinarith [hunit, ha0, ha_half]
  have hpoly_nonneg : 0 ≤ 8 * c ^ 2 + c - 6 := by nlinarith
  have hsq :
      (3 - a) ^ 2 ≤ (3 * c) ^ 2 := by
    nlinarith [hunit, ha0, ha_half]
  have hleft_nonneg : 0 ≤ 3 - a := by nlinarith
  have hright_nonneg : 0 ≤ 3 * c := by nlinarith
  have habs : |3 - a| ≤ |3 * c| := (sq_le_sq).1 hsq
  have hthree_c : 3 - a ≤ 3 * c := by
    simpa [abs_of_nonneg hleft_nonneg, abs_of_nonneg hright_nonneg] using habs
  have ha_ge_three : 3 * (1 - c) ≤ a := by nlinarith
  have hcoeff_nonneg : 0 ≤ 4 * c ^ 2 + 3 * c + 1 := by nlinarith
  have hbase_nonneg :
      0 ≤
        3 * (1 - c) * (4 * c ^ 2 + 3 * c + 1) +
          4 * c ^ 3 + 4 * c ^ 2 + c - 9 := by
    have hidentity :
        3 * (1 - c) * (4 * c ^ 2 + 3 * c + 1) +
            4 * c ^ 3 + 4 * c ^ 2 + c - 9 =
          (1 - c) * (8 * c ^ 2 + c - 6) := by
      ring
    rw [hidentity]
    exact mul_nonneg (by linarith) hpoly_nonneg
  have hB_nonneg :
      0 ≤
        a * (4 * c ^ 2 + 3 * c + 1) +
          4 * c ^ 3 + 4 * c ^ 2 + c - 9 := by
    have hmul_le :
        3 * (1 - c) * (4 * c ^ 2 + 3 * c + 1) ≤
          a * (4 * c ^ 2 + 3 * c + 1) :=
      mul_le_mul_of_nonneg_right ha_ge_three hcoeff_nonneg
    nlinarith
  have hnum_nonpos :
      9 - (a * (4 * c ^ 2 + 3 * c + 1) + 4 * c ^ 3 + 4 * c ^ 2 + c) ≤ 0 := by
    nlinarith
  have hden_nonneg : 0 ≤ 2 * (1 + a + c) ^ 2 := by positivity
  exact div_nonpos_of_nonpos_of_nonneg hnum_nonpos hden_nonneg

/-- Direct scalar inequality in the corner-square double-support branch of
`proof.tex`.

After using the adjacent side support `cX + aY ≥ 1` to substitute
`X = (1 - aY) / c`, the remaining excess in
`(X + Y) / 2 + X / (2c) ≥ 1` is affine in `Y`.  The proof in `proof.tex`
uses `a > c / 2` to make the coefficient nonpositive and then checks the
endpoint `Y = 1`. -/
theorem mixed_corner_double_support_excess_affine_nonneg
    (a c Y : ℝ)
    (hc_pos : 0 < c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hac : a ≤ c)
    (ha_lt_one : a < 1)
    (ha_gt_half_c : c / 2 < a)
    (hYlt : Y < 1) :
    0 ≤ (Y * (c ^ 2 - a * c - a) + 1 + c - 2 * c ^ 2) / (2 * c ^ 2) := by
  let B : ℝ := c ^ 2 - a * c - a
  have hc_nonneg : 0 ≤ c := le_of_lt hc_pos
  have hc_le_one : c ≤ 1 := by nlinarith [hunit, sq_nonneg (c - 1)]
  have hB_nonpos : B ≤ 0 := by
    have hB_lt : B < c * (c - 1) / 2 := by
      dsimp [B]
      nlinarith
    have htail_nonpos : c * (c - 1) / 2 ≤ 0 := by
      nlinarith
    linarith
  have hY_le_one : Y ≤ 1 := le_of_lt hYlt
  have hYB_ge_B : B ≤ Y * B := by
    have hprod_nonpos : B * (1 - Y) ≤ 0 := by
      exact mul_nonpos_of_nonpos_of_nonneg hB_nonpos (by linarith)
    nlinarith
  have hbase_identity :
      B + 1 + c - 2 * c ^ 2 = (c - a) * (1 - a) := by
    dsimp [B]
    nlinarith
  have hbase_nonneg : 0 ≤ B + 1 + c - 2 * c ^ 2 := by
    rw [hbase_identity]
    exact mul_nonneg (by linarith) (by linarith)
  have hnum_nonneg : 0 ≤ Y * B + 1 + c - 2 * c ^ 2 := by
    nlinarith
  have hden_nonneg : 0 ≤ 2 * c ^ 2 := by positivity
  exact div_nonneg hnum_nonneg hden_nonneg

/-- In the corner-square midpoint-exclusion argument of `proof.tex`, the
steeper side normal cannot be the side that excludes the midpoint: its
midpoint coordinate is bounded above by `Y / 2 < 1 / 2`. -/
theorem mixed_corner_steep_side_midpoint_coordinate_lt_one
    (X Y a c : ℝ)
    (hY_nonneg : 0 ≤ Y)
    (hYlt : Y < 1)
    (hX_nonneg : 0 ≤ X)
    (ha0 : 0 ≤ a)
    (hc_le_one : c ≤ 1) :
    c * Y - a * X < 1 := by
  have hcY_le_Y : c * Y ≤ Y := by
    simpa [one_mul] using mul_le_mul_of_nonneg_right hc_le_one hY_nonneg
  have haX_nonneg : 0 ≤ a * X := mul_nonneg ha0 hX_nonneg
  nlinarith

/-- In the corner-square midpoint-exclusion argument, an ordered unit normal
has first coordinate strictly less than `1`. -/
theorem mixed_corner_ordered_unit_a_lt_one
    (a c : ℝ)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1) :
    a < 1 := by
  by_contra hnot
  have ha_ge_one : 1 ≤ a := le_of_not_gt hnot
  have hc_ge_one : 1 ≤ c := le_trans ha_ge_one hac
  nlinarith [sq_nonneg (a - 1), sq_nonneg (c - 1), hunit]

/-- Corner-square horizontal-coordinate support branch in `proof.tex`.

If the corner square supplies the separating side against the side square
(`cX + aY ≥ 1`) and clears the fixed square by a horizontal coordinate side
(`ζ ≥ h`), then the doubled area is already at least `1`. -/
theorem mixed_corner_horizontal_support_forces_area
    (γ ζ X Y a c h : ℝ)
    (hgamma_half : (1 / 2 : ℝ) ≤ γ)
    (hzeta_h : h ≤ ζ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hY_lt_one : Y < 1)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hh : h = (1 + a + c) / 2)
    (hsupport : 1 ≤ c * X + a * Y) :
    1 ≤ ζ * X + γ * Y := by
  have hc_nonneg : 0 ≤ c := le_trans ha0 hac
  have hc_pos : 0 < c := by
    by_contra hnot
    have hc_le : c ≤ 0 := le_of_not_gt hnot
    have hc_zero : c = 0 := by linarith
    have ha_zero : a = 0 := by linarith
    nlinarith
  have hh_nonneg : 0 ≤ h := by
    rw [hh]
    nlinarith
  have hcx_lower : 1 - a * Y ≤ c * X := by
    nlinarith
  have hmain_lower :
      h * (1 - a * Y) + c * Y / 2 - c ≤ c * (h * X + Y / 2 - 1) := by
    have hmul := mul_le_mul_of_nonneg_left hcx_lower hh_nonneg
    nlinarith
  have hbase0 : 0 ≤ h - c := by
    rw [hh]
    nlinarith
  have hbase1 : 0 ≤ h * (1 - a) - c / 2 := by
    rw [hh]
    nlinarith [hunit, hc_nonneg, hac]
  have hleft_nonneg : 0 ≤ h * (1 - a * Y) + c * Y / 2 - c := by
    by_cases hcoeff : 0 ≤ c / 2 - h * a
    · have hdecomp :
          h * (1 - a * Y) + c * Y / 2 - c =
            (h - c) + Y * (c / 2 - h * a) := by
        ring
      rw [hdecomp]
      positivity
    · have hcoeff_lt : c / 2 - h * a < 0 := lt_of_not_ge hcoeff
      have hYcoeff : c / 2 - h * a < Y * (c / 2 - h * a) := by
        simpa [one_mul] using mul_lt_mul_of_neg_right hY_lt_one hcoeff_lt
      have hdecomp :
          h * (1 - a * Y) + c * Y / 2 - c =
            (h * (1 - a) - c / 2) + (Y * (c / 2 - h * a) - (c / 2 - h * a)) := by
        ring
      rw [hdecomp]
      nlinarith
  have hscaled : 0 ≤ c * (h * X + Y / 2 - 1) := by
    nlinarith
  have hhy : 1 ≤ h * X + Y / 2 := by
    nlinarith
  have hζX : h * X ≤ ζ * X := mul_le_mul_of_nonneg_right hzeta_h hX_nonneg
  have hγY : (1 / 2 : ℝ) * Y ≤ γ * Y :=
    mul_le_mul_of_nonneg_right hgamma_half hY_nonneg
  nlinarith

/-- Corner-square vertical-coordinate support branch.

If the corner center has horizontal clearance `γ ≥ h`, then the narrow mixed
displacement and the unit-distance condition already force doubled area at
least `1`.  This is the coordinate-symmetric companion to the horizontal
clearance estimate, but it does not need the midpoint-support inequality. -/
theorem mixed_corner_vertical_coordinate_forces_area
    (γ ζ X Y a c h : ℝ)
    (hgamma_h : h ≤ γ)
    (hzeta_half : (1 / 2 : ℝ) ≤ ζ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hnarrow : X + Y / 2 < 1)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hh : h = (1 + a + c) / 2) :
    1 ≤ ζ * X + γ * Y := by
  have hnarrow_bounds := mixed_narrow_of_unit_distance_and_support_bound X Y
    hX_nonneg hY_nonneg hunit_dist hnarrow
  have hend : 1 ≤ X / 2 + Y :=
    mixed_corner_arc_right_endpoint_bound X Y
      hX_nonneg hY_nonneg hunit_dist hnarrow_bounds.2
  have h_ge_one : 1 ≤ h := by
    rw [hh]
    nlinarith [hunit, ha0, hc0, sq_nonneg (a + c - 1)]
  have hζX : X / 2 ≤ ζ * X := by
    calc
      X / 2 = (1 / 2 : ℝ) * X := by ring
      _ ≤ ζ * X := mul_le_mul_of_nonneg_right hzeta_half hX_nonneg
  have hγY : Y ≤ γ * Y := by
    have h_one_le_gamma : 1 ≤ γ := le_trans h_ge_one hgamma_h
    simpa [one_mul] using mul_le_mul_of_nonneg_right h_one_le_gamma hY_nonneg
  nlinarith

/-- If the corner center has already crossed the line `γ = 1`, the narrow
mixed displacement alone forces doubled area at least `1`. -/
theorem mixed_corner_gamma_ge_one_forces_area
    (γ ζ X Y : ℝ)
    (hgamma_one : 1 ≤ γ)
    (hzeta_half : (1 / 2 : ℝ) ≤ ζ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hnarrow : X + Y / 2 < 1) :
    1 ≤ ζ * X + γ * Y := by
  have hnarrow_bounds := mixed_narrow_of_unit_distance_and_support_bound X Y
    hX_nonneg hY_nonneg hunit_dist hnarrow
  have hend : 1 ≤ X / 2 + Y :=
    mixed_corner_arc_right_endpoint_bound X Y
      hX_nonneg hY_nonneg hunit_dist hnarrow_bounds.2
  have hζX : X / 2 ≤ ζ * X := by
    calc
      X / 2 = (1 / 2 : ℝ) * X := by ring
      _ ≤ ζ * X := mul_le_mul_of_nonneg_right hzeta_half hX_nonneg
  have hγY : Y ≤ γ * Y := by
    simpa [one_mul] using mul_le_mul_of_nonneg_right hgamma_one hY_nonneg
  nlinarith

/-- In the steep corner-support case, if the horizontal displacement is at
least `1/2`, then top clearance already gives the area bound. -/
theorem mixed_steep_corner_top_large_X_endpoint
    (X Y a c h : ℝ)
    (hX_half : (1 / 2 : ℝ) ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hh : h = (1 + a + c) / 2)
    (hsupport : 1 ≤ c * X + a * Y) :
    1 ≤ h * X + Y / 2 := by
  have ha0 : 0 ≤ a := le_trans hc0 (le_of_lt hca)
  nlinarith [sq_nonneg (a - 1), sq_nonneg (c - 1), sq_nonneg (a + c - 1)]

/-- Steep corner-support endpoint estimate with the coefficient forced by
failed top clearance in the oblique residual branch.

The support line `cX + aY ≥ 1` and the strict bound `Y < 1` force
`X > (1-a)/c`.  At that endpoint the affine lower bound
`hX + kY`, with `h=(1+a+c)/2` and `k=(1+a-c)/2`, is exactly `1`. -/
theorem mixed_steep_support_endpoint_with_failed_top_slope
    (X Y a c h k : ℝ)
    (hY_lt_one : Y < 1)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hh : h = (1 + a + c) / 2)
    (hk : k = (1 + a - c) / 2)
    (hsupport : 1 ≤ c * X + a * Y) :
    1 ≤ h * X + k * Y := by
  have ha_pos : 0 < a := lt_of_le_of_lt hc0 hca
  have hc_pos : 0 < c := by
    by_contra hnot
    have hc_le : c ≤ 0 := le_of_not_gt hnot
    have hc_eq : c = 0 := le_antisymm hc_le hc0
    have haY_lt_a : a * Y < a := by
      simpa using mul_lt_mul_of_pos_left hY_lt_one ha_pos
    have hsupport0 : 1 ≤ a * Y := by
      simpa [hc_eq] using hsupport
    nlinarith
  have hk_pos : 0 < k := by
    rw [hk]
    nlinarith
  have hY_lower : (1 - c * X) / a ≤ Y := by
    rw [div_le_iff₀ ha_pos]
    nlinarith
  have hlower1 : h * X + k * ((1 - c * X) / a) ≤ h * X + k * Y := by
    have hmul := mul_le_mul_of_nonneg_left hY_lower (le_of_lt hk_pos)
    linarith
  have hidentity :
      h * X + k * ((1 - c * X) / a) = (k / a) * (1 + X) := by
    have hunitX : (a ^ 2 + c ^ 2) * X = 1 * X := by rw [hunit]
    rw [hh, hk]
    field_simp [ne_of_gt ha_pos]
    ring_nf at hunitX ⊢
    nlinarith
  have hX_lower : (1 - a) / c < X := by
    have haY_lt_a : a * Y < a := by
      simpa using mul_lt_mul_of_pos_left hY_lt_one ha_pos
    have hlt : c * X + a * Y < c * X + a := by
      linarith
    have hmain : 1 < c * X + a := lt_of_le_of_lt hsupport hlt
    rw [div_lt_iff₀ hc_pos]
    nlinarith
  have hendpoint_base : (k / a) * (1 + (1 - a) / c) = 1 := by
    rw [hk]
    field_simp [ne_of_gt ha_pos, ne_of_gt hc_pos]
    ring_nf
    nlinarith [hunit]
  have hendpoint_strict : 1 < (k / a) * (1 + X) := by
    have harg : 1 + (1 - a) / c < 1 + X := by
      linarith
    have hmul := mul_lt_mul_of_pos_left harg (div_pos hk_pos ha_pos)
    nlinarith
  linarith

/-- In the complementary steep oblique residual branch, the standard
unit-distance/narrow endpoint `1 ≤ X/2 + Y` is enough after multiplying the
oblique support by `Y/a`. -/
theorem mixed_steep_corner_oblique_large_slope_endpoint
    (X Y a c : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hnarrow : X + Y / 2 < 1)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1) :
    1 ≤ X / 2 + Y / 2 + Y / (2 * a) := by
  have ha_pos : 0 < a := lt_of_le_of_lt hc0 hca
  have ha0 : 0 ≤ a := le_of_lt ha_pos
  have ha_le_one : a ≤ 1 := by
    nlinarith [hunit, ha0, sq_nonneg (a - 1)]
  have hnarrow_bounds := mixed_narrow_of_unit_distance_and_support_bound X Y
    hX_nonneg hY_nonneg hunit_dist hnarrow
  have hend : 1 ≤ X / 2 + Y :=
    mixed_corner_arc_right_endpoint_bound X Y
      hX_nonneg hY_nonneg hunit_dist hnarrow_bounds.2
  have hY_le_scaled : Y ≤ Y / a := by
    rw [le_div_iff₀ ha_pos]
    nlinarith
  have hhalf : Y / 2 ≤ Y / (2 * a) := by
    have hhalf_raw : Y / 2 ≤ (Y / a) / 2 :=
      div_le_div_of_nonneg_right hY_le_scaled (by norm_num : (0 : ℝ) ≤ 2)
    have hrewrite : (Y / a) / 2 = Y / (2 * a) := by
      field_simp [ne_of_gt ha_pos]
    rwa [hrewrite] at hhalf_raw
  have hendpoint :
      X / 2 + Y ≤ X / 2 + Y / 2 + Y / (2 * a) := by
    nlinarith
  exact le_trans hend hendpoint

/-- Steep corner-square oblique-clearance residual branch.

When top clearance fails but oblique clearance holds, split according to the
relative slope of the displacement.  If `aX ≤ cY`, oblique clearance transfers
the failed top clearance into the coefficient `γ`.  If `cY ≤ aX`, multiplying
the oblique clearance inequality by `Y/a` gives enough of the extra corner
area directly. -/
theorem mixed_steep_corner_oblique_support_forces_area
    (γ ζ X Y a c h : ℝ)
    (hgamma_half : (1 / 2 : ℝ) ≤ γ)
    (hzeta_half : (1 / 2 : ℝ) ≤ ζ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hnarrow : X + Y / 2 < 1)
    (hY_lt_one : Y < 1)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hh : h = (1 + a + c) / 2)
    (htop_fail : ζ < h)
    (hoblique : (1 / 2 : ℝ) ≤ a * (γ - (1 / 2 : ℝ)) + c * (ζ - (1 / 2 : ℝ)))
    (hsupport : 1 ≤ c * X + a * Y) :
    1 ≤ ζ * X + γ * Y := by
  have ha_pos : 0 < a := lt_of_le_of_lt hc0 hca
  let k : ℝ := (1 + a - c) / 2
  by_cases hsmall : a * X ≤ c * Y
  · have hend : 1 ≤ h * X + k * Y :=
      mixed_steep_support_endpoint_with_failed_top_slope X Y a c h k
        hY_lt_one hc0 hca hunit hh rfl hsupport
    have htransfer : h * X + k * Y ≤ ζ * X + γ * Y := by
      let u : ℝ := (γ - (1 / 2 : ℝ)) - (a - c) / 2
      let v : ℝ := (ζ - (1 / 2 : ℝ)) - (a + c) / 2
      have hbase : 0 ≤ a * u + c * v := by
        dsimp [u, v]
        nlinarith [hunit]
      have hv_neg : v < 0 := by
        dsimp [v]
        rw [hh] at htop_fail
        linarith
      have hX_le : X ≤ c * Y / a := by
        have htmp : X * a ≤ c * Y := by nlinarith
        exact (le_div_iff₀ ha_pos).2 htmp
      have hu_lower : -(c * v / a) ≤ u := by
        have htmp : -(c * v) ≤ u * a := by nlinarith
        have hdiv := (div_le_iff₀ ha_pos).2 htmp
        simpa [neg_div] using hdiv
      have huY_lower : -(c * v / a) * Y ≤ u * Y :=
        mul_le_mul_of_nonneg_right hu_lower hY_nonneg
      have hv_expr_nonneg : 0 ≤ v * (X - c * Y / a) := by
        have hdiff : X - c * Y / a ≤ 0 := by linarith
        exact mul_nonneg_of_nonpos_of_nonpos (le_of_lt hv_neg) hdiff
      have hmain : 0 ≤ v * X + u * Y := by
        have hscaled : v * X - (c * v / a) * Y ≤ v * X + u * Y := by
          linarith
        have hidentity : v * X - (c * v / a) * Y = v * (X - c * Y / a) := by
          ring
        nlinarith
      have harea_identity :
          ζ * X + γ * Y - (h * X + k * Y) = v * X + u * Y := by
        dsimp [u, v, k]
        rw [hh]
        ring
      nlinarith
    exact le_trans hend htransfer
  · have hlarge : c * Y ≤ a * X := le_of_lt (lt_of_not_ge hsmall)
    have hend : 1 ≤ X / 2 + Y / 2 + Y / (2 * a) :=
      mixed_steep_corner_oblique_large_slope_endpoint X Y a c
        hX_nonneg hY_nonneg hunit_dist hnarrow hc0 hca hunit
    have htransfer :
        X / 2 + Y / 2 + Y / (2 * a) ≤ ζ * X + γ * Y := by
      let ξ : ℝ := γ - (1 / 2 : ℝ)
      let ν : ℝ := ζ - (1 / 2 : ℝ)
      have hξ0 : 0 ≤ ξ := by dsimp [ξ]; linarith
      have hν0 : 0 ≤ ν := by dsimp [ν]; linarith
      have hob : (1 / 2 : ℝ) ≤ a * ξ + c * ν := by
        simpa [ξ, ν] using hoblique
      have hscaled : Y / (2 * a) ≤ (Y / a) * (a * ξ + c * ν) := by
        have hYa_nonneg : 0 ≤ Y / a := div_nonneg hY_nonneg (le_of_lt ha_pos)
        have hmul := mul_le_mul_of_nonneg_left hob hYa_nonneg
        have hrewrite : (Y / a) * (1 / 2 : ℝ) = Y / (2 * a) := by
          field_simp [ne_of_gt ha_pos]
        nlinarith
      have hYscaled : (Y / a) * (a * ξ + c * ν) ≤ ξ * Y + ν * X := by
        have hcY_div : c * Y / a ≤ X := by
          have htmp : c * Y ≤ X * a := by nlinarith
          exact (div_le_iff₀ ha_pos).2 htmp
        have hνscaled : (c * Y / a) * ν ≤ X * ν :=
          mul_le_mul_of_nonneg_right hcY_div hν0
        have hidentity :
            (Y / a) * (a * ξ + c * ν) = ξ * Y + (c * Y / a) * ν := by
          field_simp [ne_of_gt ha_pos]
        nlinarith
      have hextra : Y / (2 * a) ≤ ξ * Y + ν * X := le_trans hscaled hYscaled
      have harea_identity :
          ζ * X + γ * Y = X / 2 + Y / 2 + (ν * X + ξ * Y) := by
        dsimp [ξ, ν]
        ring
      rw [harea_identity]
      nlinarith
    exact le_trans hend htransfer

set_option maxHeartbeats 800000 in
-- The proof combines a field-normalized affine substitution with nonlinear
-- endpoint arithmetic; the local heartbeat increase is for those arithmetic
-- normalizations only.
/-- Corner-square oblique-clearance branch in `proof.tex`.

If the corner square supplies the adjacent support against the side square
(`cX + aY ≥ 1`) and clears the fixed square by the northeast oblique support
(`a(γ-1/2)+c(ζ-1/2) ≥ 1/2`), then the doubled area is already at least `1`. -/
theorem mixed_corner_oblique_support_forces_area
    (γ ζ X Y a c : ℝ)
    (hgamma_half : (1 / 2 : ℝ) ≤ γ)
    (hzeta_half : (1 / 2 : ℝ) ≤ ζ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hnarrow : X + Y / 2 < 1)
    (hY_lt_one : Y < 1)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hoblique : (1 / 2 : ℝ) ≤ a * (γ - (1 / 2 : ℝ)) + c * (ζ - (1 / 2 : ℝ)))
    (hsupport : 1 ≤ c * X + a * Y) :
    1 ≤ ζ * X + γ * Y := by
  let ξ : ℝ := γ - (1 / 2 : ℝ)
  let ν : ℝ := ζ - (1 / 2 : ℝ)
  have hξ0 : 0 ≤ ξ := by dsimp [ξ]; linarith
  have hν0 : 0 ≤ ν := by dsimp [ν]; linarith
  have hoblique_xi : (1 / 2 : ℝ) ≤ a * ξ + c * ν := by
    simpa [ξ, ν] using hoblique
  have hc_nonneg : 0 ≤ c := le_trans ha0 hac
  have hc_pos : 0 < c := by nlinarith [hunit, ha0, hac]
  have hc_le_one : c ≤ 1 := by nlinarith [hunit, hc_nonneg, sq_nonneg (c - 1)]
  have hnarrow_bounds := mixed_narrow_of_unit_distance_and_support_bound X Y
    hX_nonneg hY_nonneg hunit_dist hnarrow
  have hX_lt_Y : X < Y := by nlinarith [hnarrow_bounds.1, hnarrow_bounds.2]
  have ha_gt_half_c : c / 2 < a := by
    by_contra hnot
    have ha_le_half_c : a ≤ c / 2 := le_of_not_gt hnot
    have hsupport_lt : c * X + a * Y < 1 := by
      have hX_upper : X < 1 - Y / 2 := by linarith
      have hfirst : c * X < c * (1 - Y / 2) := by
        exact mul_lt_mul_of_pos_left hX_upper hc_pos
      have hcoeff_nonpos : a - c / 2 ≤ 0 := by linarith
      have hsecond : (a - c / 2) * Y ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hcoeff_nonpos hY_nonneg
      have hrewrite : c * (1 - Y / 2) + a * Y = c + (a - c / 2) * Y := by ring
      nlinarith
    nlinarith
  have ha_lt_one : a < 1 :=
    mixed_corner_ordered_unit_a_lt_one a c hac hunit
  have hX_lower : (1 - a * Y) / c ≤ X := by
    rw [div_le_iff₀ hc_pos]
    nlinarith
  have hexcess :=
    mixed_corner_double_support_excess_affine_nonneg a c Y
      hc_pos hunit hac ha_lt_one ha_gt_half_c hY_lt_one
  have hDS2 : 1 ≤ (X + Y) / 2 + X / (2 * c) := by
    have hlower :
        ((1 - a * Y) / c + Y) / 2 + ((1 - a * Y) / c) / (2 * c) - 1 ≤
          (X + Y) / 2 + X / (2 * c) - 1 := by
      have hhalf : ((1 - a * Y) / c + Y) / 2 ≤ (X + Y) / 2 := by
        nlinarith
      have hden_pos : 0 < 2 * c := by positivity
      have hfrac : ((1 - a * Y) / c) / (2 * c) ≤ X / (2 * c) := by
        exact div_le_div_of_nonneg_right hX_lower (le_of_lt hden_pos)
      nlinarith
    have hidentity :
        ((1 - a * Y) / c + Y) / 2 + ((1 - a * Y) / c) / (2 * c) - 1 =
          (Y * (c ^ 2 - a * c - a) + 1 + c - 2 * c ^ 2) / (2 * c ^ 2) := by
      field_simp [ne_of_gt hc_pos]
      ring
    have hnonneg :
        0 ≤ ((1 - a * Y) / c + Y) / 2 + ((1 - a * Y) / c) / (2 * c) - 1 := by
      nlinarith [hidentity, hexcess]
    nlinarith
  have hcorner_support :
      X / (2 * c) ≤ ν * X + ξ * Y := by
    have hY_ge_scaled : (a / c) * X ≤ Y := by
      have ha_over_c_le_one : a / c ≤ 1 := by
        rw [div_le_one₀ hc_pos]
        exact hac
      have hscaled_le_X : (a / c) * X ≤ 1 * X :=
        mul_le_mul_of_nonneg_right ha_over_c_le_one hX_nonneg
      nlinarith
    have hξ_scaled : (a / c * X) * ξ ≤ Y * ξ :=
      mul_le_mul_of_nonneg_right hY_ge_scaled hξ0
    have hmul_oblique : X / (2 * c) ≤ (X / c) * (a * ξ + c * ν) := by
      have hXc_nonneg : 0 ≤ X / c := div_nonneg hX_nonneg hc_nonneg
      have hmul := mul_le_mul_of_nonneg_left hoblique_xi hXc_nonneg
      have hhalf_eq : (X / c) * (1 / 2 : ℝ) = X / (2 * c) := by
        field_simp [ne_of_gt hc_pos]
      nlinarith
    have hexpand : (X / c) * (a * ξ + c * ν) = ν * X + (a / c * X) * ξ := by
      field_simp [ne_of_gt hc_pos]
      ring
    nlinarith
  have harea_decomp :
      ζ * X + γ * Y = (X + Y) / 2 + (ν * X + ξ * Y) := by
    dsimp [ξ, ν]
    ring
  rw [harea_decomp]
  nlinarith

end CenterAreaLemma
