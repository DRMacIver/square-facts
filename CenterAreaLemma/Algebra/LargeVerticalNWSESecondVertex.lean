import CenterAreaLemma.Algebra.LargeVerticalNWSESecondVertexQuotient
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section

namespace CenterAreaLemma

abbrev large_vertical_nw_se_second_vertex_target_q2 (X p : ℝ) : ℝ :=
  X - X ^ 2 - p ^ 2 * X + p ^ 2 * X ^ 2

abbrev large_vertical_nw_se_second_vertex_target_q1 (X p : ℝ) : ℝ :=
  -X - 4 * p * X + 4 * p * X ^ 2 + 4 * p ^ 2 - 3 * p ^ 2 * X

abbrev large_vertical_nw_se_second_vertex_sep_q2 (X p : ℝ) : ℝ :=
  -2 - X - 2 * p - 8 * p ^ 2 - 2 * p ^ 2 * X -
    2 * p ^ 3 - 2 * p ^ 4 - p ^ 4 * X

abbrev large_vertical_nw_se_second_vertex_sep_q1 (X p : ℝ) : ℝ :=
  -2 + 4 * X - 6 * p + 4 * p * X - 2 * p ^ 2 +
    4 * p ^ 2 * X + 2 * p ^ 3 + 4 * p ^ 3 * X

abbrev large_vertical_nw_se_second_vertex_sep_q0 (X p : ℝ) : ℝ :=
  X + 6 * p ^ 2 + 2 * p ^ 2 * X + 2 * p ^ 4 + p ^ 4 * X

abbrev large_vertical_nw_se_second_vertex_num (X p : ℝ) : ℝ :=
  let A : ℝ := large_vertical_nw_se_second_vertex_target_q2 X p
  let B : ℝ := large_vertical_nw_se_second_vertex_target_q1 X p
  let Sa : ℝ := large_vertical_nw_se_second_vertex_sep_q2 X p
  let Sb : ℝ := large_vertical_nw_se_second_vertex_sep_q1 X p
  let Sc : ℝ := large_vertical_nw_se_second_vertex_sep_q0 X p
  Sa * B ^ 2 - 2 * Sb * B * A + 4 * Sc * A ^ 2

abbrev large_vertical_nw_se_second_vertex_boundary_poly (p : ℝ) : ℝ :=
  -24 * p ^ 2 - 336 * p ^ 3 - 2128 * p ^ 4 - 7648 * p ^ 5 -
    15264 * p ^ 6 - 10752 * p ^ 7 + 26448 * p ^ 8 + 81056 * p ^ 9 +
    69576 * p ^ 10 - 79504 * p ^ 11 - 265760 * p ^ 12 -
    231872 * p ^ 13 + 106240 * p ^ 14 + 423552 * p ^ 15 +
    326048 * p ^ 16 - 93120 * p ^ 17 - 331272 * p ^ 18 -
    171120 * p ^ 19 + 82800 * p ^ 20 + 137120 * p ^ 21 +
    43680 * p ^ 22 - 30336 * p ^ 23 - 36336 * p ^ 24 -
    16608 * p ^ 25 - 4008 * p ^ 26 - 432 * p ^ 27

theorem large_vertical_nw_se_second_support_den_pos
    (p : ℝ)
    (hp0 : 0 ≤ p)
    (hp_lt_two_thirds : p < (2 / 3 : ℝ)) :
    0 < large_vertical_nw_se_second_support_den p := by
  have hp_le_one : p ≤ 1 := by linarith
  have hp_sq_le_one : p ^ 2 ≤ 1 := by nlinarith
  have hp4_le_p2 : p ^ 4 ≤ p ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hp_sq_le_one (sq_nonneg p)
    nlinarith
  dsimp [large_vertical_nw_se_second_support_den]
  nlinarith [sq_nonneg p]

theorem large_vertical_nw_se_second_vertex_boundary_scaled_identity
    (p : ℝ)
    (hden_ne : large_vertical_nw_se_second_support_den p ≠ 0) :
    large_vertical_nw_se_second_support_den p ^ 5 *
        large_vertical_nw_se_second_vertex_num
          (large_vertical_nw_se_second_support_boundary p) p =
      large_vertical_nw_se_second_vertex_boundary_poly p := by
  dsimp [large_vertical_nw_se_second_vertex_num,
    large_vertical_nw_se_second_vertex_target_q2,
    large_vertical_nw_se_second_vertex_target_q1,
    large_vertical_nw_se_second_vertex_sep_q2,
    large_vertical_nw_se_second_vertex_sep_q1,
    large_vertical_nw_se_second_vertex_sep_q0,
    large_vertical_nw_se_second_support_boundary,
    large_vertical_nw_se_second_support_num,
    large_vertical_nw_se_second_support_den,
    large_vertical_nw_se_second_vertex_boundary_poly]
  field_simp [hden_ne]
  ring

theorem large_vertical_nw_se_second_vertex_difference_quotient_identity
    (X p : ℝ) :
    large_vertical_nw_se_second_support_den p ^ 5 *
        large_vertical_nw_se_second_vertex_num X p -
      large_vertical_nw_se_second_vertex_boundary_poly p =
    (large_vertical_nw_se_second_support_den p * X -
        large_vertical_nw_se_second_support_num p) *
      large_vertical_nw_se_second_vertex_difference_quotient X p := by
  dsimp [large_vertical_nw_se_second_vertex_num,
    large_vertical_nw_se_second_vertex_target_q2,
    large_vertical_nw_se_second_vertex_target_q1,
    large_vertical_nw_se_second_vertex_sep_q2,
    large_vertical_nw_se_second_vertex_sep_q1,
    large_vertical_nw_se_second_vertex_sep_q0,
    large_vertical_nw_se_second_support_num,
    large_vertical_nw_se_second_support_den,
    large_vertical_nw_se_second_vertex_boundary_poly,
    large_vertical_nw_se_second_vertex_difference_quotient]
  ring

theorem large_vertical_nw_se_second_vertex_boundary_poly_nonpos
    (p : ℝ)
    (hp0 : 0 ≤ p)
    (hp_lt_two_thirds : p < (2 / 3 : ℝ))
    (_hboundary_lt_half :
      large_vertical_nw_se_second_support_boundary p < (1 / 2 : ℝ)) :
    large_vertical_nw_se_second_vertex_boundary_poly p ≤ 0 := by
  let t : ℝ := 3 * p / 2
  have ht0 : 0 ≤ t := by
    dsimp [t]
    nlinarith
  have ht1 : 0 ≤ (1 : ℝ) - t := by
    dsimp [t]
    nlinarith
  have hbern :
      -large_vertical_nw_se_second_vertex_boundary_poly p =
        8 * p ^ 2 *
          (3 * t ^ (0 : Nat) * ((1 : ℝ) - t) ^ (25 : Nat)
            + 103 * t ^ (1 : Nat) * ((1 : ℝ) - t) ^ (24 : Nat)
            + (15212 / 9 : ℝ) * t ^ (2 : Nat) * ((1 : ℝ) - t) ^ (23 : Nat)
            + (476020 / 27 : ℝ) * t ^ (3 : Nat) * ((1 : ℝ) - t) ^ (22 : Nat)
            + (3540802 / 27 : ℝ) * t ^ (4 : Nat) * ((1 : ℝ) - t) ^ (21 : Nat)
            + (59924942 / 81 : ℝ) * t ^ (5 : Nat) * ((1 : ℝ) - t) ^ (20 : Nat)
            + (798713108 / 243 : ℝ) * t ^ (6 : Nat) * ((1 : ℝ) - t) ^ (19 : Nat)
            + (25784011300 / 2187 : ℝ) * t ^ (7 : Nat) * ((1 : ℝ) - t) ^ (18 : Nat)
            + (75945689231 / 2187 : ℝ) * t ^ (8 : Nat) * ((1 : ℝ) - t) ^ (17 : Nat)
            + (1672843952347 / 19683 : ℝ) * t ^ (9 : Nat) * ((1 : ℝ) - t) ^ (16 : Nat)
            + (10288449257176 / 59049 : ℝ) * t ^ (10 : Nat) * ((1 : ℝ) - t) ^ (15 : Nat)
            + (53282211289832 / 177147 : ℝ) * t ^ (11 : Nat) * ((1 : ℝ) - t) ^ (14 : Nat)
            + (233039847822676 / 531441 : ℝ) * t ^ (12 : Nat) * ((1 : ℝ) - t) ^ (13 : Nat)
            + (95736277051628 / 177147 : ℝ) * t ^ (13 : Nat) * ((1 : ℝ) - t) ^ (12 : Nat)
            + (2690943821956568 / 4782969 : ℝ) * t ^ (14 : Nat) * ((1 : ℝ) - t) ^ (11 : Nat)
            + (786806717192872 / 1594323 : ℝ) * t ^ (15 : Nat) * ((1 : ℝ) - t) ^ (10 : Nat)
            + (579109001974775 / 1594323 : ℝ) * t ^ (16 : Nat) * ((1 : ℝ) - t) ^ (9 : Nat)
            + (9598897812703465 / 43046721 : ℝ) * t ^ (17 : Nat) * ((1 : ℝ) - t) ^ (8 : Nat)
            + (4875301381406428 / 43046721 : ℝ) * t ^ (18 : Nat) * ((1 : ℝ) - t) ^ (7 : Nat)
            + (54716027203416484 / 1162261467 : ℝ) * t ^ (19 : Nat) * ((1 : ℝ) - t) ^ (6 : Nat)
            + (18338882312594626 / 1162261467 : ℝ) * t ^ (20 : Nat) * ((1 : ℝ) - t) ^ (5 : Nat)
            + (14551752883235150 / 3486784401 : ℝ) * t ^ (21 : Nat) * ((1 : ℝ) - t) ^ (4 : Nat)
            + (8810685417966500 / 10460353203 : ℝ) * t ^ (22 : Nat) * ((1 : ℝ) - t) ^ (3 : Nat)
            + (3841718092757500 / 31381059609 : ℝ) * t ^ (23 : Nat) * ((1 : ℝ) - t) ^ (2 : Nat)
            + (1077112262590625 / 94143178827 : ℝ) * t ^ (24 : Nat) * ((1 : ℝ) - t) ^ (1 : Nat)
            + (48577365678125 / 94143178827 : ℝ) * t ^ (25 : Nat) * ((1 : ℝ) - t) ^ (0 : Nat)) := by
    dsimp [large_vertical_nw_se_second_vertex_boundary_poly, t]
    ring
  have hnonneg : 0 ≤ -large_vertical_nw_se_second_vertex_boundary_poly p := by
    rw [hbern]
    positivity
  linarith

theorem large_vertical_nw_se_second_vertex_boundary_num_nonpos
    (p : ℝ)
    (hp0 : 0 ≤ p)
    (hp_lt_two_thirds : p < (2 / 3 : ℝ))
    (hboundary_lt_half :
      large_vertical_nw_se_second_support_boundary p < (1 / 2 : ℝ)) :
    large_vertical_nw_se_second_vertex_num
      (large_vertical_nw_se_second_support_boundary p) p ≤ 0 := by
  have hden_pos :
      0 < large_vertical_nw_se_second_support_den p :=
    large_vertical_nw_se_second_support_den_pos p hp0 hp_lt_two_thirds
  have hden_ne : large_vertical_nw_se_second_support_den p ≠ 0 :=
    ne_of_gt hden_pos
  let E : ℝ :=
    large_vertical_nw_se_second_vertex_num
      (large_vertical_nw_se_second_support_boundary p) p
  have hpoly_nonpos :
      large_vertical_nw_se_second_vertex_boundary_poly p ≤ 0 :=
    large_vertical_nw_se_second_vertex_boundary_poly_nonpos
      p hp0 hp_lt_two_thirds hboundary_lt_half
  have hscaled_nonpos :
      large_vertical_nw_se_second_support_den p ^ 5 * E ≤
        large_vertical_nw_se_second_support_den p ^ 5 * 0 := by
    dsimp [E]
    rw [mul_zero]
    rw [large_vertical_nw_se_second_vertex_boundary_scaled_identity p hden_ne]
    exact hpoly_nonpos
  have hscale_pos : 0 < large_vertical_nw_se_second_support_den p ^ 5 :=
    pow_pos hden_pos 5
  have hE_nonpos : E ≤ 0 :=
    (mul_le_mul_iff_right₀ hscale_pos).mp hscaled_nonpos
  simpa [E] using hE_nonpos

theorem large_vertical_nw_se_second_vertex_difference_quotient_nonpos
    (X p : ℝ)
    (hX_lt_half : X < (1 / 2 : ℝ))
    (hp0 : 0 ≤ p)
    (hp_lt_two_thirds : p < (2 / 3 : ℝ))
    (hsupport_boundary_le_X :
      large_vertical_nw_se_second_support_boundary p ≤ X) :
    large_vertical_nw_se_second_vertex_difference_quotient X p ≤ 0 := by
  let D : ℝ := large_vertical_nw_se_second_support_den p
  let U : ℝ := large_vertical_nw_se_second_support_num p
  let z : ℝ := 2 * (D * X - U) / (D - 2 * U)
  have hD_pos : 0 < D := by
    dsimp [D]
    exact large_vertical_nw_se_second_support_den_pos p hp0 hp_lt_two_thirds
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  have hboundary_lt_half :
      large_vertical_nw_se_second_support_boundary p < (1 / 2 : ℝ) :=
    lt_of_le_of_lt hsupport_boundary_le_X hX_lt_half
  have hboundary_lt_half' : U / D < (1 / 2 : ℝ) := by
    simpa [D, U, large_vertical_nw_se_second_support_boundary] using
      hboundary_lt_half
  have hden_z_pos : 0 < D - 2 * U := by
    rw [div_lt_iff₀ hD_pos] at hboundary_lt_half'
    nlinarith
  have hden_z_ne : D - 2 * U ≠ 0 := ne_of_gt hden_z_pos
  have hDX_minus_U_nonneg : 0 ≤ D * X - U := by
    have hle : U / D ≤ X := by
      simpa [D, U, large_vertical_nw_se_second_support_boundary] using
        hsupport_boundary_le_X
    rw [div_le_iff₀ hD_pos] at hle
    nlinarith
  have hz0 : 0 ≤ z := by
    dsimp [z]
    exact div_nonneg
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hDX_minus_U_nonneg)
      (le_of_lt hden_z_pos)
  have hnum_le_den : 2 * (D * X - U) ≤ D - 2 * U := by
    have hDX_lt_halfD : D * X < D * (1 / 2 : ℝ) :=
      mul_lt_mul_of_pos_left hX_lt_half hD_pos
    nlinarith
  have hz1 : 0 ≤ (1 : ℝ) - z := by
    dsimp [z]
    have hle : 2 * (D * X - U) / (D - 2 * U) ≤ (1 : ℝ) := by
      rw [div_le_iff₀ hden_z_pos]
      simpa using hnum_le_den
    linarith
  have hsubst :
      (2 * large_vertical_nw_se_second_support_num p +
          z * (large_vertical_nw_se_second_support_den p -
            2 * large_vertical_nw_se_second_support_num p)) /
        (2 * large_vertical_nw_se_second_support_den p) = X := by
    change (2 * U + z * (D - 2 * U)) / (2 * D) = X
    dsimp [z]
    field_simp [hD_ne, hden_z_ne]
    ring
  have hquot_subst :=
    large_vertical_nw_se_second_vertex_difference_quotient_subst_nonpos
      p z hp0 hp_lt_two_thirds hz0 hz1
  rw [hsubst] at hquot_subst
  exact hquot_subst

theorem large_vertical_nw_se_second_vertex_num_antitone_from_support_boundary
    (X p : ℝ)
    (hX_lt_half : X < (1 / 2 : ℝ))
    (hp0 : 0 ≤ p)
    (hp_lt_two_thirds : p < (2 / 3 : ℝ))
    (hsupport_boundary_le_X :
      large_vertical_nw_se_second_support_boundary p ≤ X) :
    large_vertical_nw_se_second_vertex_num X p ≤
      large_vertical_nw_se_second_vertex_num
        (large_vertical_nw_se_second_support_boundary p) p := by
  have hden_pos :
      0 < large_vertical_nw_se_second_support_den p :=
    large_vertical_nw_se_second_support_den_pos p hp0 hp_lt_two_thirds
  have hden_ne : large_vertical_nw_se_second_support_den p ≠ 0 :=
    ne_of_gt hden_pos
  have hscale_pos : 0 < large_vertical_nw_se_second_support_den p ^ 5 :=
    pow_pos hden_pos 5
  have hsupport_scaled_nonneg :
      0 ≤ large_vertical_nw_se_second_support_den p * X -
        large_vertical_nw_se_second_support_num p := by
    dsimp [large_vertical_nw_se_second_support_boundary] at hsupport_boundary_le_X
    rw [div_le_iff₀ hden_pos] at hsupport_boundary_le_X
    nlinarith
  have hquot_nonpos :
      large_vertical_nw_se_second_vertex_difference_quotient X p ≤ 0 :=
    large_vertical_nw_se_second_vertex_difference_quotient_nonpos
      X p hX_lt_half hp0 hp_lt_two_thirds hsupport_boundary_le_X
  have hproduct_nonpos :
      (large_vertical_nw_se_second_support_den p * X -
          large_vertical_nw_se_second_support_num p) *
        large_vertical_nw_se_second_vertex_difference_quotient X p ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hsupport_scaled_nonneg hquot_nonpos
  have hscaled_difference_nonpos :
      large_vertical_nw_se_second_support_den p ^ 5 *
          (large_vertical_nw_se_second_vertex_num X p -
            large_vertical_nw_se_second_vertex_num
              (large_vertical_nw_se_second_support_boundary p) p) ≤ 0 := by
    have hboundary_scaled :=
      large_vertical_nw_se_second_vertex_boundary_scaled_identity p hden_ne
    have hquotient_identity :=
      large_vertical_nw_se_second_vertex_difference_quotient_identity X p
    have hscaled_eq :
        large_vertical_nw_se_second_support_den p ^ 5 *
            (large_vertical_nw_se_second_vertex_num X p -
              large_vertical_nw_se_second_vertex_num
                (large_vertical_nw_se_second_support_boundary p) p) =
          (large_vertical_nw_se_second_support_den p * X -
              large_vertical_nw_se_second_support_num p) *
            large_vertical_nw_se_second_vertex_difference_quotient X p := by
      rw [mul_sub, hboundary_scaled]
      exact hquotient_identity
    rw [hscaled_eq]
    exact hproduct_nonpos
  have hscaled_difference_nonpos' :
      large_vertical_nw_se_second_support_den p ^ 5 *
          (large_vertical_nw_se_second_vertex_num X p -
            large_vertical_nw_se_second_vertex_num
              (large_vertical_nw_se_second_support_boundary p) p) ≤
        large_vertical_nw_se_second_support_den p ^ 5 * 0 := by
    simpa using hscaled_difference_nonpos
  have hdifference_nonpos :
      large_vertical_nw_se_second_vertex_num X p -
        large_vertical_nw_se_second_vertex_num
          (large_vertical_nw_se_second_support_boundary p) p ≤ 0 :=
    (mul_le_mul_iff_right₀ hscale_pos).mp hscaled_difference_nonpos'
  linarith

theorem large_vertical_nw_se_second_vertex_num_nonpos_of_support
    (X p : ℝ)
    (hX_lt_half : X < (1 / 2 : ℝ))
    (hp0 : 0 ≤ p)
    (hp_lt_two_thirds : p < (2 / 3 : ℝ))
    (hsupport_num_pos :
      0 < X * large_vertical_nw_se_second_support_den p -
        large_vertical_nw_se_second_support_num p) :
    large_vertical_nw_se_second_vertex_num X p ≤ 0 := by
  have hden_pos :
      0 < large_vertical_nw_se_second_support_den p :=
    large_vertical_nw_se_second_support_den_pos p hp0 hp_lt_two_thirds
  have hboundary_lt_X :
      large_vertical_nw_se_second_support_boundary p < X := by
    dsimp [large_vertical_nw_se_second_support_boundary]
    rw [div_lt_iff₀ hden_pos]
    linarith
  have hboundary_le_X :
      large_vertical_nw_se_second_support_boundary p ≤ X :=
    le_of_lt hboundary_lt_X
  have hboundary_lt_half :
      large_vertical_nw_se_second_support_boundary p < (1 / 2 : ℝ) :=
    lt_trans hboundary_lt_X hX_lt_half
  have hboundary_nonpos :
      large_vertical_nw_se_second_vertex_num
        (large_vertical_nw_se_second_support_boundary p) p ≤ 0 :=
    large_vertical_nw_se_second_vertex_boundary_num_nonpos
      p hp0 hp_lt_two_thirds hboundary_lt_half
  have hmono :
      large_vertical_nw_se_second_vertex_num X p ≤
        large_vertical_nw_se_second_vertex_num
          (large_vertical_nw_se_second_support_boundary p) p :=
    large_vertical_nw_se_second_vertex_num_antitone_from_support_boundary
      X p hX_lt_half hp0 hp_lt_two_thirds hboundary_le_X
  exact le_trans hmono hboundary_nonpos

end CenterAreaLemma
