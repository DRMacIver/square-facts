import CenterAreaLemma.Algebra.LargeVerticalNWSESecondVertex
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

noncomputable section

namespace CenterAreaLemma

abbrev large_vertical_nw_se_second_margin_target_q0 (X p : ℝ) : ℝ :=
  X ^ 2 - p ^ 2 * X ^ 2

abbrev large_vertical_nw_se_second_margin_poly (X p : ℝ) : ℝ :=
  16 * X ^ 6 * p ^ 10 + 16 * X ^ 6 * p ^ 9 + 36 * X ^ 6 * p ^ 8 +
    16 * X ^ 6 * p ^ 7 + 16 * X ^ 6 * p ^ 6 - 16 * X ^ 6 * p ^ 5 -
    8 * X ^ 6 * p ^ 4 - 16 * X ^ 6 * p ^ 3 + 4 * X ^ 6 -
    12 * X ^ 5 * p ^ 11 + 10 * X ^ 5 * p ^ 10 - 32 * X ^ 5 * p ^ 9 +
    50 * X ^ 5 * p ^ 8 - 8 * X ^ 5 * p ^ 7 + 84 * X ^ 5 * p ^ 6 +
    16 * X ^ 5 * p ^ 5 + 52 * X ^ 5 * p ^ 4 - 12 * X ^ 5 * p ^ 3 +
    2 * X ^ 5 * p ^ 2 - 16 * X ^ 5 * p - 6 * X ^ 5 +
    2 * X ^ 4 * p ^ 12 - 15 * X ^ 4 * p ^ 11 - 41 * X ^ 4 * p ^ 10 -
    137 * X ^ 4 * p ^ 9 - 157 * X ^ 4 * p ^ 8 - 222 * X ^ 4 * p ^ 7 -
    106 * X ^ 4 * p ^ 6 - 74 * X ^ 4 * p ^ 5 + 24 * X ^ 4 * p ^ 4 +
    45 * X ^ 4 * p ^ 3 + 19 * X ^ 4 * p ^ 2 + 19 * X ^ 4 * p +
    3 * X ^ 4 + 2 * X ^ 3 * p ^ 12 + 44 * X ^ 3 * p ^ 11 +
    33 * X ^ 3 * p ^ 10 + 182 * X ^ 3 * p ^ 9 + 47 * X ^ 3 * p ^ 8 +
    140 * X ^ 3 * p ^ 7 - 134 * X ^ 3 * p ^ 6 - 48 * X ^ 3 * p ^ 5 -
    176 * X ^ 3 * p ^ 4 - 56 * X ^ 3 * p ^ 3 - 27 * X ^ 3 * p ^ 2 -
    6 * X ^ 3 * p - X ^ 3 - 12 * X ^ 2 * p ^ 12 +
    22 * X ^ 2 * p ^ 11 - 12 * X ^ 2 * p ^ 10 + 208 * X ^ 2 * p ^ 9 +
    160 * X ^ 2 * p ^ 8 + 468 * X ^ 2 * p ^ 7 + 296 * X ^ 2 * p ^ 6 +
    288 * X ^ 2 * p ^ 5 + 140 * X ^ 2 * p ^ 4 + 38 * X ^ 2 * p ^ 3 +
    4 * X ^ 2 * p ^ 2 - 8 * X * p ^ 12 - 52 * X * p ^ 11 -
    116 * X * p ^ 10 - 300 * X * p ^ 9 - 348 * X * p ^ 8 -
    460 * X * p ^ 7 - 204 * X * p ^ 6 - 148 * X * p ^ 5 -
    28 * X * p ^ 4 + 16 * p ^ 12 + 16 * p ^ 11 + 112 * p ^ 10 +
    64 * p ^ 9 + 208 * p ^ 8 + 48 * p ^ 7 + 48 * p ^ 6

abbrev large_vertical_nw_se_second_margin_expr (X p : ℝ) : ℝ :=
  let A : ℝ := large_vertical_nw_se_second_vertex_target_q2 X p
  let B : ℝ := large_vertical_nw_se_second_vertex_target_q1 X p
  let C : ℝ := large_vertical_nw_se_second_margin_target_q0 X p
  let Sa : ℝ := large_vertical_nw_se_second_vertex_sep_q2 X p
  let Sb : ℝ := large_vertical_nw_se_second_vertex_sep_q1 X p
  let Sc : ℝ := large_vertical_nw_se_second_vertex_sep_q0 X p
  let D : ℝ := Sb ^ 2 - 4 * Sa * Sc
  let P : ℝ := A * (Sb ^ 2 + D) - 2 * B * Sa * Sb + 4 * C * Sa ^ 2
  let Q : ℝ := 2 * A * Sb - 2 * B * Sa
  P ^ 2 - Q ^ 2 * D

theorem large_vertical_nw_se_second_margin_factor_identity
    (X p : ℝ) :
    large_vertical_nw_se_second_margin_expr X p =
      -64 * large_vertical_nw_se_second_vertex_sep_q2 X p ^ 2 *
        large_vertical_nw_se_second_margin_poly X p := by
  dsimp [large_vertical_nw_se_second_margin_expr,
    large_vertical_nw_se_second_vertex_target_q2,
    large_vertical_nw_se_second_vertex_target_q1,
    large_vertical_nw_se_second_margin_target_q0,
    large_vertical_nw_se_second_vertex_sep_q2,
    large_vertical_nw_se_second_vertex_sep_q1,
    large_vertical_nw_se_second_vertex_sep_q0,
    large_vertical_nw_se_second_margin_poly]
  ring

end CenterAreaLemma
