import CenterAreaLemma.Algebra.Mixed.Steep
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

namespace CenterAreaLemma

/-- Margin form of the steep vertical-contact endpoint square inequality.
The endpoint proof works with this polynomial in `X,Y,p`, where
`p = a + c`. -/
def steepEndpointSquareMargin (X Y p : ℝ) : ℝ :=
  X ^ 2 * ((1 / 2 : ℝ) ^ 2 - (p / 2 - X) ^ 2) -
    (1 - X / 2 - Y / 2 - (p / 2 - X) * Y) ^ 2

/-- Denominator-free `a^4`-scaled boundary margin for
`X₀ = (1 - cY)/a`. -/
def steepEndpointBoundaryA4Margin (Y a c : ℝ) : ℝ :=
  let N : ℝ := 1 - c * Y
  let K : ℝ := a * (a + c) / 2 - N
  let L : ℝ := 2 * a - N - a * Y
  N ^ 2 * (a ^ 2 / 4 - K ^ 2) - a ^ 2 * (L / 2 - K * Y) ^ 2

/-- Boundary margin after replacing the narrowness surplus by
`W = a - (1-cY) - aY/2`.  The first endpoint certificate is reduced to
nonnegativity of this polynomial under `0 < W`. -/
def steepEndpointBoundaryA4MarginSlack (Y a c W : ℝ) : ℝ :=
  let N : ℝ := a - a * Y / 2 - W
  let K : ℝ := a * (a + c) / 2 - N
  let L : ℝ := 2 * a - N - a * Y
  N ^ 2 * (a ^ 2 / 4 - K ^ 2) - a ^ 2 * (L / 2 - K * Y) ^ 2

/-- Compact quotient for the `a^4`-scaled endpoint margin difference between
`X` and the support-boundary point `(1-cY)/a`.  The scaled difference factors as
`(aX+cY-1) * steepEndpointMonoA4Quotient X Y a c`. -/
def steepEndpointMonoA4Quotient (X Y a c : ℝ) : ℝ :=
  let N : ℝ := 1 - c * Y
  let p : ℝ := a + c
  let A : ℝ := Y - Y ^ 2 - p ^ 2 / 4
  let B : ℝ := Y ^ 2 * p + Y ^ 2 - Y * p / 2 - 5 * Y / 2 + 1
  (-(a ^ 3 * X ^ 3 + a ^ 2 * X ^ 2 * N + a * X * N ^ 2 + N ^ 3) +
    p * (a ^ 3 * X ^ 2 + a ^ 2 * X * N + a * N ^ 2) +
      A * (a ^ 3 * X + a ^ 2 * N) +
        B * a ^ 3)

/-- Boundary value of `steepEndpointMonoA4Quotient` at
`X = (1-cY)/a`, written without division. -/
def steepEndpointMonoBoundaryQuotient (Y a c : ℝ) : ℝ :=
  let N : ℝ := 1 - c * Y
  let p : ℝ := a + c
  let A : ℝ := Y - Y ^ 2 - p ^ 2 / 4
  let B : ℝ := Y ^ 2 * p + Y ^ 2 - Y * p / 2 - 5 * Y / 2 + 1
  (-4 * N ^ 3 + 3 * a * p * N ^ 2 + 2 * a ^ 2 * A * N + B * a ^ 3)

/-- Slack-expanded boundary quotient, with
`N = a - aY/2 - W = 1 - cY`. -/
def steepEndpointMonoBoundaryQuotientSlack (Y a c W : ℝ) : ℝ :=
  let N : ℝ := a - a * Y / 2 - W
  let p : ℝ := a + c
  let A : ℝ := Y - Y ^ 2 - p ^ 2 / 4
  let B : ℝ := Y ^ 2 * p + Y ^ 2 - Y * p / 2 - 5 * Y / 2 + 1
  (-4 * N ^ 3 + 3 * a * p * N ^ 2 + 2 * a ^ 2 * A * N + B * a ^ 3)

/-- Growth quotient for `steepEndpointMonoA4Quotient` away from the support
boundary.  The support surplus `aX+cY-1` is factored separately. -/
def steepEndpointMonoGrowthQuotient (X Y a c : ℝ) : ℝ :=
  let N : ℝ := 1 - c * Y
  let p : ℝ := a + c
  let A : ℝ := Y - Y ^ 2 - p ^ 2 / 4
  (-a ^ 2 * X ^ 2 + a * X * (p * a - 2 * N) +
    2 * p * a * N - 3 * N ^ 2 + A * a ^ 2)

/-- Linear coefficient of the growth quotient as a quadratic in `X`. -/
def steepEndpointMonoGrowthSlope (Y a c : ℝ) : ℝ :=
  let N : ℝ := 1 - c * Y
  let p : ℝ := a + c
  a * (p * a - 2 * N)

/-- Constant coefficient of the growth quotient as a quadratic in `X`. -/
def steepEndpointMonoGrowthBase (Y a c : ℝ) : ℝ :=
  let N : ℝ := 1 - c * Y
  let p : ℝ := a + c
  let A : ℝ := Y - Y ^ 2 - p ^ 2 / 4
  2 * p * a * N - 3 * N ^ 2 + A * a ^ 2

/-- Denominator-free value of the growth quotient at the support-boundary
endpoint `X = (1-cY)/a`. -/
def steepEndpointMonoGrowthBoundaryValue (Y a c : ℝ) : ℝ :=
  let N : ℝ := 1 - c * Y
  let p : ℝ := a + c
  let A : ℝ := Y - Y ^ 2 - p ^ 2 / 4
  A * a ^ 2 + 3 * p * a * N - 6 * N ^ 2

/-- Value of the growth quotient at the narrow endpoint `X = 1 - Y/2`. -/
def steepEndpointMonoGrowthNarrowValue (Y a c : ℝ) : ℝ :=
  let N : ℝ := 1 - c * Y
  let p : ℝ := a + c
  let A : ℝ := Y - Y ^ 2 - p ^ 2 / 4
  (-(a ^ 2 * (1 - Y / 2) ^ 2)) +
    (a * (1 - Y / 2) * (p * a - 2 * N)) +
      ((2 * p * a * N - 3 * N ^ 2) + A * a ^ 2)

theorem steepEndpointBoundaryA4Margin_eq_scaled_margin
    (Y a c : ℝ)
    (ha_ne : a ≠ 0) :
    steepEndpointBoundaryA4Margin Y a c =
      a ^ 4 * steepEndpointSquareMargin ((1 - c * Y) / a) Y (a + c) := by
  dsimp [steepEndpointBoundaryA4Margin, steepEndpointSquareMargin]
  field_simp [ha_ne]
  ring

theorem steepEndpointBoundaryA4Margin_eq_slack
    (Y a c W : ℝ)
    (hW : W = a - (1 - c * Y) - a * Y / 2) :
    steepEndpointBoundaryA4Margin Y a c =
      steepEndpointBoundaryA4MarginSlack Y a c W := by
  subst W
  dsimp [steepEndpointBoundaryA4Margin, steepEndpointBoundaryA4MarginSlack]
  ring

theorem steepEndpointMonoA4Quotient_factor
    (X Y a c : ℝ)
    (ha_ne : a ≠ 0) :
    a ^ 4 *
        (steepEndpointSquareMargin X Y (a + c) -
          steepEndpointSquareMargin ((1 - c * Y) / a) Y (a + c)) =
      (a * X + c * Y - 1) * steepEndpointMonoA4Quotient X Y a c := by
  dsimp [steepEndpointSquareMargin, steepEndpointMonoA4Quotient]
  field_simp [ha_ne]
  ring_nf

theorem steepEndpointMonoA4Quotient_boundary_factor
    (X Y a c : ℝ) :
    steepEndpointMonoA4Quotient X Y a c =
      steepEndpointMonoBoundaryQuotient Y a c +
        (a * X + c * Y - 1) * steepEndpointMonoGrowthQuotient X Y a c := by
  dsimp [steepEndpointMonoA4Quotient, steepEndpointMonoBoundaryQuotient,
    steepEndpointMonoGrowthQuotient]
  ring_nf

theorem steepEndpointMonoBoundaryQuotient_eq_slack
    (Y a c W : ℝ)
    (hN_eq : a - a * Y / 2 - W = 1 - c * Y) :
    steepEndpointMonoBoundaryQuotient Y a c =
      steepEndpointMonoBoundaryQuotientSlack Y a c W := by
  dsimp [steepEndpointMonoBoundaryQuotient,
    steepEndpointMonoBoundaryQuotientSlack]
  rw [← hN_eq]

theorem steepEndpointMonoGrowthQuotient_eq_quadratic
    (X Y a c : ℝ) :
    steepEndpointMonoGrowthQuotient X Y a c =
      steepEndpointMonoGrowthBase Y a c +
        steepEndpointMonoGrowthSlope Y a c * X - a ^ 2 * X ^ 2 := by
  dsimp [steepEndpointMonoGrowthQuotient, steepEndpointMonoGrowthBase,
    steepEndpointMonoGrowthSlope]
  ring

theorem steepEndpointMonoGrowthQuotient_support_boundary
    (Y a c : ℝ)
    (ha_ne : a ≠ 0) :
    steepEndpointMonoGrowthQuotient ((1 - c * Y) / a) Y a c =
      steepEndpointMonoGrowthBoundaryValue Y a c := by
  dsimp [steepEndpointMonoGrowthQuotient, steepEndpointMonoGrowthBoundaryValue]
  field_simp [ha_ne]
  ring

theorem steepEndpointMonoGrowthQuotient_narrow
    (Y a c : ℝ) :
    steepEndpointMonoGrowthQuotient (1 - Y / 2) Y a c =
      steepEndpointMonoGrowthNarrowValue Y a c := by
  dsimp [steepEndpointMonoGrowthQuotient, steepEndpointMonoGrowthNarrowValue]
  ring_nf

/-- A concave quadratic is nonnegative between two nonnegative endpoint
values.  This is a small algebraic interpolation lemma used to keep later
one-dimensional estimates out of large `nlinarith` searches. -/
theorem concave_quadratic_nonneg_between
    (S B C k u e : ℝ)
    (hS_nonneg : 0 ≤ S)
    (hku : k ≤ u)
    (hue : u ≤ e)
    (hFk : 0 ≤ C + B * k - S * k ^ 2)
    (hFe : 0 ≤ C + B * e - S * e ^ 2) :
    0 ≤ C + B * u - S * u ^ 2 := by
  by_cases hke : k = e
  · have huk : u = k := by linarith
    subst huk
    exact hFk
  · have hden_pos : 0 < e - k := by
      have hke_le : k ≤ e := le_trans hku hue
      have hlt : k < e := by
        by_contra hnot
        have hek : e ≤ k := le_of_not_gt hnot
        exact hke (le_antisymm hke_le hek)
      linarith
    have hidentity :
        (e - k) * (C + B * u - S * u ^ 2) =
          (e - u) * (C + B * k - S * k ^ 2) +
            (u - k) * (C + B * e - S * e ^ 2) +
              S * (e - u) * (u - k) * (e - k) := by
      ring
    have hleft_nonneg : 0 ≤ e - u := by linarith
    have hright_nonneg : 0 ≤ u - k := by linarith
    have hinterp_nonneg :
        0 ≤
          (e - u) * (C + B * k - S * k ^ 2) +
            (u - k) * (C + B * e - S * e ^ 2) +
              S * (e - u) * (u - k) * (e - k) := by
      positivity
    have hmul_nonneg : 0 ≤ (e - k) * (C + B * u - S * u ^ 2) := by
      rw [hidentity]
      exact hinterp_nonneg
    nlinarith

theorem wrongHalf_steep_endpoint_narrow_sum_gt
    (Y a c : ℝ)
    (hY_nonneg : 0 ≤ Y)
    (hN_narrow : 1 - c * Y + a * Y / 2 < a)
    (_ha0 : 0 ≤ a)
    (_hc0 : 0 ≤ c)
    (_hca : c < a)
    (_hunit : a ^ 2 + c ^ 2 = 1)
    (hY_lt : Y < 1) :
    2 < a + 2 * c := by
  have htilt : 1 - a < Y * (c - a / 2) := by
    nlinarith
  have hc_half_pos : 0 < c - a / 2 := by
    by_contra hnot
    have hc_half_nonpos : c - a / 2 ≤ 0 := le_of_not_gt hnot
    have hprod_nonpos : Y * (c - a / 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hY_nonneg hc_half_nonpos
    nlinarith
  have hYmul_lt : Y * (c - a / 2) < 1 * (c - a / 2) :=
    mul_lt_mul_of_pos_right hY_lt hc_half_pos
  nlinarith

theorem wrongHalf_steep_endpoint_sum_lower
    (Y a c : ℝ)
    (hY_nonneg : 0 ≤ Y)
    (hN_narrow : 1 - c * Y + a * Y / 2 < a)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hY_lt : Y < 1) :
    (7 / 5 : ℝ) < a + c := by
  have hsum_gt : 2 < a + 2 * c :=
    wrongHalf_steep_endpoint_narrow_sum_gt
      Y a c hY_nonneg hN_narrow ha0 hc0 hca hunit hY_lt
  nlinarith [hunit, hsum_gt, hca, sq_nonneg (a - 4 / 5),
    sq_nonneg (c - 3 / 5), sq_nonneg (a - c)]

theorem wrongHalf_steep_endpoint_growth_base_nonneg
    (Y a c : ℝ)
    (hY_nonneg : 0 ≤ Y)
    (hN_narrow : 1 - c * Y + a * Y / 2 < a)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hY_lt : Y < 1) :
    0 ≤
      (Y - Y ^ 2 - (a + c) ^ 2 / 4) * a ^ 2 +
        3 * (a + c) * a * (a - a * Y / 2) -
          6 * (a - a * Y / 2) ^ 2 := by
  have hp_lower : (7 / 5 : ℝ) < a + c :=
    wrongHalf_steep_endpoint_sum_lower
      Y a c hY_nonneg hN_narrow ha0 hc0 hca hunit hY_lt
  have hp_sq_le_two : (a + c) ^ 2 ≤ (2 : ℝ) := by
    nlinarith [hunit, sq_nonneg (a - c)]
  have hbracket :
      0 ≤
        -6 + 7 * Y - (5 / 2) * Y ^ 2 +
          (a + c) * (3 - (3 / 2) * Y) - (a + c) ^ 2 / 4 := by
    nlinarith [hY_gt, hY_lt, hp_lower, hp_sq_le_two,
      sq_nonneg (Y - 4 / 5), sq_nonneg (Y - 1),
      sq_nonneg ((a + c) - 7 / 5)]
  have hidentity :
      (Y - Y ^ 2 - (a + c) ^ 2 / 4) * a ^ 2 +
          3 * (a + c) * a * (a - a * Y / 2) -
            6 * (a - a * Y / 2) ^ 2 =
        a ^ 2 *
          (-6 + 7 * Y - (5 / 2) * Y ^ 2 +
            (a + c) * (3 - (3 / 2) * Y) - (a + c) ^ 2 / 4) := by
    nlinarith [hunit]
  rw [hidentity]
  exact mul_nonneg (sq_nonneg a) hbracket

theorem wrongHalf_steep_endpoint_slack_bound
    (Y a c W : ℝ)
    (hW : W = a - (1 - c * Y) - a * Y / 2)
    (hY_nonneg : 0 ≤ Y)
    (hY_lt : Y < 1)
    (_ha0 : 0 ≤ a)
    (_hc0 : 0 ≤ c)
    (_hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1) :
    2 * W ≤ a * (4 - 2 * Y - c - a) := by
  subst W
  nlinarith [hunit, sq_nonneg (a - 1), sq_nonneg (c - 1),
    sq_nonneg (a - c), sq_nonneg (Y - 1)]

theorem wrongHalf_steep_endpoint_slack_forces_a_lt_four_fifths
    (Y a c W : ℝ)
    (hY_nonneg : 0 ≤ Y)
    (hN_eq : a - a * Y / 2 - W = 1 - c * Y)
    (hW_pos : 0 < W)
    (ha0 : 0 ≤ a)
    (_hc0 : 0 ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hY_lt : Y < 1) :
    a < (4 / 5 : ℝ) := by
  have hN_narrow : 1 - c * Y + a * Y / 2 < a := by
    nlinarith [hN_eq, hW_pos]
  have htilt : 1 < a + Y * (c - a / 2) := by
    nlinarith
  have ha_le_one : a ≤ 1 := by
    nlinarith [hunit, ha0, sq_nonneg (a - 1)]
  have hc_half_pos : 0 < c - a / 2 := by
    by_contra hnot
    have hc_half_nonpos : c - a / 2 ≤ 0 := le_of_not_gt hnot
    have hprod_nonpos : Y * (c - a / 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hY_nonneg hc_half_nonpos
    nlinarith
  have hY_le : Y ≤ 1 := le_of_lt hY_lt
  have htilt_le : a + Y * (c - a / 2) ≤ a + 1 * (c - a / 2) := by
    nlinarith [mul_le_mul_of_nonneg_right hY_le (le_of_lt hc_half_pos)]
  have hsum : 1 < c + a / 2 := by
    nlinarith
  by_contra hnot
  have ha_ge : (4 / 5 : ℝ) ≤ a := le_of_not_gt hnot
  nlinarith [hunit, hsum, sq_nonneg (c - 3 / 5)]

theorem wrongHalf_steep_endpoint_slack_forces_three_fifths_lt_c
    (Y a c W : ℝ)
    (hY_nonneg : 0 ≤ Y)
    (hN_eq : a - a * Y / 2 - W = 1 - c * Y)
    (hW_pos : 0 < W)
    (ha0 : 0 ≤ a)
    (_hc0 : 0 ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hY_lt : Y < 1) :
    (3 / 5 : ℝ) < c := by
  have hN_narrow : 1 - c * Y + a * Y / 2 < a := by
    nlinarith [hN_eq, hW_pos]
  have htilt : 1 < a + Y * (c - a / 2) := by
    nlinarith
  have ha_le_one : a ≤ 1 := by
    nlinarith [hunit, ha0, sq_nonneg (a - 1)]
  have hc_half_pos : 0 < c - a / 2 := by
    by_contra hnot
    have hc_half_nonpos : c - a / 2 ≤ 0 := le_of_not_gt hnot
    have hprod_nonpos : Y * (c - a / 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hY_nonneg hc_half_nonpos
    nlinarith
  have hY_le : Y ≤ 1 := le_of_lt hY_lt
  have htilt_le : a + Y * (c - a / 2) ≤ a + 1 * (c - a / 2) := by
    nlinarith [mul_le_mul_of_nonneg_right hY_le (le_of_lt hc_half_pos)]
  have hsum : 1 < c + a / 2 := by
    nlinarith
  by_contra hnot
  have hc_le : c ≤ (3 / 5 : ℝ) := le_of_not_gt hnot
  nlinarith [hunit, hsum, sq_nonneg (a - 4 / 5)]

theorem wrongHalf_steep_unit_forces_seven_tenths_lt_a
    (a c : ℝ)
    (_ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1) :
    (7 / 10 : ℝ) < a := by
  by_contra hnot
  have ha_le : a ≤ (7 / 10 : ℝ) := le_of_not_gt hnot
  nlinarith [hunit, hca, hc0, sq_nonneg (a - c)]

theorem wrongHalf_steep_unit_forces_c_lt_seventy_one_hundredths
    (a c : ℝ)
    (_ha0 : 0 ≤ a)
    (_hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1) :
    c < (71 / 100 : ℝ) := by
  by_contra hnot
  have hc_ge : (71 / 100 : ℝ) ≤ c := le_of_not_gt hnot
  nlinarith [hunit, hca, sq_nonneg (a - c)]

set_option maxHeartbeats 8000000 in
-- Generated Bernstein certificate over the pure rational box.
set_option maxRecDepth 3000 in
/-- Pure-box form of the slack boundary-margin certificate.

All geometric and unit-normal assumptions have been reduced to the rational
box for `a,c,Y` and the support-boundary substitution for `W`. -/
theorem wrongHalf_steep_endpoint_boundary_a4_margin_slack_box_nonneg
    (Y a c W : ℝ)
    (hN_eq : a - a * Y / 2 - W = 1 - c * Y)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (hY_lt : Y < 1)
    (ha_lt : a < (4 / 5 : ℝ))
    (hc_gt : (3 / 5 : ℝ) < c)
    (ha_gt : (7 / 10 : ℝ) < a)
    (hc_lt : c < (71 / 100 : ℝ)) :
    0 ≤ steepEndpointBoundaryA4MarginSlack Y a c W := by
  let x : ℝ := 10 * a - 7
  let y : ℝ := (100 * c - 60) / 11
  let z : ℝ := 5 * Y - 4
  have hx0 : 0 ≤ x := by dsimp [x]; linarith
  have hx1 : 0 ≤ 1 - x := by dsimp [x]; nlinarith
  have hy0 : 0 ≤ y := by dsimp [y]; nlinarith
  have hy1 : 0 ≤ 1 - y := by dsimp [y]; nlinarith
  have hz0 : 0 ≤ z := by dsimp [z]; linarith
  have hz1 : 0 ≤ 1 - z := by dsimp [z]; linarith
  let bx0 : ℝ := (1 : ℝ) * x ^ (0 : Nat) * (1 - x) ^ (6 : Nat)
  let bx1 : ℝ := (6 : ℝ) * x ^ (1 : Nat) * (1 - x) ^ (5 : Nat)
  let bx2 : ℝ := (15 : ℝ) * x ^ (2 : Nat) * (1 - x) ^ (4 : Nat)
  let bx3 : ℝ := (20 : ℝ) * x ^ (3 : Nat) * (1 - x) ^ (3 : Nat)
  let bx4 : ℝ := (15 : ℝ) * x ^ (4 : Nat) * (1 - x) ^ (2 : Nat)
  let bx5 : ℝ := (6 : ℝ) * x ^ (5 : Nat) * (1 - x) ^ (1 : Nat)
  let bx6 : ℝ := (1 : ℝ) * x ^ (6 : Nat) * (1 - x) ^ (0 : Nat)
  let by0 : ℝ := (1 : ℝ) * y ^ (0 : Nat) * (1 - y) ^ (4 : Nat)
  let by1 : ℝ := (4 : ℝ) * y ^ (1 : Nat) * (1 - y) ^ (3 : Nat)
  let by2 : ℝ := (6 : ℝ) * y ^ (2 : Nat) * (1 - y) ^ (2 : Nat)
  let by3 : ℝ := (4 : ℝ) * y ^ (3 : Nat) * (1 - y) ^ (1 : Nat)
  let by4 : ℝ := (1 : ℝ) * y ^ (4 : Nat) * (1 - y) ^ (0 : Nat)
  let bz0 : ℝ := (1 : ℝ) * z ^ (0 : Nat) * (1 - z) ^ (4 : Nat)
  let bz1 : ℝ := (4 : ℝ) * z ^ (1 : Nat) * (1 - z) ^ (3 : Nat)
  let bz2 : ℝ := (6 : ℝ) * z ^ (2 : Nat) * (1 - z) ^ (2 : Nat)
  let bz3 : ℝ := (4 : ℝ) * z ^ (3 : Nat) * (1 - z) ^ (1 : Nat)
  let bz4 : ℝ := (1 : ℝ) * z ^ (4 : Nat) * (1 - z) ^ (0 : Nat)
  have hbx0 : 0 ≤ bx0 := by dsimp [bx0]; positivity
  have hbx1 : 0 ≤ bx1 := by dsimp [bx1]; positivity
  have hbx2 : 0 ≤ bx2 := by dsimp [bx2]; positivity
  have hbx3 : 0 ≤ bx3 := by dsimp [bx3]; positivity
  have hbx4 : 0 ≤ bx4 := by dsimp [bx4]; positivity
  have hbx5 : 0 ≤ bx5 := by dsimp [bx5]; positivity
  have hbx6 : 0 ≤ bx6 := by dsimp [bx6]; positivity
  have hby0 : 0 ≤ by0 := by dsimp [by0]; positivity
  have hby1 : 0 ≤ by1 := by dsimp [by1]; positivity
  have hby2 : 0 ≤ by2 := by dsimp [by2]; positivity
  have hby3 : 0 ≤ by3 := by dsimp [by3]; positivity
  have hby4 : 0 ≤ by4 := by dsimp [by4]; positivity
  have hbz0 : 0 ≤ bz0 := by dsimp [bz0]; positivity
  have hbz1 : 0 ≤ bz1 := by dsimp [bz1]; positivity
  have hbz2 : 0 ≤ bz2 := by dsimp [bz2]; positivity
  have hbz3 : 0 ≤ bz3 := by dsimp [bz3]; positivity
  have hbz4 : 0 ≤ bz4 := by dsimp [bz4]; positivity
  have hbern : 0 ≤
        (9959 / 1000000 : ℝ) * bx0 * by0 * bz0 +
        (60769 / 5000000 : ℝ) * bx0 * by0 * bz1 +
        (551349 / 40000000 : ℝ) * bx0 * by0 * bz2 +
        (118459 / 8000000 : ℝ) * bx0 * by0 * bz3 +
        (2351 / 160000 : ℝ) * bx0 * by0 * bz4 +
        (5667759 / 500000000 : ℝ) * bx0 * by1 * bz0 +
        (51693803 / 4000000000 : ℝ) * bx0 * by1 * bz1 +
        (167766829 / 12000000000 : ℝ) * bx0 * by1 * bz2 +
        (5766673 / 400000000 : ℝ) * bx0 * by1 * bz3 +
        (1087049 / 80000000 : ℝ) * bx0 * by1 * bz4 +
        (58127401 / 5000000000 : ℝ) * bx0 * by2 * bz0 +
        (380409461 / 30000000000 : ℝ) * bx0 * by2 * bz1 +
        (794658211 / 60000000000 : ℝ) * bx0 * by2 * bz2 +
        (157970857 / 12000000000 : ℝ) * bx0 * by2 * bz3 +
        (13993183 / 1200000000 : ℝ) * bx0 * by2 * bz4 +
        (28067139 / 2500000000 : ℝ) * bx0 * by3 * bz0 +
        (4738652123 / 400000000000 : ℝ) * bx0 * by3 * bz1 +
        (14417228209 / 1200000000000 : ℝ) * bx0 * by3 * bz2 +
        (459827753 / 40000000000 : ℝ) * bx0 * by3 * bz3 +
        (74784849 / 8000000000 : ℝ) * bx0 * by3 * bz4 +
        (81356967 / 7812500000 : ℝ) * bx0 * by4 * bz0 +
        (2673611163 / 250000000000 : ℝ) * bx0 * by4 * bz1 +
        (21096393617 / 2000000000000 : ℝ) * bx0 * by4 * bz2 +
        (3854527259 / 400000000000 : ℝ) * bx0 * by4 * bz3 +
        (272735091 / 40000000000 : ℝ) * bx0 * by4 * bz4 +
        (294151 / 25000000 : ℝ) * bx1 * by0 * bz0 +
        (1385461 / 100000000 : ℝ) * bx1 * by0 * bz1 +
        (577411 / 37500000 : ℝ) * bx1 * by0 * bz2 +
        (325677 / 20000000 : ℝ) * bx1 * by0 * bz3 +
        (15899 / 1000000 : ℝ) * bx1 * by0 * bz4 +
        (38446133 / 3000000000 : ℝ) * bx1 * by1 * bz0 +
        (85879871 / 6000000000 : ℝ) * bx1 * by1 * bz1 +
        (1100819131 / 72000000000 : ℝ) * bx1 * by1 * bz2 +
        (74763139 / 4800000000 : ℝ) * bx1 * by1 * bz3 +
        (6929951 / 480000000 : ℝ) * bx1 * by1 * bz4 +
        (18029473 / 1406250000 : ℝ) * bx1 * by2 * bz0 +
        (2484320861 / 180000000000 : ℝ) * bx1 * by2 * bz1 +
        (3857711687 / 270000000000 : ℝ) * bx1 * by2 * bz2 +
        (252737353 / 18000000000 : ℝ) * bx1 * by2 * bz3 +
        (2740769 / 225000000 : ℝ) * bx1 * by2 * bz4 +
        (28542481 / 2343750000 : ℝ) * bx1 * by3 * bz0 +
        (3821530603 / 300000000000 : ℝ) * bx1 * by3 * bz1 +
        (92359800109 / 7200000000000 : ℝ) * bx1 * by3 * bz2 +
        (5816793521 / 480000000000 : ℝ) * bx1 * by3 * bz3 +
        (458728309 / 48000000000 : ℝ) * bx1 * by3 * bz4 +
        (34864071 / 3125000000 : ℝ) * bx1 * by4 * bz0 +
        (133469501 / 11718750000 : ℝ) * bx1 * by4 * bz1 +
        (12553491101 / 1125000000000 : ℝ) * bx1 * by4 * bz2 +
        (2004606879 / 200000000000 : ℝ) * bx1 * by4 * bz3 +
        (201619529 / 30000000000 : ℝ) * bx1 * by4 * bz4 +
        (5077919 / 375000000 : ℝ) * bx2 * by0 * bz0 +
        (242929 / 15625000 : ℝ) * bx2 * by0 * bz1 +
        (12758377 / 750000000 : ℝ) * bx2 * by0 * bz2 +
        (2661959 / 150000000 : ℝ) * bx2 * by0 * bz3 +
        (21313 / 1250000 : ℝ) * bx2 * by0 * bz4 +
        (106957103 / 7500000000 : ℝ) * bx2 * by1 * bz0 +
        (100417 / 6400000 : ℝ) * bx2 * by1 * bz1 +
        (1492929191 / 90000000000 : ℝ) * bx2 * by1 * bz2 +
        (200464163 / 12000000000 : ℝ) * bx2 * by1 * bz3 +
        (9125521 / 600000000 : ℝ) * bx2 * by1 * bz4 +
        (1572782827 / 112500000000 : ℝ) * bx2 * by2 * bz0 +
        (3353705767 / 225000000000 : ℝ) * bx2 * by2 * bz1 +
        (8268593699 / 540000000000 : ℝ) * bx2 * by2 * bz2 +
        (535404677 / 36000000000 : ℝ) * bx2 * by2 * bz3 +
        (5039579 / 400000000 : ℝ) * bx2 * by2 * bz4 +
        (76708643 / 5859375000 : ℝ) * bx2 * by3 * bz0 +
        (40822049617 / 3000000000000 : ℝ) * bx2 * by3 * bz1 +
        (245015259017 / 18000000000000 : ℝ) * bx2 * by3 * bz2 +
        (5071369361 / 400000000000 : ℝ) * bx2 * by3 * bz3 +
        (1156358177 / 120000000000 : ℝ) * bx2 * by3 * bz4 +
        (2779646441 / 234375000000 : ℝ) * bx2 * by4 * bz0 +
        (3767503959 / 312500000000 : ℝ) * bx2 * by4 * bz1 +
        (527802253987 / 45000000000000 : ℝ) * bx2 * by4 * bz2 +
        (30985451723 / 3000000000000 : ℝ) * bx2 * by4 * bz3 +
        (1939364747 / 300000000000 : ℝ) * bx2 * by4 * bz4 +
        (1910013 / 125000000 : ℝ) * bx3 * by0 * bz0 +
        (430663 / 25000000 : ℝ) * bx3 * by0 * bz1 +
        (4653611 / 250000000 : ℝ) * bx3 * by0 * bz2 +
        (958917 / 50000000 : ℝ) * bx3 * by0 * bz3 +
        (5663 / 312500 : ℝ) * bx3 * by0 * bz4 +
        (156676791 / 10000000000 : ℝ) * bx3 * by1 * bz0 +
        (681891693 / 40000000000 : ℝ) * bx3 * by1 * bz1 +
        (1071963551 / 60000000000 : ℝ) * bx3 * by1 * bz2 +
        (142295633 / 8000000000 : ℝ) * bx3 * by1 * bz3 +
        (1587419 / 100000000 : ℝ) * bx3 * by1 * bz4 +
        (113238199 / 7500000000 : ℝ) * bx3 * by2 * bz0 +
        (9590023769 / 600000000000 : ℝ) * bx3 * by2 * bz1 +
        (14674093001 / 900000000000 : ℝ) * bx3 * by2 * bz2 +
        (469118987 / 30000000000 : ℝ) * bx3 * by2 * bz3 +
        (9661307 / 750000000 : ℝ) * bx3 * by2 * bz4 +
        (436301661 / 31250000000 : ℝ) * bx3 * by3 * bz0 +
        (2888922009 / 200000000000 : ℝ) * bx3 * by3 * bz1 +
        (344456457187 / 24000000000000 : ℝ) * bx3 * by3 * bz2 +
        (21043912783 / 1600000000000 : ℝ) * bx3 * by3 * bz3 +
        (1528109947 / 160000000000 : ℝ) * bx3 * by3 * bz4 +
        (15279919 / 1220703125 : ℝ) * bx3 * by4 * bz0 +
        (15855395093 / 1250000000000 : ℝ) * bx3 * by4 * bz1 +
        (61212790849 / 5000000000000 : ℝ) * bx3 * by4 * bz2 +
        (5263241569 / 500000000000 : ℝ) * bx3 * by4 * bz3 +
        (601066457 / 100000000000 : ℝ) * bx3 * by4 * bz4 +
        (1591619 / 93750000 : ℝ) * bx4 * by0 * bz0 +
        (3540649 / 187500000 : ℝ) * bx4 * by0 * bz1 +
        (11359043 / 562500000 : ℝ) * bx4 * by0 * bz2 +
        (128487 / 6250000 : ℝ) * bx4 * by0 * bz3 +
        (17887 / 937500 : ℝ) * bx4 * by0 * bz4 +
        (21286593 / 1250000000 : ℝ) * bx4 * by1 * bz0 +
        (91876589 / 5000000000 : ℝ) * bx4 * by1 * bz1 +
        (429924461 / 22500000000 : ℝ) * bx4 * by1 * bz2 +
        (18796281 / 1000000000 : ℝ) * bx4 * by1 * bz3 +
        (1229693 / 75000000 : ℝ) * bx4 * by1 * bz4 +
        (3637890743 / 225000000000 : ℝ) * bx4 * by2 * bz0 +
        (1532272459 / 90000000000 : ℝ) * bx4 * by2 * bz1 +
        (11642232319 / 675000000000 : ℝ) * bx4 * by2 * bz2 +
        (1467812507 / 90000000000 : ℝ) * bx4 * by2 * bz3 +
        (38968841 / 3000000000 : ℝ) * bx4 * by2 * bz4 +
        (2771351833 / 187500000000 : ℝ) * bx4 * by3 * bz0 +
        (91430106451 / 6000000000000 : ℝ) * bx4 * by3 * bz1 +
        (45089699749 / 3000000000000 : ℝ) * bx4 * by3 * bz2 +
        (16213028291 / 1200000000000 : ℝ) * bx4 * by3 * bz3 +
        (555376307 / 60000000000 : ℝ) * bx4 * by3 * bz4 +
        (1025029837 / 78125000000 : ℝ) * bx4 * by4 * bz0 +
        (49728862253 / 3750000000000 : ℝ) * bx4 * by4 * bz1 +
        (1141055000639 / 90000000000000 : ℝ) * bx4 * by4 * bz2 +
        (63507467431 / 6000000000000 : ℝ) * bx4 * by4 * bz3 +
        (3186845759 / 600000000000 : ℝ) * bx4 * by4 * bz4 +
        (29101 / 1562500 : ℝ) * bx5 * by0 * bz0 +
        (384499 / 18750000 : ℝ) * bx5 * by0 * bz1 +
        (152797 / 7031250 : ℝ) * bx5 * by0 * bz2 +
        (20491 / 937500 : ℝ) * bx5 * by0 * bz3 +
        (932 / 46875 : ℝ) * bx5 * by0 * bz4 +
        (1375277 / 75000000 : ℝ) * bx5 * by1 * bz0 +
        (196613 / 10000000 : ℝ) * bx5 * by1 * bz1 +
        (1826369 / 90000000 : ℝ) * bx5 * by1 * bz2 +
        (147769 / 7500000 : ℝ) * bx5 * by1 * bz3 +
        (12547 / 750000 : ℝ) * bx5 * by1 * bz4 +
        (19328273 / 1125000000 : ℝ) * bx5 * by2 * bz0 +
        (162150067 / 9000000000 : ℝ) * bx5 * by2 * bz1 +
        (611535139 / 33750000000 : ℝ) * bx5 * by2 * bz2 +
        (151684649 / 9000000000 : ℝ) * bx5 * by2 * bz3 +
        (1448287 / 112500000 : ℝ) * bx5 * by2 * bz4 +
        (72833501 / 4687500000 : ℝ) * bx5 * by3 * bz0 +
        (2395913161 / 150000000000 : ℝ) * bx5 * by3 * bz1 +
        (14058115363 / 900000000000 : ℝ) * bx5 * by3 * bz2 +
        (823014287 / 60000000000 : ℝ) * bx5 * by3 * bz3 +
        (17400181 / 2000000000 : ℝ) * bx5 * by3 * bz4 +
        (80024653 / 5859375000 : ℝ) * bx5 * by4 * bz0 +
        (86054399 / 6250000000 : ℝ) * bx5 * by4 * bz1 +
        (29271587437 / 2250000000000 : ℝ) * bx5 * by4 * bz2 +
        (6277661537 / 600000000000 : ℝ) * bx5 * by4 * bz3 +
        (129285239 / 30000000000 : ℝ) * bx5 * by4 * bz4 +
        (1579 / 78125 : ℝ) * bx6 * by0 * bz0 +
        (69 / 3125 : ℝ) * bx6 * by0 * bz1 +
        (5438 / 234375 : ℝ) * bx6 * by0 * bz2 +
        (72 / 3125 : ℝ) * bx6 * by0 * bz3 +
        (64 / 3125 : ℝ) * bx6 * by0 * bz4 +
        (152961 / 7812500 : ℝ) * bx6 * by1 * bz0 +
        (652743 / 31250000 : ℝ) * bx6 * by1 * bz1 +
        (1002911 / 46875000 : ℝ) * bx6 * by1 * bz2 +
        (63959 / 3125000 : ℝ) * bx6 * by1 * bz3 +
        (1314 / 78125 : ℝ) * bx6 * by1 * bz4 +
        (4247423 / 234375000 : ℝ) * bx6 * by2 * bz0 +
        (1183661 / 62500000 : ℝ) * bx6 * by2 * bz1 +
        (53131789 / 2812500000 : ℝ) * bx6 * by2 * bz2 +
        (1076857 / 62500000 : ℝ) * bx6 * by2 * bz3 +
        (116947 / 9375000 : ℝ) * bx6 * by2 * bz4 +
        (3167853 / 195312500 : ℝ) * bx6 * by3 * bz0 +
        (103918843 / 6250000000 : ℝ) * bx6 * by3 * bz1 +
        (60344539 / 3750000000 : ℝ) * bx6 * by3 * bz2 +
        (6862567 / 500000000 : ℝ) * bx6 * by3 * bz3 +
        (195453 / 25000000 : ℝ) * bx6 * by3 * bz4 +
        (3445679 / 244140625 : ℝ) * bx6 * by4 * bz0 +
        (55408849 / 3906250000 : ℝ) * bx6 * by4 * bz1 +
        (412573933 / 31250000000 : ℝ) * bx6 * by4 * bz2 +
        (126400177 / 12500000000 : ℝ) * bx6 * by4 * bz3 +
        (7340591 / 2500000000 : ℝ) * bx6 * by4 * bz4 := by
    positivity
  have hidentity :
      steepEndpointBoundaryA4MarginSlack Y a c W =
        (9959 / 1000000 : ℝ) * bx0 * by0 * bz0 +
        (60769 / 5000000 : ℝ) * bx0 * by0 * bz1 +
        (551349 / 40000000 : ℝ) * bx0 * by0 * bz2 +
        (118459 / 8000000 : ℝ) * bx0 * by0 * bz3 +
        (2351 / 160000 : ℝ) * bx0 * by0 * bz4 +
        (5667759 / 500000000 : ℝ) * bx0 * by1 * bz0 +
        (51693803 / 4000000000 : ℝ) * bx0 * by1 * bz1 +
        (167766829 / 12000000000 : ℝ) * bx0 * by1 * bz2 +
        (5766673 / 400000000 : ℝ) * bx0 * by1 * bz3 +
        (1087049 / 80000000 : ℝ) * bx0 * by1 * bz4 +
        (58127401 / 5000000000 : ℝ) * bx0 * by2 * bz0 +
        (380409461 / 30000000000 : ℝ) * bx0 * by2 * bz1 +
        (794658211 / 60000000000 : ℝ) * bx0 * by2 * bz2 +
        (157970857 / 12000000000 : ℝ) * bx0 * by2 * bz3 +
        (13993183 / 1200000000 : ℝ) * bx0 * by2 * bz4 +
        (28067139 / 2500000000 : ℝ) * bx0 * by3 * bz0 +
        (4738652123 / 400000000000 : ℝ) * bx0 * by3 * bz1 +
        (14417228209 / 1200000000000 : ℝ) * bx0 * by3 * bz2 +
        (459827753 / 40000000000 : ℝ) * bx0 * by3 * bz3 +
        (74784849 / 8000000000 : ℝ) * bx0 * by3 * bz4 +
        (81356967 / 7812500000 : ℝ) * bx0 * by4 * bz0 +
        (2673611163 / 250000000000 : ℝ) * bx0 * by4 * bz1 +
        (21096393617 / 2000000000000 : ℝ) * bx0 * by4 * bz2 +
        (3854527259 / 400000000000 : ℝ) * bx0 * by4 * bz3 +
        (272735091 / 40000000000 : ℝ) * bx0 * by4 * bz4 +
        (294151 / 25000000 : ℝ) * bx1 * by0 * bz0 +
        (1385461 / 100000000 : ℝ) * bx1 * by0 * bz1 +
        (577411 / 37500000 : ℝ) * bx1 * by0 * bz2 +
        (325677 / 20000000 : ℝ) * bx1 * by0 * bz3 +
        (15899 / 1000000 : ℝ) * bx1 * by0 * bz4 +
        (38446133 / 3000000000 : ℝ) * bx1 * by1 * bz0 +
        (85879871 / 6000000000 : ℝ) * bx1 * by1 * bz1 +
        (1100819131 / 72000000000 : ℝ) * bx1 * by1 * bz2 +
        (74763139 / 4800000000 : ℝ) * bx1 * by1 * bz3 +
        (6929951 / 480000000 : ℝ) * bx1 * by1 * bz4 +
        (18029473 / 1406250000 : ℝ) * bx1 * by2 * bz0 +
        (2484320861 / 180000000000 : ℝ) * bx1 * by2 * bz1 +
        (3857711687 / 270000000000 : ℝ) * bx1 * by2 * bz2 +
        (252737353 / 18000000000 : ℝ) * bx1 * by2 * bz3 +
        (2740769 / 225000000 : ℝ) * bx1 * by2 * bz4 +
        (28542481 / 2343750000 : ℝ) * bx1 * by3 * bz0 +
        (3821530603 / 300000000000 : ℝ) * bx1 * by3 * bz1 +
        (92359800109 / 7200000000000 : ℝ) * bx1 * by3 * bz2 +
        (5816793521 / 480000000000 : ℝ) * bx1 * by3 * bz3 +
        (458728309 / 48000000000 : ℝ) * bx1 * by3 * bz4 +
        (34864071 / 3125000000 : ℝ) * bx1 * by4 * bz0 +
        (133469501 / 11718750000 : ℝ) * bx1 * by4 * bz1 +
        (12553491101 / 1125000000000 : ℝ) * bx1 * by4 * bz2 +
        (2004606879 / 200000000000 : ℝ) * bx1 * by4 * bz3 +
        (201619529 / 30000000000 : ℝ) * bx1 * by4 * bz4 +
        (5077919 / 375000000 : ℝ) * bx2 * by0 * bz0 +
        (242929 / 15625000 : ℝ) * bx2 * by0 * bz1 +
        (12758377 / 750000000 : ℝ) * bx2 * by0 * bz2 +
        (2661959 / 150000000 : ℝ) * bx2 * by0 * bz3 +
        (21313 / 1250000 : ℝ) * bx2 * by0 * bz4 +
        (106957103 / 7500000000 : ℝ) * bx2 * by1 * bz0 +
        (100417 / 6400000 : ℝ) * bx2 * by1 * bz1 +
        (1492929191 / 90000000000 : ℝ) * bx2 * by1 * bz2 +
        (200464163 / 12000000000 : ℝ) * bx2 * by1 * bz3 +
        (9125521 / 600000000 : ℝ) * bx2 * by1 * bz4 +
        (1572782827 / 112500000000 : ℝ) * bx2 * by2 * bz0 +
        (3353705767 / 225000000000 : ℝ) * bx2 * by2 * bz1 +
        (8268593699 / 540000000000 : ℝ) * bx2 * by2 * bz2 +
        (535404677 / 36000000000 : ℝ) * bx2 * by2 * bz3 +
        (5039579 / 400000000 : ℝ) * bx2 * by2 * bz4 +
        (76708643 / 5859375000 : ℝ) * bx2 * by3 * bz0 +
        (40822049617 / 3000000000000 : ℝ) * bx2 * by3 * bz1 +
        (245015259017 / 18000000000000 : ℝ) * bx2 * by3 * bz2 +
        (5071369361 / 400000000000 : ℝ) * bx2 * by3 * bz3 +
        (1156358177 / 120000000000 : ℝ) * bx2 * by3 * bz4 +
        (2779646441 / 234375000000 : ℝ) * bx2 * by4 * bz0 +
        (3767503959 / 312500000000 : ℝ) * bx2 * by4 * bz1 +
        (527802253987 / 45000000000000 : ℝ) * bx2 * by4 * bz2 +
        (30985451723 / 3000000000000 : ℝ) * bx2 * by4 * bz3 +
        (1939364747 / 300000000000 : ℝ) * bx2 * by4 * bz4 +
        (1910013 / 125000000 : ℝ) * bx3 * by0 * bz0 +
        (430663 / 25000000 : ℝ) * bx3 * by0 * bz1 +
        (4653611 / 250000000 : ℝ) * bx3 * by0 * bz2 +
        (958917 / 50000000 : ℝ) * bx3 * by0 * bz3 +
        (5663 / 312500 : ℝ) * bx3 * by0 * bz4 +
        (156676791 / 10000000000 : ℝ) * bx3 * by1 * bz0 +
        (681891693 / 40000000000 : ℝ) * bx3 * by1 * bz1 +
        (1071963551 / 60000000000 : ℝ) * bx3 * by1 * bz2 +
        (142295633 / 8000000000 : ℝ) * bx3 * by1 * bz3 +
        (1587419 / 100000000 : ℝ) * bx3 * by1 * bz4 +
        (113238199 / 7500000000 : ℝ) * bx3 * by2 * bz0 +
        (9590023769 / 600000000000 : ℝ) * bx3 * by2 * bz1 +
        (14674093001 / 900000000000 : ℝ) * bx3 * by2 * bz2 +
        (469118987 / 30000000000 : ℝ) * bx3 * by2 * bz3 +
        (9661307 / 750000000 : ℝ) * bx3 * by2 * bz4 +
        (436301661 / 31250000000 : ℝ) * bx3 * by3 * bz0 +
        (2888922009 / 200000000000 : ℝ) * bx3 * by3 * bz1 +
        (344456457187 / 24000000000000 : ℝ) * bx3 * by3 * bz2 +
        (21043912783 / 1600000000000 : ℝ) * bx3 * by3 * bz3 +
        (1528109947 / 160000000000 : ℝ) * bx3 * by3 * bz4 +
        (15279919 / 1220703125 : ℝ) * bx3 * by4 * bz0 +
        (15855395093 / 1250000000000 : ℝ) * bx3 * by4 * bz1 +
        (61212790849 / 5000000000000 : ℝ) * bx3 * by4 * bz2 +
        (5263241569 / 500000000000 : ℝ) * bx3 * by4 * bz3 +
        (601066457 / 100000000000 : ℝ) * bx3 * by4 * bz4 +
        (1591619 / 93750000 : ℝ) * bx4 * by0 * bz0 +
        (3540649 / 187500000 : ℝ) * bx4 * by0 * bz1 +
        (11359043 / 562500000 : ℝ) * bx4 * by0 * bz2 +
        (128487 / 6250000 : ℝ) * bx4 * by0 * bz3 +
        (17887 / 937500 : ℝ) * bx4 * by0 * bz4 +
        (21286593 / 1250000000 : ℝ) * bx4 * by1 * bz0 +
        (91876589 / 5000000000 : ℝ) * bx4 * by1 * bz1 +
        (429924461 / 22500000000 : ℝ) * bx4 * by1 * bz2 +
        (18796281 / 1000000000 : ℝ) * bx4 * by1 * bz3 +
        (1229693 / 75000000 : ℝ) * bx4 * by1 * bz4 +
        (3637890743 / 225000000000 : ℝ) * bx4 * by2 * bz0 +
        (1532272459 / 90000000000 : ℝ) * bx4 * by2 * bz1 +
        (11642232319 / 675000000000 : ℝ) * bx4 * by2 * bz2 +
        (1467812507 / 90000000000 : ℝ) * bx4 * by2 * bz3 +
        (38968841 / 3000000000 : ℝ) * bx4 * by2 * bz4 +
        (2771351833 / 187500000000 : ℝ) * bx4 * by3 * bz0 +
        (91430106451 / 6000000000000 : ℝ) * bx4 * by3 * bz1 +
        (45089699749 / 3000000000000 : ℝ) * bx4 * by3 * bz2 +
        (16213028291 / 1200000000000 : ℝ) * bx4 * by3 * bz3 +
        (555376307 / 60000000000 : ℝ) * bx4 * by3 * bz4 +
        (1025029837 / 78125000000 : ℝ) * bx4 * by4 * bz0 +
        (49728862253 / 3750000000000 : ℝ) * bx4 * by4 * bz1 +
        (1141055000639 / 90000000000000 : ℝ) * bx4 * by4 * bz2 +
        (63507467431 / 6000000000000 : ℝ) * bx4 * by4 * bz3 +
        (3186845759 / 600000000000 : ℝ) * bx4 * by4 * bz4 +
        (29101 / 1562500 : ℝ) * bx5 * by0 * bz0 +
        (384499 / 18750000 : ℝ) * bx5 * by0 * bz1 +
        (152797 / 7031250 : ℝ) * bx5 * by0 * bz2 +
        (20491 / 937500 : ℝ) * bx5 * by0 * bz3 +
        (932 / 46875 : ℝ) * bx5 * by0 * bz4 +
        (1375277 / 75000000 : ℝ) * bx5 * by1 * bz0 +
        (196613 / 10000000 : ℝ) * bx5 * by1 * bz1 +
        (1826369 / 90000000 : ℝ) * bx5 * by1 * bz2 +
        (147769 / 7500000 : ℝ) * bx5 * by1 * bz3 +
        (12547 / 750000 : ℝ) * bx5 * by1 * bz4 +
        (19328273 / 1125000000 : ℝ) * bx5 * by2 * bz0 +
        (162150067 / 9000000000 : ℝ) * bx5 * by2 * bz1 +
        (611535139 / 33750000000 : ℝ) * bx5 * by2 * bz2 +
        (151684649 / 9000000000 : ℝ) * bx5 * by2 * bz3 +
        (1448287 / 112500000 : ℝ) * bx5 * by2 * bz4 +
        (72833501 / 4687500000 : ℝ) * bx5 * by3 * bz0 +
        (2395913161 / 150000000000 : ℝ) * bx5 * by3 * bz1 +
        (14058115363 / 900000000000 : ℝ) * bx5 * by3 * bz2 +
        (823014287 / 60000000000 : ℝ) * bx5 * by3 * bz3 +
        (17400181 / 2000000000 : ℝ) * bx5 * by3 * bz4 +
        (80024653 / 5859375000 : ℝ) * bx5 * by4 * bz0 +
        (86054399 / 6250000000 : ℝ) * bx5 * by4 * bz1 +
        (29271587437 / 2250000000000 : ℝ) * bx5 * by4 * bz2 +
        (6277661537 / 600000000000 : ℝ) * bx5 * by4 * bz3 +
        (129285239 / 30000000000 : ℝ) * bx5 * by4 * bz4 +
        (1579 / 78125 : ℝ) * bx6 * by0 * bz0 +
        (69 / 3125 : ℝ) * bx6 * by0 * bz1 +
        (5438 / 234375 : ℝ) * bx6 * by0 * bz2 +
        (72 / 3125 : ℝ) * bx6 * by0 * bz3 +
        (64 / 3125 : ℝ) * bx6 * by0 * bz4 +
        (152961 / 7812500 : ℝ) * bx6 * by1 * bz0 +
        (652743 / 31250000 : ℝ) * bx6 * by1 * bz1 +
        (1002911 / 46875000 : ℝ) * bx6 * by1 * bz2 +
        (63959 / 3125000 : ℝ) * bx6 * by1 * bz3 +
        (1314 / 78125 : ℝ) * bx6 * by1 * bz4 +
        (4247423 / 234375000 : ℝ) * bx6 * by2 * bz0 +
        (1183661 / 62500000 : ℝ) * bx6 * by2 * bz1 +
        (53131789 / 2812500000 : ℝ) * bx6 * by2 * bz2 +
        (1076857 / 62500000 : ℝ) * bx6 * by2 * bz3 +
        (116947 / 9375000 : ℝ) * bx6 * by2 * bz4 +
        (3167853 / 195312500 : ℝ) * bx6 * by3 * bz0 +
        (103918843 / 6250000000 : ℝ) * bx6 * by3 * bz1 +
        (60344539 / 3750000000 : ℝ) * bx6 * by3 * bz2 +
        (6862567 / 500000000 : ℝ) * bx6 * by3 * bz3 +
        (195453 / 25000000 : ℝ) * bx6 * by3 * bz4 +
        (3445679 / 244140625 : ℝ) * bx6 * by4 * bz0 +
        (55408849 / 3906250000 : ℝ) * bx6 * by4 * bz1 +
        (412573933 / 31250000000 : ℝ) * bx6 * by4 * bz2 +
        (126400177 / 12500000000 : ℝ) * bx6 * by4 * bz3 +
        (7340591 / 2500000000 : ℝ) * bx6 * by4 * bz4 := by
    dsimp [steepEndpointBoundaryA4MarginSlack, x, y, z,
      bx0, bx1, bx2, bx3, bx4, bx5, bx6,
      by0, by1, by2, by3, by4, bz0, bz1, bz2, bz3, bz4]
    rw [hN_eq]
    ring_nf
  rw [hidentity]
  exact hbern

/-- Core interval form of the slack boundary-margin certificate.

The wrapper below derives the rational interval bounds from the strict slack
relation.  Keeping them explicit makes the remaining polynomial obligation
smaller and prevents future proof attempts from rediscovering this narrowing. -/
theorem wrongHalf_steep_endpoint_boundary_a4_margin_slack_interval_nonneg
    (Y a c W : ℝ)
    (_hY_nonneg : 0 ≤ Y)
    (_hN_nonneg : 0 ≤ a - a * Y / 2 - W)
    (hN_eq : a - a * Y / 2 - W = 1 - c * Y)
    (_hW_pos : 0 < W)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (_ha0 : 0 ≤ a)
    (_hc0 : 0 ≤ c)
    (_hca : c < a)
    (_hunit : a ^ 2 + c ^ 2 = 1)
    (hY_lt : Y < 1)
    (ha_lt : a < (4 / 5 : ℝ))
    (hc_gt : (3 / 5 : ℝ) < c)
    (_hp_lower : (7 / 5 : ℝ) < a + c)
    (ha_gt : (7 / 10 : ℝ) < a)
    (hc_lt : c < (71 / 100 : ℝ)) :
    0 ≤ steepEndpointBoundaryA4MarginSlack Y a c W := by
  exact wrongHalf_steep_endpoint_boundary_a4_margin_slack_box_nonneg
    Y a c W hN_eq hY_gt hY_lt ha_lt hc_gt ha_gt hc_lt

/-- Slack-form endpoint boundary margin certificate.

This is the same polynomial as
`wrongHalf_steep_endpoint_boundary_a4_margin_denorm_nonneg`, but the
narrowness assumption has been replaced by a named positive slack
`W = a - (1-cY) - aY/2`.  The support-boundary relation is retained as the
equation `a - aY/2 - W = 1 - cY`; without this equation the scalar statement is
false. -/
theorem wrongHalf_steep_endpoint_boundary_a4_margin_slack_nonneg
    (Y a c W : ℝ)
    (hY_nonneg : 0 ≤ Y)
    (hN_nonneg : 0 ≤ a - a * Y / 2 - W)
    (hN_eq : a - a * Y / 2 - W = 1 - c * Y)
    (hW_pos : 0 < W)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hY_lt : Y < 1) :
    0 ≤ steepEndpointBoundaryA4MarginSlack Y a c W := by
  have hN_narrow : 1 - c * Y + a * Y / 2 < a := by
    nlinarith [hN_eq, hW_pos]
  have ha_lt : a < (4 / 5 : ℝ) :=
    wrongHalf_steep_endpoint_slack_forces_a_lt_four_fifths
      Y a c W hY_nonneg hN_eq hW_pos ha0 hc0 hunit hY_lt
  have hc_gt : (3 / 5 : ℝ) < c :=
    wrongHalf_steep_endpoint_slack_forces_three_fifths_lt_c
      Y a c W hY_nonneg hN_eq hW_pos ha0 hc0 hunit hY_lt
  have hp_lower : (7 / 5 : ℝ) < a + c :=
    wrongHalf_steep_endpoint_sum_lower
      Y a c hY_nonneg hN_narrow ha0 hc0 hca hunit hY_lt
  have ha_gt : (7 / 10 : ℝ) < a :=
    wrongHalf_steep_unit_forces_seven_tenths_lt_a a c ha0 hc0 hca hunit
  have hc_lt : c < (71 / 100 : ℝ) :=
    wrongHalf_steep_unit_forces_c_lt_seventy_one_hundredths a c ha0 hc0 hca hunit
  exact wrongHalf_steep_endpoint_boundary_a4_margin_slack_interval_nonneg
    Y a c W hY_nonneg hN_nonneg hN_eq hW_pos hY_gt ha0 hc0 hca hunit hY_lt
    ha_lt hc_gt hp_lower ha_gt hc_lt

/-- Boundary endpoint margin certificate in terms of the support-boundary point
`X₀ = (1-cY)/a`.  This isolates the true scalar hypotheses needed at the
boundary and removes the original witness `X` from the remaining polynomial
obligation. -/
theorem wrongHalf_steep_endpoint_boundary_a4_margin_denorm_nonneg
    (Y a c : ℝ)
    (hY_nonneg : 0 ≤ Y)
    (hN_nonneg : 0 ≤ 1 - c * Y)
    (hN_narrow : 1 - c * Y + a * Y / 2 < a)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hY_lt : Y < 1) :
    0 ≤ steepEndpointBoundaryA4Margin Y a c := by
  let W : ℝ := a - (1 - c * Y) - a * Y / 2
  have hW_pos : 0 < W := by
    dsimp [W]
    linarith
  have hN_slack : 0 ≤ a - a * Y / 2 - W := by
    dsimp [W]
    linarith
  have hslack :
      0 ≤ steepEndpointBoundaryA4MarginSlack Y a c W :=
    wrongHalf_steep_endpoint_boundary_a4_margin_slack_nonneg
      Y a c W hY_nonneg hN_slack (by dsimp [W]; ring) hW_pos hY_gt
      ha0 hc0 hca hunit hY_lt
  have hidentity :
      steepEndpointBoundaryA4Margin Y a c =
        steepEndpointBoundaryA4MarginSlack Y a c W :=
    steepEndpointBoundaryA4Margin_eq_slack Y a c W (by dsimp [W])
  rwa [hidentity]

/-- Boundary endpoint margin certificate in terms of the support-boundary point
`X₀ = (1-cY)/a`, converted from denominator-free boundary assumptions. -/
theorem wrongHalf_steep_endpoint_boundary_a4_margin_nonneg
    (Y a c : ℝ)
    (hY_nonneg : 0 ≤ Y)
    (hX0_nonneg : 0 ≤ (1 - c * Y) / a)
    (hX0_narrow : (1 - c * Y) / a + Y / 2 < 1)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hY_lt : Y < 1) :
    0 ≤ steepEndpointBoundaryA4Margin Y a c := by
  have ha_pos : 0 < a := lt_of_le_of_lt hc0 hca
  have hN_nonneg : 0 ≤ 1 - c * Y := by
    have hmul := mul_nonneg hX0_nonneg (le_of_lt ha_pos)
    have hrewrite : (1 - c * Y) / a * a = 1 - c * Y := by
      exact div_mul_cancel₀ (1 - c * Y) (ne_of_gt ha_pos)
    nlinarith
  have hN_narrow : 1 - c * Y + a * Y / 2 < a := by
    have hmul := mul_lt_mul_of_pos_right hX0_narrow ha_pos
    have hrewrite : ((1 - c * Y) / a + Y / 2) * a =
        1 - c * Y + a * Y / 2 := by
      field_simp [ne_of_gt ha_pos]
    nlinarith
  exact wrongHalf_steep_endpoint_boundary_a4_margin_denorm_nonneg
    Y a c hY_nonneg hN_nonneg hN_narrow hY_gt ha0 hc0 hca hunit hY_lt

/-- Boundary endpoint margin certificate in terms of the support-boundary point
`X₀ = (1-cY)/a`, converted from the denominator-free polynomial form. -/
theorem wrongHalf_steep_endpoint_margin_support_boundary_feasible_nonneg
    (Y a c : ℝ)
    (hY_nonneg : 0 ≤ Y)
    (hX0_nonneg : 0 ≤ (1 - c * Y) / a)
    (hX0_narrow : (1 - c * Y) / a + Y / 2 < 1)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hY_lt : Y < 1) :
    0 ≤ a ^ 4 * steepEndpointSquareMargin ((1 - c * Y) / a) Y (a + c) := by
  have ha_pos : 0 < a := lt_of_le_of_lt hc0 hca
  have hpoly : 0 ≤ steepEndpointBoundaryA4Margin Y a c :=
    wrongHalf_steep_endpoint_boundary_a4_margin_nonneg
      Y a c hY_nonneg hX0_nonneg hX0_narrow hY_gt ha0 hc0 hca hunit hY_lt
  have hidentity :=
    steepEndpointBoundaryA4Margin_eq_scaled_margin Y a c (ne_of_gt ha_pos)
  linarith

/-- Boundary value of the endpoint margin at the support line
`X₀ = (1-cY)/a`, with denominators cleared by multiplying by `a^4`. -/
theorem wrongHalf_steep_endpoint_margin_support_boundary_a4_scaled_nonneg
    (X Y a c : ℝ)
    (_hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hnarrow : X + Y / 2 < 1)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (hendpoint : 1 ≤ X / 2 + Y)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hsupport : 1 ≤ a * X + c * Y)
    (hY_lt : Y < 1) :
    0 ≤ a ^ 4 * steepEndpointSquareMargin ((1 - c * Y) / a) Y (a + c) := by
  have ha_pos : 0 < a := lt_of_le_of_lt hc0 hca
  have hX0_le : (1 - c * Y) / a ≤ X := by
    rw [div_le_iff₀ ha_pos]
    nlinarith
  have hc_lt_one : c < 1 := by nlinarith [hunit, hc0, hca, sq_nonneg (c - 1)]
  have hcY_lt_one : c * Y < 1 := by
    have hY_pos : 0 < Y := by linarith
    have hmul_lt : c * Y < 1 * 1 := by
      exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (le_of_lt hc_lt_one) hY_lt hY_nonneg
        (by norm_num)
    simpa using hmul_lt
  have hX0_nonneg : 0 ≤ (1 - c * Y) / a := by
    exact div_nonneg (by linarith) (le_of_lt ha_pos)
  have hX0_narrow : (1 - c * Y) / a + Y / 2 < 1 := by
    linarith
  exact wrongHalf_steep_endpoint_margin_support_boundary_feasible_nonneg
    Y a c hY_nonneg hX0_nonneg hX0_narrow hY_gt
    ha0 hc0 hca hunit hY_lt

/-- Boundary value of the endpoint margin at the support line
`X₀ = (1-cY)/a`, recovered in the `a^2`-scaled form from the denominator-free
`a^4` certificate. -/
theorem wrongHalf_steep_endpoint_margin_support_boundary_scaled_nonneg
    (X Y a c : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hnarrow : X + Y / 2 < 1)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (hendpoint : 1 ≤ X / 2 + Y)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hsupport : 1 ≤ a * X + c * Y)
    (hY_lt : Y < 1) :
    0 ≤ a ^ 2 * steepEndpointSquareMargin ((1 - c * Y) / a) Y (a + c) := by
  have ha_pos : 0 < a := lt_of_le_of_lt hc0 hca
  have hscaled4 :
      0 ≤ a ^ 4 * steepEndpointSquareMargin ((1 - c * Y) / a) Y (a + c) :=
    wrongHalf_steep_endpoint_margin_support_boundary_a4_scaled_nonneg
      X Y a c hX_nonneg hY_nonneg hunit_dist hnarrow hY_gt hendpoint
      ha0 hc0 hca hunit hsupport hY_lt
  have ha_sq_pos : 0 < a ^ 2 := sq_pos_of_pos ha_pos
  by_contra hnot
  have hneg :
      a ^ 2 * steepEndpointSquareMargin ((1 - c * Y) / a) Y (a + c) < 0 :=
    lt_of_not_ge hnot
  have hprod_neg :
      a ^ 2 * (a ^ 2 * steepEndpointSquareMargin ((1 - c * Y) / a) Y (a + c)) < 0 :=
    mul_neg_of_pos_of_neg ha_sq_pos hneg
  have hrewrite :
      a ^ 2 * (a ^ 2 * steepEndpointSquareMargin ((1 - c * Y) / a) Y (a + c)) =
        a ^ 4 * steepEndpointSquareMargin ((1 - c * Y) / a) Y (a + c) := by
    ring
  linarith

/-- Boundary value of the endpoint margin at the support line
`X₀ = (1-cY)/a`, recovered from the scaled polynomial certificate. -/
theorem wrongHalf_steep_endpoint_margin_support_boundary_nonneg
    (X Y a c : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hnarrow : X + Y / 2 < 1)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (hendpoint : 1 ≤ X / 2 + Y)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hsupport : 1 ≤ a * X + c * Y)
    (hY_lt : Y < 1) :
    0 ≤ steepEndpointSquareMargin ((1 - c * Y) / a) Y (a + c) := by
  have ha_pos : 0 < a := lt_of_le_of_lt hc0 hca
  have hscaled :
      0 ≤ a ^ 2 * steepEndpointSquareMargin ((1 - c * Y) / a) Y (a + c) :=
    wrongHalf_steep_endpoint_margin_support_boundary_scaled_nonneg
      X Y a c hX_nonneg hY_nonneg hunit_dist hnarrow hY_gt hendpoint
      ha0 hc0 hca hunit hsupport hY_lt
  have ha_sq_pos : 0 < a ^ 2 := sq_pos_of_pos ha_pos
  by_contra hnot
  have hneg : steepEndpointSquareMargin ((1 - c * Y) / a) Y (a + c) < 0 :=
    lt_of_not_ge hnot
  have hprod_neg :
      a ^ 2 * steepEndpointSquareMargin ((1 - c * Y) / a) Y (a + c) < 0 :=
    mul_neg_of_pos_of_neg ha_sq_pos hneg
  linarith

set_option maxHeartbeats 4000000 in
-- Generated Bernstein certificate over the pure rational box.
set_option maxRecDepth 2000 in
/-- Slack-expanded sign certificate for the compact quotient in the
support-surplus factorization of the steep endpoint monotonicity difference. -/
theorem wrongHalf_steep_endpoint_mono_boundary_quotient_slack_box_nonneg
    (Y a c W : ℝ)
    (hN_eq : a - a * Y / 2 - W = 1 - c * Y)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (hY_lt : Y < 1)
    (ha_lt : a < (4 / 5 : ℝ))
    (hc_gt : (3 / 5 : ℝ) < c)
    (ha_gt : (7 / 10 : ℝ) < a)
    (hc_lt : c < (71 / 100 : ℝ)) :
    0 ≤ steepEndpointMonoBoundaryQuotientSlack Y a c W := by
  let x : ℝ := 10 * a - 7
  let y : ℝ := (100 * c - 60) / 11
  let z : ℝ := 5 * Y - 4
  have hx0 : 0 ≤ x := by dsimp [x]; linarith
  have hx1 : 0 ≤ 1 - x := by dsimp [x]; nlinarith
  have hy0 : 0 ≤ y := by dsimp [y]; nlinarith
  have hy1 : 0 ≤ 1 - y := by dsimp [y]; nlinarith
  have hz0 : 0 ≤ z := by dsimp [z]; linarith
  have hz1 : 0 ≤ 1 - z := by dsimp [z]; linarith
  let bx0 : ℝ := (1 : ℝ) * x ^ (0 : Nat) * (1 - x) ^ (4 : Nat)
  let bx1 : ℝ := (4 : ℝ) * x ^ (1 : Nat) * (1 - x) ^ (3 : Nat)
  let bx2 : ℝ := (6 : ℝ) * x ^ (2 : Nat) * (1 - x) ^ (2 : Nat)
  let bx3 : ℝ := (4 : ℝ) * x ^ (3 : Nat) * (1 - x) ^ (1 : Nat)
  let bx4 : ℝ := (1 : ℝ) * x ^ (4 : Nat) * (1 - x) ^ (0 : Nat)
  let by0 : ℝ := (1 : ℝ) * y ^ (0 : Nat) * (1 - y) ^ (3 : Nat)
  let by1 : ℝ := (3 : ℝ) * y ^ (1 : Nat) * (1 - y) ^ (2 : Nat)
  let by2 : ℝ := (3 : ℝ) * y ^ (2 : Nat) * (1 - y) ^ (1 : Nat)
  let by3 : ℝ := (1 : ℝ) * y ^ (3 : Nat) * (1 - y) ^ (0 : Nat)
  let bz0 : ℝ := (1 : ℝ) * z ^ (0 : Nat) * (1 - z) ^ (3 : Nat)
  let bz1 : ℝ := (3 : ℝ) * z ^ (1 : Nat) * (1 - z) ^ (2 : Nat)
  let bz2 : ℝ := (3 : ℝ) * z ^ (2 : Nat) * (1 - z) ^ (1 : Nat)
  let bz3 : ℝ := (1 : ℝ) * z ^ (3 : Nat) * (1 - z) ^ (0 : Nat)
  have hbx0 : 0 ≤ bx0 := by dsimp [bx0]; positivity
  have hbx1 : 0 ≤ bx1 := by dsimp [bx1]; positivity
  have hbx2 : 0 ≤ bx2 := by dsimp [bx2]; positivity
  have hbx3 : 0 ≤ bx3 := by dsimp [bx3]; positivity
  have hbx4 : 0 ≤ bx4 := by dsimp [bx4]; positivity
  have hby0 : 0 ≤ by0 := by dsimp [by0]; positivity
  have hby1 : 0 ≤ by1 := by dsimp [by1]; positivity
  have hby2 : 0 ≤ by2 := by dsimp [by2]; positivity
  have hby3 : 0 ≤ by3 := by dsimp [by3]; positivity
  have hbz0 : 0 ≤ bz0 := by dsimp [bz0]; positivity
  have hbz1 : 0 ≤ bz1 := by dsimp [bz1]; positivity
  have hbz2 : 0 ≤ bz2 := by dsimp [bz2]; positivity
  have hbz3 : 0 ≤ bz3 := by dsimp [bz3]; positivity
  have hbern : 0 ≤
        (12763 / 500000 : ℝ) * bx0 * by0 * bz0 +
        (65663 / 1500000 : ℝ) * bx0 * by0 * bz1 +
        (80407 / 1500000 : ℝ) * bx0 * by0 * bz2 +
        (6663 / 100000 : ℝ) * bx0 * by0 * bz3 +
        (16999 / 300000 : ℝ) * bx0 * by1 * bz0 +
        (1225789 / 18000000 : ℝ) * bx0 * by1 * bz1 +
        (129517 / 1800000 : ℝ) * bx0 * by1 * bz2 +
        (32559 / 400000 : ℝ) * bx0 * by1 * bz3 +
        (10985203 / 150000000 : ℝ) * bx0 * by2 * bz0 +
        (3887603 / 50000000 : ℝ) * bx0 * by2 * bz1 +
        (34241671 / 450000000 : ℝ) * bx0 * by2 * bz2 +
        (2496419 / 30000000 : ℝ) * bx0 * by2 * bz3 +
        (10001961 / 125000000 : ℝ) * bx0 * by3 * bz0 +
        (235530991 / 3000000000 : ℝ) * bx0 * by3 * bz1 +
        (36503391 / 500000000 : ℝ) * bx0 * by3 * bz2 +
        (16104919 / 200000000 : ℝ) * bx0 * by3 * bz3 +
        (1517 / 31250 : ℝ) * bx1 * by0 * bz0 +
        (18719 / 300000 : ℝ) * bx1 * by0 * bz1 +
        (52231 / 750000 : ℝ) * bx1 * by0 * bz2 +
        (8223 / 100000 : ℝ) * bx1 * by0 * bz3 +
        (2282321 / 30000000 : ℝ) * bx1 * by1 * bz0 +
        (4999351 / 60000000 : ℝ) * bx1 * by1 * bz1 +
        (7646867 / 90000000 : ℝ) * bx1 * by1 * bz2 +
        (1134391 / 12000000 : ℝ) * bx1 * by1 * bz3 +
        (8932991 / 100000000 : ℝ) * bx1 * by2 * bz0 +
        (161898139 / 1800000000 : ℝ) * bx1 * by2 * bz1 +
        (19471307 / 225000000 : ℝ) * bx1 * by2 * bz2 +
        (3778073 / 40000000 : ℝ) * bx1 * by2 * bz3 +
        (4657989 / 50000000 : ℝ) * bx1 * by3 * bz0 +
        (528786329 / 6000000000 : ℝ) * bx1 * by3 * bz1 +
        (24437227 / 300000000 : ℝ) * bx1 * by3 * bz2 +
        (7244483 / 80000000 : ℝ) * bx1 * by3 * bz3 +
        (53317 / 750000 : ℝ) * bx2 * by0 * bz0 +
        (10093 / 125000 : ℝ) * bx2 * by0 * bz1 +
        (192959 / 2250000 : ℝ) * bx2 * by0 * bz2 +
        (2461 / 25000 : ℝ) * bx2 * by0 * bz3 +
        (2136101 / 22500000 : ℝ) * bx2 * by1 * bz0 +
        (13259731 / 135000000 : ℝ) * bx2 * by1 * bz1 +
        (3308953 / 33750000 : ℝ) * bx2 * by1 * bz2 +
        (108307 / 1000000 : ℝ) * bx2 * by1 * bz3 +
        (31444897 / 300000000 : ℝ) * bx2 * by2 * bz0 +
        (137412593 / 1350000000 : ℝ) * bx2 * by2 * bz1 +
        (262089517 / 2700000000 : ℝ) * bx2 * by2 * bz2 +
        (9575579 / 90000000 : ℝ) * bx2 * by2 * bz3 +
        (26416599 / 250000000 : ℝ) * bx2 * by3 * bz0 +
        (194824039 / 2000000000 : ℝ) * bx2 * by3 * bz1 +
        (270133483 / 3000000000 : ℝ) * bx2 * by3 * bz2 +
        (121677007 / 1200000000 : ℝ) * bx2 * by3 * bz3 +
        (11627 / 125000 : ℝ) * bx3 * by0 * bz0 +
        (37027 / 375000 : ℝ) * bx3 * by0 * bz1 +
        (9559 / 93750 : ℝ) * bx3 * by0 * bz2 +
        (721 / 6250 : ℝ) * bx3 * by0 * bz3 +
        (282777 / 2500000 : ℝ) * bx3 * by1 * bz0 +
        (507277 / 4500000 : ℝ) * bx3 * by1 * bz1 +
        (250217 / 2250000 : ℝ) * bx3 * by1 * bz2 +
        (3071 / 25000 : ℝ) * bx3 * by1 * bz3 +
        (896797 / 7500000 : ℝ) * bx3 * by2 * bz0 +
        (25477667 / 225000000 : ℝ) * bx3 * by2 * bz1 +
        (16158527 / 150000000 : ℝ) * bx3 * by2 * bz2 +
        (3575519 / 30000000 : ℝ) * bx3 * by2 * bz3 +
        (3669633 / 31250000 : ℝ) * bx3 * by3 * bz0 +
        (79740197 / 750000000 : ℝ) * bx3 * by3 * bz1 +
        (19764877 / 200000000 : ℝ) * bx3 * by3 * bz2 +
        (4528391 / 40000000 : ℝ) * bx3 * by3 * bz3 +
        (1784 / 15625 : ℝ) * bx4 * by0 * bz0 +
        (5452 / 46875 : ℝ) * bx4 * by0 * bz1 +
        (1848 / 15625 : ℝ) * bx4 * by0 * bz2 +
        (416 / 3125 : ℝ) * bx4 * by0 * bz3 +
        (30577 / 234375 : ℝ) * bx4 * by1 * bz0 +
        (3566 / 28125 : ℝ) * bx4 * by1 * bz1 +
        (87538 / 703125 : ℝ) * bx4 * by1 * bz2 +
        (6482 / 46875 : ℝ) * bx4 * by1 * bz3 +
        (104281 / 781250 : ℝ) * bx4 * by2 * bz0 +
        (97067 / 781250 : ℝ) * bx4 * by2 * bz1 +
        (277871 / 2343750 : ℝ) * bx4 * by2 * bz2 +
        (124679 / 937500 : ℝ) * bx4 * by2 * bz3 +
        (50133 / 390625 : ℝ) * bx4 * by3 * bz0 +
        (5382887 / 46875000 : ℝ) * bx4 * by3 * bz1 +
        (10113433 / 93750000 : ℝ) * bx4 * by3 * bz2 +
        (394341 / 3125000 : ℝ) * bx4 * by3 * bz3 := by
    positivity
  have hidentity :
      steepEndpointMonoBoundaryQuotientSlack Y a c W =
        (12763 / 500000 : ℝ) * bx0 * by0 * bz0 +
        (65663 / 1500000 : ℝ) * bx0 * by0 * bz1 +
        (80407 / 1500000 : ℝ) * bx0 * by0 * bz2 +
        (6663 / 100000 : ℝ) * bx0 * by0 * bz3 +
        (16999 / 300000 : ℝ) * bx0 * by1 * bz0 +
        (1225789 / 18000000 : ℝ) * bx0 * by1 * bz1 +
        (129517 / 1800000 : ℝ) * bx0 * by1 * bz2 +
        (32559 / 400000 : ℝ) * bx0 * by1 * bz3 +
        (10985203 / 150000000 : ℝ) * bx0 * by2 * bz0 +
        (3887603 / 50000000 : ℝ) * bx0 * by2 * bz1 +
        (34241671 / 450000000 : ℝ) * bx0 * by2 * bz2 +
        (2496419 / 30000000 : ℝ) * bx0 * by2 * bz3 +
        (10001961 / 125000000 : ℝ) * bx0 * by3 * bz0 +
        (235530991 / 3000000000 : ℝ) * bx0 * by3 * bz1 +
        (36503391 / 500000000 : ℝ) * bx0 * by3 * bz2 +
        (16104919 / 200000000 : ℝ) * bx0 * by3 * bz3 +
        (1517 / 31250 : ℝ) * bx1 * by0 * bz0 +
        (18719 / 300000 : ℝ) * bx1 * by0 * bz1 +
        (52231 / 750000 : ℝ) * bx1 * by0 * bz2 +
        (8223 / 100000 : ℝ) * bx1 * by0 * bz3 +
        (2282321 / 30000000 : ℝ) * bx1 * by1 * bz0 +
        (4999351 / 60000000 : ℝ) * bx1 * by1 * bz1 +
        (7646867 / 90000000 : ℝ) * bx1 * by1 * bz2 +
        (1134391 / 12000000 : ℝ) * bx1 * by1 * bz3 +
        (8932991 / 100000000 : ℝ) * bx1 * by2 * bz0 +
        (161898139 / 1800000000 : ℝ) * bx1 * by2 * bz1 +
        (19471307 / 225000000 : ℝ) * bx1 * by2 * bz2 +
        (3778073 / 40000000 : ℝ) * bx1 * by2 * bz3 +
        (4657989 / 50000000 : ℝ) * bx1 * by3 * bz0 +
        (528786329 / 6000000000 : ℝ) * bx1 * by3 * bz1 +
        (24437227 / 300000000 : ℝ) * bx1 * by3 * bz2 +
        (7244483 / 80000000 : ℝ) * bx1 * by3 * bz3 +
        (53317 / 750000 : ℝ) * bx2 * by0 * bz0 +
        (10093 / 125000 : ℝ) * bx2 * by0 * bz1 +
        (192959 / 2250000 : ℝ) * bx2 * by0 * bz2 +
        (2461 / 25000 : ℝ) * bx2 * by0 * bz3 +
        (2136101 / 22500000 : ℝ) * bx2 * by1 * bz0 +
        (13259731 / 135000000 : ℝ) * bx2 * by1 * bz1 +
        (3308953 / 33750000 : ℝ) * bx2 * by1 * bz2 +
        (108307 / 1000000 : ℝ) * bx2 * by1 * bz3 +
        (31444897 / 300000000 : ℝ) * bx2 * by2 * bz0 +
        (137412593 / 1350000000 : ℝ) * bx2 * by2 * bz1 +
        (262089517 / 2700000000 : ℝ) * bx2 * by2 * bz2 +
        (9575579 / 90000000 : ℝ) * bx2 * by2 * bz3 +
        (26416599 / 250000000 : ℝ) * bx2 * by3 * bz0 +
        (194824039 / 2000000000 : ℝ) * bx2 * by3 * bz1 +
        (270133483 / 3000000000 : ℝ) * bx2 * by3 * bz2 +
        (121677007 / 1200000000 : ℝ) * bx2 * by3 * bz3 +
        (11627 / 125000 : ℝ) * bx3 * by0 * bz0 +
        (37027 / 375000 : ℝ) * bx3 * by0 * bz1 +
        (9559 / 93750 : ℝ) * bx3 * by0 * bz2 +
        (721 / 6250 : ℝ) * bx3 * by0 * bz3 +
        (282777 / 2500000 : ℝ) * bx3 * by1 * bz0 +
        (507277 / 4500000 : ℝ) * bx3 * by1 * bz1 +
        (250217 / 2250000 : ℝ) * bx3 * by1 * bz2 +
        (3071 / 25000 : ℝ) * bx3 * by1 * bz3 +
        (896797 / 7500000 : ℝ) * bx3 * by2 * bz0 +
        (25477667 / 225000000 : ℝ) * bx3 * by2 * bz1 +
        (16158527 / 150000000 : ℝ) * bx3 * by2 * bz2 +
        (3575519 / 30000000 : ℝ) * bx3 * by2 * bz3 +
        (3669633 / 31250000 : ℝ) * bx3 * by3 * bz0 +
        (79740197 / 750000000 : ℝ) * bx3 * by3 * bz1 +
        (19764877 / 200000000 : ℝ) * bx3 * by3 * bz2 +
        (4528391 / 40000000 : ℝ) * bx3 * by3 * bz3 +
        (1784 / 15625 : ℝ) * bx4 * by0 * bz0 +
        (5452 / 46875 : ℝ) * bx4 * by0 * bz1 +
        (1848 / 15625 : ℝ) * bx4 * by0 * bz2 +
        (416 / 3125 : ℝ) * bx4 * by0 * bz3 +
        (30577 / 234375 : ℝ) * bx4 * by1 * bz0 +
        (3566 / 28125 : ℝ) * bx4 * by1 * bz1 +
        (87538 / 703125 : ℝ) * bx4 * by1 * bz2 +
        (6482 / 46875 : ℝ) * bx4 * by1 * bz3 +
        (104281 / 781250 : ℝ) * bx4 * by2 * bz0 +
        (97067 / 781250 : ℝ) * bx4 * by2 * bz1 +
        (277871 / 2343750 : ℝ) * bx4 * by2 * bz2 +
        (124679 / 937500 : ℝ) * bx4 * by2 * bz3 +
        (50133 / 390625 : ℝ) * bx4 * by3 * bz0 +
        (5382887 / 46875000 : ℝ) * bx4 * by3 * bz1 +
        (10113433 / 93750000 : ℝ) * bx4 * by3 * bz2 +
        (394341 / 3125000 : ℝ) * bx4 * by3 * bz3 := by
    dsimp [steepEndpointMonoBoundaryQuotientSlack, x, y, z,
      bx0, bx1, bx2, bx3, bx4, by0, by1, by2, by3, bz0, bz1, bz2, bz3]
    rw [hN_eq]
    ring_nf
  rw [hidentity]
  exact hbern

theorem wrongHalf_steep_endpoint_mono_boundary_quotient_slack_interval_nonneg
    (Y a c W : ℝ)
    (_hY_nonneg : 0 ≤ Y)
    (_hN_nonneg : 0 ≤ a - a * Y / 2 - W)
    (hN_eq : a - a * Y / 2 - W = 1 - c * Y)
    (_hW_pos : 0 < W)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (_ha0 : 0 ≤ a)
    (_hc0 : 0 ≤ c)
    (_hca : c < a)
    (_hunit : a ^ 2 + c ^ 2 = 1)
    (hY_lt : Y < 1)
    (ha_lt : a < (4 / 5 : ℝ))
    (hc_gt : (3 / 5 : ℝ) < c)
    (_hp_lower : (7 / 5 : ℝ) < a + c)
    (ha_gt : (7 / 10 : ℝ) < a)
    (hc_lt : c < (71 / 100 : ℝ)) :
    0 ≤ steepEndpointMonoBoundaryQuotientSlack Y a c W := by
  exact wrongHalf_steep_endpoint_mono_boundary_quotient_slack_box_nonneg
    Y a c W hN_eq hY_gt hY_lt ha_lt hc_gt ha_gt hc_lt

theorem wrongHalf_steep_endpoint_mono_boundary_quotient_slack_nonneg
    (Y a c W : ℝ)
    (hY_nonneg : 0 ≤ Y)
    (hN_nonneg : 0 ≤ a - a * Y / 2 - W)
    (hN_eq : a - a * Y / 2 - W = 1 - c * Y)
    (hW_pos : 0 < W)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hY_lt : Y < 1) :
    0 ≤ steepEndpointMonoBoundaryQuotientSlack Y a c W := by
  have hN_narrow : 1 - c * Y + a * Y / 2 < a := by
    nlinarith [hN_eq, hW_pos]
  have ha_lt : a < (4 / 5 : ℝ) :=
    wrongHalf_steep_endpoint_slack_forces_a_lt_four_fifths
      Y a c W hY_nonneg hN_eq hW_pos ha0 hc0 hunit hY_lt
  have hc_gt : (3 / 5 : ℝ) < c :=
    wrongHalf_steep_endpoint_slack_forces_three_fifths_lt_c
      Y a c W hY_nonneg hN_eq hW_pos ha0 hc0 hunit hY_lt
  have hp_lower : (7 / 5 : ℝ) < a + c :=
    wrongHalf_steep_endpoint_sum_lower
      Y a c hY_nonneg hN_narrow ha0 hc0 hca hunit hY_lt
  have ha_gt : (7 / 10 : ℝ) < a :=
    wrongHalf_steep_unit_forces_seven_tenths_lt_a a c ha0 hc0 hca hunit
  have hc_lt : c < (71 / 100 : ℝ) :=
    wrongHalf_steep_unit_forces_c_lt_seventy_one_hundredths a c ha0 hc0 hca hunit
  exact wrongHalf_steep_endpoint_mono_boundary_quotient_slack_interval_nonneg
    Y a c W hY_nonneg hN_nonneg hN_eq hW_pos hY_gt ha0 hc0 hca hunit hY_lt
    ha_lt hc_gt hp_lower ha_gt hc_lt

/-- Sign certificate for the compact quotient in the support-surplus
factorization of the steep endpoint monotonicity difference. -/
theorem wrongHalf_steep_endpoint_mono_boundary_quotient_nonneg
    (Y a c : ℝ)
    (hY_nonneg : 0 ≤ Y)
    (hN_nonneg : 0 ≤ 1 - c * Y)
    (hN_narrow : 1 - c * Y + a * Y / 2 < a)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hY_lt : Y < 1) :
    0 ≤ steepEndpointMonoBoundaryQuotient Y a c := by
  let W : ℝ := a - (1 - c * Y) - a * Y / 2
  have hW_pos : 0 < W := by
    dsimp [W]
    linarith
  have hN_slack : 0 ≤ a - a * Y / 2 - W := by
    dsimp [W]
    linarith
  have hslack :
      0 ≤ steepEndpointMonoBoundaryQuotientSlack Y a c W :=
    wrongHalf_steep_endpoint_mono_boundary_quotient_slack_nonneg
      Y a c W hY_nonneg hN_slack (by dsimp [W]; ring) hW_pos
      hY_gt ha0 hc0 hca hunit hY_lt
  have hidentity :
      steepEndpointMonoBoundaryQuotient Y a c =
        steepEndpointMonoBoundaryQuotientSlack Y a c W :=
    steepEndpointMonoBoundaryQuotient_eq_slack Y a c W (by dsimp [W]; ring)
  rwa [hidentity]

/-- Denominator-free sign certificate for the growth quotient at the
support-boundary endpoint. -/
theorem wrongHalf_steep_endpoint_mono_growth_boundary_value_nonneg
    (Y a c : ℝ)
    (hY_nonneg : 0 ≤ Y)
    (_hN_nonneg : 0 ≤ 1 - c * Y)
    (hN_narrow : 1 - c * Y + a * Y / 2 < a)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hY_lt : Y < 1) :
    0 ≤ steepEndpointMonoGrowthBoundaryValue Y a c := by
  let W : ℝ := a - (1 - c * Y) - a * Y / 2
  let L : ℝ := 4 - 2 * Y - c - a
  have hbase :
      0 ≤
        (Y - Y ^ 2 - (a + c) ^ 2 / 4) * a ^ 2 +
          3 * (a + c) * a * (a - a * Y / 2) -
            6 * (a - a * Y / 2) ^ 2 :=
    wrongHalf_steep_endpoint_growth_base_nonneg
      Y a c hY_nonneg hN_narrow hY_gt ha0 hc0 hca hunit hY_lt
  have hW_nonneg : 0 ≤ W := by
    dsimp [W]
    linarith
  have hW_bound : 2 * W ≤ a * L := by
    dsimp [L]
    exact wrongHalf_steep_endpoint_slack_bound
      Y a c W (by dsimp [W]) hY_nonneg hY_lt ha0 hc0 hca hunit
  have hresid : 0 ≤ 3 * a * L * W - 6 * W ^ 2 := by
    have hfactor : 0 ≤ a * L - 2 * W := by linarith
    have hWfactor : 0 ≤ W * (a * L - 2 * W) :=
      mul_nonneg hW_nonneg hfactor
    nlinarith
  have hdecomp :
      steepEndpointMonoGrowthBoundaryValue Y a c =
        ((Y - Y ^ 2 - (a + c) ^ 2 / 4) * a ^ 2 +
          3 * (a + c) * a * (a - a * Y / 2) -
            6 * (a - a * Y / 2) ^ 2) +
          (3 * a * L * W - 6 * W ^ 2) := by
    dsimp [steepEndpointMonoGrowthBoundaryValue, W, L]
    nlinarith [hunit]
  rw [hdecomp]
  exact add_nonneg hbase hresid

/-- Sign certificate for the quotient growth term after factoring off the
support surplus `aX+cY-1`. -/
theorem wrongHalf_steep_endpoint_mono_growth_boundary_nonneg
    (Y a c : ℝ)
    (hY_nonneg : 0 ≤ Y)
    (hN_nonneg : 0 ≤ 1 - c * Y)
    (hN_narrow : 1 - c * Y + a * Y / 2 < a)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hY_lt : Y < 1) :
    0 ≤ steepEndpointMonoGrowthQuotient ((1 - c * Y) / a) Y a c := by
  have ha_pos : 0 < a := lt_of_le_of_lt hc0 hca
  have hpoly : 0 ≤ steepEndpointMonoGrowthBoundaryValue Y a c :=
    wrongHalf_steep_endpoint_mono_growth_boundary_value_nonneg
      Y a c hY_nonneg hN_nonneg hN_narrow hY_gt ha0 hc0 hca hunit hY_lt
  rwa [steepEndpointMonoGrowthQuotient_support_boundary Y a c (ne_of_gt ha_pos)]

/-- Sign certificate for the growth quotient at the narrow endpoint, with the
endpoint substitution expanded out as a named polynomial. -/
theorem wrongHalf_steep_endpoint_mono_growth_narrow_value_nonneg
    (Y a c : ℝ)
    (hY_nonneg : 0 ≤ Y)
    (_hN_nonneg : 0 ≤ 1 - c * Y)
    (hN_narrow : 1 - c * Y + a * Y / 2 < a)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hY_lt : Y < 1) :
    0 ≤ steepEndpointMonoGrowthNarrowValue Y a c := by
  let W : ℝ := a - (1 - c * Y) - a * Y / 2
  let L : ℝ := 4 - 2 * Y - c - a
  have hbase :
      0 ≤
        (Y - Y ^ 2 - (a + c) ^ 2 / 4) * a ^ 2 +
          3 * (a + c) * a * (a - a * Y / 2) -
            6 * (a - a * Y / 2) ^ 2 :=
    wrongHalf_steep_endpoint_growth_base_nonneg
      Y a c hY_nonneg hN_narrow hY_gt ha0 hc0 hca hunit hY_lt
  have hW_nonneg : 0 ≤ W := by
    dsimp [W]
    linarith
  have hW_bound : 2 * W ≤ a * L := by
    dsimp [L]
    exact wrongHalf_steep_endpoint_slack_bound
      Y a c W (by dsimp [W]) hY_nonneg hY_lt ha0 hc0 hca hunit
  have hresid : 0 ≤ 2 * a * L * W - 3 * W ^ 2 := by
    have hfactor : 0 ≤ 2 * a * L - 3 * W := by nlinarith
    have hWfactor : 0 ≤ W * (2 * a * L - 3 * W) :=
      mul_nonneg hW_nonneg hfactor
    nlinarith
  have hdecomp :
      steepEndpointMonoGrowthNarrowValue Y a c =
        ((Y - Y ^ 2 - (a + c) ^ 2 / 4) * a ^ 2 +
          3 * (a + c) * a * (a - a * Y / 2) -
            6 * (a - a * Y / 2) ^ 2) +
          (2 * a * L * W - 3 * W ^ 2) := by
    dsimp [steepEndpointMonoGrowthNarrowValue, W, L]
    nlinarith [hunit]
  rw [hdecomp]
  exact add_nonneg hbase hresid

/-- Sign certificate for the growth quotient at the narrow endpoint
`X = 1 - Y/2`. -/
theorem wrongHalf_steep_endpoint_mono_growth_narrow_nonneg
    (Y a c : ℝ)
    (hY_nonneg : 0 ≤ Y)
    (hN_nonneg : 0 ≤ 1 - c * Y)
    (hN_narrow : 1 - c * Y + a * Y / 2 < a)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hY_lt : Y < 1) :
    0 ≤ steepEndpointMonoGrowthQuotient (1 - Y / 2) Y a c := by
  have hpoly : 0 ≤ steepEndpointMonoGrowthNarrowValue Y a c :=
    wrongHalf_steep_endpoint_mono_growth_narrow_value_nonneg
      Y a c hY_nonneg hN_nonneg hN_narrow hY_gt ha0 hc0 hca hunit hY_lt
  rwa [steepEndpointMonoGrowthQuotient_narrow]

theorem wrongHalf_steep_endpoint_mono_growth_quotient_nonneg
    (X Y a c : ℝ)
    (_hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (_hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hnarrow : X + Y / 2 < 1)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (_hendpoint : 1 ≤ X / 2 + Y)
    (hN_nonneg : 0 ≤ 1 - c * Y)
    (hN_narrow : 1 - c * Y + a * Y / 2 < a)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hY_lt : Y < 1)
    (hX0_le : (1 - c * Y) / a ≤ X) :
    0 ≤ steepEndpointMonoGrowthQuotient X Y a c := by
  have hX_le_narrow : X ≤ 1 - Y / 2 := by linarith
  have hboundary :
      0 ≤ steepEndpointMonoGrowthQuotient ((1 - c * Y) / a) Y a c :=
    wrongHalf_steep_endpoint_mono_growth_boundary_nonneg
      Y a c hY_nonneg hN_nonneg hN_narrow hY_gt ha0 hc0 hca hunit hY_lt
  have hnarrow_value :
      0 ≤ steepEndpointMonoGrowthQuotient (1 - Y / 2) Y a c :=
    wrongHalf_steep_endpoint_mono_growth_narrow_nonneg
      Y a c hY_nonneg hN_nonneg hN_narrow hY_gt ha0 hc0 hca hunit hY_lt
  have hboundary_quad :
      0 ≤ steepEndpointMonoGrowthBase Y a c +
          steepEndpointMonoGrowthSlope Y a c * ((1 - c * Y) / a) -
            a ^ 2 * ((1 - c * Y) / a) ^ 2 := by
    rwa [← steepEndpointMonoGrowthQuotient_eq_quadratic ((1 - c * Y) / a) Y a c]
  have hnarrow_quad :
      0 ≤ steepEndpointMonoGrowthBase Y a c +
          steepEndpointMonoGrowthSlope Y a c * (1 - Y / 2) -
            a ^ 2 * (1 - Y / 2) ^ 2 := by
    rwa [← steepEndpointMonoGrowthQuotient_eq_quadratic (1 - Y / 2) Y a c]
  have hquad :
      0 ≤ steepEndpointMonoGrowthBase Y a c +
          steepEndpointMonoGrowthSlope Y a c * X - a ^ 2 * X ^ 2 :=
    concave_quadratic_nonneg_between
      (a ^ 2) (steepEndpointMonoGrowthSlope Y a c)
      (steepEndpointMonoGrowthBase Y a c)
      ((1 - c * Y) / a) X (1 - Y / 2)
      (sq_nonneg a) hX0_le hX_le_narrow hboundary_quad hnarrow_quad
  rwa [steepEndpointMonoGrowthQuotient_eq_quadratic X Y a c]

theorem wrongHalf_steep_endpoint_margin_mono_quotient_nonneg
    (X Y a c : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hnarrow : X + Y / 2 < 1)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (hendpoint : 1 ≤ X / 2 + Y)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hsupport : 1 ≤ a * X + c * Y)
    (hY_lt : Y < 1)
    (hX0_le : (1 - c * Y) / a ≤ X) :
    0 ≤ steepEndpointMonoA4Quotient X Y a c := by
  have ha_pos : 0 < a := lt_of_le_of_lt hc0 hca
  have hc_lt_one : c < 1 := by nlinarith [hunit, hc0, hca, sq_nonneg (c - 1)]
  have hcY_lt_one : c * Y < 1 := by
    have hY_pos : 0 < Y := by linarith
    have hmul_lt : c * Y < 1 * 1 := by
      exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (le_of_lt hc_lt_one) hY_lt hY_nonneg
        (by norm_num)
    simpa using hmul_lt
  have hN_nonneg : 0 ≤ 1 - c * Y := by linarith
  have hX0_narrow : (1 - c * Y) / a + Y / 2 < 1 := by linarith
  have hN_narrow : 1 - c * Y + a * Y / 2 < a := by
    have hmul := mul_lt_mul_of_pos_right hX0_narrow ha_pos
    have hrewrite : ((1 - c * Y) / a + Y / 2) * a =
        1 - c * Y + a * Y / 2 := by
      field_simp [ne_of_gt ha_pos]
    nlinarith
  have hsurplus : 0 ≤ a * X + c * Y - 1 := by linarith
  have hboundary : 0 ≤ steepEndpointMonoBoundaryQuotient Y a c :=
    wrongHalf_steep_endpoint_mono_boundary_quotient_nonneg
      Y a c hY_nonneg hN_nonneg hN_narrow hY_gt ha0 hc0 hca hunit hY_lt
  have hgrowth : 0 ≤ steepEndpointMonoGrowthQuotient X Y a c :=
    wrongHalf_steep_endpoint_mono_growth_quotient_nonneg
      X Y a c hX_nonneg hY_nonneg hunit_dist hnarrow hY_gt hendpoint
      hN_nonneg hN_narrow ha0 hc0 hca hunit hY_lt hX0_le
  rw [steepEndpointMonoA4Quotient_boundary_factor]
  positivity

/-- Monotonicity of the endpoint margin from the support-line boundary to the
actual `X` in the steep small-vertical branch, in scaled difference form. -/
theorem wrongHalf_steep_endpoint_margin_mono_scaled_difference_nonneg
    (X Y a c : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hnarrow : X + Y / 2 < 1)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (hendpoint : 1 ≤ X / 2 + Y)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hsupport : 1 ≤ a * X + c * Y)
    (hY_lt : Y < 1)
    (hX0_le : (1 - c * Y) / a ≤ X) :
    0 ≤
      a ^ 4 *
        (steepEndpointSquareMargin X Y (a + c) -
          steepEndpointSquareMargin ((1 - c * Y) / a) Y (a + c)) := by
  have ha_pos : 0 < a := lt_of_le_of_lt hc0 hca
  have hsurplus : 0 ≤ a * X + c * Y - 1 := by linarith
  have hquot : 0 ≤ steepEndpointMonoA4Quotient X Y a c :=
    wrongHalf_steep_endpoint_margin_mono_quotient_nonneg
      X Y a c hX_nonneg hY_nonneg hunit_dist hnarrow hY_gt hendpoint
      ha0 hc0 hca hunit hsupport hY_lt hX0_le
  rw [steepEndpointMonoA4Quotient_factor X Y a c (ne_of_gt ha_pos)]
  exact mul_nonneg hsurplus hquot

/-- Monotonicity of the endpoint margin from the support-line boundary to the
actual `X` in the steep small-vertical branch, recovered from the scaled
difference certificate. -/
theorem wrongHalf_steep_endpoint_margin_mono_from_support_boundary
    (X Y a c : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hnarrow : X + Y / 2 < 1)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (hendpoint : 1 ≤ X / 2 + Y)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hsupport : 1 ≤ a * X + c * Y)
    (hY_lt : Y < 1)
    (hX0_le : (1 - c * Y) / a ≤ X) :
    steepEndpointSquareMargin ((1 - c * Y) / a) Y (a + c) ≤
      steepEndpointSquareMargin X Y (a + c) := by
  have ha_pos : 0 < a := lt_of_le_of_lt hc0 hca
  have hscaled :
      0 ≤
        a ^ 4 *
          (steepEndpointSquareMargin X Y (a + c) -
            steepEndpointSquareMargin ((1 - c * Y) / a) Y (a + c)) :=
    wrongHalf_steep_endpoint_margin_mono_scaled_difference_nonneg
      X Y a c hX_nonneg hY_nonneg hunit_dist hnarrow hY_gt hendpoint
      ha0 hc0 hca hunit hsupport hY_lt hX0_le
  have ha4_pos : 0 < a ^ 4 := by positivity
  by_contra hnot
  have hdiff_neg :
      steepEndpointSquareMargin X Y (a + c) -
          steepEndpointSquareMargin ((1 - c * Y) / a) Y (a + c) < 0 := by
    linarith
  have hprod_neg :
      a ^ 4 *
        (steepEndpointSquareMargin X Y (a + c) -
          steepEndpointSquareMargin ((1 - c * Y) / a) Y (a + c)) < 0 :=
    mul_neg_of_pos_of_neg ha4_pos hdiff_neg
  linarith

/-- Endpoint square inequality for the steep vertical-contact determinant
optimization.  This is the polynomial check at the left endpoint
`u = (a + c) / 2 - X` of the quarter-circle minimization. -/
theorem wrongHalf_steep_vertical_contact_endpoint_square
    (X Y a c : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hnarrow : X + Y / 2 < 1)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (_hX_lt : X < (3 / 5 : ℝ))
    (hendpoint : 1 ≤ X / 2 + Y)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hsupport : 1 ≤ a * X + c * Y)
    (hY_lt : Y < 1) :
    (1 - X / 2 - Y / 2 - ((a + c) / 2 - X) * Y) ^ 2 ≤
      X ^ 2 * ((1 / 2 : ℝ) ^ 2 - ((a + c) / 2 - X) ^ 2) := by
  have ha_pos : 0 < a := lt_of_le_of_lt hc0 hca
  have hX0_le : (1 - c * Y) / a ≤ X := by
    rw [div_le_iff₀ ha_pos]
    nlinarith
  have hboundary :
      0 ≤ steepEndpointSquareMargin ((1 - c * Y) / a) Y (a + c) :=
    wrongHalf_steep_endpoint_margin_support_boundary_nonneg
      X Y a c hX_nonneg hY_nonneg hunit_dist hnarrow hY_gt hendpoint
      ha0 hc0 hca hunit hsupport hY_lt
  have hmono :
      steepEndpointSquareMargin ((1 - c * Y) / a) Y (a + c) ≤
        steepEndpointSquareMargin X Y (a + c) :=
    wrongHalf_steep_endpoint_margin_mono_from_support_boundary
      X Y a c hX_nonneg hY_nonneg hunit_dist hnarrow hY_gt hendpoint
      ha0 hc0 hca hunit hsupport hY_lt hX0_le
  have hmargin : 0 ≤ steepEndpointSquareMargin X Y (a + c) := le_trans hboundary hmono
  dsimp [steepEndpointSquareMargin] at hmargin
  nlinarith

/-- Concave-quadratic transfer used in the quarter-disk optimization.

The endpoint square hypothesis is at `k`; under the small-vertical branch
conditions, the same square bound holds at any later horizontal offset `u`
while the desired linear inequality is still assumed false. -/
theorem wrongHalf_steep_vertical_contact_quadratic_square_bound
    (X Y u k : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hnarrow : X + Y / 2 < 1)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (_hX_lt : X < (3 / 5 : ℝ))
    (hendpoint : 1 ≤ X / 2 + Y)
    (hu0 : 0 ≤ u)
    (hk_le_u : k ≤ u)
    (hfalse_at_u : 0 < 1 - X / 2 - Y / 2 - u * Y)
    (hsquare :
      (1 - X / 2 - Y / 2 - k * Y) ^ 2 ≤
        X ^ 2 * ((1 / 2 : ℝ) ^ 2 - k ^ 2)) :
    (1 - X / 2 - Y / 2 - u * Y) ^ 2 ≤
      X ^ 2 * ((1 / 2 : ℝ) ^ 2 - u ^ 2) := by
  let A : ℝ := 1 - X / 2 - Y / 2
  let e : ℝ := A / Y
  have hY_pos : 0 < Y := by linarith
  have hA_pos : 0 < A := by
    have huY_nonneg : 0 ≤ u * Y := mul_nonneg hu0 hY_nonneg
    dsimp [A] at hfalse_at_u ⊢
    nlinarith
  have hA_le_halfY : A ≤ Y / 2 := by
    dsimp [A]
    linarith
  have hu_le_e : u ≤ e := by
    have hu_lt_e : u < e := by
      rw [show e = A / Y by rfl]
      rw [lt_div_iff₀ hY_pos]
      dsimp [A]
      linarith
    exact le_of_lt hu_lt_e
  have he_nonneg : 0 ≤ e := by
    dsimp [e]
    exact div_nonneg (le_of_lt hA_pos) (le_of_lt hY_pos)
  have he_le_half : e ≤ (1 / 2 : ℝ) := by
    rw [show e = A / Y by rfl]
    rw [div_le_iff₀ hY_pos]
    linarith
  have hFk :
      0 ≤
        (X ^ 2 / 4 - A ^ 2) + (2 * A * Y) * k -
          (X ^ 2 + Y ^ 2) * k ^ 2 := by
    have hsquareA :
        (A - k * Y) ^ 2 ≤ X ^ 2 * ((1 / 2 : ℝ) ^ 2 - k ^ 2) := by
      dsimp [A]
      exact hsquare
    have hidentity :
        (X ^ 2 / 4 - A ^ 2) + (2 * A * Y) * k -
            (X ^ 2 + Y ^ 2) * k ^ 2 =
          X ^ 2 * ((1 / 2 : ℝ) ^ 2 - k ^ 2) - (A - k * Y) ^ 2 := by
      ring
    rw [hidentity]
    nlinarith
  have hFe :
      0 ≤
        (X ^ 2 / 4 - A ^ 2) + (2 * A * Y) * e -
          (X ^ 2 + Y ^ 2) * e ^ 2 := by
    have hAe : A - e * Y = 0 := by
      have heY : e * Y = A := by
        dsimp [e]
        exact div_mul_cancel₀ A (ne_of_gt hY_pos)
      linarith
    have he_sq_le : e ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
      (sq_le_sq₀ he_nonneg (by norm_num)).2 he_le_half
    have hbase_nonneg : 0 ≤ X ^ 2 * ((1 / 2 : ℝ) ^ 2 - e ^ 2) :=
      mul_nonneg (sq_nonneg X) (by nlinarith)
    have hidentity :
        (X ^ 2 / 4 - A ^ 2) + (2 * A * Y) * e -
            (X ^ 2 + Y ^ 2) * e ^ 2 =
          X ^ 2 * ((1 / 2 : ℝ) ^ 2 - e ^ 2) - (A - e * Y) ^ 2 := by
      ring
    rw [hidentity]
    rw [hAe]
    simpa using hbase_nonneg
  have hFu :
      0 ≤
        (X ^ 2 / 4 - A ^ 2) + (2 * A * Y) * u -
          (X ^ 2 + Y ^ 2) * u ^ 2 :=
    concave_quadratic_nonneg_between
      (X ^ 2 + Y ^ 2) (2 * A * Y) (X ^ 2 / 4 - A ^ 2) k u e
      (by nlinarith [sq_nonneg X, sq_nonneg Y]) hk_le_u hu_le_e hFk hFe
  have hidentity :
      (X ^ 2 / 4 - A ^ 2) + (2 * A * Y) * u -
          (X ^ 2 + Y ^ 2) * u ^ 2 =
        X ^ 2 * ((1 / 2 : ℝ) ^ 2 - u ^ 2) - (A - u * Y) ^ 2 := by
    ring
  rw [show A = 1 - X / 2 - Y / 2 by rfl] at hidentity
  rw [show A = 1 - X / 2 - Y / 2 by rfl] at hFu
  nlinarith

/-- Generic quarter-disk optimization step for the steep vertical-contact
branch.

The endpoint square inequality is the polynomial check at the left endpoint
`k`; this lemma packages the remaining one-dimensional minimization over
corner offsets `(u,v)` satisfying `u^2 + v^2 >= 1/4` and `k <= u`. -/
theorem wrongHalf_steep_vertical_contact_quarter_disk_bound
    (X Y u v k : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hnarrow : X + Y / 2 < 1)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (hX_lt : X < (3 / 5 : ℝ))
    (hendpoint : 1 ≤ X / 2 + Y)
    (hu0 : 0 ≤ u)
    (hv0 : 0 ≤ v)
    (hradius : (1 / 2 : ℝ) ^ 2 ≤ u ^ 2 + v ^ 2)
    (hk_le_u : k ≤ u)
    (hsquare :
      (1 - X / 2 - Y / 2 - k * Y) ^ 2 ≤
        X ^ 2 * ((1 / 2 : ℝ) ^ 2 - k ^ 2)) :
    1 ≤ X / 2 + Y / 2 + u * Y + v * X := by
  by_contra hnot
  have hlt : X / 2 + Y / 2 + u * Y + v * X < 1 := lt_of_not_ge hnot
  have hfalse_at_u : 0 < 1 - X / 2 - Y / 2 - u * Y := by
    have hXv_nonneg : 0 ≤ v * X := mul_nonneg hv0 hX_nonneg
    nlinarith
  have hquad :
      (1 - X / 2 - Y / 2 - u * Y) ^ 2 ≤
        X ^ 2 * ((1 / 2 : ℝ) ^ 2 - u ^ 2) :=
    wrongHalf_steep_vertical_contact_quadratic_square_bound
      X Y u k hX_nonneg hY_nonneg hunit_dist hnarrow hY_gt hX_lt
      hendpoint hu0 hk_le_u hfalse_at_u hsquare
  have hrad_u : (1 / 2 : ℝ) ^ 2 - u ^ 2 ≤ v ^ 2 := by
    nlinarith
  have hXsq_nonneg : 0 ≤ X ^ 2 := sq_nonneg X
  have hquad_to_v :
      (1 - X / 2 - Y / 2 - u * Y) ^ 2 ≤ (X * v) ^ 2 := by
    have hmul :
        X ^ 2 * ((1 / 2 : ℝ) ^ 2 - u ^ 2) ≤ X ^ 2 * v ^ 2 :=
      mul_le_mul_of_nonneg_left hrad_u hXsq_nonneg
    nlinarith
  have hXv_nonneg : 0 ≤ X * v := mul_nonneg hX_nonneg hv0
  have hlinear :
      1 - X / 2 - Y / 2 - u * Y ≤ X * v :=
    (sq_le_sq₀ (le_of_lt hfalse_at_u) hXv_nonneg).1 hquad_to_v
  nlinarith

/-- The remaining scalar inequality in the steep vertical-contact wrong-half
branch, after rewriting the determinant into corner-offset coordinates.

Here `γ - 1/2` and `ζ - 1/2` are the northeast-corner offsets of the corner
support point, and `h ≤ X + γ` is the vertical contact condition rewritten
using `X = β - γ`.  This is deliberately kept as a pure ordered-real
obligation: it is the nonlinear part still to prove. -/
theorem wrongHalf_steep_vertical_contact_reparam_determinant_ge_one
    (γ ζ X Y a c h : ℝ)
    (hγ_half : (1 / 2 : ℝ) ≤ γ)
    (hζ_half : (1 / 2 : ℝ) ≤ ζ)
    (hcorner :
      (1 / 2 : ℝ) ^ 2 ≤ (γ - (1 / 2 : ℝ)) ^ 2 + (ζ - (1 / 2 : ℝ)) ^ 2)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hnarrow : X + Y / 2 < 1)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (hX_lt : X < (3 / 5 : ℝ))
    (hendpoint : 1 ≤ X / 2 + Y)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hh : h = (1 + a + c) / 2)
    (hsupport : 1 ≤ a * X + c * Y)
    (hY_lt : Y < 1)
    (hcontact_reparam : h ≤ X + γ) :
    1 ≤
      X / 2 + Y / 2 +
        (γ - (1 / 2 : ℝ)) * Y + (ζ - (1 / 2 : ℝ)) * X := by
  let u : ℝ := γ - (1 / 2 : ℝ)
  let v : ℝ := ζ - (1 / 2 : ℝ)
  let k : ℝ := (a + c) / 2 - X
  have hu0 : 0 ≤ u := by
    dsimp [u]
    linarith
  have hv0 : 0 ≤ v := by
    dsimp [v]
    linarith
  have hradius : (1 / 2 : ℝ) ^ 2 ≤ u ^ 2 + v ^ 2 := by
    dsimp [u, v]
    exact hcorner
  have hk_le_u : k ≤ u := by
    dsimp [k, u]
    rw [hh] at hcontact_reparam
    linarith
  have hsquare :
      (1 - X / 2 - Y / 2 - k * Y) ^ 2 ≤
        X ^ 2 * ((1 / 2 : ℝ) ^ 2 - k ^ 2) := by
    dsimp [k]
    exact wrongHalf_steep_vertical_contact_endpoint_square
      X Y a c hX_nonneg hY_nonneg hunit_dist hnarrow hY_gt hX_lt
      hendpoint ha0 hc0 hca hunit hsupport hY_lt
  have hbound :
      1 ≤ X / 2 + Y / 2 + u * Y + v * X :=
    wrongHalf_steep_vertical_contact_quarter_disk_bound
      X Y u v k hX_nonneg hY_nonneg hunit_dist hnarrow hY_gt hX_lt
      hendpoint hu0 hv0 hradius hk_le_u hsquare
  simpa [u, v] using hbound

/-- Determinant lower bound for the steep vertical-contact wrong-half branch,
in the original center coordinates. -/
theorem wrongHalf_steep_vertical_contact_determinant_ge_one
    (β η γ ζ X Y a c h : ℝ)
    (hXdef : X = β - γ)
    (hYdef : Y = ζ - η)
    (hγ_half : (1 / 2 : ℝ) ≤ γ)
    (hζ_half : (1 / 2 : ℝ) ≤ ζ)
    (hcorner :
      (1 / 2 : ℝ) ^ 2 ≤ (γ - (1 / 2 : ℝ)) ^ 2 + (ζ - (1 / 2 : ℝ)) ^ 2)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hnarrow : X + Y / 2 < 1)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (hX_lt : X < (3 / 5 : ℝ))
    (hendpoint : 1 ≤ X / 2 + Y)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hh : h = (1 + a + c) / 2)
    (hsupport : 1 ≤ a * X + c * Y)
    (hY_lt : Y < 1)
    (hcontact : h ≤ β) :
    1 ≤ β * Y + η * X := by
  have hcontact_reparam : h ≤ X + γ := by
    linarith
  have hcanonical :
      1 ≤
        X / 2 + Y / 2 +
          (γ - (1 / 2 : ℝ)) * Y + (ζ - (1 / 2 : ℝ)) * X :=
    wrongHalf_steep_vertical_contact_reparam_determinant_ge_one
      γ ζ X Y a c h hγ_half hζ_half hcorner hX_nonneg hY_nonneg
      hunit_dist hnarrow hY_gt hX_lt hendpoint ha0 hc0 hca hunit hh
      hsupport hY_lt hcontact_reparam
  have hrewrite :
      β * Y + η * X =
        X / 2 + Y / 2 +
          (γ - (1 / 2 : ℝ)) * Y + (ζ - (1 / 2 : ℝ)) * X := by
    have hβ : β = X + γ := by linarith
    have hη : η = ζ - Y := by linarith
    rw [hβ, hη]
    ring
  rwa [hrewrite]

/-- Scalar steep vertical-contact side-support obligation in the wrong-half
side/corner branch.

The coordinate wrapper in `LocalSteep` reduces the vertical-contact steep side
branch to this statement.  The hypotheses are exactly the coordinate package
from `rightLower_neCorner_center_facts`, the definitions of `X,Y`, the steep
unit support normal `(-a,c)`, the small-vertical condition `Y < 1`, and the
vertical fixed-square contact `h ≤ β`.

The complementary high-`x` branch is not a pure center-coordinate consequence:
it still needs the fixed-square disjointness/carrier hypotheses. -/
theorem wrongHalf_steep_vertical_contact_scalar_contradiction
    (β η γ ζ X Y a c h : ℝ)
    (hXdef : X = β - γ)
    (hYdef : Y = ζ - η)
    (_hβ : 1 ≤ β)
    (_hη_low : -(1 / 2 : ℝ) ≤ η)
    (_hη0 : η ≤ 0)
    (hγ_half : (1 / 2 : ℝ) ≤ γ)
    (hζ_half : (1 / 2 : ℝ) ≤ ζ)
    (hcorner :
      (1 / 2 : ℝ) ^ 2 ≤ (γ - (1 / 2 : ℝ)) ^ 2 + (ζ - (1 / 2 : ℝ)) ^ 2)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hDlt_beta : β * Y + η * X < 1)
    (_hDlt_corner : ζ * X + γ * Y < 1)
    (hnarrow : X + Y / 2 < 1)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (hX_lt : X < (3 / 5 : ℝ))
    (hendpoint : 1 ≤ X / 2 + Y)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hh : h = (1 + a + c) / 2)
    (hsupport : 1 ≤ a * X + c * Y)
    (hY_lt : Y < 1)
    (hcontact : h ≤ β) :
    False := by
  have hdet_ge :
      1 ≤ β * Y + η * X :=
    wrongHalf_steep_vertical_contact_determinant_ge_one
      β η γ ζ X Y a c h hXdef hYdef hγ_half hζ_half hcorner
      hX_nonneg hY_nonneg hunit_dist hnarrow hY_gt hX_lt hendpoint
      ha0 hc0 hca hunit hh hsupport hY_lt hcontact
  exact not_lt_of_ge hdet_ge hDlt_beta

end CenterAreaLemma
