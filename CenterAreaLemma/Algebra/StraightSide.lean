import CenterAreaLemma.Algebra.Normalize

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

/-- The oblique-clearance hypothesis in the adjacent straight-side tilt bound
forces the same clearance budget as equation (4) in `proof.tex`. -/
theorem straight_side_oblique_clearance_budget
    (β η p r a c : ℝ)
    (hbeta_upper : β ≤ 1 + η / 2)
    (hpdef : p = β - (1 / 2 : ℝ))
    (hrdef : r = (1 / 2 : ℝ) - η)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hoblique : p * c - r * a ≥ (1 / 2 : ℝ)) :
    1 ≤ c * (1 + η) - a * (1 - 2 * η) := by
  have hc_nonneg : 0 ≤ c := le_trans ha0 hac
  have hupperc : β * c ≤ (1 + η / 2) * c :=
    mul_le_mul_of_nonneg_right hbeta_upper hc_nonneg
  have hoblique' :
      (1 / 2 : ℝ) + ((1 / 2 : ℝ) - η) * a ≤ (β - 1 / 2) * c := by
    nlinarith
  nlinarith

/-- Lower endpoint `L(t)` of the eta-interval in the straight-side oblique
sign proof. -/
def obliqueTiltL (t : ℝ) : ℝ :=
  2 * t * (1 + t) / (1 + 4 * t - t ^ 2)

/-- Polynomial `R(t,η)` whose nonnegativity is the straight-side oblique sign
sublemma. -/
def obliqueTiltR (t η : ℝ) : ℝ :=
  2 * η ^ 2 * t * (1 + t ^ 2) -
    η * (3 * t ^ 3 + 3 * t ^ 2 + 3 * t - 1) -
    t ^ 4 + 3 * t ^ 3 + 3 * t ^ 2 - t

/-- Half-angle form of the straight-side oblique clearance budget: equation (4)
in `proof.tex` is exactly the lower bound `L(t) ≤ η`. -/
theorem straight_side_oblique_budget_half_angle_lower
    (t η : ℝ)
    (ht0 : 0 ≤ t)
    (ht1 : t ≤ (1 / 2 : ℝ))
    (hbudget :
      1 ≤ ((1 - t ^ 2) / (1 + t ^ 2)) * (1 + η) -
        (2 * t / (1 + t ^ 2)) * (1 - 2 * η)) :
    obliqueTiltL t ≤ η := by
  dsimp [obliqueTiltL]
  have hden_pos : 0 < 1 + 4 * t - t ^ 2 := by
    nlinarith [ht0, ht1, sq_nonneg t, sq_nonneg (t - 1)]
  have hone_pos : 0 < 1 + t ^ 2 := by positivity
  have hbudget_num :
      1 * (1 + t ^ 2) ≤
        (((1 - t ^ 2) / (1 + t ^ 2)) * (1 + η) -
          (2 * t / (1 + t ^ 2)) * (1 - 2 * η)) * (1 + t ^ 2) :=
    mul_le_mul_of_nonneg_right hbudget (le_of_lt hone_pos)
  rw [div_le_iff₀ hden_pos]
  field_simp [ne_of_gt hone_pos] at hbudget_num
  nlinarith

/-- In the oblique straight-side branch, substituting the limiting oblique
clearance value of `β` turns the tilt gap into the polynomial `R(t,η)` from
`proof.tex`, divided by the positive denominator from the tangent parameter
substitution. -/
theorem straight_side_oblique_gap_half_angle_identity
    (t η : ℝ)
    (ht0 : 0 ≤ t)
    (ht_lt_one : t < 1) :
    let a : ℝ := 2 * t / (1 + t ^ 2)
    let c : ℝ := (1 - t ^ 2) / (1 + t ^ 2)
    let β₀ : ℝ := (1 / 2 : ℝ) + ((1 / 2 : ℝ) + ((1 / 2 : ℝ) - η) * a) / c
    (β₀ - c) * (1 - η) - (a - η) =
      obliqueTiltR t η / ((1 - t) * (1 + t) * (1 + t ^ 2)) := by
  intro a c β₀
  have hone_pos : 0 < 1 + t ^ 2 := by positivity
  have hnum_pos : 0 < 1 - t ^ 2 := by nlinarith [ht0, ht_lt_one]
  have hc_ne : c ≠ 0 := by
    dsimp [c]
    exact div_ne_zero (ne_of_gt hnum_pos) (ne_of_gt hone_pos)
  have hleft : 1 - t ≠ 0 := by linarith
  have hright : 1 + t ≠ 0 := by
    intro h
    nlinarith
  have hden_ne : (1 - t) * (1 + t) * (1 + t ^ 2) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero hleft hright) (ne_of_gt hone_pos)
  dsimp [a, c, β₀, obliqueTiltR]
  field_simp [hc_ne, ne_of_gt hone_pos, hleft, hright, hden_ne]
  ring_nf

/-- Nonnegative `R(t,η)` gives the desired tilt gap at the limiting oblique
clearance value of `β`. -/
theorem straight_side_oblique_gap_half_angle_nonneg_of_R
    (t η : ℝ)
    (ht0 : 0 ≤ t)
    (ht1 : t ≤ (1 / 2 : ℝ))
    (hR : 0 ≤ obliqueTiltR t η) :
    let a : ℝ := 2 * t / (1 + t ^ 2)
    let c : ℝ := (1 - t ^ 2) / (1 + t ^ 2)
    let β₀ : ℝ := (1 / 2 : ℝ) + ((1 / 2 : ℝ) + ((1 / 2 : ℝ) - η) * a) / c
    0 ≤ (β₀ - c) * (1 - η) - (a - η) := by
  intro a c β₀
  have ht_lt_one : t < 1 := by linarith
  have hid := straight_side_oblique_gap_half_angle_identity t η ht0 ht_lt_one
  have hden_pos : 0 < (1 - t) * (1 + t) * (1 + t ^ 2) := by
    have hleft : 0 < 1 - t := by linarith
    have hright : 0 < 1 + t := by nlinarith
    positivity
  dsimp [a, c, β₀] at hid ⊢
  rw [hid]
  exact div_nonneg hR (le_of_lt hden_pos)

/-- Early copy of the lower-endpoint sign used to prove `oblique_tilt_sign`
before the later documented endpoint lemmas. -/
theorem oblique_tilt_endpoint_A_nonneg_core
    (t : ℝ)
    (ht0 : 0 ≤ t)
    (ht1 : t ≤ (1 / 2 : ℝ)) :
    0 ≤ 1 - 8 * t ^ 2 + 24 * t ^ 3 - t ^ 4 := by
  let u : ℝ := 2 * t
  have hu0 : 0 ≤ u := by
    dsimp [u]
    linarith
  have hu1 : u ≤ 1 := by
    dsimp [u]
    linarith
  have h1u : 0 ≤ 1 - u := by linarith
  have hterms :
      0 ≤
        (1 - u) ^ 4 +
          4 * u * (1 - u) ^ 3 +
          4 * u ^ 2 * (1 - u) ^ 2 +
          3 * u ^ 3 * (1 - u) +
          (31 / 16 : ℝ) * u ^ 4 := by
    have h0 : 0 ≤ (1 - u) ^ 4 := by positivity
    have h1 : 0 ≤ u * (1 - u) ^ 3 := by positivity
    have h2 : 0 ≤ u ^ 2 * (1 - u) ^ 2 := by positivity
    have h3 : 0 ≤ u ^ 3 * (1 - u) := by positivity
    have h4 : 0 ≤ u ^ 4 := by positivity
    nlinarith
  have hidentity :
      1 - 8 * t ^ 2 + 24 * t ^ 3 - t ^ 4 =
        (1 - u) ^ 4 +
          4 * u * (1 - u) ^ 3 +
          4 * u ^ 2 * (1 - u) ^ 2 +
          3 * u ^ 3 * (1 - u) +
          (31 / 16 : ℝ) * u ^ 4 := by
    dsimp [u]
    ring
  rw [hidentity]
  exact hterms

/-- Early copy of the lower-range vertex-entry sign for `oblique_tilt_sign`. -/
theorem oblique_tilt_vertex_entry_poly_neg_on_lower_range_core
    (t : ℝ)
    (ht0 : 0 ≤ t)
    (ht38 : t ≤ (3 / 8 : ℝ)) :
    11 * t ^ 4 + 10 * t ^ 3 + 6 * t ^ 2 - 2 * t - 1 < 0 := by
  let u : ℝ := (8 / 3) * t
  have hu0 : 0 ≤ u := by
    dsimp [u]
    positivity
  have hu1 : u ≤ 1 := by
    dsimp [u]
    nlinarith
  have hidentity :
      -(11 * t ^ 4 + 10 * t ^ 3 + 6 * t ^ 2 - 2 * t - 1) =
        (1 - u) ^ 4 +
          (19 / 4 : ℝ) * u * (1 - u) ^ 3 +
          (237 / 32 : ℝ) * u ^ 2 * (1 - u) ^ 2 +
          (1033 / 256 : ℝ) * u ^ 3 * (1 - u) +
          (661 / 4096 : ℝ) * u ^ 4 := by
    dsimp [u]
    ring_nf
  have hpos : 0 <
        (1 - u) ^ 4 +
          (19 / 4 : ℝ) * u * (1 - u) ^ 3 +
          (237 / 32 : ℝ) * u ^ 2 * (1 - u) ^ 2 +
          (1033 / 256 : ℝ) * u ^ 3 * (1 - u) +
          (661 / 4096 : ℝ) * u ^ 4 := by
    have hone_minus_nonneg : 0 ≤ 1 - u := by linarith
    have hlast_pos : 0 < (1 - u) ^ 4 + (661 / 4096 : ℝ) * u ^ 4 := by
      by_cases hu_zero : u = 0
      · rw [hu_zero]
        norm_num
      · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu_zero)
        positivity
    have hterm1 : 0 ≤ (19 / 4 : ℝ) * u * (1 - u) ^ 3 := by positivity
    have hterm2 : 0 ≤ (237 / 32 : ℝ) * u ^ 2 * (1 - u) ^ 2 := by positivity
    have hterm3 : 0 ≤ (1033 / 256 : ℝ) * u ^ 3 * (1 - u) := by positivity
    nlinarith
  rw [← hidentity] at hpos
  linarith

/-- Early copy of the upper-range vertex sign for `oblique_tilt_sign`. -/
theorem oblique_tilt_vertex_V_nonneg_core
    (t : ℝ)
    (ht38 : (3 / 8 : ℝ) ≤ t)
    (ht12 : t ≤ (1 / 2 : ℝ)) :
    0 ≤ -8 * t ^ 5 - t ^ 4 + 4 * t ^ 3 - 2 * t ^ 2 + 4 * t - 1 := by
  let y : ℝ := (1 / 2 : ℝ) - t
  have hy0 : 0 ≤ y := by
    dsimp [y]
    linarith
  have hy1 : y ≤ (1 / 8 : ℝ) := by
    dsimp [y]
    linarith
  have hidentity :
      -8 * t ^ 5 - t ^ 4 + 4 * t ^ 3 - 2 * t ^ 2 + 4 * t - 1 =
        (11 / 16 : ℝ) - 2 * y - (15 / 2 : ℝ) * y ^ 2 +
          18 * y ^ 3 - 21 * y ^ 4 + 8 * y ^ 5 := by
    dsimp [y]
    ring
  rw [hidentity]
  have hy2 : y ^ 2 ≤ (1 / 64 : ℝ) := by nlinarith
  have hy4 : y ^ 4 ≤ (1 / 4096 : ℝ) := by nlinarith [sq_nonneg (y ^ 2)]
  have hpos_terms : 0 ≤ 18 * y ^ 3 + 8 * y ^ 5 := by
    positivity
  nlinarith

set_option linter.unnecessarySeqFocus false in
/-- Lower endpoint value `R(t,L(t)) ≥ 0` in the oblique tilt sign proof. -/
theorem oblique_tilt_R_at_L_nonneg
    (t : ℝ)
    (ht0 : 0 ≤ t)
    (ht1 : t ≤ (1 / 2 : ℝ)) :
    0 ≤ obliqueTiltR t (obliqueTiltL t) := by
  have hden_pos : 0 < 1 + 4 * t - t ^ 2 := by
    nlinarith [ht0, ht1, sq_nonneg t, sq_nonneg (t - 1)]
  have hpoly : 0 ≤ 1 - 8 * t ^ 2 + 24 * t ^ 3 - t ^ 4 :=
    oblique_tilt_endpoint_A_nonneg_core t ht0 ht1
  have hden_ne : 1 + 4 * t - t ^ 2 ≠ 0 := ne_of_gt hden_pos
  have hden_sq_ne : (1 + 4 * t - t ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hden_ne
  have hden_ne' : 1 + t * 4 - t ^ 2 ≠ 0 := by
    convert hden_ne using 1 <;> ring
  have hden_sq_ne' : (1 + t * 4 - t ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hden_ne'
  have hden_exp_ne : 1 + t * 8 + t ^ 2 * 14 - t ^ 3 * 8 + t ^ 4 ≠ 0 := by
    have hid : 1 + t * 8 + t ^ 2 * 14 - t ^ 3 * 8 + t ^ 4 =
        (1 + 4 * t - t ^ 2) ^ 2 := by ring
    rw [hid]
    exact hden_sq_ne
  have hid :
      obliqueTiltR t (obliqueTiltL t) =
        t * (1 - t) ^ 2 * (1 + t) * (1 - 8 * t ^ 2 + 24 * t ^ 3 - t ^ 4) /
          (1 + 4 * t - t ^ 2) ^ 2 := by
    dsimp [obliqueTiltR, obliqueTiltL]
    field_simp [hden_ne, hden_sq_ne, hden_exp_ne]
    field_simp [hden_ne', hden_sq_ne']
    ring_nf
  rw [hid]
  positivity

/-- One-variable oblique tilt sign sublemma from `proof.tex`.

This is the remaining convex-quadratic check for `obliqueTiltR`: on the
interval `obliqueTiltL t ≤ η ≤ 1 / 2`, with `0 ≤ t ≤ 1 / 2`, the polynomial is
nonnegative. -/
theorem oblique_tilt_sign
    (t η : ℝ)
    (ht0 : 0 ≤ t)
    (ht1 : t ≤ (1 / 2 : ℝ))
    (hL : obliqueTiltL t ≤ η)
    (_heta_half : η ≤ (1 / 2 : ℝ)) :
    0 ≤ obliqueTiltR t η := by
  let L : ℝ := obliqueTiltL t
  let B : ℝ := 3 * t ^ 3 + 3 * t ^ 2 + 3 * t - 1
  let DL : ℝ := 4 * L * t * (1 + t ^ 2) - B
  have hRL : 0 ≤ obliqueTiltR t L := by
    dsimp [L]
    exact oblique_tilt_R_at_L_nonneg t ht0 ht1
  by_cases hDL_nonneg : 0 ≤ DL
  · have hdiff :
        obliqueTiltR t η - obliqueTiltR t L =
          (η - L) * (DL + 2 * t * (1 + t ^ 2) * (η - L)) := by
      dsimp [DL, B, L, obliqueTiltR]
      ring
    have hdiff_nonneg : 0 ≤ obliqueTiltR t η - obliqueTiltR t L := by
      rw [hdiff]
      have hL' : L ≤ η := by
        dsimp [L]
        exact hL
      have hηL : 0 ≤ η - L := by linarith
      have hcoef : 0 ≤ 2 * t * (1 + t ^ 2) := by positivity
      have hbracket : 0 ≤ DL + 2 * t * (1 + t ^ 2) * (η - L) := by positivity
      positivity
    nlinarith
  · have hDL_neg : DL < 0 := lt_of_not_ge hDL_nonneg
    have ht38 : (3 / 8 : ℝ) ≤ t := by
      by_contra hnot
      have ht_le_38 : t ≤ (3 / 8 : ℝ) := le_of_not_ge hnot
      have hPneg := oblique_tilt_vertex_entry_poly_neg_on_lower_range_core t ht0 ht_le_38
      have hden_pos : 0 < 1 + 4 * t - t ^ 2 := by
        nlinarith [ht0, ht1, sq_nonneg t, sq_nonneg (t - 1)]
      have hden_neg : t ^ 2 - 4 * t - 1 < 0 := by nlinarith
      have hDL_id :
          DL =
            -((t - 1) * (11 * t ^ 4 + 10 * t ^ 3 + 6 * t ^ 2 - 2 * t - 1)) /
              (t ^ 2 - 4 * t - 1) := by
        dsimp [DL, L, B, obliqueTiltL]
        have hden_ne : 1 + 4 * t - t ^ 2 ≠ 0 := ne_of_gt hden_pos
        have hden2_ne : t ^ 2 - 4 * t - 1 ≠ 0 := ne_of_lt hden_neg
        have hden2_ne' : -1 - t * 4 + t ^ 2 ≠ 0 := by
          intro h
          exact hden2_ne (by nlinarith)
        rw [eq_div_iff hden2_ne]
        field_simp [hden_ne, hden2_ne, hden2_ne']
        ring
      have hDL_nonneg_from_P : 0 ≤ DL := by
        rw [hDL_id]
        have hnum_nonpos :
            -((t - 1) * (11 * t ^ 4 + 10 * t ^ 3 + 6 * t ^ 2 - 2 * t - 1)) ≤ 0 := by
          have htminus_nonpos : t - 1 ≤ 0 := by linarith
          have hP_nonpos : 11 * t ^ 4 + 10 * t ^ 3 + 6 * t ^ 2 - 2 * t - 1 ≤ 0 :=
            le_of_lt hPneg
          have hprod_nonneg :
              0 ≤ (t - 1) * (11 * t ^ 4 + 10 * t ^ 3 + 6 * t ^ 2 - 2 * t - 1) :=
            mul_nonneg_of_nonpos_of_nonpos htminus_nonpos hP_nonpos
          nlinarith
        exact div_nonneg_iff.mpr (Or.inr ⟨hnum_nonpos, le_of_lt hden_neg⟩)
      nlinarith
    have ht_pos : 0 < t := by linarith
    have hV : 0 ≤ -8 * t ^ 5 - t ^ 4 + 4 * t ^ 3 - 2 * t ^ 2 + 4 * t - 1 :=
      oblique_tilt_vertex_V_nonneg_core t ht38 ht1
    let V : ℝ := -8 * t ^ 5 - t ^ 4 + 4 * t ^ 3 - 2 * t ^ 2 + 4 * t - 1
    have hvertex_id :
        obliqueTiltR t η =
          2 * t * (1 + t ^ 2) *
              (η - B / (4 * t * (1 + t ^ 2))) ^ 2 +
            (1 - t) ^ 2 * V / (8 * t * (1 + t ^ 2)) := by
      dsimp [B, V, obliqueTiltR]
      have hden_pos : 0 < 4 * t * (1 + t ^ 2) := by positivity
      have hden2_pos : 0 < 8 * t * (1 + t ^ 2) := by positivity
      field_simp [ne_of_gt ht_pos, ne_of_gt hden_pos, ne_of_gt hden2_pos]
      ring
    rw [hvertex_id]
    have hden_nonneg : 0 ≤ 8 * t * (1 + t ^ 2) := by positivity
    positivity

/-- The oblique-clearance branch of the straight-side tilt bound in
`proof.tex`.

This is the remaining calculation in the adjacent straight-side branch.  The
vertical-clearance branch is elementary and is proved in
`straight_side_tilt_bound_algebra`; this theorem isolates the genuinely
oblique calculation.  The current `proof.tex` proof treats `obliqueTiltR t η`
as a convex quadratic in `η` and checks the two endpoints, plus the vertex in
the only range where the vertex can lie in the interval.  The endpoint and
vertex signs are formalized below; the remaining obligation is the assembly of
those one-variable facts into the full convexity argument. -/
theorem straight_side_oblique_tilt_bound_algebra
    (β η p r a c : ℝ)
    (heta0 : 0 ≤ η)
    (heta_half : η ≤ (1 / 2 : ℝ))
    (_hbeta1 : 1 ≤ β)
    (hbeta_upper : β ≤ 1 + η / 2)
    (hpdef : p = β - (1 / 2 : ℝ))
    (hrdef : r = (1 / 2 : ℝ) - η)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hoblique : p * c - r * a ≥ (1 / 2 : ℝ)) :
    a - η ≤ (β - c) * (1 - η) := by
  have hbudget : 1 ≤ c * (1 + η) - a * (1 - 2 * η) :=
    straight_side_oblique_clearance_budget β η p r a c
      hbeta_upper hpdef hrdef ha0 hac hoblique
  have hc_nonneg : 0 ≤ c := le_trans ha0 hac
  have hc_pos : 0 < c := by nlinarith [hunit, ha0, hac]
  have hc_le_one : c ≤ 1 := by nlinarith [hunit, hc_nonneg, sq_nonneg (c - 1)]
  have ha_le_one : a ≤ 1 := by nlinarith [hunit, ha0, sq_nonneg (a - 1)]
  let t : ℝ := a / (1 + c)
  have hden_pos : 0 < 1 + c := by nlinarith
  have ht0 : 0 ≤ t := by
    dsimp [t]
    positivity
  have ht1 : t ≤ (1 / 2 : ℝ) := by
    dsimp [t]
    rw [div_le_iff₀ hden_pos]
    nlinarith
  have ha_rep : a = 2 * t / (1 + t ^ 2) := by
    dsimp [t]
    field_simp [ne_of_gt hden_pos]
    nlinarith [hunit]
  have hc_rep : c = (1 - t ^ 2) / (1 + t ^ 2) := by
    dsimp [t]
    field_simp [ne_of_gt hden_pos]
    nlinarith [hunit]
  have hbudget_t :
      1 ≤ ((1 - t ^ 2) / (1 + t ^ 2)) * (1 + η) -
        (2 * t / (1 + t ^ 2)) * (1 - 2 * η) := by
    rw [← hc_rep, ← ha_rep]
    exact hbudget
  have hL : obliqueTiltL t ≤ η :=
    straight_side_oblique_budget_half_angle_lower t η ht0 ht1 hbudget_t
  have hR : 0 ≤ obliqueTiltR t η :=
    oblique_tilt_sign t η ht0 ht1 hL heta_half
  have hgap0_raw := straight_side_oblique_gap_half_angle_nonneg_of_R t η ht0 ht1 hR
  have hgap0 :
      0 ≤
        (((1 / 2 : ℝ) + ((1 / 2 : ℝ) + ((1 / 2 : ℝ) - η) * a) / c - c) *
            (1 - η) - (a - η)) := by
    dsimp at hgap0_raw
    rw [← ha_rep, ← hc_rep] at hgap0_raw
    simpa using hgap0_raw
  let β₀ : ℝ := (1 / 2 : ℝ) + ((1 / 2 : ℝ) + ((1 / 2 : ℝ) - η) * a) / c
  have hβ0_le : β₀ ≤ β := by
    have hclear :
        (1 / 2 : ℝ) + ((1 / 2 : ℝ) - η) * a ≤ (β - 1 / 2) * c := by
      nlinarith [hpdef, hrdef, hoblique]
    have hdivle :
        ((1 / 2 : ℝ) + ((1 / 2 : ℝ) - η) * a) / c ≤ β - 1 / 2 := by
      rw [div_le_iff₀ hc_pos]
      exact hclear
    dsimp [β₀]
    nlinarith
  have hmono :
      (β₀ - c) * (1 - η) ≤ (β - c) * (1 - η) := by
    have hone_nonneg : 0 ≤ 1 - η := by linarith
    exact mul_le_mul_of_nonneg_right (by linarith) hone_nonneg
  dsimp [β₀] at hmono
  nlinarith

/-- The straight-side tilt bound isolated from the adjacent straight-side
midpoint trap in `proof.tex`. -/
theorem straight_side_tilt_bound_algebra
    (β η p r a c : ℝ)
    (heta0 : 0 ≤ η)
    (heta_half : η ≤ (1 / 2 : ℝ))
    (hbeta1 : 1 ≤ β)
    (hbeta_upper : β ≤ 1 + η / 2)
    (hpdef : p = β - (1 / 2 : ℝ))
    (hrdef : r = (1 / 2 : ℝ) - η)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hclear : p ≥ (a + c) / 2 ∨ p * c - r * a ≥ (1 / 2 : ℝ)) :
    a - η ≤ (β - c) * (1 - η) := by
  rcases hclear with hvertical | hoblique
  · have hbeta_lower : (1 + a + c) / 2 ≤ β := by
      nlinarith [hpdef, hvertical]
    have hk : 0 ≤ η - (a + c - 1) := by
      nlinarith [hbeta_lower, hbeta_upper]
    have hca : 0 ≤ c - a := by linarith
    have hprod : 0 ≤ (c - a) * η := mul_nonneg hca heta0
    have hgap_at_lower :
        0 ≤ (((1 + a + c) / 2 - c) * (1 - η) - (a - η)) := by
      have hidentity :
          (((1 + a + c) / 2 - c) * (1 - η) - (a - η)) =
            (η - (a + c - 1) + (c - a) * η) / 2 := by
        ring
      rw [hidentity]
      nlinarith
    have hmono :
        ((1 + a + c) / 2 - c) * (1 - η) ≤ (β - c) * (1 - η) := by
      have hone_minus_nonneg : 0 ≤ 1 - η := by linarith
      exact mul_le_mul_of_nonneg_right (by linarith) hone_minus_nonneg
    nlinarith
  · exact straight_side_oblique_tilt_bound_algebra β η p r a c
      heta0 heta_half hbeta1 hbeta_upper hpdef hrdef ha0 hac hunit hoblique

/-- Algebraic core of the adjacent straight-side midpoint argument in
`proof.tex`.

In the notation `B = O + (p,-r)`, `C = O + (-s,q)`, put
`X = p + s` and `Y = q + r`.  If the orientation of `S_B` has side normal
`(c,a)` and clears the fixed square either by the vertical coordinate axis or
by that side normal, then strict doubled area `< 1` forces the midpoint of
`BC` to lie strictly inside `S_B`; in these coordinates this is
`a * X + c * Y < 1`.

The TeX proof proves this by reducing the possible minimum of the doubled area
to the straight-side tilt bound: under `D < 1`, a square orientation that
clears the fixed square is not tilted enough to exclude the midpoint through
the side facing the other moving square.
-/
theorem adjacent_straight_side_midpoint_inside_B_algebra
    (p q r s a c : ℝ)
    (hp : (1 / 2 : ℝ) ≤ p)
    (hq : (1 / 2 : ℝ) ≤ q)
    (hr0 : 0 ≤ r)
    (hr1 : r ≤ (1 / 2 : ℝ))
    (hs0 : 0 ≤ s)
    (hs1 : s ≤ (1 / 2 : ℝ))
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hclear : p ≥ (a + c) / 2 ∨ p * c - r * a ≥ (1 / 2 : ℝ))
    (hDlt :
      (1 / 2 : ℝ) * (p + q + r + s) + p * q - r * s < 1) :
    a * (p + s) + c * (q + r) < 1 := by
  let β : ℝ := (1 / 2 : ℝ) + p
  let η : ℝ := (1 / 2 : ℝ) - r
  let X : ℝ := p + s
  let Y : ℝ := q + r
  have heta0 : 0 ≤ η := by
    dsimp [η]
    linarith
  have heta_half : η ≤ (1 / 2 : ℝ) := by
    dsimp [η]
    linarith
  have hbeta1 : 1 ≤ β := by
    dsimp [β]
    linarith
  have hc0 : 0 ≤ c := le_trans ha0 hac
  have hc_le_one : c ≤ 1 := by
    nlinarith [hunit, hc0, sq_nonneg (c - 1)]
  have hbeta_c_nonneg : 0 ≤ β - c := by
    linarith
  have hX_pos : 0 < X := by
    dsimp [X]
    linarith
  have hY_nonneg : 0 ≤ Y := by
    dsimp [Y]
    linarith
  have hY_lower : 1 - η ≤ Y := by
    dsimp [η, Y]
    linarith
  have hD_expr :
      (1 / 2 : ℝ) * (p + q + r + s) + p * q - r * s = η * X + β * Y := by
    dsimp [β, η, X, Y]
    ring
  have hD_lower : β - η / 2 ≤ (1 / 2 : ℝ) * (p + q + r + s) + p * q - r * s := by
    rw [hD_expr]
    have hlower : η * (β - (1 / 2 : ℝ)) + β * (1 - η) ≤ η * X + β * Y := by
      dsimp [β, η, X, Y]
      nlinarith
    have hidentity : η * (β - (1 / 2 : ℝ)) + β * (1 - η) = β - η / 2 := by
      ring
    linarith
  have hbeta_upper : β ≤ 1 + η / 2 := by
    linarith
  have hpdef : p = β - (1 / 2 : ℝ) := by
    dsimp [β]
    ring
  have hrdef : r = (1 / 2 : ℝ) - η := by
    dsimp [η]
    ring
  have htilt :
      a - η ≤ (β - c) * (1 - η) :=
    straight_side_tilt_bound_algebra β η p r a c
      heta0 heta_half hbeta1 hbeta_upper hpdef hrdef ha0 hac hunit hclear
  have hX_lt_one : X < 1 := by
    have hD_expr2 :
        (1 / 2 : ℝ) * (p + q + r + s) + p * q - r * s =
          ((1 / 2 : ℝ) + q) * X + ((1 / 2 : ℝ) - s) * Y := by
      dsimp [X, Y]
      ring
    have hD_ge_X :
        X ≤ ((1 / 2 : ℝ) + q) * X + ((1 / 2 : ℝ) - s) * Y := by
      dsimp [X, Y]
      nlinarith
    rw [← hD_expr2] at hD_ge_X
    linarith
  by_contra hnot
  have hmid_ge : 1 ≤ a * X + c * Y := by
    dsimp [X, Y] at hnot ⊢
    exact le_of_not_gt hnot
  have hdiff :
      (η - a) * X + (β - c) * Y < 0 := by
    rw [hD_expr] at hDlt
    nlinarith
  have hprod_gt : (a - η) * X > (β - c) * Y := by
    nlinarith
  have ha_eta_pos : 0 < a - η := by
    have hrhs_nonneg : 0 ≤ (β - c) * Y := mul_nonneg hbeta_c_nonneg hY_nonneg
    nlinarith
  have hleft_lt : (a - η) * X < a - η := by
    have hone_minus_X_pos : 0 < 1 - X := by linarith
    have hprod_pos : 0 < (a - η) * (1 - X) :=
      mul_pos ha_eta_pos hone_minus_X_pos
    nlinarith [hprod_pos]
  have htilt_strict : a - η > (β - c) * (1 - η) := by
    have hmiddle : (β - c) * (1 - η) ≤ (β - c) * Y := by
      exact mul_le_mul_of_nonneg_left hY_lower hbeta_c_nonneg
    have hy_lt : (β - c) * Y < a - η := lt_trans hprod_gt hleft_lt
    exact lt_of_le_of_lt hmiddle hy_lt
  exact (not_lt_of_ge htilt) htilt_strict


end CenterAreaLemma
