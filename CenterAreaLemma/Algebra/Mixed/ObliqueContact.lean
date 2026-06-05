import CenterAreaLemma.Algebra.Adjacent

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

/-- Lower-endpoint sign used in the current convex-quadratic proof of the
oblique tilt sublemma in `proof.tex`. -/
theorem oblique_tilt_endpoint_A_nonneg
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

/-- Upper-endpoint sign used in the current convex-quadratic proof of the
oblique tilt sublemma in `proof.tex`. -/
theorem oblique_tilt_endpoint_C_nonneg
    (t : ℝ)
    (ht0 : 0 ≤ t)
    (ht12 : t ≤ (1 / 2 : ℝ)) :
    0 ≤ 1 - 4 * t + 3 * t ^ 2 + 4 * t ^ 3 - 2 * t ^ 4 := by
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
          2 * u * (1 - u) ^ 3 +
          (3 / 4 : ℝ) * u ^ 2 * (1 - u) ^ 2 +
          (1 / 8 : ℝ) * u ^ 4 := by
    have h0 : 0 ≤ (1 - u) ^ 4 := by positivity
    have h1 : 0 ≤ u * (1 - u) ^ 3 := by positivity
    have h2 : 0 ≤ u ^ 2 * (1 - u) ^ 2 := by positivity
    have h4 : 0 ≤ u ^ 4 := by positivity
    nlinarith
  have hidentity :
      1 - 4 * t + 3 * t ^ 2 + 4 * t ^ 3 - 2 * t ^ 4 =
        (1 - u) ^ 4 +
          2 * u * (1 - u) ^ 3 +
          (3 / 4 : ℝ) * u ^ 2 * (1 - u) ^ 2 +
          (1 / 8 : ℝ) * u ^ 4 := by
    dsimp [u]
    ring
  rw [hidentity]
  exact hterms

/-- Endpoint value `R(t,1/2) ≥ 0` used in the current convex-quadratic proof of
the oblique tilt sign lemma. -/
theorem oblique_tilt_R_at_half_nonneg
    (t : ℝ)
    (ht0 : 0 ≤ t)
    (ht1 : t ≤ (1 / 2 : ℝ)) :
    0 ≤
      2 * (1 / 2 : ℝ) ^ 2 * t * (1 + t ^ 2) -
        (1 / 2 : ℝ) * (3 * t ^ 3 + 3 * t ^ 2 + 3 * t - 1) -
        t ^ 4 + 3 * t ^ 3 + 3 * t ^ 2 - t := by
  have hC : 0 ≤ 1 - 4 * t + 3 * t ^ 2 + 4 * t ^ 3 - 2 * t ^ 4 :=
    oblique_tilt_endpoint_C_nonneg t ht0 ht1
  have hidentity :
      2 * (1 / 2 : ℝ) ^ 2 * t * (1 + t ^ 2) -
          (1 / 2 : ℝ) * (3 * t ^ 3 + 3 * t ^ 2 + 3 * t - 1) -
          t ^ 4 + 3 * t ^ 3 + 3 * t ^ 2 - t =
        (1 / 2 : ℝ) * (1 - 4 * t + 3 * t ^ 2 + 4 * t ^ 3 - 2 * t ^ 4) := by
    ring
  rw [hidentity]
  positivity

/-- The derivative of `R(t,η)` with respect to `η`, evaluated at `η = 1 / 2`,
is nonnegative on the tangent-parameter range used in `proof.tex`. -/
theorem oblique_tilt_R_derivative_at_half_nonneg
    (t : ℝ)
    (ht0 : 0 ≤ t)
    (hquad : t ^ 2 + 2 * t ≤ 1) :
    0 ≤ 4 * (1 / 2 : ℝ) * t * (1 + t ^ 2) -
      (3 * t ^ 3 + 3 * t ^ 2 + 3 * t - 1) := by
  have hidentity :
      4 * (1 / 2 : ℝ) * t * (1 + t ^ 2) -
          (3 * t ^ 3 + 3 * t ^ 2 + 3 * t - 1) =
        -(1 + t) * (t ^ 2 + 2 * t - 1) := by
    ring
  rw [hidentity]
  have hleft_nonneg : 0 ≤ 1 + t := by linarith
  have hright_nonpos : t ^ 2 + 2 * t - 1 ≤ 0 := by linarith
  nlinarith

/-- The polynomial controlling whether the convex quadratic's vertex can enter
the straight-side oblique interval is still negative on `0 ≤ t ≤ 3 / 8`. -/
theorem oblique_tilt_vertex_entry_poly_neg_on_lower_range
    (t : ℝ)
    (ht0 : 0 ≤ t)
    (ht38 : t ≤ (3 / 8 : ℝ)) :
    11 * t ^ 4 + 10 * t ^ 3 + 6 * t ^ 2 - 2 * t - 1 < 0 := by
  let P : ℝ := 11 * t ^ 4 + 10 * t ^ 3 + 6 * t ^ 2 - 2 * t - 1
  -- A compact algebraic identity for the same lower-range sign used in
  -- `proof.tex`: write `t = (3/8) u`, so `0 ≤ u ≤ 1`, and expand `-P` as a
  -- positive combination of the terms `u^i (1-u)^(4-i)`.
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
    have hu_nonneg : 0 ≤ u := hu0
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

/-- Vertex sign in the current convex-quadratic proof of the oblique tilt
sublemma, on the upper tangent-parameter range. -/
theorem oblique_tilt_vertex_V_nonneg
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

/-- First endpoint inequality in the mixed oblique-contact estimate of
`proof.tex`. -/
theorem mixed_oblique_contact_first_endpoint
    (a c h : ℝ)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hh : h = (1 + a + c) / 2) :
    1 ≤ h * (2 / c) / (2 * c + a) := by
  have hcpos : 0 < c := by nlinarith [hunit, ha0, hac]
  have hc_le_one : c ≤ 1 := by nlinarith [hunit, sq_nonneg a]
  have hden_pos : 0 < 2 * c + a := by nlinarith
  have hmain : 2 * c + a ≤ h * (2 / c) := by
    rw [hh]
    field_simp [ne_of_gt hcpos]
    nlinarith [hc_le_one, ha0, hcpos]
  exact (le_div_iff₀ hden_pos).2 (by simpa using hmain)

/-- Second endpoint inequality in the mixed oblique-contact estimate of
`proof.tex`. -/
theorem mixed_oblique_contact_second_endpoint
    (a c h : ℝ)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hh : h = (1 + a + c) / 2) :
    1 ≤ h * (a * (1 + a ^ 2) + 2 * c) / (2 * c + a) := by
  have hcpos : 0 < c := by nlinarith [hunit, ha0, hac]
  have hden_pos : 0 < 2 * c + a := by nlinarith
  have hac_sum : 1 ≤ a + c := by
    nlinarith [hunit, ha0, hac, sq_nonneg (a + c - 1)]
  have hge_one : 1 ≤ h := by
    rw [hh]
    linarith
  have hN_nonneg : 0 ≤ a * (1 + a ^ 2) + 2 * c := by
    nlinarith [ha0, hcpos, sq_nonneg a]
  have hNden : 2 * c + a ≤ a * (1 + a ^ 2) + 2 * c := by
    nlinarith [ha0, sq_nonneg a]
  have hN_le_hN :
      a * (1 + a ^ 2) + 2 * c ≤ h * (a * (1 + a ^ 2) + 2 * c) := by
    nlinarith
  have hmain : 2 * c + a ≤ h * (a * (1 + a ^ 2) + 2 * c) :=
    le_trans hNden hN_le_hN
  exact (le_div_iff₀ hden_pos).2 (by simpa using hmain)

/-- Rotated-coordinate identity for the mixed oblique-contact branch. -/
theorem mixed_oblique_area_identity
    (β η X Y a c : ℝ)
    (hunit : a ^ 2 + c ^ 2 = 1) :
    let α : ℝ := β * c + η * a
    let τ : ℝ := -β * a + η * c
    let q : ℝ := c * X - a * Y
    let σ : ℝ := a * X + c * Y
    η * X + β * Y = α * σ + τ * q := by
  intro α τ q σ
  dsimp [α, τ, q, σ]
  have hsum : c ^ 2 + a ^ 2 = 1 := by nlinarith [hunit]
  calc
    η * X + β * Y = (η * X + β * Y) * (c ^ 2 + a ^ 2) := by
      rw [hsum]
      ring
    _ = (β * c + η * a) * (a * X + c * Y) +
        (-β * a + η * c) * (c * X - a * Y) := by
      ring

/-- Coordinate inversion identity for the mixed oblique-contact branch. -/
theorem mixed_oblique_eta_identity
    (β η a c : ℝ)
    (hunit : a ^ 2 + c ^ 2 = 1) :
    let α : ℝ := β * c + η * a
    let τ : ℝ := -β * a + η * c
    η = α * a + τ * c := by
  intro α τ
  dsimp [α, τ]
  have hsum : c ^ 2 + a ^ 2 = 1 := by nlinarith [hunit]
  calc
    η = η * (c ^ 2 + a ^ 2) := by
      rw [hsum]
      ring
    _ = (β * c + η * a) * a + (-β * a + η * c) * c := by
      ring

/-- Coordinate inversion identity for the mixed oblique-contact branch. -/
theorem mixed_oblique_beta_identity
    (β η a c : ℝ)
    (hunit : a ^ 2 + c ^ 2 = 1) :
    let α : ℝ := β * c + η * a
    let τ : ℝ := -β * a + η * c
    β = α * c - τ * a := by
  intro α τ
  dsimp [α, τ]
  have hsum : c ^ 2 + a ^ 2 = 1 := by nlinarith [hunit]
  calc
    β = β * (c ^ 2 + a ^ 2) := by
      rw [hsum]
      ring
    _ = (β * c + η * a) * c - (-β * a + η * c) * a := by
      ring

/-- The displacement coordinates invert from `(q,σ)` back to `(X,Y)`. -/
theorem mixed_oblique_X_identity
    (X Y a c : ℝ)
    (hunit : a ^ 2 + c ^ 2 = 1) :
    let q : ℝ := c * X - a * Y
    let σ : ℝ := a * X + c * Y
    X = c * q + a * σ := by
  intro q σ
  dsimp [q, σ]
  have hsum : c ^ 2 + a ^ 2 = 1 := by nlinarith [hunit]
  calc
    X = X * (c ^ 2 + a ^ 2) := by
      rw [hsum]
      ring
    _ = c * (c * X - a * Y) + a * (a * X + c * Y) := by
      ring

/-- The displacement coordinates invert from `(q,σ)` back to `(X,Y)`. -/
theorem mixed_oblique_Y_identity
    (X Y a c : ℝ)
    (hunit : a ^ 2 + c ^ 2 = 1) :
    let q : ℝ := c * X - a * Y
    let σ : ℝ := a * X + c * Y
    Y = -a * q + c * σ := by
  intro q σ
  dsimp [q, σ]
  have hsum : c ^ 2 + a ^ 2 = 1 := by nlinarith [hunit]
  calc
    Y = Y * (c ^ 2 + a ^ 2) := by
      rw [hsum]
      ring
    _ = -a * (c * X - a * Y) + c * (a * X + c * Y) := by
      ring

theorem mixed_ordered_contact_height_support
    (a c h : ℝ)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hh : h = (1 + a + c) / 2) :
    c * (c - a / 2) ≤ h * (1 - a) := by
  have hc_nonneg : 0 ≤ c := le_trans ha0 hac
  have hc_le_one : c ≤ 1 := by
    nlinarith only [hunit, hc_nonneg, sq_nonneg a, sq_nonneg (c - 1)]
  have hid : h * (1 - a) - c * (c - a / 2) = c * (1 - c) / 2 := by
    rw [hh]
    ring_nf
    nlinarith only [hunit]
  have hnonneg : 0 ≤ c * (1 - c) / 2 := by
    exact div_nonneg (mul_nonneg hc_nonneg (by linarith)) (by norm_num)
  linarith

theorem mixed_oblique_Y_over_c_lower
    (Y a c h : ℝ)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hh : h = (1 + a + c) / 2)
    (hc_pos : 0 < c)
    (hhalf_den_pos : 0 < c - a / 2)
    (hY_lower : (1 - a) / (c - a / 2) < Y) :
    1 ≤ h * (Y / c) := by
  have hh_pos : 0 < h := by
    rw [hh]
    nlinarith [hunit, ha0, hac, sq_nonneg (a + c - 1)]
  have hineq : c * (c - a / 2) ≤ h * (1 - a) :=
    mixed_ordered_contact_height_support a c h ha0 hac hunit hh
  have hmulY : (1 - a) < Y * (c - a / 2) :=
    (div_lt_iff₀ hhalf_den_pos).1 hY_lower
  have hstrict : c * (c - a / 2) < h * Y * (c - a / 2) := by
    have hmulYh : h * (1 - a) < h * (Y * (c - a / 2)) :=
      mul_lt_mul_of_pos_left hmulY hh_pos
    have hmulYh' : h * (1 - a) < h * Y * (c - a / 2) := by
      calc
        h * (1 - a) < h * (Y * (c - a / 2)) := hmulYh
        _ = h * Y * (c - a / 2) := by ring
    exact lt_of_le_of_lt hineq hmulYh'
  have htarget : c ≤ h * Y := by
    have htarget_strict : c < h * Y :=
      lt_of_mul_lt_mul_right hstrict (le_of_lt hhalf_den_pos)
    linarith
  have htarget' : 1 * c ≤ h * Y := by simpa using htarget
  have hdiv : 1 ≤ h * Y / c := (le_div_iff₀ hc_pos).2 htarget'
  calc
    1 ≤ h * Y / c := hdiv
    _ = h * (Y / c) := by ring

theorem mixed_oblique_negative_q_bracket_identity
    (X Y a c : ℝ)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hden_ne : 2 * c + a ≠ 0) :
    let q : ℝ := c * X - a * Y
    let σ : ℝ := a * X + c * Y
    σ + ((c - 2 * a) / (2 * c + a)) * q =
      (X + 2 * Y) / (2 * c + a) := by
  intro q σ
  rw [eq_div_iff hden_ne]
  dsimp [q, σ]
  have hquot :
      ((c - 2 * a) / (2 * c + a) * (c * X - a * Y)) * (2 * c + a) =
        (c - 2 * a) * (c * X - a * Y) := by
    calc
      ((c - 2 * a) / (2 * c + a) * (c * X - a * Y)) * (2 * c + a)
          = ((c - 2 * a) * (c * X - a * Y) / (2 * c + a)) * (2 * c + a) := by
          ring
      _ = (c - 2 * a) * (c * X - a * Y) := by
          exact div_mul_cancel₀ ((c - 2 * a) * (c * X - a * Y)) hden_ne
  calc
    (a * X + c * Y + (c - 2 * a) / (2 * c + a) * (c * X - a * Y)) *
        (2 * c + a)
        = (a * X + c * Y) * (2 * c + a) +
          ((c - 2 * a) / (2 * c + a) * (c * X - a * Y)) * (2 * c + a) := by
          ring
    _ = (a * X + c * Y) * (2 * c + a) +
          (c - 2 * a) * (c * X - a * Y) := by
          rw [hquot]
    _ = (a ^ 2 + c ^ 2) * X + 2 * (a ^ 2 + c ^ 2) * Y := by
          ring
    _ = X + 2 * Y := by
          rw [hunit]
          ring

theorem mixed_oblique_negative_q_area_lower
    (α τ σ q a c : ℝ)
    (hτ_upper : τ ≤ α * (c - 2 * a) / (2 * c + a))
    (hq_neg : q < 0) :
    α * (σ + ((c - 2 * a) / (2 * c + a)) * q) ≤ α * σ + τ * q := by
  have hmul : (α * (c - 2 * a) / (2 * c + a)) * q ≤ τ * q :=
    mul_le_mul_of_nonpos_right hτ_upper (le_of_lt hq_neg)
  calc
    α * (σ + ((c - 2 * a) / (2 * c + a)) * q)
        = α * σ + (α * (c - 2 * a) / (2 * c + a)) * q := by ring
    _ ≤ α * σ + τ * q := by linarith

theorem mixed_oblique_negative_q_bracket_nonneg
    (X Y a c : ℝ)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hden_pos : 0 < 2 * c + a)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y) :
    let q : ℝ := c * X - a * Y
    let σ : ℝ := a * X + c * Y
    0 ≤ σ + ((c - 2 * a) / (2 * c + a)) * q := by
  intro q σ
  have hbracket_id :
      σ + ((c - 2 * a) / (2 * c + a)) * q =
        (X + 2 * Y) / (2 * c + a) := by
    have htmp :=
      mixed_oblique_negative_q_bracket_identity X Y a c hunit (ne_of_gt hden_pos)
    dsimp [q, σ] at htmp
    exact htmp
  rw [hbracket_id]
  have hnum_nonneg : 0 ≤ X + 2 * Y := by
    nlinarith only [hX_nonneg, hY_nonneg]
  exact div_nonneg hnum_nonneg (le_of_lt hden_pos)

theorem mixed_oblique_negative_q_left_endpoint_identity
    (a c σ : ℝ)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hc_pos : 0 < c) :
    (c - 2 * a) * (-(a / c) * σ) + (a + 2 * c) * σ =
      (2 / c) * σ := by
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  field_simp [hc_ne]
  calc
    σ * (-(a * (c - 2 * a)) + c * (a + c * 2)) = 2 * (a ^ 2 + c ^ 2) * σ := by
      ring
    _ = 2 * σ := by
      rw [hunit]
      ring

theorem mixed_oblique_q_lower_of_X_nonneg
    (q σ a c : ℝ)
    (hc_pos : 0 < c)
    (hX_id : 0 ≤ c * q + a * σ) :
    -(a / c) * σ ≤ q := by
  have hmul : (-(a / c) * σ) * c ≤ q * c := by
    have hleft : (-(a / c) * σ) * c = -a * σ := by
      field_simp [ne_of_gt hc_pos]
    rw [hleft]
    nlinarith
  exact le_of_mul_le_mul_right hmul hc_pos

theorem mixed_oblique_negative_q_endpoint_lower
    (X Y q σ a c h : ℝ)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hh : h = (1 + a + c) / 2)
    (hc_pos : 0 < c)
    (hden_pos : 0 < 2 * c + a)
    (h_ge_one : 1 ≤ h)
    (hσ_ge : 1 ≤ σ)
    (hq_neg : q < 0)
    (hq_lower : -(a / c) * σ ≤ q)
    (hN_id : X + 2 * Y = (c - 2 * a) * q + (a + 2 * c) * σ) :
    1 ≤ h * ((X + 2 * Y) / (2 * c + a)) := by
  let L : ℝ := c - 2 * a
  have hendpoint1 :
      1 ≤ h * (2 / c) / (2 * c + a) :=
    mixed_oblique_contact_first_endpoint a c h ha0 hac hunit hh
  by_cases hL_nonneg : 0 ≤ L
  · have hN_ge : (2 / c) * σ ≤ X + 2 * Y := by
      rw [hN_id]
      have hLmul := mul_le_mul_of_nonneg_left hq_lower hL_nonneg
      have hendpoint_id :
          L * (-(a / c) * σ) + (a + 2 * c) * σ =
            (2 / c) * σ := by
        dsimp [L]
        exact mixed_oblique_negative_q_left_endpoint_identity a c σ hunit hc_pos
      nlinarith
    have hscaled :
        h * (2 / c) / (2 * c + a) ≤
          h * ((X + 2 * Y) / (2 * c + a)) := by
      have hh_nonneg : 0 ≤ h := by linarith
      have hleft_le : (2 / c) ≤ (2 / c) * σ := by
        have hbase_nonneg : 0 ≤ 2 / c := by positivity
        nlinarith
      have hnum_le : 2 / c ≤ X + 2 * Y := le_trans hleft_le hN_ge
      have hdiv_le :
          (2 / c) / (2 * c + a) ≤ (X + 2 * Y) / (2 * c + a) :=
        div_le_div_of_nonneg_right hnum_le (le_of_lt hden_pos)
      calc
        h * (2 / c) / (2 * c + a) = h * ((2 / c) / (2 * c + a)) := by ring
        _ ≤ h * ((X + 2 * Y) / (2 * c + a)) :=
          mul_le_mul_of_nonneg_left hdiv_le hh_nonneg
    exact le_trans hendpoint1 hscaled
  · have hL_nonpos : L ≤ 0 := le_of_not_ge hL_nonneg
    have hN_ge : (a + 2 * c) * σ ≤ X + 2 * Y := by
      rw [hN_id]
      have hLq_nonneg : 0 ≤ L * q := mul_nonneg_of_nonpos_of_nonpos hL_nonpos (le_of_lt hq_neg)
      nlinarith
    have hscaled : h ≤ h * ((X + 2 * Y) / (2 * c + a)) := by
      have hh_nonneg : 0 ≤ h := by linarith
      have hleft_le : a + 2 * c ≤ (a + 2 * c) * σ := by
        nlinarith [hden_pos, hσ_ge]
      have hnum_le : a + 2 * c ≤ X + 2 * Y := le_trans hleft_le hN_ge
      have hdiv_le : 1 ≤ (X + 2 * Y) / (2 * c + a) := by
        have hden_eq : a + 2 * c = 2 * c + a := by ring
        exact (le_div_iff₀ hden_pos).2 (by simpa [hden_eq] using hnum_le)
      calc
        h = h * 1 := by ring
        _ ≤ h * ((X + 2 * Y) / (2 * c + a)) :=
          mul_le_mul_of_nonneg_left hdiv_le hh_nonneg
    exact le_trans h_ge_one hscaled

/-- Oblique-contact branch of the mixed side-square estimate.

With `B = (β,η)`, displacement `(X,Y) = B-C` in the mixed notation, ordered
side data `0≤a≤c`, and midpoint exclusion `1≤aX+cY`, oblique contact of the
side square with the fixed square already forces doubled area at least one. -/
theorem mixed_oblique_contact_forces_area_algebra
    (β η X Y a c h : ℝ)
    (hbeta : 1 ≤ β)
    (heta_nonneg : 0 ≤ η)
    (heta_half : η ≤ (1 / 2 : ℝ))
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hnarrow : X + Y / 2 < 1)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hh : h = (1 + a + c) / 2)
    (hoblique_contact : h ≤ β * c + η * a)
    (hmid_excluded : 1 ≤ a * X + c * Y) :
    1 ≤ η * X + β * Y := by
  let α : ℝ := β * c + η * a
  let τ : ℝ := -β * a + η * c
  let q : ℝ := c * X - a * Y
  let σ : ℝ := a * X + c * Y
  have hc_nonneg : 0 ≤ c := le_trans ha0 hac
  have hc_pos : 0 < c := by nlinarith [hunit, ha0, hac]
  have hden_pos : 0 < 2 * c + a := by nlinarith
  have hhalf_den_pos : 0 < c - a / 2 := by nlinarith
  have hα_ge_h : h ≤ α := by simpa [α] using hoblique_contact
  have hσ_ge : 1 ≤ σ := by simpa [σ] using hmid_excluded
  have hη_le_beta_half : η ≤ β / 2 := by linarith
  have harea_id :
      η * X + β * Y = α * σ + τ * q := by
    simpa [α, τ, q, σ] using
      mixed_oblique_area_identity β η X Y a c hunit
  have hη_id :
      η = α * a + τ * c := by
    simpa [α, τ] using mixed_oblique_eta_identity β η a c hunit
  have hbeta_id :
      β = α * c - τ * a := by
    simpa [α, τ] using mixed_oblique_beta_identity β η a c hunit
  have hX_id :
      X = c * q + a * σ := by
    simpa [q, σ] using mixed_oblique_X_identity X Y a c hunit
  have hY_id :
      Y = -a * q + c * σ := by
    simpa [q, σ] using mixed_oblique_Y_identity X Y a c hunit
  have h_ge_one : 1 ≤ h := by
    rw [hh]
    nlinarith [hunit, ha0, hac, sq_nonneg (a + c - 1)]
  have hh_pos : 0 < h := by linarith
  have hα_pos : 0 < α := by
    linarith
  by_cases hq_nonneg : 0 ≤ q
  · have hτ_lower : -(α * a / c) ≤ τ := by
      have hmul : -(α * a) ≤ τ * c := by
        nlinarith [hη_id, heta_nonneg]
      have hmul' : (-(α * a / c)) * c ≤ τ * c := by
        have hleft : (-(α * a / c)) * c = -(α * a) := by
          field_simp [ne_of_gt hc_pos]
        rwa [hleft]
      exact le_of_mul_le_mul_right hmul' hc_pos
    have hD_lower :
        α * (Y / c) ≤ α * σ + τ * q := by
      have hτq : -(α * a / c) * q ≤ τ * q :=
        mul_le_mul_of_nonneg_right hτ_lower hq_nonneg
      have hcoord : σ - (a / c) * q = Y / c := by
        rw [hY_id]
        field_simp [ne_of_gt hc_pos]
        nlinarith [hunit]
      calc
        α * (Y / c) = α * (σ - (a / c) * q) := by rw [hcoord]
        _ = α * σ + (-(α * a / c)) * q := by ring
        _ ≤ α * σ + τ * q := by linarith
    have hYc_lower : 1 ≤ h * (Y / c) := by
      by_cases hazero : a = 0
      · subst a
        have hc_one : c = 1 := by
          have hc_sq : c ^ 2 = 1 := by nlinarith
          rcases sq_eq_one_iff.mp hc_sq with hc | hc
          · exact hc
          · linarith
        subst c
        dsimp [σ] at hσ_ge
        rw [hh]
        norm_num at hσ_ge ⊢
        exact hσ_ge
      · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm hazero)
        have hY_lower : (1 - a) / (c - a / 2) < Y := by
          have hX_upper : X < 1 - Y / 2 := by linarith
          have hmid_lt : 1 < a * (1 - Y / 2) + c * Y := by
            exact lt_of_le_of_lt hσ_ge (by
              have hmul := mul_lt_mul_of_pos_left hX_upper ha_pos
              dsimp [σ]
              linarith)
          have hdenY : 1 - a < (c - a / 2) * Y := by
            linarith
          have hdenY' : 1 - a < Y * (c - a / 2) := by linarith
          exact (div_lt_iff₀ hhalf_den_pos).2 hdenY'
        exact mixed_oblique_Y_over_c_lower Y a c h ha0 hac hunit hh
          hc_pos hhalf_den_pos hY_lower
    have hαY_lower : h * (Y / c) ≤ α * (Y / c) := by
      have hYc_nonneg : 0 ≤ Y / c := by
        have hprod_pos : 0 < h * (Y / c) := lt_of_lt_of_le zero_lt_one hYc_lower
        have hprod_pos' : 0 < (Y / c) * h := by
          rwa [mul_comm]
        exact le_of_lt (pos_of_mul_pos_left hprod_pos' (le_of_lt hh_pos))
      exact mul_le_mul_of_nonneg_right hα_ge_h hYc_nonneg
    rw [harea_id]
    exact le_trans hYc_lower (le_trans hαY_lower hD_lower)
  · have hq_neg : q < 0 := lt_of_not_ge hq_nonneg
    have hτ_upper : τ ≤ α * (c - 2 * a) / (2 * c + a) := by
      have hmain :
          τ * (2 * c + a) ≤ α * (c - 2 * a) := by
        nlinarith only [hbeta_id, hη_id, hη_le_beta_half, hunit]
      exact (le_div_iff₀ hden_pos).2 hmain
    have hbracket_nonneg :
        0 ≤ σ + ((c - 2 * a) / (2 * c + a)) * q := by
      exact mixed_oblique_negative_q_bracket_nonneg X Y a c hunit hden_pos
        hX_nonneg hY_nonneg
    have hD_lower :
        α * (σ + ((c - 2 * a) / (2 * c + a)) * q) ≤ α * σ + τ * q := by
      exact mixed_oblique_negative_q_area_lower α τ σ q a c hτ_upper hq_neg
    have hα_lower :
        h * (σ + ((c - 2 * a) / (2 * c + a)) * q) ≤
          α * (σ + ((c - 2 * a) / (2 * c + a)) * q) :=
      mul_le_mul_of_nonneg_right hα_ge_h hbracket_nonneg
    have hN_lower :
        1 ≤ h * ((X + 2 * Y) / (2 * c + a)) := by
      let L : ℝ := c - 2 * a
      have hN_id :
          X + 2 * Y = L * q + (a + 2 * c) * σ := by
        rw [hX_id, hY_id]
        dsimp [L]
        ring
      have hq_lower : -(a / c) * σ ≤ q := by
        have hx_nonneg' : 0 ≤ c * q + a * σ := by
          rwa [← hX_id]
        exact mixed_oblique_q_lower_of_X_nonneg q σ a c hc_pos hx_nonneg'
      exact mixed_oblique_negative_q_endpoint_lower X Y q σ a c h
        ha0 hac hunit hh hc_pos hden_pos h_ge_one hσ_ge hq_neg hq_lower
        (by simpa [L] using hN_id)
    have hbracket_id :
        σ + ((c - 2 * a) / (2 * c + a)) * q =
          (X + 2 * Y) / (2 * c + a) := by
      have htmp :=
        mixed_oblique_negative_q_bracket_identity X Y a c hunit (ne_of_gt hden_pos)
      dsimp [q, σ] at htmp
      exact htmp
    have hbracket_area :
        1 ≤ h * (σ + ((c - 2 * a) / (2 * c + a)) * q) := by
      rw [hbracket_id]
      exact hN_lower
    rw [harea_id]
    exact le_trans hbracket_area (le_trans hα_lower hD_lower)

end CenterAreaLemma
