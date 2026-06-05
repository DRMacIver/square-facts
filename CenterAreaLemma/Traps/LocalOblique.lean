import CenterAreaLemma.Traps.LocalBasics
import CenterAreaLemma.Algebra.WrongHalfOblique
import CenterAreaLemma.Algebra.WrongHalfVerticalSupport

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

/-- Full-separation bridge for the wrong-half side midpoint branch.

If the corner-square axes are not separating and the side-square axis
orthogonal to `w = (-a,c)` has `|q| < 1`, then disjointness forces separation
through the `w`-side of `S_B`.  This is the geometric source of (WH4). -/
theorem wrongHalf_full_separation_from_no_other_axes
    (S_B S_C : UnitSquare)
    (hBC : Disjoint (interior S_B.carrier) (interior S_C.carrier))
    (a c r s : ℝ)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hunit_ac : a ^ 2 + c ^ 2 = 1)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hcarrierB :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point c a)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-a) c)| ≤ (1 / 2 : ℝ)})
    (hcarrierC :
      S_C.carrier =
        {P : Point |
          |inner ℝ (P - S_C.center) (point r s)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_C.center) (point (-s) r)| ≤ (1 / 2 : ℝ)})
    (hC_axis₁ :
      |inner ℝ (S_C.center - S_B.center) (point r s)| <
        (|inner ℝ (point r s) (point c a)| +
          |inner ℝ (point r s) (point (-a) c)|) / 2 + (1 / 2 : ℝ))
    (hC_axis₂ :
      |inner ℝ (S_C.center - S_B.center) (point (-s) r)| <
        (|inner ℝ (point (-s) r) (point c a)| +
          |inner ℝ (point (-s) r) (point (-a) c)|) / 2 + (1 / 2 : ℝ))
    (hq_abs :
      |inner ℝ (S_C.center - S_B.center) (point c a)| < 1) :
    (1 / 2 : ℝ) + (|c * s - a * r| + (a * s + c * r)) / 2 ≤
      |inner ℝ (S_C.center - S_B.center) (point (-a) c)| := by
  let u : Point := point c a
  let w : Point := point (-a) c
  let v : Point := point r s
  let z : Point := point (-s) r
  have hu_norm : ‖u‖ = (1 : ℝ) := by
    have hs : ‖u‖ ^ 2 = (1 : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [u, point, Fin.sum_univ_two]
      nlinarith
    have hs' : ‖u‖ ^ 2 = (1 : ℝ) ^ 2 := by simpa using hs
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hs'
  have hw_norm : ‖w‖ = (1 : ℝ) := by
    have hs : ‖w‖ ^ 2 = (1 : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [w, point, Fin.sum_univ_two]
      nlinarith
    have hs' : ‖w‖ ^ 2 = (1 : ℝ) ^ 2 := by simpa using hs
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hs'
  have huw : inner ℝ u w = 0 := by
    simp [u, w, real_inner_eq_re_inner, PiLp.inner_apply, point, Fin.sum_univ_two]
    ring
  have hv_norm : ‖v‖ = (1 : ℝ) := by
    have hs : ‖v‖ ^ 2 = (1 : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [v, point, Fin.sum_univ_two]
      nlinarith
    have hs' : ‖v‖ ^ 2 = (1 : ℝ) ^ 2 := by simpa using hs
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hs'
  have hz_norm : ‖z‖ = (1 : ℝ) := by
    have hs : ‖z‖ ^ 2 = (1 : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [z, point, Fin.sum_univ_two]
      nlinarith
    have hs' : ‖z‖ ^ 2 = (1 : ℝ) ^ 2 := by simpa using hs
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hs'
  have hvz : inner ℝ v z = 0 := by
    simp [v, z, real_inner_eq_re_inner, PiLp.inner_apply, point, Fin.sum_univ_two]
    ring
  have hsep :=
    unit_square_disjoint_separating_axis S_B S_C u w v z
      hu_norm hw_norm huw
      (by simpa [u, w] using hcarrierB)
      hv_norm hz_norm hvz
      (by simpa [v, z] using hcarrierC)
      hBC
  have hu_width_ge_one :
      (1 : ℝ) ≤
        (1 / 2 : ℝ) + (|inner ℝ v u| + |inner ℝ z u|) / 2 := by
    let A : ℝ := inner ℝ v u
    let B : ℝ := inner ℝ z u
    have hsquares : A ^ 2 + B ^ 2 = 1 := by
      dsimp [A, B, u, v, z]
      simp [real_inner_eq_re_inner, PiLp.inner_apply, point, Fin.sum_univ_two]
      nlinarith [hunit_ac, hunit_rs]
    have habs_sq : (|A| + |B|) ^ 2 ≥ 1 := by
      nlinarith [hsquares, abs_nonneg A, abs_nonneg B,
        sq_abs A, sq_abs B, mul_nonneg (abs_nonneg A) (abs_nonneg B)]
    have habs_nonneg : 0 ≤ |A| + |B| := by positivity
    have habs_sq' : (1 : ℝ) ^ 2 ≤ (|A| + |B|) ^ 2 := by
      nlinarith [habs_sq]
    have habs_ge_one : (1 : ℝ) ≤ |A| + |B| :=
      (sq_le_sq₀ (by norm_num) habs_nonneg).1 habs_sq'
    change (1 : ℝ) ≤ (1 / 2 : ℝ) + (|A| + |B|) / 2
    calc
      (1 : ℝ) = (1 / 2 : ℝ) + 1 / 2 := by norm_num
      _ ≤ (1 / 2 : ℝ) + (|A| + |B|) / 2 := by linarith
  rcases hsep with hC₁ | hrest
  · have hC₁' :
        |inner ℝ (S_C.center - S_B.center) (point r s)| <
          (|inner ℝ (point r s) (point c a)| +
            |inner ℝ (point r s) (point (-a) c)|) / 2 + (1 / 2 : ℝ) := hC_axis₁
    have hC₁_sep :
        (|inner ℝ (point r s) (point c a)| +
            |inner ℝ (point r s) (point (-a) c)|) / 2 + (1 / 2 : ℝ) ≤
          |inner ℝ (S_C.center - S_B.center) (point r s)| := by
      simpa [u, w, v] using hC₁
    linarith
  · rcases hrest with hC₂ | hrest
    · have hC₂_sep :
          (|inner ℝ (point (-s) r) (point c a)| +
              |inner ℝ (point (-s) r) (point (-a) c)|) / 2 + (1 / 2 : ℝ) ≤
            |inner ℝ (S_C.center - S_B.center) (point (-s) r)| := by
        simpa [u, w, z] using hC₂
      linarith
    · rcases hrest with hU | hW
      · have hU_sep :
            (1 / 2 : ℝ) +
                (|inner ℝ v u| + |inner ℝ z u|) / 2 ≤
              |inner ℝ (S_C.center - S_B.center) u| := hU
        have hq_abs' :
            |inner ℝ (S_C.center - S_B.center) u| < 1 := by
          simpa [u] using hq_abs
        linarith
      · have hascr_nonneg : 0 ≤ a * s + c * r := by
          exact add_nonneg (mul_nonneg ha0 hs0) (mul_nonneg hc0 hr0)
        have hvw : inner ℝ v w = c * s - a * r := by
          dsimp [v, w]
          rw [inner_point_point]
          ring
        have hzw : inner ℝ z w = a * s + c * r := by
          dsimp [z, w]
          rw [inner_point_point]
          ring
        have hW' :
            (1 / 2 : ℝ) + (|c * s - a * r| + (a * s + c * r)) / 2 ≤
              |inner ℝ (S_C.center - S_B.center) w| := by
          have hbase :
              (1 / 2 : ℝ) + (|inner ℝ v w| + |inner ℝ z w|) / 2 ≤
                |inner ℝ (S_C.center - S_B.center) w| := hW
          rw [hvw, hzw, abs_of_nonneg hascr_nonneg] at hbase
          simpa [add_assoc] using hbase
        change (1 / 2 : ℝ) + (|c * s - a * r| + (a * s + c * r)) / 2 ≤
          |inner ℝ (S_C.center - S_B.center) w|
        exact hW'

/-- Half-angle parametrization for an ordered first-quadrant unit direction.

The algebra certificates use the enlarged interval `0 ≤ p ≤ 1/2`; this lemma
packages the reduction from the geometric hypotheses `0 ≤ a ≤ c` and
`a^2+c^2=1`. -/
theorem ordered_unit_half_angle_param
    (a c : ℝ)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ (1 / 2 : ℝ) ∧
      a = 2 * p / (1 + p ^ 2) ∧
      c = (1 - p ^ 2) / (1 + p ^ 2) := by
  have hc0 : 0 ≤ c := le_trans ha0 hac
  rcases quadrant_unit_param c a hc0 ha0 (by simpa [add_comm] using hunit) with
    ⟨p, hp0, _hp1, ha, hc⟩
  have hp_half : p ≤ (1 / 2 : ℝ) := by
    have hden_pos : 0 < 1 + p ^ 2 := by positivity
    have hineq : 2 * p / (1 + p ^ 2) ≤ (1 - p ^ 2) / (1 + p ^ 2) := by
      simpa [ha, hc] using hac
    have hpoly : p ^ 2 + 2 * p ≤ 1 := by
      rw [div_le_div_iff₀ hden_pos hden_pos] at hineq
      nlinarith
    nlinarith [sq_nonneg (p - (1 / 2 : ℝ))]
  exact ⟨p, hp0, hp_half, ha, hc⟩

/-- Scalar O2 discriminant estimate in geometric variables.

This is Sublemma `wrong-half-oblique-discriminant-certificate` from
`proof.tex`, bridged from the generated half-angle certificate. -/
theorem wrongHalf_oblique_o2_discriminant_nonnegative
    (a c r s : ℝ)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit_ac : a ^ 2 + c ^ 2 = 1)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hS_nonneg : 0 ≤ c * s - a * r) :
    let R : ℝ := c * r + a * s
    let S : ℝ := c * s - a * r
    let H : ℝ := (1 / 2 : ℝ) * (1 + r + s)
    let h : ℝ := (1 / 2 : ℝ) * (1 + a + c)
    let sigma0 : ℝ := (1 / 2 : ℝ) * (1 + R + S)
    0 ≤ 4 * R * S * (h * sigma0 - 1) - (H - h * R - S * sigma0) ^ 2 := by
  intro R S H h sigma0
  rcases ordered_unit_half_angle_param a c ha0 hac hunit_ac with
    ⟨p, hp0, hp_half, ha, hc⟩
  rcases quadrant_unit_param r s hr0 hs0 hunit_rs with
    ⟨t, ht0, ht1, hs, hr⟩
  have ht_ge_p : p ≤ t := by
    have hden_p_pos : 0 < 1 + p ^ 2 := by positivity
    have hden_t_pos : 0 < 1 + t ^ 2 := by positivity
    have hS : 0 ≤
        ((1 - p ^ 2) / (1 + p ^ 2)) * (2 * t / (1 + t ^ 2)) -
          (2 * p / (1 + p ^ 2)) * ((1 - t ^ 2) / (1 + t ^ 2)) := by
      simpa [ha, hc, hr, hs] using hS_nonneg
    have hprod :
        0 ≤ (((1 - p ^ 2) / (1 + p ^ 2)) * (2 * t / (1 + t ^ 2)) -
          (2 * p / (1 + p ^ 2)) * ((1 - t ^ 2) / (1 + t ^ 2))) *
            ((1 + p ^ 2) * (1 + t ^ 2)) :=
      mul_nonneg hS (mul_nonneg (le_of_lt hden_p_pos) (le_of_lt hden_t_pos))
    have hclear : 0 ≤ 2 * (t - p) * (1 + p * t) := by
      convert hprod using 1
      field_simp [ne_of_gt hden_p_pos, ne_of_gt hden_t_pos]
      ring
    have hfactor_pos : 0 < 2 * (1 + p * t) := by
      nlinarith [hp0, ht0]
    have hclear' : 0 ≤ (t - p) * (2 * (1 + p * t)) := by
      convert hclear using 1
      ring
    have : 0 ≤ t - p := nonneg_of_mul_nonneg_left hclear' hfactor_pos
    linarith
  let u : ℝ := 2 * p
  let v : ℝ := (t - p) / (1 - p)
  have hu0 : 0 ≤ u := by dsimp [u]; nlinarith
  have hu1 : u ≤ 1 := by dsimp [u]; nlinarith
  have hp_lt_one : p < 1 := by nlinarith
  have hden_pos : 0 < 1 - p := by linarith
  have hv0 : 0 ≤ v := by
    dsimp [v]
    exact div_nonneg (by linarith) (by linarith)
  have hv1 : v ≤ 1 := by
    dsimp [v]
    rw [div_le_iff₀ hden_pos]
    linarith
  have hp_eq : p = u / 2 := by dsimp [u]; ring
  have ht_eq' : p + (1 - p) * v = t := by
    dsimp [v]
    field_simp [ne_of_gt hden_pos]
    ring
  have hcert :=
    wrongHalf_oblique_o2_nonnegative_of_param u v hu0 hu1 hv0 hv1
  dsimp at hcert
  rw [← hp_eq, ht_eq'] at hcert
  dsimp [R, S, H, h, sigma0] at hcert ⊢
  rw [← ha, ← hc, ← hr, ← hs] at hcert
  simpa using hcert

/-- Scalar O1 estimate in geometric variables on the `S ≥ 0` branch. -/
theorem wrongHalf_oblique_o1_pos_nonnegative
    (a c r s : ℝ)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit_ac : a ^ 2 + c ^ 2 = 1)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hS_nonneg : 0 ≤ c * s - a * r) :
    let R : ℝ := c * r + a * s
    let S : ℝ := c * s - a * r
    let H : ℝ := (1 / 2 : ℝ) * (1 + r + s)
    let sigma0 : ℝ := (1 / 2 : ℝ) * (1 + R + S)
    0 ≤ H * (sigma0 - a) - r * (c - (1 / 2 : ℝ) * a) := by
  intro R S H sigma0
  rcases ordered_unit_half_angle_param a c ha0 hac hunit_ac with
    ⟨p, hp0, hp_half, ha, hc⟩
  rcases quadrant_unit_param r s hr0 hs0 hunit_rs with
    ⟨t, ht0, _ht1, hs, hr⟩
  have ht_ge_p : p ≤ t := by
    have hden_p_pos : 0 < 1 + p ^ 2 := by positivity
    have hden_t_pos : 0 < 1 + t ^ 2 := by positivity
    have hS : 0 ≤
        ((1 - p ^ 2) / (1 + p ^ 2)) * (2 * t / (1 + t ^ 2)) -
          (2 * p / (1 + p ^ 2)) * ((1 - t ^ 2) / (1 + t ^ 2)) := by
      simpa [ha, hc, hr, hs] using hS_nonneg
    have hprod :
        0 ≤ (((1 - p ^ 2) / (1 + p ^ 2)) * (2 * t / (1 + t ^ 2)) -
          (2 * p / (1 + p ^ 2)) * ((1 - t ^ 2) / (1 + t ^ 2))) *
            ((1 + p ^ 2) * (1 + t ^ 2)) :=
      mul_nonneg hS (mul_nonneg (le_of_lt hden_p_pos) (le_of_lt hden_t_pos))
    have hclear : 0 ≤ 2 * (t - p) * (1 + p * t) := by
      convert hprod using 1
      field_simp [ne_of_gt hden_p_pos, ne_of_gt hden_t_pos]
      ring
    have hfactor_pos : 0 < 2 * (1 + p * t) := by
      nlinarith [hp0, ht0]
    have hclear' : 0 ≤ (t - p) * (2 * (1 + p * t)) := by
      convert hclear using 1
      ring
    have : 0 ≤ t - p := nonneg_of_mul_nonneg_left hclear' hfactor_pos
    linarith
  let u : ℝ := 2 * p
  let v : ℝ := (t - p) / (1 - p)
  have hu0 : 0 ≤ u := by dsimp [u]; nlinarith
  have hu1 : u ≤ 1 := by dsimp [u]; nlinarith
  have hp_lt_one : p < 1 := by nlinarith
  have hden_pos : 0 < 1 - p := by linarith
  have hv0 : 0 ≤ v := by
    dsimp [v]
    exact div_nonneg (by linarith) (by linarith)
  have hv1 : v ≤ 1 := by
    dsimp [v]
    rw [div_le_iff₀ hden_pos]
    linarith
  have hp_eq : p = u / 2 := by dsimp [u]; ring
  have ht_eq' : p + (1 - p) * v = t := by
    dsimp [v]
    field_simp [ne_of_gt hden_pos]
    ring
  have hcert :=
    wrongHalf_oblique_o1_pos_nonnegative_of_param u v hu0 hu1 hv0 hv1
  dsimp at hcert
  rw [← hp_eq, ht_eq'] at hcert
  dsimp [R, S, H, sigma0] at hcert ⊢
  rw [← ha, ← hc, ← hr, ← hs] at hcert
  simpa using hcert

/-- Scalar O1 estimate in geometric variables on the `S ≤ 0` branch.  This
branch carries the feasibility condition used by the dyadic certificate. -/
theorem wrongHalf_oblique_o1_neg_nonnegative
    (a c r s : ℝ)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit_ac : a ^ 2 + c ^ 2 = 1)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hS_nonpos : c * s - a * r ≤ 0) :
    let R : ℝ := c * r + a * s
    let S : ℝ := c * s - a * r
    let H : ℝ := (1 / 2 : ℝ) * (1 + r + s)
    let sigma0 : ℝ := (1 / 2 : ℝ) * (1 + R - S)
    0 ≤ 1 - (a + (1 / 2 : ℝ) * c) * sigma0 →
      0 ≤ H * (sigma0 - a) - r * (c - (1 / 2 : ℝ) * a) := by
  intro R S H sigma0 hfeas
  rcases ordered_unit_half_angle_param a c ha0 hac hunit_ac with
    ⟨p, hp0, hp_half, ha, hc⟩
  rcases quadrant_unit_param r s hr0 hs0 hunit_rs with
    ⟨t, ht0, _ht1, hs, hr⟩
  have ht_le_p : t ≤ p := by
    have hden_p_pos : 0 < 1 + p ^ 2 := by positivity
    have hden_t_pos : 0 < 1 + t ^ 2 := by positivity
    have hS :
        ((1 - p ^ 2) / (1 + p ^ 2)) * (2 * t / (1 + t ^ 2)) -
          (2 * p / (1 + p ^ 2)) * ((1 - t ^ 2) / (1 + t ^ 2)) ≤ 0 := by
      simpa [ha, hc, hr, hs] using hS_nonpos
    have hprod :
        (((1 - p ^ 2) / (1 + p ^ 2)) * (2 * t / (1 + t ^ 2)) -
          (2 * p / (1 + p ^ 2)) * ((1 - t ^ 2) / (1 + t ^ 2))) *
            ((1 + p ^ 2) * (1 + t ^ 2)) ≤ 0 := by
      exact mul_nonpos_of_nonpos_of_nonneg hS
        (mul_nonneg (le_of_lt hden_p_pos) (le_of_lt hden_t_pos))
    have hclear : 2 * (t - p) * (1 + p * t) ≤ 0 := by
      convert hprod using 1
      field_simp [ne_of_gt hden_p_pos, ne_of_gt hden_t_pos]
      ring
    have hfactor_pos : 0 < 2 * (1 + p * t) := by
      nlinarith [hp0, ht0]
    have hclear' : (t - p) * (2 * (1 + p * t)) ≤ 0 := by
      convert hclear using 1
      ring
    have : t - p ≤ 0 := nonpos_of_mul_nonpos_left hclear' hfactor_pos
    linarith
  let u : ℝ := 2 * p
  have hu0 : 0 ≤ u := by dsimp [u]; nlinarith
  have hu1 : u ≤ 1 := by dsimp [u]; nlinarith
  by_cases hp_pos : 0 < p
  · let v : ℝ := t / p
    have hv0 : 0 ≤ v := by dsimp [v]; positivity
    have hv1 : v ≤ 1 := by
      dsimp [v]
      rw [div_le_iff₀ hp_pos]
      simpa using ht_le_p
    have hp_eq : p = u / 2 := by dsimp [u]; ring
    have ht_eq' : p * v = t := by
      dsimp [v]
      field_simp [ne_of_gt hp_pos]
    have hcert :=
      wrongHalf_oblique_o1_neg_nonnegative_of_param u v hu0 hu1 hv0 hv1
    dsimp at hcert
    rw [← hp_eq, ht_eq'] at hcert
    dsimp [R, S, H, sigma0] at hcert ⊢
    rw [← ha, ← hc, ← hr, ← hs] at hcert
    exact hcert hfeas
  · have hp_eq_zero : p = 0 := le_antisymm (le_of_not_gt hp_pos) hp0
    have ht_eq_zero : t = 0 := by nlinarith
    let v : ℝ := 0
    have hv0 : 0 ≤ v := by dsimp [v]; norm_num
    have hv1 : v ≤ 1 := by dsimp [v]; norm_num
    have hp_eq : p = u / 2 := by dsimp [u]; ring
    have ht_eq' : p * v = t := by
      rw [hp_eq_zero, ht_eq_zero]
      simp [v]
    have hcert :=
      wrongHalf_oblique_o1_neg_nonnegative_of_param u v hu0 hu1 hv0 hv1
    dsimp at hcert
    rw [← hp_eq, ht_eq'] at hcert
    dsimp [R, S, H, sigma0] at hcert ⊢
    rw [← ha, ← hc, ← hr, ← hs] at hcert
    exact hcert hfeas

/-- Scalar ordered oblique-contact area lower bound for the remaining
wrong-half side-support branch.

This is the `q ≤ 0` case in Sublemma
`wrong-half-oblique-dual-reduction` of `proof.tex`. -/
theorem wrongHalf_ordered_oblique_contact_area_lower_q_nonpos
    (X Y ξ ν a c r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (_hY_nonneg : 0 ≤ Y)
    (_hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (_hendpoint : (1 : ℝ) ≤ X / 2 + Y)
    (hξ_nonneg : 0 ≤ ξ)
    (hξ_X_lower : (1 / 2 : ℝ) ≤ ξ + X)
    (_hν_lower : max 0 (Y - 1) ≤ ν)
    (hν_upper : ν ≤ Y - (1 / 2 : ℝ))
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hfull :
      (1 / 2 : ℝ) + (|c * s - a * r| + (a * s + c * r)) / 2 ≤
        a * X + c * Y)
    (hoblique_clear :
      (1 / 2 : ℝ) - (c * X - a * Y) ≤ c * ξ + a * ν)
    (_hcorner_clear : (1 / 2 : ℝ) ≤ r * ξ + s * ν)
    (hq_nonpos : c * X - a * Y ≤ 0) :
    1 ≤ ((1 / 2 : ℝ) + ν) * X + ((1 / 2 : ℝ) + ξ) * Y := by
  let q : ℝ := c * X - a * Y
  let σ : ℝ := a * X + c * Y
  let α : ℝ := (a + c) / 2 + c * ξ + a * ν + q
  let τ : ℝ := (c - a) / 2 - a * ξ + c * ν - σ
  have hc0 : 0 ≤ c := le_trans ha0 hac
  have hsum_nonneg : 0 ≤ a + c := by linarith
  have hsum_ge_one : (1 : ℝ) ≤ a + c := by
    have hsq : (1 : ℝ) ≤ (a + c) ^ 2 := by
      nlinarith [hunit, mul_nonneg ha0 hc0]
    exact (sq_le_sq₀ (by norm_num) hsum_nonneg).1 (by simpa using hsq)
  have hh_ge_one : (1 : ℝ) ≤ (1 + a + c) / 2 := by
    linarith
  have hR_abs_ge_one :
      (1 : ℝ) ≤ a * s + c * r + |c * s - a * r| := by
    let R : ℝ := a * s + c * r
    let S : ℝ := c * s - a * r
    have hR0 : 0 ≤ R := by
      dsimp [R]
      exact add_nonneg (mul_nonneg ha0 hs0) (mul_nonneg hc0 hr0)
    have hsum_abs_nonneg : 0 ≤ R + |S| := by positivity
    have hsq : R ^ 2 + S ^ 2 = 1 := by
      dsimp [R, S]
      nlinarith [hunit, hunit_rs]
    have hsquares : (1 : ℝ) ≤ (R + |S|) ^ 2 := by
      nlinarith [hsq, abs_nonneg S, sq_abs S,
        mul_nonneg hR0 (abs_nonneg S)]
    have hge : (1 : ℝ) ≤ R + |S| :=
      (sq_le_sq₀ (by norm_num) hsum_abs_nonneg).1 (by simpa using hsquares)
    simpa [R, S, add_comm, add_left_comm, add_assoc] using hge
  have hσ_ge_one : (1 : ℝ) ≤ σ := by
    dsimp [σ]
    have hfull' :
        (1 / 2 : ℝ) + (|c * s - a * r| + (a * s + c * r)) / 2 ≤
          a * X + c * Y := hfull
    have :
        (1 : ℝ) ≤
          (1 / 2 : ℝ) + (|c * s - a * r| + (a * s + c * r)) / 2 := by
      linarith [hR_abs_ge_one]
    linarith
  have hα_ge_h : (1 + a + c) / 2 ≤ α := by
    dsimp [α, q]
    linarith [hoblique_clear]
  have hα_nonneg : 0 ≤ α := by linarith
  have hτ_nonpos : τ ≤ 0 := by
    have hBx : (1 : ℝ) ≤ (1 / 2 : ℝ) + ξ + X := by linarith
    have hBx0 : 0 ≤ (1 / 2 : ℝ) + ξ + X := by linarith
    have hBy : (1 / 2 : ℝ) + ν - Y ≤ 0 := by linarith
    have hτ_eq :
        τ = -a * ((1 / 2 : ℝ) + ξ + X) + c * ((1 / 2 : ℝ) + ν - Y) := by
      dsimp [τ, σ]
      ring
    have hleft : -a * ((1 / 2 : ℝ) + ξ + X) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hBx0
    have hright : c * ((1 / 2 : ℝ) + ν - Y) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hc0 hBy
    rw [hτ_eq]
    linarith
  have hτq_nonneg : 0 ≤ τ * q := by
    exact mul_nonneg_of_nonpos_of_nonpos hτ_nonpos (by simpa [q] using hq_nonpos)
  have hασ_ge_one : (1 : ℝ) ≤ α * σ := by
    have hα_ge_one : (1 : ℝ) ≤ α := le_trans hh_ge_one hα_ge_h
    simpa using mul_le_mul hα_ge_one hσ_ge_one (by norm_num) hα_nonneg
  have hdet_identity :
      ((1 / 2 : ℝ) + ν) * X + ((1 / 2 : ℝ) + ξ) * Y =
        α * σ + τ * q := by
    let D : ℝ := ((1 / 2 : ℝ) + ν) * X + ((1 / 2 : ℝ) + ξ) * Y
    have hdiff : α * σ + τ * q - D = (a ^ 2 + c ^ 2 - 1) * D := by
      dsimp [D, α, τ, σ, q]
      ring
    have hzero : (a ^ 2 + c ^ 2 - 1) * D = 0 := by
      rw [hunit]
      ring
    dsimp [D] at hdiff
    dsimp [D] at hzero
    linarith
  rw [hdet_identity]
  linarith

/-- Derive inequality (O1) from the O9 certificate and the corrected
narrow-strip identity. -/
theorem wrongHalf_ordered_oblique_o1_inequality
    (X Y a c r s : ℝ)
    (_hX_nonneg : 0 ≤ X)
    (_hY_nonneg : 0 ≤ Y)
    (hnarrow : X + Y / 2 < 1)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (_hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hfull :
      (1 / 2 : ℝ) + (|c * s - a * r| + (a * s + c * r)) / 2 ≤
        a * X + c * Y)
    (hq_pos : 0 < c * X - a * Y)
    (hbranch : s * Y ≤ r * X)
    (hO9 :
      let R : ℝ := c * r + a * s
      let S : ℝ := c * s - a * r
      let H : ℝ := (1 / 2 : ℝ) * (1 + r + s)
      let sigma0 : ℝ := (1 / 2 : ℝ) * (1 + R + |S|)
      0 ≤ H * (sigma0 - a) - r * (c - (1 / 2 : ℝ) * a)) :
    let H : ℝ := (1 / 2 : ℝ) * (1 + r + s)
    let T : ℝ := r * X - s * Y
    r ≤ Y * (H + T) - T / 2 := by
  intro H T
  let q : ℝ := c * X - a * Y
  let σ : ℝ := a * X + c * Y
  let R : ℝ := c * r + a * s
  let S : ℝ := c * s - a * r
  let sigma0 : ℝ := (1 / 2 : ℝ) * (1 + R + |S|)
  let A : ℝ := c - a / 2
  let B : ℝ := a + c / 2
  have hc0 : 0 ≤ c := le_trans ha0 hac
  have hc_pos : 0 < c := by
    by_contra hnot
    have hc_eq : c = 0 := le_antisymm (le_of_not_gt hnot) hc0
    have ha_eq : a = 0 := le_antisymm (by simpa [hc_eq] using hac) ha0
    nlinarith
  have hA_pos : 0 < A := by
    dsimp [A]
    nlinarith [hc_pos, hac]
  have hH_nonneg : 0 ≤ H := by
    dsimp [H]
    nlinarith [hr0, hs0]
  have hT_nonneg : 0 ≤ T := by
    dsimp [T]
    linarith
  have hσ_ge_sigma0 : sigma0 ≤ σ := by
    dsimp [sigma0, σ, R, S] at *
    linarith
  have hnarrow_qσ : A * q + B * σ < 1 := by
    have hidentity : A * q + B * σ = X + Y / 2 := by
      have hfactor :
          A * q + B * σ = (a ^ 2 + c ^ 2) * (X + Y / 2) := by
        dsimp [A, B, q, σ]
        ring
      rw [hunit] at hfactor
      simpa using hfactor
    rw [hidentity]
    exact hnarrow
  have hq_upper : q < (1 - B * σ) / A := by
    rw [lt_div_iff₀ hA_pos]
    linarith
  have hY_expr : Y = -a * q + c * σ := by
    have hfactor : -a * q + c * σ = (a ^ 2 + c ^ 2) * Y := by
      dsimp [q, σ]
      ring
    rw [hunit] at hfactor
    linarith
  have hY_lower_sigma : (σ - a) / A ≤ Y := by
    have hneg_mul : -(a * ((1 - B * σ) / A)) ≤ -a * q := by
      have hle : q ≤ (1 - B * σ) / A := le_of_lt hq_upper
      have hmul := mul_le_mul_of_nonneg_left hle ha0
      linarith
    have hidentity :
        (σ - a) / A =
          -a * ((1 - B * σ) / A) + c * σ := by
      have hnum : σ - a = -a * (1 - B * σ) + c * σ * A := by
        dsimp [A, B]
        calc
          σ - a = σ * (a ^ 2 + c ^ 2) - a := by rw [hunit]; ring
          _ = -a * (1 - (a + c / 2) * σ) + c * σ * (c - a / 2) := by ring
      rw [hnum]
      field_simp [ne_of_gt hA_pos]
    rw [hY_expr, hidentity]
    linarith
  have hY_lower_sigma0 : (sigma0 - a) / A ≤ Y := by
    have hdiff :
        (sigma0 - a) / A ≤ (σ - a) / A := by
      have hnum :
          sigma0 - a ≤ σ - a := by
        exact sub_le_sub_right hσ_ge_sigma0 a
      exact div_le_div_of_nonneg_right hnum (le_of_lt hA_pos)
    exact le_trans hdiff hY_lower_sigma
  have hO9A : r * A ≤ H * (sigma0 - a) := by
    dsimp [A, H, sigma0, R, S] at hO9 ⊢
    nlinarith
  have hYH_ge_r : r ≤ Y * H := by
    have hdiv : r ≤ H * (sigma0 - a) / A := by
      rw [le_div_iff₀ hA_pos]
      exact hO9A
    have hmul :
        H * ((sigma0 - a) / A) ≤ H * Y :=
      mul_le_mul_of_nonneg_left hY_lower_sigma0 hH_nonneg
    have hchain : r ≤ H * Y := by
      exact le_trans (by simpa [div_eq_mul_inv, mul_assoc] using hdiv) hmul
    simpa [mul_comm] using hchain
  have hTterm_nonneg : 0 ≤ T * (Y - (1 / 2 : ℝ)) := by
    have hY_half : 0 ≤ Y - (1 / 2 : ℝ) := by linarith
    exact mul_nonneg hT_nonneg hY_half
  dsimp [T, H] at hTterm_nonneg hYH_ge_r ⊢
  nlinarith

/-- Feasibility condition used by the generated negative-`S` O1 certificate. -/
theorem wrongHalf_ordered_oblique_o1_negS_feasible
    (X Y a c r s : ℝ)
    (hnarrow : X + Y / 2 < 1)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hfull :
      (1 / 2 : ℝ) + (|c * s - a * r| + (a * s + c * r)) / 2 ≤
        a * X + c * Y)
    (hq_pos : 0 < c * X - a * Y)
    (hS_nonpos : c * s - a * r ≤ 0) :
    let R : ℝ := c * r + a * s
    let S : ℝ := c * s - a * r
    let sigma0 : ℝ := (1 / 2 : ℝ) * (1 + R - S)
    0 ≤ 1 - (a + (1 / 2 : ℝ) * c) * sigma0 := by
  intro R S sigma0
  let q : ℝ := c * X - a * Y
  let σ : ℝ := a * X + c * Y
  let A : ℝ := c - a / 2
  let B : ℝ := a + c / 2
  have hc0 : 0 ≤ c := le_trans ha0 hac
  have hc_pos : 0 < c := by
    by_contra hnot
    have hc_eq : c = 0 := le_antisymm (le_of_not_gt hnot) hc0
    have ha_eq : a = 0 := le_antisymm (by simpa [hc_eq] using hac) ha0
    nlinarith
  have hA_pos : 0 < A := by
    dsimp [A]
    nlinarith [hc_pos, hac]
  have hB_nonneg : 0 ≤ B := by
    dsimp [B]
    nlinarith [ha0, hc0]
  have hσ_ge_sigma0 : sigma0 ≤ σ := by
    have habs : |S| = -S := abs_of_nonpos (by simpa [S] using hS_nonpos)
    dsimp [sigma0, σ, R, S] at *
    rw [habs] at hfull
    linarith
  have hnarrow_qσ : A * q + B * σ < 1 := by
    have hidentity : A * q + B * σ = X + Y / 2 := by
      have hfactor :
          A * q + B * σ = (a ^ 2 + c ^ 2) * (X + Y / 2) := by
        dsimp [A, B, q, σ]
        ring
      rw [hunit] at hfactor
      simpa using hfactor
    rw [hidentity]
    exact hnarrow
  have hAq_pos : 0 < A * q := by
    exact mul_pos hA_pos (by simpa [q] using hq_pos)
  have hBσ_lt : B * σ < 1 := by
    nlinarith
  have hBσ0_le : B * sigma0 ≤ B * σ :=
    mul_le_mul_of_nonneg_left hσ_ge_sigma0 hB_nonneg
  dsimp [B] at hBσ0_le hBσ_lt ⊢
  linarith

/-- Dual-reduction step for the `q > 0`, `rX ≥ sY` O1 branch.

The O1 inequality has already been derived as `hO1`.  This remaining
obligation is the hand algebra connecting the linear contact/clearance
constraints and the desired area lower bound. -/
theorem wrongHalf_ordered_oblique_contact_area_lower_o1_dual
    (X Y ξ ν a c r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hendpoint : (1 : ℝ) ≤ X / 2 + Y)
    (hnarrow : X + Y / 2 < 1)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (hX_lt : X < (3 / 5 : ℝ))
    (hξ_nonneg : 0 ≤ ξ)
    (hξ_X_lower : (1 / 2 : ℝ) ≤ ξ + X)
    (hν_lower : max 0 (Y - 1) ≤ ν)
    (hν_upper : ν ≤ Y - (1 / 2 : ℝ))
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hfull :
      (1 / 2 : ℝ) + (|c * s - a * r| + (a * s + c * r)) / 2 ≤
        a * X + c * Y)
    (hoblique_clear :
      (1 / 2 : ℝ) - (c * X - a * Y) ≤ c * ξ + a * ν)
    (hcorner_clear : (1 / 2 : ℝ) ≤ r * ξ + s * ν)
    (hq_pos : 0 < c * X - a * Y)
    (hbranch : s * Y ≤ r * X)
    (hO1 :
      let H : ℝ := (1 / 2 : ℝ) * (1 + r + s)
      let T : ℝ := r * X - s * Y
      r ≤ Y * (H + T) - T / 2) :
    1 ≤ ((1 / 2 : ℝ) + ν) * X + ((1 / 2 : ℝ) + ξ) * Y := by
  let H : ℝ := (1 / 2 : ℝ) * (1 + r + s)
  let T : ℝ := r * X - s * Y
  let D : ℝ := ((1 / 2 : ℝ) + ν) * X + ((1 / 2 : ℝ) + ξ) * Y
  have hY_pos : 0 < Y := by nlinarith [hY_gt]
  have hr_pos : 0 < r := by
    by_contra hnot
    have hr_eq : r = 0 := le_antisymm (le_of_not_gt hnot) hr0
    have hsY_nonpos : s * Y ≤ 0 := by
      simpa [hr_eq] using hbranch
    have hs_eq : s = 0 := by
      nlinarith [hs0, hY_pos, hsY_nonpos]
    nlinarith [hunit_rs, hr_eq, hs_eq]
  have hT_nonneg : 0 ≤ T := by
    dsimp [T]
    linarith
  have hν_ge_Y_minus_one : Y - 1 ≤ ν :=
    le_trans (le_max_right 0 (Y - 1)) hν_lower
  have hO1' : r ≤ Y * (H + T) - T / 2 := by
    simpa [H, T] using hO1
  have hcorner_rξ : (1 / 2 : ℝ) - s * ν ≤ r * ξ := by
    linarith
  have hcorner_scaled :
      Y * ((1 / 2 : ℝ) - s * ν) ≤ Y * (r * ξ) :=
    mul_le_mul_of_nonneg_left hcorner_rξ hY_nonneg
  have hTν_lower : T * (Y - 1) ≤ T * ν :=
    mul_le_mul_of_nonneg_left hν_ge_Y_minus_one hT_nonneg
  have hO1_identity :
      Y * (H + T) - T / 2 =
        r * (X + Y) / 2 + Y / 2 + T * (Y - 1) := by
    dsimp [H, T]
    ring
  have hbase_ge_r : r ≤ r * (X + Y) / 2 + Y / 2 + T * (Y - 1) := by
    rw [← hO1_identity]
    exact hO1'
  have hD_lower :
      r * (X + Y) / 2 + Y / 2 + T * (Y - 1) ≤ r * D := by
    dsimp [D, T]
    nlinarith [hcorner_scaled, hTν_lower]
  have hscaled : r ≤ r * D := le_trans hbase_ge_r hD_lower
  have hD : (1 : ℝ) ≤ D := by
    exact le_of_mul_le_mul_left (by simpa using hscaled) hr_pos
  simpa [D, mul_add, add_mul, add_comm, add_left_comm, add_assoc] using hD

/-- Scalar ordered oblique-contact area lower bound in the `q > 0`,
`rX ≥ sY`, `S ≥ 0` O1 branch of Sublemma
`wrong-half-oblique-dual-reduction` from `proof.tex`.

This is the positive-`S` certificate branch for inequality (O9), together
with the dual reduction from (O9) to the desired area bound. -/
theorem wrongHalf_ordered_oblique_contact_area_lower_o1_posS_branch
    (X Y ξ ν a c r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hendpoint : (1 : ℝ) ≤ X / 2 + Y)
    (hnarrow : X + Y / 2 < 1)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (hX_lt : X < (3 / 5 : ℝ))
    (hξ_nonneg : 0 ≤ ξ)
    (hξ_X_lower : (1 / 2 : ℝ) ≤ ξ + X)
    (hν_lower : max 0 (Y - 1) ≤ ν)
    (hν_upper : ν ≤ Y - (1 / 2 : ℝ))
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hfull :
      (1 / 2 : ℝ) + (|c * s - a * r| + (a * s + c * r)) / 2 ≤
        a * X + c * Y)
    (hoblique_clear :
      (1 / 2 : ℝ) - (c * X - a * Y) ≤ c * ξ + a * ν)
    (hcorner_clear : (1 / 2 : ℝ) ≤ r * ξ + s * ν)
    (hq_pos : 0 < c * X - a * Y)
    (hbranch : s * Y ≤ r * X)
    (hS_nonneg : 0 ≤ c * s - a * r) :
    1 ≤ ((1 / 2 : ℝ) + ν) * X + ((1 / 2 : ℝ) + ξ) * Y := by
  have hO9 :=
    wrongHalf_oblique_o1_pos_nonnegative a c r s ha0 hac hunit hr0 hs0
      hunit_rs hS_nonneg
  have hO9_abs :
      let R : ℝ := c * r + a * s
      let S : ℝ := c * s - a * r
      let H : ℝ := (1 / 2 : ℝ) * (1 + r + s)
      let sigma0 : ℝ := (1 / 2 : ℝ) * (1 + R + |S|)
      0 ≤ H * (sigma0 - a) - r * (c - (1 / 2 : ℝ) * a) := by
    have habs : |c * s - a * r| = c * s - a * r :=
      abs_of_nonneg hS_nonneg
    simpa [habs] using hO9
  have hO1 :=
    wrongHalf_ordered_oblique_o1_inequality X Y a c r s hX_nonneg
      hY_nonneg hnarrow hY_gt ha0 hac hunit hr0 hs0 hunit_rs hfull hq_pos
      hbranch hO9_abs
  exact wrongHalf_ordered_oblique_contact_area_lower_o1_dual
    X Y ξ ν a c r s hX_nonneg hY_nonneg hunit_dist hendpoint hnarrow hY_gt
    hX_lt hξ_nonneg hξ_X_lower hν_lower hν_upper ha0 hac hunit hr0 hs0
    hunit_rs hfull hoblique_clear hcorner_clear hq_pos hbranch hO1

/-- Scalar ordered oblique-contact area lower bound in the `q > 0`,
`rX ≥ sY`, `S ≤ 0` O1 branch of Sublemma
`wrong-half-oblique-dual-reduction` from `proof.tex`.

This is the negative-`S` feasible-region certificate branch for inequality
(O9), together with the dual reduction from (O9) to the desired area bound. -/
theorem wrongHalf_ordered_oblique_contact_area_lower_o1_negS_branch
    (X Y ξ ν a c r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hendpoint : (1 : ℝ) ≤ X / 2 + Y)
    (hnarrow : X + Y / 2 < 1)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (hX_lt : X < (3 / 5 : ℝ))
    (hξ_nonneg : 0 ≤ ξ)
    (hξ_X_lower : (1 / 2 : ℝ) ≤ ξ + X)
    (hν_lower : max 0 (Y - 1) ≤ ν)
    (hν_upper : ν ≤ Y - (1 / 2 : ℝ))
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hfull :
      (1 / 2 : ℝ) + (|c * s - a * r| + (a * s + c * r)) / 2 ≤
        a * X + c * Y)
    (hoblique_clear :
      (1 / 2 : ℝ) - (c * X - a * Y) ≤ c * ξ + a * ν)
    (hcorner_clear : (1 / 2 : ℝ) ≤ r * ξ + s * ν)
    (hq_pos : 0 < c * X - a * Y)
    (hbranch : s * Y ≤ r * X)
    (hS_nonpos : c * s - a * r ≤ 0) :
    1 ≤ ((1 / 2 : ℝ) + ν) * X + ((1 / 2 : ℝ) + ξ) * Y := by
  have hO9_imp :=
    wrongHalf_oblique_o1_neg_nonnegative a c r s ha0 hac hunit hr0 hs0
      hunit_rs hS_nonpos
  have hfeas :=
    wrongHalf_ordered_oblique_o1_negS_feasible X Y a c r s hnarrow ha0 hac
      hunit hfull hq_pos hS_nonpos
  have hO9_neg := hO9_imp hfeas
  have hO9_abs :
      let R : ℝ := c * r + a * s
      let S : ℝ := c * s - a * r
      let H : ℝ := (1 / 2 : ℝ) * (1 + r + s)
      let sigma0 : ℝ := (1 / 2 : ℝ) * (1 + R + |S|)
      0 ≤ H * (sigma0 - a) - r * (c - (1 / 2 : ℝ) * a) := by
    have habs : |c * s - a * r| = -(c * s - a * r) :=
      abs_of_nonpos hS_nonpos
    dsimp
    rw [habs]
    convert hO9_neg using 1
  have hO1 :=
    wrongHalf_ordered_oblique_o1_inequality X Y a c r s hX_nonneg
      hY_nonneg hnarrow hY_gt ha0 hac hunit hr0 hs0 hunit_rs hfull hq_pos
      hbranch hO9_abs
  exact wrongHalf_ordered_oblique_contact_area_lower_o1_dual
    X Y ξ ν a c r s hX_nonneg hY_nonneg hunit_dist hendpoint hnarrow hY_gt
    hX_lt hξ_nonneg hξ_X_lower hν_lower hν_upper ha0 hac hunit hr0 hs0
    hunit_rs hfull hoblique_clear hcorner_clear hq_pos hbranch hO1

/-- Scalar ordered oblique-contact area lower bound in the `q > 0`,
`rX ≥ sY` O1 branch of Sublemma
`wrong-half-oblique-dual-reduction` from `proof.tex`. -/
theorem wrongHalf_ordered_oblique_contact_area_lower_o1_branch
    (X Y ξ ν a c r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hendpoint : (1 : ℝ) ≤ X / 2 + Y)
    (hnarrow : X + Y / 2 < 1)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (hX_lt : X < (3 / 5 : ℝ))
    (hξ_nonneg : 0 ≤ ξ)
    (hξ_X_lower : (1 / 2 : ℝ) ≤ ξ + X)
    (hν_lower : max 0 (Y - 1) ≤ ν)
    (hν_upper : ν ≤ Y - (1 / 2 : ℝ))
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hfull :
      (1 / 2 : ℝ) + (|c * s - a * r| + (a * s + c * r)) / 2 ≤
        a * X + c * Y)
    (hoblique_clear :
      (1 / 2 : ℝ) - (c * X - a * Y) ≤ c * ξ + a * ν)
    (hcorner_clear : (1 / 2 : ℝ) ≤ r * ξ + s * ν)
    (hq_pos : 0 < c * X - a * Y)
    (hbranch : s * Y ≤ r * X) :
    1 ≤ ((1 / 2 : ℝ) + ν) * X + ((1 / 2 : ℝ) + ξ) * Y := by
  by_cases hS_nonneg : 0 ≤ c * s - a * r
  · exact wrongHalf_ordered_oblique_contact_area_lower_o1_posS_branch
      X Y ξ ν a c r s hX_nonneg hY_nonneg hunit_dist hendpoint hnarrow hY_gt
      hX_lt hξ_nonneg hξ_X_lower hν_lower hν_upper ha0 hac hunit hr0 hs0
      hunit_rs hfull hoblique_clear hcorner_clear hq_pos hbranch hS_nonneg
  · have hS_nonpos : c * s - a * r ≤ 0 := by linarith
    exact wrongHalf_ordered_oblique_contact_area_lower_o1_negS_branch
      X Y ξ ν a c r s hX_nonneg hY_nonneg hunit_dist hendpoint hnarrow hY_gt
      hX_lt hξ_nonneg hξ_X_lower hν_lower hν_upper ha0 hac hunit hr0 hs0
      hunit_rs hfull hoblique_clear hcorner_clear hq_pos hbranch hS_nonpos

/-- If two nonnegative coordinates form a unit vector, their sum is at least
one. -/
theorem nonnegative_unit_sum_ge_one
    (x y : ℝ)
    (hx0 : 0 ≤ x)
    (hy0 : 0 ≤ y)
    (hunit : x ^ 2 + y ^ 2 = 1) :
    (1 : ℝ) ≤ x + y := by
  have hsum_nonneg : 0 ≤ x + y := add_nonneg hx0 hy0
  have hxy_nonneg : 0 ≤ x * y := mul_nonneg hx0 hy0
  have hsquares : (1 : ℝ) ≤ (x + y) ^ 2 := by
    calc
      (1 : ℝ) = x ^ 2 + y ^ 2 := by rw [hunit]
      _ ≤ x ^ 2 + y ^ 2 + 2 * x * y := by linarith
      _ = (x + y) ^ 2 := by ring
  exact (sq_le_sq₀ (by norm_num) hsum_nonneg).1 (by simpa using hsquares)

/-- A nonnegative coordinate of a unit vector is at most one. -/
theorem nonnegative_unit_coord_le_one
    (x y : ℝ)
    (hx0 : 0 ≤ x)
    (hunit : x ^ 2 + y ^ 2 = 1) :
    x ≤ (1 : ℝ) := by
  have hx_sq_le_one : x ^ 2 ≤ (1 : ℝ) ^ 2 := by
    have hy_sq_nonneg : 0 ≤ y ^ 2 := sq_nonneg y
    nlinarith
  exact (sq_le_sq₀ hx0 (by norm_num)).1 hx_sq_le_one

/-- A one-variable quadratic with nonnegative discriminant certificate in the
O2 scalar proof.  This is kept independent of the geometry so Lean does not
have to normalize all O2 definitions while proving the quadratic fact. -/
theorem wrongHalf_ordered_oblique_o2_quadratic_nonnegative
    (R S B C q : ℝ)
    (hR_nonneg : 0 ≤ R)
    (hS_nonneg : 0 ≤ S)
    (hC_nonneg : 0 ≤ C)
    (hdisc : 0 ≤ 4 * R * S * C - B ^ 2) :
    0 ≤ R * q ^ 2 + B * q + S * C := by
  by_cases hR_pos : 0 < R
  · let G : ℝ := R * q ^ 2 + B * q + S * C
    have hid :
        4 * R * G = (2 * R * q + B) ^ 2 + (4 * R * S * C - B ^ 2) := by
      dsimp [G]
      ring
    have hmul_nonneg : 0 ≤ 4 * R * G := by
      rw [hid]
      exact add_nonneg (sq_nonneg _) hdisc
    have hfourR_pos : 0 < 4 * R := by positivity
    have hG_nonneg : 0 ≤ G := by
      by_contra hnot
      have hG_neg : G < 0 := lt_of_not_ge hnot
      have hmul_neg : 4 * R * G < 0 := by nlinarith
      linarith
    simpa [G] using hG_nonneg
  · have hR_eq : R = 0 := le_antisymm (le_of_not_gt hR_pos) hR_nonneg
    have hB_zero : B = 0 := by
      have hdisc_zero : 0 ≤ -B ^ 2 := by simpa [hR_eq] using hdisc
      nlinarith [sq_nonneg B]
    have hSC_nonneg : 0 ≤ S * C := mul_nonneg hS_nonneg hC_nonneg
    rw [hR_eq, hB_zero]
    simpa using hSC_nonneg

/-- Monotonicity step for the O2 scalar proof.  Once the quadratic lower
bound is proved at `T0`, increasing to the actual `T` preserves the lower
bound because `h - q` is positive. -/
theorem wrongHalf_ordered_oblique_o2_monotone
    (G0 H h q S T T0 : ℝ)
    (hT0_le_T : T0 ≤ T)
    (hq_lt_h : q < h)
    (hG0_def : G0 = h * T0 + q * (H - T0) - S) :
    G0 ≤ h * T + q * (H - T) - S := by
  have hdiff :
      (h * T + q * (H - T) - S) - G0 = (T - T0) * (h - q) := by
    rw [hG0_def]
    ring
  have hdiff_nonneg : 0 ≤ (h * T + q * (H - T) - S) - G0 := by
    rw [hdiff]
    exact mul_nonneg (sub_nonneg.mpr hT0_le_T) (le_of_lt (sub_pos.mpr hq_lt_h))
  linarith

/-- The actual O2 value `T` is at least the threshold value `T0` once
`sigma0 ≤ sigma` and `S` is nonnegative. -/
theorem wrongHalf_ordered_oblique_o2_T0_le_T
    (R S q σ sigma0 T T0 : ℝ)
    (hS_nonneg : 0 ≤ S)
    (hσ_ge_sigma0 : sigma0 ≤ σ)
    (hT_eq : T = S * σ - R * q)
    (hT0_eq : T0 = S * sigma0 - R * q) :
    T0 ≤ T := by
  rw [hT_eq, hT0_eq]
  have hprod_nonneg : 0 ≤ S * (σ - sigma0) :=
    mul_nonneg hS_nonneg (sub_nonneg.mpr hσ_ge_sigma0)
  nlinarith

/-- Algebraic identity used to pass from the threshold value `G0` to the
quadratic certificate. -/
theorem wrongHalf_ordered_oblique_o2_G0_identity
    (R S H h q sigma0 B C T0 G0 : ℝ)
    (hB_def : B = H - h * R - S * sigma0)
    (hC_def : C = h * sigma0 - 1)
    (hT0_def : T0 = S * sigma0 - R * q)
    (hG0_def : G0 = h * T0 + q * (H - T0) - S) :
    G0 = R * q ^ 2 + B * q + S * C := by
  rw [hG0_def, hB_def, hC_def, hT0_def]
  ring

/-- Abstract O2 scalar core: the discriminant certificate makes the threshold
value nonnegative, and monotonicity transfers it to the actual `T`. -/
theorem wrongHalf_ordered_oblique_o2_core
    (q R S H h T σ sigma0 B C T0 G0 : ℝ)
    (hR_nonneg : 0 ≤ R)
    (hS_nonneg : 0 ≤ S)
    (hC_nonneg : 0 ≤ C)
    (hq_lt_h : q < h)
    (hσ_ge_sigma0 : sigma0 ≤ σ)
    (hT_eq : T = S * σ - R * q)
    (hT0_eq : T0 = S * sigma0 - R * q)
    (hG0_def : G0 = h * T0 + q * (H - T0) - S)
    (hG0_identity : G0 = R * q ^ 2 + B * q + S * C)
    (hdisc_BC : 0 ≤ 4 * R * S * C - B ^ 2) :
    S ≤ h * T + q * (H - T) := by
  have hT0_le_T : T0 ≤ T :=
    wrongHalf_ordered_oblique_o2_T0_le_T R S q σ sigma0 T T0 hS_nonneg
      hσ_ge_sigma0 hT_eq hT0_eq
  have hG0_nonneg : 0 ≤ G0 := by
    rw [hG0_identity]
    exact wrongHalf_ordered_oblique_o2_quadratic_nonnegative R S B C q
      hR_nonneg hS_nonneg hC_nonneg hdisc_BC
  have hactual_ge_G0 : G0 ≤ h * T + q * (H - T) - S :=
    wrongHalf_ordered_oblique_o2_monotone G0 H h q S T T0 hT0_le_T hq_lt_h
      hG0_def
  linarith

/-- Scalar ordered oblique-contact area lower bound in the `q > 0`,
`sY ≥ rX` O2 branch of Sublemma
`wrong-half-oblique-dual-reduction` from `proof.tex`. -/
theorem wrongHalf_ordered_oblique_o2_discriminant_to_certificate
    (X Y a c r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hX_lt : X < (3 / 5 : ℝ))
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hfull :
      (1 / 2 : ℝ) + (|c * s - a * r| + (a * s + c * r)) / 2 ≤
        a * X + c * Y)
    (hq_pos : 0 < c * X - a * Y)
    (hbranch : r * X ≤ s * Y)
    (hS_pos : 0 < c * s - a * r)
    (hdisc :
      let R : ℝ := c * r + a * s
      let S : ℝ := c * s - a * r
      let H : ℝ := (1 / 2 : ℝ) * (1 + r + s)
      let h : ℝ := (1 / 2 : ℝ) * (1 + a + c)
      let sigma0 : ℝ := (1 / 2 : ℝ) * (1 + R + S)
      0 ≤ 4 * R * S * (h * sigma0 - 1) - (H - h * R - S * sigma0) ^ 2) :
    let q : ℝ := c * X - a * Y
    let R : ℝ := c * r + a * s
    let S : ℝ := c * s - a * r
    let H : ℝ := (1 / 2 : ℝ) * (1 + r + s)
    let h : ℝ := (1 / 2 : ℝ) * (1 + a + c)
    let T : ℝ := s * Y - r * X
    S ≤ h * T + q * (H - T) := by
  intro q R S H h T
  let σ : ℝ := a * X + c * Y
  let sigma0 : ℝ := (1 / 2 : ℝ) * (1 + R + S)
  let B : ℝ := H - h * R - S * sigma0
  let C : ℝ := h * sigma0 - 1
  let T0 : ℝ := S * sigma0 - R * q
  let G0 : ℝ := h * T0 + q * (H - T0) - S
  have hc0 : 0 ≤ c := le_trans ha0 hac
  have hS_pos' : 0 < S := by simpa [S] using hS_pos
  have hS_nonneg : 0 ≤ S := le_of_lt hS_pos'
  have hR_nonneg : 0 ≤ R := by
    dsimp [R]
    exact add_nonneg (mul_nonneg hc0 hr0) (mul_nonneg ha0 hs0)
  have hRS_sq : R ^ 2 + S ^ 2 = 1 := by
    dsimp [R, S]
    nlinarith [hunit, hunit_rs]
  have hsum_ge_one : (1 : ℝ) ≤ R + S :=
    nonnegative_unit_sum_ge_one R S hR_nonneg hS_nonneg hRS_sq
  have hsigma0_ge_one : (1 : ℝ) ≤ sigma0 := by
    dsimp [sigma0]
    linarith
  have hac_sum_ge_one : (1 : ℝ) ≤ a + c :=
    nonnegative_unit_sum_ge_one a c ha0 hc0 hunit
  have hh_ge_one : (1 : ℝ) ≤ h := by
    dsimp [h]
    linarith
  have hC_nonneg : 0 ≤ C := by
    have hprod_ge_one : (1 : ℝ) ≤ h * sigma0 := by
      simpa using
        (mul_le_mul hh_ge_one hsigma0_ge_one (by norm_num)
          (le_trans (by norm_num) hh_ge_one))
    dsimp [C]
    linarith
  have hc_le_one : c ≤ 1 :=
    nonnegative_unit_coord_le_one c a hc0 (by simpa [add_comm] using hunit)
  have hq_le_X : q ≤ X := by
    have hsub_le : c * X - a * Y ≤ c * X := by
      have hay_nonneg : 0 ≤ a * Y := mul_nonneg ha0 hY_nonneg
      linarith
    have hcx_le : c * X ≤ 1 * X :=
      mul_le_mul_of_nonneg_right hc_le_one hX_nonneg
    dsimp [q]
    linarith
  have hq_lt_h : q < h := by
    linarith
  have hσ_ge_sigma0 : sigma0 ≤ σ := by
    have habs : |S| = S := abs_of_nonneg hS_nonneg
    dsimp [sigma0, σ, R, S] at hfull ⊢
    rw [habs] at hfull
    linarith
  have hT_eq : T = S * σ - R * q := by
    have hfactor : S * σ - R * q = (a ^ 2 + c ^ 2) * T := by
      dsimp [T, S, σ, R, q]
      ring
    rw [hunit] at hfactor
    linarith
  have hT0_eq : T0 = S * sigma0 - R * q := by rfl
  have hB_eq : B = H - h * R - S * sigma0 := by rfl
  have hC_eq : C = h * sigma0 - 1 := by rfl
  have hG0_eq : G0 = h * T0 + q * (H - T0) - S := by rfl
  have hG0_identity : G0 = R * q ^ 2 + B * q + S * C :=
    wrongHalf_ordered_oblique_o2_G0_identity R S H h q sigma0 B C T0 G0
      hB_eq hC_eq hT0_eq hG0_eq
  have hdisc_BC : 0 ≤ 4 * R * S * C - B ^ 2 := by
    simpa [R, S, H, h, sigma0, B, C] using hdisc
  exact wrongHalf_ordered_oblique_o2_core q R S H h T σ sigma0 B C T0 G0
    hR_nonneg hS_nonneg hC_nonneg hq_lt_h hσ_ge_sigma0 hT_eq hT0_eq
    hG0_eq hG0_identity hdisc_BC

theorem wrongHalf_ordered_oblique_o2_certificate
    (X Y a c r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hnarrow : X + Y / 2 < 1)
    (hX_lt : X < (3 / 5 : ℝ))
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hfull :
      (1 / 2 : ℝ) + (|c * s - a * r| + (a * s + c * r)) / 2 ≤
        a * X + c * Y)
    (hq_pos : 0 < c * X - a * Y)
    (hbranch : r * X ≤ s * Y) :
    let q : ℝ := c * X - a * Y
    let R : ℝ := c * r + a * s
    let S : ℝ := c * s - a * r
    let H : ℝ := (1 / 2 : ℝ) * (1 + r + s)
    let h : ℝ := (1 / 2 : ℝ) * (1 + a + c)
    let T : ℝ := s * Y - r * X
    0 < S ∧ S ≤ h * T + q * (H - T) := by
  intro q R S H h T
  let σ : ℝ := a * X + c * Y
  have hc0 : 0 ≤ c := le_trans ha0 hac
  have hR_nonneg : 0 ≤ R := by
    dsimp [R]
    exact add_nonneg (mul_nonneg hc0 hr0) (mul_nonneg ha0 hs0)
  have hσ_nonneg : 0 ≤ σ := by
    dsimp [σ]
    exact add_nonneg (mul_nonneg ha0 hX_nonneg) (mul_nonneg hc0 hY_nonneg)
  have hq_pos' : 0 < q := by simpa [q] using hq_pos
  have hT_nonneg : 0 ≤ T := by
    dsimp [T]
    linarith
  have hRS_sq : R ^ 2 + S ^ 2 = 1 := by
    dsimp [R, S]
    nlinarith [hunit, hunit_rs]
  have hR_abs_ge_one : (1 : ℝ) ≤ R + |S| := by
    have hsum_abs_nonneg : 0 ≤ R + |S| := by positivity
    have hsquares : (1 : ℝ) ≤ (R + |S|) ^ 2 := by
      nlinarith [hRS_sq, abs_nonneg S, sq_abs S,
        mul_nonneg hR_nonneg (abs_nonneg S)]
    exact (sq_le_sq₀ (by norm_num) hsum_abs_nonneg).1 (by simpa using hsquares)
  have hσ_ge_one : (1 : ℝ) ≤ σ := by
    dsimp [σ, R, S] at hfull hR_abs_ge_one ⊢
    linarith
  have hT_eq : T = S * σ - R * q := by
    have hfactor : S * σ - R * q = (a ^ 2 + c ^ 2) * T := by
      dsimp [T, S, σ, R, q]
      ring
    rw [hunit] at hfactor
    linarith
  have hS_pos : 0 < S := by
    by_contra hnot
    have hS_nonpos : S ≤ 0 := le_of_not_gt hnot
    have hT_neg : T < 0 := by
      by_cases hR_pos : 0 < R
      · have hRq_pos : 0 < R * q := mul_pos hR_pos hq_pos'
        have hSσ_nonpos : S * σ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hS_nonpos hσ_nonneg
        have hneg_Rq : -(R * q) < 0 := by linarith
        rw [hT_eq]
        linarith
      · have hR_eq : R = 0 := le_antisymm (le_of_not_gt hR_pos) hR_nonneg
        have hS_sq_one : S ^ 2 = 1 := by nlinarith [hRS_sq, hR_eq]
        have hS_neg : S < 0 := by
          have hS_ne_zero : S ≠ 0 := by nlinarith
          exact lt_of_le_of_ne hS_nonpos hS_ne_zero
        have hSσ_neg : S * σ < 0 := by
          exact mul_neg_of_neg_of_pos hS_neg (lt_of_lt_of_le zero_lt_one hσ_ge_one)
        rw [hT_eq, hR_eq]
        linarith
    linarith
  have hdisc :=
    wrongHalf_oblique_o2_discriminant_nonnegative a c r s ha0 hac hunit hr0 hs0
      hunit_rs (le_of_lt (by simpa [S] using hS_pos))
  have hineq :=
    wrongHalf_ordered_oblique_o2_discriminant_to_certificate X Y a c r s
      hX_nonneg hY_nonneg hX_lt ha0 hac hunit hr0 hs0 hunit_rs hfull hq_pos
      hbranch (by simpa [S] using hS_pos) hdisc
  exact ⟨hS_pos, by simpa [q, R, S, H, h, T] using hineq⟩

/-- Dual-reduction step for the `q > 0`, `sY ≥ rX` O2 branch.

The scalar O2 certificate has already supplied positivity of `S` and the O2
inequality.  This remaining step is only the nonnegative linear combination
of the two clearance inequalities. -/
theorem wrongHalf_ordered_oblique_contact_area_lower_o2_dual
    (X Y ξ ν a c r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hendpoint : (1 : ℝ) ≤ X / 2 + Y)
    (hnarrow : X + Y / 2 < 1)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (hX_lt : X < (3 / 5 : ℝ))
    (hξ_nonneg : 0 ≤ ξ)
    (hξ_X_lower : (1 / 2 : ℝ) ≤ ξ + X)
    (hν_lower : max 0 (Y - 1) ≤ ν)
    (hν_upper : ν ≤ Y - (1 / 2 : ℝ))
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hfull :
      (1 / 2 : ℝ) + (|c * s - a * r| + (a * s + c * r)) / 2 ≤
        a * X + c * Y)
    (hoblique_clear :
      (1 / 2 : ℝ) - (c * X - a * Y) ≤ c * ξ + a * ν)
    (hcorner_clear : (1 / 2 : ℝ) ≤ r * ξ + s * ν)
    (hq_pos : 0 < c * X - a * Y)
    (hbranch : r * X ≤ s * Y)
    (hcert :
      let q : ℝ := c * X - a * Y
      let R : ℝ := c * r + a * s
      let S : ℝ := c * s - a * r
      let H : ℝ := (1 / 2 : ℝ) * (1 + r + s)
      let h : ℝ := (1 / 2 : ℝ) * (1 + a + c)
      let T : ℝ := s * Y - r * X
      0 < S ∧ S ≤ h * T + q * (H - T)) :
    1 ≤ ((1 / 2 : ℝ) + ν) * X + ((1 / 2 : ℝ) + ξ) * Y := by
  let q : ℝ := c * X - a * Y
  let S : ℝ := c * s - a * r
  let H : ℝ := (1 / 2 : ℝ) * (1 + r + s)
  let h : ℝ := (1 / 2 : ℝ) * (1 + a + c)
  let T : ℝ := s * Y - r * X
  let D : ℝ := ((1 / 2 : ℝ) + ν) * X + ((1 / 2 : ℝ) + ξ) * Y
  have hS_pos : 0 < S := by
    simpa [q, S, H, h, T] using hcert.1
  have hO2 : S ≤ h * T + q * (H - T) := by
    simpa [q, S, H, h, T] using hcert.2
  have hT_nonneg : 0 ≤ T := by
    dsimp [T]
    linarith
  have hq_nonneg : 0 ≤ q := le_of_lt (by simpa [q] using hq_pos)
  have hoblique_scaled :
      T * ((1 / 2 : ℝ) - q) ≤ T * (c * ξ + a * ν) :=
    mul_le_mul_of_nonneg_left (by simpa [q] using hoblique_clear) hT_nonneg
  have hcorner_scaled :
      q * (1 / 2 : ℝ) ≤ q * (r * ξ + s * ν) :=
    mul_le_mul_of_nonneg_left hcorner_clear hq_nonneg
  have hlinear :
      S * (Y * ξ + X * ν) =
        T * (c * ξ + a * ν) + q * (r * ξ + s * ν) := by
    dsimp [S, T, q]
    ring
  have hD_expr : D = (X + Y) / 2 + (Y * ξ + X * ν) := by
    dsimp [D]
    ring
  have hO2_identity :
      S * ((X + Y) / 2) + (T * ((1 / 2 : ℝ) - q) + q * (1 / 2 : ℝ)) =
        h * T + q * (H - T) := by
    dsimp [S, T, q, H, h]
    ring
  have hmul : S ≤ S * D := by
    rw [hD_expr]
    nlinarith [hlinear, hoblique_scaled, hcorner_scaled, hO2_identity, hO2]
  have hD : (1 : ℝ) ≤ D := by
    exact le_of_mul_le_mul_left (by simpa using hmul) hS_pos
  simpa [D, mul_add, add_mul, add_comm, add_left_comm, add_assoc] using hD

theorem wrongHalf_ordered_oblique_contact_area_lower_o2_branch
    (X Y ξ ν a c r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hendpoint : (1 : ℝ) ≤ X / 2 + Y)
    (hnarrow : X + Y / 2 < 1)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (hX_lt : X < (3 / 5 : ℝ))
    (hξ_nonneg : 0 ≤ ξ)
    (hξ_X_lower : (1 / 2 : ℝ) ≤ ξ + X)
    (hν_lower : max 0 (Y - 1) ≤ ν)
    (hν_upper : ν ≤ Y - (1 / 2 : ℝ))
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hfull :
      (1 / 2 : ℝ) + (|c * s - a * r| + (a * s + c * r)) / 2 ≤
        a * X + c * Y)
    (hoblique_clear :
      (1 / 2 : ℝ) - (c * X - a * Y) ≤ c * ξ + a * ν)
    (hcorner_clear : (1 / 2 : ℝ) ≤ r * ξ + s * ν)
    (hq_pos : 0 < c * X - a * Y)
    (hbranch : r * X ≤ s * Y) :
    1 ≤ ((1 / 2 : ℝ) + ν) * X + ((1 / 2 : ℝ) + ξ) * Y := by
  have hcert :=
    wrongHalf_ordered_oblique_o2_certificate X Y a c r s hX_nonneg hY_nonneg
      hnarrow hX_lt ha0 hac hunit hr0 hs0 hunit_rs hfull hq_pos hbranch
  exact wrongHalf_ordered_oblique_contact_area_lower_o2_dual
    X Y ξ ν a c r s hX_nonneg hY_nonneg hunit_dist hendpoint hnarrow hY_gt
    hX_lt hξ_nonneg hξ_X_lower hν_lower hν_upper ha0 hac hunit hr0 hs0
    hunit_rs hfull hoblique_clear hcorner_clear hq_pos hbranch hcert

/-- Scalar ordered oblique-contact area lower bound for the remaining
wrong-half side-support branch.

This is the Lean obligation corresponding to Sublemma
`wrong-half-coupled-oblique` in `proof.tex`.  The geometric wrapper supplies
the narrow-strip facts, full separation `(WH4)`, the oblique contact inequality
`1 / 2 - (cX - aY) ≤ cξ + aν`, and the northeast corner clearance
`1 / 2 ≤ rξ + sν`; the remaining work is the oblique algebraic reduction
to the O1/O2 certificate lemmas above. -/
theorem wrongHalf_ordered_oblique_contact_area_lower
    (X Y ξ ν a c r s : ℝ)
    (hX_nonneg : 0 ≤ X)
    (hY_nonneg : 0 ≤ Y)
    (hunit_dist : 1 ≤ X ^ 2 + Y ^ 2)
    (hendpoint : (1 : ℝ) ≤ X / 2 + Y)
    (hnarrow : X + Y / 2 < 1)
    (hY_gt : (4 / 5 : ℝ) < Y)
    (hX_lt : X < (3 / 5 : ℝ))
    (hξ_nonneg : 0 ≤ ξ)
    (hξ_X_lower : (1 / 2 : ℝ) ≤ ξ + X)
    (hν_lower : max 0 (Y - 1) ≤ ν)
    (hν_upper : ν ≤ Y - (1 / 2 : ℝ))
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hfull :
      (1 / 2 : ℝ) + (|c * s - a * r| + (a * s + c * r)) / 2 ≤
        a * X + c * Y)
    (hoblique_clear :
      (1 / 2 : ℝ) - (c * X - a * Y) ≤ c * ξ + a * ν)
    (hcorner_clear : (1 / 2 : ℝ) ≤ r * ξ + s * ν) :
    1 ≤ ((1 / 2 : ℝ) + ν) * X + ((1 / 2 : ℝ) + ξ) * Y := by
  by_cases hq_nonpos : c * X - a * Y ≤ 0
  · exact wrongHalf_ordered_oblique_contact_area_lower_q_nonpos
      X Y ξ ν a c r s hX_nonneg hY_nonneg hunit_dist hendpoint hξ_nonneg
      hξ_X_lower hν_lower hν_upper ha0 hac hunit hr0 hs0 hunit_rs hfull
      hoblique_clear hcorner_clear hq_nonpos
  · have hq_pos : 0 < c * X - a * Y := lt_of_not_ge hq_nonpos
    by_cases hbranch : s * Y ≤ r * X
    · exact wrongHalf_ordered_oblique_contact_area_lower_o1_branch
        X Y ξ ν a c r s hX_nonneg hY_nonneg hunit_dist hendpoint hnarrow
        hY_gt hX_lt hξ_nonneg hξ_X_lower hν_lower hν_upper ha0 hac hunit
        hr0 hs0 hunit_rs hfull hoblique_clear hcorner_clear hq_pos hbranch
    · have hbranch' : r * X ≤ s * Y := by linarith
      exact wrongHalf_ordered_oblique_contact_area_lower_o2_branch
        X Y ξ ν a c r s hX_nonneg hY_nonneg hunit_dist hendpoint hnarrow
        hY_gt hX_lt hξ_nonneg hξ_X_lower hν_lower hν_upper ha0 hac hunit
        hr0 hs0 hunit_rs hfull hoblique_clear hcorner_clear hq_pos hbranch'

end CenterAreaLemma
