import Mathlib

noncomputable section

namespace CenterAreaLemma.Reciprocal

/-- The piecewise rational factor occurring in the cyclic-owner case. -/
def cyclicFactor (q : ℝ) : ℝ :=
  (1 + q) * max 1 q / (1 + q ^ 2)

/-- Sine in the positive half-angle cotangent coordinate `q = cot (γ / 2)`. -/
def halfAngleSine (q : ℝ) : ℝ :=
  2 * q / (1 + q ^ 2)

private lemma cyclicFactor_mul_of_cot_relation
    {u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v)
    (hrel : u * v + v * w + w * u = 1) :
    cyclicFactor u * (u + w) = (1 + u) * max 1 u / (u + v) := by
  have huv : 0 < u + v := by positivity
  have hsq : 0 < 1 + u ^ 2 := by positivity
  have hid : (u + w) * (u + v) = 1 + u ^ 2 := by
    nlinarith [hrel]
  rw [cyclicFactor]
  field_simp [ne_of_gt huv, ne_of_gt hsq]
  nlinarith

private lemma halfAngleSine_mul_of_cot_relation
    {u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v)
    (hrel : u * v + v * w + w * u = 1) :
    halfAngleSine u * (u + w) = 2 * u / (u + v) := by
  have huv : 0 < u + v := by positivity
  have hsq : 0 < 1 + u ^ 2 := by positivity
  have hid : (u + w) * (u + v) = 1 + u ^ 2 := by
    nlinarith [hrel]
  rw [halfAngleSine]
  field_simp [ne_of_gt huv, ne_of_gt hsq]
  nlinarith

private lemma halfAngleSine_pair_sum
    {u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v)
    (hrel : u * v + v * w + w * u = 1) :
    halfAngleSine u * (u + w) + halfAngleSine v * (v + w) = 2 := by
  have hu_term := halfAngleSine_mul_of_cot_relation hu hv hrel
  have hv_term := halfAngleSine_mul_of_cot_relation
    (u := v) (v := u) (w := w) hv hu (by nlinarith [hrel])
  rw [hu_term, hv_term]
  have huv : 0 < u + v := by positivity
  field_simp [ne_of_gt huv]
  ring

private lemma engel_three
    {a b c x y z : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (a + b + c) ^ 2 / (a * x + b * y + c * z) ≤
      a / x + b / y + c / z := by
  let f : Fin 3 → ℝ := ![a, b, c]
  let g : Fin 3 → ℝ := ![a * x, b * y, c * z]
  have hg : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 < g i := by
    intro i _
    fin_cases i <;> simp [g] <;> positivity
  have h := Finset.sq_sum_div_le_sum_sq_div
    (R := ℝ) (Finset.univ : Finset (Fin 3)) f hg
  have ha_cancel : a ^ 2 / (a * x) = a / x := by
    field_simp [ne_of_gt ha, ne_of_gt hx]
  have hb_cancel : b ^ 2 / (b * y) = b / y := by
    field_simp [ne_of_gt hb, ne_of_gt hy]
  have hc_cancel : c ^ 2 / (c * z) = c / z := by
    field_simp [ne_of_gt hc, ne_of_gt hz]
  simpa [f, g, Fin.sum_univ_three, ha_cancel, hb_cancel, hc_cancel] using h

private lemma cyclic_small_boundary_first
    {u v w : ℝ}
    (hv : 0 < v) (hw : 0 < w)
    (hrel : u * v + v * w + w * u = 1)
    (hu_one : u = 1) :
    4 ≤ (1 + u) / (u + v) + (1 + v) / (v + w) + (1 + w) / (w + u) := by
  subst u
  have h1v : 0 < 1 + v := by positivity
  have hvw : 0 < v + w := by positivity
  have hw1 : 0 < w + 1 := by positivity
  have hrest : 1 - v - w = v * w := by
    nlinarith [hrel]
  have hpoly :
      3 * ((1 + v) * (v + w)) ≤ 2 * (v + w) + (1 + v) ^ 2 := by
    have hid :
        2 * (v + w) + (1 + v) ^ 2 - 3 * ((1 + v) * (v + w)) =
          2 * v * (1 - v - w) := by
      nlinarith [hrel]
    have hnonneg : 0 ≤ 2 * v * (1 - v - w) := by
      rw [hrest]
      positivity
    nlinarith [hid]
  have htwo : 3 ≤ 2 / (1 + v) + (1 + v) / (v + w) := by
    rw [← div_le_div_iff_of_pos_right (mul_pos h1v hvw)]
    field_simp [ne_of_gt h1v, ne_of_gt hvw]
    nlinarith
  have hlast : (1 + w) / (w + 1) = 1 := by
    field_simp [ne_of_gt hw1]
    ring
  rw [hlast]
  nlinarith

private lemma cyclic_small_rational_sum_ge_four
    {u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hu_le : u ≤ 1) (hv_le : v ≤ 1) (hw_le : w ≤ 1)
    (hrel : u * v + v * w + w * u = 1) :
    4 ≤ (1 + u) / (u + v) + (1 + v) / (v + w) + (1 + w) / (w + u) := by
  by_cases hu_one : u = 1
  · exact cyclic_small_boundary_first hv hw hrel hu_one
  by_cases hv_one : v = 1
  · have h := cyclic_small_boundary_first hw hu
      (u := v) (v := w) (w := u) (by nlinarith [hrel]) hv_one
    simpa [add_comm, add_left_comm, add_assoc] using h
  by_cases hw_one : w = 1
  · have h := cyclic_small_boundary_first hu hv
      (u := w) (v := u) (w := v) (by nlinarith [hrel]) hw_one
    simpa [add_comm, add_left_comm, add_assoc] using h
  let U : ℝ := 1 - u
  let V : ℝ := 1 - v
  let W : ℝ := 1 - w
  let T : ℝ := U + V + W
  have hU : 0 < U := by
    dsimp [U]
    exact sub_pos.mpr (lt_of_le_of_ne hu_le hu_one)
  have hV : 0 < V := by
    dsimp [V]
    exact sub_pos.mpr (lt_of_le_of_ne hv_le hv_one)
  have hW : 0 < W := by
    dsimp [W]
    exact sub_pos.mpr (lt_of_le_of_ne hw_le hw_one)
  have huv : 0 < u + v := by positivity
  have hvw : 0 < v + w := by positivity
  have hwu : 0 < w + u := by positivity
  have hweighted_pos :
      0 < V * (u + v) + W * (v + w) + U * (w + u) := by
    positivity
  have hUV : U * V + V * W + W * U = 2 * (T - 1) := by
    dsimp [U, V, W, T]
    nlinarith [hrel]
  have hweighted :
      V * (u + v) + W * (v + w) + U * (w + u) = 4 * T - T ^ 2 - 2 := by
    dsimp [U, V, W, T] at hUV ⊢
    nlinarith [hUV]
  have hweighted_le :
      V * (u + v) + W * (v + w) + U * (w + u) ≤ T ^ 2 := by
    rw [hweighted]
    nlinarith [sq_nonneg (T - 1)]
  have hratio :
      1 ≤ T ^ 2 / (V * (u + v) + W * (v + w) + U * (w + u)) := by
    rw [le_div_iff₀ hweighted_pos]
    simpa using hweighted_le
  have hengel :
      T ^ 2 / (V * (u + v) + W * (v + w) + U * (w + u)) ≤
        V / (u + v) + W / (v + w) + U / (w + u) := by
    have h := engel_three hV hW hU huv hvw hwu
    dsimp [T]
    convert h using 1
    all_goals ring
  have hexcess : 1 ≤ V / (u + v) + W / (v + w) + U / (w + u) :=
    le_trans hratio hengel
  have hfirst : (1 + u) / (u + v) = 1 + V / (u + v) := by
    dsimp [V]
    field_simp [ne_of_gt huv]
    ring
  have hsecond : (1 + v) / (v + w) = 1 + W / (v + w) := by
    dsimp [W]
    field_simp [ne_of_gt hvw]
    ring
  have hthird : (1 + w) / (w + u) = 1 + U / (w + u) := by
    dsimp [U]
    field_simp [ne_of_gt hwu]
    ring
  rw [hfirst, hsecond, hthird]
  linarith

private lemma other_lt_one_of_cot_relation_of_gt_one
    {u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hu_large : 1 < u)
    (hrel : u * v + v * w + w * u = 1) :
    v < 1 := by
  by_contra hnot
  have hv_ge : 1 ≤ v := le_of_not_gt hnot
  have huv_ge : u ≤ u * v := by
    simpa using mul_le_mul_of_nonneg_left hv_ge (le_of_lt hu)
  have huv_gt : 1 < u * v := lt_of_lt_of_le hu_large huv_ge
  nlinarith [mul_pos hv hw, mul_pos hw hu]

private lemma cyclic_large_rational_sum_ge_four
    {u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hu_large : 1 < u)
    (hrel : u * v + v * w + w * u = 1) :
    4 ≤ u * (1 + u) / (u + v) + (1 + v) / (v + w) + (1 + w) / (w + u) := by
  have hv_small : v < 1 :=
    other_lt_one_of_cot_relation_of_gt_one hu hv hw hu_large hrel
  have hw_small : w < 1 :=
    other_lt_one_of_cot_relation_of_gt_one hu hw hv hu_large (by nlinarith [hrel])
  have huv : 0 < u + v := by positivity
  have hvw : 0 < v + w := by positivity
  have hwu : 0 < w + u := by positivity
  have h1v : 0 < 1 + v := by positivity
  have hu_gap : 0 < u - 1 := sub_pos.mpr hu_large
  have hv_gap : 0 < 1 - v := sub_pos.mpr hv_small
  have hu_term :
      u + (1 - v) / (1 + v) ≤ u * (1 + u) / (u + v) := by
    have hdiff :
        u * (1 + u) / (u + v) - (u + (1 - v) / (1 + v)) =
          (1 - v) * v * (u - 1) / ((u + v) * (1 + v)) := by
      field_simp [ne_of_gt huv, ne_of_gt h1v]
      ring
    rw [← sub_nonneg, hdiff]
    positivity
  have hw_term : 1 / u ≤ (1 + w) / (w + u) := by
    have hdiff :
        (1 + w) / (w + u) - 1 / u =
          w * (u - 1) / (u * (w + u)) := by
      field_simp [ne_of_gt hu, ne_of_gt hwu]
      ring
    rw [← sub_nonneg, hdiff]
    positivity
  have hvw_cross : (v + w) * (1 + v) < 1 + v ^ 2 := by
    have hpositive : 0 < (u - 1) * (v + w) := by positivity
    nlinarith [hrel]
  have hv_reciprocal :
      (1 + v) ^ 2 / (1 + v ^ 2) ≤ (1 + v) / (v + w) := by
    have hsq : 0 < 1 + v ^ 2 := by positivity
    rw [div_le_div_iff₀ hsq hvw]
    calc
      (1 + v) ^ 2 * (v + w) = (1 + v) * ((v + w) * (1 + v)) := by ring
      _ ≤ (1 + v) * (1 + v ^ 2) :=
        mul_le_mul_of_nonneg_left (le_of_lt hvw_cross) (le_of_lt h1v)
  have hv_base :
      2 ≤ (1 + v) ^ 2 / (1 + v ^ 2) + (1 - v) / (1 + v) := by
    have hsq : 0 < 1 + v ^ 2 := by positivity
    have hdiff :
        (1 + v) ^ 2 / (1 + v ^ 2) + (1 - v) / (1 + v) - 2 =
          2 * v ^ 2 * (1 - v) / ((1 + v ^ 2) * (1 + v)) := by
      field_simp [ne_of_gt hsq, ne_of_gt h1v]
      ring
    rw [← sub_nonneg, hdiff]
    positivity
  have hv_terms :
      2 ≤ (1 + v) / (v + w) + (1 - v) / (1 + v) := by
    linarith
  have hu_reciprocal : 2 ≤ u + 1 / u := by
    have hdiff : u + 1 / u - 2 = (u - 1) ^ 2 / u := by
      field_simp [ne_of_gt hu]
      ring
    rw [← sub_nonneg, hdiff]
    positivity
  linarith

/--
The scalar inequality that closes the cyclic-owner case of the reciprocal-force
proof. The relation `u * v + v * w + w * u = 1` is the cotangent addition
formula for three positive half-angle cotangents whose angles sum to `2π`.
-/
theorem cyclic_factor_sum_ge_four
    {u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hrel : u * v + v * w + w * u = 1) :
    4 ≤ cyclicFactor u * (u + w) + cyclicFactor v * (u + v) +
      cyclicFactor w * (v + w) := by
  have hu_term := cyclicFactor_mul_of_cot_relation hu hv hrel
  have hv_term :
      cyclicFactor v * (u + v) = (1 + v) * max 1 v / (v + w) := by
    simpa only [add_comm] using cyclicFactor_mul_of_cot_relation
      (u := v) (v := w) (w := u) hv hw (by nlinarith [hrel])
  have hw_term :
      cyclicFactor w * (v + w) = (1 + w) * max 1 w / (w + u) := by
    simpa only [add_comm] using cyclicFactor_mul_of_cot_relation
      (u := w) (v := u) (w := v) hw hu (by nlinarith [hrel])
  rw [hu_term, hv_term, hw_term]
  by_cases hu_large : 1 < u
  · have hv_small : v < 1 :=
      other_lt_one_of_cot_relation_of_gt_one hu hv hw hu_large hrel
    have hw_small : w < 1 :=
      other_lt_one_of_cot_relation_of_gt_one hu hw hv hu_large (by nlinarith [hrel])
    have hlarge := cyclic_large_rational_sum_ge_four hu hv hw hu_large hrel
    simpa [max_eq_right (le_of_lt hu_large), max_eq_left (le_of_lt hv_small),
      max_eq_left (le_of_lt hw_small), mul_comm] using hlarge
  · have hu_small : u ≤ 1 := le_of_not_gt hu_large
    by_cases hv_large : 1 < v
    · have hw_small : w < 1 :=
        other_lt_one_of_cot_relation_of_gt_one hv hw hu hv_large (by nlinarith [hrel])
      have hlarge := cyclic_large_rational_sum_ge_four hv hw hu hv_large (by nlinarith [hrel])
      simpa [max_eq_left hu_small, max_eq_right (le_of_lt hv_large),
        max_eq_left (le_of_lt hw_small), mul_comm, add_comm, add_left_comm, add_assoc] using hlarge
    · have hv_small : v ≤ 1 := le_of_not_gt hv_large
      by_cases hw_large : 1 < w
      · have hlarge := cyclic_large_rational_sum_ge_four hw hu hv hw_large (by nlinarith [hrel])
        simpa [max_eq_left hu_small, max_eq_left hv_small,
          max_eq_right (le_of_lt hw_large), mul_comm, add_comm, add_left_comm, add_assoc] using hlarge
      · have hw_small : w ≤ 1 := le_of_not_gt hw_large
        simpa [max_eq_left hu_small, max_eq_left hv_small, max_eq_left hw_small] using
          cyclic_small_rational_sum_ge_four hu hv hw hu_small hv_small hw_small hrel

/-- The cyclic scalar bound, packaged in the form used after solving the sine system. -/
theorem cyclic_lambda_sum_ge_two
    {u v w l1 l2 l3 : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hrel : u * v + v * w + w * u = 1)
    (hsum :
      2 * (l1 + l2 + l3) =
        cyclicFactor u * (u + w) + cyclicFactor v * (u + v) +
          cyclicFactor w * (v + w)) :
    2 ≤ l1 + l2 + l3 := by
  have hfour := cyclic_factor_sum_ge_four hu hv hw hrel
  nlinarith

/--
The identity obtained by inverting the cyclic sine system. This version proves
the identity directly from the three equations, avoiding a separate matrix
inverse in later geometric assembly.
-/
theorem cyclic_sum_identity_of_sine_system
    {u v w H1 H2 H3 l1 l2 l3 : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hrel : u * v + v * w + w * u = 1)
    (hH1 : H1 = l2 * halfAngleSine u + l3 * halfAngleSine w)
    (hH2 : H2 = l3 * halfAngleSine v + l1 * halfAngleSine u)
    (hH3 : H3 = l1 * halfAngleSine w + l2 * halfAngleSine v) :
    2 * (l1 + l2 + l3) =
      H1 * (u + w) + H2 * (u + v) + H3 * (v + w) := by
  have hl1 := halfAngleSine_pair_sum
    (u := u) (v := w) (w := v) hu hw (by nlinarith [hrel])
  have hl2 := halfAngleSine_pair_sum
    (u := u) (v := v) (w := w) hu hv hrel
  have hl3 := halfAngleSine_pair_sum
    (u := w) (v := v) (w := u) hw hv (by nlinarith [hrel])
  rw [hH1, hH2, hH3]
  calc
    2 * (l1 + l2 + l3) =
        l1 * (halfAngleSine u * (u + v) + halfAngleSine w * (w + v)) +
        l2 * (halfAngleSine u * (u + w) + halfAngleSine v * (v + w)) +
        l3 * (halfAngleSine w * (w + u) + halfAngleSine v * (v + u)) := by
          rw [hl1, hl2, hl3]
          ring
    _ = (l2 * halfAngleSine u + l3 * halfAngleSine w) * (u + w) +
        (l3 * halfAngleSine v + l1 * halfAngleSine u) * (u + v) +
        (l1 * halfAngleSine w + l2 * halfAngleSine v) * (v + w) := by
          ring

/-- The complete scalar conclusion of the cyclic sine-system branch. -/
theorem cyclic_lambda_sum_ge_two_of_sine_system
    {u v w l1 l2 l3 : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hrel : u * v + v * w + w * u = 1)
    (hH1 : cyclicFactor u = l2 * halfAngleSine u + l3 * halfAngleSine w)
    (hH2 : cyclicFactor v = l3 * halfAngleSine v + l1 * halfAngleSine u)
    (hH3 : cyclicFactor w = l1 * halfAngleSine w + l2 * halfAngleSine v) :
    2 ≤ l1 + l2 + l3 := by
  apply cyclic_lambda_sum_ge_two hu hv hw hrel
  exact cyclic_sum_identity_of_sine_system hu hv hw hrel hH1 hH2 hH3

end CenterAreaLemma.Reciprocal
