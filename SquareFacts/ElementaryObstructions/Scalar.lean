import Mathlib

namespace SquareFacts

namespace ElementaryObstructions

private lemma four_mul_mul_le_sq_add_mul (a b u v : ℝ) :
    4 * a * b * (u * v) ≤ (a * u + b * v) ^ 2 := by
  nlinarith [sq_nonneg (a * u - b * v)]

/--
Two-dimensional endpoint lemma for the compact corner calculation.

Inside the first-quadrant disk `X ^ 2 + Y ^ 2 <= 2`, if a nonnegative unit
weight `(α, β)` sees the displacement `(X, Y)` at least as far as it sees
`(1, 1)`, then the elementary corner expression is already at least `1`.

Equivalently, the weighted hypothesis rules out `X < 1` and `Y < 1`, while the
disk bound prevents both coordinates from crossing `1` in the wrong direction.
-/
lemma one_le_x_add_y_sub_mul_of_weighted_unit_sum
    {α β X Y : ℝ}
    (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β)
    (hunit : α ^ 2 + β ^ 2 = 1)
    (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hweighted : α + β ≤ α * X + β * Y)
    (hdisk : X ^ 2 + Y ^ 2 ≤ 2) :
    1 ≤ X + Y - X * Y := by
  have hnot_both_lt : ¬ (X < 1 ∧ Y < 1) := by
    intro hlt
    have hlt_strict : α * X + β * Y < α + β := by
      have hdrop :
          α + β - (α * X + β * Y) = α * (1 - X) + β * (1 - Y) := by
        ring
      have hdiff_pos : 0 < α * (1 - X) + β * (1 - Y) := by
        by_cases hα_ne : α = 0
        · subst α
          have hβ_pos : 0 < β := by nlinarith
          have hterm_pos : 0 < β * (1 - Y) :=
            mul_pos hβ_pos (by linarith)
          nlinarith
        · have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hα_ne)
          have hterm_pos : 0 < α * (1 - X) :=
            mul_pos hα_pos (by linarith)
          have hterm_nonneg : 0 ≤ β * (1 - Y) :=
            mul_nonneg hβ0 (by linarith)
          nlinarith
      linarith
    linarith
  by_cases hX_lt : X < 1
  · have hY_ge : 1 ≤ Y := by
      by_contra hnot
      exact hnot_both_lt ⟨hX_lt, lt_of_not_ge hnot⟩
    have hcorner : 0 ≤ (1 - X) * (Y - 1) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  · have hX_ge : 1 ≤ X := le_of_not_gt hX_lt
    have hY_le : Y ≤ 1 := by
      have hX_sq_ge : 1 ≤ X ^ 2 := by
        have hsq : (1 : ℝ) ^ 2 ≤ X ^ 2 :=
          (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hX).2 hX_ge
        nlinarith
      have hY_sq_le' : Y ^ 2 ≤ (1 : ℝ) ^ 2 := by nlinarith
      exact (sq_le_sq₀ hY (by norm_num : (0 : ℝ) ≤ 1)).1 hY_sq_le'
    have hcorner : 0 ≤ (X - 1) * (1 - Y) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith

/--
Weighted endpoint form with larger corner supports.

If the two side-support coefficients `K` and `H` are at least `1`, the preceding
endpoint lemma immediately upgrades `X + Y - X * Y >= 1` to the determinant
lower bound used in the adjacent-corner branch.
-/
lemma weighted_unit_sum_cornerSupport_det_ge_one
    {α β H K X Y : ℝ}
    (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β)
    (hunit : α ^ 2 + β ^ 2 = 1)
    (hH : 1 ≤ H) (hK : 1 ≤ K)
    (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hweighted : α + β ≤ α * X + β * Y)
    (hdisk : X ^ 2 + Y ^ 2 ≤ 2) :
    1 ≤ K * X + H * Y - X * Y := by
  have hbase : 1 ≤ X + Y - X * Y :=
    one_le_x_add_y_sub_mul_of_weighted_unit_sum
      hα0 hβ0 hunit hX hY hweighted hdisk
  have hKextra : 0 ≤ (K - 1) * X := mul_nonneg (by linarith) hX
  have hHextra : 0 ≤ (H - 1) * Y := mul_nonneg (by linarith) hY
  have hrewrite :
      K * X + H * Y - X * Y =
        (X + Y - X * Y) + (K - 1) * X + (H - 1) * Y := by
    ring
  rw [hrewrite]
  nlinarith

/--
Negative-threshold form of the compact corner calculation.

If the support value `S` is already at least `α * H + β * K`, determinant
failure is impossible: under determinant failure the displacement is forced
strictly inside the corner box, so
`α * (H - X) + β * (K - Y)` is positive, contradicting
`S <= α * X + β * Y`.
-/
lemma cornerSupport_det_ge_one_of_weighted_threshold_nonpos
    {α β H K S X Y : ℝ}
    (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β)
    (hunit : α ^ 2 + β ^ 2 = 1)
    (hH : 1 ≤ H) (hK : 1 ≤ K)
    (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hsep : S ≤ α * X + β * Y)
    (hthreshold_nonpos : α * H + β * K - S ≤ 0)
    (hdisk : X ^ 2 + Y ^ 2 ≤ 2) :
    1 ≤ K * X + H * Y - X * Y := by
  by_contra hnot
  have hFlt : K * X + H * Y - X * Y < 1 := lt_of_not_ge hnot
  have hrewrite :
      K * X + H * Y - X * Y =
        (X + Y - X * Y) + (K - 1) * X + (H - 1) * Y := by
    ring
  have hXlt : X < 1 := by
    by_contra hnotX
    have hXge : 1 ≤ X := le_of_not_gt hnotX
    have hYle : Y ≤ 1 := by
      have hXsq_ge : 1 ≤ X ^ 2 := by
        have hsq : (1 : ℝ) ^ 2 ≤ X ^ 2 :=
          (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hX).2 hXge
        nlinarith
      have hYsq_le : Y ^ 2 ≤ (1 : ℝ) ^ 2 := by nlinarith
      exact (sq_le_sq₀ hY (by norm_num : (0 : ℝ) ≤ 1)).1 hYsq_le
    have hbase : 1 ≤ X + Y - X * Y := by
      have hcorner : 0 ≤ (X - 1) * (1 - Y) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    have hFge : 1 ≤ K * X + H * Y - X * Y := by
      rw [hrewrite]
      nlinarith [mul_nonneg (by linarith : 0 ≤ K - 1) hX,
        mul_nonneg (by linarith : 0 ≤ H - 1) hY]
    linarith
  have hYlt : Y < 1 := by
    by_contra hnotY
    have hYge : 1 ≤ Y := le_of_not_gt hnotY
    have hbase : 1 ≤ X + Y - X * Y := by
      have hcorner : 0 ≤ (1 - X) * (Y - 1) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    have hFge : 1 ≤ K * X + H * Y - X * Y := by
      rw [hrewrite]
      nlinarith [mul_nonneg (by linarith : 0 ≤ K - 1) hX,
        mul_nonneg (by linarith : 0 ≤ H - 1) hY]
    linarith
  let ML : ℝ := α * (H - X) + β * (K - Y)
  let MS : ℝ := α * H + β * K - S
  have hHX_pos : 0 < H - X := by linarith
  have hKY_pos : 0 < K - Y := by linarith
  have hML_le_MS : ML ≤ MS := by
    dsimp [ML, MS]
    nlinarith
  have hML_pos : 0 < ML := by
    by_cases hα_zero : α = 0
    · subst α
      have hβ_ne : β ≠ 0 := by
        intro hβ_zero
        nlinarith
      have hβ_pos : 0 < β := lt_of_le_of_ne hβ0 (Ne.symm hβ_ne)
      have hterm_pos : 0 < β * (K - Y) := mul_pos hβ_pos hKY_pos
      have hML_eq : ML = β * (K - Y) := by
        dsimp [ML]
        ring
      simpa [hML_eq] using hterm_pos
    · have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hα_zero)
      have hterm_pos : 0 < α * (H - X) := mul_pos hα_pos hHX_pos
      have hterm_nonneg : 0 ≤ β * (K - Y) :=
        mul_nonneg hβ0 (le_of_lt hKY_pos)
      have hML_pos' : 0 < α * (H - X) + β * (K - Y) := by nlinarith
      simpa [ML] using hML_pos'
  have hMS_nonpos : MS ≤ 0 := by
    simpa [MS] using hthreshold_nonpos
  linarith

/--
Sharp weighted-threshold form of the compact corner calculation.

For fixed side-support coefficients `H, K >= 1`, the sublevel
`K * X + H * Y - X * Y < 1` is the region below the hyperbola
`(H - X) * (K - Y) = H * K - 1`.  This lemma packages the resulting linear
optimization certificate: if the available support value `S` is at least the
quadratic threshold
`α * H + β * K - 2 * sqrt (α * β * (H * K - 1))`, expressed without square
roots as the displayed squared inequality, then any displacement satisfying
`S <= α * X + β * Y` already has determinant expression at least `1`.
-/
lemma cornerSupport_det_ge_one_of_weighted_quadratic_threshold
    {α β H K S X Y : ℝ}
    (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β)
    (hunit : α ^ 2 + β ^ 2 = 1)
    (hH : 1 ≤ H) (hK : 1 ≤ K)
    (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hsep : S ≤ α * X + β * Y)
    (hthreshold_sq :
      (α * H + β * K - S) ^ 2 ≤ 4 * α * β * (H * K - 1))
    (hdisk : X ^ 2 + Y ^ 2 ≤ 2) :
    1 ≤ K * X + H * Y - X * Y := by
  by_contra hnot
  have hFlt : K * X + H * Y - X * Y < 1 := lt_of_not_ge hnot
  have hrewrite :
      K * X + H * Y - X * Y =
        (X + Y - X * Y) + (K - 1) * X + (H - 1) * Y := by
    ring
  have hXlt : X < 1 := by
    by_contra hnotX
    have hXge : 1 ≤ X := le_of_not_gt hnotX
    have hYle : Y ≤ 1 := by
      have hXsq_ge : 1 ≤ X ^ 2 := by
        have hsq : (1 : ℝ) ^ 2 ≤ X ^ 2 :=
          (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hX).2 hXge
        nlinarith
      have hYsq_le : Y ^ 2 ≤ (1 : ℝ) ^ 2 := by nlinarith
      exact (sq_le_sq₀ hY (by norm_num : (0 : ℝ) ≤ 1)).1 hYsq_le
    have hbase : 1 ≤ X + Y - X * Y := by
      have hcorner : 0 ≤ (X - 1) * (1 - Y) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    have hFge : 1 ≤ K * X + H * Y - X * Y := by
      rw [hrewrite]
      nlinarith [mul_nonneg (by linarith : 0 ≤ K - 1) hX,
        mul_nonneg (by linarith : 0 ≤ H - 1) hY]
    linarith
  have hYlt : Y < 1 := by
    by_contra hnotY
    have hYge : 1 ≤ Y := le_of_not_gt hnotY
    have hbase : 1 ≤ X + Y - X * Y := by
      have hcorner : 0 ≤ (1 - X) * (Y - 1) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    have hFge : 1 ≤ K * X + H * Y - X * Y := by
      rw [hrewrite]
      nlinarith [mul_nonneg (by linarith : 0 ≤ K - 1) hX,
        mul_nonneg (by linarith : 0 ≤ H - 1) hY]
    linarith
  let ML : ℝ := α * (H - X) + β * (K - Y)
  let MS : ℝ := α * H + β * K - S
  have hHX_pos : 0 < H - X := by linarith
  have hKY_pos : 0 < K - Y := by linarith
  have hML_nonneg : 0 ≤ ML := by
    dsimp [ML]
    positivity
  have hML_le_MS : ML ≤ MS := by
    dsimp [ML, MS]
    nlinarith
  by_cases hMS_nonneg : 0 ≤ MS
  · have hML_sq_le_MS_sq : ML ^ 2 ≤ MS ^ 2 :=
      (sq_le_sq₀ hML_nonneg hMS_nonneg).2 hML_le_MS
    have hMS_sq_threshold : MS ^ 2 ≤ 4 * α * β * (H * K - 1) := by
      simpa [MS] using hthreshold_sq
    have huv_gt : H * K - 1 < (H - X) * (K - Y) := by
      have hFexpr :
          K * X + H * Y - X * Y = H * K - (H - X) * (K - Y) := by
        ring
      nlinarith
    have hprod_nonneg : 0 ≤ α * β := mul_nonneg hα0 hβ0
    by_cases hprod_zero : α * β = 0
    · rcases eq_zero_or_eq_zero_of_mul_eq_zero hprod_zero with hα | hβ
      · subst α
        have hMS_sq_nonpos : MS ^ 2 ≤ 0 := by
          simpa using hMS_sq_threshold
        have hML_zero : ML = 0 := by
          have hML_sq_nonpos : ML ^ 2 ≤ 0 := le_trans hML_sq_le_MS_sq hMS_sq_nonpos
          have hs := sq_nonneg ML
          nlinarith
        have hβ_ne : β ≠ 0 := by
          intro hβ_zero
          nlinarith
        have hβ_pos : 0 < β := lt_of_le_of_ne hβ0 (Ne.symm hβ_ne)
        have hterm_pos : 0 < β * (K - Y) := mul_pos hβ_pos hKY_pos
        have hML_eq : ML = β * (K - Y) := by
          dsimp [ML]
          ring
        have hML_pos : 0 < ML := by
          simpa [hML_eq] using hterm_pos
        linarith
      · subst β
        have hMS_sq_nonpos : MS ^ 2 ≤ 0 := by
          simpa using hMS_sq_threshold
        have hML_zero : ML = 0 := by
          have hML_sq_nonpos : ML ^ 2 ≤ 0 := le_trans hML_sq_le_MS_sq hMS_sq_nonpos
          have hs := sq_nonneg ML
          nlinarith
        have hα_ne : α ≠ 0 := by
          intro hα_zero
          nlinarith
        have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hα_ne)
        have hterm_pos : 0 < α * (H - X) := mul_pos hα_pos hHX_pos
        have hML_eq : ML = α * (H - X) := by
          dsimp [ML]
          ring
        have hML_pos : 0 < ML := by
          simpa [hML_eq] using hterm_pos
        linarith
    · have hprod_pos : 0 < α * β := lt_of_le_of_ne hprod_nonneg (Ne.symm hprod_zero)
      have hcoef_pos : 0 < 4 * α * β := by
        have h : 0 < (4 : ℝ) * (α * β) := mul_pos (by norm_num) hprod_pos
        simpa [mul_assoc] using h
      have hmul_gt :
          4 * α * β * (H * K - 1) <
            4 * α * β * ((H - X) * (K - Y)) := by
        have h := mul_lt_mul_of_pos_left huv_gt hcoef_pos
        simpa [mul_assoc] using h
      have hAMGM :
          4 * α * β * ((H - X) * (K - Y)) ≤ ML ^ 2 := by
        simpa [ML, mul_assoc] using four_mul_mul_le_sq_add_mul α β (H - X) (K - Y)
      have hML_sq_threshold : ML ^ 2 ≤ 4 * α * β * (H * K - 1) :=
        le_trans hML_sq_le_MS_sq hMS_sq_threshold
      exact (not_lt_of_ge hML_sq_threshold) (lt_of_lt_of_le hmul_gt hAMGM)
  · have hMS_lt : MS < 0 := lt_of_not_ge hMS_nonneg
    linarith

/--
Disjunctive threshold form of the compact corner calculation.

This packages the two usable northwest endpoints: either the support value is
already at least the weighted corner value, or it satisfies the sharp quadratic
threshold for the determinant sublevel hyperbola.
-/
lemma cornerSupport_det_ge_one_of_weighted_threshold_disjunction
    {α β H K S X Y : ℝ}
    (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β)
    (hunit : α ^ 2 + β ^ 2 = 1)
    (hH : 1 ≤ H) (hK : 1 ≤ K)
    (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hsep : S ≤ α * X + β * Y)
    (hthreshold :
      α * H + β * K - S ≤ 0 ∨
        (α * H + β * K - S) ^ 2 ≤ 4 * α * β * (H * K - 1))
    (hdisk : X ^ 2 + Y ^ 2 ≤ 2) :
    1 ≤ K * X + H * Y - X * Y := by
  rcases hthreshold with hthreshold_nonpos | hthreshold_sq
  · exact cornerSupport_det_ge_one_of_weighted_threshold_nonpos
      hα0 hβ0 hunit hH hK hX hY hsep hthreshold_nonpos hdisk
  · exact cornerSupport_det_ge_one_of_weighted_quadratic_threshold
      hα0 hβ0 hunit hH hK hX hY hsep hthreshold_sq hdisk

/--
Concavity interpolation for the squared northwest threshold.

For fixed `A`, `B`, and `L`, the expression
`4 * t * L - (t * A + B) ^ 2` is a concave quadratic in `t`.  Hence the
squared threshold at an intermediate ratio follows from the two endpoint
thresholds.  This is the scalar bridge needed by the ratio/endpoint approach to
the remaining northwest support calculation.
-/
lemma concave_quadratic_threshold_of_endpoints
    {A B L l r t : ℝ}
    (hlr : l ≤ r) (hlt : l ≤ t) (htr : t ≤ r)
    (hl : (l * A + B) ^ 2 ≤ 4 * l * L)
    (hr : (r * A + B) ^ 2 ≤ 4 * r * L) :
    (t * A + B) ^ 2 ≤ 4 * t * L := by
  by_cases h_eq : l = r
  · subst r
    have ht : t = l := le_antisymm htr hlt
    subst t
    exact hl
  · have hlt_r : l < r := lt_of_le_of_ne hlr h_eq
    have hden_pos : 0 < r - l := by linarith
    let Q : ℝ → ℝ := fun x => 4 * x * L - (x * A + B) ^ 2
    have hQ_l : 0 ≤ Q l := by dsimp [Q]; nlinarith
    have hQ_r : 0 ≤ Q r := by dsimp [Q]; nlinarith
    have hmain : 0 ≤ (r - l) * Q t := by
      have hweights_nonneg :
          0 ≤ (r - t) * Q l + (t - l) * Q r := by
        exact add_nonneg
          (mul_nonneg (by linarith) hQ_l)
          (mul_nonneg (by linarith) hQ_r)
      have hidentity :
          (r - l) * Q t =
            (r - t) * Q l + (t - l) * Q r
              + A ^ 2 * (t - l) * (r - t) * (r - l) := by
        dsimp [Q]
        ring
      rw [hidentity]
      have hextra : 0 ≤ A ^ 2 * (t - l) * (r - t) * (r - l) := by
        exact mul_nonneg
          (mul_nonneg
            (mul_nonneg (sq_nonneg A) (by linarith))
            (by linarith))
          (by linarith)
      nlinarith
    have hQ_t : 0 ≤ Q t :=
      nonneg_of_mul_nonneg_left (by simpa [mul_comm] using hmain) hden_pos
    dsimp [Q] at hQ_t
    nlinarith

private lemma concave_quadratic_threshold_of_left_nonpos_right_endpoint
    {A B L l r t : ℝ}
    (hl0 : 0 ≤ l) (hlt : l ≤ t) (htr : t ≤ r)
    (hleft_nonpos : l * A + B ≤ 0)
    (htpos : 0 < t * A + B)
    (hright : (r * A + B) ^ 2 ≤ 4 * r * L) :
    (t * A + B) ^ 2 ≤ 4 * t * L := by
  have hlt_strict : l < t := by
    by_contra hnot
    have ht_le_l : t ≤ l := le_of_not_gt hnot
    have ht_eq : t = l := le_antisymm ht_le_l hlt
    subst t
    linarith
  have ht0 : 0 ≤ t := le_trans hl0 hlt
  have hrpos : 0 < r := by linarith
  have hApos : 0 < A := by
    have hdiff : 0 < (t - l) * A := by nlinarith
    nlinarith
  have hB_nonpos : B ≤ 0 := by
    nlinarith [mul_nonneg hl0 (le_of_lt hApos)]
  have hright_pos : 0 < r * A + B := by
    have hdiff_nonneg : 0 ≤ (r - t) * A :=
      mul_nonneg (sub_nonneg.mpr htr) (le_of_lt hApos)
    nlinarith
  have hnegB_le : -B ≤ t * A := by nlinarith
  have hnegB_nonneg : 0 ≤ -B := by linarith
  have htA_nonneg : 0 ≤ t * A := mul_nonneg ht0 (le_of_lt hApos)
  have hB_sq_le_tA_sq : B ^ 2 ≤ (t * A) ^ 2 := by
    have hsquare := (sq_le_sq₀ hnegB_nonneg htA_nonneg).2 hnegB_le
    nlinarith
  have ht_sq_le_rt : t ^ 2 ≤ r * t := by
    nlinarith [mul_nonneg ht0 (sub_nonneg.mpr htr)]
  have hB_sq_le : B ^ 2 ≤ A ^ 2 * r * t := by
    have hmul := mul_le_mul_of_nonneg_left ht_sq_le_rt (sq_nonneg A)
    nlinarith
  have hweighted :
      r * (t * A + B) ^ 2 ≤ t * (r * A + B) ^ 2 := by
    have hidentity :
        t * (r * A + B) ^ 2 - r * (t * A + B) ^ 2 =
          (r - t) * (A ^ 2 * r * t - B ^ 2) := by
      ring
    have hprod : 0 ≤ (r - t) * (A ^ 2 * r * t - B ^ 2) :=
      mul_nonneg (sub_nonneg.mpr htr) (sub_nonneg.mpr hB_sq_le)
    nlinarith
  have hright_mul :
      t * (r * A + B) ^ 2 ≤ t * (4 * r * L) :=
    mul_le_mul_of_nonneg_left hright ht0
  have hmain :
      r * (t * A + B) ^ 2 ≤ r * (4 * t * L) := by
    nlinarith
  exact le_of_mul_le_mul_left hmain hrpos

private lemma concave_quadratic_threshold_of_left_endpoint_right_nonpos
    {A B L l r t : ℝ}
    (hl0 : 0 ≤ l) (hlt : l ≤ t) (htr : t ≤ r)
    (hleft_pos : 0 < l * A + B)
    (hright_nonpos : r * A + B ≤ 0)
    (htpos : 0 < t * A + B)
    (hleft : (l * A + B) ^ 2 ≤ 4 * l * L) :
    (t * A + B) ^ 2 ≤ 4 * t * L := by
  have htr_strict : t < r := by
    by_contra hnot
    have hr_le_t : r ≤ t := le_of_not_gt hnot
    have hr_eq : r = t := le_antisymm hr_le_t htr
    subst r
    linarith
  have ht0 : 0 ≤ t := le_trans hl0 hlt
  have hlpos : 0 < l := by
    by_contra hnot
    have hl_nonpos : l ≤ 0 := le_of_not_gt hnot
    have hl_eq : l = 0 := le_antisymm hl_nonpos hl0
    subst l
    have hBpos : 0 < B := by simpa using hleft_pos
    have hsquare_pos : 0 < B ^ 2 := sq_pos_of_ne_zero (ne_of_gt hBpos)
    nlinarith
  have hAneg : A < 0 := by
    have hdiff : (r - t) * A < 0 := by nlinarith
    nlinarith
  have htA_nonpos : t * A ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos ht0 (le_of_lt hAneg)
  have hBpos : 0 < B := by nlinarith
  have hneg_tA_nonneg : 0 ≤ -(t * A) := by nlinarith
  have hneg_tA_le_B : -(t * A) ≤ B := by nlinarith
  have htA_sq_le_B_sq : (t * A) ^ 2 ≤ B ^ 2 := by
    have hsquare := (sq_le_sq₀ hneg_tA_nonneg (le_of_lt hBpos)).2 hneg_tA_le_B
    nlinarith
  have hlt_sq : A ^ 2 * l * t ≤ A ^ 2 * t ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hlt (mul_nonneg (sq_nonneg A) ht0)
    nlinarith
  have hlt_sq_le_B : A ^ 2 * l * t ≤ B ^ 2 := by
    nlinarith
  have hweighted :
      l * (t * A + B) ^ 2 ≤ t * (l * A + B) ^ 2 := by
    have hidentity :
        t * (l * A + B) ^ 2 - l * (t * A + B) ^ 2 =
          (t - l) * (B ^ 2 - A ^ 2 * l * t) := by
      ring
    have hprod : 0 ≤ (t - l) * (B ^ 2 - A ^ 2 * l * t) :=
      mul_nonneg (sub_nonneg.mpr hlt) (sub_nonneg.mpr hlt_sq_le_B)
    nlinarith
  have hleft_mul :
      t * (l * A + B) ^ 2 ≤ t * (4 * l * L) :=
    mul_le_mul_of_nonneg_left hleft ht0
  have hmain :
      l * (t * A + B) ^ 2 ≤ l * (4 * t * L) := by
    nlinarith
  exact le_of_mul_le_mul_left hmain hlpos

/--
Concavity interpolation on the positive part of a linear threshold.

For the reversed sign interval, the endpoint square inequalities are only true
when the corresponding endpoint threshold is positive.  If one endpoint
threshold is nonpositive, the zero of the linear threshold supplies the missing
concavity endpoint, where the squared part vanishes.
-/
lemma concave_quadratic_threshold_of_conditional_endpoints
    {A B L l r t : ℝ}
    (hl0 : 0 ≤ l) (hlr : l ≤ r) (hlt : l ≤ t) (htr : t ≤ r)
    (htpos : 0 < t * A + B)
    (hl : 0 < l * A + B → (l * A + B) ^ 2 ≤ 4 * l * L)
    (hr : 0 < r * A + B → (r * A + B) ^ 2 ≤ 4 * r * L) :
    (t * A + B) ^ 2 ≤ 4 * t * L := by
  by_cases hleft_pos : 0 < l * A + B
  · by_cases hright_pos : 0 < r * A + B
    · exact concave_quadratic_threshold_of_endpoints
        hlr hlt htr (hl hleft_pos) (hr hright_pos)
    · exact concave_quadratic_threshold_of_left_endpoint_right_nonpos
        hl0 hlt htr hleft_pos (le_of_not_gt hright_pos) htpos (hl hleft_pos)
  · by_cases hright_pos : 0 < r * A + B
    · exact concave_quadratic_threshold_of_left_nonpos_right_endpoint
        hl0 hlt htr (le_of_not_gt hleft_pos) htpos (hr hright_pos)
    · have hleft_nonpos : l * A + B ≤ 0 := le_of_not_gt hleft_pos
      have hright_nonpos : r * A + B ≤ 0 := le_of_not_gt hright_pos
      have hrl_pos : 0 < r - l := by
        by_contra hnot
        have hr_le_l : r ≤ l := by linarith
        have hr_eq : r = l := le_antisymm hr_le_l hlr
        have ht_eq : t = l := le_antisymm (le_trans htr (by linarith)) hlt
        subst t
        linarith
      have hinterp :
          (r - l) * (t * A + B) =
            (r - t) * (l * A + B) + (t - l) * (r * A + B) := by
        ring
      have hnonpos :
          (r - l) * (t * A + B) ≤ 0 := by
        rw [hinterp]
        exact add_nonpos
          (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr htr) hleft_nonpos)
          (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlt) hright_nonpos)
      nlinarith [mul_pos hrl_pos htpos]

/--
One-sided interpolation for a decreasing positive threshold.

If the linear threshold `t * A + B` has nonpositive slope, then the positive
part of the ray to the right of a checked endpoint ends at its zero.  The zero
has vanishing squared threshold, so concavity gives the whole positive ray.
-/
lemma concave_quadratic_threshold_of_left_endpoint_nonpos_slope
    {A B L l t : ℝ}
    (hl0 : 0 ≤ l) (hlt : l ≤ t) (hA : A ≤ 0) (hL0 : 0 ≤ L)
    (htpos : 0 < t * A + B)
    (hleft : (l * A + B) ^ 2 ≤ 4 * l * L) :
    (t * A + B) ^ 2 ≤ 4 * t * L := by
  by_cases hA_zero : A = 0
  · subst A
    have ht0 : 0 ≤ t := le_trans hl0 hlt
    have hmono : 4 * l * L ≤ 4 * t * L := by
      have h := mul_le_mul_of_nonneg_right hlt hL0
      nlinarith
    nlinarith
  · have hAneg : A < 0 := lt_of_le_of_ne hA hA_zero
    let r : ℝ := B / (-A)
    have hnegApos : 0 < -A := by linarith
    have ht0 : 0 ≤ t := le_trans hl0 hlt
    have htr : t ≤ r := by
      dsimp [r]
      rw [le_div_iff₀ hnegApos]
      nlinarith
    have hlr : l ≤ r := le_trans hlt htr
    have hr0 : 0 ≤ r := le_trans ht0 htr
    have hzero : r * A + B = 0 := by
      dsimp [r]
      field_simp [ne_of_gt hnegApos]
      ring
    have hright : (r * A + B) ^ 2 ≤ 4 * r * L := by
      rw [hzero]
      nlinarith [mul_nonneg hr0 hL0]
    exact concave_quadratic_threshold_of_endpoints
      hlr hlt htr hleft hright

/--
One-sided interpolation for an increasing positive threshold.

If the linear threshold `t * A + B` has positive slope and nonpositive value at
zero, then the positive part before a checked endpoint begins at its zero.
Concavity between that zero and the checked endpoint gives the whole positive
ray segment.
-/
lemma concave_quadratic_threshold_of_right_endpoint_pos_slope
    {A B L r t : ℝ}
    (htr : t ≤ r) (hA : 0 < A) (hB : B ≤ 0) (hL0 : 0 ≤ L)
    (htpos : 0 < t * A + B)
    (hright : (r * A + B) ^ 2 ≤ 4 * r * L) :
    (t * A + B) ^ 2 ≤ 4 * t * L := by
  let l : ℝ := (-B) / A
  have hl0 : 0 ≤ l := by
    dsimp [l]
    exact div_nonneg (by linarith) (le_of_lt hA)
  have hlt : l ≤ t := by
    dsimp [l]
    rw [div_le_iff₀ hA]
    nlinarith
  have hlr : l ≤ r := le_trans hlt htr
  have hzero : l * A + B = 0 := by
    dsimp [l]
    field_simp [ne_of_gt hA]
    ring
  have hleft : (l * A + B) ^ 2 ≤ 4 * l * L := by
    rw [hzero]
    nlinarith [mul_nonneg hl0 hL0]
  exact concave_quadratic_threshold_of_endpoints
    hlr hlt htr hleft hright

/--
Representative sign simplification for the northwest actual-support threshold.

When `β * s <= α * c` and `α * p <= β * q`, the positive threshold expression
is exactly the ratio-friendly numerator used in the remaining support proof.
-/
lemma actualSupport_threshold_expr_of_neg_pos_signs
    {α β c s p q : ℝ}
    (hB : β * s ≤ α * c)
    (hC : α * p ≤ β * q) :
    α * ((1 + c + s) / 2) + β * ((1 + p + q) / 2)
        - ((|β * s - α * c| + α * s + β * c) / 2
            + (|β * q - α * p| + α * q + β * p) / 2)
      =
        (α * (1 + p - q) + β * (1 - c + s)) / 2 := by
  have hBabs : |β * s - α * c| = α * c - β * s := by
    calc
      |β * s - α * c| = -(β * s - α * c) := abs_of_nonpos (by linarith)
      _ = α * c - β * s := by ring
  have hCabs : |β * q - α * p| = β * q - α * p :=
    abs_of_nonneg (by linarith)
  rw [hBabs, hCabs]
  ring

/--
Sign simplification for the northwest actual-support threshold when both
absolute values are on their nonpositive branches.
-/
lemma actualSupport_threshold_expr_of_neg_neg_signs
    {α β c s p q : ℝ}
    (hB : β * s ≤ α * c)
    (hC : β * q ≤ α * p) :
    α * ((1 + c + s) / 2) + β * ((1 + p + q) / 2)
        - ((|β * s - α * c| + α * s + β * c) / 2
            + (|β * q - α * p| + α * q + β * p) / 2)
      =
        (α * (1 - p - q) + β * (1 - c + s + 2 * q)) / 2 := by
  have hBabs : |β * s - α * c| = α * c - β * s := by
    calc
      |β * s - α * c| = -(β * s - α * c) := abs_of_nonpos (by linarith)
      _ = α * c - β * s := by ring
  have hCabs : |β * q - α * p| = α * p - β * q := by
    calc
      |β * q - α * p| = -(β * q - α * p) := abs_of_nonpos (by linarith)
      _ = α * p - β * q := by ring
  rw [hBabs, hCabs]
  ring

/--
Sign simplification for the northwest actual-support threshold when the first
absolute value is on its nonnegative branch and the second is on its
nonpositive branch.
-/
lemma actualSupport_threshold_expr_of_pos_neg_signs
    {α β c s p q : ℝ}
    (hB : α * c ≤ β * s)
    (hC : β * q ≤ α * p) :
    α * ((1 + c + s) / 2) + β * ((1 + p + q) / 2)
        - ((|β * s - α * c| + α * s + β * c) / 2
            + (|β * q - α * p| + α * q + β * p) / 2)
      =
        (α * (1 + 2 * c - p - q) + β * (1 - c - s + 2 * q)) / 2 := by
  have hBabs : |β * s - α * c| = β * s - α * c :=
    abs_of_nonneg (by linarith)
  have hCabs : |β * q - α * p| = α * p - β * q := by
    calc
      |β * q - α * p| = -(β * q - α * p) := abs_of_nonpos (by linarith)
      _ = α * p - β * q := by ring
  rw [hBabs, hCabs]
  ring

/--
Sign simplification for the northwest actual-support threshold when both
absolute values are on their nonnegative branches.
-/
lemma actualSupport_threshold_expr_of_pos_pos_signs
    {α β c s p q : ℝ}
    (hB : α * c ≤ β * s)
    (hC : α * p ≤ β * q) :
    α * ((1 + c + s) / 2) + β * ((1 + p + q) / 2)
        - ((|β * s - α * c| + α * s + β * c) / 2
            + (|β * q - α * p| + α * q + β * p) / 2)
      =
        (α * (1 + 2 * c + p - q) + β * (1 - c - s)) / 2 := by
  have hBabs : |β * s - α * c| = β * s - α * c :=
    abs_of_nonneg (by linarith)
  have hCabs : |β * q - α * p| = β * q - α * p :=
    abs_of_nonneg (by linarith)
  rw [hBabs, hCabs]
  ring

/--
Ratio bounds encoded by the representative northwest sign case.

Away from the zero-coordinate endpoint cases, the sign conditions
`β * s <= α * c` and `α * p <= β * q` say exactly that the separator ratio
`α / β` lies between the two orientation ratios `s / c` and `q / p`.
-/
lemma ratio_bounds_of_neg_pos_signs
    {α β c s p q : ℝ}
    (hβpos : 0 < β) (hcpos : 0 < c) (hppos : 0 < p)
    (hB : β * s ≤ α * c)
    (hC : α * p ≤ β * q) :
    s / c ≤ α / β ∧ α / β ≤ q / p := by
  constructor
  · rw [div_le_div_iff₀ hcpos hβpos]
    nlinarith
  · rw [div_le_div_iff₀ hβpos hppos]
    nlinarith

/--
Ratio lower bounds encoded by the double-negative northwest sign case.
-/
lemma ratio_bounds_of_neg_neg_signs
    {α β c s p q : ℝ}
    (hβpos : 0 < β) (hcpos : 0 < c) (hppos : 0 < p)
    (hB : β * s ≤ α * c)
    (hC : β * q ≤ α * p) :
    s / c ≤ α / β ∧ q / p ≤ α / β := by
  constructor
  · rw [div_le_div_iff₀ hcpos hβpos]
    nlinarith
  · rw [div_le_div_iff₀ hppos hβpos]
    nlinarith

/--
Ratio interval encoded by the reversed representative northwest sign case.

Here the separator ratio lies between the same two orientation ratios, but in
the opposite order from `ratio_bounds_of_neg_pos_signs`.
-/
lemma ratio_bounds_of_pos_neg_signs
    {α β c s p q : ℝ}
    (hβpos : 0 < β) (hcpos : 0 < c) (hppos : 0 < p)
    (hB : α * c ≤ β * s)
    (hC : β * q ≤ α * p) :
    q / p ≤ α / β ∧ α / β ≤ s / c := by
  constructor
  · rw [div_le_div_iff₀ hppos hβpos]
    nlinarith
  · rw [div_le_div_iff₀ hβpos hcpos]
    nlinarith

/--
Ratio upper bounds encoded by the double-positive northwest sign case.
-/
lemma ratio_bounds_of_pos_pos_signs
    {α β c s p q : ℝ}
    (hβpos : 0 < β) (hcpos : 0 < c) (hppos : 0 < p)
    (hB : α * c ≤ β * s)
    (hC : α * p ≤ β * q) :
    α / β ≤ s / c ∧ α / β ≤ q / p := by
  constructor
  · rw [div_le_div_iff₀ hβpos hcpos]
    nlinarith
  · rw [div_le_div_iff₀ hβpos hppos]
    nlinarith

/--
The representative northwest sign interval forces the corresponding
first-quadrant orientation cross-order.
-/
lemma orientation_cross_le_of_neg_pos_signs
    {α β c s p q : ℝ}
    (hβpos : 0 < β) (hcpos : 0 < c) (hppos : 0 < p)
    (hB : β * s ≤ α * c)
    (hC : α * p ≤ β * q) :
    p * s ≤ q * c := by
  have hratio := ratio_bounds_of_neg_pos_signs
    (α := α) (β := β) (c := c) (s := s) (p := p) (q := q)
    hβpos hcpos hppos hB hC
  have hratio_cross : s / c ≤ q / p := le_trans hratio.1 hratio.2
  rw [div_le_div_iff₀ hcpos hppos] at hratio_cross
  simpa [mul_comm, mul_left_comm, mul_assoc] using hratio_cross

/--
The reversed northwest sign interval forces the reverse first-quadrant
orientation cross-order.
-/
lemma orientation_cross_ge_of_pos_neg_signs
    {α β c s p q : ℝ}
    (hβpos : 0 < β) (hcpos : 0 < c) (hppos : 0 < p)
    (hB : α * c ≤ β * s)
    (hC : β * q ≤ α * p) :
    q * c ≤ s * p := by
  have hratio := ratio_bounds_of_pos_neg_signs
    (α := α) (β := β) (c := c) (s := s) (p := p) (q := q)
    hβpos hcpos hppos hB hC
  have hratio_cross : q / p ≤ s / c := le_trans hratio.1 hratio.2
  rw [div_le_div_iff₀ hppos hcpos] at hratio_cross
  simpa [mul_comm, mul_left_comm, mul_assoc] using hratio_cross

/--
Endpoint-coordinate order from the first-quadrant orientation cross-order.

For nonnegative unit orientations `(c, s)` and `(p, q)`, the inequality
`p * s <= q * c` says that the second orientation is counterclockwise from the
first inside the first quadrant.  In coordinates this forces `p <= c` and
`s <= q`.  This is the endpoint-order fact needed by the remaining scalar
endpoint inequalities.
-/
lemma endpoint_coordinate_order_of_cross_le
    {c s p q : ℝ}
    (hc0 : 0 ≤ c) (hs0 : 0 ≤ s) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hcircle₁ : c ^ 2 + s ^ 2 = 1)
    (hcircle₂ : p ^ 2 + q ^ 2 = 1)
    (horder : p * s ≤ q * c) :
    p ≤ c ∧ s ≤ q := by
  have hmul_nonneg : 0 ≤ p * s := mul_nonneg hp0 hs0
  have hsq_order : (p * s) ^ 2 ≤ (q * c) ^ 2 :=
    (sq_le_sq₀ hmul_nonneg (mul_nonneg hq0 hc0)).2 horder
  have hp_sq_le_c_sq : p ^ 2 ≤ c ^ 2 := by nlinarith
  have hs_sq_le_q_sq : s ^ 2 ≤ q ^ 2 := by nlinarith
  exact ⟨(sq_le_sq₀ hp0 hc0).1 hp_sq_le_c_sq,
    (sq_le_sq₀ hs0 hq0).1 hs_sq_le_q_sq⟩

/--
Endpoint-coordinate order from the reverse first-quadrant orientation
cross-order.

For nonnegative unit orientations `(c, s)` and `(p, q)`, the inequality
`q * c <= s * p` says that the first orientation is counterclockwise from the
second inside the first quadrant.  In coordinates this forces `c <= p` and
`q <= s`.
-/
lemma endpoint_coordinate_order_of_cross_ge
    {c s p q : ℝ}
    (hc0 : 0 ≤ c) (hs0 : 0 ≤ s) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hcircle₁ : c ^ 2 + s ^ 2 = 1)
    (hcircle₂ : p ^ 2 + q ^ 2 = 1)
    (horder : q * c ≤ s * p) :
    c ≤ p ∧ q ≤ s := by
  have hmul_nonneg : 0 ≤ q * c := mul_nonneg hq0 hc0
  have hsq_order : (q * c) ^ 2 ≤ (s * p) ^ 2 :=
    (sq_le_sq₀ hmul_nonneg (mul_nonneg hs0 hp0)).2 horder
  have hc_sq_le_p_sq : c ^ 2 ≤ p ^ 2 := by nlinarith
  have hq_sq_le_s_sq : q ^ 2 ≤ s ^ 2 := by nlinarith
  exact ⟨(sq_le_sq₀ hc0 hp0).1 hc_sq_le_p_sq,
    (sq_le_sq₀ hq0 hs0).1 hq_sq_le_s_sq⟩

/--
The first-quadrant coordinates of a unit direction have sum at least `1`.

This tiny scalar fact is used by the boundary endpoint cases of the remaining
northwest support-threshold calculation.
-/
lemma one_le_add_of_nonneg_unit
    {c s : ℝ} (hc0 : 0 ≤ c) (hs0 : 0 ≤ s)
    (hcircle : c ^ 2 + s ^ 2 = 1) :
    1 ≤ c + s := by
  have hsum_nonneg : 0 ≤ c + s := by positivity
  have hsum_sq_ge_one : 1 ≤ (c + s) ^ 2 := by
    nlinarith [mul_nonneg hc0 hs0]
  exact (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hsum_nonneg).1
    (by simpa using hsum_sq_ge_one)

lemma actualSupport_threshold_product_sub_four_nonneg
    {c s p q : ℝ}
    (hc0 : 0 ≤ c) (hs0 : 0 ≤ s) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hcircle₁ : c ^ 2 + s ^ 2 = 1)
    (hcircle₂ : p ^ 2 + q ^ 2 = 1) :
    0 ≤ (1 + c + s) * (1 + p + q) - 4 := by
  have hcs : 1 ≤ c + s := one_le_add_of_nonneg_unit hc0 hs0 hcircle₁
  have hpq : 1 ≤ p + q := one_le_add_of_nonneg_unit hp0 hq0 hcircle₂
  have hleft : (2 : ℝ) ≤ 1 + c + s := by linarith
  have hright : (2 : ℝ) ≤ 1 + p + q := by linarith
  have hprod : (2 : ℝ) * 2 ≤ (1 + c + s) * (1 + p + q) :=
    mul_le_mul hleft hright (by norm_num) (by linarith)
  nlinarith

/--
Same-orientation boundary endpoint for the representative northwest threshold.

This checks the squared endpoint inequality when the two displayed
first-quadrant orientations coincide, so the two ratio endpoints collapse.
-/
lemma actualSupport_left_endpoint_threshold_of_same_orientation
    {c s : ℝ}
    (hcpos : 0 < c) (hs0 : 0 ≤ s)
    (hcircle : c ^ 2 + s ^ 2 = 1) :
    ((s / c) * (1 + c - s) + (1 - c + s)) ^ 2
      ≤ 4 * (s / c) * ((1 + c + s) * (1 + c + s) - 4) := by
  have hc0 : 0 ≤ c := le_of_lt hcpos
  have hc : c ≠ 0 := ne_of_gt hcpos
  have hsum_ge_one : 1 ≤ c + s :=
    one_le_add_of_nonneg_unit hc0 hs0 hcircle
  have hmul :
      c ^ 2 * (((s / c) * (1 + c - s) + (1 - c + s)) ^ 2)
        ≤ c ^ 2 * (4 * (s / c) * ((1 + c + s) * (1 + c + s) - 4)) := by
    field_simp [hc]
    nlinarith [sq_nonneg (c + s - 1), sq_nonneg (c - s),
      sq_nonneg (s - 1), sq_nonneg (c - 1), mul_nonneg hc0 hs0]
  exact le_of_mul_le_mul_left hmul (sq_pos_of_ne_zero hc)

/--
Right-endpoint form of the same-orientation boundary case.

When the two displayed orientations coincide, the two endpoint ratios are the
same; this is the right-ratio version of
`actualSupport_left_endpoint_threshold_of_same_orientation`.
-/
lemma actualSupport_right_endpoint_threshold_of_same_orientation
    {p q : ℝ}
    (hppos : 0 < p) (hq0 : 0 ≤ q)
    (hcircle : p ^ 2 + q ^ 2 = 1) :
    ((q / p) * (1 + p - q) + (1 - p + q)) ^ 2
      ≤ 4 * (q / p) * ((1 + p + q) * (1 + p + q) - 4) :=
  actualSupport_left_endpoint_threshold_of_same_orientation hppos hq0 hcircle

/--
Horizontal-orientation boundary endpoint for the left endpoint ratio.

This is the `c = 1, s = 0` case: the left endpoint ratio is zero, so the
squared endpoint threshold is immediate.
-/
lemma actualSupport_left_endpoint_threshold_of_horizontal_orientation
    {p q : ℝ} :
    ((0 / 1 : ℝ) * (1 + p - q) + (1 - 1 + 0)) ^ 2
      ≤ 4 * (0 / 1 : ℝ) * ((1 + 1 + 0) * (1 + p + q) - 4) := by
  norm_num

/--
Vertical-orientation boundary endpoint for the representative northwest
threshold.

This is the `p = 0, q = 1` boundary case for the left endpoint ratio `s / c`.
It covers one of the zero-coordinate endpoint cases exposed by the ratio
reduction.
-/
lemma actualSupport_left_endpoint_threshold_of_vertical_orientation
    {c s : ℝ}
    (hcpos : 0 < c) (hs0 : 0 ≤ s)
    (hcircle : c ^ 2 + s ^ 2 = 1) :
    ((s / c) * (1 + 0 - 1) + (1 - c + s)) ^ 2
      ≤ 4 * (s / c) * ((1 + c + s) * (1 + 0 + 1) - 4) := by
  have hc0 : 0 ≤ c := le_of_lt hcpos
  have hc : c ≠ 0 := ne_of_gt hcpos
  have hsum_ge_one : 1 ≤ c + s :=
    one_le_add_of_nonneg_unit hc0 hs0 hcircle
  have hmul :
      c ^ 2 * (((s / c) * (1 + 0 - 1) + (1 - c + s)) ^ 2)
        ≤ c ^ 2 * (4 * (s / c) * ((1 + c + s) * (1 + 0 + 1) - 4)) := by
    field_simp [hc]
    nlinarith [sq_nonneg (c + s - 1), sq_nonneg (c - s),
      sq_nonneg (s - 1), sq_nonneg (c - 1), mul_nonneg hc0 hs0]
  exact le_of_mul_le_mul_left hmul (sq_pos_of_ne_zero hc)

/--
Left-endpoint form of the representative northwest threshold under the
first-quadrant cross-order.

The proof projects `(p, q)` down to the chord from `(c, s)` to `(0, 1)` at the
same first coordinate.  The threshold deficit is monotone in the second
coordinate, and on the chord it is a nonnegative interpolation of the vertical
and same-orientation endpoint deficits, plus a nonnegative correction term.
-/
lemma actualSupport_left_endpoint_threshold_of_cross_le
    {c s p q : ℝ}
    (hcpos : 0 < c) (hs0 : 0 ≤ s) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hcircle₁ : c ^ 2 + s ^ 2 = 1)
    (hcircle₂ : p ^ 2 + q ^ 2 = 1)
    (horder : p * s ≤ q * c) :
    ((s / c) * (1 + p - q) + (1 - c + s)) ^ 2
      ≤ 4 * (s / c) * ((1 + c + s) * (1 + p + q) - 4) := by
  let D : ℝ → ℝ → ℝ := fun P Q =>
    4 * c * s * ((1 + c + s) * (1 + P + Q) - 4)
      - (s * (1 + P - Q) + c * (1 - c + s)) ^ 2
  let l : ℝ := p / c
  let qbar : ℝ := 1 - l * (1 - s)
  have hc0 : 0 ≤ c := le_of_lt hcpos
  have hc : c ≠ 0 := ne_of_gt hcpos
  have horder_coords :=
    endpoint_coordinate_order_of_cross_le hc0 hs0 hp0 hq0 hcircle₁ hcircle₂ horder
  have hp_le_c : p ≤ c := horder_coords.1
  have hs_le_one : s ≤ 1 := by nlinarith [sq_nonneg c, sq_nonneg (s - 1)]
  have hl0 : 0 ≤ l := by
    dsimp [l]
    positivity
  have hl1 : l ≤ 1 := by
    dsimp [l]
    rw [div_le_iff₀ hcpos]
    simpa using hp_le_c
  have hqbar_ge_s : s ≤ qbar := by
    dsimp [qbar, l]
    field_simp [hc]
    nlinarith [mul_le_mul_of_nonneg_right hp_le_c (sub_nonneg.mpr hs_le_one)]
  have hqbar0 : 0 ≤ qbar := le_trans hs0 hqbar_ge_s
  have hqbar_sq_le : qbar ^ 2 ≤ q ^ 2 := by
    have hscaled : 0 ≤ c ^ 2 * (q ^ 2 - qbar ^ 2) := by
      dsimp [qbar, l]
      field_simp [hc]
      nlinarith [hcircle₁, hcircle₂,
        mul_nonneg hp0 (sub_nonneg.mpr hs_le_one),
        mul_nonneg (sub_nonneg.mpr hp_le_c) (sub_nonneg.mpr hs_le_one)]
    have hpos : 0 < c ^ 2 := sq_pos_of_ne_zero hc
    have hdiff : 0 ≤ q ^ 2 - qbar ^ 2 :=
      nonneg_of_mul_nonneg_left (by simpa [mul_comm] using hscaled) hpos
    nlinarith
  have hqbar_le_q : qbar ≤ q := (sq_le_sq₀ hqbar0 hq0).1 hqbar_sq_le
  have hNq_nonneg : 0 ≤ s * (1 + p - q) + c * (1 - c + s) := by
    have hpq_nonneg : 0 ≤ 1 + p - q := by nlinarith [sq_nonneg p, sq_nonneg (q - 1)]
    have hcc_nonneg : 0 ≤ 1 - c + s := by nlinarith
    positivity
  have hNqb_nonneg : 0 ≤ s * (1 + p - qbar) + c * (1 - c + s) := by
    have hpq_nonneg : 0 ≤ 1 + p - qbar := by nlinarith [hqbar_ge_s, hs_le_one, hp0]
    have hcc_nonneg : 0 ≤ 1 - c + s := by nlinarith
    positivity
  have hmono : D p qbar ≤ D p q := by
    have hcoef_nonneg :
        0 ≤ 4 * c * s * (1 + c + s)
          + s * ((s * (1 + p - q) + c * (1 - c + s))
            + (s * (1 + p - qbar) + c * (1 - c + s))) := by
      positivity
    have hdiff :
        D p q - D p qbar =
          (q - qbar) *
            (4 * c * s * (1 + c + s)
              + s * ((s * (1 + p - q) + c * (1 - c + s))
                + (s * (1 + p - qbar) + c * (1 - c + s)))) := by
      dsimp [D]
      ring
    have hprod := mul_nonneg (sub_nonneg.mpr hqbar_le_q) hcoef_nonneg
    exact sub_nonneg.mp (by rw [hdiff]; exact hprod)
  have hD0 : 0 ≤ D 0 1 := by
    have hvertical :=
      actualSupport_left_endpoint_threshold_of_vertical_orientation hcpos hs0 hcircle₁
    have hscale := mul_le_mul_of_nonneg_left hvertical (sq_nonneg c)
    have hleft :
        c ^ 2 * (((s / c) * (1 + 0 - 1) + (1 - c + s)) ^ 2)
          = (c * (1 - c + s)) ^ 2 := by
      field_simp [hc]
      ring
    have hright :
        c ^ 2 * (4 * (s / c) * ((1 + c + s) * (1 + 0 + 1) - 4))
          = 4 * c * s * ((1 + c + s) * (1 + 0 + 1) - 4) := by
      field_simp [hc]
    rw [hleft, hright] at hscale
    have hnonneg : 0 ≤ 4 * c * s * ((1 + c + s) * (1 + 0 + 1) - 4)
        - (c * (1 - c + s)) ^ 2 := sub_nonneg.mpr hscale
    simpa [D] using hnonneg
  have hD1 : 0 ≤ D c s := by
    have hsame :=
      actualSupport_left_endpoint_threshold_of_same_orientation hcpos hs0 hcircle₁
    have hscale := mul_le_mul_of_nonneg_left hsame (sq_nonneg c)
    have hleft :
        c ^ 2 * (((s / c) * (1 + c - s) + (1 - c + s)) ^ 2)
          = (s * (1 + c - s) + c * (1 - c + s)) ^ 2 := by
      field_simp [hc]
    have hright :
        c ^ 2 * (4 * (s / c) * ((1 + c + s) * (1 + c + s) - 4))
          = 4 * c * s * ((1 + c + s) * (1 + c + s) - 4) := by
      field_simp [hc]
    rw [hleft, hright] at hscale
    have hnonneg : 0 ≤ 4 * c * s * ((1 + c + s) * (1 + c + s) - 4)
        - (s * (1 + c - s) + c * (1 - c + s)) ^ 2 := sub_nonneg.mpr hscale
    simpa [D] using hnonneg
  have hchord :
      D p qbar =
        (1 - l) * D 0 1 + l * D c s
          + 2 * s ^ 2 * (1 - s) * (1 + c) * l * (1 - l) := by
    dsimp [D, qbar, l]
    field_simp [hc]
    ring_nf
    linear_combination s ^ 2 * p * (c - p) * hcircle₁
  have hextra_nonneg : 0 ≤ 2 * s ^ 2 * (1 - s) * (1 + c) * l * (1 - l) := by
    have h1s : 0 ≤ 1 - s := by linarith
    have h1c : 0 ≤ 1 + c := by linarith
    have h1l : 0 ≤ 1 - l := by linarith
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg s)) h1s)
          h1c)
        hl0)
      h1l
  have hDqbar : 0 ≤ D p qbar := by
    rw [hchord]
    have hleft : 0 ≤ (1 - l) * D 0 1 := mul_nonneg (by linarith) hD0
    have hright : 0 ≤ l * D c s := mul_nonneg hl0 hD1
    exact add_nonneg (add_nonneg hleft hright) hextra_nonneg
  have hDq : 0 ≤ D p q := le_trans hDqbar hmono
  have hmul :
      c ^ 2 * ((s / c) * (1 + p - q) + (1 - c + s)) ^ 2
        ≤ c ^ 2 * (4 * (s / c) * ((1 + c + s) * (1 + p + q) - 4)) := by
    field_simp [hc]
    dsimp [D] at hDq
    simpa [mul_comm, mul_left_comm, mul_assoc] using sub_nonneg.mp hDq
  exact le_of_mul_le_mul_left hmul (sq_pos_of_ne_zero hc)

private lemma rightEndpoint_chord_deficit_identity
    {p q s : ℝ} (hq : q ≠ 0) (hcircle : p ^ 2 + q ^ 2 = 1) :
    let E : ℝ → ℝ → ℝ := fun C S =>
      4 * p * q * ((1 + C + S) * (1 + p + q) - 4)
        - (q * (1 + p - q) + p * (1 - C + S)) ^ 2
    let l : ℝ := s / q
    let cbar : ℝ := 1 - l * (1 - p)
    E cbar s =
      (1 - l) * E 1 0 + l * E p q
        + 2 * p ^ 2 * (1 - p) * (1 + q) * l * (1 - l) := by
  dsimp
  field_simp [hq]
  ring_nf
  linear_combination p ^ 2 * s * (q - s) * hcircle

private lemma rightEndpoint_chord_extra_nonneg
    {p q l : ℝ} (hp_le_one : p ≤ 1) (hq0 : 0 ≤ q) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    0 ≤ 2 * p ^ 2 * (1 - p) * (1 + q) * l * (1 - l) := by
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp_le_one
  have h1q : 0 ≤ 1 + q := by positivity
  have h1l : 0 ≤ 1 - l := sub_nonneg.mpr hl1
  have hA : 0 ≤ (2 : ℝ) * p ^ 2 := by positivity
  have hB : 0 ≤ (2 : ℝ) * p ^ 2 * (1 - p) := mul_nonneg hA h1p
  have hC : 0 ≤ (2 : ℝ) * p ^ 2 * (1 - p) * (1 + q) := mul_nonneg hB h1q
  have hD : 0 ≤ (2 : ℝ) * p ^ 2 * (1 - p) * (1 + q) * l := mul_nonneg hC hl0
  exact mul_nonneg hD h1l

private lemma actualSupport_right_endpoint_threshold_of_deficit_nonneg
    {c s p q : ℝ} (hp : p ≠ 0)
    (hE :
      0 ≤
        4 * p * q * ((1 + c + s) * (1 + p + q) - 4)
          - (q * (1 + p - q) + p * (1 - c + s)) ^ 2) :
    ((q / p) * (1 + p - q) + (1 - c + s)) ^ 2
      ≤ 4 * (q / p) * ((1 + c + s) * (1 + p + q) - 4) := by
  have hmul :
      p ^ 2 * ((q / p) * (1 + p - q) + (1 - c + s)) ^ 2
        ≤ p ^ 2 * (4 * (q / p) * ((1 + c + s) * (1 + p + q) - 4)) := by
    have hleft :
        p ^ 2 * ((q / p) * (1 + p - q) + (1 - c + s)) ^ 2
          = (q * (1 + p - q) + p * (1 - c + s)) ^ 2 := by
      field_simp [hp]
    have hright :
        p ^ 2 * (4 * (q / p) * ((1 + c + s) * (1 + p + q) - 4))
          = 4 * p * q * ((1 + c + s) * (1 + p + q) - 4) := by
      field_simp [hp]
    rw [hleft, hright]
    exact sub_nonneg.mp hE
  exact le_of_mul_le_mul_left hmul (sq_pos_of_ne_zero hp)

/--
Right-endpoint form of the representative northwest threshold under the
first-quadrant cross-order.

This is the companion to `actualSupport_left_endpoint_threshold_of_cross_le`.
The proof projects `(c, s)` to the chord from `(1, 0)` to `(p, q)` at the same
second coordinate.  The scaled threshold deficit is monotone in the first
coordinate, and on that chord it interpolates between the horizontal and
same-orientation endpoint deficits with a nonnegative correction term.
-/
lemma actualSupport_right_endpoint_threshold_of_cross_le
    {c s p q : ℝ}
    (hc0 : 0 ≤ c) (hs0 : 0 ≤ s) (hppos : 0 < p) (hq0 : 0 ≤ q)
    (hcircle₁ : c ^ 2 + s ^ 2 = 1)
    (hcircle₂ : p ^ 2 + q ^ 2 = 1)
    (horder : p * s ≤ q * c) :
    ((q / p) * (1 + p - q) + (1 - c + s)) ^ 2
      ≤ 4 * (q / p) * ((1 + c + s) * (1 + p + q) - 4) := by
  by_cases hq_eq : q = 0
  · subst q
    have hp1 : p = 1 := by nlinarith [sq_nonneg (p - 1)]
    have hs_eq : s = 0 := by
      have : p * s ≤ 0 := by simpa using horder
      nlinarith
    subst p
    subst s
    have hc1 : c = 1 := by nlinarith [sq_nonneg (c - 1)]
    subst c
    norm_num
  · have hqpos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq_eq)
    let E : ℝ → ℝ → ℝ := fun C S =>
      4 * p * q * ((1 + C + S) * (1 + p + q) - 4)
        - (q * (1 + p - q) + p * (1 - C + S)) ^ 2
    let l : ℝ := s / q
    let cbar : ℝ := 1 - l * (1 - p)
    have hp0 : 0 ≤ p := le_of_lt hppos
    have hp : p ≠ 0 := ne_of_gt hppos
    have hq : q ≠ 0 := ne_of_gt hqpos
    have horder_coords :=
      endpoint_coordinate_order_of_cross_le hc0 hs0 hp0 hq0 hcircle₁ hcircle₂ horder
    have hs_le_q : s ≤ q := horder_coords.2
    have hp_le_one : p ≤ 1 := by nlinarith [sq_nonneg q, sq_nonneg (p - 1)]
    have hl0 : 0 ≤ l := by
      dsimp [l]
      positivity
    have hl1 : l ≤ 1 := by
      dsimp [l]
      rw [div_le_iff₀ hqpos]
      simpa using hs_le_q
    have hcbar0 : 0 ≤ cbar := by
      dsimp [cbar, l]
      field_simp [hq]
      nlinarith [mul_le_mul_of_nonneg_right hs_le_q (sub_nonneg.mpr hp_le_one), hp0]
    have hcbar_sq_le : cbar ^ 2 ≤ c ^ 2 := by
      have hscaled : 0 ≤ q ^ 2 * (c ^ 2 - cbar ^ 2) := by
        dsimp [cbar, l]
        field_simp [hq]
        nlinarith [hcircle₁, hcircle₂,
          mul_nonneg hs0 (sub_nonneg.mpr hp_le_one),
          mul_nonneg (sub_nonneg.mpr hs_le_q) (sub_nonneg.mpr hp_le_one)]
      have hpos : 0 < q ^ 2 := sq_pos_of_ne_zero hq
      have hdiff : 0 ≤ c ^ 2 - cbar ^ 2 :=
        nonneg_of_mul_nonneg_left (by simpa [mul_comm] using hscaled) hpos
      nlinarith
    have hcbar_le_c : cbar ≤ c := (sq_le_sq₀ hcbar0 hc0).1 hcbar_sq_le
    have hN_c_nonneg : 0 ≤ q * (1 + p - q) + p * (1 - c + s) := by
      have hpq_nonneg : 0 ≤ 1 + p - q := by nlinarith [sq_nonneg p, sq_nonneg (q - 1)]
      have hcs_nonneg : 0 ≤ 1 - c + s := by nlinarith
      positivity
    have hN_cb_nonneg : 0 ≤ q * (1 + p - q) + p * (1 - cbar + s) := by
      have hpq_nonneg : 0 ≤ 1 + p - q := by nlinarith [sq_nonneg p, sq_nonneg (q - 1)]
      have hcs_nonneg : 0 ≤ 1 - cbar + s := by
        dsimp [cbar, l]
        field_simp [hq]
        nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hp_le_one)]
      positivity
    have hmono : E cbar s ≤ E c s := by
      have hcoef_nonneg :
          0 ≤ 4 * p * q * (1 + p + q)
            + p * ((q * (1 + p - q) + p * (1 - c + s))
              + (q * (1 + p - q) + p * (1 - cbar + s))) := by
        positivity
      have hdiff :
          E c s - E cbar s =
            (c - cbar) *
              (4 * p * q * (1 + p + q)
                + p * ((q * (1 + p - q) + p * (1 - c + s))
                  + (q * (1 + p - q) + p * (1 - cbar + s)))) := by
        dsimp [E]
        ring
      have hprod := mul_nonneg (sub_nonneg.mpr hcbar_le_c) hcoef_nonneg
      exact sub_nonneg.mp (by rw [hdiff]; exact hprod)
    have hE0 : 0 ≤ E 1 0 := by
      have hpure : q * (1 + p - q) ^ 2 ≤ 8 * p * (p + q - 1) := by
        nlinarith [sq_nonneg (p + q - 1), sq_nonneg (p - q), sq_nonneg (p - 1),
          sq_nonneg (q - 1), hq0]
      have hscale := mul_le_mul_of_nonneg_left hpure hq0
      dsimp [E]
      nlinarith
    have hE1 : 0 ≤ E p q := by
      have hid :
          E p q =
            (p + q - 1) ^ 2 * ((p + q) ^ 2 + 4 * (p + q) + 2) := by
        dsimp [E]
        ring_nf
        linear_combination (2 - 2 * (p ^ 2 + q ^ 2) + 4 * p * q) * hcircle₂
      rw [hid]
      have hsum0 : 0 ≤ p + q := by positivity
      have hfactor : 0 ≤ (p + q) ^ 2 + 4 * (p + q) + 2 := by positivity
      exact mul_nonneg (sq_nonneg (p + q - 1)) hfactor
    have hchord :
        E cbar s =
          (1 - l) * E 1 0 + l * E p q
            + 2 * p ^ 2 * (1 - p) * (1 + q) * l * (1 - l) := by
      exact rightEndpoint_chord_deficit_identity (p := p) (q := q) (s := s) hq hcircle₂
    have hextra_nonneg : 0 ≤ 2 * p ^ 2 * (1 - p) * (1 + q) * l * (1 - l) := by
      exact rightEndpoint_chord_extra_nonneg hp_le_one hq0 hl0 hl1
    have hEcbar : 0 ≤ E cbar s := by
      have hleft : 0 ≤ (1 - l) * E 1 0 := mul_nonneg (sub_nonneg.mpr hl1) hE0
      have hright : 0 ≤ l * E p q := mul_nonneg hl0 hE1
      have hsum :
          0 ≤
            (1 - l) * E 1 0 + l * E p q
              + 2 * p ^ 2 * (1 - p) * (1 + q) * l * (1 - l) :=
        add_nonneg (add_nonneg hleft hright) hextra_nonneg
      exact hchord.symm ▸ hsum
    have hEc : 0 ≤ E c s := le_trans hEcbar hmono
    exact actualSupport_right_endpoint_threshold_of_deficit_nonneg
      (c := c) (s := s) (p := p) (q := q) hp hEc

/--
Representative northwest sign case reduced to endpoint threshold inequalities.

In the nonzero-coordinate case, once the two endpoint ratios `s / c` and
`q / p` satisfy the squared threshold, the whole interval between them follows
from `concave_quadratic_threshold_of_endpoints`.
-/
lemma actualSupport_threshold_sq_of_neg_pos_signs_of_endpoint_thresholds
    {α β c s p q : ℝ}
    (hβpos : 0 < β) (hcpos : 0 < c) (hppos : 0 < p)
    (hB : β * s ≤ α * c)
    (hC : α * p ≤ β * q)
    (hleft :
      ((s / c) * (1 + p - q) + (1 - c + s)) ^ 2
        ≤ 4 * (s / c) * ((1 + c + s) * (1 + p + q) - 4))
    (hright :
      ((q / p) * (1 + p - q) + (1 - c + s)) ^ 2
        ≤ 4 * (q / p) * ((1 + c + s) * (1 + p + q) - 4)) :
    (α * (1 + p - q) + β * (1 - c + s)) ^ 2
      ≤ 4 * α * β * ((1 + c + s) * (1 + p + q) - 4) := by
  let A : ℝ := 1 + p - q
  let B : ℝ := 1 - c + s
  let L : ℝ := (1 + c + s) * (1 + p + q) - 4
  have hratio := ratio_bounds_of_neg_pos_signs
    (α := α) (β := β) (c := c) (s := s) (p := p) (q := q)
    hβpos hcpos hppos hB hC
  have hendpoint :
      ((α / β) * A + B) ^ 2 ≤ 4 * (α / β) * L :=
    concave_quadratic_threshold_of_endpoints
      (A := A) (B := B) (L := L)
      (l := s / c) (r := q / p) (t := α / β)
      (le_trans hratio.1 hratio.2) hratio.1 hratio.2
      (by simpa [A, B, L] using hleft)
      (by simpa [A, B, L] using hright)
  have hscale := mul_le_mul_of_nonneg_left hendpoint (sq_nonneg β)
  have hβne : β ≠ 0 := ne_of_gt hβpos
  have hleft_scale :
      β ^ 2 * (((α / β) * A + B) ^ 2) = (α * A + β * B) ^ 2 := by
    field_simp [hβne]
  have hright_scale :
      β ^ 2 * (4 * (α / β) * L) = 4 * α * β * L := by
    field_simp [hβne]
  rw [hleft_scale, hright_scale] at hscale
  simpa [A, B, L, mul_comm, mul_left_comm, mul_assoc] using hscale

/--
Same-orientation representative sign case for the northwest support threshold.

This packages the checked same-orientation endpoint inequalities through the
nonzero-coordinate interval wrapper.
-/
lemma actualSupport_threshold_sq_of_neg_pos_signs_same_orientation
    {α β c s : ℝ}
    (hβpos : 0 < β) (hcpos : 0 < c) (hs0 : 0 ≤ s)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hB : β * s ≤ α * c)
    (hC : α * c ≤ β * s) :
    (α * (1 + c - s) + β * (1 - c + s)) ^ 2
      ≤ 4 * α * β * ((1 + c + s) * (1 + c + s) - 4) := by
  exact actualSupport_threshold_sq_of_neg_pos_signs_of_endpoint_thresholds
    (α := α) (β := β) (c := c) (s := s) (p := c) (q := s)
    hβpos hcpos hcpos hB hC
    (actualSupport_left_endpoint_threshold_of_same_orientation hcpos hs0 hcircle)
    (actualSupport_right_endpoint_threshold_of_same_orientation hcpos hs0 hcircle)

/--
Representative northwest sign case in the nonzero-coordinate regime.

The sign hypotheses place `α / β` between the two orientation ratios.  The
checked cross-order endpoint inequalities then feed the concavity wrapper, so no
endpoint inequality remains as an assumed input in this representative branch.
-/
lemma actualSupport_threshold_sq_of_neg_pos_signs_cross_le
    {α β c s p q : ℝ}
    (hβpos : 0 < β) (hcpos : 0 < c) (hppos : 0 < p)
    (hs0 : 0 ≤ s) (hq0 : 0 ≤ q)
    (hcircle₁ : c ^ 2 + s ^ 2 = 1)
    (hcircle₂ : p ^ 2 + q ^ 2 = 1)
    (hB : β * s ≤ α * c)
    (hC : α * p ≤ β * q) :
    (α * (1 + p - q) + β * (1 - c + s)) ^ 2
      ≤ 4 * α * β * ((1 + c + s) * (1 + p + q) - 4) := by
  have hp0 : 0 ≤ p := le_of_lt hppos
  have hc0 : 0 ≤ c := le_of_lt hcpos
  have horder : p * s ≤ q * c := by
    exact orientation_cross_le_of_neg_pos_signs hβpos hcpos hppos hB hC
  exact actualSupport_threshold_sq_of_neg_pos_signs_of_endpoint_thresholds
    (α := α) (β := β) (c := c) (s := s) (p := p) (q := q)
    hβpos hcpos hppos hB hC
    (actualSupport_left_endpoint_threshold_of_cross_le
      hcpos hs0 hp0 hq0 hcircle₁ hcircle₂ horder)
    (actualSupport_right_endpoint_threshold_of_cross_le
      hc0 hs0 hppos hq0 hcircle₁ hcircle₂ horder)

/--
Representative northwest sign case with the right orientation allowed to be
vertical.

The main cross-order theorem covers `p > 0`.  If `p = 0`, then `q = 1`, and the
same squared threshold follows directly from the vertical left-endpoint bound
and the sign inequality `β * s <= α * c`.
-/
lemma actualSupport_threshold_sq_of_neg_pos_signs_cross_le_of_nonneg_right
    {α β c s p q : ℝ}
    (hβpos : 0 < β) (hcpos : 0 < c) (hp0 : 0 ≤ p)
    (hs0 : 0 ≤ s) (hq0 : 0 ≤ q)
    (hcircle₁ : c ^ 2 + s ^ 2 = 1)
    (hcircle₂ : p ^ 2 + q ^ 2 = 1)
    (hB : β * s ≤ α * c)
    (hC : α * p ≤ β * q) :
    (α * (1 + p - q) + β * (1 - c + s)) ^ 2
      ≤ 4 * α * β * ((1 + c + s) * (1 + p + q) - 4) := by
  by_cases hp_eq : p = 0
  · subst p
    have hq_one : q = 1 := by nlinarith [sq_nonneg (q - 1)]
    subst q
    have hc : c ≠ 0 := ne_of_gt hcpos
    have hc0 : 0 ≤ c := le_of_lt hcpos
    have hvertical :=
      actualSupport_left_endpoint_threshold_of_vertical_orientation hcpos hs0 hcircle₁
    have hscale := mul_le_mul_of_nonneg_left hvertical (sq_nonneg (β * c))
    have hleft :
        (β * c) ^ 2 * (((s / c) * (1 + 0 - 1) + (1 - c + s)) ^ 2)
          = c ^ 2 * (β * (1 - c + s)) ^ 2 := by
      field_simp [hc]
      ring
    have hright :
        (β * c) ^ 2 *
            (4 * (s / c) * ((1 + c + s) * (1 + 0 + 1) - 4))
          = 4 * c * β * (β * s) * ((1 + c + s) * (1 + 0 + 1) - 4) := by
      field_simp [hc]
    rw [hleft, hright] at hscale
    have hL0 : 0 ≤ ((1 + c + s) * (1 + 0 + 1) - 4) := by
      have hone : 1 ≤ c + s := one_le_add_of_nonneg_unit hc0 hs0 hcircle₁
      nlinarith
    have hright_le :
        4 * c * β * (β * s) * ((1 + c + s) * (1 + 0 + 1) - 4)
          ≤ c ^ 2 * (4 * α * β * ((1 + c + s) * (1 + 0 + 1) - 4)) := by
      nlinarith [mul_le_mul_of_nonneg_left hB
        (mul_nonneg (by positivity : 0 ≤ 4 * c * β) hL0)]
    have hscaled_target :
        c ^ 2 * (β * (1 - c + s)) ^ 2
          ≤ c ^ 2 * (4 * α * β * ((1 + c + s) * (1 + 0 + 1) - 4)) :=
      le_trans hscale hright_le
    have htarget :
        (β * (1 - c + s)) ^ 2
          ≤ 4 * α * β * ((1 + c + s) * (1 + 0 + 1) - 4) :=
      le_of_mul_le_mul_left hscaled_target (sq_pos_of_ne_zero hc)
    simpa using htarget
  · have hppos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp_eq)
    exact actualSupport_threshold_sq_of_neg_pos_signs_cross_le
      hβpos hcpos hppos hs0 hq0 hcircle₁ hcircle₂ hB hC

/--
Representative northwest sign case with both displayed orientations merely
nonnegative.

The only extra boundary not covered by
`actualSupport_threshold_sq_of_neg_pos_signs_cross_le_of_nonneg_right` would be
`c = 0`; in this sign case that is impossible, because the unit and
nonnegativity hypotheses force `s = 1`, contradicting `0 < β` and
`β * s <= α * c`.
-/
lemma actualSupport_threshold_sq_of_neg_pos_signs_cross_le_nonneg
    {α β c s p q : ℝ}
    (hβpos : 0 < β) (hc0 : 0 ≤ c) (hp0 : 0 ≤ p)
    (hs0 : 0 ≤ s) (hq0 : 0 ≤ q)
    (hcircle₁ : c ^ 2 + s ^ 2 = 1)
    (hcircle₂ : p ^ 2 + q ^ 2 = 1)
    (hB : β * s ≤ α * c)
    (hC : α * p ≤ β * q) :
    (α * (1 + p - q) + β * (1 - c + s)) ^ 2
      ≤ 4 * α * β * ((1 + c + s) * (1 + p + q) - 4) := by
  by_cases hc_eq : c = 0
  · subst c
    have hs_one : s = 1 := by nlinarith [sq_nonneg (s - 1)]
    subst s
    linarith
  · have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc_eq)
    exact actualSupport_threshold_sq_of_neg_pos_signs_cross_le_of_nonneg_right
      hβpos hcpos hp0 hs0 hq0 hcircle₁ hcircle₂ hB hC

/--
Actual absolute-value disjunction for the representative northwest sign case.

The preceding scalar theorem proves the squared threshold for the simplified
positive-threshold numerator.  This wrapper rewrites the original actual support
expression and rescales by the factor `1 / 2`, putting the branch in the
disjunctive form consumed by the adjacent-corner determinant criterion.
-/
lemma actualSupport_threshold_disjunction_of_neg_pos_signs_nonneg
    {α β c s p q : ℝ}
    (hβpos : 0 < β) (hc0 : 0 ≤ c) (hp0 : 0 ≤ p)
    (hs0 : 0 ≤ s) (hq0 : 0 ≤ q)
    (hcircle₁ : c ^ 2 + s ^ 2 = 1)
    (hcircle₂ : p ^ 2 + q ^ 2 = 1)
    (hB : β * s ≤ α * c)
    (hC : α * p ≤ β * q) :
    α * ((1 + c + s) / 2) + β * ((1 + p + q) / 2)
        - ((|β * s - α * c| + α * s + β * c) / 2
            + (|β * q - α * p| + α * q + β * p) / 2) ≤ 0 ∨
      (α * ((1 + c + s) / 2) + β * ((1 + p + q) / 2)
          - ((|β * s - α * c| + α * s + β * c) / 2
              + (|β * q - α * p| + α * q + β * p) / 2)) ^ 2
        ≤ 4 * α * β *
          ((((1 : ℝ) + c + s) / 2) * (((1 : ℝ) + p + q) / 2) - 1) := by
  refine Or.inr ?_
  have hexpr :=
    actualSupport_threshold_expr_of_neg_pos_signs
      (α := α) (β := β) (c := c) (s := s) (p := p) (q := q) hB hC
  have hsimp :=
    actualSupport_threshold_sq_of_neg_pos_signs_cross_le_nonneg
      (α := α) (β := β) (c := c) (s := s) (p := p) (q := q)
      hβpos hc0 hp0 hs0 hq0 hcircle₁ hcircle₂ hB hC
  calc
    (α * ((1 + c + s) / 2) + β * ((1 + p + q) / 2)
          - ((|β * s - α * c| + α * s + β * c) / 2
              + (|β * q - α * p| + α * q + β * p) / 2)) ^ 2
        = ((α * (1 + p - q) + β * (1 - c + s)) / 2) ^ 2 := by rw [hexpr]
    _ = (α * (1 + p - q) + β * (1 - c + s)) ^ 2 / 4 := by ring
    _ ≤ (4 * α * β * ((1 + c + s) * (1 + p + q) - 4)) / 4 := by
      exact div_le_div_of_nonneg_right hsimp (by norm_num)
    _ = 4 * α * β *
          ((((1 : ℝ) + c + s) / 2) * (((1 : ℝ) + p + q) / 2) - 1) := by
      ring

private lemma axisSupport_q_mul_one_add_sub_sq_le
    {p q : ℝ} (_hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hcircle : p ^ 2 + q ^ 2 = 1) :
    q * (1 + p - q) ^ 2 ≤ 8 * p * (p + q - 1) := by
  nlinarith [sq_nonneg (p + q - 1), sq_nonneg (p - q), sq_nonneg (p - 1),
    sq_nonneg (q - 1), hq0]

/--
Horizontal-orientation boundary endpoint for the representative northwest
threshold.

This is the `c = 1, s = 0` boundary case for the right endpoint ratio `q / p`.
It is the coordinate-transposed companion to the vertical left-endpoint
boundary case above.
-/
lemma actualSupport_right_endpoint_threshold_of_horizontal_orientation
    {p q : ℝ}
    (hppos : 0 < p) (hq0 : 0 ≤ q)
    (hcircle : p ^ 2 + q ^ 2 = 1) :
    ((q / p) * (1 + p - q) + (1 - 1 + 0)) ^ 2
      ≤ 4 * (q / p) * ((1 + 1 + 0) * (1 + p + q) - 4) := by
  have hp0 : 0 ≤ p := le_of_lt hppos
  have hp : p ≠ 0 := ne_of_gt hppos
  have hpure : q * (1 + p - q) ^ 2 ≤ 8 * p * (p + q - 1) :=
    axisSupport_q_mul_one_add_sub_sq_le hp0 hq0 hcircle
  have hmul :
      p ^ 2 * (((q / p) * (1 + p - q) + (1 - 1 + 0)) ^ 2)
        ≤ p ^ 2 * (4 * (q / p) * ((1 + 1 + 0) * (1 + p + q) - 4)) := by
    field_simp [hp]
    nlinarith [mul_le_mul_of_nonneg_left hpure hq0]
  exact le_of_mul_le_mul_left hmul (sq_pos_of_ne_zero hp)

private lemma posNeg_leftEndpoint_chord_deficit_identity
    {p q l : ℝ} (hcircle : p ^ 2 + q ^ 2 = 1) :
    let E : ℝ → ℝ → ℝ := fun C S =>
      4 * p * q * ((1 + C + S) * (1 + p + q) - 4)
        - (q * (1 + 2 * C - p - q) + p * (1 - C - S + 2 * q)) ^ 2
    E (l * p) (1 - l * (1 - q)) =
      (1 - l) * E 0 1 + l * E p q
        + 2 * (1 - p) * (1 - q) * (1 + q) ^ 2 * l * (1 - l) := by
  dsimp
  ring_nf
  linear_combination
    l * (1 - l) * (p ^ 2 - 2 * p * q - 2 * p + 2 * q + 2) * hcircle

private lemma posNeg_leftEndpoint_chord_extra_nonneg
    {p q l : ℝ} (hp_le_one : p ≤ 1) (hq_le_one : q ≤ 1)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    0 ≤ 2 * (1 - p) * (1 - q) * (1 + q) ^ 2 * l * (1 - l) := by
  have hp : 0 ≤ 1 - p := by linarith
  have hq : 0 ≤ 1 - q := by linarith
  have hl : 0 ≤ 1 - l := by linarith
  positivity

private lemma actualSupport_pos_neg_lower_endpoint_threshold_scaled_of_pos
    {c s p q : ℝ}
    (hc0 : 0 ≤ c) (hs0 : 0 ≤ s) (hppos : 0 < p) (hq0 : 0 ≤ q)
    (hcircle₁ : c ^ 2 + s ^ 2 = 1)
    (hcircle₂ : p ^ 2 + q ^ 2 = 1)
    (horder : q * c ≤ s * p)
    (hNpos :
      0 < q * (1 + 2 * c - p - q) + p * (1 - c - s + 2 * q)) :
    (q * (1 + 2 * c - p - q) + p * (1 - c - s + 2 * q)) ^ 2
      ≤ 4 * p * q * ((1 + c + s) * (1 + p + q) - 4) := by
  let E : ℝ → ℝ → ℝ := fun C S =>
    4 * p * q * ((1 + C + S) * (1 + p + q) - 4)
      - (q * (1 + 2 * C - p - q) + p * (1 - C - S + 2 * q)) ^ 2
  let l : ℝ := c / p
  let sbar : ℝ := 1 - l * (1 - q)
  have hp0 : 0 ≤ p := le_of_lt hppos
  have hp : p ≠ 0 := ne_of_gt hppos
  have hcoords :=
    endpoint_coordinate_order_of_cross_ge hc0 hs0 hp0 hq0 hcircle₁ hcircle₂ horder
  have hcp : c ≤ p := hcoords.1
  have hq_le_s : q ≤ s := hcoords.2
  have hp_le_one : p ≤ 1 := by nlinarith [sq_nonneg q, sq_nonneg (p - 1)]
  have hq_le_one : q ≤ 1 := by nlinarith [sq_nonneg p, sq_nonneg (q - 1)]
  have hl0 : 0 ≤ l := by
    dsimp [l]
    positivity
  have hl1 : l ≤ 1 := by
    dsimp [l]
    rw [div_le_iff₀ hppos]
    simpa using hcp
  have hsbar0 : 0 ≤ sbar := by
    dsimp [sbar, l]
    field_simp [hp]
    nlinarith [mul_le_mul_of_nonneg_right hcp (sub_nonneg.mpr hq_le_one), hq0]
  have hsbar_sq_le : sbar ^ 2 ≤ s ^ 2 := by
    have hscaled : 0 ≤ p ^ 2 * (s ^ 2 - sbar ^ 2) := by
      dsimp [sbar, l]
      field_simp [hp]
      nlinarith [hcircle₁, hcircle₂,
        mul_nonneg hc0 (sub_nonneg.mpr hq_le_one),
        mul_nonneg (sub_nonneg.mpr hcp) (sub_nonneg.mpr hq_le_one)]
    have hpos : 0 < p ^ 2 := sq_pos_of_ne_zero hp
    have hdiff : 0 ≤ s ^ 2 - sbar ^ 2 :=
      nonneg_of_mul_nonneg_left (by simpa [mul_comm] using hscaled) hpos
    nlinarith
  have hsbar_le_s : sbar ≤ s := (sq_le_sq₀ hsbar0 hs0).1 hsbar_sq_le
  have hN_sbar_nonneg :
      0 ≤ q * (1 + 2 * c - p - q) + p * (1 - c - sbar + 2 * q) := by
    have hdiff :
        q * (1 + 2 * c - p - q) + p * (1 - c - sbar + 2 * q)
          - (q * (1 + 2 * c - p - q) + p * (1 - c - s + 2 * q))
        = p * (s - sbar) := by ring
    have hprod : 0 ≤ p * (s - sbar) :=
      mul_nonneg hp0 (sub_nonneg.mpr hsbar_le_s)
    nlinarith
  have hmono : E c sbar ≤ E c s := by
    have hcoef_nonneg :
        0 ≤ 4 * p * q * (1 + p + q)
          + p * ((q * (1 + 2 * c - p - q) + p * (1 - c - s + 2 * q))
            + (q * (1 + 2 * c - p - q) + p * (1 - c - sbar + 2 * q))) := by
      positivity
    have hdiff :
        E c s - E c sbar =
          (s - sbar) *
            (4 * p * q * (1 + p + q)
              + p * ((q * (1 + 2 * c - p - q) + p * (1 - c - s + 2 * q))
                + (q * (1 + 2 * c - p - q) + p * (1 - c - sbar + 2 * q)))) := by
      dsimp [E]
      ring
    have hprod := mul_nonneg (sub_nonneg.mpr hsbar_le_s) hcoef_nonneg
    exact sub_nonneg.mp (by rw [hdiff]; exact hprod)
  have hE0 : 0 ≤ E 0 1 := by
    have hendpoint :=
      actualSupport_right_endpoint_threshold_of_horizontal_orientation hppos hq0 hcircle₂
    have hscale := mul_le_mul_of_nonneg_left hendpoint (sq_nonneg p)
    have hleft :
        p ^ 2 * (((q / p) * (1 + p - q) + (1 - 1 + 0)) ^ 2)
          = (q * (1 + p - q)) ^ 2 := by
      field_simp [hp]
      ring
    have hright :
        p ^ 2 * (4 * (q / p) * ((1 + 1 + 0) * (1 + p + q) - 4))
          = 4 * p * q * ((1 + 0 + 1) * (1 + p + q) - 4) := by
      field_simp [hp]
      ring
    rw [hleft, hright] at hscale
    have hnonneg :
        0 ≤ 4 * p * q * ((1 + 0 + 1) * (1 + p + q) - 4)
          - (q * (1 + p - q)) ^ 2 := sub_nonneg.mpr hscale
    have hrewrite :
        q * (1 + 2 * 0 - p - q) + p * (1 - 0 - 1 + 2 * q)
          = q * (1 + p - q) := by ring
    have htarget :
        0 ≤ 4 * p * q * ((1 + 0 + 1) * (1 + p + q) - 4)
          - (q * (1 + 2 * 0 - p - q) + p * (1 - 0 - 1 + 2 * q)) ^ 2 := by
      rw [hrewrite]
      exact hnonneg
    simpa [E] using htarget
  have hE1 : 0 ≤ E p q := by
    have hendpoint :=
      actualSupport_right_endpoint_threshold_of_same_orientation hppos hq0 hcircle₂
    have hscale := mul_le_mul_of_nonneg_left hendpoint (sq_nonneg p)
    have hleft :
        p ^ 2 * (((q / p) * (1 + p - q) + (1 - p + q)) ^ 2)
          = (q * (1 + p - q) + p * (1 - p + q)) ^ 2 := by
      field_simp [hp]
    have hright :
        p ^ 2 * (4 * (q / p) * ((1 + p + q) * (1 + p + q) - 4))
          = 4 * p * q * ((1 + p + q) * (1 + p + q) - 4) := by
      field_simp [hp]
    rw [hleft, hright] at hscale
    have hnonneg :
        0 ≤ 4 * p * q * ((1 + p + q) * (1 + p + q) - 4)
          - (q * (1 + p - q) + p * (1 - p + q)) ^ 2 :=
      sub_nonneg.mpr hscale
    have hrewrite :
        q * (1 + 2 * p - p - q) + p * (1 - p - q + 2 * q)
          = q * (1 + p - q) + p * (1 - p + q) := by ring
    simpa [E, hrewrite] using hnonneg
  have hchord :
      E (l * p) sbar =
        (1 - l) * E 0 1 + l * E p q
          + 2 * (1 - p) * (1 - q) * (1 + q) ^ 2 * l * (1 - l) := by
    simpa [E, sbar] using
      posNeg_leftEndpoint_chord_deficit_identity (p := p) (q := q) (l := l) hcircle₂
  have hextra_nonneg :
      0 ≤ 2 * (1 - p) * (1 - q) * (1 + q) ^ 2 * l * (1 - l) :=
    posNeg_leftEndpoint_chord_extra_nonneg hp_le_one hq_le_one hl0 hl1
  have hEsbar : 0 ≤ E (l * p) sbar := by
    rw [hchord]
    exact add_nonneg
      (add_nonneg
        (mul_nonneg (sub_nonneg.mpr hl1) hE0)
        (mul_nonneg hl0 hE1))
      hextra_nonneg
  have hEc_sbar : E (l * p) sbar = E c sbar := by
    dsimp [l]
    field_simp [hp]
  have hEcs : 0 ≤ E c s := by
    have hEsbar' : 0 ≤ E c sbar := by simpa [hEc_sbar] using hEsbar
    exact le_trans hEsbar' hmono
  dsimp [E] at hEcs
  exact sub_nonneg.mp hEcs

/--
Lower-ratio endpoint for the reversed representative northwest threshold,
conditional on the endpoint threshold being positive.

The unconditional endpoint inequality is false at this lower endpoint, but
exactly in the negative-threshold regime.  This is the endpoint form needed by
the disjunctive support proof for the `pos_neg` sign interval.
-/
lemma actualSupport_lower_endpoint_threshold_of_pos_neg_cross_ge_of_pos
    {c s p q : ℝ}
    (hc0 : 0 ≤ c) (hs0 : 0 ≤ s) (hppos : 0 < p) (hq0 : 0 ≤ q)
    (hcircle₁ : c ^ 2 + s ^ 2 = 1)
    (hcircle₂ : p ^ 2 + q ^ 2 = 1)
    (horder : q * c ≤ s * p)
    (hpositive :
      0 < (q / p) * (1 + 2 * c - p - q) + (1 - c - s + 2 * q)) :
    ((q / p) * (1 + 2 * c - p - q) + (1 - c - s + 2 * q)) ^ 2
      ≤ 4 * (q / p) * ((1 + c + s) * (1 + p + q) - 4) := by
  have hp : p ≠ 0 := ne_of_gt hppos
  have hNpos :
      0 < q * (1 + 2 * c - p - q) + p * (1 - c - s + 2 * q) := by
    have hmul :=
      mul_pos hppos hpositive
    have hrewrite :
        p * ((q / p) * (1 + 2 * c - p - q) + (1 - c - s + 2 * q))
          = q * (1 + 2 * c - p - q) + p * (1 - c - s + 2 * q) := by
      field_simp [hp]
    simpa [hrewrite] using hmul
  have hscaled :=
    actualSupport_pos_neg_lower_endpoint_threshold_scaled_of_pos
      hc0 hs0 hppos hq0 hcircle₁ hcircle₂ horder hNpos
  have hmul :
      p ^ 2 *
          (((q / p) * (1 + 2 * c - p - q) + (1 - c - s + 2 * q)) ^ 2)
        ≤
          p ^ 2 *
            (4 * (q / p) * ((1 + c + s) * (1 + p + q) - 4)) := by
    have hleft :
        p ^ 2 *
            (((q / p) * (1 + 2 * c - p - q) + (1 - c - s + 2 * q)) ^ 2)
          =
            (q * (1 + 2 * c - p - q) + p * (1 - c - s + 2 * q)) ^ 2 := by
      field_simp [hp]
    have hright :
        p ^ 2 * (4 * (q / p) * ((1 + c + s) * (1 + p + q) - 4))
          = 4 * p * q * ((1 + c + s) * (1 + p + q) - 4) := by
      field_simp [hp]
    rw [hleft, hright]
    exact hscaled
  exact le_of_mul_le_mul_left hmul (sq_pos_of_ne_zero hp)

private lemma posNeg_upperEndpoint_chord_deficit_identity
    {c s l : ℝ} (hcircle : c ^ 2 + s ^ 2 = 1) :
    let E : ℝ → ℝ → ℝ := fun P Q =>
      4 * c * s * ((1 + c + s) * (1 + P + Q) - 4)
        - (s * (1 + 2 * c - P - Q) + c * (1 - c - s + 2 * Q)) ^ 2
    E (1 - l * (1 - c)) (l * s) =
      (1 - l) * E 1 0 + l * E c s
        + 2 * s ^ 2 * (1 - s) * (1 + c) * l * (1 - l) := by
  dsimp
  ring_nf
  linear_combination s ^ 2 * l * (1 - l) * hcircle

private lemma actualSupport_pos_neg_upper_endpoint_threshold_scaled_of_pos
    {c s p q : ℝ}
    (hcpos : 0 < c) (hs0 : 0 ≤ s) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hcircle₁ : c ^ 2 + s ^ 2 = 1)
    (hcircle₂ : p ^ 2 + q ^ 2 = 1)
    (horder : q * c ≤ s * p)
    (hNpos :
      0 < s * (1 + 2 * c - p - q) + c * (1 - c - s + 2 * q)) :
    (s * (1 + 2 * c - p - q) + c * (1 - c - s + 2 * q)) ^ 2
      ≤ 4 * c * s * ((1 + c + s) * (1 + p + q) - 4) := by
  by_cases hs_eq : s = 0
  · subst s
    have hc_one : c = 1 := by nlinarith [sq_nonneg (c - 1)]
    subst c
    have hq_zero : q = 0 := by nlinarith
    subst q
    have hp_one : p = 1 := by nlinarith [sq_nonneg (p - 1)]
    subst p
    norm_num at hNpos
  · let E : ℝ → ℝ → ℝ := fun P Q =>
      4 * c * s * ((1 + c + s) * (1 + P + Q) - 4)
        - (s * (1 + 2 * c - P - Q) + c * (1 - c - s + 2 * Q)) ^ 2
    let l : ℝ := q / s
    let pbar : ℝ := 1 - l * (1 - c)
    have hc0 : 0 ≤ c := le_of_lt hcpos
    have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_eq)
    have hs : s ≠ 0 := ne_of_gt hspos
    have hcoords :=
      endpoint_coordinate_order_of_cross_ge hc0 hs0 hp0 hq0 hcircle₁ hcircle₂ horder
    have hcp : c ≤ p := hcoords.1
    have hq_le_s : q ≤ s := hcoords.2
    have hc_le_one : c ≤ 1 := by nlinarith [sq_nonneg s, sq_nonneg (c - 1)]
    have hs_le_one : s ≤ 1 := by nlinarith [sq_nonneg c, sq_nonneg (s - 1)]
    have hl0 : 0 ≤ l := by
      dsimp [l]
      positivity
    have hl1 : l ≤ 1 := by
      dsimp [l]
      rw [div_le_iff₀ hspos]
      simpa using hq_le_s
    have hpbar0 : 0 ≤ pbar := by
      dsimp [pbar, l]
      field_simp [hs]
      nlinarith [mul_le_mul_of_nonneg_right hq_le_s (sub_nonneg.mpr hc_le_one), hc0]
    have hpbar_sq_le : pbar ^ 2 ≤ p ^ 2 := by
      have hscaled : 0 ≤ s ^ 2 * (p ^ 2 - pbar ^ 2) := by
        dsimp [pbar, l]
        field_simp [hs]
        nlinarith [hcircle₁, hcircle₂,
          mul_nonneg hq0 (sub_nonneg.mpr hc_le_one),
          mul_nonneg (sub_nonneg.mpr hq_le_s) (sub_nonneg.mpr hc_le_one)]
      have hpos : 0 < s ^ 2 := sq_pos_of_ne_zero hs
      have hdiff : 0 ≤ p ^ 2 - pbar ^ 2 :=
        nonneg_of_mul_nonneg_left (by simpa [mul_comm] using hscaled) hpos
      nlinarith
    have hpbar_le_p : pbar ≤ p := (sq_le_sq₀ hpbar0 hp0).1 hpbar_sq_le
    have hN_pbar_nonneg :
        0 ≤ s * (1 + 2 * c - pbar - q) + c * (1 - c - s + 2 * q) := by
      have hdiff :
          s * (1 + 2 * c - pbar - q) + c * (1 - c - s + 2 * q)
            - (s * (1 + 2 * c - p - q) + c * (1 - c - s + 2 * q))
          = s * (p - pbar) := by ring
      have hprod : 0 ≤ s * (p - pbar) :=
        mul_nonneg hs0 (sub_nonneg.mpr hpbar_le_p)
      nlinarith
    have hmono : E pbar q ≤ E p q := by
      have hcoef_nonneg :
          0 ≤ 4 * c * s * (1 + c + s)
            + s * ((s * (1 + 2 * c - p - q) + c * (1 - c - s + 2 * q))
              + (s * (1 + 2 * c - pbar - q) + c * (1 - c - s + 2 * q))) := by
        positivity
      have hdiff :
          E p q - E pbar q =
            (p - pbar) *
              (4 * c * s * (1 + c + s)
                + s * ((s * (1 + 2 * c - p - q) + c * (1 - c - s + 2 * q))
                  + (s * (1 + 2 * c - pbar - q) + c * (1 - c - s + 2 * q)))) := by
        dsimp [E]
        ring
      have hprod := mul_nonneg (sub_nonneg.mpr hpbar_le_p) hcoef_nonneg
      exact sub_nonneg.mp (by rw [hdiff]; exact hprod)
    have hE0 : 0 ≤ E 1 0 := by
      have hendpoint :=
        actualSupport_left_endpoint_threshold_of_vertical_orientation hcpos hs0 hcircle₁
      have hscale := mul_le_mul_of_nonneg_left hendpoint (sq_nonneg c)
      have hleft :
          c ^ 2 * (((s / c) * (1 + 0 - 1) + (1 - c + s)) ^ 2)
            = (c * (1 - c + s)) ^ 2 := by
        have hc : c ≠ 0 := ne_of_gt hcpos
        field_simp [hc]
        ring
      have hright :
          c ^ 2 * (4 * (s / c) * ((1 + c + s) * (1 + 0 + 1) - 4))
            = 4 * c * s * ((1 + c + s) * (1 + 1 + 0) - 4) := by
        have hc : c ≠ 0 := ne_of_gt hcpos
        field_simp [hc]
        ring
      rw [hleft, hright] at hscale
      have hnonneg :
          0 ≤ 4 * c * s * ((1 + c + s) * (1 + 1 + 0) - 4)
            - (c * (1 - c + s)) ^ 2 := sub_nonneg.mpr hscale
      have hrewrite :
          s * (1 + 2 * c - 1 - 0) + c * (1 - c - s + 2 * 0)
            = c * (1 - c + s) := by ring
      have htarget :
          0 ≤ 4 * c * s * ((1 + c + s) * (1 + 1 + 0) - 4)
            - (s * (1 + 2 * c - 1 - 0) + c * (1 - c - s + 2 * 0)) ^ 2 := by
        rw [hrewrite]
        exact hnonneg
      simpa [E] using htarget
    have hE1 : 0 ≤ E c s := by
      have hendpoint :=
        actualSupport_left_endpoint_threshold_of_same_orientation hcpos hs0 hcircle₁
      have hscale := mul_le_mul_of_nonneg_left hendpoint (sq_nonneg c)
      have hleft :
          c ^ 2 * (((s / c) * (1 + c - s) + (1 - c + s)) ^ 2)
            = (s * (1 + c - s) + c * (1 - c + s)) ^ 2 := by
        have hc : c ≠ 0 := ne_of_gt hcpos
        field_simp [hc]
      have hright :
          c ^ 2 * (4 * (s / c) * ((1 + c + s) * (1 + c + s) - 4))
            = 4 * c * s * ((1 + c + s) * (1 + c + s) - 4) := by
        have hc : c ≠ 0 := ne_of_gt hcpos
        field_simp [hc]
      rw [hleft, hright] at hscale
      have hnonneg :
          0 ≤ 4 * c * s * ((1 + c + s) * (1 + c + s) - 4)
            - (s * (1 + c - s) + c * (1 - c + s)) ^ 2 :=
        sub_nonneg.mpr hscale
      have hrewrite :
          s * (1 + 2 * c - c - s) + c * (1 - c - s + 2 * s)
            = s * (1 + c - s) + c * (1 - c + s) := by ring
      simpa [E, hrewrite] using hnonneg
    have hchord :
        E pbar q =
          (1 - l) * E 1 0 + l * E c s
            + 2 * s ^ 2 * (1 - s) * (1 + c) * l * (1 - l) := by
      have hl_mul : l * s = q := by
        dsimp [l]
        field_simp [hs]
      simpa [E, pbar, hl_mul] using
        posNeg_upperEndpoint_chord_deficit_identity (c := c) (s := s) (l := l) hcircle₁
    have hextra_nonneg :
        0 ≤ 2 * s ^ 2 * (1 - s) * (1 + c) * l * (1 - l) := by
      have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs_le_one
      have h1c : 0 ≤ 1 + c := by positivity
      have h1l : 0 ≤ 1 - l := sub_nonneg.mpr hl1
      positivity
    have hEpbar : 0 ≤ E pbar q := by
      rw [hchord]
      exact add_nonneg
        (add_nonneg
          (mul_nonneg (sub_nonneg.mpr hl1) hE0)
          (mul_nonneg hl0 hE1))
        hextra_nonneg
    have hEpq : 0 ≤ E p q := le_trans hEpbar hmono
    dsimp [E] at hEpq
    exact sub_nonneg.mp hEpq

/--
Upper-ratio endpoint for the reversed representative northwest threshold,
conditional on the endpoint threshold being positive.

As with the lower-ratio endpoint, the unconditional endpoint inequality is
false in the nonpositive-threshold regime.  The positive-threshold form is the
one needed for the disjunctive support proof for the `pos_neg` sign interval.
-/
lemma actualSupport_upper_endpoint_threshold_of_pos_neg_cross_ge_of_pos
    {c s p q : ℝ}
    (hcpos : 0 < c) (hs0 : 0 ≤ s) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hcircle₁ : c ^ 2 + s ^ 2 = 1)
    (hcircle₂ : p ^ 2 + q ^ 2 = 1)
    (horder : q * c ≤ s * p)
    (hpositive :
      0 < (s / c) * (1 + 2 * c - p - q) + (1 - c - s + 2 * q)) :
    ((s / c) * (1 + 2 * c - p - q) + (1 - c - s + 2 * q)) ^ 2
      ≤ 4 * (s / c) * ((1 + c + s) * (1 + p + q) - 4) := by
  have hc : c ≠ 0 := ne_of_gt hcpos
  have hNpos :
      0 < s * (1 + 2 * c - p - q) + c * (1 - c - s + 2 * q) := by
    have hmul :=
      mul_pos hcpos hpositive
    have hrewrite :
        c * ((s / c) * (1 + 2 * c - p - q) + (1 - c - s + 2 * q))
          = s * (1 + 2 * c - p - q) + c * (1 - c - s + 2 * q) := by
      field_simp [hc]
    simpa [hrewrite] using hmul
  have hscaled :=
    actualSupport_pos_neg_upper_endpoint_threshold_scaled_of_pos
      hcpos hs0 hp0 hq0 hcircle₁ hcircle₂ horder hNpos
  have hmul :
      c ^ 2 *
          (((s / c) * (1 + 2 * c - p - q) + (1 - c - s + 2 * q)) ^ 2)
        ≤
          c ^ 2 *
            (4 * (s / c) * ((1 + c + s) * (1 + p + q) - 4)) := by
    have hleft :
        c ^ 2 *
            (((s / c) * (1 + 2 * c - p - q) + (1 - c - s + 2 * q)) ^ 2)
          =
            (s * (1 + 2 * c - p - q) + c * (1 - c - s + 2 * q)) ^ 2 := by
      field_simp [hc]
    have hright :
        c ^ 2 * (4 * (s / c) * ((1 + c + s) * (1 + p + q) - 4))
          = 4 * c * s * ((1 + c + s) * (1 + p + q) - 4) := by
      field_simp [hc]
    rw [hleft, hright]
    exact hscaled
  exact le_of_mul_le_mul_left hmul (sq_pos_of_ne_zero hc)

/--
Reversed representative northwest sign case in the positive-threshold,
nonzero-coordinate regime.

The sign hypotheses place `α / β` between `q / p` and `s / c`.  On this
interval the endpoint inequalities are only valid on the positive part of the
linear threshold, so the proof uses
`concave_quadratic_threshold_of_conditional_endpoints` rather than the
unconditional endpoint interpolation used by the representative interval.
-/
lemma actualSupport_threshold_sq_of_pos_neg_signs_cross_ge_of_pos
    {α β c s p q : ℝ}
    (hβpos : 0 < β) (hcpos : 0 < c) (hppos : 0 < p)
    (hs0 : 0 ≤ s) (hq0 : 0 ≤ q)
    (hcircle₁ : c ^ 2 + s ^ 2 = 1)
    (hcircle₂ : p ^ 2 + q ^ 2 = 1)
    (hB : α * c ≤ β * s)
    (hC : β * q ≤ α * p)
    (hpositive :
      0 < α * (1 + 2 * c - p - q) + β * (1 - c - s + 2 * q)) :
    (α * (1 + 2 * c - p - q) + β * (1 - c - s + 2 * q)) ^ 2
      ≤ 4 * α * β * ((1 + c + s) * (1 + p + q) - 4) := by
  let A : ℝ := 1 + 2 * c - p - q
  let B : ℝ := 1 - c - s + 2 * q
  let L : ℝ := (1 + c + s) * (1 + p + q) - 4
  have hc0 : 0 ≤ c := le_of_lt hcpos
  have hp0 : 0 ≤ p := le_of_lt hppos
  have hβne : β ≠ 0 := ne_of_gt hβpos
  have hratio := ratio_bounds_of_pos_neg_signs
    (α := α) (β := β) (c := c) (s := s) (p := p) (q := q)
    hβpos hcpos hppos hB hC
  have horder : q * c ≤ s * p :=
    orientation_cross_ge_of_pos_neg_signs hβpos hcpos hppos hB hC
  have hl0 : 0 ≤ q / p := by
    positivity
  have htpos : 0 < (α / β) * A + B := by
    have hmul := mul_pos hβpos hpositive
    have hrewrite :
        β * ((α / β) * A + B) =
          α * (1 + 2 * c - p - q) + β * (1 - c - s + 2 * q) := by
      dsimp [A, B]
      field_simp [hβne]
    nlinarith
  have hendpoint :
      ((α / β) * A + B) ^ 2 ≤ 4 * (α / β) * L := by
    refine concave_quadratic_threshold_of_conditional_endpoints
      (A := A) (B := B) (L := L)
      (l := q / p) (r := s / c) (t := α / β)
      hl0 (le_trans hratio.1 hratio.2) hratio.1 hratio.2 htpos ?_ ?_
    · intro hpos
      simpa [A, B, L] using
        actualSupport_lower_endpoint_threshold_of_pos_neg_cross_ge_of_pos
          hc0 hs0 hppos hq0 hcircle₁ hcircle₂ horder hpos
    · intro hpos
      simpa [A, B, L] using
        actualSupport_upper_endpoint_threshold_of_pos_neg_cross_ge_of_pos
          hcpos hs0 hp0 hq0 hcircle₁ hcircle₂ horder hpos
  have hscale := mul_le_mul_of_nonneg_left hendpoint (sq_nonneg β)
  have hleft_scale :
      β ^ 2 * (((α / β) * A + B) ^ 2) =
        (α * (1 + 2 * c - p - q) + β * (1 - c - s + 2 * q)) ^ 2 := by
    dsimp [A, B]
    field_simp [hβne]
  have hright_scale :
      β ^ 2 * (4 * (α / β) * L) =
        4 * α * β * ((1 + c + s) * (1 + p + q) - 4) := by
    dsimp [L]
    field_simp [hβne]
  rw [hleft_scale, hright_scale] at hscale
  simpa [A, B, L, mul_comm, mul_left_comm, mul_assoc] using hscale

/--
Actual absolute-value disjunction for the reversed representative northwest
sign interval, in the nonzero-coordinate regime.
-/
lemma actualSupport_threshold_disjunction_of_pos_neg_signs_cross_ge_of_pos
    {α β c s p q : ℝ}
    (hβpos : 0 < β) (hcpos : 0 < c) (hppos : 0 < p)
    (hs0 : 0 ≤ s) (hq0 : 0 ≤ q)
    (hcircle₁ : c ^ 2 + s ^ 2 = 1)
    (hcircle₂ : p ^ 2 + q ^ 2 = 1)
    (hB : α * c ≤ β * s)
    (hC : β * q ≤ α * p) :
    α * ((1 + c + s) / 2) + β * ((1 + p + q) / 2)
        - ((|β * s - α * c| + α * s + β * c) / 2
            + (|β * q - α * p| + α * q + β * p) / 2) ≤ 0 ∨
      (α * ((1 + c + s) / 2) + β * ((1 + p + q) / 2)
          - ((|β * s - α * c| + α * s + β * c) / 2
              + (|β * q - α * p| + α * q + β * p) / 2)) ^ 2
        ≤ 4 * α * β *
          ((((1 : ℝ) + c + s) / 2) * (((1 : ℝ) + p + q) / 2) - 1) := by
  by_cases hthreshold_nonpos :
      α * ((1 + c + s) / 2) + β * ((1 + p + q) / 2)
          - ((|β * s - α * c| + α * s + β * c) / 2
              + (|β * q - α * p| + α * q + β * p) / 2) ≤ 0
  · exact Or.inl hthreshold_nonpos
  · refine Or.inr ?_
    have hthreshold_pos :
        0 <
          α * ((1 + c + s) / 2) + β * ((1 + p + q) / 2)
            - ((|β * s - α * c| + α * s + β * c) / 2
                + (|β * q - α * p| + α * q + β * p) / 2) :=
      lt_of_not_ge hthreshold_nonpos
    have hexpr :=
      actualSupport_threshold_expr_of_pos_neg_signs
        (α := α) (β := β) (c := c) (s := s) (p := p) (q := q) hB hC
    have hpositive :
        0 < α * (1 + 2 * c - p - q) + β * (1 - c - s + 2 * q) := by
      rw [hexpr] at hthreshold_pos
      nlinarith
    have hsimp :=
      actualSupport_threshold_sq_of_pos_neg_signs_cross_ge_of_pos
        (α := α) (β := β) (c := c) (s := s) (p := p) (q := q)
        hβpos hcpos hppos hs0 hq0 hcircle₁ hcircle₂ hB hC hpositive
    calc
      (α * ((1 + c + s) / 2) + β * ((1 + p + q) / 2)
            - ((|β * s - α * c| + α * s + β * c) / 2
                + (|β * q - α * p| + α * q + β * p) / 2)) ^ 2
          = ((α * (1 + 2 * c - p - q) + β * (1 - c - s + 2 * q)) / 2) ^ 2 := by
        rw [hexpr]
      _ = (α * (1 + 2 * c - p - q) + β * (1 - c - s + 2 * q)) ^ 2 / 4 := by
        ring
      _ ≤ (4 * α * β * ((1 + c + s) * (1 + p + q) - 4)) / 4 := by
        exact div_le_div_of_nonneg_right hsimp (by norm_num)
      _ = 4 * α * β *
            ((((1 : ℝ) + c + s) / 2) * (((1 : ℝ) + p + q) / 2) - 1) := by
        ring

/--
Double-negative northwest sign case in the positive-threshold,
nonzero-coordinate regime.

The sign hypotheses put `α / β` to the right of both orientation ratios.  The
linear threshold has nonpositive slope in that ratio, so the positive part of
the ray is controlled by the relevant lower endpoint and the zero of the
threshold.
-/
lemma actualSupport_threshold_sq_of_neg_neg_signs_of_pos
    {α β c s p q : ℝ}
    (hβpos : 0 < β) (hcpos : 0 < c) (hppos : 0 < p)
    (hs0 : 0 ≤ s) (hq0 : 0 ≤ q)
    (hcircle₁ : c ^ 2 + s ^ 2 = 1)
    (hcircle₂ : p ^ 2 + q ^ 2 = 1)
    (hB : β * s ≤ α * c)
    (hC : β * q ≤ α * p)
    (hpositive :
      0 < α * (1 - p - q) + β * (1 - c + s + 2 * q)) :
    (α * (1 - p - q) + β * (1 - c + s + 2 * q)) ^ 2
      ≤ 4 * α * β * ((1 + c + s) * (1 + p + q) - 4) := by
  let A : ℝ := 1 - p - q
  let B : ℝ := 1 - c + s + 2 * q
  let L : ℝ := (1 + c + s) * (1 + p + q) - 4
  have hc0 : 0 ≤ c := le_of_lt hcpos
  have hp0 : 0 ≤ p := le_of_lt hppos
  have hc : c ≠ 0 := ne_of_gt hcpos
  have hp : p ≠ 0 := ne_of_gt hppos
  have hβne : β ≠ 0 := ne_of_gt hβpos
  have hratio := ratio_bounds_of_neg_neg_signs
    (α := α) (β := β) (c := c) (s := s) (p := p) (q := q)
    hβpos hcpos hppos hB hC
  have hA_nonpos : A ≤ 0 := by
    have hpq : 1 ≤ p + q := one_le_add_of_nonneg_unit hp0 hq0 hcircle₂
    dsimp [A]
    linarith
  have hL0 : 0 ≤ L := by
    dsimp [L]
    exact actualSupport_threshold_product_sub_four_nonneg
      hc0 hs0 hp0 hq0 hcircle₁ hcircle₂
  have htpos : 0 < (α / β) * A + B := by
    have hmul := mul_pos hβpos hpositive
    have hrewrite :
        β * ((α / β) * A + B) =
          α * (1 - p - q) + β * (1 - c + s + 2 * q) := by
      dsimp [A, B]
      field_simp [hβne]
    nlinarith
  have hendpoint :
      ((α / β) * A + B) ^ 2 ≤ 4 * (α / β) * L := by
    by_cases horder_ge : q * c ≤ s * p
    · have hendpoint_pos : 0 < (s / c) * A + B := by
        have hmul := mul_le_mul_of_nonpos_right hratio.1 hA_nonpos
        nlinarith
      have hendpoint_pos' :
          0 < (s / c) * (1 + 2 * c - p - q) + (1 - c - s + 2 * q) := by
        have hrewrite :
            (s / c) * (1 + 2 * c - p - q) + (1 - c - s + 2 * q)
              = (s / c) * A + B := by
          dsimp [A, B]
          field_simp [hc]
          ring
        rwa [hrewrite]
      have hleft :
          ((s / c) * A + B) ^ 2 ≤ 4 * (s / c) * L := by
        have hupper :=
          actualSupport_upper_endpoint_threshold_of_pos_neg_cross_ge_of_pos
            hcpos hs0 hp0 hq0 hcircle₁ hcircle₂ horder_ge hendpoint_pos'
        have hrewrite :
            (s / c) * (1 + 2 * c - p - q) + (1 - c - s + 2 * q)
              = (s / c) * A + B := by
          dsimp [A, B]
          field_simp [hc]
          ring
        simpa [L, hrewrite] using hupper
      exact concave_quadratic_threshold_of_left_endpoint_nonpos_slope
        (A := A) (B := B) (L := L) (l := s / c) (t := α / β)
        (by positivity) hratio.1 hA_nonpos hL0 htpos hleft
    · have horder_le : p * s ≤ q * c := by nlinarith
      have hright_endpoint :=
        actualSupport_right_endpoint_threshold_of_cross_le
          hc0 hs0 hppos hq0 hcircle₁ hcircle₂ horder_le
      have hleft :
          ((q / p) * A + B) ^ 2 ≤ 4 * (q / p) * L := by
        have hrewrite :
            (q / p) * A + B = (q / p) * (1 + p - q) + (1 - c + s) := by
          dsimp [A, B]
          field_simp [hp]
          ring
        simpa [L, hrewrite] using hright_endpoint
      exact concave_quadratic_threshold_of_left_endpoint_nonpos_slope
        (A := A) (B := B) (L := L) (l := q / p) (t := α / β)
        (by positivity) hratio.2 hA_nonpos hL0 htpos hleft
  have hscale := mul_le_mul_of_nonneg_left hendpoint (sq_nonneg β)
  have hleft_scale :
      β ^ 2 * (((α / β) * A + B) ^ 2) =
        (α * (1 - p - q) + β * (1 - c + s + 2 * q)) ^ 2 := by
    dsimp [A, B]
    field_simp [hβne]
  have hright_scale :
      β ^ 2 * (4 * (α / β) * L) =
        4 * α * β * ((1 + c + s) * (1 + p + q) - 4) := by
    dsimp [L]
    field_simp [hβne]
  rw [hleft_scale, hright_scale] at hscale
  simpa [A, B, L, mul_comm, mul_left_comm, mul_assoc] using hscale

/--
Actual absolute-value disjunction for the double-negative northwest sign case.

Both zero-coordinate boundaries contradict the sign hypotheses and `β > 0`, so
the positive branch reduces to the nonzero-coordinate one-sided ray wrapper.
-/
lemma actualSupport_threshold_disjunction_of_neg_neg_signs_nonneg
    {α β c s p q : ℝ}
    (hβpos : 0 < β) (hc0 : 0 ≤ c) (hp0 : 0 ≤ p)
    (hs0 : 0 ≤ s) (hq0 : 0 ≤ q)
    (hcircle₁ : c ^ 2 + s ^ 2 = 1)
    (hcircle₂ : p ^ 2 + q ^ 2 = 1)
    (hB : β * s ≤ α * c)
    (hC : β * q ≤ α * p) :
    α * ((1 + c + s) / 2) + β * ((1 + p + q) / 2)
        - ((|β * s - α * c| + α * s + β * c) / 2
            + (|β * q - α * p| + α * q + β * p) / 2) ≤ 0 ∨
      (α * ((1 + c + s) / 2) + β * ((1 + p + q) / 2)
          - ((|β * s - α * c| + α * s + β * c) / 2
              + (|β * q - α * p| + α * q + β * p) / 2)) ^ 2
        ≤ 4 * α * β *
          ((((1 : ℝ) + c + s) / 2) * (((1 : ℝ) + p + q) / 2) - 1) := by
  by_cases hc_eq : c = 0
  · subst c
    have hs_one : s = 1 := by nlinarith [sq_nonneg (s - 1)]
    subst s
    nlinarith
  · have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc_eq)
    by_cases hp_eq : p = 0
    · subst p
      have hq_one : q = 1 := by nlinarith [sq_nonneg (q - 1)]
      subst q
      nlinarith
    · have hppos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp_eq)
      by_cases hthreshold_nonpos :
          α * ((1 + c + s) / 2) + β * ((1 + p + q) / 2)
              - ((|β * s - α * c| + α * s + β * c) / 2
                  + (|β * q - α * p| + α * q + β * p) / 2) ≤ 0
      · exact Or.inl hthreshold_nonpos
      · refine Or.inr ?_
        have hthreshold_pos :
            0 <
              α * ((1 + c + s) / 2) + β * ((1 + p + q) / 2)
                - ((|β * s - α * c| + α * s + β * c) / 2
                    + (|β * q - α * p| + α * q + β * p) / 2) :=
          lt_of_not_ge hthreshold_nonpos
        have hexpr :=
          actualSupport_threshold_expr_of_neg_neg_signs
            (α := α) (β := β) (c := c) (s := s) (p := p) (q := q) hB hC
        have hpositive :
            0 < α * (1 - p - q) + β * (1 - c + s + 2 * q) := by
          rw [hexpr] at hthreshold_pos
          nlinarith
        have hsimp :=
          actualSupport_threshold_sq_of_neg_neg_signs_of_pos
            (α := α) (β := β) (c := c) (s := s) (p := p) (q := q)
            hβpos hcpos hppos hs0 hq0 hcircle₁ hcircle₂ hB hC hpositive
        calc
          (α * ((1 + c + s) / 2) + β * ((1 + p + q) / 2)
                - ((|β * s - α * c| + α * s + β * c) / 2
                    + (|β * q - α * p| + α * q + β * p) / 2)) ^ 2
              = ((α * (1 - p - q) + β * (1 - c + s + 2 * q)) / 2) ^ 2 := by
            rw [hexpr]
          _ = (α * (1 - p - q) + β * (1 - c + s + 2 * q)) ^ 2 / 4 := by
            ring
          _ ≤ (4 * α * β * ((1 + c + s) * (1 + p + q) - 4)) / 4 := by
            exact div_le_div_of_nonneg_right hsimp (by norm_num)
          _ = 4 * α * β *
                ((((1 : ℝ) + c + s) / 2) * (((1 : ℝ) + p + q) / 2) - 1) := by
            ring

/--
Double-positive northwest sign case in the positive-threshold,
nonzero-coordinate regime.

The sign hypotheses put `α / β` to the left of both orientation ratios.  The
linear threshold has positive slope in that ratio, so the positive part is
controlled by the zero of the threshold and the relevant upper endpoint.
-/
lemma actualSupport_threshold_sq_of_pos_pos_signs_of_pos
    {α β c s p q : ℝ}
    (hβpos : 0 < β) (hcpos : 0 < c) (hppos : 0 < p)
    (hs0 : 0 ≤ s) (hq0 : 0 ≤ q)
    (hcircle₁ : c ^ 2 + s ^ 2 = 1)
    (hcircle₂ : p ^ 2 + q ^ 2 = 1)
    (hB : α * c ≤ β * s)
    (hC : α * p ≤ β * q)
    (hpositive :
      0 < α * (1 + 2 * c + p - q) + β * (1 - c - s)) :
    (α * (1 + 2 * c + p - q) + β * (1 - c - s)) ^ 2
      ≤ 4 * α * β * ((1 + c + s) * (1 + p + q) - 4) := by
  let A : ℝ := 1 + 2 * c + p - q
  let B : ℝ := 1 - c - s
  let L : ℝ := (1 + c + s) * (1 + p + q) - 4
  have hc0 : 0 ≤ c := le_of_lt hcpos
  have hp0 : 0 ≤ p := le_of_lt hppos
  have hc : c ≠ 0 := ne_of_gt hcpos
  have hp : p ≠ 0 := ne_of_gt hppos
  have hβne : β ≠ 0 := ne_of_gt hβpos
  have hratio := ratio_bounds_of_pos_pos_signs
    (α := α) (β := β) (c := c) (s := s) (p := p) (q := q)
    hβpos hcpos hppos hB hC
  have hq_le_one : q ≤ 1 := by nlinarith [sq_nonneg p, sq_nonneg (q - 1)]
  have hApos : 0 < A := by
    dsimp [A]
    nlinarith
  have hB_nonpos : B ≤ 0 := by
    have hcs : 1 ≤ c + s := one_le_add_of_nonneg_unit hc0 hs0 hcircle₁
    dsimp [B]
    linarith
  have hL0 : 0 ≤ L := by
    dsimp [L]
    exact actualSupport_threshold_product_sub_four_nonneg
      hc0 hs0 hp0 hq0 hcircle₁ hcircle₂
  have htpos : 0 < (α / β) * A + B := by
    have hmul := mul_pos hβpos hpositive
    have hrewrite :
        β * ((α / β) * A + B) =
          α * (1 + 2 * c + p - q) + β * (1 - c - s) := by
      dsimp [A, B]
      field_simp [hβne]
    nlinarith
  have hendpoint :
      ((α / β) * A + B) ^ 2 ≤ 4 * (α / β) * L := by
    by_cases horder_le : p * s ≤ q * c
    · have hleft_endpoint :=
        actualSupport_left_endpoint_threshold_of_cross_le
          hcpos hs0 hp0 hq0 hcircle₁ hcircle₂ horder_le
      have hright :
          ((s / c) * A + B) ^ 2 ≤ 4 * (s / c) * L := by
        have hrewrite :
            (s / c) * A + B = (s / c) * (1 + p - q) + (1 - c + s) := by
          dsimp [A, B]
          field_simp [hc]
          ring
        simpa [L, hrewrite] using hleft_endpoint
      exact concave_quadratic_threshold_of_right_endpoint_pos_slope
        (A := A) (B := B) (L := L) (r := s / c) (t := α / β)
        hratio.1 hApos hB_nonpos hL0 htpos hright
    · have horder_ge : q * c ≤ s * p := by nlinarith
      have hendpoint_pos : 0 < (q / p) * A + B := by
        have hmul := mul_le_mul_of_nonneg_right hratio.2 (le_of_lt hApos)
        nlinarith
      have hendpoint_pos' :
          0 < (q / p) * (1 + 2 * c - p - q) + (1 - c - s + 2 * q) := by
        have hrewrite :
            (q / p) * (1 + 2 * c - p - q) + (1 - c - s + 2 * q)
              = (q / p) * A + B := by
          dsimp [A, B]
          field_simp [hp]
          ring
        rwa [hrewrite]
      have hright :
          ((q / p) * A + B) ^ 2 ≤ 4 * (q / p) * L := by
        have hlower :=
          actualSupport_lower_endpoint_threshold_of_pos_neg_cross_ge_of_pos
            hc0 hs0 hppos hq0 hcircle₁ hcircle₂ horder_ge hendpoint_pos'
        have hrewrite :
            (q / p) * (1 + 2 * c - p - q) + (1 - c - s + 2 * q)
              = (q / p) * A + B := by
          dsimp [A, B]
          field_simp [hp]
          ring
        simpa [L, hrewrite] using hlower
      exact concave_quadratic_threshold_of_right_endpoint_pos_slope
        (A := A) (B := B) (L := L) (r := q / p) (t := α / β)
        hratio.2 hApos hB_nonpos hL0 htpos hright
  have hscale := mul_le_mul_of_nonneg_left hendpoint (sq_nonneg β)
  have hleft_scale :
      β ^ 2 * (((α / β) * A + B) ^ 2) =
        (α * (1 + 2 * c + p - q) + β * (1 - c - s)) ^ 2 := by
    dsimp [A, B]
    field_simp [hβne]
  have hright_scale :
      β ^ 2 * (4 * (α / β) * L) =
        4 * α * β * ((1 + c + s) * (1 + p + q) - 4) := by
    dsimp [L]
    field_simp [hβne]
  rw [hleft_scale, hright_scale] at hscale
  simpa [A, B, L, mul_comm, mul_left_comm, mul_assoc] using hscale

private lemma axisSupport_q_mul_one_add_sub_le
    {p q : ℝ} (_hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hcircle : p ^ 2 + q ^ 2 = 1) :
    q * (1 + p - q) ≤ 4 * (p + q - 1) := by
  nlinarith [sq_nonneg (p + q - 1), sq_nonneg (p - q), sq_nonneg (p - 1),
    sq_nonneg (q - 1), hq0]

private lemma axisRight_actualSupport_threshold_sq_of_le
    {α β p q : ℝ}
    (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β)
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hcircle : p ^ 2 + q ^ 2 = 1)
    (hcase : α * p ≤ β * q)
    (hMpos :
      0 <
        α + β * ((1 + p + q) / 2)
          - ((α + β) / 2
              + (β * q - α * p + α * q + β * p) / 2)) :
      (α + β * ((1 + p + q) / 2)
          - ((α + β) / 2
              + (β * q - α * p + α * q + β * p) / 2)) ^ 2
        ≤ 4 * α * β * (((1 + p + q) / 2) - 1) := by
  let L : ℝ := (1 + p - q) ^ 2
  have hpure : q * L ≤ 8 * p * (p + q - 1) := by
    simpa [L] using axisSupport_q_mul_one_add_sub_sq_le hp0 hq0 hcircle
  by_cases hp_eq : p = 0
  · subst p
    have hq_one : q = 1 := by nlinarith [sq_nonneg (q - 1)]
    subst q
    nlinarith
  · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp_eq)
    have hL_nonneg : 0 ≤ L := by dsimp [L]; positivity
    have hα_L_nonneg : 0 ≤ α * L := mul_nonneg hα0 hL_nonneg
    have hsign_mul : α * p * (α * L) ≤ β * q * (α * L) :=
      mul_le_mul_of_nonneg_right hcase hα_L_nonneg
    have hαβ_nonneg : 0 ≤ α * β := mul_nonneg hα0 hβ0
    have hpure_mul : α * β * (q * L) ≤ α * β * (8 * p * (p + q - 1)) :=
      mul_le_mul_of_nonneg_left hpure hαβ_nonneg
    have hmul :
        p * (α ^ 2 * L) ≤ p * (8 * α * β * (p + q - 1)) := by
      nlinarith
    have hmain : α ^ 2 * L ≤ 8 * α * β * (p + q - 1) :=
      le_of_mul_le_mul_left hmul hp_pos
    dsimp [L] at hmain
    nlinarith

private lemma axisRight_actualSupport_threshold_sq_of_ge
    {α β p q : ℝ}
    (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β)
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hcircle : p ^ 2 + q ^ 2 = 1)
    (hcase : β * q ≤ α * p)
    (hMpos :
      0 <
        α + β * ((1 + p + q) / 2)
          - ((α + β) / 2
              + (α * p - β * q + α * q + β * p) / 2)) :
      (α + β * ((1 + p + q) / 2)
          - ((α + β) / 2
              + (α * p - β * q + α * q + β * p) / 2)) ^ 2
        ≤ 4 * α * β * (((1 + p + q) / 2) - 1) := by
  have hP_nonneg : 0 ≤ p + q - 1 := by
    nlinarith [sq_nonneg (p + q - 1), mul_nonneg hp0 hq0]
  have hpure_linear :
      q * (1 + p - q) ≤ 4 * (p + q - 1) :=
    axisSupport_q_mul_one_add_sub_le hp0 hq0 hcircle
  let L : ℝ := α * (1 - p - q) + 2 * β * q
  have hLpos : 0 < L := by
    dsimp [L]
    nlinarith [hMpos]
  have hL_nonneg : 0 ≤ L := le_of_lt hLpos
  have hL_le_β : L ≤ 2 * β * q := by
    dsimp [L]
    nlinarith [mul_nonneg hα0 hP_nonneg]
  have hL_le_α : L ≤ α * (1 + p - q) := by
    dsimp [L]
    nlinarith [hcase]
  have hβupper_nonneg : 0 ≤ 2 * β * q := by positivity
  have hL_sq_le :
      L ^ 2 ≤ (2 * β * q) * (α * (1 + p - q)) := by
    have hmul := mul_le_mul hL_le_β hL_le_α hL_nonneg hβupper_nonneg
    nlinarith
  have hlinear_mul :
      2 * α * β * (q * (1 + p - q)) ≤
        2 * α * β * (4 * (p + q - 1)) := by
    have hcoef_nonneg : 0 ≤ 2 * α * β := by positivity
    exact mul_le_mul_of_nonneg_left hpure_linear hcoef_nonneg
  have hmain : L ^ 2 ≤ 8 * α * β * (p + q - 1) := by
    nlinarith
  dsimp [L] at hmain
  nlinarith

/--
Actual-support northwest threshold when the right square is axis-aligned.

This proves the remaining support disjunction in the subcase `H = 1`: the
right square contributes axis support `(α + β) / 2`, while the upper square has
an arbitrary nonnegative displayed orientation `(p, q)`.
-/
lemma axisRight_actualSupport_threshold_disjunction
    {α β p q : ℝ}
    (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β)
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hcircle : p ^ 2 + q ^ 2 = 1) :
    α + β * ((1 + p + q) / 2)
        - ((α + β) / 2
            + (|β * q - α * p| + α * q + β * p) / 2) ≤ 0 ∨
      (α + β * ((1 + p + q) / 2)
          - ((α + β) / 2
              + (|β * q - α * p| + α * q + β * p) / 2)) ^ 2
        ≤ 4 * α * β * (((1 + p + q) / 2) - 1) := by
  by_cases hthreshold_nonpos :
      α + β * ((1 + p + q) / 2)
        - ((α + β) / 2
            + (|β * q - α * p| + α * q + β * p) / 2) ≤ 0
  · exact Or.inl hthreshold_nonpos
  · have hMpos :
        0 <
          α + β * ((1 + p + q) / 2)
            - ((α + β) / 2
                + (|β * q - α * p| + α * q + β * p) / 2) :=
      lt_of_not_ge hthreshold_nonpos
    refine Or.inr ?_
    by_cases hcase : α * p ≤ β * q
    · have habs : |β * q - α * p| = β * q - α * p :=
        abs_of_nonneg (by linarith)
      rw [habs] at hMpos ⊢
      exact axisRight_actualSupport_threshold_sq_of_le
        hα0 hβ0 hp0 hq0 hcircle hcase hMpos
    · have hcase' : β * q ≤ α * p := le_of_not_ge hcase
      have habs : |β * q - α * p| = α * p - β * q :=
        calc
          |β * q - α * p| = -(β * q - α * p) := abs_of_nonpos (by nlinarith)
          _ = α * p - β * q := by ring
      rw [habs] at hMpos ⊢
      exact axisRight_actualSupport_threshold_sq_of_ge
        hα0 hβ0 hp0 hq0 hcircle hcase' hMpos

/--
Actual-support northwest threshold when the upper square is axis-aligned.

This is the coordinate-transposed companion to
`axisRight_actualSupport_threshold_disjunction`: the right square has an
arbitrary nonnegative displayed orientation `(c, s)`, while the upper square
contributes axis support `(α + β) / 2`.
-/
lemma axisUpper_actualSupport_threshold_disjunction
    {α β c s : ℝ}
    (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β)
    (hc0 : 0 ≤ c) (hs0 : 0 ≤ s)
    (hcircle : c ^ 2 + s ^ 2 = 1) :
    α * ((1 + c + s) / 2) + β
        - ((|β * s - α * c| + α * s + β * c) / 2
            + (α + β) / 2) ≤ 0 ∨
      (α * ((1 + c + s) / 2) + β
          - ((|β * s - α * c| + α * s + β * c) / 2
              + (α + β) / 2)) ^ 2
        ≤ 4 * α * β * (((1 + c + s) / 2) - 1) := by
  have h :=
    axisRight_actualSupport_threshold_disjunction
      (α := β) (β := α) (p := s) (q := c)
      hβ0 hα0 hs0 hc0 (by nlinarith [hcircle])
  simpa [abs_sub_comm, add_comm, add_left_comm, add_assoc, mul_comm,
    mul_left_comm, mul_assoc] using h

/--
Actual absolute-value disjunction for the reversed representative northwest
sign interval with merely nonnegative displayed coordinates.

The nonzero-coordinate case is the interval wrapper above.  The boundary
`p = 0` contradicts the sign condition and `β > 0`; the boundary `c = 0`
reduces to the already checked axis-right support disjunction.
-/
lemma actualSupport_threshold_disjunction_of_pos_neg_signs_nonneg
    {α β c s p q : ℝ}
    (hβpos : 0 < β) (hc0 : 0 ≤ c) (hp0 : 0 ≤ p)
    (hs0 : 0 ≤ s) (hq0 : 0 ≤ q)
    (hcircle₁ : c ^ 2 + s ^ 2 = 1)
    (hcircle₂ : p ^ 2 + q ^ 2 = 1)
    (hB : α * c ≤ β * s)
    (hC : β * q ≤ α * p) :
    α * ((1 + c + s) / 2) + β * ((1 + p + q) / 2)
        - ((|β * s - α * c| + α * s + β * c) / 2
            + (|β * q - α * p| + α * q + β * p) / 2) ≤ 0 ∨
      (α * ((1 + c + s) / 2) + β * ((1 + p + q) / 2)
          - ((|β * s - α * c| + α * s + β * c) / 2
              + (|β * q - α * p| + α * q + β * p) / 2)) ^ 2
        ≤ 4 * α * β *
          ((((1 : ℝ) + c + s) / 2) * (((1 : ℝ) + p + q) / 2) - 1) := by
  by_cases hp_eq : p = 0
  · subst p
    have hq_one : q = 1 := by nlinarith [sq_nonneg (q - 1)]
    subst q
    nlinarith
  · have hppos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp_eq)
    by_cases hc_eq : c = 0
    · subst c
      have hs_one : s = 1 := by nlinarith [sq_nonneg (s - 1)]
      subst s
      have hα0 : 0 ≤ α := by
        have hβq0 : 0 ≤ β * q := mul_nonneg (le_of_lt hβpos) hq0
        have hαp0 : 0 ≤ α * p := le_trans hβq0 hC
        exact nonneg_of_mul_nonneg_right (by simpa [mul_comm] using hαp0) hppos
      have haxis :=
        axisRight_actualSupport_threshold_disjunction
          (α := α) (β := β) (p := p) (q := q)
          hα0 (le_of_lt hβpos) hp0 hq0 hcircle₂
      have hβabs : |β| = β := abs_of_pos hβpos
      simpa [hβabs, add_comm, add_left_comm, add_assoc, mul_comm,
        mul_left_comm, mul_assoc] using haxis
    · have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc_eq)
      exact actualSupport_threshold_disjunction_of_pos_neg_signs_cross_ge_of_pos
        hβpos hcpos hppos hs0 hq0 hcircle₁ hcircle₂ hB hC

/--
Actual absolute-value disjunction for the double-positive northwest sign case.

At the two zero-coordinate boundaries this is exactly one of the checked axis
support disjunctions.  The explicit `0 <= α` hypothesis is the ambient
nonnegative-weight assumption needed for those axis boundary reductions.
-/
lemma actualSupport_threshold_disjunction_of_pos_pos_signs_nonneg
    {α β c s p q : ℝ}
    (hα0 : 0 ≤ α) (hβpos : 0 < β) (hc0 : 0 ≤ c) (hp0 : 0 ≤ p)
    (hs0 : 0 ≤ s) (hq0 : 0 ≤ q)
    (hcircle₁ : c ^ 2 + s ^ 2 = 1)
    (hcircle₂ : p ^ 2 + q ^ 2 = 1)
    (hB : α * c ≤ β * s)
    (hC : α * p ≤ β * q) :
    α * ((1 + c + s) / 2) + β * ((1 + p + q) / 2)
        - ((|β * s - α * c| + α * s + β * c) / 2
            + (|β * q - α * p| + α * q + β * p) / 2) ≤ 0 ∨
      (α * ((1 + c + s) / 2) + β * ((1 + p + q) / 2)
          - ((|β * s - α * c| + α * s + β * c) / 2
              + (|β * q - α * p| + α * q + β * p) / 2)) ^ 2
        ≤ 4 * α * β *
          ((((1 : ℝ) + c + s) / 2) * (((1 : ℝ) + p + q) / 2) - 1) := by
  by_cases hc_eq : c = 0
  · subst c
    have hs_one : s = 1 := by nlinarith [sq_nonneg (s - 1)]
    subst s
    have haxis :=
      axisRight_actualSupport_threshold_disjunction
        (α := α) (β := β) (p := p) (q := q)
        hα0 (le_of_lt hβpos) hp0 hq0 hcircle₂
    have hβabs : |β| = β := abs_of_pos hβpos
    simpa [hβabs, add_comm, add_left_comm, add_assoc, mul_comm,
      mul_left_comm, mul_assoc] using haxis
  · have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc_eq)
    by_cases hp_eq : p = 0
    · subst p
      have hq_one : q = 1 := by nlinarith [sq_nonneg (q - 1)]
      subst q
      have haxis :=
        axisUpper_actualSupport_threshold_disjunction
          (α := α) (β := β) (c := c) (s := s)
          hα0 (le_of_lt hβpos) hc0 hs0 hcircle₁
      have hβabs : |β| = β := abs_of_pos hβpos
      simpa [hβabs, add_comm, add_left_comm, add_assoc, mul_comm,
        mul_left_comm, mul_assoc] using haxis
    · have hppos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp_eq)
      by_cases hthreshold_nonpos :
          α * ((1 + c + s) / 2) + β * ((1 + p + q) / 2)
              - ((|β * s - α * c| + α * s + β * c) / 2
                  + (|β * q - α * p| + α * q + β * p) / 2) ≤ 0
      · exact Or.inl hthreshold_nonpos
      · refine Or.inr ?_
        have hthreshold_pos :
            0 <
              α * ((1 + c + s) / 2) + β * ((1 + p + q) / 2)
                - ((|β * s - α * c| + α * s + β * c) / 2
                    + (|β * q - α * p| + α * q + β * p) / 2) :=
          lt_of_not_ge hthreshold_nonpos
        have hexpr :=
          actualSupport_threshold_expr_of_pos_pos_signs
            (α := α) (β := β) (c := c) (s := s) (p := p) (q := q) hB hC
        have hpositive :
            0 < α * (1 + 2 * c + p - q) + β * (1 - c - s) := by
          rw [hexpr] at hthreshold_pos
          nlinarith
        have hsimp :=
          actualSupport_threshold_sq_of_pos_pos_signs_of_pos
            (α := α) (β := β) (c := c) (s := s) (p := p) (q := q)
            hβpos hcpos hppos hs0 hq0 hcircle₁ hcircle₂ hB hC hpositive
        calc
          (α * ((1 + c + s) / 2) + β * ((1 + p + q) / 2)
                - ((|β * s - α * c| + α * s + β * c) / 2
                    + (|β * q - α * p| + α * q + β * p) / 2)) ^ 2
              = ((α * (1 + 2 * c + p - q) + β * (1 - c - s)) / 2) ^ 2 := by
            rw [hexpr]
          _ = (α * (1 + 2 * c + p - q) + β * (1 - c - s)) ^ 2 / 4 := by
            ring
          _ ≤ (4 * α * β * ((1 + c + s) * (1 + p + q) - 4)) / 4 := by
            exact div_le_div_of_nonneg_right hsimp (by norm_num)
          _ = 4 * α * β *
                ((((1 : ℝ) + c + s) / 2) * (((1 : ℝ) + p + q) / 2) - 1) := by
            ring

/--
Complete northwest actual-support threshold disjunction for nonnegative
first-quadrant orientations and nonnegative separator weights.

This packages the four absolute-value sign branches into the single scalar
form consumed by the adjacent-contact center-area argument.
-/
lemma actualSupport_threshold_disjunction_nonneg
    {α β c s p q : ℝ}
    (hα0 : 0 ≤ α) (hβpos : 0 < β) (hc0 : 0 ≤ c) (hp0 : 0 ≤ p)
    (hs0 : 0 ≤ s) (hq0 : 0 ≤ q)
    (hcircle₁ : c ^ 2 + s ^ 2 = 1)
    (hcircle₂ : p ^ 2 + q ^ 2 = 1) :
    α * ((1 + c + s) / 2) + β * ((1 + p + q) / 2)
        - ((|β * s - α * c| + α * s + β * c) / 2
            + (|β * q - α * p| + α * q + β * p) / 2) ≤ 0 ∨
      (α * ((1 + c + s) / 2) + β * ((1 + p + q) / 2)
          - ((|β * s - α * c| + α * s + β * c) / 2
              + (|β * q - α * p| + α * q + β * p) / 2)) ^ 2
        ≤ 4 * α * β *
          ((((1 : ℝ) + c + s) / 2) * (((1 : ℝ) + p + q) / 2) - 1) := by
  by_cases hB : β * s ≤ α * c
  · by_cases hC : α * p ≤ β * q
    · exact actualSupport_threshold_disjunction_of_neg_pos_signs_nonneg
        hβpos hc0 hp0 hs0 hq0 hcircle₁ hcircle₂ hB hC
    · have hC' : β * q ≤ α * p := le_of_not_ge hC
      exact actualSupport_threshold_disjunction_of_neg_neg_signs_nonneg
        hβpos hc0 hp0 hs0 hq0 hcircle₁ hcircle₂ hB hC'
  · have hB' : α * c ≤ β * s := le_of_not_ge hB
    by_cases hC : α * p ≤ β * q
    · exact actualSupport_threshold_disjunction_of_pos_pos_signs_nonneg
        hα0 hβpos hc0 hp0 hs0 hq0 hcircle₁ hcircle₂ hB' hC
    · have hC' : β * q ≤ α * p := le_of_not_ge hC
      exact actualSupport_threshold_disjunction_of_pos_neg_signs_nonneg
        hβpos hc0 hp0 hs0 hq0 hcircle₁ hcircle₂ hB' hC'

/--
Guardrail for the remaining northwest-support calculation.

The arbitrary-orientation two-square support threshold cannot be proved by
bounding each outside square's positive contribution independently.  Already
for weights `(α, β) = (1, 0)` and an axis-aligned displayed orientation, the
single-square positive contribution is strictly positive while the corresponding
one-square threshold side is zero.
-/
theorem single_actualSupport_positive_part_bound_counterexample :
    ∃ α β c s : ℝ,
      0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ c ∧ 0 ≤ s ∧ c ^ 2 + s ^ 2 = 1 ∧
      0 <
        α * ((1 + c + s) / 2)
          - ((|β * s - α * c| + α * s + β * c) / 2) ∧
      ¬
        (α * ((1 + c + s) / 2)
            - ((|β * s - α * c| + α * s + β * c) / 2)) ^ 2
          ≤ 2 * α * β * (((1 + c + s) / 2) - 1) := by
  refine ⟨1, 0, 1, 0, ?_⟩
  norm_num

end ElementaryObstructions

end SquareFacts
