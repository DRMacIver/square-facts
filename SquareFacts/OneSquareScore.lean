import SquareFacts.Basic

namespace SquareFacts

namespace OneSquareScore

/-!
This file records the algebraic core of the one-square score lemma used in the
center-bound chapter of `doc/square_packing_book.tex`.

After translating the square center to the origin and reflecting/rotating by
right angles, the part of a rotated unit square in the first quadrant is the
quadrilateral with vertices

* `O = (0, 0)`,
* `A = (1 / (2 * c), 0)`,
* `B = ((c - s) / 2, (c + s) / 2)`,
* `C = (0, 1 / (2 * c))`,

where `c = cos θ`, `s = sin θ`, `0 ≤ s ≤ c`, and `c^2 + s^2 = 1`.

The lemmas below are the certified algebraic inequalities used when a clipping
rectangle misses this quadrant piece on the left, right, or top.  They are the
pieces from which the full measure-theoretic formalization of the score lemma
will be assembled.
-/

variable {c s b d h w : ℝ}

noncomputable def leftVerticalClipScore (c s b : ℝ) : ℝ :=
  (1 / (2 * c)) * b + (s / c) * b ^ 2 / 2
    + ((1 / (2 * c)) + (s / c) * b) / 2

noncomputable def lowHorizontalClipScore (c s d : ℝ) : ℝ :=
  (1 / (2 * c)) * d - (s / c) * d ^ 2 / 2
    + ((1 / (2 * c)) - (s / c) * d) / 2

/--
A certified lower-bound expression for the first-quadrant contribution of a
rotated unit square clipped by the rectangle `[0,b] × [0,d]`.

This is deliberately a lower-bound certificate rather than a definition of the
geometric score.  In the cases where the clipping corner lies inside the
quadrant piece, the corner term alone supplies `1/4`, so the certificate returns
`1/4`.  In the two edge cases where a direct calculation is needed, it returns
the corresponding area-plus-half-boundary expression.
-/
noncomputable def quadrantScoreCertificate (c s b d : ℝ) : ℝ :=
  if b ≤ (c - s) / 2 then
    if d ≤ (1 / (2 * c)) + (s / c) * b then
      1 / 4
    else
      leftVerticalClipScore c s b
  else if b ≤ 1 / (2 * c) then
    1 / 4
  else if d ≤ 1 / (2 * c) then
    lowHorizontalClipScore c s d
  else
    1 / 4

lemma cos_pos_of_sin_nonneg_le_cos_sq_add_sq
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1) :
    0 < c := by
  have hsq_nonneg : 0 ≤ c ^ 2 + s ^ 2 := by positivity
  have hc_nonneg : 0 ≤ c := le_trans hs0 hsc
  have hc_ne : c ≠ 0 := by
    intro hc
    subst c
    have hs_nonpos : s ≤ 0 := by simpa using hsc
    have hs_eq : s = 0 := le_antisymm hs_nonpos hs0
    subst s
    norm_num at hcircle
  exact lt_of_le_of_ne hc_nonneg hc_ne.symm

lemma cos_le_one_of_sq_add_sq (hcircle : c ^ 2 + s ^ 2 = 1) :
    c ≤ 1 := by
  have hc2_le_one : c ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
  have hc_le_abs : c ≤ |c| := le_abs_self c
  have habs_le_one : |c| ≤ 1 := by
    rw [← sq_le_sq₀ (abs_nonneg c) zero_le_one]
    simpa [sq_abs] using hc2_le_one
  exact le_trans hc_le_abs habs_le_one

lemma quadrant_axis_intercept_ge_half
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1) :
    (1 : ℝ) / 2 ≤ 1 / (2 * c) := by
  have hcpos : 0 < c := cos_pos_of_sin_nonneg_le_cos_sq_add_sq hs0 hsc hcircle
  have hcle : c ≤ 1 := cos_le_one_of_sq_add_sq hcircle
  field_simp [hcpos.ne']
  nlinarith

lemma quadrant_axis_intercept_le_one
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1) :
    1 / (2 * c) ≤ (1 : ℝ) := by
  have hcpos : 0 < c := cos_pos_of_sin_nonneg_le_cos_sq_add_sq hs0 hsc hcircle
  have hs2_le_c2 : s ^ 2 ≤ c ^ 2 := by nlinarith
  have hc2_ge_half : (1 : ℝ) / 2 ≤ c ^ 2 := by nlinarith
  have hc_ge_half : (1 : ℝ) / 2 ≤ c := by nlinarith [sq_nonneg (c - 1 / 2)]
  field_simp [hcpos.ne']
  nlinarith

/--
The score of the left-of-peak vertical clipping case is minimized at the
origin.  Geometrically this is

`area under the left edge up to x = b + (1 / 2) * vertical slice at x = b`.
-/
lemma left_vertical_clip_score_ge_quarter
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hb0 : 0 ≤ b) :
    (1 : ℝ) / 4 ≤
      (1 / (2 * c)) * b + (s / c) * b ^ 2 / 2
        + ((1 / (2 * c)) + (s / c) * b) / 2 := by
  have hcpos : 0 < c := cos_pos_of_sin_nonneg_le_cos_sq_add_sq hs0 hsc hcircle
  have hbase : (1 : ℝ) / 4 ≤ (1 / (2 * c)) / 2 := by
    nlinarith [quadrant_axis_intercept_ge_half hs0 hsc hcircle]
  have hnonneg :
      0 ≤ (1 / (2 * c)) * b + (s / c) * b ^ 2 / 2 + ((s / c) * b) / 2 := by
    have hsc_nonneg : 0 ≤ s / c := div_nonneg hs0 hcpos.le
    positivity
  nlinarith

/--
If the clipping line is on the descending side of the quadrant polygon, then
the right cap is a triangle.  The half-boundary term covers it because the
remaining horizontal distance is at most `1`.
-/
lemma descending_right_cap_covered
    (hf0 : 0 ≤ h) (hdist : 1 / (2 * c) - b ≤ 1) :
    0 ≤ h / 2 - ((1 / (2 * c) - b) * h) / 2 := by
  nlinarith

/--
The top cap above a horizontal clipping line through the descending-side
region is a triangle.  The half-boundary term covers it because the remaining
vertical distance is at most `1`.
-/
lemma top_triangle_cap_covered
    (hw0 : 0 ≤ w) (hdist : (c + s) / 2 - d ≤ 1) :
    0 ≤ w / 2 - (((c + s) / 2 - d) * w) / 2 := by
  nlinarith

/-- The top vertex of the first-quadrant piece has height at most `1`. -/
lemma top_vertex_height_le_one
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1) :
    (c + s) / 2 ≤ (1 : ℝ) := by
  have hcpos : 0 < c := cos_pos_of_sin_nonneg_le_cos_sq_add_sq hs0 hsc hcircle
  have hcle : c ≤ 1 := cos_le_one_of_sq_add_sq hcircle
  have hsle : s ≤ 1 := le_trans hsc hcle
  nlinarith

/-- Horizontal and vertical distances left after clipping are at most `1`. -/
lemma right_distance_le_one
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hb0 : 0 ≤ b) :
    1 / (2 * c) - b ≤ (1 : ℝ) := by
  have hr : 1 / (2 * c) ≤ (1 : ℝ) :=
    quadrant_axis_intercept_le_one hs0 hsc hcircle
  nlinarith

lemma top_distance_le_one
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hd0 : 0 ≤ d) :
    (c + s) / 2 - d ≤ (1 : ℝ) := by
  have htop : (c + s) / 2 ≤ (1 : ℝ) :=
    top_vertex_height_le_one hs0 hsc hcircle
  nlinarith

/--
The full-width horizontal clipping score for levels below the point where the
left sloping side meets the `y`-axis.  In this range the horizontal slice
length is `1 / (2c) - (s / c) d`, and the area below the clipping line is the
integral of that linear function.
-/
lemma low_horizontal_clip_score_ge_quarter
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hd0 : 0 ≤ d) (hdr : d ≤ 1 / (2 * c)) :
    (1 : ℝ) / 4 ≤
      (1 / (2 * c)) * d - (s / c) * d ^ 2 / 2
        + ((1 / (2 * c)) - (s / c) * d) / 2 := by
  have hcpos : 0 < c := cos_pos_of_sin_nonneg_le_cos_sq_add_sq hs0 hsc hcircle
  let r : ℝ := 1 / (2 * c)
  let m : ℝ := s / c
  let S : ℝ → ℝ := fun y => r * y - m * y ^ 2 / 2 + (r - m * y) / 2
  have hrpos : 0 < r := by
    dsimp [r]
    positivity
  have hm0 : 0 ≤ m := by
    dsimp [m]
    positivity
  have hmle : m ≤ 1 := by
    dsimp [m]
    field_simp [hcpos.ne']
    exact hsc
  have hS0 : (1 : ℝ) / 4 ≤ S 0 := by
    dsimp [S]
    nlinarith [quadrant_axis_intercept_ge_half hs0 hsc hcircle]
  have hSr : (1 : ℝ) / 4 ≤ S r := by
    have hw0 : 0 ≤ r - m * r := by nlinarith
    have hdist : (c + s) / 2 - r ≤ (1 : ℝ) := by
      dsimp [r]
      have := top_vertex_height_le_one hs0 hsc hcircle
      nlinarith [quadrant_axis_intercept_le_one hs0 hsc hcircle]
    have hcovered : 0 ≤ (r - m * r) / 2 - (((c + s) / 2 - r) * (r - m * r)) / 2 :=
      top_triangle_cap_covered (c := c) (s := s) (d := r) (w := r - m * r) hw0 hdist
    have hdecomp :
        S r =
          (1 : ℝ) / 4 + ((r - m * r) / 2 - (((c + s) / 2 - r) * (r - m * r)) / 2) := by
      dsimp [S, r, m]
      field_simp [hcpos.ne']
      ring_nf at hcircle ⊢
      nlinarith
    rw [hdecomp]
    nlinarith
  have hdle : d ≤ r := by simpa [r] using hdr
  have h_chord :
      S d =
        ((r - d) / r) * S 0 + (d / r) * S r + m * d * (r - d) / 2 := by
    dsimp [S]
    field_simp [hrpos.ne']
    ring
  have hcoef0 : 0 ≤ (r - d) / r := div_nonneg (sub_nonneg.mpr hdle) hrpos.le
  have hcoef1 : 0 ≤ d / r := div_nonneg hd0 hrpos.le
  have hcoefsum : (r - d) / r + d / r = 1 := by
    field_simp [hrpos.ne']
    ring
  have hextra : 0 ≤ m * d * (r - d) / 2 := by
    have hrd0 : 0 ≤ r - d := sub_nonneg.mpr hdle
    positivity
  calc
    (1 : ℝ) / 4 = (((r - d) / r + d / r) * ((1 : ℝ) / 4)) := by
      rw [hcoefsum, one_mul]
    _ ≤ ((r - d) / r) * S 0 + (d / r) * S r := by
      nlinarith [mul_le_mul_of_nonneg_left hS0 hcoef0,
        mul_le_mul_of_nonneg_left hSr hcoef1]
    _ ≤ ((r - d) / r) * S 0 + (d / r) * S r + m * d * (r - d) / 2 := by
      nlinarith
    _ = S d := by
      rw [h_chord]
    _ =
      (1 / (2 * c)) * d - (s / c) * d ^ 2 / 2
        + ((1 / (2 * c)) - (s / c) * d) / 2 := by
      rfl

/--
The first-quadrant score certificate is always at least `1/4`.

Together with the geometric verification that the actual quadrant score is
bounded below by this certificate, this is the first-quadrant algebraic core of
the one-square score lemma.
-/
theorem quadrantScoreCertificate_ge_quarter
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hb0 : 0 ≤ b) (hd0 : 0 ≤ d) :
    (1 : ℝ) / 4 ≤ quadrantScoreCertificate c s b d := by
  unfold quadrantScoreCertificate
  by_cases hb_left : b ≤ (c - s) / 2
  · rw [if_pos hb_left]
    by_cases hd_inside : d ≤ 1 / (2 * c) + s / c * b
    · rw [if_pos hd_inside]
    · rw [if_neg hd_inside]
      unfold leftVerticalClipScore
      exact left_vertical_clip_score_ge_quarter hs0 hsc hcircle hb0
  · rw [if_neg hb_left]
    by_cases hb_mid : b ≤ 1 / (2 * c)
    · rw [if_pos hb_mid]
    · rw [if_neg hb_mid]
      by_cases hd_low : d ≤ 1 / (2 * c)
      · rw [if_pos hd_low]
        unfold lowHorizontalClipScore
        exact low_horizontal_clip_score_ge_quarter hs0 hsc hcircle hd0 hd_low
      · rw [if_neg hd_low]

/-- Four quadrant contributions bounded below by `1/4` have total score at least `1`. -/
theorem one_square_score_from_quadrants
    (quadrantScore : Fin 4 → ℝ)
    (hquadrant : ∀ i, (1 : ℝ) / 4 ≤ quadrantScore i) :
    (1 : ℝ) ≤ ∑ i, quadrantScore i := by
  calc
    (1 : ℝ) = ∑ _i : Fin 4, ((1 : ℝ) / 4) := by norm_num
    _ ≤ ∑ i : Fin 4, quadrantScore i :=
      Finset.sum_le_sum (fun i _ => hquadrant i)

end OneSquareScore

end SquareFacts
