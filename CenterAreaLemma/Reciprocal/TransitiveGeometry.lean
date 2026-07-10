import CenterAreaLemma.Reciprocal.FixedBranches
import CenterAreaLemma.Reciprocal.ForceGeometry
import CenterAreaLemma.Reciprocal.Transitive

noncomputable section

open Module
open scoped EuclideanGeometry

namespace CenterAreaLemma.Reciprocal

/-- The two-dimensional Lagrange identity in the coordinate conventions used
by the reciprocal proof. -/
theorem inner_sq_add_planarDet_sq (u v : Point) :
    inner ℝ u v ^ 2 + planarDet u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  have hu : ‖u‖ ^ 2 = xCoord u ^ 2 + heightAboveXAxis u ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [xCoord, heightAboveXAxis, Fin.sum_univ_two]
  have hv : ‖v‖ ^ 2 = xCoord v ^ 2 + heightAboveXAxis v ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [xCoord, heightAboveXAxis, Fin.sum_univ_two]
  rw [inner_eq_planar_coords, hu, hv]
  unfold planarDet
  ring

@[simp] theorem planarDet_neg_left (u v : Point) :
    planarDet (-u) v = -planarDet u v := by
  simpa using planarDet_smul_left (-1 : ℝ) u v

@[simp] theorem planarDet_neg_right (u v : Point) :
    planarDet u (-v) = -planarDet u v := by
  simpa using planarDet_smul_right (-1 : ℝ) u v

/-- Relative to either axis of a square frame, the absolute determinant is the
absolute coordinate along the other axis. -/
theorem Frame.abs_planarDet_e_eq_abs_inner_f (F : Frame) (n : Point) :
    |planarDet n F.e| = |inner ℝ n F.f| := by
  have hdet := inner_sq_add_planarDet_sq n F.e
  have hparseval :=
    orthonormalPair_inner_sq_sum F.e F.f n F.e_norm F.f_norm F.orthogonal
  have hdet_sq : planarDet n F.e ^ 2 = inner ℝ n F.f ^ 2 := by
    rw [F.e_norm] at hdet
    norm_num at hdet
    rw [real_inner_comm n F.e, real_inner_comm n F.f] at hparseval
    nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdet_sq with h | h
  · rw [h]
  · rw [h, abs_neg]

theorem Frame.abs_planarDet_f_eq_abs_inner_e (F : Frame) (n : Point) :
    |planarDet n F.f| = |inner ℝ n F.e| := by
  have hdet := inner_sq_add_planarDet_sq n F.f
  have hparseval :=
    orthonormalPair_inner_sq_sum F.e F.f n F.e_norm F.f_norm F.orthogonal
  have hdet_sq : planarDet n F.f ^ 2 = inner ℝ n F.e ^ 2 := by
    rw [F.f_norm] at hdet
    norm_num at hdet
    rw [real_inner_comm n F.e, real_inner_comm n F.f] at hparseval
    nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdet_sq with h | h
  · rw [h]
  · rw [h, abs_neg]

/-- The projected half-width of a frame can be computed from any one of its
unoriented axes. -/
theorem Frame.halfWidth_eq_axis {F : Frame} {m : Point} (hm : F.IsAxis m)
    (n : Point) :
    F.halfWidth n = (|inner ℝ n m| + |planarDet n m|) / 2 := by
  rcases hm with rfl | rfl | rfl | rfl
  · rw [Frame.halfWidth, F.abs_planarDet_e_eq_abs_inner_f]
  · rw [Frame.halfWidth, inner_neg_right, planarDet_neg_right, abs_neg, abs_neg,
      F.abs_planarDet_e_eq_abs_inner_f]
  · rw [Frame.halfWidth, F.abs_planarDet_f_eq_abs_inner_e, add_comm]
  · rw [Frame.halfWidth, inner_neg_right, planarDet_neg_right, abs_neg, abs_neg,
      F.abs_planarDet_f_eq_abs_inner_e, add_comm]

/-- When `n` is an axis of the owner frame and `m` is an axis of the other
frame, their separating threshold has the standard dot-determinant form. -/
theorem frameThreshold_eq_of_left_axis
    {F G : Frame} {n m : Point} (hn : F.IsAxis n) (hm : G.IsAxis m) :
    frameThreshold F G n =
      (1 + |inner ℝ n m| + |planarDet n m|) / 2 := by
  rw [frameThreshold, F.halfWidth_axis hn, G.halfWidth_eq_axis hm]
  ring

theorem frameThreshold_eq_of_right_axis
    {F G : Frame} {n m : Point} (hn : G.IsAxis n) (hm : F.IsAxis m) :
    frameThreshold F G n =
      (1 + |inner ℝ n m| + |planarDet n m|) / 2 := by
  rw [frameThreshold, G.halfWidth_axis hn, F.halfWidth_eq_axis hm]
  ring

/-- Two axes belonging to the same square frame are either parallel or
perpendicular. -/
theorem Frame.axes_parallel_or_orthogonal
    {F : Frame} {n m : Point} (hn : F.IsAxis n) (hm : F.IsAxis m) :
    planarDet n m = 0 ∨ inner ℝ n m = 0 := by
  rcases hn with rfl | rfl | rfl | rfl <;>
    rcases hm with rfl | rfl | rfl | rfl <;>
    simp [F.orthogonal, real_inner_comm]

/-- A positive signed determinant between two axes of one frame must be the
unit perpendicular case. -/
theorem positive_oriented_det_same_frame_axes
    {F : Frame} {n m : Point} {sigma : ℝ}
    (hn : F.IsAxis n) (hm : F.IsAxis m)
    (hsigma : sigma ^ 2 = 1)
    (hpos : 0 < sigma * planarDet n m) :
    sigma * planarDet n m = 1 ∧ inner ℝ n m = 0 := by
  rcases F.axes_parallel_or_orthogonal hn hm with hparallel | horth
  · rw [hparallel, mul_zero] at hpos
    exact False.elim (lt_irrefl 0 hpos)
  · have hn_norm : ‖n‖ = (1 : ℝ) := hn.norm_eq_one
    have hm_norm : ‖m‖ = (1 : ℝ) := hm.norm_eq_one
    have hlagrange := inner_sq_add_planarDet_sq n m
    have hdet_sq : planarDet n m ^ 2 = 1 := by
      rw [horth, hn_norm, hm_norm] at hlagrange
      nlinarith
    have horiented_sq : (sigma * planarDet n m) ^ 2 = 1 := by
      rw [mul_pow, hsigma, hdet_sq, one_mul]
    have horiented : sigma * planarDet n m = 1 := by
      rcases sq_eq_one_iff.mp horiented_sq with h | h
      · exact h
      · nlinarith
    exact ⟨horiented, horth⟩

/-- The two remaining positive oriented sines form a unit-circle pair once
the source-owned normals are positively perpendicular. -/
theorem oriented_sine_pair_sq_add
    {n₁ n₂ n₃ : Point} {sigma : ℝ}
    (hn₁ : ‖n₁‖ = (1 : ℝ))
    (hn₂ : ‖n₂‖ = (1 : ℝ))
    (hn₃ : ‖n₃‖ = (1 : ℝ))
    (horth : inner ℝ n₃ n₁ = 0)
    (hsigma : sigma ^ 2 = 1) :
    (sigma * planarDet n₁ n₂) ^ 2 +
        (sigma * planarDet n₂ n₃) ^ 2 = 1 := by
  have hdet12 := inner_sq_add_planarDet_sq n₁ n₂
  have hdet23 := inner_sq_add_planarDet_sq n₂ n₃
  have hparseval :=
    orthonormalPair_inner_sq_sum n₃ n₁ n₂ hn₃ hn₁ horth
  rw [real_inner_comm n₃ n₂] at hdet23
  simp only [hn₁, hn₂, hn₃, one_pow, one_mul] at hdet12 hdet23 hparseval
  simp only [mul_pow, hsigma, one_mul]
  nlinarith

/-- Geometry supplied by the transitive source: its two owned axes contribute
unit positive winding, while the other two oriented sines lie on the positive
unit quarter-circle. -/
theorem transitive_source_geometry
    {source : Frame} {n₁ n₂ n₃ : Point} {sigma : ℝ}
    (hn₁ : source.IsAxis n₁)
    (hn₃ : source.IsAxis n₃)
    (hn₂_norm : ‖n₂‖ = (1 : ℝ))
    (hsigma : sigma ^ 2 = 1)
    (hs₁ : 0 < sigma * planarDet n₁ n₂)
    (hs₂ : 0 < sigma * planarDet n₂ n₃)
    (hs₃ : 0 < sigma * planarDet n₃ n₁) :
    sigma * planarDet n₃ n₁ = 1 ∧
      inner ℝ n₃ n₁ = 0 ∧
      (sigma * planarDet n₁ n₂) ^ 2 +
          (sigma * planarDet n₂ n₃) ^ 2 = 1 ∧
      0 < sigma * planarDet n₁ n₂ ∧
      0 < sigma * planarDet n₂ n₃ := by
  obtain ⟨hs₃_one, horth⟩ :=
    positive_oriented_det_same_frame_axes hn₃ hn₁ hsigma hs₃
  exact ⟨hs₃_one, horth,
    oriented_sine_pair_sq_add hn₁.norm_eq_one hn₂_norm hn₃.norm_eq_one horth hsigma,
    hs₁, hs₂⟩

private theorem abs_eq_oriented_of_sigma_sq_eq_one
    {sigma x : ℝ} (hsigma : sigma ^ 2 = 1) (hpos : 0 < sigma * x) :
    |x| = sigma * x := by
  rcases sq_eq_one_iff.mp hsigma with hsigma_one | hsigma_neg
  · rw [hsigma_one, one_mul] at hpos ⊢
    exact abs_of_pos hpos
  · rw [hsigma_neg, neg_one_mul] at hpos ⊢
    exact abs_of_neg (by linarith)

/-- In the positive transitive winding, the source-middle threshold is exactly
`(1+c+s)/2`, where `c,s` are the two non-source oriented sines. -/
theorem transitive_source_middle_threshold
    {source middle : Frame} {n₁ n₂ n₃ : Point} {sigma : ℝ}
    (hn₁ : source.IsAxis n₁)
    (hn₂ : middle.IsAxis n₂)
    (hn₃ : source.IsAxis n₃)
    (hsigma : sigma ^ 2 = 1)
    (hs₁ : 0 < sigma * planarDet n₁ n₂)
    (hs₂ : 0 < sigma * planarDet n₂ n₃)
    (hs₃ : 0 < sigma * planarDet n₃ n₁) :
    frameThreshold source middle n₁ =
      (1 + sigma * planarDet n₁ n₂ + sigma * planarDet n₂ n₃) / 2 := by
  obtain ⟨_hs₃_one, horth⟩ :=
    positive_oriented_det_same_frame_axes hn₃ hn₁ hsigma hs₃
  have hdet23 := inner_sq_add_planarDet_sq n₂ n₃
  have hparseval := orthonormalPair_inner_sq_sum
    n₃ n₁ n₂ hn₃.norm_eq_one hn₁.norm_eq_one horth
  rw [real_inner_comm n₃ n₂] at hdet23
  simp only [hn₂.norm_eq_one, hn₃.norm_eq_one,
    one_pow, one_mul] at hdet23 hparseval
  have hinner_sq :
      inner ℝ n₁ n₂ ^ 2 = (sigma * planarDet n₂ n₃) ^ 2 := by
    rw [mul_pow, hsigma, one_mul]
    nlinarith
  have hinner_abs : |inner ℝ n₁ n₂| = sigma * planarDet n₂ n₃ := by
    apply (sq_eq_sq₀ (abs_nonneg _) (le_of_lt hs₂)).mp
    simpa [sq_abs] using hinner_sq
  have hdet_abs : |planarDet n₁ n₂| = sigma * planarDet n₁ n₂ :=
    abs_eq_oriented_of_sigma_sq_eq_one hsigma hs₁
  rw [frameThreshold_eq_of_left_axis hn₁ hn₂, hinner_abs, hdet_abs]
  ring

/-- A positive point `(c,s)` on the unit circle has a unique tangent
half-angle parameter in `(0,1)`, given here explicitly by `s / (1+c)`. -/
theorem exists_halfAngle_parameter
    {c s : ℝ} (hc : 0 < c) (hs : 0 < s) (hcircle : c ^ 2 + s ^ 2 = 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      c = halfAngleCos r ∧ s = halfAngleSin r := by
  let r : ℝ := s / (1 + c)
  have hden_pos : 0 < 1 + c := by linarith
  have hr_pos : 0 < r := div_pos hs hden_pos
  have hs_le_one : s ≤ 1 := by
    have hs_nonneg : 0 ≤ s := le_of_lt hs
    have hs_sq_le : s ^ 2 ≤ (1 : ℝ) ^ 2 := by nlinarith [sq_nonneg c]
    exact (sq_le_sq₀ hs_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mp hs_sq_le
  have hr_lt : r < 1 := by
    rw [div_lt_one hden_pos]
    linarith
  have hden_ne : 1 + c ≠ 0 := ne_of_gt hden_pos
  have hr_sq_pos : 0 < 1 + r ^ 2 := by positivity
  have hr_sq_ne : 1 + r ^ 2 ≠ 0 := ne_of_gt hr_sq_pos
  have hcos : c = halfAngleCos r := by
    dsimp [halfAngleCos, r]
    field_simp [hden_ne, hr_sq_ne]
    nlinarith [hcircle]
  have hsin : s = halfAngleSin r := by
    dsimp [halfAngleSin, r]
    field_simp [hden_ne, hr_sq_ne]
    nlinarith [hcircle]
  exact ⟨r, hr_pos, hr_lt, hcos, hsin⟩

private theorem nonneg_unit_coord_le_one
    {a b : ℝ} (ha : 0 ≤ a) (hcircle : a ^ 2 + b ^ 2 = 1) :
    a ≤ 1 := by
  have ha_sq : a ^ 2 ≤ (1 : ℝ) ^ 2 := by nlinarith [sq_nonneg b]
  exact (sq_le_sq₀ ha (by norm_num : (0 : ℝ) ≤ 1)).mp ha_sq

private theorem one_le_nonneg_unit_coord_sum
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcircle : a ^ 2 + b ^ 2 = 1) :
    1 ≤ a + b := by
  have hsum_nonneg : 0 ≤ a + b := by linarith
  have hsum_sq : (1 : ℝ) ^ 2 ≤ (a + b) ^ 2 := by
    nlinarith [mul_nonneg ha hb]
  exact (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hsum_nonneg).mp hsum_sq

/-- The `l1` width of a unit direction in a displayed orthonormal frame. -/
def coordinateFrameWidth (a b : ℝ) : ℝ := |a| + |b|

/-- The frame width of the relative rotation represented by two unit
coordinate pairs. -/
def relativeFrameWidth (a b c d : ℝ) : ℝ :=
  |a * c + b * d| + |a * d - b * c|

@[simp] theorem coordinateFrameWidth_neg (a b : ℝ) :
    coordinateFrameWidth (-a) (-b) = coordinateFrameWidth a b := by
  simp [coordinateFrameWidth]

@[simp] theorem coordinateFrameWidth_rotateLeft (a b : ℝ) :
    coordinateFrameWidth (-b) a = coordinateFrameWidth a b := by
  simp [coordinateFrameWidth, add_comm]

@[simp] theorem coordinateFrameWidth_rotateRight (a b : ℝ) :
    coordinateFrameWidth b (-a) = coordinateFrameWidth a b := by
  simp [coordinateFrameWidth, add_comm]

@[simp] theorem relativeFrameWidth_neg_left (a b c d : ℝ) :
    relativeFrameWidth (-a) (-b) c d = relativeFrameWidth a b c d := by
  have hdot : (-a) * c + (-b) * d = -(a * c + b * d) := by ring
  have hdet : (-a) * d - (-b) * c = -(a * d - b * c) := by ring
  rw [relativeFrameWidth, relativeFrameWidth, hdot, hdet, abs_neg, abs_neg]

@[simp] theorem relativeFrameWidth_neg_right (a b c d : ℝ) :
    relativeFrameWidth a b (-c) (-d) = relativeFrameWidth a b c d := by
  have hdot : a * (-c) + b * (-d) = -(a * c + b * d) := by ring
  have hdet : a * (-d) - b * (-c) = -(a * d - b * c) := by ring
  rw [relativeFrameWidth, relativeFrameWidth, hdot, hdet, abs_neg, abs_neg]

@[simp] theorem relativeFrameWidth_rotateLeft_left (a b c d : ℝ) :
    relativeFrameWidth (-b) a c d = relativeFrameWidth a b c d := by
  have hdot : (-b) * c + a * d = a * d - b * c := by ring
  have hdet : (-b) * d - a * c = -(a * c + b * d) := by ring
  rw [relativeFrameWidth, relativeFrameWidth, hdot, hdet, abs_neg, add_comm]

@[simp] theorem relativeFrameWidth_rotateRight_left (a b c d : ℝ) :
    relativeFrameWidth b (-a) c d = relativeFrameWidth a b c d := by
  have hdot : b * c + (-a) * d = -(a * d - b * c) := by ring
  have hdet : b * d - (-a) * c = a * c + b * d := by ring
  rw [relativeFrameWidth, relativeFrameWidth, hdot, hdet, abs_neg, add_comm]

@[simp] theorem relativeFrameWidth_rotateLeft_right (a b c d : ℝ) :
    relativeFrameWidth a b (-d) c = relativeFrameWidth a b c d := by
  have hdot : a * (-d) + b * c = -(a * d - b * c) := by ring
  have hdet : a * c - b * (-d) = a * c + b * d := by ring
  rw [relativeFrameWidth, relativeFrameWidth, hdot, hdet, abs_neg, add_comm]

@[simp] theorem relativeFrameWidth_rotateRight_right (a b c d : ℝ) :
    relativeFrameWidth a b d (-c) = relativeFrameWidth a b c d := by
  have hdot : a * d + b * (-c) = a * d - b * c := by ring
  have hdet : a * (-c) - b * d = -(a * c + b * d) := by ring
  rw [relativeFrameWidth, relativeFrameWidth, hdot, hdet, abs_neg, add_comm]

/-- If two unit vectors lie in the ordered first octant and the first has the
larger angle, the `l1` width of their relative rotation is no larger than the
width of the first vector. -/
private theorem relative_width_le_left
    {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hba : b ≤ a) (hdc : d ≤ c)
    (hab : a ^ 2 + b ^ 2 = 1)
    (hcd : c ^ 2 + d ^ 2 = 1)
    (hangle : a * d ≤ b * c) :
    a * c + b * d + (b * c - a * d) ≤ a + b := by
  let p : ℝ := a * c + b * d
  let q : ℝ := b * c - a * d
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hq : 0 ≤ q := by dsimp [q]; linarith
  have hpq_circle : p ^ 2 + q ^ 2 = 1 := by
    calc
      p ^ 2 + q ^ 2 = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
        dsimp [p, q]
        ring
      _ = 1 := by rw [hab, hcd, one_mul]
  have hb_sq_le : b ^ 2 ≤ a ^ 2 :=
    (sq_le_sq₀ hb ha).mpr hba
  have hd_sq_le : d ^ 2 ≤ c ^ 2 :=
    (sq_le_sq₀ hd hc).mpr hdc
  have hab_nonneg : 0 ≤ a * b := mul_nonneg ha hb
  have hcd_nonneg : 0 ≤ c * d := mul_nonneg hc hd
  have hnegative : c * d * (b ^ 2 - a ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hcd_nonneg (by linarith)
  have hdiff_le : c ^ 2 - d ^ 2 ≤ 1 := by nlinarith
  have hfirst : a * b * (c ^ 2 - d ^ 2) ≤ a * b :=
    by simpa using mul_le_mul_of_nonneg_left hdiff_le hab_nonneg
  have hpq_le : p * q ≤ a * b := by
    have hid :
        p * q = a * b * (c ^ 2 - d ^ 2) + c * d * (b ^ 2 - a ^ 2) := by
      dsimp [p, q]
      ring
    rw [hid]
    linarith
  have hpq_sum_nonneg : 0 ≤ p + q := by linarith
  have hab_sum_nonneg : 0 ≤ a + b := by linarith
  have hsquares : (p + q) ^ 2 ≤ (a + b) ^ 2 := by
    nlinarith [mul_nonneg ha hb]
  have hsum : p + q ≤ a + b :=
    (sq_le_sq₀ hpq_sum_nonneg hab_sum_nonneg).mp hsquares
  simpa [p, q] using hsum

/-- Relative-width triangle inequality when both canonical frame offsets have
the same sign. -/
theorem canonical_frame_excess_difference
    {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hba : b ≤ a) (hdc : d ≤ c)
    (hab : a ^ 2 + b ^ 2 = 1)
    (hcd : c ^ 2 + d ^ 2 = 1) :
    1 + (a * c + b * d + |a * d - b * c|) ≤
      (a + b) + (c + d) := by
  have hab_sum := one_le_nonneg_unit_coord_sum ha hb hab
  have hcd_sum := one_le_nonneg_unit_coord_sum hc hd hcd
  by_cases hangle : a * d ≤ b * c
  · rw [abs_of_nonpos (sub_nonpos.mpr hangle)]
    have hrelative :=
      relative_width_le_left ha hb hc hd hba hdc hab hcd hangle
    linarith
  · have hangle' : b * c ≤ a * d := le_of_not_ge hangle
    rw [abs_of_nonneg (sub_nonneg.mpr hangle')]
    have hrelative :=
      relative_width_le_left hc hd ha hb hdc hba hcd hab (by simpa [mul_comm] using hangle')
    nlinarith

/-- Relative-width triangle inequality when the two canonical frame offsets
have opposite signs. -/
theorem canonical_frame_excess_sum
    {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hba : b ≤ a) (hdc : d ≤ c)
    (hab : a ^ 2 + b ^ 2 = 1)
    (hcd : c ^ 2 + d ^ 2 = 1) :
    1 + (|a * c - b * d| + a * d + b * c) ≤
      (a + b) + (c + d) := by
  have hac_ge : b * d ≤ a * c :=
    mul_le_mul hba hdc hd ha
  rw [abs_of_nonneg (sub_nonneg.mpr hac_ge)]
  have ha_le_one := nonneg_unit_coord_le_one ha hab
  have hc_le_one := nonneg_unit_coord_le_one hc hcd
  have hab_sum := one_le_nonneg_unit_coord_sum ha hb hab
  have hcd_sum := one_le_nonneg_unit_coord_sum hc hd hcd
  have hleft : a + b - 1 ≤ b := by linarith
  have hright : c + d - 1 ≤ d := by linarith
  have hleft_nonneg : 0 ≤ a + b - 1 := by linarith
  have hright_nonneg : 0 ≤ c + d - 1 := by linarith
  have hproduct : (a + b - 1) * (c + d - 1) ≤ b * d :=
    mul_le_mul hleft hright hright_nonneg hb
  nlinarith

/-- The frame-excess triangle inequality in arbitrary unit coordinates. This
is the algebraic form of subadditivity of `H-1` on the square-frame circle. -/
theorem relativeFrameWidth_add_one_le
    (a b c d : ℝ)
    (hab : a ^ 2 + b ^ 2 = 1)
    (hcd : c ^ 2 + d ^ 2 = 1) :
    1 + relativeFrameWidth a b c d ≤
      coordinateFrameWidth a b + coordinateFrameWidth c d := by
  wlog ha : 0 ≤ a generalizing a b with H
  · have h := H (-a) (-b) (by nlinarith [hab]) (by linarith)
    simpa using h
  wlog hba : |b| ≤ a generalizing a b with H
  · have hlt : a < |b| := lt_of_not_ge hba
    by_cases hb : 0 ≤ b
    · have h := H b (-a) (by nlinarith [hab]) hb
        (by simpa [abs_neg, abs_of_nonneg ha, abs_of_nonneg hb] using hlt.le)
      simpa using h
    · have hb_nonpos : b ≤ 0 := le_of_not_ge hb
      have h := H (-b) a (by nlinarith [hab]) (by linarith)
        (by simpa [abs_of_nonneg ha, abs_of_nonpos hb_nonpos] using hlt.le)
      simpa using h
  wlog hc : 0 ≤ c generalizing c d with H
  · have h := H (-c) (-d) (by nlinarith [hcd]) (by linarith)
    simpa using h
  wlog hdc : |d| ≤ c generalizing c d with H
  · have hlt : c < |d| := lt_of_not_ge hdc
    by_cases hd : 0 ≤ d
    · have h := H d (-c) (by nlinarith [hcd]) hd
        (by simpa [abs_neg, abs_of_nonneg hc, abs_of_nonneg hd] using hlt.le)
      simpa using h
    · have hd_nonpos : d ≤ 0 := le_of_not_ge hd
      have h := H (-d) c (by nlinarith [hcd]) (by linarith)
        (by simpa [abs_of_nonneg hc, abs_of_nonpos hd_nonpos] using hlt.le)
      simpa using h
  by_cases hb : 0 ≤ b
  · by_cases hd : 0 ≤ d
    · have hdot : 0 ≤ a * c + b * d :=
        add_nonneg (mul_nonneg ha hc) (mul_nonneg hb hd)
      simp only [relativeFrameWidth, coordinateFrameWidth, abs_of_nonneg ha,
        abs_of_nonneg hb, abs_of_nonneg hc, abs_of_nonneg hd,
        abs_of_nonneg hdot]
      exact canonical_frame_excess_difference ha hb hc hd
        (by simpa [abs_of_nonneg hb] using hba)
        (by simpa [abs_of_nonneg hd] using hdc) hab hcd
    · have hd_nonpos : d ≤ 0 := le_of_not_ge hd
      have hD : 0 ≤ -d := by linarith
      have hdot : a * c + b * d = a * c - b * (-d) := by ring
      have hdet : a * d - b * c = -(a * (-d) + b * c) := by ring
      have hsum : 0 ≤ a * (-d) + b * c :=
        add_nonneg (mul_nonneg ha hD) (mul_nonneg hb hc)
      simp only [relativeFrameWidth, coordinateFrameWidth, abs_of_nonneg ha,
        abs_of_nonneg hb, abs_of_nonneg hc, abs_of_nonpos hd_nonpos]
      rw [hdot, hdet, abs_neg, abs_of_nonneg hsum]
      have hcanon := canonical_frame_excess_sum ha hb hc hD
        (by simpa [abs_of_nonneg hb] using hba)
        (by simpa [abs_of_nonpos hd_nonpos] using hdc)
        hab (by nlinarith [hcd])
      linarith
  · have hb_nonpos : b ≤ 0 := le_of_not_ge hb
    have hB : 0 ≤ -b := by linarith
    by_cases hd : 0 ≤ d
    · have hdot : a * c + b * d = a * c - (-b) * d := by ring
      have hdet : a * d - b * c = a * d + (-b) * c := by ring
      have hsum : 0 ≤ a * d + (-b) * c :=
        add_nonneg (mul_nonneg ha hd) (mul_nonneg hB hc)
      simp only [relativeFrameWidth, coordinateFrameWidth, abs_of_nonneg ha,
        abs_of_nonpos hb_nonpos, abs_of_nonneg hc, abs_of_nonneg hd]
      rw [hdot, hdet, abs_of_nonneg hsum]
      have hcanon := canonical_frame_excess_sum ha hB hc hd
        (by simpa [abs_of_nonpos hb_nonpos] using hba)
        (by simpa [abs_of_nonneg hd] using hdc)
        (by nlinarith [hab]) hcd
      linarith
    · have hd_nonpos : d ≤ 0 := le_of_not_ge hd
      have hD : 0 ≤ -d := by linarith
      have hdot : a * c + b * d = a * c + (-b) * (-d) := by ring
      have hdet : a * d - b * c = -(a * (-d) - (-b) * c) := by ring
      have hdot_nonneg : 0 ≤ a * c + (-b) * (-d) :=
        add_nonneg (mul_nonneg ha hc) (mul_nonneg hB hD)
      simp only [relativeFrameWidth, coordinateFrameWidth, abs_of_nonneg ha,
        abs_of_nonpos hb_nonpos, abs_of_nonneg hc, abs_of_nonpos hd_nonpos]
      rw [hdot, hdet, abs_neg, abs_of_nonneg hdot_nonneg]
      exact canonical_frame_excess_difference ha hB hc hD
        (by simpa [abs_of_nonpos hb_nonpos] using hba)
        (by simpa [abs_of_nonpos hd_nonpos] using hdc)
        (by nlinarith [hab]) (by nlinarith [hcd])

/-- Dot products compose in the dot-determinant coordinates based at a unit
reference direction. -/
theorem inner_eq_relative_coordinates
    (k u v : Point) (hk : ‖k‖ = (1 : ℝ)) :
    inner ℝ u v =
      inner ℝ k u * inner ℝ k v + planarDet k u * planarDet k v := by
  have hk_coords : xCoord k ^ 2 + heightAboveXAxis k ^ 2 = 1 := by
    have hnorm : ‖k‖ ^ 2 = 1 := by rw [hk]; norm_num
    rw [EuclideanSpace.real_norm_sq_eq] at hnorm
    simpa [xCoord, heightAboveXAxis, Fin.sum_univ_two] using hnorm
  rw [inner_eq_planar_coords, inner_eq_planar_coords, inner_eq_planar_coords]
  unfold planarDet
  calc
    xCoord u * xCoord v + heightAboveXAxis u * heightAboveXAxis v =
        (xCoord k ^ 2 + heightAboveXAxis k ^ 2) *
          (xCoord u * xCoord v + heightAboveXAxis u * heightAboveXAxis v) := by
            rw [hk_coords, one_mul]
    _ =
        (xCoord k * xCoord u + heightAboveXAxis k * heightAboveXAxis u) *
            (xCoord k * xCoord v + heightAboveXAxis k * heightAboveXAxis v) +
          (xCoord k * heightAboveXAxis u - heightAboveXAxis k * xCoord u) *
            (xCoord k * heightAboveXAxis v - heightAboveXAxis k * xCoord v) := by ring

/-- Determinants compose in the dot-determinant coordinates based at a unit
reference direction. -/
theorem planarDet_eq_relative_coordinates
    (k u v : Point) (hk : ‖k‖ = (1 : ℝ)) :
    planarDet u v =
      inner ℝ k u * planarDet k v - planarDet k u * inner ℝ k v := by
  have hk_coords : xCoord k ^ 2 + heightAboveXAxis k ^ 2 = 1 := by
    have hnorm : ‖k‖ ^ 2 = 1 := by rw [hk]; norm_num
    rw [EuclideanSpace.real_norm_sq_eq] at hnorm
    simpa [xCoord, heightAboveXAxis, Fin.sum_univ_two] using hnorm
  rw [inner_eq_planar_coords, inner_eq_planar_coords]
  unfold planarDet
  calc
    xCoord u * heightAboveXAxis v - heightAboveXAxis u * xCoord v =
        (xCoord k ^ 2 + heightAboveXAxis k ^ 2) *
          (xCoord u * heightAboveXAxis v - heightAboveXAxis u * xCoord v) := by
            rw [hk_coords, one_mul]
    _ =
        (xCoord k * xCoord u + heightAboveXAxis k * heightAboveXAxis u) *
            (xCoord k * heightAboveXAxis v - heightAboveXAxis k * xCoord v) -
          (xCoord k * heightAboveXAxis u - heightAboveXAxis k * xCoord u) *
            (xCoord k * xCoord v + heightAboveXAxis k * heightAboveXAxis v) := by ring

/-- The pairwise frame threshold does not depend on which endpoint supplies
the displayed axis. -/
theorem frameThreshold_eq_swap_axes
    {F G : Frame} {n m : Point} (hn : F.IsAxis n) (hm : G.IsAxis m) :
    frameThreshold F G n = frameThreshold F G m := by
  rw [frameThreshold_eq_of_left_axis hn hm,
    frameThreshold_eq_of_right_axis hm hn, real_inner_comm m n,
    planarDet_swap m n, abs_neg]

/-- Frame excess is subadditive: going from `F` to `G` through `K` costs at
least the direct `F`-to-`G` excess. This is equation (17) of the reciprocal
proof, stated directly for the three owned-axis thresholds. -/
theorem frameThreshold_add_one_le_via
    {F G K : Frame} {nF nG nK : Point}
    (hnF : F.IsAxis nF) (hnG : G.IsAxis nG) (hnK : K.IsAxis nK) :
    frameThreshold F G nF + 1 ≤
      frameThreshold G K nG + frameThreshold K F nK := by
  let a : ℝ := inner ℝ nK nF
  let b : ℝ := planarDet nK nF
  let c : ℝ := inner ℝ nK nG
  let d : ℝ := planarDet nK nG
  have hab : a ^ 2 + b ^ 2 = 1 := by
    dsimp [a, b]
    simpa [hnK.norm_eq_one, hnF.norm_eq_one] using
      inner_sq_add_planarDet_sq nK nF
  have hcd : c ^ 2 + d ^ 2 = 1 := by
    dsimp [c, d]
    simpa [hnK.norm_eq_one, hnG.norm_eq_one] using
      inner_sq_add_planarDet_sq nK nG
  have hscalar := relativeFrameWidth_add_one_le a b c d hab hcd
  have hrelative :
      relativeFrameWidth a b c d =
        |inner ℝ nF nG| + |planarDet nF nG| := by
    rw [relativeFrameWidth]
    have hinner := inner_eq_relative_coordinates nK nF nG hnK.norm_eq_one
    have hdet := planarDet_eq_relative_coordinates nK nF nG hnK.norm_eq_one
    simp [a, b, c, d, hinner, hdet]
  have hwidthF :
      coordinateFrameWidth a b =
        |inner ℝ nK nF| + |planarDet nK nF| := by
    rfl
  have hwidthG :
      coordinateFrameWidth c d =
        |inner ℝ nK nG| + |planarDet nK nG| := by
    rfl
  rw [hrelative, hwidthF, hwidthG] at hscalar
  have hA := frameThreshold_eq_of_left_axis hnF hnG
  have hB := frameThreshold_eq_of_left_axis hnG hnK
  have hC := frameThreshold_eq_of_left_axis hnK hnF
  have hinnerGK : |inner ℝ nG nK| = |inner ℝ nK nG| := by
    rw [real_inner_comm nK nG]
  have hdetGK : |planarDet nG nK| = |planarDet nK nG| := by
    rw [planarDet_swap nG nK, abs_neg]
  rw [hinnerGK, hdetGK] at hB
  linarith

end CenterAreaLemma.Reciprocal
