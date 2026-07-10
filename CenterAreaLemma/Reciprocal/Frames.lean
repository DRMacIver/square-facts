import CenterAreaLemma.Geometry

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma.Reciprocal

/-- An ordered orthonormal pair representing the two side-normal axes of a
unit square. The order and signs are deliberately retained: the geometric
square is unchanged by the corresponding frame symmetries, while later owner
bookkeeping needs concrete axis witnesses. -/
structure Frame where
  e : Point
  f : Point
  e_norm : ‖e‖ = (1 : ℝ)
  f_norm : ‖f‖ = (1 : ℝ)
  orthogonal : inner ℝ e f = 0

/-- The closed unit square with frame `F` and center `P`. -/
def Frame.carrierAt (F : Frame) (P : Point) : Set Point :=
  {Q : Point | |inner ℝ (Q - P) F.e| ≤ (1 / 2 : ℝ) ∧
    |inner ℝ (Q - P) F.f| ≤ (1 / 2 : ℝ)}

/-- A vector is one of the two unoriented axes of a frame. -/
def Frame.IsAxis (F : Frame) (n : Point) : Prop :=
  n = F.e ∨ n = -F.e ∨ n = F.f ∨ n = -F.f

theorem Frame.isAxis_e (F : Frame) : F.IsAxis F.e := Or.inl rfl

theorem Frame.isAxis_f (F : Frame) : F.IsAxis F.f :=
  Or.inr (Or.inr (Or.inl rfl))

theorem Frame.IsAxis.neg {F : Frame} {n : Point} (hn : F.IsAxis n) :
    F.IsAxis (-n) := by
  rcases hn with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl rfl)
  · simpa using F.isAxis_e
  · exact Or.inr (Or.inr (Or.inr rfl))
  · simpa using F.isAxis_f

theorem Frame.IsAxis.norm_eq_one {F : Frame} {n : Point} (hn : F.IsAxis n) :
    ‖n‖ = (1 : ℝ) := by
  rcases hn with rfl | rfl | rfl | rfl
  · exact F.e_norm
  · simpa using F.e_norm
  · exact F.f_norm
  · simpa using F.f_norm

/-- Half the width of the framed unit square after projection onto `n`. -/
def Frame.halfWidth (F : Frame) (n : Point) : ℝ :=
  (|inner ℝ n F.e| + |inner ℝ n F.f|) / 2

theorem Frame.halfWidth_neg (F : Frame) (n : Point) :
    F.halfWidth (-n) = F.halfWidth n := by
  simp [Frame.halfWidth]

theorem Frame.halfWidth_axis {F : Frame} {n : Point} (hn : F.IsAxis n) :
    F.halfWidth n = (1 / 2 : ℝ) := by
  rcases hn with rfl | rfl | rfl | rfl <;>
    simp [Frame.halfWidth, F.e_norm, F.f_norm, F.orthogonal, real_inner_comm]

/-- Every unit square has projected half-width at least `1 / 2` in a unit
direction. -/
theorem Frame.half_le_halfWidth (F : Frame) (n : Point)
    (hn : ‖n‖ = (1 : ℝ)) :
    (1 / 2 : ℝ) ≤ F.halfWidth n := by
  have hparseval :=
    orthonormalPair_inner_sq_sum F.e F.f n F.e_norm F.f_norm F.orthogonal
  have hsq :
      (inner ℝ n F.e) ^ 2 + (inner ℝ n F.f) ^ 2 = 1 := by
    calc
      (inner ℝ n F.e) ^ 2 + (inner ℝ n F.f) ^ 2 =
          (inner ℝ F.e n) ^ 2 + (inner ℝ F.f n) ^ 2 := by
            rw [real_inner_comm n F.e, real_inner_comm n F.f]
      _ = 1 := by simpa [hn] using hparseval
  let a : ℝ := |inner ℝ n F.e|
  let b : ℝ := |inner ℝ n F.f|
  have hab_sq : a ^ 2 + b ^ 2 = 1 := by
    dsimp [a, b]
    simpa [sq_abs] using hsq
  have hab_nonneg : 0 ≤ a + b := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hab_sq_ge : (1 : ℝ) ^ 2 ≤ (a + b) ^ 2 := by
    nlinarith [mul_nonneg (abs_nonneg (inner ℝ n F.e))
      (abs_nonneg (inner ℝ n F.f))]
  have hab_ge : 1 ≤ a + b :=
    (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hab_nonneg).1 hab_sq_ge
  dsimp [Frame.halfWidth, a, b] at hab_ge ⊢
  linarith

/-- Sum of the two projected half-widths. This is the separating threshold
for two frames in direction `n`. -/
def frameThreshold (F G : Frame) (n : Point) : ℝ :=
  F.halfWidth n + G.halfWidth n

theorem frameThreshold_neg (F G : Frame) (n : Point) :
    frameThreshold F G (-n) = frameThreshold F G n := by
  simp [frameThreshold, Frame.halfWidth_neg]

theorem one_le_frameThreshold (F G : Frame) (n : Point)
    (hn : ‖n‖ = (1 : ℝ)) :
    1 ≤ frameThreshold F G n := by
  have hF := F.half_le_halfWidth n hn
  have hG := G.half_le_halfWidth n hn
  simp only [frameThreshold]
  linarith

/-- Extract a concrete frame from the existential representation carried by a
`UnitSquare`. -/
theorem UnitSquare.exists_frame (S : UnitSquare) :
    ∃ F : Frame, S.carrier = F.carrierAt S.center := by
  rcases unit_square_has_side_normal_witness S with
    ⟨e, f, he, hf, hef, hcarrier⟩
  exact ⟨⟨e, f, he, hf, hef⟩, hcarrier⟩

end CenterAreaLemma.Reciprocal
