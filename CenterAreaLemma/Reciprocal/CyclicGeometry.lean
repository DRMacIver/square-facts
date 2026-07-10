import CenterAreaLemma.Reciprocal.Frames
import CenterAreaLemma.Reciprocal.ForceGeometry
import CenterAreaLemma.Reciprocal.Cyclic

noncomputable section

open Module
open scoped EuclideanGeometry

namespace CenterAreaLemma.Reciprocal

/-- Positive half-angle cotangent attached to an oriented pair of unit normals. -/
def cyclicHalfAngleCot (sigma : ℝ) (n m : Point) : ℝ :=
  (1 + inner ℝ n m) / (sigma * planarDet n m)

private theorem cyclic_inner_sq_add_planarDet_sq (u v : Point) :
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

private theorem dot_sq_add_oriented_sine_sq
    {n m : Point} {sigma : ℝ}
    (hn : ‖n‖ = (1 : ℝ)) (hm : ‖m‖ = (1 : ℝ))
    (hsigma : sigma ^ 2 = 1) :
    inner ℝ n m ^ 2 + (sigma * planarDet n m) ^ 2 = 1 := by
  have h := cyclic_inner_sq_add_planarDet_sq n m
  rw [hn, hm] at h
  norm_num at h
  rw [mul_pow, hsigma, one_mul]
  exact h

private theorem inner_comp_of_unit_middle
    (n₁ n₂ n₃ : Point) (hn₂ : ‖n₂‖ = (1 : ℝ)) :
    inner ℝ n₁ n₃ =
      inner ℝ n₁ n₂ * inner ℝ n₂ n₃ -
        planarDet n₁ n₂ * planarDet n₂ n₃ := by
  have hn₂_coord :
      xCoord n₂ ^ 2 + heightAboveXAxis n₂ ^ 2 = 1 := by
    have hnorm : ‖n₂‖ ^ 2 = xCoord n₂ ^ 2 + heightAboveXAxis n₂ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [xCoord, heightAboveXAxis, Fin.sum_univ_two]
    rw [hn₂] at hnorm
    norm_num at hnorm ⊢
    exact hnorm.symm
  rw [inner_eq_planar_coords, inner_eq_planar_coords, inner_eq_planar_coords]
  unfold planarDet
  symm
  calc
    (xCoord n₁ * xCoord n₂ +
          heightAboveXAxis n₁ * heightAboveXAxis n₂) *
          (xCoord n₂ * xCoord n₃ +
            heightAboveXAxis n₂ * heightAboveXAxis n₃) -
          (xCoord n₁ * heightAboveXAxis n₂ -
            heightAboveXAxis n₁ * xCoord n₂) *
          (xCoord n₂ * heightAboveXAxis n₃ -
            heightAboveXAxis n₂ * xCoord n₃) =
        (xCoord n₂ ^ 2 + heightAboveXAxis n₂ ^ 2) *
          (xCoord n₁ * xCoord n₃ +
            heightAboveXAxis n₁ * heightAboveXAxis n₃) := by ring
    _ = xCoord n₁ * xCoord n₃ +
          heightAboveXAxis n₁ * heightAboveXAxis n₃ := by rw [hn₂_coord, one_mul]

private theorem planarDet_comp_of_unit_middle
    (n₁ n₂ n₃ : Point) (hn₂ : ‖n₂‖ = (1 : ℝ)) :
    planarDet n₁ n₃ =
      planarDet n₁ n₂ * inner ℝ n₂ n₃ +
        inner ℝ n₁ n₂ * planarDet n₂ n₃ := by
  have hn₂_coord :
      xCoord n₂ ^ 2 + heightAboveXAxis n₂ ^ 2 = 1 := by
    have hnorm : ‖n₂‖ ^ 2 = xCoord n₂ ^ 2 + heightAboveXAxis n₂ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [xCoord, heightAboveXAxis, Fin.sum_univ_two]
    rw [hn₂] at hnorm
    norm_num at hnorm ⊢
    exact hnorm.symm
  rw [inner_eq_planar_coords, inner_eq_planar_coords]
  unfold planarDet
  symm
  calc
    (xCoord n₁ * heightAboveXAxis n₂ -
          heightAboveXAxis n₁ * xCoord n₂) *
          (xCoord n₂ * xCoord n₃ +
            heightAboveXAxis n₂ * heightAboveXAxis n₃) +
        (xCoord n₁ * xCoord n₂ +
          heightAboveXAxis n₁ * heightAboveXAxis n₂) *
          (xCoord n₂ * heightAboveXAxis n₃ -
            heightAboveXAxis n₂ * xCoord n₃) =
        (xCoord n₂ ^ 2 + heightAboveXAxis n₂ ^ 2) *
          (xCoord n₁ * heightAboveXAxis n₃ -
            heightAboveXAxis n₁ * xCoord n₃) := by ring
    _ = xCoord n₁ * heightAboveXAxis n₃ -
          heightAboveXAxis n₁ * xCoord n₃ := by rw [hn₂_coord, one_mul]

private theorem positive_cot_half_data
    {c s q : ℝ} (hs : 0 < s) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hq_def : q = (1 + c) / s) :
    0 < q ∧
      s = halfAngleSine q ∧
      c = (q ^ 2 - 1) / (1 + q ^ 2) ∧
      (1 + |c| + s) / 2 = cyclicFactor q := by
  have hs_sq_pos : 0 < s ^ 2 := sq_pos_of_pos hs
  have hc_sq_lt : c ^ 2 < (1 : ℝ) ^ 2 := by nlinarith [hcircle]
  have hc_bounds : -1 < c ∧ c < 1 :=
    abs_lt_of_sq_lt_sq' hc_sq_lt (by norm_num)
  have hnum : 0 < 1 + c := by linarith
  have hq : 0 < q := by rw [hq_def]; exact div_pos hnum hs
  have hs_ne : s ≠ 0 := ne_of_gt hs
  have hqden : 0 < 1 + q ^ 2 := by positivity
  have hsin : s = halfAngleSine q := by
    rw [hq_def]
    dsimp [halfAngleSine]
    field_simp [hs_ne]
    nlinarith [hcircle]
  have hcos : c = (q ^ 2 - 1) / (1 + q ^ 2) := by
    rw [hq_def]
    field_simp [hs_ne]
    nlinarith [hcircle]
  refine ⟨hq, hsin, hcos, ?_⟩
  by_cases hq_small : q ≤ 1
  · have hq_sq : q ^ 2 ≤ 1 := by nlinarith
    have hc_nonpos : c ≤ 0 := by
      rw [hcos]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hqden)
    rw [abs_of_nonpos hc_nonpos, cyclicFactor, max_eq_left hq_small, mul_one, hsin, hcos]
    unfold halfAngleSine
    field_simp [ne_of_gt hqden]
    ring
  · have hq_large : 1 ≤ q := le_of_not_ge hq_small
    have hq_sq : 1 ≤ q ^ 2 := by nlinarith
    have hc_nonneg : 0 ≤ c := by
      rw [hcos]
      exact div_nonneg (by linarith) (le_of_lt hqden)
    rw [abs_of_nonneg hc_nonneg, cyclicFactor, max_eq_right hq_large, hsin, hcos]
    unfold halfAngleSine
    field_simp [ne_of_gt hqden]
    ring

private theorem oriented_det_cycle_relation
    (sigma : ℝ) (n₁ n₂ n₃ : Point) (hn₂ : ‖n₂‖ = (1 : ℝ)) :
    sigma * planarDet n₃ n₁ +
        (sigma * planarDet n₁ n₂) * inner ℝ n₂ n₃ +
        (sigma * planarDet n₂ n₃) * inner ℝ n₁ n₂ = 0 := by
  have hcomp := planarDet_comp_of_unit_middle n₁ n₂ n₃ hn₂
  rw [planarDet_swap n₁ n₃, hcomp]
  ring

/--
The dot product and positive oriented determinant of two unit normals give
the cotangent half-angle coordinate used by the cyclic scalar argument.
-/
theorem cyclicHalfAngleCot_data
    {sigma : ℝ} {n m : Point}
    (hn : ‖n‖ = (1 : ℝ)) (hm : ‖m‖ = (1 : ℝ))
    (hsigma : sigma ^ 2 = 1)
    (hs : 0 < sigma * planarDet n m) :
    0 < cyclicHalfAngleCot sigma n m ∧
      sigma * planarDet n m = halfAngleSine (cyclicHalfAngleCot sigma n m) ∧
      inner ℝ n m =
        (cyclicHalfAngleCot sigma n m ^ 2 - 1) /
          (1 + cyclicHalfAngleCot sigma n m ^ 2) ∧
      (1 + |inner ℝ n m| + sigma * planarDet n m) / 2 =
        cyclicFactor (cyclicHalfAngleCot sigma n m) := by
  have hcircle := dot_sq_add_oriented_sine_sq hn hm hsigma
  exact positive_cot_half_data hs hcircle rfl

theorem cyclicHalfAngleCot_pos
    {sigma : ℝ} {n m : Point}
    (hn : ‖n‖ = (1 : ℝ)) (hm : ‖m‖ = (1 : ℝ))
    (hsigma : sigma ^ 2 = 1)
    (hs : 0 < sigma * planarDet n m) :
    0 < cyclicHalfAngleCot sigma n m :=
  (cyclicHalfAngleCot_data hn hm hsigma hs).1

theorem orientedSine_eq_halfAngleSine_cyclicHalfAngleCot
    {sigma : ℝ} {n m : Point}
    (hn : ‖n‖ = (1 : ℝ)) (hm : ‖m‖ = (1 : ℝ))
    (hsigma : sigma ^ 2 = 1)
    (hs : 0 < sigma * planarDet n m) :
    sigma * planarDet n m = halfAngleSine (cyclicHalfAngleCot sigma n m) :=
  (cyclicHalfAngleCot_data hn hm hsigma hs).2.1

theorem cyclicThreshold_eq_cyclicFactor
    {sigma : ℝ} {n m : Point}
    (hn : ‖n‖ = (1 : ℝ)) (hm : ‖m‖ = (1 : ℝ))
    (hsigma : sigma ^ 2 = 1)
    (hs : 0 < sigma * planarDet n m) :
    (1 + |inner ℝ n m| + sigma * planarDet n m) / 2 =
      cyclicFactor (cyclicHalfAngleCot sigma n m) :=
  (cyclicHalfAngleCot_data hn hm hsigma hs).2.2.2

/--
The three positive cotangent half-angle coordinates of a positively winding
triple of unit normals satisfy the scalar cyclic relation.
-/
theorem cyclicHalfAngleCot_relation
    {sigma : ℝ} {n₁ n₂ n₃ : Point}
    (hn₁ : ‖n₁‖ = (1 : ℝ))
    (hn₂ : ‖n₂‖ = (1 : ℝ))
    (hn₃ : ‖n₃‖ = (1 : ℝ))
    (hsigma : sigma ^ 2 = 1)
    (hs₁ : 0 < sigma * planarDet n₁ n₂)
    (hs₂ : 0 < sigma * planarDet n₂ n₃)
    (hs₃ : 0 < sigma * planarDet n₃ n₁) :
    cyclicHalfAngleCot sigma n₁ n₂ * cyclicHalfAngleCot sigma n₂ n₃ +
      cyclicHalfAngleCot sigma n₂ n₃ * cyclicHalfAngleCot sigma n₃ n₁ +
      cyclicHalfAngleCot sigma n₃ n₁ * cyclicHalfAngleCot sigma n₁ n₂ = 1 := by
  let x : ℝ := inner ℝ n₁ n₂
  let y : ℝ := inner ℝ n₂ n₃
  let z : ℝ := inner ℝ n₃ n₁
  let a : ℝ := sigma * planarDet n₁ n₂
  let b : ℝ := sigma * planarDet n₂ n₃
  let c : ℝ := sigma * planarDet n₃ n₁
  have ha : 0 < a := hs₁
  have hb : 0 < b := hs₂
  have hc : 0 < c := hs₃
  have hab : a * b = planarDet n₁ n₂ * planarDet n₂ n₃ := by
    dsimp [a, b]
    calc
      (sigma * planarDet n₁ n₂) * (sigma * planarDet n₂ n₃) =
          sigma ^ 2 * (planarDet n₁ n₂ * planarDet n₂ n₃) := by ring
      _ = planarDet n₁ n₂ * planarDet n₂ n₃ := by rw [hsigma, one_mul]
  have hcomp : z = x * y - a * b := by
    calc
      z = inner ℝ n₁ n₃ := by dsimp [z]; rw [real_inner_comm]
      _ = x * y - planarDet n₁ n₂ * planarDet n₂ n₃ := by
        simpa [x, y] using inner_comp_of_unit_middle n₁ n₂ n₃ hn₂
      _ = x * y - a * b := by rw [hab]
  have hcycle₁ : c + a * y + b * x = 0 := by
    simpa [a, b, c, x, y, add_assoc] using
      oriented_det_cycle_relation sigma n₁ n₂ n₃ hn₂
  have hcycle₂ : a + b * z + c * y = 0 := by
    simpa [a, b, c, y, z, add_assoc] using
      oriented_det_cycle_relation sigma n₂ n₃ n₁ hn₃
  have hcycle₃ : b + c * x + a * z = 0 := by
    simpa [a, b, c, x, z, add_assoc] using
      oriented_det_cycle_relation sigma n₃ n₁ n₂ hn₁
  have hlinear :
      a + b + c + (a * y + b * x) + (b * z + c * y) + (c * x + a * z) = 0 := by
    linarith
  have hlast : c * x * y + a * y * z + b * z * x - a * b * c = 0 := by
    calc
      c * x * y + a * y * z + b * z * x - a * b * c =
          c * (x * y - z - a * b) + z * (c + a * y + b * x) := by ring
      _ = 0 := by rw [hcomp, hcycle₁]; ring
  have hnumerator :
      c * (1 + x) * (1 + y) + a * (1 + y) * (1 + z) +
          b * (1 + z) * (1 + x) = a * b * c := by
    have hdecomp :
        c * (1 + x) * (1 + y) + a * (1 + y) * (1 + z) +
              b * (1 + z) * (1 + x) - a * b * c =
            (a + b + c + (a * y + b * x) + (b * z + c * y) +
              (c * x + a * z)) +
              (c * x * y + a * y * z + b * z * x - a * b * c) := by ring
    apply sub_eq_zero.mp
    rw [hdecomp, hlinear, hlast]
    ring
  change ((1 + x) / a) * ((1 + y) / b) +
      ((1 + y) / b) * ((1 + z) / c) +
      ((1 + z) / c) * ((1 + x) / a) = 1
  field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hc]
  nlinarith [hnumerator]

/-- All coordinate conclusions needed from a positively winding normal triple. -/
theorem cyclic_normals_data
    {sigma : ℝ} {n₁ n₂ n₃ : Point}
    (hn₁ : ‖n₁‖ = (1 : ℝ))
    (hn₂ : ‖n₂‖ = (1 : ℝ))
    (hn₃ : ‖n₃‖ = (1 : ℝ))
    (hsigma : sigma ^ 2 = 1)
    (hs₁ : 0 < sigma * planarDet n₁ n₂)
    (hs₂ : 0 < sigma * planarDet n₂ n₃)
    (hs₃ : 0 < sigma * planarDet n₃ n₁) :
    let u := cyclicHalfAngleCot sigma n₁ n₂
    let v := cyclicHalfAngleCot sigma n₂ n₃
    let w := cyclicHalfAngleCot sigma n₃ n₁
    (0 < u ∧ 0 < v ∧ 0 < w) ∧
      u * v + v * w + w * u = 1 ∧
      (sigma * planarDet n₁ n₂ = halfAngleSine u ∧
        sigma * planarDet n₂ n₃ = halfAngleSine v ∧
        sigma * planarDet n₃ n₁ = halfAngleSine w) ∧
      ((1 + |inner ℝ n₁ n₂| + sigma * planarDet n₁ n₂) / 2 =
          cyclicFactor u ∧
        (1 + |inner ℝ n₂ n₃| + sigma * planarDet n₂ n₃) / 2 =
          cyclicFactor v ∧
        (1 + |inner ℝ n₃ n₁| + sigma * planarDet n₃ n₁) / 2 =
          cyclicFactor w) := by
  dsimp
  refine ⟨⟨cyclicHalfAngleCot_pos hn₁ hn₂ hsigma hs₁,
      cyclicHalfAngleCot_pos hn₂ hn₃ hsigma hs₂,
      cyclicHalfAngleCot_pos hn₃ hn₁ hsigma hs₃⟩,
    cyclicHalfAngleCot_relation hn₁ hn₂ hn₃ hsigma hs₁ hs₂ hs₃,
    ⟨orientedSine_eq_halfAngleSine_cyclicHalfAngleCot hn₁ hn₂ hsigma hs₁,
      orientedSine_eq_halfAngleSine_cyclicHalfAngleCot hn₂ hn₃ hsigma hs₂,
      orientedSine_eq_halfAngleSine_cyclicHalfAngleCot hn₃ hn₁ hsigma hs₃⟩,
    ⟨cyclicThreshold_eq_cyclicFactor hn₁ hn₂ hsigma hs₁,
      cyclicThreshold_eq_cyclicFactor hn₂ hn₃ hsigma hs₂,
      cyclicThreshold_eq_cyclicFactor hn₃ hn₁ hsigma hs₃⟩⟩

/--
Coordinate-geometric assembly of the cyclic-owner scalar branch. The three
threshold hypotheses are exactly the dot-determinant form supplied by owned
square-frame axes; no angle or trigonometric parametrization is assumed.
-/
theorem lambda_sum_ge_two_of_cyclic_normal_system
    {sigma l1 l2 l3 H1 H2 H3 : ℝ} {n₁ n₂ n₃ : Point}
    (hn₁ : ‖n₁‖ = (1 : ℝ))
    (hn₂ : ‖n₂‖ = (1 : ℝ))
    (hn₃ : ‖n₃‖ = (1 : ℝ))
    (hsigma : sigma ^ 2 = 1)
    (hs₁ : 0 < sigma * planarDet n₁ n₂)
    (hs₂ : 0 < sigma * planarDet n₂ n₃)
    (hs₃ : 0 < sigma * planarDet n₃ n₁)
    (hsystem : SineSystem l1 l2 l3 H1 H2 H3
      (sigma * planarDet n₁ n₂)
      (sigma * planarDet n₂ n₃)
      (sigma * planarDet n₃ n₁))
    (hH1 : H1 =
      (1 + |inner ℝ n₁ n₂| + sigma * planarDet n₁ n₂) / 2)
    (hH2 : H2 =
      (1 + |inner ℝ n₂ n₃| + sigma * planarDet n₂ n₃) / 2)
    (hH3 : H3 =
      (1 + |inner ℝ n₃ n₁| + sigma * planarDet n₃ n₁) / 2) :
    2 ≤ l1 + l2 + l3 := by
  let u := cyclicHalfAngleCot sigma n₁ n₂
  let v := cyclicHalfAngleCot sigma n₂ n₃
  let w := cyclicHalfAngleCot sigma n₃ n₁
  obtain ⟨⟨hu, hv, hw⟩, hrel, ⟨hsine₁, hsine₂, hsine₃⟩,
      ⟨hfactor₁, hfactor₂, hfactor₃⟩⟩ :=
    cyclic_normals_data hn₁ hn₂ hn₃ hsigma hs₁ hs₂ hs₃
  rcases hsystem with ⟨hsystem₁, hsystem₂, hsystem₃⟩
  apply cyclic_lambda_sum_ge_two_of_sine_system hu hv hw hrel
  · calc
      cyclicFactor u =
          (1 + |inner ℝ n₁ n₂| + sigma * planarDet n₁ n₂) / 2 :=
        hfactor₁.symm
      _ = H1 := hH1.symm
      _ = l2 * (sigma * planarDet n₁ n₂) +
          l3 * (sigma * planarDet n₃ n₁) := hsystem₁
      _ = l2 * halfAngleSine u + l3 * halfAngleSine w := by rw [hsine₁, hsine₃]
  · calc
      cyclicFactor v =
          (1 + |inner ℝ n₂ n₃| + sigma * planarDet n₂ n₃) / 2 :=
        hfactor₂.symm
      _ = H2 := hH2.symm
      _ = l3 * (sigma * planarDet n₂ n₃) +
          l1 * (sigma * planarDet n₁ n₂) := hsystem₂
      _ = l3 * halfAngleSine v + l1 * halfAngleSine u := by rw [hsine₂, hsine₁]
  · calc
      cyclicFactor w =
          (1 + |inner ℝ n₃ n₁| + sigma * planarDet n₃ n₁) / 2 :=
        hfactor₃.symm
      _ = H3 := hH3.symm
      _ = l1 * (sigma * planarDet n₃ n₁) +
          l2 * (sigma * planarDet n₂ n₃) := hsystem₃
      _ = l1 * halfAngleSine w + l2 * halfAngleSine v := by rw [hsine₃, hsine₂]

end CenterAreaLemma.Reciprocal
