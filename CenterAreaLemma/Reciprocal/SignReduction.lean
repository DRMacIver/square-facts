import CenterAreaLemma.Reciprocal.Extremal
import CenterAreaLemma.Reciprocal.Normalization

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma.Reciprocal

/-- Pairwise disjoint unit squares with nonobtuse centers cannot be collinear. -/
theorem signedDoubleArea_ne_zero_of_pairwise_disjoint_nonObtuse
    (S_A S_B S_C : UnitSquare)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle S_A.center S_B.center S_C.center) :
    signedDoubleArea S_A.center S_B.center S_C.center ≠ 0 := by
  have hAB : 1 ≤ dist S_A.center S_B.center :=
    disjoint_unit_squares_center_distance_ge_one S_A S_B hdisj.1
  have hAC : 1 ≤ dist S_A.center S_C.center :=
    disjoint_unit_squares_center_distance_ge_one S_A S_C hdisj.2.1
  have hBC : 1 ≤ dist S_B.center S_C.center :=
    disjoint_unit_squares_center_distance_ge_one S_B S_C hdisj.2.2
  let B : Point := S_B.center - S_A.center
  let C : Point := S_C.center - S_A.center
  have hB : 1 ≤ dist origin B := by
    simpa [B, origin, dist_eq_norm, norm_sub_rev] using hAB
  have hC : 1 ≤ dist origin C := by
    simpa [C, origin, dist_eq_norm, norm_sub_rev] using hAC
  have hBC' : 1 ≤ dist B C := by
    rw [show dist B C = dist S_B.center S_C.center by
      exact dist_sub_right S_B.center S_C.center S_A.center]
    exact hBC
  have hnonobtuse' : NonObtuseTriangle origin B C :=
    (nonObtuseTriangle_translate_first S_A.center S_B.center S_C.center).mp hnonobtuse
  have hside_bound :=
    (side_sq_le_two_signedDoubleArea_sq ⟨hB, hBC', hC⟩ hnonobtuse').1
  have harea :
      signedDoubleArea origin B C =
        signedDoubleArea S_A.center S_B.center S_C.center := by
    simp [B, C, signedDoubleArea_eq_planarDet_sub, origin]
  intro hzero
  rw [harea, hzero] at hside_bound
  norm_num only [zero_pow, mul_zero] at hside_bound
  nlinarith [sq_nonneg (dist origin B - 1)]

/--
It is enough to rule out positively oriented counterexamples. A negatively
oriented counterexample becomes positive after swapping its final two squares;
the zero-area case is excluded by unit separation and nonobtuseness.
-/
theorem triangleArea_ge_half_of_positive_subcritical_impossible
    (himpossible : ∀ S_A S_B S_C : UnitSquare,
      PairwiseInteriorDisjoint S_A S_B S_C →
      NonObtuseTriangle S_A.center S_B.center S_C.center →
      0 < signedDoubleArea S_A.center S_B.center S_C.center →
      signedDoubleArea S_A.center S_B.center S_C.center < 1 → False)
    (S_A S_B S_C : UnitSquare)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle S_A.center S_B.center S_C.center) :
    triangleArea S_A.center S_B.center S_C.center ≥ (1 / 2 : ℝ) := by
  let D : ℝ := signedDoubleArea S_A.center S_B.center S_C.center
  have hD_ne : D ≠ 0 :=
    signedDoubleArea_ne_zero_of_pairwise_disjoint_nonObtuse
      S_A S_B S_C hdisj hnonobtuse
  by_contra hnot
  have harea_lt :
      triangleArea S_A.center S_B.center S_C.center < (1 / 2 : ℝ) :=
    lt_of_not_ge hnot
  have habs_lt : |D| < 1 := by
    dsimp [triangleArea, D] at harea_lt ⊢
    linarith
  by_cases hD_pos : 0 < D
  · apply himpossible S_A S_B S_C hdisj hnonobtuse hD_pos
    exact lt_of_le_of_lt (le_abs_self D) habs_lt
  · have hD_neg : D < 0 := lt_of_le_of_ne (le_of_not_gt hD_pos) hD_ne
    have hdisj_swapped : PairwiseInteriorDisjoint S_A S_C S_B :=
      ⟨hdisj.2.1, hdisj.1, hdisj.2.2.symm⟩
    have hnonobtuse_swapped :
        NonObtuseTriangle S_A.center S_C.center S_B.center :=
      nonObtuse_swap S_A.center S_B.center S_C.center hnonobtuse
    have hswapped_pos :
        0 < signedDoubleArea S_A.center S_C.center S_B.center := by
      rw [signedDoubleArea_swap_last]
      simpa [D] using neg_pos.mpr hD_neg
    have hswapped_lt :
        signedDoubleArea S_A.center S_C.center S_B.center < 1 := by
      rw [signedDoubleArea_swap_last]
      rw [abs_of_neg hD_neg] at habs_lt
      simpa [D] using habs_lt
    exact himpossible S_A S_C S_B hdisj_swapped hnonobtuse_swapped
      hswapped_pos hswapped_lt

end CenterAreaLemma.Reciprocal
