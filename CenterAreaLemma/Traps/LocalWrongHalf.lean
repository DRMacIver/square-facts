import CenterAreaLemma.Traps.LocalWrongHalfInterval
import CenterAreaLemma.Core
import CenterAreaLemma.Geometry

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

/-- Wrong-half ordered side-square clearance from the fixed square.

This is the right-lower-half analogue of
`right_side_ordered_clearance_of_disjoint`: for ordered northwest support
normals of `S_B`, disjointness from the fixed square should force either
vertical clearance or the oblique clearance used in the wrong-half oblique
branch. -/
theorem rightLower_side_ordered_clearance_of_disjoint
    (S_A S_B : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hAB : Disjoint (interior S_A.carrier) (interior S_B.carrier))
    (hB : RightSideLowerHalf S_B.center)
    (a c : ℝ)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hcarrier :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point c a)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-a) c)| ≤ (1 / 2 : ℝ)}) :
      let h : ℝ := (1 + a + c) / 2
      h ≤ xCoord S_B.center ∨
        h ≤ xCoord S_B.center * c + heightAboveXAxis S_B.center * a := by
  intro h
  by_contra hnot
  have hvertical_fail : xCoord S_B.center < h := by
    exact lt_of_not_ge (fun hle => hnot (Or.inl hle))
  have hoblique_fail :
      xCoord S_B.center * c + heightAboveXAxis S_B.center * a < h := by
    exact lt_of_not_ge (fun hle => hnot (Or.inr hle))
  let p : ℝ := xCoord S_B.center - (1 / 2 : ℝ)
  let r : ℝ := (1 / 2 : ℝ) - heightAboveXAxis S_B.center
  have hp : (1 / 2 : ℝ) ≤ p := by
    dsimp [p]
    linarith [hB.1]
  have hr0 : 0 ≤ r := by
    dsimp [r]
    linarith [hB.2.2]
  have hr1 : r ≤ (1 : ℝ) := by
    dsimp [r]
    linarith [hB.2.1]
  have hvertical_fail_p : p < (a + c) / 2 := by
    dsimp [p, h] at hvertical_fail ⊢
    linarith
  have hoblique_fail_p : p * c - r * a < (1 / 2 : ℝ) := by
    dsimp [p, r, h] at hoblique_fail ⊢
    nlinarith
  rcases wrongHalf_right_edge_entry_interval p r a c hp hr0 hr1 ha0 hac hunit
      hvertical_fail_p hoblique_fail_p with
    ⟨t, ht_lower, ht_upper, hu_abs, hw_abs⟩
  let P : Point := point (1 / 2 : ℝ) (heightAboveXAxis S_B.center + t)
  have he_norm : ‖(point c a)‖ = (1 : ℝ) := by
    have hsq : ‖(point c a)‖ ^ 2 = (1 : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [point, hunit, add_comm]
    have hn : 0 ≤ ‖(point c a)‖ := norm_nonneg _
    nlinarith
  have hf_norm : ‖(point (-a) c)‖ = (1 : ℝ) := by
    have hsq : ‖(point (-a) c)‖ ^ 2 = (1 : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [point]
      nlinarith
    have hn : 0 ≤ ‖(point (-a) c)‖ := norm_nonneg _
    nlinarith
  have hef : inner ℝ (point c a) (point (-a) c) = 0 := by
    simp [real_inner_eq_re_inner, PiLp.inner_apply, point, Fin.sum_univ_two]
    ring
  have hP_interior : P ∈ interior S_B.carrier := by
    apply unit_square_mem_interior_of_abs_inner_lt S_B P (point c a) (point (-a) c)
      he_norm hf_norm hef hcarrier
    · have hcoord :
          inner ℝ (P - S_B.center) (point c a) = a * t - p * c := by
        dsimp [P, p]
        simp [inner_sub_left_eq_coords, point, xCoord, heightAboveXAxis]
        ring
      simpa [hcoord] using hu_abs
    · have hcoord :
          inner ℝ (P - S_B.center) (point (-a) c) = p * a + c * t := by
        dsimp [P, p]
        simp [inner_sub_left_eq_coords, point, xCoord, heightAboveXAxis]
        ring
      simpa [hcoord] using hw_abs
  have hxP : xCoord P = (1 / 2 : ℝ) := by
    simp [P, point, xCoord]
  have hyP : |heightAboveXAxis P| < (1 / 2 : ℝ) := by
    have hy_eq : heightAboveXAxis P = (1 / 2 : ℝ) - r + t := by
      dsimp [P, r]
      simp [point, heightAboveXAxis]
    rw [hy_eq]
    exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  exact no_moving_interior_on_fixed_right_edge_of_disjoint
    S_A S_B hA hAB P hP_interior hxP hyP


end CenterAreaLemma
