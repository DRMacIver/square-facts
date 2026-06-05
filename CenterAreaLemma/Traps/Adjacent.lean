import CenterAreaLemma.Algebra

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

/-- Concrete geometric bridge for the right-side adjacent trap.

If a right-side square is represented with ordered side normals `(c,a)` and
`(-a,c)`, then disjointness from the fixed axis-aligned square forces one of
the two clearance alternatives used by the straight-side algebra. -/
theorem right_side_ordered_clearance_of_disjoint
    (S_A S : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : Disjoint (interior S_A.carrier) (interior S.carrier))
    (hS : RightSideStrip S.center)
    (a c : ℝ)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hcarrier :
      S.carrier =
        {P : Point |
          |inner ℝ (P - S.center) (point c a)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S.center) (point (-a) c)| ≤ (1 / 2 : ℝ)}) :
    let p : ℝ := xCoord S.center - (1 / 2 : ℝ)
    let r : ℝ := (1 / 2 : ℝ) - heightAboveXAxis S.center
    p ≥ (a + c) / 2 ∨ p * c - r * a ≥ (1 / 2 : ℝ) := by
  intro p r
  by_contra hnot
  have hvertical_fail : p < (a + c) / 2 := by
    exact lt_of_not_ge (fun h => hnot (Or.inl h))
  have hoblique_fail : p * c - r * a < (1 / 2 : ℝ) := by
    exact lt_of_not_ge (fun h => hnot (Or.inr h))
  rcases hS with ⟨hx1, hy0, hyhalf⟩
  have hp : (1 / 2 : ℝ) ≤ p := by
    dsimp [p]
    linarith
  have hr0 : 0 ≤ r := by
    dsimp [r]
    linarith
  have hr1 : r ≤ (1 / 2 : ℝ) := by
    dsimp [r]
    linarith
  rcases adjacent_right_edge_entry_interval p r a c hp hr0 hr1 ha0 hac hunit
      hvertical_fail hoblique_fail with
    ⟨t, ht_lower, ht_upper, hu_abs, hw_abs⟩
  let P : Point := point (1 / 2 : ℝ) (heightAboveXAxis S.center + t)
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
  have hP_interior : P ∈ interior S.carrier := by
    apply unit_square_mem_interior_of_abs_inner_lt S P (point c a) (point (-a) c)
      he_norm hf_norm hef hcarrier
    · have hcoord :
          inner ℝ (P - S.center) (point c a) = a * t - p * c := by
        dsimp [P, p]
        simp [inner_sub_left_eq_coords, point, xCoord, heightAboveXAxis]
        ring
      simpa [hcoord] using hu_abs
    · have hcoord :
          inner ℝ (P - S.center) (point (-a) c) = p * a + c * t := by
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
    S_A S hA hdisj P hP_interior hxP hyP

/-- In the steep-normal case `c < a`, disjointness from the fixed square forces
vertical clearance.  If the northwest corner of the moving square is still to
the left of the fixed square's right edge, a small inward perturbation of that
corner lies in both interiors. -/
theorem right_side_steep_vertical_clearance_of_disjoint
    (S_A S : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : Disjoint (interior S_A.carrier) (interior S.carrier))
    (hS : RightSideStrip S.center)
    (a c : ℝ)
    (_ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hcarrier :
      S.carrier =
        {P : Point |
          |inner ℝ (P - S.center) (point c a)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S.center) (point (-a) c)| ≤ (1 / 2 : ℝ)}) :
    let p : ℝ := xCoord S.center - (1 / 2 : ℝ)
    p ≥ (a + c) / 2 := by
  intro p
  by_contra hnot
  have hvertical_fail : p < (a + c) / 2 := lt_of_not_ge hnot
  rcases hS with ⟨hx1, hy0, hyhalf⟩
  let r : ℝ := (1 / 2 : ℝ) - heightAboveXAxis S.center
  have hp : (1 / 2 : ℝ) ≤ p := by
    dsimp [p]
    linarith
  have hr0 : 0 ≤ r := by
    dsimp [r]
    linarith
  have hr1 : r ≤ (1 / 2 : ℝ) := by
    dsimp [r]
    linarith
  have ha_pos : 0 < a := lt_of_le_of_lt hc0 hca
  have hsum_pos : 0 < a + c := by linarith
  have hdiff_pos : 0 < a - c := by linarith
  have ha_le_one : a ≤ 1 := by nlinarith [hunit, sq_nonneg (a - 1)]
  have hc_le_one : c ≤ 1 := by nlinarith [hunit, hc0, sq_nonneg (c - 1)]
  let xMargin : ℝ := ((a + c) / 2 - p) / (a + c)
  let yMargin : ℝ := (r + (a - c) / 2) / (a - c)
  have hxMargin_pos : 0 < xMargin := by
    dsimp [xMargin]
    exact div_pos (by linarith) hsum_pos
  have hyMargin_pos : 0 < yMargin := by
    dsimp [yMargin]
    exact div_pos (by nlinarith) hdiff_pos
  let upper : ℝ := min (1 / 2 : ℝ) (min xMargin yMargin)
  have hupper_pos : 0 < upper := by
    dsimp [upper]
    exact lt_min (by norm_num) (lt_min hxMargin_pos hyMargin_pos)
  rcases exists_between hupper_pos with ⟨ε, hεpos, hεupper⟩
  have hε_half : ε < (1 / 2 : ℝ) := by
    have hle : upper ≤ (1 / 2 : ℝ) := by
      dsimp [upper]
      exact min_le_left _ _
    exact lt_of_lt_of_le hεupper hle
  have hε_xMargin : ε < xMargin := by
    have hle : upper ≤ xMargin := by
      dsimp [upper]
      exact le_trans (min_le_right _ _) (min_le_left _ _)
    exact lt_of_lt_of_le hεupper hle
  have hε_yMargin : ε < yMargin := by
    have hle : upper ≤ yMargin := by
      dsimp [upper]
      exact le_trans (min_le_right _ _) (min_le_right _ _)
    exact lt_of_lt_of_le hεupper hle
  let P : Point :=
    point ((1 / 2 : ℝ) + p - (a + c) / 2 + ε * (a + c))
      ((1 / 2 : ℝ) - r + (c - a) / 2 + ε * (a - c))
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
  have hP_interior : P ∈ interior S.carrier := by
    apply unit_square_mem_interior_of_abs_inner_lt S P (point c a) (point (-a) c)
      he_norm hf_norm hef hcarrier
    · have hcoord :
          inner ℝ (P - S.center) (point c a) = -(1 / 2 : ℝ) + ε := by
        have hraw :
            inner ℝ (P - S.center) (point c a) =
              (a ^ 2 + c ^ 2) * (-(1 / 2 : ℝ) + ε) := by
          dsimp [P, p, r]
          simp [inner_sub_left_eq_coords, point, xCoord, heightAboveXAxis]
          ring
        rw [hraw, hunit]
        ring
      rw [hcoord]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · have hcoord :
          inner ℝ (P - S.center) (point (-a) c) = (1 / 2 : ℝ) - ε := by
        have hraw :
            inner ℝ (P - S.center) (point (-a) c) =
              (a ^ 2 + c ^ 2) * ((1 / 2 : ℝ) - ε) := by
          dsimp [P, p, r]
          simp [inner_sub_left_eq_coords, point, xCoord, heightAboveXAxis]
          ring
        rw [hraw, hunit]
        ring
      rw [hcoord]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hP_fixed : P ∈ interior axisAlignedUnitSquareAtOrigin := by
    apply axisAlignedUnitSquareAtOrigin_mem_interior_of_abs_lt
    · have hxP :
          xCoord P = (1 / 2 : ℝ) + p - (a + c) / 2 + ε * (a + c) := by
        simp [P, point, xCoord]
      rw [hxP]
      have hx_right : (1 / 2 : ℝ) + p - (a + c) / 2 + ε * (a + c) < 1 / 2 := by
        have hxmul : ε * (a + c) < ((a + c) / 2 - p) := by
          have hxMargin_mul : xMargin * (a + c) = (a + c) / 2 - p := by
            dsimp [xMargin]
            field_simp [ne_of_gt hsum_pos]
          calc
            ε * (a + c) < xMargin * (a + c) :=
              mul_lt_mul_of_pos_right hε_xMargin hsum_pos
            _ = (a + c) / 2 - p := hxMargin_mul
        linarith
      have hx_left : -(1 / 2 : ℝ) < (1 / 2 : ℝ) + p - (a + c) / 2 + ε * (a + c) := by
        have hε_nonneg : 0 ≤ ε := le_of_lt hεpos
        have hsum_nonneg : 0 ≤ a + c := le_of_lt hsum_pos
        have hεterm_nonneg : 0 ≤ ε * (a + c) := mul_nonneg hε_nonneg hsum_nonneg
        linarith
      exact abs_lt.mpr ⟨hx_left, hx_right⟩
    · have hyP :
          heightAboveXAxis P =
            (1 / 2 : ℝ) - r + (c - a) / 2 + ε * (a - c) := by
        simp [P, point, heightAboveXAxis]
      rw [hyP]
      have hy_right :
          (1 / 2 : ℝ) - r + (c - a) / 2 + ε * (a - c) < 1 / 2 := by
        have hymul : ε * (a - c) < r + (a - c) / 2 := by
          have hyMargin_mul : yMargin * (a - c) = r + (a - c) / 2 := by
            dsimp [yMargin]
            field_simp [ne_of_gt hdiff_pos]
          calc
            ε * (a - c) < yMargin * (a - c) :=
              mul_lt_mul_of_pos_right hε_yMargin hdiff_pos
            _ = r + (a - c) / 2 := hyMargin_mul
        linarith
      have hy_left :
          -(1 / 2 : ℝ) < (1 / 2 : ℝ) - r + (c - a) / 2 + ε * (a - c) := by
        have hεdiff_pos : 0 < ε * (a - c) := mul_pos hεpos hdiff_pos
        linarith
      exact abs_lt.mpr ⟨hy_left, hy_right⟩
  have hP_A : P ∈ interior S_A.carrier := by
    simpa [hA.2] using hP_fixed
  rw [Set.disjoint_left] at hdisj
  exact hdisj hP_A hP_interior

/-- Ordered right-side midpoint-support contradiction.

This is the straight-side midpoint trap for `S_B`, stated in the form needed
after midpoint obstruction chooses the northwest side normal `(-a,c)`. -/
theorem right_side_ordered_midpoint_support_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hAB : Disjoint (interior S_A.carrier) (interior S_B.carrier))
    (hB : RightSideStrip S_B.center)
    (hC : TopSideStrip S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (a c : ℝ)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hcarrier :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point c a)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-a) c)| ≤ (1 / 2 : ℝ)})
    (hsupport : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-a) c)) :
    False := by
  let p : ℝ := xCoord S_B.center - (1 / 2 : ℝ)
  let r : ℝ := (1 / 2 : ℝ) - heightAboveXAxis S_B.center
  let q : ℝ := heightAboveXAxis S_C.center - (1 / 2 : ℝ)
  let s : ℝ := (1 / 2 : ℝ) - xCoord S_C.center
  have hparamsB := rightSideStrip_params S_B.center hB
  have hparamsC := topSideStrip_params S_C.center hC
  dsimp [p, r] at hparamsB
  dsimp [q, s] at hparamsC
  rcases hparamsB with ⟨hp, hr0, hr1, _hxB, _hyB⟩
  rcases hparamsC with ⟨hq, hs0, hs1, _hyC, _hxC⟩
  have hclear :
      p ≥ (a + c) / 2 ∨ p * c - r * a ≥ (1 / 2 : ℝ) := by
    have h := right_side_ordered_clearance_of_disjoint
      S_A S_B hA hAB hB a c ha0 hac hunit hcarrier
    dsimp [p, r] at h
    exact h
  have hDlt := adjacent_side_strip_Dlt S_B.center S_C.center hB hC harea
  dsimp [p, r, q, s] at hDlt
  have hmid_lt :
      a * (p + s) + c * (q + r) < 1 :=
    adjacent_straight_side_midpoint_inside_B_algebra
      p q r s a c hp hq hr0 hr1 hs0 hs1 ha0 hac hunit hclear hDlt
  have hsupport_coords :
      (1 : ℝ) ≤ a * (p + s) + c * (q + r) := by
    have hinner := inner_sub_left_eq_coords S_B.center S_C.center (point (-a) c)
    have hxdisp : xCoord S_C.center - xCoord S_B.center = -(p + s) := by
      dsimp [p, s]
      ring
    have hydisp : heightAboveXAxis S_C.center - heightAboveXAxis S_B.center = q + r := by
      dsimp [q, r]
      ring
    rw [hinner, hxdisp, hydisp] at hsupport
    simp [point, xCoord, heightAboveXAxis] at hsupport
    nlinarith
  exact not_lt_of_ge hsupport_coords hmid_lt

/-- Steep-normal right-side midpoint-support contradiction in the oblique
clearance branch.  This is the complementary `c < a` branch where the same
support normal `(-a,c)` is too horizontal for the ordered lemma, but oblique
clearance alone still gives the midpoint trap. -/
theorem right_side_steep_oblique_midpoint_support_contradiction
    (S_B S_C : UnitSquare)
    (hB : RightSideStrip S_B.center)
    (hC : TopSideStrip S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (a c : ℝ)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hoblique :
      let p : ℝ := xCoord S_B.center - (1 / 2 : ℝ)
      let r : ℝ := (1 / 2 : ℝ) - heightAboveXAxis S_B.center
      p * c - r * a ≥ (1 / 2 : ℝ))
    (hsupport : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-a) c)) :
    False := by
  let p : ℝ := xCoord S_B.center - (1 / 2 : ℝ)
  let r : ℝ := (1 / 2 : ℝ) - heightAboveXAxis S_B.center
  let q : ℝ := heightAboveXAxis S_C.center - (1 / 2 : ℝ)
  let s : ℝ := (1 / 2 : ℝ) - xCoord S_C.center
  have hparamsB := rightSideStrip_params S_B.center hB
  have hparamsC := topSideStrip_params S_C.center hC
  dsimp [p, r] at hparamsB hoblique
  dsimp [q, s] at hparamsC
  rcases hparamsB with ⟨hp, hr0, hr1, _hxB, _hyB⟩
  rcases hparamsC with ⟨hq, hs0, hs1, _hyC, _hxC⟩
  have hDlt := adjacent_side_strip_Dlt S_B.center S_C.center hB hC harea
  dsimp [p, r, q, s] at hDlt
  have hmid_lt :
      a * (p + s) + c * (q + r) < 1 :=
    adjacent_steep_oblique_midpoint_inside_B_algebra
      p q r s a c hp hq hr0 hr1 hs0 hs1 ha0 hc0 hca hunit hoblique hDlt
  have hsupport_coords :
      (1 : ℝ) ≤ a * (p + s) + c * (q + r) := by
    have hinner := inner_sub_left_eq_coords S_B.center S_C.center (point (-a) c)
    have hxdisp : xCoord S_C.center - xCoord S_B.center = -(p + s) := by
      dsimp [p, s]
      ring
    have hydisp : heightAboveXAxis S_C.center - heightAboveXAxis S_B.center = q + r := by
      dsimp [q, r]
      ring
    rw [hinner, hxdisp, hydisp] at hsupport
    simp [point, xCoord, heightAboveXAxis] at hsupport
    nlinarith
  exact not_lt_of_ge hsupport_coords hmid_lt

/-- Steep-normal right-side midpoint-support contradiction in the vertical
clearance branch. -/
theorem right_side_steep_vertical_midpoint_support_contradiction
    (S_B S_C : UnitSquare)
    (hB : RightSideStrip S_B.center)
    (hC : TopSideStrip S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (a c : ℝ)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hvertical :
      let p : ℝ := xCoord S_B.center - (1 / 2 : ℝ)
      p ≥ (a + c) / 2)
    (hoblique_fail :
      let p : ℝ := xCoord S_B.center - (1 / 2 : ℝ)
      let r : ℝ := (1 / 2 : ℝ) - heightAboveXAxis S_B.center
      p * c - r * a < (1 / 2 : ℝ))
    (hsupport : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-a) c)) :
    False := by
  let p : ℝ := xCoord S_B.center - (1 / 2 : ℝ)
  let r : ℝ := (1 / 2 : ℝ) - heightAboveXAxis S_B.center
  let q : ℝ := heightAboveXAxis S_C.center - (1 / 2 : ℝ)
  let s : ℝ := (1 / 2 : ℝ) - xCoord S_C.center
  have hparamsB := rightSideStrip_params S_B.center hB
  have hparamsC := topSideStrip_params S_C.center hC
  dsimp [p, r] at hparamsB hoblique_fail
  dsimp [p] at hvertical
  dsimp [q, s] at hparamsC
  rcases hparamsB with ⟨hp, hr0, hr1, _hxB, _hyB⟩
  rcases hparamsC with ⟨hq, hs0, hs1, _hyC, _hxC⟩
  have hDlt := adjacent_side_strip_Dlt S_B.center S_C.center hB hC harea
  dsimp [p, r, q, s] at hDlt
  have hmid_lt :
      a * (p + s) + c * (q + r) < 1 :=
    adjacent_steep_vertical_midpoint_inside_B_algebra
      p q r s a c hp hq hr0 hr1 hs0 hs1 ha0 hc0 hca hunit
      hvertical hoblique_fail hDlt
  have hsupport_coords :
      (1 : ℝ) ≤ a * (p + s) + c * (q + r) := by
    have hinner := inner_sub_left_eq_coords S_B.center S_C.center (point (-a) c)
    have hxdisp : xCoord S_C.center - xCoord S_B.center = -(p + s) := by
      dsimp [p, s]
      ring
    have hydisp : heightAboveXAxis S_C.center - heightAboveXAxis S_B.center = q + r := by
      dsimp [q, r]
      ring
    rw [hinner, hxdisp, hydisp] at hsupport
    simp [point, xCoord, heightAboveXAxis] at hsupport
    nlinarith
  exact not_lt_of_ge hsupport_coords hmid_lt

/-- Right-side midpoint-support contradiction for a northwest normal
`(-a,c)`, assuming the right-side square has one of the two clearance
alternatives.  The proof splits by whether the normal is ordered (`a≤c`) or
steep (`c<a`). -/
theorem right_side_northwest_midpoint_support_contradiction_of_clearance
    (S_B S_C : UnitSquare)
    (hB : RightSideStrip S_B.center)
    (hC : TopSideStrip S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (a c : ℝ)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hclear :
      let p : ℝ := xCoord S_B.center - (1 / 2 : ℝ)
      let r : ℝ := (1 / 2 : ℝ) - heightAboveXAxis S_B.center
      p ≥ (a + c) / 2 ∨ p * c - r * a ≥ (1 / 2 : ℝ))
    (hsupport : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-a) c)) :
    False := by
  let p : ℝ := xCoord S_B.center - (1 / 2 : ℝ)
  let r : ℝ := (1 / 2 : ℝ) - heightAboveXAxis S_B.center
  let q : ℝ := heightAboveXAxis S_C.center - (1 / 2 : ℝ)
  let s : ℝ := (1 / 2 : ℝ) - xCoord S_C.center
  have hparamsB := rightSideStrip_params S_B.center hB
  have hparamsC := topSideStrip_params S_C.center hC
  dsimp [p, r] at hparamsB hclear
  dsimp [q, s] at hparamsC
  rcases hparamsB with ⟨hp, hr0, hr1, _hxB, _hyB⟩
  rcases hparamsC with ⟨hq, hs0, hs1, _hyC, _hxC⟩
  have hDlt := adjacent_side_strip_Dlt S_B.center S_C.center hB hC harea
  dsimp [p, r, q, s] at hDlt
  have hmid_lt : a * (p + s) + c * (q + r) < 1 := by
    by_cases hac : a ≤ c
    · exact adjacent_straight_side_midpoint_inside_B_algebra
        p q r s a c hp hq hr0 hr1 hs0 hs1 ha0 hac hunit hclear hDlt
    · have hca : c < a := lt_of_not_ge hac
      rcases hclear with hvertical | hoblique
      · by_cases hoblfail : p * c - r * a < (1 / 2 : ℝ)
        · exact adjacent_steep_vertical_midpoint_inside_B_algebra
            p q r s a c hp hq hr0 hr1 hs0 hs1 ha0 hc0 hca hunit
            hvertical hoblfail hDlt
        · have hoblique_ge : p * c - r * a ≥ (1 / 2 : ℝ) := le_of_not_gt hoblfail
          exact adjacent_steep_oblique_midpoint_inside_B_algebra
            p q r s a c hp hq hr0 hr1 hs0 hs1 ha0 hc0 hca hunit
            hoblique_ge hDlt
      · exact adjacent_steep_oblique_midpoint_inside_B_algebra
          p q r s a c hp hq hr0 hr1 hs0 hs1 ha0 hc0 hca hunit hoblique hDlt
  have hsupport_coords :
      (1 : ℝ) ≤ a * (p + s) + c * (q + r) := by
    have hinner := inner_sub_left_eq_coords S_B.center S_C.center (point (-a) c)
    have hxdisp : xCoord S_C.center - xCoord S_B.center = -(p + s) := by
      dsimp [p, s]
      ring
    have hydisp : heightAboveXAxis S_C.center - heightAboveXAxis S_B.center = q + r := by
      dsimp [q, r]
      ring
    rw [hinner, hxdisp, hydisp] at hsupport
    simp [point, xCoord, heightAboveXAxis] at hsupport
    nlinarith
  exact not_lt_of_ge hsupport_coords hmid_lt

/-- Right-side midpoint-support contradiction for a northwest side normal,
deriving the needed clearance alternative from disjointness from the fixed
square. -/
theorem right_side_northwest_midpoint_support_contradiction_of_disjoint
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hAB : Disjoint (interior S_A.carrier) (interior S_B.carrier))
    (hB : RightSideStrip S_B.center)
    (hC : TopSideStrip S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (a c : ℝ)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hcarrier :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point c a)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-a) c)| ≤ (1 / 2 : ℝ)})
    (hsupport : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-a) c)) :
    False := by
  by_cases hac : a ≤ c
  · exact right_side_ordered_midpoint_support_contradiction
      S_A S_B S_C hA hAB hB hC harea a c ha0 hac hunit hcarrier hsupport
  · have hca : c < a := lt_of_not_ge hac
    let p : ℝ := xCoord S_B.center - (1 / 2 : ℝ)
    let r : ℝ := (1 / 2 : ℝ) - heightAboveXAxis S_B.center
    have hvertical : p ≥ (a + c) / 2 := by
      have h := right_side_steep_vertical_clearance_of_disjoint
        S_A S_B hA hAB hB a c ha0 hc0 hca hunit hcarrier
      dsimp [p] at h
      exact h
    by_cases hoblfail : p * c - r * a < (1 / 2 : ℝ)
    · exact right_side_steep_vertical_midpoint_support_contradiction
        S_B S_C hB hC harea a c ha0 hc0 hca hunit
        (by simpa [p] using hvertical)
        (by simpa [p, r] using hoblfail)
        hsupport
    · have hoblique : p * c - r * a ≥ (1 / 2 : ℝ) := le_of_not_gt hoblfail
      exact right_side_steep_oblique_midpoint_support_contradiction
        S_B S_C hB hC harea a c ha0 hc0 hca hunit
        (by simpa [p, r] using hoblique)
        hsupport

/-- Right-side support contradiction starting from an arbitrary side normal
chosen by the midpoint obstruction.  The strict adjacent area bound forces
that normal to point northwest, after which the concrete right-side
contradiction applies. -/
theorem right_side_support_normal_midpoint_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hAB : Disjoint (interior S_A.carrier) (interior S_B.carrier))
    (hB : RightSideStrip S_B.center)
    (hC : TopSideStrip S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (n : Point)
    (hn : IsSideNormalOf S_B n)
    (hsupport : (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) n) :
    False := by
  have hunit_n := isSideNormalOf_coord_sq_sum S_B n hn
  rcases adjacent_side_strip_support_normal_points_northwest
      S_B.center S_C.center n hB hC harea hunit_n hsupport with
    ⟨hnx_neg, hny_pos⟩
  let a : ℝ := -xCoord n
  let c : ℝ := heightAboveXAxis n
  have ha0 : 0 ≤ a := by
    dsimp [a]
    linarith
  have hc0 : 0 ≤ c := by
    dsimp [c]
    linarith
  have hunit : a ^ 2 + c ^ 2 = 1 := by
    dsimp [a, c]
    nlinarith
  have hn_eq : n = point (-a) c := by
    ext i
    fin_cases i <;> simp [a, c, point, xCoord, heightAboveXAxis]
  have hcarrier :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point c a)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-a) c)| ≤ (1 / 2 : ℝ)} :=
    side_normal_northwest_carrier_rep S_B n a c hn hn_eq hunit
  have hsupport' :
      (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-a) c) := by
    rwa [← hn_eq]
  exact right_side_northwest_midpoint_support_contradiction_of_disjoint
    S_A S_B S_C hA hAB hB hC harea a c ha0 hc0 hunit hcarrier hsupport'

/-- The adjacent side-strip trap from the exposition, promoted from its
algebraic core to the concrete square statement. -/
theorem adjacent_side_strip_trap
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hAB : Disjoint (interior S_A.carrier) (interior S_B.carrier))
    (hAC : Disjoint (interior S_A.carrier) (interior S_C.carrier))
    (hBC : Disjoint (interior S_B.carrier) (interior S_C.carrier))
    (hB : RightSideStrip S_B.center)
    (hC : TopSideStrip S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ)) :
    False := by
  rcases midpoint_support_obstruction S_B S_C hBC with hBsupport | hCsupport
  · rcases hBsupport with ⟨n, hn, _hface, hsupport⟩
    exact right_side_support_normal_midpoint_contradiction
      S_A S_B S_C hA hAB hB hC harea n hn hsupport
  · rcases hCsupport with ⟨n, hn, _hface, hsupport⟩
    let φ : Point ≃ᵃⁱ[ℝ] Point := reflectDiagLinear.toAffineIsometryEquiv
    let S_A' : UnitSquare := affineImageUnitSquare φ S_A
    let S_B' : UnitSquare := affineImageUnitSquare φ S_C
    let S_C' : UnitSquare := affineImageUnitSquare φ S_B
    have hA' : AxisAlignedANormalizedConfiguration S_A' := by
      constructor
      · dsimp [S_A', affineImageUnitSquare, φ]
        rw [hA.1]
        exact reflectDiag_origin
      · dsimp [S_A', affineImageUnitSquare, φ]
        rw [hA.2]
        exact reflectDiag_axisAlignedUnitSquareAtOrigin
    have hAB' : Disjoint (interior S_A'.carrier) (interior S_B'.carrier) := by
      have hdisj' : PairwiseInteriorDisjoint S_A' S_B' S_C' :=
        affine_image_pairwiseInteriorDisjoint φ S_A S_C S_B ⟨hAC, hAB, hBC.symm⟩
      exact hdisj'.1
    have hB' : RightSideStrip S_B'.center := by
      dsimp [S_B', affineImageUnitSquare, φ]
      exact topSideStrip_reflectDiag_rightSideStrip S_C.center hC
    have hC' : TopSideStrip S_C'.center := by
      dsimp [S_C', affineImageUnitSquare, φ]
      rcases hB with ⟨hx1, hy0, hyhalf⟩
      exact ⟨by simpa [xCoord_reflectDiag] using hy0,
        by simpa [xCoord_reflectDiag] using hyhalf,
        by simpa [heightAboveXAxis_reflectDiag] using hx1⟩
    have harea' : triangleArea origin S_B'.center S_C'.center < (1 / 2 : ℝ) := by
      dsimp [S_B', S_C', affineImageUnitSquare, φ]
      change triangleArea origin (reflectDiag S_C.center) (reflectDiag S_B.center) < (1 / 2 : ℝ)
      rw [triangleArea_swap origin (reflectDiag S_B.center) (reflectDiag S_C.center)]
      simpa [triangleArea_origin_reflectDiag] using harea
    let n' : Point := φ.linearIsometryEquiv n
    have hn' : IsSideNormalOf S_B' n' := by
      dsimp [S_B', n']
      exact affine_image_isSideNormalOf φ S_C n hn
    have hsupport' :
        (1 : ℝ) ≤ inner ℝ (S_C'.center - S_B'.center) n' := by
      dsimp [S_B', S_C', affineImageUnitSquare, n']
      have hsub :
          φ S_B.center - φ S_C.center =
            φ.linearIsometryEquiv (S_B.center - S_C.center) := by
        simpa using (φ.map_vsub S_B.center S_C.center).symm
      rw [hsub]
      simpa using φ.linearIsometryEquiv.inner_map_map (S_B.center - S_C.center) n ▸ hsupport
    exact right_side_support_normal_midpoint_contradiction
      S_A' S_B' S_C' hA' hAB' hB' hC' harea' n' hn' hsupport'
end CenterAreaLemma
