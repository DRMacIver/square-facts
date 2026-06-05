import CenterAreaLemma.Traps.LocalWrongHalf
import CenterAreaLemma.Traps.LocalFrame
import CenterAreaLemma.Traps.LocalOblique

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

/-- A corner-square axis cannot be a closed separating axis if the
corresponding oriented side support witness for `S_C` is excluded.

This is the reusable sign-selection part of the ordered vertical-contact
axis extraction: once the projected half-width of `S_B` in direction `v` is
at least `1`, closed separation along either sign of `v` gives the forbidden
support witness for `S_C`. -/
theorem corner_axis_nonseparating_of_no_corner_support
    (S_B S_C : UnitSquare)
    (hno_Csupport :
      ¬ ∃ n : Point,
        IsSideNormalOf S_C n ∧ 0 ≤ inner ℝ (S_B.center - S_C.center) n ∧
          (1 : ℝ) ≤ inner ℝ (S_B.center - S_C.center) n)
    (v u w : Point)
    (hv_side : IsSideNormalOf S_C v)
    (hnegv_side : IsSideNormalOf S_C (-v))
    (hwidth_ge_one :
      (1 : ℝ) ≤ (|inner ℝ v u| + |inner ℝ v w|) / 2 + (1 / 2 : ℝ)) :
    |inner ℝ (S_C.center - S_B.center) v| <
      (|inner ℝ v u| + |inner ℝ v w|) / 2 + (1 / 2 : ℝ) := by
  let width : ℝ := (|inner ℝ v u| + |inner ℝ v w|) / 2 + (1 / 2 : ℝ)
  let d : ℝ := inner ℝ (S_C.center - S_B.center) v
  have hsub : S_B.center - S_C.center = -(S_C.center - S_B.center) := by
    ext i
    simp
  have hinner_v :
      inner ℝ (S_B.center - S_C.center) v = -d := by
    calc
      inner ℝ (S_B.center - S_C.center) v =
          inner ℝ (-(S_C.center - S_B.center)) v := by rw [hsub]
      _ = -inner ℝ (S_C.center - S_B.center) v := by rw [inner_neg_left]
      _ = -d := by rfl
  have hinner_neg_v :
      inner ℝ (S_B.center - S_C.center) (-v) = d := by
    rw [inner_neg_right, hinner_v]
    ring
  by_contra hnot
  have hsep : width ≤ |d| := by
    dsimp [width, d] at hnot ⊢
    exact le_of_not_gt hnot
  have hd_abs_ge_one : (1 : ℝ) ≤ |d| := le_trans hwidth_ge_one hsep
  by_cases hd_nonneg : 0 ≤ d
  · have hd_ge_one : (1 : ℝ) ≤ d := by
      rwa [abs_of_nonneg hd_nonneg] at hd_abs_ge_one
    exact hno_Csupport
      ⟨-v, hnegv_side, by simpa [hinner_neg_v] using hd_nonneg,
        by simpa [hinner_neg_v] using hd_ge_one⟩
  · have hd_neg : d < 0 := lt_of_not_ge hd_nonneg
    have hnegd_ge_one : (1 : ℝ) ≤ -d := by
      rwa [abs_of_neg hd_neg] at hd_abs_ge_one
    have hnegd_nonneg : 0 ≤ -d := by linarith
    exact hno_Csupport
      ⟨v, hv_side, by simpa [hinner_v] using hnegd_nonneg,
        by simpa [hinner_v] using hnegd_ge_one⟩

/-- First corner-square axis non-separation obligation in the ordered
vertical-contact branch.

This is the separating-axis subclaim for the oriented axis `(r,s)`: if this
axis reached the closed separating width, then after choosing the sign facing
`S_B` it would produce the excluded corner-square support witness. -/
theorem actual_rightLower_neCorner_side_ordered_vertical_contact_corner_axis₁
    (S_B S_C : UnitSquare)
    (hno_Csupport :
      ¬ ∃ n : Point,
        IsSideNormalOf S_C n ∧ 0 ≤ inner ℝ (S_B.center - S_C.center) n ∧
          (1 : ℝ) ≤ inner ℝ (S_B.center - S_C.center) n)
    (a c r s : ℝ)
    (_ha0 : 0 ≤ a)
    (_hc0 : 0 ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (_hr0 : 0 ≤ r)
    (_hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (_hcarrierB :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point c a)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-a) c)| ≤ (1 / 2 : ℝ)})
    (hcarrierC :
      S_C.carrier =
        {P : Point |
          |inner ℝ (P - S_C.center) (point r s)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_C.center) (point (-s) r)| ≤ (1 / 2 : ℝ)}) :
    |inner ℝ (S_C.center - S_B.center) (point r s)| <
      (|inner ℝ (point r s) (point c a)| +
        |inner ℝ (point r s) (point (-a) c)|) / 2 + (1 / 2 : ℝ) := by
  let v : Point := point r s
  let z : Point := point (-s) r
  let u : Point := point c a
  let w : Point := point (-a) c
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
  have hv_side : IsSideNormalOf S_C v :=
    ⟨v, z, hv_norm, hz_norm, hvz, by simpa [v, z] using hcarrierC, Or.inl rfl⟩
  have hnegv_side : IsSideNormalOf S_C (-v) :=
    ⟨v, z, hv_norm, hz_norm, hvz, by simpa [v, z] using hcarrierC,
      Or.inr (Or.inl rfl)⟩
  have hwidth_ge_one :
      (1 : ℝ) ≤ (|inner ℝ v u| + |inner ℝ v w|) / 2 + (1 / 2 : ℝ) := by
    let A : ℝ := inner ℝ v u
    let B : ℝ := inner ℝ v w
    have hsquares : A ^ 2 + B ^ 2 = 1 := by
      dsimp [A, B, v, u, w]
      simp [real_inner_eq_re_inner, PiLp.inner_apply, point, Fin.sum_univ_two]
      nlinarith [hunit, hunit_rs]
    have habs_sq : (|A| + |B|) ^ 2 ≥ 1 := by
      nlinarith [hsquares, abs_nonneg A, abs_nonneg B,
        sq_abs A, sq_abs B, mul_nonneg (abs_nonneg A) (abs_nonneg B)]
    have habs_nonneg : 0 ≤ |A| + |B| := by positivity
    have habs_sq' : (1 : ℝ) ^ 2 ≤ (|A| + |B|) ^ 2 := by
      nlinarith [habs_sq]
    have habs_ge_one : (1 : ℝ) ≤ |A| + |B| :=
      (sq_le_sq₀ (by norm_num) habs_nonneg).1 habs_sq'
    linarith
  exact corner_axis_nonseparating_of_no_corner_support S_B S_C hno_Csupport
    v u w hv_side hnegv_side hwidth_ge_one

/-- Second corner-square axis non-separation obligation in the ordered
vertical-contact branch.

This is the same support-exclusion argument as the first axis, for the
perpendicular oriented axis `(-s,r)`. -/
theorem actual_rightLower_neCorner_side_ordered_vertical_contact_corner_axis₂
    (S_B S_C : UnitSquare)
    (hno_Csupport :
      ¬ ∃ n : Point,
        IsSideNormalOf S_C n ∧ 0 ≤ inner ℝ (S_B.center - S_C.center) n ∧
          (1 : ℝ) ≤ inner ℝ (S_B.center - S_C.center) n)
    (a c r s : ℝ)
    (_ha0 : 0 ≤ a)
    (_hc0 : 0 ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (_hr0 : 0 ≤ r)
    (_hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (_hcarrierB :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point c a)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-a) c)| ≤ (1 / 2 : ℝ)})
    (hcarrierC :
      S_C.carrier =
        {P : Point |
          |inner ℝ (P - S_C.center) (point r s)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_C.center) (point (-s) r)| ≤ (1 / 2 : ℝ)}) :
    |inner ℝ (S_C.center - S_B.center) (point (-s) r)| <
      (|inner ℝ (point (-s) r) (point c a)| +
        |inner ℝ (point (-s) r) (point (-a) c)|) / 2 + (1 / 2 : ℝ) := by
  let e : Point := point r s
  let v : Point := point (-s) r
  let u : Point := point c a
  let w : Point := point (-a) c
  have he_norm : ‖e‖ = (1 : ℝ) := by
    have hs : ‖e‖ ^ 2 = (1 : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [e, point, Fin.sum_univ_two]
      nlinarith
    have hs' : ‖e‖ ^ 2 = (1 : ℝ) ^ 2 := by simpa using hs
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hs'
  have hv_norm : ‖v‖ = (1 : ℝ) := by
    have hs : ‖v‖ ^ 2 = (1 : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [v, point, Fin.sum_univ_two]
      nlinarith
    have hs' : ‖v‖ ^ 2 = (1 : ℝ) ^ 2 := by simpa using hs
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hs'
  have hev : inner ℝ e v = 0 := by
    simp [e, v, real_inner_eq_re_inner, PiLp.inner_apply, point, Fin.sum_univ_two]
    ring
  have hv_side : IsSideNormalOf S_C v :=
    ⟨e, v, he_norm, hv_norm, hev, by simpa [e, v] using hcarrierC,
      Or.inr (Or.inr (Or.inl rfl))⟩
  have hnegv_side : IsSideNormalOf S_C (-v) :=
    ⟨e, v, he_norm, hv_norm, hev, by simpa [e, v] using hcarrierC,
      Or.inr (Or.inr (Or.inr rfl))⟩
  have hwidth_ge_one :
      (1 : ℝ) ≤ (|inner ℝ v u| + |inner ℝ v w|) / 2 + (1 / 2 : ℝ) := by
    let A : ℝ := inner ℝ v u
    let B : ℝ := inner ℝ v w
    have hsquares : A ^ 2 + B ^ 2 = 1 := by
      dsimp [A, B, v, u, w]
      simp [real_inner_eq_re_inner, PiLp.inner_apply, point, Fin.sum_univ_two]
      nlinarith [hunit, hunit_rs]
    have habs_sq : (|A| + |B|) ^ 2 ≥ 1 := by
      nlinarith [hsquares, abs_nonneg A, abs_nonneg B,
        sq_abs A, sq_abs B, mul_nonneg (abs_nonneg A) (abs_nonneg B)]
    have habs_nonneg : 0 ≤ |A| + |B| := by positivity
    have habs_sq' : (1 : ℝ) ^ 2 ≤ (|A| + |B|) ^ 2 := by
      nlinarith [habs_sq]
    have habs_ge_one : (1 : ℝ) ≤ |A| + |B| :=
      (sq_le_sq₀ (by norm_num) habs_nonneg).1 habs_sq'
    linarith
  exact corner_axis_nonseparating_of_no_corner_support S_B S_C hno_Csupport
    v u w hv_side hnegv_side hwidth_ge_one

/-- Corner-square axis extraction needed by the ordered side vertical-contact
branch.

The remaining geometric work has been split into the oriented corner-frame
obligation and the two support-exclusion/non-separation obligations above. -/
theorem actual_rightLower_neCorner_side_ordered_vertical_contact_corner_axis_data
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (hno_Csupport :
      ¬ ∃ n : Point,
        IsSideNormalOf S_C n ∧ 0 ≤ inner ℝ (S_B.center - S_C.center) n ∧
          (1 : ℝ) ≤ inner ℝ (S_B.center - S_C.center) n)
    (a c h : ℝ)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hh : h = (1 + a + c) / 2)
    (hcarrier :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point c a)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-a) c)| ≤ (1 / 2 : ℝ)})
    :
    ∃ r s : ℝ,
      0 ≤ r ∧ 0 ≤ s ∧ r ^ 2 + s ^ 2 = 1 ∧
        S_C.carrier =
          {P : Point |
            |inner ℝ (P - S_C.center) (point r s)| ≤ (1 / 2 : ℝ) ∧
              |inner ℝ (P - S_C.center) (point (-s) r)| ≤ (1 / 2 : ℝ)} ∧
        |inner ℝ (S_C.center - S_B.center) (point r s)| <
          (|inner ℝ (point r s) (point c a)| +
            |inner ℝ (point r s) (point (-a) c)|) / 2 + (1 / 2 : ℝ) ∧
        |inner ℝ (S_C.center - S_B.center) (point (-s) r)| <
          (|inner ℝ (point (-s) r) (point c a)| +
            |inner ℝ (point (-s) r) (point (-a) c)|) / 2 + (1 / 2 : ℝ) ∧
        ((1 / 2 : ℝ) + (r + s) / 2 ≤ xCoord S_C.center ∨
          (1 / 2 : ℝ) + (r + s) / 2 ≤ heightAboveXAxis S_C.center ∨
          (1 / 2 : ℝ) ≤
            r * (xCoord S_C.center - (1 / 2 : ℝ)) +
              s * (heightAboveXAxis S_C.center - (1 / 2 : ℝ))) := by
  rcases actual_rightLower_neCorner_side_ordered_vertical_contact_corner_frame_data
      S_A S_B S_C hA hdisj hC with
    ⟨r, s, hr0, hs0, hunit_rs, hcarrierC, hclear⟩
  have haxis₁ :=
    actual_rightLower_neCorner_side_ordered_vertical_contact_corner_axis₁
      S_B S_C hno_Csupport a c r s ha0 (le_trans ha0 hac) hunit hr0 hs0
      hunit_rs hcarrier hcarrierC
  have haxis₂ :=
    actual_rightLower_neCorner_side_ordered_vertical_contact_corner_axis₂
      S_B S_C hno_Csupport a c r s ha0 (le_trans ha0 hac) hunit hr0 hs0
      hunit_rs hcarrier hcarrierC
  exact ⟨r, s, hr0, hs0, hunit_rs, hcarrierC, haxis₁, haxis₂, hclear⟩

/-- Full-separation part of the ordered vertical-contact geometric extraction.

Once the corner-square axes have been oriented and shown not to separate, the
existing wrong-half SAT bridge gives the required full-separation inequality
against the ordered side normal of `S_B`. -/
theorem actual_rightLower_neCorner_side_ordered_vertical_contact_full_separation
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (a c h r s : ℝ)
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hh : h = (1 + a + c) / 2)
    (hcarrier :
      S_B.carrier =
        {P : Point |
          |inner ℝ (P - S_B.center) (point c a)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_B.center) (point (-a) c)| ≤ (1 / 2 : ℝ)})
    (hsupport :
      (1 : ℝ) ≤ inner ℝ (S_C.center - S_B.center) (point (-a) c))
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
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
          |inner ℝ (point (-s) r) (point (-a) c)|) / 2 + (1 / 2 : ℝ)) :
    (1 / 2 : ℝ) + (|c * s - a * r| + (a * s + c * r)) / 2 ≤
      a * (xCoord S_B.center - xCoord S_C.center) +
        c * (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) := by
  have hdist : 1 ≤ dist S_B.center S_C.center :=
    disjoint_unit_squares_center_distance_ge_one S_B S_C hdisj.2.2
  have hq_raw :=
    rightLower_neCorner_ordered_side_q_abs_lt_one
      S_B.center S_C.center hdist hnonobtuse hpos harea hB hC
      a c ha0 hac hunit
  have hq_abs :
      |inner ℝ (S_C.center - S_B.center) (point c a)| < 1 := by
    have hcoord :
        inner ℝ (S_C.center - S_B.center) (point c a) =
          -(c * (xCoord S_B.center - xCoord S_C.center) -
              a * (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center)) := by
      rw [inner_sub_left_eq_coords]
      simp [point, xCoord, heightAboveXAxis]
      ring
    rw [hcoord, abs_neg]
    exact hq_raw
  have hfull_abs :=
    wrongHalf_full_separation_from_no_other_axes
      S_B S_C hdisj.2.2 a c r s ha0 (le_trans ha0 hac) hunit hr0 hs0 hunit_rs
      hcarrier hcarrierC hC_axis₁ hC_axis₂ hq_abs
  have hw_nonneg :
      0 ≤ inner ℝ (S_C.center - S_B.center) (point (-a) c) := by
    linarith
  have hw_coord :
      inner ℝ (S_C.center - S_B.center) (point (-a) c) =
        a * (xCoord S_B.center - xCoord S_C.center) +
          c * (heightAboveXAxis S_C.center - heightAboveXAxis S_B.center) := by
    rw [inner_sub_left_eq_coords]
    simp [point, xCoord, heightAboveXAxis]
    ring
  rwa [abs_of_nonneg hw_nonneg, hw_coord] at hfull_abs

/-- Remaining right-clearance branch for the ordered side-support wrong-half
case.

If the corner square clears the fixed square by its right side, then
`γ ≥ (1+r+s)/2 ≥ 1`.  Together with the endpoint inequality
`1 ≤ X/2 + Y`, this already forces the corner determinant to be at least
one. -/
theorem actual_rightLower_neCorner_side_ordered_right_clearance_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (r s : ℝ)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (hright :
      (1 / 2 : ℝ) + (r + s) / 2 ≤ xCoord S_C.center) :
    False := by
  let β : ℝ := xCoord S_B.center
  let η : ℝ := heightAboveXAxis S_B.center
  let γ : ℝ := xCoord S_C.center
  let ζ : ℝ := heightAboveXAxis S_C.center
  let X : ℝ := β - γ
  let Y : ℝ := ζ - η
  have hdist : 1 ≤ dist S_B.center S_C.center :=
    disjoint_unit_squares_center_distance_ge_one S_B S_C hdisj.2.2
  have hfacts :=
    rightLower_neCorner_center_facts S_B.center S_C.center hdist hnonobtuse
      hpos harea hB hC
  rcases hfacts with
    ⟨_hβ, _hη_low, _hη0, _hγ_half, hζ_half, _hcorner,
      hX_nonneg, hY_nonneg, _hunit_dist, _hDlt_beta, _hDlt_corner,
      _hnarrow, _hY_gt, _hX_lt, hendpoint⟩
  have hrs_ge_one : (1 : ℝ) ≤ r + s :=
    nonnegative_unit_sum_ge_one r s hr0 hs0 hunit_rs
  have hγ_ge_one : (1 : ℝ) ≤ γ := by
    dsimp [γ]
    nlinarith
  have hcorner_area :
      (1 : ℝ) ≤ ζ * X + γ * Y := by
    have hζX : (1 / 2 : ℝ) * X ≤ ζ * X :=
      mul_le_mul_of_nonneg_right (by simpa [ζ] using hζ_half) hX_nonneg
    have hγY : Y ≤ γ * Y := by
      calc
        Y = (1 : ℝ) * Y := by ring
        _ ≤ γ * Y := mul_le_mul_of_nonneg_right hγ_ge_one hY_nonneg
    nlinarith
  exact rightLower_neCorner_corner_area_ge_contradiction
    S_B.center S_C.center hdist hnonobtuse hpos harea hB hC
    (by simpa [X, Y, β, η, γ, ζ] using hcorner_area)

/-- Remaining top-clearance branch for the ordered side-support wrong-half
case.

The frame extraction now correctly exposes that the corner square may clear
the fixed square by its top side rather than by the northeast oblique side
used in the scalar vertical/oblique algebra.  This obligation is the missing
geometric branch: under the same wrong-half setup, side-square midpoint
top clearance of `S_C` already contradicts the strict counterexample. -/
theorem actual_rightLower_neCorner_side_ordered_top_clearance_contradiction
    (S_A S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A S_B S_C)
    (hnonobtuse : NonObtuseTriangle origin S_B.center S_C.center)
    (hpos : 0 < signedDoubleArea origin S_B.center S_C.center)
    (harea : triangleArea origin S_B.center S_C.center < (1 / 2 : ℝ))
    (hB : RightSideLowerHalf S_B.center)
    (hC : NECornerRegion S_C.center)
    (r s : ℝ)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit_rs : r ^ 2 + s ^ 2 = 1)
    (htop :
      (1 / 2 : ℝ) + (r + s) / 2 ≤ heightAboveXAxis S_C.center) :
    False := by
  let β : ℝ := xCoord S_B.center
  let η : ℝ := heightAboveXAxis S_B.center
  let γ : ℝ := xCoord S_C.center
  let ζ : ℝ := heightAboveXAxis S_C.center
  let X : ℝ := β - γ
  let Y : ℝ := ζ - η
  have hdist : 1 ≤ dist S_B.center S_C.center :=
    disjoint_unit_squares_center_distance_ge_one S_B S_C hdisj.2.2
  have hfacts :=
    rightLower_neCorner_center_facts S_B.center S_C.center hdist hnonobtuse
      hpos harea hB hC
  rcases hfacts with
    ⟨hβ, _hη_low, hη0, _hγ_half, _hζ_half, _hcorner,
      hX_nonneg, _hY_nonneg, _hunit_dist, _hDlt_beta, _hDlt_corner,
      _hnarrow, _hY_gt, hX_lt, _hendpoint⟩
  have hrs_ge_one : (1 : ℝ) ≤ r + s :=
    nonnegative_unit_sum_ge_one r s hr0 hs0 hunit_rs
  have hζ_ge_one : (1 : ℝ) ≤ ζ := by
    dsimp [ζ]
    linarith
  have hY_ge_one : (1 : ℝ) ≤ Y := by
    dsimp [Y, ζ, η]
    linarith
  have hγ_lower : 1 - X ≤ γ := by
    dsimp [X, β, γ] at hβ ⊢
    linarith
  have hX_le_one : X ≤ 1 := by
    linarith
  have hcorner_area :
      (1 : ℝ) ≤ ζ * X + γ * Y := by
    have hζX : X ≤ ζ * X := by
      calc
        X = (1 : ℝ) * X := by ring
        _ ≤ ζ * X := mul_le_mul_of_nonneg_right hζ_ge_one hX_nonneg
    have hγY : (1 - X) * Y ≤ γ * Y :=
      mul_le_mul_of_nonneg_right hγ_lower (by linarith)
    have hcore : (1 : ℝ) ≤ X + (1 - X) * Y := by
      have hprod : 0 ≤ (1 - X) * (Y - 1) := by
        exact mul_nonneg (by linarith) (by linarith)
      nlinarith
    nlinarith
  exact rightLower_neCorner_corner_area_ge_contradiction
    S_B.center S_C.center hdist hnonobtuse hpos harea hB hC
    (by simpa [X, Y, β, η, γ, ζ] using hcorner_area)

end CenterAreaLemma
