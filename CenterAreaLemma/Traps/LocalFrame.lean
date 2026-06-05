import CenterAreaLemma.Geometry

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

/-- The fixed northeast corner of the normalized square cannot lie in the
interior of a moving square disjoint from the fixed square.

This converts a boundary contact point of the fixed square into an exclusion
using openness of the moving interior and closure of the fixed interior. -/
theorem fixed_ne_corner_not_mem_moving_interior_of_disjoint
    (S_A S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hAC : Disjoint (interior S_A.carrier) (interior S_C.carrier)) :
    point (1 / 2 : ℝ) (1 / 2 : ℝ) ∉ interior S_C.carrier := by
  intro hK_C
  let K : Point := point (1 / 2 : ℝ) (1 / 2 : ℝ)
  have hK_closure : K ∈ closure (interior S_A.carrier) := by
    simpa [K, hA.2] using ne_corner_mem_closure_axisAlignedInterior
  rcases (mem_closure_iff.mp hK_closure)
      (interior S_C.carrier) isOpen_interior hK_C with
    ⟨Q, hQ_C, hQ_A⟩
  rw [Set.disjoint_left] at hAC
  exact hAC hQ_A hQ_C

/-- Every orthonormal square frame has one of its four side normals in the
northeast quadrant. -/
theorem orthonormal_pair_has_first_quadrant_side
    (e f : Point)
    (he_norm : ‖e‖ = (1 : ℝ))
    (hf_norm : ‖f‖ = (1 : ℝ))
    (hef : inner ℝ e f = 0) :
    ∃ n : Point,
      (n = e ∨ n = -e ∨ n = f ∨ n = -f) ∧
        0 ≤ xCoord n ∧ 0 ≤ heightAboveXAxis n ∧ ‖n‖ = (1 : ℝ) := by
  let ex : ℝ := xCoord e
  let ey : ℝ := heightAboveXAxis e
  have he_unit : ex ^ 2 + ey ^ 2 = 1 := by
    have hsq : ‖e‖ ^ 2 = (1 : ℝ) := by
      rw [he_norm]
      norm_num
    rw [EuclideanSpace.real_norm_sq_eq] at hsq
    simpa [ex, ey, xCoord, heightAboveXAxis, Fin.sum_univ_two] using hsq
  by_cases hex0 : 0 ≤ ex
  · by_cases hey0 : 0 ≤ ey
    · refine ⟨e, Or.inl rfl, by simpa [ex], by simpa [ey], he_norm⟩
    · have hey_nonpos : ey ≤ 0 := le_of_not_ge hey0
      have hf_orth : inner ℝ f (point ex ey) = 0 := by
        have hfe : inner ℝ f e = 0 := by
          simpa [real_inner_comm] using hef
        simpa [ex, ey, point, xCoord, heightAboveXAxis] using hfe
      have hf_cases :
          f = point ey (-ex) ∨ f = -point ey (-ex) := by
        have hunit : (-ex) ^ 2 + ey ^ 2 = 1 := by
          nlinarith
        exact unit_orthogonal_to_northwest_eq_or_eq_neg
          f (-ex) ey hf_norm (by simpa using hf_orth) hunit
      rcases hf_cases with hf_eq | hf_eq
      · refine ⟨-f, Or.inr (Or.inr (Or.inr rfl)), ?_, ?_, by simpa using hf_norm⟩
        · rw [hf_eq]
          simp [xCoord, point]
          linarith
        · rw [hf_eq]
          simp [heightAboveXAxis, point]
          linarith
      · refine ⟨f, Or.inr (Or.inr (Or.inl rfl)), ?_, ?_, hf_norm⟩
        · rw [hf_eq]
          simp [xCoord, point]
          linarith
        · rw [hf_eq]
          simp [heightAboveXAxis, point]
          linarith
  · have hex_nonpos : ex ≤ 0 := le_of_not_ge hex0
    by_cases hey0 : 0 ≤ ey
    · have hf_orth : inner ℝ f (point ex ey) = 0 := by
        have hfe : inner ℝ f e = 0 := by
          simpa [real_inner_comm] using hef
        simpa [ex, ey, point, xCoord, heightAboveXAxis] using hfe
      have hf_cases :
          f = point ey (-ex) ∨ f = -point ey (-ex) := by
        have hunit : (-ex) ^ 2 + ey ^ 2 = 1 := by
          nlinarith
        exact unit_orthogonal_to_northwest_eq_or_eq_neg
          f (-ex) ey hf_norm (by simpa using hf_orth) hunit
      rcases hf_cases with hf_eq | hf_eq
      · refine ⟨f, Or.inr (Or.inr (Or.inl rfl)), ?_, ?_, hf_norm⟩
        · rw [hf_eq]
          simp [xCoord, point]
          linarith
        · rw [hf_eq]
          simp [heightAboveXAxis, point]
          linarith
      · refine ⟨-f, Or.inr (Or.inr (Or.inr rfl)), ?_, ?_, by simpa using hf_norm⟩
        · rw [hf_eq]
          simp [xCoord, point]
          linarith
        · rw [hf_eq]
          simp [heightAboveXAxis, point]
          linarith
    · have hey_nonpos : ey ≤ 0 := le_of_not_ge hey0
      refine ⟨-e, Or.inr (Or.inl rfl), ?_, ?_, by simpa using he_norm⟩
      · have hx_neg : xCoord (-e) = -xCoord e := by
          simp [xCoord]
        rw [hx_neg]
        exact neg_nonneg.mpr (by simpa [ex] using hex_nonpos)
      · have hy_neg : heightAboveXAxis (-e) = -heightAboveXAxis e := by
          simp [heightAboveXAxis]
        rw [hy_neg]
        exact neg_nonneg.mpr (by simpa [ey] using hey_nonpos)

/-- Every concrete unit square has a side normal in the northeast quadrant. -/
theorem unit_square_has_first_quadrant_side_normal
    (S : UnitSquare) :
    ∃ n : Point,
      IsSideNormalOf S n ∧
        0 ≤ xCoord n ∧ 0 ≤ heightAboveXAxis n ∧ ‖n‖ = (1 : ℝ) := by
  rcases S.isUnitSquare with ⟨e, f, he_norm, hf_norm, hef, hcarrier⟩
  rcases orthonormal_pair_has_first_quadrant_side e f he_norm hf_norm hef with
    ⟨n, hwhich, hnx0, hny0, hn_norm⟩
  refine ⟨n, ?_, hnx0, hny0, hn_norm⟩
  exact ⟨e, f, he_norm, hf_norm, hef, hcarrier, hwhich⟩

/-- A first-quadrant side normal can be promoted to the ordered corner frame
`(r,s),(-s,r)`. -/
theorem first_quadrant_side_normal_has_ordered_corner_frame
    (S_C : UnitSquare)
    (n : Point)
    (hn : IsSideNormalOf S_C n)
    (hnx0 : 0 ≤ xCoord n)
    (hny0 : 0 ≤ heightAboveXAxis n)
    (hn_norm : ‖n‖ = (1 : ℝ)) :
    ∃ r s : ℝ,
      0 ≤ r ∧ 0 ≤ s ∧ r ^ 2 + s ^ 2 = 1 ∧
        n = point r s ∧
          S_C.carrier =
            {P : Point |
              |inner ℝ (P - S_C.center) (point r s)| ≤ (1 / 2 : ℝ) ∧
                |inner ℝ (P - S_C.center) (point (-s) r)| ≤ (1 / 2 : ℝ)} := by
  let r : ℝ := xCoord n
  let s : ℝ := heightAboveXAxis n
  have hn_eq : n = point r s := by
    ext i
    fin_cases i
    · simp [r, xCoord, point]
    · simp [s, heightAboveXAxis, point]
  have hunit : r ^ 2 + s ^ 2 = 1 := by
    have hsq : ‖n‖ ^ 2 = (1 : ℝ) := by
      rw [hn_norm]
      norm_num
    rw [EuclideanSpace.real_norm_sq_eq] at hsq
    simpa [r, s, xCoord, heightAboveXAxis, Fin.sum_univ_two] using hsq
  rcases side_normal_carrier_with_normal S_C n hn with
    ⟨m, hm_norm, hm_orth, hcarrier⟩
  have hm_orth' : inner ℝ m (point r s) = 0 := by
    simpa [hn_eq] using hm_orth
  have hunit' : (-r) ^ 2 + s ^ 2 = 1 := by
    nlinarith
  have hm_cases :
      m = point s (-r) ∨ m = -point s (-r) := by
    exact unit_orthogonal_to_northwest_eq_or_eq_neg
      m (-r) s hm_norm (by simpa using hm_orth') hunit'
  have hperp : point s (-r) = -point (-s) r := by
    ext i
    fin_cases i <;> simp [point]
  refine ⟨r, s, by simpa [r] using hnx0, by simpa [s] using hny0, hunit, hn_eq, ?_⟩
  rw [hcarrier]
  ext P
  rcases hm_cases with hm | hm
  · constructor
    · intro h
      exact ⟨by simpa [hn_eq] using h.2, by simpa [hm, hperp] using h.1⟩
    · intro h
      exact ⟨by simpa [hm, hperp] using h.2, by simpa [hn_eq] using h.1⟩
  · constructor
    · intro h
      exact ⟨by simpa [hn_eq] using h.2, by simpa [hm, hperp] using h.1⟩
    · intro h
      exact ⟨by simpa [hm, hperp] using h.2, by simpa [hn_eq] using h.1⟩

/-- Scalar conversion for the perpendicular side of an ordered northeast
corner frame: if the `(-s,r)` axis separates the fixed square, then the center
already has right or top clearance for the `(r,s)` frame. -/
theorem ordered_ne_corner_perp_axis_clearance
    (γ ζ r s : ℝ)
    (hγ : (1 / 2 : ℝ) ≤ γ)
    (hζ : (1 / 2 : ℝ) ≤ ζ)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hsep :
      (1 / 2 : ℝ) + (r + s) / 2 ≤ |-s * γ + r * ζ|) :
    (1 / 2 : ℝ) + (r + s) / 2 ≤ γ ∨
      (1 / 2 : ℝ) + (r + s) / 2 ≤ ζ := by
  let H : ℝ := (1 / 2 : ℝ) + (r + s) / 2
  have hbounds := nonneg_unit_coord_le_one r s hr0 hs0 hunit
  have hr1 : r ≤ 1 := hbounds.1
  have hs1 : s ≤ 1 := hbounds.2
  have hH_nonneg : 0 ≤ H := by
    dsimp [H]
    linarith
  by_cases hval_nonneg : 0 ≤ -s * γ + r * ζ
  · right
    have hval : H ≤ -s * γ + r * ζ := by
      have hsep' := hsep
      rw [abs_of_nonneg hval_nonneg] at hsep'
      simpa [H] using hsep'
    by_cases hr_pos : 0 < r
    · have hleft : r * H ≤ H + s * γ := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hr1) hH_nonneg,
          mul_nonneg hs0 (sub_nonneg.mpr hγ)]
      have hright : H + s * γ ≤ r * ζ := by
        linarith
      have hrH_le : r * H ≤ r * ζ := le_trans hleft hright
      exact le_of_mul_le_mul_left hrH_le hr_pos
    · have hr_eq : r = 0 := by linarith
      have hval_nonpos : -s * γ + r * ζ ≤ 0 := by
        rw [hr_eq]
        nlinarith [mul_nonneg hs0 (le_trans (by norm_num) hγ)]
      have hH_le_zero : H ≤ 0 := le_trans hval hval_nonpos
      nlinarith
  · left
    have hval_nonpos : -s * γ + r * ζ ≤ 0 := le_of_not_ge hval_nonneg
    have hval : H ≤ s * γ - r * ζ := by
      have habs : |-s * γ + r * ζ| = s * γ - r * ζ := by
        rw [abs_of_nonpos hval_nonpos]
        ring
      have hsep' := hsep
      rw [habs] at hsep'
      simpa [H] using hsep'
    by_cases hs_pos : 0 < s
    · have hleft : s * H ≤ H + r * ζ := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hs1) hH_nonneg,
          mul_nonneg hr0 (sub_nonneg.mpr hζ)]
      have hright : H + r * ζ ≤ s * γ := by
        linarith
      have hsH_le : s * H ≤ s * γ := le_trans hleft hright
      exact le_of_mul_le_mul_left hsH_le hs_pos
    · have hs_eq : s = 0 := by linarith
      have hval_nonpos' : s * γ - r * ζ ≤ 0 := by
        rw [hs_eq]
        nlinarith [mul_nonneg hr0 (le_trans (by norm_num) hζ)]
      have hH_le_zero : H ≤ 0 := le_trans hval hval_nonpos'
      nlinarith

/-- Fixed-square disjointness gives right, top, or northeast-oblique
clearance for a northeast corner square whose frame is already ordered as
`(r,s),(-s,r)`.

This is the SAT-specific geometric obligation: the fixed coordinate axes give
right/top clearance, the `(r,s)` side gives oblique clearance, and the
perpendicular `(-s,r)` side is converted to right/top using that the center is
in the northeast corner region. -/
theorem fixed_disjoint_ordered_ne_corner_frame_has_clearance
    (S_A S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hAC : Disjoint (interior S_A.carrier) (interior S_C.carrier))
    (hC : NECornerRegion S_C.center)
    (r s : ℝ)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1)
    (hcarrierC :
      S_C.carrier =
        {P : Point |
          |inner ℝ (P - S_C.center) (point r s)| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_C.center) (point (-s) r)| ≤ (1 / 2 : ℝ)}) :
    (1 / 2 : ℝ) + (r + s) / 2 ≤ xCoord S_C.center ∨
      (1 / 2 : ℝ) + (r + s) / 2 ≤ heightAboveXAxis S_C.center ∨
      (1 / 2 : ℝ) ≤
        r * (xCoord S_C.center - (1 / 2 : ℝ)) +
          s * (heightAboveXAxis S_C.center - (1 / 2 : ℝ)) := by
  let eA : Point := point 1 0
  let fA : Point := point 0 1
  let eC : Point := point r s
  let fC : Point := point (-s) r
  let γ : ℝ := xCoord S_C.center
  let ζ : ℝ := heightAboveXAxis S_C.center
  let H : ℝ := (1 / 2 : ℝ) + (r + s) / 2
  rcases hC with ⟨hγ_half, hζ_half, _hcorner⟩
  have heA_norm : ‖eA‖ = (1 : ℝ) := by
    have hsq : ‖eA‖ ^ 2 = (1 : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [eA, point]
    have hn : 0 ≤ ‖eA‖ := norm_nonneg _
    nlinarith
  have hfA_norm : ‖fA‖ = (1 : ℝ) := by
    have hsq : ‖fA‖ ^ 2 = (1 : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [fA, point]
    have hn : 0 ≤ ‖fA‖ := norm_nonneg _
    nlinarith
  have hefA : inner ℝ eA fA = 0 := by
    simp [eA, fA, point, real_inner_eq_re_inner, PiLp.inner_apply]
  have hcarrierA :
      S_A.carrier =
        {P : Point |
          |inner ℝ (P - S_A.center) eA| ≤ (1 / 2 : ℝ) ∧
            |inner ℝ (P - S_A.center) fA| ≤ (1 / 2 : ℝ)} := by
    rw [hA.2, hA.1]
    ext P
    simp [axisAlignedUnitSquareAtOrigin, origin,
      eA, fA, point, xCoord, heightAboveXAxis, real_inner_eq_re_inner,
      PiLp.inner_apply, Fin.sum_univ_two]
  have heC_norm : ‖eC‖ = (1 : ℝ) := by
    have hsq : ‖eC‖ ^ 2 = (1 : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [eC, point, hunit]
    have hn : 0 ≤ ‖eC‖ := norm_nonneg _
    nlinarith
  have hfC_norm : ‖fC‖ = (1 : ℝ) := by
    have hsq : ‖fC‖ ^ 2 = (1 : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [fC, point]
      nlinarith
    have hn : 0 ≤ ‖fC‖ := norm_nonneg _
    nlinarith
  have hefC : inner ℝ eC fC = 0 := by
    simp [eC, fC, point, real_inner_eq_re_inner, PiLp.inner_apply, Fin.sum_univ_two]
    ring
  have hsep :=
    unit_square_disjoint_separating_axis S_A S_C eA fA eC fC
      heA_norm hfA_norm hefA hcarrierA
      heC_norm hfC_norm hefC hcarrierC hAC
  have hwidth_eC :
      (|inner ℝ eC eA| + |inner ℝ eC fA|) / 2 + (1 / 2 : ℝ) = H := by
    dsimp [H, eA, fA, eC]
    simp [point, real_inner_eq_re_inner, PiLp.inner_apply,
      abs_of_nonneg hr0, abs_of_nonneg hs0]
    ring
  have hwidth_fC :
      (|inner ℝ fC eA| + |inner ℝ fC fA|) / 2 + (1 / 2 : ℝ) = H := by
    dsimp [H, eA, fA, fC]
    simp [point, real_inner_eq_re_inner, PiLp.inner_apply,
      abs_of_nonneg hr0, abs_of_nonneg hs0]
    ring
  have hwidth_eA :
      (1 / 2 : ℝ) + (|inner ℝ eC eA| + |inner ℝ fC eA|) / 2 = H := by
    dsimp [H, eA, eC, fC]
    simp [point, real_inner_eq_re_inner, PiLp.inner_apply,
      abs_of_nonneg hr0, abs_of_nonneg hs0]
  have hwidth_fA :
      (1 / 2 : ℝ) + (|inner ℝ eC fA| + |inner ℝ fC fA|) / 2 = H := by
    dsimp [H, fA, eC, fC]
    simp [point, real_inner_eq_re_inner, PiLp.inner_apply,
      abs_of_nonneg hr0, abs_of_nonneg hs0]
    ring
  have hcoord_eC :
      inner ℝ (S_C.center - S_A.center) eC = r * γ + s * ζ := by
    rw [hA.1]
    dsimp [eC, γ, ζ]
    simp [origin, point, real_inner_eq_re_inner, PiLp.inner_apply,
      xCoord, heightAboveXAxis]
  have hcoord_fC :
      inner ℝ (S_C.center - S_A.center) fC = -s * γ + r * ζ := by
    rw [hA.1]
    dsimp [fC, γ, ζ]
    simp [origin, point, real_inner_eq_re_inner, PiLp.inner_apply,
      xCoord, heightAboveXAxis]
  have hcoord_eA :
      inner ℝ (S_C.center - S_A.center) eA = γ := by
    rw [hA.1]
    dsimp [eA, γ]
    simp [origin, point, real_inner_eq_re_inner, PiLp.inner_apply,
      xCoord]
  have hcoord_fA :
      inner ℝ (S_C.center - S_A.center) fA = ζ := by
    rw [hA.1]
    dsimp [fA, ζ]
    simp [origin, point, real_inner_eq_re_inner, PiLp.inner_apply,
      heightAboveXAxis]
  have hdot_eC_nonneg :
      0 ≤ inner ℝ (S_C.center - S_A.center) eC := by
    rw [hcoord_eC]
    nlinarith [mul_nonneg hr0 (le_trans (by norm_num) hγ_half),
      mul_nonneg hs0 (le_trans (by norm_num) hζ_half)]
  rcases hsep with hsep_eC | hrest
  · right
    right
    have hdot_ge :
        H ≤ inner ℝ (S_C.center - S_A.center) eC := by
      rw [← hwidth_eC] 
      simpa [abs_of_nonneg hdot_eC_nonneg] using hsep_eC
    rw [hcoord_eC] at hdot_ge
    dsimp [H, γ, ζ] at hdot_ge ⊢
    linarith
  · rcases hrest with hsep_fC | hrest
    · have hsep_perp : H ≤ |-s * γ + r * ζ| := by
        rw [← hwidth_fC]
        simpa [hcoord_fC] using hsep_fC
      rcases ordered_ne_corner_perp_axis_clearance
          γ ζ r s hγ_half hζ_half hr0 hs0 hunit hsep_perp with hright | htop
      · left
        simpa [H, γ] using hright
      · right
        left
        simpa [H, ζ] using htop
    · rcases hrest with hsep_eA | hsep_fA
      · left
        have hγ_nonneg : 0 ≤ γ := le_trans (by norm_num) hγ_half
        have hright : H ≤ γ := by
          rw [← hwidth_eA]
          simpa [hcoord_eA, abs_of_nonneg hγ_nonneg] using hsep_eA
        simpa [H, γ] using hright
      · right
        left
        have hζ_nonneg : 0 ≤ ζ := le_trans (by norm_num) hζ_half
        have htop : H ≤ ζ := by
          rw [← hwidth_fA]
          simpa [hcoord_fA, abs_of_nonneg hζ_nonneg] using hsep_fA
        simpa [H, ζ] using htop

/-- Fixed-square disjointness forces right, top, or oblique
northeast clearance axis for a northeast corner square.

The weaker fact that the fixed northeast corner is not in the moving square's
interior is not enough: a tilted square can exclude just that corner point
while still overlapping the fixed square nearby.  The remaining obligation
therefore keeps the full disjointness hypothesis from `S_A` and must return
the actual fixed-square clearance alternative. -/
theorem fixed_disjoint_ne_corner_has_clearance_normal
    (S_A S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hAC : Disjoint (interior S_A.carrier) (interior S_C.carrier))
    (hC : NECornerRegion S_C.center) :
    ∃ n : Point,
      IsSideNormalOf S_C n ∧
        0 ≤ xCoord n ∧
          0 ≤ heightAboveXAxis n ∧
            ‖n‖ = (1 : ℝ) ∧
              ((1 / 2 : ℝ) + (xCoord n + heightAboveXAxis n) / 2 ≤
                  xCoord S_C.center ∨
                (1 / 2 : ℝ) + (xCoord n + heightAboveXAxis n) / 2 ≤
                  heightAboveXAxis S_C.center ∨
                (1 / 2 : ℝ) ≤
                  inner ℝ
                    (S_C.center - point (1 / 2 : ℝ) (1 / 2 : ℝ)) n) := by
  rcases unit_square_has_first_quadrant_side_normal S_C with
    ⟨n, hn, hnx0, hny0, hn_norm⟩
  rcases first_quadrant_side_normal_has_ordered_corner_frame
      S_C n hn hnx0 hny0 hn_norm with
    ⟨r, s, hr0, hs0, hunit, hn_eq, hcarrier⟩
  have hclear :=
    fixed_disjoint_ordered_ne_corner_frame_has_clearance
      S_A S_C hA hAC hC r s hr0 hs0 hunit hcarrier
  refine ⟨n, hn, hnx0, hny0, hn_norm, ?_⟩
  rcases hclear with hright | hrest
  · left
    simpa [hn_eq, xCoord, heightAboveXAxis, point] using hright
  · rcases hrest with htop | hoblique
    · right
      left
      simpa [hn_eq, xCoord, heightAboveXAxis, point] using htop
    · right
      right
      have hcoord :
          inner ℝ (S_C.center - point (1 / 2 : ℝ) (1 / 2 : ℝ)) n =
            r * (xCoord S_C.center - (1 / 2 : ℝ)) +
              s * (heightAboveXAxis S_C.center - (1 / 2 : ℝ)) := by
        rw [hn_eq]
        simp [inner_sub_left_eq_coords, point, xCoord, heightAboveXAxis]
        ring
      rwa [hcoord]

/-- A first-quadrant side normal can be used as the first axis of the ordered
corner frame `(r,s),(-s,r)`, preserving the right/top/oblique clearance
alternative.

This is the second remaining geometric obligation in the corner-frame
extraction: convert the supporting normal to coordinates and normalize the
perpendicular side axis, using sign invariance of the absolute-value carrier
description. -/
theorem first_quadrant_clearance_normal_has_ordered_corner_frame
    (S_C : UnitSquare)
    (n : Point)
    (hn : IsSideNormalOf S_C n)
    (hnx0 : 0 ≤ xCoord n)
    (hny0 : 0 ≤ heightAboveXAxis n)
    (hn_norm : ‖n‖ = (1 : ℝ))
    (hclear :
      (1 / 2 : ℝ) + (xCoord n + heightAboveXAxis n) / 2 ≤
          xCoord S_C.center ∨
        (1 / 2 : ℝ) + (xCoord n + heightAboveXAxis n) / 2 ≤
          heightAboveXAxis S_C.center ∨
        (1 / 2 : ℝ) ≤
          inner ℝ (S_C.center - point (1 / 2 : ℝ) (1 / 2 : ℝ)) n) :
    ∃ r s : ℝ,
      0 ≤ r ∧ 0 ≤ s ∧ r ^ 2 + s ^ 2 = 1 ∧
        S_C.carrier =
          {P : Point |
            |inner ℝ (P - S_C.center) (point r s)| ≤ (1 / 2 : ℝ) ∧
              |inner ℝ (P - S_C.center) (point (-s) r)| ≤ (1 / 2 : ℝ)} ∧
          ((1 / 2 : ℝ) + (r + s) / 2 ≤ xCoord S_C.center ∨
            (1 / 2 : ℝ) + (r + s) / 2 ≤ heightAboveXAxis S_C.center ∨
            (1 / 2 : ℝ) ≤
              r * (xCoord S_C.center - (1 / 2 : ℝ)) +
                s * (heightAboveXAxis S_C.center - (1 / 2 : ℝ))) := by
  let r : ℝ := xCoord n
  let s : ℝ := heightAboveXAxis n
  have hn_eq : n = point r s := by
    ext i
    fin_cases i
    · simp [r, xCoord, point]
    · simp [s, heightAboveXAxis, point]
  have hunit : r ^ 2 + s ^ 2 = 1 := by
    have hsq : ‖n‖ ^ 2 = (1 : ℝ) := by
      rw [hn_norm]
      norm_num
    rw [EuclideanSpace.real_norm_sq_eq] at hsq
    simpa [r, s, xCoord, heightAboveXAxis, Fin.sum_univ_two] using hsq
  rcases side_normal_carrier_with_normal S_C n hn with
    ⟨m, hm_norm, hm_orth, hcarrier⟩
  have hm_orth' : inner ℝ m (point r s) = 0 := by
    simpa [hn_eq] using hm_orth
  have hunit' : (-r) ^ 2 + s ^ 2 = 1 := by
    nlinarith
  have hm_cases :
      m = point s (-r) ∨ m = -point s (-r) := by
    exact unit_orthogonal_to_northwest_eq_or_eq_neg
      m (-r) s hm_norm (by simpa using hm_orth') hunit'
  have hperp : point s (-r) = -point (-s) r := by
    ext i
    fin_cases i <;> simp [point]
  refine ⟨r, s, by simpa [r] using hnx0, by simpa [s] using hny0, hunit, ?_, ?_⟩
  · rw [hcarrier]
    ext P
    rcases hm_cases with hm | hm
    · constructor
      · intro h
        exact ⟨by simpa [hn_eq] using h.2, by simpa [hm, hperp] using h.1⟩
      · intro h
        exact ⟨by simpa [hm, hperp] using h.2, by simpa [hn_eq] using h.1⟩
    · constructor
      · intro h
        exact ⟨by simpa [hn_eq] using h.2, by simpa [hm, hperp] using h.1⟩
      · intro h
        exact ⟨by simpa [hm, hperp] using h.2, by simpa [hn_eq] using h.1⟩
  · rcases hclear with hright | hrest
    · left
      simpa [r, s] using hright
    · rcases hrest with htop | hsupport
      · right
        left
        simpa [r, s] using htop
      · right
        right
        have hcoord :
          inner ℝ (S_C.center - point (1 / 2 : ℝ) (1 / 2 : ℝ)) n =
            r * (xCoord S_C.center - (1 / 2 : ℝ)) +
              s * (heightAboveXAxis S_C.center - (1 / 2 : ℝ)) := by
          rw [hn_eq]
          simp [inner_sub_left_eq_coords, point, xCoord, heightAboveXAxis]
          ring
        rwa [← hcoord]

/-- Orientation data for the northeast-corner square in the ordered vertical
contact branch. -/
theorem actual_rightLower_neCorner_side_ordered_vertical_contact_corner_frame_data
    (S_A _S_B S_C : UnitSquare)
    (hA : AxisAlignedANormalizedConfiguration S_A)
    (hdisj : PairwiseInteriorDisjoint S_A _S_B S_C)
    (hC : NECornerRegion S_C.center) :
    ∃ r s : ℝ,
      0 ≤ r ∧ 0 ≤ s ∧ r ^ 2 + s ^ 2 = 1 ∧
        S_C.carrier =
          {P : Point |
            |inner ℝ (P - S_C.center) (point r s)| ≤ (1 / 2 : ℝ) ∧
              |inner ℝ (P - S_C.center) (point (-s) r)| ≤ (1 / 2 : ℝ)} ∧
        ((1 / 2 : ℝ) + (r + s) / 2 ≤ xCoord S_C.center ∨
          (1 / 2 : ℝ) + (r + s) / 2 ≤ heightAboveXAxis S_C.center ∨
          (1 / 2 : ℝ) ≤
            r * (xCoord S_C.center - (1 / 2 : ℝ)) +
              s * (heightAboveXAxis S_C.center - (1 / 2 : ℝ))) := by
  have hframe :=
    fixed_disjoint_ne_corner_has_clearance_normal
      S_A S_C hA hdisj.2.1 hC
  rcases hframe with ⟨n, hn, hnx0, hny0, hn_norm, hclear⟩
  exact first_quadrant_clearance_normal_has_ordered_corner_frame
    S_C n hn hnx0 hny0 hn_norm hclear

end CenterAreaLemma
