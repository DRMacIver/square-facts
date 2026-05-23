import SquareFacts.RotatedSquare

namespace SquareFacts

namespace LatticeConstructions

open RotatedSquare

abbrev Point := RectangleScore.Point

/--
Centers for the diagonal-chain construction from the start of the construction
chapter.  The centers are `k` steps along the rectangle diagonal direction.
-/
noncomputable def diagonalChainCenter (n : ℕ) (a b d : ℝ) :
    Fin (n + 1) → Point :=
  fun k => ((k.val : ℝ) * a / d, (k.val : ℝ) * b / d)

/-- The spacing used in Proposition `prop:alternating-45-chain`. -/
noncomputable def alternating45Tau (w : ℝ) : ℝ :=
  max (Real.sqrt 2 / 2) (Real.sqrt 2 - w)

/--
Centers for Proposition `prop:alternating-45-chain`: even-indexed centers lie
on the left side of the strip and odd-indexed centers lie on the right side.
-/
noncomputable def alternating45ChainCenter (n : ℕ) (w tau : ℝ) :
    Fin n → Point :=
  fun k => (if k.val % 2 = 0 then 0 else w, (k.val : ℝ) * tau)

private lemma one_le_abs_natCast_sub_natCast_of_ne
    {m n : ℕ} (hmn : m ≠ n) :
    (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have hsucc : m + 1 ≤ n := Nat.succ_le_iff.mpr hlt
    have hsuccR : (m : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast hsucc
    have hnonpos : (m : ℝ) - (n : ℝ) ≤ 0 := by linarith
    rw [abs_of_nonpos hnonpos]
    linarith
  · have hsucc : n + 1 ≤ m := Nat.succ_le_iff.mpr hgt
    have hsuccR : (n : ℝ) + 1 ≤ (m : ℝ) := by
      exact_mod_cast hsucc
    have hnonneg : 0 ≤ (m : ℝ) - (n : ℝ) := by linarith
    rw [abs_of_nonneg hnonneg]
    linarith

/--
Centers for the two-column odd-chain construction in
Proposition `prop:two-column-odd-chain`.

The left column has `r + 1` centers `(0, k / w)`, indexed by `Sum.inl`.
The right column has `r` centers `(w, s + k / w)`, indexed by `Sum.inr`.
-/
noncomputable def twoColumnOddChainCenter (r : ℕ) (w s : ℝ) :
    Fin (r + 1) ⊕ Fin r → Point
  | Sum.inl k => (0, (k.val : ℝ) / w)
  | Sum.inr k => (w, s + (k.val : ℝ) / w)

theorem twoColumnOddChain_card (r : ℕ) :
    Fintype.card (Fin (r + 1) ⊕ Fin r) = 2 * r + 1 := by
  simp
  omega

theorem twoColumnOddChainCenter_mem_rectangle
    {w h s : ℝ} {r : ℕ}
    (hw0 : 0 < w) (hh : (r : ℝ) / w ≤ h)
    (hs_nonneg : 0 ≤ s) (hs_le_inv : s ≤ 1 / w) :
    ∀ i : Fin (r + 1) ⊕ Fin r,
      twoColumnOddChainCenter r w s i ∈ RectangleScore.rectangle w h := by
  intro i
  have hw_nonneg : 0 ≤ w := le_of_lt hw0
  have hne : w ≠ 0 := ne_of_gt hw0
  have hh_nonneg : 0 ≤ h := by
    have hdiv_nonneg : 0 ≤ (r : ℝ) / w := div_nonneg (by positivity) hw_nonneg
    linarith
  cases i with
  | inl k =>
      have hk_le_r_nat : k.val ≤ r := Nat.lt_succ_iff.mp k.isLt
      have hk_le_r : (k.val : ℝ) ≤ (r : ℝ) := by
        exact_mod_cast hk_le_r_nat
      have hk_div_le : (k.val : ℝ) / w ≤ (r : ℝ) / w := by
        exact div_le_div_of_nonneg_right hk_le_r (le_of_lt hw0)
      have hk_div_nonneg : 0 ≤ (k.val : ℝ) / w :=
        div_nonneg (by positivity) hw_nonneg
      change (0 : ℝ) ∈ Set.Icc (0 : ℝ) w ∧
        ((k.val : ℝ) / w) ∈ Set.Icc (0 : ℝ) h
      exact ⟨⟨by norm_num, hw_nonneg⟩, ⟨hk_div_nonneg, le_trans hk_div_le hh⟩⟩
  | inr k =>
      have hk_succ_nat : k.val + 1 ≤ r := Nat.succ_le_iff.mpr k.isLt
      have hk_succ : (k.val : ℝ) + 1 ≤ (r : ℝ) := by
        exact_mod_cast hk_succ_nat
      have hk_step_le : ((k.val : ℝ) + 1) / w ≤ (r : ℝ) / w := by
        exact div_le_div_of_nonneg_right hk_succ (le_of_lt hw0)
      have hheight_step : s + (k.val : ℝ) / w ≤ ((k.val : ℝ) + 1) / w := by
        calc
          s + (k.val : ℝ) / w ≤ 1 / w + (k.val : ℝ) / w := by linarith
          _ = ((k.val : ℝ) + 1) / w := by ring
      have hheight_nonneg : 0 ≤ s + (k.val : ℝ) / w := by
        exact add_nonneg hs_nonneg (div_nonneg (by positivity) hw_nonneg)
      change w ∈ Set.Icc (0 : ℝ) w ∧
        (s + (k.val : ℝ) / w) ∈ Set.Icc (0 : ℝ) h
      exact ⟨⟨hw_nonneg, le_rfl⟩,
        ⟨hheight_nonneg, le_trans hheight_step (le_trans hk_step_le hh)⟩⟩

lemma disjoint_openUnitSquare_same_orientation_of_firstCoord_sep
    {p q : Point} {c s : ℝ}
    (hsep : 1 ≤ |(q.1 - p.1) * c + (q.2 - p.2) * s|) :
    Disjoint (openUnitSquare p c s) (openUnitSquare q c s) := by
  rw [Set.disjoint_left]
  intro z hz_p hz_q
  rcases (by simpa [openUnitSquare] using hz_p) with ⟨hx_p, _hy_p⟩
  rcases (by simpa [openUnitSquare] using hz_q) with ⟨hx_q, _hy_q⟩
  set xp : ℝ := (z.1 - p.1) * c + (z.2 - p.2) * s with hxp_def
  set xq : ℝ := (z.1 - q.1) * c + (z.2 - q.2) * s with hxq_def
  have hx_p' : |xp| < (1 : ℝ) / 2 := by
    simpa [hxp_def] using hx_p
  have hx_q' : |xq| < (1 : ℝ) / 2 := by
    simpa [hxq_def] using hx_q
  have hcoord :
      (q.1 - p.1) * c + (q.2 - p.2) * s = xp - xq := by
    rw [hxp_def, hxq_def]
    ring
  have htri : |xp - xq| ≤ |xp| + |xq| := by
    simpa [sub_eq_add_neg, abs_neg] using abs_add_le xp (-xq)
  have hlt : |(q.1 - p.1) * c + (q.2 - p.2) * s| < 1 := by
    calc
      |(q.1 - p.1) * c + (q.2 - p.2) * s|
          = |xp - xq| := by rw [hcoord]
      _ ≤ |xp| + |xq| := htri
      _ < (1 : ℝ) / 2 + (1 : ℝ) / 2 := add_lt_add hx_p' hx_q'
      _ = 1 := by norm_num
  exact not_lt_of_ge hsep hlt

lemma disjoint_openUnitSquare_same_orientation_of_secondCoord_sep
    {p q : Point} {c s : ℝ}
    (hsep : 1 ≤ |-(q.1 - p.1) * s + (q.2 - p.2) * c|) :
    Disjoint (openUnitSquare p c s) (openUnitSquare q c s) := by
  rw [Set.disjoint_left]
  intro z hz_p hz_q
  rcases (by simpa [openUnitSquare] using hz_p) with ⟨_hx_p, hy_p⟩
  rcases (by simpa [openUnitSquare] using hz_q) with ⟨_hx_q, hy_q⟩
  set yp : ℝ := -(z.1 - p.1) * s + (z.2 - p.2) * c with hyp_def
  set yq : ℝ := -(z.1 - q.1) * s + (z.2 - q.2) * c with hyq_def
  have hy_p' : |yp| < (1 : ℝ) / 2 := by
    rw [hyp_def]
    have harg :
        -(z.1 - p.1) * s + (z.2 - p.2) * c =
          (p.1 - z.1) * s + (z.2 - p.2) * c := by
      ring
    rw [harg]
    simpa [one_div] using hy_p
  have hy_q' : |yq| < (1 : ℝ) / 2 := by
    rw [hyq_def]
    have harg :
        -(z.1 - q.1) * s + (z.2 - q.2) * c =
          (q.1 - z.1) * s + (z.2 - q.2) * c := by
      ring
    rw [harg]
    simpa [one_div] using hy_q
  have hcoord :
      -(q.1 - p.1) * s + (q.2 - p.2) * c = yp - yq := by
    rw [hyp_def, hyq_def]
    ring
  have htri : |yp - yq| ≤ |yp| + |yq| := by
    simpa [sub_eq_add_neg, abs_neg] using abs_add_le yp (-yq)
  have hlt : |-(q.1 - p.1) * s + (q.2 - p.2) * c| < 1 := by
    calc
      |-(q.1 - p.1) * s + (q.2 - p.2) * c|
          = |yp - yq| := by rw [hcoord]
      _ ≤ |yp| + |yq| := htri
      _ < (1 : ℝ) / 2 + (1 : ℝ) / 2 := add_lt_add hy_p' hy_q'
      _ = 1 := by norm_num
  exact not_lt_of_ge hsep hlt

private lemma two_le_natCast_sub_of_lt_of_mod_two_eq
    {m n : ℕ} (hlt : m < n) (hmod : m % 2 = n % 2) :
    (2 : ℝ) ≤ (n : ℝ) - (m : ℝ) := by
  have hgap : m + 2 ≤ n := by omega
  have hgapR : (m : ℝ) + 2 ≤ (n : ℝ) := by
    exact_mod_cast hgap
  linarith

theorem alternating45Chain_card (n : ℕ) :
    Fintype.card (Fin n) = n := by
  simp

theorem alternating45ChainCenter_mem_rectangle
    {w h tau : ℝ} {n : ℕ}
    (hw0 : 0 ≤ w) (hh : ((n - 1 : ℕ) : ℝ) * tau ≤ h) (htau_nonneg : 0 ≤ tau) :
    ∀ i : Fin n,
      alternating45ChainCenter n w tau i ∈ RectangleScore.rectangle w h := by
  intro i
  have hheight_nonneg : 0 ≤ h := by
    have hleft_nonneg : 0 ≤ ((n - 1 : ℕ) : ℝ) * tau :=
      mul_nonneg (by positivity) htau_nonneg
    linarith
  have hi_le_pred_nat : i.val ≤ n - 1 := Nat.le_pred_of_lt i.isLt
  have hi_le_pred : (i.val : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast hi_le_pred_nat
  have hy_nonneg : 0 ≤ (i.val : ℝ) * tau :=
    mul_nonneg (by positivity) htau_nonneg
  have hy_le : (i.val : ℝ) * tau ≤ h := by
    have hstep : (i.val : ℝ) * tau ≤ ((n - 1 : ℕ) : ℝ) * tau :=
      mul_le_mul_of_nonneg_right hi_le_pred htau_nonneg
    exact le_trans hstep hh
  dsimp [alternating45ChainCenter]
  by_cases hi : i.val % 2 = 0
  · simp [hi, RectangleScore.rectangle, hw0, hy_nonneg, hy_le]
  · simp [hi, RectangleScore.rectangle, hw0, hy_nonneg, hy_le]

private theorem alternating45Chain_ordered_disjoint
    {w tau d : ℝ} {n : ℕ}
    (hd_nonneg : 0 ≤ d) (htau_nonneg : 0 ≤ tau) (htau_ge_d : d ≤ tau)
    (hdd : 2 * d * d = 1) (hsqrtd : Real.sqrt 2 * d = 1)
    (hwtau : Real.sqrt 2 ≤ w + tau)
    {i j : Fin n} (hij : i.val < j.val) :
    Disjoint
      (openUnitSquare (alternating45ChainCenter n w tau i) d d)
      (openUnitSquare (alternating45ChainCenter n w tau j) d d) := by
  have hdelta_one : (1 : ℝ) ≤ (j.val : ℝ) - (i.val : ℝ) := by
    have hsucc : i.val + 1 ≤ j.val := Nat.succ_le_iff.mpr hij
    have hsuccR : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
      exact_mod_cast hsucc
    linarith
  have hdelta_nonneg : 0 ≤ (j.val : ℝ) - (i.val : ℝ) := by linarith
  by_cases hsame : i.val % 2 = j.val % 2
  · have hdelta_two : (2 : ℝ) ≤ (j.val : ℝ) - (i.val : ℝ) :=
      two_le_natCast_sub_of_lt_of_mod_two_eq hij hsame
    apply disjoint_openUnitSquare_same_orientation_of_firstCoord_sep
    have hproj :
        ((alternating45ChainCenter n w tau j).1 -
              (alternating45ChainCenter n w tau i).1) * d
          + ((alternating45ChainCenter n w tau j).2 -
              (alternating45ChainCenter n w tau i).2) * d
          = ((j.val : ℝ) - (i.val : ℝ)) * tau * d := by
      by_cases hi : i.val % 2 = 0
      · have hj : j.val % 2 = 0 := by rwa [← hsame]
        dsimp [alternating45ChainCenter]
        rw [if_pos hj, if_pos hi]
        ring_nf
      · have hj : j.val % 2 ≠ 0 := by
          intro hj0
          exact hi (by rwa [hsame])
        dsimp [alternating45ChainCenter]
        rw [if_neg hj, if_neg hi]
        ring_nf
    rw [hproj]
    have hnonneg : 0 ≤ ((j.val : ℝ) - (i.val : ℝ)) * tau * d :=
      mul_nonneg (mul_nonneg hdelta_nonneg htau_nonneg) hd_nonneg
    rw [abs_of_nonneg hnonneg]
    have htwo_d_le : 2 * d ≤ ((j.val : ℝ) - (i.val : ℝ)) * tau :=
      mul_le_mul hdelta_two htau_ge_d hd_nonneg hdelta_nonneg
    have hprod : 2 * d * d ≤ ((j.val : ℝ) - (i.val : ℝ)) * tau * d :=
      mul_le_mul_of_nonneg_right htwo_d_le hd_nonneg
    linarith
  · by_cases hi : i.val % 2 = 0
    · have hj : j.val % 2 ≠ 0 := by
        intro hj0
        exact hsame (by rw [hi, hj0])
      apply disjoint_openUnitSquare_same_orientation_of_firstCoord_sep
      have hproj :
          ((alternating45ChainCenter n w tau j).1 -
                (alternating45ChainCenter n w tau i).1) * d
            + ((alternating45ChainCenter n w tau j).2 -
                (alternating45ChainCenter n w tau i).2) * d
            = (w + ((j.val : ℝ) - (i.val : ℝ)) * tau) * d := by
        dsimp [alternating45ChainCenter]
        rw [if_neg hj, if_pos hi]
        ring
      rw [hproj]
      have hdelta_tau : tau ≤ ((j.val : ℝ) - (i.val : ℝ)) * tau := by
        nlinarith
      have hbase : Real.sqrt 2 ≤ w + ((j.val : ℝ) - (i.val : ℝ)) * tau := by
        linarith
      have hsep : 1 ≤ (w + ((j.val : ℝ) - (i.val : ℝ)) * tau) * d := by
        calc
          1 = Real.sqrt 2 * d := hsqrtd.symm
          _ ≤ (w + ((j.val : ℝ) - (i.val : ℝ)) * tau) * d :=
            mul_le_mul_of_nonneg_right hbase hd_nonneg
      exact le_trans hsep (le_abs_self _)
    · have hj : j.val % 2 = 0 := by omega
      apply disjoint_openUnitSquare_same_orientation_of_secondCoord_sep
      have hproj :
          -((alternating45ChainCenter n w tau j).1 -
                (alternating45ChainCenter n w tau i).1) * d
            + ((alternating45ChainCenter n w tau j).2 -
                (alternating45ChainCenter n w tau i).2) * d
            = (w + ((j.val : ℝ) - (i.val : ℝ)) * tau) * d := by
        dsimp [alternating45ChainCenter]
        rw [if_pos hj, if_neg hi]
        ring
      rw [hproj]
      have hdelta_tau : tau ≤ ((j.val : ℝ) - (i.val : ℝ)) * tau := by
        nlinarith
      have hbase : Real.sqrt 2 ≤ w + ((j.val : ℝ) - (i.val : ℝ)) * tau := by
        linarith
      have hsep : 1 ≤ (w + ((j.val : ℝ) - (i.val : ℝ)) * tau) * d := by
        calc
          1 = Real.sqrt 2 * d := hsqrtd.symm
          _ ≤ (w + ((j.val : ℝ) - (i.val : ℝ)) * tau) * d :=
            mul_le_mul_of_nonneg_right hbase hd_nonneg
      exact le_trans hsep (le_abs_self _)

theorem alternating45Chain_pairwiseDisjoint
    {w tau d : ℝ} {n : ℕ}
    (hd_nonneg : 0 ≤ d) (htau_nonneg : 0 ≤ tau) (htau_ge_d : d ≤ tau)
    (hdd : 2 * d * d = 1) (hsqrtd : Real.sqrt 2 * d = 1)
    (hwtau : Real.sqrt 2 ≤ w + tau) :
    Pairwise
      (fun i j : Fin n =>
        Disjoint
          (openUnitSquare (alternating45ChainCenter n w tau i) d d)
          (openUnitSquare (alternating45ChainCenter n w tau j) d d)) := by
  intro i j hij
  by_cases hlt : i.val < j.val
  · exact alternating45Chain_ordered_disjoint
      hd_nonneg htau_nonneg htau_ge_d hdd hsqrtd hwtau hlt
  · have hgt : j.val < i.val := by
      have hle : j.val ≤ i.val := Nat.le_of_not_gt hlt
      exact lt_of_le_of_ne hle (by intro h; exact hij (Fin.ext h.symm))
    exact (alternating45Chain_ordered_disjoint
      hd_nonneg htau_nonneg htau_ge_d hdd hsqrtd hwtau hgt).symm

theorem alternating45Chain_openUnitSquares_construction
    {w h : ℝ} (n : ℕ) (hw0 : 0 ≤ w)
    (hh : ((n - 1 : ℕ) : ℝ) * alternating45Tau w ≤ h) :
    let tau : ℝ := alternating45Tau w
    let d : ℝ := Real.sqrt 2 / 2
    (∀ i : Fin n,
      alternating45ChainCenter n w tau i ∈ RectangleScore.rectangle w h) ∧
    d ^ 2 + d ^ 2 = 1 ∧
    Pairwise
      (fun i j : Fin n =>
        Disjoint
          (openUnitSquare (alternating45ChainCenter n w tau i) d d)
          (openUnitSquare (alternating45ChainCenter n w tau j) d d)) ∧
    Fintype.card (Fin n) = n := by
  intro tau d
  have hsqrt_sq : (Real.sqrt 2) ^ 2 = (2 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hd_nonneg : 0 ≤ d := by
    dsimp [d]
    positivity
  have hd_unit : d ^ 2 + d ^ 2 = 1 := by
    dsimp [d]
    nlinarith
  have hdd : 2 * d * d = 1 := by nlinarith
  have hsqrtd : Real.sqrt 2 * d = 1 := by
    dsimp [d]
    nlinarith
  have htau_def : tau = alternating45Tau w := rfl
  have htau_ge_d : d ≤ tau := by
    rw [htau_def]
    exact le_max_left _ _
  have htau_ge_sub : Real.sqrt 2 - w ≤ tau := by
    rw [htau_def]
    exact le_max_right _ _
  have htau_nonneg : 0 ≤ tau := le_trans hd_nonneg htau_ge_d
  have hwtau : Real.sqrt 2 ≤ w + tau := by linarith
  exact ⟨
    alternating45ChainCenter_mem_rectangle hw0 hh htau_nonneg,
    hd_unit,
    alternating45Chain_pairwiseDisjoint
      hd_nonneg htau_nonneg htau_ge_d hdd hsqrtd hwtau,
    alternating45Chain_card n⟩

theorem diagonalChain_card (n : ℕ) :
    Fintype.card (Fin (n + 1)) = n + 1 := by
  simp

theorem diagonalChainCenter_mem_rectangle
    {a b d : ℝ} {n : ℕ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hd0 : 0 < d) (hn : (n : ℝ) ≤ d) :
    ∀ i : Fin (n + 1),
      diagonalChainCenter n a b d i ∈ RectangleScore.rectangle a b := by
  intro i
  have hd_nonneg : 0 ≤ d := le_of_lt hd0
  have hi_le_n_nat : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
  have hi_le_n : (i.val : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hi_le_n_nat
  have hi_le_d : (i.val : ℝ) ≤ d := le_trans hi_le_n hn
  have hi_div_le_one : (i.val : ℝ) / d ≤ 1 := by
    rw [div_le_one hd0]
    exact hi_le_d
  have hi_div_nonneg : 0 ≤ (i.val : ℝ) / d :=
    div_nonneg (by positivity) hd_nonneg
  have hx_nonneg : 0 ≤ (i.val : ℝ) * a / d :=
    div_nonneg (mul_nonneg (by positivity) ha0) hd_nonneg
  have hy_nonneg : 0 ≤ (i.val : ℝ) * b / d :=
    div_nonneg (mul_nonneg (by positivity) hb0) hd_nonneg
  have hx_le : (i.val : ℝ) * a / d ≤ a := by
    calc
      (i.val : ℝ) * a / d = ((i.val : ℝ) / d) * a := by ring
      _ ≤ 1 * a := mul_le_mul_of_nonneg_right hi_div_le_one ha0
      _ = a := one_mul a
  have hy_le : (i.val : ℝ) * b / d ≤ b := by
    calc
      (i.val : ℝ) * b / d = ((i.val : ℝ) / d) * b := by ring
      _ ≤ 1 * b := mul_le_mul_of_nonneg_right hi_div_le_one hb0
      _ = b := one_mul b
  change ((i.val : ℝ) * a / d) ∈ Set.Icc (0 : ℝ) a ∧
    ((i.val : ℝ) * b / d) ∈ Set.Icc (0 : ℝ) b
  exact ⟨⟨hx_nonneg, hx_le⟩, ⟨hy_nonneg, hy_le⟩⟩

theorem diagonalChain_pairwiseDisjoint
    {a b d : ℝ} {n : ℕ}
    (hd0 : 0 < d) (hcircle : a ^ 2 + b ^ 2 = d ^ 2) :
    Pairwise
      (fun i j : Fin (n + 1) =>
        Disjoint
          (openUnitSquare (diagonalChainCenter n a b d i) (a / d) (b / d))
          (openUnitSquare (diagonalChainCenter n a b d j) (a / d) (b / d))) := by
  intro i j hij
  have hd_ne : d ≠ 0 := ne_of_gt hd0
  have hvals : j.val ≠ i.val := by
    intro h
    exact hij (Fin.ext h.symm)
  apply disjoint_openUnitSquare_same_orientation_of_firstCoord_sep
  have hcalc :
      ((diagonalChainCenter n a b d j).1 -
            (diagonalChainCenter n a b d i).1) * (a / d)
        + ((diagonalChainCenter n a b d j).2 -
            (diagonalChainCenter n a b d i).2) * (b / d)
        = (j.val : ℝ) - (i.val : ℝ) := by
    dsimp [diagonalChainCenter]
    field_simp [hd_ne]
    ring_nf
    nlinarith [hcircle]
  rw [hcalc]
  exact one_le_abs_natCast_sub_natCast_of_ne hvals

/--
Formal version of the diagonal-chain construction at the start of
`doc/chapters/lattice_constructions.tex`.

If the diagonal length is `d` and `n ≤ d`, then `n + 1` centers lie on the
diagonal segment of the `a × b` rectangle.  With side direction `(a / d, b / d)`,
the corresponding open unit-square interiors are pairwise disjoint.
-/
theorem diagonalChain_openUnitSquares_construction
    {a b d : ℝ} (n : ℕ)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hd0 : 0 < d)
    (hcircle : a ^ 2 + b ^ 2 = d ^ 2) (hn : (n : ℝ) ≤ d) :
    (∀ i : Fin (n + 1),
      diagonalChainCenter n a b d i ∈ RectangleScore.rectangle a b) ∧
    (a / d) ^ 2 + (b / d) ^ 2 = 1 ∧
    Pairwise
      (fun i j : Fin (n + 1) =>
        Disjoint
          (openUnitSquare (diagonalChainCenter n a b d i) (a / d) (b / d))
          (openUnitSquare (diagonalChainCenter n a b d j) (a / d) (b / d))) ∧
    Fintype.card (Fin (n + 1)) = n + 1 := by
  have hd_ne : d ≠ 0 := ne_of_gt hd0
  have hunit : (a / d) ^ 2 + (b / d) ^ 2 = 1 := by
    field_simp [hd_ne]
    nlinarith [hcircle]
  exact ⟨
    diagonalChainCenter_mem_rectangle ha0 hb0 hd0 hn,
    hunit,
    diagonalChain_pairwiseDisjoint hd0 hcircle,
    diagonalChain_card n⟩

/--
The side-midpoint three-center construction from the beginning of
`doc/chapters/lattice_constructions.tex`.

The centers are `(0, h / 2)`, `(r, 0)`, and `(r, h)`, all using a common
45-degree side direction.
-/
theorem sideMidpointThree_openUnitSquares_construction
    {r h : ℝ} (hr0 : 0 ≤ r)
    (hh : Real.sqrt 2 ≤ h) (hsum : Real.sqrt 2 ≤ r + h / 2) :
    let d : ℝ := Real.sqrt 2 / 2
    (((0, h / 2) : Point) ∈ RectangleScore.rectangle r h) ∧
    (((r, 0) : Point) ∈ RectangleScore.rectangle r h) ∧
    (((r, h) : Point) ∈ RectangleScore.rectangle r h) ∧
    d ^ 2 + d ^ 2 = 1 ∧
    Disjoint (openUnitSquare ((0, h / 2) : Point) d d)
      (openUnitSquare ((r, 0) : Point) d d) ∧
    Disjoint (openUnitSquare ((0, h / 2) : Point) d d)
      (openUnitSquare ((r, h) : Point) d d) ∧
    Disjoint (openUnitSquare ((r, 0) : Point) d d)
      (openUnitSquare ((r, h) : Point) d d) := by
  intro d
  have hsqrt_sq : (Real.sqrt 2) ^ 2 = (2 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hh0 : 0 ≤ h := le_trans (by positivity) hh
  have hd_nonneg : 0 ≤ d := by
    dsimp [d]
    positivity
  have hd_unit : d ^ 2 + d ^ 2 = 1 := by
    dsimp [d]
    nlinarith
  have hsqrtd : Real.sqrt 2 * d = 1 := by
    dsimp [d]
    nlinarith
  have hhalf_nonneg : 0 ≤ h / 2 := by positivity
  have hhalf_le : h / 2 ≤ h := by nlinarith [hh0]
  have hA : ((0, h / 2) : Point) ∈ RectangleScore.rectangle r h := by
    change (0 : ℝ) ∈ Set.Icc (0 : ℝ) r ∧ (h / 2 : ℝ) ∈ Set.Icc (0 : ℝ) h
    exact ⟨⟨by norm_num, hr0⟩, ⟨hhalf_nonneg, hhalf_le⟩⟩
  have hB : ((r, 0) : Point) ∈ RectangleScore.rectangle r h := by
    change r ∈ Set.Icc (0 : ℝ) r ∧ (0 : ℝ) ∈ Set.Icc (0 : ℝ) h
    exact ⟨⟨hr0, le_rfl⟩, ⟨by norm_num, hh0⟩⟩
  have hC : ((r, h) : Point) ∈ RectangleScore.rectangle r h := by
    change r ∈ Set.Icc (0 : ℝ) r ∧ h ∈ Set.Icc (0 : ℝ) h
    exact ⟨⟨hr0, le_rfl⟩, ⟨hh0, le_rfl⟩⟩
  have hsep_AB :
      1 ≤ |-(((r, 0) : Point).1 - ((0, h / 2) : Point).1) * d
          + (((r, 0) : Point).2 - ((0, h / 2) : Point).2) * d| := by
    have hproj :
        -(((r, 0) : Point).1 - ((0, h / 2) : Point).1) * d
            + (((r, 0) : Point).2 - ((0, h / 2) : Point).2) * d =
          -((r + h / 2) * d) := by
      ring
    rw [hproj, abs_neg]
    calc
      1 = Real.sqrt 2 * d := hsqrtd.symm
      _ ≤ (r + h / 2) * d := mul_le_mul_of_nonneg_right hsum hd_nonneg
      _ ≤ |(r + h / 2) * d| := le_abs_self _
  have hsep_AC :
      1 ≤ |(((r, h) : Point).1 - ((0, h / 2) : Point).1) * d
          + (((r, h) : Point).2 - ((0, h / 2) : Point).2) * d| := by
    have hproj :
        (((r, h) : Point).1 - ((0, h / 2) : Point).1) * d
            + (((r, h) : Point).2 - ((0, h / 2) : Point).2) * d =
          (r + h / 2) * d := by
      ring
    rw [hproj]
    calc
      1 = Real.sqrt 2 * d := hsqrtd.symm
      _ ≤ (r + h / 2) * d := mul_le_mul_of_nonneg_right hsum hd_nonneg
      _ ≤ |(r + h / 2) * d| := le_abs_self _
  have hsep_BC :
      1 ≤ |(((r, h) : Point).1 - ((r, 0) : Point).1) * d
          + (((r, h) : Point).2 - ((r, 0) : Point).2) * d| := by
    have hproj :
        (((r, h) : Point).1 - ((r, 0) : Point).1) * d
            + (((r, h) : Point).2 - ((r, 0) : Point).2) * d =
          h * d := by
      ring
    rw [hproj]
    calc
      1 = Real.sqrt 2 * d := hsqrtd.symm
      _ ≤ h * d := mul_le_mul_of_nonneg_right hh hd_nonneg
      _ ≤ |h * d| := le_abs_self _
  exact ⟨hA, hB, hC, hd_unit,
    disjoint_openUnitSquare_same_orientation_of_secondCoord_sep
      (p := ((0, h / 2) : Point)) (q := ((r, 0) : Point))
      (c := d) (s := d) hsep_AB,
    disjoint_openUnitSquare_same_orientation_of_firstCoord_sep
      (p := ((0, h / 2) : Point)) (q := ((r, h) : Point))
      (c := d) (s := d) hsep_AC,
    disjoint_openUnitSquare_same_orientation_of_firstCoord_sep
      (p := ((r, 0) : Point)) (q := ((r, h) : Point))
      (c := d) (s := d) hsep_BC⟩

/--
Centers for Proposition `prop:rectangular-sheared-grid`, with `R + 1` rows and
`Q + 1` columns.  This is the TeX construction with `r = R + 1` and
`q = Q + 1`.
-/
noncomputable def rectangularShearedGridCenter (R Q : ℕ) (gamma s : ℝ) :
    Fin (R + 1) × Fin (Q + 1) → Point :=
  fun p => ((p.1.val : ℝ) * gamma + (p.2.val : ℝ) / s,
    (p.1.val : ℝ) * s)

theorem rectangularShearedGrid_card (R Q : ℕ) :
    Fintype.card (Fin (R + 1) × Fin (Q + 1)) = (R + 1) * (Q + 1) := by
  simp

theorem rectangularShearedGridCenter_mem_rectangle
    {gamma s : ℝ} {R Q : ℕ}
    (hgamma_nonneg : 0 ≤ gamma) (hs0 : 0 < s) :
    ∀ i : Fin (R + 1) × Fin (Q + 1),
      rectangularShearedGridCenter R Q gamma s i ∈
        RectangleScore.rectangle ((Q : ℝ) / s + (R : ℝ) * gamma) ((R : ℝ) * s) := by
  intro i
  have hs_nonneg : 0 ≤ s := le_of_lt hs0
  have hk_le_R_nat : i.1.val ≤ R := Nat.lt_succ_iff.mp i.1.isLt
  have hm_le_Q_nat : i.2.val ≤ Q := Nat.lt_succ_iff.mp i.2.isLt
  have hk_le_R : (i.1.val : ℝ) ≤ (R : ℝ) := by
    exact_mod_cast hk_le_R_nat
  have hm_le_Q : (i.2.val : ℝ) ≤ (Q : ℝ) := by
    exact_mod_cast hm_le_Q_nat
  have hk_gamma_le : (i.1.val : ℝ) * gamma ≤ (R : ℝ) * gamma :=
    mul_le_mul_of_nonneg_right hk_le_R hgamma_nonneg
  have hm_div_le : (i.2.val : ℝ) / s ≤ (Q : ℝ) / s :=
    div_le_div_of_nonneg_right hm_le_Q hs_nonneg
  have hk_s_le : (i.1.val : ℝ) * s ≤ (R : ℝ) * s :=
    mul_le_mul_of_nonneg_right hk_le_R hs_nonneg
  have hx_nonneg :
      0 ≤ (i.1.val : ℝ) * gamma + (i.2.val : ℝ) / s :=
    add_nonneg (mul_nonneg (by positivity) hgamma_nonneg)
      (div_nonneg (by positivity) hs_nonneg)
  have hy_nonneg : 0 ≤ (i.1.val : ℝ) * s :=
    mul_nonneg (by positivity) hs_nonneg
  change ((i.1.val : ℝ) * gamma + (i.2.val : ℝ) / s) ∈
      Set.Icc (0 : ℝ) ((Q : ℝ) / s + (R : ℝ) * gamma) ∧
    ((i.1.val : ℝ) * s) ∈ Set.Icc (0 : ℝ) ((R : ℝ) * s)
  exact ⟨⟨hx_nonneg, by linarith⟩, ⟨hy_nonneg, hk_s_le⟩⟩

theorem rectangularShearedGrid_pairwiseDisjoint
    {gamma s : ℝ} {R Q : ℕ}
    (hs0 : 0 < s) (hcircle : gamma ^ 2 + s ^ 2 = 1) :
    Pairwise
      (fun i j : Fin (R + 1) × Fin (Q + 1) =>
        Disjoint
          (openUnitSquare (rectangularShearedGridCenter R Q gamma s i) gamma s)
          (openUnitSquare (rectangularShearedGridCenter R Q gamma s j) gamma s)) := by
  intro i j hij
  have hne : s ≠ 0 := ne_of_gt hs0
  by_cases hcol : i.2.val = j.2.val
  · have hrow : j.1.val ≠ i.1.val := by
      intro h
      apply hij
      exact Prod.ext (Fin.ext h.symm) (Fin.ext hcol)
    apply disjoint_openUnitSquare_same_orientation_of_firstCoord_sep
    have hcolR : (j.2.val : ℝ) = (i.2.val : ℝ) := by
      exact_mod_cast hcol.symm
    have hcalc :
        ((rectangularShearedGridCenter R Q gamma s j).1 -
              (rectangularShearedGridCenter R Q gamma s i).1) * gamma
          + ((rectangularShearedGridCenter R Q gamma s j).2 -
              (rectangularShearedGridCenter R Q gamma s i).2) * s
          = (j.1.val : ℝ) - (i.1.val : ℝ) := by
      calc
        ((rectangularShearedGridCenter R Q gamma s j).1 -
              (rectangularShearedGridCenter R Q gamma s i).1) * gamma
          + ((rectangularShearedGridCenter R Q gamma s j).2 -
              (rectangularShearedGridCenter R Q gamma s i).2) * s
            = ((j.1.val : ℝ) - (i.1.val : ℝ)) * (gamma ^ 2 + s ^ 2) := by
              dsimp [rectangularShearedGridCenter]
              rw [hcolR]
              ring
        _ = (j.1.val : ℝ) - (i.1.val : ℝ) := by rw [hcircle, mul_one]
    rw [hcalc]
    exact one_le_abs_natCast_sub_natCast_of_ne hrow
  · have hcol_ne : i.2.val ≠ j.2.val := hcol
    apply disjoint_openUnitSquare_same_orientation_of_secondCoord_sep
    have hcalc :
        -((rectangularShearedGridCenter R Q gamma s j).1 -
              (rectangularShearedGridCenter R Q gamma s i).1) * s
          + ((rectangularShearedGridCenter R Q gamma s j).2 -
              (rectangularShearedGridCenter R Q gamma s i).2) * gamma
          = (i.2.val : ℝ) - (j.2.val : ℝ) := by
      dsimp [rectangularShearedGridCenter]
      field_simp [hne]
      ring
    rw [hcalc]
    exact one_le_abs_natCast_sub_natCast_of_ne hcol_ne

/--
Formal version of Proposition `prop:rectangular-sheared-grid`, stated with
`R + 1` rows and `Q + 1` columns.

For `0 < s ≤ 1`, the centers lie in a rectangle of width
`Q / s + R * sqrt (1 - s ^ 2)` and height `R * s`, all use the common side
direction `(sqrt (1 - s ^ 2), s)`, and the corresponding open unit-square
interiors are pairwise disjoint.
-/
theorem rectangularShearedGrid_openUnitSquares_construction
    (R Q : ℕ) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    let gamma : ℝ := Real.sqrt (1 - s ^ 2)
    (∀ i : Fin (R + 1) × Fin (Q + 1),
      rectangularShearedGridCenter R Q gamma s i ∈
        RectangleScore.rectangle ((Q : ℝ) / s + (R : ℝ) * gamma) ((R : ℝ) * s)) ∧
    gamma ^ 2 + s ^ 2 = 1 ∧
    Pairwise
      (fun i j : Fin (R + 1) × Fin (Q + 1) =>
        Disjoint
          (openUnitSquare (rectangularShearedGridCenter R Q gamma s i) gamma s)
          (openUnitSquare (rectangularShearedGridCenter R Q gamma s j) gamma s)) ∧
    Fintype.card (Fin (R + 1) × Fin (Q + 1)) = (R + 1) * (Q + 1) := by
  intro gamma
  have hs_nonneg : 0 ≤ s := le_of_lt hs0
  have hrad : 0 ≤ 1 - s ^ 2 := by
    have hsq : s ^ 2 ≤ (1 : ℝ) ^ 2 :=
      (sq_le_sq₀ hs_nonneg (by norm_num)).2 hs1
    nlinarith
  have hgamma_def : gamma = Real.sqrt (1 - s ^ 2) := rfl
  have hgamma_nonneg : 0 ≤ gamma := by
    rw [hgamma_def]
    positivity
  have hcircle : gamma ^ 2 + s ^ 2 = 1 := by
    rw [hgamma_def, Real.sq_sqrt hrad]
    ring
  exact ⟨
    rectangularShearedGridCenter_mem_rectangle hgamma_nonneg hs0,
    hcircle,
    rectangularShearedGrid_pairwiseDisjoint hs0 hcircle,
    rectangularShearedGrid_card R Q⟩

private lemma twoColumnOddChain_left_left_disjoint
    {w s : ℝ} {r : ℕ} (hw0 : 0 < w)
    {k l : Fin (r + 1)} (hkl : k ≠ l) :
    Disjoint
      (openUnitSquare (twoColumnOddChainCenter r w s (Sum.inl k)) w s)
      (openUnitSquare (twoColumnOddChainCenter r w s (Sum.inl l)) w s) := by
  have hne : w ≠ 0 := ne_of_gt hw0
  have hvals : l.val ≠ k.val := by
    intro h
    exact hkl (Fin.ext h.symm)
  apply disjoint_openUnitSquare_same_orientation_of_secondCoord_sep
  have hcalc :
      -((twoColumnOddChainCenter r w s (Sum.inl l)).1 -
            (twoColumnOddChainCenter r w s (Sum.inl k)).1) * s
        + ((twoColumnOddChainCenter r w s (Sum.inl l)).2 -
            (twoColumnOddChainCenter r w s (Sum.inl k)).2) * w
        = (l.val : ℝ) - (k.val : ℝ) := by
    dsimp [twoColumnOddChainCenter]
    field_simp [hne]
    ring
  rw [hcalc]
  exact one_le_abs_natCast_sub_natCast_of_ne hvals

private lemma twoColumnOddChain_right_right_disjoint
    {w s : ℝ} {r : ℕ} (hw0 : 0 < w)
    {k l : Fin r} (hkl : k ≠ l) :
    Disjoint
      (openUnitSquare (twoColumnOddChainCenter r w s (Sum.inr k)) w s)
      (openUnitSquare (twoColumnOddChainCenter r w s (Sum.inr l)) w s) := by
  have hne : w ≠ 0 := ne_of_gt hw0
  have hvals : l.val ≠ k.val := by
    intro h
    exact hkl (Fin.ext h.symm)
  apply disjoint_openUnitSquare_same_orientation_of_secondCoord_sep
  have hcalc :
      -((twoColumnOddChainCenter r w s (Sum.inr l)).1 -
            (twoColumnOddChainCenter r w s (Sum.inr k)).1) * s
        + ((twoColumnOddChainCenter r w s (Sum.inr l)).2 -
            (twoColumnOddChainCenter r w s (Sum.inr k)).2) * w
        = (l.val : ℝ) - (k.val : ℝ) := by
    dsimp [twoColumnOddChainCenter]
    field_simp [hne]
    ring
  rw [hcalc]
  exact one_le_abs_natCast_sub_natCast_of_ne hvals

private lemma twoColumnOddChain_left_right_disjoint
    {w s : ℝ} {r : ℕ}
    (hw0 : 0 < w) (hs_nonneg : 0 ≤ s) (hcircle : w ^ 2 + s ^ 2 = 1)
    (k : Fin (r + 1)) (l : Fin r) :
    Disjoint
      (openUnitSquare (twoColumnOddChainCenter r w s (Sum.inl k)) w s)
      (openUnitSquare (twoColumnOddChainCenter r w s (Sum.inr l)) w s) := by
  have hne : w ≠ 0 := ne_of_gt hw0
  by_cases hle : k.val ≤ l.val
  · have hdiff_nonneg : 0 ≤ (l.val : ℝ) - (k.val : ℝ) := by
      exact sub_nonneg.mpr (by exact_mod_cast hle)
    have hterm_nonneg :
        0 ≤ ((l.val : ℝ) - (k.val : ℝ)) * s / w := by
      exact div_nonneg (mul_nonneg hdiff_nonneg hs_nonneg) (le_of_lt hw0)
    apply disjoint_openUnitSquare_same_orientation_of_firstCoord_sep
    have hcalc :
        ((twoColumnOddChainCenter r w s (Sum.inr l)).1 -
              (twoColumnOddChainCenter r w s (Sum.inl k)).1) * w
          + ((twoColumnOddChainCenter r w s (Sum.inr l)).2 -
              (twoColumnOddChainCenter r w s (Sum.inl k)).2) * s
          = 1 + ((l.val : ℝ) - (k.val : ℝ)) * s / w := by
      calc
        ((twoColumnOddChainCenter r w s (Sum.inr l)).1 -
              (twoColumnOddChainCenter r w s (Sum.inl k)).1) * w
          + ((twoColumnOddChainCenter r w s (Sum.inr l)).2 -
              (twoColumnOddChainCenter r w s (Sum.inl k)).2) * s
            = w ^ 2 + s ^ 2 + ((l.val : ℝ) - (k.val : ℝ)) * s / w := by
              dsimp [twoColumnOddChainCenter]
              field_simp [hne]
              ring
        _ = 1 + ((l.val : ℝ) - (k.val : ℝ)) * s / w := by rw [hcircle]
    rw [hcalc]
    exact le_trans (by linarith : (1 : ℝ) ≤
      1 + ((l.val : ℝ) - (k.val : ℝ)) * s / w)
      (le_abs_self _)
  · have hlt : l.val < k.val := Nat.lt_of_not_ge hle
    have hvals : l.val ≠ k.val := ne_of_lt hlt
    apply disjoint_openUnitSquare_same_orientation_of_secondCoord_sep
    have hcalc :
        -((twoColumnOddChainCenter r w s (Sum.inr l)).1 -
              (twoColumnOddChainCenter r w s (Sum.inl k)).1) * s
          + ((twoColumnOddChainCenter r w s (Sum.inr l)).2 -
              (twoColumnOddChainCenter r w s (Sum.inl k)).2) * w
          = (l.val : ℝ) - (k.val : ℝ) := by
      dsimp [twoColumnOddChainCenter]
      field_simp [hne]
      ring
    rw [hcalc]
    exact one_le_abs_natCast_sub_natCast_of_ne hvals

theorem twoColumnOddChain_pairwiseDisjoint
    {w s : ℝ} {r : ℕ}
    (hw0 : 0 < w) (hs_nonneg : 0 ≤ s) (hcircle : w ^ 2 + s ^ 2 = 1) :
    Pairwise
      (fun i j : Fin (r + 1) ⊕ Fin r =>
        Disjoint
          (openUnitSquare (twoColumnOddChainCenter r w s i) w s)
          (openUnitSquare (twoColumnOddChainCenter r w s j) w s)) := by
  intro i j hij
  cases i with
  | inl k =>
      cases j with
      | inl l =>
          exact twoColumnOddChain_left_left_disjoint hw0
            (by intro hkl; exact hij (by simp [hkl]))
      | inr l =>
          exact twoColumnOddChain_left_right_disjoint hw0 hs_nonneg hcircle k l
  | inr k =>
      cases j with
      | inl l =>
          exact (twoColumnOddChain_left_right_disjoint hw0 hs_nonneg hcircle l k).symm
      | inr l =>
          exact twoColumnOddChain_right_right_disjoint hw0
            (by intro hkl; exact hij (by simp [hkl]))

/--
Formal version of Proposition `prop:two-column-odd-chain`.

For `0 < w ≤ 1` and `h ≥ r / w`, these `2r + 1` centers lie in the
`w × h` center rectangle, all use the common side direction
`(w, sqrt (1 - w ^ 2))`, and the corresponding open unit-square interiors are
pairwise disjoint.
-/
theorem twoColumnOddChain_openUnitSquares_construction
    {w h : ℝ} (r : ℕ) (hw0 : 0 < w) (hw1 : w ≤ 1)
    (hh : (r : ℝ) / w ≤ h) :
    let s : ℝ := Real.sqrt (1 - w ^ 2)
    (∀ i : Fin (r + 1) ⊕ Fin r,
      twoColumnOddChainCenter r w s i ∈ RectangleScore.rectangle w h) ∧
    w ^ 2 + s ^ 2 = 1 ∧
    Pairwise
      (fun i j : Fin (r + 1) ⊕ Fin r =>
        Disjoint
          (openUnitSquare (twoColumnOddChainCenter r w s i) w s)
          (openUnitSquare (twoColumnOddChainCenter r w s j) w s)) ∧
    Fintype.card (Fin (r + 1) ⊕ Fin r) = 2 * r + 1 := by
  intro s
  have hw_nonneg : 0 ≤ w := le_of_lt hw0
  have hrad : 0 ≤ 1 - w ^ 2 := by
    have hsq : w ^ 2 ≤ (1 : ℝ) ^ 2 :=
      (sq_le_sq₀ hw_nonneg (by norm_num)).2 hw1
    nlinarith
  have hs_def : s = Real.sqrt (1 - w ^ 2) := rfl
  have hs_nonneg : 0 ≤ s := by
    rw [hs_def]
    positivity
  have hcircle : w ^ 2 + s ^ 2 = 1 := by
    rw [hs_def, Real.sq_sqrt hrad]
    ring
  have hs_le_one : s ≤ 1 := by
    rw [hs_def, Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 1)]
    nlinarith [sq_nonneg w]
  have hs_le_inv : s ≤ 1 / w := by
    have hmul : s * w ≤ (1 : ℝ) * 1 :=
      mul_le_mul hs_le_one hw1 hw_nonneg (by norm_num)
    rw [le_div_iff₀ hw0]
    nlinarith
  exact ⟨
    twoColumnOddChainCenter_mem_rectangle hw0 hh hs_nonneg hs_le_inv,
    hcircle,
    twoColumnOddChain_pairwiseDisjoint hw0 hs_nonneg hcircle,
    twoColumnOddChain_card r⟩

end LatticeConstructions

end SquareFacts
