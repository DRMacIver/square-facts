import SquareFacts.ElementaryObstructions
import SquareFacts.LatticeConstructions

namespace SquareFacts

namespace WideStrip

open scoped BigOperators

open RotatedSquare

abbrev Point := RectangleScore.Point

private lemma width_ne_zero_of_wideStrip
    {w : ℝ} (hw : 1 / Real.sqrt 2 ≤ w) :
    w ≠ 0 := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hinv_pos : 0 < (1 : ℝ) / Real.sqrt 2 := one_div_pos.mpr hsqrt_pos
  exact ne_of_gt (lt_of_lt_of_le hinv_pos hw)

private lemma sum_successive_sub (y : ℕ → ℝ) (n : ℕ) :
    Finset.sum (Finset.range n) (fun i => y (i + 1) - y i) = y n - y 0 := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring

/--
Odd-cardinality ordered upper-bound bridge for
Corollary `cor:exact-wide-sheared-strip-bands`.

For a Nat-indexed ordered list of the first `2 * r + 1` centers, the
consecutive-triple gap estimate gives the paired lower bounds used by the
abstract odd-gap summation contradiction.  The exposed geometric input is the
normalized central-square compact branch of the center-area lemma.
-/
theorem no_odd_ordered_openUnitSquare_centers_in_wide_strip_of_centerArea
    (haxis : ElementaryObstructions.AxisAlignedCentralCompactBranch)
    (r : ℕ) {w h : ℝ} (hw : 1 / Real.sqrt 2 ≤ w) (hw1 : w < 1)
    (hh : h < (r : ℝ) / w)
    {P : ℕ → Point} {c s : ℕ → ℝ}
    (hP : ∀ i, i ≤ 2 * r → P i ∈ RectangleScore.rectangle w h)
    (hcircle : ∀ i, i ≤ 2 * r → c i ^ 2 + s i ^ 2 = 1)
    (horder : ∀ i, i < 2 * r → (P i).2 ≤ (P (i + 1)).2)
    (h01 : ∀ i, i < r →
      Disjoint (openUnitSquare (P (2 * i)) (c (2 * i)) (s (2 * i)))
        (openUnitSquare (P (2 * i + 1)) (c (2 * i + 1)) (s (2 * i + 1))))
    (h02 : ∀ i, i < r →
      Disjoint (openUnitSquare (P (2 * i)) (c (2 * i)) (s (2 * i)))
        (openUnitSquare (P (2 * i + 2)) (c (2 * i + 2)) (s (2 * i + 2))))
    (h12 : ∀ i, i < r →
      Disjoint (openUnitSquare (P (2 * i + 1)) (c (2 * i + 1)) (s (2 * i + 1)))
        (openUnitSquare (P (2 * i + 2)) (c (2 * i + 2)) (s (2 * i + 2)))) :
    False := by
  let g : ℕ → ℝ := fun i => (P (i + 1)).2 - (P i).2
  have hsum_le : Finset.sum (Finset.range (2 * r)) g ≤ h := by
    have hsum_eq : Finset.sum (Finset.range (2 * r)) g = (P (2 * r)).2 - (P 0).2 := by
      simpa [g] using sum_successive_sub (fun i => (P i).2) (2 * r)
    rcases (by simpa [RectangleScore.rectangle] using hP 0 (by omega)) with
      ⟨hP0lo, _hP0hi⟩
    rcases (by simpa [RectangleScore.rectangle] using hP (2 * r) (by omega)) with
      ⟨_hPlastlo, hPlasthi⟩
    have hP0y_nonneg : 0 ≤ (P 0).2 := by simpa using hP0lo.2
    have hPlasty_le : (P (2 * r)).2 ≤ h := by simpa using hPlasthi.2
    rw [hsum_eq]
    linarith
  have hpair : ∀ i < r, 1 / w ≤ g (2 * i) + g (2 * i + 1) := by
    intro i hi
    simpa [g, Nat.add_assoc] using
      ElementaryObstructions.wideStrip_ordered_triple_gap_sum_lower_of_axisAlignedCentral
        haxis hw hw1
        (hP (2 * i) (by omega))
        (hP (2 * i + 1) (by omega))
        (hP (2 * i + 2) (by omega))
        (horder (2 * i) (by omega))
        (horder (2 * i + 1) (by omega))
        (hcircle (2 * i) (by omega))
        (hcircle (2 * i + 1) (by omega))
        (hcircle (2 * i + 2) (by omega))
        (h01 i hi) (h02 i hi) (h12 i hi)
  exact
    LatticeConstructions.wideStripOddGapThresholdContradiction
      (r := r) (w := w) (h := h) (d := Real.sqrt (1 - w ^ 2))
      (width_ne_zero_of_wideStrip hw) g hsum_le hpair hh

/--
Even-cardinality ordered upper-bound bridge for
Corollary `cor:exact-wide-sheared-strip-bands`.

For a Nat-indexed ordered list of the first `2 * r + 2` centers, the first
`2 * r` gaps are handled by consecutive triples and the last gap by the
adjacent-pair lower bound.  The exposed geometric input is the normalized
central-square compact branch of the center-area lemma.
-/
theorem no_even_ordered_openUnitSquare_centers_in_wide_strip_of_centerArea
    (haxis : ElementaryObstructions.AxisAlignedCentralCompactBranch)
    (r : ℕ) {w h : ℝ} (hw : 1 / Real.sqrt 2 ≤ w) (hw1 : w < 1)
    (hh : h < (r : ℝ) / w + Real.sqrt (1 - w ^ 2))
    {P : ℕ → Point} {c s : ℕ → ℝ}
    (hP : ∀ i, i ≤ 2 * r + 1 → P i ∈ RectangleScore.rectangle w h)
    (hcircle : ∀ i, i ≤ 2 * r + 1 → c i ^ 2 + s i ^ 2 = 1)
    (horder : ∀ i, i < 2 * r + 1 → (P i).2 ≤ (P (i + 1)).2)
    (h01 : ∀ i, i < r →
      Disjoint (openUnitSquare (P (2 * i)) (c (2 * i)) (s (2 * i)))
        (openUnitSquare (P (2 * i + 1)) (c (2 * i + 1)) (s (2 * i + 1))))
    (h02 : ∀ i, i < r →
      Disjoint (openUnitSquare (P (2 * i)) (c (2 * i)) (s (2 * i)))
        (openUnitSquare (P (2 * i + 2)) (c (2 * i + 2)) (s (2 * i + 2))))
    (h12 : ∀ i, i < r →
      Disjoint (openUnitSquare (P (2 * i + 1)) (c (2 * i + 1)) (s (2 * i + 1)))
        (openUnitSquare (P (2 * i + 2)) (c (2 * i + 2)) (s (2 * i + 2))))
    (hlast_disj :
      Disjoint (openUnitSquare (P (2 * r)) (c (2 * r)) (s (2 * r)))
        (openUnitSquare (P (2 * r + 1)) (c (2 * r + 1)) (s (2 * r + 1)))) :
    False := by
  let g : ℕ → ℝ := fun i => (P (i + 1)).2 - (P i).2
  have hsum_le : Finset.sum (Finset.range (2 * r + 1)) g ≤ h := by
    have hsum_eq :
        Finset.sum (Finset.range (2 * r + 1)) g = (P (2 * r + 1)).2 - (P 0).2 := by
      simpa [g] using sum_successive_sub (fun i => (P i).2) (2 * r + 1)
    rcases (by simpa [RectangleScore.rectangle] using hP 0 (by omega)) with
      ⟨hP0lo, _hP0hi⟩
    rcases (by simpa [RectangleScore.rectangle] using hP (2 * r + 1) (by omega)) with
      ⟨_hPlastlo, hPlasthi⟩
    have hP0y_nonneg : 0 ≤ (P 0).2 := by simpa using hP0lo.2
    have hPlasty_le : (P (2 * r + 1)).2 ≤ h := by simpa using hPlasthi.2
    rw [hsum_eq]
    linarith
  have hlast : Real.sqrt (1 - w ^ 2) ≤ g (2 * r) := by
    simpa [g] using
      ElementaryObstructions.wideStrip_ordered_pair_gap_lower
        hw hw1
        (hP (2 * r) (by omega))
        (hP (2 * r + 1) (by omega))
        (horder (2 * r) (by omega))
        (hcircle (2 * r) (by omega))
        (hcircle (2 * r + 1) (by omega))
        hlast_disj
  have hpair : ∀ i < r, 1 / w ≤ g (2 * i) + g (2 * i + 1) := by
    intro i hi
    simpa [g, Nat.add_assoc] using
      ElementaryObstructions.wideStrip_ordered_triple_gap_sum_lower_of_axisAlignedCentral
        haxis hw hw1
        (hP (2 * i) (by omega))
        (hP (2 * i + 1) (by omega))
        (hP (2 * i + 2) (by omega))
        (horder (2 * i) (by omega))
        (horder (2 * i + 1) (by omega))
        (hcircle (2 * i) (by omega))
        (hcircle (2 * i + 1) (by omega))
        (hcircle (2 * i + 2) (by omega))
        (h01 i hi) (h02 i hi) (h12 i hi)
  exact
    LatticeConstructions.wideStripEvenGapThresholdContradiction
      (r := r) (w := w) (h := h) (d := Real.sqrt (1 - w ^ 2))
      (width_ne_zero_of_wideStrip hw) g hsum_le hlast hpair hh

/--
Five-center ordered upper-bound bridge for
Corollary `cor:exact-wide-sheared-strip-bands`.

The geometric consecutive-triple estimate supplies the two paired gap lower
bounds, and the algebraic odd-gap summation lemma turns those into the
threshold contradiction `h < 2 / w`.  The exposed geometric input is the
normalized central-square compact branch of the center-area lemma.
-/
theorem no_five_ordered_openUnitSquare_centers_in_wide_strip_of_centerArea
    (haxis : ElementaryObstructions.AxisAlignedCentralCompactBranch)
    {w h : ℝ} (hw : 1 / Real.sqrt 2 ≤ w) (hw1 : w < 1)
    (hh : h < (2 : ℝ) / w)
    {P₀ P₁ P₂ P₃ P₄ : Point} {c₀ s₀ c₁ s₁ c₂ s₂ c₃ s₃ c₄ s₄ : ℝ}
    (hP₀ : P₀ ∈ RectangleScore.rectangle w h)
    (hP₁ : P₁ ∈ RectangleScore.rectangle w h)
    (hP₂ : P₂ ∈ RectangleScore.rectangle w h)
    (hP₃ : P₃ ∈ RectangleScore.rectangle w h)
    (hP₄ : P₄ ∈ RectangleScore.rectangle w h)
    (hcircle₀ : c₀ ^ 2 + s₀ ^ 2 = 1)
    (hcircle₁ : c₁ ^ 2 + s₁ ^ 2 = 1)
    (hcircle₂ : c₂ ^ 2 + s₂ ^ 2 = 1)
    (hcircle₃ : c₃ ^ 2 + s₃ ^ 2 = 1)
    (hcircle₄ : c₄ ^ 2 + s₄ ^ 2 = 1)
    (h01_order : P₀.2 ≤ P₁.2) (h12_order : P₁.2 ≤ P₂.2)
    (h23_order : P₂.2 ≤ P₃.2) (h34_order : P₃.2 ≤ P₄.2)
    (h01 : Disjoint (openUnitSquare P₀ c₀ s₀) (openUnitSquare P₁ c₁ s₁))
    (h02 : Disjoint (openUnitSquare P₀ c₀ s₀) (openUnitSquare P₂ c₂ s₂))
    (h12 : Disjoint (openUnitSquare P₁ c₁ s₁) (openUnitSquare P₂ c₂ s₂))
    (h23 : Disjoint (openUnitSquare P₂ c₂ s₂) (openUnitSquare P₃ c₃ s₃))
    (h24 : Disjoint (openUnitSquare P₂ c₂ s₂) (openUnitSquare P₄ c₄ s₄))
    (h34 : Disjoint (openUnitSquare P₃ c₃ s₃) (openUnitSquare P₄ c₄ s₄)) :
    False := by
  let g : ℕ → ℝ
    | 0 => P₁.2 - P₀.2
    | 1 => P₂.2 - P₁.2
    | 2 => P₃.2 - P₂.2
    | 3 => P₄.2 - P₃.2
    | _ => 0
  have hsum_le : Finset.sum (Finset.range (2 * 2)) g ≤ h := by
    rcases (by simpa [RectangleScore.rectangle] using hP₀) with ⟨hP₀lo, _hP₀hi⟩
    rcases (by simpa [RectangleScore.rectangle] using hP₄) with ⟨_hP₄lo, hP₄hi⟩
    have hP₀y_nonneg : 0 ≤ P₀.2 := by simpa using hP₀lo.2
    have hP₄y_le : P₄.2 ≤ h := by simpa using hP₄hi.2
    change Finset.sum (Finset.range 4) g ≤ h
    have hsum_eq : Finset.sum (Finset.range 4) g = P₄.2 - P₀.2 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ]
      simp
    rw [hsum_eq]
    linarith
  have hpair : ∀ i < 2, 1 / w ≤ g (2 * i) + g (2 * i + 1) := by
    intro i hi
    interval_cases i
    · dsimp [g]
      exact
        ElementaryObstructions.wideStrip_ordered_triple_gap_sum_lower_of_axisAlignedCentral
          haxis hw hw1 hP₀ hP₁ hP₂ h01_order h12_order
          hcircle₀ hcircle₁ hcircle₂ h01 h02 h12
    · dsimp [g]
      exact
        ElementaryObstructions.wideStrip_ordered_triple_gap_sum_lower_of_axisAlignedCentral
          haxis hw hw1 hP₂ hP₃ hP₄ h23_order h34_order
          hcircle₂ hcircle₃ hcircle₄ h23 h24 h34
  exact
    LatticeConstructions.wideStripOddGapThresholdContradiction
      (r := 2) (w := w) (h := h) (d := Real.sqrt (1 - w ^ 2))
      (width_ne_zero_of_wideStrip hw) g hsum_le hpair hh

/--
Six-center ordered upper-bound bridge for
Corollary `cor:exact-wide-sheared-strip-bands`.

This is the fixed even-cardinality companion to
`no_five_ordered_openUnitSquare_centers_in_wide_strip_of_centerArea`: two
consecutive triples give the paired lower bounds, and the final adjacent pair
contributes the `sqrt (1 - w ^ 2)` gap.  The exposed geometric input is the
normalized central-square compact branch of the center-area lemma.
-/
theorem no_six_ordered_openUnitSquare_centers_in_wide_strip_of_centerArea
    (haxis : ElementaryObstructions.AxisAlignedCentralCompactBranch)
    {w h : ℝ} (hw : 1 / Real.sqrt 2 ≤ w) (hw1 : w < 1)
    (hh : h < (2 : ℝ) / w + Real.sqrt (1 - w ^ 2))
    {P₀ P₁ P₂ P₃ P₄ P₅ : Point}
    {c₀ s₀ c₁ s₁ c₂ s₂ c₃ s₃ c₄ s₄ c₅ s₅ : ℝ}
    (hP₀ : P₀ ∈ RectangleScore.rectangle w h)
    (hP₁ : P₁ ∈ RectangleScore.rectangle w h)
    (hP₂ : P₂ ∈ RectangleScore.rectangle w h)
    (hP₃ : P₃ ∈ RectangleScore.rectangle w h)
    (hP₄ : P₄ ∈ RectangleScore.rectangle w h)
    (hP₅ : P₅ ∈ RectangleScore.rectangle w h)
    (hcircle₀ : c₀ ^ 2 + s₀ ^ 2 = 1)
    (hcircle₁ : c₁ ^ 2 + s₁ ^ 2 = 1)
    (hcircle₂ : c₂ ^ 2 + s₂ ^ 2 = 1)
    (hcircle₃ : c₃ ^ 2 + s₃ ^ 2 = 1)
    (hcircle₄ : c₄ ^ 2 + s₄ ^ 2 = 1)
    (hcircle₅ : c₅ ^ 2 + s₅ ^ 2 = 1)
    (h01_order : P₀.2 ≤ P₁.2) (h12_order : P₁.2 ≤ P₂.2)
    (h23_order : P₂.2 ≤ P₃.2) (h34_order : P₃.2 ≤ P₄.2)
    (h45_order : P₄.2 ≤ P₅.2)
    (h01 : Disjoint (openUnitSquare P₀ c₀ s₀) (openUnitSquare P₁ c₁ s₁))
    (h02 : Disjoint (openUnitSquare P₀ c₀ s₀) (openUnitSquare P₂ c₂ s₂))
    (h12 : Disjoint (openUnitSquare P₁ c₁ s₁) (openUnitSquare P₂ c₂ s₂))
    (h23 : Disjoint (openUnitSquare P₂ c₂ s₂) (openUnitSquare P₃ c₃ s₃))
    (h24 : Disjoint (openUnitSquare P₂ c₂ s₂) (openUnitSquare P₄ c₄ s₄))
    (h34 : Disjoint (openUnitSquare P₃ c₃ s₃) (openUnitSquare P₄ c₄ s₄))
    (h45 : Disjoint (openUnitSquare P₄ c₄ s₄) (openUnitSquare P₅ c₅ s₅)) :
    False := by
  let g : ℕ → ℝ
    | 0 => P₁.2 - P₀.2
    | 1 => P₂.2 - P₁.2
    | 2 => P₃.2 - P₂.2
    | 3 => P₄.2 - P₃.2
    | 4 => P₅.2 - P₄.2
    | _ => 0
  have hsum_le : Finset.sum (Finset.range (2 * 2 + 1)) g ≤ h := by
    rcases (by simpa [RectangleScore.rectangle] using hP₀) with ⟨hP₀lo, _hP₀hi⟩
    rcases (by simpa [RectangleScore.rectangle] using hP₅) with ⟨_hP₅lo, hP₅hi⟩
    have hP₀y_nonneg : 0 ≤ P₀.2 := by simpa using hP₀lo.2
    have hP₅y_le : P₅.2 ≤ h := by simpa using hP₅hi.2
    change Finset.sum (Finset.range 5) g ≤ h
    have hsum_eq : Finset.sum (Finset.range 5) g = P₅.2 - P₀.2 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ]
      simp
    rw [hsum_eq]
    linarith
  have hlast : Real.sqrt (1 - w ^ 2) ≤ g (2 * 2) := by
    dsimp [g]
    exact
      ElementaryObstructions.wideStrip_ordered_pair_gap_lower
        hw hw1 hP₄ hP₅ h45_order hcircle₄ hcircle₅ h45
  have hpair : ∀ i < 2, 1 / w ≤ g (2 * i) + g (2 * i + 1) := by
    intro i hi
    interval_cases i
    · dsimp [g]
      exact
        ElementaryObstructions.wideStrip_ordered_triple_gap_sum_lower_of_axisAlignedCentral
          haxis hw hw1 hP₀ hP₁ hP₂ h01_order h12_order
          hcircle₀ hcircle₁ hcircle₂ h01 h02 h12
    · dsimp [g]
      exact
        ElementaryObstructions.wideStrip_ordered_triple_gap_sum_lower_of_axisAlignedCentral
          haxis hw hw1 hP₂ hP₃ hP₄ h23_order h34_order
          hcircle₂ hcircle₃ hcircle₄ h23 h24 h34
  exact
    LatticeConstructions.wideStripEvenGapThresholdContradiction
      (r := 2) (w := w) (h := h) (d := Real.sqrt (1 - w ^ 2))
      (width_ne_zero_of_wideStrip hw) g hsum_le hlast hpair hh

end WideStrip

end SquareFacts
