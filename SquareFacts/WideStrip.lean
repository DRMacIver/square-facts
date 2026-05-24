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

/--
Five-center ordered upper-bound bridge for
Corollary `cor:exact-wide-sheared-strip-bands`.

The geometric consecutive-triple estimate supplies the two paired gap lower
bounds, and the algebraic odd-gap summation lemma turns those into the
threshold contradiction `h < 2 / w`.
-/
theorem no_five_ordered_openUnitSquare_centers_in_wide_strip_of_centerArea
    (hcenterArea : ElementaryObstructions.CenterAreaLemma)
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
        ElementaryObstructions.wideStrip_ordered_triple_gap_sum_lower_of_centerArea
          hcenterArea hw hw1 hP₀ hP₁ hP₂ h01_order h12_order
          hcircle₀ hcircle₁ hcircle₂ h01 h02 h12
    · dsimp [g]
      exact
        ElementaryObstructions.wideStrip_ordered_triple_gap_sum_lower_of_centerArea
          hcenterArea hw hw1 hP₂ hP₃ hP₄ h23_order h34_order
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
contributes the `sqrt (1 - w ^ 2)` gap.
-/
theorem no_six_ordered_openUnitSquare_centers_in_wide_strip_of_centerArea
    (hcenterArea : ElementaryObstructions.CenterAreaLemma)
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
        ElementaryObstructions.wideStrip_ordered_triple_gap_sum_lower_of_centerArea
          hcenterArea hw hw1 hP₀ hP₁ hP₂ h01_order h12_order
          hcircle₀ hcircle₁ hcircle₂ h01 h02 h12
    · dsimp [g]
      exact
        ElementaryObstructions.wideStrip_ordered_triple_gap_sum_lower_of_centerArea
          hcenterArea hw hw1 hP₂ hP₃ hP₄ h23_order h34_order
          hcircle₂ hcircle₃ hcircle₄ h23 h24 h34
  exact
    LatticeConstructions.wideStripEvenGapThresholdContradiction
      (r := 2) (w := w) (h := h) (d := Real.sqrt (1 - w ^ 2))
      (width_ne_zero_of_wideStrip hw) g hsum_le hlast hpair hh

end WideStrip

end SquareFacts
