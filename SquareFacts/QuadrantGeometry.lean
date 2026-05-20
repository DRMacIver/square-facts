import SquareFacts.RegionBetween

open Set

namespace SquareFacts

namespace QuadrantGeometry

abbrev Point := ℝ × ℝ

/-- The positive-quadrant part of the normalized rotated unit square. -/
def quadrantSquare (c s : ℝ) : Set Point :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧
    p.1 * c + p.2 * s < (1 : ℝ) / 2 ∧
    -p.1 * s + p.2 * c < (1 : ℝ) / 2}

lemma leftVerticalClipRegion_subset_quadrantSquare
    {c s b : ℝ}
    (hc : 0 < c) (hs0 : 0 ≤ s)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hb : b ≤ (c - s) / 2) :
    RegionBetween.leftVerticalClipRegion c s b ⊆ quadrantSquare c s := by
  intro p hp
  rcases hp with ⟨hxb, hy⟩
  have hx0 : 0 < p.1 := hxb.1
  have hxb_le : p.1 < b := hxb.2
  have hy0 : 0 < p.2 := hy.1
  have hylt : p.2 < 1 / (2 * c) + s / c * p.1 := hy.2
  have hxc_lt : p.1 < (c - s) / 2 := lt_of_lt_of_le hxb_le hb
  have hright : p.1 * c + p.2 * s < (1 : ℝ) / 2 := by
    have hmul : p.2 * s ≤ (1 / (2 * c) + s / c * p.1) * s := by
      exact mul_le_mul_of_nonneg_right hylt.le hs0
    have hcalc :
        p.1 * c + (1 / (2 * c) + s / c * p.1) * s = p.1 / c + s / (2 * c) := by
      field_simp [hc.ne']
      ring_nf at hcircle ⊢
      nlinarith
    have hbound : p.1 / c + s / (2 * c) < (1 : ℝ) / 2 := by
      field_simp [hc.ne']
      nlinarith
    nlinarith
  have htop : -p.1 * s + p.2 * c < (1 : ℝ) / 2 := by
    have hmul : p.2 * c < (1 / (2 * c) + s / c * p.1) * c :=
      mul_lt_mul_of_pos_right hylt hc
    have hcalc : (1 / (2 * c) + s / c * p.1) * c = (1 : ℝ) / 2 + s * p.1 := by
      field_simp [hc.ne']
    nlinarith
  exact ⟨hx0, hy0, hright, htop⟩

lemma lowHorizontalClipRegion_subset_quadrantSquare
    {c s d : ℝ}
    (hc : 0 < c) (hs0 : 0 ≤ s)
    (hd : d ≤ 1 / (2 * c)) :
    RegionBetween.lowHorizontalClipRegion c s d
      ⊆ {p : Point | (p.2, p.1) ∈ quadrantSquare c s} := by
  intro p hp
  rcases hp with ⟨hyd, hx⟩
  have hy0 : 0 < p.1 := hyd.1
  have hyd_lt : p.1 < d := hyd.2
  have hx0 : 0 < p.2 := hx.1
  have hxlt : p.2 < 1 / (2 * c) - s / c * p.1 := hx.2
  have hright : p.2 * c + p.1 * s < (1 : ℝ) / 2 := by
    have hmul : p.2 * c < (1 / (2 * c) - s / c * p.1) * c :=
      mul_lt_mul_of_pos_right hxlt hc
    have hcalc : (1 / (2 * c) - s / c * p.1) * c = (1 : ℝ) / 2 - s * p.1 := by
      field_simp [hc.ne']
    nlinarith
  have htop : -p.2 * s + p.1 * c < (1 : ℝ) / 2 := by
    have hyd_le : p.1 < 1 / (2 * c) := lt_of_lt_of_le hyd_lt hd
    have hmul : p.1 * c < (1 / (2 * c)) * c :=
      mul_lt_mul_of_pos_right hyd_le hc
    have hnonpos : -p.2 * s ≤ 0 := by
      have : 0 ≤ p.2 * s := mul_nonneg (le_of_lt hx0) hs0
      nlinarith
    have hcalc : (1 / (2 * c)) * c = (1 : ℝ) / 2 := by
      field_simp [hc.ne']
    nlinarith
  exact ⟨hx0, hy0, hright, htop⟩

end QuadrantGeometry

end SquareFacts
