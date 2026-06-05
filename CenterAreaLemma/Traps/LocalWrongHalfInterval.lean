import Mathlib.Data.Real.Basic
import Mathlib.Tactic

noncomputable section

namespace CenterAreaLemma

/-- Right-edge entry interval for the wrong-half right-side clearance proof.

This is the same interval construction as `adjacent_right_edge_entry_interval`,
but with the lower-half range `r ≤ 1` instead of the side-strip range
`r ≤ 1/2`. -/
theorem wrongHalf_right_edge_entry_interval
    (p r a c : ℝ)
    (hp : (1 / 2 : ℝ) ≤ p)
    (hr0 : 0 ≤ r)
    (hr1 : r ≤ (1 : ℝ))
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hvertical_fail : p < (a + c) / 2)
    (hoblique_fail : p * c - r * a < (1 / 2 : ℝ)) :
      ∃ t : ℝ,
        r - 1 < t ∧ t < r ∧
          |a * t - p * c| < (1 / 2 : ℝ) ∧
            |p * a + c * t| < (1 / 2 : ℝ) := by
  have hc_pos : 0 < c := by
    nlinarith [hunit, ha0, hac]
  have ha_pos : 0 < a := by
    by_contra hnot
    have ha_nonpos : a ≤ 0 := le_of_not_gt hnot
    have ha_eq : a = 0 := by linarith
    have hc_sq : c ^ 2 = 1 := by nlinarith
    have hc_le_one : c ≤ 1 := by nlinarith [sq_nonneg (c - 1)]
    nlinarith
  let L1 : ℝ := (p * c - (1 / 2 : ℝ)) / a
  let L2 : ℝ := (-(1 / 2 : ℝ) - p * a) / c
  let L3 : ℝ := r - 1
  let L : ℝ := max (max L1 L2) L3
  let U1 : ℝ := ((1 / 2 : ℝ) - p * a) / c
  let U : ℝ := min U1 r
  have hL1_U1 : L1 < U1 := by
    dsimp [L1, U1]
    rw [div_lt_div_iff₀ ha_pos hc_pos]
    nlinarith [hunit]
  have hL2_U1 : L2 < U1 := by
    dsimp [L2, U1]
    rw [div_lt_div_iff₀ hc_pos hc_pos]
    nlinarith
  have hL3_U1 : L3 < U1 := by
    dsimp [L3, U1]
    rw [lt_div_iff₀ hc_pos]
    have hp_upper_le : p ≤ (a + c) / 2 := le_of_lt hvertical_fail
    have hpa_le_half : p * a ≤ (1 / 2 : ℝ) := by
      nlinarith [hp_upper_le, hac, sq_nonneg (c - a)]
    nlinarith [hpa_le_half, hr1, hc_pos]
  have hL_U1 : L < U1 := by
    dsimp [L]
    rw [max_lt_iff, max_lt_iff]
    exact ⟨⟨hL1_U1, hL2_U1⟩, hL3_U1⟩
  have hL1_r : L1 < r := by
    dsimp [L1]
    rw [div_lt_iff₀ ha_pos]
    nlinarith
  have hL2_r : L2 < r := by
    dsimp [L2]
    rw [div_lt_iff₀ hc_pos]
    nlinarith
  have hL3_r : L3 < r := by
    dsimp [L3]
    nlinarith
  have hL_r : L < r := by
    dsimp [L]
    rw [max_lt_iff, max_lt_iff]
    exact ⟨⟨hL1_r, hL2_r⟩, hL3_r⟩
  have hLU : L < U := by
    dsimp [U]
    exact lt_min hL_U1 hL_r
  rcases exists_between hLU with ⟨t, hLt, htU⟩
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · have hL3_le_L : L3 ≤ L := by
      dsimp [L]
      exact le_max_right _ _
    exact lt_of_le_of_lt hL3_le_L hLt
  · have hU_le_r : U ≤ r := by
      dsimp [U]
      exact min_le_right _ _
    exact lt_of_lt_of_le htU hU_le_r
  · have hL1_le_L : L1 ≤ L := by
      dsimp [L]
      exact le_trans (le_max_left _ _) (le_max_left _ _)
    have h_lower : -(1 / 2 : ℝ) < a * t - p * c := by
      have hL1_lt_t : L1 < t := lt_of_le_of_lt hL1_le_L hLt
      dsimp [L1] at hL1_lt_t
      rw [div_lt_iff₀ ha_pos] at hL1_lt_t
      nlinarith
    have h_upper : a * t - p * c < (1 / 2 : ℝ) := by
      have hU_le_U1 : U ≤ U1 := by
        dsimp [U]
        exact min_le_left _ _
      have htU1 : t < U1 := lt_of_lt_of_le htU hU_le_U1
      dsimp [U1] at htU1
      rw [lt_div_iff₀ hc_pos] at htU1
      nlinarith [hunit, hp, hac]
    exact abs_lt.mpr ⟨h_lower, h_upper⟩
  · have hL2_le_L : L2 ≤ L := by
      dsimp [L]
      exact le_trans (le_max_right _ _) (le_max_left _ _)
    have h_lower : -(1 / 2 : ℝ) < p * a + c * t := by
      have hL2_lt_t : L2 < t := lt_of_le_of_lt hL2_le_L hLt
      dsimp [L2] at hL2_lt_t
      rw [div_lt_iff₀ hc_pos] at hL2_lt_t
      nlinarith
    have h_upper : p * a + c * t < (1 / 2 : ℝ) := by
      have hU_le_U1 : U ≤ U1 := by
        dsimp [U]
        exact min_le_left _ _
      have htU1 : t < U1 := lt_of_lt_of_le htU hU_le_U1
      dsimp [U1] at htU1
      rw [lt_div_iff₀ hc_pos] at htU1
      nlinarith
    exact abs_lt.mpr ⟨h_lower, h_upper⟩


end CenterAreaLemma
