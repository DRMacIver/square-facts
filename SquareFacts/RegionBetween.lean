import SquareFacts.OneSquareScore
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open scoped ENNReal
open Set MeasureTheory

namespace SquareFacts

namespace RegionBetween

noncomputable section

def leftVerticalClipRegion (c s b : ℝ) : Set (ℝ × ℝ) :=
  regionBetween (fun _ : ℝ => 0)
    (fun x : ℝ => (1 / (2 * c)) + (s / c) * x)
    (Ioo (0 : ℝ) b)

def leftVerticalBoundarySlice (c s b : ℝ) : Set ℝ :=
  Ioo (0 : ℝ) ((1 / (2 * c)) + (s / c) * b)

def leftVerticalMeasureScore (c s b : ℝ) : ℝ :=
  (volume.prod volume).real (leftVerticalClipRegion c s b)
    + volume.real (leftVerticalBoundarySlice c s b) / 2

def lowHorizontalClipRegion (c s d : ℝ) : Set (ℝ × ℝ) :=
  regionBetween (fun _ : ℝ => 0)
    (fun y : ℝ => (1 / (2 * c)) - (s / c) * y)
    (Ioo (0 : ℝ) d)

def lowHorizontalBoundarySlice (c s d : ℝ) : Set ℝ :=
  Ioo (0 : ℝ) ((1 / (2 * c)) - (s / c) * d)

def lowHorizontalMeasureScore (c s d : ℝ) : ℝ :=
  (volume.prod volume).real (lowHorizontalClipRegion c s d)
    + volume.real (lowHorizontalBoundarySlice c s d) / 2

def quadrantMeasureCertificate (c s b d : ℝ) : ℝ :=
  if b ≤ (c - s) / 2 then
    if d ≤ (1 / (2 * c)) + (s / c) * b then
      1 / 4
    else
      leftVerticalMeasureScore c s b
  else if b ≤ 1 / (2 * c) then
    1 / 4
  else if d ≤ 1 / (2 * c) then
    lowHorizontalMeasureScore c s d
  else
    1 / 4

lemma integral_Ioo_linear (r m b : ℝ) (hb : 0 ≤ b) :
    (∫ x in Ioo (0 : ℝ) b, r + m * x ∂volume)
      = r * b + m * b ^ 2 / 2 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hb]
  rw [intervalIntegral.integral_add]
  · rw [intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul,
      integral_id]
    simp [smul_eq_mul]
    ring_nf
  · exact intervalIntegral.intervalIntegrable_const
  · exact intervalIntegral.intervalIntegrable_id.const_mul _

lemma volume_regionBetween_zero_linear
    (r m b : ℝ) (hb : 0 ≤ b) (hnonneg : ∀ x ∈ Ioo (0 : ℝ) b, 0 ≤ r + m * x)
    (harea_nonneg : 0 ≤ r * b + m * b ^ 2 / 2) :
    (volume.prod volume).real
        (regionBetween (fun _ : ℝ => 0) (fun x : ℝ => r + m * x) (Ioo (0 : ℝ) b))
      = r * b + m * b ^ 2 / 2 := by
  have hvol :
      volume.prod volume
          (regionBetween (fun _ : ℝ => 0) (fun x : ℝ => r + m * x) (Ioo (0 : ℝ) b))
        = ENNReal.ofReal
            (∫ x in Ioo (0 : ℝ) b, r + m * x ∂volume) := by
    have h := volume_regionBetween_eq_integral
      (μ := volume)
      (f := fun _ : ℝ => 0) (g := fun x : ℝ => r + m * x)
      (s := Ioo (0 : ℝ) b)
      ?_ ?_ measurableSet_Ioo ?_
    · simpa [Pi.sub_apply] using h
    · exact integrableOn_const
        (hs := measure_ne_top_of_subset Ioo_subset_Icc_self isCompact_Icc.measure_ne_top)
    · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le
        (μ := volume) (f := fun x : ℝ => r + m * x) hb).mp
        (intervalIntegral.intervalIntegrable_const.add
          (intervalIntegral.intervalIntegrable_id.const_mul m))
    · intro x hx
      exact hnonneg x hx
  rw [Measure.real, hvol]
  have hintegral :
      (∫ x in Ioo (0 : ℝ) b, r + m * x ∂volume)
        = r * b + m * b ^ 2 / 2 := by
    simpa using integral_Ioo_linear r m b hb
  rw [hintegral, ENNReal.toReal_ofReal harea_nonneg]

lemma integral_Ioo_linear_sub (r m d : ℝ) (hd : 0 ≤ d) :
    (∫ y in Ioo (0 : ℝ) d, r - m * y ∂volume)
      = r * d - m * d ^ 2 / 2 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hd]
  rw [intervalIntegral.integral_sub]
  · rw [intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul,
      integral_id]
    simp [smul_eq_mul]
    ring_nf
  · exact intervalIntegral.intervalIntegrable_const
  · exact intervalIntegral.intervalIntegrable_id.const_mul _

lemma volume_regionBetween_zero_linear_sub
    (r m d : ℝ) (hd : 0 ≤ d) (hnonneg : ∀ y ∈ Ioo (0 : ℝ) d, 0 ≤ r - m * y)
    (harea_nonneg : 0 ≤ r * d - m * d ^ 2 / 2) :
    (volume.prod volume).real
        (regionBetween (fun _ : ℝ => 0) (fun y : ℝ => r - m * y) (Ioo (0 : ℝ) d))
      = r * d - m * d ^ 2 / 2 := by
  have hvol :
      volume.prod volume
          (regionBetween (fun _ : ℝ => 0) (fun y : ℝ => r - m * y) (Ioo (0 : ℝ) d))
        = ENNReal.ofReal
            (∫ y in Ioo (0 : ℝ) d, r - m * y ∂volume) := by
    have h := volume_regionBetween_eq_integral
      (μ := volume)
      (f := fun _ : ℝ => 0) (g := fun y : ℝ => r - m * y)
      (s := Ioo (0 : ℝ) d)
      ?_ ?_ measurableSet_Ioo ?_
    · simpa [Pi.sub_apply] using h
    · exact integrableOn_const
        (hs := measure_ne_top_of_subset Ioo_subset_Icc_self isCompact_Icc.measure_ne_top)
    · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le
        (μ := volume) (f := fun y : ℝ => r - m * y) hd).mp
        (intervalIntegral.intervalIntegrable_const.sub
          (intervalIntegral.intervalIntegrable_id.const_mul m))
    · intro y hy
      exact hnonneg y hy
  rw [Measure.real, hvol]
  have hintegral :
      (∫ y in Ioo (0 : ℝ) d, r - m * y ∂volume)
        = r * d - m * d ^ 2 / 2 := by
    simpa using integral_Ioo_linear_sub r m d hd
  rw [hintegral, ENNReal.toReal_ofReal harea_nonneg]

lemma leftVerticalBoundarySlice_volume
    {c s b : ℝ} (hc : 0 < c) (hs : 0 ≤ s) (hb : 0 ≤ b) :
    volume.real (leftVerticalBoundarySlice c s b)
      = (1 / (2 * c)) + (s / c) * b := by
  unfold leftVerticalBoundarySlice
  have hheight :
      0 ≤ (1 / (2 * c)) + (s / c) * b := by
    have : 0 ≤ s / c := div_nonneg hs hc.le
    positivity
  rw [Real.volume_real_Ioo_of_le hheight]
  ring

lemma leftVerticalClipRegion_volume
    {c s b : ℝ} (hc : 0 < c) (hs : 0 ≤ s) (hb : 0 ≤ b) :
    (volume.prod volume).real (leftVerticalClipRegion c s b)
      = (1 / (2 * c)) * b + (s / c) * b ^ 2 / 2 := by
  unfold leftVerticalClipRegion
  have hnonneg :
      ∀ x ∈ Ioo (0 : ℝ) b, 0 ≤ (1 / (2 * c)) + (s / c) * x := by
    intro x hx
    have hsdiv : 0 ≤ s / c := div_nonneg hs hc.le
    have hx0 : 0 ≤ x := le_of_lt hx.1
    have hr : 0 ≤ 1 / (2 * c) := by positivity
    nlinarith [mul_nonneg hsdiv hx0]
  have harea_nonneg :
      0 ≤ (1 / (2 * c)) * b + (s / c) * b ^ 2 / 2 := by
    have hsdiv : 0 ≤ s / c := div_nonneg hs hc.le
    positivity
  exact volume_regionBetween_zero_linear
    (r := 1 / (2 * c)) (m := s / c) (b := b) hb hnonneg harea_nonneg

lemma leftVerticalMeasureScore_eq
    {c s b : ℝ} (hc : 0 < c) (hs : 0 ≤ s) (hb : 0 ≤ b) :
    leftVerticalMeasureScore c s b = OneSquareScore.leftVerticalClipScore c s b := by
  unfold leftVerticalMeasureScore OneSquareScore.leftVerticalClipScore
  rw [leftVerticalClipRegion_volume hc hs hb,
    leftVerticalBoundarySlice_volume hc hs hb]

lemma leftVerticalMeasureScore_ge_quarter
    {c s b : ℝ}
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hb0 : 0 ≤ b) :
    (1 : ℝ) / 4 ≤ leftVerticalMeasureScore c s b := by
  have hc : 0 < c :=
    OneSquareScore.cos_pos_of_sin_nonneg_le_cos_sq_add_sq hs0 hsc hcircle
  rw [leftVerticalMeasureScore_eq hc hs0 hb0]
  exact OneSquareScore.left_vertical_clip_score_ge_quarter hs0 hsc hcircle hb0

lemma lowHorizontalBoundarySlice_volume
    {c s d : ℝ} (hc : 0 < c) (hs : 0 ≤ s) (hsc : s ≤ c) (hd0 : 0 ≤ d)
    (hd : d ≤ 1 / (2 * c)) :
    volume.real (lowHorizontalBoundarySlice c s d)
      = (1 / (2 * c)) - (s / c) * d := by
  unfold lowHorizontalBoundarySlice
  have hsdiv : 0 ≤ s / c := div_nonneg hs hc.le
  have hsdiv_le_one : s / c ≤ 1 := by
    field_simp [hc.ne']
    exact hsc
  have hsd_le_d : (s / c) * d ≤ d := by
    simpa using mul_le_mul_of_nonneg_right hsdiv_le_one hd0
  have hheight : 0 ≤ (1 / (2 * c)) - (s / c) * d := by
    nlinarith
  rw [Real.volume_real_Ioo_of_le hheight]
  ring

lemma lowHorizontalClipRegion_volume
    {c s d : ℝ} (hc : 0 < c) (hs : 0 ≤ s) (hsc : s ≤ c)
    (hd0 : 0 ≤ d) (hd : d ≤ 1 / (2 * c)) :
    (volume.prod volume).real (lowHorizontalClipRegion c s d)
      = (1 / (2 * c)) * d - (s / c) * d ^ 2 / 2 := by
  unfold lowHorizontalClipRegion
  have hsdiv : 0 ≤ s / c := div_nonneg hs hc.le
  have hsdiv_le_one : s / c ≤ 1 := by
    field_simp [hc.ne']
    exact hsc
  have hnonneg :
      ∀ y ∈ Ioo (0 : ℝ) d, 0 ≤ (1 / (2 * c)) - (s / c) * y := by
    intro y hy
    have hy0 : 0 ≤ y := le_of_lt hy.1
    have hyd : y ≤ d := le_of_lt hy.2
    have hsd_le_y : (s / c) * y ≤ y := by
      simpa using mul_le_mul_of_nonneg_right hsdiv_le_one hy0
    have hsd_le_d : (s / c) * y ≤ d := le_trans hsd_le_y hyd
    nlinarith
  have harea_nonneg :
      0 ≤ (1 / (2 * c)) * d - (s / c) * d ^ 2 / 2 := by
    have hsd_le_d : (s / c) * d ≤ d := by
      simpa using mul_le_mul_of_nonneg_right hsdiv_le_one hd0
    have hsd_le_r : (s / c) * d ≤ 1 / (2 * c) := le_trans hsd_le_d hd
    nlinarith [mul_nonneg hd0 (sub_nonneg.mpr (by nlinarith))]
  exact volume_regionBetween_zero_linear_sub
    (r := 1 / (2 * c)) (m := s / c) (d := d) hd0 hnonneg harea_nonneg

lemma lowHorizontalMeasureScore_eq
    {c s d : ℝ} (hc : 0 < c) (hs : 0 ≤ s) (hsc : s ≤ c)
    (hd0 : 0 ≤ d) (hd : d ≤ 1 / (2 * c)) :
    lowHorizontalMeasureScore c s d = OneSquareScore.lowHorizontalClipScore c s d := by
  unfold lowHorizontalMeasureScore OneSquareScore.lowHorizontalClipScore
  rw [lowHorizontalClipRegion_volume hc hs hsc hd0 hd,
    lowHorizontalBoundarySlice_volume hc hs hsc hd0 hd]

lemma lowHorizontalMeasureScore_ge_quarter
    {c s d : ℝ}
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hd0 : 0 ≤ d) (hd : d ≤ 1 / (2 * c)) :
    (1 : ℝ) / 4 ≤ lowHorizontalMeasureScore c s d := by
  have hc : 0 < c :=
    OneSquareScore.cos_pos_of_sin_nonneg_le_cos_sq_add_sq hs0 hsc hcircle
  rw [lowHorizontalMeasureScore_eq hc hs0 hsc hd0 hd]
  exact OneSquareScore.low_horizontal_clip_score_ge_quarter hs0 hsc hcircle hd0 hd

theorem quadrantMeasureCertificate_ge_quarter
    {c s b d : ℝ}
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hb0 : 0 ≤ b) (hd0 : 0 ≤ d) :
    (1 : ℝ) / 4 ≤ quadrantMeasureCertificate c s b d := by
  unfold quadrantMeasureCertificate
  by_cases hb_left : b ≤ (c - s) / 2
  · rw [if_pos hb_left]
    by_cases hd_inside : d ≤ 1 / (2 * c) + s / c * b
    · rw [if_pos hd_inside]
    · rw [if_neg hd_inside]
      exact leftVerticalMeasureScore_ge_quarter hs0 hsc hcircle hb0
  · rw [if_neg hb_left]
    by_cases hb_mid : b ≤ 1 / (2 * c)
    · rw [if_pos hb_mid]
    · rw [if_neg hb_mid]
      by_cases hd_low : d ≤ 1 / (2 * c)
      · rw [if_pos hd_low]
        exact lowHorizontalMeasureScore_ge_quarter hs0 hsc hcircle hd0 hd_low
      · rw [if_neg hd_low]


end

end RegionBetween

end SquareFacts
