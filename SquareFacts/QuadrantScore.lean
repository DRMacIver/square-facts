import SquareFacts.QuadrantGeometry

open scoped ENNReal
open Set MeasureTheory

namespace SquareFacts

namespace QuadrantScore

noncomputable section

abbrev Point := ℝ × ℝ

/-!
This module is a local bridge module for the one-square score lemma.

The intended normalized geometry is the first-quadrant piece of a unit square
whose local sides have direction cosines `c,s` with

* `0 ≤ s`,
* `s ≤ c`,
* `c ^ 2 + s ^ 2 = 1`.

The target theorem still to prove here is roughly

`1 / 4 ≤ quadrantScore c s b d`

for all `0 ≤ b` and `0 ≤ d`.  The lemmas below already prove the two edge
cases where the quadrant contribution is certified by the explicit measured
left-vertical and low-horizontal clipping formulas from `RegionBetween`.

The hypotheses named `*_strict_or_tilt` are deliberate.  The formal square is
an open interior, so equality cases on an actual side of the square are not
automatically covered by a boundary-slice subset argument.  For example, when
`s = 0` and `b` is exactly the axis intercept, the vertical line lies on the
open square boundary and the would-be slice is not contained in the square.
Those equality cases must be routed through a different area/corner argument
when finishing the full quadrant theorem.
-/

/--
The first-quadrant part of the normalized open rotated unit square, but closed
along the coordinate axes.  The strict square inequalities are retained,
because the square itself is an open interior in the packing argument.

The closed coordinate axes are important when the square center lies on a side
of the ambient rectangle: then a rectangle side passes through the center and
the corresponding half-boundary contribution really is present.
-/
def closedAxesQuadrantSquare (c s : ℝ) : Set Point :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
    p.1 * c + p.2 * s < (1 : ℝ) / 2 ∧
    -p.1 * s + p.2 * c < (1 : ℝ) / 2}

def clipRectangle (b d : ℝ) : Set Point :=
  Ioo (0 : ℝ) b ×ˢ Ioo (0 : ℝ) d

def verticalSlice (c s b d : ℝ) : Set ℝ :=
  {y | y ∈ Ioo (0 : ℝ) d ∧ (b, y) ∈ closedAxesQuadrantSquare c s}

def horizontalSlice (c s b d : ℝ) : Set ℝ :=
  {x | x ∈ Ioo (0 : ℝ) b ∧ (x, d) ∈ closedAxesQuadrantSquare c s}

/--
The low-horizontal clipping calculation in `RegionBetween` integrates with the
height variable first, so its natural point is `(y,x)`.  This definition swaps
it back into the usual `(x,y)` coordinates used by `quadrantScore`.
-/
def swappedLowHorizontalClipRegion (c s d : ℝ) : Set Point :=
  {p | (p.2, p.1) ∈ RegionBetween.lowHorizontalClipRegion c s d}

def cornerIndicator (c s b d : ℝ) : ℝ := by
  classical
  exact if (b, d) ∈ closedAxesQuadrantSquare c s then (1 : ℝ) else 0

/--
The local quadrant score for clipping the normalized first-quadrant piece by
`[0,b] × [0,d]`.
-/
def quadrantScore (c s b d : ℝ) : ℝ :=
  (volume.prod volume).real
      (closedAxesQuadrantSquare c s ∩ clipRectangle b d)
    + volume.real (verticalSlice c s b d) / 2
    + volume.real (horizontalSlice c s b d) / 2
    + cornerIndicator c s b d / 4

lemma clipRectangle_subset_Icc_prod_Icc (b d : ℝ) :
    clipRectangle b d ⊆ Icc (0 : ℝ) b ×ˢ Icc (0 : ℝ) d := by
  intro p hp
  exact ⟨⟨le_of_lt hp.1.1, le_of_lt hp.1.2⟩,
    ⟨le_of_lt hp.2.1, le_of_lt hp.2.2⟩⟩

lemma clipRectangle_measure_ne_top (b d : ℝ) :
    volume.prod volume (clipRectangle b d) ≠ ∞ := by
  rw [← Measure.volume_eq_prod ℝ ℝ]
  exact measure_ne_top_of_subset (clipRectangle_subset_Icc_prod_Icc b d)
    (isCompact_Icc.prod isCompact_Icc).measure_ne_top

lemma quadrantClip_measure_ne_top (c s b d : ℝ) :
    volume.prod volume (closedAxesQuadrantSquare c s ∩ clipRectangle b d) ≠ ∞ :=
  measure_ne_top_of_subset inter_subset_right (clipRectangle_measure_ne_top b d)

lemma verticalSlice_subset_Ioo (c s b d : ℝ) :
    verticalSlice c s b d ⊆ Ioo (0 : ℝ) d := by
  intro y hy
  exact hy.1

lemma horizontalSlice_subset_Ioo (c s b d : ℝ) :
    horizontalSlice c s b d ⊆ Ioo (0 : ℝ) b := by
  intro x hx
  exact hx.1

lemma verticalSlice_measure_ne_top (c s b d : ℝ) :
    volume (verticalSlice c s b d) ≠ ∞ :=
  measure_ne_top_of_subset (verticalSlice_subset_Ioo c s b d)
    (measure_ne_top_of_subset Ioo_subset_Icc_self isCompact_Icc.measure_ne_top)

lemma horizontalSlice_measure_ne_top (c s b d : ℝ) :
    volume (horizontalSlice c s b d) ≠ ∞ :=
  measure_ne_top_of_subset (horizontalSlice_subset_Ioo c s b d)
    (measure_ne_top_of_subset Ioo_subset_Icc_self isCompact_Icc.measure_ne_top)

lemma measurableSet_lowHorizontalClipRegion (c s d : ℝ) :
    MeasurableSet (RegionBetween.lowHorizontalClipRegion c s d) := by
  unfold RegionBetween.lowHorizontalClipRegion
  exact measurableSet_regionBetween measurable_const
    (by fun_prop) measurableSet_Ioo

lemma lowHorizontalClipRegion_swap_measureReal (c s d : ℝ) :
    (volume.prod volume).real (swappedLowHorizontalClipRegion c s d)
      =
    (volume.prod volume).real (RegionBetween.lowHorizontalClipRegion c s d) := by
  unfold swappedLowHorizontalClipRegion
  simpa [Prod.swap] using
    ((Measure.measurePreserving_swap (μ := volume) (ν := volume)).measureReal_preimage
      (measurableSet_lowHorizontalClipRegion c s d).nullMeasurableSet)

lemma quadrantScore_nonneg (c s b d : ℝ) :
    0 ≤ quadrantScore c s b d := by
  unfold quadrantScore cornerIndicator
  split <;> positivity

lemma quadrantScore_ge_quarter_of_corner
    {c s b d : ℝ}
    (hcorner : (b, d) ∈ closedAxesQuadrantSquare c s) :
    (1 : ℝ) / 4 ≤ quadrantScore c s b d := by
  unfold quadrantScore cornerIndicator
  rw [if_pos hcorner]
  have harea :
      0 ≤ (volume.prod volume).real
        (closedAxesQuadrantSquare c s ∩ clipRectangle b d) := by
    positivity
  have hv : 0 ≤ volume.real (verticalSlice c s b d) / 2 := by
    positivity
  have hh : 0 ≤ volume.real (horizontalSlice c s b d) / 2 := by
    positivity
  nlinarith

lemma quadrantSquare_subset_closedAxesQuadrantSquare (c s : ℝ) :
    QuadrantGeometry.quadrantSquare c s ⊆ closedAxesQuadrantSquare c s := by
  intro p hp
  exact ⟨le_of_lt hp.1, le_of_lt hp.2.1, hp.2.2.1, hp.2.2.2⟩

lemma leftVerticalClipRegion_subset_closedAxesQuadrantSquare
    {c s b : ℝ}
    (hc : 0 < c) (hs0 : 0 ≤ s)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hb : b ≤ (c - s) / 2) :
    RegionBetween.leftVerticalClipRegion c s b
      ⊆ closedAxesQuadrantSquare c s :=
  (QuadrantGeometry.leftVerticalClipRegion_subset_quadrantSquare
    hc hs0 hcircle hb).trans
    (quadrantSquare_subset_closedAxesQuadrantSquare c s)

lemma lowHorizontalClipRegion_swap_subset_closedAxesQuadrantSquare
    {c s d : ℝ}
    (hc : 0 < c) (hs0 : 0 ≤ s)
    (hd : d ≤ 1 / (2 * c)) :
    RegionBetween.lowHorizontalClipRegion c s d
      ⊆ {p : Point | (p.2, p.1) ∈ closedAxesQuadrantSquare c s} := by
  intro p hp
  exact quadrantSquare_subset_closedAxesQuadrantSquare c s
    (QuadrantGeometry.lowHorizontalClipRegion_subset_quadrantSquare
      hc hs0 hd hp)

lemma swappedLowHorizontalClipRegion_subset_closedAxesQuadrantSquare
    {c s d : ℝ}
    (hc : 0 < c) (hs0 : 0 ≤ s)
    (hd : d ≤ 1 / (2 * c)) :
    swappedLowHorizontalClipRegion c s d
      ⊆ closedAxesQuadrantSquare c s := by
  intro p hp
  have h :=
    lowHorizontalClipRegion_swap_subset_closedAxesQuadrantSquare
      (c := c) (s := s) (d := d) hc hs0 hd hp
  simpa using h

lemma swappedLowHorizontalClipRegion_subset_clipRectangle
    {c s b d : ℝ} (hc : 0 < c) (hs0 : 0 ≤ s)
    (hb : 1 / (2 * c) ≤ b) :
    swappedLowHorizontalClipRegion c s d ⊆ clipRectangle b d := by
  intro p hp
  rcases hp with ⟨hyd, hx⟩
  refine ⟨⟨hx.1, ?_⟩, hyd⟩
  have hsdiv : 0 ≤ s / c := div_nonneg hs0 hc.le
  have hy0 : 0 ≤ p.2 := le_of_lt hyd.1
  have hwidth_le : (1 / (2 * c)) - (s / c) * p.2 ≤ 1 / (2 * c) := by
    nlinarith [mul_nonneg hsdiv hy0]
  exact lt_of_lt_of_le (lt_of_lt_of_le hx.2 hwidth_le) hb

lemma lowHorizontalBoundarySlice_subset_horizontalSlice
    {c s b d : ℝ} (hc : 0 < c) (hs0 : 0 ≤ s)
    (hd0 : 0 ≤ d) (hb : 1 / (2 * c) ≤ b)
    (hd : d ≤ 1 / (2 * c))
    (hd_strict_or_tilt : d < 1 / (2 * c) ∨ 0 < s) :
    RegionBetween.lowHorizontalBoundarySlice c s d
      ⊆ horizontalSlice c s b d := by
  intro x hx
  dsimp [RegionBetween.lowHorizontalBoundarySlice] at hx
  dsimp [horizontalSlice, closedAxesQuadrantSquare]
  have hsdiv : 0 ≤ s / c := div_nonneg hs0 hc.le
  have hwidth_le : (1 / (2 * c)) - (s / c) * d ≤ 1 / (2 * c) := by
    nlinarith [mul_nonneg hsdiv hd0]
  refine ⟨⟨hx.1, lt_of_lt_of_le (lt_of_lt_of_le hx.2 hwidth_le) hb⟩,
    le_of_lt hx.1, hd0, ?_, ?_⟩
  · have hxc :
        x * c < ((1 / (2 * c)) - (s / c) * d) * c :=
      mul_lt_mul_of_pos_right hx.2 hc
    have hcalc :
        ((1 / (2 * c)) - (s / c) * d) * c
          = (1 : ℝ) / 2 - s * d := by
      field_simp [hc.ne']
    nlinarith
  · have hdc_le : d * c ≤ (1 : ℝ) / 2 := by
      have hmul := mul_le_mul_of_nonneg_right hd hc.le
      have hcalc : (1 / (2 * c)) * c = (1 : ℝ) / 2 := by
        field_simp [hc.ne']
      nlinarith
    by_cases hspos : 0 < s
    · have hneg : -x * s < 0 := by
        nlinarith [mul_pos hx.1 hspos]
      nlinarith
    · have hs_zero : s = 0 := le_antisymm (le_of_not_gt hspos) hs0
      subst s
      have hdstrict : d < 1 / (2 * c) := by
        rcases hd_strict_or_tilt with hdstrict | hspos'
        · exact hdstrict
        · norm_num at hspos'
      have hdc_lt : d * c < (1 : ℝ) / 2 := by
        have hmul := mul_lt_mul_of_pos_right hdstrict hc
        have hcalc : (1 / (2 * c)) * c = (1 : ℝ) / 2 := by
          field_simp [hc.ne']
        nlinarith
      simpa using hdc_lt

lemma leftVerticalClipRegion_subset_clipRectangle
    {c s b d : ℝ} (hc : 0 < c) (hs0 : 0 ≤ s)
    (hd : (1 / (2 * c)) + (s / c) * b ≤ d) :
    RegionBetween.leftVerticalClipRegion c s b ⊆ clipRectangle b d := by
  intro p hp
  rcases hp with ⟨hxb, hy⟩
  refine ⟨hxb, hy.1, ?_⟩
  have hsdiv : 0 ≤ s / c := div_nonneg hs0 hc.le
  have hxb_le : p.1 ≤ b := le_of_lt hxb.2
  have hheight_mono :
      (1 / (2 * c)) + (s / c) * p.1
        ≤ (1 / (2 * c)) + (s / c) * b := by
    nlinarith [mul_le_mul_of_nonneg_left hxb_le hsdiv]
  exact lt_of_lt_of_le (lt_of_lt_of_le hy.2 hheight_mono) hd

lemma leftVerticalBoundarySlice_subset_verticalSlice
    {c s b d : ℝ} (hc : 0 < c) (hs0 : 0 ≤ s)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hb0 : 0 ≤ b) (hb : b ≤ (c - s) / 2)
    (hb_strict_or_tilt : b < (c - s) / 2 ∨ 0 < s)
    (hd : (1 / (2 * c)) + (s / c) * b ≤ d) :
    RegionBetween.leftVerticalBoundarySlice c s b
      ⊆ verticalSlice c s b d := by
  intro y hy
  dsimp [RegionBetween.leftVerticalBoundarySlice] at hy
  dsimp [verticalSlice, closedAxesQuadrantSquare]
  refine ⟨⟨hy.1, lt_of_lt_of_le hy.2 hd⟩, hb0, le_of_lt hy.1, ?_, ?_⟩
  · by_cases hspos : 0 < s
    · have hys :
          y * s <
            ((1 / (2 * c)) + (s / c) * b) * s :=
        mul_lt_mul_of_pos_right hy.2 hspos
      have htop :
          b * c + ((1 / (2 * c)) + (s / c) * b) * s
            ≤ (1 : ℝ) / 2 := by
        field_simp [hc.ne']
        ring_nf at hcircle ⊢
        nlinarith
      nlinarith
    · have hs_zero : s = 0 := le_antisymm (le_of_not_gt hspos) hs0
      subst s
      have hbstrict : b < c / 2 := by
        rcases hb_strict_or_tilt with hbstrict | hspos'
        · simpa using hbstrict
        · norm_num at hspos'
      have hbc : b * c < (1 : ℝ) / 2 := by
        have hmul := mul_lt_mul_of_pos_right hbstrict hc
        nlinarith
      simpa using hbc
  · have hyc :
        y * c <
          ((1 / (2 * c)) + (s / c) * b) * c :=
      mul_lt_mul_of_pos_right hy.2 hc
    have hcalc :
        ((1 / (2 * c)) + (s / c) * b) * c
          = (1 : ℝ) / 2 + s * b := by
      field_simp [hc.ne']
    nlinarith

lemma leftVerticalMeasureScore_le_quadrantScore
    {c s b d : ℝ}
    (hc : 0 < c) (hs0 : 0 ≤ s)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hb0 : 0 ≤ b) (hb : b ≤ (c - s) / 2)
    (hb_strict_or_tilt : b < (c - s) / 2 ∨ 0 < s)
    (hd : (1 / (2 * c)) + (s / c) * b ≤ d) :
    RegionBetween.leftVerticalMeasureScore c s b
      ≤ quadrantScore c s b d := by
  have harea_subset :
      RegionBetween.leftVerticalClipRegion c s b
        ⊆ closedAxesQuadrantSquare c s ∩ clipRectangle b d := by
    intro p hp
    exact ⟨leftVerticalClipRegion_subset_closedAxesQuadrantSquare
        hc hs0 hcircle hb hp,
      leftVerticalClipRegion_subset_clipRectangle hc hs0 hd hp⟩
  have harea :
      (volume.prod volume).real (RegionBetween.leftVerticalClipRegion c s b)
        ≤ (volume.prod volume).real
          (closedAxesQuadrantSquare c s ∩ clipRectangle b d) :=
    measureReal_mono harea_subset
      (h₂ := quadrantClip_measure_ne_top c s b d)
  have hvertical_subset :
      RegionBetween.leftVerticalBoundarySlice c s b
        ⊆ verticalSlice c s b d :=
    leftVerticalBoundarySlice_subset_verticalSlice
      hc hs0 hcircle hb0 hb hb_strict_or_tilt hd
  have hvertical :
      volume.real (RegionBetween.leftVerticalBoundarySlice c s b)
        ≤ volume.real (verticalSlice c s b d) :=
    measureReal_mono hvertical_subset
      (h₂ := verticalSlice_measure_ne_top c s b d)
  have hhorizontal : 0 ≤ volume.real (horizontalSlice c s b d) / 2 := by
    positivity
  have hcorner : 0 ≤ cornerIndicator c s b d / 4 := by
    unfold cornerIndicator
    split <;> positivity
  unfold RegionBetween.leftVerticalMeasureScore quadrantScore
  nlinarith

lemma quadrantScore_ge_quarter_leftVertical
    {c s b d : ℝ}
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hb0 : 0 ≤ b) (hb : b ≤ (c - s) / 2)
    (hb_strict_or_tilt : b < (c - s) / 2 ∨ 0 < s)
    (hd : (1 / (2 * c)) + (s / c) * b ≤ d) :
    (1 : ℝ) / 4 ≤ quadrantScore c s b d := by
  have hc : 0 < c :=
    OneSquareScore.cos_pos_of_sin_nonneg_le_cos_sq_add_sq hs0 hsc hcircle
  have hmeasure :
      (1 : ℝ) / 4 ≤ RegionBetween.leftVerticalMeasureScore c s b :=
    RegionBetween.leftVerticalMeasureScore_ge_quarter hs0 hsc hcircle hb0
  have hle :
      RegionBetween.leftVerticalMeasureScore c s b
        ≤ quadrantScore c s b d :=
    leftVerticalMeasureScore_le_quadrantScore
      hc hs0 hcircle hb0 hb hb_strict_or_tilt hd
  exact le_trans hmeasure hle

lemma lowHorizontalMeasureScore_le_quadrantScore
    {c s b d : ℝ}
    (hc : 0 < c) (hs0 : 0 ≤ s)
    (hd0 : 0 ≤ d) (hb : 1 / (2 * c) ≤ b)
    (hd : d ≤ 1 / (2 * c))
    (hd_strict_or_tilt : d < 1 / (2 * c) ∨ 0 < s) :
    RegionBetween.lowHorizontalMeasureScore c s d
      ≤ quadrantScore c s b d := by
  have harea_subset :
      swappedLowHorizontalClipRegion c s d
        ⊆ closedAxesQuadrantSquare c s ∩ clipRectangle b d := by
    intro p hp
    exact ⟨swappedLowHorizontalClipRegion_subset_closedAxesQuadrantSquare
        hc hs0 hd hp,
      swappedLowHorizontalClipRegion_subset_clipRectangle hc hs0 hb hp⟩
  have harea_swapped :
      (volume.prod volume).real (swappedLowHorizontalClipRegion c s d)
        ≤ (volume.prod volume).real
          (closedAxesQuadrantSquare c s ∩ clipRectangle b d) :=
    measureReal_mono harea_subset
      (h₂ := quadrantClip_measure_ne_top c s b d)
  have harea :
      (volume.prod volume).real (RegionBetween.lowHorizontalClipRegion c s d)
        ≤ (volume.prod volume).real
          (closedAxesQuadrantSquare c s ∩ clipRectangle b d) := by
    rw [← lowHorizontalClipRegion_swap_measureReal c s d]
    exact harea_swapped
  have hhorizontal_subset :
      RegionBetween.lowHorizontalBoundarySlice c s d
        ⊆ horizontalSlice c s b d :=
    lowHorizontalBoundarySlice_subset_horizontalSlice
      hc hs0 hd0 hb hd hd_strict_or_tilt
  have hhorizontal :
      volume.real (RegionBetween.lowHorizontalBoundarySlice c s d)
        ≤ volume.real (horizontalSlice c s b d) :=
    measureReal_mono hhorizontal_subset
      (h₂ := horizontalSlice_measure_ne_top c s b d)
  have hvertical : 0 ≤ volume.real (verticalSlice c s b d) / 2 := by
    positivity
  have hcorner : 0 ≤ cornerIndicator c s b d / 4 := by
    unfold cornerIndicator
    split <;> positivity
  unfold RegionBetween.lowHorizontalMeasureScore quadrantScore
  nlinarith

lemma quadrantScore_ge_quarter_lowHorizontal
    {c s b d : ℝ}
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hd0 : 0 ≤ d) (hb : 1 / (2 * c) ≤ b)
    (hd : d ≤ 1 / (2 * c))
    (hd_strict_or_tilt : d < 1 / (2 * c) ∨ 0 < s) :
    (1 : ℝ) / 4 ≤ quadrantScore c s b d := by
  have hc : 0 < c :=
    OneSquareScore.cos_pos_of_sin_nonneg_le_cos_sq_add_sq hs0 hsc hcircle
  have hmeasure :
      (1 : ℝ) / 4 ≤ RegionBetween.lowHorizontalMeasureScore c s d :=
    RegionBetween.lowHorizontalMeasureScore_ge_quarter
      hs0 hsc hcircle hd0 hd
  have hle :
      RegionBetween.lowHorizontalMeasureScore c s d
        ≤ quadrantScore c s b d :=
    lowHorizontalMeasureScore_le_quadrantScore
      hc hs0 hd0 hb hd hd_strict_or_tilt
  exact le_trans hmeasure hle

end

end QuadrantScore

end SquareFacts
