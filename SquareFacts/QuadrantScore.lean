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

def verticalBoundarySegment (b lo hi : ℝ) : Set Point :=
  ({b} : Set ℝ) ×ˢ Icc lo hi

def horizontalBoundarySegment (d lo hi : ℝ) : Set Point :=
  Icc lo hi ×ˢ ({d} : Set ℝ)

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

def swappedTopCapRegion (c s d : ℝ) : Set Point :=
  {p | (p.2, p.1) ∈ RegionBetween.topCapRegion c s d}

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

def middleCover (c s b d : ℝ) : Set Point :=
  (closedAxesQuadrantSquare c s ∩ clipRectangle b d)
    ∪ RegionBetween.descendingRightCapRegion c s b
    ∪ swappedTopCapRegion c s d
    ∪ verticalBoundarySegment b 0 ((c + s) / 2)
    ∪ horizontalBoundarySegment d 0 (1 / (2 * c))

def lowMiddleCover (c s b d : ℝ) : Set Point :=
  (closedAxesQuadrantSquare c s ∩ clipRectangle b d)
    ∪ RegionBetween.descendingRightCapRegion c s b
    ∪ verticalBoundarySegment b 0 ((c + s) / 2)

def topCover (c s b d : ℝ) : Set Point :=
  (closedAxesQuadrantSquare c s ∩ clipRectangle b d)
    ∪ swappedTopCapRegion c s d
    ∪ horizontalBoundarySegment d 0 (1 / (2 * c))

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

lemma verticalBoundarySegment_measureReal_zero (b lo hi : ℝ) :
    (volume.prod volume).real (verticalBoundarySegment b lo hi) = 0 := by
  unfold verticalBoundarySegment
  rw [MeasureTheory.measureReal_prod_prod]
  simp [Measure.real]

lemma horizontalBoundarySegment_measureReal_zero (d lo hi : ℝ) :
    (volume.prod volume).real (horizontalBoundarySegment d lo hi) = 0 := by
  unfold horizontalBoundarySegment
  rw [MeasureTheory.measureReal_prod_prod]
  simp [Measure.real]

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

lemma measurableSet_leftVerticalClipRegion (c s b : ℝ) :
    MeasurableSet (RegionBetween.leftVerticalClipRegion c s b) := by
  unfold RegionBetween.leftVerticalClipRegion
  exact measurableSet_regionBetween measurable_const
    (by fun_prop) measurableSet_Ioo

lemma measurableSet_descendingRightCapRegion (c s b : ℝ) :
    MeasurableSet (RegionBetween.descendingRightCapRegion c s b) := by
  unfold RegionBetween.descendingRightCapRegion
  exact measurableSet_regionBetween measurable_const
    (by fun_prop) measurableSet_Ioo

lemma measurableSet_topCapRegion (c s d : ℝ) :
    MeasurableSet (RegionBetween.topCapRegion c s d) := by
  unfold RegionBetween.topCapRegion
  exact measurableSet_regionBetween (by fun_prop) (by fun_prop) measurableSet_Ioo

lemma lowHorizontalClipRegion_swap_measureReal (c s d : ℝ) :
    (volume.prod volume).real (swappedLowHorizontalClipRegion c s d)
      =
    (volume.prod volume).real (RegionBetween.lowHorizontalClipRegion c s d) := by
  unfold swappedLowHorizontalClipRegion
  simpa [Prod.swap] using
    ((Measure.measurePreserving_swap (μ := volume) (ν := volume)).measureReal_preimage
      (measurableSet_lowHorizontalClipRegion c s d).nullMeasurableSet)

lemma topCapRegion_swap_measureReal (c s d : ℝ) :
    (volume.prod volume).real (swappedTopCapRegion c s d)
      =
    (volume.prod volume).real (RegionBetween.topCapRegion c s d) := by
  unfold swappedTopCapRegion
  simpa [Prod.swap] using
    ((Measure.measurePreserving_swap (μ := volume) (ν := volume)).measureReal_preimage
      (measurableSet_topCapRegion c s d).nullMeasurableSet)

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

lemma lowHorizontalBoundarySlice_subset_horizontalSlice_of_width
    {c s b d : ℝ} (hc : 0 < c) (hs0 : 0 ≤ s)
    (hd0 : 0 ≤ d)
    (hb : (1 / (2 * c)) - (s / c) * d ≤ b)
    (hd : d ≤ 1 / (2 * c))
    (hd_strict_or_tilt : d < 1 / (2 * c) ∨ 0 < s) :
    RegionBetween.lowHorizontalBoundarySlice c s d
      ⊆ horizontalSlice c s b d := by
  intro x hx
  dsimp [RegionBetween.lowHorizontalBoundarySlice] at hx
  dsimp [horizontalSlice, closedAxesQuadrantSquare]
  refine ⟨⟨hx.1, lt_of_lt_of_le hx.2 hb⟩,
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

lemma cos_eq_one_of_sin_eq_zero
    {c s : ℝ} (hc : 0 < c) (hs : s = 0)
    (hcircle : c ^ 2 + s ^ 2 = 1) :
    c = 1 := by
  subst s
  have hsq : c ^ 2 = 1 := by nlinarith
  have hmul : (c - 1) * (c + 1) = 0 := by
    nlinarith
  have hcplus : c + 1 ≠ 0 := by
    nlinarith
  have hminus : c - 1 = 0 := by
    exact (mul_eq_zero.mp hmul).resolve_right hcplus
  nlinarith

lemma axisAlignedLargeSquare_subset_quadrantClip
    {b d : ℝ} (hb : (1 : ℝ) / 2 ≤ b) (hd : (1 : ℝ) / 2 ≤ d) :
    Ioo (0 : ℝ) ((1 : ℝ) / 2) ×ˢ Ioo (0 : ℝ) ((1 : ℝ) / 2)
      ⊆ closedAxesQuadrantSquare 1 0 ∩ clipRectangle b d := by
  intro p hp
  rcases hp with ⟨hx, hy⟩
  refine ⟨?_, ?_⟩
  · dsimp [closedAxesQuadrantSquare]
    refine ⟨le_of_lt hx.1, le_of_lt hy.1, ?_, ?_⟩
    · nlinarith [hx.2]
    · nlinarith [hy.2]
  · dsimp [clipRectangle]
    exact ⟨⟨hx.1, lt_of_lt_of_le hx.2 hb⟩,
      ⟨hy.1, lt_of_lt_of_le hy.2 hd⟩⟩

lemma axisAlignedLargeSquare_measureReal :
    (volume.prod volume).real
        (Ioo (0 : ℝ) ((1 : ℝ) / 2) ×ˢ Ioo (0 : ℝ) ((1 : ℝ) / 2))
      = (1 : ℝ) / 4 := by
  rw [MeasureTheory.measureReal_prod_prod]
  rw [Real.volume_real_Ioo_of_le] <;> norm_num

lemma quadrantScore_ge_quarter_axisAlignedLarge
    {b d : ℝ} (hb : (1 : ℝ) / 2 ≤ b) (hd : (1 : ℝ) / 2 ≤ d) :
    (1 : ℝ) / 4 ≤ quadrantScore 1 0 b d := by
  have harea_mono :
      (volume.prod volume).real
          (Ioo (0 : ℝ) ((1 : ℝ) / 2) ×ˢ Ioo (0 : ℝ) ((1 : ℝ) / 2))
        ≤
      (volume.prod volume).real
          (closedAxesQuadrantSquare 1 0 ∩ clipRectangle b d) :=
    measureReal_mono
      (axisAlignedLargeSquare_subset_quadrantClip hb hd)
      (h₂ := quadrantClip_measure_ne_top 1 0 b d)
  have harea :
      (1 : ℝ) / 4 ≤
        (volume.prod volume).real
          (closedAxesQuadrantSquare 1 0 ∩ clipRectangle b d) := by
    rw [← axisAlignedLargeSquare_measureReal]
    exact harea_mono
  have hv : 0 ≤ volume.real (verticalSlice 1 0 b d) / 2 := by
    positivity
  have hh : 0 ≤ volume.real (horizontalSlice 1 0 b d) / 2 := by
    positivity
  have hcorner : 0 ≤ cornerIndicator 1 0 b d / 4 := by
    unfold cornerIndicator
    split <;> positivity
  unfold quadrantScore
  nlinarith

lemma axisAlignedHalfInterval_subset_horizontalSlice
    {b d : ℝ} (hb : (1 : ℝ) / 2 ≤ b) (hd0 : 0 ≤ d)
    (hd : d < (1 : ℝ) / 2) :
    Ioo (0 : ℝ) ((1 : ℝ) / 2) ⊆ horizontalSlice 1 0 b d := by
  intro x hx
  dsimp [horizontalSlice, closedAxesQuadrantSquare]
  exact ⟨⟨hx.1, lt_of_lt_of_le hx.2 hb⟩,
    le_of_lt hx.1, hd0, by nlinarith [hx.2], by nlinarith [hd]⟩

lemma axisAlignedHalfInterval_measureReal :
    volume.real (Ioo (0 : ℝ) ((1 : ℝ) / 2)) = (1 : ℝ) / 2 := by
  rw [Real.volume_real_Ioo_of_le] <;> norm_num

lemma quadrantScore_ge_quarter_axisAlignedRight
    {b d : ℝ} (hb : (1 : ℝ) / 2 ≤ b) (hd0 : 0 ≤ d) :
    (1 : ℝ) / 4 ≤ quadrantScore 1 0 b d := by
  by_cases hd_large : (1 : ℝ) / 2 ≤ d
  · exact quadrantScore_ge_quarter_axisAlignedLarge hb hd_large
  · have hd_lt : d < (1 : ℝ) / 2 := lt_of_not_ge hd_large
    have hslice_mono :
        volume.real (Ioo (0 : ℝ) ((1 : ℝ) / 2))
          ≤ volume.real (horizontalSlice 1 0 b d) :=
      measureReal_mono
        (axisAlignedHalfInterval_subset_horizontalSlice hb hd0 hd_lt)
        (h₂ := horizontalSlice_measure_ne_top 1 0 b d)
    have hslice : (1 : ℝ) / 2 ≤ volume.real (horizontalSlice 1 0 b d) := by
      rw [← axisAlignedHalfInterval_measureReal]
      exact hslice_mono
    have harea :
        0 ≤ (volume.prod volume).real
          (closedAxesQuadrantSquare 1 0 ∩ clipRectangle b d) := by
      positivity
    have hv : 0 ≤ volume.real (verticalSlice 1 0 b d) / 2 := by
      positivity
    have hcorner : 0 ≤ cornerIndicator 1 0 b d / 4 := by
      unfold cornerIndicator
      split <;> positivity
    unfold quadrantScore
    nlinarith

lemma leftCorner_mem_closedAxesQuadrantSquare
    {c s b d : ℝ}
    (hc : 0 < c) (hs0 : 0 ≤ s) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hb0 : 0 ≤ b) (hd0 : 0 ≤ d)
    (hb : b ≤ (c - s) / 2)
    (hstrict : b < (c - s) / 2 ∨ 0 < s)
    (hd : d < (1 / (2 * c)) + (s / c) * b) :
    (b, d) ∈ closedAxesQuadrantSquare c s := by
  refine ⟨hb0, hd0, ?_, ?_⟩
  · rcases hstrict with hb_lt | hspos
    · have hds_le :
          d * s ≤ ((1 / (2 * c)) + (s / c) * b) * s :=
        mul_le_mul_of_nonneg_right hd.le hs0
      have hcalc :
          b * c + ((1 / (2 * c)) + (s / c) * b) * s
            = b / c + s / (2 * c) := by
        field_simp [hc.ne']
        ring_nf at hcircle ⊢
        nlinarith
      have hbound : b / c + s / (2 * c) < (1 : ℝ) / 2 := by
        field_simp [hc.ne']
        nlinarith
      nlinarith
    · have hds_lt :
          d * s < ((1 / (2 * c)) + (s / c) * b) * s :=
        mul_lt_mul_of_pos_right hd hspos
      have hcalc :
          b * c + ((1 / (2 * c)) + (s / c) * b) * s
            = b / c + s / (2 * c) := by
        field_simp [hc.ne']
        ring_nf at hcircle ⊢
        nlinarith
      have hbound : b / c + s / (2 * c) ≤ (1 : ℝ) / 2 := by
        field_simp [hc.ne']
        nlinarith
      nlinarith
  · have hdc :
        d * c < ((1 / (2 * c)) + (s / c) * b) * c :=
      mul_lt_mul_of_pos_right hd hc
    have hcalc :
        ((1 / (2 * c)) + (s / c) * b) * c
          = (1 : ℝ) / 2 + s * b := by
      field_simp [hc.ne']
    nlinarith

lemma quadrantScore_ge_quarter_leftVertical_closed
    {c s b d : ℝ}
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hb0 : 0 ≤ b) (hb : b ≤ (c - s) / 2)
    (hd : (1 / (2 * c)) + (s / c) * b ≤ d) :
    (1 : ℝ) / 4 ≤ quadrantScore c s b d := by
  by_cases hstrict : b < (c - s) / 2 ∨ 0 < s
  · exact quadrantScore_ge_quarter_leftVertical
      hs0 hsc hcircle hb0 hb hstrict hd
  · have hc : 0 < c :=
      OneSquareScore.cos_pos_of_sin_nonneg_le_cos_sq_add_sq hs0 hsc hcircle
    have hnot_b : ¬ b < (c - s) / 2 := by
      intro h
      exact hstrict (Or.inl h)
    have hnot_s : ¬ 0 < s := by
      intro h
      exact hstrict (Or.inr h)
    have hs_eq : s = 0 := le_antisymm (le_of_not_gt hnot_s) hs0
    have hc_eq : c = 1 := cos_eq_one_of_sin_eq_zero hc hs_eq hcircle
    have hb_large : (1 : ℝ) / 2 ≤ b := by
      subst s
      subst c
      simpa using le_of_not_gt hnot_b
    have hd_large : (1 : ℝ) / 2 ≤ d := by
      subst s
      subst c
      simpa using hd
    subst s
    subst c
    exact quadrantScore_ge_quarter_axisAlignedLarge hb_large hd_large

lemma quadrantScore_ge_quarter_of_b_le_left
    {c s b d : ℝ}
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hb0 : 0 ≤ b) (hd0 : 0 ≤ d)
    (hb : b ≤ (c - s) / 2) :
    (1 : ℝ) / 4 ≤ quadrantScore c s b d := by
  have hc : 0 < c :=
    OneSquareScore.cos_pos_of_sin_nonneg_le_cos_sq_add_sq hs0 hsc hcircle
  by_cases hd_below : d < (1 / (2 * c)) + (s / c) * b
  · by_cases hstrict : b < (c - s) / 2 ∨ 0 < s
    · exact quadrantScore_ge_quarter_of_corner
        (leftCorner_mem_closedAxesQuadrantSquare
          hc hs0 hcircle hb0 hd0 hb hstrict hd_below)
    · have hnot_b : ¬ b < (c - s) / 2 := by
        intro h
        exact hstrict (Or.inl h)
      have hnot_s : ¬ 0 < s := by
        intro h
        exact hstrict (Or.inr h)
      have hs_eq : s = 0 := le_antisymm (le_of_not_gt hnot_s) hs0
      have hc_eq : c = 1 := cos_eq_one_of_sin_eq_zero hc hs_eq hcircle
      have hb_large : (1 : ℝ) / 2 ≤ b := by
        subst s
        subst c
        simpa using le_of_not_gt hnot_b
      subst s
      subst c
      exact quadrantScore_ge_quarter_axisAlignedRight hb_large hd0
  · exact quadrantScore_ge_quarter_leftVertical_closed
      hs0 hsc hcircle hb0 hb (le_of_not_gt hd_below)

lemma quadrantScore_ge_quarter_axisAligned
    {b d : ℝ} (hb0 : 0 ≤ b) (hd0 : 0 ≤ d) :
    (1 : ℝ) / 4 ≤ quadrantScore 1 0 b d := by
  by_cases hb : b ≤ (1 : ℝ) / 2
  · have hs0 : (0 : ℝ) ≤ 0 := by norm_num
    have hsc : (0 : ℝ) ≤ 1 := by norm_num
    have hcircle : (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 1 := by norm_num
    have hb_left : b ≤ ((1 : ℝ) - 0) / 2 := by simpa using hb
    exact quadrantScore_ge_quarter_of_b_le_left
      hs0 hsc hcircle hb0 hd0 hb_left
  · exact quadrantScore_ge_quarter_axisAlignedRight (le_of_lt (lt_of_not_ge hb)) hd0

lemma rightCorner_mem_closedAxesQuadrantSquare
    {c s b d : ℝ}
    (hc : 0 < c) (hspos : 0 < s) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hb0 : 0 ≤ b) (hd0 : 0 ≤ d)
    (hb_left : (c - s) / 2 ≤ b)
    (hd : d < ((1 : ℝ) / 2 - c * b) / s) :
    (b, d) ∈ closedAxesQuadrantSquare c s := by
  refine ⟨hb0, hd0, ?_, ?_⟩
  · have hds :
        d * s < (((1 : ℝ) / 2 - c * b) / s) * s :=
      mul_lt_mul_of_pos_right hd hspos
    have hcalc : (((1 : ℝ) / 2 - c * b) / s) * s
        = (1 : ℝ) / 2 - c * b := by
      field_simp [hspos.ne']
    nlinarith
  · have hdc :
        d * c < (((1 : ℝ) / 2 - c * b) / s) * c :=
      mul_lt_mul_of_pos_right hd hc
    have hbound :
        -b * s + (((1 : ℝ) / 2 - c * b) / s) * c
          ≤ (1 : ℝ) / 2 := by
      field_simp [hspos.ne']
      ring_nf at hcircle ⊢
      nlinarith
    nlinarith

lemma quadrantScore_ge_quarter_of_descending_corner
    {c s b d : ℝ}
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hb0 : 0 ≤ b) (hd0 : 0 ≤ d)
    (hb_left : (c - s) / 2 ≤ b)
    (hd : d < ((1 : ℝ) / 2 - c * b) / s)
    (hspos : 0 < s) :
    (1 : ℝ) / 4 ≤ quadrantScore c s b d := by
  have hc : 0 < c :=
    OneSquareScore.cos_pos_of_sin_nonneg_le_cos_sq_add_sq hs0 hsc hcircle
  exact quadrantScore_ge_quarter_of_corner
    (rightCorner_mem_closedAxesQuadrantSquare
      hc hspos hcircle hb0 hd0 hb_left hd)

lemma descendingRightCapRegion_subset_closedAxesQuadrantSquare
    {c s b : ℝ}
    (hc : 0 < c) (hspos : 0 < s) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hb0 : 0 ≤ b) (hb_left : (c - s) / 2 ≤ b) :
    RegionBetween.descendingRightCapRegion c s b
      ⊆ closedAxesQuadrantSquare c s := by
  intro p hp
  rcases hp with ⟨hxb, hy⟩
  refine ⟨le_trans hb0 (le_of_lt hxb.1), le_of_lt hy.1, ?_, ?_⟩
  · have hys :
        p.2 * s < (((1 : ℝ) / 2 - c * p.1) / s) * s :=
      mul_lt_mul_of_pos_right hy.2 hspos
    have hcalc : (((1 : ℝ) / 2 - c * p.1) / s) * s
        = (1 : ℝ) / 2 - c * p.1 := by
      field_simp [hspos.ne']
    nlinarith
  · have hxc :
        p.2 * c < (((1 : ℝ) / 2 - c * p.1) / s) * c :=
      mul_lt_mul_of_pos_right hy.2 hc
    have hleft : (c - s) / 2 ≤ p.1 := le_trans hb_left (le_of_lt hxb.1)
    have hbound :
        -p.1 * s + (((1 : ℝ) / 2 - c * p.1) / s) * c
          ≤ (1 : ℝ) / 2 := by
      field_simp [hspos.ne']
      ring_nf at hcircle ⊢
      nlinarith
    nlinarith

lemma descendingRightBoundarySlice_subset_verticalSlice
    {c s b d : ℝ}
    (hc : 0 < c) (hspos : 0 < s) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hb0 : 0 ≤ b) (hb_left : (c - s) / 2 ≤ b)
    (hd : (((1 : ℝ) / 2 - c * b) / s) ≤ d) :
    RegionBetween.descendingRightBoundarySlice c s b
      ⊆ verticalSlice c s b d := by
  intro y hy
  dsimp [RegionBetween.descendingRightBoundarySlice] at hy
  dsimp [verticalSlice, closedAxesQuadrantSquare]
  refine ⟨⟨hy.1, lt_of_lt_of_le hy.2 hd⟩, hb0, le_of_lt hy.1, ?_, ?_⟩
  · have hys :
        y * s < (((1 : ℝ) / 2 - c * b) / s) * s :=
      mul_lt_mul_of_pos_right hy.2 hspos
    have hcalc : (((1 : ℝ) / 2 - c * b) / s) * s
        = (1 : ℝ) / 2 - c * b := by
      field_simp [hspos.ne']
    nlinarith
  · have hyc :
        y * c < (((1 : ℝ) / 2 - c * b) / s) * c :=
      mul_lt_mul_of_pos_right hy.2 hc
    have hbound :
        -b * s + (((1 : ℝ) / 2 - c * b) / s) * c
          ≤ (1 : ℝ) / 2 := by
      field_simp [hspos.ne']
      ring_nf at hcircle ⊢
      nlinarith
    nlinarith

lemma descendingRightCapRegion_le_half_verticalSlice
    {c s b d : ℝ}
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hb0 : 0 ≤ b) (hspos : 0 < s)
    (hb_left : (c - s) / 2 ≤ b) (hb_right : b ≤ 1 / (2 * c))
    (hd : (((1 : ℝ) / 2 - c * b) / s) ≤ d) :
    (volume.prod volume).real (RegionBetween.descendingRightCapRegion c s b)
      ≤ volume.real (verticalSlice c s b d) / 2 := by
  have hc : 0 < c :=
    OneSquareScore.cos_pos_of_sin_nonneg_le_cos_sq_add_sq hs0 hsc hcircle
  have hcap :
      (volume.prod volume).real (RegionBetween.descendingRightCapRegion c s b)
        ≤ volume.real (RegionBetween.descendingRightBoundarySlice c s b) / 2 :=
    RegionBetween.descendingRightCapRegion_le_half_boundarySlice
      hs0 hsc hcircle hb0 hspos hb_right
  have hboundary_subset :
      RegionBetween.descendingRightBoundarySlice c s b
        ⊆ verticalSlice c s b d :=
    descendingRightBoundarySlice_subset_verticalSlice
      hc hspos hcircle hb0 hb_left hd
  have hboundary :
      volume.real (RegionBetween.descendingRightBoundarySlice c s b)
        ≤ volume.real (verticalSlice c s b d) :=
    measureReal_mono hboundary_subset
      (h₂ := verticalSlice_measure_ne_top c s b d)
  nlinarith

lemma topCapBoundarySlice_subset_horizontalSlice
    {c s b d : ℝ}
    (hc : 0 < c) (hspos : 0 < s)
    (hd_low : 1 / (2 * c) ≤ d)
    (hb : (((1 : ℝ) / 2 - s * d) / c) ≤ b) :
    RegionBetween.topCapBoundarySlice c s d
      ⊆ horizontalSlice c s b d := by
  intro x hx
  dsimp [RegionBetween.topCapBoundarySlice] at hx
  dsimp [horizontalSlice, closedAxesQuadrantSquare]
  have hleft_nonneg : 0 ≤ (d * c - (1 : ℝ) / 2) / s := by
    have hmul := mul_le_mul_of_nonneg_right hd_low hc.le
    have hcalc : (1 / (2 * c)) * c = (1 : ℝ) / 2 := by
      field_simp [hc.ne']
    have hnum : 0 ≤ d * c - (1 : ℝ) / 2 := by nlinarith [hmul, hcalc]
    exact div_nonneg hnum hspos.le
  have hd0 : 0 ≤ d := le_trans (by positivity) hd_low
  refine ⟨⟨lt_of_le_of_lt hleft_nonneg hx.1, lt_of_lt_of_le hx.2 hb⟩,
    le_of_lt (lt_of_le_of_lt hleft_nonneg hx.1), hd0, ?_, ?_⟩
  · have hxc :
        x * c < (((1 : ℝ) / 2 - s * d) / c) * c :=
      mul_lt_mul_of_pos_right hx.2 hc
    have hcalc : (((1 : ℝ) / 2 - s * d) / c) * c
        = (1 : ℝ) / 2 - s * d := by
      field_simp [hc.ne']
    nlinarith
  · have hxs :
        ((d * c - (1 : ℝ) / 2) / s) * s < x * s :=
      mul_lt_mul_of_pos_right hx.1 hspos
    have hcalc : ((d * c - (1 : ℝ) / 2) / s) * s
        = d * c - (1 : ℝ) / 2 := by
      field_simp [hspos.ne']
    nlinarith

lemma swappedTopCapRegion_subset_closedAxesQuadrantSquare
    {c s d : ℝ}
    (hc : 0 < c) (hspos : 0 < s)
    (hd_low : 1 / (2 * c) ≤ d) :
    swappedTopCapRegion c s d
      ⊆ closedAxesQuadrantSquare c s := by
  intro p hp
  rcases hp with ⟨hyd, hx⟩
  dsimp [closedAxesQuadrantSquare]
  have hleft_nonneg : 0 ≤ (p.2 * c - (1 : ℝ) / 2) / s := by
    have hyd_le : d ≤ p.2 := le_of_lt hyd.1
    have hmul₁ := mul_le_mul_of_nonneg_right hd_low hc.le
    have hmul₂ := mul_le_mul_of_nonneg_right hyd_le hc.le
    have hcalc : (1 / (2 * c)) * c = (1 : ℝ) / 2 := by
      field_simp [hc.ne']
    have hnum : 0 ≤ p.2 * c - (1 : ℝ) / 2 := by
      nlinarith [hmul₁, hmul₂, hcalc]
    exact div_nonneg hnum hspos.le
  refine ⟨le_of_lt (lt_of_le_of_lt hleft_nonneg hx.1), ?_, ?_, ?_⟩
  · have hd0 : 0 ≤ d := le_trans (by positivity) hd_low
    exact le_trans hd0 (le_of_lt hyd.1)
  · have hxc :
        p.1 * c < (((1 : ℝ) / 2 - s * p.2) / c) * c :=
      mul_lt_mul_of_pos_right hx.2 hc
    have hcalc : (((1 : ℝ) / 2 - s * p.2) / c) * c
        = (1 : ℝ) / 2 - s * p.2 := by
      field_simp [hc.ne']
    nlinarith
  · have hxs :
        ((p.2 * c - (1 : ℝ) / 2) / s) * s < p.1 * s :=
      mul_lt_mul_of_pos_right hx.1 hspos
    have hcalc : ((p.2 * c - (1 : ℝ) / 2) / s) * s
        = p.2 * c - (1 : ℝ) / 2 := by
      field_simp [hspos.ne']
    nlinarith

lemma topCapRegion_le_half_horizontalSlice
    {c s b d : ℝ}
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hd0 : 0 ≤ d) (hspos : 0 < s)
    (hd_low : 1 / (2 * c) ≤ d) (hd_top : d ≤ (c + s) / 2)
    (hb : (((1 : ℝ) / 2 - s * d) / c) ≤ b) :
    (volume.prod volume).real (RegionBetween.topCapRegion c s d)
      ≤ volume.real (horizontalSlice c s b d) / 2 := by
  have hc : 0 < c :=
    OneSquareScore.cos_pos_of_sin_nonneg_le_cos_sq_add_sq hs0 hsc hcircle
  have hcap :
      (volume.prod volume).real (RegionBetween.topCapRegion c s d)
        ≤ volume.real (RegionBetween.topCapBoundarySlice c s d) / 2 :=
    RegionBetween.topCapRegion_le_half_boundarySlice
      hs0 hsc hcircle hd0 hspos hd_top
  have hboundary_subset :
      RegionBetween.topCapBoundarySlice c s d
        ⊆ horizontalSlice c s b d :=
    topCapBoundarySlice_subset_horizontalSlice hc hspos hd_low hb
  have hboundary :
      volume.real (RegionBetween.topCapBoundarySlice c s d)
        ≤ volume.real (horizontalSlice c s b d) :=
    measureReal_mono hboundary_subset
      (h₂ := horizontalSlice_measure_ne_top c s b d)
  nlinarith

lemma leftPeakRegion_subset_middleCover
    {c s b d : ℝ}
    (hc : 0 < c) (hs0 : 0 ≤ s) (hspos : 0 < s)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hb_left : (c - s) / 2 ≤ b) :
    RegionBetween.leftVerticalClipRegion c s ((c - s) / 2)
      ⊆ middleCover c s b d := by
  intro p hp
  have hsq : p ∈ closedAxesQuadrantSquare c s :=
    leftVerticalClipRegion_subset_closedAxesQuadrantSquare
      hc hs0 hcircle (le_refl _) hp
  rcases hp with ⟨hxp, hy⟩
  have hpeak_right : (c - s) / 2 ≤ 1 / (2 * c) := by
    field_simp [hc.ne']
    nlinarith [mul_nonneg hc.le hs0, sq_nonneg s]
  by_cases hydlt : p.2 < d
  · have hclip : p ∈ clipRectangle b d :=
      ⟨⟨hxp.1, lt_of_lt_of_le hxp.2 hb_left⟩, ⟨hy.1, hydlt⟩⟩
    rw [middleCover]
    exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hsq, hclip⟩)))
  · have hydle : d ≤ p.2 := le_of_not_gt hydlt
    by_cases hyeq : p.2 = d
    · have hhline : p ∈ horizontalBoundarySegment d 0 (1 / (2 * c)) := by
        exact ⟨⟨le_of_lt hxp.1, le_trans (le_of_lt hxp.2) hpeak_right⟩, hyeq⟩
      rw [middleCover]
      exact Or.inr hhline
    · have hydgt : d < p.2 := lt_of_le_of_ne hydle (fun h => hyeq h.symm)
      have hsdiv_pos : 0 < s / c := div_pos hspos hc
      have hmul := mul_lt_mul_of_pos_left hxp.2 hsdiv_pos
      have hpeak_height :
          (1 / (2 * c)) + (s / c) * ((c - s) / 2) = (c + s) / 2 := by
        field_simp [hc.ne']
        ring_nf at hcircle ⊢
        nlinarith
      have hytop : p.2 < (c + s) / 2 := by
        nlinarith [hy.2, hmul, hpeak_height]
      have hleft_lt : (p.2 * c - (1 : ℝ) / 2) / s < p.1 := by
        have hyc :
            p.2 * c < ((1 / (2 * c)) + (s / c) * p.1) * c :=
          mul_lt_mul_of_pos_right hy.2 hc
        have hcalc :
            ((1 / (2 * c)) + (s / c) * p.1) * c
              = (1 : ℝ) / 2 + s * p.1 := by
          field_simp [hc.ne']
        field_simp [hspos.ne']
        nlinarith
      have hright_lt : p.1 < ((1 : ℝ) / 2 - s * p.2) / c := by
        field_simp [hc.ne']
        nlinarith [hsq.2.2.1]
      have htopcap : p ∈ swappedTopCapRegion c s d :=
        ⟨⟨hydgt, hytop⟩, ⟨hleft_lt, hright_lt⟩⟩
      rw [middleCover]
      exact Or.inl (Or.inl (Or.inr htopcap))

lemma rightPeakRegion_subset_middleCover
    {c s b d : ℝ}
    (hc : 0 < c) (hs0 : 0 ≤ s) (hsc : s ≤ c) (hspos : 0 < s)
    (hcircle : c ^ 2 + s ^ 2 = 1) :
    RegionBetween.descendingRightCapRegion c s ((c - s) / 2)
      ⊆ middleCover c s b d := by
  intro p hp
  have hpeak0 : 0 ≤ (c - s) / 2 := by nlinarith [hsc]
  have hsq : p ∈ closedAxesQuadrantSquare c s :=
    descendingRightCapRegion_subset_closedAxesQuadrantSquare
      hc hspos hcircle hpeak0 (le_refl _) hp
  rcases hp with ⟨hxp, hy⟩
  have hpeak_right : (c - s) / 2 ≤ 1 / (2 * c) := by
    field_simp [hc.ne']
    nlinarith [mul_nonneg hc.le hs0, sq_nonneg s]
  have hx_nonneg : 0 ≤ p.1 := le_trans hpeak0 (le_of_lt hxp.1)
  have hx_right : p.1 ≤ 1 / (2 * c) := le_of_lt hxp.2
  have hytop : p.2 < (c + s) / 2 := by
    have hright_top :
        (((1 : ℝ) / 2 - c * p.1) / s) < (c + s) / 2 := by
      field_simp [hspos.ne']
      ring_nf at hcircle ⊢
      nlinarith [hxp.1, hcircle]
    exact lt_trans hy.2 hright_top
  by_cases hxlt : p.1 < b
  · by_cases hydlt : p.2 < d
    · have hclip : p ∈ clipRectangle b d :=
        ⟨⟨lt_of_le_of_lt hpeak0 hxp.1, hxlt⟩, ⟨hy.1, hydlt⟩⟩
      rw [middleCover]
      exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hsq, hclip⟩)))
    · have hydle : d ≤ p.2 := le_of_not_gt hydlt
      by_cases hyeq : p.2 = d
      · have hhline : p ∈ horizontalBoundarySegment d 0 (1 / (2 * c)) := by
          exact ⟨⟨hx_nonneg, hx_right⟩, hyeq⟩
        rw [middleCover]
        exact Or.inr hhline
      · have hydgt : d < p.2 := lt_of_le_of_ne hydle (fun h => hyeq h.symm)
        have hleft_lt : (p.2 * c - (1 : ℝ) / 2) / s < p.1 := by
          field_simp [hspos.ne']
          nlinarith [hsq.2.2.2]
        have hright_lt : p.1 < ((1 : ℝ) / 2 - s * p.2) / c := by
          have hys :
              p.2 * s < (((1 : ℝ) / 2 - c * p.1) / s) * s :=
            mul_lt_mul_of_pos_right hy.2 hspos
          have hcalc : (((1 : ℝ) / 2 - c * p.1) / s) * s
              = (1 : ℝ) / 2 - c * p.1 := by
            field_simp [hspos.ne']
          field_simp [hc.ne']
          nlinarith
        have htopcap : p ∈ swappedTopCapRegion c s d :=
          ⟨⟨hydgt, hytop⟩, ⟨hleft_lt, hright_lt⟩⟩
        rw [middleCover]
        exact Or.inl (Or.inl (Or.inr htopcap))
  · have hxle : b ≤ p.1 := le_of_not_gt hxlt
    by_cases hxeq : p.1 = b
    · have hvline : p ∈ verticalBoundarySegment b 0 ((c + s) / 2) := by
        exact ⟨hxeq, ⟨le_of_lt hy.1, le_of_lt hytop⟩⟩
      rw [middleCover]
      exact Or.inl (Or.inr hvline)
    · have hxgt : b < p.1 := lt_of_le_of_ne hxle (fun h => hxeq h.symm)
      have hrightcap : p ∈ RegionBetween.descendingRightCapRegion c s b :=
        ⟨⟨hxgt, hxp.2⟩, hy⟩
      rw [middleCover]
      exact Or.inl (Or.inl (Or.inl (Or.inr hrightcap)))

lemma leftPeak_disjoint_rightPeak (c s : ℝ) :
    Disjoint
      (RegionBetween.leftVerticalClipRegion c s ((c - s) / 2))
      (RegionBetween.descendingRightCapRegion c s ((c - s) / 2)) := by
  rw [disjoint_left]
  intro p hleft hright
  exact (not_lt_of_ge (le_of_lt hright.1.1)) hleft.1.2

lemma leftPeakRegion_subset_clipRectangle
    {c s : ℝ}
    (hc : 0 < c) (hspos : 0 < s) (hcircle : c ^ 2 + s ^ 2 = 1) :
    RegionBetween.leftVerticalClipRegion c s ((c - s) / 2)
      ⊆ clipRectangle ((c - s) / 2) ((c + s) / 2) := by
  intro p hp
  rcases hp with ⟨hxp, hy⟩
  refine ⟨hxp, hy.1, ?_⟩
  have hsdiv_pos : 0 < s / c := div_pos hspos hc
  have hmul := mul_lt_mul_of_pos_left hxp.2 hsdiv_pos
  have hpeak_height :
      (1 / (2 * c)) + (s / c) * ((c - s) / 2) = (c + s) / 2 := by
    field_simp [hc.ne']
    ring_nf at hcircle ⊢
    nlinarith
  nlinarith [hy.2, hmul, hpeak_height]

lemma rightPeakRegion_subset_clipRectangle
    {c s : ℝ}
    (hc : 0 < c) (hsc : s ≤ c) (hspos : 0 < s)
    (hcircle : c ^ 2 + s ^ 2 = 1) :
    RegionBetween.descendingRightCapRegion c s ((c - s) / 2)
      ⊆ clipRectangle (1 / (2 * c)) ((c + s) / 2) := by
  intro p hp
  rcases hp with ⟨hxp, hy⟩
  have hpeak0 : 0 ≤ (c - s) / 2 := by nlinarith [hsc]
  refine ⟨⟨lt_of_le_of_lt hpeak0 hxp.1, hxp.2⟩, hy.1, ?_⟩
  have hright_top :
      (((1 : ℝ) / 2 - c * p.1) / s) < (c + s) / 2 := by
    field_simp [hspos.ne']
    ring_nf at hcircle ⊢
    nlinarith [hxp.1, hcircle]
  exact lt_trans hy.2 hright_top

lemma leftPeakRegion_measure_ne_top
    {c s : ℝ}
    (hc : 0 < c) (hspos : 0 < s) (hcircle : c ^ 2 + s ^ 2 = 1) :
    volume.prod volume
        (RegionBetween.leftVerticalClipRegion c s ((c - s) / 2)) ≠ ∞ :=
  measure_ne_top_of_subset
    (leftPeakRegion_subset_clipRectangle hc hspos hcircle)
    (clipRectangle_measure_ne_top ((c - s) / 2) ((c + s) / 2))

lemma rightPeakRegion_measure_ne_top
    {c s : ℝ}
    (hc : 0 < c) (hsc : s ≤ c) (hspos : 0 < s)
    (hcircle : c ^ 2 + s ^ 2 = 1) :
    volume.prod volume
        (RegionBetween.descendingRightCapRegion c s ((c - s) / 2)) ≠ ∞ :=
  measure_ne_top_of_subset
    (rightPeakRegion_subset_clipRectangle hc hsc hspos hcircle)
    (clipRectangle_measure_ne_top (1 / (2 * c)) ((c + s) / 2))

lemma peakUnion_measureReal_eq_quarter
    {c s : ℝ}
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hspos : 0 < s) :
    (volume.prod volume).real
        (RegionBetween.leftVerticalClipRegion c s ((c - s) / 2)
          ∪ RegionBetween.descendingRightCapRegion c s ((c - s) / 2))
      =
    (1 : ℝ) / 4 := by
  have hc : 0 < c :=
    OneSquareScore.cos_pos_of_sin_nonneg_le_cos_sq_add_sq hs0 hsc hcircle
  rw [measureReal_union
    (leftPeak_disjoint_rightPeak c s)
    (measurableSet_descendingRightCapRegion c s ((c - s) / 2))
    (h₁ := leftPeakRegion_measure_ne_top hc hspos hcircle)
    (h₂ := rightPeakRegion_measure_ne_top hc hsc hspos hcircle)]
  exact RegionBetween.peakLeftArea_add_peakRightCapArea hs0 hsc hcircle hspos

lemma middleCover_measureReal_le_score_terms_high
    {c s b d : ℝ}
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hb0 : 0 ≤ b) (hd0 : 0 ≤ d) (hspos : 0 < s)
    (hb_left : (c - s) / 2 ≤ b) (hb_right : b ≤ 1 / (2 * c))
    (hd_right : (((1 : ℝ) / 2 - c * b) / s) ≤ d)
    (hd_low : 1 / (2 * c) ≤ d) (hd_top : d ≤ (c + s) / 2)
    (hb_top : (((1 : ℝ) / 2 - s * d) / c) ≤ b) :
    (volume.prod volume).real (middleCover c s b d)
      ≤
    (volume.prod volume).real
        (closedAxesQuadrantSquare c s ∩ clipRectangle b d)
      + volume.real (verticalSlice c s b d) / 2
      + volume.real (horizontalSlice c s b d) / 2 := by
  let μ : Measure Point := volume.prod volume
  let A : Set Point := closedAxesQuadrantSquare c s ∩ clipRectangle b d
  let B : Set Point := RegionBetween.descendingRightCapRegion c s b
  let C : Set Point := swappedTopCapRegion c s d
  let D : Set Point := verticalBoundarySegment b 0 ((c + s) / 2)
  let E : Set Point := horizontalBoundarySegment d 0 (1 / (2 * c))
  have hB :
      μ.real B ≤ volume.real (verticalSlice c s b d) / 2 := by
    dsimp [μ, B]
    exact descendingRightCapRegion_le_half_verticalSlice
      hs0 hsc hcircle hb0 hspos hb_left hb_right hd_right
  have hC :
      μ.real C ≤ volume.real (horizontalSlice c s b d) / 2 := by
    dsimp [μ, C]
    rw [topCapRegion_swap_measureReal]
    exact topCapRegion_le_half_horizontalSlice
      hs0 hsc hcircle hd0 hspos hd_low hd_top hb_top
  have hD : μ.real D = 0 := by
    dsimp [μ, D]
    exact verticalBoundarySegment_measureReal_zero b 0 ((c + s) / 2)
  have hE : μ.real E = 0 := by
    dsimp [μ, E]
    exact horizontalBoundarySegment_measureReal_zero d 0 (1 / (2 * c))
  have h₁ : μ.real ((((A ∪ B) ∪ C) ∪ D) ∪ E)
      ≤ μ.real (((A ∪ B) ∪ C) ∪ D) + μ.real E :=
    measureReal_union_le _ _
  have h₂ : μ.real (((A ∪ B) ∪ C) ∪ D)
      ≤ μ.real ((A ∪ B) ∪ C) + μ.real D :=
    measureReal_union_le _ _
  have h₃ : μ.real ((A ∪ B) ∪ C)
      ≤ μ.real (A ∪ B) + μ.real C :=
    measureReal_union_le _ _
  have h₄ : μ.real (A ∪ B)
      ≤ μ.real A + μ.real B :=
    measureReal_union_le _ _
  unfold middleCover
  change μ.real ((((A ∪ B) ∪ C) ∪ D) ∪ E)
      ≤ μ.real A + volume.real (verticalSlice c s b d) / 2
        + volume.real (horizontalSlice c s b d) / 2
  nlinarith

lemma middleCover_subset_boundingBox_high
    {c s b d : ℝ}
    (hc : 0 < c) (hs0 : 0 ≤ s) (hspos : 0 < s)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hb0 : 0 ≤ b) (hb_left : (c - s) / 2 ≤ b)
    (hb_right : b ≤ 1 / (2 * c))
    (hd0 : 0 ≤ d) (hd_low : 1 / (2 * c) ≤ d) (hd_top : d ≤ (c + s) / 2) :
    middleCover c s b d
      ⊆ Icc (0 : ℝ) (1 / (2 * c)) ×ˢ Icc (0 : ℝ) ((c + s) / 2) := by
  intro p hp
  rw [middleCover] at hp
  rcases hp with ((((hA | hB) | hC) | hD) | hE)
  · exact ⟨⟨hA.1.1, le_trans (le_of_lt hA.2.1.2) hb_right⟩,
      ⟨hA.1.2.1, le_trans (le_of_lt hA.2.2.2) hd_top⟩⟩
  · rcases hB with ⟨hxb, hy⟩
    have hytop : p.2 < (c + s) / 2 := by
      have hright_top :
          (((1 : ℝ) / 2 - c * p.1) / s) < (c + s) / 2 := by
        field_simp [hspos.ne']
        ring_nf at hcircle ⊢
        nlinarith [hxb.1, hb_left, hcircle]
      exact lt_trans hy.2 hright_top
    exact ⟨⟨le_of_lt (lt_of_le_of_lt hb0 hxb.1), le_of_lt hxb.2⟩,
      ⟨le_of_lt hy.1, le_of_lt hytop⟩⟩
  · have hCsq : p ∈ closedAxesQuadrantSquare c s :=
      swappedTopCapRegion_subset_closedAxesQuadrantSquare hc hspos hd_low hC
    rcases hC with ⟨hyd, hx⟩
    have hxright : p.1 < 1 / (2 * c) := by
      have hxc :
          p.1 * c < (((1 : ℝ) / 2 - s * p.2) / c) * c :=
        mul_lt_mul_of_pos_right hx.2 hc
      have hcalc : (((1 : ℝ) / 2 - s * p.2) / c) * c
          = (1 : ℝ) / 2 - s * p.2 := by
        field_simp [hc.ne']
      have hnonneg : 0 ≤ s * p.2 := mul_nonneg hs0 hCsq.2.1
      field_simp [hc.ne']
      nlinarith
    exact ⟨⟨hCsq.1, le_of_lt hxright⟩,
      ⟨hCsq.2.1, le_of_lt hyd.2⟩⟩
  · have hpx : p.1 = b := by
      simpa [verticalBoundarySegment] using hD.1
    exact ⟨⟨by rw [hpx]; exact hb0, by rw [hpx]; exact hb_right⟩, hD.2⟩
  · have hpy : p.2 = d := by
      simpa [horizontalBoundarySegment] using hE.2
    exact ⟨hE.1, ⟨by rw [hpy]; exact hd0, by rw [hpy]; exact hd_top⟩⟩

lemma middleCover_measure_ne_top_high
    {c s b d : ℝ}
    (hc : 0 < c) (hs0 : 0 ≤ s) (hspos : 0 < s)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hb0 : 0 ≤ b) (hb_left : (c - s) / 2 ≤ b)
    (hb_right : b ≤ 1 / (2 * c))
    (hd0 : 0 ≤ d) (hd_low : 1 / (2 * c) ≤ d) (hd_top : d ≤ (c + s) / 2) :
    volume.prod volume (middleCover c s b d) ≠ ∞ :=
  measure_ne_top_of_subset
    (middleCover_subset_boundingBox_high
      hc hs0 hspos hcircle hb0 hb_left hb_right hd0 hd_low hd_top)
    (by
      rw [← Measure.volume_eq_prod ℝ ℝ]
      exact (isCompact_Icc.prod isCompact_Icc).measure_ne_top)

lemma quadrantScore_ge_quarter_middle_high
    {c s b d : ℝ}
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hb0 : 0 ≤ b) (hd0 : 0 ≤ d) (hspos : 0 < s)
    (hb_left : (c - s) / 2 ≤ b) (hb_right : b ≤ 1 / (2 * c))
    (hd_right : (((1 : ℝ) / 2 - c * b) / s) ≤ d)
    (hd_low : 1 / (2 * c) ≤ d) (hd_top : d ≤ (c + s) / 2)
    (hb_top : (((1 : ℝ) / 2 - s * d) / c) ≤ b) :
    (1 : ℝ) / 4 ≤ quadrantScore c s b d := by
  have hc : 0 < c :=
    OneSquareScore.cos_pos_of_sin_nonneg_le_cos_sq_add_sq hs0 hsc hcircle
  let L : Set Point := RegionBetween.leftVerticalClipRegion c s ((c - s) / 2)
  let R : Set Point := RegionBetween.descendingRightCapRegion c s ((c - s) / 2)
  have hpeak_subset : L ∪ R ⊆ middleCover c s b d := by
    exact union_subset
      (leftPeakRegion_subset_middleCover hc hs0 hspos hcircle hb_left)
      (rightPeakRegion_subset_middleCover hc hs0 hsc hspos hcircle)
  have hmiddle_finite :
      volume.prod volume (middleCover c s b d) ≠ ∞ :=
    middleCover_measure_ne_top_high
      hc hs0 hspos hcircle hb0 hb_left hb_right hd0 hd_low hd_top
  have hpeak_le_middle :
      (1 : ℝ) / 4 ≤
        (volume.prod volume).real (middleCover c s b d) := by
    rw [← peakUnion_measureReal_eq_quarter hs0 hsc hcircle hspos]
    exact measureReal_mono hpeak_subset hmiddle_finite
  have hmiddle_le_score :
      (volume.prod volume).real (middleCover c s b d)
        ≤
      (volume.prod volume).real
          (closedAxesQuadrantSquare c s ∩ clipRectangle b d)
        + volume.real (verticalSlice c s b d) / 2
        + volume.real (horizontalSlice c s b d) / 2 :=
    middleCover_measureReal_le_score_terms_high
      hs0 hsc hcircle hb0 hd0 hspos hb_left hb_right
      hd_right hd_low hd_top hb_top
  have hcorner : 0 ≤ cornerIndicator c s b d / 4 := by
    unfold cornerIndicator
    split <;> positivity
  unfold quadrantScore
  nlinarith

lemma quadrant_axis_intercept_le_top
    {c s : ℝ} (hc : 0 < c) (hs0 : 0 ≤ s) (hsc : s ≤ c)
    (hcircle : c ^ 2 + s ^ 2 = 1) :
    1 / (2 * c) ≤ (c + s) / 2 := by
  field_simp [hc.ne']
  have hs2_le_cs : s ^ 2 ≤ c * s := by
    simpa [pow_two, mul_comm, mul_left_comm, mul_assoc] using
      mul_le_mul_of_nonneg_right hsc hs0
  nlinarith

lemma swappedLowHorizontalClipRegion_subset_lowMiddleCover
    {c s b d : ℝ}
    (hc : 0 < c) (hs0 : 0 ≤ s) (hsc : s ≤ c) (hspos : 0 < s)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hd : d ≤ 1 / (2 * c)) :
    swappedLowHorizontalClipRegion c s d
      ⊆ lowMiddleCover c s b d := by
  intro p hp
  have hsq : p ∈ closedAxesQuadrantSquare c s :=
    swappedLowHorizontalClipRegion_subset_closedAxesQuadrantSquare
      hc hs0 hd hp
  rcases hp with ⟨hyd, hx⟩
  by_cases hxlt : p.1 < b
  · have hclip : p ∈ clipRectangle b d :=
      ⟨⟨hx.1, hxlt⟩, hyd⟩
    rw [lowMiddleCover]
    exact Or.inl (Or.inl ⟨hsq, hclip⟩)
  · have hxle : b ≤ p.1 := le_of_not_gt hxlt
    by_cases hxeq : p.1 = b
    · have htop : p.2 ≤ (c + s) / 2 := by
        have hr_top : 1 / (2 * c) ≤ (c + s) / 2 :=
          quadrant_axis_intercept_le_top hc hs0 hsc hcircle
        exact le_trans (le_trans (le_of_lt hyd.2) hd) hr_top
      have hvline : p ∈ verticalBoundarySegment b 0 ((c + s) / 2) :=
        ⟨hxeq, ⟨le_of_lt hyd.1, htop⟩⟩
      rw [lowMiddleCover]
      exact Or.inr hvline
    · have hxgt : b < p.1 := lt_of_le_of_ne hxle (fun h => hxeq h.symm)
      have hxright : p.1 < 1 / (2 * c) := by
        have hsdiv_nonneg : 0 ≤ s / c := div_nonneg hs0 hc.le
        have hy0 : 0 ≤ p.2 := le_of_lt hyd.1
        have hwidth_le : (1 / (2 * c)) - (s / c) * p.2 ≤ 1 / (2 * c) := by
          nlinarith [mul_nonneg hsdiv_nonneg hy0]
        exact lt_of_lt_of_le hx.2 hwidth_le
      have hheight : p.2 < ((1 : ℝ) / 2 - c * p.1) / s := by
        have hxc :
            p.1 * c < ((1 / (2 * c)) - (s / c) * p.2) * c :=
          mul_lt_mul_of_pos_right hx.2 hc
        have hcalc :
            ((1 / (2 * c)) - (s / c) * p.2) * c
              = (1 : ℝ) / 2 - s * p.2 := by
          field_simp [hc.ne']
        field_simp [hspos.ne']
        nlinarith
      have hrightcap : p ∈ RegionBetween.descendingRightCapRegion c s b :=
        ⟨⟨hxgt, hxright⟩, ⟨hyd.1, hheight⟩⟩
      rw [lowMiddleCover]
      exact Or.inl (Or.inr hrightcap)

lemma lowMiddleCover_measureReal_le_score_terms
    {c s b d : ℝ}
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hb0 : 0 ≤ b) (hspos : 0 < s)
    (hb_left : (c - s) / 2 ≤ b) (hb_right : b ≤ 1 / (2 * c))
    (hd_right : (((1 : ℝ) / 2 - c * b) / s) ≤ d) :
    (volume.prod volume).real (lowMiddleCover c s b d)
      ≤
    (volume.prod volume).real
        (closedAxesQuadrantSquare c s ∩ clipRectangle b d)
      + volume.real (verticalSlice c s b d) / 2 := by
  let μ : Measure Point := volume.prod volume
  let A : Set Point := closedAxesQuadrantSquare c s ∩ clipRectangle b d
  let B : Set Point := RegionBetween.descendingRightCapRegion c s b
  let D : Set Point := verticalBoundarySegment b 0 ((c + s) / 2)
  have hB :
      μ.real B ≤ volume.real (verticalSlice c s b d) / 2 := by
    dsimp [μ, B]
    exact descendingRightCapRegion_le_half_verticalSlice
      hs0 hsc hcircle hb0 hspos hb_left hb_right hd_right
  have hD : μ.real D = 0 := by
    dsimp [μ, D]
    exact verticalBoundarySegment_measureReal_zero b 0 ((c + s) / 2)
  have h₁ : μ.real ((A ∪ B) ∪ D) ≤ μ.real (A ∪ B) + μ.real D :=
    measureReal_union_le _ _
  have h₂ : μ.real (A ∪ B) ≤ μ.real A + μ.real B :=
    measureReal_union_le _ _
  unfold lowMiddleCover
  change μ.real ((A ∪ B) ∪ D)
      ≤ μ.real A + volume.real (verticalSlice c s b d) / 2
  nlinarith

lemma lowMiddleCover_subset_boundingBox
    {c s b d : ℝ}
    (hc : 0 < c) (hs0 : 0 ≤ s) (hsc : s ≤ c) (hspos : 0 < s)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hb0 : 0 ≤ b) (hb_left : (c - s) / 2 ≤ b)
    (hb_right : b ≤ 1 / (2 * c)) (hd : d ≤ 1 / (2 * c)) :
    lowMiddleCover c s b d
      ⊆ Icc (0 : ℝ) (1 / (2 * c)) ×ˢ Icc (0 : ℝ) ((c + s) / 2) := by
  intro p hp
  rw [lowMiddleCover] at hp
  rcases hp with ((hA | hB) | hD)
  · have hr_top : 1 / (2 * c) ≤ (c + s) / 2 :=
      quadrant_axis_intercept_le_top hc hs0 hsc hcircle
    exact ⟨⟨hA.1.1, le_trans (le_of_lt hA.2.1.2) hb_right⟩,
      ⟨hA.1.2.1, le_trans (le_trans (le_of_lt hA.2.2.2) hd) hr_top⟩⟩
  · rcases hB with ⟨hxb, hy⟩
    have hytop : p.2 < (c + s) / 2 := by
      have hright_top :
          (((1 : ℝ) / 2 - c * p.1) / s) < (c + s) / 2 := by
        field_simp [hspos.ne']
        ring_nf at hcircle ⊢
        nlinarith [hxb.1, hb_left, hcircle]
      exact lt_trans hy.2 hright_top
    exact ⟨⟨le_of_lt (lt_of_le_of_lt hb0 hxb.1), le_of_lt hxb.2⟩,
      ⟨le_of_lt hy.1, le_of_lt hytop⟩⟩
  · have hpx : p.1 = b := by
      simpa [verticalBoundarySegment] using hD.1
    exact ⟨⟨by rw [hpx]; exact hb0, by rw [hpx]; exact hb_right⟩, hD.2⟩

lemma lowMiddleCover_measure_ne_top
    {c s b d : ℝ}
    (hc : 0 < c) (hs0 : 0 ≤ s) (hsc : s ≤ c) (hspos : 0 < s)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hb0 : 0 ≤ b) (hb_left : (c - s) / 2 ≤ b)
    (hb_right : b ≤ 1 / (2 * c)) (hd : d ≤ 1 / (2 * c)) :
    volume.prod volume (lowMiddleCover c s b d) ≠ ∞ :=
  measure_ne_top_of_subset
    (lowMiddleCover_subset_boundingBox
      hc hs0 hsc hspos hcircle hb0 hb_left hb_right hd)
    (by
      rw [← Measure.volume_eq_prod ℝ ℝ]
      exact (isCompact_Icc.prod isCompact_Icc).measure_ne_top)

lemma width_le_of_rightHeight_le
    {c s b d : ℝ}
    (hc : 0 < c) (hspos : 0 < s)
    (hd_right : (((1 : ℝ) / 2 - c * b) / s) ≤ d) :
    (1 / (2 * c)) - (s / c) * d ≤ b := by
  have hmul := mul_le_mul_of_nonneg_right hd_right hspos.le
  have hcalc : (((1 : ℝ) / 2 - c * b) / s) * s
      = (1 : ℝ) / 2 - c * b := by
    field_simp [hspos.ne']
  have hdc : (1 : ℝ) / 2 - c * b ≤ d * s := by
    nlinarith [hmul, hcalc]
  field_simp [hc.ne']
  nlinarith

lemma quadrantScore_ge_quarter_middle_low
    {c s b d : ℝ}
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hb0 : 0 ≤ b) (hd0 : 0 ≤ d) (hspos : 0 < s)
    (hb_left : (c - s) / 2 ≤ b) (hb_right : b ≤ 1 / (2 * c))
    (hd_right : (((1 : ℝ) / 2 - c * b) / s) ≤ d)
    (hd : d ≤ 1 / (2 * c)) :
    (1 : ℝ) / 4 ≤ quadrantScore c s b d := by
  have hc : 0 < c :=
    OneSquareScore.cos_pos_of_sin_nonneg_le_cos_sq_add_sq hs0 hsc hcircle
  have hwidth :
      (1 / (2 * c)) - (s / c) * d ≤ b :=
    width_le_of_rightHeight_le hc hspos hd_right
  have hlow_ge :
      (1 : ℝ) / 4 ≤ RegionBetween.lowHorizontalMeasureScore c s d :=
    RegionBetween.lowHorizontalMeasureScore_ge_quarter
      hs0 hsc hcircle hd0 hd
  have harea :
      (volume.prod volume).real (RegionBetween.lowHorizontalClipRegion c s d)
        ≤ (volume.prod volume).real (lowMiddleCover c s b d) := by
    rw [← lowHorizontalClipRegion_swap_measureReal c s d]
    exact measureReal_mono
      (swappedLowHorizontalClipRegion_subset_lowMiddleCover
        hc hs0 hsc hspos hcircle hd)
      (lowMiddleCover_measure_ne_top
        hc hs0 hsc hspos hcircle hb0 hb_left hb_right hd)
  have hcover :
      (volume.prod volume).real (lowMiddleCover c s b d)
        ≤
      (volume.prod volume).real
          (closedAxesQuadrantSquare c s ∩ clipRectangle b d)
        + volume.real (verticalSlice c s b d) / 2 :=
    lowMiddleCover_measureReal_le_score_terms
      hs0 hsc hcircle hb0 hspos hb_left hb_right hd_right
  have hboundary_subset :
      RegionBetween.lowHorizontalBoundarySlice c s d
        ⊆ horizontalSlice c s b d :=
    lowHorizontalBoundarySlice_subset_horizontalSlice_of_width
      hc hs0 hd0 hwidth hd (Or.inr hspos)
  have hboundary :
      volume.real (RegionBetween.lowHorizontalBoundarySlice c s d)
        ≤ volume.real (horizontalSlice c s b d) :=
    measureReal_mono hboundary_subset
      (h₂ := horizontalSlice_measure_ne_top c s b d)
  have hcorner : 0 ≤ cornerIndicator c s b d / 4 := by
    unfold cornerIndicator
    split <;> positivity
  unfold RegionBetween.lowHorizontalMeasureScore at hlow_ge
  unfold quadrantScore
  nlinarith

lemma leftPeakRegion_subset_lowMiddleCover_of_top
    {c s b d : ℝ}
    (hc : 0 < c) (hs0 : 0 ≤ s) (hspos : 0 < s)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hb_left : (c - s) / 2 ≤ b) (hd_top : (c + s) / 2 ≤ d) :
    RegionBetween.leftVerticalClipRegion c s ((c - s) / 2)
      ⊆ lowMiddleCover c s b d := by
  intro p hp
  have hsq : p ∈ closedAxesQuadrantSquare c s :=
    leftVerticalClipRegion_subset_closedAxesQuadrantSquare
      hc hs0 hcircle (le_refl _) hp
  have hpeak_clip :
      p ∈ clipRectangle ((c - s) / 2) ((c + s) / 2) :=
    leftPeakRegion_subset_clipRectangle hc hspos hcircle hp
  have hclip : p ∈ clipRectangle b d := by
    exact ⟨⟨hpeak_clip.1.1, lt_of_lt_of_le hpeak_clip.1.2 hb_left⟩,
      ⟨hpeak_clip.2.1, lt_of_lt_of_le hpeak_clip.2.2 hd_top⟩⟩
  rw [lowMiddleCover]
  exact Or.inl (Or.inl ⟨hsq, hclip⟩)

lemma rightPeakRegion_subset_lowMiddleCover_of_top
    {c s b d : ℝ}
    (hc : 0 < c) (hsc : s ≤ c) (hspos : 0 < s)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hd_top : (c + s) / 2 ≤ d) :
    RegionBetween.descendingRightCapRegion c s ((c - s) / 2)
      ⊆ lowMiddleCover c s b d := by
  intro p hp
  have hpeak0 : 0 ≤ (c - s) / 2 := by nlinarith [hsc]
  have hsq : p ∈ closedAxesQuadrantSquare c s :=
    descendingRightCapRegion_subset_closedAxesQuadrantSquare
      hc hspos hcircle hpeak0 (le_refl _) hp
  have hpeak_clip :
      p ∈ clipRectangle (1 / (2 * c)) ((c + s) / 2) :=
    rightPeakRegion_subset_clipRectangle hc hsc hspos hcircle hp
  rcases hp with ⟨hxp, hy⟩
  by_cases hxlt : p.1 < b
  · have hclip : p ∈ clipRectangle b d :=
      ⟨⟨hpeak_clip.1.1, hxlt⟩,
        ⟨hpeak_clip.2.1, lt_of_lt_of_le hpeak_clip.2.2 hd_top⟩⟩
    rw [lowMiddleCover]
    exact Or.inl (Or.inl ⟨hsq, hclip⟩)
  · have hxle : b ≤ p.1 := le_of_not_gt hxlt
    by_cases hxeq : p.1 = b
    · have hvline : p ∈ verticalBoundarySegment b 0 ((c + s) / 2) :=
        ⟨hxeq, ⟨le_of_lt hpeak_clip.2.1, le_of_lt hpeak_clip.2.2⟩⟩
      rw [lowMiddleCover]
      exact Or.inr hvline
    · have hxgt : b < p.1 := lt_of_le_of_ne hxle (fun h => hxeq h.symm)
      have hrightcap : p ∈ RegionBetween.descendingRightCapRegion c s b :=
        ⟨⟨hxgt, hxp.2⟩, hy⟩
      rw [lowMiddleCover]
      exact Or.inl (Or.inr hrightcap)

lemma lowMiddleCover_subset_boundingBox_top
    {c s b d : ℝ}
    (hc : 0 < c) (hspos : 0 < s)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hb0 : 0 ≤ b) (hb_left : (c - s) / 2 ≤ b)
    (hb_right : b ≤ 1 / (2 * c)) (hd_top : (c + s) / 2 ≤ d) :
    lowMiddleCover c s b d
      ⊆ Icc (0 : ℝ) (1 / (2 * c)) ×ˢ Icc (0 : ℝ) d := by
  intro p hp
  rw [lowMiddleCover] at hp
  rcases hp with ((hA | hB) | hD)
  · exact ⟨⟨hA.1.1, le_trans (le_of_lt hA.2.1.2) hb_right⟩,
      ⟨hA.1.2.1, le_of_lt hA.2.2.2⟩⟩
  · rcases hB with ⟨hxb, hy⟩
    have hytop : p.2 < (c + s) / 2 := by
      have hright_top :
          (((1 : ℝ) / 2 - c * p.1) / s) < (c + s) / 2 := by
        field_simp [hspos.ne']
        ring_nf at hcircle ⊢
        nlinarith [hxb.1, hb_left, hcircle]
      exact lt_trans hy.2 hright_top
    exact ⟨⟨le_of_lt (lt_of_le_of_lt hb0 hxb.1), le_of_lt hxb.2⟩,
      ⟨le_of_lt hy.1, le_trans (le_of_lt hytop) hd_top⟩⟩
  · have hpx : p.1 = b := by
      simpa [verticalBoundarySegment] using hD.1
    exact ⟨⟨by rw [hpx]; exact hb0, by rw [hpx]; exact hb_right⟩,
      ⟨hD.2.1, le_trans hD.2.2 hd_top⟩⟩

lemma lowMiddleCover_measure_ne_top_top
    {c s b d : ℝ}
    (hc : 0 < c) (hspos : 0 < s)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hb0 : 0 ≤ b) (hb_left : (c - s) / 2 ≤ b)
    (hb_right : b ≤ 1 / (2 * c)) (hd_top : (c + s) / 2 ≤ d) :
    volume.prod volume (lowMiddleCover c s b d) ≠ ∞ :=
  measure_ne_top_of_subset
    (lowMiddleCover_subset_boundingBox_top
      hc hspos hcircle hb0 hb_left hb_right hd_top)
    (by
      rw [← Measure.volume_eq_prod ℝ ℝ]
      exact (isCompact_Icc.prod isCompact_Icc).measure_ne_top)

lemma quadrantScore_ge_quarter_middle_above_top
    {c s b d : ℝ}
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hb0 : 0 ≤ b) (hspos : 0 < s)
    (hb_left : (c - s) / 2 ≤ b) (hb_right : b ≤ 1 / (2 * c))
    (hd_right : (((1 : ℝ) / 2 - c * b) / s) ≤ d)
    (hd_top : (c + s) / 2 ≤ d) :
    (1 : ℝ) / 4 ≤ quadrantScore c s b d := by
  have hc : 0 < c :=
    OneSquareScore.cos_pos_of_sin_nonneg_le_cos_sq_add_sq hs0 hsc hcircle
  let L : Set Point := RegionBetween.leftVerticalClipRegion c s ((c - s) / 2)
  let R : Set Point := RegionBetween.descendingRightCapRegion c s ((c - s) / 2)
  have hpeak_subset : L ∪ R ⊆ lowMiddleCover c s b d := by
    exact union_subset
      (leftPeakRegion_subset_lowMiddleCover_of_top
        hc hs0 hspos hcircle hb_left hd_top)
      (rightPeakRegion_subset_lowMiddleCover_of_top
        hc hsc hspos hcircle hd_top)
  have hcover_finite :
      volume.prod volume (lowMiddleCover c s b d) ≠ ∞ :=
    lowMiddleCover_measure_ne_top_top
      hc hspos hcircle hb0 hb_left hb_right hd_top
  have hpeak_le_cover :
      (1 : ℝ) / 4 ≤
        (volume.prod volume).real (lowMiddleCover c s b d) := by
    rw [← peakUnion_measureReal_eq_quarter hs0 hsc hcircle hspos]
    exact measureReal_mono hpeak_subset hcover_finite
  have hcover_le_score :
      (volume.prod volume).real (lowMiddleCover c s b d)
        ≤
      (volume.prod volume).real
          (closedAxesQuadrantSquare c s ∩ clipRectangle b d)
        + volume.real (verticalSlice c s b d) / 2 :=
    lowMiddleCover_measureReal_le_score_terms
      hs0 hsc hcircle hb0 hspos hb_left hb_right hd_right
  have hhorizontal : 0 ≤ volume.real (horizontalSlice c s b d) / 2 := by
    positivity
  have hcorner : 0 ≤ cornerIndicator c s b d / 4 := by
    unfold cornerIndicator
    split <;> positivity
  unfold quadrantScore
  nlinarith

lemma topBoundaryWidth_le_of_right_bound
    {c s b d : ℝ}
    (hc : 0 < c) (hs0 : 0 ≤ s) (hd0 : 0 ≤ d)
    (hb_right : 1 / (2 * c) ≤ b) :
    (((1 : ℝ) / 2 - s * d) / c) ≤ b := by
  have hmul := mul_le_mul_of_nonneg_right hb_right hc.le
  have hcalc : (1 / (2 * c)) * c = (1 : ℝ) / 2 := by
    field_simp [hc.ne']
  have hsd : 0 ≤ s * d := mul_nonneg hs0 hd0
  field_simp [hc.ne']
  nlinarith [hmul, hcalc, hsd]

lemma leftPeakRegion_subset_topCover
    {c s b d : ℝ}
    (hc : 0 < c) (hs0 : 0 ≤ s) (hspos : 0 < s)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hb_right : 1 / (2 * c) ≤ b) :
    RegionBetween.leftVerticalClipRegion c s ((c - s) / 2)
      ⊆ topCover c s b d := by
  intro p hp
  have hsq : p ∈ closedAxesQuadrantSquare c s :=
    leftVerticalClipRegion_subset_closedAxesQuadrantSquare
      hc hs0 hcircle (le_refl _) hp
  have hpeak_clip :
      p ∈ clipRectangle ((c - s) / 2) ((c + s) / 2) :=
    leftPeakRegion_subset_clipRectangle hc hspos hcircle hp
  rcases hp with ⟨hxp, hy⟩
  have hleft_right : (c - s) / 2 ≤ 1 / (2 * c) := by
    field_simp [hc.ne']
    nlinarith [mul_nonneg hc.le hs0, sq_nonneg s]
  by_cases hydlt : p.2 < d
  · have hclip : p ∈ clipRectangle b d :=
      ⟨⟨hpeak_clip.1.1,
          lt_of_lt_of_le hpeak_clip.1.2 (le_trans hleft_right hb_right)⟩,
        ⟨hpeak_clip.2.1, hydlt⟩⟩
    rw [topCover]
    exact Or.inl (Or.inl ⟨hsq, hclip⟩)
  · have hydle : d ≤ p.2 := le_of_not_gt hydlt
    by_cases hyeq : p.2 = d
    · have hhline : p ∈ horizontalBoundarySegment d 0 (1 / (2 * c)) :=
        ⟨⟨le_of_lt hpeak_clip.1.1,
          le_trans (le_of_lt hpeak_clip.1.2) hleft_right⟩, hyeq⟩
      rw [topCover]
      exact Or.inr hhline
    · have hydgt : d < p.2 := lt_of_le_of_ne hydle (fun h => hyeq h.symm)
      have hleft_lt : (p.2 * c - (1 : ℝ) / 2) / s < p.1 := by
        have hyc :
            p.2 * c < ((1 / (2 * c)) + (s / c) * p.1) * c :=
          mul_lt_mul_of_pos_right hy.2 hc
        have hcalc :
            ((1 / (2 * c)) + (s / c) * p.1) * c
              = (1 : ℝ) / 2 + s * p.1 := by
          field_simp [hc.ne']
        field_simp [hspos.ne']
        nlinarith
      have hright_lt : p.1 < ((1 : ℝ) / 2 - s * p.2) / c := by
        field_simp [hc.ne']
        nlinarith [hsq.2.2.1]
      have htopcap : p ∈ swappedTopCapRegion c s d :=
        ⟨⟨hydgt, hpeak_clip.2.2⟩, ⟨hleft_lt, hright_lt⟩⟩
      rw [topCover]
      exact Or.inl (Or.inr htopcap)

lemma rightPeakRegion_subset_topCover
    {c s b d : ℝ}
    (hc : 0 < c) (hsc : s ≤ c) (hspos : 0 < s)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hb_right : 1 / (2 * c) ≤ b) :
    RegionBetween.descendingRightCapRegion c s ((c - s) / 2)
      ⊆ topCover c s b d := by
  intro p hp
  have hpeak0 : 0 ≤ (c - s) / 2 := by nlinarith [hsc]
  have hsq : p ∈ closedAxesQuadrantSquare c s :=
    descendingRightCapRegion_subset_closedAxesQuadrantSquare
      hc hspos hcircle hpeak0 (le_refl _) hp
  have hpeak_clip :
      p ∈ clipRectangle (1 / (2 * c)) ((c + s) / 2) :=
    rightPeakRegion_subset_clipRectangle hc hsc hspos hcircle hp
  rcases hp with ⟨hxp, hy⟩
  by_cases hydlt : p.2 < d
  · have hclip : p ∈ clipRectangle b d :=
      ⟨⟨hpeak_clip.1.1, lt_of_lt_of_le hpeak_clip.1.2 hb_right⟩,
        ⟨hpeak_clip.2.1, hydlt⟩⟩
    rw [topCover]
    exact Or.inl (Or.inl ⟨hsq, hclip⟩)
  · have hydle : d ≤ p.2 := le_of_not_gt hydlt
    by_cases hyeq : p.2 = d
    · have hhline : p ∈ horizontalBoundarySegment d 0 (1 / (2 * c)) :=
        ⟨⟨le_of_lt hpeak_clip.1.1, le_of_lt hpeak_clip.1.2⟩, hyeq⟩
      rw [topCover]
      exact Or.inr hhline
    · have hydgt : d < p.2 := lt_of_le_of_ne hydle (fun h => hyeq h.symm)
      have hleft_lt : (p.2 * c - (1 : ℝ) / 2) / s < p.1 := by
        field_simp [hspos.ne']
        nlinarith [hsq.2.2.2]
      have hright_lt : p.1 < ((1 : ℝ) / 2 - s * p.2) / c := by
        have hys :
            p.2 * s < (((1 : ℝ) / 2 - c * p.1) / s) * s :=
          mul_lt_mul_of_pos_right hy.2 hspos
        have hcalc : (((1 : ℝ) / 2 - c * p.1) / s) * s
            = (1 : ℝ) / 2 - c * p.1 := by
          field_simp [hspos.ne']
        field_simp [hc.ne']
        nlinarith
      have htopcap : p ∈ swappedTopCapRegion c s d :=
        ⟨⟨hydgt, hpeak_clip.2.2⟩, ⟨hleft_lt, hright_lt⟩⟩
      rw [topCover]
      exact Or.inl (Or.inr htopcap)

lemma topCover_measureReal_le_score_terms_high
    {c s b d : ℝ}
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hd0 : 0 ≤ d) (hspos : 0 < s)
    (hb_right : 1 / (2 * c) ≤ b)
    (hd_low : 1 / (2 * c) ≤ d) (hd_top : d ≤ (c + s) / 2) :
    (volume.prod volume).real (topCover c s b d)
      ≤
    (volume.prod volume).real
        (closedAxesQuadrantSquare c s ∩ clipRectangle b d)
      + volume.real (horizontalSlice c s b d) / 2 := by
  have hc : 0 < c :=
    OneSquareScore.cos_pos_of_sin_nonneg_le_cos_sq_add_sq hs0 hsc hcircle
  let μ : Measure Point := volume.prod volume
  let A : Set Point := closedAxesQuadrantSquare c s ∩ clipRectangle b d
  let C : Set Point := swappedTopCapRegion c s d
  let E : Set Point := horizontalBoundarySegment d 0 (1 / (2 * c))
  have hC :
      μ.real C ≤ volume.real (horizontalSlice c s b d) / 2 := by
    dsimp [μ, C]
    rw [topCapRegion_swap_measureReal]
    exact topCapRegion_le_half_horizontalSlice
      hs0 hsc hcircle hd0 hspos hd_low hd_top
      (topBoundaryWidth_le_of_right_bound hc hs0 hd0 hb_right)
  have hE : μ.real E = 0 := by
    dsimp [μ, E]
    exact horizontalBoundarySegment_measureReal_zero d 0 (1 / (2 * c))
  have h₁ : μ.real ((A ∪ C) ∪ E) ≤ μ.real (A ∪ C) + μ.real E :=
    measureReal_union_le _ _
  have h₂ : μ.real (A ∪ C) ≤ μ.real A + μ.real C :=
    measureReal_union_le _ _
  unfold topCover
  change μ.real ((A ∪ C) ∪ E)
      ≤ μ.real A + volume.real (horizontalSlice c s b d) / 2
  nlinarith

lemma topCover_subset_boundingBox_high
    {c s b d : ℝ}
    (hc : 0 < c) (hs0 : 0 ≤ s) (hspos : 0 < s)
    (hb_right : 1 / (2 * c) ≤ b)
    (hd0 : 0 ≤ d) (hd_low : 1 / (2 * c) ≤ d)
    (hd_top : d ≤ (c + s) / 2) :
    topCover c s b d
      ⊆ Icc (0 : ℝ) b ×ˢ Icc (0 : ℝ) ((c + s) / 2) := by
  intro p hp
  rw [topCover] at hp
  rcases hp with ((hA | hC) | hE)
  · exact ⟨⟨hA.1.1, le_of_lt hA.2.1.2⟩,
      ⟨hA.1.2.1, le_trans (le_of_lt hA.2.2.2) hd_top⟩⟩
  · have hCsq : p ∈ closedAxesQuadrantSquare c s :=
      swappedTopCapRegion_subset_closedAxesQuadrantSquare hc hspos hd_low hC
    rcases hC with ⟨hyd, hx⟩
    have hxright : p.1 < 1 / (2 * c) := by
      have hxc :
          p.1 * c < (((1 : ℝ) / 2 - s * p.2) / c) * c :=
        mul_lt_mul_of_pos_right hx.2 hc
      have hcalc : (((1 : ℝ) / 2 - s * p.2) / c) * c
          = (1 : ℝ) / 2 - s * p.2 := by
        field_simp [hc.ne']
      have hnonneg : 0 ≤ s * p.2 := mul_nonneg hs0 hCsq.2.1
      field_simp [hc.ne']
      nlinarith
    exact ⟨⟨hCsq.1, le_trans (le_of_lt hxright) hb_right⟩,
      ⟨hCsq.2.1, le_of_lt hyd.2⟩⟩
  · have hpy : p.2 = d := by
      simpa [horizontalBoundarySegment] using hE.2
    exact ⟨⟨hE.1.1, le_trans hE.1.2 hb_right⟩,
      ⟨by rw [hpy]; exact hd0, by rw [hpy]; exact hd_top⟩⟩

lemma topCover_measure_ne_top_high
    {c s b d : ℝ}
    (hc : 0 < c) (hs0 : 0 ≤ s) (hspos : 0 < s)
    (hb_right : 1 / (2 * c) ≤ b)
    (hd0 : 0 ≤ d) (hd_low : 1 / (2 * c) ≤ d)
    (hd_top : d ≤ (c + s) / 2) :
    volume.prod volume (topCover c s b d) ≠ ∞ :=
  measure_ne_top_of_subset
    (topCover_subset_boundingBox_high
      hc hs0 hspos hb_right hd0 hd_low hd_top)
    (by
      rw [← Measure.volume_eq_prod ℝ ℝ]
      exact (isCompact_Icc.prod isCompact_Icc).measure_ne_top)

lemma quadrantScore_ge_quarter_right_high
    {c s b d : ℝ}
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hd0 : 0 ≤ d) (hspos : 0 < s)
    (hb_right : 1 / (2 * c) ≤ b)
    (hd_low : 1 / (2 * c) ≤ d) (hd_top : d ≤ (c + s) / 2) :
    (1 : ℝ) / 4 ≤ quadrantScore c s b d := by
  have hc : 0 < c :=
    OneSquareScore.cos_pos_of_sin_nonneg_le_cos_sq_add_sq hs0 hsc hcircle
  let L : Set Point := RegionBetween.leftVerticalClipRegion c s ((c - s) / 2)
  let R : Set Point := RegionBetween.descendingRightCapRegion c s ((c - s) / 2)
  have hpeak_subset : L ∪ R ⊆ topCover c s b d := by
    exact union_subset
      (leftPeakRegion_subset_topCover hc hs0 hspos hcircle hb_right)
      (rightPeakRegion_subset_topCover hc hsc hspos hcircle hb_right)
  have hcover_finite :
      volume.prod volume (topCover c s b d) ≠ ∞ :=
    topCover_measure_ne_top_high
      hc hs0 hspos hb_right hd0 hd_low hd_top
  have hpeak_le_cover :
      (1 : ℝ) / 4 ≤
        (volume.prod volume).real (topCover c s b d) := by
    rw [← peakUnion_measureReal_eq_quarter hs0 hsc hcircle hspos]
    exact measureReal_mono hpeak_subset hcover_finite
  have hcover_le_score :
      (volume.prod volume).real (topCover c s b d)
        ≤
      (volume.prod volume).real
          (closedAxesQuadrantSquare c s ∩ clipRectangle b d)
        + volume.real (horizontalSlice c s b d) / 2 :=
    topCover_measureReal_le_score_terms_high
      hs0 hsc hcircle hd0 hspos hb_right hd_low hd_top
  have hvertical : 0 ≤ volume.real (verticalSlice c s b d) / 2 := by
    positivity
  have hcorner : 0 ≤ cornerIndicator c s b d / 4 := by
    unfold cornerIndicator
    split <;> positivity
  unfold quadrantScore
  nlinarith

lemma peakUnion_subset_quadrantClip_of_right_top
    {c s b d : ℝ}
    (hc : 0 < c) (hs0 : 0 ≤ s) (hsc : s ≤ c) (hspos : 0 < s)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hb_right : 1 / (2 * c) ≤ b)
    (hd_top : (c + s) / 2 ≤ d) :
    RegionBetween.leftVerticalClipRegion c s ((c - s) / 2)
      ∪ RegionBetween.descendingRightCapRegion c s ((c - s) / 2)
      ⊆ closedAxesQuadrantSquare c s ∩ clipRectangle b d := by
  intro p hp
  have hleft_right : (c - s) / 2 ≤ 1 / (2 * c) := by
    field_simp [hc.ne']
    nlinarith [mul_nonneg hc.le hs0, sq_nonneg s]
  rcases hp with hL | hR
  · have hsq : p ∈ closedAxesQuadrantSquare c s :=
      leftVerticalClipRegion_subset_closedAxesQuadrantSquare
        hc hs0 hcircle (le_refl _) hL
    have hpeak_clip :
        p ∈ clipRectangle ((c - s) / 2) ((c + s) / 2) :=
      leftPeakRegion_subset_clipRectangle hc hspos hcircle hL
    have hclip : p ∈ clipRectangle b d :=
      ⟨⟨hpeak_clip.1.1,
          lt_of_lt_of_le hpeak_clip.1.2 (le_trans hleft_right hb_right)⟩,
        ⟨hpeak_clip.2.1, lt_of_lt_of_le hpeak_clip.2.2 hd_top⟩⟩
    exact ⟨hsq, hclip⟩
  · have hpeak0 : 0 ≤ (c - s) / 2 := by nlinarith [hsc]
    have hsq : p ∈ closedAxesQuadrantSquare c s :=
      descendingRightCapRegion_subset_closedAxesQuadrantSquare
        hc hspos hcircle hpeak0 (le_refl _) hR
    have hpeak_clip :
        p ∈ clipRectangle (1 / (2 * c)) ((c + s) / 2) :=
      rightPeakRegion_subset_clipRectangle hc hsc hspos hcircle hR
    have hclip : p ∈ clipRectangle b d :=
      ⟨⟨hpeak_clip.1.1, lt_of_lt_of_le hpeak_clip.1.2 hb_right⟩,
        ⟨hpeak_clip.2.1, lt_of_lt_of_le hpeak_clip.2.2 hd_top⟩⟩
    exact ⟨hsq, hclip⟩

lemma quadrantScore_ge_quarter_right_above_top
    {c s b d : ℝ}
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hspos : 0 < s)
    (hb_right : 1 / (2 * c) ≤ b)
    (hd_top : (c + s) / 2 ≤ d) :
    (1 : ℝ) / 4 ≤ quadrantScore c s b d := by
  have hc : 0 < c :=
    OneSquareScore.cos_pos_of_sin_nonneg_le_cos_sq_add_sq hs0 hsc hcircle
  have hpeak_subset :
      RegionBetween.leftVerticalClipRegion c s ((c - s) / 2)
        ∪ RegionBetween.descendingRightCapRegion c s ((c - s) / 2)
        ⊆ closedAxesQuadrantSquare c s ∩ clipRectangle b d :=
    peakUnion_subset_quadrantClip_of_right_top
      hc hs0 hsc hspos hcircle hb_right hd_top
  have hpeak_le_area :
      (1 : ℝ) / 4 ≤
        (volume.prod volume).real
          (closedAxesQuadrantSquare c s ∩ clipRectangle b d) := by
    rw [← peakUnion_measureReal_eq_quarter hs0 hsc hcircle hspos]
    exact measureReal_mono hpeak_subset
      (quadrantClip_measure_ne_top c s b d)
  have hvertical : 0 ≤ volume.real (verticalSlice c s b d) / 2 := by
    positivity
  have hhorizontal : 0 ≤ volume.real (horizontalSlice c s b d) / 2 := by
    positivity
  have hcorner : 0 ≤ cornerIndicator c s b d / 4 := by
    unfold cornerIndicator
    split <;> positivity
  unfold quadrantScore
  nlinarith

lemma quadrantScore_ge_quarter_of_b_ge_right
    {c s b d : ℝ}
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hd0 : 0 ≤ d) (hb_right : 1 / (2 * c) ≤ b) :
    (1 : ℝ) / 4 ≤ quadrantScore c s b d := by
  have hc : 0 < c :=
    OneSquareScore.cos_pos_of_sin_nonneg_le_cos_sq_add_sq hs0 hsc hcircle
  by_cases hspos : 0 < s
  · by_cases hd_low_case : d ≤ 1 / (2 * c)
    · exact quadrantScore_ge_quarter_lowHorizontal
        hs0 hsc hcircle hd0 hb_right hd_low_case (Or.inr hspos)
    · have hd_low : 1 / (2 * c) ≤ d :=
        le_of_lt (lt_of_not_ge hd_low_case)
      by_cases hd_top_case : d ≤ (c + s) / 2
      · exact quadrantScore_ge_quarter_right_high
          hs0 hsc hcircle hd0 hspos hb_right hd_low hd_top_case
      · exact quadrantScore_ge_quarter_right_above_top
          hs0 hsc hcircle hspos hb_right
          (le_of_lt (lt_of_not_ge hd_top_case))
  · have hs_eq : s = 0 := le_antisymm (le_of_not_gt hspos) hs0
    have hc_eq : c = 1 := cos_eq_one_of_sin_eq_zero hc hs_eq hcircle
    have hb_axis : (1 : ℝ) / 2 ≤ b := by
      subst s
      subst c
      simpa using hb_right
    subst s
    subst c
    exact quadrantScore_ge_quarter_axisAlignedRight hb_axis hd0

lemma topBoundaryWidth_le_of_rightHeight_le
    {c s b d : ℝ}
    (hc : 0 < c) (hspos : 0 < s)
    (hd_right : (((1 : ℝ) / 2 - c * b) / s) ≤ d) :
    (((1 : ℝ) / 2 - s * d) / c) ≤ b := by
  have hwidth :
      (1 / (2 * c)) - (s / c) * d ≤ b :=
    width_le_of_rightHeight_le hc hspos hd_right
  have hrewrite :
      (((1 : ℝ) / 2 - s * d) / c)
        = (1 / (2 * c)) - (s / c) * d := by
    field_simp [hc.ne']
  rw [hrewrite]
  exact hwidth

lemma quadrantScore_ge_quarter_middle
    {c s b d : ℝ}
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hb0 : 0 ≤ b) (hd0 : 0 ≤ d) (hspos : 0 < s)
    (hb_left : (c - s) / 2 ≤ b) (hb_right : b ≤ 1 / (2 * c)) :
    (1 : ℝ) / 4 ≤ quadrantScore c s b d := by
  have hc : 0 < c :=
    OneSquareScore.cos_pos_of_sin_nonneg_le_cos_sq_add_sq hs0 hsc hcircle
  by_cases hd_corner : d < ((1 : ℝ) / 2 - c * b) / s
  · exact quadrantScore_ge_quarter_of_descending_corner
      hs0 hsc hcircle hb0 hd0 hb_left hd_corner hspos
  · have hd_right : (((1 : ℝ) / 2 - c * b) / s) ≤ d :=
      le_of_not_gt hd_corner
    by_cases hd_low_case : d ≤ 1 / (2 * c)
    · exact quadrantScore_ge_quarter_middle_low
        hs0 hsc hcircle hb0 hd0 hspos hb_left hb_right
        hd_right hd_low_case
    · have hd_low : 1 / (2 * c) ≤ d :=
        le_of_lt (lt_of_not_ge hd_low_case)
      by_cases hd_top_case : d ≤ (c + s) / 2
      · have hb_top : (((1 : ℝ) / 2 - s * d) / c) ≤ b :=
          topBoundaryWidth_le_of_rightHeight_le hc hspos hd_right
        exact quadrantScore_ge_quarter_middle_high
          hs0 hsc hcircle hb0 hd0 hspos hb_left hb_right
          hd_right hd_low hd_top_case hb_top
      · exact quadrantScore_ge_quarter_middle_above_top
          hs0 hsc hcircle hb0 hspos hb_left hb_right
          hd_right (le_of_lt (lt_of_not_ge hd_top_case))

theorem quadrantScore_ge_quarter
    {c s b d : ℝ}
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hb0 : 0 ≤ b) (hd0 : 0 ≤ d) :
    (1 : ℝ) / 4 ≤ quadrantScore c s b d := by
  have hc : 0 < c :=
    OneSquareScore.cos_pos_of_sin_nonneg_le_cos_sq_add_sq hs0 hsc hcircle
  by_cases hspos : 0 < s
  · by_cases hb_left_case : b ≤ (c - s) / 2
    · exact quadrantScore_ge_quarter_of_b_le_left
        hs0 hsc hcircle hb0 hd0 hb_left_case
    · have hb_left : (c - s) / 2 ≤ b :=
        le_of_lt (lt_of_not_ge hb_left_case)
      by_cases hb_mid : b ≤ 1 / (2 * c)
      · exact quadrantScore_ge_quarter_middle
          hs0 hsc hcircle hb0 hd0 hspos hb_left hb_mid
      · exact quadrantScore_ge_quarter_of_b_ge_right
          hs0 hsc hcircle hd0 (le_of_lt (lt_of_not_ge hb_mid))
  · have hs_eq : s = 0 := le_antisymm (le_of_not_gt hspos) hs0
    have hc_eq : c = 1 := cos_eq_one_of_sin_eq_zero hc hs_eq hcircle
    subst s
    subst c
    exact quadrantScore_ge_quarter_axisAligned hb0 hd0

lemma quadrantScore_ge_quarter_lowHorizontal_closed
    {c s b d : ℝ}
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hd0 : 0 ≤ d) (hb : 1 / (2 * c) ≤ b)
    (hd : d ≤ 1 / (2 * c)) :
    (1 : ℝ) / 4 ≤ quadrantScore c s b d := by
  by_cases hstrict : d < 1 / (2 * c) ∨ 0 < s
  · exact quadrantScore_ge_quarter_lowHorizontal
      hs0 hsc hcircle hd0 hb hd hstrict
  · have hc : 0 < c :=
      OneSquareScore.cos_pos_of_sin_nonneg_le_cos_sq_add_sq hs0 hsc hcircle
    have hnot_d : ¬ d < 1 / (2 * c) := by
      intro h
      exact hstrict (Or.inl h)
    have hnot_s : ¬ 0 < s := by
      intro h
      exact hstrict (Or.inr h)
    have hs_eq : s = 0 := le_antisymm (le_of_not_gt hnot_s) hs0
    have hc_eq : c = 1 := cos_eq_one_of_sin_eq_zero hc hs_eq hcircle
    have hb_large : (1 : ℝ) / 2 ≤ b := by
      subst s
      subst c
      simpa using hb
    have hd_large : (1 : ℝ) / 2 ≤ d := by
      subst s
      subst c
      simpa using le_of_not_gt hnot_d
    subst s
    subst c
    exact quadrantScore_ge_quarter_axisAlignedLarge hb_large hd_large

end

end QuadrantScore

end SquareFacts
