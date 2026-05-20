import SquareFacts.RectangleScore
import SquareFacts.QuadrantScore
import Mathlib.MeasureTheory.Group.Measure

open Set MeasureTheory

namespace SquareFacts

namespace RotatedSquare

abbrev Point := RectangleScore.Point

def leftDistance (p : Point) : ℝ := p.1

def rightDistance (a : ℝ) (p : Point) : ℝ := a - p.1

def bottomDistance (p : Point) : ℝ := p.2

def topDistance (b : ℝ) (p : Point) : ℝ := b - p.2

def centeredRectangle (a b : ℝ) (p : Point) : Set Point :=
  Icc (-leftDistance p) (rightDistance a p)
    ×ˢ Icc (-bottomDistance p) (topDistance b p)

noncomputable def centeredRectangleScoreMeasure (a b : ℝ) (p : Point) : Measure Point :=
  (RectangleScore.intervalScoreMeasure (-leftDistance p) (rightDistance a p)).prod
    (RectangleScore.intervalScoreMeasure (-bottomDistance p) (topDistance b p))

noncomputable def lowerLeftScoreMeasure (l d : ℝ) : Measure Point :=
  (RectangleScore.negativeIntervalScoreMeasure l).prod
    (RectangleScore.negativeIntervalScoreMeasure d)

noncomputable def upperLeftScoreMeasure (l d : ℝ) : Measure Point :=
  (RectangleScore.negativeIntervalScoreMeasure l).prod
    (RectangleScore.positiveIntervalScoreMeasure d)

noncomputable def lowerRightScoreMeasure (r d : ℝ) : Measure Point :=
  (RectangleScore.positiveIntervalScoreMeasure r).prod
    (RectangleScore.negativeIntervalScoreMeasure d)

noncomputable def upperRightScoreMeasure (r d : ℝ) : Measure Point :=
  (RectangleScore.positiveIntervalScoreMeasure r).prod
    (RectangleScore.positiveIntervalScoreMeasure d)

lemma centeredRectangleScoreMeasure_eq_quadrantMeasures
    {a b : ℝ} {p : Point}
    (hleft : 0 ≤ leftDistance p) (hright : 0 ≤ rightDistance a p)
    (hbottom : 0 ≤ bottomDistance p) (htop : 0 ≤ topDistance b p) :
    centeredRectangleScoreMeasure a b p
      =
    lowerLeftScoreMeasure (leftDistance p) (bottomDistance p)
      + upperLeftScoreMeasure (leftDistance p) (topDistance b p)
      + lowerRightScoreMeasure (rightDistance a p) (bottomDistance p)
      + upperRightScoreMeasure (rightDistance a p) (topDistance b p) := by
  unfold centeredRectangleScoreMeasure lowerLeftScoreMeasure upperLeftScoreMeasure
    lowerRightScoreMeasure upperRightScoreMeasure
  rw [RectangleScore.intervalScoreMeasure_eq_negative_add_positive hleft hright]
  rw [RectangleScore.intervalScoreMeasure_eq_negative_add_positive hbottom htop]
  simp only [Measure.add_prod, Measure.prod_add]
  abel

lemma centeredRectangleScoreMeasure_real_eq_quadrantMeasures_real
    {a b : ℝ} {p : Point} (s : Set Point)
    (hleft : 0 ≤ leftDistance p) (hright : 0 ≤ rightDistance a p)
    (hbottom : 0 ≤ bottomDistance p) (htop : 0 ≤ topDistance b p) :
    (centeredRectangleScoreMeasure a b p).real s
      =
    (lowerLeftScoreMeasure (leftDistance p) (bottomDistance p)).real s
      + (upperLeftScoreMeasure (leftDistance p) (topDistance b p)).real s
      + (lowerRightScoreMeasure (rightDistance a p) (bottomDistance p)).real s
      + (upperRightScoreMeasure (rightDistance a p) (topDistance b p)).real s := by
  rw [centeredRectangleScoreMeasure_eq_quadrantMeasures hleft hright hbottom htop]
  let LL : Measure Point := lowerLeftScoreMeasure (leftDistance p) (bottomDistance p)
  let UL : Measure Point := upperLeftScoreMeasure (leftDistance p) (topDistance b p)
  let LR : Measure Point := lowerRightScoreMeasure (rightDistance a p) (bottomDistance p)
  let UR : Measure Point := upperRightScoreMeasure (rightDistance a p) (topDistance b p)
  have hLL : LL s ≠ ⊤ := by
    dsimp [LL, lowerLeftScoreMeasure]
    exact ne_of_lt (measure_lt_top _ s)
  have hUL : UL s ≠ ⊤ := by
    dsimp [UL, upperLeftScoreMeasure]
    exact ne_of_lt (measure_lt_top _ s)
  have hLR : LR s ≠ ⊤ := by
    dsimp [LR, lowerRightScoreMeasure]
    exact ne_of_lt (measure_lt_top _ s)
  have hUR : UR s ≠ ⊤ := by
    dsimp [UR, upperRightScoreMeasure]
    exact ne_of_lt (measure_lt_top _ s)
  have hLLUL : (LL + UL) s ≠ ⊤ := by
    rw [Measure.add_apply]
    exact ENNReal.add_ne_top.2 ⟨hLL, hUL⟩
  have hLLULLR : (LL + UL + LR) s ≠ ⊤ := by
    rw [Measure.add_apply]
    exact ENNReal.add_ne_top.2 ⟨hLLUL, hLR⟩
  change (LL + UL + LR + UR).real s = LL.real s + UL.real s + LR.real s + UR.real s
  rw [measureReal_add_apply (μ₁ := LL + UL + LR) (μ₂ := UR) hLLULLR hUR]
  rw [measureReal_add_apply (μ₁ := LL + UL) (μ₂ := LR) hLLUL hLR]
  rw [measureReal_add_apply (μ₁ := LL) (μ₂ := UL) hLL hUL]

def translateFromCenter (p : Point) (q : Point) : Point :=
  (q.1 - p.1, q.2 - p.2)

def translateToCenter (p : Point) (q : Point) : Point :=
  (q.1 + p.1, q.2 + p.2)

lemma translateToCenter_translateFromCenter (p q : Point) :
    translateToCenter p (translateFromCenter p q) = q := by
  unfold translateToCenter translateFromCenter
  ext <;> simp

lemma translateFromCenter_translateToCenter (p q : Point) :
    translateFromCenter p (translateToCenter p q) = q := by
  unfold translateToCenter translateFromCenter
  ext <;> simp

lemma measurePreserving_translateFromCenter (p : Point) :
    MeasurePreserving (translateFromCenter p) volume volume := by
  convert (measurePreserving_add_right (volume : Measure Point) (-p)) using 1

lemma measurePreserving_translateToCenter (p : Point) :
    MeasurePreserving (translateToCenter p) volume volume := by
  convert (measurePreserving_add_right (volume : Measure Point) p) using 1

lemma productRectangleScoreMeasure_map_translateFromCenter (a b : ℝ) (p : Point) :
    (RectangleScore.productRectangleScoreMeasure a b).map (translateFromCenter p)
      = centeredRectangleScoreMeasure a b p := by
  unfold RectangleScore.productRectangleScoreMeasure centeredRectangleScoreMeasure
  unfold translateFromCenter leftDistance rightDistance bottomDistance topDistance
  change Measure.map (Prod.map (fun x : ℝ => x - p.1) (fun y : ℝ => y - p.2))
      ((RectangleScore.intervalScoreMeasure 0 a).prod (RectangleScore.intervalScoreMeasure 0 b)) =
    (RectangleScore.intervalScoreMeasure (-p.1) (a - p.1)).prod
      (RectangleScore.intervalScoreMeasure (-p.2) (b - p.2))
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  rw [RectangleScore.intervalScoreMeasure_map_sub a p.1]
  rw [RectangleScore.intervalScoreMeasure_map_sub b p.2]

/--
The open interior of the unit square centered at `p` whose local coordinate
axes are `(c, s)` and `(-s, c)`.

The intended geometric hypotheses are `c ^ 2 + s ^ 2 = 1`; the definition is
kept total so that elementary topological facts do not need that hypothesis.
-/
def openUnitSquare (p : Point) (c s : ℝ) : Set Point :=
  {q | |(q.1 - p.1) * c + (q.2 - p.2) * s| < (1 : ℝ) / 2 ∧
    |-(q.1 - p.1) * s + (q.2 - p.2) * c| < (1 : ℝ) / 2}

lemma isOpen_openUnitSquare (p : Point) (c s : ℝ) :
    IsOpen (openUnitSquare p c s) := by
  unfold openUnitSquare
  have hx : Continuous fun q : Point => q.1 - p.1 :=
    continuous_fst.sub continuous_const
  have hy : Continuous fun q : Point => q.2 - p.2 :=
    continuous_snd.sub continuous_const
  have h₁ : Continuous fun q : Point => (q.1 - p.1) * c + (q.2 - p.2) * s :=
    (hx.mul continuous_const).add (hy.mul continuous_const)
  have h₂ : Continuous fun q : Point => -(q.1 - p.1) * s + (q.2 - p.2) * c :=
    ((hx.neg).mul continuous_const).add (hy.mul continuous_const)
  exact (isOpen_lt h₁.abs continuous_const).inter
    (isOpen_lt h₂.abs continuous_const)

lemma measurableSet_openUnitSquare (p : Point) (c s : ℝ) :
    MeasurableSet (openUnitSquare p c s) :=
  (isOpen_openUnitSquare p c s).measurableSet

lemma openUnitSquare_neg_neg (p : Point) (c s : ℝ) :
    openUnitSquare p (-c) (-s) = openUnitSquare p c s := by
  ext q
  unfold openUnitSquare
  have h₁ :
      (q.1 - p.1) * (-c) + (q.2 - p.2) * (-s)
        = -((q.1 - p.1) * c + (q.2 - p.2) * s) := by
    ring
  have h₂ :
      -(q.1 - p.1) * (-s) + (q.2 - p.2) * (-c)
        = -(-(q.1 - p.1) * s + (q.2 - p.2) * c) := by
    ring
  constructor
  · intro h
    exact
      ⟨by
        rw [← abs_neg ((q.1 - p.1) * c + (q.2 - p.2) * s)]
        convert h.1 using 2
        ring,
      by
        rw [← abs_neg (-(q.1 - p.1) * s + (q.2 - p.2) * c)]
        convert h.2 using 2
        ring⟩
  · intro h
    exact
      ⟨by
        rw [h₁, abs_neg]
        exact h.1,
      by
        rw [h₂, abs_neg]
        exact h.2⟩

lemma openUnitSquare_quarterTurn (p : Point) (c s : ℝ) :
    openUnitSquare p (-s) c = openUnitSquare p c s := by
  ext q
  unfold openUnitSquare
  have h₁ :
      (q.1 - p.1) * (-s) + (q.2 - p.2) * c
        = -(q.1 - p.1) * s + (q.2 - p.2) * c := by
    ring
  have h₂ :
      -(q.1 - p.1) * c + (q.2 - p.2) * (-s)
        = -((q.1 - p.1) * c + (q.2 - p.2) * s) := by
    ring
  constructor
  · intro h
    exact
      ⟨by
        rw [← abs_neg ((q.1 - p.1) * c + (q.2 - p.2) * s)]
        convert h.2 using 2
        ring,
      by
        convert h.1 using 2
        ring⟩
  · intro h
    exact
      ⟨by
        convert h.2 using 2,
      by
        rw [h₂, abs_neg]
        exact h.1⟩

lemma openUnitSquare_quarterTurn' (p : Point) (c s : ℝ) :
    openUnitSquare p s (-c) = openUnitSquare p c s := by
  calc
    openUnitSquare p s (-c) = openUnitSquare p (-c) (-s) := by
      simpa using openUnitSquare_quarterTurn p (-c) (-s)
    _ = openUnitSquare p c s := openUnitSquare_neg_neg p c s

lemma center_distances_nonneg
    {a b : ℝ} {p : Point} (hp : p ∈ RectangleScore.rectangle a b) :
    0 ≤ leftDistance p ∧ 0 ≤ rightDistance a p ∧
      0 ≤ bottomDistance p ∧ 0 ≤ topDistance b p := by
  rcases hp with ⟨hx, hy⟩
  unfold leftDistance rightDistance bottomDistance topDistance
  exact ⟨hx.1, sub_nonneg.mpr hx.2, hy.1, sub_nonneg.mpr hy.2⟩

lemma centeredRectangle_left_le_right
    {a b : ℝ} {p : Point} (hp : p ∈ RectangleScore.rectangle a b) :
    -leftDistance p ≤ rightDistance a p := by
  have h := center_distances_nonneg (a := a) (b := b) hp
  unfold leftDistance rightDistance at h ⊢
  linarith

lemma centeredRectangle_bottom_le_top
    {a b : ℝ} {p : Point} (hp : p ∈ RectangleScore.rectangle a b) :
    -bottomDistance p ≤ topDistance b p := by
  have h := center_distances_nonneg (a := a) (b := b) hp
  unfold bottomDistance topDistance at h ⊢
  linarith

lemma translateFromCenter_mem_centeredRectangle_iff
    {a b : ℝ} {p q : Point} :
    translateFromCenter p q ∈ centeredRectangle a b p
      ↔ q ∈ RectangleScore.rectangle a b := by
  unfold translateFromCenter centeredRectangle RectangleScore.rectangle
    leftDistance rightDistance bottomDistance topDistance
  constructor
  · intro h
    exact ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩,
      ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩
  · intro h
    exact ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩,
      ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩

lemma translateToCenter_mem_rectangle_iff
    {a b : ℝ} {p q : Point} :
    translateToCenter p q ∈ RectangleScore.rectangle a b
      ↔ q ∈ centeredRectangle a b p := by
  unfold translateToCenter centeredRectangle RectangleScore.rectangle
    leftDistance rightDistance bottomDistance topDistance
  constructor
  · intro h
    exact ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩,
      ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩
  · intro h
    exact ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩,
      ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩

lemma openUnitSquare_preimage_centered
    (p : Point) (c s : ℝ) :
    openUnitSquare p c s =
      translateFromCenter p ⁻¹' openUnitSquare (0, 0) c s := by
  ext q
  unfold openUnitSquare translateFromCenter
  constructor
  · intro h
    exact ⟨by simpa using h.1, by simpa [sub_eq_add_neg, add_comm, add_left_comm,
      add_assoc, mul_comm, mul_left_comm, mul_assoc] using h.2⟩
  · intro h
    exact ⟨by simpa using h.1, by simpa [sub_eq_add_neg, add_comm, add_left_comm,
      add_assoc, mul_comm, mul_left_comm, mul_assoc] using h.2⟩

lemma score_openUnitSquare_eq_centeredScore
    (a b : ℝ) (p : Point) (c s : ℝ) :
    RectangleScore.score a b (openUnitSquare p c s)
      =
    (centeredRectangleScoreMeasure a b p).real (openUnitSquare (0, 0) c s) := by
  rw [← RectangleScore.productRectangleScoreMeasure_real
    (a := a) (b := b) (s := openUnitSquare p c s) (measurableSet_openUnitSquare p c s)]
  rw [openUnitSquare_preimage_centered p c s]
  rw [← map_measureReal_apply
    (μ := RectangleScore.productRectangleScoreMeasure a b)
    (f := translateFromCenter p)
    (by unfold translateFromCenter; fun_prop)
    (measurableSet_openUnitSquare (0, 0) c s)]
  rw [productRectangleScoreMeasure_map_translateFromCenter]

lemma quadrantScore_le_rectangleScore_closedAxes
    (c s b d : ℝ) :
    QuadrantScore.quadrantScore c s b d
      ≤ RectangleScore.score b d (QuadrantScore.closedAxesQuadrantSquare c s) := by
  let Q : Set Point := QuadrantScore.closedAxesQuadrantSquare c s
  have harea :
      (volume.prod volume).real (Q ∩ QuadrantScore.clipRectangle b d)
        ≤ volume.real (Q ∩ RectangleScore.rectangle b d) := by
    rw [← Measure.volume_eq_prod ℝ ℝ]
    exact measureReal_mono
      (by
        intro p hp
        exact ⟨hp.1, QuadrantScore.clipRectangle_subset_Icc_prod_Icc b d hp.2⟩)
      (h₂ := measure_ne_top_of_subset inter_subset_right
        (RectangleScore.rectangle_measure_ne_top b d))
  have hvertical :
      volume.real (QuadrantScore.verticalSlice c s b d)
        ≤ volume.real (RectangleScore.rightSide b d Q) := by
    exact measureReal_mono
      (by
        intro y hy
        exact ⟨Ioo_subset_Icc_self hy.1, hy.2⟩)
      (h₂ := measure_ne_top_of_subset
        (RectangleScore.rightSide_subset_Icc b d Q)
        (RectangleScore.interval_measure_ne_top (0 : ℝ) d))
  have hhorizontal :
      volume.real (QuadrantScore.horizontalSlice c s b d)
        ≤ volume.real (RectangleScore.topSide b d Q) := by
    exact measureReal_mono
      (by
        intro x hx
        exact ⟨Ioo_subset_Icc_self hx.1, hx.2⟩)
      (h₂ := measure_ne_top_of_subset
        (RectangleScore.topSide_subset_Icc b d Q)
        (RectangleScore.interval_measure_ne_top (0 : ℝ) b))
  have hbottom_nonneg : 0 ≤ volume.real (RectangleScore.bottomSide b Q) := by
    positivity
  have hleft_nonneg : 0 ≤ volume.real (RectangleScore.leftSide d Q) := by
    positivity
  have hcorner :
      QuadrantScore.cornerIndicator c s b d
        ≤ RectangleScore.cornerContribution b d Q := by
    unfold QuadrantScore.cornerIndicator RectangleScore.cornerContribution
      RectangleScore.cornerIndicator RectangleScore.corners
    rw [Fin.sum_univ_four]
    by_cases h00 : (0, 0) ∈ Q <;>
      by_cases hb0 : (b, 0) ∈ Q <;>
      by_cases h0d : (0, d) ∈ Q <;>
      by_cases hbd : (b, d) ∈ Q <;>
      norm_num [Q, h00, hb0, h0d, hbd]
  unfold QuadrantScore.quadrantScore RectangleScore.score RectangleScore.areaContribution
    RectangleScore.boundaryContribution
  change (volume.prod volume).real (Q ∩ QuadrantScore.clipRectangle b d)
      + volume.real (QuadrantScore.verticalSlice c s b d) / 2
      + volume.real (QuadrantScore.horizontalSlice c s b d) / 2
      + QuadrantScore.cornerIndicator c s b d / 4
    ≤ volume.real (Q ∩ RectangleScore.rectangle b d)
      + (volume.real (RectangleScore.bottomSide b Q)
        + volume.real (RectangleScore.topSide b d Q)
        + volume.real (RectangleScore.leftSide d Q)
        + volume.real (RectangleScore.rightSide b d Q)) / 2
      + RectangleScore.cornerContribution b d Q / 4
  nlinarith

lemma rectangleScore_closedAxesQuadrantSquare_ge_quarter
    {c s b d : ℝ}
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hb0 : 0 ≤ b) (hd0 : 0 ≤ d) :
    (1 : ℝ) / 4
      ≤ RectangleScore.score b d (QuadrantScore.closedAxesQuadrantSquare c s) := by
  exact le_trans
    (QuadrantScore.quadrantScore_ge_quarter hs0 hsc hcircle hb0 hd0)
    (quadrantScore_le_rectangleScore_closedAxes c s b d)

lemma measurableSet_closedAxesQuadrantSquare (c s : ℝ) :
    MeasurableSet (QuadrantScore.closedAxesQuadrantSquare c s) := by
  unfold QuadrantScore.closedAxesQuadrantSquare
  measurability

lemma closedAxesQuadrantSquare_subset_openUnitSquare
    {c s : ℝ} (hs0 : 0 ≤ s) (hsc : s ≤ c) :
    QuadrantScore.closedAxesQuadrantSquare c s
      ⊆ openUnitSquare (0, 0) c s := by
  intro p hp
  rcases hp with ⟨hx0, hy0, hdiag, hanti_upper⟩
  have hc0 : 0 ≤ c := le_trans hs0 hsc
  unfold openUnitSquare
  simp only [sub_zero]
  constructor
  · have hnonneg : 0 ≤ p.1 * c + p.2 * s := by positivity
    rw [abs_of_nonneg hnonneg]
    exact hdiag
  · rw [abs_lt]
    constructor
    · have hx_mul : p.1 * s ≤ p.1 * c :=
        mul_le_mul_of_nonneg_left hsc hx0
      have hy_mul : -p.2 * c ≤ p.2 * s := by
        have hnonneg : 0 ≤ p.2 * (c + s) :=
          mul_nonneg hy0 (add_nonneg hc0 hs0)
        nlinarith
      have hle : p.1 * s - p.2 * c ≤ p.1 * c + p.2 * s := by
        nlinarith
      have hlt : p.1 * s - p.2 * c < (1 : ℝ) / 2 :=
        lt_of_le_of_lt hle hdiag
      nlinarith
    · exact hanti_upper

lemma mem_openUnitSquare_origin_iff_mem_closedAxesQuadrantSquare
    {c s : ℝ} (hs0 : 0 ≤ s) (hsc : s ≤ c)
    {q : Point} (hx0 : 0 ≤ q.1) (hy0 : 0 ≤ q.2) :
    q ∈ openUnitSquare (0, 0) c s
      ↔ q ∈ QuadrantScore.closedAxesQuadrantSquare c s := by
  constructor
  · intro hq
    have hc0 : 0 ≤ c := le_trans hs0 hsc
    unfold openUnitSquare at hq
    unfold QuadrantScore.closedAxesQuadrantSquare
    simp only [sub_zero] at hq
    refine ⟨hx0, hy0, ?_, ?_⟩
    · have hnonneg : 0 ≤ q.1 * c + q.2 * s := by positivity
      simpa [abs_of_nonneg hnonneg] using hq.1
    · exact (abs_lt.mp hq.2).2
  · exact fun hq =>
      closedAxesQuadrantSquare_subset_openUnitSquare hs0 hsc hq

lemma openUnitSquare_inter_nonnegativeQuadrant
    {c s : ℝ} (hs0 : 0 ≤ s) (hsc : s ≤ c) :
    openUnitSquare (0, 0) c s ∩ (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))
      = QuadrantScore.closedAxesQuadrantSquare c s := by
  ext q
  constructor
  · intro hq
    exact (mem_openUnitSquare_origin_iff_mem_closedAxesQuadrantSquare
      hs0 hsc hq.2.1 hq.2.2).mp hq.1
  · intro hq
    exact ⟨closedAxesQuadrantSquare_subset_openUnitSquare hs0 hsc hq,
      ⟨hq.1, hq.2.1⟩⟩

lemma rectangleScore_openUnitSquare_firstQuadrant_ge_quarter
    {c s b d : ℝ}
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hb0 : 0 ≤ b) (hd0 : 0 ≤ d) :
    (1 : ℝ) / 4 ≤ RectangleScore.score b d (openUnitSquare (0, 0) c s) := by
  exact le_trans
    (rectangleScore_closedAxesQuadrantSquare_ge_quarter hs0 hsc hcircle hb0 hd0)
    (RectangleScore.score_mono
      (a := b) (b := d)
      (measurableSet_closedAxesQuadrantSquare c s)
      (measurableSet_openUnitSquare (0, 0) c s)
      (closedAxesQuadrantSquare_subset_openUnitSquare hs0 hsc))

lemma center_mem_openUnitSquare
    (p : Point) (c s : ℝ) :
    p ∈ openUnitSquare p c s := by
  unfold openUnitSquare
  constructor <;> simp

end RotatedSquare

end SquareFacts
