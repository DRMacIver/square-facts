import SquareFacts.RectangleScore
import SquareFacts.QuadrantScore
import Mathlib.MeasureTheory.Group.Measure

open scoped ENNReal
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

noncomputable def centeredDistanceScoreMeasure (l r b t : ℝ) : Measure Point :=
  (RectangleScore.intervalScoreMeasure (-l) r).prod
    (RectangleScore.intervalScoreMeasure (-b) t)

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

def reflectOrigin (p : Point) : Point :=
  (-p.1, -p.2)

def reflectX (p : Point) : Point :=
  (p.1, -p.2)

def rotateClockwise (p : Point) : Point :=
  (p.2, -p.1)

def rotateCounterclockwise (p : Point) : Point :=
  (-p.2, p.1)

noncomputable def upperRightInteriorMeasure (r d : ℝ) : Measure Point :=
  (volume.restrict (Ioc (0 : ℝ) r)).prod (volume.restrict (Ioc (0 : ℝ) d))

noncomputable def upperRightVerticalMeasure (r d : ℝ) : Measure Point :=
  ((1 : ℝ≥0∞) / 2) • ((volume.restrict (Ioc (0 : ℝ) d)).map fun y : ℝ => (r, y))

noncomputable def upperRightHorizontalMeasure (r d : ℝ) : Measure Point :=
  ((1 : ℝ≥0∞) / 2) • ((volume.restrict (Ioc (0 : ℝ) r)).map fun x : ℝ => (x, d))

noncomputable def upperRightCornerMeasure (r d : ℝ) : Measure Point :=
  ((1 : ℝ≥0∞) / 4) • Measure.dirac (r, d)

lemma upperRightScoreMeasure_eq_scorePieces (r d : ℝ) :
    upperRightScoreMeasure r d
      =
    upperRightInteriorMeasure r d
      + upperRightHorizontalMeasure r d
      + upperRightVerticalMeasure r d
      + upperRightCornerMeasure r d := by
  unfold upperRightScoreMeasure upperRightInteriorMeasure upperRightHorizontalMeasure
    upperRightVerticalMeasure upperRightCornerMeasure
    RectangleScore.positiveIntervalScoreMeasure
  simp only [Measure.add_prod, Measure.prod_add, Measure.prod_smul_right,
    Measure.prod_smul_left, Measure.prod_dirac, Measure.dirac_prod]
  repeat rw [Measure.map_add _ _ (by fun_prop)]
  repeat rw [Measure.map_smul]
  repeat rw [Measure.map_dirac]
  rw [smul_add, smul_smul]
  have hcoeff : ((1 : ℝ≥0∞) / 2) * ((1 : ℝ≥0∞) / 2) = (1 : ℝ≥0∞) / 4 := by
    apply (ENNReal.toReal_eq_toReal_iff'
      (by
        exact ENNReal.mul_ne_top (a := (1 : ℝ≥0∞) / 2) (b := (1 : ℝ≥0∞) / 2)
          (by norm_num) (by norm_num))
      (by simp)).mp
    norm_num
  rw [hcoeff]
  abel

def upperRightVerticalSide (r d : ℝ) (s : Set Point) : Set ℝ :=
  {y | y ∈ Ioc (0 : ℝ) d ∧ (r, y) ∈ s}

def upperRightHorizontalSide (r d : ℝ) (s : Set Point) : Set ℝ :=
  {x | x ∈ Ioc (0 : ℝ) r ∧ (x, d) ∈ s}

noncomputable def upperRightCornerIndicator (r d : ℝ) (s : Set Point) : ℝ := by
  classical
  exact if (r, d) ∈ s then (1 : ℝ) else 0

lemma upperRightInteriorMeasure_real {r d : ℝ} {s : Set Point}
    (hs : MeasurableSet s) :
    (upperRightInteriorMeasure r d).real s
      = (volume.prod volume).real (s ∩ (Ioc (0 : ℝ) r ×ˢ Ioc (0 : ℝ) d)) := by
  unfold upperRightInteriorMeasure
  rw [Measure.prod_restrict]
  rw [← Measure.volume_eq_prod ℝ ℝ]
  rw [measureReal_restrict_apply hs]

lemma upperRightVerticalMeasure_real {r d : ℝ} {s : Set Point}
    (hs : MeasurableSet s) :
    (upperRightVerticalMeasure r d).real s
      = volume.real (upperRightVerticalSide r d s) / 2 := by
  unfold upperRightVerticalMeasure upperRightVerticalSide
  rw [measureReal_ennreal_smul_apply]
  rw [map_measureReal_apply (by fun_prop) hs]
  rw [measureReal_restrict_apply (hs.preimage (by fun_prop))]
  have hset :
      ((fun y : ℝ => (r, y)) ⁻¹' s) ∩ Ioc (0 : ℝ) d
        = {y | y ∈ Ioc (0 : ℝ) d ∧ (r, y) ∈ s} := by
    ext y
    simp [and_comm, and_assoc]
  rw [hset]
  have hhalf : (((1 : ℝ≥0∞) / 2).toReal : ℝ) = (1 : ℝ) / 2 := by
    norm_num
  rw [hhalf]
  ring

lemma upperRightHorizontalMeasure_real {r d : ℝ} {s : Set Point}
    (hs : MeasurableSet s) :
    (upperRightHorizontalMeasure r d).real s
      = volume.real (upperRightHorizontalSide r d s) / 2 := by
  unfold upperRightHorizontalMeasure upperRightHorizontalSide
  rw [measureReal_ennreal_smul_apply]
  rw [map_measureReal_apply (by fun_prop) hs]
  rw [measureReal_restrict_apply (hs.preimage (by fun_prop))]
  have hset :
      ((fun x : ℝ => (x, d)) ⁻¹' s) ∩ Ioc (0 : ℝ) r
        = {x | x ∈ Ioc (0 : ℝ) r ∧ (x, d) ∈ s} := by
    ext x
    simp [and_comm, and_assoc]
  rw [hset]
  have hhalf : (((1 : ℝ≥0∞) / 2).toReal : ℝ) = (1 : ℝ) / 2 := by
    norm_num
  rw [hhalf]
  ring

lemma upperRightCornerMeasure_real (r d : ℝ) (s : Set Point) :
    (upperRightCornerMeasure r d).real s
      = upperRightCornerIndicator r d s / 4 := by
  unfold upperRightCornerMeasure upperRightCornerIndicator
  rw [measureReal_ennreal_smul_apply]
  have hquarter : (((1 : ℝ≥0∞) / 4).toReal : ℝ) = (1 : ℝ) / 4 := by
    norm_num
  rw [hquarter]
  by_cases hp : (r, d) ∈ s <;> simp [Measure.real, hp]

lemma upperRightScoreMeasure_real {r d : ℝ} {s : Set Point}
    (hs : MeasurableSet s) :
    (upperRightScoreMeasure r d).real s
      =
    (volume.prod volume).real (s ∩ (Ioc (0 : ℝ) r ×ˢ Ioc (0 : ℝ) d))
      + volume.real (upperRightHorizontalSide r d s) / 2
      + volume.real (upperRightVerticalSide r d s) / 2
      + upperRightCornerIndicator r d s / 4 := by
  rw [upperRightScoreMeasure_eq_scorePieces]
  let I : Measure Point := upperRightInteriorMeasure r d
  let H : Measure Point := upperRightHorizontalMeasure r d
  let V : Measure Point := upperRightVerticalMeasure r d
  let C : Measure Point := upperRightCornerMeasure r d
  have hI : I s ≠ ⊤ := by
    dsimp [I, upperRightInteriorMeasure]
    exact ne_of_lt (measure_lt_top _ s)
  have hH : H s ≠ ⊤ := by
    dsimp [H, upperRightHorizontalMeasure]
    have hbase : (Measure.map (fun x : ℝ => (x, d))
        (volume.restrict (Ioc (0 : ℝ) r))) s ≠ ⊤ := by
      have huniv : (Measure.map (fun x : ℝ => (x, d))
          (volume.restrict (Ioc (0 : ℝ) r))) Set.univ ≠ ⊤ := by
        rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]
        exact ne_of_lt (measure_lt_top (volume.restrict (Ioc (0 : ℝ) r)) Set.univ)
      exact measure_ne_top_of_subset (subset_univ s) huniv
    exact ENNReal.mul_ne_top (by norm_num) hbase
  have hV : V s ≠ ⊤ := by
    dsimp [V, upperRightVerticalMeasure]
    have hbase : (Measure.map (fun y : ℝ => (r, y))
        (volume.restrict (Ioc (0 : ℝ) d))) s ≠ ⊤ := by
      have huniv : (Measure.map (fun y : ℝ => (r, y))
          (volume.restrict (Ioc (0 : ℝ) d))) Set.univ ≠ ⊤ := by
        rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]
        exact ne_of_lt (measure_lt_top (volume.restrict (Ioc (0 : ℝ) d)) Set.univ)
      exact measure_ne_top_of_subset (subset_univ s) huniv
    exact ENNReal.mul_ne_top (by norm_num) hbase
  have hC : C s ≠ ⊤ := by
    dsimp [C, upperRightCornerMeasure]
    by_cases hp : (r, d) ∈ s <;> simp [Measure.dirac_apply, hp]
  have hIH : (I + H) s ≠ ⊤ := by
    rw [Measure.add_apply]
    exact ENNReal.add_ne_top.2 ⟨hI, hH⟩
  have hIHV : (I + H + V) s ≠ ⊤ := by
    rw [Measure.add_apply]
    exact ENNReal.add_ne_top.2 ⟨hIH, hV⟩
  change (I + H + V + C).real s =
    (volume.prod volume).real (s ∩ (Ioc (0 : ℝ) r ×ˢ Ioc (0 : ℝ) d))
      + volume.real (upperRightHorizontalSide r d s) / 2
      + volume.real (upperRightVerticalSide r d s) / 2
      + upperRightCornerIndicator r d s / 4
  rw [measureReal_add_apply (μ₁ := I + H + V) (μ₂ := C) hIHV hC]
  rw [measureReal_add_apply (μ₁ := I + H) (μ₂ := V) hIH hV]
  rw [measureReal_add_apply (μ₁ := I) (μ₂ := H) hI hH]
  dsimp [I, H, V, C]
  rw [upperRightInteriorMeasure_real hs, upperRightHorizontalMeasure_real hs,
    upperRightVerticalMeasure_real hs, upperRightCornerMeasure_real]

lemma upperRightScoreMeasure_map_reflectOrigin (l d : ℝ) :
    (upperRightScoreMeasure l d).map reflectOrigin
      = lowerLeftScoreMeasure l d := by
  unfold upperRightScoreMeasure lowerLeftScoreMeasure reflectOrigin
  change Measure.map (Prod.map Neg.neg Neg.neg)
      ((RectangleScore.positiveIntervalScoreMeasure l).prod
        (RectangleScore.positiveIntervalScoreMeasure d))
    =
      (RectangleScore.negativeIntervalScoreMeasure l).prod
        (RectangleScore.negativeIntervalScoreMeasure d)
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  rw [RectangleScore.positiveIntervalScoreMeasure_map_neg,
    RectangleScore.positiveIntervalScoreMeasure_map_neg]

lemma upperRightScoreMeasure_map_rotateClockwise (r d : ℝ) :
    (upperRightScoreMeasure d r).map rotateClockwise
      = lowerRightScoreMeasure r d := by
  unfold upperRightScoreMeasure lowerRightScoreMeasure rotateClockwise
  change Measure.map ((Prod.map id Neg.neg) ∘ Prod.swap)
      ((RectangleScore.positiveIntervalScoreMeasure d).prod
        (RectangleScore.positiveIntervalScoreMeasure r))
    =
      (RectangleScore.positiveIntervalScoreMeasure r).prod
        (RectangleScore.negativeIntervalScoreMeasure d)
  rw [← Measure.map_map (by fun_prop) measurable_swap]
  rw [Measure.prod_swap]
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  rw [RectangleScore.positiveIntervalScoreMeasure_map_neg]
  simp

lemma upperRightScoreMeasure_map_rotateCounterclockwise (l d : ℝ) :
    (upperRightScoreMeasure d l).map rotateCounterclockwise
      = upperLeftScoreMeasure l d := by
  unfold upperRightScoreMeasure upperLeftScoreMeasure rotateCounterclockwise
  change Measure.map ((Prod.map Neg.neg id) ∘ Prod.swap)
      ((RectangleScore.positiveIntervalScoreMeasure d).prod
        (RectangleScore.positiveIntervalScoreMeasure l))
    =
      (RectangleScore.negativeIntervalScoreMeasure l).prod
        (RectangleScore.positiveIntervalScoreMeasure d)
  rw [← Measure.map_map (by fun_prop) measurable_swap]
  rw [Measure.prod_swap]
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  rw [RectangleScore.positiveIntervalScoreMeasure_map_neg]
  simp

lemma centeredDistanceScoreMeasure_map_reflectX (l r b t : ℝ) :
    (centeredDistanceScoreMeasure l r t b).map reflectX
      = centeredDistanceScoreMeasure l r b t := by
  unfold centeredDistanceScoreMeasure reflectX
  change Measure.map (Prod.map id Neg.neg)
      ((RectangleScore.intervalScoreMeasure (-l) r).prod
        (RectangleScore.intervalScoreMeasure (-t) b))
    =
      (RectangleScore.intervalScoreMeasure (-l) r).prod
        (RectangleScore.intervalScoreMeasure (-b) t)
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  rw [RectangleScore.intervalScoreMeasure_map_neg]
  simp

lemma centeredDistanceScoreMeasure_eq_quadrantMeasures
    {l r b t : ℝ}
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    centeredDistanceScoreMeasure l r b t
      =
    lowerLeftScoreMeasure l b
      + upperLeftScoreMeasure l t
      + lowerRightScoreMeasure r b
      + upperRightScoreMeasure r t := by
  unfold centeredDistanceScoreMeasure lowerLeftScoreMeasure upperLeftScoreMeasure
    lowerRightScoreMeasure upperRightScoreMeasure
  rw [RectangleScore.intervalScoreMeasure_eq_negative_add_positive hl hr]
  rw [RectangleScore.intervalScoreMeasure_eq_negative_add_positive hb ht]
  simp only [Measure.add_prod, Measure.prod_add]
  abel

lemma centeredRectangleScoreMeasure_eq_centeredDistanceScoreMeasure
    (a b : ℝ) (p : Point) :
    centeredRectangleScoreMeasure a b p
      =
    centeredDistanceScoreMeasure (leftDistance p) (rightDistance a p)
      (bottomDistance p) (topDistance b p) := by
  rfl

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

lemma centeredDistanceScoreMeasure_real_eq_quadrantMeasures_real
    {l r b t : ℝ} (s : Set Point)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    (centeredDistanceScoreMeasure l r b t).real s
      =
    (lowerLeftScoreMeasure l b).real s
      + (upperLeftScoreMeasure l t).real s
      + (lowerRightScoreMeasure r b).real s
      + (upperRightScoreMeasure r t).real s := by
  rw [centeredDistanceScoreMeasure_eq_quadrantMeasures hl hr hb ht]
  let LL : Measure Point := lowerLeftScoreMeasure l b
  let UL : Measure Point := upperLeftScoreMeasure l t
  let LR : Measure Point := lowerRightScoreMeasure r b
  let UR : Measure Point := upperRightScoreMeasure r t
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

lemma reflectOrigin_preimage_openUnitSquare_origin (c s : ℝ) :
    reflectOrigin ⁻¹' openUnitSquare (0, 0) c s
      = openUnitSquare (0, 0) c s := by
  ext q
  constructor
  · intro h
    dsimp [reflectOrigin, openUnitSquare] at h ⊢
    simp only [sub_zero] at h ⊢
    exact
      ⟨by
        rw [← abs_neg (q.1 * c + q.2 * s)]
        convert h.1 using 2
        ring,
      by
        rw [← abs_neg (-q.1 * s + q.2 * c)]
        convert h.2 using 2
        ring⟩
  · intro h
    dsimp [reflectOrigin, openUnitSquare] at h ⊢
    simp only [sub_zero] at h ⊢
    exact
      ⟨by
        rw [show -q.1 * c + -q.2 * s = -(q.1 * c + q.2 * s) by ring, abs_neg]
        exact h.1,
      by
        rw [show - -q.1 * s + -q.2 * c = -(-q.1 * s + q.2 * c) by ring,
          abs_neg]
        exact h.2⟩

lemma reflectX_preimage_openUnitSquare_origin_neg (c s : ℝ) :
    reflectX ⁻¹' openUnitSquare (0, 0) c (-s)
      = openUnitSquare (0, 0) c s := by
  ext q
  constructor
  · intro h
    dsimp [reflectX, openUnitSquare] at h ⊢
    simp only [sub_zero] at h ⊢
    exact
      ⟨by
        convert h.1 using 2
        ring,
      by
        rw [← abs_neg (-q.1 * s + q.2 * c)]
        convert h.2 using 2
        ring⟩
  · intro h
    dsimp [reflectX, openUnitSquare] at h ⊢
    simp only [sub_zero] at h ⊢
    exact
      ⟨by
        convert h.1 using 2
        ring,
      by
        rw [show -q.1 * -s + -q.2 * c = -(-q.1 * s + q.2 * c) by ring,
          abs_neg]
        exact h.2⟩

lemma rotateClockwise_preimage_openUnitSquare_origin (c s : ℝ) :
    rotateClockwise ⁻¹' openUnitSquare (0, 0) c s
      = openUnitSquare (0, 0) c s := by
  have hpre :
      rotateClockwise ⁻¹' openUnitSquare (0, 0) c s
        = openUnitSquare (0, 0) (-s) c := by
    ext q
    constructor
    · intro h
      dsimp [rotateClockwise, openUnitSquare] at h ⊢
      simp only [sub_zero] at h ⊢
      exact
        ⟨by
          convert h.1 using 2
          ring,
        by
          convert h.2 using 2
          ring⟩
    · intro h
      dsimp [rotateClockwise, openUnitSquare] at h ⊢
      simp only [sub_zero] at h ⊢
      exact
        ⟨by
          convert h.1 using 2
          ring,
        by
          convert h.2 using 2
          ring⟩
  calc
    rotateClockwise ⁻¹' openUnitSquare (0, 0) c s
        = openUnitSquare (0, 0) (-s) c := hpre
    _ = openUnitSquare (0, 0) c s := openUnitSquare_quarterTurn (0, 0) c s

lemma rotateCounterclockwise_preimage_openUnitSquare_origin (c s : ℝ) :
    rotateCounterclockwise ⁻¹' openUnitSquare (0, 0) c s
      = openUnitSquare (0, 0) c s := by
  have hpre :
      rotateCounterclockwise ⁻¹' openUnitSquare (0, 0) c s
        = openUnitSquare (0, 0) s (-c) := by
    ext q
    constructor
    · intro h
      dsimp [rotateCounterclockwise, openUnitSquare] at h ⊢
      simp only [sub_zero] at h ⊢
      exact
        ⟨by
          convert h.1 using 2
          ring,
        by
          convert h.2 using 2
          ring⟩
    · intro h
      dsimp [rotateCounterclockwise, openUnitSquare] at h ⊢
      simp only [sub_zero] at h ⊢
      exact
        ⟨by
          convert h.1 using 2
          ring,
        by
          convert h.2 using 2
          ring⟩
  calc
    rotateCounterclockwise ⁻¹' openUnitSquare (0, 0) c s
        = openUnitSquare (0, 0) s (-c) := hpre
    _ = openUnitSquare (0, 0) c s := openUnitSquare_quarterTurn' (0, 0) c s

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

lemma openUnitSquare_translateFromCenter_iff
    (t p z : Point) (c s : ℝ) :
    z ∈ openUnitSquare (translateFromCenter t p) c s ↔
      translateToCenter t z ∈ openUnitSquare p c s := by
  unfold openUnitSquare translateFromCenter translateToCenter
  constructor
  · intro h
    exact
      ⟨by
        convert h.1 using 2
        ring,
      by
        convert h.2 using 2
        ring⟩
  · intro h
    exact
      ⟨by
        convert h.1 using 2
        ring,
      by
        convert h.2 using 2
        ring⟩

lemma disjoint_openUnitSquare_translateFromCenter
    (t : Point) {p q : Point} {c₁ s₁ c₂ s₂ : ℝ}
    (hdisj : Disjoint (openUnitSquare p c₁ s₁) (openUnitSquare q c₂ s₂)) :
    Disjoint
      (openUnitSquare (translateFromCenter t p) c₁ s₁)
      (openUnitSquare (translateFromCenter t q) c₂ s₂) := by
  rw [Set.disjoint_left] at hdisj ⊢
  intro z hz_p hz_q
  exact hdisj
    ((openUnitSquare_translateFromCenter_iff t p z c₁ s₁).mp hz_p)
    ((openUnitSquare_translateFromCenter_iff t q z c₂ s₂).mp hz_q)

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

lemma quadrantScore_le_upperRightScoreMeasure_real
    {c s r d : ℝ} (hs0 : 0 ≤ s) (hsc : s ≤ c) :
    QuadrantScore.quadrantScore c s r d
      ≤ (upperRightScoreMeasure r d).real (openUnitSquare (0, 0) c s) := by
  have hclip_finite :
      (volume.prod volume) (Ioc (0 : ℝ) r ×ˢ Ioc (0 : ℝ) d) ≠ ⊤ := by
    rw [← Measure.volume_eq_prod ℝ ℝ]
    exact measure_ne_top_of_subset
      (by
        intro p hp
        exact ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩)
      (isCompact_Icc.prod isCompact_Icc).measure_ne_top
  have harea :
      (volume.prod volume).real
          (QuadrantScore.closedAxesQuadrantSquare c s ∩ QuadrantScore.clipRectangle r d)
        ≤
      (volume.prod volume).real
          (openUnitSquare (0, 0) c s ∩ (Ioc (0 : ℝ) r ×ˢ Ioc (0 : ℝ) d)) := by
    exact measureReal_mono
      (by
        intro p hp
        exact ⟨closedAxesQuadrantSquare_subset_openUnitSquare hs0 hsc hp.1,
          ⟨⟨hp.2.1.1, le_of_lt hp.2.1.2⟩,
            ⟨hp.2.2.1, le_of_lt hp.2.2.2⟩⟩⟩)
      (h₂ := measure_ne_top_of_subset inter_subset_right hclip_finite)
  have hvertical_finite :
      volume (upperRightVerticalSide r d (openUnitSquare (0, 0) c s)) ≠ ⊤ :=
    measure_ne_top_of_subset
      (by
        intro y hy
        exact Ioc_subset_Icc_self hy.1)
      (isCompact_Icc.measure_ne_top)
  have hvertical :
      volume.real (QuadrantScore.verticalSlice c s r d)
        ≤ volume.real (upperRightVerticalSide r d (openUnitSquare (0, 0) c s)) := by
    exact measureReal_mono
      (by
        intro y hy
        exact ⟨⟨hy.1.1, le_of_lt hy.1.2⟩,
          closedAxesQuadrantSquare_subset_openUnitSquare hs0 hsc hy.2⟩)
      (h₂ := hvertical_finite)
  have hhorizontal_finite :
      volume (upperRightHorizontalSide r d (openUnitSquare (0, 0) c s)) ≠ ⊤ :=
    measure_ne_top_of_subset
      (by
        intro x hx
        exact Ioc_subset_Icc_self hx.1)
      (isCompact_Icc.measure_ne_top)
  have hhorizontal :
      volume.real (QuadrantScore.horizontalSlice c s r d)
        ≤ volume.real (upperRightHorizontalSide r d (openUnitSquare (0, 0) c s)) := by
    exact measureReal_mono
      (by
        intro x hx
        exact ⟨⟨hx.1.1, le_of_lt hx.1.2⟩,
          closedAxesQuadrantSquare_subset_openUnitSquare hs0 hsc hx.2⟩)
      (h₂ := hhorizontal_finite)
  have hcorner :
      QuadrantScore.cornerIndicator c s r d
        ≤ upperRightCornerIndicator r d (openUnitSquare (0, 0) c s) := by
    unfold QuadrantScore.cornerIndicator upperRightCornerIndicator
    by_cases hrd : (r, d) ∈ QuadrantScore.closedAxesQuadrantSquare c s
    · have hopen : (r, d) ∈ openUnitSquare (0, 0) c s :=
        closedAxesQuadrantSquare_subset_openUnitSquare hs0 hsc hrd
      simp [hrd, hopen]
    · by_cases hopen : (r, d) ∈ openUnitSquare (0, 0) c s <;> simp [hrd, hopen]
  rw [upperRightScoreMeasure_real (measurableSet_openUnitSquare (0, 0) c s)]
  unfold QuadrantScore.quadrantScore
  nlinarith

lemma upperRightScoreMeasure_real_openUnitSquare_ge_quarter
    {c s r d : ℝ}
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hr0 : 0 ≤ r) (hd0 : 0 ≤ d) :
    (1 : ℝ) / 4
      ≤ (upperRightScoreMeasure r d).real (openUnitSquare (0, 0) c s) := by
  exact le_trans
    (QuadrantScore.quadrantScore_ge_quarter hs0 hsc hcircle hr0 hd0)
    (quadrantScore_le_upperRightScoreMeasure_real hs0 hsc)

lemma lowerLeftScoreMeasure_real_openUnitSquare_eq_upperRight
    (c s l d : ℝ) :
    (lowerLeftScoreMeasure l d).real (openUnitSquare (0, 0) c s)
      =
    (upperRightScoreMeasure l d).real (openUnitSquare (0, 0) c s) := by
  rw [← upperRightScoreMeasure_map_reflectOrigin l d]
  rw [map_measureReal_apply (by unfold reflectOrigin; fun_prop)
    (measurableSet_openUnitSquare (0, 0) c s)]
  rw [reflectOrigin_preimage_openUnitSquare_origin c s]

lemma lowerRightScoreMeasure_real_openUnitSquare_eq_upperRight
    (c s r d : ℝ) :
    (lowerRightScoreMeasure r d).real (openUnitSquare (0, 0) c s)
      =
    (upperRightScoreMeasure d r).real (openUnitSquare (0, 0) c s) := by
  rw [← upperRightScoreMeasure_map_rotateClockwise r d]
  rw [map_measureReal_apply (by unfold rotateClockwise; fun_prop)
    (measurableSet_openUnitSquare (0, 0) c s)]
  rw [rotateClockwise_preimage_openUnitSquare_origin c s]

lemma upperLeftScoreMeasure_real_openUnitSquare_eq_upperRight
    (c s l d : ℝ) :
    (upperLeftScoreMeasure l d).real (openUnitSquare (0, 0) c s)
      =
    (upperRightScoreMeasure d l).real (openUnitSquare (0, 0) c s) := by
  rw [← upperRightScoreMeasure_map_rotateCounterclockwise l d]
  rw [map_measureReal_apply (by unfold rotateCounterclockwise; fun_prop)
    (measurableSet_openUnitSquare (0, 0) c s)]
  rw [rotateCounterclockwise_preimage_openUnitSquare_origin c s]

lemma lowerLeftScoreMeasure_real_openUnitSquare_ge_quarter
    {c s l d : ℝ}
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hl0 : 0 ≤ l) (hd0 : 0 ≤ d) :
    (1 : ℝ) / 4
      ≤ (lowerLeftScoreMeasure l d).real (openUnitSquare (0, 0) c s) := by
  rw [lowerLeftScoreMeasure_real_openUnitSquare_eq_upperRight c s l d]
  exact upperRightScoreMeasure_real_openUnitSquare_ge_quarter
    hs0 hsc hcircle hl0 hd0

lemma lowerRightScoreMeasure_real_openUnitSquare_ge_quarter
    {c s r d : ℝ}
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hr0 : 0 ≤ r) (hd0 : 0 ≤ d) :
    (1 : ℝ) / 4
      ≤ (lowerRightScoreMeasure r d).real (openUnitSquare (0, 0) c s) := by
  rw [lowerRightScoreMeasure_real_openUnitSquare_eq_upperRight c s r d]
  exact upperRightScoreMeasure_real_openUnitSquare_ge_quarter
    hs0 hsc hcircle hd0 hr0

lemma upperLeftScoreMeasure_real_openUnitSquare_ge_quarter
    {c s l d : ℝ}
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hl0 : 0 ≤ l) (hd0 : 0 ≤ d) :
    (1 : ℝ) / 4
      ≤ (upperLeftScoreMeasure l d).real (openUnitSquare (0, 0) c s) := by
  rw [upperLeftScoreMeasure_real_openUnitSquare_eq_upperRight c s l d]
  exact upperRightScoreMeasure_real_openUnitSquare_ge_quarter
    hs0 hsc hcircle hd0 hl0

lemma centeredDistanceScoreMeasure_real_openUnitSquare_ge_one_of_normalized
    {l r b t c s : ℝ}
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1) :
    (1 : ℝ)
      ≤ (centeredDistanceScoreMeasure l r b t).real
        (openUnitSquare (0, 0) c s) := by
  rw [centeredDistanceScoreMeasure_real_eq_quadrantMeasures_real
    (openUnitSquare (0, 0) c s) hl hr hb ht]
  have hLL :
      (1 : ℝ) / 4
        ≤ (lowerLeftScoreMeasure l b).real (openUnitSquare (0, 0) c s) :=
    lowerLeftScoreMeasure_real_openUnitSquare_ge_quarter
      hs0 hsc hcircle hl hb
  have hUL :
      (1 : ℝ) / 4
        ≤ (upperLeftScoreMeasure l t).real (openUnitSquare (0, 0) c s) :=
    upperLeftScoreMeasure_real_openUnitSquare_ge_quarter
      hs0 hsc hcircle hl ht
  have hLR :
      (1 : ℝ) / 4
        ≤ (lowerRightScoreMeasure r b).real (openUnitSquare (0, 0) c s) :=
    lowerRightScoreMeasure_real_openUnitSquare_ge_quarter
      hs0 hsc hcircle hr hb
  have hUR :
      (1 : ℝ) / 4
        ≤ (upperRightScoreMeasure r t).real (openUnitSquare (0, 0) c s) :=
    upperRightScoreMeasure_real_openUnitSquare_ge_quarter
      hs0 hsc hcircle hr ht
  nlinarith

lemma centeredDistanceScoreMeasure_real_openUnitSquare_neg_ge_one_of_normalized
    {l r b t c s : ℝ}
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1) :
    (1 : ℝ)
      ≤ (centeredDistanceScoreMeasure l r b t).real
        (openUnitSquare (0, 0) c (-s)) := by
  rw [← centeredDistanceScoreMeasure_map_reflectX l r b t]
  rw [map_measureReal_apply (by unfold reflectX; fun_prop)
    (measurableSet_openUnitSquare (0, 0) c (-s))]
  rw [reflectX_preimage_openUnitSquare_origin_neg c s]
  exact centeredDistanceScoreMeasure_real_openUnitSquare_ge_one_of_normalized
    hl hr ht hb hs0 hsc hcircle

lemma centeredDistanceScoreMeasure_real_openUnitSquare_ge_one_of_nonneg_first_abs_second_le
    {l r b t c s : ℝ}
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (habs : |s| ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1) :
    (1 : ℝ)
      ≤ (centeredDistanceScoreMeasure l r b t).real
        (openUnitSquare (0, 0) c s) := by
  by_cases hs0 : 0 ≤ s
  · have hsc : s ≤ c := by
      simpa [abs_of_nonneg hs0] using habs
    exact centeredDistanceScoreMeasure_real_openUnitSquare_ge_one_of_normalized
      hl hr hb ht hs0 hsc hcircle
  · have hs_nonpos : s ≤ 0 := le_of_not_ge hs0
    have hneg0 : 0 ≤ -s := by linarith
    have hneg_le : -s ≤ c := by
      simpa [abs_of_nonpos hs_nonpos] using habs
    have hcircle' : c ^ 2 + (-s) ^ 2 = 1 := by
      nlinarith [hcircle]
    simpa using
      (centeredDistanceScoreMeasure_real_openUnitSquare_neg_ge_one_of_normalized
        (l := l) (r := r) (b := b) (t := t) (c := c) (s := -s)
        hl hr hb ht hneg0 hneg_le hcircle')

lemma centeredDistanceScoreMeasure_real_openUnitSquare_ge_one
    {l r b t c s : ℝ}
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hcircle : c ^ 2 + s ^ 2 = 1) :
    (1 : ℝ)
      ≤ (centeredDistanceScoreMeasure l r b t).real
        (openUnitSquare (0, 0) c s) := by
  by_cases hle : |s| ≤ |c|
  · by_cases hc0 : 0 ≤ c
    · have habs : |s| ≤ c := by
        simpa [abs_of_nonneg hc0] using hle
      exact
        centeredDistanceScoreMeasure_real_openUnitSquare_ge_one_of_nonneg_first_abs_second_le
          hl hr hb ht habs hcircle
    · have hc_nonpos : c ≤ 0 := le_of_not_ge hc0
      rw [← openUnitSquare_neg_neg (0, 0) c s]
      have habs : |-s| ≤ -c := by
        simpa [abs_neg, abs_of_nonpos hc_nonpos] using hle
      have hcircle' : (-c) ^ 2 + (-s) ^ 2 = 1 := by
        nlinarith [hcircle]
      exact
        centeredDistanceScoreMeasure_real_openUnitSquare_ge_one_of_nonneg_first_abs_second_le
          (c := -c) (s := -s) hl hr hb ht habs hcircle'
  · have hgt : |c| < |s| := lt_of_not_ge hle
    by_cases hs0 : 0 ≤ s
    · rw [← openUnitSquare_quarterTurn' (0, 0) c s]
      have habs : |-c| ≤ s := by
        have hc_abs_le_s : |c| ≤ s := by
          simpa [abs_of_nonneg hs0] using le_of_lt hgt
        simpa [abs_neg] using hc_abs_le_s
      have hcircle' : s ^ 2 + (-c) ^ 2 = 1 := by
        nlinarith [hcircle]
      exact
        centeredDistanceScoreMeasure_real_openUnitSquare_ge_one_of_nonneg_first_abs_second_le
          (c := s) (s := -c) hl hr hb ht habs hcircle'
    · have hs_nonpos : s ≤ 0 := le_of_not_ge hs0
      rw [← openUnitSquare_quarterTurn (0, 0) c s]
      have habs : |c| ≤ -s := by
        simpa [abs_of_nonpos hs_nonpos] using le_of_lt hgt
      have hcircle' : (-s) ^ 2 + c ^ 2 = 1 := by
        nlinarith [hcircle]
      exact
        centeredDistanceScoreMeasure_real_openUnitSquare_ge_one_of_nonneg_first_abs_second_le
          (c := -s) (s := c) hl hr hb ht habs hcircle'

lemma centeredRectangleScoreMeasure_real_openUnitSquare_ge_one_of_normalized
    {a b : ℝ} {p : Point} {c s : ℝ}
    (hp : p ∈ RectangleScore.rectangle a b)
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1) :
    (1 : ℝ)
      ≤ (centeredRectangleScoreMeasure a b p).real
        (openUnitSquare (0, 0) c s) := by
  rcases center_distances_nonneg hp with ⟨hleft, hright, hbottom, htop⟩
  rw [centeredRectangleScoreMeasure_eq_centeredDistanceScoreMeasure]
  exact centeredDistanceScoreMeasure_real_openUnitSquare_ge_one_of_normalized
    hleft hright hbottom htop hs0 hsc hcircle

lemma centeredRectangleScoreMeasure_real_openUnitSquare_ge_one
    {a b : ℝ} {p : Point} {c s : ℝ}
    (hp : p ∈ RectangleScore.rectangle a b)
    (hcircle : c ^ 2 + s ^ 2 = 1) :
    (1 : ℝ)
      ≤ (centeredRectangleScoreMeasure a b p).real
        (openUnitSquare (0, 0) c s) := by
  rcases center_distances_nonneg hp with ⟨hleft, hright, hbottom, htop⟩
  rw [centeredRectangleScoreMeasure_eq_centeredDistanceScoreMeasure]
  exact centeredDistanceScoreMeasure_real_openUnitSquare_ge_one
    hleft hright hbottom htop hcircle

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

/--
The open disk of radius `1 / 2` around the center of a rotated unit square is
contained in the square interior.
-/
lemma mem_openUnitSquare_of_sqDistance_lt_quarter
    {p q : Point} {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hsmall : (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 < ((1 : ℝ) / 2) ^ 2) :
    q ∈ openUnitSquare p c s := by
  unfold openUnitSquare
  constructor
  · set x : ℝ := (q.1 - p.1) * c + (q.2 - p.2) * s with hx
    have hx_sq_le :
        x ^ 2 ≤ (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 := by
      have hnonneg :
          0 ≤ (-(q.1 - p.1) * s + (q.2 - p.2) * c) ^ 2 :=
        sq_nonneg _
      have hsum :
          x ^ 2 + (-(q.1 - p.1) * s + (q.2 - p.2) * c) ^ 2 =
            (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 := by
        rw [hx]
        nlinarith
      nlinarith
    have hx_lt : x ^ 2 < ((1 : ℝ) / 2) ^ 2 := by nlinarith
    change |x| < (1 : ℝ) / 2
    rw [abs_lt]
    constructor
    · nlinarith [sq_nonneg (x + (1 : ℝ) / 2)]
    · nlinarith [sq_nonneg (x - (1 : ℝ) / 2)]
  · set y : ℝ := -(q.1 - p.1) * s + (q.2 - p.2) * c with hy
    have hy_sq_le :
        y ^ 2 ≤ (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 := by
      have hnonneg :
          0 ≤ ((q.1 - p.1) * c + (q.2 - p.2) * s) ^ 2 :=
        sq_nonneg _
      have hsum :
          y ^ 2 + ((q.1 - p.1) * c + (q.2 - p.2) * s) ^ 2 =
            (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 := by
        rw [hy]
        nlinarith
      nlinarith
    have hy_lt : y ^ 2 < ((1 : ℝ) / 2) ^ 2 := by nlinarith
    change |y| < (1 : ℝ) / 2
    rw [abs_lt]
    constructor
    · nlinarith [sq_nonneg (y + (1 : ℝ) / 2)]
    · nlinarith [sq_nonneg (y - (1 : ℝ) / 2)]

/--
Any line through the center of a rotated unit square contributes the expected
open half-chord: moving a distance strictly less than `1 / 2` along any unit
direction stays inside the square.
-/
lemma centerLine_mem_openUnitSquare
    {p u : Point} {t c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1)
    (ht : |t| < (1 : ℝ) / 2) :
    ((p.1 + t * u.1, p.2 + t * u.2) : Point) ∈ openUnitSquare p c s := by
  apply mem_openUnitSquare_of_sqDistance_lt_quarter hcircle
  rw [abs_lt] at ht
  have ht_sq : t ^ 2 < ((1 : ℝ) / 2) ^ 2 := by
    nlinarith [sq_nonneg (t + (1 : ℝ) / 2), sq_nonneg (t - (1 : ℝ) / 2)]
  change ((p.1 + t * u.1) - p.1) ^ 2 + ((p.2 + t * u.2) - p.2) ^ 2 <
    ((1 : ℝ) / 2) ^ 2
  nlinarith

end RotatedSquare

end SquareFacts
