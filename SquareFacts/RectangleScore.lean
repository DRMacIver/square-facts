import SquareFacts.OneSquareScore
import Mathlib.MeasureTheory.Group.Measure

open scoped BigOperators ENNReal
open Set MeasureTheory

namespace SquareFacts

namespace RectangleScore

noncomputable section

abbrev Point := ℝ × ℝ

def rectangle (a b : ℝ) : Set Point :=
  Icc (0 : ℝ) a ×ˢ Icc (0 : ℝ) b

def bottomSide (a : ℝ) (s : Set Point) : Set ℝ :=
  {x | x ∈ Icc (0 : ℝ) a ∧ (x, 0) ∈ s}

def topSide (a b : ℝ) (s : Set Point) : Set ℝ :=
  {x | x ∈ Icc (0 : ℝ) a ∧ (x, b) ∈ s}

def leftSide (b : ℝ) (s : Set Point) : Set ℝ :=
  {y | y ∈ Icc (0 : ℝ) b ∧ (0, y) ∈ s}

def rightSide (a b : ℝ) (s : Set Point) : Set ℝ :=
  {y | y ∈ Icc (0 : ℝ) b ∧ (a, y) ∈ s}

def areaContribution (a b : ℝ) (s : Set Point) : ℝ :=
  volume.real (s ∩ rectangle a b)

def boundaryContribution (a b : ℝ) (s : Set Point) : ℝ :=
  volume.real (bottomSide a s)
    + volume.real (topSide a b s)
    + volume.real (leftSide b s)
    + volume.real (rightSide a b s)

def corners (a b : ℝ) : Fin 4 → Point
  | 0 => (0, 0)
  | 1 => (a, 0)
  | 2 => (0, b)
  | 3 => (a, b)

def cornerIndicator (a b : ℝ) (s : Set Point) (v : Fin 4) : ℝ := by
  classical
  exact if corners a b v ∈ s then (1 : ℝ) else 0

def cornerContribution (a b : ℝ) (s : Set Point) : ℝ :=
  ∑ v : Fin 4, cornerIndicator a b s v

def score (a b : ℝ) (s : Set Point) : ℝ :=
  areaContribution a b s + boundaryContribution a b s / 2
    + cornerContribution a b s / 4

def intervalScoreMeasure (lo hi : ℝ) : Measure ℝ :=
  volume.restrict (Icc lo hi)
    + ((1 : ℝ≥0∞) / 2) • Measure.dirac lo
    + ((1 : ℝ≥0∞) / 2) • Measure.dirac hi

def negativeIntervalScoreMeasure (l : ℝ) : Measure ℝ :=
  volume.restrict (Ioc (-l) 0)
    + ((1 : ℝ≥0∞) / 2) • Measure.dirac (-l)

def positiveIntervalScoreMeasure (r : ℝ) : Measure ℝ :=
  volume.restrict (Ioc 0 r)
    + ((1 : ℝ≥0∞) / 2) • Measure.dirac r

lemma volume_restrict_Ioc_map_neg (r : ℝ) :
    (volume.restrict (Ioc (0 : ℝ) r)).map Neg.neg
      = volume.restrict (Ioc (-r) 0) := by
  rw [← restrict_Ico_eq_restrict_Ioc (μ := volume) (a := -r) (b := 0)]
  conv_rhs =>
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    rw [measurableEmbedding_neg.restrict_map]
  have hpre : Neg.neg ⁻¹' Ico (-r) 0 = Ioc (0 : ℝ) r := by
    ext x
    constructor
    · intro hx
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    · intro hx
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [hpre]

lemma positiveIntervalScoreMeasure_map_neg (r : ℝ) :
    (positiveIntervalScoreMeasure r).map Neg.neg
      = negativeIntervalScoreMeasure r := by
  unfold positiveIntervalScoreMeasure negativeIntervalScoreMeasure
  rw [Measure.map_add _ _ (by fun_prop)]
  rw [volume_restrict_Ioc_map_neg r]
  rw [Measure.map_smul, Measure.map_dirac]

lemma volume_restrict_Icc_map_neg (l r : ℝ) :
    (volume.restrict (Icc (-l) r)).map Neg.neg
      = volume.restrict (Icc (-r) l) := by
  conv_rhs =>
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    rw [measurableEmbedding_neg.restrict_map]
  have hpre : Neg.neg ⁻¹' Icc (-r) l = Icc (-l) r := by
    ext x
    constructor
    · intro hx
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    · intro hx
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [hpre]

lemma intervalScoreMeasure_map_neg (l r : ℝ) :
    (intervalScoreMeasure (-l) r).map Neg.neg
      = intervalScoreMeasure (-r) l := by
  unfold intervalScoreMeasure
  rw [Measure.map_add _ _ (by fun_prop)]
  rw [Measure.map_add _ _ (by fun_prop)]
  rw [volume_restrict_Icc_map_neg l r]
  rw [Measure.map_smul, Measure.map_smul]
  rw [Measure.map_dirac, Measure.map_dirac]
  abel_nf

instance negativeIntervalScoreMeasure.instSFinite (l : ℝ) :
    SFinite (negativeIntervalScoreMeasure l) := by
  unfold negativeIntervalScoreMeasure
  infer_instance

instance positiveIntervalScoreMeasure.instSFinite (r : ℝ) :
    SFinite (positiveIntervalScoreMeasure r) := by
  unfold positiveIntervalScoreMeasure
  infer_instance

instance negativeIntervalScoreMeasure.instIsFiniteMeasure (l : ℝ) :
    IsFiniteMeasure (negativeIntervalScoreMeasure l) where
  measure_univ_lt_top := by
    unfold negativeIntervalScoreMeasure
    simp [Measure.add_apply, Measure.smul_apply, ENNReal.add_lt_top]

instance positiveIntervalScoreMeasure.instIsFiniteMeasure (r : ℝ) :
    IsFiniteMeasure (positiveIntervalScoreMeasure r) where
  measure_univ_lt_top := by
    unfold positiveIntervalScoreMeasure
    simp [Measure.add_apply, Measure.smul_apply, ENNReal.add_lt_top]

instance intervalScoreMeasure.instSFinite (lo hi : ℝ) :
    SFinite (intervalScoreMeasure lo hi) := by
  unfold intervalScoreMeasure
  infer_instance

instance intervalScoreMeasure.instIsFiniteMeasure (lo hi : ℝ) :
    IsFiniteMeasure (intervalScoreMeasure lo hi) where
  measure_univ_lt_top := by
    unfold intervalScoreMeasure
    simp [Measure.add_apply, Measure.smul_apply, ENNReal.add_lt_top]

lemma volume_restrict_Icc_eq_negative_add_positive
    {l r : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) :
    volume.restrict (Icc (-l) r)
      = volume.restrict (Ioc (-l) 0) + volume.restrict (Ioc 0 r) := by
  rw [← restrict_Ioc_eq_restrict_Icc (μ := volume) (a := -l) (b := r)]
  have hdisj : Disjoint (Ioc (-l) 0) (Ioc (0 : ℝ) r) := by
    rw [disjoint_left]
    intro x hx hy
    linarith [hx.2, hy.1]
  rw [← Measure.restrict_union hdisj measurableSet_Ioc]
  rw [Ioc_union_Ioc_eq_Ioc (by linarith) hr]

lemma intervalScoreMeasure_eq_negative_add_positive
    {l r : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) :
    intervalScoreMeasure (-l) r
      = negativeIntervalScoreMeasure l + positiveIntervalScoreMeasure r := by
  unfold intervalScoreMeasure negativeIntervalScoreMeasure positiveIntervalScoreMeasure
  rw [volume_restrict_Icc_eq_negative_add_positive hl hr]
  abel

def productRectangleScoreMeasure (a b : ℝ) : Measure Point :=
  (intervalScoreMeasure 0 a).prod (intervalScoreMeasure 0 b)

instance productRectangleScoreMeasure.instIsFiniteMeasure (a b : ℝ) :
    IsFiniteMeasure (productRectangleScoreMeasure a b) := by
  unfold productRectangleScoreMeasure
  infer_instance

lemma volume_restrict_Icc_map_sub (a x : ℝ) :
    (volume.restrict (Icc (0 : ℝ) a)).map (fun t : ℝ => t - x)
      = volume.restrict (Icc (-x) (a - x)) := by
  let f : ℝ → ℝ := fun t => t - x
  have hf : Measurable f := by fun_prop
  have hpre : f ⁻¹' Icc (-x) (a - x) = Icc (0 : ℝ) a := by
    ext t
    dsimp [f]
    constructor <;> intro h
    · exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hrestrict :
      (volume.map f).restrict (Icc (-x) (a - x))
        =
      (volume.restrict (Icc (0 : ℝ) a)).map f := by
    rw [Measure.restrict_map hf measurableSet_Icc, hpre]
  have hmap : volume.map f = volume := by
    dsimp [f]
    simpa [sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure ℝ) (-x)).map_eq
  rw [← hrestrict, hmap]

lemma intervalScoreMeasure_map_sub (a x : ℝ) :
    (intervalScoreMeasure 0 a).map (fun t : ℝ => t - x)
      = intervalScoreMeasure (-x) (a - x) := by
  unfold intervalScoreMeasure
  rw [Measure.map_add _ _ (by fun_prop)]
  rw [Measure.map_add _ _ (by fun_prop)]
  rw [volume_restrict_Icc_map_sub a x]
  rw [Measure.map_smul, Measure.map_smul]
  rw [Measure.map_dirac, Measure.map_dirac]
  simp

def interiorScoreMeasure (a b : ℝ) : Measure Point :=
  volume.restrict (rectangle a b)

def bottomScoreMeasure (a : ℝ) : Measure Point :=
  ((1 : ℝ≥0∞) / 2) •
    ((volume.restrict (Icc (0 : ℝ) a)).map fun x : ℝ => (x, 0))

def topScoreMeasure (a b : ℝ) : Measure Point :=
  ((1 : ℝ≥0∞) / 2) •
    ((volume.restrict (Icc (0 : ℝ) a)).map fun x : ℝ => (x, b))

def leftScoreMeasure (b : ℝ) : Measure Point :=
  ((1 : ℝ≥0∞) / 2) •
    ((volume.restrict (Icc (0 : ℝ) b)).map fun y : ℝ => (0, y))

def rightScoreMeasure (a b : ℝ) : Measure Point :=
  ((1 : ℝ≥0∞) / 2) •
    ((volume.restrict (Icc (0 : ℝ) b)).map fun y : ℝ => (a, y))

def cornerScoreMeasure (a b : ℝ) : Measure Point :=
  ((1 : ℝ≥0∞) / 4) • Measure.dirac (0, 0)
    + ((1 : ℝ≥0∞) / 4) • Measure.dirac (a, 0)
    + ((1 : ℝ≥0∞) / 4) • Measure.dirac (0, b)
    + ((1 : ℝ≥0∞) / 4) • Measure.dirac (a, b)

/--
The measure whose mass on a square is the rectangle score.  This is the
expanded form of the product measure with Lebesgue mass on the rectangle
interior and atoms of mass `1 / 2` on each endpoint of each coordinate
interval.
-/
def rectangleScoreMeasure (a b : ℝ) : Measure Point :=
  interiorScoreMeasure a b
    + bottomScoreMeasure a
    + topScoreMeasure a b
    + leftScoreMeasure b
    + rightScoreMeasure a b
    + cornerScoreMeasure a b

lemma productRectangleScoreMeasure_eq_rectangleScoreMeasure (a b : ℝ) :
    productRectangleScoreMeasure a b = rectangleScoreMeasure a b := by
  unfold productRectangleScoreMeasure intervalScoreMeasure rectangleScoreMeasure
    interiorScoreMeasure bottomScoreMeasure topScoreMeasure leftScoreMeasure
    rightScoreMeasure cornerScoreMeasure rectangle
  simp only [Measure.add_prod, Measure.prod_add, Measure.prod_restrict,
    Measure.prod_smul_right, Measure.prod_smul_left, Measure.prod_dirac,
    Measure.dirac_prod]
  repeat rw [Measure.map_add _ _ (by fun_prop)]
  repeat rw [Measure.map_smul]
  repeat rw [Measure.map_dirac]
  ext s hs
  rw [← Measure.volume_eq_prod ℝ ℝ]
  simp [Measure.add_apply, Measure.smul_apply]
  ring_nf
  have hcoeff : (2⁻¹ : ℝ≥0∞) ^ 2 = 4⁻¹ := by
    apply (ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)).mp
    norm_num [ENNReal.toReal_pow]
  rw [hcoeff]
  simp [mul_comm]

private lemma ennreal_toReal_half :
    (((1 : ℝ≥0∞) / 2).toReal : ℝ) = (1 : ℝ) / 2 := by
  norm_num

private lemma ennreal_toReal_quarter :
    (((1 : ℝ≥0∞) / 4).toReal : ℝ) = (1 : ℝ) / 4 := by
  norm_num

lemma measurableSet_rectangle : MeasurableSet (rectangle a b) :=
  measurableSet_Icc.prod measurableSet_Icc

lemma measurableSet_bottomSide {s : Set Point} (hs : MeasurableSet s) :
    MeasurableSet (bottomSide a s) := by
  unfold bottomSide
  refine measurableSet_Icc.inter ?_
  exact hs.preimage (by fun_prop)

lemma measurableSet_topSide {s : Set Point} (hs : MeasurableSet s) :
    MeasurableSet (topSide a b s) := by
  unfold topSide
  refine measurableSet_Icc.inter ?_
  exact hs.preimage (by fun_prop)

lemma measurableSet_leftSide {s : Set Point} (hs : MeasurableSet s) :
    MeasurableSet (leftSide b s) := by
  unfold leftSide
  refine measurableSet_Icc.inter ?_
  exact hs.preimage (by fun_prop)

lemma measurableSet_rightSide {s : Set Point} (hs : MeasurableSet s) :
    MeasurableSet (rightSide a b s) := by
  unfold rightSide
  refine measurableSet_Icc.inter ?_
  exact hs.preimage (by fun_prop)

lemma interiorScoreMeasure_real {s : Set Point} (hs : MeasurableSet s) :
    (interiorScoreMeasure a b).real s = areaContribution a b s := by
  unfold interiorScoreMeasure areaContribution
  rw [measureReal_restrict_apply hs]

lemma bottomScoreMeasure_real {s : Set Point} (hs : MeasurableSet s) :
    (bottomScoreMeasure a).real s = volume.real (bottomSide a s) / 2 := by
  unfold bottomScoreMeasure
  rw [measureReal_ennreal_smul_apply]
  rw [map_measureReal_apply (by fun_prop) hs]
  rw [measureReal_restrict_apply (hs.preimage (by fun_prop))]
  have hset :
      ((fun x : ℝ => (x, 0)) ⁻¹' s) ∩ Icc (0 : ℝ) a = bottomSide a s := by
    ext x
    simp [bottomSide, and_comm, and_assoc]
  rw [hset]
  rw [ennreal_toReal_half]
  ring

lemma topScoreMeasure_real {s : Set Point} (hs : MeasurableSet s) :
    (topScoreMeasure a b).real s = volume.real (topSide a b s) / 2 := by
  unfold topScoreMeasure
  rw [measureReal_ennreal_smul_apply]
  rw [map_measureReal_apply (by fun_prop) hs]
  rw [measureReal_restrict_apply (hs.preimage (by fun_prop))]
  have hset :
      ((fun x : ℝ => (x, b)) ⁻¹' s) ∩ Icc (0 : ℝ) a = topSide a b s := by
    ext x
    simp [topSide, and_comm, and_assoc]
  rw [hset]
  rw [ennreal_toReal_half]
  ring

lemma leftScoreMeasure_real {s : Set Point} (hs : MeasurableSet s) :
    (leftScoreMeasure b).real s = volume.real (leftSide b s) / 2 := by
  unfold leftScoreMeasure
  rw [measureReal_ennreal_smul_apply]
  rw [map_measureReal_apply (by fun_prop) hs]
  rw [measureReal_restrict_apply (hs.preimage (by fun_prop))]
  have hset :
      ((fun y : ℝ => (0, y)) ⁻¹' s) ∩ Icc (0 : ℝ) b = leftSide b s := by
    ext y
    simp [leftSide, and_comm, and_assoc]
  rw [hset]
  rw [ennreal_toReal_half]
  ring

lemma rightScoreMeasure_real {s : Set Point} (hs : MeasurableSet s) :
    (rightScoreMeasure a b).real s = volume.real (rightSide a b s) / 2 := by
  unfold rightScoreMeasure
  rw [measureReal_ennreal_smul_apply]
  rw [map_measureReal_apply (by fun_prop) hs]
  rw [measureReal_restrict_apply (hs.preimage (by fun_prop))]
  have hset :
      ((fun y : ℝ => (a, y)) ⁻¹' s) ∩ Icc (0 : ℝ) b = rightSide a b s := by
    ext y
    simp [rightSide, and_comm, and_assoc]
  rw [hset]
  rw [ennreal_toReal_half]
  ring

lemma cornerScoreMeasure_real (a b : ℝ) (s : Set Point) :
    (cornerScoreMeasure a b).real s = cornerContribution a b s / 4 := by
  classical
  let A : Measure Point := ((1 : ℝ≥0∞) / 4) • Measure.dirac (0, 0)
  let B : Measure Point := ((1 : ℝ≥0∞) / 4) • Measure.dirac (a, 0)
  let C : Measure Point := ((1 : ℝ≥0∞) / 4) • Measure.dirac (0, b)
  let D : Measure Point := ((1 : ℝ≥0∞) / 4) • Measure.dirac (a, b)
  unfold cornerScoreMeasure
  change (A + B + C + D).real s = cornerContribution a b s / 4
  have hA : A s ≠ ∞ := by
    dsimp [A]
    by_cases hp : (0, 0) ∈ s <;> simp [Measure.dirac_apply, hp]
  have hB : B s ≠ ∞ := by
    dsimp [B]
    by_cases hp : (a, 0) ∈ s <;> simp [Measure.dirac_apply, hp]
  have hC : C s ≠ ∞ := by
    dsimp [C]
    by_cases hp : (0, b) ∈ s <;> simp [Measure.dirac_apply, hp]
  have hD : D s ≠ ∞ := by
    dsimp [D]
    by_cases hp : (a, b) ∈ s <;> simp [Measure.dirac_apply, hp]
  have hAB : (A + B) s ≠ ∞ := by
    simpa [Measure.add_apply] using ENNReal.add_ne_top.2 ⟨hA, hB⟩
  have hABC : (A + B + C) s ≠ ∞ := by
    simpa [Measure.add_apply, add_assoc] using ENNReal.add_ne_top.2 ⟨hAB, hC⟩
  rw [measureReal_add_apply (μ₁ := A + B + C) (μ₂ := D) hABC hD]
  rw [measureReal_add_apply (μ₁ := A + B) (μ₂ := C) hAB hC]
  rw [measureReal_add_apply (μ₁ := A) (μ₂ := B) hA hB]
  have hdirac (p : Point) : (Measure.dirac p).real s = if p ∈ s then 1 else 0 := by
    by_cases hp : p ∈ s <;> simp [Measure.real, hp]
  dsimp [A, B, C, D]
  rw [measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply,
    measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply]
  rw [ennreal_toReal_quarter]
  rw [hdirac (0, 0), hdirac (a, 0), hdirac (0, b), hdirac (a, b)]
  unfold cornerContribution cornerIndicator corners
  rw [Fin.sum_univ_four]
  simp [div_eq_mul_inv]
  split_ifs <;> ring

private lemma intervalMapHalfMeasure_apply_ne_top
    (l r : ℝ) (f : ℝ → Point) (hf : Measurable f) (s : Set Point) :
    (((1 : ℝ≥0∞) / 2) • ((volume.restrict (Icc l r)).map f)) s ≠ ∞ := by
  have hbase_univ : ((volume.restrict (Icc l r)).map f) Set.univ ≠ ∞ := by
    rw [Measure.map_apply hf MeasurableSet.univ]
    have hrestrict_univ : (volume.restrict (Icc l r)) Set.univ ≠ ∞ := by
      rw [Measure.restrict_apply MeasurableSet.univ]
      simp
    simp
  have hbase : ((volume.restrict (Icc l r)).map f) s ≠ ∞ :=
    measure_ne_top_of_subset (subset_univ s) hbase_univ
  rw [Measure.smul_apply]
  exact ENNReal.mul_ne_top (by norm_num) hbase

lemma interiorScoreMeasure_apply_ne_top (a b : ℝ) {s : Set Point}
    (hs : MeasurableSet s) :
    interiorScoreMeasure a b s ≠ ∞ := by
  unfold interiorScoreMeasure
  rw [Measure.restrict_apply hs]
  have hrect : volume (rectangle a b) ≠ ∞ := by
    unfold rectangle
    exact (isCompact_Icc.prod isCompact_Icc).measure_ne_top
  exact measure_ne_top_of_subset inter_subset_right hrect

lemma bottomScoreMeasure_apply_ne_top (a : ℝ) (s : Set Point) :
    bottomScoreMeasure a s ≠ ∞ := by
  unfold bottomScoreMeasure
  exact intervalMapHalfMeasure_apply_ne_top 0 a (fun x : ℝ => (x, 0)) (by fun_prop) s

lemma topScoreMeasure_apply_ne_top (a b : ℝ) (s : Set Point) :
    topScoreMeasure a b s ≠ ∞ := by
  unfold topScoreMeasure
  exact intervalMapHalfMeasure_apply_ne_top 0 a (fun x : ℝ => (x, b)) (by fun_prop) s

lemma leftScoreMeasure_apply_ne_top (b : ℝ) (s : Set Point) :
    leftScoreMeasure b s ≠ ∞ := by
  unfold leftScoreMeasure
  exact intervalMapHalfMeasure_apply_ne_top 0 b (fun y : ℝ => (0, y)) (by fun_prop) s

lemma rightScoreMeasure_apply_ne_top (a b : ℝ) (s : Set Point) :
    rightScoreMeasure a b s ≠ ∞ := by
  unfold rightScoreMeasure
  exact intervalMapHalfMeasure_apply_ne_top 0 b (fun y : ℝ => (a, y)) (by fun_prop) s

private lemma quarterDirac_apply_ne_top (p : Point) (s : Set Point) :
    (((1 : ℝ≥0∞) / 4) • Measure.dirac p) s ≠ ∞ := by
  rw [Measure.smul_apply]
  refine ENNReal.mul_ne_top (by norm_num) ?_
  by_cases hp : p ∈ s <;> simp [Measure.dirac_apply, hp]

lemma cornerScoreMeasure_apply_ne_top (a b : ℝ) (s : Set Point) :
    cornerScoreMeasure a b s ≠ ∞ := by
  let A : Measure Point := ((1 : ℝ≥0∞) / 4) • Measure.dirac (0, 0)
  let B : Measure Point := ((1 : ℝ≥0∞) / 4) • Measure.dirac (a, 0)
  let C : Measure Point := ((1 : ℝ≥0∞) / 4) • Measure.dirac (0, b)
  let D : Measure Point := ((1 : ℝ≥0∞) / 4) • Measure.dirac (a, b)
  have hA : A s ≠ ∞ := by
    dsimp [A]
    exact quarterDirac_apply_ne_top (0, 0) s
  have hB : B s ≠ ∞ := by
    dsimp [B]
    exact quarterDirac_apply_ne_top (a, 0) s
  have hC : C s ≠ ∞ := by
    dsimp [C]
    exact quarterDirac_apply_ne_top (0, b) s
  have hD : D s ≠ ∞ := by
    dsimp [D]
    exact quarterDirac_apply_ne_top (a, b) s
  unfold cornerScoreMeasure
  change (A + B + C + D) s ≠ ∞
  have hAB : (A + B) s ≠ ∞ := by
    simpa [Measure.add_apply] using ENNReal.add_ne_top.2 ⟨hA, hB⟩
  have hABC : (A + B + C) s ≠ ∞ := by
    simpa [Measure.add_apply, add_assoc] using ENNReal.add_ne_top.2 ⟨hAB, hC⟩
  simpa [Measure.add_apply, add_assoc] using ENNReal.add_ne_top.2 ⟨hABC, hD⟩

lemma rectangleScoreMeasure_real {s : Set Point} (hs : MeasurableSet s) :
    (rectangleScoreMeasure a b).real s = score a b s := by
  let I : Measure Point := interiorScoreMeasure a b
  let BM : Measure Point := bottomScoreMeasure a
  let T : Measure Point := topScoreMeasure a b
  let L : Measure Point := leftScoreMeasure b
  let R : Measure Point := rightScoreMeasure a b
  let C : Measure Point := cornerScoreMeasure a b
  have hI : I s ≠ ∞ := by
    dsimp [I]
    exact interiorScoreMeasure_apply_ne_top a b hs
  have hBM : BM s ≠ ∞ := by
    dsimp [BM]
    exact bottomScoreMeasure_apply_ne_top a s
  have hT : T s ≠ ∞ := by
    dsimp [T]
    exact topScoreMeasure_apply_ne_top a b s
  have hL : L s ≠ ∞ := by
    dsimp [L]
    exact leftScoreMeasure_apply_ne_top b s
  have hR : R s ≠ ∞ := by
    dsimp [R]
    exact rightScoreMeasure_apply_ne_top a b s
  have hC : C s ≠ ∞ := by
    dsimp [C]
    exact cornerScoreMeasure_apply_ne_top a b s
  have hIBM : (I + BM) s ≠ ∞ := by
    simpa [Measure.add_apply] using ENNReal.add_ne_top.2 ⟨hI, hBM⟩
  have hIBMT : (I + BM + T) s ≠ ∞ := by
    simpa [Measure.add_apply, add_assoc] using ENNReal.add_ne_top.2 ⟨hIBM, hT⟩
  have hIBMTL : (I + BM + T + L) s ≠ ∞ := by
    simpa [Measure.add_apply, add_assoc] using ENNReal.add_ne_top.2 ⟨hIBMT, hL⟩
  have hIBMTLR : (I + BM + T + L + R) s ≠ ∞ := by
    simpa [Measure.add_apply, add_assoc] using ENNReal.add_ne_top.2 ⟨hIBMTL, hR⟩
  unfold rectangleScoreMeasure score boundaryContribution
  change (I + BM + T + L + R + C).real s =
    areaContribution a b s +
      (volume.real (bottomSide a s) + volume.real (topSide a b s) +
          volume.real (leftSide b s) + volume.real (rightSide a b s)) /
        2 +
    cornerContribution a b s / 4
  rw [measureReal_add_apply (μ₁ := I + BM + T + L + R) (μ₂ := C) hIBMTLR hC]
  rw [measureReal_add_apply (μ₁ := I + BM + T + L) (μ₂ := R) hIBMTL hR]
  rw [measureReal_add_apply (μ₁ := I + BM + T) (μ₂ := L) hIBMT hL]
  rw [measureReal_add_apply (μ₁ := I + BM) (μ₂ := T) hIBM hT]
  rw [measureReal_add_apply (μ₁ := I) (μ₂ := BM) hI hBM]
  dsimp [I, BM, T, L, R, C]
  rw [interiorScoreMeasure_real (a := a) (b := b) hs,
    bottomScoreMeasure_real (a := a) hs,
    topScoreMeasure_real (a := a) (b := b) hs,
    leftScoreMeasure_real (b := b) hs,
    rightScoreMeasure_real (a := a) (b := b) hs,
    cornerScoreMeasure_real a b s]
  ring

lemma productRectangleScoreMeasure_real {s : Set Point} (hs : MeasurableSet s) :
    (productRectangleScoreMeasure a b).real s = score a b s := by
  rw [productRectangleScoreMeasure_eq_rectangleScoreMeasure]
  exact rectangleScoreMeasure_real (a := a) (b := b) hs

lemma productRectangleScoreMeasure_apply_ne_top (a b : ℝ) (s : Set Point) :
    productRectangleScoreMeasure a b s ≠ ∞ :=
  ne_of_lt (measure_lt_top (productRectangleScoreMeasure a b) s)

lemma score_mono {s t : Set Point}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t) :
    score a b s ≤ score a b t := by
  rw [← productRectangleScoreMeasure_real (a := a) (b := b) hs]
  rw [← productRectangleScoreMeasure_real (a := a) (b := b) ht]
  exact measureReal_mono hst
    (h₂ := productRectangleScoreMeasure_apply_ne_top a b t)

lemma pairwiseDisjoint_inter_rectangle
    {ι : Type*} {sets : ι → Set Point}
    (hdisj : Pairwise (fun i j => Disjoint (sets i) (sets j))) :
    Pairwise (fun i j => Disjoint (sets i ∩ rectangle a b) (sets j ∩ rectangle a b)) := by
  intro i j hij
  exact (hdisj hij).mono inter_subset_left inter_subset_left

lemma pairwiseDisjoint_bottomSide
    {ι : Type*} {sets : ι → Set Point}
    (hdisj : Pairwise (fun i j => Disjoint (sets i) (sets j))) :
    Pairwise (fun i j => Disjoint (bottomSide a (sets i)) (bottomSide a (sets j))) := by
  intro i j hij
  rw [disjoint_left]
  intro x hxi hxj
  exact (hdisj hij).le_bot ⟨hxi.2, hxj.2⟩

lemma pairwiseDisjoint_topSide
    {ι : Type*} {sets : ι → Set Point}
    (hdisj : Pairwise (fun i j => Disjoint (sets i) (sets j))) :
    Pairwise (fun i j => Disjoint (topSide a b (sets i)) (topSide a b (sets j))) := by
  intro i j hij
  rw [disjoint_left]
  intro x hxi hxj
  exact (hdisj hij).le_bot ⟨hxi.2, hxj.2⟩

lemma pairwiseDisjoint_leftSide
    {ι : Type*} {sets : ι → Set Point}
    (hdisj : Pairwise (fun i j => Disjoint (sets i) (sets j))) :
    Pairwise (fun i j => Disjoint (leftSide b (sets i)) (leftSide b (sets j))) := by
  intro i j hij
  rw [disjoint_left]
  intro y hyi hyj
  exact (hdisj hij).le_bot ⟨hyi.2, hyj.2⟩

lemma pairwiseDisjoint_rightSide
    {ι : Type*} {sets : ι → Set Point}
    (hdisj : Pairwise (fun i j => Disjoint (sets i) (sets j))) :
    Pairwise (fun i j => Disjoint (rightSide a b (sets i)) (rightSide a b (sets j))) := by
  intro i j hij
  rw [disjoint_left]
  intro y hyi hyj
  exact (hdisj hij).le_bot ⟨hyi.2, hyj.2⟩

lemma iUnion_inter_rectangle_subset {ι : Type*} (sets : ι → Set Point) :
    (⋃ i, sets i ∩ rectangle a b) ⊆ rectangle a b := by
  intro p hp
  rcases mem_iUnion.1 hp with ⟨i, hi⟩
  exact hi.2

lemma iUnion_bottomSide_subset {ι : Type*} (sets : ι → Set Point) :
    (⋃ i, bottomSide a (sets i)) ⊆ Icc (0 : ℝ) a := by
  intro x hx
  rcases mem_iUnion.1 hx with ⟨i, hi⟩
  exact hi.1

lemma iUnion_topSide_subset {ι : Type*} (sets : ι → Set Point) :
    (⋃ i, topSide a b (sets i)) ⊆ Icc (0 : ℝ) a := by
  intro x hx
  rcases mem_iUnion.1 hx with ⟨i, hi⟩
  exact hi.1

lemma iUnion_leftSide_subset {ι : Type*} (sets : ι → Set Point) :
    (⋃ i, leftSide b (sets i)) ⊆ Icc (0 : ℝ) b := by
  intro y hy
  rcases mem_iUnion.1 hy with ⟨i, hi⟩
  exact hi.1

lemma iUnion_rightSide_subset {ι : Type*} (sets : ι → Set Point) :
    (⋃ i, rightSide a b (sets i)) ⊆ Icc (0 : ℝ) b := by
  intro y hy
  rcases mem_iUnion.1 hy with ⟨i, hi⟩
  exact hi.1

lemma rectangle_area_le (ha : 0 ≤ a) (hb : 0 ≤ b) :
    volume.real (rectangle a b) ≤ a * b := by
  have hprod :
      volume.real (rectangle a b)
        = (volume.real (Icc (0 : ℝ) a)) * (volume.real (Icc (0 : ℝ) b)) := by
    rw [rectangle, Measure.volume_eq_prod ℝ ℝ]
    rw [MeasureTheory.measureReal_prod_prod]
  rw [hprod, Real.volume_real_Icc_of_le ha, Real.volume_real_Icc_of_le hb]
  nlinarith

lemma side_length_le_self (ha : 0 ≤ a) :
    volume.real (Icc (0 : ℝ) a) ≤ a := by
  rw [Real.volume_real_Icc_of_le ha]
  linarith

lemma rectangle_measure_ne_top (a b : ℝ) :
    volume (rectangle a b) ≠ ∞ := by
  rw [rectangle]
  exact (isCompact_Icc.prod isCompact_Icc).measure_ne_top

lemma interval_measure_ne_top (a b : ℝ) :
    volume (Icc a b) ≠ ∞ :=
  isCompact_Icc.measure_ne_top

lemma bottomSide_subset_Icc (a : ℝ) (s : Set Point) :
    bottomSide a s ⊆ Icc (0 : ℝ) a := by
  intro x hx
  exact hx.1

lemma topSide_subset_Icc (a b : ℝ) (s : Set Point) :
    topSide a b s ⊆ Icc (0 : ℝ) a := by
  intro x hx
  exact hx.1

lemma leftSide_subset_Icc (b : ℝ) (s : Set Point) :
    leftSide b s ⊆ Icc (0 : ℝ) b := by
  intro y hy
  exact hy.1

lemma rightSide_subset_Icc (a b : ℝ) (s : Set Point) :
    rightSide a b s ⊆ Icc (0 : ℝ) b := by
  intro y hy
  exact hy.1

lemma area_sum_le
    {ι : Type*} [Fintype ι] {sets : ι → Set Point}
    (hmeas : ∀ i, MeasurableSet (sets i))
    (hdisj : Pairwise (fun i j => Disjoint (sets i) (sets j)))
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∑ i, areaContribution a b (sets i)) ≤ a * b := by
  have hmeas' : ∀ i, MeasurableSet (sets i ∩ rectangle a b) := fun i =>
    (hmeas i).inter measurableSet_rectangle
  have hfinite' : ∀ i, volume (sets i ∩ rectangle a b) ≠ ∞ := fun _ =>
    measure_ne_top_of_subset inter_subset_right (rectangle_measure_ne_top a b)
  calc
    (∑ i, areaContribution a b (sets i))
        = volume.real (⋃ i, sets i ∩ rectangle a b) := by
      rw [MeasureTheory.measureReal_iUnion_fintype
        (hn := pairwiseDisjoint_inter_rectangle hdisj)
        (h := hmeas') (h' := hfinite')]
      simp [areaContribution]
    _ ≤ volume.real (rectangle a b) :=
      measureReal_mono (iUnion_inter_rectangle_subset sets)
        (h₂ := rectangle_measure_ne_top a b)
    _ ≤ a * b := rectangle_area_le ha hb

lemma bottom_sum_le
    {ι : Type*} [Fintype ι] {sets : ι → Set Point}
    (hmeas : ∀ i, MeasurableSet (sets i))
    (hdisj : Pairwise (fun i j => Disjoint (sets i) (sets j)))
    (ha : 0 ≤ a) :
    (∑ i, volume.real (bottomSide a (sets i))) ≤ a := by
  calc
    (∑ i, volume.real (bottomSide a (sets i)))
        = volume.real (⋃ i, bottomSide a (sets i)) := by
      have hfinite' : ∀ i, volume (bottomSide a (sets i)) ≠ ∞ := fun i =>
        measure_ne_top_of_subset (bottomSide_subset_Icc a (sets i))
          (interval_measure_ne_top (0 : ℝ) a)
      rw [MeasureTheory.measureReal_iUnion_fintype
        (hn := pairwiseDisjoint_bottomSide hdisj)
        (h := fun i => measurableSet_bottomSide (hmeas i)) (h' := hfinite')]
    _ ≤ volume.real (Icc (0 : ℝ) a) :=
      measureReal_mono (iUnion_bottomSide_subset sets)
        (h₂ := interval_measure_ne_top (0 : ℝ) a)
    _ ≤ a := side_length_le_self ha

lemma top_sum_le
    {ι : Type*} [Fintype ι] {sets : ι → Set Point}
    (hmeas : ∀ i, MeasurableSet (sets i))
    (hdisj : Pairwise (fun i j => Disjoint (sets i) (sets j)))
    (ha : 0 ≤ a) :
    (∑ i, volume.real (topSide a b (sets i))) ≤ a := by
  calc
    (∑ i, volume.real (topSide a b (sets i)))
        = volume.real (⋃ i, topSide a b (sets i)) := by
      have hfinite' : ∀ i, volume (topSide a b (sets i)) ≠ ∞ := fun i =>
        measure_ne_top_of_subset (topSide_subset_Icc a b (sets i))
          (interval_measure_ne_top (0 : ℝ) a)
      rw [MeasureTheory.measureReal_iUnion_fintype
        (hn := pairwiseDisjoint_topSide hdisj)
        (h := fun i => measurableSet_topSide (hmeas i)) (h' := hfinite')]
    _ ≤ volume.real (Icc (0 : ℝ) a) :=
      measureReal_mono (iUnion_topSide_subset sets)
        (h₂ := interval_measure_ne_top (0 : ℝ) a)
    _ ≤ a := side_length_le_self ha

lemma left_sum_le
    {ι : Type*} [Fintype ι] {sets : ι → Set Point}
    (hmeas : ∀ i, MeasurableSet (sets i))
    (hdisj : Pairwise (fun i j => Disjoint (sets i) (sets j)))
    (hb : 0 ≤ b) :
    (∑ i, volume.real (leftSide b (sets i))) ≤ b := by
  calc
    (∑ i, volume.real (leftSide b (sets i)))
        = volume.real (⋃ i, leftSide b (sets i)) := by
      have hfinite' : ∀ i, volume (leftSide b (sets i)) ≠ ∞ := fun i =>
        measure_ne_top_of_subset (leftSide_subset_Icc b (sets i))
          (interval_measure_ne_top (0 : ℝ) b)
      rw [MeasureTheory.measureReal_iUnion_fintype
        (hn := pairwiseDisjoint_leftSide hdisj)
        (h := fun i => measurableSet_leftSide (hmeas i)) (h' := hfinite')]
    _ ≤ volume.real (Icc (0 : ℝ) b) :=
      measureReal_mono (iUnion_leftSide_subset sets)
        (h₂ := interval_measure_ne_top (0 : ℝ) b)
    _ ≤ b := side_length_le_self hb

lemma right_sum_le
    {ι : Type*} [Fintype ι] {sets : ι → Set Point}
    (hmeas : ∀ i, MeasurableSet (sets i))
    (hdisj : Pairwise (fun i j => Disjoint (sets i) (sets j)))
    (hb : 0 ≤ b) :
    (∑ i, volume.real (rightSide a b (sets i))) ≤ b := by
  calc
    (∑ i, volume.real (rightSide a b (sets i)))
        = volume.real (⋃ i, rightSide a b (sets i)) := by
      have hfinite' : ∀ i, volume (rightSide a b (sets i)) ≠ ∞ := fun i =>
        measure_ne_top_of_subset (rightSide_subset_Icc a b (sets i))
          (interval_measure_ne_top (0 : ℝ) b)
      rw [MeasureTheory.measureReal_iUnion_fintype
        (hn := pairwiseDisjoint_rightSide hdisj)
        (h := fun i => measurableSet_rightSide (hmeas i)) (h' := hfinite')]
    _ ≤ volume.real (Icc (0 : ℝ) b) :=
      measureReal_mono (iUnion_rightSide_subset sets)
        (h₂ := interval_measure_ne_top (0 : ℝ) b)
    _ ≤ b := side_length_le_self hb

lemma boundary_sum_le
    {ι : Type*} [Fintype ι] {sets : ι → Set Point}
    (hmeas : ∀ i, MeasurableSet (sets i))
    (hdisj : Pairwise (fun i j => Disjoint (sets i) (sets j)))
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∑ i, boundaryContribution a b (sets i)) ≤ 2 * a + 2 * b := by
  have hb0 := bottom_sum_le (a := a) (sets := sets) hmeas hdisj ha
  have ht0 := top_sum_le (a := a) (b := b) (sets := sets) hmeas hdisj ha
  have hl0 := left_sum_le (b := b) (sets := sets) hmeas hdisj hb
  have hr0 := right_sum_le (a := a) (b := b) (sets := sets) hmeas hdisj hb
  simp only [boundaryContribution, Finset.sum_add_distrib]
  linarith

lemma corner_sum_at_most_one
    {ι : Type*} [Fintype ι] {sets : ι → Set Point}
    (hdisj : Pairwise (fun i j => Disjoint (sets i) (sets j))) (v : Fin 4) :
    (∑ i, cornerIndicator a b (sets i) v) ≤ 1 := by
  classical
  unfold cornerIndicator
  by_cases hnonempty : ∃ i, corners a b v ∈ sets i
  · rcases hnonempty with ⟨i0, hi0⟩
    have huniq : ∀ i, corners a b v ∈ sets i → i = i0 := by
      intro i hi
      by_contra hne
      exact (hdisj hne).le_bot ⟨hi, hi0⟩
    calc
      (∑ i, if corners a b v ∈ sets i then (1 : ℝ) else 0)
          = ∑ i, if i = i0 then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl ?_
        intro i _
        by_cases hi : corners a b v ∈ sets i
        · rw [if_pos hi, if_pos (huniq i hi)]
        · rw [if_neg hi]
          by_cases hieq : i = i0
          · subst i
            exact False.elim (hi hi0)
          · rw [if_neg hieq]
      _ ≤ 1 := by simp
  · have hnone : ∀ i, corners a b v ∉ sets i := by
      intro i hi
      exact hnonempty ⟨i, hi⟩
    calc
      (∑ i, if corners a b v ∈ sets i then (1 : ℝ) else 0) = 0 := by
        simp [hnone]
      _ ≤ 1 := by norm_num

lemma corner_sum_le
    {ι : Type*} [Fintype ι] {sets : ι → Set Point}
    (hdisj : Pairwise (fun i j => Disjoint (sets i) (sets j))) :
    (∑ i, cornerContribution a b (sets i)) ≤ 4 := by
  classical
  unfold cornerContribution
  rw [Finset.sum_comm]
  have h : ∀ v : Fin 4, (∑ i, cornerIndicator a b (sets i) v) ≤ 1 :=
    corner_sum_at_most_one (a := a) (b := b) (sets := sets) hdisj
  calc
    (∑ x : Fin 4, ∑ x_1, cornerIndicator a b (sets x_1) x)
        ≤ ∑ _v : Fin 4, (1 : ℝ) := Finset.sum_le_sum (fun v _ => h v)
    _ = 4 := by norm_num

/--
Generic score theorem for a finite family of pairwise-disjoint measurable open
sets.  The geometric one-square score theorem supplies `hscore` for rotated
unit squares; the rest is pure disjointness and measure bookkeeping.
-/
theorem card_le_of_score_ge_one
    {ι : Type*} [Fintype ι] {a b : ℝ} {sets : ι → Set Point}
    (hmeas : ∀ i, MeasurableSet (sets i))
    (hdisj : Pairwise (fun i j => Disjoint (sets i) (sets j)))
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hscore : ∀ i, (1 : ℝ) ≤ score a b (sets i)) :
    (Fintype.card ι : ℝ) ≤ (a + 1) * (b + 1) := by
  unfold score at hscore
  exact SquareFacts.card_le_of_scores
    (areaContribution a b ∘ sets)
    (boundaryContribution a b ∘ sets)
    (cornerContribution a b ∘ sets)
    hscore
    (area_sum_le (a := a) (b := b) hmeas hdisj ha hb)
    (boundary_sum_le (a := a) (b := b) hmeas hdisj ha hb)
    (corner_sum_le (a := a) (b := b) (sets := sets) hdisj)

end

end RectangleScore

end SquareFacts
