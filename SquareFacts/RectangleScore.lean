import SquareFacts.OneSquareScore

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
