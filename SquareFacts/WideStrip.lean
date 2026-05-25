import SquareFacts.ElementaryObstructions
import SquareFacts.LatticeConstructions

namespace SquareFacts

namespace WideStrip

open scoped BigOperators

open RotatedSquare
open ElementaryObstructions

abbrev Point := RectangleScore.Point

universe u

/-- A concrete `N_max(w,h) >= n` witness by `n` rotated open unit squares. -/
def NmaxLowerWitness (w h : ℝ) (n : ℕ) : Prop :=
  ∃ center : Fin n → Point, ∃ cos sin : Fin n → ℝ,
    (∀ i, center i ∈ RectangleScore.rectangle w h) ∧
    (∀ i, (cos i) ^ 2 + (sin i) ^ 2 = 1) ∧
    Pairwise
      (fun i j =>
        Disjoint (openUnitSquare (center i) (cos i) (sin i))
          (openUnitSquare (center j) (cos j) (sin j)))

/-- The finite-family upper-bound half of `N_max(w,h) <= n`. -/
def NmaxUpperBound (w h : ℝ) (n : ℕ) : Prop :=
  ∀ {ι : Type u} [Fintype ι],
    ∀ center : ι → Point, ∀ cos sin : ι → ℝ,
      (∀ i, center i ∈ RectangleScore.rectangle w h) →
      (∀ i, (cos i) ^ 2 + (sin i) ^ 2 = 1) →
      Pairwise
        (fun i j =>
          Disjoint (openUnitSquare (center i) (cos i) (sin i))
            (openUnitSquare (center j) (cos j) (sin j))) →
      Fintype.card ι ≤ n

/--
Project-level finite-packing presentation of `N_max(w,h) = n`.

The lower half supplies an explicit packing of `n` rotated unit squares.  The
upper half bounds every finite pairwise-disjoint family by `n`.
-/
def NmaxValue (w h : ℝ) (n : ℕ) : Prop :=
  NmaxLowerWitness w h n ∧ NmaxUpperBound.{u} w h n

private lemma width_ne_zero_of_wideStrip
    {w : ℝ} (hw : 1 / Real.sqrt 2 ≤ w) :
    w ≠ 0 := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hinv_pos : 0 < (1 : ℝ) / Real.sqrt 2 := one_div_pos.mpr hsqrt_pos
  exact ne_of_gt (lt_of_lt_of_le hinv_pos hw)

private lemma sum_successive_sub (y : ℕ → ℝ) (n : ℕ) :
    Finset.sum (Finset.range n) (fun i => y (i + 1) - y i) = y n - y 0 := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring

/--
Floor-cardinality conversion used at the end of the exact very-narrow strip
argument.

If a chain of `n` centers has endpoint distance at least `n - 1`, and that
endpoint distance is bounded by `D`, then `n <= floor(D) + 1`.
-/
lemma nat_le_floor_add_one_of_pred_le
    {n : ℕ} {D : ℝ}
    (hpred : (n : ℝ) - 1 ≤ D) :
    n ≤ ⌊D⌋₊ + 1 := by
  cases n with
  | zero =>
      omega
  | succ k =>
      have hkD : (k : ℝ) ≤ D := by
        simpa using hpred
      have hkfloor : k ≤ ⌊D⌋₊ := Nat.le_floor hkD
      omega

/--
One-dimensional ordered interval packing.

For `k` intervals `[l i, u i]` whose lengths are at least one, whose right
endpoints stay below `U`, and whose consecutive intervals are ordered and
non-overlapping, the ambient span from `L` to `U` has length at least `k`.
This is the abstract counting step used in the exact very-narrow strip proof
after the line-chord intervals have been sorted.
-/
lemma ordered_unit_interval_chain_card_le_span
    {k : ℕ} {L U : ℝ} {l u : ℕ → ℝ}
    (hLU : L ≤ U)
    (hfirst : L ≤ l 0)
    (hupper : ∀ i, i < k → u i ≤ U)
    (hlen : ∀ i, i < k → 1 ≤ u i - l i)
    (horder : ∀ i, i + 1 < k → u i ≤ l (i + 1)) :
    (k : ℝ) ≤ U - L := by
  induction k generalizing L l u with
  | zero =>
      norm_num
      linarith
  | succ k ih =>
      cases k with
      | zero =>
          have hlen0 := hlen 0 (by omega)
          have hupper0 := hupper 0 (by omega)
          norm_num
          linarith
      | succ k =>
          have hgap : 1 ≤ l 1 - l 0 := by
            have hlen0 := hlen 0 (by omega)
            have horder0 := horder 0 (by omega)
            linarith
          have hLU_rest : l 1 ≤ U := by
            have hlen1 := hlen 1 (by omega)
            have hupper1 := hupper 1 (by omega)
            linarith
          have hrest :
              ((Nat.succ k : ℕ) : ℝ) ≤ U - l 1 := by
            exact ih
              (L := l 1)
              (l := fun i => l (i + 1)) (u := fun i => u (i + 1))
              hLU_rest (by rfl)
              (fun i hi => hupper (i + 1) (by omega))
              (fun i hi => hlen (i + 1) (by omega))
              (fun i hi => by
                simpa [Nat.add_assoc] using horder (i + 1) (by omega))
          norm_num at hrest ⊢
          linarith

/--
Order two disjoint open intervals by ordered points inside them.

If `(a,b)` and `(c,d)` are disjoint, `x ∈ (a,b)`, `y ∈ (c,d)`, and
`x <= y`, then the first interval lies weakly to the left of the second.
-/
lemma right_endpoint_le_left_endpoint_of_disjoint_Ioo_of_ordered_points
    {a b c d x y : ℝ}
    (hdisj : Disjoint (Set.Ioo a b) (Set.Ioo c d))
    (hax : a < x) (hxb : x < b)
    (hcy : c < y) (hyd : y < d)
    (hxy : x ≤ y) :
    b ≤ c := by
  by_contra hnot
  have hc_lt_b : c < b := lt_of_not_ge hnot
  have ha_lt_d : a < d := lt_of_lt_of_le hax (le_trans hxy (le_of_lt hyd))
  have hmax_lt_min : max a c < min b d := by
    exact lt_min
      (max_lt (lt_trans hax hxb) hc_lt_b)
      (max_lt ha_lt_d (lt_trans hcy hyd))
  obtain ⟨z, hzlo, hzhi⟩ := exists_between hmax_lt_min
  have hz_left : z ∈ Set.Ioo a b := by
    exact ⟨lt_of_le_of_lt (le_max_left _ _) hzlo,
      lt_of_lt_of_le hzhi (min_le_left _ _)⟩
  have hz_right : z ∈ Set.Ioo c d := by
    exact ⟨lt_of_le_of_lt (le_max_right _ _) hzlo,
      lt_of_lt_of_le hzhi (min_le_right _ _)⟩
  exact (Set.disjoint_left.mp hdisj hz_left hz_right)

/--
Consecutive ordering for a chain of disjoint open intervals whose marked
interior points have already been sorted.
-/
lemma ordered_interval_endpoints_of_disjoint_Ioo_chain
    {k : ℕ} {l u f : ℕ → ℝ}
    (hcontains : ∀ i, i < k → l i < f i ∧ f i < u i)
    (hfoot_order : ∀ i, i + 1 < k → f i ≤ f (i + 1))
    (hdisj : ∀ i, i + 1 < k →
      Disjoint (Set.Ioo (l i) (u i)) (Set.Ioo (l (i + 1)) (u (i + 1)))) :
    ∀ i, i + 1 < k → u i ≤ l (i + 1) := by
  intro i hi
  exact right_endpoint_le_left_endpoint_of_disjoint_Ioo_of_ordered_points
    (hdisj i hi)
    (hcontains i (by omega)).1
    (hcontains i (by omega)).2
    (hcontains (i + 1) hi).1
    (hcontains (i + 1) hi).2
    (hfoot_order i hi)

/--
Endpoint-chord interval packing for the exact very-narrow strip proof.

If the two endpoint squares reserve half-unit intervals at the two ends of a
segment of length `ell`, and the `k` middle chord intervals of length at least
one have been sorted between those endpoint half-chords, then `k + 1 ≤ ell`.
-/
lemma ordered_middle_unit_intervals_endpoint_distance_lower
    {k : ℕ} {ell : ℝ} {l u : ℕ → ℝ}
    (hell : 1 ≤ ell)
    (hleft : (1 : ℝ) / 2 ≤ l 0)
    (hright : ∀ i, i < k → u i ≤ ell - (1 : ℝ) / 2)
    (hlen : ∀ i, i < k → 1 ≤ u i - l i)
    (horder : ∀ i, i + 1 < k → u i ≤ l (i + 1)) :
    (k : ℝ) + 1 ≤ ell := by
  have hLU : (1 : ℝ) / 2 ≤ ell - (1 : ℝ) / 2 := by
    linarith
  have hpack :
      (k : ℝ) ≤ (ell - (1 : ℝ) / 2) - (1 : ℝ) / 2 :=
    ordered_unit_interval_chain_card_le_span
      (k := k) (L := (1 : ℝ) / 2) (U := ell - (1 : ℝ) / 2)
      (l := l) (u := u)
      hLU hleft hright hlen horder
  linarith

/--
Endpoint-chord interval packing when the middle intervals are represented by
marked foot parameters.

This combines the disjoint-interval ordering step with
`ordered_middle_unit_intervals_endpoint_distance_lower`.  It is the abstract
shape of the remaining line-chord assembly in the exact very-narrow strip
proof once the middle chords have been enumerated in increasing foot parameter.
-/
lemma disjoint_ordered_middle_unit_intervals_endpoint_distance_lower
    {k : ℕ} {ell : ℝ} {l u f : ℕ → ℝ}
    (hell : 1 ≤ ell)
    (hleft : (1 : ℝ) / 2 ≤ l 0)
    (hright : ∀ i, i < k → u i ≤ ell - (1 : ℝ) / 2)
    (hcontains : ∀ i, i < k → l i < f i ∧ f i < u i)
    (hfoot_order : ∀ i, i + 1 < k → f i ≤ f (i + 1))
    (hdisj : ∀ i, i + 1 < k →
      Disjoint (Set.Ioo (l i) (u i)) (Set.Ioo (l (i + 1)) (u (i + 1))))
    (hlen : ∀ i, i < k → 1 ≤ u i - l i) :
    (k : ℝ) + 1 ≤ ell := by
  exact ordered_middle_unit_intervals_endpoint_distance_lower
    hell hleft hright hlen
    (ordered_interval_endpoints_of_disjoint_Ioo_chain
      hcontains hfoot_order hdisj)

/--
Unordered finite endpoint-chord interval packing.

The middle chord intervals are indexed by `Fin k` with no order assumption.
Lean sorts them by their marked foot parameters using `Tuple.sort`, then feeds
the sorted Nat-indexed chain to
`disjoint_ordered_middle_unit_intervals_endpoint_distance_lower`.
-/
lemma finite_middle_unit_intervals_endpoint_distance_lower
    {k : ℕ} {ell : ℝ} {l u f : Fin k → ℝ}
    (hell : 1 ≤ ell)
    (hleft : ∀ i, (1 : ℝ) / 2 ≤ l i)
    (hright : ∀ i, u i ≤ ell - (1 : ℝ) / 2)
    (hcontains : ∀ i, l i < f i ∧ f i < u i)
    (hdisj : Pairwise
      (fun i j : Fin k =>
        Disjoint (Set.Ioo (l i) (u i)) (Set.Ioo (l j) (u j))))
    (hlen : ∀ i, 1 ≤ u i - l i) :
    (k : ℝ) + 1 ≤ ell := by
  classical
  cases k with
  | zero =>
      simpa using hell
  | succ k =>
      let σ : Equiv.Perm (Fin (k + 1)) := Tuple.sort f
      let l' : ℕ → ℝ := fun i =>
        if hi : i ≤ k then l (σ ⟨i, Nat.lt_succ_of_le hi⟩) else l (σ 0)
      let u' : ℕ → ℝ := fun i =>
        if hi : i ≤ k then u (σ ⟨i, Nat.lt_succ_of_le hi⟩) else u (σ 0)
      let f' : ℕ → ℝ := fun i =>
        if hi : i ≤ k then f (σ ⟨i, Nat.lt_succ_of_le hi⟩) else f (σ 0)
      have hmono : Monotone (f ∘ σ) := Tuple.monotone_sort f
      have hleft' : (1 : ℝ) / 2 ≤ l' 0 := by
        have h0 : 0 ≤ k := by omega
        simpa [l', h0] using hleft (σ ⟨0, Nat.lt_succ_of_le h0⟩)
      have hright' : ∀ i, i < k + 1 → u' i ≤ ell - (1 : ℝ) / 2 := by
        intro i hi
        have hle : i ≤ k := by omega
        simpa [u', hle] using hright (σ ⟨i, Nat.lt_succ_of_le hle⟩)
      have hcontains' : ∀ i, i < k + 1 → l' i < f' i ∧ f' i < u' i := by
        intro i hi
        have hle : i ≤ k := by omega
        simpa [l', u', f', hle] using hcontains (σ ⟨i, Nat.lt_succ_of_le hle⟩)
      have hfoot_order' : ∀ i, i + 1 < k + 1 → f' i ≤ f' (i + 1) := by
        intro i hi
        have hi0 : i ≤ k := by omega
        have hsucc : i + 1 ≤ k := by omega
        have hle_fin :
            (⟨i, Nat.lt_succ_of_le hi0⟩ : Fin (k + 1)) ≤
              ⟨i + 1, Nat.lt_succ_of_le hsucc⟩ := by
          rw [Fin.le_def]
          exact Nat.le_succ i
        simpa [f', hi0, hsucc] using hmono hle_fin
      have hdisj' : ∀ i, i + 1 < k + 1 →
          Disjoint (Set.Ioo (l' i) (u' i))
            (Set.Ioo (l' (i + 1)) (u' (i + 1))) := by
        intro i hi
        have hi0 : i ≤ k := by omega
        have hsucc : i + 1 ≤ k := by omega
        have hneq :
            σ ⟨i, Nat.lt_succ_of_le hi0⟩ ≠
              σ ⟨i + 1, Nat.lt_succ_of_le hsucc⟩ := by
          intro hσ
          have hfin :
              (⟨i, Nat.lt_succ_of_le hi0⟩ : Fin (k + 1)) =
                ⟨i + 1, Nat.lt_succ_of_le hsucc⟩ :=
            Equiv.injective σ hσ
          exact (by omega : i ≠ i + 1) (congrArg Fin.val hfin)
        simpa [l', u', hi0, hsucc] using hdisj hneq
      have hlen' : ∀ i, i < k + 1 → 1 ≤ u' i - l' i := by
        intro i hi
        have hle : i ≤ k := by omega
        simpa [l', u', hle] using hlen (σ ⟨i, Nat.lt_succ_of_le hle⟩)
      simpa [Nat.cast_add, Nat.cast_one] using
        disjoint_ordered_middle_unit_intervals_endpoint_distance_lower
          (k := k + 1) (ell := ell) (l := l') (u := u') (f := f')
          hell hleft' hright' hcontains' hfoot_order' hdisj' hlen'

/--
Finite line-parameter interval framework for the exact very-narrow strip proof.

The endpoint squares supply the inward open half-chords on the line from `p`
to `q`.  A finite unordered family of middle intervals lies in the middle
squares on the same line.  Pairwise square disjointness gives pairwise
interval disjointness, while endpoint disjointness pushes each middle interval
between the endpoint half-chords.  The finite sorting/counting wrapper then
forces `(k : ℝ) + 1 <= ell`.
-/
lemma finite_middle_line_intervals_endpoint_distance_lower
    {k : ℕ} {p q u : Point} {ell cP sP cQ sQ : ℝ}
    {m : Fin k → Point} {cM sM l r f : Fin k → ℝ}
    (hq : q = ((p.1 + ell * u.1, p.2 + ell * u.2) : Point))
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1)
    (hell : 1 ≤ ell)
    (hcircleP : cP ^ 2 + sP ^ 2 = 1)
    (hcircleQ : cQ ^ 2 + sQ ^ 2 = 1)
    (hPM : ∀ i,
      Disjoint (openUnitSquare p cP sP) (openUnitSquare (m i) (cM i) (sM i)))
    (hMQ : ∀ i,
      Disjoint (openUnitSquare (m i) (cM i) (sM i)) (openUnitSquare q cQ sQ))
    (hMM : Pairwise
      (fun i j : Fin k =>
        Disjoint (openUnitSquare (m i) (cM i) (sM i))
          (openUnitSquare (m j) (cM j) (sM j))))
    (hmid : ∀ i {t : ℝ}, t ∈ Set.Ioo (l i) (r i) →
      ((p.1 + t * u.1, p.2 + t * u.2) : Point) ∈
        openUnitSquare (m i) (cM i) (sM i))
    (hcontains : ∀ i, l i < f i ∧ f i < r i)
    (hfoot_between : ∀ i, 0 ≤ f i ∧ f i ≤ ell)
    (hlen : ∀ i, 1 ≤ r i - l i) :
    (k : ℝ) + 1 ≤ ell := by
  let γ : ℝ → Point := fun t => ((p.1 + t * u.1, p.2 + t * u.2) : Point)
  have hleft : ∀ i, (1 : ℝ) / 2 ≤ l i := by
    intro i
    have hdisj :
        Disjoint (Set.Ioo (l i) (r i)) (Set.Ioo (0 : ℝ) ((1 : ℝ) / 2)) := by
      exact ElementaryObstructions.lineParameterIntervals_disjoint_of_disjoint_openUnitSquares
        (γ := γ) (I := Set.Ioo (l i) (r i)) (J := Set.Ioo (0 : ℝ) ((1 : ℝ) / 2))
        (hPM i).symm
        (by intro t ht; exact hmid i ht)
        (by
          intro t ht
          exact ElementaryObstructions.centerLine_leftHalfChord_mem_openUnitSquare
            hcircleP hu ht)
    exact ElementaryObstructions.lineInterval_left_endpoint_ge_half_of_disjoint_left_half
      (hcontains i).1 (hcontains i).2 (hfoot_between i).1 hdisj
  have hright : ∀ i, r i ≤ ell - (1 : ℝ) / 2 := by
    intro i
    have hdisj :
        Disjoint (Set.Ioo (l i) (r i)) (Set.Ioo (ell - (1 : ℝ) / 2) ell) := by
      exact ElementaryObstructions.lineParameterIntervals_disjoint_of_disjoint_openUnitSquares
        (γ := γ) (I := Set.Ioo (l i) (r i))
        (J := Set.Ioo (ell - (1 : ℝ) / 2) ell)
        (hMQ i)
        (by intro t ht; exact hmid i ht)
        (by
          intro t ht
          exact ElementaryObstructions.centerLine_rightHalfChord_mem_openUnitSquare
            hq hcircleQ hu ht)
    exact ElementaryObstructions.lineInterval_right_endpoint_le_of_disjoint_right_half
      (hcontains i).1 (hcontains i).2 (hfoot_between i).2 hdisj
  have hdisj : Pairwise
      (fun i j : Fin k =>
        Disjoint (Set.Ioo (l i) (r i)) (Set.Ioo (l j) (r j))) := by
    intro i j hij
    exact ElementaryObstructions.lineParameterIntervals_disjoint_of_disjoint_openUnitSquares
      (γ := γ) (I := Set.Ioo (l i) (r i)) (J := Set.Ioo (l j) (r j))
      (hMM hij)
      (by intro t ht; exact hmid i ht)
      (by intro t ht; exact hmid j ht)
  exact finite_middle_unit_intervals_endpoint_distance_lower
    (k := k) (ell := ell) (l := l) (u := r) (f := f)
    hell hleft hright hcontains hdisj hlen

/--
Finite very-narrow short-offset chord assembly.

This removes the manual middle-interval hypotheses from
`finite_middle_line_intervals_endpoint_distance_lower`: for each middle square,
the closed short-offset chord package supplies an open unit parameter interval
on the endpoint line, containing the perpendicular foot parameter.
-/
lemma finite_middle_line_intervals_endpoint_distance_lower_of_shortOffset
    {k : ℕ} {p q u : Point} {ell cP sP cQ sQ : ℝ}
    {m : Fin k → Point} {cM sM : Fin k → ℝ}
    (hq : q = ((p.1 + ell * u.1, p.2 + ell * u.2) : Point))
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1)
    (hell : 1 ≤ ell)
    (hcircleP : cP ^ 2 + sP ^ 2 = 1)
    (hcircleQ : cQ ^ 2 + sQ ^ 2 = 1)
    (hcircleM : ∀ i, cM i ^ 2 + sM i ^ 2 = 1)
    (hPM : ∀ i,
      Disjoint (openUnitSquare p cP sP) (openUnitSquare (m i) (cM i) (sM i)))
    (hMQ : ∀ i,
      Disjoint (openUnitSquare (m i) (cM i) (sM i)) (openUnitSquare q cQ sQ))
    (hMM : Pairwise
      (fun i j : Fin k =>
        Disjoint (openUnitSquare (m i) (cM i) (sM i))
          (openUnitSquare (m j) (cM j) (sM j))))
    (hshort : ∀ i,
      |ElementaryObstructions.signedLineOffset p (m i) u| ≤ (Real.sqrt 2 - 1) / 2)
    (hfoot_between : ∀ i,
      0 ≤ ElementaryObstructions.lineFootParameter p (m i) u ∧
        ElementaryObstructions.lineFootParameter p (m i) u ≤ ell) :
    (k : ℝ) + 1 ≤ ell := by
  classical
  let foot : Fin k → ℝ :=
    fun i => ElementaryObstructions.lineFootParameter p (m i) u
  have hchord : ∀ i, ∃ y : ℝ, |y| < (1 : ℝ) / 2 ∧
      ∀ {t : ℝ}, |t| < (1 : ℝ) / 2 →
        ((m i).1 +
            ElementaryObstructions.signedLineOffset p (m i) u * u.2 +
            (y + t) * u.1,
          (m i).2 -
            ElementaryObstructions.signedLineOffset p (m i) u * u.1 +
            (y + t) * u.2) ∈ openUnitSquare (m i) (cM i) (sM i) := by
    intro i
    exact
      shortOffsetLineChord_withFootParameter_anyOrientation_openUnitSquare_of_abs_le
      (m := m i) (u := u) (c := cM i) (s := sM i)
      hu (hcircleM i) (hshort i)
  let y : Fin k → ℝ := fun i => Classical.choose (hchord i)
  have hy : ∀ i, |y i| < (1 : ℝ) / 2 ∧
      ∀ {t : ℝ}, |t| < (1 : ℝ) / 2 →
        ((m i).1 +
            ElementaryObstructions.signedLineOffset p (m i) u * u.2 +
            (y i + t) * u.1,
          (m i).2 -
            ElementaryObstructions.signedLineOffset p (m i) u * u.1 +
            (y i + t) * u.2) ∈ openUnitSquare (m i) (cM i) (sM i) := by
    intro i
    simpa [y] using Classical.choose_spec (hchord i)
  let l : Fin k → ℝ := fun i => foot i + y i - (1 : ℝ) / 2
  let r : Fin k → ℝ := fun i => foot i + y i + (1 : ℝ) / 2
  have hmid : ∀ i {t : ℝ}, t ∈ Set.Ioo (l i) (r i) →
      ((p.1 + t * u.1, p.2 + t * u.2) : Point) ∈
        openUnitSquare (m i) (cM i) (sM i) := by
    intro i t ht
    have ht_abs : |t - foot i - y i| < (1 : ℝ) / 2 := by
      rw [abs_lt]
      constructor
      · dsimp [l] at ht
        linarith [ht.1]
      · dsimp [r] at ht
        linarith [ht.2]
    have hmem := (hy i).2 (t := t - foot i - y i) ht_abs
    rw [ElementaryObstructions.linePoint_eq_offsetFootCoord
      (p := p) (m := m i) (u := u) (t := t) hu]
    simpa [foot, add_comm, add_left_comm, add_assoc, sub_eq_add_neg] using hmem
  have hcontains : ∀ i, l i < foot i ∧ foot i < r i := by
    intro i
    have hyi := (hy i).1
    rw [abs_lt] at hyi
    constructor <;> dsimp [l, r] <;> linarith
  have hlen : ∀ i, 1 ≤ r i - l i := by
    intro i
    dsimp [l, r]
    norm_num
  exact finite_middle_line_intervals_endpoint_distance_lower
    (k := k) (p := p) (q := q) (u := u) (ell := ell)
    (cP := cP) (sP := sP) (cQ := cQ) (sQ := sQ)
    (m := m) (cM := cM) (sM := sM) (l := l) (r := r) (f := foot)
    hq hu hell hcircleP hcircleQ hPM hMQ hMM hmid hcontains
    (by
      intro i
      simpa [foot] using hfoot_between i)
    hlen

/--
Finite very-narrow ordered-rectangle endpoint-line count.

This is the finite version of the ordered-rectangle short-offset argument used
in Theorem `thm:exact-very-narrow-strip`: after choosing the endpoint line, the
rectangle geometry supplies the signed-offset and foot-between hypotheses for
every middle square, and the finite short-offset assembly gives
`(k : ℝ) + 1 <= ell`.
-/
lemma finite_middle_line_intervals_endpoint_distance_lower_of_orderedRectangleAndWidth_le_tau
    {k : ℕ} {w h ell cP sP cQ sQ : ℝ}
    {p q : Point} {m : Fin k → Point} {cM sM : Fin k → ℝ}
    (hw0 : 0 ≤ w)
    (hwtau : w ≤ (Real.sqrt 2 - 1) / 2)
    (hp : p ∈ RectangleScore.rectangle w h)
    (hq_rect : q ∈ RectangleScore.rectangle w h)
    (hm : ∀ i, m i ∈ RectangleScore.rectangle w h)
    (hpm_order : ∀ i, p.2 ≤ (m i).2)
    (hmq_order : ∀ i, (m i).2 ≤ q.2)
    (hell : 0 < ell)
    (hdist : sqDistance p q = ell ^ 2)
    (hcircleP : cP ^ 2 + sP ^ 2 = 1)
    (hcircleQ : cQ ^ 2 + sQ ^ 2 = 1)
    (hcircleM : ∀ i, cM i ^ 2 + sM i ^ 2 = 1)
    (hPQ : Disjoint (openUnitSquare p cP sP) (openUnitSquare q cQ sQ))
    (hPM : ∀ i,
      Disjoint (openUnitSquare p cP sP) (openUnitSquare (m i) (cM i) (sM i)))
    (hMQ : ∀ i,
      Disjoint (openUnitSquare (m i) (cM i) (sM i)) (openUnitSquare q cQ sQ))
    (hMM : Pairwise
      (fun i j : Fin k =>
        Disjoint (openUnitSquare (m i) (cM i) (sM i))
          (openUnitSquare (m j) (cM j) (sM j)))) :
    (k : ℝ) + 1 ≤ ell := by
  let u : Point := endpointDirection p q ell
  have hell_ne : ell ≠ 0 := ne_of_gt hell
  have hu : u.1 ^ 2 + u.2 ^ 2 = 1 := by
    simpa [u] using endpointDirection_sq (p := p) (q := q) (ell := ell) hdist hell_ne
  have hqparam : q = ((p.1 + ell * u.1, p.2 + ell * u.2) : Point) := by
    simpa [u] using endpointDirection_param (p := p) (q := q) (ell := ell) hell_ne
  have hell_one : 1 ≤ ell := by
    have hdist_ge : 1 ≤ sqDistance p q :=
      center_sq_distance_ge_one_of_disjoint_openUnitSquare
        hcircleP hcircleQ hPQ
    have hsquares : (1 : ℝ) ^ 2 ≤ ell ^ 2 := by
      nlinarith
    exact (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) (le_of_lt hell)).1 hsquares
  have hshort :
      ∀ i, |signedLineOffset p (m i) u| ≤ (Real.sqrt 2 - 1) / 2 := by
    intro i
    have hdata :=
      shortOffsetData_of_orderedRectangleAndWidth_le_tau
        (w := w) (h := h) (p := p) (q := q) (m := m i) (ell := ell)
        (cP := cP) (sP := sP) (cQ := cQ) (sQ := sQ)
        (cM := cM i) (sM := sM i)
        hw0 hwtau hp (hm i) hq_rect (hpm_order i) (hmq_order i) hell hdist
        hcircleP hcircleQ (hcircleM i) (hPM i) (hMQ i)
    simpa [u] using hdata.1
  have hfoot_between :
      ∀ i, 0 ≤ lineFootParameter p (m i) u ∧
        lineFootParameter p (m i) u ≤ ell := by
    intro i
    have hdata :=
      shortOffsetData_of_orderedRectangleAndWidth_le_tau
        (w := w) (h := h) (p := p) (q := q) (m := m i) (ell := ell)
        (cP := cP) (sP := sP) (cQ := cQ) (sQ := sQ)
        (cM := cM i) (sM := sM i)
        hw0 hwtau hp (hm i) hq_rect (hpm_order i) (hmq_order i) hell hdist
        hcircleP hcircleQ (hcircleM i) (hPM i) (hMQ i)
    simpa [u] using hdata.2
  exact finite_middle_line_intervals_endpoint_distance_lower_of_shortOffset
    (k := k) (p := p) (q := q) (u := u) (ell := ell)
    (cP := cP) (sP := sP) (cQ := cQ) (sQ := sQ)
    (m := m) (cM := cM) (sM := sM)
    hqparam hu hell_one hcircleP hcircleQ hcircleM hPM hMQ hMM
    hshort hfoot_between

/--
Selected-endpoints cardinality bound for the exact very-narrow strip proof.

For two chosen endpoint squares and `k` middle squares already known to be
height-ordered between them, the finite endpoint-line count and the rectangle
diagonal bound give the final `k + 2 <= floor(sqrt (w^2+h^2)) + 1` estimate.
-/
lemma finite_middle_cardinality_bound_of_orderedRectangleAndWidth_le_tau
    {k : ℕ} {w h ell cP sP cQ sQ : ℝ}
    {p q : Point} {m : Fin k → Point} {cM sM : Fin k → ℝ}
    (hw0 : 0 ≤ w)
    (hh0 : 0 ≤ h)
    (hwtau : w ≤ (Real.sqrt 2 - 1) / 2)
    (hp : p ∈ RectangleScore.rectangle w h)
    (hq_rect : q ∈ RectangleScore.rectangle w h)
    (hm : ∀ i, m i ∈ RectangleScore.rectangle w h)
    (hpm_order : ∀ i, p.2 ≤ (m i).2)
    (hmq_order : ∀ i, (m i).2 ≤ q.2)
    (hell : 0 < ell)
    (hdist : sqDistance p q = ell ^ 2)
    (hcircleP : cP ^ 2 + sP ^ 2 = 1)
    (hcircleQ : cQ ^ 2 + sQ ^ 2 = 1)
    (hcircleM : ∀ i, cM i ^ 2 + sM i ^ 2 = 1)
    (hPQ : Disjoint (openUnitSquare p cP sP) (openUnitSquare q cQ sQ))
    (hPM : ∀ i,
      Disjoint (openUnitSquare p cP sP) (openUnitSquare (m i) (cM i) (sM i)))
    (hMQ : ∀ i,
      Disjoint (openUnitSquare (m i) (cM i) (sM i)) (openUnitSquare q cQ sQ))
    (hMM : Pairwise
      (fun i j : Fin k =>
        Disjoint (openUnitSquare (m i) (cM i) (sM i))
          (openUnitSquare (m j) (cM j) (sM j)))) :
    k + 2 ≤ ⌊Real.sqrt (w ^ 2 + h ^ 2)⌋₊ + 1 := by
  have hcount :
      (k : ℝ) + 1 ≤ ell :=
    finite_middle_line_intervals_endpoint_distance_lower_of_orderedRectangleAndWidth_le_tau
      (k := k) (w := w) (h := h) (ell := ell)
      (cP := cP) (sP := sP) (cQ := cQ) (sQ := sQ)
      (p := p) (q := q) (m := m) (cM := cM) (sM := sM)
      hw0 hwtau hp hq_rect hm hpm_order hmq_order hell hdist
      hcircleP hcircleQ hcircleM hPQ hPM hMQ hMM
  have hdiag : ell ≤ Real.sqrt (w ^ 2 + h ^ 2) :=
    endpointDistance_le_rectangle_diagonal
      (a := w) (b := h) (p := p) (q := q) (ell := ell)
      hw0 hh0 hp hq_rect (le_of_lt hell) hdist
  have hpred :
      ((k + 2 : ℕ) : ℝ) - 1 ≤ Real.sqrt (w ^ 2 + h ^ 2) := by
    norm_num [Nat.cast_add] at ⊢
    linarith
  exact nat_le_floor_add_one_of_pred_le
    (n := k + 2) (D := Real.sqrt (w ^ 2 + h ^ 2)) hpred

/--
Finite bookkeeping wrapper for cardinality obstructions.

If every embedding of `n + 1` distinct indices is impossible, then the finite
family has cardinality at most `n`.
-/
private lemma card_le_of_no_succ_embedding
    {ι : Type*} [Fintype ι] (n : ℕ)
    (hno : ∀ _e : Fin (n + 1) ↪ ι, False) :
    Fintype.card ι ≤ n := by
  classical
  by_contra hnot
  have hsucc : n + 1 ≤ Fintype.card ι := by omega
  have hcard : Fintype.card (Fin (n + 1)) ≤ Fintype.card ι := by
    simpa using hsucc
  exact hno (Classical.choice (Function.Embedding.nonempty_of_card_le hcard))

/--
Finite-cardinality upper bound for the exact very-narrow strip theorem.

If `0 <= w <= (sqrt 2 - 1) / 2`, any finite pairwise-disjoint family of
rotated unit-square interiors with centers in the `w × h` rectangle has at
most `floor(sqrt(w^2+h^2)) + 1` members.  The proof sorts a hypothetical
subfamily of one more center by height, takes the bottom and top centers as
endpoints, and feeds the intervening centers to the selected-endpoints wrapper.
-/
theorem card_le_floor_diag_add_one_of_openUnitSquare_centers_in_very_narrow_strip
    {ι : Type*} [Fintype ι] {w h : ℝ}
    (hw0 : 0 ≤ w)
    (hh0 : 0 ≤ h)
    (hwtau : w ≤ (Real.sqrt 2 - 1) / 2)
    (center : ι → Point) (cos sin : ι → ℝ)
    (hcenter : ∀ i, center i ∈ RectangleScore.rectangle w h)
    (hcircle : ∀ i, (cos i) ^ 2 + (sin i) ^ 2 = 1)
    (hdisj :
      Pairwise
        (fun i j =>
          Disjoint (openUnitSquare (center i) (cos i) (sin i))
            (openUnitSquare (center j) (cos j) (sin j)))) :
    Fintype.card ι ≤ ⌊Real.sqrt (w ^ 2 + h ^ 2)⌋₊ + 1 := by
  classical
  let k : ℕ := ⌊Real.sqrt (w ^ 2 + h ^ 2)⌋₊
  change Fintype.card ι ≤ k + 1
  refine card_le_of_no_succ_embedding (n := k + 1) ?_
  intro e
  let height : Fin (k + 1 + 1) → ℝ := fun j => (center (e j)).2
  let σ : Equiv.Perm (Fin (k + 1 + 1)) := Tuple.sort height
  let idx : Fin (k + 1 + 1) → ι := fun j => e (σ j)
  let lo : Fin (k + 1 + 1) := ⟨0, by omega⟩
  let hi : Fin (k + 1 + 1) := ⟨k + 1, by omega⟩
  let mid : Fin k → Fin (k + 1 + 1) := fun i => ⟨i.1 + 1, by
    have hi_lt := i.2
    omega⟩
  let p : Point := center (idx lo)
  let q : Point := center (idx hi)
  let m : Fin k → Point := fun i => center (idx (mid i))
  let cM : Fin k → ℝ := fun i => cos (idx (mid i))
  let sM : Fin k → ℝ := fun i => sin (idx (mid i))
  have hmono : Monotone (height ∘ σ) := Tuple.monotone_sort height
  have idx_ne {a b : Fin (k + 1 + 1)} (hab : a ≠ b) : idx a ≠ idx b := by
    dsimp [idx]
    intro heq
    have hσ : σ a = σ b := e.injective heq
    exact hab (Equiv.injective σ hσ)
  have hlo_mid_ne : ∀ i, idx lo ≠ idx (mid i) := by
    intro i
    exact idx_ne (by
      intro hfin
      have hval := congrArg Fin.val hfin
      dsimp [lo, mid] at hval
      omega)
  have hmid_hi_ne : ∀ i, idx (mid i) ≠ idx hi := by
    intro i
    exact idx_ne (by
      intro hfin
      have hval := congrArg Fin.val hfin
      dsimp [mid, hi] at hval
      have hi_lt := i.2
      omega)
  have hlo_hi_ne : idx lo ≠ idx hi := by
    exact idx_ne (by
      intro hfin
      have hval := congrArg Fin.val hfin
      dsimp [lo, hi] at hval
      omega)
  have hmid_ne : Pairwise (fun i j : Fin k => idx (mid i) ≠ idx (mid j)) := by
    intro i j hij
    exact idx_ne (by
      intro hfin
      apply hij
      ext
      have hval := congrArg Fin.val hfin
      dsimp [mid] at hval
      omega)
  have hpm_order : ∀ i, p.2 ≤ (m i).2 := by
    intro i
    have hle_fin : lo ≤ mid i := by
      rw [Fin.le_def]
      dsimp [lo, mid]
      omega
    simpa [p, m, idx, lo, mid, height] using hmono hle_fin
  have hmq_order : ∀ i, (m i).2 ≤ q.2 := by
    intro i
    have hle_fin : mid i ≤ hi := by
      rw [Fin.le_def]
      dsimp [mid, hi]
      have hi_lt := i.2
      omega
    simpa [q, m, idx, hi, mid, height] using hmono hle_fin
  let ell : ℝ := Real.sqrt (sqDistance p q)
  have hPQ :
      Disjoint (openUnitSquare p (cos (idx lo)) (sin (idx lo)))
        (openUnitSquare q (cos (idx hi)) (sin (idx hi))) := by
    simpa [p, q] using hdisj hlo_hi_ne
  have hdist : sqDistance p q = ell ^ 2 := by
    simpa [ell] using (Real.sq_sqrt (sqDistance_nonneg p q)).symm
  have hell : 0 < ell := by
    have hdist_ge : 1 ≤ sqDistance p q := by
      simpa [p, q, sqDistance] using
        center_sq_distance_ge_one_of_disjoint_openUnitSquare
          (hcircle (idx lo)) (hcircle (idx hi)) hPQ
    have hdist_pos : 0 < sqDistance p q := by linarith
    simpa [ell] using Real.sqrt_pos.2 hdist_pos
  have hPM : ∀ i,
      Disjoint (openUnitSquare p (cos (idx lo)) (sin (idx lo)))
        (openUnitSquare (m i) (cM i) (sM i)) := by
    intro i
    simpa [p, m, cM, sM] using hdisj (hlo_mid_ne i)
  have hMQ : ∀ i,
      Disjoint (openUnitSquare (m i) (cM i) (sM i))
        (openUnitSquare q (cos (idx hi)) (sin (idx hi))) := by
    intro i
    simpa [q, m, cM, sM] using hdisj (hmid_hi_ne i)
  have hMM : Pairwise
      (fun i j : Fin k =>
        Disjoint (openUnitSquare (m i) (cM i) (sM i))
          (openUnitSquare (m j) (cM j) (sM j))) := by
    intro i j hij
    simpa [m, cM, sM] using hdisj (hmid_ne hij)
  have hbound :
      k + 2 ≤ ⌊Real.sqrt (w ^ 2 + h ^ 2)⌋₊ + 1 :=
    finite_middle_cardinality_bound_of_orderedRectangleAndWidth_le_tau
      (k := k) (w := w) (h := h) (ell := ell)
      (cP := cos (idx lo)) (sP := sin (idx lo))
      (cQ := cos (idx hi)) (sQ := sin (idx hi))
      (p := p) (q := q) (m := m) (cM := cM) (sM := sM)
      hw0 hh0 hwtau
      (by simpa [p] using hcenter (idx lo))
      (by simpa [q] using hcenter (idx hi))
      (by intro i; simpa [m] using hcenter (idx (mid i)))
      hpm_order hmq_order hell hdist
      (hcircle (idx lo)) (hcircle (idx hi))
      (by intro i; simpa [cM, sM] using hcircle (idx (mid i)))
      hPQ hPM hMQ hMM
  dsimp [k] at hbound
  omega

/--
Exact finite-packing value for the very-narrow strip theorem.

This is the Lean `N_max` presentation of Theorem
`thm:exact-very-narrow-strip`: the diagonal-chain construction gives the lower
bound, and
`card_le_floor_diag_add_one_of_openUnitSquare_centers_in_very_narrow_strip`
gives the finite-family upper bound.
-/
theorem nmaxValue_very_narrow_strip
    {w h : ℝ}
    (hw0 : 0 ≤ w)
    (hh0 : 0 ≤ h)
    (hwtau : w ≤ (Real.sqrt 2 - 1) / 2) :
    NmaxValue.{u} w h (⌊Real.sqrt (w ^ 2 + h ^ 2)⌋₊ + 1) := by
  let d : ℝ := Real.sqrt (w ^ 2 + h ^ 2)
  have hrad_nonneg : 0 ≤ w ^ 2 + h ^ 2 := by
    nlinarith [sq_nonneg w, sq_nonneg h]
  have hd_nonneg : 0 ≤ d := by
    exact Real.sqrt_nonneg _
  have hcircle : w ^ 2 + h ^ 2 = d ^ 2 := by
    simpa [d] using (Real.sq_sqrt hrad_nonneg).symm
  constructor
  · by_cases hd0 : d = 0
    · have hfloor : ⌊d⌋₊ = 0 := by
        rw [hd0]
        norm_num
      refine ⟨fun _ : Fin (⌊Real.sqrt (w ^ 2 + h ^ 2)⌋₊ + 1) => ((0, 0) : Point),
        fun _ => (1 : ℝ), fun _ => (0 : ℝ), ?_, ?_, ?_⟩
      · intro i
        change (0 : ℝ) ∈ Set.Icc 0 w ∧ (0 : ℝ) ∈ Set.Icc 0 h
        exact ⟨⟨le_rfl, hw0⟩, ⟨le_rfl, hh0⟩⟩
      · intro i
        norm_num
      · intro i j hij
        have hsub : Subsingleton (Fin (⌊Real.sqrt (w ^ 2 + h ^ 2)⌋₊ + 1)) := by
          have hfloor' : ⌊Real.sqrt (w ^ 2 + h ^ 2)⌋₊ = 0 := by
            simpa [d] using hfloor
          rw [hfloor']
          constructor
          intro a b
          ext
          omega
        exact False.elim (hij (Subsingleton.elim i j))
    · have hd_pos : 0 < d := lt_of_le_of_ne hd_nonneg (Ne.symm hd0)
      have hfloor_le : (⌊d⌋₊ : ℝ) ≤ d := Nat.floor_le hd_nonneg
      have hconstruct :=
        LatticeConstructions.diagonalChain_openUnitSquares_construction
          (n := ⌊d⌋₊) (a := w) (b := h) (d := d)
          hw0 hh0 hd_pos hcircle hfloor_le
      rcases hconstruct with ⟨hmem, hunit, hdisj, _hcard⟩
      refine ⟨
        LatticeConstructions.diagonalChainCenter ⌊d⌋₊ w h d,
        fun _ => w / d, fun _ => h / d, ?_, ?_, ?_⟩
      · simpa [d] using hmem
      · intro i
        simpa using hunit
      · simpa using hdisj
  · intro ι hι center cos sin hcenter hcircle' hdisj
    exact
      card_le_floor_diag_add_one_of_openUnitSquare_centers_in_very_narrow_strip
        (ι := ι) (w := w) (h := h)
        hw0 hh0 hwtau center cos sin hcenter hcircle' hdisj

/--
Odd-cardinality ordered upper-bound bridge for
Corollary `cor:exact-wide-sheared-strip-bands`.

For a Nat-indexed ordered list of the first `2 * r + 1` centers, the
consecutive-triple gap estimate gives the paired lower bounds used by the
abstract odd-gap summation contradiction.  The exposed geometric input is the
normalized central-square compact branch of the center-area lemma.
-/
theorem no_odd_ordered_openUnitSquare_centers_in_wide_strip_of_centerArea
    (haxis : ElementaryObstructions.AxisAlignedCentralCompactBranch)
    (r : ℕ) {w h : ℝ} (hw : 1 / Real.sqrt 2 ≤ w) (hw1 : w < 1)
    (hh : h < (r : ℝ) / w)
    {P : ℕ → Point} {c s : ℕ → ℝ}
    (hP : ∀ i, i ≤ 2 * r → P i ∈ RectangleScore.rectangle w h)
    (hcircle : ∀ i, i ≤ 2 * r → c i ^ 2 + s i ^ 2 = 1)
    (horder : ∀ i, i < 2 * r → (P i).2 ≤ (P (i + 1)).2)
    (h01 : ∀ i, i < r →
      Disjoint (openUnitSquare (P (2 * i)) (c (2 * i)) (s (2 * i)))
        (openUnitSquare (P (2 * i + 1)) (c (2 * i + 1)) (s (2 * i + 1))))
    (h02 : ∀ i, i < r →
      Disjoint (openUnitSquare (P (2 * i)) (c (2 * i)) (s (2 * i)))
        (openUnitSquare (P (2 * i + 2)) (c (2 * i + 2)) (s (2 * i + 2))))
    (h12 : ∀ i, i < r →
      Disjoint (openUnitSquare (P (2 * i + 1)) (c (2 * i + 1)) (s (2 * i + 1)))
        (openUnitSquare (P (2 * i + 2)) (c (2 * i + 2)) (s (2 * i + 2)))) :
    False := by
  let g : ℕ → ℝ := fun i => (P (i + 1)).2 - (P i).2
  have hsum_le : Finset.sum (Finset.range (2 * r)) g ≤ h := by
    have hsum_eq : Finset.sum (Finset.range (2 * r)) g = (P (2 * r)).2 - (P 0).2 := by
      simpa [g] using sum_successive_sub (fun i => (P i).2) (2 * r)
    rcases (by simpa [RectangleScore.rectangle] using hP 0 (by omega)) with
      ⟨hP0lo, _hP0hi⟩
    rcases (by simpa [RectangleScore.rectangle] using hP (2 * r) (by omega)) with
      ⟨_hPlastlo, hPlasthi⟩
    have hP0y_nonneg : 0 ≤ (P 0).2 := by simpa using hP0lo.2
    have hPlasty_le : (P (2 * r)).2 ≤ h := by simpa using hPlasthi.2
    rw [hsum_eq]
    linarith
  have hpair : ∀ i < r, 1 / w ≤ g (2 * i) + g (2 * i + 1) := by
    intro i hi
    simpa [g, Nat.add_assoc] using
      ElementaryObstructions.wideStrip_ordered_triple_gap_sum_lower_of_axisAlignedCentral
        haxis hw hw1
        (hP (2 * i) (by omega))
        (hP (2 * i + 1) (by omega))
        (hP (2 * i + 2) (by omega))
        (horder (2 * i) (by omega))
        (horder (2 * i + 1) (by omega))
        (hcircle (2 * i) (by omega))
        (hcircle (2 * i + 1) (by omega))
        (hcircle (2 * i + 2) (by omega))
        (h01 i hi) (h02 i hi) (h12 i hi)
  exact
    LatticeConstructions.wideStripOddGapThresholdContradiction
      (r := r) (w := w) (h := h) (d := Real.sqrt (1 - w ^ 2))
      (width_ne_zero_of_wideStrip hw) g hsum_le hpair hh

/--
Even-cardinality ordered upper-bound bridge for
Corollary `cor:exact-wide-sheared-strip-bands`.

For a Nat-indexed ordered list of the first `2 * r + 2` centers, the first
`2 * r` gaps are handled by consecutive triples and the last gap by the
adjacent-pair lower bound.  The exposed geometric input is the normalized
central-square compact branch of the center-area lemma.
-/
theorem no_even_ordered_openUnitSquare_centers_in_wide_strip_of_centerArea
    (haxis : ElementaryObstructions.AxisAlignedCentralCompactBranch)
    (r : ℕ) {w h : ℝ} (hw : 1 / Real.sqrt 2 ≤ w) (hw1 : w < 1)
    (hh : h < (r : ℝ) / w + Real.sqrt (1 - w ^ 2))
    {P : ℕ → Point} {c s : ℕ → ℝ}
    (hP : ∀ i, i ≤ 2 * r + 1 → P i ∈ RectangleScore.rectangle w h)
    (hcircle : ∀ i, i ≤ 2 * r + 1 → c i ^ 2 + s i ^ 2 = 1)
    (horder : ∀ i, i < 2 * r + 1 → (P i).2 ≤ (P (i + 1)).2)
    (h01 : ∀ i, i < r →
      Disjoint (openUnitSquare (P (2 * i)) (c (2 * i)) (s (2 * i)))
        (openUnitSquare (P (2 * i + 1)) (c (2 * i + 1)) (s (2 * i + 1))))
    (h02 : ∀ i, i < r →
      Disjoint (openUnitSquare (P (2 * i)) (c (2 * i)) (s (2 * i)))
        (openUnitSquare (P (2 * i + 2)) (c (2 * i + 2)) (s (2 * i + 2))))
    (h12 : ∀ i, i < r →
      Disjoint (openUnitSquare (P (2 * i + 1)) (c (2 * i + 1)) (s (2 * i + 1)))
        (openUnitSquare (P (2 * i + 2)) (c (2 * i + 2)) (s (2 * i + 2))))
    (hlast_disj :
      Disjoint (openUnitSquare (P (2 * r)) (c (2 * r)) (s (2 * r)))
        (openUnitSquare (P (2 * r + 1)) (c (2 * r + 1)) (s (2 * r + 1)))) :
    False := by
  let g : ℕ → ℝ := fun i => (P (i + 1)).2 - (P i).2
  have hsum_le : Finset.sum (Finset.range (2 * r + 1)) g ≤ h := by
    have hsum_eq :
        Finset.sum (Finset.range (2 * r + 1)) g = (P (2 * r + 1)).2 - (P 0).2 := by
      simpa [g] using sum_successive_sub (fun i => (P i).2) (2 * r + 1)
    rcases (by simpa [RectangleScore.rectangle] using hP 0 (by omega)) with
      ⟨hP0lo, _hP0hi⟩
    rcases (by simpa [RectangleScore.rectangle] using hP (2 * r + 1) (by omega)) with
      ⟨_hPlastlo, hPlasthi⟩
    have hP0y_nonneg : 0 ≤ (P 0).2 := by simpa using hP0lo.2
    have hPlasty_le : (P (2 * r + 1)).2 ≤ h := by simpa using hPlasthi.2
    rw [hsum_eq]
    linarith
  have hlast : Real.sqrt (1 - w ^ 2) ≤ g (2 * r) := by
    simpa [g] using
      ElementaryObstructions.wideStrip_ordered_pair_gap_lower
        hw hw1
        (hP (2 * r) (by omega))
        (hP (2 * r + 1) (by omega))
        (horder (2 * r) (by omega))
        (hcircle (2 * r) (by omega))
        (hcircle (2 * r + 1) (by omega))
        hlast_disj
  have hpair : ∀ i < r, 1 / w ≤ g (2 * i) + g (2 * i + 1) := by
    intro i hi
    simpa [g, Nat.add_assoc] using
      ElementaryObstructions.wideStrip_ordered_triple_gap_sum_lower_of_axisAlignedCentral
        haxis hw hw1
        (hP (2 * i) (by omega))
        (hP (2 * i + 1) (by omega))
        (hP (2 * i + 2) (by omega))
        (horder (2 * i) (by omega))
        (horder (2 * i + 1) (by omega))
        (hcircle (2 * i) (by omega))
        (hcircle (2 * i + 1) (by omega))
        (hcircle (2 * i + 2) (by omega))
        (h01 i hi) (h02 i hi) (h12 i hi)
  exact
    LatticeConstructions.wideStripEvenGapThresholdContradiction
      (r := r) (w := w) (h := h) (d := Real.sqrt (1 - w ^ 2))
      (width_ne_zero_of_wideStrip hw) g hsum_le hlast hpair hh

/--
Unordered finite odd-cardinality bridge for
Corollary `cor:exact-wide-sheared-strip-bands`.

The selected finite subfamily is sorted by center height using `Tuple.sort`,
then fed to the Nat-indexed ordered odd-cardinality obstruction above.
-/
private theorem no_odd_embedded_openUnitSquare_centers_in_wide_strip_of_centerArea
    (haxis : ElementaryObstructions.AxisAlignedCentralCompactBranch)
    (r : ℕ) {ι : Type*} {w h : ℝ}
    (hw : 1 / Real.sqrt 2 ≤ w) (hw1 : w < 1)
    (hh : h < (r : ℝ) / w)
    (e : Fin (2 * r + 1) ↪ ι)
    (center : ι → Point) (cos sin : ι → ℝ)
    (hcenter : ∀ i, center i ∈ RectangleScore.rectangle w h)
    (hcircle : ∀ i, (cos i) ^ 2 + (sin i) ^ 2 = 1)
    (hdisj :
      Pairwise
        (fun i j =>
          Disjoint (openUnitSquare (center i) (cos i) (sin i))
            (openUnitSquare (center j) (cos j) (sin j)))) :
    False := by
  classical
  let height : Fin (2 * r + 1) → ℝ := fun k => (center (e k)).2
  let σ : Equiv.Perm (Fin (2 * r + 1)) := Tuple.sort height
  let idx : ℕ → ι := fun i =>
    if hi : i ≤ 2 * r then e (σ ⟨i, Nat.lt_succ_of_le hi⟩) else e (σ 0)
  let P : ℕ → Point := fun i => center (idx i)
  let c : ℕ → ℝ := fun i => cos (idx i)
  let s : ℕ → ℝ := fun i => sin (idx i)
  have hmono : Monotone (height ∘ σ) := Tuple.monotone_sort height
  have index_ne {a b : ℕ} (ha : a ≤ 2 * r) (hb : b ≤ 2 * r) (hab : a ≠ b) :
      idx a ≠ idx b := by
    dsimp [idx]
    rw [dif_pos ha, dif_pos hb]
    intro heq
    have hσ : σ ⟨a, Nat.lt_succ_of_le ha⟩ = σ ⟨b, Nat.lt_succ_of_le hb⟩ := e.injective heq
    have hfin :
        (⟨a, Nat.lt_succ_of_le ha⟩ : Fin (2 * r + 1)) =
          ⟨b, Nat.lt_succ_of_le hb⟩ := Equiv.injective σ hσ
    exact hab (congrArg Fin.val hfin)
  have hP : ∀ i, i ≤ 2 * r → P i ∈ RectangleScore.rectangle w h := by
    intro i hi
    have hle : i ≤ 2 * r := by omega
    simpa [P, idx, hle] using hcenter (e (σ ⟨i, Nat.lt_succ_of_le hle⟩))
  have hcircle' : ∀ i, i ≤ 2 * r → c i ^ 2 + s i ^ 2 = 1 := by
    intro i hi
    have hle : i ≤ 2 * r := by omega
    simpa [c, s, idx, hle] using hcircle (e (σ ⟨i, Nat.lt_succ_of_le hle⟩))
  have horder : ∀ i, i < 2 * r → (P i).2 ≤ (P (i + 1)).2 := by
    intro i hi
    have hle : i ≤ 2 * r := by omega
    have hsucc_le : i + 1 ≤ 2 * r := by omega
    have hle_fin :
        (⟨i, Nat.lt_succ_of_le hle⟩ : Fin (2 * r + 1)) ≤
          ⟨i + 1, Nat.lt_succ_of_le hsucc_le⟩ := by
      rw [Fin.le_def]
      exact Nat.le_succ i
    simpa [P, idx, height, hle, hsucc_le] using hmono hle_fin
  have h01 : ∀ i, i < r →
      Disjoint (openUnitSquare (P (2 * i)) (c (2 * i)) (s (2 * i)))
        (openUnitSquare (P (2 * i + 1)) (c (2 * i + 1)) (s (2 * i + 1))) := by
    intro i hi
    have h0 : 2 * i ≤ 2 * r := by omega
    have h1 : 2 * i + 1 ≤ 2 * r := by omega
    have hneq : idx (2 * i) ≠ idx (2 * i + 1) := index_ne h0 h1 (by omega)
    simpa [P, c, s] using hdisj hneq
  have h02 : ∀ i, i < r →
      Disjoint (openUnitSquare (P (2 * i)) (c (2 * i)) (s (2 * i)))
        (openUnitSquare (P (2 * i + 2)) (c (2 * i + 2)) (s (2 * i + 2))) := by
    intro i hi
    have h0 : 2 * i ≤ 2 * r := by omega
    have h2 : 2 * i + 2 ≤ 2 * r := by omega
    have hneq : idx (2 * i) ≠ idx (2 * i + 2) := index_ne h0 h2 (by omega)
    simpa [P, c, s] using hdisj hneq
  have h12 : ∀ i, i < r →
      Disjoint (openUnitSquare (P (2 * i + 1)) (c (2 * i + 1)) (s (2 * i + 1)))
        (openUnitSquare (P (2 * i + 2)) (c (2 * i + 2)) (s (2 * i + 2))) := by
    intro i hi
    have h1 : 2 * i + 1 ≤ 2 * r := by omega
    have h2 : 2 * i + 2 ≤ 2 * r := by omega
    have hneq : idx (2 * i + 1) ≠ idx (2 * i + 2) := index_ne h1 h2 (by omega)
    simpa [P, c, s] using hdisj hneq
  exact
    no_odd_ordered_openUnitSquare_centers_in_wide_strip_of_centerArea
      haxis r hw hw1 hh hP hcircle' horder h01 h02 h12

/--
Unordered finite even-cardinality bridge for
Corollary `cor:exact-wide-sheared-strip-bands`.

The selected finite subfamily is sorted by center height using `Tuple.sort`,
then fed to the Nat-indexed ordered even-cardinality obstruction above.
-/
private theorem no_even_embedded_openUnitSquare_centers_in_wide_strip_of_centerArea
    (haxis : ElementaryObstructions.AxisAlignedCentralCompactBranch)
    (r : ℕ) {ι : Type*} {w h : ℝ}
    (hw : 1 / Real.sqrt 2 ≤ w) (hw1 : w < 1)
    (hh : h < (r : ℝ) / w + Real.sqrt (1 - w ^ 2))
    (e : Fin (2 * r + 2) ↪ ι)
    (center : ι → Point) (cos sin : ι → ℝ)
    (hcenter : ∀ i, center i ∈ RectangleScore.rectangle w h)
    (hcircle : ∀ i, (cos i) ^ 2 + (sin i) ^ 2 = 1)
    (hdisj :
      Pairwise
        (fun i j =>
          Disjoint (openUnitSquare (center i) (cos i) (sin i))
            (openUnitSquare (center j) (cos j) (sin j)))) :
    False := by
  classical
  let height : Fin (2 * r + 2) → ℝ := fun k => (center (e k)).2
  let σ : Equiv.Perm (Fin (2 * r + 2)) := Tuple.sort height
  let idx : ℕ → ι := fun i =>
    if hi : i ≤ 2 * r + 1 then e (σ ⟨i, Nat.lt_succ_of_le hi⟩) else e (σ 0)
  let P : ℕ → Point := fun i => center (idx i)
  let c : ℕ → ℝ := fun i => cos (idx i)
  let s : ℕ → ℝ := fun i => sin (idx i)
  have hmono : Monotone (height ∘ σ) := Tuple.monotone_sort height
  have index_ne {a b : ℕ} (ha : a ≤ 2 * r + 1) (hb : b ≤ 2 * r + 1) (hab : a ≠ b) :
      idx a ≠ idx b := by
    dsimp [idx]
    rw [dif_pos ha, dif_pos hb]
    intro heq
    have hσ : σ ⟨a, Nat.lt_succ_of_le ha⟩ = σ ⟨b, Nat.lt_succ_of_le hb⟩ := e.injective heq
    have hfin :
        (⟨a, Nat.lt_succ_of_le ha⟩ : Fin (2 * r + 2)) =
          ⟨b, Nat.lt_succ_of_le hb⟩ := Equiv.injective σ hσ
    exact hab (congrArg Fin.val hfin)
  have hP : ∀ i, i ≤ 2 * r + 1 → P i ∈ RectangleScore.rectangle w h := by
    intro i hi
    have hle : i ≤ 2 * r + 1 := by omega
    simpa [P, idx, hle] using hcenter (e (σ ⟨i, Nat.lt_succ_of_le hle⟩))
  have hcircle' : ∀ i, i ≤ 2 * r + 1 → c i ^ 2 + s i ^ 2 = 1 := by
    intro i hi
    have hle : i ≤ 2 * r + 1 := by omega
    simpa [c, s, idx, hle] using hcircle (e (σ ⟨i, Nat.lt_succ_of_le hle⟩))
  have horder : ∀ i, i < 2 * r + 1 → (P i).2 ≤ (P (i + 1)).2 := by
    intro i hi
    have hle : i ≤ 2 * r + 1 := by omega
    have hsucc_le : i + 1 ≤ 2 * r + 1 := by omega
    have hle_fin :
        (⟨i, Nat.lt_succ_of_le hle⟩ : Fin (2 * r + 2)) ≤
          ⟨i + 1, Nat.lt_succ_of_le hsucc_le⟩ := by
      rw [Fin.le_def]
      exact Nat.le_succ i
    simpa [P, idx, height, hle, hsucc_le] using hmono hle_fin
  have h01 : ∀ i, i < r →
      Disjoint (openUnitSquare (P (2 * i)) (c (2 * i)) (s (2 * i)))
        (openUnitSquare (P (2 * i + 1)) (c (2 * i + 1)) (s (2 * i + 1))) := by
    intro i hi
    have h0 : 2 * i ≤ 2 * r + 1 := by omega
    have h1 : 2 * i + 1 ≤ 2 * r + 1 := by omega
    have hneq : idx (2 * i) ≠ idx (2 * i + 1) := index_ne h0 h1 (by omega)
    simpa [P, c, s] using hdisj hneq
  have h02 : ∀ i, i < r →
      Disjoint (openUnitSquare (P (2 * i)) (c (2 * i)) (s (2 * i)))
        (openUnitSquare (P (2 * i + 2)) (c (2 * i + 2)) (s (2 * i + 2))) := by
    intro i hi
    have h0 : 2 * i ≤ 2 * r + 1 := by omega
    have h2 : 2 * i + 2 ≤ 2 * r + 1 := by omega
    have hneq : idx (2 * i) ≠ idx (2 * i + 2) := index_ne h0 h2 (by omega)
    simpa [P, c, s] using hdisj hneq
  have h12 : ∀ i, i < r →
      Disjoint (openUnitSquare (P (2 * i + 1)) (c (2 * i + 1)) (s (2 * i + 1)))
        (openUnitSquare (P (2 * i + 2)) (c (2 * i + 2)) (s (2 * i + 2))) := by
    intro i hi
    have h1 : 2 * i + 1 ≤ 2 * r + 1 := by omega
    have h2 : 2 * i + 2 ≤ 2 * r + 1 := by omega
    have hneq : idx (2 * i + 1) ≠ idx (2 * i + 2) := index_ne h1 h2 (by omega)
    simpa [P, c, s] using hdisj hneq
  have hlast_disj :
      Disjoint (openUnitSquare (P (2 * r)) (c (2 * r)) (s (2 * r)))
        (openUnitSquare (P (2 * r + 1)) (c (2 * r + 1)) (s (2 * r + 1))) := by
    have h0 : 2 * r ≤ 2 * r + 1 := by omega
    have h1 : 2 * r + 1 ≤ 2 * r + 1 := by omega
    have hneq : idx (2 * r) ≠ idx (2 * r + 1) := index_ne h0 h1 (by omega)
    simpa [P, c, s] using hdisj hneq
  exact
    no_even_ordered_openUnitSquare_centers_in_wide_strip_of_centerArea
      haxis r hw hw1 hh hP hcircle' horder h01 h02 h12 hlast_disj

/--
General finite-cardinality odd-threshold upper bound for
Corollary `cor:exact-wide-sheared-strip-bands`.

Under the exact odd-cardinality threshold and the normalized compact
center-area input, a finite pairwise-disjoint family of rotated unit-square
interiors with centers in the `w × h` rectangle has at most `2 * r` members.
-/
theorem card_le_two_mul_of_openUnitSquare_centers_in_wide_strip_of_centerArea
    (haxis : ElementaryObstructions.AxisAlignedCentralCompactBranch)
    (r : ℕ) {ι : Type*} [Fintype ι] {w h : ℝ}
    (hw : 1 / Real.sqrt 2 ≤ w) (hw1 : w < 1)
    (hh : h < (r : ℝ) / w)
    (center : ι → Point) (cos sin : ι → ℝ)
    (hcenter : ∀ i, center i ∈ RectangleScore.rectangle w h)
    (hcircle : ∀ i, (cos i) ^ 2 + (sin i) ^ 2 = 1)
    (hdisj :
      Pairwise
        (fun i j =>
          Disjoint (openUnitSquare (center i) (cos i) (sin i))
            (openUnitSquare (center j) (cos j) (sin j)))) :
    Fintype.card ι ≤ 2 * r := by
  classical
  refine card_le_of_no_succ_embedding (n := 2 * r) ?_
  intro e
  exact no_odd_embedded_openUnitSquare_centers_in_wide_strip_of_centerArea
    haxis r hw hw1 hh e center cos sin hcenter hcircle hdisj

/--
General finite-cardinality even-threshold upper bound for
Corollary `cor:exact-wide-sheared-strip-bands`.

Under the exact even-cardinality threshold and the normalized compact
center-area input, a finite pairwise-disjoint family of rotated unit-square
interiors with centers in the `w × h` rectangle has at most `2 * r + 1`
members.
-/
theorem card_le_two_mul_add_one_of_openUnitSquare_centers_in_wide_strip_of_centerArea
    (haxis : ElementaryObstructions.AxisAlignedCentralCompactBranch)
    (r : ℕ) {ι : Type*} [Fintype ι] {w h : ℝ}
    (hw : 1 / Real.sqrt 2 ≤ w) (hw1 : w < 1)
    (hh : h < (r : ℝ) / w + Real.sqrt (1 - w ^ 2))
    (center : ι → Point) (cos sin : ι → ℝ)
    (hcenter : ∀ i, center i ∈ RectangleScore.rectangle w h)
    (hcircle : ∀ i, (cos i) ^ 2 + (sin i) ^ 2 = 1)
    (hdisj :
      Pairwise
        (fun i j =>
          Disjoint (openUnitSquare (center i) (cos i) (sin i))
            (openUnitSquare (center j) (cos j) (sin j)))) :
    Fintype.card ι ≤ 2 * r + 1 := by
  classical
  refine card_le_of_no_succ_embedding (n := 2 * r + 1) ?_
  intro e
  exact no_even_embedded_openUnitSquare_centers_in_wide_strip_of_centerArea
    haxis r hw hw1 hh e center cos sin hcenter hcircle hdisj

/--
Five-center ordered upper-bound bridge for
Corollary `cor:exact-wide-sheared-strip-bands`.

The geometric consecutive-triple estimate supplies the two paired gap lower
bounds, and the algebraic odd-gap summation lemma turns those into the
threshold contradiction `h < 2 / w`.  The exposed geometric input is the
normalized central-square compact branch of the center-area lemma.
-/
theorem no_five_ordered_openUnitSquare_centers_in_wide_strip_of_centerArea
    (haxis : ElementaryObstructions.AxisAlignedCentralCompactBranch)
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
        ElementaryObstructions.wideStrip_ordered_triple_gap_sum_lower_of_axisAlignedCentral
          haxis hw hw1 hP₀ hP₁ hP₂ h01_order h12_order
          hcircle₀ hcircle₁ hcircle₂ h01 h02 h12
    · dsimp [g]
      exact
        ElementaryObstructions.wideStrip_ordered_triple_gap_sum_lower_of_axisAlignedCentral
          haxis hw hw1 hP₂ hP₃ hP₄ h23_order h34_order
          hcircle₂ hcircle₃ hcircle₄ h23 h24 h34
  exact
    LatticeConstructions.wideStripOddGapThresholdContradiction
      (r := 2) (w := w) (h := h) (d := Real.sqrt (1 - w ^ 2))
      (width_ne_zero_of_wideStrip hw) g hsum_le hpair hh

/--
Unordered five-center upper-bound bridge for
Corollary `cor:exact-wide-sheared-strip-bands`.

This removes the ordered-height input from
`no_five_ordered_openUnitSquare_centers_in_wide_strip_of_centerArea` for five
named centers by sorting them by height and then applying the checked ordered
bridge.
-/
theorem no_five_openUnitSquare_centers_in_wide_strip_of_centerArea
    (haxis : ElementaryObstructions.AxisAlignedCentralCompactBranch)
    {w h : ℝ} (hw : 1 / Real.sqrt 2 ≤ w) (hw1 : w < 1)
    (hh : h < (2 : ℝ) / w)
    {A B C D E : Point} {cA sA cB sB cC sC cD sD cE sE : ℝ}
    (hA : A ∈ RectangleScore.rectangle w h)
    (hB : B ∈ RectangleScore.rectangle w h)
    (hC : C ∈ RectangleScore.rectangle w h)
    (hD : D ∈ RectangleScore.rectangle w h)
    (hE : E ∈ RectangleScore.rectangle w h)
    (hcircleA : cA ^ 2 + sA ^ 2 = 1)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hcircleD : cD ^ 2 + sD ^ 2 = 1)
    (hcircleE : cE ^ 2 + sE ^ 2 = 1)
    (hAB : Disjoint (openUnitSquare A cA sA) (openUnitSquare B cB sB))
    (hAC : Disjoint (openUnitSquare A cA sA) (openUnitSquare C cC sC))
    (hAD : Disjoint (openUnitSquare A cA sA) (openUnitSquare D cD sD))
    (hAE : Disjoint (openUnitSquare A cA sA) (openUnitSquare E cE sE))
    (hBC : Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC))
    (hBD : Disjoint (openUnitSquare B cB sB) (openUnitSquare D cD sD))
    (hBE : Disjoint (openUnitSquare B cB sB) (openUnitSquare E cE sE))
    (hCD : Disjoint (openUnitSquare C cC sC) (openUnitSquare D cD sD))
    (hCE : Disjoint (openUnitSquare C cC sC) (openUnitSquare E cE sE))
    (hDE : Disjoint (openUnitSquare D cD sD) (openUnitSquare E cE sE)) :
    False := by
  have ordered
      {P₀ P₁ P₂ P₃ P₄ : Point}
      {c₀ s₀ c₁ s₁ c₂ s₂ c₃ s₃ c₄ s₄ : ℝ}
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
      False :=
    no_five_ordered_openUnitSquare_centers_in_wide_strip_of_centerArea
      haxis hw hw1 hh hP₀ hP₁ hP₂ hP₃ hP₄
      hcircle₀ hcircle₁ hcircle₂ hcircle₃ hcircle₄
      h01_order h12_order h23_order h34_order h01 h02 h12 h23 h24 h34
  have insert_sorted
      {P₀ P₁ P₂ P₃ P₄ : Point}
      {c₀ s₀ c₁ s₁ c₂ s₂ c₃ s₃ c₄ s₄ : ℝ}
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
      (h01 : Disjoint (openUnitSquare P₀ c₀ s₀) (openUnitSquare P₁ c₁ s₁))
      (h02 : Disjoint (openUnitSquare P₀ c₀ s₀) (openUnitSquare P₂ c₂ s₂))
      (h03 : Disjoint (openUnitSquare P₀ c₀ s₀) (openUnitSquare P₃ c₃ s₃))
      (h04 : Disjoint (openUnitSquare P₀ c₀ s₀) (openUnitSquare P₄ c₄ s₄))
      (h12 : Disjoint (openUnitSquare P₁ c₁ s₁) (openUnitSquare P₂ c₂ s₂))
      (h13 : Disjoint (openUnitSquare P₁ c₁ s₁) (openUnitSquare P₃ c₃ s₃))
      (h14 : Disjoint (openUnitSquare P₁ c₁ s₁) (openUnitSquare P₄ c₄ s₄))
      (h23 : Disjoint (openUnitSquare P₂ c₂ s₂) (openUnitSquare P₃ c₃ s₃))
      (h24 : Disjoint (openUnitSquare P₂ c₂ s₂) (openUnitSquare P₄ c₄ s₄))
      (h34 : Disjoint (openUnitSquare P₃ c₃ s₃) (openUnitSquare P₄ c₄ s₄))
      (h01_order : P₀.2 ≤ P₁.2) (h12_order : P₁.2 ≤ P₂.2)
      (h23_order : P₂.2 ≤ P₃.2) :
      False := by
    by_cases h34_order : P₃.2 ≤ P₄.2
    · exact ordered hP₀ hP₁ hP₂ hP₃ hP₄
        hcircle₀ hcircle₁ hcircle₂ hcircle₃ hcircle₄
        h01_order h12_order h23_order h34_order h01 h02 h12 h23 h24 h34
    · have h43_order : P₄.2 ≤ P₃.2 := le_of_not_ge h34_order
      by_cases h24_order : P₂.2 ≤ P₄.2
      · exact ordered hP₀ hP₁ hP₂ hP₄ hP₃
          hcircle₀ hcircle₁ hcircle₂ hcircle₄ hcircle₃
          h01_order h12_order h24_order h43_order h01 h02 h12 h24 h23 h34.symm
      · have h42_order : P₄.2 ≤ P₂.2 := le_of_not_ge h24_order
        by_cases h14_order : P₁.2 ≤ P₄.2
        · exact ordered hP₀ hP₁ hP₄ hP₂ hP₃
            hcircle₀ hcircle₁ hcircle₄ hcircle₂ hcircle₃
            h01_order h14_order h42_order h23_order h01 h04 h14 h24.symm h34.symm h23
        · have h41_order : P₄.2 ≤ P₁.2 := le_of_not_ge h14_order
          by_cases h04_order : P₀.2 ≤ P₄.2
          · exact ordered hP₀ hP₄ hP₁ hP₂ hP₃
              hcircle₀ hcircle₄ hcircle₁ hcircle₂ hcircle₃
              h04_order h41_order h12_order h23_order h04 h01 h14.symm h12 h13 h23
          · have h40_order : P₄.2 ≤ P₀.2 := le_of_not_ge h04_order
            exact ordered hP₄ hP₀ hP₁ hP₂ hP₃
              hcircle₄ hcircle₀ hcircle₁ hcircle₂ hcircle₃
              h40_order h01_order h12_order h23_order h04.symm h14.symm h01 h12 h13 h23
  have insert_fourth
      {P₀ P₁ P₂ P₃ P₄ : Point}
      {c₀ s₀ c₁ s₁ c₂ s₂ c₃ s₃ c₄ s₄ : ℝ}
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
      (h01 : Disjoint (openUnitSquare P₀ c₀ s₀) (openUnitSquare P₁ c₁ s₁))
      (h02 : Disjoint (openUnitSquare P₀ c₀ s₀) (openUnitSquare P₂ c₂ s₂))
      (h03 : Disjoint (openUnitSquare P₀ c₀ s₀) (openUnitSquare P₃ c₃ s₃))
      (h04 : Disjoint (openUnitSquare P₀ c₀ s₀) (openUnitSquare P₄ c₄ s₄))
      (h12 : Disjoint (openUnitSquare P₁ c₁ s₁) (openUnitSquare P₂ c₂ s₂))
      (h13 : Disjoint (openUnitSquare P₁ c₁ s₁) (openUnitSquare P₃ c₃ s₃))
      (h14 : Disjoint (openUnitSquare P₁ c₁ s₁) (openUnitSquare P₄ c₄ s₄))
      (h23 : Disjoint (openUnitSquare P₂ c₂ s₂) (openUnitSquare P₃ c₃ s₃))
      (h24 : Disjoint (openUnitSquare P₂ c₂ s₂) (openUnitSquare P₄ c₄ s₄))
      (h34 : Disjoint (openUnitSquare P₃ c₃ s₃) (openUnitSquare P₄ c₄ s₄))
      (h01_order : P₀.2 ≤ P₁.2) (h12_order : P₁.2 ≤ P₂.2) :
      False := by
    by_cases h23_order : P₂.2 ≤ P₃.2
    · exact insert_sorted hP₀ hP₁ hP₂ hP₃ hP₄
        hcircle₀ hcircle₁ hcircle₂ hcircle₃ hcircle₄
        h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
        h01_order h12_order h23_order
    · have h32_order : P₃.2 ≤ P₂.2 := le_of_not_ge h23_order
      by_cases h13_order : P₁.2 ≤ P₃.2
      · exact insert_sorted hP₀ hP₁ hP₃ hP₂ hP₄
          hcircle₀ hcircle₁ hcircle₃ hcircle₂ hcircle₄
          h01 h03 h02 h04 h13 h12 h14 h23.symm h34 h24
          h01_order h13_order h32_order
      · have h31_order : P₃.2 ≤ P₁.2 := le_of_not_ge h13_order
        by_cases h03_order : P₀.2 ≤ P₃.2
        · exact insert_sorted hP₀ hP₃ hP₁ hP₂ hP₄
            hcircle₀ hcircle₃ hcircle₁ hcircle₂ hcircle₄
            h03 h01 h02 h04 h13.symm h23.symm h34 h12 h14 h24
            h03_order h31_order h12_order
        · have h30_order : P₃.2 ≤ P₀.2 := le_of_not_ge h03_order
          exact insert_sorted hP₃ hP₀ hP₁ hP₂ hP₄
            hcircle₃ hcircle₀ hcircle₁ hcircle₂ hcircle₄
            h03.symm h13.symm h23.symm h34 h01 h02 h04 h12 h14 h24
            h30_order h01_order h12_order
  by_cases hAB_order : A.2 ≤ B.2
  · by_cases hBC_order : B.2 ≤ C.2
    · exact insert_fourth hA hB hC hD hE
        hcircleA hcircleB hcircleC hcircleD hcircleE
        hAB hAC hAD hAE hBC hBD hBE hCD hCE hDE
        hAB_order hBC_order
    · have hCB_order : C.2 ≤ B.2 := le_of_not_ge hBC_order
      by_cases hAC_order : A.2 ≤ C.2
      · exact insert_fourth hA hC hB hD hE
          hcircleA hcircleC hcircleB hcircleD hcircleE
          hAC hAB hAD hAE hBC.symm hCD hCE hBD hBE hDE
          hAC_order hCB_order
      · have hCA_order : C.2 ≤ A.2 := le_of_not_ge hAC_order
        exact insert_fourth hC hA hB hD hE
          hcircleC hcircleA hcircleB hcircleD hcircleE
          hAC.symm hBC.symm hCD hCE hAB hAD hAE hBD hBE hDE
          hCA_order hAB_order
  · have hBA_order : B.2 ≤ A.2 := le_of_not_ge hAB_order
    by_cases hAC_order : A.2 ≤ C.2
    · exact insert_fourth hB hA hC hD hE
        hcircleB hcircleA hcircleC hcircleD hcircleE
        hAB.symm hBC hBD hBE hAC hAD hAE hCD hCE hDE
        hBA_order hAC_order
    · have hCA_order : C.2 ≤ A.2 := le_of_not_ge hAC_order
      by_cases hBC_order : B.2 ≤ C.2
      · exact insert_fourth hB hC hA hD hE
          hcircleB hcircleC hcircleA hcircleD hcircleE
          hBC hAB.symm hBD hBE hAC.symm hCD hCE hAD hAE hDE
          hBC_order hCA_order
      · have hCB_order : C.2 ≤ B.2 := le_of_not_ge hBC_order
        exact insert_fourth hC hB hA hD hE
          hcircleC hcircleB hcircleA hcircleD hcircleE
          hBC.symm hAC.symm hCD hCE hAB.symm hBD hBE hAD hAE hDE
          hCB_order hBA_order

/--
Finite-cardinality upper-bound reduction for the fixed five-center case of
Corollary `cor:exact-wide-sheared-strip-bands`.

Under the exact five-center wide-strip threshold and the normalized compact
center-area input, a finite pairwise-disjoint family of rotated unit-square
interiors with centers in the `w × h` rectangle has at most four members.
-/
theorem card_le_four_of_openUnitSquare_centers_in_wide_strip_of_centerArea
    (haxis : ElementaryObstructions.AxisAlignedCentralCompactBranch)
    {ι : Type*} [Fintype ι] {w h : ℝ}
    (hw : 1 / Real.sqrt 2 ≤ w) (hw1 : w < 1)
    (hh : h < (2 : ℝ) / w)
    (center : ι → Point) (cos sin : ι → ℝ)
    (hcenter : ∀ i, center i ∈ RectangleScore.rectangle w h)
    (hcircle : ∀ i, (cos i) ^ 2 + (sin i) ^ 2 = 1)
    (hdisj :
      Pairwise
        (fun i j =>
          Disjoint (openUnitSquare (center i) (cos i) (sin i))
            (openUnitSquare (center j) (cos j) (sin j)))) :
    Fintype.card ι ≤ 4 := by
  classical
  refine card_le_of_no_succ_embedding (n := 4) ?_
  intro e
  let i0 : ι := e 0
  let i1 : ι := e 1
  let i2 : ι := e 2
  let i3 : ι := e 3
  let i4 : ι := e 4
  have h01 : i0 ≠ i1 := by
    exact e.injective.ne (by decide : (0 : Fin 5) ≠ 1)
  have h02 : i0 ≠ i2 := by
    exact e.injective.ne (by decide : (0 : Fin 5) ≠ 2)
  have h03 : i0 ≠ i3 := by
    exact e.injective.ne (by decide : (0 : Fin 5) ≠ 3)
  have h04 : i0 ≠ i4 := by
    exact e.injective.ne (by decide : (0 : Fin 5) ≠ 4)
  have h12 : i1 ≠ i2 := by
    exact e.injective.ne (by decide : (1 : Fin 5) ≠ 2)
  have h13 : i1 ≠ i3 := by
    exact e.injective.ne (by decide : (1 : Fin 5) ≠ 3)
  have h14 : i1 ≠ i4 := by
    exact e.injective.ne (by decide : (1 : Fin 5) ≠ 4)
  have h23 : i2 ≠ i3 := by
    exact e.injective.ne (by decide : (2 : Fin 5) ≠ 3)
  have h24 : i2 ≠ i4 := by
    exact e.injective.ne (by decide : (2 : Fin 5) ≠ 4)
  have h34 : i3 ≠ i4 := by
    exact e.injective.ne (by decide : (3 : Fin 5) ≠ 4)
  exact no_five_openUnitSquare_centers_in_wide_strip_of_centerArea
    haxis hw hw1 hh
    (hcenter i0) (hcenter i1) (hcenter i2) (hcenter i3) (hcenter i4)
    (hcircle i0) (hcircle i1) (hcircle i2) (hcircle i3) (hcircle i4)
    (hdisj h01) (hdisj h02) (hdisj h03) (hdisj h04)
    (hdisj h12) (hdisj h13) (hdisj h14)
    (hdisj h23) (hdisj h24) (hdisj h34)

/--
Six-center ordered upper-bound bridge for
Corollary `cor:exact-wide-sheared-strip-bands`.

This is the fixed even-cardinality companion to
`no_five_ordered_openUnitSquare_centers_in_wide_strip_of_centerArea`: two
consecutive triples give the paired lower bounds, and the final adjacent pair
contributes the `sqrt (1 - w ^ 2)` gap.  The exposed geometric input is the
normalized central-square compact branch of the center-area lemma.
-/
theorem no_six_ordered_openUnitSquare_centers_in_wide_strip_of_centerArea
    (haxis : ElementaryObstructions.AxisAlignedCentralCompactBranch)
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
        ElementaryObstructions.wideStrip_ordered_triple_gap_sum_lower_of_axisAlignedCentral
          haxis hw hw1 hP₀ hP₁ hP₂ h01_order h12_order
          hcircle₀ hcircle₁ hcircle₂ h01 h02 h12
    · dsimp [g]
      exact
        ElementaryObstructions.wideStrip_ordered_triple_gap_sum_lower_of_axisAlignedCentral
          haxis hw hw1 hP₂ hP₃ hP₄ h23_order h34_order
          hcircle₂ hcircle₃ hcircle₄ h23 h24 h34
  exact
    LatticeConstructions.wideStripEvenGapThresholdContradiction
      (r := 2) (w := w) (h := h) (d := Real.sqrt (1 - w ^ 2))
      (width_ne_zero_of_wideStrip hw) g hsum_le hlast hpair hh

/--
Unordered six-center upper-bound bridge for
Corollary `cor:exact-wide-sheared-strip-bands`.

This removes the ordered-height input from
`no_six_ordered_openUnitSquare_centers_in_wide_strip_of_centerArea` for six
named centers by sorting them by height and then applying the checked ordered
bridge.
-/
theorem no_six_openUnitSquare_centers_in_wide_strip_of_centerArea
    (haxis : ElementaryObstructions.AxisAlignedCentralCompactBranch)
    {w h : ℝ} (hw : 1 / Real.sqrt 2 ≤ w) (hw1 : w < 1)
    (hh : h < (2 : ℝ) / w + Real.sqrt (1 - w ^ 2))
    {A B C D E F : Point}
    {cA sA cB sB cC sC cD sD cE sE cF sF : ℝ}
    (hA : A ∈ RectangleScore.rectangle w h)
    (hB : B ∈ RectangleScore.rectangle w h)
    (hC : C ∈ RectangleScore.rectangle w h)
    (hD : D ∈ RectangleScore.rectangle w h)
    (hE : E ∈ RectangleScore.rectangle w h)
    (hF : F ∈ RectangleScore.rectangle w h)
    (hcircleA : cA ^ 2 + sA ^ 2 = 1)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hcircleD : cD ^ 2 + sD ^ 2 = 1)
    (hcircleE : cE ^ 2 + sE ^ 2 = 1)
    (hcircleF : cF ^ 2 + sF ^ 2 = 1)
    (hAB : Disjoint (openUnitSquare A cA sA) (openUnitSquare B cB sB))
    (hAC : Disjoint (openUnitSquare A cA sA) (openUnitSquare C cC sC))
    (hAD : Disjoint (openUnitSquare A cA sA) (openUnitSquare D cD sD))
    (hAE : Disjoint (openUnitSquare A cA sA) (openUnitSquare E cE sE))
    (hAF : Disjoint (openUnitSquare A cA sA) (openUnitSquare F cF sF))
    (hBC : Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC))
    (hBD : Disjoint (openUnitSquare B cB sB) (openUnitSquare D cD sD))
    (hBE : Disjoint (openUnitSquare B cB sB) (openUnitSquare E cE sE))
    (hBF : Disjoint (openUnitSquare B cB sB) (openUnitSquare F cF sF))
    (hCD : Disjoint (openUnitSquare C cC sC) (openUnitSquare D cD sD))
    (hCE : Disjoint (openUnitSquare C cC sC) (openUnitSquare E cE sE))
    (hCF : Disjoint (openUnitSquare C cC sC) (openUnitSquare F cF sF))
    (hDE : Disjoint (openUnitSquare D cD sD) (openUnitSquare E cE sE))
    (hDF : Disjoint (openUnitSquare D cD sD) (openUnitSquare F cF sF))
    (hEF : Disjoint (openUnitSquare E cE sE) (openUnitSquare F cF sF)) :
    False := by
  have ordered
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
      False :=
    no_six_ordered_openUnitSquare_centers_in_wide_strip_of_centerArea
      haxis hw hw1 hh hP₀ hP₁ hP₂ hP₃ hP₄ hP₅
      hcircle₀ hcircle₁ hcircle₂ hcircle₃ hcircle₄ hcircle₅
      h01_order h12_order h23_order h34_order h45_order
      h01 h02 h12 h23 h24 h34 h45
  have insert_sixth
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
      (h01 : Disjoint (openUnitSquare P₀ c₀ s₀) (openUnitSquare P₁ c₁ s₁))
      (h02 : Disjoint (openUnitSquare P₀ c₀ s₀) (openUnitSquare P₂ c₂ s₂))
      (h03 : Disjoint (openUnitSquare P₀ c₀ s₀) (openUnitSquare P₃ c₃ s₃))
      (h04 : Disjoint (openUnitSquare P₀ c₀ s₀) (openUnitSquare P₄ c₄ s₄))
      (h05 : Disjoint (openUnitSquare P₀ c₀ s₀) (openUnitSquare P₅ c₅ s₅))
      (h12 : Disjoint (openUnitSquare P₁ c₁ s₁) (openUnitSquare P₂ c₂ s₂))
      (h13 : Disjoint (openUnitSquare P₁ c₁ s₁) (openUnitSquare P₃ c₃ s₃))
      (h14 : Disjoint (openUnitSquare P₁ c₁ s₁) (openUnitSquare P₄ c₄ s₄))
      (h15 : Disjoint (openUnitSquare P₁ c₁ s₁) (openUnitSquare P₅ c₅ s₅))
      (h23 : Disjoint (openUnitSquare P₂ c₂ s₂) (openUnitSquare P₃ c₃ s₃))
      (h24 : Disjoint (openUnitSquare P₂ c₂ s₂) (openUnitSquare P₄ c₄ s₄))
      (h25 : Disjoint (openUnitSquare P₂ c₂ s₂) (openUnitSquare P₅ c₅ s₅))
      (h34 : Disjoint (openUnitSquare P₃ c₃ s₃) (openUnitSquare P₄ c₄ s₄))
      (h35 : Disjoint (openUnitSquare P₃ c₃ s₃) (openUnitSquare P₅ c₅ s₅))
      (h45 : Disjoint (openUnitSquare P₄ c₄ s₄) (openUnitSquare P₅ c₅ s₅))
      (h01_order : P₀.2 ≤ P₁.2) (h12_order : P₁.2 ≤ P₂.2)
      (h23_order : P₂.2 ≤ P₃.2) (h34_order : P₃.2 ≤ P₄.2) :
      False := by
    by_cases h45_order : P₄.2 ≤ P₅.2
    · exact ordered hP₀ hP₁ hP₂ hP₃ hP₄ hP₅
        hcircle₀ hcircle₁ hcircle₂ hcircle₃ hcircle₄ hcircle₅
        h01_order h12_order h23_order h34_order h45_order
        h01 h02 h12 h23 h24 h34 h45
    · have h54_order : P₅.2 ≤ P₄.2 := le_of_not_ge h45_order
      by_cases h35_order : P₃.2 ≤ P₅.2
      · exact ordered hP₀ hP₁ hP₂ hP₃ hP₅ hP₄
          hcircle₀ hcircle₁ hcircle₂ hcircle₃ hcircle₅ hcircle₄
          h01_order h12_order h23_order h35_order h54_order
          h01 h02 h12 h23 h25 h35 h45.symm
      · have h53_order : P₅.2 ≤ P₃.2 := le_of_not_ge h35_order
        by_cases h25_order : P₂.2 ≤ P₅.2
        · exact ordered hP₀ hP₁ hP₂ hP₅ hP₃ hP₄
            hcircle₀ hcircle₁ hcircle₂ hcircle₅ hcircle₃ hcircle₄
            h01_order h12_order h25_order h53_order h34_order
            h01 h02 h12 h25 h23 h35.symm h34
        · have h52_order : P₅.2 ≤ P₂.2 := le_of_not_ge h25_order
          by_cases h15_order : P₁.2 ≤ P₅.2
          · exact ordered hP₀ hP₁ hP₅ hP₂ hP₃ hP₄
              hcircle₀ hcircle₁ hcircle₅ hcircle₂ hcircle₃ hcircle₄
              h01_order h15_order h52_order h23_order h34_order
              h01 h05 h15 h25.symm h35.symm h23 h34
          · have h51_order : P₅.2 ≤ P₁.2 := le_of_not_ge h15_order
            by_cases h05_order : P₀.2 ≤ P₅.2
            · exact ordered hP₀ hP₅ hP₁ hP₂ hP₃ hP₄
                hcircle₀ hcircle₅ hcircle₁ hcircle₂ hcircle₃ hcircle₄
                h05_order h51_order h12_order h23_order h34_order
                h05 h01 h15.symm h12 h13 h23 h34
            · have h50_order : P₅.2 ≤ P₀.2 := le_of_not_ge h05_order
              exact ordered hP₅ hP₀ hP₁ hP₂ hP₃ hP₄
                hcircle₅ hcircle₀ hcircle₁ hcircle₂ hcircle₃ hcircle₄
                h50_order h01_order h12_order h23_order h34_order
                h05.symm h15.symm h01 h12 h13 h23 h34
  have insert_fifth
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
      (h01 : Disjoint (openUnitSquare P₀ c₀ s₀) (openUnitSquare P₁ c₁ s₁))
      (h02 : Disjoint (openUnitSquare P₀ c₀ s₀) (openUnitSquare P₂ c₂ s₂))
      (h03 : Disjoint (openUnitSquare P₀ c₀ s₀) (openUnitSquare P₃ c₃ s₃))
      (h04 : Disjoint (openUnitSquare P₀ c₀ s₀) (openUnitSquare P₄ c₄ s₄))
      (h05 : Disjoint (openUnitSquare P₀ c₀ s₀) (openUnitSquare P₅ c₅ s₅))
      (h12 : Disjoint (openUnitSquare P₁ c₁ s₁) (openUnitSquare P₂ c₂ s₂))
      (h13 : Disjoint (openUnitSquare P₁ c₁ s₁) (openUnitSquare P₃ c₃ s₃))
      (h14 : Disjoint (openUnitSquare P₁ c₁ s₁) (openUnitSquare P₄ c₄ s₄))
      (h15 : Disjoint (openUnitSquare P₁ c₁ s₁) (openUnitSquare P₅ c₅ s₅))
      (h23 : Disjoint (openUnitSquare P₂ c₂ s₂) (openUnitSquare P₃ c₃ s₃))
      (h24 : Disjoint (openUnitSquare P₂ c₂ s₂) (openUnitSquare P₄ c₄ s₄))
      (h25 : Disjoint (openUnitSquare P₂ c₂ s₂) (openUnitSquare P₅ c₅ s₅))
      (h34 : Disjoint (openUnitSquare P₃ c₃ s₃) (openUnitSquare P₄ c₄ s₄))
      (h35 : Disjoint (openUnitSquare P₃ c₃ s₃) (openUnitSquare P₅ c₅ s₅))
      (h45 : Disjoint (openUnitSquare P₄ c₄ s₄) (openUnitSquare P₅ c₅ s₅))
      (h01_order : P₀.2 ≤ P₁.2) (h12_order : P₁.2 ≤ P₂.2)
      (h23_order : P₂.2 ≤ P₃.2) :
      False := by
    by_cases h34_order : P₃.2 ≤ P₄.2
    · exact insert_sixth hP₀ hP₁ hP₂ hP₃ hP₄ hP₅
        hcircle₀ hcircle₁ hcircle₂ hcircle₃ hcircle₄ hcircle₅
        h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
        h01_order h12_order h23_order h34_order
    · have h43_order : P₄.2 ≤ P₃.2 := le_of_not_ge h34_order
      by_cases h24_order : P₂.2 ≤ P₄.2
      · exact insert_sixth hP₀ hP₁ hP₂ hP₄ hP₃ hP₅
          hcircle₀ hcircle₁ hcircle₂ hcircle₄ hcircle₃ hcircle₅
          h01 h02 h04 h03 h05 h12 h14 h13 h15 h24 h23 h25 h34.symm h45 h35
          h01_order h12_order h24_order h43_order
      · have h42_order : P₄.2 ≤ P₂.2 := le_of_not_ge h24_order
        by_cases h14_order : P₁.2 ≤ P₄.2
        · exact insert_sixth hP₀ hP₁ hP₄ hP₂ hP₃ hP₅
            hcircle₀ hcircle₁ hcircle₄ hcircle₂ hcircle₃ hcircle₅
            h01 h04 h02 h03 h05 h14 h12 h13 h15 h24.symm h34.symm h45 h23 h25 h35
            h01_order h14_order h42_order h23_order
        · have h41_order : P₄.2 ≤ P₁.2 := le_of_not_ge h14_order
          by_cases h04_order : P₀.2 ≤ P₄.2
          · exact insert_sixth hP₀ hP₄ hP₁ hP₂ hP₃ hP₅
              hcircle₀ hcircle₄ hcircle₁ hcircle₂ hcircle₃ hcircle₅
              h04 h01 h02 h03 h05 h14.symm h24.symm h34.symm h45 h12 h13 h15 h23 h25 h35
              h04_order h41_order h12_order h23_order
          · have h40_order : P₄.2 ≤ P₀.2 := le_of_not_ge h04_order
            exact insert_sixth hP₄ hP₀ hP₁ hP₂ hP₃ hP₅
              hcircle₄ hcircle₀ hcircle₁ hcircle₂ hcircle₃ hcircle₅
              h04.symm h14.symm h24.symm h34.symm h45 h01 h02 h03 h05 h12 h13 h15 h23 h25 h35
              h40_order h01_order h12_order h23_order
  have insert_fourth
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
      (h01 : Disjoint (openUnitSquare P₀ c₀ s₀) (openUnitSquare P₁ c₁ s₁))
      (h02 : Disjoint (openUnitSquare P₀ c₀ s₀) (openUnitSquare P₂ c₂ s₂))
      (h03 : Disjoint (openUnitSquare P₀ c₀ s₀) (openUnitSquare P₃ c₃ s₃))
      (h04 : Disjoint (openUnitSquare P₀ c₀ s₀) (openUnitSquare P₄ c₄ s₄))
      (h05 : Disjoint (openUnitSquare P₀ c₀ s₀) (openUnitSquare P₅ c₅ s₅))
      (h12 : Disjoint (openUnitSquare P₁ c₁ s₁) (openUnitSquare P₂ c₂ s₂))
      (h13 : Disjoint (openUnitSquare P₁ c₁ s₁) (openUnitSquare P₃ c₃ s₃))
      (h14 : Disjoint (openUnitSquare P₁ c₁ s₁) (openUnitSquare P₄ c₄ s₄))
      (h15 : Disjoint (openUnitSquare P₁ c₁ s₁) (openUnitSquare P₅ c₅ s₅))
      (h23 : Disjoint (openUnitSquare P₂ c₂ s₂) (openUnitSquare P₃ c₃ s₃))
      (h24 : Disjoint (openUnitSquare P₂ c₂ s₂) (openUnitSquare P₄ c₄ s₄))
      (h25 : Disjoint (openUnitSquare P₂ c₂ s₂) (openUnitSquare P₅ c₅ s₅))
      (h34 : Disjoint (openUnitSquare P₃ c₃ s₃) (openUnitSquare P₄ c₄ s₄))
      (h35 : Disjoint (openUnitSquare P₃ c₃ s₃) (openUnitSquare P₅ c₅ s₅))
      (h45 : Disjoint (openUnitSquare P₄ c₄ s₄) (openUnitSquare P₅ c₅ s₅))
      (h01_order : P₀.2 ≤ P₁.2) (h12_order : P₁.2 ≤ P₂.2) :
      False := by
    by_cases h23_order : P₂.2 ≤ P₃.2
    · exact insert_fifth hP₀ hP₁ hP₂ hP₃ hP₄ hP₅
        hcircle₀ hcircle₁ hcircle₂ hcircle₃ hcircle₄ hcircle₅
        h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
        h01_order h12_order h23_order
    · have h32_order : P₃.2 ≤ P₂.2 := le_of_not_ge h23_order
      by_cases h13_order : P₁.2 ≤ P₃.2
      · exact insert_fifth hP₀ hP₁ hP₃ hP₂ hP₄ hP₅
          hcircle₀ hcircle₁ hcircle₃ hcircle₂ hcircle₄ hcircle₅
          h01 h03 h02 h04 h05 h13 h12 h14 h15 h23.symm h34 h35 h24 h25 h45
          h01_order h13_order h32_order
      · have h31_order : P₃.2 ≤ P₁.2 := le_of_not_ge h13_order
        by_cases h03_order : P₀.2 ≤ P₃.2
        · exact insert_fifth hP₀ hP₃ hP₁ hP₂ hP₄ hP₅
            hcircle₀ hcircle₃ hcircle₁ hcircle₂ hcircle₄ hcircle₅
            h03 h01 h02 h04 h05 h13.symm h23.symm h34 h35 h12 h14 h15 h24 h25 h45
            h03_order h31_order h12_order
        · have h30_order : P₃.2 ≤ P₀.2 := le_of_not_ge h03_order
          exact insert_fifth hP₃ hP₀ hP₁ hP₂ hP₄ hP₅
            hcircle₃ hcircle₀ hcircle₁ hcircle₂ hcircle₄ hcircle₅
            h03.symm h13.symm h23.symm h34 h35 h01 h02 h04 h05 h12 h14 h15 h24 h25 h45
            h30_order h01_order h12_order
  by_cases hAB_order : A.2 ≤ B.2
  · by_cases hBC_order : B.2 ≤ C.2
    · exact insert_fourth hA hB hC hD hE hF
        hcircleA hcircleB hcircleC hcircleD hcircleE hcircleF
        hAB hAC hAD hAE hAF hBC hBD hBE hBF hCD hCE hCF hDE hDF hEF
        hAB_order hBC_order
    · have hCB_order : C.2 ≤ B.2 := le_of_not_ge hBC_order
      by_cases hAC_order : A.2 ≤ C.2
      · exact insert_fourth hA hC hB hD hE hF
          hcircleA hcircleC hcircleB hcircleD hcircleE hcircleF
          hAC hAB hAD hAE hAF hBC.symm hCD hCE hCF hBD hBE hBF hDE hDF hEF
          hAC_order hCB_order
      · have hCA_order : C.2 ≤ A.2 := le_of_not_ge hAC_order
        exact insert_fourth hC hA hB hD hE hF
          hcircleC hcircleA hcircleB hcircleD hcircleE hcircleF
          hAC.symm hBC.symm hCD hCE hCF hAB hAD hAE hAF hBD hBE hBF hDE hDF hEF
          hCA_order hAB_order
  · have hBA_order : B.2 ≤ A.2 := le_of_not_ge hAB_order
    by_cases hAC_order : A.2 ≤ C.2
    · exact insert_fourth hB hA hC hD hE hF
        hcircleB hcircleA hcircleC hcircleD hcircleE hcircleF
        hAB.symm hBC hBD hBE hBF hAC hAD hAE hAF hCD hCE hCF hDE hDF hEF
        hBA_order hAC_order
    · have hCA_order : C.2 ≤ A.2 := le_of_not_ge hAC_order
      by_cases hBC_order : B.2 ≤ C.2
      · exact insert_fourth hB hC hA hD hE hF
          hcircleB hcircleC hcircleA hcircleD hcircleE hcircleF
          hBC hAB.symm hBD hBE hBF hAC.symm hCD hCE hCF hAD hAE hAF hDE hDF hEF
          hBC_order hCA_order
      · have hCB_order : C.2 ≤ B.2 := le_of_not_ge hBC_order
        exact insert_fourth hC hB hA hD hE hF
          hcircleC hcircleB hcircleA hcircleD hcircleE hcircleF
          hBC.symm hAC.symm hCD hCE hCF hAB.symm hBD hBE hBF hAD hAE hAF hDE hDF hEF
          hCB_order hBA_order

/--
Finite-cardinality upper-bound reduction for the fixed six-center case of
Corollary `cor:exact-wide-sheared-strip-bands`.

Under the exact six-center wide-strip threshold and the normalized compact
center-area input, a finite pairwise-disjoint family of rotated unit-square
interiors with centers in the `w × h` rectangle has at most five members.
-/
theorem card_le_five_of_openUnitSquare_centers_in_wide_strip_of_centerArea
    (haxis : ElementaryObstructions.AxisAlignedCentralCompactBranch)
    {ι : Type*} [Fintype ι] {w h : ℝ}
    (hw : 1 / Real.sqrt 2 ≤ w) (hw1 : w < 1)
    (hh : h < (2 : ℝ) / w + Real.sqrt (1 - w ^ 2))
    (center : ι → Point) (cos sin : ι → ℝ)
    (hcenter : ∀ i, center i ∈ RectangleScore.rectangle w h)
    (hcircle : ∀ i, (cos i) ^ 2 + (sin i) ^ 2 = 1)
    (hdisj :
      Pairwise
        (fun i j =>
          Disjoint (openUnitSquare (center i) (cos i) (sin i))
            (openUnitSquare (center j) (cos j) (sin j)))) :
    Fintype.card ι ≤ 5 := by
  classical
  refine card_le_of_no_succ_embedding (n := 5) ?_
  intro e
  let i0 : ι := e 0
  let i1 : ι := e 1
  let i2 : ι := e 2
  let i3 : ι := e 3
  let i4 : ι := e 4
  let i5 : ι := e 5
  have h01 : i0 ≠ i1 := by exact e.injective.ne (by decide : (0 : Fin 6) ≠ 1)
  have h02 : i0 ≠ i2 := by exact e.injective.ne (by decide : (0 : Fin 6) ≠ 2)
  have h03 : i0 ≠ i3 := by exact e.injective.ne (by decide : (0 : Fin 6) ≠ 3)
  have h04 : i0 ≠ i4 := by exact e.injective.ne (by decide : (0 : Fin 6) ≠ 4)
  have h05 : i0 ≠ i5 := by exact e.injective.ne (by decide : (0 : Fin 6) ≠ 5)
  have h12 : i1 ≠ i2 := by exact e.injective.ne (by decide : (1 : Fin 6) ≠ 2)
  have h13 : i1 ≠ i3 := by exact e.injective.ne (by decide : (1 : Fin 6) ≠ 3)
  have h14 : i1 ≠ i4 := by exact e.injective.ne (by decide : (1 : Fin 6) ≠ 4)
  have h15 : i1 ≠ i5 := by exact e.injective.ne (by decide : (1 : Fin 6) ≠ 5)
  have h23 : i2 ≠ i3 := by exact e.injective.ne (by decide : (2 : Fin 6) ≠ 3)
  have h24 : i2 ≠ i4 := by exact e.injective.ne (by decide : (2 : Fin 6) ≠ 4)
  have h25 : i2 ≠ i5 := by exact e.injective.ne (by decide : (2 : Fin 6) ≠ 5)
  have h34 : i3 ≠ i4 := by exact e.injective.ne (by decide : (3 : Fin 6) ≠ 4)
  have h35 : i3 ≠ i5 := by exact e.injective.ne (by decide : (3 : Fin 6) ≠ 5)
  have h45 : i4 ≠ i5 := by exact e.injective.ne (by decide : (4 : Fin 6) ≠ 5)
  exact no_six_openUnitSquare_centers_in_wide_strip_of_centerArea
    haxis hw hw1 hh
    (hcenter i0) (hcenter i1) (hcenter i2) (hcenter i3) (hcenter i4) (hcenter i5)
    (hcircle i0) (hcircle i1) (hcircle i2) (hcircle i3) (hcircle i4) (hcircle i5)
    (hdisj h01) (hdisj h02) (hdisj h03) (hdisj h04) (hdisj h05)
    (hdisj h12) (hdisj h13) (hdisj h14) (hdisj h15)
    (hdisj h23) (hdisj h24) (hdisj h25)
    (hdisj h34) (hdisj h35) (hdisj h45)

end WideStrip

end SquareFacts
