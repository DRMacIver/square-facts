import SquareFacts.RotatedSquare

namespace SquareFacts

namespace LatticeConstructions

open scoped BigOperators

open RotatedSquare

abbrev Point := RectangleScore.Point

/--
Centers for the diagonal-chain construction from the start of the construction
chapter.  The centers are `k` steps along the rectangle diagonal direction.
-/
noncomputable def diagonalChainCenter (n : ℕ) (a b d : ℝ) :
    Fin (n + 1) → Point :=
  fun k => ((k.val : ℝ) * a / d, (k.val : ℝ) * b / d)

/-- The spacing used in Proposition `prop:alternating-45-chain`. -/
noncomputable def alternating45Tau (w : ℝ) : ℝ :=
  max (Real.sqrt 2 / 2) (Real.sqrt 2 - w)

/--
Centers for Proposition `prop:alternating-45-chain`: even-indexed centers lie
on the left side of the strip and odd-indexed centers lie on the right side.
-/
noncomputable def alternating45ChainCenter (n : ℕ) (w tau : ℝ) :
    Fin n → Point :=
  fun k => (if k.val % 2 = 0 then 0 else w, (k.val : ℝ) * tau)

/-- The Euclidean norm of the integer direction in Proposition
`prop:alternating-axis-zigzag`. -/
noncomputable def alternatingAxisZigzagNorm (p q : ℕ) : ℝ :=
  Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)

/-- The first square-axis coordinate for Proposition
`prop:alternating-axis-zigzag`. -/
noncomputable def alternatingAxisZigzagCos (p q : ℕ) : ℝ :=
  (p : ℝ) / alternatingAxisZigzagNorm p q

/-- The second square-axis coordinate for Proposition
`prop:alternating-axis-zigzag`. -/
noncomputable def alternatingAxisZigzagSin (p q : ℕ) : ℝ :=
  (q : ℝ) / alternatingAxisZigzagNorm p q

/-- The upward component of a rightward zigzag step. -/
noncomputable def alternatingAxisZigzagA (p q : ℕ) (w : ℝ) : ℝ :=
  (alternatingAxisZigzagNorm p q - (p : ℝ) * w) / (q : ℝ)

/-- The upward component of a leftward zigzag step. -/
noncomputable def alternatingAxisZigzagB (p q : ℕ) (w : ℝ) : ℝ :=
  (alternatingAxisZigzagNorm p q - (q : ℝ) * w) / (p : ℝ)

/-- The horizontal span of the alternating-axis zigzag centers. -/
noncomputable def alternatingAxisZigzagWidth (g : ℕ) (w : ℝ) : ℝ :=
  if g = 0 then 0 else w

/-- The vertical span of the alternating-axis zigzag centers, assuming
nonnegative step heights. -/
noncomputable def alternatingAxisZigzagHeight (g : ℕ) (A B : ℝ) : ℝ :=
  (((g + 1) / 2 : ℕ) : ℝ) * A + ((g / 2 : ℕ) : ℝ) * B

/--
Closed form for the centers in Proposition `prop:alternating-axis-zigzag`.
After `k` steps, the point is on the left side for even `k` and on the right
side for odd `k`.
-/
noncomputable def alternatingAxisZigzagCenter (w A B : ℝ) (k : ℕ) : Point :=
  (if k % 2 = 0 then 0 else w,
    (((k + 1) / 2 : ℕ) : ℝ) * A + ((k / 2 : ℕ) : ℝ) * B)

/-- The pairwise projected separation hypothesis in
Proposition `prop:alternating-axis-zigzag`. -/
def alternatingAxisZigzagPairwiseSeparated (p q : ℕ) (w : ℝ) (g : ℕ) : Prop :=
  ∀ i j : Fin (g + 1), i ≠ j →
    let A : ℝ := alternatingAxisZigzagA p q w
    let B : ℝ := alternatingAxisZigzagB p q w
    let c : ℝ := alternatingAxisZigzagCos p q
    let s : ℝ := alternatingAxisZigzagSin p q
    1 ≤ |((alternatingAxisZigzagCenter w A B j.val).1 -
            (alternatingAxisZigzagCenter w A B i.val).1) * c
          + ((alternatingAxisZigzagCenter w A B j.val).2 -
            (alternatingAxisZigzagCenter w A B i.val).2) * s| ∨
      1 ≤ |-((alternatingAxisZigzagCenter w A B j.val).1 -
            (alternatingAxisZigzagCenter w A B i.val).1) * s
          + ((alternatingAxisZigzagCenter w A B j.val).2 -
            (alternatingAxisZigzagCenter w A B i.val).2) * c|

/--
Centers for Proposition `prop:layered-square-axis-rows`, in the coordinate
form with square axes `u = (c, s)` and `v = (-s, c)`.
-/
noncomputable def layeredSquareAxisRowCenter {r : ℕ} (q : Fin r → ℕ)
    (alpha : Fin r → ℝ) (c s : ℝ) :
    (Σ j : Fin r, Fin (q j)) → Point
  | ⟨j, k⟩ =>
      let t : ℝ := alpha j + (k.val : ℝ)
      let row : ℝ := j.val
      (t * c - row * s, t * s + row * c)

/--
The translated centers for Proposition `prop:layered-square-axis-rows`.  The
parameters `x0` and `y0` are the lower-left corner of the finite bounding box.
-/
noncomputable def layeredSquareAxisRowShiftedCenter {r : ℕ} (q : Fin r → ℕ)
    (alpha : Fin r → ℝ) (c s x0 y0 : ℝ) :
    (Σ j : Fin r, Fin (q j)) → Point :=
  fun i =>
    let p := layeredSquareAxisRowCenter q alpha c s i
    (p.1 - x0, p.2 - y0)

/-- Row lengths for Corollary `cor:seven-square-layered-rows`. -/
def sevenSquareLayeredRowsLengths : Fin 3 → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 2

/-- Row lengths for the first `8`-square entry in Corollary
`cor:rational-offset-layered-rows`. -/
def rationalOffsetLayeredRowsEightLengths : Fin 3 → ℕ
  | 0 => 3
  | 1 => 3
  | 2 => 2

/-- Row lengths for the first `10`-square entry in Corollary
`cor:rational-offset-layered-rows`. -/
def rationalOffsetLayeredRowsTenLengths : Fin 4 → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 3
  | 3 => 2

/-- Row lengths for the `12`-square entries in Corollary
`cor:rational-offset-layered-rows`. -/
def rationalOffsetLayeredRowsTwelveLengths : Fin 4 → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 4
  | 3 => 2

/-- Row lengths for the final `17`-square entry in Corollary
`cor:rational-offset-layered-rows`. -/
def rationalOffsetLayeredRowsSeventeenLengths : Fin 5 → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 5
  | 3 => 4
  | 4 => 2

/-- Row offsets for Corollary `cor:seven-square-layered-rows`. -/
noncomputable def sevenSquareLayeredRowsOffsets : Fin 3 → ℝ
  | 0 => -(1 / 2)
  | 1 => -1
  | 2 => -(1 / 2)

/-- Center each finite row in its square-axis coordinate. -/
noncomputable def centeredLayeredRowsOffsets {r : ℕ} (q : Fin r → ℕ) :
    Fin r → ℝ :=
  fun j => -(((q j : ℝ) - 1) / 2)

/--
Parameterized row lengths for Corollary `cor:rational-offset-layered-rows`,
written with `middleRows` interior rows.  This is the TeX profile
`(e₀, m, ..., m, e₁)`.
-/
def rationalOffsetLayeredRowsLengths (middleRows m e₀ e₁ : ℕ) :
    Fin (middleRows + 2) → ℕ :=
  Fin.snoc (Fin.cons e₀ (fun _ : Fin middleRows => m)) e₁

/-- Nat-indexed version of the capped rational-offset row profile. -/
def rationalOffsetLayeredRowsLengthAt (middleRows m e₀ e₁ row : ℕ) : ℕ :=
  if row = 0 then e₀ else if row = middleRows + 1 then e₁ else m

/-- Rational-offset square-axis cosine for the integer direction `(p,q)`. -/
noncomputable def rationalOffsetLayeredRowsCos (p q : ℕ) : ℝ :=
  (p : ℝ) / Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)

/-- Rational-offset square-axis sine for the integer direction `(p,q)`. -/
noncomputable def rationalOffsetLayeredRowsSin (p q : ℕ) : ℝ :=
  (q : ℝ) / Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)

/--
Parameterized offsets from Corollary `cor:rational-offset-layered-rows`, with
an optional integer shear in the numerator.  The case `shear = 0` is the
displayed family before the sheared variant.
-/
noncomputable def rationalOffsetLayeredRowsOffsets
    (middleRows m e₀ p q : ℕ) (shear : ℤ) :
    Fin (middleRows + 2) → ℝ :=
  fun j =>
    if j = 0 then 0
    else (j.val : ℝ) * (((q : ℤ) + shear : ℤ) : ℝ) / (p : ℝ) -
      ((m : ℝ) - (e₀ : ℝ))

/-- Row lengths for the `6`-square entry of Corollary
`cor:small-45-layered-squares`. -/
def small45LayeredRowsSixLengths : Fin 3 → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 2

/-- Row lengths for the `10`-square entry of Corollary
`cor:small-45-layered-squares`. -/
def small45LayeredRowsTenLengths : Fin 4 → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 4
  | 3 => 2

/-- Row lengths for the `21`-square entry of Corollary
`cor:small-45-layered-squares`. -/
def small45LayeredRowsTwentyOneLengths : Fin 6 → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 5
  | 3 => 6
  | 4 => 4
  | 5 => 2

/-- Row lengths for the `28`-square entry of Corollary
`cor:small-45-layered-squares`. -/
def small45LayeredRowsTwentyEightLengths : Fin 7 → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 5
  | 3 => 7
  | 4 => 6
  | 5 => 4
  | 6 => 2

/-- Row offsets for the first displayed example in Corollary
`cor:rational-offset-layered-rows`, with direction `(3, 1) / sqrt 10`. -/
noncomputable def rationalOffsetLayeredRowsThreeOneOffsets : Fin 3 → ℝ
  | 0 => 0
  | 1 => -(2 / 3)
  | 2 => -(1 / 3)

/-- Row offsets for the second displayed example in Corollary
`cor:rational-offset-layered-rows`, with direction `(5, 2) / sqrt 29`. -/
noncomputable def rationalOffsetLayeredRowsFiveTwoOffsets : Fin 3 → ℝ
  | 0 => 0
  | 1 => -(3 / 5)
  | 2 => -(1 / 5)

/-- Row offsets for the third displayed example in Corollary
`cor:rational-offset-layered-rows`, with direction `(3, 2) / sqrt 13`. -/
noncomputable def rationalOffsetLayeredRowsThreeTwoOffsets : Fin 3 → ℝ
  | 0 => 0
  | 1 => -(1 / 3)
  | 2 => 1 / 3

/-- Row offsets for the fourth displayed example in Corollary
`cor:rational-offset-layered-rows`, with direction `(5, 3) / sqrt 34`. -/
noncomputable def rationalOffsetLayeredRowsFiveThreeOffsets : Fin 3 → ℝ
  | 0 => 0
  | 1 => -(2 / 5)
  | 2 => 1 / 5

/-- Row offsets for the fifth displayed example in Corollary
`cor:rational-offset-layered-rows`, with direction `(5, 1) / sqrt 26`. -/
noncomputable def rationalOffsetLayeredRowsFiveOneOffsets : Fin 3 → ℝ
  | 0 => 0
  | 1 => 1 / 5
  | 2 => 2 / 5

/-- Row offsets for the sixth displayed example in Corollary
`cor:rational-offset-layered-rows`, with direction `(4, 1) / sqrt 17`. -/
noncomputable def rationalOffsetLayeredRowsFourOneOffsets : Fin 3 → ℝ
  | 0 => 0
  | 1 => 1 / 4
  | 2 => 1 / 2

/-- Row offsets for the seventh displayed example in Corollary
`cor:rational-offset-layered-rows`, with direction `(3, 1) / sqrt 10`. -/
noncomputable def rationalOffsetLayeredRowsThreeOneTenOffsets : Fin 4 → ℝ
  | 0 => 0
  | 1 => -(2 / 3)
  | 2 => -(1 / 3)
  | 3 => 0

/-- Row offsets for the eighth displayed example in Corollary
`cor:rational-offset-layered-rows`, with direction `(5, 2) / sqrt 29`. -/
noncomputable def rationalOffsetLayeredRowsFiveTwoTenOffsets : Fin 4 → ℝ
  | 0 => 0
  | 1 => -(3 / 5)
  | 2 => -(1 / 5)
  | 3 => 1 / 5

/-- Row offsets for the ninth displayed example in Corollary
`cor:rational-offset-layered-rows`, with direction `(2, 1) / sqrt 5`. -/
noncomputable def rationalOffsetLayeredRowsTwoOneTenOffsets : Fin 4 → ℝ
  | 0 => 0
  | 1 => -(1 / 2)
  | 2 => 0
  | 3 => 1 / 2

/-- Row offsets for the tenth displayed example in Corollary
`cor:rational-offset-layered-rows`, with direction `(5, 3) / sqrt 34`. -/
noncomputable def rationalOffsetLayeredRowsFiveThreeTenOffsets : Fin 4 → ℝ
  | 0 => 0
  | 1 => -(2 / 5)
  | 2 => 1 / 5
  | 3 => 4 / 5

/-- Row offsets for the eleventh displayed example in Corollary
`cor:rational-offset-layered-rows`, with direction `(3, 2) / sqrt 13`. -/
noncomputable def rationalOffsetLayeredRowsThreeTwoTenOffsets : Fin 4 → ℝ
  | 0 => 0
  | 1 => -(1 / 3)
  | 2 => 1 / 3
  | 3 => 1

/-- Row offsets for the twelfth displayed example in Corollary
`cor:rational-offset-layered-rows`, with direction `(5, 4) / sqrt 41`. -/
noncomputable def rationalOffsetLayeredRowsFiveFourTenOffsets : Fin 4 → ℝ
  | 0 => 0
  | 1 => -(1 / 5)
  | 2 => 3 / 5
  | 3 => 7 / 5

/-- Row offsets for the thirteenth displayed example in Corollary
`cor:rational-offset-layered-rows`, with direction `(4, 3) / 5`. -/
noncomputable def rationalOffsetLayeredRowsFourThreeTenOffsets : Fin 4 → ℝ
  | 0 => 0
  | 1 => -(1 / 4)
  | 2 => 1 / 2
  | 3 => 5 / 4

/-- Row offsets for the fourteenth displayed example in Corollary
`cor:rational-offset-layered-rows`, with direction `(2, 1) / sqrt 5`. -/
noncomputable def rationalOffsetLayeredRowsTwoOneTwelveOffsets : Fin 4 → ℝ
  | 0 => 0
  | 1 => -(3 / 2)
  | 2 => -1
  | 3 => -(1 / 2)

/-- Row offsets for the fifteenth displayed example in Corollary
`cor:rational-offset-layered-rows`, with direction `(5, 2) / sqrt 29`. -/
noncomputable def rationalOffsetLayeredRowsFiveTwoTwelveOffsets : Fin 4 → ℝ
  | 0 => 0
  | 1 => -(8 / 5)
  | 2 => -(6 / 5)
  | 3 => -(4 / 5)

/-- Row offsets for the final displayed example in Corollary
`cor:rational-offset-layered-rows`, with direction `(1, 1) / sqrt 2`. -/
noncomputable def rationalOffsetLayeredRowsOneOneSeventeenOffsets : Fin 5 → ℝ
  | 0 => 0
  | 1 => -(17 / 16)
  | 2 => -(17 / 16)
  | 3 => -(15 / 16)
  | 4 => 1 / 16

private lemma one_le_abs_natCast_sub_natCast_of_ne
    {m n : ℕ} (hmn : m ≠ n) :
    (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have hsucc : m + 1 ≤ n := Nat.succ_le_iff.mpr hlt
    have hsuccR : (m : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast hsucc
    have hnonpos : (m : ℝ) - (n : ℝ) ≤ 0 := by linarith
    rw [abs_of_nonpos hnonpos]
    linarith
  · have hsucc : n + 1 ≤ m := Nat.succ_le_iff.mpr hgt
    have hsuccR : (n : ℝ) + 1 ≤ (m : ℝ) := by
      exact_mod_cast hsucc
    have hnonneg : 0 ≤ (m : ℝ) - (n : ℝ) := by linarith
    rw [abs_of_nonneg hnonneg]
    linarith

/--
Centers for the two-column odd-chain construction in
Proposition `prop:two-column-odd-chain`.

The left column has `r + 1` centers `(0, k / w)`, indexed by `Sum.inl`.
The right column has `r` centers `(w, s + k / w)`, indexed by `Sum.inr`.
-/
noncomputable def twoColumnOddChainCenter (r : ℕ) (w s : ℝ) :
    Fin (r + 1) ⊕ Fin r → Point
  | Sum.inl k => (0, (k.val : ℝ) / w)
  | Sum.inr k => (w, s + (k.val : ℝ) / w)

theorem twoColumnOddChain_card (r : ℕ) :
    Fintype.card (Fin (r + 1) ⊕ Fin r) = 2 * r + 1 := by
  simp
  omega

theorem twoColumnOddChainCenter_mem_rectangle
    {w h s : ℝ} {r : ℕ}
    (hw0 : 0 < w) (hh : (r : ℝ) / w ≤ h)
    (hs_nonneg : 0 ≤ s) (hs_le_inv : s ≤ 1 / w) :
    ∀ i : Fin (r + 1) ⊕ Fin r,
      twoColumnOddChainCenter r w s i ∈ RectangleScore.rectangle w h := by
  intro i
  have hw_nonneg : 0 ≤ w := le_of_lt hw0
  have hne : w ≠ 0 := ne_of_gt hw0
  have hh_nonneg : 0 ≤ h := by
    have hdiv_nonneg : 0 ≤ (r : ℝ) / w := div_nonneg (by positivity) hw_nonneg
    linarith
  cases i with
  | inl k =>
      have hk_le_r_nat : k.val ≤ r := Nat.lt_succ_iff.mp k.isLt
      have hk_le_r : (k.val : ℝ) ≤ (r : ℝ) := by
        exact_mod_cast hk_le_r_nat
      have hk_div_le : (k.val : ℝ) / w ≤ (r : ℝ) / w := by
        exact div_le_div_of_nonneg_right hk_le_r (le_of_lt hw0)
      have hk_div_nonneg : 0 ≤ (k.val : ℝ) / w :=
        div_nonneg (by positivity) hw_nonneg
      change (0 : ℝ) ∈ Set.Icc (0 : ℝ) w ∧
        ((k.val : ℝ) / w) ∈ Set.Icc (0 : ℝ) h
      exact ⟨⟨by norm_num, hw_nonneg⟩, ⟨hk_div_nonneg, le_trans hk_div_le hh⟩⟩
  | inr k =>
      have hk_succ_nat : k.val + 1 ≤ r := Nat.succ_le_iff.mpr k.isLt
      have hk_succ : (k.val : ℝ) + 1 ≤ (r : ℝ) := by
        exact_mod_cast hk_succ_nat
      have hk_step_le : ((k.val : ℝ) + 1) / w ≤ (r : ℝ) / w := by
        exact div_le_div_of_nonneg_right hk_succ (le_of_lt hw0)
      have hheight_step : s + (k.val : ℝ) / w ≤ ((k.val : ℝ) + 1) / w := by
        calc
          s + (k.val : ℝ) / w ≤ 1 / w + (k.val : ℝ) / w := by linarith
          _ = ((k.val : ℝ) + 1) / w := by ring
      have hheight_nonneg : 0 ≤ s + (k.val : ℝ) / w := by
        exact add_nonneg hs_nonneg (div_nonneg (by positivity) hw_nonneg)
      change w ∈ Set.Icc (0 : ℝ) w ∧
        (s + (k.val : ℝ) / w) ∈ Set.Icc (0 : ℝ) h
      exact ⟨⟨hw_nonneg, le_rfl⟩,
        ⟨hheight_nonneg, le_trans hheight_step (le_trans hk_step_le hh)⟩⟩

lemma disjoint_openUnitSquare_same_orientation_of_firstCoord_sep
    {p q : Point} {c s : ℝ}
    (hsep : 1 ≤ |(q.1 - p.1) * c + (q.2 - p.2) * s|) :
    Disjoint (openUnitSquare p c s) (openUnitSquare q c s) := by
  rw [Set.disjoint_left]
  intro z hz_p hz_q
  rcases (by simpa [openUnitSquare] using hz_p) with ⟨hx_p, _hy_p⟩
  rcases (by simpa [openUnitSquare] using hz_q) with ⟨hx_q, _hy_q⟩
  set xp : ℝ := (z.1 - p.1) * c + (z.2 - p.2) * s with hxp_def
  set xq : ℝ := (z.1 - q.1) * c + (z.2 - q.2) * s with hxq_def
  have hx_p' : |xp| < (1 : ℝ) / 2 := by
    simpa [hxp_def] using hx_p
  have hx_q' : |xq| < (1 : ℝ) / 2 := by
    simpa [hxq_def] using hx_q
  have hcoord :
      (q.1 - p.1) * c + (q.2 - p.2) * s = xp - xq := by
    rw [hxp_def, hxq_def]
    ring
  have htri : |xp - xq| ≤ |xp| + |xq| := by
    simpa [sub_eq_add_neg, abs_neg] using abs_add_le xp (-xq)
  have hlt : |(q.1 - p.1) * c + (q.2 - p.2) * s| < 1 := by
    calc
      |(q.1 - p.1) * c + (q.2 - p.2) * s|
          = |xp - xq| := by rw [hcoord]
      _ ≤ |xp| + |xq| := htri
      _ < (1 : ℝ) / 2 + (1 : ℝ) / 2 := add_lt_add hx_p' hx_q'
      _ = 1 := by norm_num
  exact not_lt_of_ge hsep hlt

lemma disjoint_openUnitSquare_same_orientation_of_secondCoord_sep
    {p q : Point} {c s : ℝ}
    (hsep : 1 ≤ |-(q.1 - p.1) * s + (q.2 - p.2) * c|) :
    Disjoint (openUnitSquare p c s) (openUnitSquare q c s) := by
  rw [Set.disjoint_left]
  intro z hz_p hz_q
  rcases (by simpa [openUnitSquare] using hz_p) with ⟨_hx_p, hy_p⟩
  rcases (by simpa [openUnitSquare] using hz_q) with ⟨_hx_q, hy_q⟩
  set yp : ℝ := -(z.1 - p.1) * s + (z.2 - p.2) * c with hyp_def
  set yq : ℝ := -(z.1 - q.1) * s + (z.2 - q.2) * c with hyq_def
  have hy_p' : |yp| < (1 : ℝ) / 2 := by
    rw [hyp_def]
    have harg :
        -(z.1 - p.1) * s + (z.2 - p.2) * c =
          (p.1 - z.1) * s + (z.2 - p.2) * c := by
      ring
    rw [harg]
    simpa [one_div] using hy_p
  have hy_q' : |yq| < (1 : ℝ) / 2 := by
    rw [hyq_def]
    have harg :
        -(z.1 - q.1) * s + (z.2 - q.2) * c =
          (q.1 - z.1) * s + (z.2 - q.2) * c := by
      ring
    rw [harg]
    simpa [one_div] using hy_q
  have hcoord :
      -(q.1 - p.1) * s + (q.2 - p.2) * c = yp - yq := by
    rw [hyp_def, hyq_def]
    ring
  have htri : |yp - yq| ≤ |yp| + |yq| := by
    simpa [sub_eq_add_neg, abs_neg] using abs_add_le yp (-yq)
  have hlt : |-(q.1 - p.1) * s + (q.2 - p.2) * c| < 1 := by
    calc
      |-(q.1 - p.1) * s + (q.2 - p.2) * c|
          = |yp - yq| := by rw [hcoord]
      _ ≤ |yp| + |yq| := htri
      _ < (1 : ℝ) / 2 + (1 : ℝ) / 2 := add_lt_add hy_p' hy_q'
      _ = 1 := by norm_num
  exact not_lt_of_ge hsep hlt

private lemma two_le_natCast_sub_of_lt_of_mod_two_eq
    {m n : ℕ} (hlt : m < n) (hmod : m % 2 = n % 2) :
    (2 : ℝ) ≤ (n : ℝ) - (m : ℝ) := by
  have hgap : m + 2 ≤ n := by omega
  have hgapR : (m : ℝ) + 2 ≤ (n : ℝ) := by
    exact_mod_cast hgap
  linarith

private lemma alternatingAxisZigzagNorm_pos
    {p q : ℕ} (hp : 0 < p) :
    0 < alternatingAxisZigzagNorm p q := by
  dsimp [alternatingAxisZigzagNorm]
  apply Real.sqrt_pos.mpr
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hp_sq : 0 < (p : ℝ) ^ 2 := sq_pos_of_ne_zero (ne_of_gt hpR)
  nlinarith [sq_nonneg (q : ℝ)]

theorem alternatingAxisZigzag_direction_unit
    {p q : ℕ} (hp : 0 < p) :
    alternatingAxisZigzagCos p q ^ 2 + alternatingAxisZigzagSin p q ^ 2 = 1 := by
  have hnorm_pos : 0 < alternatingAxisZigzagNorm p q :=
    alternatingAxisZigzagNorm_pos hp
  have hnorm_ne : alternatingAxisZigzagNorm p q ≠ 0 := ne_of_gt hnorm_pos
  have hrad_nonneg : 0 ≤ (p : ℝ) ^ 2 + (q : ℝ) ^ 2 := by positivity
  have hnorm_sq :
      alternatingAxisZigzagNorm p q ^ 2 = (p : ℝ) ^ 2 + (q : ℝ) ^ 2 := by
    dsimp [alternatingAxisZigzagNorm]
    rw [Real.sq_sqrt hrad_nonneg]
  dsimp [alternatingAxisZigzagCos, alternatingAxisZigzagSin]
  field_simp [hnorm_ne]
  nlinarith [hnorm_sq]

theorem rationalOffsetLayeredRows_direction_unit
    {p q : ℕ} (hp : 0 < p) :
    rationalOffsetLayeredRowsCos p q ^ 2 + rationalOffsetLayeredRowsSin p q ^ 2 = 1 := by
  simpa [rationalOffsetLayeredRowsCos, rationalOffsetLayeredRowsSin,
    alternatingAxisZigzagCos, alternatingAxisZigzagSin, alternatingAxisZigzagNorm]
    using alternatingAxisZigzag_direction_unit (p := p) (q := q) hp

theorem rationalOffsetLayeredRowsLengths_sum
    (middleRows m e₀ e₁ : ℕ) :
    (∑ j : Fin (middleRows + 2), rationalOffsetLayeredRowsLengths middleRows m e₀ e₁ j)
      = middleRows * m + e₀ + e₁ := by
  unfold rationalOffsetLayeredRowsLengths
  rw [Fin.sum_snoc, Fin.sum_univ_succ]
  simp
  omega

theorem rationalOffsetLayeredRowsLengths_eq_lengthAt
    (middleRows m e₀ e₁ : ℕ) (row : Fin (middleRows + 2)) :
    rationalOffsetLayeredRowsLengths middleRows m e₀ e₁ row =
      rationalOffsetLayeredRowsLengthAt middleRows m e₀ e₁ row.val := by
  unfold rationalOffsetLayeredRowsLengths rationalOffsetLayeredRowsLengthAt
  cases row using Fin.lastCases with
  | last =>
      simp
  | cast row =>
      cases row using Fin.cases with
      | zero =>
          simp
      | succ row =>
          rw [Fin.snoc_castSucc, Fin.cons_succ]
          simp
          omega

theorem rationalOffsetLayeredRowsLengths_le_m
    (middleRows m e₀ e₁ : ℕ) (he₀ : e₀ ≤ m) (he₁ : e₁ ≤ m)
    (row : Fin (middleRows + 2)) :
    rationalOffsetLayeredRowsLengths middleRows m e₀ e₁ row ≤ m := by
  unfold rationalOffsetLayeredRowsLengths
  cases row using Fin.lastCases with
  | last =>
      simpa using he₁
  | cast row =>
      cases row using Fin.cases with
      | zero =>
          simpa using he₀
      | succ row =>
          rw [Fin.snoc_castSucc, Fin.cons_succ]

theorem rationalOffsetLayeredRowsColumn_lt_m
    (middleRows m e₀ e₁ : ℕ) (he₀ : e₀ ≤ m) (he₁ : e₁ ≤ m)
    (i : Σ row : Fin (middleRows + 2),
      Fin (rationalOffsetLayeredRowsLengths middleRows m e₀ e₁ row)) :
    i.2.val < m :=
  lt_of_lt_of_le i.2.isLt
    (rationalOffsetLayeredRowsLengths_le_m middleRows m e₀ e₁ he₀ he₁ i.1)

/--
Scaled second-coordinate numerator for the unsheared rational-offset profile.
This is the non-dependent scalar expression behind
`rationalOffsetLayeredRowsShiftedCenter_secondCoord_scaled_noShear`.
-/
noncomputable def rationalOffsetLayeredRowsHeightNumerator
    (_middleRows m e₀ p q row k : ℕ) : ℝ :=
  if row = 0 then (p : ℝ) * (q : ℝ) * (k : ℝ)
  else
    (p : ℝ) * (q : ℝ) * ((k : ℝ) - ((m : ℝ) - (e₀ : ℝ))) +
      (row : ℝ) * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)

/-- Candidate scaled height endpoint for the unsheared rational-offset profile. -/
noncomputable def rationalOffsetLayeredRowsHeightEndpointNumerator
    (middleRows m e₀ e₁ p q : ℕ) : ℝ :=
  ((middleRows + 1 : ℕ) : ℝ) * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) +
    (p : ℝ) * (q : ℝ) * ((e₀ : ℝ) + (e₁ : ℝ) - (m : ℝ) - 1)

/--
Pure scalar height bounds for the unsheared rational-offset profile in the
endpoint-controlled regime.

The two endpoint hypotheses are the lower-end and upper-end inequalities that
make the first row nonnegative and make the last row control the top endpoint.
-/
theorem rationalOffsetLayeredRowsHeightNumerator_bounds_noShear
    (middleRows m e₀ e₁ p q row k : ℕ)
    (hrow : row < middleRows + 2)
    (hk : k < rationalOffsetLayeredRowsLengthAt middleRows m e₀ e₁ row)
    (hbottom :
      (p : ℝ) * (q : ℝ) * ((m : ℝ) - (e₀ : ℝ)) ≤
        (p : ℝ) ^ 2 + (q : ℝ) ^ 2)
    (htop :
      (p : ℝ) * (q : ℝ) * ((m : ℝ) - (e₁ : ℝ)) ≤
        (p : ℝ) ^ 2 + (q : ℝ) ^ 2) :
    0 ≤ rationalOffsetLayeredRowsHeightNumerator middleRows m e₀ p q row k ∧
      rationalOffsetLayeredRowsHeightNumerator middleRows m e₀ p q row k ≤
        rationalOffsetLayeredRowsHeightEndpointNumerator middleRows m e₀ e₁ p q := by
  have hp_nonneg : 0 ≤ (p : ℝ) := by positivity
  have hq_nonneg : 0 ≤ (q : ℝ) := by positivity
  have hpq_nonneg : 0 ≤ (p : ℝ) * (q : ℝ) := mul_nonneg hp_nonneg hq_nonneg
  have hD_nonneg : 0 ≤ (p : ℝ) ^ 2 + (q : ℝ) ^ 2 := by positivity
  by_cases hrow0 : row = 0
  · subst row
    have hk_lt_e₀ : k < e₀ := by
      simpa [rationalOffsetLayeredRowsLengthAt] using hk
    have hk_succ_le : k + 1 ≤ e₀ := Nat.succ_le_of_lt hk_lt_e₀
    have hk_real : (k : ℝ) + 1 ≤ (e₀ : ℝ) := by exact_mod_cast hk_succ_le
    have hk_le : (k : ℝ) ≤ (e₀ : ℝ) - 1 := by linarith
    have hk_scaled :
        (p : ℝ) * (q : ℝ) * (k : ℝ) ≤
          (p : ℝ) * (q : ℝ) * ((e₀ : ℝ) - 1) := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hk_le hpq_nonneg
    have hM1_ge_one : (1 : ℝ) ≤ ((middleRows + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le middleRows)
    have hM1D_ge :
        (p : ℝ) ^ 2 + (q : ℝ) ^ 2 ≤
          ((middleRows + 1 : ℕ) : ℝ) * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) := by
      simpa [one_mul] using mul_le_mul_of_nonneg_right hM1_ge_one hD_nonneg
    have htop_extra :
        0 ≤ ((middleRows + 1 : ℕ) : ℝ) * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) +
          (p : ℝ) * (q : ℝ) * ((e₁ : ℝ) - (m : ℝ)) := by
      nlinarith
    have hfirst_to_top :
        (p : ℝ) * (q : ℝ) * ((e₀ : ℝ) - 1) ≤
          rationalOffsetLayeredRowsHeightEndpointNumerator middleRows m e₀ e₁ p q := by
      dsimp [rationalOffsetLayeredRowsHeightEndpointNumerator]
      nlinarith
    constructor
    · dsimp [rationalOffsetLayeredRowsHeightNumerator]
      positivity
    · calc
        rationalOffsetLayeredRowsHeightNumerator middleRows m e₀ p q 0 k =
            (p : ℝ) * (q : ℝ) * (k : ℝ) := by
          simp [rationalOffsetLayeredRowsHeightNumerator]
        _ ≤ (p : ℝ) * (q : ℝ) * ((e₀ : ℝ) - 1) := hk_scaled
        _ ≤ rationalOffsetLayeredRowsHeightEndpointNumerator middleRows m e₀ e₁ p q :=
          hfirst_to_top
  · have hrow_ge_one_nat : 1 ≤ row := by omega
    have hrow_ge_one : (1 : ℝ) ≤ (row : ℝ) := by exact_mod_cast hrow_ge_one_nat
    have hrowD_ge :
        (p : ℝ) ^ 2 + (q : ℝ) ^ 2 ≤
          (row : ℝ) * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) := by
      simpa [one_mul] using mul_le_mul_of_nonneg_right hrow_ge_one hD_nonneg
    have hk_nonneg : 0 ≤ (p : ℝ) * (q : ℝ) * (k : ℝ) := by positivity
    have hnum_nonneg :
        0 ≤ rationalOffsetLayeredRowsHeightNumerator middleRows m e₀ p q row k := by
      dsimp [rationalOffsetLayeredRowsHeightNumerator]
      rw [if_neg hrow0]
      nlinarith
    by_cases hlast : row = middleRows + 1
    · subst row
      have hk_lt_e₁ : k < e₁ := by
        simpa [rationalOffsetLayeredRowsLengthAt, hrow0] using hk
      have hk_succ_le : k + 1 ≤ e₁ := Nat.succ_le_of_lt hk_lt_e₁
      have hk_real : (k : ℝ) + 1 ≤ (e₁ : ℝ) := by exact_mod_cast hk_succ_le
      have hk_shift_le :
          (k : ℝ) - ((m : ℝ) - (e₀ : ℝ)) ≤
            (e₀ : ℝ) + (e₁ : ℝ) - (m : ℝ) - 1 := by
        linarith
      have hshift_scaled :
          (p : ℝ) * (q : ℝ) * ((k : ℝ) - ((m : ℝ) - (e₀ : ℝ))) ≤
            (p : ℝ) * (q : ℝ) *
              ((e₀ : ℝ) + (e₁ : ℝ) - (m : ℝ) - 1) := by
        simpa [mul_assoc] using mul_le_mul_of_nonneg_left hk_shift_le hpq_nonneg
      constructor
      · exact hnum_nonneg
      · calc
          rationalOffsetLayeredRowsHeightNumerator middleRows m e₀ p q
              (middleRows + 1) k =
              (p : ℝ) * (q : ℝ) * ((k : ℝ) - ((m : ℝ) - (e₀ : ℝ))) +
                ((middleRows + 1 : ℕ) : ℝ) * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) := by
            simp [rationalOffsetLayeredRowsHeightNumerator]
          _ ≤ rationalOffsetLayeredRowsHeightEndpointNumerator middleRows m e₀ e₁ p q := by
            dsimp [rationalOffsetLayeredRowsHeightEndpointNumerator]
            nlinarith
    · have hrow_le_nat : row ≤ middleRows := by omega
      have hrow_le : (row : ℝ) ≤ (middleRows : ℝ) := by exact_mod_cast hrow_le_nat
      have hrowD_le :
          (row : ℝ) * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) ≤
            (middleRows : ℝ) * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hrow_le hD_nonneg
      have hk_lt_m : k < m := by
        simpa [rationalOffsetLayeredRowsLengthAt, hrow0, hlast] using hk
      have hk_succ_le : k + 1 ≤ m := Nat.succ_le_of_lt hk_lt_m
      have hk_real : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hk_succ_le
      have hk_shift_le :
          (k : ℝ) - ((m : ℝ) - (e₀ : ℝ)) ≤ (e₀ : ℝ) - 1 := by
        linarith
      have hshift_scaled :
          (p : ℝ) * (q : ℝ) * ((k : ℝ) - ((m : ℝ) - (e₀ : ℝ))) ≤
            (p : ℝ) * (q : ℝ) * ((e₀ : ℝ) - 1) := by
        simpa [mul_assoc] using mul_le_mul_of_nonneg_left hk_shift_le hpq_nonneg
      have hM1_cast :
          ((middleRows + 1 : ℕ) : ℝ) = (middleRows : ℝ) + 1 := by
        norm_num
      have htail_to_top :
          (middleRows : ℝ) * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) +
              (p : ℝ) * (q : ℝ) * ((e₀ : ℝ) - 1) ≤
            rationalOffsetLayeredRowsHeightEndpointNumerator middleRows m e₀ e₁ p q := by
        dsimp [rationalOffsetLayeredRowsHeightEndpointNumerator]
        rw [hM1_cast]
        nlinarith
      constructor
      · exact hnum_nonneg
      · calc
          rationalOffsetLayeredRowsHeightNumerator middleRows m e₀ p q row k =
              (p : ℝ) * (q : ℝ) * ((k : ℝ) - ((m : ℝ) - (e₀ : ℝ))) +
                (row : ℝ) * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) := by
            simp [rationalOffsetLayeredRowsHeightNumerator, hrow0]
          _ ≤ (p : ℝ) * (q : ℝ) * ((e₀ : ℝ) - 1) +
                (middleRows : ℝ) * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) := by
            exact add_le_add hshift_scaled hrowD_le
          _ = (middleRows : ℝ) * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) +
                (p : ℝ) * (q : ℝ) * ((e₀ : ℝ) - 1) := by
            exact add_comm _ _
          _ ≤ rationalOffsetLayeredRowsHeightEndpointNumerator middleRows m e₀ e₁ p q :=
            htail_to_top

/--
Endpoint-coordinate simplification for the rational-offset family, first
coordinate, in the unsheared case.

Multiplying by the common denominator `sqrt (p^2 + q^2)` exposes the intended
cancellation: outside the first row, the row-dependent `q`-offset cancels the
horizontal contribution from the `v` direction.
-/
theorem rationalOffsetLayeredRowsCenter_firstCoord_scaled_noShear
    (middleRows m e₀ e₁ p q : ℕ) (hp : 0 < p)
    (i : Σ row : Fin (middleRows + 2),
      Fin (rationalOffsetLayeredRowsLengths middleRows m e₀ e₁ row)) :
    Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) *
        (layeredSquareAxisRowCenter
          (rationalOffsetLayeredRowsLengths middleRows m e₀ e₁)
          (rationalOffsetLayeredRowsOffsets middleRows m e₀ p q 0)
          (rationalOffsetLayeredRowsCos p q) (rationalOffsetLayeredRowsSin p q)
          i).1 =
      if i.1 = 0 then (p : ℝ) * (i.2.val : ℝ)
      else (p : ℝ) * ((i.2.val : ℝ) - ((m : ℝ) - (e₀ : ℝ))) := by
  have hsqrt_pos :
      0 < Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) := by
    simpa [alternatingAxisZigzagNorm] using
      alternatingAxisZigzagNorm_pos (p := p) (q := q) hp
  have hsqrt_ne : Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) ≠ 0 :=
    ne_of_gt hsqrt_pos
  rcases i with ⟨row, k⟩
  by_cases hrow : row = 0
  · subst row
    simp [layeredSquareAxisRowCenter, rationalOffsetLayeredRowsOffsets,
      rationalOffsetLayeredRowsCos, rationalOffsetLayeredRowsSin]
    field_simp [hsqrt_ne]
  · simp [layeredSquareAxisRowCenter, rationalOffsetLayeredRowsOffsets,
      rationalOffsetLayeredRowsCos, rationalOffsetLayeredRowsSin, hrow]
    field_simp [hsqrt_ne, (by exact_mod_cast ne_of_gt hp : (p : ℝ) ≠ 0)]
    ring

/--
Translated first-coordinate form of
`rationalOffsetLayeredRowsCenter_firstCoord_scaled_noShear`.

The translation by `-p*(m-e₀)/sqrt(p^2+q^2)` makes every non-first-row
coordinate equal to its column numerator `p*k`; first-row coordinates are
shifted by the missing left cap.
-/
theorem rationalOffsetLayeredRowsShiftedCenter_firstCoord_scaled_noShear
    (middleRows m e₀ e₁ p q : ℕ) (hp : 0 < p)
    (i : Σ row : Fin (middleRows + 2),
      Fin (rationalOffsetLayeredRowsLengths middleRows m e₀ e₁ row)) :
    Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) *
        (layeredSquareAxisRowShiftedCenter
          (rationalOffsetLayeredRowsLengths middleRows m e₀ e₁)
          (rationalOffsetLayeredRowsOffsets middleRows m e₀ p q 0)
          (rationalOffsetLayeredRowsCos p q) (rationalOffsetLayeredRowsSin p q)
          (-((p : ℝ) * ((m : ℝ) - (e₀ : ℝ))) /
            Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2))
          0 i).1 =
      if i.1 = 0 then (p : ℝ) * ((i.2.val : ℝ) + ((m : ℝ) - (e₀ : ℝ)))
      else (p : ℝ) * (i.2.val : ℝ) := by
  have hsqrt_pos :
      0 < Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) := by
    simpa [alternatingAxisZigzagNorm] using
      alternatingAxisZigzagNorm_pos (p := p) (q := q) hp
  have hsqrt_ne : Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) ≠ 0 :=
    ne_of_gt hsqrt_pos
  have hbase :=
    rationalOffsetLayeredRowsCenter_firstCoord_scaled_noShear
      middleRows m e₀ e₁ p q hp i
  have hshift :
      Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) *
          (layeredSquareAxisRowShiftedCenter
            (rationalOffsetLayeredRowsLengths middleRows m e₀ e₁)
            (rationalOffsetLayeredRowsOffsets middleRows m e₀ p q 0)
            (rationalOffsetLayeredRowsCos p q) (rationalOffsetLayeredRowsSin p q)
            (-((p : ℝ) * ((m : ℝ) - (e₀ : ℝ))) /
              Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2))
            0 i).1 =
        Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) *
            (layeredSquareAxisRowCenter
              (rationalOffsetLayeredRowsLengths middleRows m e₀ e₁)
              (rationalOffsetLayeredRowsOffsets middleRows m e₀ p q 0)
              (rationalOffsetLayeredRowsCos p q) (rationalOffsetLayeredRowsSin p q)
              i).1 +
          (p : ℝ) * ((m : ℝ) - (e₀ : ℝ)) := by
    simp [layeredSquareAxisRowShiftedCenter]
    field_simp [hsqrt_ne]
    ring
  rw [hshift, hbase]
  by_cases hrow : i.1 = 0
  · simp [hrow]
    ring
  · simp [hrow]
    ring

/--
Width side of the unsheared rational-offset endpoint span calculation.

After the natural left-edge translation, every center has first coordinate in
`[0, p*(m-1)/sqrt(p^2+q^2)]`.
-/
theorem rationalOffsetLayeredRowsShiftedCenter_firstCoord_mem_Icc_noShear
    (middleRows m e₀ e₁ p q : ℕ) (hp : 0 < p)
    (he₀ : e₀ ≤ m) (he₁ : e₁ ≤ m)
    (i : Σ row : Fin (middleRows + 2),
      Fin (rationalOffsetLayeredRowsLengths middleRows m e₀ e₁ row)) :
    (layeredSquareAxisRowShiftedCenter
          (rationalOffsetLayeredRowsLengths middleRows m e₀ e₁)
          (rationalOffsetLayeredRowsOffsets middleRows m e₀ p q 0)
          (rationalOffsetLayeredRowsCos p q) (rationalOffsetLayeredRowsSin p q)
          (-((p : ℝ) * ((m : ℝ) - (e₀ : ℝ))) /
            Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2))
          0 i).1 ∈
      Set.Icc 0
        ((p : ℝ) * ((m : ℝ) - 1) /
          Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)) := by
  have hsqrt_pos :
      0 < Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) := by
    simpa [alternatingAxisZigzagNorm] using
      alternatingAxisZigzagNorm_pos (p := p) (q := q) hp
  have hsqrt_ne : Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) ≠ 0 :=
    ne_of_gt hsqrt_pos
  have hp_nonneg : 0 ≤ (p : ℝ) := by exact_mod_cast le_of_lt hp
  have he₀_real : (e₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast he₀
  set x : ℝ :=
    (layeredSquareAxisRowShiftedCenter
          (rationalOffsetLayeredRowsLengths middleRows m e₀ e₁)
          (rationalOffsetLayeredRowsOffsets middleRows m e₀ p q 0)
          (rationalOffsetLayeredRowsCos p q) (rationalOffsetLayeredRowsSin p q)
          (-((p : ℝ) * ((m : ℝ) - (e₀ : ℝ))) /
            Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2))
          0 i).1 with hx_def
  set B : ℝ :=
    if i.1 = 0 then (p : ℝ) * ((i.2.val : ℝ) + ((m : ℝ) - (e₀ : ℝ)))
    else (p : ℝ) * (i.2.val : ℝ) with hB_def
  have hscaled :
      Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) * x = B := by
    simpa [hx_def, hB_def] using
      rationalOffsetLayeredRowsShiftedCenter_firstCoord_scaled_noShear
        middleRows m e₀ e₁ p q hp i
  have hx_eq :
      x = B / Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) := by
    rw [← hscaled]
    field_simp [hsqrt_ne]
  have hB_nonneg : 0 ≤ B := by
    by_cases hrow : i.1 = 0
    · have hmissing_nonneg : 0 ≤ (m : ℝ) - (e₀ : ℝ) := by linarith
      have hterm_nonneg : 0 ≤ (i.2.val : ℝ) + ((m : ℝ) - (e₀ : ℝ)) :=
        add_nonneg (by positivity) hmissing_nonneg
      rw [hB_def, if_pos hrow]
      exact mul_nonneg hp_nonneg hterm_nonneg
    · rw [hB_def, if_neg hrow]
      exact mul_nonneg hp_nonneg (by positivity)
  have hB_le : B ≤ (p : ℝ) * ((m : ℝ) - 1) := by
    by_cases hrow : i.1 = 0
    · have hk_lt_e₀ : i.2.val < e₀ := by
        simpa [rationalOffsetLayeredRowsLengths, hrow] using i.2.isLt
      have hk_succ_le : i.2.val + 1 ≤ e₀ := Nat.succ_le_of_lt hk_lt_e₀
      have hk_real : (i.2.val : ℝ) + 1 ≤ (e₀ : ℝ) := by
        exact_mod_cast hk_succ_le
      have hsum_le :
          (i.2.val : ℝ) + ((m : ℝ) - (e₀ : ℝ)) ≤ (m : ℝ) - 1 := by
        linarith
      simpa [hB_def, hrow] using mul_le_mul_of_nonneg_left hsum_le hp_nonneg
    · have hk_lt_m :=
        rationalOffsetLayeredRowsColumn_lt_m middleRows m e₀ e₁ he₀ he₁ i
      have hk_succ_le : i.2.val + 1 ≤ m := Nat.succ_le_of_lt hk_lt_m
      have hk_real : (i.2.val : ℝ) + 1 ≤ (m : ℝ) := by
        exact_mod_cast hk_succ_le
      have hk_le : (i.2.val : ℝ) ≤ (m : ℝ) - 1 := by linarith
      simpa [hB_def, hrow] using mul_le_mul_of_nonneg_left hk_le hp_nonneg
  constructor
  · rw [hx_eq]
    exact div_nonneg hB_nonneg (le_of_lt hsqrt_pos)
  · rw [hx_eq]
    exact div_le_div_of_nonneg_right hB_le (le_of_lt hsqrt_pos)

/--
Endpoint-coordinate simplification for the rational-offset family, second
coordinate, in the unsheared case.

The first row has the obvious `p*q*k` numerator.  In every later row, the
scaled height is the column contribution, the fixed offset correction, and one
full `p^2+q^2` block per row.
-/
theorem rationalOffsetLayeredRowsCenter_secondCoord_scaled_noShear
    (middleRows m e₀ e₁ p q : ℕ) (hp : 0 < p)
    (i : Σ row : Fin (middleRows + 2),
      Fin (rationalOffsetLayeredRowsLengths middleRows m e₀ e₁ row)) :
    (p : ℝ) * Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) *
        (layeredSquareAxisRowCenter
          (rationalOffsetLayeredRowsLengths middleRows m e₀ e₁)
          (rationalOffsetLayeredRowsOffsets middleRows m e₀ p q 0)
          (rationalOffsetLayeredRowsCos p q) (rationalOffsetLayeredRowsSin p q)
          i).2 =
      if i.1 = 0 then (p : ℝ) * (q : ℝ) * (i.2.val : ℝ)
      else
        (p : ℝ) * (q : ℝ) * ((i.2.val : ℝ) - ((m : ℝ) - (e₀ : ℝ))) +
          (i.1.val : ℝ) * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) := by
  have hsqrt_pos :
      0 < Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) := by
    simpa [alternatingAxisZigzagNorm] using
      alternatingAxisZigzagNorm_pos (p := p) (q := q) hp
  have hsqrt_ne : Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) ≠ 0 :=
    ne_of_gt hsqrt_pos
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hp
  rcases i with ⟨row, k⟩
  by_cases hrow : row = 0
  · subst row
    simp [layeredSquareAxisRowCenter, rationalOffsetLayeredRowsOffsets,
      rationalOffsetLayeredRowsCos, rationalOffsetLayeredRowsSin]
    field_simp [hsqrt_ne]
  · simp [layeredSquareAxisRowCenter, rationalOffsetLayeredRowsOffsets,
      rationalOffsetLayeredRowsCos, rationalOffsetLayeredRowsSin, hrow]
    field_simp [hsqrt_ne, hp_ne]
    ring

/--
Translated second-coordinate form of
`rationalOffsetLayeredRowsCenter_secondCoord_scaled_noShear`.

The width-normalizing horizontal translation does not change second
coordinates, and the vertical translation used here is zero.
-/
theorem rationalOffsetLayeredRowsShiftedCenter_secondCoord_scaled_noShear
    (middleRows m e₀ e₁ p q : ℕ) (hp : 0 < p)
    (i : Σ row : Fin (middleRows + 2),
      Fin (rationalOffsetLayeredRowsLengths middleRows m e₀ e₁ row)) :
    (p : ℝ) * Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) *
        (layeredSquareAxisRowShiftedCenter
          (rationalOffsetLayeredRowsLengths middleRows m e₀ e₁)
          (rationalOffsetLayeredRowsOffsets middleRows m e₀ p q 0)
          (rationalOffsetLayeredRowsCos p q) (rationalOffsetLayeredRowsSin p q)
          (-((p : ℝ) * ((m : ℝ) - (e₀ : ℝ))) /
            Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2))
          0 i).2 =
      if i.1 = 0 then (p : ℝ) * (q : ℝ) * (i.2.val : ℝ)
      else
        (p : ℝ) * (q : ℝ) * ((i.2.val : ℝ) - ((m : ℝ) - (e₀ : ℝ))) +
          (i.1.val : ℝ) * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) := by
  simpa [layeredSquareAxisRowShiftedCenter] using
    rationalOffsetLayeredRowsCenter_secondCoord_scaled_noShear
      middleRows m e₀ e₁ p q hp i

theorem rationalOffsetLayeredRowsShiftedCenter_secondCoord_scaled_eq_heightNumerator_noShear
    (middleRows m e₀ e₁ p q : ℕ) (hp : 0 < p)
    (i : Σ row : Fin (middleRows + 2),
      Fin (rationalOffsetLayeredRowsLengths middleRows m e₀ e₁ row)) :
    (p : ℝ) * Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) *
        (layeredSquareAxisRowShiftedCenter
          (rationalOffsetLayeredRowsLengths middleRows m e₀ e₁)
          (rationalOffsetLayeredRowsOffsets middleRows m e₀ p q 0)
          (rationalOffsetLayeredRowsCos p q) (rationalOffsetLayeredRowsSin p q)
          (-((p : ℝ) * ((m : ℝ) - (e₀ : ℝ))) /
            Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2))
          0 i).2 =
      rationalOffsetLayeredRowsHeightNumerator middleRows m e₀ p q i.1.val i.2.val := by
  rw [rationalOffsetLayeredRowsShiftedCenter_secondCoord_scaled_noShear
    middleRows m e₀ e₁ p q hp i]
  by_cases hrow : i.1 = 0
  · have hval : i.1.val = 0 := by rw [hrow]; rfl
    simp [rationalOffsetLayeredRowsHeightNumerator, hrow]
  · have hval : i.1.val ≠ 0 := by
      intro h
      exact hrow (Fin.ext h)
    simp [rationalOffsetLayeredRowsHeightNumerator, hrow, hval]

/--
Height side of the unsheared rational-offset endpoint span calculation in the
endpoint-controlled regime.
-/
theorem rationalOffsetLayeredRowsShiftedCenter_secondCoord_mem_Icc_noShear
    (middleRows m e₀ e₁ p q : ℕ) (hp : 0 < p)
    (hbottom :
      (p : ℝ) * (q : ℝ) * ((m : ℝ) - (e₀ : ℝ)) ≤
        (p : ℝ) ^ 2 + (q : ℝ) ^ 2)
    (htop :
      (p : ℝ) * (q : ℝ) * ((m : ℝ) - (e₁ : ℝ)) ≤
        (p : ℝ) ^ 2 + (q : ℝ) ^ 2)
    (i : Σ row : Fin (middleRows + 2),
      Fin (rationalOffsetLayeredRowsLengths middleRows m e₀ e₁ row)) :
    (layeredSquareAxisRowShiftedCenter
          (rationalOffsetLayeredRowsLengths middleRows m e₀ e₁)
          (rationalOffsetLayeredRowsOffsets middleRows m e₀ p q 0)
          (rationalOffsetLayeredRowsCos p q) (rationalOffsetLayeredRowsSin p q)
          (-((p : ℝ) * ((m : ℝ) - (e₀ : ℝ))) /
            Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2))
          0 i).2 ∈
      Set.Icc 0
        (rationalOffsetLayeredRowsHeightEndpointNumerator middleRows m e₀ e₁ p q /
          ((p : ℝ) * Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2))) := by
  have hsqrt_pos :
      0 < Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) := by
    simpa [alternatingAxisZigzagNorm] using
      alternatingAxisZigzagNorm_pos (p := p) (q := q) hp
  have hden_pos :
      0 < (p : ℝ) * Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) := by
    exact mul_pos (by exact_mod_cast hp) hsqrt_pos
  set y : ℝ :=
    (layeredSquareAxisRowShiftedCenter
          (rationalOffsetLayeredRowsLengths middleRows m e₀ e₁)
          (rationalOffsetLayeredRowsOffsets middleRows m e₀ p q 0)
          (rationalOffsetLayeredRowsCos p q) (rationalOffsetLayeredRowsSin p q)
          (-((p : ℝ) * ((m : ℝ) - (e₀ : ℝ))) /
            Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2))
          0 i).2 with hy_def
  have hk_len :
      i.2.val < rationalOffsetLayeredRowsLengthAt middleRows m e₀ e₁ i.1.val := by
    simpa [rationalOffsetLayeredRowsLengths_eq_lengthAt] using i.2.isLt
  have hbounds :=
    rationalOffsetLayeredRowsHeightNumerator_bounds_noShear
      middleRows m e₀ e₁ p q i.1.val i.2.val i.1.isLt hk_len hbottom htop
  have hscaled :
      (p : ℝ) * Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) * y =
        rationalOffsetLayeredRowsHeightNumerator middleRows m e₀ p q i.1.val i.2.val := by
    simpa [hy_def] using
      rationalOffsetLayeredRowsShiftedCenter_secondCoord_scaled_eq_heightNumerator_noShear
        middleRows m e₀ e₁ p q hp i
  have hy_nonneg : 0 ≤ y := by
    have hscaled_nonneg :
        0 ≤ y * ((p : ℝ) * Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)) := by
      rw [mul_comm, hscaled]
      exact hbounds.1
    exact nonneg_of_mul_nonneg_left hscaled_nonneg hden_pos
  have hy_le :
      y ≤ rationalOffsetLayeredRowsHeightEndpointNumerator middleRows m e₀ e₁ p q /
          ((p : ℝ) * Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)) := by
    rw [le_div_iff₀ hden_pos]
    rw [mul_comm, hscaled]
    exact hbounds.2
  simpa [hy_def] using And.intro hy_nonneg hy_le

/--
Conditional rectangle containment for the unsheared rational-offset profile
using the explicit width and endpoint-controlled height formulas.
-/
theorem rationalOffsetLayeredRowsShiftedCenter_mem_rectangle_noShear
    (middleRows m e₀ e₁ p q : ℕ) (hp : 0 < p)
    (he₀ : e₀ ≤ m) (he₁ : e₁ ≤ m)
    (hbottom :
      (p : ℝ) * (q : ℝ) * ((m : ℝ) - (e₀ : ℝ)) ≤
        (p : ℝ) ^ 2 + (q : ℝ) ^ 2)
    (htop :
      (p : ℝ) * (q : ℝ) * ((m : ℝ) - (e₁ : ℝ)) ≤
        (p : ℝ) ^ 2 + (q : ℝ) ^ 2) :
    ∀ i : Σ row : Fin (middleRows + 2),
      Fin (rationalOffsetLayeredRowsLengths middleRows m e₀ e₁ row),
      layeredSquareAxisRowShiftedCenter
          (rationalOffsetLayeredRowsLengths middleRows m e₀ e₁)
          (rationalOffsetLayeredRowsOffsets middleRows m e₀ p q 0)
          (rationalOffsetLayeredRowsCos p q) (rationalOffsetLayeredRowsSin p q)
          (-((p : ℝ) * ((m : ℝ) - (e₀ : ℝ))) /
            Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2))
          0 i ∈
        RectangleScore.rectangle
          ((p : ℝ) * ((m : ℝ) - 1) /
            Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2))
          (rationalOffsetLayeredRowsHeightEndpointNumerator middleRows m e₀ e₁ p q /
            ((p : ℝ) * Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2))) := by
  intro i
  change
    (layeredSquareAxisRowShiftedCenter
          (rationalOffsetLayeredRowsLengths middleRows m e₀ e₁)
          (rationalOffsetLayeredRowsOffsets middleRows m e₀ p q 0)
          (rationalOffsetLayeredRowsCos p q) (rationalOffsetLayeredRowsSin p q)
          (-((p : ℝ) * ((m : ℝ) - (e₀ : ℝ))) /
            Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2))
          0 i).1 ∈
      Set.Icc 0
        ((p : ℝ) * ((m : ℝ) - 1) / Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)) ∧
    (layeredSquareAxisRowShiftedCenter
          (rationalOffsetLayeredRowsLengths middleRows m e₀ e₁)
          (rationalOffsetLayeredRowsOffsets middleRows m e₀ p q 0)
          (rationalOffsetLayeredRowsCos p q) (rationalOffsetLayeredRowsSin p q)
          (-((p : ℝ) * ((m : ℝ) - (e₀ : ℝ))) /
            Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2))
          0 i).2 ∈
      Set.Icc 0
        (rationalOffsetLayeredRowsHeightEndpointNumerator middleRows m e₀ e₁ p q /
          ((p : ℝ) * Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)))
  exact ⟨
    rationalOffsetLayeredRowsShiftedCenter_firstCoord_mem_Icc_noShear
      middleRows m e₀ e₁ p q hp he₀ he₁ i,
    rationalOffsetLayeredRowsShiftedCenter_secondCoord_mem_Icc_noShear
      middleRows m e₀ e₁ p q hp hbottom htop i⟩

theorem alternatingAxisZigzag_right_step_firstProjection
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (w : ℝ) :
    w * alternatingAxisZigzagCos p q
      + alternatingAxisZigzagA p q w * alternatingAxisZigzagSin p q = 1 := by
  have hnorm_pos : 0 < alternatingAxisZigzagNorm p q :=
    alternatingAxisZigzagNorm_pos hp
  have hnorm_ne : alternatingAxisZigzagNorm p q ≠ 0 := ne_of_gt hnorm_pos
  have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hq
  dsimp [alternatingAxisZigzagCos, alternatingAxisZigzagSin, alternatingAxisZigzagA]
  field_simp [hnorm_ne, hq_ne]
  ring

theorem alternatingAxisZigzag_left_step_secondProjection
    {p q : ℕ} (hp : 0 < p) (w : ℝ) :
    -(-w) * alternatingAxisZigzagSin p q
      + alternatingAxisZigzagB p q w * alternatingAxisZigzagCos p q = 1 := by
  have hnorm_pos : 0 < alternatingAxisZigzagNorm p q :=
    alternatingAxisZigzagNorm_pos hp
  have hnorm_ne : alternatingAxisZigzagNorm p q ≠ 0 := ne_of_gt hnorm_pos
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hp
  dsimp [alternatingAxisZigzagCos, alternatingAxisZigzagSin, alternatingAxisZigzagB]
  field_simp [hnorm_ne, hp_ne]
  ring

theorem alternatingAxisZigzag_card (g : ℕ) :
    Fintype.card (Fin (g + 1)) = g + 1 := by
  simp

theorem alternatingAxisZigzagCenter_step (w A B : ℝ) (k : ℕ) :
    (alternatingAxisZigzagCenter w A B (k + 1)).1 -
        (alternatingAxisZigzagCenter w A B k).1 =
      (if k % 2 = 0 then w else -w) ∧
    (alternatingAxisZigzagCenter w A B (k + 1)).2 -
        (alternatingAxisZigzagCenter w A B k).2 =
      (if k % 2 = 0 then A else B) := by
  by_cases hk : k % 2 = 0
  · have hk_succ : (k + 1) % 2 ≠ 0 := by omega
    have hAstep : (k + 2) / 2 = (k + 1) / 2 + 1 := by omega
    have hBsame : (k + 1) / 2 = k / 2 := by omega
    constructor
    · dsimp [alternatingAxisZigzagCenter]
      rw [if_neg hk_succ, if_pos hk]
      simp [hk]
    · dsimp [alternatingAxisZigzagCenter]
      rw [hAstep, hBsame]
      simp [hk]
      ring
  · have hk_succ : (k + 1) % 2 = 0 := by omega
    have hAsame : (k + 2) / 2 = (k + 1) / 2 := by omega
    have hBstep : (k + 1) / 2 = k / 2 + 1 := by omega
    constructor
    · dsimp [alternatingAxisZigzagCenter]
      rw [if_pos hk_succ, if_neg hk]
      simp [hk]
    · dsimp [alternatingAxisZigzagCenter]
      rw [hAsame, hBstep]
      simp [hk]
      ring

theorem alternatingAxisZigzagCenter_mem_rectangle
    {w A B : ℝ} {g : ℕ}
    (hw0 : 0 ≤ w) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) :
    ∀ i : Fin (g + 1),
      alternatingAxisZigzagCenter w A B i.val ∈
        RectangleScore.rectangle (alternatingAxisZigzagWidth g w)
          (alternatingAxisZigzagHeight g A B) := by
  intro i
  have hi_le_g_nat : i.val ≤ g := Nat.lt_succ_iff.mp i.isLt
  have hAcount_nat : (i.val + 1) / 2 ≤ (g + 1) / 2 := by omega
  have hBcount_nat : i.val / 2 ≤ g / 2 := by omega
  have hAcount :
      (((i.val + 1) / 2 : ℕ) : ℝ) ≤ (((g + 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast hAcount_nat
  have hBcount :
      ((i.val / 2 : ℕ) : ℝ) ≤ ((g / 2 : ℕ) : ℝ) := by
    exact_mod_cast hBcount_nat
  have hy_nonneg :
      0 ≤ (((i.val + 1) / 2 : ℕ) : ℝ) * A
          + ((i.val / 2 : ℕ) : ℝ) * B := by
    exact add_nonneg (mul_nonneg (by positivity) hA0)
      (mul_nonneg (by positivity) hB0)
  have hyA_le :
      (((i.val + 1) / 2 : ℕ) : ℝ) * A
        ≤ (((g + 1) / 2 : ℕ) : ℝ) * A :=
    mul_le_mul_of_nonneg_right hAcount hA0
  have hyB_le :
      ((i.val / 2 : ℕ) : ℝ) * B
        ≤ ((g / 2 : ℕ) : ℝ) * B :=
    mul_le_mul_of_nonneg_right hBcount hB0
  have hy_le :
      (((i.val + 1) / 2 : ℕ) : ℝ) * A
          + ((i.val / 2 : ℕ) : ℝ) * B
        ≤ alternatingAxisZigzagHeight g A B := by
    dsimp [alternatingAxisZigzagHeight]
    linarith
  have hx_mem :
      (if i.val % 2 = 0 then 0 else w) ∈
        Set.Icc (0 : ℝ) (alternatingAxisZigzagWidth g w) := by
    by_cases hg0 : g = 0
    · have hi0 : i.val = 0 := by omega
      simp [alternatingAxisZigzagWidth, hg0, hi0]
    · by_cases hi_even : i.val % 2 = 0
      · simp [alternatingAxisZigzagWidth, hg0, hi_even, hw0]
      · simp [alternatingAxisZigzagWidth, hg0, hi_even, hw0]
  change (if i.val % 2 = 0 then 0 else w) ∈
      Set.Icc (0 : ℝ) (alternatingAxisZigzagWidth g w) ∧
    ((((i.val + 1) / 2 : ℕ) : ℝ) * A + ((i.val / 2 : ℕ) : ℝ) * B) ∈
      Set.Icc (0 : ℝ) (alternatingAxisZigzagHeight g A B)
  exact ⟨hx_mem, ⟨hy_nonneg, hy_le⟩⟩

theorem alternatingAxisZigzag_pairwiseDisjoint
    {p q : ℕ} {w : ℝ} {g : ℕ}
    (hsep : alternatingAxisZigzagPairwiseSeparated p q w g) :
    let A : ℝ := alternatingAxisZigzagA p q w
    let B : ℝ := alternatingAxisZigzagB p q w
    let c : ℝ := alternatingAxisZigzagCos p q
    let s : ℝ := alternatingAxisZigzagSin p q
    Pairwise
      (fun i j : Fin (g + 1) =>
        Disjoint
          (openUnitSquare (alternatingAxisZigzagCenter w A B i.val) c s)
          (openUnitSquare (alternatingAxisZigzagCenter w A B j.val) c s)) := by
  intro A B c s i j hij
  dsimp [alternatingAxisZigzagPairwiseSeparated] at hsep
  rcases hsep i j hij with hfirst | hsecond
  · exact disjoint_openUnitSquare_same_orientation_of_firstCoord_sep hfirst
  · exact disjoint_openUnitSquare_same_orientation_of_secondCoord_sep hsecond

theorem alternatingAxisZigzag_openUnitSquares_construction
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {w : ℝ} (g : ℕ)
    (hw0 : 0 ≤ w)
    (hA0 : 0 ≤ alternatingAxisZigzagA p q w)
    (hB0 : 0 ≤ alternatingAxisZigzagB p q w)
    (hsep : alternatingAxisZigzagPairwiseSeparated p q w g) :
    let A : ℝ := alternatingAxisZigzagA p q w
    let B : ℝ := alternatingAxisZigzagB p q w
    let c : ℝ := alternatingAxisZigzagCos p q
    let s : ℝ := alternatingAxisZigzagSin p q
    (∀ i : Fin (g + 1),
      alternatingAxisZigzagCenter w A B i.val ∈
        RectangleScore.rectangle (alternatingAxisZigzagWidth g w)
          (alternatingAxisZigzagHeight g A B)) ∧
    c ^ 2 + s ^ 2 = 1 ∧
    w * c + A * s = 1 ∧
    -(-w) * s + B * c = 1 ∧
    Pairwise
      (fun i j : Fin (g + 1) =>
        Disjoint
          (openUnitSquare (alternatingAxisZigzagCenter w A B i.val) c s)
          (openUnitSquare (alternatingAxisZigzagCenter w A B j.val) c s)) ∧
    Fintype.card (Fin (g + 1)) = g + 1 := by
  intro A B c s
  exact ⟨
    alternatingAxisZigzagCenter_mem_rectangle hw0 hA0 hB0,
    alternatingAxisZigzag_direction_unit hp,
    alternatingAxisZigzag_right_step_firstProjection hp hq w,
    alternatingAxisZigzag_left_step_secondProjection hp w,
    alternatingAxisZigzag_pairwiseDisjoint hsep,
    alternatingAxisZigzag_card g⟩

theorem layeredSquareAxisRows_card {r : ℕ} (q : Fin r → ℕ) :
    Fintype.card (Σ j : Fin r, Fin (q j)) = ∑ j : Fin r, q j := by
  simp

theorem layeredSquareAxisRows_pairwiseDisjoint
    {r : ℕ} (q : Fin r → ℕ) (alpha : Fin r → ℝ)
    {c s x0 y0 : ℝ} (hcircle : c ^ 2 + s ^ 2 = 1) :
    Pairwise
      (fun i j : Σ row : Fin r, Fin (q row) =>
        Disjoint
          (openUnitSquare (layeredSquareAxisRowShiftedCenter q alpha c s x0 y0 i) c s)
          (openUnitSquare (layeredSquareAxisRowShiftedCenter q alpha c s x0 y0 j) c s)) := by
  rintro ⟨row_i, k_i⟩ ⟨row_j, k_j⟩ hij
  by_cases hrow : row_i = row_j
  · subst row_j
    have hk_ne : k_i ≠ k_j := by
      intro hk
      exact hij (by subst hk; rfl)
    have hvals : k_j.val ≠ k_i.val := by
      intro h
      exact hk_ne (Fin.ext h.symm)
    apply disjoint_openUnitSquare_same_orientation_of_firstCoord_sep
    have hcalc :
        ((layeredSquareAxisRowShiftedCenter q alpha c s x0 y0 ⟨row_i, k_j⟩).1 -
              (layeredSquareAxisRowShiftedCenter q alpha c s x0 y0 ⟨row_i, k_i⟩).1) * c
          + ((layeredSquareAxisRowShiftedCenter q alpha c s x0 y0 ⟨row_i, k_j⟩).2 -
              (layeredSquareAxisRowShiftedCenter q alpha c s x0 y0 ⟨row_i, k_i⟩).2) * s
          = (k_j.val : ℝ) - (k_i.val : ℝ) := by
      dsimp [layeredSquareAxisRowShiftedCenter, layeredSquareAxisRowCenter]
      ring_nf
      nlinarith [hcircle]
    rw [hcalc]
    exact one_le_abs_natCast_sub_natCast_of_ne hvals
  · have hvals : row_j.val ≠ row_i.val := by
      intro h
      exact hrow (Fin.ext h.symm)
    apply disjoint_openUnitSquare_same_orientation_of_secondCoord_sep
    have hcalc :
        -((layeredSquareAxisRowShiftedCenter q alpha c s x0 y0 ⟨row_j, k_j⟩).1 -
              (layeredSquareAxisRowShiftedCenter q alpha c s x0 y0 ⟨row_i, k_i⟩).1) * s
          + ((layeredSquareAxisRowShiftedCenter q alpha c s x0 y0 ⟨row_j, k_j⟩).2 -
              (layeredSquareAxisRowShiftedCenter q alpha c s x0 y0 ⟨row_i, k_i⟩).2) * c
          = (row_j.val : ℝ) - (row_i.val : ℝ) := by
      dsimp [layeredSquareAxisRowShiftedCenter, layeredSquareAxisRowCenter]
      ring_nf
      nlinarith [hcircle]
    rw [hcalc]
    exact one_le_abs_natCast_sub_natCast_of_ne hvals

/--
Coordinate-form certificate for Proposition `prop:layered-square-axis-rows`.

The TeX proof translates the finite center set to its bounding box.  Here that
translation is represented explicitly by `x0` and `y0`, and the bounding-box
claim is the membership hypothesis `hmem`.
-/
theorem layeredSquareAxisRows_openUnitSquares_construction
    {r : ℕ} (q : Fin r → ℕ) (alpha : Fin r → ℝ)
    {c s x0 y0 W H : ℝ} (hcircle : c ^ 2 + s ^ 2 = 1)
    (hmem : ∀ i : Σ row : Fin r, Fin (q row),
      layeredSquareAxisRowShiftedCenter q alpha c s x0 y0 i ∈
        RectangleScore.rectangle W H) :
    (∀ i : Σ row : Fin r, Fin (q row),
      layeredSquareAxisRowShiftedCenter q alpha c s x0 y0 i ∈
        RectangleScore.rectangle W H) ∧
    c ^ 2 + s ^ 2 = 1 ∧
    Pairwise
      (fun i j : Σ row : Fin r, Fin (q row) =>
        Disjoint
          (openUnitSquare (layeredSquareAxisRowShiftedCenter q alpha c s x0 y0 i) c s)
          (openUnitSquare (layeredSquareAxisRowShiftedCenter q alpha c s x0 y0 j) c s)) ∧
    Fintype.card (Σ j : Fin r, Fin (q j)) = ∑ j : Fin r, q j := by
  exact ⟨hmem, hcircle, layeredSquareAxisRows_pairwiseDisjoint q alpha hcircle,
    layeredSquareAxisRows_card q⟩

/--
Parameterized coordinate-form certificate for the rational-offset family in
Corollary `cor:rational-offset-layered-rows`.

The TeX statement describes `W` and `H` as the coordinate spans of these
centers.  As in `layeredSquareAxisRows_openUnitSquares_construction`, the Lean
API keeps that bounding-box calculation explicit as the hypothesis `hmem`;
this theorem packages the rational row profile, the rational-offset square
axis direction, pairwise disjointness, and the center count.
-/
theorem rationalOffsetLayeredRows_openUnitSquares_construction
    (middleRows m e₀ e₁ p q : ℕ) (shear : ℤ) (hp : 0 < p)
    {x0 y0 W H : ℝ}
    (hmem : ∀ i : Σ row : Fin (middleRows + 2),
      Fin (rationalOffsetLayeredRowsLengths middleRows m e₀ e₁ row),
      layeredSquareAxisRowShiftedCenter
          (rationalOffsetLayeredRowsLengths middleRows m e₀ e₁)
          (rationalOffsetLayeredRowsOffsets middleRows m e₀ p q shear)
          (rationalOffsetLayeredRowsCos p q) (rationalOffsetLayeredRowsSin p q)
          x0 y0 i ∈ RectangleScore.rectangle W H) :
    (∀ i : Σ row : Fin (middleRows + 2),
      Fin (rationalOffsetLayeredRowsLengths middleRows m e₀ e₁ row),
      layeredSquareAxisRowShiftedCenter
          (rationalOffsetLayeredRowsLengths middleRows m e₀ e₁)
          (rationalOffsetLayeredRowsOffsets middleRows m e₀ p q shear)
          (rationalOffsetLayeredRowsCos p q) (rationalOffsetLayeredRowsSin p q)
          x0 y0 i ∈ RectangleScore.rectangle W H) ∧
    rationalOffsetLayeredRowsCos p q ^ 2 + rationalOffsetLayeredRowsSin p q ^ 2 = 1 ∧
    Pairwise
      (fun i j : Σ row : Fin (middleRows + 2),
        Fin (rationalOffsetLayeredRowsLengths middleRows m e₀ e₁ row) =>
        Disjoint
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter
              (rationalOffsetLayeredRowsLengths middleRows m e₀ e₁)
              (rationalOffsetLayeredRowsOffsets middleRows m e₀ p q shear)
              (rationalOffsetLayeredRowsCos p q) (rationalOffsetLayeredRowsSin p q)
              x0 y0 i)
            (rationalOffsetLayeredRowsCos p q) (rationalOffsetLayeredRowsSin p q))
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter
              (rationalOffsetLayeredRowsLengths middleRows m e₀ e₁)
              (rationalOffsetLayeredRowsOffsets middleRows m e₀ p q shear)
              (rationalOffsetLayeredRowsCos p q) (rationalOffsetLayeredRowsSin p q)
              x0 y0 j)
            (rationalOffsetLayeredRowsCos p q) (rationalOffsetLayeredRowsSin p q))) ∧
    Fintype.card
      (Σ row : Fin (middleRows + 2),
        Fin (rationalOffsetLayeredRowsLengths middleRows m e₀ e₁ row))
      = middleRows * m + e₀ + e₁ := by
  have hunit := rationalOffsetLayeredRows_direction_unit (p := p) (q := q) hp
  have hbase :=
    layeredSquareAxisRows_openUnitSquares_construction
      (rationalOffsetLayeredRowsLengths middleRows m e₀ e₁)
      (rationalOffsetLayeredRowsOffsets middleRows m e₀ p q shear)
      (c := rationalOffsetLayeredRowsCos p q)
      (s := rationalOffsetLayeredRowsSin p q)
      (x0 := x0) (y0 := y0) (W := W) (H := H) hunit hmem
  rcases hbase with ⟨hmem', hunit', hdisj, hcard_sum⟩
  refine ⟨hmem', hunit', hdisj, ?_⟩
  rw [hcard_sum, rationalOffsetLayeredRowsLengths_sum]

/--
Endpoint-controlled unsheared version of
Corollary `cor:rational-offset-layered-rows`.

This packages the explicit bounding-box calculation for the unsheared profile
under the endpoint hypotheses used by
`rationalOffsetLayeredRowsShiftedCenter_mem_rectangle_noShear`, then applies
the general rational-offset construction certificate.
-/
theorem rationalOffsetLayeredRows_noShear_openUnitSquares_construction
    (middleRows m e₀ e₁ p q : ℕ) (hp : 0 < p)
    (he₀ : e₀ ≤ m) (he₁ : e₁ ≤ m)
    (hbottom :
      (p : ℝ) * (q : ℝ) * ((m : ℝ) - (e₀ : ℝ)) ≤
        (p : ℝ) ^ 2 + (q : ℝ) ^ 2)
    (htop :
      (p : ℝ) * (q : ℝ) * ((m : ℝ) - (e₁ : ℝ)) ≤
        (p : ℝ) ^ 2 + (q : ℝ) ^ 2) :
    let x0 : ℝ := -((p : ℝ) * ((m : ℝ) - (e₀ : ℝ))) /
      Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)
    let W : ℝ := (p : ℝ) * ((m : ℝ) - 1) /
      Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)
    let H : ℝ := rationalOffsetLayeredRowsHeightEndpointNumerator middleRows m e₀ e₁ p q /
      ((p : ℝ) * Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2))
    (∀ i : Σ row : Fin (middleRows + 2),
      Fin (rationalOffsetLayeredRowsLengths middleRows m e₀ e₁ row),
      layeredSquareAxisRowShiftedCenter
          (rationalOffsetLayeredRowsLengths middleRows m e₀ e₁)
          (rationalOffsetLayeredRowsOffsets middleRows m e₀ p q 0)
          (rationalOffsetLayeredRowsCos p q) (rationalOffsetLayeredRowsSin p q)
          x0 0 i ∈ RectangleScore.rectangle W H) ∧
    rationalOffsetLayeredRowsCos p q ^ 2 + rationalOffsetLayeredRowsSin p q ^ 2 = 1 ∧
    Pairwise
      (fun i j : Σ row : Fin (middleRows + 2),
        Fin (rationalOffsetLayeredRowsLengths middleRows m e₀ e₁ row) =>
        Disjoint
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter
              (rationalOffsetLayeredRowsLengths middleRows m e₀ e₁)
              (rationalOffsetLayeredRowsOffsets middleRows m e₀ p q 0)
              (rationalOffsetLayeredRowsCos p q) (rationalOffsetLayeredRowsSin p q)
              x0 0 i)
            (rationalOffsetLayeredRowsCos p q) (rationalOffsetLayeredRowsSin p q))
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter
              (rationalOffsetLayeredRowsLengths middleRows m e₀ e₁)
              (rationalOffsetLayeredRowsOffsets middleRows m e₀ p q 0)
              (rationalOffsetLayeredRowsCos p q) (rationalOffsetLayeredRowsSin p q)
              x0 0 j)
            (rationalOffsetLayeredRowsCos p q) (rationalOffsetLayeredRowsSin p q))) ∧
    Fintype.card
      (Σ row : Fin (middleRows + 2),
        Fin (rationalOffsetLayeredRowsLengths middleRows m e₀ e₁ row))
      = middleRows * m + e₀ + e₁ := by
  intro x0 W H
  subst x0
  subst W
  subst H
  exact rationalOffsetLayeredRows_openUnitSquares_construction
    middleRows m e₀ e₁ p q 0 hp
    (x0 := -((p : ℝ) * ((m : ℝ) - (e₀ : ℝ))) /
      Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2))
    (y0 := 0)
    (W := (p : ℝ) * ((m : ℝ) - 1) /
      Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2))
    (H := rationalOffsetLayeredRowsHeightEndpointNumerator middleRows m e₀ e₁ p q /
      ((p : ℝ) * Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)))
    (rationalOffsetLayeredRowsShiftedCenter_mem_rectangle_noShear
      middleRows m e₀ e₁ p q hp he₀ he₁ hbottom htop)

theorem sevenSquareLayeredRowsCenter_mem_rectangle :
    ∀ i : Σ row : Fin 3, Fin (sevenSquareLayeredRowsLengths row),
      layeredSquareAxisRowShiftedCenter sevenSquareLayeredRowsLengths
          sevenSquareLayeredRowsOffsets (2 / Real.sqrt 5) (1 / Real.sqrt 5)
          (-3 / Real.sqrt 5) (-(1 / (2 * Real.sqrt 5))) i ∈
        RectangleScore.rectangle (4 / Real.sqrt 5) (Real.sqrt 5) := by
  intro i
  have hsqrt_pos : 0 < Real.sqrt 5 := by positivity
  have hsqrt_ne : Real.sqrt 5 ≠ 0 := ne_of_gt hsqrt_pos
  have hsqrt_sq : (Real.sqrt 5) ^ 2 = (5 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  rcases i with ⟨j, k⟩
  fin_cases j <;> fin_cases k
  all_goals
    change _ ∈ RectangleScore.rectangle (4 / Real.sqrt 5) (Real.sqrt 5)
    simp only [layeredSquareAxisRowShiftedCenter, layeredSquareAxisRowCenter,
      sevenSquareLayeredRowsOffsets, RectangleScore.rectangle, Set.mem_prod,
      Set.mem_Icc, one_div, mul_inv_rev]
    norm_num
    constructor <;> constructor
    all_goals
      try positivity
      try
        field_simp [hsqrt_ne]
        nlinarith [hsqrt_sq, hsqrt_pos]

/--
Coordinate-form certificate for Corollary `cor:seven-square-layered-rows`.

The centers are the row profile `(2, 3, 2)` with offsets
`(-1/2, -1, -1/2)`, translated by the lower-left corner of their bounding box.
-/
theorem sevenSquareLayeredRows_openUnitSquares_construction :
    let c : ℝ := 2 / Real.sqrt 5
    let s : ℝ := 1 / Real.sqrt 5
    let x0 : ℝ := -3 / Real.sqrt 5
    let y0 : ℝ := -(1 / (2 * Real.sqrt 5))
    (∀ i : Σ row : Fin 3, Fin (sevenSquareLayeredRowsLengths row),
      layeredSquareAxisRowShiftedCenter sevenSquareLayeredRowsLengths
          sevenSquareLayeredRowsOffsets c s x0 y0 i ∈
        RectangleScore.rectangle (4 / Real.sqrt 5) (Real.sqrt 5)) ∧
    c ^ 2 + s ^ 2 = 1 ∧
    Pairwise
      (fun i j : Σ row : Fin 3, Fin (sevenSquareLayeredRowsLengths row) =>
        Disjoint
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter sevenSquareLayeredRowsLengths
              sevenSquareLayeredRowsOffsets c s x0 y0 i) c s)
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter sevenSquareLayeredRowsLengths
              sevenSquareLayeredRowsOffsets c s x0 y0 j) c s)) ∧
    Fintype.card (Σ j : Fin 3, Fin (sevenSquareLayeredRowsLengths j)) = 7 := by
  intro c s x0 y0
  have hsqrt_pos : 0 < Real.sqrt 5 := by positivity
  have hsqrt_ne : Real.sqrt 5 ≠ 0 := ne_of_gt hsqrt_pos
  have hsqrt_sq : (Real.sqrt 5) ^ 2 = (5 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hcircle : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    field_simp [hsqrt_ne]
    nlinarith [hsqrt_sq]
  have hbase :=
    layeredSquareAxisRows_openUnitSquares_construction
      sevenSquareLayeredRowsLengths sevenSquareLayeredRowsOffsets
      (c := c) (s := s) (x0 := x0) (y0 := y0)
      (W := 4 / Real.sqrt 5) (H := Real.sqrt 5) hcircle
      sevenSquareLayeredRowsCenter_mem_rectangle
  rcases hbase with ⟨hmem, hunit, hdisj, hcard_sum⟩
  refine ⟨hmem, hunit, hdisj, ?_⟩
  rw [hcard_sum]
  rw [Fin.sum_univ_three]
  norm_num [sevenSquareLayeredRowsLengths]

theorem sevenSquareLayeredRowsSwappedCenter_mem_rectangle :
    ∀ i : Σ row : Fin 3, Fin (sevenSquareLayeredRowsLengths row),
      layeredSquareAxisRowShiftedCenter sevenSquareLayeredRowsLengths
          sevenSquareLayeredRowsOffsets (1 / Real.sqrt 5) (2 / Real.sqrt 5)
          (-(9 / (2 * Real.sqrt 5))) (-1 / Real.sqrt 5) i ∈
        RectangleScore.rectangle (Real.sqrt 5) (4 / Real.sqrt 5) := by
  intro i
  have hsqrt_pos : 0 < Real.sqrt 5 := by positivity
  have hsqrt_ne : Real.sqrt 5 ≠ 0 := ne_of_gt hsqrt_pos
  have hsqrt_sq : (Real.sqrt 5) ^ 2 = (5 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  rcases i with ⟨j, k⟩
  fin_cases j <;> fin_cases k
  all_goals
    change _ ∈ RectangleScore.rectangle (Real.sqrt 5) (4 / Real.sqrt 5)
    simp only [layeredSquareAxisRowShiftedCenter, layeredSquareAxisRowCenter,
      sevenSquareLayeredRowsOffsets, RectangleScore.rectangle, Set.mem_prod,
      Set.mem_Icc, one_div]
    norm_num
    constructor <;> constructor
    all_goals
      try positivity
      try
        field_simp [hsqrt_ne]
        nlinarith [hsqrt_sq, hsqrt_pos]

/--
The side-length-interchanged companion to
`sevenSquareLayeredRows_openUnitSquares_construction`.
-/
theorem sevenSquareLayeredRows_swapped_openUnitSquares_construction :
    let c : ℝ := 1 / Real.sqrt 5
    let s : ℝ := 2 / Real.sqrt 5
    let x0 : ℝ := -(9 / (2 * Real.sqrt 5))
    let y0 : ℝ := -1 / Real.sqrt 5
    (∀ i : Σ row : Fin 3, Fin (sevenSquareLayeredRowsLengths row),
      layeredSquareAxisRowShiftedCenter sevenSquareLayeredRowsLengths
          sevenSquareLayeredRowsOffsets c s x0 y0 i ∈
        RectangleScore.rectangle (Real.sqrt 5) (4 / Real.sqrt 5)) ∧
    c ^ 2 + s ^ 2 = 1 ∧
    Pairwise
      (fun i j : Σ row : Fin 3, Fin (sevenSquareLayeredRowsLengths row) =>
        Disjoint
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter sevenSquareLayeredRowsLengths
              sevenSquareLayeredRowsOffsets c s x0 y0 i) c s)
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter sevenSquareLayeredRowsLengths
              sevenSquareLayeredRowsOffsets c s x0 y0 j) c s)) ∧
    Fintype.card (Σ j : Fin 3, Fin (sevenSquareLayeredRowsLengths j)) = 7 := by
  intro c s x0 y0
  have hsqrt_pos : 0 < Real.sqrt 5 := by positivity
  have hsqrt_ne : Real.sqrt 5 ≠ 0 := ne_of_gt hsqrt_pos
  have hsqrt_sq : (Real.sqrt 5) ^ 2 = (5 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hcircle : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    field_simp [hsqrt_ne]
    nlinarith [hsqrt_sq]
  have hbase :=
    layeredSquareAxisRows_openUnitSquares_construction
      sevenSquareLayeredRowsLengths sevenSquareLayeredRowsOffsets
      (c := c) (s := s) (x0 := x0) (y0 := y0)
      (W := Real.sqrt 5) (H := 4 / Real.sqrt 5) hcircle
      sevenSquareLayeredRowsSwappedCenter_mem_rectangle
  rcases hbase with ⟨hmem, hunit, hdisj, hcard_sum⟩
  refine ⟨hmem, hunit, hdisj, ?_⟩
  rw [hcard_sum]
  rw [Fin.sum_univ_three]
  norm_num [sevenSquareLayeredRowsLengths]

theorem small45LayeredRowsSixCenter_mem_square :
    ∀ i : Σ row : Fin 3, Fin (small45LayeredRowsSixLengths row),
      layeredSquareAxisRowShiftedCenter small45LayeredRowsSixLengths
          (centeredLayeredRowsOffsets small45LayeredRowsSixLengths)
          (1 / Real.sqrt 2) (1 / Real.sqrt 2)
          (-(5 / (2 * Real.sqrt 2))) 0 i ∈
        RectangleScore.rectangle (5 / (2 * Real.sqrt 2)) (5 / (2 * Real.sqrt 2)) := by
  intro i
  have hsqrt_pos : 0 < Real.sqrt 2 := by positivity
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hsqrt_pos
  have hsqrt_sq : (Real.sqrt 2) ^ 2 = (2 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rcases i with ⟨j, k⟩
  fin_cases j <;> fin_cases k
  all_goals
    change _ ∈
      RectangleScore.rectangle (5 / (2 * Real.sqrt 2)) (5 / (2 * Real.sqrt 2))
    simp only [layeredSquareAxisRowShiftedCenter, layeredSquareAxisRowCenter,
      centeredLayeredRowsOffsets, small45LayeredRowsSixLengths,
      RectangleScore.rectangle, Set.mem_prod, Set.mem_Icc, one_div]
    norm_num
    repeat' constructor
    all_goals
      try positivity
      try
        field_simp [hsqrt_ne]
        nlinarith [hsqrt_sq, hsqrt_pos]

theorem small45LayeredRowsSix_openUnitSquares_construction :
    let c : ℝ := 1 / Real.sqrt 2
    let side : ℝ := 5 / (2 * Real.sqrt 2)
    (∀ i : Σ row : Fin 3, Fin (small45LayeredRowsSixLengths row),
      layeredSquareAxisRowShiftedCenter small45LayeredRowsSixLengths
          (centeredLayeredRowsOffsets small45LayeredRowsSixLengths)
          c c (-side) 0 i ∈
        RectangleScore.rectangle side side) ∧
    c ^ 2 + c ^ 2 = 1 ∧
    Pairwise
      (fun i j : Σ row : Fin 3, Fin (small45LayeredRowsSixLengths row) =>
        Disjoint
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter small45LayeredRowsSixLengths
              (centeredLayeredRowsOffsets small45LayeredRowsSixLengths)
              c c (-side) 0 i) c c)
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter small45LayeredRowsSixLengths
              (centeredLayeredRowsOffsets small45LayeredRowsSixLengths)
              c c (-side) 0 j) c c)) ∧
    Fintype.card (Σ row : Fin 3, Fin (small45LayeredRowsSixLengths row)) = 6 := by
  intro c side
  have hsqrt_pos : 0 < Real.sqrt 2 := by positivity
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hsqrt_pos
  have hsqrt_sq : (Real.sqrt 2) ^ 2 = (2 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hcircle : c ^ 2 + c ^ 2 = 1 := by
    dsimp [c]
    field_simp [hsqrt_ne]
    nlinarith [hsqrt_sq]
  have hbase :=
    layeredSquareAxisRows_openUnitSquares_construction
      small45LayeredRowsSixLengths
      (centeredLayeredRowsOffsets small45LayeredRowsSixLengths)
      (c := c) (s := c) (x0 := -side) (y0 := 0)
      (W := side) (H := side) hcircle
      small45LayeredRowsSixCenter_mem_square
  rcases hbase with ⟨hmem, hunit, hdisj, hcard_sum⟩
  refine ⟨hmem, hunit, hdisj, ?_⟩
  rw [hcard_sum, Fin.sum_univ_three]
  norm_num [small45LayeredRowsSixLengths]

theorem small45LayeredRowsTenCenter_mem_square :
    ∀ i : Σ row : Fin 4, Fin (small45LayeredRowsTenLengths row),
      layeredSquareAxisRowShiftedCenter small45LayeredRowsTenLengths
          (centeredLayeredRowsOffsets small45LayeredRowsTenLengths)
          (1 / Real.sqrt 2) (1 / Real.sqrt 2)
          (-(7 / (2 * Real.sqrt 2))) 0 i ∈
        RectangleScore.rectangle (7 / (2 * Real.sqrt 2)) (7 / (2 * Real.sqrt 2)) := by
  intro i
  have hsqrt_pos : 0 < Real.sqrt 2 := by positivity
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hsqrt_pos
  have hsqrt_sq : (Real.sqrt 2) ^ 2 = (2 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rcases i with ⟨j, k⟩
  fin_cases j <;> fin_cases k
  all_goals
    change _ ∈
      RectangleScore.rectangle (7 / (2 * Real.sqrt 2)) (7 / (2 * Real.sqrt 2))
    simp only [layeredSquareAxisRowShiftedCenter, layeredSquareAxisRowCenter,
      centeredLayeredRowsOffsets, small45LayeredRowsTenLengths,
      RectangleScore.rectangle, Set.mem_prod, Set.mem_Icc, one_div]
    norm_num
    repeat' constructor
    all_goals
      try positivity
      try
        field_simp [hsqrt_ne]
        nlinarith [hsqrt_sq, hsqrt_pos]

theorem small45LayeredRowsTen_openUnitSquares_construction :
    let c : ℝ := 1 / Real.sqrt 2
    let side : ℝ := 7 / (2 * Real.sqrt 2)
    (∀ i : Σ row : Fin 4, Fin (small45LayeredRowsTenLengths row),
      layeredSquareAxisRowShiftedCenter small45LayeredRowsTenLengths
          (centeredLayeredRowsOffsets small45LayeredRowsTenLengths)
          c c (-side) 0 i ∈
        RectangleScore.rectangle side side) ∧
    c ^ 2 + c ^ 2 = 1 ∧
    Pairwise
      (fun i j : Σ row : Fin 4, Fin (small45LayeredRowsTenLengths row) =>
        Disjoint
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter small45LayeredRowsTenLengths
              (centeredLayeredRowsOffsets small45LayeredRowsTenLengths)
              c c (-side) 0 i) c c)
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter small45LayeredRowsTenLengths
              (centeredLayeredRowsOffsets small45LayeredRowsTenLengths)
              c c (-side) 0 j) c c)) ∧
    Fintype.card (Σ row : Fin 4, Fin (small45LayeredRowsTenLengths row)) = 10 := by
  intro c side
  have hsqrt_pos : 0 < Real.sqrt 2 := by positivity
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hsqrt_pos
  have hsqrt_sq : (Real.sqrt 2) ^ 2 = (2 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hcircle : c ^ 2 + c ^ 2 = 1 := by
    dsimp [c]
    field_simp [hsqrt_ne]
    nlinarith [hsqrt_sq]
  have hbase :=
    layeredSquareAxisRows_openUnitSquares_construction
      small45LayeredRowsTenLengths
      (centeredLayeredRowsOffsets small45LayeredRowsTenLengths)
      (c := c) (s := c) (x0 := -side) (y0 := 0)
      (W := side) (H := side) hcircle
      small45LayeredRowsTenCenter_mem_square
  rcases hbase with ⟨hmem, hunit, hdisj, hcard_sum⟩
  refine ⟨hmem, hunit, hdisj, ?_⟩
  rw [hcard_sum, Fin.sum_univ_four]
  norm_num [small45LayeredRowsTenLengths]

theorem small45LayeredRowsTwentyOneCenter_mem_square :
    ∀ i : Σ row : Fin 6, Fin (small45LayeredRowsTwentyOneLengths row),
      layeredSquareAxisRowShiftedCenter small45LayeredRowsTwentyOneLengths
          (centeredLayeredRowsOffsets small45LayeredRowsTwentyOneLengths)
          (1 / Real.sqrt 2) (1 / Real.sqrt 2)
          (-(11 / (2 * Real.sqrt 2))) 0 i ∈
        RectangleScore.rectangle (11 / (2 * Real.sqrt 2)) (11 / (2 * Real.sqrt 2)) := by
  intro i
  have hsqrt_pos : 0 < Real.sqrt 2 := by positivity
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hsqrt_pos
  have hsqrt_sq : (Real.sqrt 2) ^ 2 = (2 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rcases i with ⟨j, k⟩
  fin_cases j <;> fin_cases k
  all_goals
    change _ ∈
      RectangleScore.rectangle (11 / (2 * Real.sqrt 2)) (11 / (2 * Real.sqrt 2))
    simp only [layeredSquareAxisRowShiftedCenter, layeredSquareAxisRowCenter,
      centeredLayeredRowsOffsets, small45LayeredRowsTwentyOneLengths,
      RectangleScore.rectangle, Set.mem_prod, Set.mem_Icc, one_div]
    norm_num
    repeat' constructor
    all_goals
      try positivity
      try
        field_simp [hsqrt_ne]
        nlinarith [hsqrt_sq, hsqrt_pos]

theorem small45LayeredRowsTwentyOne_openUnitSquares_construction :
    let c : ℝ := 1 / Real.sqrt 2
    let side : ℝ := 11 / (2 * Real.sqrt 2)
    (∀ i : Σ row : Fin 6, Fin (small45LayeredRowsTwentyOneLengths row),
      layeredSquareAxisRowShiftedCenter small45LayeredRowsTwentyOneLengths
          (centeredLayeredRowsOffsets small45LayeredRowsTwentyOneLengths)
          c c (-side) 0 i ∈
        RectangleScore.rectangle side side) ∧
    c ^ 2 + c ^ 2 = 1 ∧
    Pairwise
      (fun i j : Σ row : Fin 6, Fin (small45LayeredRowsTwentyOneLengths row) =>
        Disjoint
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter small45LayeredRowsTwentyOneLengths
              (centeredLayeredRowsOffsets small45LayeredRowsTwentyOneLengths)
              c c (-side) 0 i) c c)
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter small45LayeredRowsTwentyOneLengths
              (centeredLayeredRowsOffsets small45LayeredRowsTwentyOneLengths)
              c c (-side) 0 j) c c)) ∧
    Fintype.card (Σ row : Fin 6, Fin (small45LayeredRowsTwentyOneLengths row)) = 21 := by
  intro c side
  have hsqrt_pos : 0 < Real.sqrt 2 := by positivity
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hsqrt_pos
  have hsqrt_sq : (Real.sqrt 2) ^ 2 = (2 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hcircle : c ^ 2 + c ^ 2 = 1 := by
    dsimp [c]
    field_simp [hsqrt_ne]
    nlinarith [hsqrt_sq]
  have hbase :=
    layeredSquareAxisRows_openUnitSquares_construction
      small45LayeredRowsTwentyOneLengths
      (centeredLayeredRowsOffsets small45LayeredRowsTwentyOneLengths)
      (c := c) (s := c) (x0 := -side) (y0 := 0)
      (W := side) (H := side) hcircle
      small45LayeredRowsTwentyOneCenter_mem_square
  rcases hbase with ⟨hmem, hunit, hdisj, hcard_sum⟩
  refine ⟨hmem, hunit, hdisj, ?_⟩
  rw [hcard_sum]
  simp [Fin.sum_univ_succ, small45LayeredRowsTwentyOneLengths]

set_option maxHeartbeats 800000 in
-- The largest `45`-degree table row has 28 finite cases, so the direct
-- coordinate check needs a local heartbeat bump.
theorem small45LayeredRowsTwentyEightCenter_mem_square :
    ∀ i : Σ row : Fin 7, Fin (small45LayeredRowsTwentyEightLengths row),
      layeredSquareAxisRowShiftedCenter small45LayeredRowsTwentyEightLengths
          (centeredLayeredRowsOffsets small45LayeredRowsTwentyEightLengths)
          (1 / Real.sqrt 2) (1 / Real.sqrt 2)
          (-(13 / (2 * Real.sqrt 2))) 0 i ∈
        RectangleScore.rectangle (13 / (2 * Real.sqrt 2)) (13 / (2 * Real.sqrt 2)) := by
  intro i
  have hsqrt_pos : 0 < Real.sqrt 2 := by positivity
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hsqrt_pos
  have hsqrt_sq : (Real.sqrt 2) ^ 2 = (2 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rcases i with ⟨j, k⟩
  fin_cases j <;> fin_cases k
  all_goals
    change _ ∈
      RectangleScore.rectangle (13 / (2 * Real.sqrt 2)) (13 / (2 * Real.sqrt 2))
    simp only [layeredSquareAxisRowShiftedCenter, layeredSquareAxisRowCenter,
      centeredLayeredRowsOffsets, small45LayeredRowsTwentyEightLengths,
      RectangleScore.rectangle, Set.mem_prod, Set.mem_Icc, one_div]
    norm_num
    repeat' constructor
    all_goals
      try positivity
      try
        field_simp [hsqrt_ne]
        nlinarith [hsqrt_sq, hsqrt_pos]

theorem small45LayeredRowsTwentyEight_openUnitSquares_construction :
    let c : ℝ := 1 / Real.sqrt 2
    let side : ℝ := 13 / (2 * Real.sqrt 2)
    (∀ i : Σ row : Fin 7, Fin (small45LayeredRowsTwentyEightLengths row),
      layeredSquareAxisRowShiftedCenter small45LayeredRowsTwentyEightLengths
          (centeredLayeredRowsOffsets small45LayeredRowsTwentyEightLengths)
          c c (-side) 0 i ∈
        RectangleScore.rectangle side side) ∧
    c ^ 2 + c ^ 2 = 1 ∧
    Pairwise
      (fun i j : Σ row : Fin 7, Fin (small45LayeredRowsTwentyEightLengths row) =>
        Disjoint
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter small45LayeredRowsTwentyEightLengths
              (centeredLayeredRowsOffsets small45LayeredRowsTwentyEightLengths)
              c c (-side) 0 i) c c)
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter small45LayeredRowsTwentyEightLengths
              (centeredLayeredRowsOffsets small45LayeredRowsTwentyEightLengths)
              c c (-side) 0 j) c c)) ∧
    Fintype.card (Σ row : Fin 7, Fin (small45LayeredRowsTwentyEightLengths row)) = 28 := by
  intro c side
  have hsqrt_pos : 0 < Real.sqrt 2 := by positivity
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hsqrt_pos
  have hsqrt_sq : (Real.sqrt 2) ^ 2 = (2 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hcircle : c ^ 2 + c ^ 2 = 1 := by
    dsimp [c]
    field_simp [hsqrt_ne]
    nlinarith [hsqrt_sq]
  have hbase :=
    layeredSquareAxisRows_openUnitSquares_construction
      small45LayeredRowsTwentyEightLengths
      (centeredLayeredRowsOffsets small45LayeredRowsTwentyEightLengths)
      (c := c) (s := c) (x0 := -side) (y0 := 0)
      (W := side) (H := side) hcircle
      small45LayeredRowsTwentyEightCenter_mem_square
  rcases hbase with ⟨hmem, hunit, hdisj, hcard_sum⟩
  refine ⟨hmem, hunit, hdisj, ?_⟩
  rw [hcard_sum]
  simp [Fin.sum_univ_succ, small45LayeredRowsTwentyEightLengths]

theorem rationalOffsetLayeredRowsThreeOneCenter_mem_rectangle :
    ∀ i : Σ row : Fin 3, Fin (sevenSquareLayeredRowsLengths row),
      layeredSquareAxisRowShiftedCenter sevenSquareLayeredRowsLengths
          rationalOffsetLayeredRowsThreeOneOffsets
          (3 / Real.sqrt 10) (1 / Real.sqrt 10)
          (-3 / Real.sqrt 10) 0 i ∈
        RectangleScore.rectangle (6 / Real.sqrt 10) (20 / (3 * Real.sqrt 10)) := by
  intro i
  have hsqrt_pos : 0 < Real.sqrt 10 := by positivity
  have hsqrt_ne : Real.sqrt 10 ≠ 0 := ne_of_gt hsqrt_pos
  have hsqrt_sq : (Real.sqrt 10) ^ 2 = (10 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]
  rcases i with ⟨j, k⟩
  fin_cases j <;> fin_cases k
  all_goals
    change _ ∈
      RectangleScore.rectangle (6 / Real.sqrt 10) (20 / (3 * Real.sqrt 10))
    simp only [layeredSquareAxisRowShiftedCenter, layeredSquareAxisRowCenter,
      rationalOffsetLayeredRowsThreeOneOffsets, RectangleScore.rectangle,
      Set.mem_prod, Set.mem_Icc, one_div]
    norm_num
    repeat' constructor
    all_goals
      try positivity
      try
        field_simp [hsqrt_ne]
        nlinarith [hsqrt_sq, hsqrt_pos]

/--
First displayed example in Corollary `cor:rational-offset-layered-rows`.

This is the `(2, 3, 2)` profile with direction `(3, 1) / sqrt 10`, offsets
`(0, -2/3, -1/3)`, and translated bounding box
`6/sqrt 10` by `20/(3*sqrt 10)`.
-/
theorem rationalOffsetLayeredRowsThreeOne_openUnitSquares_construction :
    let c : ℝ := 3 / Real.sqrt 10
    let s : ℝ := 1 / Real.sqrt 10
    let x0 : ℝ := -3 / Real.sqrt 10
    (∀ i : Σ row : Fin 3, Fin (sevenSquareLayeredRowsLengths row),
      layeredSquareAxisRowShiftedCenter sevenSquareLayeredRowsLengths
          rationalOffsetLayeredRowsThreeOneOffsets c s x0 0 i ∈
        RectangleScore.rectangle (6 / Real.sqrt 10) (20 / (3 * Real.sqrt 10))) ∧
    c ^ 2 + s ^ 2 = 1 ∧
    Pairwise
      (fun i j : Σ row : Fin 3, Fin (sevenSquareLayeredRowsLengths row) =>
        Disjoint
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter sevenSquareLayeredRowsLengths
              rationalOffsetLayeredRowsThreeOneOffsets c s x0 0 i) c s)
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter sevenSquareLayeredRowsLengths
              rationalOffsetLayeredRowsThreeOneOffsets c s x0 0 j) c s)) ∧
    Fintype.card (Σ row : Fin 3, Fin (sevenSquareLayeredRowsLengths row)) = 7 := by
  intro c s x0
  have hsqrt_pos : 0 < Real.sqrt 10 := by positivity
  have hsqrt_ne : Real.sqrt 10 ≠ 0 := ne_of_gt hsqrt_pos
  have hsqrt_sq : (Real.sqrt 10) ^ 2 = (10 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]
  have hcircle : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    field_simp [hsqrt_ne]
    nlinarith [hsqrt_sq]
  have hbase :=
    layeredSquareAxisRows_openUnitSquares_construction
      sevenSquareLayeredRowsLengths rationalOffsetLayeredRowsThreeOneOffsets
      (c := c) (s := s) (x0 := x0) (y0 := 0)
      (W := 6 / Real.sqrt 10) (H := 20 / (3 * Real.sqrt 10)) hcircle
      rationalOffsetLayeredRowsThreeOneCenter_mem_rectangle
  rcases hbase with ⟨hmem, hunit, hdisj, hcard_sum⟩
  refine ⟨hmem, hunit, hdisj, ?_⟩
  rw [hcard_sum, Fin.sum_univ_three]
  norm_num [sevenSquareLayeredRowsLengths]

theorem rationalOffsetLayeredRowsFiveTwoCenter_mem_rectangle :
    ∀ i : Σ row : Fin 3, Fin (sevenSquareLayeredRowsLengths row),
      layeredSquareAxisRowShiftedCenter sevenSquareLayeredRowsLengths
          rationalOffsetLayeredRowsFiveTwoOffsets
          (5 / Real.sqrt 29) (2 / Real.sqrt 29)
          (-5 / Real.sqrt 29) 0 i ∈
        RectangleScore.rectangle (10 / Real.sqrt 29) (58 / (5 * Real.sqrt 29)) := by
  intro i
  have hsqrt_pos : 0 < Real.sqrt 29 := by positivity
  have hsqrt_ne : Real.sqrt 29 ≠ 0 := ne_of_gt hsqrt_pos
  have hsqrt_sq : (Real.sqrt 29) ^ 2 = (29 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 29)]
  rcases i with ⟨j, k⟩
  fin_cases j <;> fin_cases k
  all_goals
    change _ ∈
      RectangleScore.rectangle (10 / Real.sqrt 29) (58 / (5 * Real.sqrt 29))
    simp only [layeredSquareAxisRowShiftedCenter, layeredSquareAxisRowCenter,
      rationalOffsetLayeredRowsFiveTwoOffsets, RectangleScore.rectangle,
      Set.mem_prod, Set.mem_Icc, one_div]
    norm_num
    repeat' constructor
    all_goals
      try positivity
      try
        field_simp [hsqrt_ne]
        nlinarith [hsqrt_sq, hsqrt_pos]

/--
Second displayed example in Corollary `cor:rational-offset-layered-rows`.

This is the `(2, 3, 2)` profile with direction `(5, 2) / sqrt 29`, offsets
`(0, -3/5, -1/5)`, and translated bounding box
`10/sqrt 29` by `58/(5*sqrt 29)`.
-/
theorem rationalOffsetLayeredRowsFiveTwo_openUnitSquares_construction :
    let c : ℝ := 5 / Real.sqrt 29
    let s : ℝ := 2 / Real.sqrt 29
    let x0 : ℝ := -5 / Real.sqrt 29
    (∀ i : Σ row : Fin 3, Fin (sevenSquareLayeredRowsLengths row),
      layeredSquareAxisRowShiftedCenter sevenSquareLayeredRowsLengths
          rationalOffsetLayeredRowsFiveTwoOffsets c s x0 0 i ∈
        RectangleScore.rectangle (10 / Real.sqrt 29) (58 / (5 * Real.sqrt 29))) ∧
    c ^ 2 + s ^ 2 = 1 ∧
    Pairwise
      (fun i j : Σ row : Fin 3, Fin (sevenSquareLayeredRowsLengths row) =>
        Disjoint
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter sevenSquareLayeredRowsLengths
              rationalOffsetLayeredRowsFiveTwoOffsets c s x0 0 i) c s)
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter sevenSquareLayeredRowsLengths
              rationalOffsetLayeredRowsFiveTwoOffsets c s x0 0 j) c s)) ∧
    Fintype.card (Σ row : Fin 3, Fin (sevenSquareLayeredRowsLengths row)) = 7 := by
  intro c s x0
  have hsqrt_pos : 0 < Real.sqrt 29 := by positivity
  have hsqrt_ne : Real.sqrt 29 ≠ 0 := ne_of_gt hsqrt_pos
  have hsqrt_sq : (Real.sqrt 29) ^ 2 = (29 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 29)]
  have hcircle : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    field_simp [hsqrt_ne]
    nlinarith [hsqrt_sq]
  have hbase :=
    layeredSquareAxisRows_openUnitSquares_construction
      sevenSquareLayeredRowsLengths rationalOffsetLayeredRowsFiveTwoOffsets
      (c := c) (s := s) (x0 := x0) (y0 := 0)
      (W := 10 / Real.sqrt 29) (H := 58 / (5 * Real.sqrt 29)) hcircle
      rationalOffsetLayeredRowsFiveTwoCenter_mem_rectangle
  rcases hbase with ⟨hmem, hunit, hdisj, hcard_sum⟩
  refine ⟨hmem, hunit, hdisj, ?_⟩
  rw [hcard_sum, Fin.sum_univ_three]
  norm_num [sevenSquareLayeredRowsLengths]

theorem rationalOffsetLayeredRowsThreeTwoCenter_mem_rectangle :
    ∀ i : Σ row : Fin 3, Fin (sevenSquareLayeredRowsLengths row),
      layeredSquareAxisRowShiftedCenter sevenSquareLayeredRowsLengths
          rationalOffsetLayeredRowsThreeTwoOffsets
          (3 / Real.sqrt 13) (2 / Real.sqrt 13)
          (-3 / Real.sqrt 13) 0 i ∈
        RectangleScore.rectangle (6 / Real.sqrt 13) (26 / (3 * Real.sqrt 13)) := by
  intro i
  have hsqrt_pos : 0 < Real.sqrt 13 := by positivity
  have hsqrt_ne : Real.sqrt 13 ≠ 0 := ne_of_gt hsqrt_pos
  have hsqrt_sq : (Real.sqrt 13) ^ 2 = (13 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)]
  rcases i with ⟨j, k⟩
  fin_cases j <;> fin_cases k
  all_goals
    change _ ∈
      RectangleScore.rectangle (6 / Real.sqrt 13) (26 / (3 * Real.sqrt 13))
    simp only [layeredSquareAxisRowShiftedCenter, layeredSquareAxisRowCenter,
      rationalOffsetLayeredRowsThreeTwoOffsets, RectangleScore.rectangle,
      Set.mem_prod, Set.mem_Icc, one_div]
    norm_num
    repeat' constructor
    all_goals
      try positivity
      try
        field_simp [hsqrt_ne]
        nlinarith [hsqrt_sq, hsqrt_pos]

/--
Third displayed example in Corollary `cor:rational-offset-layered-rows`.

This is the `(2, 3, 2)` profile with direction `(3, 2) / sqrt 13`, offsets
`(0, -1/3, 1/3)`, and translated bounding box
`6/sqrt 13` by `26/(3*sqrt 13)`.
-/
theorem rationalOffsetLayeredRowsThreeTwo_openUnitSquares_construction :
    let c : ℝ := 3 / Real.sqrt 13
    let s : ℝ := 2 / Real.sqrt 13
    let x0 : ℝ := -3 / Real.sqrt 13
    (∀ i : Σ row : Fin 3, Fin (sevenSquareLayeredRowsLengths row),
      layeredSquareAxisRowShiftedCenter sevenSquareLayeredRowsLengths
          rationalOffsetLayeredRowsThreeTwoOffsets c s x0 0 i ∈
        RectangleScore.rectangle (6 / Real.sqrt 13) (26 / (3 * Real.sqrt 13))) ∧
    c ^ 2 + s ^ 2 = 1 ∧
    Pairwise
      (fun i j : Σ row : Fin 3, Fin (sevenSquareLayeredRowsLengths row) =>
        Disjoint
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter sevenSquareLayeredRowsLengths
              rationalOffsetLayeredRowsThreeTwoOffsets c s x0 0 i) c s)
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter sevenSquareLayeredRowsLengths
              rationalOffsetLayeredRowsThreeTwoOffsets c s x0 0 j) c s)) ∧
    Fintype.card (Σ row : Fin 3, Fin (sevenSquareLayeredRowsLengths row)) = 7 := by
  intro c s x0
  have hsqrt_pos : 0 < Real.sqrt 13 := by positivity
  have hsqrt_ne : Real.sqrt 13 ≠ 0 := ne_of_gt hsqrt_pos
  have hsqrt_sq : (Real.sqrt 13) ^ 2 = (13 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)]
  have hcircle : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    field_simp [hsqrt_ne]
    nlinarith [hsqrt_sq]
  have hbase :=
    layeredSquareAxisRows_openUnitSquares_construction
      sevenSquareLayeredRowsLengths rationalOffsetLayeredRowsThreeTwoOffsets
      (c := c) (s := s) (x0 := x0) (y0 := 0)
      (W := 6 / Real.sqrt 13) (H := 26 / (3 * Real.sqrt 13)) hcircle
      rationalOffsetLayeredRowsThreeTwoCenter_mem_rectangle
  rcases hbase with ⟨hmem, hunit, hdisj, hcard_sum⟩
  refine ⟨hmem, hunit, hdisj, ?_⟩
  rw [hcard_sum, Fin.sum_univ_three]
  norm_num [sevenSquareLayeredRowsLengths]

theorem rationalOffsetLayeredRowsFiveThreeCenter_mem_rectangle :
    ∀ i : Σ row : Fin 3, Fin (sevenSquareLayeredRowsLengths row),
      layeredSquareAxisRowShiftedCenter sevenSquareLayeredRowsLengths
          rationalOffsetLayeredRowsFiveThreeOffsets
          (5 / Real.sqrt 34) (3 / Real.sqrt 34)
          (-5 / Real.sqrt 34) 0 i ∈
        RectangleScore.rectangle (10 / Real.sqrt 34) (68 / (5 * Real.sqrt 34)) := by
  intro i
  have hsqrt_pos : 0 < Real.sqrt 34 := by positivity
  have hsqrt_ne : Real.sqrt 34 ≠ 0 := ne_of_gt hsqrt_pos
  have hsqrt_sq : (Real.sqrt 34) ^ 2 = (34 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 34)]
  rcases i with ⟨j, k⟩
  fin_cases j <;> fin_cases k
  all_goals
    change _ ∈
      RectangleScore.rectangle (10 / Real.sqrt 34) (68 / (5 * Real.sqrt 34))
    simp only [layeredSquareAxisRowShiftedCenter, layeredSquareAxisRowCenter,
      rationalOffsetLayeredRowsFiveThreeOffsets, RectangleScore.rectangle,
      Set.mem_prod, Set.mem_Icc, one_div]
    norm_num
    repeat' constructor
    all_goals
      try positivity
      try
        field_simp [hsqrt_ne]
        nlinarith [hsqrt_sq, hsqrt_pos]

/--
Fourth displayed example in Corollary `cor:rational-offset-layered-rows`.

This is the `(2, 3, 2)` profile with direction `(5, 3) / sqrt 34`, offsets
`(0, -2/5, 1/5)`, and translated bounding box
`10/sqrt 34` by `68/(5*sqrt 34)`.
-/
theorem rationalOffsetLayeredRowsFiveThree_openUnitSquares_construction :
    let c : ℝ := 5 / Real.sqrt 34
    let s : ℝ := 3 / Real.sqrt 34
    let x0 : ℝ := -5 / Real.sqrt 34
    (∀ i : Σ row : Fin 3, Fin (sevenSquareLayeredRowsLengths row),
      layeredSquareAxisRowShiftedCenter sevenSquareLayeredRowsLengths
          rationalOffsetLayeredRowsFiveThreeOffsets c s x0 0 i ∈
        RectangleScore.rectangle (10 / Real.sqrt 34) (68 / (5 * Real.sqrt 34))) ∧
    c ^ 2 + s ^ 2 = 1 ∧
    Pairwise
      (fun i j : Σ row : Fin 3, Fin (sevenSquareLayeredRowsLengths row) =>
        Disjoint
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter sevenSquareLayeredRowsLengths
              rationalOffsetLayeredRowsFiveThreeOffsets c s x0 0 i) c s)
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter sevenSquareLayeredRowsLengths
              rationalOffsetLayeredRowsFiveThreeOffsets c s x0 0 j) c s)) ∧
    Fintype.card (Σ row : Fin 3, Fin (sevenSquareLayeredRowsLengths row)) = 7 := by
  intro c s x0
  have hsqrt_pos : 0 < Real.sqrt 34 := by positivity
  have hsqrt_ne : Real.sqrt 34 ≠ 0 := ne_of_gt hsqrt_pos
  have hsqrt_sq : (Real.sqrt 34) ^ 2 = (34 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 34)]
  have hcircle : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    field_simp [hsqrt_ne]
    nlinarith [hsqrt_sq]
  have hbase :=
    layeredSquareAxisRows_openUnitSquares_construction
      sevenSquareLayeredRowsLengths rationalOffsetLayeredRowsFiveThreeOffsets
      (c := c) (s := s) (x0 := x0) (y0 := 0)
      (W := 10 / Real.sqrt 34) (H := 68 / (5 * Real.sqrt 34)) hcircle
      rationalOffsetLayeredRowsFiveThreeCenter_mem_rectangle
  rcases hbase with ⟨hmem, hunit, hdisj, hcard_sum⟩
  refine ⟨hmem, hunit, hdisj, ?_⟩
  rw [hcard_sum, Fin.sum_univ_three]
  norm_num [sevenSquareLayeredRowsLengths]

theorem rationalOffsetLayeredRowsFiveOneCenter_mem_rectangle :
    ∀ i : Σ row : Fin 3, Fin (rationalOffsetLayeredRowsEightLengths row),
      layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsEightLengths
          rationalOffsetLayeredRowsFiveOneOffsets
          (5 / Real.sqrt 26) (1 / Real.sqrt 26)
          0 0 i ∈
        RectangleScore.rectangle (10 / Real.sqrt 26) (57 / (5 * Real.sqrt 26)) := by
  intro i
  have hsqrt_pos : 0 < Real.sqrt 26 := by positivity
  have hsqrt_ne : Real.sqrt 26 ≠ 0 := ne_of_gt hsqrt_pos
  have hsqrt_sq : (Real.sqrt 26) ^ 2 = (26 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 26)]
  rcases i with ⟨j, k⟩
  fin_cases j <;> fin_cases k
  all_goals
    change _ ∈
      RectangleScore.rectangle (10 / Real.sqrt 26) (57 / (5 * Real.sqrt 26))
    simp only [layeredSquareAxisRowShiftedCenter, layeredSquareAxisRowCenter,
      rationalOffsetLayeredRowsFiveOneOffsets, RectangleScore.rectangle, Set.mem_prod,
      Set.mem_Icc, one_div]
    norm_num
    repeat' constructor
    all_goals
      try positivity
      try
        field_simp [hsqrt_ne]
        nlinarith [hsqrt_sq, hsqrt_pos]

/--
Fifth displayed example in Corollary `cor:rational-offset-layered-rows`.

This is the `(3, 3, 2)` profile with direction `(5, 1) / sqrt 26`, offsets
`(0, 1/5, 2/5)`, and bounding box
`10/sqrt 26` by `57/(5*sqrt 26)`.
-/
theorem rationalOffsetLayeredRowsFiveOne_openUnitSquares_construction :
    let c : ℝ := 5 / Real.sqrt 26
    let s : ℝ := 1 / Real.sqrt 26
    (∀ i : Σ row : Fin 3, Fin (rationalOffsetLayeredRowsEightLengths row),
      layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsEightLengths
          rationalOffsetLayeredRowsFiveOneOffsets c s 0 0 i ∈
        RectangleScore.rectangle (10 / Real.sqrt 26) (57 / (5 * Real.sqrt 26))) ∧
    c ^ 2 + s ^ 2 = 1 ∧
    Pairwise
      (fun i j : Σ row : Fin 3, Fin (rationalOffsetLayeredRowsEightLengths row) =>
        Disjoint
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsEightLengths
              rationalOffsetLayeredRowsFiveOneOffsets c s 0 0 i) c s)
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsEightLengths
              rationalOffsetLayeredRowsFiveOneOffsets c s 0 0 j) c s)) ∧
    Fintype.card (Σ row : Fin 3, Fin (rationalOffsetLayeredRowsEightLengths row)) = 8 := by
  intro c s
  have hsqrt_pos : 0 < Real.sqrt 26 := by positivity
  have hsqrt_ne : Real.sqrt 26 ≠ 0 := ne_of_gt hsqrt_pos
  have hsqrt_sq : (Real.sqrt 26) ^ 2 = (26 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 26)]
  have hcircle : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    field_simp [hsqrt_ne]
    nlinarith [hsqrt_sq]
  have hbase :=
    layeredSquareAxisRows_openUnitSquares_construction
      rationalOffsetLayeredRowsEightLengths rationalOffsetLayeredRowsFiveOneOffsets
      (c := c) (s := s) (x0 := 0) (y0 := 0)
      (W := 10 / Real.sqrt 26) (H := 57 / (5 * Real.sqrt 26)) hcircle
      rationalOffsetLayeredRowsFiveOneCenter_mem_rectangle
  rcases hbase with ⟨hmem, hunit, hdisj, hcard_sum⟩
  refine ⟨hmem, hunit, hdisj, ?_⟩
  rw [hcard_sum, Fin.sum_univ_three]
  norm_num [rationalOffsetLayeredRowsEightLengths]

theorem rationalOffsetLayeredRowsFourOneCenter_mem_rectangle :
    ∀ i : Σ row : Fin 3, Fin (rationalOffsetLayeredRowsEightLengths row),
      layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsEightLengths
          rationalOffsetLayeredRowsFourOneOffsets
          (4 / Real.sqrt 17) (1 / Real.sqrt 17)
          0 0 i ∈
        RectangleScore.rectangle (8 / Real.sqrt 17) (19 / (2 * Real.sqrt 17)) := by
  intro i
  have hsqrt_pos : 0 < Real.sqrt 17 := by positivity
  have hsqrt_ne : Real.sqrt 17 ≠ 0 := ne_of_gt hsqrt_pos
  have hsqrt_sq : (Real.sqrt 17) ^ 2 = (17 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17)]
  rcases i with ⟨j, k⟩
  fin_cases j <;> fin_cases k
  all_goals
    change _ ∈
      RectangleScore.rectangle (8 / Real.sqrt 17) (19 / (2 * Real.sqrt 17))
    simp only [layeredSquareAxisRowShiftedCenter, layeredSquareAxisRowCenter,
      rationalOffsetLayeredRowsFourOneOffsets, RectangleScore.rectangle, Set.mem_prod,
      Set.mem_Icc, one_div]
    norm_num
    repeat' constructor
    all_goals
      try positivity
      try
        field_simp [hsqrt_ne]
        nlinarith [hsqrt_sq, hsqrt_pos]

/--
Sixth displayed example in Corollary `cor:rational-offset-layered-rows`.

This is the `(3, 3, 2)` profile with direction `(4, 1) / sqrt 17`, offsets
`(0, 1/4, 1/2)`, and bounding box
`8/sqrt 17` by `19/(2*sqrt 17)`.
-/
theorem rationalOffsetLayeredRowsFourOne_openUnitSquares_construction :
    let c : ℝ := 4 / Real.sqrt 17
    let s : ℝ := 1 / Real.sqrt 17
    (∀ i : Σ row : Fin 3, Fin (rationalOffsetLayeredRowsEightLengths row),
      layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsEightLengths
          rationalOffsetLayeredRowsFourOneOffsets c s 0 0 i ∈
        RectangleScore.rectangle (8 / Real.sqrt 17) (19 / (2 * Real.sqrt 17))) ∧
    c ^ 2 + s ^ 2 = 1 ∧
    Pairwise
      (fun i j : Σ row : Fin 3, Fin (rationalOffsetLayeredRowsEightLengths row) =>
        Disjoint
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsEightLengths
              rationalOffsetLayeredRowsFourOneOffsets c s 0 0 i) c s)
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsEightLengths
              rationalOffsetLayeredRowsFourOneOffsets c s 0 0 j) c s)) ∧
    Fintype.card (Σ row : Fin 3, Fin (rationalOffsetLayeredRowsEightLengths row)) = 8 := by
  intro c s
  have hsqrt_pos : 0 < Real.sqrt 17 := by positivity
  have hsqrt_ne : Real.sqrt 17 ≠ 0 := ne_of_gt hsqrt_pos
  have hsqrt_sq : (Real.sqrt 17) ^ 2 = (17 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17)]
  have hcircle : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    field_simp [hsqrt_ne]
    nlinarith [hsqrt_sq]
  have hbase :=
    layeredSquareAxisRows_openUnitSquares_construction
      rationalOffsetLayeredRowsEightLengths rationalOffsetLayeredRowsFourOneOffsets
      (c := c) (s := s) (x0 := 0) (y0 := 0)
      (W := 8 / Real.sqrt 17) (H := 19 / (2 * Real.sqrt 17)) hcircle
      rationalOffsetLayeredRowsFourOneCenter_mem_rectangle
  rcases hbase with ⟨hmem, hunit, hdisj, hcard_sum⟩
  refine ⟨hmem, hunit, hdisj, ?_⟩
  rw [hcard_sum, Fin.sum_univ_three]
  norm_num [rationalOffsetLayeredRowsEightLengths]

theorem rationalOffsetLayeredRowsThreeOneTenCenter_mem_rectangle :
    ∀ i : Σ row : Fin 4, Fin (rationalOffsetLayeredRowsTenLengths row),
      layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsTenLengths
          rationalOffsetLayeredRowsThreeOneTenOffsets
          (3 / Real.sqrt 10) (1 / Real.sqrt 10)
          (-3 / Real.sqrt 10) 0 i ∈
        RectangleScore.rectangle (6 / Real.sqrt 10) (Real.sqrt 10) := by
  intro i
  have hsqrt_pos : 0 < Real.sqrt 10 := by positivity
  have hsqrt_ne : Real.sqrt 10 ≠ 0 := ne_of_gt hsqrt_pos
  have hsqrt_sq : (Real.sqrt 10) ^ 2 = (10 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]
  rcases i with ⟨j, k⟩
  fin_cases j <;> fin_cases k
  all_goals
    change _ ∈ RectangleScore.rectangle (6 / Real.sqrt 10) (Real.sqrt 10)
    simp only [layeredSquareAxisRowShiftedCenter, layeredSquareAxisRowCenter,
      rationalOffsetLayeredRowsThreeOneTenOffsets, RectangleScore.rectangle,
      Set.mem_prod, Set.mem_Icc, one_div]
    norm_num
    repeat' constructor
    all_goals
      try positivity
      try
        field_simp [hsqrt_ne]
        nlinarith [hsqrt_sq, hsqrt_pos]

/--
Seventh displayed example in Corollary `cor:rational-offset-layered-rows`.

This is the `(2, 3, 3, 2)` profile with direction `(3, 1) / sqrt 10`, offsets
`(0, -2/3, -1/3, 0)`, and translated bounding box
`6/sqrt 10` by `sqrt 10`.
-/
theorem rationalOffsetLayeredRowsThreeOneTen_openUnitSquares_construction :
    let c : ℝ := 3 / Real.sqrt 10
    let s : ℝ := 1 / Real.sqrt 10
    let x0 : ℝ := -3 / Real.sqrt 10
    (∀ i : Σ row : Fin 4, Fin (rationalOffsetLayeredRowsTenLengths row),
      layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsTenLengths
          rationalOffsetLayeredRowsThreeOneTenOffsets c s x0 0 i ∈
        RectangleScore.rectangle (6 / Real.sqrt 10) (Real.sqrt 10)) ∧
    c ^ 2 + s ^ 2 = 1 ∧
    Pairwise
      (fun i j : Σ row : Fin 4, Fin (rationalOffsetLayeredRowsTenLengths row) =>
        Disjoint
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsTenLengths
              rationalOffsetLayeredRowsThreeOneTenOffsets c s x0 0 i) c s)
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsTenLengths
              rationalOffsetLayeredRowsThreeOneTenOffsets c s x0 0 j) c s)) ∧
    Fintype.card (Σ row : Fin 4, Fin (rationalOffsetLayeredRowsTenLengths row)) = 10 := by
  intro c s x0
  have hsqrt_pos : 0 < Real.sqrt 10 := by positivity
  have hsqrt_ne : Real.sqrt 10 ≠ 0 := ne_of_gt hsqrt_pos
  have hsqrt_sq : (Real.sqrt 10) ^ 2 = (10 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]
  have hcircle : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    field_simp [hsqrt_ne]
    nlinarith [hsqrt_sq]
  have hbase :=
    layeredSquareAxisRows_openUnitSquares_construction
      rationalOffsetLayeredRowsTenLengths rationalOffsetLayeredRowsThreeOneTenOffsets
      (c := c) (s := s) (x0 := x0) (y0 := 0)
      (W := 6 / Real.sqrt 10) (H := Real.sqrt 10) hcircle
      rationalOffsetLayeredRowsThreeOneTenCenter_mem_rectangle
  rcases hbase with ⟨hmem, hunit, hdisj, hcard_sum⟩
  refine ⟨hmem, hunit, hdisj, ?_⟩
  rw [hcard_sum]
  simp [Fin.sum_univ_succ, rationalOffsetLayeredRowsTenLengths]

theorem rationalOffsetLayeredRowsFiveTwoTenCenter_mem_rectangle :
    ∀ i : Σ row : Fin 4, Fin (rationalOffsetLayeredRowsTenLengths row),
      layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsTenLengths
          rationalOffsetLayeredRowsFiveTwoTenOffsets
          (5 / Real.sqrt 29) (2 / Real.sqrt 29)
          (-5 / Real.sqrt 29) 0 i ∈
        RectangleScore.rectangle (10 / Real.sqrt 29) (87 / (5 * Real.sqrt 29)) := by
  intro i
  have hsqrt_pos : 0 < Real.sqrt 29 := by positivity
  have hsqrt_ne : Real.sqrt 29 ≠ 0 := ne_of_gt hsqrt_pos
  have hsqrt_sq : (Real.sqrt 29) ^ 2 = (29 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 29)]
  rcases i with ⟨j, k⟩
  fin_cases j <;> fin_cases k
  all_goals
    change _ ∈
      RectangleScore.rectangle (10 / Real.sqrt 29) (87 / (5 * Real.sqrt 29))
    simp only [layeredSquareAxisRowShiftedCenter, layeredSquareAxisRowCenter,
      rationalOffsetLayeredRowsFiveTwoTenOffsets, RectangleScore.rectangle,
      Set.mem_prod, Set.mem_Icc, one_div]
    norm_num
    repeat' constructor
    all_goals
      try positivity
      try
        field_simp [hsqrt_ne]
        nlinarith [hsqrt_sq, hsqrt_pos]

/--
Eighth displayed example in Corollary `cor:rational-offset-layered-rows`.

This is the `(2, 3, 3, 2)` profile with direction `(5, 2) / sqrt 29`, offsets
`(0, -3/5, -1/5, 1/5)`, and translated bounding box
`10/sqrt 29` by `87/(5*sqrt 29)`.
-/
theorem rationalOffsetLayeredRowsFiveTwoTen_openUnitSquares_construction :
    let c : ℝ := 5 / Real.sqrt 29
    let s : ℝ := 2 / Real.sqrt 29
    let x0 : ℝ := -5 / Real.sqrt 29
    (∀ i : Σ row : Fin 4, Fin (rationalOffsetLayeredRowsTenLengths row),
      layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsTenLengths
          rationalOffsetLayeredRowsFiveTwoTenOffsets c s x0 0 i ∈
        RectangleScore.rectangle (10 / Real.sqrt 29) (87 / (5 * Real.sqrt 29))) ∧
    c ^ 2 + s ^ 2 = 1 ∧
    Pairwise
      (fun i j : Σ row : Fin 4, Fin (rationalOffsetLayeredRowsTenLengths row) =>
        Disjoint
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsTenLengths
              rationalOffsetLayeredRowsFiveTwoTenOffsets c s x0 0 i) c s)
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsTenLengths
              rationalOffsetLayeredRowsFiveTwoTenOffsets c s x0 0 j) c s)) ∧
    Fintype.card (Σ row : Fin 4, Fin (rationalOffsetLayeredRowsTenLengths row)) = 10 := by
  intro c s x0
  have hsqrt_pos : 0 < Real.sqrt 29 := by positivity
  have hsqrt_ne : Real.sqrt 29 ≠ 0 := ne_of_gt hsqrt_pos
  have hsqrt_sq : (Real.sqrt 29) ^ 2 = (29 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 29)]
  have hcircle : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    field_simp [hsqrt_ne]
    nlinarith [hsqrt_sq]
  have hbase :=
    layeredSquareAxisRows_openUnitSquares_construction
      rationalOffsetLayeredRowsTenLengths rationalOffsetLayeredRowsFiveTwoTenOffsets
      (c := c) (s := s) (x0 := x0) (y0 := 0)
      (W := 10 / Real.sqrt 29) (H := 87 / (5 * Real.sqrt 29)) hcircle
      rationalOffsetLayeredRowsFiveTwoTenCenter_mem_rectangle
  rcases hbase with ⟨hmem, hunit, hdisj, hcard_sum⟩
  refine ⟨hmem, hunit, hdisj, ?_⟩
  rw [hcard_sum]
  simp [Fin.sum_univ_succ, rationalOffsetLayeredRowsTenLengths]

theorem rationalOffsetLayeredRowsTwoOneTenCenter_mem_rectangle :
    ∀ i : Σ row : Fin 4, Fin (rationalOffsetLayeredRowsTenLengths row),
      layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsTenLengths
          rationalOffsetLayeredRowsTwoOneTenOffsets
          (2 / Real.sqrt 5) (1 / Real.sqrt 5)
          (-2 / Real.sqrt 5) 0 i ∈
        RectangleScore.rectangle (4 / Real.sqrt 5) (15 / (2 * Real.sqrt 5)) := by
  intro i
  have hsqrt_pos : 0 < Real.sqrt 5 := by positivity
  have hsqrt_ne : Real.sqrt 5 ≠ 0 := ne_of_gt hsqrt_pos
  have hsqrt_sq : (Real.sqrt 5) ^ 2 = (5 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  rcases i with ⟨j, k⟩
  fin_cases j <;> fin_cases k
  all_goals
    change _ ∈
      RectangleScore.rectangle (4 / Real.sqrt 5) (15 / (2 * Real.sqrt 5))
    simp only [layeredSquareAxisRowShiftedCenter, layeredSquareAxisRowCenter,
      rationalOffsetLayeredRowsTwoOneTenOffsets, RectangleScore.rectangle,
      Set.mem_prod, Set.mem_Icc, one_div]
    norm_num
    repeat' constructor
    all_goals
      try positivity
      try
        field_simp [hsqrt_ne]
        nlinarith [hsqrt_sq, hsqrt_pos]

/--
Ninth displayed example in Corollary `cor:rational-offset-layered-rows`.

This is the `(2, 3, 3, 2)` profile with direction `(2, 1) / sqrt 5`, offsets
`(0, -1/2, 0, 1/2)`, and translated bounding box
`4/sqrt 5` by `15/(2*sqrt 5)`.
-/
theorem rationalOffsetLayeredRowsTwoOneTen_openUnitSquares_construction :
    let c : ℝ := 2 / Real.sqrt 5
    let s : ℝ := 1 / Real.sqrt 5
    let x0 : ℝ := -2 / Real.sqrt 5
    (∀ i : Σ row : Fin 4, Fin (rationalOffsetLayeredRowsTenLengths row),
      layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsTenLengths
          rationalOffsetLayeredRowsTwoOneTenOffsets c s x0 0 i ∈
        RectangleScore.rectangle (4 / Real.sqrt 5) (15 / (2 * Real.sqrt 5))) ∧
    c ^ 2 + s ^ 2 = 1 ∧
    Pairwise
      (fun i j : Σ row : Fin 4, Fin (rationalOffsetLayeredRowsTenLengths row) =>
        Disjoint
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsTenLengths
              rationalOffsetLayeredRowsTwoOneTenOffsets c s x0 0 i) c s)
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsTenLengths
              rationalOffsetLayeredRowsTwoOneTenOffsets c s x0 0 j) c s)) ∧
    Fintype.card (Σ row : Fin 4, Fin (rationalOffsetLayeredRowsTenLengths row)) = 10 := by
  intro c s x0
  have hsqrt_pos : 0 < Real.sqrt 5 := by positivity
  have hsqrt_ne : Real.sqrt 5 ≠ 0 := ne_of_gt hsqrt_pos
  have hsqrt_sq : (Real.sqrt 5) ^ 2 = (5 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hcircle : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    field_simp [hsqrt_ne]
    nlinarith [hsqrt_sq]
  have hbase :=
    layeredSquareAxisRows_openUnitSquares_construction
      rationalOffsetLayeredRowsTenLengths rationalOffsetLayeredRowsTwoOneTenOffsets
      (c := c) (s := s) (x0 := x0) (y0 := 0)
      (W := 4 / Real.sqrt 5) (H := 15 / (2 * Real.sqrt 5)) hcircle
      rationalOffsetLayeredRowsTwoOneTenCenter_mem_rectangle
  rcases hbase with ⟨hmem, hunit, hdisj, hcard_sum⟩
  refine ⟨hmem, hunit, hdisj, ?_⟩
  rw [hcard_sum]
  simp [Fin.sum_univ_succ, rationalOffsetLayeredRowsTenLengths]

theorem rationalOffsetLayeredRowsFiveThreeTenCenter_mem_rectangle :
    ∀ i : Σ row : Fin 4, Fin (rationalOffsetLayeredRowsTenLengths row),
      layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsTenLengths
          rationalOffsetLayeredRowsFiveThreeTenOffsets
          (5 / Real.sqrt 34) (3 / Real.sqrt 34)
          (-5 / Real.sqrt 34) 0 i ∈
        RectangleScore.rectangle (10 / Real.sqrt 34) (102 / (5 * Real.sqrt 34)) := by
  intro i
  have hsqrt_pos : 0 < Real.sqrt 34 := by positivity
  have hsqrt_ne : Real.sqrt 34 ≠ 0 := ne_of_gt hsqrt_pos
  have hsqrt_sq : (Real.sqrt 34) ^ 2 = (34 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 34)]
  rcases i with ⟨j, k⟩
  fin_cases j <;> fin_cases k
  all_goals
    change _ ∈
      RectangleScore.rectangle (10 / Real.sqrt 34) (102 / (5 * Real.sqrt 34))
    simp only [layeredSquareAxisRowShiftedCenter, layeredSquareAxisRowCenter,
      rationalOffsetLayeredRowsFiveThreeTenOffsets, RectangleScore.rectangle,
      Set.mem_prod, Set.mem_Icc, one_div]
    norm_num
    repeat' constructor
    all_goals
      try positivity
      try
        field_simp [hsqrt_ne]
        nlinarith [hsqrt_sq, hsqrt_pos]

/--
Tenth displayed example in Corollary `cor:rational-offset-layered-rows`.

This is the `(2, 3, 3, 2)` profile with direction `(5, 3) / sqrt 34`, offsets
`(0, -2/5, 1/5, 4/5)`, and translated bounding box
`10/sqrt 34` by `102/(5*sqrt 34)`.
-/
theorem rationalOffsetLayeredRowsFiveThreeTen_openUnitSquares_construction :
    let c : ℝ := 5 / Real.sqrt 34
    let s : ℝ := 3 / Real.sqrt 34
    let x0 : ℝ := -5 / Real.sqrt 34
    (∀ i : Σ row : Fin 4, Fin (rationalOffsetLayeredRowsTenLengths row),
      layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsTenLengths
          rationalOffsetLayeredRowsFiveThreeTenOffsets c s x0 0 i ∈
        RectangleScore.rectangle (10 / Real.sqrt 34) (102 / (5 * Real.sqrt 34))) ∧
    c ^ 2 + s ^ 2 = 1 ∧
    Pairwise
      (fun i j : Σ row : Fin 4, Fin (rationalOffsetLayeredRowsTenLengths row) =>
        Disjoint
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsTenLengths
              rationalOffsetLayeredRowsFiveThreeTenOffsets c s x0 0 i) c s)
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsTenLengths
              rationalOffsetLayeredRowsFiveThreeTenOffsets c s x0 0 j) c s)) ∧
    Fintype.card (Σ row : Fin 4, Fin (rationalOffsetLayeredRowsTenLengths row)) = 10 := by
  intro c s x0
  have hsqrt_pos : 0 < Real.sqrt 34 := by positivity
  have hsqrt_ne : Real.sqrt 34 ≠ 0 := ne_of_gt hsqrt_pos
  have hsqrt_sq : (Real.sqrt 34) ^ 2 = (34 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 34)]
  have hcircle : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    field_simp [hsqrt_ne]
    nlinarith [hsqrt_sq]
  have hbase :=
    layeredSquareAxisRows_openUnitSquares_construction
      rationalOffsetLayeredRowsTenLengths rationalOffsetLayeredRowsFiveThreeTenOffsets
      (c := c) (s := s) (x0 := x0) (y0 := 0)
      (W := 10 / Real.sqrt 34) (H := 102 / (5 * Real.sqrt 34)) hcircle
      rationalOffsetLayeredRowsFiveThreeTenCenter_mem_rectangle
  rcases hbase with ⟨hmem, hunit, hdisj, hcard_sum⟩
  refine ⟨hmem, hunit, hdisj, ?_⟩
  rw [hcard_sum]
  simp [Fin.sum_univ_succ, rationalOffsetLayeredRowsTenLengths]

theorem rationalOffsetLayeredRowsThreeTwoTenCenter_mem_rectangle :
    ∀ i : Σ row : Fin 4, Fin (rationalOffsetLayeredRowsTenLengths row),
      layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsTenLengths
          rationalOffsetLayeredRowsThreeTwoTenOffsets
          (3 / Real.sqrt 13) (2 / Real.sqrt 13)
          (-3 / Real.sqrt 13) 0 i ∈
        RectangleScore.rectangle (6 / Real.sqrt 13) (Real.sqrt 13) := by
  intro i
  have hsqrt_pos : 0 < Real.sqrt 13 := by positivity
  have hsqrt_ne : Real.sqrt 13 ≠ 0 := ne_of_gt hsqrt_pos
  have hsqrt_sq : (Real.sqrt 13) ^ 2 = (13 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)]
  rcases i with ⟨j, k⟩
  fin_cases j <;> fin_cases k
  all_goals
    change _ ∈ RectangleScore.rectangle (6 / Real.sqrt 13) (Real.sqrt 13)
    simp only [layeredSquareAxisRowShiftedCenter, layeredSquareAxisRowCenter,
      rationalOffsetLayeredRowsThreeTwoTenOffsets, RectangleScore.rectangle,
      Set.mem_prod, Set.mem_Icc, one_div]
    norm_num
    repeat' constructor
    all_goals
      try positivity
      try
        field_simp [hsqrt_ne]
        nlinarith [hsqrt_sq, hsqrt_pos]

/--
Eleventh displayed example in Corollary `cor:rational-offset-layered-rows`.

This is the `(2, 3, 3, 2)` profile with direction `(3, 2) / sqrt 13`, offsets
`(0, -1/3, 1/3, 1)`, and translated bounding box
`6/sqrt 13` by `sqrt 13`.
-/
theorem rationalOffsetLayeredRowsThreeTwoTen_openUnitSquares_construction :
    let c : ℝ := 3 / Real.sqrt 13
    let s : ℝ := 2 / Real.sqrt 13
    let x0 : ℝ := -3 / Real.sqrt 13
    (∀ i : Σ row : Fin 4, Fin (rationalOffsetLayeredRowsTenLengths row),
      layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsTenLengths
          rationalOffsetLayeredRowsThreeTwoTenOffsets c s x0 0 i ∈
        RectangleScore.rectangle (6 / Real.sqrt 13) (Real.sqrt 13)) ∧
    c ^ 2 + s ^ 2 = 1 ∧
    Pairwise
      (fun i j : Σ row : Fin 4, Fin (rationalOffsetLayeredRowsTenLengths row) =>
        Disjoint
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsTenLengths
              rationalOffsetLayeredRowsThreeTwoTenOffsets c s x0 0 i) c s)
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsTenLengths
              rationalOffsetLayeredRowsThreeTwoTenOffsets c s x0 0 j) c s)) ∧
    Fintype.card (Σ row : Fin 4, Fin (rationalOffsetLayeredRowsTenLengths row)) = 10 := by
  intro c s x0
  have hsqrt_pos : 0 < Real.sqrt 13 := by positivity
  have hsqrt_ne : Real.sqrt 13 ≠ 0 := ne_of_gt hsqrt_pos
  have hsqrt_sq : (Real.sqrt 13) ^ 2 = (13 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)]
  have hcircle : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    field_simp [hsqrt_ne]
    nlinarith [hsqrt_sq]
  have hbase :=
    layeredSquareAxisRows_openUnitSquares_construction
      rationalOffsetLayeredRowsTenLengths rationalOffsetLayeredRowsThreeTwoTenOffsets
      (c := c) (s := s) (x0 := x0) (y0 := 0)
      (W := 6 / Real.sqrt 13) (H := Real.sqrt 13) hcircle
      rationalOffsetLayeredRowsThreeTwoTenCenter_mem_rectangle
  rcases hbase with ⟨hmem, hunit, hdisj, hcard_sum⟩
  refine ⟨hmem, hunit, hdisj, ?_⟩
  rw [hcard_sum]
  simp [Fin.sum_univ_succ, rationalOffsetLayeredRowsTenLengths]

theorem rationalOffsetLayeredRowsFiveFourTenCenter_mem_rectangle :
    ∀ i : Σ row : Fin 4, Fin (rationalOffsetLayeredRowsTenLengths row),
      layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsTenLengths
          rationalOffsetLayeredRowsFiveFourTenOffsets
          (5 / Real.sqrt 41) (4 / Real.sqrt 41)
          (-5 / Real.sqrt 41) 0 i ∈
        RectangleScore.rectangle (10 / Real.sqrt 41) (123 / (5 * Real.sqrt 41)) := by
  intro i
  have hsqrt_pos : 0 < Real.sqrt 41 := by positivity
  have hsqrt_ne : Real.sqrt 41 ≠ 0 := ne_of_gt hsqrt_pos
  have hsqrt_sq : (Real.sqrt 41) ^ 2 = (41 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 41)]
  rcases i with ⟨j, k⟩
  fin_cases j <;> fin_cases k
  all_goals
    change _ ∈
      RectangleScore.rectangle (10 / Real.sqrt 41) (123 / (5 * Real.sqrt 41))
    simp only [layeredSquareAxisRowShiftedCenter, layeredSquareAxisRowCenter,
      rationalOffsetLayeredRowsFiveFourTenOffsets, RectangleScore.rectangle,
      Set.mem_prod, Set.mem_Icc, one_div]
    norm_num
    repeat' constructor
    all_goals
      try positivity
      try
        field_simp [hsqrt_ne]
        nlinarith [hsqrt_sq, hsqrt_pos]

/--
Twelfth displayed example in Corollary `cor:rational-offset-layered-rows`.

This is the `(2, 3, 3, 2)` profile with direction `(5, 4) / sqrt 41`, offsets
`(0, -1/5, 3/5, 7/5)`, and translated bounding box
`10/sqrt 41` by `123/(5*sqrt 41)`.
-/
theorem rationalOffsetLayeredRowsFiveFourTen_openUnitSquares_construction :
    let c : ℝ := 5 / Real.sqrt 41
    let s : ℝ := 4 / Real.sqrt 41
    let x0 : ℝ := -5 / Real.sqrt 41
    (∀ i : Σ row : Fin 4, Fin (rationalOffsetLayeredRowsTenLengths row),
      layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsTenLengths
          rationalOffsetLayeredRowsFiveFourTenOffsets c s x0 0 i ∈
        RectangleScore.rectangle (10 / Real.sqrt 41) (123 / (5 * Real.sqrt 41))) ∧
    c ^ 2 + s ^ 2 = 1 ∧
    Pairwise
      (fun i j : Σ row : Fin 4, Fin (rationalOffsetLayeredRowsTenLengths row) =>
        Disjoint
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsTenLengths
              rationalOffsetLayeredRowsFiveFourTenOffsets c s x0 0 i) c s)
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsTenLengths
              rationalOffsetLayeredRowsFiveFourTenOffsets c s x0 0 j) c s)) ∧
    Fintype.card (Σ row : Fin 4, Fin (rationalOffsetLayeredRowsTenLengths row)) = 10 := by
  intro c s x0
  have hsqrt_pos : 0 < Real.sqrt 41 := by positivity
  have hsqrt_ne : Real.sqrt 41 ≠ 0 := ne_of_gt hsqrt_pos
  have hsqrt_sq : (Real.sqrt 41) ^ 2 = (41 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 41)]
  have hcircle : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    field_simp [hsqrt_ne]
    nlinarith [hsqrt_sq]
  have hbase :=
    layeredSquareAxisRows_openUnitSquares_construction
      rationalOffsetLayeredRowsTenLengths rationalOffsetLayeredRowsFiveFourTenOffsets
      (c := c) (s := s) (x0 := x0) (y0 := 0)
      (W := 10 / Real.sqrt 41) (H := 123 / (5 * Real.sqrt 41)) hcircle
      rationalOffsetLayeredRowsFiveFourTenCenter_mem_rectangle
  rcases hbase with ⟨hmem, hunit, hdisj, hcard_sum⟩
  refine ⟨hmem, hunit, hdisj, ?_⟩
  rw [hcard_sum]
  simp [Fin.sum_univ_succ, rationalOffsetLayeredRowsTenLengths]

theorem rationalOffsetLayeredRowsFourThreeTenCenter_mem_rectangle :
    ∀ i : Σ row : Fin 4, Fin (rationalOffsetLayeredRowsTenLengths row),
      layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsTenLengths
          rationalOffsetLayeredRowsFourThreeTenOffsets
          (4 / 5) (3 / 5) (-(4 / 5)) 0 i ∈
        RectangleScore.rectangle (8 / 5) (15 / 4) := by
  intro i
  rcases i with ⟨j, k⟩
  fin_cases j <;> fin_cases k
  all_goals
    change _ ∈ RectangleScore.rectangle (8 / 5) (15 / 4)
    simp only [layeredSquareAxisRowShiftedCenter, layeredSquareAxisRowCenter,
      rationalOffsetLayeredRowsFourThreeTenOffsets, RectangleScore.rectangle,
      Set.mem_prod, Set.mem_Icc, one_div]
    norm_num

/--
Thirteenth displayed example in Corollary `cor:rational-offset-layered-rows`.

This is the `(2, 3, 3, 2)` profile with direction `(4, 3) / 5`, offsets
`(0, -1/4, 1/2, 5/4)`, and translated bounding box `8/5` by `15/4`.
-/
theorem rationalOffsetLayeredRowsFourThreeTen_openUnitSquares_construction :
    let c : ℝ := 4 / 5
    let s : ℝ := 3 / 5
    let x0 : ℝ := -(4 / 5)
    (∀ i : Σ row : Fin 4, Fin (rationalOffsetLayeredRowsTenLengths row),
      layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsTenLengths
          rationalOffsetLayeredRowsFourThreeTenOffsets c s x0 0 i ∈
        RectangleScore.rectangle (8 / 5) (15 / 4)) ∧
    c ^ 2 + s ^ 2 = 1 ∧
    Pairwise
      (fun i j : Σ row : Fin 4, Fin (rationalOffsetLayeredRowsTenLengths row) =>
        Disjoint
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsTenLengths
              rationalOffsetLayeredRowsFourThreeTenOffsets c s x0 0 i) c s)
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsTenLengths
              rationalOffsetLayeredRowsFourThreeTenOffsets c s x0 0 j) c s)) ∧
    Fintype.card (Σ row : Fin 4, Fin (rationalOffsetLayeredRowsTenLengths row)) = 10 := by
  intro c s x0
  have hcircle : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    norm_num
  have hbase :=
    layeredSquareAxisRows_openUnitSquares_construction
      rationalOffsetLayeredRowsTenLengths rationalOffsetLayeredRowsFourThreeTenOffsets
      (c := c) (s := s) (x0 := x0) (y0 := 0)
      (W := 8 / 5) (H := 15 / 4) hcircle
      rationalOffsetLayeredRowsFourThreeTenCenter_mem_rectangle
  rcases hbase with ⟨hmem, hunit, hdisj, hcard_sum⟩
  refine ⟨hmem, hunit, hdisj, ?_⟩
  rw [hcard_sum]
  simp [Fin.sum_univ_succ, rationalOffsetLayeredRowsTenLengths]

theorem rationalOffsetLayeredRowsTwoOneTwelveCenter_mem_rectangle :
    ∀ i : Σ row : Fin 4, Fin (rationalOffsetLayeredRowsTwelveLengths row),
      layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsTwelveLengths
          rationalOffsetLayeredRowsTwoOneTwelveOffsets
          (2 / Real.sqrt 5) (1 / Real.sqrt 5)
          (-4 / Real.sqrt 5) 0 i ∈
        RectangleScore.rectangle (6 / Real.sqrt 5) (13 / (2 * Real.sqrt 5)) := by
  intro i
  have hsqrt_pos : 0 < Real.sqrt 5 := by positivity
  have hsqrt_ne : Real.sqrt 5 ≠ 0 := ne_of_gt hsqrt_pos
  have hsqrt_sq : (Real.sqrt 5) ^ 2 = (5 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  rcases i with ⟨j, k⟩
  fin_cases j <;> fin_cases k
  all_goals
    change _ ∈ RectangleScore.rectangle (6 / Real.sqrt 5) (13 / (2 * Real.sqrt 5))
    simp only [layeredSquareAxisRowShiftedCenter, layeredSquareAxisRowCenter,
      rationalOffsetLayeredRowsTwoOneTwelveOffsets, RectangleScore.rectangle, Set.mem_prod,
      Set.mem_Icc, one_div]
    norm_num
    repeat' constructor
    all_goals
      try positivity
      try
        field_simp [hsqrt_ne]
        nlinarith [hsqrt_sq, hsqrt_pos]

/--
Fourteenth displayed example in Corollary `cor:rational-offset-layered-rows`.

This is the `(2, 4, 4, 2)` profile with direction `(2, 1) / sqrt 5`, offsets
`(0, -3/2, -1, -1/2)`, and translated bounding box
`6/sqrt 5` by `13/(2*sqrt 5)`.
-/
theorem rationalOffsetLayeredRowsTwoOneTwelve_openUnitSquares_construction :
    let c : ℝ := 2 / Real.sqrt 5
    let s : ℝ := 1 / Real.sqrt 5
    let x0 : ℝ := -4 / Real.sqrt 5
    (∀ i : Σ row : Fin 4, Fin (rationalOffsetLayeredRowsTwelveLengths row),
      layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsTwelveLengths
          rationalOffsetLayeredRowsTwoOneTwelveOffsets c s x0 0 i ∈
        RectangleScore.rectangle (6 / Real.sqrt 5) (13 / (2 * Real.sqrt 5))) ∧
    c ^ 2 + s ^ 2 = 1 ∧
    Pairwise
      (fun i j : Σ row : Fin 4, Fin (rationalOffsetLayeredRowsTwelveLengths row) =>
        Disjoint
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsTwelveLengths
              rationalOffsetLayeredRowsTwoOneTwelveOffsets c s x0 0 i) c s)
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsTwelveLengths
              rationalOffsetLayeredRowsTwoOneTwelveOffsets c s x0 0 j) c s)) ∧
    Fintype.card (Σ row : Fin 4, Fin (rationalOffsetLayeredRowsTwelveLengths row)) = 12 := by
  intro c s x0
  have hsqrt_pos : 0 < Real.sqrt 5 := by positivity
  have hsqrt_ne : Real.sqrt 5 ≠ 0 := ne_of_gt hsqrt_pos
  have hsqrt_sq : (Real.sqrt 5) ^ 2 = (5 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hcircle : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    field_simp [hsqrt_ne]
    nlinarith [hsqrt_sq]
  have hbase :=
    layeredSquareAxisRows_openUnitSquares_construction
      rationalOffsetLayeredRowsTwelveLengths rationalOffsetLayeredRowsTwoOneTwelveOffsets
      (c := c) (s := s) (x0 := x0) (y0 := 0)
      (W := 6 / Real.sqrt 5) (H := 13 / (2 * Real.sqrt 5)) hcircle
      rationalOffsetLayeredRowsTwoOneTwelveCenter_mem_rectangle
  rcases hbase with ⟨hmem, hunit, hdisj, hcard_sum⟩
  refine ⟨hmem, hunit, hdisj, ?_⟩
  rw [hcard_sum]
  simp [Fin.sum_univ_succ, rationalOffsetLayeredRowsTwelveLengths]

theorem rationalOffsetLayeredRowsFiveTwoTwelveCenter_mem_rectangle :
    ∀ i : Σ row : Fin 4, Fin (rationalOffsetLayeredRowsTwelveLengths row),
      layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsTwelveLengths
          rationalOffsetLayeredRowsFiveTwoTwelveOffsets
          (5 / Real.sqrt 29) (2 / Real.sqrt 29)
          (-10 / Real.sqrt 29) 0 i ∈
        RectangleScore.rectangle (15 / Real.sqrt 29) (77 / (5 * Real.sqrt 29)) := by
  intro i
  have hsqrt_pos : 0 < Real.sqrt 29 := by positivity
  have hsqrt_ne : Real.sqrt 29 ≠ 0 := ne_of_gt hsqrt_pos
  have hsqrt_sq : (Real.sqrt 29) ^ 2 = (29 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 29)]
  rcases i with ⟨j, k⟩
  fin_cases j <;> fin_cases k
  all_goals
    change _ ∈
      RectangleScore.rectangle (15 / Real.sqrt 29) (77 / (5 * Real.sqrt 29))
    simp only [layeredSquareAxisRowShiftedCenter, layeredSquareAxisRowCenter,
      rationalOffsetLayeredRowsFiveTwoTwelveOffsets, RectangleScore.rectangle, Set.mem_prod,
      Set.mem_Icc]
    norm_num
    repeat' constructor
    all_goals
      try positivity
      try
        field_simp [hsqrt_ne]
        nlinarith [hsqrt_sq, hsqrt_pos]

/--
Fifteenth displayed example in Corollary `cor:rational-offset-layered-rows`.

This is the `(2, 4, 4, 2)` profile with direction `(5, 2) / sqrt 29`, offsets
`(0, -8/5, -6/5, -4/5)`, and translated bounding box
`15/sqrt 29` by `77/(5*sqrt 29)`.
-/
theorem rationalOffsetLayeredRowsFiveTwoTwelve_openUnitSquares_construction :
    let c : ℝ := 5 / Real.sqrt 29
    let s : ℝ := 2 / Real.sqrt 29
    let x0 : ℝ := -10 / Real.sqrt 29
    (∀ i : Σ row : Fin 4, Fin (rationalOffsetLayeredRowsTwelveLengths row),
      layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsTwelveLengths
          rationalOffsetLayeredRowsFiveTwoTwelveOffsets c s x0 0 i ∈
        RectangleScore.rectangle (15 / Real.sqrt 29) (77 / (5 * Real.sqrt 29))) ∧
    c ^ 2 + s ^ 2 = 1 ∧
    Pairwise
      (fun i j : Σ row : Fin 4, Fin (rationalOffsetLayeredRowsTwelveLengths row) =>
        Disjoint
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsTwelveLengths
              rationalOffsetLayeredRowsFiveTwoTwelveOffsets c s x0 0 i) c s)
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsTwelveLengths
              rationalOffsetLayeredRowsFiveTwoTwelveOffsets c s x0 0 j) c s)) ∧
    Fintype.card (Σ row : Fin 4, Fin (rationalOffsetLayeredRowsTwelveLengths row)) = 12 := by
  intro c s x0
  have hsqrt_pos : 0 < Real.sqrt 29 := by positivity
  have hsqrt_ne : Real.sqrt 29 ≠ 0 := ne_of_gt hsqrt_pos
  have hsqrt_sq : (Real.sqrt 29) ^ 2 = (29 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 29)]
  have hcircle : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    field_simp [hsqrt_ne]
    nlinarith [hsqrt_sq]
  have hbase :=
    layeredSquareAxisRows_openUnitSquares_construction
      rationalOffsetLayeredRowsTwelveLengths rationalOffsetLayeredRowsFiveTwoTwelveOffsets
      (c := c) (s := s) (x0 := x0) (y0 := 0)
      (W := 15 / Real.sqrt 29) (H := 77 / (5 * Real.sqrt 29)) hcircle
      rationalOffsetLayeredRowsFiveTwoTwelveCenter_mem_rectangle
  rcases hbase with ⟨hmem, hunit, hdisj, hcard_sum⟩
  refine ⟨hmem, hunit, hdisj, ?_⟩
  rw [hcard_sum]
  simp [Fin.sum_univ_succ, rationalOffsetLayeredRowsTwelveLengths]

theorem rationalOffsetLayeredRowsOneOneSeventeenCenter_mem_rectangle :
    ∀ i : Σ row : Fin 5, Fin (rationalOffsetLayeredRowsSeventeenLengths row),
      layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsSeventeenLengths
          rationalOffsetLayeredRowsOneOneSeventeenOffsets
          (1 / Real.sqrt 2) (1 / Real.sqrt 2)
          (-(63 / (16 * Real.sqrt 2))) (-(1 / (16 * Real.sqrt 2))) i ∈
        RectangleScore.rectangle (79 / (16 * Real.sqrt 2)) (41 / (8 * Real.sqrt 2)) := by
  intro i
  have hsqrt_pos : 0 < Real.sqrt 2 := by positivity
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hsqrt_pos
  have hsqrt_sq : (Real.sqrt 2) ^ 2 = (2 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rcases i with ⟨j, k⟩
  fin_cases j <;> fin_cases k
  all_goals
    change _ ∈
      RectangleScore.rectangle (79 / (16 * Real.sqrt 2)) (41 / (8 * Real.sqrt 2))
    simp only [layeredSquareAxisRowShiftedCenter, layeredSquareAxisRowCenter,
      rationalOffsetLayeredRowsOneOneSeventeenOffsets, RectangleScore.rectangle,
      Set.mem_prod, Set.mem_Icc, one_div]
    norm_num
    repeat' constructor
    all_goals
      try positivity
      try
        field_simp [hsqrt_ne]
        nlinarith [hsqrt_sq, hsqrt_pos]

/--
Final displayed example in Corollary `cor:rational-offset-layered-rows`.

This is the additional direct finite certificate with profile `(2, 4, 5, 4, 2)`,
direction `(1, 1) / sqrt 2`, offsets
`(0, -17/16, -17/16, -15/16, 1/16)`, and translated bounding box
`79/(16*sqrt 2)` by `41/(8*sqrt 2)`.
-/
theorem rationalOffsetLayeredRowsOneOneSeventeen_openUnitSquares_construction :
    let c : ℝ := 1 / Real.sqrt 2
    let s : ℝ := 1 / Real.sqrt 2
    let x0 : ℝ := -(63 / (16 * Real.sqrt 2))
    let y0 : ℝ := -(1 / (16 * Real.sqrt 2))
    (∀ i : Σ row : Fin 5, Fin (rationalOffsetLayeredRowsSeventeenLengths row),
      layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsSeventeenLengths
          rationalOffsetLayeredRowsOneOneSeventeenOffsets c s x0 y0 i ∈
        RectangleScore.rectangle (79 / (16 * Real.sqrt 2)) (41 / (8 * Real.sqrt 2))) ∧
    c ^ 2 + s ^ 2 = 1 ∧
    Pairwise
      (fun i j : Σ row : Fin 5, Fin (rationalOffsetLayeredRowsSeventeenLengths row) =>
        Disjoint
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsSeventeenLengths
              rationalOffsetLayeredRowsOneOneSeventeenOffsets c s x0 y0 i) c s)
          (openUnitSquare
            (layeredSquareAxisRowShiftedCenter rationalOffsetLayeredRowsSeventeenLengths
              rationalOffsetLayeredRowsOneOneSeventeenOffsets c s x0 y0 j) c s)) ∧
    Fintype.card (Σ row : Fin 5, Fin (rationalOffsetLayeredRowsSeventeenLengths row)) = 17 := by
  intro c s x0 y0
  have hsqrt_pos : 0 < Real.sqrt 2 := by positivity
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hsqrt_pos
  have hsqrt_sq : (Real.sqrt 2) ^ 2 = (2 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hcircle : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    field_simp [hsqrt_ne]
    nlinarith [hsqrt_sq]
  have hbase :=
    layeredSquareAxisRows_openUnitSquares_construction
      rationalOffsetLayeredRowsSeventeenLengths rationalOffsetLayeredRowsOneOneSeventeenOffsets
      (c := c) (s := s) (x0 := x0) (y0 := y0)
      (W := 79 / (16 * Real.sqrt 2)) (H := 41 / (8 * Real.sqrt 2)) hcircle
      rationalOffsetLayeredRowsOneOneSeventeenCenter_mem_rectangle
  rcases hbase with ⟨hmem, hunit, hdisj, hcard_sum⟩
  refine ⟨hmem, hunit, hdisj, ?_⟩
  rw [hcard_sum]
  simp [Fin.sum_univ_succ, rationalOffsetLayeredRowsSeventeenLengths]

theorem alternating45Chain_card (n : ℕ) :
    Fintype.card (Fin n) = n := by
  simp

theorem alternating45ChainCenter_mem_rectangle
    {w h tau : ℝ} {n : ℕ}
    (hw0 : 0 ≤ w) (hh : ((n - 1 : ℕ) : ℝ) * tau ≤ h) (htau_nonneg : 0 ≤ tau) :
    ∀ i : Fin n,
      alternating45ChainCenter n w tau i ∈ RectangleScore.rectangle w h := by
  intro i
  have hheight_nonneg : 0 ≤ h := by
    have hleft_nonneg : 0 ≤ ((n - 1 : ℕ) : ℝ) * tau :=
      mul_nonneg (by positivity) htau_nonneg
    linarith
  have hi_le_pred_nat : i.val ≤ n - 1 := Nat.le_pred_of_lt i.isLt
  have hi_le_pred : (i.val : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast hi_le_pred_nat
  have hy_nonneg : 0 ≤ (i.val : ℝ) * tau :=
    mul_nonneg (by positivity) htau_nonneg
  have hy_le : (i.val : ℝ) * tau ≤ h := by
    have hstep : (i.val : ℝ) * tau ≤ ((n - 1 : ℕ) : ℝ) * tau :=
      mul_le_mul_of_nonneg_right hi_le_pred htau_nonneg
    exact le_trans hstep hh
  dsimp [alternating45ChainCenter]
  by_cases hi : i.val % 2 = 0
  · simp [hi, RectangleScore.rectangle, hw0, hy_nonneg, hy_le]
  · simp [hi, RectangleScore.rectangle, hw0, hy_nonneg, hy_le]

private theorem alternating45Chain_ordered_disjoint
    {w tau d : ℝ} {n : ℕ}
    (hd_nonneg : 0 ≤ d) (htau_nonneg : 0 ≤ tau) (htau_ge_d : d ≤ tau)
    (hdd : 2 * d * d = 1) (hsqrtd : Real.sqrt 2 * d = 1)
    (hwtau : Real.sqrt 2 ≤ w + tau)
    {i j : Fin n} (hij : i.val < j.val) :
    Disjoint
      (openUnitSquare (alternating45ChainCenter n w tau i) d d)
      (openUnitSquare (alternating45ChainCenter n w tau j) d d) := by
  have hdelta_one : (1 : ℝ) ≤ (j.val : ℝ) - (i.val : ℝ) := by
    have hsucc : i.val + 1 ≤ j.val := Nat.succ_le_iff.mpr hij
    have hsuccR : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
      exact_mod_cast hsucc
    linarith
  have hdelta_nonneg : 0 ≤ (j.val : ℝ) - (i.val : ℝ) := by linarith
  by_cases hsame : i.val % 2 = j.val % 2
  · have hdelta_two : (2 : ℝ) ≤ (j.val : ℝ) - (i.val : ℝ) :=
      two_le_natCast_sub_of_lt_of_mod_two_eq hij hsame
    apply disjoint_openUnitSquare_same_orientation_of_firstCoord_sep
    have hproj :
        ((alternating45ChainCenter n w tau j).1 -
              (alternating45ChainCenter n w tau i).1) * d
          + ((alternating45ChainCenter n w tau j).2 -
              (alternating45ChainCenter n w tau i).2) * d
          = ((j.val : ℝ) - (i.val : ℝ)) * tau * d := by
      by_cases hi : i.val % 2 = 0
      · have hj : j.val % 2 = 0 := by rwa [← hsame]
        dsimp [alternating45ChainCenter]
        rw [if_pos hj, if_pos hi]
        ring_nf
      · have hj : j.val % 2 ≠ 0 := by
          intro hj0
          exact hi (by rwa [hsame])
        dsimp [alternating45ChainCenter]
        rw [if_neg hj, if_neg hi]
        ring_nf
    rw [hproj]
    have hnonneg : 0 ≤ ((j.val : ℝ) - (i.val : ℝ)) * tau * d :=
      mul_nonneg (mul_nonneg hdelta_nonneg htau_nonneg) hd_nonneg
    rw [abs_of_nonneg hnonneg]
    have htwo_d_le : 2 * d ≤ ((j.val : ℝ) - (i.val : ℝ)) * tau :=
      mul_le_mul hdelta_two htau_ge_d hd_nonneg hdelta_nonneg
    have hprod : 2 * d * d ≤ ((j.val : ℝ) - (i.val : ℝ)) * tau * d :=
      mul_le_mul_of_nonneg_right htwo_d_le hd_nonneg
    linarith
  · by_cases hi : i.val % 2 = 0
    · have hj : j.val % 2 ≠ 0 := by
        intro hj0
        exact hsame (by rw [hi, hj0])
      apply disjoint_openUnitSquare_same_orientation_of_firstCoord_sep
      have hproj :
          ((alternating45ChainCenter n w tau j).1 -
                (alternating45ChainCenter n w tau i).1) * d
            + ((alternating45ChainCenter n w tau j).2 -
                (alternating45ChainCenter n w tau i).2) * d
            = (w + ((j.val : ℝ) - (i.val : ℝ)) * tau) * d := by
        dsimp [alternating45ChainCenter]
        rw [if_neg hj, if_pos hi]
        ring
      rw [hproj]
      have hdelta_tau : tau ≤ ((j.val : ℝ) - (i.val : ℝ)) * tau := by
        nlinarith
      have hbase : Real.sqrt 2 ≤ w + ((j.val : ℝ) - (i.val : ℝ)) * tau := by
        linarith
      have hsep : 1 ≤ (w + ((j.val : ℝ) - (i.val : ℝ)) * tau) * d := by
        calc
          1 = Real.sqrt 2 * d := hsqrtd.symm
          _ ≤ (w + ((j.val : ℝ) - (i.val : ℝ)) * tau) * d :=
            mul_le_mul_of_nonneg_right hbase hd_nonneg
      exact le_trans hsep (le_abs_self _)
    · have hj : j.val % 2 = 0 := by omega
      apply disjoint_openUnitSquare_same_orientation_of_secondCoord_sep
      have hproj :
          -((alternating45ChainCenter n w tau j).1 -
                (alternating45ChainCenter n w tau i).1) * d
            + ((alternating45ChainCenter n w tau j).2 -
                (alternating45ChainCenter n w tau i).2) * d
            = (w + ((j.val : ℝ) - (i.val : ℝ)) * tau) * d := by
        dsimp [alternating45ChainCenter]
        rw [if_pos hj, if_neg hi]
        ring
      rw [hproj]
      have hdelta_tau : tau ≤ ((j.val : ℝ) - (i.val : ℝ)) * tau := by
        nlinarith
      have hbase : Real.sqrt 2 ≤ w + ((j.val : ℝ) - (i.val : ℝ)) * tau := by
        linarith
      have hsep : 1 ≤ (w + ((j.val : ℝ) - (i.val : ℝ)) * tau) * d := by
        calc
          1 = Real.sqrt 2 * d := hsqrtd.symm
          _ ≤ (w + ((j.val : ℝ) - (i.val : ℝ)) * tau) * d :=
            mul_le_mul_of_nonneg_right hbase hd_nonneg
      exact le_trans hsep (le_abs_self _)

theorem alternating45Chain_pairwiseDisjoint
    {w tau d : ℝ} {n : ℕ}
    (hd_nonneg : 0 ≤ d) (htau_nonneg : 0 ≤ tau) (htau_ge_d : d ≤ tau)
    (hdd : 2 * d * d = 1) (hsqrtd : Real.sqrt 2 * d = 1)
    (hwtau : Real.sqrt 2 ≤ w + tau) :
    Pairwise
      (fun i j : Fin n =>
        Disjoint
          (openUnitSquare (alternating45ChainCenter n w tau i) d d)
          (openUnitSquare (alternating45ChainCenter n w tau j) d d)) := by
  intro i j hij
  by_cases hlt : i.val < j.val
  · exact alternating45Chain_ordered_disjoint
      hd_nonneg htau_nonneg htau_ge_d hdd hsqrtd hwtau hlt
  · have hgt : j.val < i.val := by
      have hle : j.val ≤ i.val := Nat.le_of_not_gt hlt
      exact lt_of_le_of_ne hle (by intro h; exact hij (Fin.ext h.symm))
    exact (alternating45Chain_ordered_disjoint
      hd_nonneg htau_nonneg htau_ge_d hdd hsqrtd hwtau hgt).symm

theorem alternating45Chain_openUnitSquares_construction
    {w h : ℝ} (n : ℕ) (hw0 : 0 ≤ w)
    (hh : ((n - 1 : ℕ) : ℝ) * alternating45Tau w ≤ h) :
    let tau : ℝ := alternating45Tau w
    let d : ℝ := Real.sqrt 2 / 2
    (∀ i : Fin n,
      alternating45ChainCenter n w tau i ∈ RectangleScore.rectangle w h) ∧
    d ^ 2 + d ^ 2 = 1 ∧
    Pairwise
      (fun i j : Fin n =>
        Disjoint
          (openUnitSquare (alternating45ChainCenter n w tau i) d d)
          (openUnitSquare (alternating45ChainCenter n w tau j) d d)) ∧
    Fintype.card (Fin n) = n := by
  intro tau d
  have hsqrt_sq : (Real.sqrt 2) ^ 2 = (2 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hd_nonneg : 0 ≤ d := by
    dsimp [d]
    positivity
  have hd_unit : d ^ 2 + d ^ 2 = 1 := by
    dsimp [d]
    nlinarith
  have hdd : 2 * d * d = 1 := by nlinarith
  have hsqrtd : Real.sqrt 2 * d = 1 := by
    dsimp [d]
    nlinarith
  have htau_def : tau = alternating45Tau w := rfl
  have htau_ge_d : d ≤ tau := by
    rw [htau_def]
    exact le_max_left _ _
  have htau_ge_sub : Real.sqrt 2 - w ≤ tau := by
    rw [htau_def]
    exact le_max_right _ _
  have htau_nonneg : 0 ≤ tau := le_trans hd_nonneg htau_ge_d
  have hwtau : Real.sqrt 2 ≤ w + tau := by linarith
  exact ⟨
    alternating45ChainCenter_mem_rectangle hw0 hh htau_nonneg,
    hd_unit,
    alternating45Chain_pairwiseDisjoint
      hd_nonneg htau_nonneg htau_ge_d hdd hsqrtd hwtau,
    alternating45Chain_card n⟩

theorem diagonalChain_card (n : ℕ) :
    Fintype.card (Fin (n + 1)) = n + 1 := by
  simp

theorem diagonalChainCenter_mem_rectangle
    {a b d : ℝ} {n : ℕ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hd0 : 0 < d) (hn : (n : ℝ) ≤ d) :
    ∀ i : Fin (n + 1),
      diagonalChainCenter n a b d i ∈ RectangleScore.rectangle a b := by
  intro i
  have hd_nonneg : 0 ≤ d := le_of_lt hd0
  have hi_le_n_nat : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
  have hi_le_n : (i.val : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hi_le_n_nat
  have hi_le_d : (i.val : ℝ) ≤ d := le_trans hi_le_n hn
  have hi_div_le_one : (i.val : ℝ) / d ≤ 1 := by
    rw [div_le_one hd0]
    exact hi_le_d
  have hi_div_nonneg : 0 ≤ (i.val : ℝ) / d :=
    div_nonneg (by positivity) hd_nonneg
  have hx_nonneg : 0 ≤ (i.val : ℝ) * a / d :=
    div_nonneg (mul_nonneg (by positivity) ha0) hd_nonneg
  have hy_nonneg : 0 ≤ (i.val : ℝ) * b / d :=
    div_nonneg (mul_nonneg (by positivity) hb0) hd_nonneg
  have hx_le : (i.val : ℝ) * a / d ≤ a := by
    calc
      (i.val : ℝ) * a / d = ((i.val : ℝ) / d) * a := by ring
      _ ≤ 1 * a := mul_le_mul_of_nonneg_right hi_div_le_one ha0
      _ = a := one_mul a
  have hy_le : (i.val : ℝ) * b / d ≤ b := by
    calc
      (i.val : ℝ) * b / d = ((i.val : ℝ) / d) * b := by ring
      _ ≤ 1 * b := mul_le_mul_of_nonneg_right hi_div_le_one hb0
      _ = b := one_mul b
  change ((i.val : ℝ) * a / d) ∈ Set.Icc (0 : ℝ) a ∧
    ((i.val : ℝ) * b / d) ∈ Set.Icc (0 : ℝ) b
  exact ⟨⟨hx_nonneg, hx_le⟩, ⟨hy_nonneg, hy_le⟩⟩

theorem diagonalChain_pairwiseDisjoint
    {a b d : ℝ} {n : ℕ}
    (hd0 : 0 < d) (hcircle : a ^ 2 + b ^ 2 = d ^ 2) :
    Pairwise
      (fun i j : Fin (n + 1) =>
        Disjoint
          (openUnitSquare (diagonalChainCenter n a b d i) (a / d) (b / d))
          (openUnitSquare (diagonalChainCenter n a b d j) (a / d) (b / d))) := by
  intro i j hij
  have hd_ne : d ≠ 0 := ne_of_gt hd0
  have hvals : j.val ≠ i.val := by
    intro h
    exact hij (Fin.ext h.symm)
  apply disjoint_openUnitSquare_same_orientation_of_firstCoord_sep
  have hcalc :
      ((diagonalChainCenter n a b d j).1 -
            (diagonalChainCenter n a b d i).1) * (a / d)
        + ((diagonalChainCenter n a b d j).2 -
            (diagonalChainCenter n a b d i).2) * (b / d)
        = (j.val : ℝ) - (i.val : ℝ) := by
    dsimp [diagonalChainCenter]
    field_simp [hd_ne]
    ring_nf
    nlinarith [hcircle]
  rw [hcalc]
  exact one_le_abs_natCast_sub_natCast_of_ne hvals

/--
Formal version of the diagonal-chain construction at the start of
`doc/chapters/lattice_constructions.tex`.

If the diagonal length is `d` and `n ≤ d`, then `n + 1` centers lie on the
diagonal segment of the `a × b` rectangle.  With side direction `(a / d, b / d)`,
the corresponding open unit-square interiors are pairwise disjoint.
-/
theorem diagonalChain_openUnitSquares_construction
    {a b d : ℝ} (n : ℕ)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hd0 : 0 < d)
    (hcircle : a ^ 2 + b ^ 2 = d ^ 2) (hn : (n : ℝ) ≤ d) :
    (∀ i : Fin (n + 1),
      diagonalChainCenter n a b d i ∈ RectangleScore.rectangle a b) ∧
    (a / d) ^ 2 + (b / d) ^ 2 = 1 ∧
    Pairwise
      (fun i j : Fin (n + 1) =>
        Disjoint
          (openUnitSquare (diagonalChainCenter n a b d i) (a / d) (b / d))
          (openUnitSquare (diagonalChainCenter n a b d j) (a / d) (b / d))) ∧
    Fintype.card (Fin (n + 1)) = n + 1 := by
  have hd_ne : d ≠ 0 := ne_of_gt hd0
  have hunit : (a / d) ^ 2 + (b / d) ^ 2 = 1 := by
    field_simp [hd_ne]
    nlinarith [hcircle]
  exact ⟨
    diagonalChainCenter_mem_rectangle ha0 hb0 hd0 hn,
    hunit,
    diagonalChain_pairwiseDisjoint hd0 hcircle,
    diagonalChain_card n⟩

/--
The side-midpoint three-center construction from the beginning of
`doc/chapters/lattice_constructions.tex`.

The centers are `(0, h / 2)`, `(r, 0)`, and `(r, h)`, all using a common
45-degree side direction.
-/
theorem sideMidpointThree_openUnitSquares_construction
    {r h : ℝ} (hr0 : 0 ≤ r)
    (hh : Real.sqrt 2 ≤ h) (hsum : Real.sqrt 2 ≤ r + h / 2) :
    let d : ℝ := Real.sqrt 2 / 2
    (((0, h / 2) : Point) ∈ RectangleScore.rectangle r h) ∧
    (((r, 0) : Point) ∈ RectangleScore.rectangle r h) ∧
    (((r, h) : Point) ∈ RectangleScore.rectangle r h) ∧
    d ^ 2 + d ^ 2 = 1 ∧
    Disjoint (openUnitSquare ((0, h / 2) : Point) d d)
      (openUnitSquare ((r, 0) : Point) d d) ∧
    Disjoint (openUnitSquare ((0, h / 2) : Point) d d)
      (openUnitSquare ((r, h) : Point) d d) ∧
    Disjoint (openUnitSquare ((r, 0) : Point) d d)
      (openUnitSquare ((r, h) : Point) d d) := by
  intro d
  have hsqrt_sq : (Real.sqrt 2) ^ 2 = (2 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hh0 : 0 ≤ h := le_trans (by positivity) hh
  have hd_nonneg : 0 ≤ d := by
    dsimp [d]
    positivity
  have hd_unit : d ^ 2 + d ^ 2 = 1 := by
    dsimp [d]
    nlinarith
  have hsqrtd : Real.sqrt 2 * d = 1 := by
    dsimp [d]
    nlinarith
  have hhalf_nonneg : 0 ≤ h / 2 := by positivity
  have hhalf_le : h / 2 ≤ h := by nlinarith [hh0]
  have hA : ((0, h / 2) : Point) ∈ RectangleScore.rectangle r h := by
    change (0 : ℝ) ∈ Set.Icc (0 : ℝ) r ∧ (h / 2 : ℝ) ∈ Set.Icc (0 : ℝ) h
    exact ⟨⟨by norm_num, hr0⟩, ⟨hhalf_nonneg, hhalf_le⟩⟩
  have hB : ((r, 0) : Point) ∈ RectangleScore.rectangle r h := by
    change r ∈ Set.Icc (0 : ℝ) r ∧ (0 : ℝ) ∈ Set.Icc (0 : ℝ) h
    exact ⟨⟨hr0, le_rfl⟩, ⟨by norm_num, hh0⟩⟩
  have hC : ((r, h) : Point) ∈ RectangleScore.rectangle r h := by
    change r ∈ Set.Icc (0 : ℝ) r ∧ h ∈ Set.Icc (0 : ℝ) h
    exact ⟨⟨hr0, le_rfl⟩, ⟨hh0, le_rfl⟩⟩
  have hsep_AB :
      1 ≤ |-(((r, 0) : Point).1 - ((0, h / 2) : Point).1) * d
          + (((r, 0) : Point).2 - ((0, h / 2) : Point).2) * d| := by
    have hproj :
        -(((r, 0) : Point).1 - ((0, h / 2) : Point).1) * d
            + (((r, 0) : Point).2 - ((0, h / 2) : Point).2) * d =
          -((r + h / 2) * d) := by
      ring
    rw [hproj, abs_neg]
    calc
      1 = Real.sqrt 2 * d := hsqrtd.symm
      _ ≤ (r + h / 2) * d := mul_le_mul_of_nonneg_right hsum hd_nonneg
      _ ≤ |(r + h / 2) * d| := le_abs_self _
  have hsep_AC :
      1 ≤ |(((r, h) : Point).1 - ((0, h / 2) : Point).1) * d
          + (((r, h) : Point).2 - ((0, h / 2) : Point).2) * d| := by
    have hproj :
        (((r, h) : Point).1 - ((0, h / 2) : Point).1) * d
            + (((r, h) : Point).2 - ((0, h / 2) : Point).2) * d =
          (r + h / 2) * d := by
      ring
    rw [hproj]
    calc
      1 = Real.sqrt 2 * d := hsqrtd.symm
      _ ≤ (r + h / 2) * d := mul_le_mul_of_nonneg_right hsum hd_nonneg
      _ ≤ |(r + h / 2) * d| := le_abs_self _
  have hsep_BC :
      1 ≤ |(((r, h) : Point).1 - ((r, 0) : Point).1) * d
          + (((r, h) : Point).2 - ((r, 0) : Point).2) * d| := by
    have hproj :
        (((r, h) : Point).1 - ((r, 0) : Point).1) * d
            + (((r, h) : Point).2 - ((r, 0) : Point).2) * d =
          h * d := by
      ring
    rw [hproj]
    calc
      1 = Real.sqrt 2 * d := hsqrtd.symm
      _ ≤ h * d := mul_le_mul_of_nonneg_right hh hd_nonneg
      _ ≤ |h * d| := le_abs_self _
  exact ⟨hA, hB, hC, hd_unit,
    disjoint_openUnitSquare_same_orientation_of_secondCoord_sep
      (p := ((0, h / 2) : Point)) (q := ((r, 0) : Point))
      (c := d) (s := d) hsep_AB,
    disjoint_openUnitSquare_same_orientation_of_firstCoord_sep
      (p := ((0, h / 2) : Point)) (q := ((r, h) : Point))
      (c := d) (s := d) hsep_AC,
    disjoint_openUnitSquare_same_orientation_of_firstCoord_sep
      (p := ((r, 0) : Point)) (q := ((r, h) : Point))
      (c := d) (s := d) hsep_BC⟩

/--
Centers for Proposition `prop:rectangular-sheared-grid`, with `R + 1` rows and
`Q + 1` columns.  This is the TeX construction with `r = R + 1` and
`q = Q + 1`.
-/
noncomputable def rectangularShearedGridCenter (R Q : ℕ) (gamma s : ℝ) :
    Fin (R + 1) × Fin (Q + 1) → Point :=
  fun p => ((p.1.val : ℝ) * gamma + (p.2.val : ℝ) / s,
    (p.1.val : ℝ) * s)

theorem rectangularShearedGrid_card (R Q : ℕ) :
    Fintype.card (Fin (R + 1) × Fin (Q + 1)) = (R + 1) * (Q + 1) := by
  simp

theorem rectangularShearedGridCenter_mem_rectangle
    {gamma s : ℝ} {R Q : ℕ}
    (hgamma_nonneg : 0 ≤ gamma) (hs0 : 0 < s) :
    ∀ i : Fin (R + 1) × Fin (Q + 1),
      rectangularShearedGridCenter R Q gamma s i ∈
        RectangleScore.rectangle ((Q : ℝ) / s + (R : ℝ) * gamma) ((R : ℝ) * s) := by
  intro i
  have hs_nonneg : 0 ≤ s := le_of_lt hs0
  have hk_le_R_nat : i.1.val ≤ R := Nat.lt_succ_iff.mp i.1.isLt
  have hm_le_Q_nat : i.2.val ≤ Q := Nat.lt_succ_iff.mp i.2.isLt
  have hk_le_R : (i.1.val : ℝ) ≤ (R : ℝ) := by
    exact_mod_cast hk_le_R_nat
  have hm_le_Q : (i.2.val : ℝ) ≤ (Q : ℝ) := by
    exact_mod_cast hm_le_Q_nat
  have hk_gamma_le : (i.1.val : ℝ) * gamma ≤ (R : ℝ) * gamma :=
    mul_le_mul_of_nonneg_right hk_le_R hgamma_nonneg
  have hm_div_le : (i.2.val : ℝ) / s ≤ (Q : ℝ) / s :=
    div_le_div_of_nonneg_right hm_le_Q hs_nonneg
  have hk_s_le : (i.1.val : ℝ) * s ≤ (R : ℝ) * s :=
    mul_le_mul_of_nonneg_right hk_le_R hs_nonneg
  have hx_nonneg :
      0 ≤ (i.1.val : ℝ) * gamma + (i.2.val : ℝ) / s :=
    add_nonneg (mul_nonneg (by positivity) hgamma_nonneg)
      (div_nonneg (by positivity) hs_nonneg)
  have hy_nonneg : 0 ≤ (i.1.val : ℝ) * s :=
    mul_nonneg (by positivity) hs_nonneg
  change ((i.1.val : ℝ) * gamma + (i.2.val : ℝ) / s) ∈
      Set.Icc (0 : ℝ) ((Q : ℝ) / s + (R : ℝ) * gamma) ∧
    ((i.1.val : ℝ) * s) ∈ Set.Icc (0 : ℝ) ((R : ℝ) * s)
  exact ⟨⟨hx_nonneg, by linarith⟩, ⟨hy_nonneg, hk_s_le⟩⟩

theorem rectangularShearedGrid_pairwiseDisjoint
    {gamma s : ℝ} {R Q : ℕ}
    (hs0 : 0 < s) (hcircle : gamma ^ 2 + s ^ 2 = 1) :
    Pairwise
      (fun i j : Fin (R + 1) × Fin (Q + 1) =>
        Disjoint
          (openUnitSquare (rectangularShearedGridCenter R Q gamma s i) gamma s)
          (openUnitSquare (rectangularShearedGridCenter R Q gamma s j) gamma s)) := by
  intro i j hij
  have hne : s ≠ 0 := ne_of_gt hs0
  by_cases hcol : i.2.val = j.2.val
  · have hrow : j.1.val ≠ i.1.val := by
      intro h
      apply hij
      exact Prod.ext (Fin.ext h.symm) (Fin.ext hcol)
    apply disjoint_openUnitSquare_same_orientation_of_firstCoord_sep
    have hcolR : (j.2.val : ℝ) = (i.2.val : ℝ) := by
      exact_mod_cast hcol.symm
    have hcalc :
        ((rectangularShearedGridCenter R Q gamma s j).1 -
              (rectangularShearedGridCenter R Q gamma s i).1) * gamma
          + ((rectangularShearedGridCenter R Q gamma s j).2 -
              (rectangularShearedGridCenter R Q gamma s i).2) * s
          = (j.1.val : ℝ) - (i.1.val : ℝ) := by
      calc
        ((rectangularShearedGridCenter R Q gamma s j).1 -
              (rectangularShearedGridCenter R Q gamma s i).1) * gamma
          + ((rectangularShearedGridCenter R Q gamma s j).2 -
              (rectangularShearedGridCenter R Q gamma s i).2) * s
            = ((j.1.val : ℝ) - (i.1.val : ℝ)) * (gamma ^ 2 + s ^ 2) := by
              dsimp [rectangularShearedGridCenter]
              rw [hcolR]
              ring
        _ = (j.1.val : ℝ) - (i.1.val : ℝ) := by rw [hcircle, mul_one]
    rw [hcalc]
    exact one_le_abs_natCast_sub_natCast_of_ne hrow
  · have hcol_ne : i.2.val ≠ j.2.val := hcol
    apply disjoint_openUnitSquare_same_orientation_of_secondCoord_sep
    have hcalc :
        -((rectangularShearedGridCenter R Q gamma s j).1 -
              (rectangularShearedGridCenter R Q gamma s i).1) * s
          + ((rectangularShearedGridCenter R Q gamma s j).2 -
              (rectangularShearedGridCenter R Q gamma s i).2) * gamma
          = (i.2.val : ℝ) - (j.2.val : ℝ) := by
      dsimp [rectangularShearedGridCenter]
      field_simp [hne]
      ring
    rw [hcalc]
    exact one_le_abs_natCast_sub_natCast_of_ne hcol_ne

/--
Formal version of Proposition `prop:rectangular-sheared-grid`, stated with
`R + 1` rows and `Q + 1` columns.

For `0 < s ≤ 1`, the centers lie in a rectangle of width
`Q / s + R * sqrt (1 - s ^ 2)` and height `R * s`, all use the common side
direction `(sqrt (1 - s ^ 2), s)`, and the corresponding open unit-square
interiors are pairwise disjoint.
-/
theorem rectangularShearedGrid_openUnitSquares_construction
    (R Q : ℕ) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    let gamma : ℝ := Real.sqrt (1 - s ^ 2)
    (∀ i : Fin (R + 1) × Fin (Q + 1),
      rectangularShearedGridCenter R Q gamma s i ∈
        RectangleScore.rectangle ((Q : ℝ) / s + (R : ℝ) * gamma) ((R : ℝ) * s)) ∧
    gamma ^ 2 + s ^ 2 = 1 ∧
    Pairwise
      (fun i j : Fin (R + 1) × Fin (Q + 1) =>
        Disjoint
          (openUnitSquare (rectangularShearedGridCenter R Q gamma s i) gamma s)
          (openUnitSquare (rectangularShearedGridCenter R Q gamma s j) gamma s)) ∧
    Fintype.card (Fin (R + 1) × Fin (Q + 1)) = (R + 1) * (Q + 1) := by
  intro gamma
  have hs_nonneg : 0 ≤ s := le_of_lt hs0
  have hrad : 0 ≤ 1 - s ^ 2 := by
    have hsq : s ^ 2 ≤ (1 : ℝ) ^ 2 :=
      (sq_le_sq₀ hs_nonneg (by norm_num)).2 hs1
    nlinarith
  have hgamma_def : gamma = Real.sqrt (1 - s ^ 2) := rfl
  have hgamma_nonneg : 0 ≤ gamma := by
    rw [hgamma_def]
    positivity
  have hcircle : gamma ^ 2 + s ^ 2 = 1 := by
    rw [hgamma_def, Real.sq_sqrt hrad]
    ring
  exact ⟨
    rectangularShearedGridCenter_mem_rectangle hgamma_nonneg hs0,
    hcircle,
    rectangularShearedGrid_pairwiseDisjoint hs0 hcircle,
    rectangularShearedGrid_card R Q⟩

/--
The side-interchanged version of `rectangularShearedGridCenter`, used for the
wide-strip exact-band lower constructions.
-/
noncomputable def swappedRectangularShearedGridCenter (R Q : ℕ) (gamma s : ℝ) :
    Fin (R + 1) × Fin (Q + 1) → Point :=
  fun p => ((p.1.val : ℝ) * s,
    (p.1.val : ℝ) * gamma + (p.2.val : ℝ) / s)

theorem swappedRectangularShearedGridCenter_mem_rectangle
    {gamma s : ℝ} {R Q : ℕ}
    (hgamma_nonneg : 0 ≤ gamma) (hs0 : 0 < s) :
    ∀ i : Fin (R + 1) × Fin (Q + 1),
      swappedRectangularShearedGridCenter R Q gamma s i ∈
        RectangleScore.rectangle ((R : ℝ) * s) ((Q : ℝ) / s + (R : ℝ) * gamma) := by
  intro i
  have hs_nonneg : 0 ≤ s := le_of_lt hs0
  have hk_le_R_nat : i.1.val ≤ R := Nat.lt_succ_iff.mp i.1.isLt
  have hm_le_Q_nat : i.2.val ≤ Q := Nat.lt_succ_iff.mp i.2.isLt
  have hk_le_R : (i.1.val : ℝ) ≤ (R : ℝ) := by
    exact_mod_cast hk_le_R_nat
  have hm_le_Q : (i.2.val : ℝ) ≤ (Q : ℝ) := by
    exact_mod_cast hm_le_Q_nat
  have hk_s_le : (i.1.val : ℝ) * s ≤ (R : ℝ) * s :=
    mul_le_mul_of_nonneg_right hk_le_R hs_nonneg
  have hk_gamma_le : (i.1.val : ℝ) * gamma ≤ (R : ℝ) * gamma :=
    mul_le_mul_of_nonneg_right hk_le_R hgamma_nonneg
  have hm_div_le : (i.2.val : ℝ) / s ≤ (Q : ℝ) / s :=
    div_le_div_of_nonneg_right hm_le_Q hs_nonneg
  have hx_nonneg : 0 ≤ (i.1.val : ℝ) * s :=
    mul_nonneg (by positivity) hs_nonneg
  have hy_nonneg :
      0 ≤ (i.1.val : ℝ) * gamma + (i.2.val : ℝ) / s :=
    add_nonneg (mul_nonneg (by positivity) hgamma_nonneg)
      (div_nonneg (by positivity) hs_nonneg)
  change ((i.1.val : ℝ) * s) ∈ Set.Icc (0 : ℝ) ((R : ℝ) * s) ∧
    ((i.1.val : ℝ) * gamma + (i.2.val : ℝ) / s) ∈
      Set.Icc (0 : ℝ) ((Q : ℝ) / s + (R : ℝ) * gamma)
  exact ⟨⟨hx_nonneg, hk_s_le⟩, ⟨hy_nonneg, by linarith⟩⟩

theorem swappedRectangularShearedGrid_pairwiseDisjoint
    {gamma s : ℝ} {R Q : ℕ}
    (hs0 : 0 < s) (hcircle : gamma ^ 2 + s ^ 2 = 1) :
    Pairwise
      (fun i j : Fin (R + 1) × Fin (Q + 1) =>
        Disjoint
          (openUnitSquare (swappedRectangularShearedGridCenter R Q gamma s i) s gamma)
          (openUnitSquare (swappedRectangularShearedGridCenter R Q gamma s j) s gamma)) := by
  intro i j hij
  have hne : s ≠ 0 := ne_of_gt hs0
  by_cases hcol : i.2.val = j.2.val
  · have hrow : j.1.val ≠ i.1.val := by
      intro h
      apply hij
      exact Prod.ext (Fin.ext h.symm) (Fin.ext hcol)
    apply disjoint_openUnitSquare_same_orientation_of_firstCoord_sep
    have hcolR : (j.2.val : ℝ) = (i.2.val : ℝ) := by
      exact_mod_cast hcol.symm
    have hcalc :
        ((swappedRectangularShearedGridCenter R Q gamma s j).1 -
              (swappedRectangularShearedGridCenter R Q gamma s i).1) * s
          + ((swappedRectangularShearedGridCenter R Q gamma s j).2 -
              (swappedRectangularShearedGridCenter R Q gamma s i).2) * gamma
          = (j.1.val : ℝ) - (i.1.val : ℝ) := by
      calc
        ((swappedRectangularShearedGridCenter R Q gamma s j).1 -
              (swappedRectangularShearedGridCenter R Q gamma s i).1) * s
          + ((swappedRectangularShearedGridCenter R Q gamma s j).2 -
              (swappedRectangularShearedGridCenter R Q gamma s i).2) * gamma
            = ((j.1.val : ℝ) - (i.1.val : ℝ)) * (gamma ^ 2 + s ^ 2) := by
              dsimp [swappedRectangularShearedGridCenter]
              rw [hcolR]
              ring
        _ = (j.1.val : ℝ) - (i.1.val : ℝ) := by rw [hcircle, mul_one]
    rw [hcalc]
    exact one_le_abs_natCast_sub_natCast_of_ne hrow
  · have hcol_ne : i.2.val ≠ j.2.val := hcol
    apply disjoint_openUnitSquare_same_orientation_of_secondCoord_sep
    have hcalc :
        -((swappedRectangularShearedGridCenter R Q gamma s j).1 -
              (swappedRectangularShearedGridCenter R Q gamma s i).1) * gamma
          + ((swappedRectangularShearedGridCenter R Q gamma s j).2 -
              (swappedRectangularShearedGridCenter R Q gamma s i).2) * s
          = (j.2.val : ℝ) - (i.2.val : ℝ) := by
      dsimp [swappedRectangularShearedGridCenter]
      field_simp [hne]
      ring
    rw [hcalc]
    exact one_le_abs_natCast_sub_natCast_of_ne (by intro h; exact hcol_ne h.symm)

/--
Formal side-interchanged version of Proposition `prop:rectangular-sheared-grid`.

For `0 < s ≤ 1`, the centers lie in a rectangle of width `R * s` and height
`Q / s + R * sqrt (1 - s ^ 2)`, all using the common side direction
`(s, sqrt (1 - s ^ 2))`.
-/
theorem swappedRectangularShearedGrid_openUnitSquares_construction
    (R Q : ℕ) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    let gamma : ℝ := Real.sqrt (1 - s ^ 2)
    (∀ i : Fin (R + 1) × Fin (Q + 1),
      swappedRectangularShearedGridCenter R Q gamma s i ∈
        RectangleScore.rectangle ((R : ℝ) * s) ((Q : ℝ) / s + (R : ℝ) * gamma)) ∧
    s ^ 2 + gamma ^ 2 = 1 ∧
    Pairwise
      (fun i j : Fin (R + 1) × Fin (Q + 1) =>
        Disjoint
          (openUnitSquare (swappedRectangularShearedGridCenter R Q gamma s i) s gamma)
          (openUnitSquare (swappedRectangularShearedGridCenter R Q gamma s j) s gamma)) ∧
    Fintype.card (Fin (R + 1) × Fin (Q + 1)) = (R + 1) * (Q + 1) := by
  intro gamma
  have hs_nonneg : 0 ≤ s := le_of_lt hs0
  have hrad : 0 ≤ 1 - s ^ 2 := by
    have hsq : s ^ 2 ≤ (1 : ℝ) ^ 2 :=
      (sq_le_sq₀ hs_nonneg (by norm_num)).2 hs1
    nlinarith
  have hgamma_def : gamma = Real.sqrt (1 - s ^ 2) := rfl
  have hgamma_nonneg : 0 ≤ gamma := by
    rw [hgamma_def]
    positivity
  have hcircle_gamma : gamma ^ 2 + s ^ 2 = 1 := by
    rw [hgamma_def, Real.sq_sqrt hrad]
    ring
  have hcircle : s ^ 2 + gamma ^ 2 = 1 := by nlinarith
  exact ⟨
    swappedRectangularShearedGridCenter_mem_rectangle hgamma_nonneg hs0,
    hcircle,
    swappedRectangularShearedGrid_pairwiseDisjoint hs0 hcircle_gamma,
    rectangularShearedGrid_card R Q⟩

/-- The two-corner construction used for the `n = 2` lower threshold in
Corollary `cor:exact-wide-sheared-strip-bands`. -/
noncomputable def wideStripTwoCenter (w d : ℝ) : Fin 2 → Point
  | 0 => (0, 0)
  | 1 => (w, d)

theorem wideStripTwoCenter_mem_rectangle
    {w h d : ℝ} (hw0 : 0 ≤ w) (hd0 : 0 ≤ d) (hh : d ≤ h) :
    ∀ i : Fin 2, wideStripTwoCenter w d i ∈ RectangleScore.rectangle w h := by
  intro i
  fin_cases i
  · change (0 : ℝ) ∈ Set.Icc (0 : ℝ) w ∧ (0 : ℝ) ∈ Set.Icc (0 : ℝ) h
    exact ⟨⟨by norm_num, hw0⟩, ⟨by norm_num, le_trans hd0 hh⟩⟩
  · change w ∈ Set.Icc (0 : ℝ) w ∧ d ∈ Set.Icc (0 : ℝ) h
    exact ⟨⟨hw0, le_rfl⟩, ⟨hd0, hh⟩⟩

theorem wideStripTwo_pairwiseDisjoint
    {w d : ℝ} (hcircle : w ^ 2 + d ^ 2 = 1) :
    Pairwise
      (fun i j : Fin 2 =>
        Disjoint
          (openUnitSquare (wideStripTwoCenter w d i) w d)
          (openUnitSquare (wideStripTwoCenter w d j) w d)) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · apply disjoint_openUnitSquare_same_orientation_of_firstCoord_sep
    have hsep : 1 ≤ |w * w + d * d| := by
      rw [show w * w + d * d = 1 by simpa [pow_two] using hcircle]
      norm_num
    simpa [wideStripTwoCenter] using hsep
  · apply disjoint_openUnitSquare_same_orientation_of_firstCoord_sep
    have hsep : 1 ≤ |(-w) * w + (-d) * d| := by
      rw [show (-w) * w + (-d) * d = -1 by nlinarith [hcircle]]
      norm_num
    simpa [wideStripTwoCenter] using hsep
  · exact False.elim (hij rfl)

/--
The two-center lower construction in Corollary
`cor:exact-wide-sheared-strip-bands`.

For `0 < w ≤ 1`, two unit-square interiors fit with centers at opposite
corners of the `w × sqrt (1 - w ^ 2)` center rectangle, using the line between
the centers as a square axis.
-/
theorem wideStripTwo_openUnitSquares_construction
    {w h : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1)
    (hh : Real.sqrt (1 - w ^ 2) ≤ h) :
    let d : ℝ := Real.sqrt (1 - w ^ 2)
    (∀ i : Fin 2, wideStripTwoCenter w d i ∈ RectangleScore.rectangle w h) ∧
    w ^ 2 + d ^ 2 = 1 ∧
    Pairwise
      (fun i j : Fin 2 =>
        Disjoint
          (openUnitSquare (wideStripTwoCenter w d i) w d)
          (openUnitSquare (wideStripTwoCenter w d j) w d)) ∧
    Fintype.card (Fin 2) = 2 := by
  intro d
  subst d
  have hw_nonneg : 0 ≤ w := le_of_lt hw0
  have hrad : 0 ≤ 1 - w ^ 2 := by
    have hsq : w ^ 2 ≤ (1 : ℝ) ^ 2 :=
      (sq_le_sq₀ hw_nonneg (by norm_num)).2 hw1
    nlinarith
  have hd_nonneg : 0 ≤ Real.sqrt (1 - w ^ 2) := Real.sqrt_nonneg _
  have hcircle : w ^ 2 + (Real.sqrt (1 - w ^ 2)) ^ 2 = 1 := by
    rw [Real.sq_sqrt hrad]
    ring
  exact ⟨
    wideStripTwoCenter_mem_rectangle hw_nonneg hd_nonneg hh,
    hcircle,
    wideStripTwo_pairwiseDisjoint hcircle,
    by simp⟩

private theorem rectangle_mem_of_le
    {W H a b : ℝ} {p : Point} (hW : W ≤ a) (hH : H ≤ b)
    (hp : p ∈ RectangleScore.rectangle W H) :
    p ∈ RectangleScore.rectangle a b := by
  rcases (by simpa [RectangleScore.rectangle] using hp) with ⟨hlo, hhi⟩
  simpa [RectangleScore.rectangle] using
    ⟨hlo, ⟨le_trans hhi.1 hW, le_trans hhi.2 hH⟩⟩

theorem wideStripEven_openUnitSquares_construction
    (r : ℕ) {w h : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1)
    (hh : (r : ℝ) / w + Real.sqrt (1 - w ^ 2) ≤ h) :
    let d : ℝ := Real.sqrt (1 - w ^ 2)
    (∀ i : Fin 2 × Fin (r + 1),
      swappedRectangularShearedGridCenter 1 r d w i ∈ RectangleScore.rectangle w h) ∧
    w ^ 2 + d ^ 2 = 1 ∧
    Pairwise
      (fun i j : Fin 2 × Fin (r + 1) =>
        Disjoint
          (openUnitSquare (swappedRectangularShearedGridCenter 1 r d w i) w d)
          (openUnitSquare (swappedRectangularShearedGridCenter 1 r d w j) w d)) ∧
    Fintype.card (Fin 2 × Fin (r + 1)) = 2 * r + 2 := by
  intro d
  subst d
  have hbase := swappedRectangularShearedGrid_openUnitSquares_construction
    1 r (s := w) hw0 hw1
  rcases hbase with ⟨hmem, hunit, hdisj, _hcard⟩
  refine ⟨?_, hunit, hdisj, ?_⟩
  · intro i
    have hW : ((1 : ℕ) : ℝ) * w ≤ w := by norm_num
    have hH : (r : ℝ) / w + ((1 : ℕ) : ℝ) * Real.sqrt (1 - w ^ 2) ≤ h := by
      simpa using hh
    exact rectangle_mem_of_le hW hH (by simpa using hmem i)
  · simp
    omega

/--
Algebraic summation step in the upper-bound half of
Corollary `cor:exact-wide-sheared-strip-bands`, for an even number of gaps.

If each disjoint adjacent pair of gaps has total at least `2 * d + c`, then
the whole block of `2 * r` gaps has span at least `2 * r * d + r * c`.
-/
theorem wideStripOddGapSumLower
    (r : ℕ) {d c : ℝ} (g : ℕ → ℝ)
    (hpair : ∀ i < r, 2 * d + c ≤ g (2 * i) + g (2 * i + 1)) :
    ((2 * r : ℕ) : ℝ) * d + (r : ℝ) * c ≤
      Finset.sum (Finset.range (2 * r)) g := by
  induction r with
  | zero =>
      simp
  | succ r ih =>
      have hpair_init :
          ∀ i < r, 2 * d + c ≤ g (2 * i) + g (2 * i + 1) := by
        intro i hi
        exact hpair i (Nat.lt_trans hi (Nat.lt_succ_self r))
      have hinit := ih hpair_init
      have hlast : 2 * d + c ≤ g (2 * r) + g (2 * r + 1) := by
        exact hpair r (Nat.lt_succ_self r)
      have hsum :
          Finset.sum (Finset.range (2 * (r + 1))) g =
            Finset.sum (Finset.range (2 * r)) g + g (2 * r) + g (2 * r + 1) := by
        have htwo : 2 * (r + 1) = 2 * r + 2 := by omega
        rw [htwo, Finset.sum_range_succ, Finset.sum_range_succ]
      calc
        ((2 * (r + 1) : ℕ) : ℝ) * d + ((r + 1 : ℕ) : ℝ) * c =
            (((2 * r : ℕ) : ℝ) * d + (r : ℝ) * c) + (2 * d + c) := by
          norm_num
          ring
        _ ≤ Finset.sum (Finset.range (2 * r)) g +
            (g (2 * r) + g (2 * r + 1)) := by
          nlinarith
        _ = Finset.sum (Finset.range (2 * (r + 1))) g := by
          rw [hsum]
          ring

/--
Algebraic summation step in the upper-bound half of
Corollary `cor:exact-wide-sheared-strip-bands`, for an odd number of gaps.

It applies the paired bound to the first `2 * r` gaps and uses one extra
single-gap lower bound for the final gap.
-/
theorem wideStripEvenGapSumLower
    (r : ℕ) {d c : ℝ} (g : ℕ → ℝ)
    (hlast : d ≤ g (2 * r))
    (hpair : ∀ i < r, 2 * d + c ≤ g (2 * i) + g (2 * i + 1)) :
    ((2 * r + 1 : ℕ) : ℝ) * d + (r : ℝ) * c ≤
      Finset.sum (Finset.range (2 * r + 1)) g := by
  have hpaired := wideStripOddGapSumLower r g hpair
  have hsum :
      Finset.sum (Finset.range (2 * r + 1)) g =
        Finset.sum (Finset.range (2 * r)) g + g (2 * r) := by
    rw [Finset.sum_range_succ]
  calc
    ((2 * r + 1 : ℕ) : ℝ) * d + (r : ℝ) * c =
        (((2 * r : ℕ) : ℝ) * d + (r : ℝ) * c) + d := by
      norm_num
      ring
    _ ≤ Finset.sum (Finset.range (2 * r)) g + g (2 * r) := by
      nlinarith
    _ = Finset.sum (Finset.range (2 * r + 1)) g := by
      rw [hsum]

/--
Parity simplification for the odd-cardinality thresholds in Corollary
`cor:exact-wide-sheared-strip-bands`.
-/
theorem wideStripOddGapThreshold_simplify
    (r : ℕ) {w d : ℝ} (hw : w ≠ 0) :
    ((2 * r : ℕ) : ℝ) * d + (r : ℝ) * (1 / w - 2 * d) = (r : ℝ) / w := by
  field_simp [hw]
  norm_num [Nat.cast_mul]
  ring

/--
Parity simplification for the even-cardinality thresholds in Corollary
`cor:exact-wide-sheared-strip-bands`.
-/
theorem wideStripEvenGapThreshold_simplify
    (r : ℕ) {w d : ℝ} (hw : w ≠ 0) :
    ((2 * r + 1 : ℕ) : ℝ) * d + (r : ℝ) * (1 / w - 2 * d) =
      (r : ℝ) / w + d := by
  field_simp [hw]
  norm_num [Nat.cast_add, Nat.cast_mul]
  ring

/--
Threshold-form algebraic summation for the odd-cardinality bands in
Corollary `cor:exact-wide-sheared-strip-bands`.

If the `2 * r` gaps can be paired so that each pair has total at least
`1 / w`, then their total is at least the threshold `r / w`.
-/
theorem wideStripOddGapThresholdLower
    (r : ℕ) {w d : ℝ} (hw : w ≠ 0) (g : ℕ → ℝ)
    (hpair : ∀ i < r, 1 / w ≤ g (2 * i) + g (2 * i + 1)) :
    (r : ℝ) / w ≤ Finset.sum (Finset.range (2 * r)) g := by
  have hpair' :
      ∀ i < r, 2 * d + (1 / w - 2 * d) ≤ g (2 * i) + g (2 * i + 1) := by
    intro i hi
    have htarget : 2 * d + (1 / w - 2 * d) = 1 / w := by ring
    simpa [htarget] using hpair i hi
  have hsum :=
    wideStripOddGapSumLower (r := r) (d := d) (c := 1 / w - 2 * d) g hpair'
  have hsimp := wideStripOddGapThreshold_simplify (r := r) (d := d) hw
  calc
    (r : ℝ) / w =
        ((2 * r : ℕ) : ℝ) * d + (r : ℝ) * (1 / w - 2 * d) := hsimp.symm
    _ ≤ Finset.sum (Finset.range (2 * r)) g := hsum

/--
Threshold-form algebraic summation for the even-cardinality bands in
Corollary `cor:exact-wide-sheared-strip-bands`.

If the first `2 * r` gaps can be paired with total at least `1 / w`, and the
last gap is at least `d`, then the total of `2 * r + 1` gaps is at least
`r / w + d`.
-/
theorem wideStripEvenGapThresholdLower
    (r : ℕ) {w d : ℝ} (hw : w ≠ 0) (g : ℕ → ℝ)
    (hlast : d ≤ g (2 * r))
    (hpair : ∀ i < r, 1 / w ≤ g (2 * i) + g (2 * i + 1)) :
    (r : ℝ) / w + d ≤ Finset.sum (Finset.range (2 * r + 1)) g := by
  have hpair' :
      ∀ i < r, 2 * d + (1 / w - 2 * d) ≤ g (2 * i) + g (2 * i + 1) := by
    intro i hi
    have htarget : 2 * d + (1 / w - 2 * d) = 1 / w := by ring
    simpa [htarget] using hpair i hi
  have hsum :=
    wideStripEvenGapSumLower (r := r) (d := d) (c := 1 / w - 2 * d) g hlast hpair'
  have hsimp := wideStripEvenGapThreshold_simplify (r := r) (d := d) hw
  calc
    (r : ℝ) / w + d =
        ((2 * r + 1 : ℕ) : ℝ) * d + (r : ℝ) * (1 / w - 2 * d) := hsimp.symm
    _ ≤ Finset.sum (Finset.range (2 * r + 1)) g := hsum

/--
Contradiction form of the odd-cardinality upper-bound summation in
Corollary `cor:exact-wide-sheared-strip-bands`.

If the total span of `2 * r` gaps is below `r / w`, the paired lower bounds
forbid that many gaps.
-/
theorem wideStripOddGapThresholdContradiction
    (r : ℕ) {w h d : ℝ} (hw : w ≠ 0) (g : ℕ → ℝ)
    (hsum_le : Finset.sum (Finset.range (2 * r)) g ≤ h)
    (hpair : ∀ i < r, 1 / w ≤ g (2 * i) + g (2 * i + 1))
    (hh : h < (r : ℝ) / w) :
    False := by
  have hlow : (r : ℝ) / w ≤ Finset.sum (Finset.range (2 * r)) g :=
    wideStripOddGapThresholdLower (r := r) (w := w) (d := d) hw g hpair
  linarith

/--
Contradiction form of the even-cardinality upper-bound summation in
Corollary `cor:exact-wide-sheared-strip-bands`.

If the total span of `2 * r + 1` gaps is below `r / w + d`, the paired lower
bounds plus the final single-gap lower bound forbid that many gaps.
-/
theorem wideStripEvenGapThresholdContradiction
    (r : ℕ) {w h d : ℝ} (hw : w ≠ 0) (g : ℕ → ℝ)
    (hsum_le : Finset.sum (Finset.range (2 * r + 1)) g ≤ h)
    (hlast : d ≤ g (2 * r))
    (hpair : ∀ i < r, 1 / w ≤ g (2 * i) + g (2 * i + 1))
    (hh : h < (r : ℝ) / w + d) :
    False := by
  have hlow : (r : ℝ) / w + d ≤ Finset.sum (Finset.range (2 * r + 1)) g :=
    wideStripEvenGapThresholdLower (r := r) (w := w) (d := d) hw g hlast hpair
  linarith

/--
Formal version of Corollary `prop:four-square-sheared-grid`.

For `0 < h ≤ 1`, the `2 × 2` rectangular sheared grid fits in any rectangle
whose other side is at least `1 / h + sqrt (1 - h ^ 2)`.
-/
theorem fourSquareShearedGrid_openUnitSquares_construction
    {a h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1)
    (ha : 1 / h + Real.sqrt (1 - h ^ 2) ≤ a) :
    let gamma : ℝ := Real.sqrt (1 - h ^ 2)
    (∀ i : Fin 2 × Fin 2,
      rectangularShearedGridCenter 1 1 gamma h i ∈ RectangleScore.rectangle a h) ∧
    gamma ^ 2 + h ^ 2 = 1 ∧
    Pairwise
      (fun i j : Fin 2 × Fin 2 =>
        Disjoint
          (openUnitSquare (rectangularShearedGridCenter 1 1 gamma h i) gamma h)
          (openUnitSquare (rectangularShearedGridCenter 1 1 gamma h j) gamma h)) ∧
    Fintype.card (Fin 2 × Fin 2) = 4 := by
  intro gamma
  subst gamma
  have hbase := rectangularShearedGrid_openUnitSquares_construction 1 1 (s := h) hh0 hh1
  rcases hbase with ⟨hmem, hunit, hdisj, _hcard⟩
  refine ⟨?_, hunit, hdisj, ?_⟩
  · intro i
    have hW : ((1 : ℕ) : ℝ) / h + ((1 : ℕ) : ℝ) * Real.sqrt (1 - h ^ 2) ≤ a := by
      simpa using ha
    have hH : ((1 : ℕ) : ℝ) * h ≤ h := by norm_num
    exact rectangle_mem_of_le hW hH (by simpa using hmem i)
  · simp

/--
Formal version of Corollary `prop:six-square-sheared-grid`.

For `0 < h ≤ 2`, the `3 × 2` rectangular sheared grid fits in any rectangle
whose other side is at least `2 / h + sqrt (4 - h ^ 2)`.
-/
theorem sixSquareShearedGrid_openUnitSquares_construction
    {a h : ℝ} (hh0 : 0 < h) (hh2 : h ≤ 2)
    (ha : 2 / h + Real.sqrt (4 - h ^ 2) ≤ a) :
    let s : ℝ := h / 2
    let gamma : ℝ := Real.sqrt (1 - s ^ 2)
    (∀ i : Fin 3 × Fin 2,
      rectangularShearedGridCenter 2 1 gamma s i ∈ RectangleScore.rectangle a h) ∧
    gamma ^ 2 + s ^ 2 = 1 ∧
    Pairwise
      (fun i j : Fin 3 × Fin 2 =>
        Disjoint
          (openUnitSquare (rectangularShearedGridCenter 2 1 gamma s i) gamma s)
          (openUnitSquare (rectangularShearedGridCenter 2 1 gamma s j) gamma s)) ∧
    Fintype.card (Fin 3 × Fin 2) = 6 := by
  intro s gamma
  subst s
  subst gamma
  have hs0 : 0 < h / 2 := by positivity
  have hs1 : h / 2 ≤ 1 := by nlinarith
  have hsq_le_four : h ^ 2 ≤ 4 := by
    have hmul : h * h ≤ h * 2 := mul_le_mul_of_nonneg_left hh2 (le_of_lt hh0)
    nlinarith
  have hrad : 0 ≤ 1 - (h / 2) ^ 2 := by nlinarith
  have hrad4 : 0 ≤ 4 - h ^ 2 := by nlinarith
  have hsqrt :
      2 * Real.sqrt (1 - (h / 2) ^ 2) = Real.sqrt (4 - h ^ 2) := by
    have hleft_nonneg : 0 ≤ 2 * Real.sqrt (1 - (h / 2) ^ 2) := by positivity
    have hright_nonneg : 0 ≤ Real.sqrt (4 - h ^ 2) := by positivity
    apply (sq_eq_sq₀ hleft_nonneg hright_nonneg).mp
    rw [mul_pow, Real.sq_sqrt hrad, Real.sq_sqrt hrad4]
    ring
  have hinv : (1 : ℝ) / (h / 2) = 2 / h := by
    field_simp [ne_of_gt hh0]
  have hbase :=
    rectangularShearedGrid_openUnitSquares_construction 2 1 (s := h / 2) hs0 hs1
  rcases hbase with ⟨hmem, hunit, hdisj, _hcard⟩
  refine ⟨?_, hunit, hdisj, ?_⟩
  · intro i
    have hW :
        ((1 : ℕ) : ℝ) / (h / 2)
            + ((2 : ℕ) : ℝ) * Real.sqrt (1 - (h / 2) ^ 2) ≤ a := by
      calc
        ((1 : ℕ) : ℝ) / (h / 2)
              + ((2 : ℕ) : ℝ) * Real.sqrt (1 - (h / 2) ^ 2)
            = 2 / h + Real.sqrt (4 - h ^ 2) := by
              norm_num
              exact hsqrt
        _ ≤ a := ha
    have hH : ((2 : ℕ) : ℝ) * (h / 2) ≤ h := by nlinarith
    exact rectangle_mem_of_le hW hH (by simpa using hmem i)
  · simp

private lemma twoColumnOddChain_left_left_disjoint
    {w s : ℝ} {r : ℕ} (hw0 : 0 < w)
    {k l : Fin (r + 1)} (hkl : k ≠ l) :
    Disjoint
      (openUnitSquare (twoColumnOddChainCenter r w s (Sum.inl k)) w s)
      (openUnitSquare (twoColumnOddChainCenter r w s (Sum.inl l)) w s) := by
  have hne : w ≠ 0 := ne_of_gt hw0
  have hvals : l.val ≠ k.val := by
    intro h
    exact hkl (Fin.ext h.symm)
  apply disjoint_openUnitSquare_same_orientation_of_secondCoord_sep
  have hcalc :
      -((twoColumnOddChainCenter r w s (Sum.inl l)).1 -
            (twoColumnOddChainCenter r w s (Sum.inl k)).1) * s
        + ((twoColumnOddChainCenter r w s (Sum.inl l)).2 -
            (twoColumnOddChainCenter r w s (Sum.inl k)).2) * w
        = (l.val : ℝ) - (k.val : ℝ) := by
    dsimp [twoColumnOddChainCenter]
    field_simp [hne]
    ring
  rw [hcalc]
  exact one_le_abs_natCast_sub_natCast_of_ne hvals

private lemma twoColumnOddChain_right_right_disjoint
    {w s : ℝ} {r : ℕ} (hw0 : 0 < w)
    {k l : Fin r} (hkl : k ≠ l) :
    Disjoint
      (openUnitSquare (twoColumnOddChainCenter r w s (Sum.inr k)) w s)
      (openUnitSquare (twoColumnOddChainCenter r w s (Sum.inr l)) w s) := by
  have hne : w ≠ 0 := ne_of_gt hw0
  have hvals : l.val ≠ k.val := by
    intro h
    exact hkl (Fin.ext h.symm)
  apply disjoint_openUnitSquare_same_orientation_of_secondCoord_sep
  have hcalc :
      -((twoColumnOddChainCenter r w s (Sum.inr l)).1 -
            (twoColumnOddChainCenter r w s (Sum.inr k)).1) * s
        + ((twoColumnOddChainCenter r w s (Sum.inr l)).2 -
            (twoColumnOddChainCenter r w s (Sum.inr k)).2) * w
        = (l.val : ℝ) - (k.val : ℝ) := by
    dsimp [twoColumnOddChainCenter]
    field_simp [hne]
    ring
  rw [hcalc]
  exact one_le_abs_natCast_sub_natCast_of_ne hvals

private lemma twoColumnOddChain_left_right_disjoint
    {w s : ℝ} {r : ℕ}
    (hw0 : 0 < w) (hs_nonneg : 0 ≤ s) (hcircle : w ^ 2 + s ^ 2 = 1)
    (k : Fin (r + 1)) (l : Fin r) :
    Disjoint
      (openUnitSquare (twoColumnOddChainCenter r w s (Sum.inl k)) w s)
      (openUnitSquare (twoColumnOddChainCenter r w s (Sum.inr l)) w s) := by
  have hne : w ≠ 0 := ne_of_gt hw0
  by_cases hle : k.val ≤ l.val
  · have hdiff_nonneg : 0 ≤ (l.val : ℝ) - (k.val : ℝ) := by
      exact sub_nonneg.mpr (by exact_mod_cast hle)
    have hterm_nonneg :
        0 ≤ ((l.val : ℝ) - (k.val : ℝ)) * s / w := by
      exact div_nonneg (mul_nonneg hdiff_nonneg hs_nonneg) (le_of_lt hw0)
    apply disjoint_openUnitSquare_same_orientation_of_firstCoord_sep
    have hcalc :
        ((twoColumnOddChainCenter r w s (Sum.inr l)).1 -
              (twoColumnOddChainCenter r w s (Sum.inl k)).1) * w
          + ((twoColumnOddChainCenter r w s (Sum.inr l)).2 -
              (twoColumnOddChainCenter r w s (Sum.inl k)).2) * s
          = 1 + ((l.val : ℝ) - (k.val : ℝ)) * s / w := by
      calc
        ((twoColumnOddChainCenter r w s (Sum.inr l)).1 -
              (twoColumnOddChainCenter r w s (Sum.inl k)).1) * w
          + ((twoColumnOddChainCenter r w s (Sum.inr l)).2 -
              (twoColumnOddChainCenter r w s (Sum.inl k)).2) * s
            = w ^ 2 + s ^ 2 + ((l.val : ℝ) - (k.val : ℝ)) * s / w := by
              dsimp [twoColumnOddChainCenter]
              field_simp [hne]
              ring
        _ = 1 + ((l.val : ℝ) - (k.val : ℝ)) * s / w := by rw [hcircle]
    rw [hcalc]
    exact le_trans (by linarith : (1 : ℝ) ≤
      1 + ((l.val : ℝ) - (k.val : ℝ)) * s / w)
      (le_abs_self _)
  · have hlt : l.val < k.val := Nat.lt_of_not_ge hle
    have hvals : l.val ≠ k.val := ne_of_lt hlt
    apply disjoint_openUnitSquare_same_orientation_of_secondCoord_sep
    have hcalc :
        -((twoColumnOddChainCenter r w s (Sum.inr l)).1 -
              (twoColumnOddChainCenter r w s (Sum.inl k)).1) * s
          + ((twoColumnOddChainCenter r w s (Sum.inr l)).2 -
              (twoColumnOddChainCenter r w s (Sum.inl k)).2) * w
          = (l.val : ℝ) - (k.val : ℝ) := by
      dsimp [twoColumnOddChainCenter]
      field_simp [hne]
      ring
    rw [hcalc]
    exact one_le_abs_natCast_sub_natCast_of_ne hvals

theorem twoColumnOddChain_pairwiseDisjoint
    {w s : ℝ} {r : ℕ}
    (hw0 : 0 < w) (hs_nonneg : 0 ≤ s) (hcircle : w ^ 2 + s ^ 2 = 1) :
    Pairwise
      (fun i j : Fin (r + 1) ⊕ Fin r =>
        Disjoint
          (openUnitSquare (twoColumnOddChainCenter r w s i) w s)
          (openUnitSquare (twoColumnOddChainCenter r w s j) w s)) := by
  intro i j hij
  cases i with
  | inl k =>
      cases j with
      | inl l =>
          exact twoColumnOddChain_left_left_disjoint hw0
            (by intro hkl; exact hij (by simp [hkl]))
      | inr l =>
          exact twoColumnOddChain_left_right_disjoint hw0 hs_nonneg hcircle k l
  | inr k =>
      cases j with
      | inl l =>
          exact (twoColumnOddChain_left_right_disjoint hw0 hs_nonneg hcircle l k).symm
      | inr l =>
          exact twoColumnOddChain_right_right_disjoint hw0
            (by intro hkl; exact hij (by simp [hkl]))

/--
Formal version of Proposition `prop:two-column-odd-chain`.

For `0 < w ≤ 1` and `h ≥ r / w`, these `2r + 1` centers lie in the
`w × h` center rectangle, all use the common side direction
`(w, sqrt (1 - w ^ 2))`, and the corresponding open unit-square interiors are
pairwise disjoint.
-/
theorem twoColumnOddChain_openUnitSquares_construction
    {w h : ℝ} (r : ℕ) (hw0 : 0 < w) (hw1 : w ≤ 1)
    (hh : (r : ℝ) / w ≤ h) :
    let s : ℝ := Real.sqrt (1 - w ^ 2)
    (∀ i : Fin (r + 1) ⊕ Fin r,
      twoColumnOddChainCenter r w s i ∈ RectangleScore.rectangle w h) ∧
    w ^ 2 + s ^ 2 = 1 ∧
    Pairwise
      (fun i j : Fin (r + 1) ⊕ Fin r =>
        Disjoint
          (openUnitSquare (twoColumnOddChainCenter r w s i) w s)
          (openUnitSquare (twoColumnOddChainCenter r w s j) w s)) ∧
    Fintype.card (Fin (r + 1) ⊕ Fin r) = 2 * r + 1 := by
  intro s
  have hw_nonneg : 0 ≤ w := le_of_lt hw0
  have hrad : 0 ≤ 1 - w ^ 2 := by
    have hsq : w ^ 2 ≤ (1 : ℝ) ^ 2 :=
      (sq_le_sq₀ hw_nonneg (by norm_num)).2 hw1
    nlinarith
  have hs_def : s = Real.sqrt (1 - w ^ 2) := rfl
  have hs_nonneg : 0 ≤ s := by
    rw [hs_def]
    positivity
  have hcircle : w ^ 2 + s ^ 2 = 1 := by
    rw [hs_def, Real.sq_sqrt hrad]
    ring
  have hs_le_one : s ≤ 1 := by
    rw [hs_def, Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 1)]
    nlinarith [sq_nonneg w]
  have hs_le_inv : s ≤ 1 / w := by
    have hmul : s * w ≤ (1 : ℝ) * 1 :=
      mul_le_mul hs_le_one hw1 hw_nonneg (by norm_num)
    rw [le_div_iff₀ hw0]
    nlinarith
  exact ⟨
    twoColumnOddChainCenter_mem_rectangle hw0 hh hs_nonneg hs_le_inv,
    hcircle,
    twoColumnOddChain_pairwiseDisjoint hw0 hs_nonneg hcircle,
    twoColumnOddChain_card r⟩

/--
Centers for Proposition `prop:five-square-corner-center`: the four rectangle
corners and the rectangle center.
-/
noncomputable def cornerCenterFiveCenter (a b : ℝ) : Fin 5 → Point
  | 0 => (0, 0)
  | 1 => (a, 0)
  | 2 => (0, b)
  | 3 => (a, b)
  | 4 => (a / 2, b / 2)

private lemma two_le_div_add_div_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 ≤ a / b + b / a := by
  have hab_pos : 0 < a * b := mul_pos ha hb
  have hsq : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
    nlinarith [sq_nonneg (a - b)]
  have hmul :
      2 * (a * b) ≤ (a / b + b / a) * (a * b) := by
    calc
      2 * (a * b) ≤ a ^ 2 + b ^ 2 := hsq
      _ = (a / b + b / a) * (a * b) := by
        field_simp [ne_of_gt ha, ne_of_gt hb]
  calc
    2 = (2 * (a * b)) / (a * b) := by
      field_simp [ne_of_gt hab_pos]
    _ ≤ ((a / b + b / a) * (a * b)) / (a * b) :=
      div_le_div_of_nonneg_right hmul (le_of_lt hab_pos)
    _ = a / b + b / a := by
      field_simp [ne_of_gt hab_pos]

theorem cornerCenterFiveCenter_mem_rectangle
    {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) :
    ∀ i : Fin 5, cornerCenterFiveCenter a b i ∈ RectangleScore.rectangle a b := by
  intro i
  fin_cases i
  · change (0 : ℝ) ∈ Set.Icc (0 : ℝ) a ∧ (0 : ℝ) ∈ Set.Icc (0 : ℝ) b
    exact ⟨⟨by norm_num, ha0⟩, ⟨by norm_num, hb0⟩⟩
  · change a ∈ Set.Icc (0 : ℝ) a ∧ (0 : ℝ) ∈ Set.Icc (0 : ℝ) b
    exact ⟨⟨ha0, le_rfl⟩, ⟨by norm_num, hb0⟩⟩
  · change (0 : ℝ) ∈ Set.Icc (0 : ℝ) a ∧ b ∈ Set.Icc (0 : ℝ) b
    exact ⟨⟨by norm_num, ha0⟩, ⟨hb0, le_rfl⟩⟩
  · change a ∈ Set.Icc (0 : ℝ) a ∧ b ∈ Set.Icc (0 : ℝ) b
    exact ⟨⟨ha0, le_rfl⟩, ⟨hb0, le_rfl⟩⟩
  · change (a / 2) ∈ Set.Icc (0 : ℝ) a ∧ (b / 2) ∈ Set.Icc (0 : ℝ) b
    exact ⟨⟨by positivity, by nlinarith⟩, ⟨by positivity, by nlinarith⟩⟩

/--
Formal version of Proposition `prop:five-square-corner-center`.

If `(1 / a)^2 + (1 / b)^2 ≤ 1`, the four corners and center of the `a × b`
rectangle support five pairwise-disjoint open unit squares in the common
orientation `(1 / a, sqrt (1 - (1 / a)^2))`.
-/
theorem cornerCenterFive_openUnitSquares_construction
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : (1 / a) ^ 2 + (1 / b) ^ 2 ≤ 1) :
    let c : ℝ := 1 / a
    let s : ℝ := Real.sqrt (1 - (1 / a) ^ 2)
    (∀ i : Fin 5,
      cornerCenterFiveCenter a b i ∈ RectangleScore.rectangle a b) ∧
    c ^ 2 + s ^ 2 = 1 ∧
    Pairwise
      (fun i j : Fin 5 =>
        Disjoint
          (openUnitSquare (cornerCenterFiveCenter a b i) c s)
          (openUnitSquare (cornerCenterFiveCenter a b j) c s)) ∧
    Fintype.card (Fin 5) = 5 := by
  intro c s
  have ha_nonneg : 0 ≤ a := le_of_lt ha
  have hb_nonneg : 0 ≤ b := le_of_lt hb
  have hrad : 0 ≤ 1 - (1 / a) ^ 2 := by
    have hinvb_sq_nonneg : 0 ≤ (1 / b) ^ 2 := sq_nonneg _
    nlinarith
  have hs_nonneg : 0 ≤ s := by
    dsimp [s]
    positivity
  have hcircle : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    rw [Real.sq_sqrt hrad]
    ring
  have hinvb_nonneg : 0 ≤ 1 / b := by positivity
  have hs_ge_invb : 1 / b ≤ s := by
    apply (sq_le_sq₀ hinvb_nonneg hs_nonneg).mp
    dsimp [s]
    rw [Real.sq_sqrt hrad]
    nlinarith
  have hbs : 1 ≤ b * s := by
    rw [div_le_iff₀ hb] at hs_ge_invb
    nlinarith
  have ham : 2 ≤ a / b + b / a := two_le_div_add_div_of_pos ha hb
  have has : a / b ≤ a * s := by
    calc
      a / b = a * (1 / b) := by ring
      _ ≤ a * s := mul_le_mul_of_nonneg_left hs_ge_invb ha_nonneg
  have hcross : 2 ≤ a * s + b / a := by
    nlinarith
  have h01 :
      Disjoint (openUnitSquare (cornerCenterFiveCenter a b 0) c s)
        (openUnitSquare (cornerCenterFiveCenter a b 1) c s) := by
    apply disjoint_openUnitSquare_same_orientation_of_firstCoord_sep
    have hproj :
        ((cornerCenterFiveCenter a b 1).1 - (cornerCenterFiveCenter a b 0).1) * c
          + ((cornerCenterFiveCenter a b 1).2 - (cornerCenterFiveCenter a b 0).2) * s
          = 1 := by
      dsimp [cornerCenterFiveCenter, c]
      field_simp [ne_of_gt ha]
      ring
    rw [hproj]
    norm_num
  have h02 :
      Disjoint (openUnitSquare (cornerCenterFiveCenter a b 0) c s)
        (openUnitSquare (cornerCenterFiveCenter a b 2) c s) := by
    apply disjoint_openUnitSquare_same_orientation_of_firstCoord_sep
    have hproj :
        ((cornerCenterFiveCenter a b 2).1 - (cornerCenterFiveCenter a b 0).1) * c
          + ((cornerCenterFiveCenter a b 2).2 - (cornerCenterFiveCenter a b 0).2) * s
          = b * s := by
      dsimp [cornerCenterFiveCenter]
      ring
    rw [hproj]
    exact le_trans hbs (le_abs_self _)
  have h03 :
      Disjoint (openUnitSquare (cornerCenterFiveCenter a b 0) c s)
        (openUnitSquare (cornerCenterFiveCenter a b 3) c s) := by
    apply disjoint_openUnitSquare_same_orientation_of_firstCoord_sep
    have hproj :
        ((cornerCenterFiveCenter a b 3).1 - (cornerCenterFiveCenter a b 0).1) * c
          + ((cornerCenterFiveCenter a b 3).2 - (cornerCenterFiveCenter a b 0).2) * s
          = 1 + b * s := by
      dsimp [cornerCenterFiveCenter, c]
      field_simp [ne_of_gt ha]
      ring
    rw [hproj]
    exact le_trans (by linarith : (1 : ℝ) ≤ 1 + b * s) (le_abs_self _)
  have h04 :
      Disjoint (openUnitSquare (cornerCenterFiveCenter a b 0) c s)
        (openUnitSquare (cornerCenterFiveCenter a b 4) c s) := by
    apply disjoint_openUnitSquare_same_orientation_of_firstCoord_sep
    have hproj :
        ((cornerCenterFiveCenter a b 4).1 - (cornerCenterFiveCenter a b 0).1) * c
          + ((cornerCenterFiveCenter a b 4).2 - (cornerCenterFiveCenter a b 0).2) * s
          = (1 + b * s) / 2 := by
      dsimp [cornerCenterFiveCenter, c]
      field_simp [ne_of_gt ha]
      ring
    rw [hproj]
    exact le_trans (by nlinarith : (1 : ℝ) ≤ (1 + b * s) / 2) (le_abs_self _)
  have h12 :
      Disjoint (openUnitSquare (cornerCenterFiveCenter a b 1) c s)
        (openUnitSquare (cornerCenterFiveCenter a b 2) c s) := by
    apply disjoint_openUnitSquare_same_orientation_of_secondCoord_sep
    have hproj :
        -((cornerCenterFiveCenter a b 2).1 - (cornerCenterFiveCenter a b 1).1) * s
          + ((cornerCenterFiveCenter a b 2).2 - (cornerCenterFiveCenter a b 1).2) * c
          = a * s + b / a := by
      dsimp [cornerCenterFiveCenter, c]
      ring
    rw [hproj]
    exact le_trans (by linarith : (1 : ℝ) ≤ a * s + b / a) (le_abs_self _)
  have h13 :
      Disjoint (openUnitSquare (cornerCenterFiveCenter a b 1) c s)
        (openUnitSquare (cornerCenterFiveCenter a b 3) c s) := by
    apply disjoint_openUnitSquare_same_orientation_of_firstCoord_sep
    have hproj :
        ((cornerCenterFiveCenter a b 3).1 - (cornerCenterFiveCenter a b 1).1) * c
          + ((cornerCenterFiveCenter a b 3).2 - (cornerCenterFiveCenter a b 1).2) * s
          = b * s := by
      dsimp [cornerCenterFiveCenter]
      ring
    rw [hproj]
    exact le_trans hbs (le_abs_self _)
  have h14 :
      Disjoint (openUnitSquare (cornerCenterFiveCenter a b 1) c s)
        (openUnitSquare (cornerCenterFiveCenter a b 4) c s) := by
    apply disjoint_openUnitSquare_same_orientation_of_secondCoord_sep
    have hproj :
        -((cornerCenterFiveCenter a b 4).1 - (cornerCenterFiveCenter a b 1).1) * s
          + ((cornerCenterFiveCenter a b 4).2 - (cornerCenterFiveCenter a b 1).2) * c
          = (a * s + b / a) / 2 := by
      dsimp [cornerCenterFiveCenter, c]
      ring
    rw [hproj]
    exact le_trans (by nlinarith : (1 : ℝ) ≤ (a * s + b / a) / 2) (le_abs_self _)
  have h23 :
      Disjoint (openUnitSquare (cornerCenterFiveCenter a b 2) c s)
        (openUnitSquare (cornerCenterFiveCenter a b 3) c s) := by
    apply disjoint_openUnitSquare_same_orientation_of_firstCoord_sep
    have hproj :
        ((cornerCenterFiveCenter a b 3).1 - (cornerCenterFiveCenter a b 2).1) * c
          + ((cornerCenterFiveCenter a b 3).2 - (cornerCenterFiveCenter a b 2).2) * s
          = 1 := by
      dsimp [cornerCenterFiveCenter, c]
      field_simp [ne_of_gt ha]
      ring
    rw [hproj]
    norm_num
  have h24 :
      Disjoint (openUnitSquare (cornerCenterFiveCenter a b 2) c s)
        (openUnitSquare (cornerCenterFiveCenter a b 4) c s) := by
    apply disjoint_openUnitSquare_same_orientation_of_secondCoord_sep
    have hproj :
        -((cornerCenterFiveCenter a b 4).1 - (cornerCenterFiveCenter a b 2).1) * s
          + ((cornerCenterFiveCenter a b 4).2 - (cornerCenterFiveCenter a b 2).2) * c
          = -((a * s + b / a) / 2) := by
      dsimp [cornerCenterFiveCenter, c]
      ring
    rw [hproj, abs_neg]
    exact le_trans (by nlinarith : (1 : ℝ) ≤ (a * s + b / a) / 2) (le_abs_self _)
  have h34 :
      Disjoint (openUnitSquare (cornerCenterFiveCenter a b 3) c s)
        (openUnitSquare (cornerCenterFiveCenter a b 4) c s) := by
    apply disjoint_openUnitSquare_same_orientation_of_firstCoord_sep
    have hproj :
        ((cornerCenterFiveCenter a b 4).1 - (cornerCenterFiveCenter a b 3).1) * c
          + ((cornerCenterFiveCenter a b 4).2 - (cornerCenterFiveCenter a b 3).2) * s
          = -((1 + b * s) / 2) := by
      dsimp [cornerCenterFiveCenter, c]
      field_simp [ne_of_gt ha]
      ring
    rw [hproj, abs_neg]
    exact le_trans (by nlinarith : (1 : ℝ) ≤ (1 + b * s) / 2) (le_abs_self _)
  have hpair :
      Pairwise
        (fun i j : Fin 5 =>
          Disjoint
            (openUnitSquare (cornerCenterFiveCenter a b i) c s)
            (openUnitSquare (cornerCenterFiveCenter a b j) c s)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact h01
    · exact h02
    · exact h03
    · exact h04
    · exact h01.symm
    · exact False.elim (hij rfl)
    · exact h12
    · exact h13
    · exact h14
    · exact h02.symm
    · exact h12.symm
    · exact False.elim (hij rfl)
    · exact h23
    · exact h24
    · exact h03.symm
    · exact h13.symm
    · exact h23.symm
    · exact False.elim (hij rfl)
    · exact h34
    · exact h04.symm
    · exact h14.symm
    · exact h24.symm
    · exact h34.symm
    · exact False.elim (hij rfl)
  exact ⟨cornerCenterFiveCenter_mem_rectangle ha_nonneg hb_nonneg, hcircle, hpair, by simp⟩

/--
Centers for Proposition `prop:tiled-corner-center`: all grid vertices together
with all cell centers of an `m × n` rectangular tiling whose tile dimensions are
`A × B`.
-/
noncomputable def tiledCornerCenterCenter (m n : ℕ) (A B : ℝ) :
    (Fin (m + 1) × Fin (n + 1)) ⊕ (Fin m × Fin n) → Point
  | Sum.inl p => ((p.1.val : ℝ) * A, (p.2.val : ℝ) * B)
  | Sum.inr p => (((p.1.val : ℝ) + 1 / 2) * A, ((p.2.val : ℝ) + 1 / 2) * B)

private lemma one_le_abs_mul_of_one_le_abs_of_one_le
    {x y : ℝ} (hx : 1 ≤ |x|) (hy : 1 ≤ y) :
    1 ≤ |x * y| := by
  have hy0 : 0 ≤ y := by linarith
  rw [abs_mul, abs_of_nonneg hy0]
  calc
    1 = (1 : ℝ) * 1 := by norm_num
    _ ≤ |x| * y := mul_le_mul hx hy (by norm_num) (abs_nonneg x)

private lemma one_le_natCast_sub_natCast_of_lt {m n : ℕ} (h : m < n) :
    (1 : ℝ) ≤ (n : ℝ) - (m : ℝ) := by
  have hsucc : m + 1 ≤ n := Nat.succ_le_iff.mpr h
  have hsuccR : (m : ℝ) + 1 ≤ (n : ℝ) := by
    exact_mod_cast hsucc
  linarith

private lemma tiledCornerCenter_lattice_step_disjoint
    {A B c s : ℝ}
    (hAc : A * c = 1) (hBs : 1 ≤ B * s)
    (hAs_nonneg : 0 ≤ A * s) (hBc_nonneg : 0 ≤ B * c)
    (hdiag : 2 ≤ A * s + B * c)
    {r₁ r₂ t₁ t₂ : ℕ} (hne : r₁ ≠ r₂ ∨ t₁ ≠ t₂) :
    Disjoint
      (openUnitSquare (((r₁ : ℝ) * A, (t₁ : ℝ) * B) : Point) c s)
      (openUnitSquare (((r₂ : ℝ) * A, (t₂ : ℝ) * B) : Point) c s) := by
  by_cases hr : r₁ = r₂
  · have ht : t₁ ≠ t₂ := by
      rcases hne with hr_ne | ht_ne
      · exact False.elim (hr_ne hr)
      · exact ht_ne
    apply disjoint_openUnitSquare_same_orientation_of_firstCoord_sep
    have hproj :
        ((((r₂ : ℝ) * A, (t₂ : ℝ) * B) : Point).1 -
              (((r₁ : ℝ) * A, (t₁ : ℝ) * B) : Point).1) * c
          + ((((r₂ : ℝ) * A, (t₂ : ℝ) * B) : Point).2 -
              (((r₁ : ℝ) * A, (t₁ : ℝ) * B) : Point).2) * s
          = ((t₂ : ℝ) - (t₁ : ℝ)) * (B * s) := by
      subst r₂
      ring
    rw [hproj]
    exact one_le_abs_mul_of_one_le_abs_of_one_le
      (one_le_abs_natCast_sub_natCast_of_ne (by intro h; exact ht h.symm)) hBs
  · by_cases ht : t₁ = t₂
    · apply disjoint_openUnitSquare_same_orientation_of_firstCoord_sep
      have hproj :
          ((((r₂ : ℝ) * A, (t₂ : ℝ) * B) : Point).1 -
                (((r₁ : ℝ) * A, (t₁ : ℝ) * B) : Point).1) * c
            + ((((r₂ : ℝ) * A, (t₂ : ℝ) * B) : Point).2 -
                (((r₁ : ℝ) * A, (t₁ : ℝ) * B) : Point).2) * s
            = (r₂ : ℝ) - (r₁ : ℝ) := by
        subst t₂
        calc
          ((((r₂ : ℝ) * A, (t₁ : ℝ) * B) : Point).1 -
                (((r₁ : ℝ) * A, (t₁ : ℝ) * B) : Point).1) * c
            + ((((r₂ : ℝ) * A, (t₁ : ℝ) * B) : Point).2 -
                (((r₁ : ℝ) * A, (t₁ : ℝ) * B) : Point).2) * s
              = ((r₂ : ℝ) - (r₁ : ℝ)) * (A * c) := by ring
          _ = (r₂ : ℝ) - (r₁ : ℝ) := by rw [hAc, mul_one]
      rw [hproj]
      exact one_le_abs_natCast_sub_natCast_of_ne (by intro h; exact hr h.symm)
    · rcases lt_or_gt_of_ne hr with hr_lt | hr_gt
      · rcases lt_or_gt_of_ne ht with ht_lt | ht_gt
        · apply disjoint_openUnitSquare_same_orientation_of_firstCoord_sep
          have hproj :
              ((((r₂ : ℝ) * A, (t₂ : ℝ) * B) : Point).1 -
                    (((r₁ : ℝ) * A, (t₁ : ℝ) * B) : Point).1) * c
                + ((((r₂ : ℝ) * A, (t₂ : ℝ) * B) : Point).2 -
                    (((r₁ : ℝ) * A, (t₁ : ℝ) * B) : Point).2) * s
                = ((r₂ : ℝ) - (r₁ : ℝ)) + ((t₂ : ℝ) - (t₁ : ℝ)) * (B * s) := by
            calc
              ((((r₂ : ℝ) * A, (t₂ : ℝ) * B) : Point).1 -
                    (((r₁ : ℝ) * A, (t₁ : ℝ) * B) : Point).1) * c
                + ((((r₂ : ℝ) * A, (t₂ : ℝ) * B) : Point).2 -
                    (((r₁ : ℝ) * A, (t₁ : ℝ) * B) : Point).2) * s
                  = ((r₂ : ℝ) - (r₁ : ℝ)) * (A * c)
                      + ((t₂ : ℝ) - (t₁ : ℝ)) * (B * s) := by ring
              _ = ((r₂ : ℝ) - (r₁ : ℝ))
                    + ((t₂ : ℝ) - (t₁ : ℝ)) * (B * s) := by rw [hAc, mul_one]
          rw [hproj]
          have hdr : 1 ≤ (r₂ : ℝ) - (r₁ : ℝ) :=
            one_le_natCast_sub_natCast_of_lt hr_lt
          have hdt_nonneg : 0 ≤ (t₂ : ℝ) - (t₁ : ℝ) := by
            exact sub_nonneg.mpr (by exact_mod_cast Nat.le_of_lt ht_lt)
          exact le_trans (by nlinarith : (1 : ℝ) ≤
            ((r₂ : ℝ) - (r₁ : ℝ)) + ((t₂ : ℝ) - (t₁ : ℝ)) * (B * s))
            (le_abs_self _)
        · apply disjoint_openUnitSquare_same_orientation_of_secondCoord_sep
          have hproj :
              -((((r₂ : ℝ) * A, (t₂ : ℝ) * B) : Point).1 -
                    (((r₁ : ℝ) * A, (t₁ : ℝ) * B) : Point).1) * s
                + ((((r₂ : ℝ) * A, (t₂ : ℝ) * B) : Point).2 -
                    (((r₁ : ℝ) * A, (t₁ : ℝ) * B) : Point).2) * c
                = -(((r₂ : ℝ) - (r₁ : ℝ)) * (A * s))
                    + ((t₂ : ℝ) - (t₁ : ℝ)) * (B * c) := by
            ring
          rw [hproj]
          have hdr : 1 ≤ (r₂ : ℝ) - (r₁ : ℝ) :=
            one_le_natCast_sub_natCast_of_lt hr_lt
          have hdt : 1 ≤ (t₁ : ℝ) - (t₂ : ℝ) :=
            one_le_natCast_sub_natCast_of_lt ht_gt
          have hAs_le : A * s ≤ ((r₂ : ℝ) - (r₁ : ℝ)) * (A * s) :=
            by simpa [one_mul] using mul_le_mul_of_nonneg_right hdr hAs_nonneg
          have hBc_le : B * c ≤ ((t₁ : ℝ) - (t₂ : ℝ)) * (B * c) :=
            by simpa [one_mul] using mul_le_mul_of_nonneg_right hdt hBc_nonneg
          have hnonpos :
              -(((r₂ : ℝ) - (r₁ : ℝ)) * (A * s))
                  + ((t₂ : ℝ) - (t₁ : ℝ)) * (B * c) ≤ 0 := by
            nlinarith
          rw [abs_of_nonpos hnonpos]
          nlinarith
      · rcases lt_or_gt_of_ne ht with ht_lt | ht_gt
        · apply disjoint_openUnitSquare_same_orientation_of_secondCoord_sep
          have hproj :
              -((((r₂ : ℝ) * A, (t₂ : ℝ) * B) : Point).1 -
                    (((r₁ : ℝ) * A, (t₁ : ℝ) * B) : Point).1) * s
                + ((((r₂ : ℝ) * A, (t₂ : ℝ) * B) : Point).2 -
                    (((r₁ : ℝ) * A, (t₁ : ℝ) * B) : Point).2) * c
                = -(((r₂ : ℝ) - (r₁ : ℝ)) * (A * s))
                    + ((t₂ : ℝ) - (t₁ : ℝ)) * (B * c) := by
            ring
          rw [hproj]
          have hdr : 1 ≤ (r₁ : ℝ) - (r₂ : ℝ) :=
            one_le_natCast_sub_natCast_of_lt hr_gt
          have hdt : 1 ≤ (t₂ : ℝ) - (t₁ : ℝ) :=
            one_le_natCast_sub_natCast_of_lt ht_lt
          have hAs_le : A * s ≤ ((r₁ : ℝ) - (r₂ : ℝ)) * (A * s) :=
            by simpa [one_mul] using mul_le_mul_of_nonneg_right hdr hAs_nonneg
          have hBc_le : B * c ≤ ((t₂ : ℝ) - (t₁ : ℝ)) * (B * c) :=
            by simpa [one_mul] using mul_le_mul_of_nonneg_right hdt hBc_nonneg
          exact le_trans (by nlinarith : (1 : ℝ) ≤
            -(((r₂ : ℝ) - (r₁ : ℝ)) * (A * s))
                + ((t₂ : ℝ) - (t₁ : ℝ)) * (B * c))
            (le_abs_self _)
        · apply disjoint_openUnitSquare_same_orientation_of_firstCoord_sep
          have hproj :
              ((((r₂ : ℝ) * A, (t₂ : ℝ) * B) : Point).1 -
                    (((r₁ : ℝ) * A, (t₁ : ℝ) * B) : Point).1) * c
                + ((((r₂ : ℝ) * A, (t₂ : ℝ) * B) : Point).2 -
                    (((r₁ : ℝ) * A, (t₁ : ℝ) * B) : Point).2) * s
                = ((r₂ : ℝ) - (r₁ : ℝ)) + ((t₂ : ℝ) - (t₁ : ℝ)) * (B * s) := by
            calc
              ((((r₂ : ℝ) * A, (t₂ : ℝ) * B) : Point).1 -
                    (((r₁ : ℝ) * A, (t₁ : ℝ) * B) : Point).1) * c
                + ((((r₂ : ℝ) * A, (t₂ : ℝ) * B) : Point).2 -
                    (((r₁ : ℝ) * A, (t₁ : ℝ) * B) : Point).2) * s
                  = ((r₂ : ℝ) - (r₁ : ℝ)) * (A * c)
                      + ((t₂ : ℝ) - (t₁ : ℝ)) * (B * s) := by ring
              _ = ((r₂ : ℝ) - (r₁ : ℝ))
                    + ((t₂ : ℝ) - (t₁ : ℝ)) * (B * s) := by rw [hAc, mul_one]
          rw [hproj]
          have hdr : 1 ≤ (r₁ : ℝ) - (r₂ : ℝ) :=
            one_le_natCast_sub_natCast_of_lt hr_gt
          have hdt : 1 ≤ (t₁ : ℝ) - (t₂ : ℝ) :=
            one_le_natCast_sub_natCast_of_lt ht_gt
          have hterm_le : ((t₂ : ℝ) - (t₁ : ℝ)) * (B * s) ≤ -1 := by
            nlinarith [mul_le_mul_of_nonneg_right hdt (by linarith : 0 ≤ B * s)]
          have hnonpos :
              ((r₂ : ℝ) - (r₁ : ℝ)) + ((t₂ : ℝ) - (t₁ : ℝ)) * (B * s) ≤ 0 := by
            nlinarith
          rw [abs_of_nonpos hnonpos]
          nlinarith

private lemma disjoint_openUnitSquare_translate
    {p q : Point} {c s dx dy : ℝ}
    (h : Disjoint (openUnitSquare p c s) (openUnitSquare q c s)) :
    Disjoint
      (openUnitSquare ((p.1 + dx, p.2 + dy) : Point) c s)
      (openUnitSquare ((q.1 + dx, q.2 + dy) : Point) c s) := by
  rw [Set.disjoint_left] at h ⊢
  intro z hz_p hz_q
  let z' : Point := (z.1 - dx, z.2 - dy)
  have hz_p' : z' ∈ openUnitSquare p c s := by
    rcases (by simpa [openUnitSquare] using hz_p) with ⟨hx, hy⟩
    constructor
    · have hcalc :
          (z'.1 - p.1) * c + (z'.2 - p.2) * s =
            (z.1 - (p.1 + dx)) * c + (z.2 - (p.2 + dy)) * s := by
        dsimp [z']
        ring
      rw [hcalc]
      simpa [one_div] using hx
    · have hcalc :
          -(z'.1 - p.1) * s + (z'.2 - p.2) * c =
            (p.1 + dx - z.1) * s + (z.2 - (p.2 + dy)) * c := by
        dsimp [z']
        ring
      rw [hcalc]
      simpa [one_div] using hy
  have hz_q' : z' ∈ openUnitSquare q c s := by
    rcases (by simpa [openUnitSquare] using hz_q) with ⟨hx, hy⟩
    constructor
    · have hcalc :
          (z'.1 - q.1) * c + (z'.2 - q.2) * s =
            (z.1 - (q.1 + dx)) * c + (z.2 - (q.2 + dy)) * s := by
        dsimp [z']
        ring
      rw [hcalc]
      simpa [one_div] using hx
    · have hcalc :
          -(z'.1 - q.1) * s + (z'.2 - q.2) * c =
            (q.1 + dx - z.1) * s + (z.2 - (q.2 + dy)) * c := by
        dsimp [z']
        ring
      rw [hcalc]
      simpa [one_div] using hy
  exact h hz_p' hz_q'

private lemma half_le_natCast_add_half_sub_natCast_of_le
    {m n : ℕ} (h : m ≤ n) :
    (1 / 2 : ℝ) ≤ (n : ℝ) + 1 / 2 - (m : ℝ) := by
  have hR : (m : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast h
  linarith

private lemma natCast_add_half_sub_natCast_le_neg_half_of_lt
    {m n : ℕ} (h : n < m) :
    (n : ℝ) + 1 / 2 - (m : ℝ) ≤ -(1 / 2 : ℝ) := by
  have hsucc : n + 1 ≤ m := Nat.succ_le_iff.mpr h
  have hsuccR : (n : ℝ) + 1 ≤ (m : ℝ) := by
    exact_mod_cast hsucc
  linarith

private lemma half_le_mul_of_half_le_of_one_le
    {x y : ℝ} (hx : (1 / 2 : ℝ) ≤ x) (hy : 1 ≤ y) :
    (1 / 2 : ℝ) ≤ x * y := by
  have hx0 : 0 ≤ x := by linarith
  calc
    (1 / 2 : ℝ) = (1 / 2 : ℝ) * 1 := by ring
    _ ≤ x * y := mul_le_mul hx hy (by norm_num) hx0

private lemma tiledCornerCenter_vertex_cell_disjoint
    {A B c s : ℝ}
    (hAc : A * c = 1) (hBs : 1 ≤ B * s)
    (hAs_nonneg : 0 ≤ A * s) (hBc_nonneg : 0 ≤ B * c)
    (hdiag : 2 ≤ A * s + B * c)
    (r₁ r₂ t₁ t₂ : ℕ) :
    Disjoint
      (openUnitSquare (((r₁ : ℝ) * A, (t₁ : ℝ) * B) : Point) c s)
      (openUnitSquare ((((r₂ : ℝ) + 1 / 2) * A,
        ((t₂ : ℝ) + 1 / 2) * B) : Point) c s) := by
  by_cases hr : r₁ ≤ r₂
  · by_cases ht : t₁ ≤ t₂
    · apply disjoint_openUnitSquare_same_orientation_of_firstCoord_sep
      set dr : ℝ := (r₂ : ℝ) + 1 / 2 - (r₁ : ℝ)
      set dt : ℝ := (t₂ : ℝ) + 1 / 2 - (t₁ : ℝ)
      have hproj :
          (((((r₂ : ℝ) + 1 / 2) * A,
                ((t₂ : ℝ) + 1 / 2) * B) : Point).1 -
              (((r₁ : ℝ) * A, (t₁ : ℝ) * B) : Point).1) * c
            + (((((r₂ : ℝ) + 1 / 2) * A,
                ((t₂ : ℝ) + 1 / 2) * B) : Point).2 -
              (((r₁ : ℝ) * A, (t₁ : ℝ) * B) : Point).2) * s
            = dr + dt * (B * s) := by
        dsimp [dr, dt]
        calc
          (((((r₂ : ℝ) + 1 / 2) * A,
                ((t₂ : ℝ) + 1 / 2) * B) : Point).1 -
              (((r₁ : ℝ) * A, (t₁ : ℝ) * B) : Point).1) * c
            + (((((r₂ : ℝ) + 1 / 2) * A,
                ((t₂ : ℝ) + 1 / 2) * B) : Point).2 -
              (((r₁ : ℝ) * A, (t₁ : ℝ) * B) : Point).2) * s
              = ((r₂ : ℝ) + 1 / 2 - (r₁ : ℝ)) * (A * c)
                  + ((t₂ : ℝ) + 1 / 2 - (t₁ : ℝ)) * (B * s) := by ring
          _ = (r₂ : ℝ) + 1 / 2 - (r₁ : ℝ)
                  + ((t₂ : ℝ) + 1 / 2 - (t₁ : ℝ)) * (B * s) := by
                rw [hAc, mul_one]
      rw [hproj]
      have hdr : (1 / 2 : ℝ) ≤ dr := by
        dsimp [dr]
        exact half_le_natCast_add_half_sub_natCast_of_le hr
      have hdt : (1 / 2 : ℝ) ≤ dt := by
        dsimp [dt]
        exact half_le_natCast_add_half_sub_natCast_of_le ht
      have hdtprod : (1 / 2 : ℝ) ≤ dt * (B * s) :=
        half_le_mul_of_half_le_of_one_le hdt hBs
      exact le_trans (by nlinarith : (1 : ℝ) ≤ dr + dt * (B * s)) (le_abs_self _)
    · have ht_gt : t₂ < t₁ := Nat.lt_of_not_ge ht
      apply disjoint_openUnitSquare_same_orientation_of_secondCoord_sep
      set dr : ℝ := (r₂ : ℝ) + 1 / 2 - (r₁ : ℝ)
      set dt : ℝ := (t₂ : ℝ) + 1 / 2 - (t₁ : ℝ)
      have hproj :
          -(((((r₂ : ℝ) + 1 / 2) * A,
                ((t₂ : ℝ) + 1 / 2) * B) : Point).1 -
              (((r₁ : ℝ) * A, (t₁ : ℝ) * B) : Point).1) * s
            + (((((r₂ : ℝ) + 1 / 2) * A,
                ((t₂ : ℝ) + 1 / 2) * B) : Point).2 -
              (((r₁ : ℝ) * A, (t₁ : ℝ) * B) : Point).2) * c
            = -(dr * (A * s)) + dt * (B * c) := by
        dsimp [dr, dt]
        ring
      rw [hproj]
      have hdr : (1 / 2 : ℝ) ≤ dr := by
        dsimp [dr]
        exact half_le_natCast_add_half_sub_natCast_of_le hr
      have hdt_neg : dt ≤ -(1 / 2 : ℝ) := by
        dsimp [dt]
        exact natCast_add_half_sub_natCast_le_neg_half_of_lt ht_gt
      have hdt_abs : (1 / 2 : ℝ) ≤ -dt := by linarith
      have hAs_le : (1 / 2 : ℝ) * (A * s) ≤ dr * (A * s) :=
        mul_le_mul_of_nonneg_right hdr hAs_nonneg
      have hBc_le : (1 / 2 : ℝ) * (B * c) ≤ (-dt) * (B * c) :=
        mul_le_mul_of_nonneg_right hdt_abs hBc_nonneg
      have hnonpos : -(dr * (A * s)) + dt * (B * c) ≤ 0 := by
        nlinarith
      rw [abs_of_nonpos hnonpos]
      nlinarith
  · have hr_gt : r₂ < r₁ := Nat.lt_of_not_ge hr
    by_cases ht : t₁ ≤ t₂
    · apply disjoint_openUnitSquare_same_orientation_of_secondCoord_sep
      set dr : ℝ := (r₂ : ℝ) + 1 / 2 - (r₁ : ℝ)
      set dt : ℝ := (t₂ : ℝ) + 1 / 2 - (t₁ : ℝ)
      have hproj :
          -(((((r₂ : ℝ) + 1 / 2) * A,
                ((t₂ : ℝ) + 1 / 2) * B) : Point).1 -
              (((r₁ : ℝ) * A, (t₁ : ℝ) * B) : Point).1) * s
            + (((((r₂ : ℝ) + 1 / 2) * A,
                ((t₂ : ℝ) + 1 / 2) * B) : Point).2 -
              (((r₁ : ℝ) * A, (t₁ : ℝ) * B) : Point).2) * c
            = -(dr * (A * s)) + dt * (B * c) := by
        dsimp [dr, dt]
        ring
      rw [hproj]
      have hdr_neg : dr ≤ -(1 / 2 : ℝ) := by
        dsimp [dr]
        exact natCast_add_half_sub_natCast_le_neg_half_of_lt hr_gt
      have hdt : (1 / 2 : ℝ) ≤ dt := by
        dsimp [dt]
        exact half_le_natCast_add_half_sub_natCast_of_le ht
      have hdr_abs : (1 / 2 : ℝ) ≤ -dr := by linarith
      have hAs_le : (1 / 2 : ℝ) * (A * s) ≤ (-dr) * (A * s) :=
        mul_le_mul_of_nonneg_right hdr_abs hAs_nonneg
      have hBc_le : (1 / 2 : ℝ) * (B * c) ≤ dt * (B * c) :=
        mul_le_mul_of_nonneg_right hdt hBc_nonneg
      exact le_trans (by nlinarith : (1 : ℝ) ≤
        -(dr * (A * s)) + dt * (B * c)) (le_abs_self _)
    · have ht_gt : t₂ < t₁ := Nat.lt_of_not_ge ht
      apply disjoint_openUnitSquare_same_orientation_of_firstCoord_sep
      set dr : ℝ := (r₂ : ℝ) + 1 / 2 - (r₁ : ℝ)
      set dt : ℝ := (t₂ : ℝ) + 1 / 2 - (t₁ : ℝ)
      have hproj :
          (((((r₂ : ℝ) + 1 / 2) * A,
                ((t₂ : ℝ) + 1 / 2) * B) : Point).1 -
              (((r₁ : ℝ) * A, (t₁ : ℝ) * B) : Point).1) * c
            + (((((r₂ : ℝ) + 1 / 2) * A,
                ((t₂ : ℝ) + 1 / 2) * B) : Point).2 -
              (((r₁ : ℝ) * A, (t₁ : ℝ) * B) : Point).2) * s
            = dr + dt * (B * s) := by
        dsimp [dr, dt]
        calc
          (((((r₂ : ℝ) + 1 / 2) * A,
                ((t₂ : ℝ) + 1 / 2) * B) : Point).1 -
              (((r₁ : ℝ) * A, (t₁ : ℝ) * B) : Point).1) * c
            + (((((r₂ : ℝ) + 1 / 2) * A,
                ((t₂ : ℝ) + 1 / 2) * B) : Point).2 -
              (((r₁ : ℝ) * A, (t₁ : ℝ) * B) : Point).2) * s
              = ((r₂ : ℝ) + 1 / 2 - (r₁ : ℝ)) * (A * c)
                  + ((t₂ : ℝ) + 1 / 2 - (t₁ : ℝ)) * (B * s) := by ring
          _ = (r₂ : ℝ) + 1 / 2 - (r₁ : ℝ)
                  + ((t₂ : ℝ) + 1 / 2 - (t₁ : ℝ)) * (B * s) := by
                rw [hAc, mul_one]
      rw [hproj]
      have hdr_neg : dr ≤ -(1 / 2 : ℝ) := by
        dsimp [dr]
        exact natCast_add_half_sub_natCast_le_neg_half_of_lt hr_gt
      have hdt_neg : dt ≤ -(1 / 2 : ℝ) := by
        dsimp [dt]
        exact natCast_add_half_sub_natCast_le_neg_half_of_lt ht_gt
      have hdt_abs : (1 / 2 : ℝ) ≤ -dt := by linarith
      have hdtprod : (1 / 2 : ℝ) ≤ (-dt) * (B * s) :=
        half_le_mul_of_half_le_of_one_le hdt_abs hBs
      have hnonpos : dr + dt * (B * s) ≤ 0 := by nlinarith
      rw [abs_of_nonpos hnonpos]
      nlinarith

theorem tiledCornerCenterCenter_mem_rectangle
    {a b A B : ℝ} {m n : ℕ}
    (hA_nonneg : 0 ≤ A) (hB_nonneg : 0 ≤ B)
    (hAm : (m : ℝ) * A = a) (hBn : (n : ℝ) * B = b) :
    ∀ i : (Fin (m + 1) × Fin (n + 1)) ⊕ (Fin m × Fin n),
      tiledCornerCenterCenter m n A B i ∈ RectangleScore.rectangle a b := by
  intro i
  cases i with
  | inl p =>
      rcases p with ⟨r, t⟩
      have hr_le_nat : r.val ≤ m := Nat.lt_succ_iff.mp r.isLt
      have ht_le_nat : t.val ≤ n := Nat.lt_succ_iff.mp t.isLt
      have hr_le : (r.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast hr_le_nat
      have ht_le : (t.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast ht_le_nat
      have hx_le : (r.val : ℝ) * A ≤ a := by
        calc
          (r.val : ℝ) * A ≤ (m : ℝ) * A :=
            mul_le_mul_of_nonneg_right hr_le hA_nonneg
          _ = a := hAm
      have hy_le : (t.val : ℝ) * B ≤ b := by
        calc
          (t.val : ℝ) * B ≤ (n : ℝ) * B :=
            mul_le_mul_of_nonneg_right ht_le hB_nonneg
          _ = b := hBn
      change ((r.val : ℝ) * A) ∈ Set.Icc (0 : ℝ) a ∧
        ((t.val : ℝ) * B) ∈ Set.Icc (0 : ℝ) b
      exact ⟨⟨mul_nonneg (by positivity) hA_nonneg, hx_le⟩,
        ⟨mul_nonneg (by positivity) hB_nonneg, hy_le⟩⟩
  | inr p =>
      rcases p with ⟨r, t⟩
      have hr_succ_nat : r.val + 1 ≤ m := Nat.succ_le_iff.mpr r.isLt
      have ht_succ_nat : t.val + 1 ≤ n := Nat.succ_le_iff.mpr t.isLt
      have hr_succ : (r.val : ℝ) + 1 ≤ (m : ℝ) := by
        exact_mod_cast hr_succ_nat
      have ht_succ : (t.val : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast ht_succ_nat
      have hr_half_le : (r.val : ℝ) + 1 / 2 ≤ (m : ℝ) := by linarith
      have ht_half_le : (t.val : ℝ) + 1 / 2 ≤ (n : ℝ) := by linarith
      have hx_le : ((r.val : ℝ) + 1 / 2) * A ≤ a := by
        calc
          ((r.val : ℝ) + 1 / 2) * A ≤ (m : ℝ) * A :=
            mul_le_mul_of_nonneg_right hr_half_le hA_nonneg
          _ = a := hAm
      have hy_le : ((t.val : ℝ) + 1 / 2) * B ≤ b := by
        calc
          ((t.val : ℝ) + 1 / 2) * B ≤ (n : ℝ) * B :=
            mul_le_mul_of_nonneg_right ht_half_le hB_nonneg
          _ = b := hBn
      change (((r.val : ℝ) + 1 / 2) * A) ∈ Set.Icc (0 : ℝ) a ∧
        (((t.val : ℝ) + 1 / 2) * B) ∈ Set.Icc (0 : ℝ) b
      exact ⟨⟨mul_nonneg (by positivity) hA_nonneg, hx_le⟩,
        ⟨mul_nonneg (by positivity) hB_nonneg, hy_le⟩⟩

theorem tiledCornerCenter_card (m n : ℕ) :
    Fintype.card ((Fin (m + 1) × Fin (n + 1)) ⊕ (Fin m × Fin n))
      = (m + 1) * (n + 1) + m * n := by
  simp

private lemma prod_fin_val_ne_or_val_ne_of_ne
    {m n : ℕ} {p q : Fin m × Fin n} (hpq : p ≠ q) :
    p.1.val ≠ q.1.val ∨ p.2.val ≠ q.2.val := by
  by_cases hr : p.1.val = q.1.val
  · right
    intro ht
    exact hpq (Prod.ext (Fin.ext hr) (Fin.ext ht))
  · exact Or.inl hr

theorem tiledCornerCenter_pairwiseDisjoint
    {m n : ℕ} {A B c s : ℝ}
    (hAc : A * c = 1) (hBs : 1 ≤ B * s)
    (hAs_nonneg : 0 ≤ A * s) (hBc_nonneg : 0 ≤ B * c)
    (hdiag : 2 ≤ A * s + B * c) :
    Pairwise
      (fun i j : (Fin (m + 1) × Fin (n + 1)) ⊕ (Fin m × Fin n) =>
        Disjoint
          (openUnitSquare (tiledCornerCenterCenter m n A B i) c s)
          (openUnitSquare (tiledCornerCenterCenter m n A B j) c s)) := by
  intro i j hij
  cases i with
  | inl p =>
      cases j with
      | inl q =>
          have hpq : p ≠ q := by
            intro hpq
            exact hij (by simp [hpq])
          have hne := prod_fin_val_ne_or_val_ne_of_ne hpq
          simpa [tiledCornerCenterCenter] using
            (tiledCornerCenter_lattice_step_disjoint
              (A := A) (B := B) (c := c) (s := s)
              hAc hBs hAs_nonneg hBc_nonneg hdiag
              (r₁ := p.1.val) (r₂ := q.1.val)
              (t₁ := p.2.val) (t₂ := q.2.val) hne)
      | inr q =>
          simpa [tiledCornerCenterCenter] using
            (tiledCornerCenter_vertex_cell_disjoint
              (A := A) (B := B) (c := c) (s := s)
              hAc hBs hAs_nonneg hBc_nonneg hdiag
              (r₁ := p.1.val) (r₂ := q.1.val)
              (t₁ := p.2.val) (t₂ := q.2.val))
  | inr p =>
      cases j with
      | inl q =>
          simpa [tiledCornerCenterCenter] using
            (tiledCornerCenter_vertex_cell_disjoint
              (A := A) (B := B) (c := c) (s := s)
              hAc hBs hAs_nonneg hBc_nonneg hdiag
              (r₁ := q.1.val) (r₂ := p.1.val)
              (t₁ := q.2.val) (t₂ := p.2.val)).symm
      | inr q =>
          have hpq : p ≠ q := by
            intro hpq
            exact hij (by simp [hpq])
          have hne := prod_fin_val_ne_or_val_ne_of_ne hpq
          have hlat :
              Disjoint
                (openUnitSquare (((p.1.val : ℝ) * A,
                  (p.2.val : ℝ) * B) : Point) c s)
                (openUnitSquare (((q.1.val : ℝ) * A,
                  (q.2.val : ℝ) * B) : Point) c s) :=
            tiledCornerCenter_lattice_step_disjoint
              (A := A) (B := B) (c := c) (s := s)
              hAc hBs hAs_nonneg hBc_nonneg hdiag
              (r₁ := p.1.val) (r₂ := q.1.val)
              (t₁ := p.2.val) (t₂ := q.2.val) hne
          have htrans := disjoint_openUnitSquare_translate
            (dx := A / 2) (dy := B / 2) hlat
          change Disjoint
            (openUnitSquare ((((p.1.val : ℝ) + 1 / 2) * A,
              ((p.2.val : ℝ) + 1 / 2) * B) : Point) c s)
            (openUnitSquare ((((q.1.val : ℝ) + 1 / 2) * A,
              ((q.2.val : ℝ) + 1 / 2) * B) : Point) c s)
          convert htrans using 1 <;> ext <;> ring_nf

/--
Formal version of Proposition `prop:tiled-corner-center`.

For positive integers `m,n`, if `(m / a)^2 + (n / b)^2 ≤ 1`, then the
`m × n` tiling whose tile dimensions are `A = a / m` and `B = b / n`
supports one center at every grid vertex and one at every cell center, all with
the common side direction `(1 / A, sqrt (1 - (1 / A)^2))`.
-/
theorem tiledCornerCenter_openUnitSquares_construction
    {a b : ℝ} (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (ha : 0 < a) (hb : 0 < b)
    (hab : (m : ℝ) ^ 2 / a ^ 2 + (n : ℝ) ^ 2 / b ^ 2 ≤ 1) :
    let A : ℝ := a / (m : ℝ)
    let B : ℝ := b / (n : ℝ)
    let c : ℝ := 1 / A
    let s : ℝ := Real.sqrt (1 - (1 / A) ^ 2)
    (∀ i : (Fin (m + 1) × Fin (n + 1)) ⊕ (Fin m × Fin n),
      tiledCornerCenterCenter m n A B i ∈ RectangleScore.rectangle a b) ∧
    c ^ 2 + s ^ 2 = 1 ∧
    Pairwise
      (fun i j : (Fin (m + 1) × Fin (n + 1)) ⊕ (Fin m × Fin n) =>
        Disjoint
          (openUnitSquare (tiledCornerCenterCenter m n A B i) c s)
          (openUnitSquare (tiledCornerCenterCenter m n A B j) c s)) ∧
    Fintype.card ((Fin (m + 1) × Fin (n + 1)) ⊕ (Fin m × Fin n))
      = (m + 1) * (n + 1) + m * n := by
  intro A B c s
  have hmR_pos : 0 < (m : ℝ) := by exact_mod_cast hm
  have hnR_pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hmR_ne : (m : ℝ) ≠ 0 := ne_of_gt hmR_pos
  have hnR_ne : (n : ℝ) ≠ 0 := ne_of_gt hnR_pos
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have hA_pos : 0 < A := by
    dsimp [A]
    exact div_pos ha hmR_pos
  have hB_pos : 0 < B := by
    dsimp [B]
    exact div_pos hb hnR_pos
  have hA_nonneg : 0 ≤ A := le_of_lt hA_pos
  have hB_nonneg : 0 ≤ B := le_of_lt hB_pos
  have hAm : (m : ℝ) * A = a := by
    dsimp [A]
    field_simp [hmR_ne]
  have hBn : (n : ℝ) * B = b := by
    dsimp [B]
    field_simp [hnR_ne]
  have hA_inv_sq : (1 / A) ^ 2 = (m : ℝ) ^ 2 / a ^ 2 := by
    dsimp [A]
    field_simp [hmR_ne, ha_ne]
  have hB_inv_sq : (1 / B) ^ 2 = (n : ℝ) ^ 2 / b ^ 2 := by
    dsimp [B]
    field_simp [hnR_ne, hb_ne]
  have hAB : (1 / A) ^ 2 + (1 / B) ^ 2 ≤ 1 := by
    rw [hA_inv_sq, hB_inv_sq]
    exact hab
  have hrad : 0 ≤ 1 - (1 / A) ^ 2 := by
    have hinvB_sq_nonneg : 0 ≤ (1 / B) ^ 2 := sq_nonneg _
    nlinarith
  have hs_nonneg : 0 ≤ s := by
    dsimp [s]
    positivity
  have hcircle : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    rw [Real.sq_sqrt hrad]
    ring
  have hinvB_nonneg : 0 ≤ 1 / B := by positivity
  have hs_ge_invB : 1 / B ≤ s := by
    apply (sq_le_sq₀ hinvB_nonneg hs_nonneg).mp
    dsimp [s]
    rw [Real.sq_sqrt hrad]
    nlinarith
  have hAc : A * c = 1 := by
    dsimp [c]
    field_simp [ne_of_gt hA_pos]
  have hBs : 1 ≤ B * s := by
    rw [div_le_iff₀ hB_pos] at hs_ge_invB
    nlinarith
  have hc_pos : 0 < c := by
    dsimp [c]
    positivity
  have hAs_nonneg : 0 ≤ A * s := mul_nonneg hA_nonneg hs_nonneg
  have hBc_nonneg : 0 ≤ B * c := mul_nonneg hB_nonneg (le_of_lt hc_pos)
  have hAs_ge : A / B ≤ A * s := by
    calc
      A / B = A * (1 / B) := by ring
      _ ≤ A * s := mul_le_mul_of_nonneg_left hs_ge_invB hA_nonneg
  have hBc_eq : B * c = B / A := by
    dsimp [c]
    ring
  have hdiag : 2 ≤ A * s + B * c := by
    have htwo : 2 ≤ A / B + B / A := two_le_div_add_div_of_pos hA_pos hB_pos
    rw [hBc_eq]
    nlinarith
  exact ⟨
    tiledCornerCenterCenter_mem_rectangle hA_nonneg hB_nonneg hAm hBn,
    hcircle,
    tiledCornerCenter_pairwiseDisjoint hAc hBs hAs_nonneg hBc_nonneg hdiag,
    tiledCornerCenter_card m n⟩

end LatticeConstructions

end SquareFacts
