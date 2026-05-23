import SquareFacts.RotatedSquare

namespace SquareFacts

namespace ElementaryObstructions

open RotatedSquare

abbrev Point := RectangleScore.Point

private lemma midpoint_mem_openUnitSquare_left
    {p q : Point} {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hsmall : (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 < 1) :
    (((p.1 + q.1) / 2, (p.2 + q.2) / 2) : Point) ∈ openUnitSquare p c s := by
  have hxmid : (p.1 + q.1) / 2 - p.1 = (q.1 - p.1) / 2 := by ring
  have hymid : (p.2 + q.2) / 2 - p.2 = (q.2 - p.2) / 2 := by ring
  unfold openUnitSquare
  constructor
  · rw [hxmid, hymid]
    set x : ℝ := (q.1 - p.1) / 2 * c + ((q.2 - p.2) / 2 * s) with hx
    have hcs : x ^ 2 ≤ ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2) / 4 := by
      have hnonneg :
          0 ≤ (((q.1 - p.1) / 2 * s - ((q.2 - p.2) / 2 * c)) ^ 2) :=
        sq_nonneg _
      have hsum :
          x ^ 2 + (((q.1 - p.1) / 2 * s - ((q.2 - p.2) / 2 * c)) ^ 2)
            = ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2) / 4 := by
        rw [hx]
        nlinarith
      nlinarith
    have hlt : x ^ 2 < ((1 : ℝ) / 2) ^ 2 := by
      nlinarith
    change |x| < (1 : ℝ) / 2
    rw [abs_lt]
    constructor
    · nlinarith [sq_nonneg (x + (1 : ℝ) / 2)]
    · nlinarith [sq_nonneg (x - (1 : ℝ) / 2)]
  · rw [hxmid, hymid]
    set y : ℝ := -((q.1 - p.1) / 2) * s + ((q.2 - p.2) / 2 * c) with hy
    have hcs : y ^ 2 ≤ ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2) / 4 := by
      have hnonneg :
          0 ≤ (((q.1 - p.1) / 2 * c + ((q.2 - p.2) / 2 * s) : ℝ) ^ 2) :=
        sq_nonneg _
      have hsum :
          y ^ 2 + (((q.1 - p.1) / 2 * c + ((q.2 - p.2) / 2 * s) : ℝ) ^ 2)
            = ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2) / 4 := by
        rw [hy]
        nlinarith
      nlinarith
    have hlt : y ^ 2 < ((1 : ℝ) / 2) ^ 2 := by
      nlinarith
    change |y| < (1 : ℝ) / 2
    rw [abs_lt]
    constructor
    · nlinarith [sq_nonneg (y + (1 : ℝ) / 2)]
    · nlinarith [sq_nonneg (y - (1 : ℝ) / 2)]

private lemma midpoint_mem_openUnitSquare_right
    {p q : Point} {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hsmall : (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 < 1) :
    (((p.1 + q.1) / 2, (p.2 + q.2) / 2) : Point) ∈ openUnitSquare q c s := by
  have hsmall' : (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 < 1 := by
    nlinarith
  simpa [add_comm] using
    midpoint_mem_openUnitSquare_left (p := q) (q := p) (c := c) (s := s)
      hcircle hsmall'

/--
Formal version of Lemma `lem:center-distance` from
`doc/chapters/nmax_two_obstructions.tex`.

If two arbitrarily rotated open unit-square interiors are disjoint, then their
centers have squared Euclidean distance at least `1`.
-/
theorem center_sq_distance_ge_one_of_disjoint_openUnitSquare
    {p q : Point} {c₁ s₁ c₂ s₂ : ℝ}
    (hcircle₁ : c₁ ^ 2 + s₁ ^ 2 = 1)
    (hcircle₂ : c₂ ^ 2 + s₂ ^ 2 = 1)
    (hdisj : Disjoint (openUnitSquare p c₁ s₁) (openUnitSquare q c₂ s₂)) :
    1 ≤ (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 := by
  by_contra hnot
  have hsmall : (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 < 1 := by
    linarith
  let m : Point := ((p.1 + q.1) / 2, (p.2 + q.2) / 2)
  have hm₁ : m ∈ openUnitSquare p c₁ s₁ :=
    midpoint_mem_openUnitSquare_left (p := p) (q := q) hcircle₁ hsmall
  have hm₂ : m ∈ openUnitSquare q c₂ s₂ :=
    midpoint_mem_openUnitSquare_right (p := p) (q := q) hcircle₂ hsmall
  exact (Set.disjoint_left.mp hdisj hm₁ hm₂)

end ElementaryObstructions

end SquareFacts
