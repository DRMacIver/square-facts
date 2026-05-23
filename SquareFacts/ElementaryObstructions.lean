import SquareFacts.RotatedSquare

namespace SquareFacts

namespace ElementaryObstructions

open RotatedSquare

abbrev Point := RectangleScore.Point

/-- Twice the usual Euclidean area of the triangle with vertices `p`, `q`, `r`. -/
def twiceTriangleArea (p q r : Point) : ℝ :=
  |(q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)|

/-- The usual Euclidean area of the triangle with vertices `p`, `q`, `r`. -/
noncomputable def triangleArea (p q r : Point) : ℝ :=
  twiceTriangleArea p q r / 2

/-- Squared Euclidean distance between two points in coordinates. -/
def sqDistance (p q : Point) : ℝ :=
  (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2

/--
If two points lie in an `a × b` rectangle, then their squared distance is at
most the squared diagonal length `a ^ 2 + b ^ 2`.
-/
theorem sqDistance_le_rectangle_diagonal
    {a b : ℝ} {p q : Point}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : p ∈ RectangleScore.rectangle a b)
    (hq : q ∈ RectangleScore.rectangle a b) :
    sqDistance p q ≤ a ^ 2 + b ^ 2 := by
  rcases (by simpa [RectangleScore.rectangle] using hp) with ⟨hpx, hpy⟩
  rcases (by simpa [RectangleScore.rectangle] using hq) with ⟨hqx, hqy⟩
  have hp0x : 0 ≤ p.1 := hpx.1
  have hp0y : 0 ≤ p.2 := hpx.2
  have hpxa : p.1 ≤ a := hpy.1
  have hpyb : p.2 ≤ b := hpy.2
  have hq0x : 0 ≤ q.1 := hqx.1
  have hq0y : 0 ≤ q.2 := hqx.2
  have hqxa : q.1 ≤ a := hqy.1
  have hqyb : q.2 ≤ b := hqy.2
  have hxdiff : |q.1 - p.1| ≤ a := by
    rw [abs_le]
    constructor <;> linarith
  have hydiff : |q.2 - p.2| ≤ b := by
    rw [abs_le]
    constructor <;> linarith
  have hx_sq : (q.1 - p.1) ^ 2 ≤ a ^ 2 := by
    simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg (q.1 - p.1)) ha).2 hxdiff
  have hy_sq : (q.2 - p.2) ^ 2 ≤ b ^ 2 := by
    simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg (q.2 - p.2)) hb).2 hydiff
  unfold sqDistance
  linarith

private lemma twiceTriangleArea_swap_left (p q r : Point) :
    twiceTriangleArea q p r = twiceTriangleArea p q r := by
  unfold twiceTriangleArea
  have h :
      (p.1 - q.1) * (r.2 - q.2) - (p.2 - q.2) * (r.1 - q.1)
        = -((q.1 - p.1) * (r.2 - p.2)
            - (q.2 - p.2) * (r.1 - p.1)) := by
    ring
  rw [h, abs_neg]

private lemma twiceTriangleArea_swap_right (p q r : Point) :
    twiceTriangleArea p r q = twiceTriangleArea p q r := by
  unfold twiceTriangleArea
  have h :
      (r.1 - p.1) * (q.2 - p.2) - (r.2 - p.2) * (q.1 - p.1)
        = -((q.1 - p.1) * (r.2 - p.2)
            - (q.2 - p.2) * (r.1 - p.1)) := by
    ring
  rw [h, abs_neg]

private lemma twiceTriangleArea_cycle (p q r : Point) :
    twiceTriangleArea q r p = twiceTriangleArea p q r := by
  unfold twiceTriangleArea
  congr 1
  ring

private lemma twiceTriangleArea_le_of_x_sorted
    {a b : ℝ} {p q r : Point}
    (hb : 0 ≤ b)
    (hp : p ∈ RectangleScore.rectangle a b)
    (hq : q ∈ RectangleScore.rectangle a b)
    (hr : r ∈ RectangleScore.rectangle a b)
    (hpq : p.1 ≤ q.1) (hqr : q.1 ≤ r.1) :
    twiceTriangleArea p q r ≤ a * b := by
  rcases (by simpa [RectangleScore.rectangle] using hp) with ⟨hpx, hpy⟩
  rcases (by simpa [RectangleScore.rectangle] using hq) with ⟨hqx, hqy⟩
  rcases (by simpa [RectangleScore.rectangle] using hr) with ⟨hrx, hry⟩
  have hp0x : 0 ≤ p.1 := hpx.1
  have hp0y : 0 ≤ p.2 := hpx.2
  have hpxa : p.1 ≤ a := hpy.1
  have hpyb : p.2 ≤ b := hpy.2
  have hq0x : 0 ≤ q.1 := hqx.1
  have hq0y : 0 ≤ q.2 := hqx.2
  have hqxa : q.1 ≤ a := hqy.1
  have hqyb : q.2 ≤ b := hqy.2
  have hr0x : 0 ≤ r.1 := hrx.1
  have hr0y : 0 ≤ r.2 := hrx.2
  have hrxa : r.1 ≤ a := hry.1
  have hryb : r.2 ≤ b := hry.2
  have hA : 0 ≤ q.1 - p.1 := by linarith
  have hB : 0 ≤ r.1 - q.1 := by linarith
  have hyrq : |r.2 - q.2| ≤ b := by
    rw [abs_le]
    constructor <;> linarith
  have hypq : |p.2 - q.2| ≤ b := by
    rw [abs_le]
    constructor <;> linarith
  have hwidth : r.1 - p.1 ≤ a := by
    linarith
  have hdet :
      (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)
        = (q.1 - p.1) * (r.2 - q.2) + (r.1 - q.1) * (p.2 - q.2) := by
    ring
  calc
    twiceTriangleArea p q r
        = |(q.1 - p.1) * (r.2 - q.2) + (r.1 - q.1) * (p.2 - q.2)| := by
          rw [twiceTriangleArea, hdet]
    _ ≤ |(q.1 - p.1) * (r.2 - q.2)|
        + |(r.1 - q.1) * (p.2 - q.2)| := abs_add_le _ _
    _ = (q.1 - p.1) * |r.2 - q.2| + (r.1 - q.1) * |p.2 - q.2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hA, abs_of_nonneg hB]
    _ ≤ (q.1 - p.1) * b + (r.1 - q.1) * b := by
          exact add_le_add
            (mul_le_mul_of_nonneg_left hyrq hA)
            (mul_le_mul_of_nonneg_left hypq hB)
    _ = (r.1 - p.1) * b := by ring
    _ ≤ a * b := mul_le_mul_of_nonneg_right hwidth hb

private lemma twiceTriangleArea_le_rectangle
    {a b : ℝ} {p q r : Point}
    (hb : 0 ≤ b)
    (hp : p ∈ RectangleScore.rectangle a b)
    (hq : q ∈ RectangleScore.rectangle a b)
    (hr : r ∈ RectangleScore.rectangle a b) :
    twiceTriangleArea p q r ≤ a * b := by
  by_cases hpq : p.1 ≤ q.1
  · by_cases hqr : q.1 ≤ r.1
    · exact twiceTriangleArea_le_of_x_sorted hb hp hq hr hpq hqr
    · have hrq : r.1 ≤ q.1 := le_of_not_ge hqr
      by_cases hpr : p.1 ≤ r.1
      · have h := twiceTriangleArea_le_of_x_sorted
          (a := a) (b := b) (p := p) (q := r) (r := q)
          hb hp hr hq hpr hrq
        simpa [twiceTriangleArea_swap_right] using h
      · have hrp : r.1 ≤ p.1 := le_of_not_ge hpr
        have h := twiceTriangleArea_le_of_x_sorted
          (a := a) (b := b) (p := r) (q := p) (r := q)
          hb hr hp hq hrp hpq
        simpa [← twiceTriangleArea_cycle] using h
  · have hqp : q.1 ≤ p.1 := le_of_not_ge hpq
    by_cases hpr : p.1 ≤ r.1
    · have h := twiceTriangleArea_le_of_x_sorted
        (a := a) (b := b) (p := q) (q := p) (r := r)
        hb hq hp hr hqp hpr
      simpa [twiceTriangleArea_swap_left] using h
    · have hrp : r.1 ≤ p.1 := le_of_not_ge hpr
      by_cases hqr : q.1 ≤ r.1
      · have h := twiceTriangleArea_le_of_x_sorted
          (a := a) (b := b) (p := q) (q := r) (r := p)
          hb hq hr hp hqr hrp
        simpa [twiceTriangleArea_cycle] using h
      · have hrq : r.1 ≤ q.1 := le_of_not_ge hqr
        have h := twiceTriangleArea_le_of_x_sorted
          (a := a) (b := b) (p := r) (q := q) (r := p)
          hb hr hq hp hrq hqp
        have hperm : twiceTriangleArea r q p = twiceTriangleArea p q r := by
          calc
            twiceTriangleArea r q p = twiceTriangleArea q r p :=
              (twiceTriangleArea_swap_left r q p).symm
            _ = twiceTriangleArea p q r := twiceTriangleArea_cycle p q r
        simpa [hperm] using h

/--
Formal version of Lemma `lem:triangle-rectangle` from
`doc/chapters/nmax_two_obstructions.tex`.

If the three triangle vertices lie in the `a × b` rectangle, then the explicit
determinant area is at most `a * b / 2`.
-/
theorem triangleArea_le_rectangle
    {a b : ℝ} {p q r : Point}
    (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : p ∈ RectangleScore.rectangle a b)
    (hq : q ∈ RectangleScore.rectangle a b)
    (hr : r ∈ RectangleScore.rectangle a b) :
    triangleArea p q r ≤ a * b / 2 := by
  unfold triangleArea
  have htwice : twiceTriangleArea p q r ≤ a * b :=
    twiceTriangleArea_le_rectangle hb hp hq hr
  nlinarith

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
