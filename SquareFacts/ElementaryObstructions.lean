import SquareFacts.ElementaryObstructions.Scalar
import SquareFacts.RotatedSquare
import Mathlib.Analysis.LocallyConvex.Separation

namespace SquareFacts

namespace ElementaryObstructions

open RotatedSquare

abbrev Point := RectangleScore.Point

/-- Oriented twice-area determinant of the triangle with vertices `p`, `q`, `r`. -/
def signedTwiceTriangleArea (p q r : Point) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

/-- Twice the usual Euclidean area of the triangle with vertices `p`, `q`, `r`. -/
def twiceTriangleArea (p q r : Point) : ℝ :=
  |signedTwiceTriangleArea p q r|

/-- The usual Euclidean area of the triangle with vertices `p`, `q`, `r`. -/
noncomputable def triangleArea (p q r : Point) : ℝ :=
  twiceTriangleArea p q r / 2

/-- Squared Euclidean distance between two points in coordinates. -/
def sqDistance (p q : Point) : ℝ :=
  (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2

/-- Coordinate dot product of the two sides from `p` to `q` and from `p` to `r`. -/
def dotAt (p q r : Point) : ℝ :=
  (q.1 - p.1) * (r.1 - p.1) + (q.2 - p.2) * (r.2 - p.2)

/-- The dot product at a vertex is symmetric in the two other vertices. -/
lemma dotAt_swap_right (p q r : Point) : dotAt p r q = dotAt p q r := by
  unfold dotAt
  ring

/-- The triangle has no obtuse angle, expressed by nonnegative side dot products. -/
def NonobtuseTriangle (p q r : Point) : Prop :=
  0 ≤ dotAt p q r ∧ 0 ≤ dotAt q p r ∧ 0 ≤ dotAt r p q

lemma NonobtuseTriangle.swap_left
    {p q r : Point} (h : NonobtuseTriangle p q r) :
    NonobtuseTriangle q p r := by
  rcases h with ⟨hp, hq, hr⟩
  exact ⟨by simpa [dotAt_swap_right] using hq,
    by simpa [dotAt_swap_right] using hp,
    by simpa [dotAt_swap_right] using hr⟩

lemma NonobtuseTriangle.rotate_two
    {p q r : Point} (h : NonobtuseTriangle p q r) :
    NonobtuseTriangle r p q := by
  rcases h with ⟨hp, hq, hr⟩
  exact ⟨by simpa [dotAt_swap_right] using hr,
    by simpa [dotAt_swap_right] using hp,
    by simpa [dotAt_swap_right] using hq⟩

lemma NonobtuseTriangle.swap_right
    {p q r : Point} (h : NonobtuseTriangle p q r) :
    NonobtuseTriangle p r q := by
  exact h.rotate_two.swap_left

private lemma abs_convex_combo_lt_half
    {x y a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : |x| < (1 : ℝ) / 2) (hy : |y| < (1 : ℝ) / 2) :
    |a * x + b * y| < (1 : ℝ) / 2 := by
  have htri : |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
  have hax : |a * x| = a * |x| := by
    rw [abs_mul, abs_of_nonneg ha]
  have hby : |b * y| = b * |y| := by
    rw [abs_mul, abs_of_nonneg hb]
  have hsum_lt :
      a * |x| + b * |y| < a * ((1 : ℝ) / 2) + b * ((1 : ℝ) / 2) := by
    by_cases ha0 : a = 0
    · subst a
      have hb1 : b = 1 := by linarith
      subst b
      norm_num
      exact hy
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      by_cases hb0 : b = 0
      · subst b
        have ha1 : a = 1 := by linarith
        subst a
        norm_num
        exact hx
      · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        exact add_lt_add
          (mul_lt_mul_of_pos_left hx ha_pos)
          (mul_lt_mul_of_pos_left hy hb_pos)
  calc
    |a * x + b * y| ≤ |a * x| + |b * y| := htri
    _ = a * |x| + b * |y| := by rw [hax, hby]
    _ < a * ((1 : ℝ) / 2) + b * ((1 : ℝ) / 2) := hsum_lt
    _ = (1 : ℝ) / 2 := by nlinarith

/-- Rotated open unit squares are convex. -/
lemma convex_openUnitSquare (p : Point) (c s : ℝ) :
    Convex ℝ (openUnitSquare p c s) := by
  rw [convex_iff_add_mem]
  intro x hx y hy a b ha hb hab
  rcases (by simpa [openUnitSquare] using hx) with ⟨hxx, hxy⟩
  rcases (by simpa [openUnitSquare] using hy) with ⟨hyx, hyy⟩
  unfold openUnitSquare
  constructor
  · have hcoord :
        (((a • x + b • y : Point).1 - p.1) * c
            + ((a • x + b • y : Point).2 - p.2) * s)
          =
        a * ((x.1 - p.1) * c + (x.2 - p.2) * s)
          + b * ((y.1 - p.1) * c + (y.2 - p.2) * s) := by
      have hb_eq : b = 1 - a := by linarith
      dsimp
      rw [hb_eq]
      ring
    rw [hcoord]
    exact abs_convex_combo_lt_half ha hb hab
      (by simpa [one_div] using hxx)
      (by simpa [one_div] using hyx)
  · have hcoord :
        (-((a • x + b • y : Point).1 - p.1) * s
            + ((a • x + b • y : Point).2 - p.2) * c)
          =
        a * (-(x.1 - p.1) * s + (x.2 - p.2) * c)
          + b * (-(y.1 - p.1) * s + (y.2 - p.2) * c) := by
      have hb_eq : b = 1 - a := by linarith
      dsimp
      rw [hb_eq]
      ring
    rw [hcoord]
    have hxy' :
        |-(x.1 - p.1) * s + (x.2 - p.2) * c| < (1 : ℝ) / 2 := by
      have hrewrite :
          -(x.1 - p.1) * s + (x.2 - p.2) * c =
            (p.1 - x.1) * s + (x.2 - p.2) * c := by ring
      simpa [one_div, hrewrite] using hxy
    have hyy' :
        |-(y.1 - p.1) * s + (y.2 - p.2) * c| < (1 : ℝ) / 2 := by
      have hrewrite :
          -(y.1 - p.1) * s + (y.2 - p.2) * c =
            (p.1 - y.1) * s + (y.2 - p.2) * c := by ring
      simpa [one_div, hrewrite] using hyy
    exact abs_convex_combo_lt_half ha hb hab hxy' hyy'

/--
Strict Hahn-Banach separation for two disjoint rotated open squares.

This is a general convex-separation theorem from mathlib applied to the checked
convexity and openness of `openUnitSquare`.  It is weaker than the finite
separating-axis converse still needed by the center-area argument, but it
formalizes the part of the informal proof that merely asserts the existence of
a separating line for two disjoint square interiors.
-/
theorem exists_strictSeparatingFunctional_openUnitSquare_of_disjoint
    {p q : Point} {c₁ s₁ c₂ s₂ : ℝ}
    (hdisj : Disjoint (openUnitSquare p c₁ s₁) (openUnitSquare q c₂ s₂)) :
    ∃ (f : StrongDual ℝ Point) (u : ℝ),
      (∀ x ∈ openUnitSquare p c₁ s₁, f x < u) ∧
        ∀ y ∈ openUnitSquare q c₂ s₂, u < f y := by
  exact geometric_hahn_banach_open_open
    (convex_openUnitSquare p c₁ s₁) (isOpen_openUnitSquare p c₁ s₁)
    (convex_openUnitSquare q c₂ s₂) (isOpen_openUnitSquare q c₂ s₂)
    hdisj

private lemma exists_local_square_combo_gt_of_lt_half_abs_sum
    {A B M : ℝ} (hM : M < (|A| + |B|) / 2) :
    ∃ α β : ℝ,
      |α| < (1 : ℝ) / 2 ∧ |β| < (1 : ℝ) / 2 ∧ M < α * A + β * B := by
  by_cases hM_neg : M < 0
  · exact ⟨0, 0, by norm_num, by norm_num, by simpa using hM_neg⟩
  have hM_nonneg : 0 ≤ M := le_of_not_gt hM_neg
  let S : ℝ := |A| + |B|
  have hS_pos : 0 < S := by
    dsimp [S]
    nlinarith [hM, hM_nonneg]
  let k : ℝ := (M / S + (1 : ℝ) / 2) / 2
  have hk_nonneg : 0 ≤ k := by
    have hdiv_nonneg : 0 ≤ M / S := div_nonneg hM_nonneg (le_of_lt hS_pos)
    dsimp [k]
    nlinarith
  have hdiv_lt : M / S < (1 : ℝ) / 2 := by
    rw [div_lt_iff₀ hS_pos]
    dsimp [S] at hM ⊢
    nlinarith
  have hk_lt_half : k < (1 : ℝ) / 2 := by
    dsimp [k]
    nlinarith
  have hM_lt_kS : M < k * S := by
    dsimp [k]
    field_simp [ne_of_gt hS_pos]
    nlinarith
  let sx : ℝ := if 0 ≤ A then 1 else -1
  let sy : ℝ := if 0 ≤ B then 1 else -1
  have hsx_abs : |sx| = 1 := by
    dsimp [sx]
    by_cases hA : 0 ≤ A <;> simp [hA]
  have hsy_abs : |sy| = 1 := by
    dsimp [sy]
    by_cases hB : 0 ≤ B <;> simp [hB]
  have hsx_mul : sx * A = |A| := by
    dsimp [sx]
    by_cases hA : 0 ≤ A
    · simp [hA, abs_of_nonneg hA]
    · have hAlt : A < 0 := lt_of_not_ge hA
      have hAle : A ≤ 0 := le_of_lt hAlt
      simp [hA, abs_of_nonpos hAle]
  have hsy_mul : sy * B = |B| := by
    dsimp [sy]
    by_cases hB : 0 ≤ B
    · simp [hB, abs_of_nonneg hB]
    · have hBlt : B < 0 := lt_of_not_ge hB
      have hBle : B ≤ 0 := le_of_lt hBlt
      simp [hB, abs_of_nonpos hBle]
  refine ⟨k * sx, k * sy, ?_, ?_, ?_⟩
  · rw [abs_mul, hsx_abs, mul_one, abs_of_nonneg hk_nonneg]
    exact hk_lt_half
  · rw [abs_mul, hsy_abs, mul_one, abs_of_nonneg hk_nonneg]
    exact hk_lt_half
  · have hvalue : (k * sx) * A + (k * sy) * B = k * S := by
      calc
        (k * sx) * A + (k * sy) * B = k * (sx * A) + k * (sy * B) := by ring
        _ = k * |A| + k * |B| := by rw [hsx_mul, hsy_mul]
        _ = k * S := by dsimp [S]; ring
    rw [hvalue]
    exact hM_lt_kS

/--
Support-function upper bound for a strict half-plane containing a rotated open
unit square.

If every point of the open square lies strictly below `u` for the linear
functional `z ↦ a*z.1 + b*z.2`, then the center value plus the projected
half-width of the square is at most `u`.
-/
lemma linearFunctional_center_add_halfWidth_le_of_openUnitSquare_lt
    {p : Point} {c s a b u : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hside :
      ∀ {z : Point}, z ∈ openUnitSquare p c s → a * z.1 + b * z.2 < u) :
    a * p.1 + b * p.2
        + (|a * c + b * s| + |-(a * s) + b * c|) / 2 ≤ u := by
  by_contra hnot
  have hlt :
      u - (a * p.1 + b * p.2)
        < (|a * c + b * s| + |-(a * s) + b * c|) / 2 := by
    linarith
  obtain ⟨α, β, hα, hβ, hcombo⟩ :=
    exists_local_square_combo_gt_of_lt_half_abs_sum hlt
  let z : Point := (p.1 + α * c - β * s, p.2 + α * s + β * c)
  have hz_mem : z ∈ openUnitSquare p c s := by
    unfold openUnitSquare
    constructor
    · have hcoord : (z.1 - p.1) * c + (z.2 - p.2) * s = α := by
        dsimp [z]
        calc
          ((p.1 + α * c - β * s) - p.1) * c
              + ((p.2 + α * s + β * c) - p.2) * s
              = α * (c ^ 2 + s ^ 2) := by ring
          _ = α := by rw [hcircle]; ring
      simpa [hcoord] using hα
    · have hcoord : (p.1 - z.1) * s + (z.2 - p.2) * c = β := by
        dsimp [z]
        calc
          (p.1 - (p.1 + α * c - β * s)) * s
              + ((p.2 + α * s + β * c) - p.2) * c
              = β * (c ^ 2 + s ^ 2) := by ring
          _ = β := by rw [hcircle]; ring
      simpa [hcoord] using hβ
  have hz_value :
      a * z.1 + b * z.2 =
        a * p.1 + b * p.2
          + (α * (a * c + b * s) + β * (-(a * s) + b * c)) := by
    dsimp [z]
    ring
  have hz_lt : a * z.1 + b * z.2 < u := hside hz_mem
  linarith

/--
Support-function lower bound for a strict half-plane containing a rotated open
unit square on the upper side.
-/
lemma linearFunctional_center_sub_halfWidth_ge_of_lt_openUnitSquare
    {p : Point} {c s a b u : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hside :
      ∀ {z : Point}, z ∈ openUnitSquare p c s → u < a * z.1 + b * z.2) :
    u ≤ a * p.1 + b * p.2
        - (|a * c + b * s| + |-(a * s) + b * c|) / 2 := by
  have hside_neg :
      ∀ {z : Point}, z ∈ openUnitSquare p c s → (-a) * z.1 + (-b) * z.2 < -u := by
    intro z hz
    have h := hside hz
    linarith
  have hupper :=
    linearFunctional_center_add_halfWidth_le_of_openUnitSquare_lt
      (p := p) (c := c) (s := s) (a := -a) (b := -b) (u := -u)
      hcircle hside_neg
  have hwidth :
      |(-a) * c + (-b) * s| + |-((-a) * s) + (-b) * c|
        = |a * c + b * s| + |-(a * s) + b * c| := by
    have h₁ : (-a) * c + (-b) * s = -(a * c + b * s) := by ring
    have h₂ : -((-a) * s) + (-b) * c = - (-(a * s) + b * c) := by ring
    rw [h₁, h₂, abs_neg, abs_neg]
  rw [hwidth] at hupper
  linarith

/--
Projected half-width gap forced by a strict separating line for two rotated
open unit squares.

This is the support-function consequence of a separator in an arbitrary
direction.  The still-open finite-axis theorem has to show that, for two
rotated squares, such a separating direction can be replaced by one of the four
displayed square axes.
-/
theorem linearFunctional_halfWidth_sum_le_center_projection_of_strictSeparates_openUnitSquare
    {p q : Point} {c₁ s₁ c₂ s₂ a b u : ℝ}
    (hcircle₁ : c₁ ^ 2 + s₁ ^ 2 = 1)
    (hcircle₂ : c₂ ^ 2 + s₂ ^ 2 = 1)
    (hsep :
      (∀ {z : Point}, z ∈ openUnitSquare p c₁ s₁ → a * z.1 + b * z.2 < u) ∧
        ∀ {z : Point}, z ∈ openUnitSquare q c₂ s₂ → u < a * z.1 + b * z.2) :
    (|a * c₁ + b * s₁| + |-(a * s₁) + b * c₁|) / 2
        + (|a * c₂ + b * s₂| + |-(a * s₂) + b * c₂|) / 2
      ≤ a * (q.1 - p.1) + b * (q.2 - p.2) := by
  have hp_upper :=
    linearFunctional_center_add_halfWidth_le_of_openUnitSquare_lt
      (p := p) (c := c₁) (s := s₁) (a := a) (b := b) (u := u)
      hcircle₁ hsep.1
  have hq_lower :=
    linearFunctional_center_sub_halfWidth_ge_of_lt_openUnitSquare
      (p := q) (c := c₂) (s := s₂) (a := a) (b := b) (u := u)
      hcircle₂ hsep.2
  linarith

private lemma strongDual_apply_eq_coord (f : StrongDual ℝ Point) (z : Point) :
    f z = f ((1, 0) : Point) * z.1 + f ((0, 1) : Point) * z.2 := by
  let e₁ : Point := (1, 0)
  let e₂ : Point := (0, 1)
  have hz : z = z.1 • e₁ + z.2 • e₂ := by
    ext <;> simp [e₁, e₂]
  calc
    f z = f (z.1 • e₁ + z.2 • e₂) := congrArg f hz
    _ = f (z.1 • e₁) + f (z.2 • e₂) := by rw [map_add]
    _ = z.1 • f e₁ + z.2 • f e₂ := by rw [map_smul, map_smul]
    _ = f ((1, 0) : Point) * z.1 + f ((0, 1) : Point) * z.2 := by
      dsimp [e₁, e₂]
      ring

/--
Scalar support-function consequence of disjointness for two rotated open
squares.

Combining Hahn-Banach separation, coordinate expansion of a linear functional
on `ℝ × ℝ`, and the support-function calculation above, any two disjoint
rotated open squares have some nonzero direction `(a,b)` in which the center
projection is at least the sum of their projected half-widths.
-/
theorem exists_linearFunctional_halfWidth_sum_le_center_projection_of_disjoint_openUnitSquare
    {p q : Point} {c₁ s₁ c₂ s₂ : ℝ}
    (hcircle₁ : c₁ ^ 2 + s₁ ^ 2 = 1)
    (hcircle₂ : c₂ ^ 2 + s₂ ^ 2 = 1)
    (hdisj : Disjoint (openUnitSquare p c₁ s₁) (openUnitSquare q c₂ s₂)) :
    ∃ a b : ℝ,
      (a ≠ 0 ∨ b ≠ 0) ∧
      (|a * c₁ + b * s₁| + |-(a * s₁) + b * c₁|) / 2
          + (|a * c₂ + b * s₂| + |-(a * s₂) + b * c₂|) / 2
        ≤ a * (q.1 - p.1) + b * (q.2 - p.2) := by
  obtain ⟨f, u, hleft, hright⟩ :=
    exists_strictSeparatingFunctional_openUnitSquare_of_disjoint hdisj
  let a : ℝ := f ((1, 0) : Point)
  let b : ℝ := f ((0, 1) : Point)
  have hsep :
      (∀ {z : Point}, z ∈ openUnitSquare p c₁ s₁ → a * z.1 + b * z.2 < u) ∧
        ∀ {z : Point}, z ∈ openUnitSquare q c₂ s₂ → u < a * z.1 + b * z.2 := by
    constructor
    · intro z hz
      have hz_lt : f z < u := hleft z hz
      simpa [a, b, strongDual_apply_eq_coord f z] using hz_lt
    · intro z hz
      have hz_gt : u < f z := hright z hz
      simpa [a, b, strongDual_apply_eq_coord f z] using hz_gt
  have hnonzero : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hzero
    have ha0 : a = 0 := by
      by_contra ha
      exact hzero (Or.inl ha)
    have hb0 : b = 0 := by
      by_contra hb
      exact hzero (Or.inr hb)
    have hp_lt : a * p.1 + b * p.2 < u :=
      hsep.1 (center_mem_openUnitSquare p c₁ s₁)
    have hq_gt : u < a * q.1 + b * q.2 :=
      hsep.2 (center_mem_openUnitSquare q c₂ s₂)
    rw [ha0, hb0] at hp_lt hq_gt
    norm_num at hp_lt hq_gt
    linarith
  exact ⟨a, b, hnonzero,
    linearFunctional_halfWidth_sum_le_center_projection_of_strictSeparates_openUnitSquare
      hcircle₁ hcircle₂ hsep⟩

/--
Unit-direction form of the scalar support-function consequence of disjointness.

The preceding theorem produces a nonzero scalar direction.  Since the support
inequality is positively homogeneous in that direction, this version normalizes
the coefficients to lie on the unit circle.
-/
theorem exists_unitDirection_halfWidth_sum_le_center_projection_of_disjoint_openUnitSquare
    {p q : Point} {c₁ s₁ c₂ s₂ : ℝ}
    (hcircle₁ : c₁ ^ 2 + s₁ ^ 2 = 1)
    (hcircle₂ : c₂ ^ 2 + s₂ ^ 2 = 1)
    (hdisj : Disjoint (openUnitSquare p c₁ s₁) (openUnitSquare q c₂ s₂)) :
    ∃ a b : ℝ,
      a ^ 2 + b ^ 2 = 1 ∧
      (|a * c₁ + b * s₁| + |-(a * s₁) + b * c₁|) / 2
          + (|a * c₂ + b * s₂| + |-(a * s₂) + b * c₂|) / 2
        ≤ a * (q.1 - p.1) + b * (q.2 - p.2) := by
  obtain ⟨a, b, hnonzero, hineq⟩ :=
    exists_linearFunctional_halfWidth_sum_le_center_projection_of_disjoint_openUnitSquare
      hcircle₁ hcircle₂ hdisj
  let n : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  have hsum_pos : 0 < a ^ 2 + b ^ 2 := by
    by_contra hnot
    have hle : a ^ 2 + b ^ 2 ≤ 0 := le_of_not_gt hnot
    have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    rcases hnonzero with ha | hb
    · exact ha ha0
    · exact hb hb0
  have hn_pos : 0 < n := by
    dsimp [n]
    exact Real.sqrt_pos.2 hsum_pos
  let μ : ℝ := 1 / n
  have hμ_pos : 0 < μ := by
    dsimp [μ]
    positivity
  have hμ_nonneg : 0 ≤ μ := le_of_lt hμ_pos
  let A : ℝ := μ * a
  let B : ℝ := μ * b
  have hunit : A ^ 2 + B ^ 2 = 1 := by
    have hn_sq : n ^ 2 = a ^ 2 + b ^ 2 := by
      dsimp [n]
      exact Real.sq_sqrt (le_of_lt hsum_pos)
    dsimp [A, B, μ]
    field_simp [ne_of_gt hn_pos]
    nlinarith
  let L : ℝ :=
    (|a * c₁ + b * s₁| + |-(a * s₁) + b * c₁|) / 2
      + (|a * c₂ + b * s₂| + |-(a * s₂) + b * c₂|) / 2
  let R : ℝ := a * (q.1 - p.1) + b * (q.2 - p.2)
  have hineqLR : L ≤ R := by
    simpa [L, R] using hineq
  have hscaled : μ * L ≤ μ * R :=
    mul_le_mul_of_nonneg_left hineqLR hμ_nonneg
  have hleft :
      (|A * c₁ + B * s₁| + |-(A * s₁) + B * c₁|) / 2
          + (|A * c₂ + B * s₂| + |-(A * s₂) + B * c₂|) / 2 =
        μ * L := by
    have h₁ : |A * c₁ + B * s₁| = μ * |a * c₁ + b * s₁| := by
      have harg : A * c₁ + B * s₁ = μ * (a * c₁ + b * s₁) := by
        dsimp [A, B]
        ring
      rw [harg, abs_mul, abs_of_nonneg hμ_nonneg]
    have h₂ : |-(A * s₁) + B * c₁| = μ * |-(a * s₁) + b * c₁| := by
      have harg : -(A * s₁) + B * c₁ = μ * (-(a * s₁) + b * c₁) := by
        dsimp [A, B]
        ring
      rw [harg, abs_mul, abs_of_nonneg hμ_nonneg]
    have h₃ : |A * c₂ + B * s₂| = μ * |a * c₂ + b * s₂| := by
      have harg : A * c₂ + B * s₂ = μ * (a * c₂ + b * s₂) := by
        dsimp [A, B]
        ring
      rw [harg, abs_mul, abs_of_nonneg hμ_nonneg]
    have h₄ : |-(A * s₂) + B * c₂| = μ * |-(a * s₂) + b * c₂| := by
      have harg : -(A * s₂) + B * c₂ = μ * (-(a * s₂) + b * c₂) := by
        dsimp [A, B]
        ring
      rw [harg, abs_mul, abs_of_nonneg hμ_nonneg]
    rw [h₁, h₂, h₃, h₄]
    dsimp [L]
    ring
  have hright :
      A * (q.1 - p.1) + B * (q.2 - p.2) = μ * R := by
    dsimp [A, B, R]
    ring
  refine ⟨A, B, hunit, ?_⟩
  rw [hleft, hright]
  exact hscaled

/--
The projected half-width of a rotated unit square is strictly positive in every
unit direction.
-/
lemma linearFunctional_halfWidth_pos_of_unitDirection
    {a b c s : ℝ}
    (hunit : a ^ 2 + b ^ 2 = 1)
    (hcircle : c ^ 2 + s ^ 2 = 1) :
    0 < (|a * c + b * s| + |-(a * s) + b * c|) / 2 := by
  let X : ℝ := a * c + b * s
  let Y : ℝ := -(a * s) + b * c
  have hsq : X ^ 2 + Y ^ 2 = 1 := by
    dsimp [X, Y]
    nlinarith [hunit, hcircle]
  have hsum_pos : 0 < |X| + |Y| := by
    by_contra hnot
    have hle : |X| + |Y| ≤ 0 := le_of_not_gt hnot
    have hXabs : |X| = 0 := by
      have hXle : |X| ≤ 0 := by nlinarith [abs_nonneg X, abs_nonneg Y]
      exact le_antisymm hXle (abs_nonneg X)
    have hYabs : |Y| = 0 := by
      have hYle : |Y| ≤ 0 := by nlinarith [abs_nonneg X, abs_nonneg Y]
      exact le_antisymm hYle (abs_nonneg Y)
    have hX0 : X = 0 := abs_eq_zero.mp hXabs
    have hY0 : Y = 0 := abs_eq_zero.mp hYabs
    nlinarith
  dsimp [X, Y] at hsum_pos
  nlinarith

/--
The sum of the two projected half-widths in a unit direction is strictly
positive.
-/
lemma linearFunctional_halfWidth_sum_pos_of_unitDirection
    {a b c₁ s₁ c₂ s₂ : ℝ}
    (hunit : a ^ 2 + b ^ 2 = 1)
    (hcircle₁ : c₁ ^ 2 + s₁ ^ 2 = 1)
    (hcircle₂ : c₂ ^ 2 + s₂ ^ 2 = 1) :
    0 <
      (|a * c₁ + b * s₁| + |-(a * s₁) + b * c₁|) / 2
        + (|a * c₂ + b * s₂| + |-(a * s₂) + b * c₂|) / 2 := by
  have h₁ :=
    linearFunctional_halfWidth_pos_of_unitDirection
      (a := a) (b := b) (c := c₁) (s := s₁) hunit hcircle₁
  have h₂ :=
    linearFunctional_halfWidth_pos_of_unitDirection
      (a := a) (b := b) (c := c₂) (s := s₂) hunit hcircle₂
  positivity

private lemma one_le_abs_add_abs_of_sq_sum_eq_one
    {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    1 ≤ |x| + |y| := by
  have hnonneg : 0 ≤ |x| + |y| := by positivity
  have hsquares :
      (1 : ℝ) ^ 2 ≤ (|x| + |y|) ^ 2 := by
    calc
      (1 : ℝ) ^ 2 = x ^ 2 + y ^ 2 := by rw [h]; ring
      _ = |x| ^ 2 + |y| ^ 2 := by rw [sq_abs, sq_abs]
      _ ≤ (|x| + |y|) ^ 2 := by
        nlinarith [mul_nonneg (abs_nonneg x) (abs_nonneg y)]
  exact (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hnonneg).1 hsquares

/--
The projected half-width of a rotated unit square is at least `1 / 2` in every
unit direction.
-/
lemma linearFunctional_halfWidth_ge_half_of_unitDirection
    {a b c s : ℝ}
    (hunit : a ^ 2 + b ^ 2 = 1)
    (hcircle : c ^ 2 + s ^ 2 = 1) :
    (1 : ℝ) / 2 ≤ (|a * c + b * s| + |-(a * s) + b * c|) / 2 := by
  let X : ℝ := a * c + b * s
  let Y : ℝ := -(a * s) + b * c
  have hsq : X ^ 2 + Y ^ 2 = 1 := by
    dsimp [X, Y]
    nlinarith [hunit, hcircle]
  have hsum : 1 ≤ |X| + |Y| :=
    one_le_abs_add_abs_of_sq_sum_eq_one hsq
  dsimp [X, Y] at hsum
  nlinarith

/--
Two rotated unit squares have total projected half-width at least `1` in every
unit direction.
-/
lemma linearFunctional_halfWidth_sum_ge_one_of_unitDirection
    {a b c₁ s₁ c₂ s₂ : ℝ}
    (hunit : a ^ 2 + b ^ 2 = 1)
    (hcircle₁ : c₁ ^ 2 + s₁ ^ 2 = 1)
    (hcircle₂ : c₂ ^ 2 + s₂ ^ 2 = 1) :
    1 ≤
      (|a * c₁ + b * s₁| + |-(a * s₁) + b * c₁|) / 2
        + (|a * c₂ + b * s₂| + |-(a * s₂) + b * c₂|) / 2 := by
  have h₁ :=
    linearFunctional_halfWidth_ge_half_of_unitDirection
      (a := a) (b := b) (c := c₁) (s := s₁) hunit hcircle₁
  have h₂ :=
    linearFunctional_halfWidth_ge_half_of_unitDirection
      (a := a) (b := b) (c := c₂) (s := s₂) hunit hcircle₂
  linarith

/--
The projected half-width of a square in its negative displayed second-axis
direction is `1 / 2`.
-/
lemma linearFunctional_halfWidth_negSecondAxis_self
    {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1) :
    (|s * c + (-c) * s| + |-(s * s) + (-c) * c|) / 2 = (1 : ℝ) / 2 := by
  have hfirst : s * c + (-c) * s = 0 := by ring
  have hsecond : -(s * s) + (-c) * c = -(1 : ℝ) := by
    nlinarith [hcircle]
  rw [hfirst, hsecond]
  norm_num

/--
Projected half-width of a second square in the negative displayed second-axis
direction of the first, rewritten in the relative-orientation form used by the
finite-axis separation statements.
-/
lemma linearFunctional_halfWidth_negSecondAxis_other
    {c s c' s' : ℝ} :
    (|s * c' + (-c) * s'| + |-(s * s') + (-c) * c'|) / 2 =
      (|c' * c + s' * s| + |-(c' * s) + s' * c|) / 2 := by
  have hfirst : s * c' + (-c) * s' = - (-(c' * s) + s' * c) := by ring
  have hsecond : -(s * s') + (-c) * c' = -(c' * c + s' * s) := by ring
  rw [hfirst, hsecond, abs_neg, abs_neg]
  ring

/-- Span of three real coordinates. -/
def span3 (x y z : ℝ) : ℝ :=
  max x (max y z) - min x (min y z)

/-- Horizontal span of three coordinate points. -/
def horizontalSpan3 (p q r : Point) : ℝ :=
  span3 p.1 q.1 r.1

/-- Vertical span of three coordinate points. -/
def verticalSpan3 (p q r : Point) : ℝ :=
  span3 p.2 q.2 r.2

private lemma abs_sub_le_of_mem_span
    {x y lo hi : ℝ}
    (hlox : lo ≤ x) (hxhi : x ≤ hi)
    (hloy : lo ≤ y) (hyhi : y ≤ hi) :
    |x - y| ≤ hi - lo := by
  rw [abs_le]
  constructor <;> linarith

lemma span3_nonneg (x y z : ℝ) : 0 ≤ span3 x y z := by
  unfold span3
  have hlohi : min x (min y z) ≤ max x (max y z) :=
    le_trans (min_le_left _ _) (le_max_left _ _)
  linarith

lemma span3_swap_left (x y z : ℝ) : span3 y x z = span3 x y z := by
  simp [span3, max_left_comm, min_left_comm]

lemma span3_swap_right (x y z : ℝ) : span3 x z y = span3 x y z := by
  simp [span3, max_comm, min_comm]

lemma span3_eq_right_sub_left_of_le
    {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) :
    span3 x y z = z - x := by
  have hxz : x ≤ z := le_trans hxy hyz
  simp [span3, hxy, hyz, hxz]

lemma verticalSpan3_eq_right_sub_left_of_le
    {p q r : Point} (hpq : p.2 ≤ q.2) (hqr : q.2 ≤ r.2) :
    verticalSpan3 p q r = r.2 - p.2 := by
  simpa [verticalSpan3] using
    span3_eq_right_sub_left_of_le (x := p.2) (y := q.2) (z := r.2) hpq hqr

lemma span3_sub_right (x y z t : ℝ) :
    span3 (x - t) (y - t) (z - t) = span3 x y z := by
  unfold span3
  rw [max_sub_sub_right, max_sub_sub_right, min_sub_sub_right, min_sub_sub_right]
  ring

lemma abs_sub_left_mid_le_span3 (x y z : ℝ) : |x - y| ≤ span3 x y z := by
  unfold span3
  exact abs_sub_le_of_mem_span
    (min_le_left _ _)
    (le_max_left _ _)
    (le_trans (min_le_right x (min y z)) (min_le_left y z))
    (le_trans (le_max_left _ _) (le_max_right _ _))

lemma abs_sub_left_right_le_span3 (x y z : ℝ) : |x - z| ≤ span3 x y z := by
  unfold span3
  exact abs_sub_le_of_mem_span
    (min_le_left _ _)
    (le_max_left _ _)
    (le_trans (min_le_right _ _) (min_le_right _ _))
    (le_trans (le_max_right _ _) (le_max_right _ _))

lemma abs_sub_mid_right_le_span3 (x y z : ℝ) : |y - z| ≤ span3 x y z := by
  unfold span3
  exact abs_sub_le_of_mem_span
    (le_trans (min_le_right x (min y z)) (min_le_left y z))
    (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (min_le_right _ _) (min_le_right _ _))
    (le_trans (le_max_right _ _) (le_max_right _ _))

private lemma abs_add_eq_abs_sub_of_mul_nonpos
    {x y : ℝ} (hxy : x * y ≤ 0) :
    |x| + |y| = |x - y| := by
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · have hprod_nonneg : 0 ≤ x * y := mul_nonneg hx hy
      have hprod_eq : x * y = 0 := le_antisymm hxy hprod_nonneg
      rcases mul_eq_zero.mp hprod_eq with rfl | rfl
      · simp
      · simp [abs_of_nonneg hx]
    · have hylt : y < 0 := lt_of_not_ge hy
      have hy_nonpos : y ≤ 0 := le_of_lt hylt
      have hdiff_nonneg : 0 ≤ x - y := by linarith
      rw [abs_of_nonneg hx, abs_of_nonpos hy_nonpos, abs_of_nonneg hdiff_nonneg]
      ring
  · have hxlt : x < 0 := lt_of_not_ge hx
    by_cases hy : 0 ≤ y
    · have hx_nonpos : x ≤ 0 := le_of_lt hxlt
      have hdiff_nonpos : x - y ≤ 0 := by linarith
      rw [abs_of_nonpos hx_nonpos, abs_of_nonneg hy, abs_of_nonpos hdiff_nonpos]
      ring
    · have hylt : y < 0 := lt_of_not_ge hy
      have hprod_pos : 0 < x * y := mul_pos_of_neg_of_neg hxlt hylt
      exact False.elim ((not_lt_of_ge hxy) hprod_pos)

lemma abs_add_le_span3_zero_of_mul_nonpos
    {x y : ℝ} (hxy : x * y ≤ 0) :
    |x| + |y| ≤ span3 0 x y := by
  rw [abs_add_eq_abs_sub_of_mul_nonpos hxy]
  exact abs_sub_mid_right_le_span3 0 x y

private lemma span3_le_of_bounds
    {x y z lo hi : ℝ}
    (hlox : lo ≤ x) (hxhi : x ≤ hi)
    (hloy : lo ≤ y) (hyhi : y ≤ hi)
    (hloz : lo ≤ z) (hzhi : z ≤ hi) :
    span3 x y z ≤ hi - lo := by
  unfold span3
  have hmax : max x (max y z) ≤ hi := max_le hxhi (max_le hyhi hzhi)
  have hmin : lo ≤ min x (min y z) := le_min hlox (le_min hloy hloz)
  linarith

private lemma left_sub_min_mem_Icc_span3 (x y z : ℝ) :
    x - min x (min y z) ∈ Set.Icc 0 (span3 x y z) := by
  unfold span3
  exact ⟨sub_nonneg.mpr (min_le_left _ _), by linarith [le_max_left x (max y z)]⟩

private lemma middle_sub_min_mem_Icc_span3 (x y z : ℝ) :
    y - min x (min y z) ∈ Set.Icc 0 (span3 x y z) := by
  unfold span3
  have hmin : min x (min y z) ≤ y :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hmax : y ≤ max x (max y z) :=
    le_trans (le_max_left y z) (le_max_right x (max y z))
  exact ⟨sub_nonneg.mpr hmin, by linarith⟩

private lemma right_sub_min_mem_Icc_span3 (x y z : ℝ) :
    z - min x (min y z) ∈ Set.Icc 0 (span3 x y z) := by
  unfold span3
  have hmin : min x (min y z) ≤ z :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have hmax : z ≤ max x (max y z) :=
    le_trans (le_max_right y z) (le_max_right x (max y z))
  exact ⟨sub_nonneg.mpr hmin, by linarith⟩

private lemma firstPoint_translateFromLowerLeft_mem_span3Rectangle
    (p q r : Point) :
    translateFromCenter
        ((min p.1 (min q.1 r.1), min p.2 (min q.2 r.2)) : Point) p ∈
      RectangleScore.rectangle (horizontalSpan3 p q r) (verticalSpan3 p q r) := by
  change p.1 - min p.1 (min q.1 r.1) ∈
      Set.Icc 0 (horizontalSpan3 p q r) ∧
    p.2 - min p.2 (min q.2 r.2) ∈ Set.Icc 0 (verticalSpan3 p q r)
  exact ⟨by simpa [horizontalSpan3] using left_sub_min_mem_Icc_span3 p.1 q.1 r.1,
    by simpa [verticalSpan3] using left_sub_min_mem_Icc_span3 p.2 q.2 r.2⟩

private lemma secondPoint_translateFromLowerLeft_mem_span3Rectangle
    (p q r : Point) :
    translateFromCenter
        ((min p.1 (min q.1 r.1), min p.2 (min q.2 r.2)) : Point) q ∈
      RectangleScore.rectangle (horizontalSpan3 p q r) (verticalSpan3 p q r) := by
  change q.1 - min p.1 (min q.1 r.1) ∈
      Set.Icc 0 (horizontalSpan3 p q r) ∧
    q.2 - min p.2 (min q.2 r.2) ∈ Set.Icc 0 (verticalSpan3 p q r)
  exact ⟨by simpa [horizontalSpan3] using middle_sub_min_mem_Icc_span3 p.1 q.1 r.1,
    by simpa [verticalSpan3] using middle_sub_min_mem_Icc_span3 p.2 q.2 r.2⟩

private lemma thirdPoint_translateFromLowerLeft_mem_span3Rectangle
    (p q r : Point) :
    translateFromCenter
        ((min p.1 (min q.1 r.1), min p.2 (min q.2 r.2)) : Point) r ∈
      RectangleScore.rectangle (horizontalSpan3 p q r) (verticalSpan3 p q r) := by
  change r.1 - min p.1 (min q.1 r.1) ∈
      Set.Icc 0 (horizontalSpan3 p q r) ∧
    r.2 - min p.2 (min q.2 r.2) ∈ Set.Icc 0 (verticalSpan3 p q r)
  exact ⟨by simpa [horizontalSpan3] using right_sub_min_mem_Icc_span3 p.1 q.1 r.1,
    by simpa [verticalSpan3] using right_sub_min_mem_Icc_span3 p.2 q.2 r.2⟩

private lemma rectangle_mem_of_width_le
    {W H w : ℝ} {p : Point} (hW : W ≤ w)
    (hp : p ∈ RectangleScore.rectangle W H) :
    p ∈ RectangleScore.rectangle w H := by
  rcases (by simpa [RectangleScore.rectangle] using hp) with ⟨hlo, hhi⟩
  simpa [RectangleScore.rectangle] using ⟨hlo, ⟨le_trans hhi.1 hW, hhi.2⟩⟩

lemma horizontalSpan3_le_rectangle
    {a b : ℝ} {p q r : Point}
    (hp : p ∈ RectangleScore.rectangle a b)
    (hq : q ∈ RectangleScore.rectangle a b)
    (hr : r ∈ RectangleScore.rectangle a b) :
    horizontalSpan3 p q r ≤ a := by
  rcases (by simpa [RectangleScore.rectangle] using hp) with ⟨hpx, hpy⟩
  rcases (by simpa [RectangleScore.rectangle] using hq) with ⟨hqx, hqy⟩
  rcases (by simpa [RectangleScore.rectangle] using hr) with ⟨hrx, hry⟩
  simpa [horizontalSpan3] using
    span3_le_of_bounds
      (x := p.1) (y := q.1) (z := r.1) (lo := 0) (hi := a)
      hpx.1 hpy.1 hqx.1 hqy.1 hrx.1 hry.1

lemma verticalSpan3_le_rectangle
    {a b : ℝ} {p q r : Point}
    (hp : p ∈ RectangleScore.rectangle a b)
    (hq : q ∈ RectangleScore.rectangle a b)
    (hr : r ∈ RectangleScore.rectangle a b) :
    verticalSpan3 p q r ≤ b := by
  rcases (by simpa [RectangleScore.rectangle] using hp) with ⟨hpx, hpy⟩
  rcases (by simpa [RectangleScore.rectangle] using hq) with ⟨hqx, hqy⟩
  rcases (by simpa [RectangleScore.rectangle] using hr) with ⟨hrx, hry⟩
  simpa [verticalSpan3] using
    span3_le_of_bounds
      (x := p.2) (y := q.2) (z := r.2) (lo := 0) (hi := b)
      hpx.2 hpy.2 hqx.2 hqy.2 hrx.2 hry.2

lemma horizontal_gap_le_rectangle_width
    {a b : ℝ} {p q : Point}
    (hp : p ∈ RectangleScore.rectangle a b)
    (hq : q ∈ RectangleScore.rectangle a b) :
    |q.1 - p.1| ≤ a := by
  rcases (by simpa [RectangleScore.rectangle] using hp) with ⟨hplo, hphi⟩
  rcases (by simpa [RectangleScore.rectangle] using hq) with ⟨hqlo, hqhi⟩
  simpa using abs_sub_le_of_mem_span hqlo.1 hqhi.1 hplo.1 hphi.1

lemma vertical_gap_le_rectangle_height
    {a b : ℝ} {p q : Point}
    (hp : p ∈ RectangleScore.rectangle a b)
    (hq : q ∈ RectangleScore.rectangle a b) :
    q.2 - p.2 ≤ b := by
  rcases (by simpa [RectangleScore.rectangle] using hp) with ⟨hplo, _hphi⟩
  rcases (by simpa [RectangleScore.rectangle] using hq) with ⟨_hqlo, hqhi⟩
  have hp0y : 0 ≤ p.2 := hplo.2
  have hqyb : q.2 ≤ b := hqhi.2
  linarith

lemma sqDistance_comm (p q : Point) : sqDistance p q = sqDistance q p := by
  unfold sqDistance
  ring

lemma sqDistance_nonneg (p q : Point) : 0 ≤ sqDistance p q := by
  unfold sqDistance
  nlinarith [sq_nonneg (q.1 - p.1), sq_nonneg (q.2 - p.2)]

lemma two_mul_dotAt_eq_sqDistances (p q r : Point) :
    2 * dotAt p q r = sqDistance p q + sqDistance p r - sqDistance q r := by
  unfold dotAt sqDistance
  ring

lemma dotAt_leftEndpoint_eq_sqDistance_sub_middleDot
    (p m q : Point) :
    dotAt p m q = sqDistance p m - dotAt m p q := by
  unfold dotAt sqDistance
  ring

lemma dotAt_rightEndpoint_eq_sqDistance_sub_middleDot
    (p m q : Point) :
    dotAt q m p = sqDistance q m - dotAt m p q := by
  unfold dotAt sqDistance
  ring

lemma endpoint_dots_nonneg_of_middleDot_nonpos
    {p m q : Point}
    (hmiddle : dotAt m p q ≤ 0) :
    0 ≤ dotAt p m q ∧ 0 ≤ dotAt q m p := by
  have hp_nonneg : 0 ≤ sqDistance p m := sqDistance_nonneg p m
  have hq_nonneg : 0 ≤ sqDistance q m := sqDistance_nonneg q m
  rw [dotAt_leftEndpoint_eq_sqDistance_sub_middleDot p m q,
    dotAt_rightEndpoint_eq_sqDistance_sub_middleDot p m q]
  constructor <;> nlinarith

lemma signedTwiceTriangleArea_sq_eq (p q r : Point) :
    signedTwiceTriangleArea p q r ^ 2 =
      sqDistance p q * sqDistance p r - dotAt p q r ^ 2 := by
  unfold signedTwiceTriangleArea sqDistance dotAt
  ring

lemma triangleArea_sq_eq (p q r : Point) :
    triangleArea p q r ^ 2 = signedTwiceTriangleArea p q r ^ 2 / 4 := by
  unfold triangleArea twiceTriangleArea
  have hsq : |signedTwiceTriangleArea p q r| ^ 2 = signedTwiceTriangleArea p q r ^ 2 :=
    sq_abs _
  nlinarith

lemma triangleArea_nonneg (p q r : Point) : 0 ≤ triangleArea p q r := by
  unfold triangleArea twiceTriangleArea
  positivity

lemma twiceTriangleArea_eq_two_mul_triangleArea (p q r : Point) :
    twiceTriangleArea p q r = 2 * triangleArea p q r := by
  unfold triangleArea
  ring

lemma sqDistance_eq_sum_sub_two_dot (p q r : Point) :
    sqDistance q r = sqDistance p q + sqDistance p r - 2 * dotAt p q r := by
  unfold sqDistance dotAt
  ring

private lemma mul_sub_sq_ge_diagonal_term_of_nonpos_dot
    {u v d w : ℝ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hd : d ≤ 0)
    (hw : w = u + v - 2 * d) :
    w * (4 - w) / 4 ≤ u * v - d ^ 2 := by
  have hA : 0 ≤ u - 1 := by linarith
  have hB : 0 ≤ v - 1 := by linarith
  have ht : 0 ≤ -d := by linarith
  have hAB : 0 ≤ (u - 1) * (v - 1) := mul_nonneg hA hB
  have hsum : 0 ≤ (u - 1) + (v - 1) := add_nonneg hA hB
  have hsumt : 0 ≤ ((u - 1) + (v - 1)) * (-d) := mul_nonneg hsum ht
  have hsq : 0 ≤ ((u - 1) + (v - 1)) ^ 2 := sq_nonneg _
  have hid :
      u * v - d ^ 2 - w * (4 - w) / 4 =
        (u - 1) + (v - 1) + (u - 1) * (v - 1)
          + ((u - 1) + (v - 1)) ^ 2 / 4
          + ((u - 1) + (v - 1)) * (-d) := by
    rw [hw]
    ring
  nlinarith

private lemma diagonal_term_antitone_on_two_four
    {w R : ℝ}
    (hw2 : 2 ≤ w) (hwR : w ≤ R) :
    R * (4 - R) ≤ w * (4 - w) := by
  have hRw : 0 ≤ R - w := by linarith
  have hsum : 0 ≤ R + w - 4 := by linarith
  have hdiff :
      w * (4 - w) - R * (4 - R) = (R - w) * (R + w - 4) := by
    ring
  have hnonneg : 0 ≤ (R - w) * (R + w - 4) := mul_nonneg hRw hsum
  nlinarith

theorem triangleArea_sq_ge_diagonal_term_of_obtuse_at
    {p q r : Point} {R : ℝ}
    (hpq : 1 ≤ sqDistance p q)
    (hpr : 1 ≤ sqDistance p r)
    (hdot : dotAt p q r ≤ 0)
    (hqr_le : sqDistance q r ≤ R) :
    R * (4 - R) / 16 ≤ triangleArea p q r ^ 2 := by
  set u : ℝ := sqDistance p q
  set v : ℝ := sqDistance p r
  set d : ℝ := dotAt p q r
  set w : ℝ := sqDistance q r
  have hu : 1 ≤ u := by simpa [u] using hpq
  have hv : 1 ≤ v := by simpa [v] using hpr
  have hd : d ≤ 0 := by simpa [d] using hdot
  have hw_eq : w = u + v - 2 * d := by
    simpa [u, v, d, w] using sqDistance_eq_sum_sub_two_dot p q r
  have hw2 : 2 ≤ w := by nlinarith
  have hwR : w ≤ R := by simpa [w] using hqr_le
  have halg :
      w * (4 - w) / 4 ≤ u * v - d ^ 2 :=
    mul_sub_sq_ge_diagonal_term_of_nonpos_dot hu hv hd hw_eq
  have hmono : R * (4 - R) ≤ w * (4 - w) :=
    diagonal_term_antitone_on_two_four hw2 hwR
  have harea_eq : triangleArea p q r ^ 2 = (u * v - d ^ 2) / 4 := by
    rw [triangleArea_sq_eq, signedTwiceTriangleArea_sq_eq]
  calc
    R * (4 - R) / 16 ≤ (u * v - d ^ 2) / 4 := by nlinarith
    _ = triangleArea p q r ^ 2 := harea_eq.symm

private lemma mul_sub_sq_ge_one_of_nonobtuse_side_ge_two
    {u v d : ℝ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hd0 : 0 ≤ d)
    (hdu : d ≤ u) (hdv : d ≤ v)
    (hside : 2 ≤ u + v - 2 * d) :
    1 ≤ u * v - d ^ 2 := by
  let a : ℝ := u - d
  let b : ℝ := v - d
  have ha0 : 0 ≤ a := by dsimp [a]; linarith
  have hb0 : 0 ≤ b := by dsimp [b]; linarith
  have hsum : 2 ≤ a + b := by dsimp [a, b]; linarith
  have huv : u * v - d ^ 2 = a * b + d * (a + b) := by
    dsimp [a, b]
    ring
  by_cases hdhalf : (1 : ℝ) / 2 ≤ d
  · have hterm : 1 ≤ d * (a + b) := by
      nlinarith [mul_le_mul hdhalf hsum (by norm_num : (0 : ℝ) ≤ 2) hd0]
    have hab_nonneg : 0 ≤ a * b := mul_nonneg ha0 hb0
    nlinarith
  · have hdle : d ≤ (1 : ℝ) / 2 := by linarith
    have ha_lower : 1 - d ≤ a := by dsimp [a]; linarith
    have hb_lower : 1 - d ≤ b := by dsimp [b]; linarith
    have hone_minus_nonneg : 0 ≤ 1 - d := by linarith
    have hab_lower : (1 - d) ^ 2 ≤ a * b := by
      have hmul := mul_le_mul ha_lower hb_lower hone_minus_nonneg ha0
      nlinarith
    have hdsum : 2 * d ≤ d * (a + b) := by
      nlinarith [mul_le_mul_of_nonneg_left hsum hd0]
    nlinarith [sq_nonneg d]

/--
Metric part of the center-area argument.

If a non-obtuse triangle has all side lengths at least `1` and the side `q r`
has squared length at least `2`, then its area is at least `1 / 2`.
-/
theorem triangleArea_ge_half_of_nonobtuse_sqDistance_ge_one_of_sqDistance_ge_two
    {p q r : Point}
    (hpq : 1 ≤ sqDistance p q)
    (hpr : 1 ≤ sqDistance p r)
    (hqr : 2 ≤ sqDistance q r)
    (hnonobtuse : NonobtuseTriangle p q r) :
    (1 : ℝ) / 2 ≤ triangleArea p q r := by
  set u : ℝ := sqDistance p q
  set v : ℝ := sqDistance p r
  set d : ℝ := dotAt p q r
  have hu : 1 ≤ u := by simpa [u] using hpq
  have hv : 1 ≤ v := by simpa [v] using hpr
  have hd0 : 0 ≤ d := by simpa [d] using hnonobtuse.1
  have hdu : d ≤ u := by
    have hqdot : 0 ≤ dotAt q p r := hnonobtuse.2.1
    have hrewrite : dotAt q p r = sqDistance q p - dotAt p q r :=
      dotAt_leftEndpoint_eq_sqDistance_sub_middleDot q p r
    have hucomm : sqDistance q p = u := by simp [u, sqDistance_comm]
    nlinarith
  have hdv : d ≤ v := by
    have hrdot : 0 ≤ dotAt r p q := hnonobtuse.2.2
    have hrewrite : dotAt r p q = sqDistance r p - dotAt p q r :=
      dotAt_rightEndpoint_eq_sqDistance_sub_middleDot q p r
    have hvcomm : sqDistance r p = v := by simp [v, sqDistance_comm]
    nlinarith
  have hside : 2 ≤ u + v - 2 * d := by
    have hdist := sqDistance_eq_sum_sub_two_dot p q r
    nlinarith
  have halg : 1 ≤ u * v - d ^ 2 :=
    mul_sub_sq_ge_one_of_nonobtuse_side_ge_two hu hv hd0 hdu hdv hside
  have harea_sq : ((1 : ℝ) / 2) ^ 2 ≤ triangleArea p q r ^ 2 := by
    rw [triangleArea_sq_eq, signedTwiceTriangleArea_sq_eq]
    nlinarith
  exact (sq_le_sq₀ (by norm_num) (triangleArea_nonneg p q r)).1 harea_sq

private lemma sinCos_mul_le_half_of_ordered_circle
    {c s : ℝ}
    (_hs0 : 0 ≤ s) (_hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1) :
    s * c ≤ (1 : ℝ) / 2 := by
  have hsq : 0 ≤ (c - s) ^ 2 := sq_nonneg _
  nlinarith

/--
Algebraic inequality used by Lemma `lem:short-offset-square-chord` in
`doc/chapters/nmax_two_obstructions.tex`.
-/
lemma shortOffsetSquareChord_algebra
    {c s : ℝ}
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1) :
    (Real.sqrt 2 - 1) / 2 ≤ (c + s) / 2 - s * c := by
  have hc0 : 0 ≤ c := le_trans hs0 hsc
  have hsc_nonneg : 0 ≤ s * c := mul_nonneg hs0 hc0
  set u : ℝ := c + s
  have hu_nonneg : 0 ≤ u := by
    simp [u]
    linarith
  have hsqrt2_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsqrt2_sq : (Real.sqrt 2) ^ 2 = (2 : ℝ) :=
    Real.sq_sqrt (by norm_num)
  have hu_sq_ge_one : (1 : ℝ) ^ 2 ≤ u ^ 2 := by
    rw [show u = c + s by rfl]
    nlinarith
  have hu_ge_one : 1 ≤ u :=
    (sq_le_sq₀ (by norm_num) hu_nonneg).1 hu_sq_ge_one
  have hu_sq_le_two : u ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
    rw [show u = c + s by rfl, hsqrt2_sq]
    have hsq : 0 ≤ (c - s) ^ 2 := sq_nonneg _
    nlinarith
  have hu_le_sqrt2 : u ≤ Real.sqrt 2 :=
    (sq_le_sq₀ hu_nonneg hsqrt2_nonneg).1 hu_sq_le_two
  have hfactor :
      2 + u - u ^ 2 - Real.sqrt 2 =
        (Real.sqrt 2 - u) * (u + Real.sqrt 2 - 1) := by
    nlinarith
  have hprod_nonneg :
      0 ≤ (Real.sqrt 2 - u) * (u + Real.sqrt 2 - 1) := by
    exact mul_nonneg (by linarith) (by nlinarith)
  have hsqrt_le : Real.sqrt 2 ≤ 2 + u - u ^ 2 := by
    nlinarith
  rw [show u = c + s by rfl] at hsqrt_le
  nlinarith

/--
Algebraic inequality used by Lemma `lem:offset-square-chord` in
`doc/chapters/nmax_two_obstructions.tex`.
-/
lemma offsetSquareChord_algebra
    {c s : ℝ}
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1) :
    Real.sqrt 2 * (s * c) ≤ (c + s) / 2 := by
  have hc0 : 0 ≤ c := le_trans hs0 hsc
  have hsc_nonneg : 0 ≤ s * c := mul_nonneg hs0 hc0
  have hsc_half : s * c ≤ (1 : ℝ) / 2 :=
    sinCos_mul_le_half_of_ordered_circle hs0 hsc hcircle
  have hleft_nonneg : 0 ≤ Real.sqrt 2 * (s * c) :=
    mul_nonneg (Real.sqrt_nonneg 2) hsc_nonneg
  have hright_nonneg : 0 ≤ (c + s) / 2 := by nlinarith
  have hsqrt2_sq : (Real.sqrt 2) ^ 2 = (2 : ℝ) :=
    Real.sq_sqrt (by norm_num)
  have hsquares :
      (Real.sqrt 2 * (s * c)) ^ 2 ≤ ((c + s) / 2) ^ 2 := by
    have hfactor_nonneg : 0 ≤ (1 - 2 * (s * c)) * (4 * (s * c) + 1) := by
      exact mul_nonneg (by nlinarith) (by nlinarith)
    nlinarith
  exact (sq_le_sq₀ hleft_nonneg hright_nonneg).1 hsquares

/--
Endpoint scalar inequality for Lemma `lem:offset-square-chord`.

This is the strengthened form needed at offset `r = 1 / 2`; together with
`s * c ≤ 1 / 2` it implies
`sqrt 2 - 2*r ≤ (((c+s)/2)-r)/(s*c)` for every `0 ≤ r ≤ 1/2`.
-/
lemma offsetSquareChord_endpoint_algebra
    {c s : ℝ}
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1) :
    (Real.sqrt 2 - 1) * (s * c) ≤ (c + s - 1) / 2 := by
  have hc0 : 0 ≤ c := le_trans hs0 hsc
  set u : ℝ := c + s
  have hu_nonneg : 0 ≤ u := by
    simp [u]
    linarith
  have hsqrt2_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsqrt2_sq : (Real.sqrt 2) ^ 2 = (2 : ℝ) :=
    Real.sq_sqrt (by norm_num)
  have hsqrt2_ge_one : (1 : ℝ) ≤ Real.sqrt 2 := by
    have hsquares : (1 : ℝ) ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
      rw [hsqrt2_sq]
      norm_num
    exact (sq_le_sq₀ (by norm_num) hsqrt2_nonneg).1 hsquares
  have hu_sq_ge_one : (1 : ℝ) ^ 2 ≤ u ^ 2 := by
    rw [show u = c + s by rfl]
    nlinarith
  have hu_ge_one : 1 ≤ u :=
    (sq_le_sq₀ (by norm_num) hu_nonneg).1 hu_sq_ge_one
  have hu_sq_le_two : u ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
    rw [show u = c + s by rfl, hsqrt2_sq]
    have hsq : 0 ≤ (c - s) ^ 2 := sq_nonneg _
    nlinarith
  have hu_le_sqrt2 : u ≤ Real.sqrt 2 :=
    (sq_le_sq₀ hu_nonneg hsqrt2_nonneg).1 hu_sq_le_two
  have hsqrt_minus_nonneg : 0 ≤ Real.sqrt 2 - 1 := by linarith
  have hfactor_one : (Real.sqrt 2 - 1) * (Real.sqrt 2 + 1) = (1 : ℝ) := by
    nlinarith
  have hprod_le :
      (Real.sqrt 2 - 1) * (u + 1) ≤ 1 := by
    have hmul :=
      mul_le_mul_of_nonneg_left (by linarith : u + 1 ≤ Real.sqrt 2 + 1)
        hsqrt_minus_nonneg
    nlinarith
  have hleft_nonneg : 0 ≤ u - 1 := by linarith
  have hprod_mul :=
    mul_le_mul_of_nonneg_left hprod_le hleft_nonneg
  have hsc_eq : 2 * (s * c) = u ^ 2 - 1 := by
    rw [show u = c + s by rfl]
    nlinarith
  rw [show u = c + s by rfl] at hsc_eq
  nlinarith

private lemma orderedCircle_firstCoord_pos
    {c s : ℝ}
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1) :
    0 < c := by
  have hc0 : 0 ≤ c := le_trans hs0 hsc
  by_contra hnot
  have hc_le : c ≤ 0 := le_of_not_gt hnot
  have hc_eq : c = 0 := le_antisymm hc_le hc0
  have hs_le : s ≤ 0 := by simpa [hc_eq] using hsc
  have hs_eq : s = 0 := le_antisymm hs_le hs0
  nlinarith

private lemma orderedCircle_coord_sum_gt_one_of_secondCoord_pos
    {c s : ℝ}
    (hs0 : 0 < s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1) :
    1 < c + s := by
  have hs_nonneg : 0 ≤ s := le_of_lt hs0
  have hc_pos : 0 < c := orderedCircle_firstCoord_pos hs_nonneg hsc hcircle
  have hsum_nonneg : 0 ≤ c + s := by nlinarith
  have hsc_pos : 0 < s * c := mul_pos hs0 hc_pos
  have hsq_gt : (1 : ℝ) ^ 2 < (c + s) ^ 2 := by
    nlinarith
  exact (sq_lt_sq₀ (by norm_num) hsum_nonneg).1 hsq_gt

lemma offsetSquareChord_offCentral_length_bound
    {c s r : ℝ}
    (hs0 : 0 < s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (_hr0 : 0 ≤ r) (hrhalf : r ≤ (1 : ℝ) / 2) :
    Real.sqrt 2 - 2 * r ≤ ((c + s) / 2 - r) / (s * c) := by
  have hs_nonneg : 0 ≤ s := le_of_lt hs0
  have hc_pos : 0 < c := orderedCircle_firstCoord_pos hs_nonneg hsc hcircle
  have hsc_pos : 0 < s * c := mul_pos hs0 hc_pos
  have hsc_half : s * c ≤ (1 : ℝ) / 2 :=
    sinCos_mul_le_half_of_ordered_circle hs_nonneg hsc hcircle
  have hendpoint :=
    offsetSquareChord_endpoint_algebra hs_nonneg hsc hcircle
  have hfactor_nonneg : 0 ≤ 1 - 2 * (s * c) := by nlinarith
  have hrterm :
      r * (1 - 2 * (s * c)) ≤ ((1 : ℝ) / 2) * (1 - 2 * (s * c)) :=
    mul_le_mul_of_nonneg_right hrhalf hfactor_nonneg
  rw [le_div_iff₀ hsc_pos]
  nlinarith

/--
Central vertical chord section for Lemma `lem:short-offset-square-chord`.

After rotating coordinates so the test line is vertical, if the horizontal
offset `x` lies strictly inside the central region `|x| < (c - s) / 2`, then
the open segment of length `1 / c`, centered at height `x * s / c`, lies in
the open rotated square.
-/
lemma centralVerticalChord_mem_openUnitSquare
    {c s x t : ℝ}
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hx : |x| < (c - s) / 2)
    (ht : |t| < 1 / (2 * c)) :
    ((x, x * s / c + t) : Point) ∈ openUnitSquare (0, 0) c s := by
  have hc_pos : 0 < c := orderedCircle_firstCoord_pos hs0 hsc hcircle
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  have hcircle_div : c + s ^ 2 / c = 1 / c := by
    field_simp [hc_ne]
    nlinarith [hcircle]
  have hproj₁ :
      x * c + (x * s / c + t) * s = x / c + t * s := by
    calc
      x * c + (x * s / c + t) * s = x * (c + s ^ 2 / c) + t * s := by
        ring
      _ = x * (1 / c) + t * s := by rw [hcircle_div]
      _ = x / c + t * s := by ring
  have hproj₂ :
      -(x * s) + (x * s / c + t) * c = t * c := by
    field_simp [hc_ne]
    ring
  have hx_div_lt : |x| / c < (c - s) / (2 * c) := by
    have hx_div := div_lt_div_of_pos_right hx hc_pos
    convert hx_div using 1
    ring
  have ht_mul_le : |t| * s ≤ (1 / (2 * c)) * s :=
    mul_le_mul_of_nonneg_right (le_of_lt ht) hs0
  have htarget₁ : (c - s) / (2 * c) + (1 / (2 * c)) * s = 1 / 2 := by
    field_simp [hc_ne]
    ring
  have hsum_lt : |x| / c + |t| * s < 1 / 2 := by
    nlinarith
  have hfirst_abs : |x / c + t * s| < 1 / 2 := by
    calc
      |x / c + t * s| ≤ |x / c| + |t * s| := abs_add_le _ _
      _ = |x| / c + |t| * s := by
        rw [abs_div, abs_of_pos hc_pos, abs_mul, abs_of_nonneg hs0]
      _ < 1 / 2 := hsum_lt
  have ht_mul_lt : |t| * c < 1 / 2 := by
    have hmul := mul_lt_mul_of_pos_right ht hc_pos
    have htarget₂ : (1 / (2 * c)) * c = 1 / 2 := by
      field_simp [hc_ne]
    nlinarith
  have hsecond_abs : |t * c| < 1 / 2 := by
    calc
      |t * c| = |t| * c := by rw [abs_mul, abs_of_pos hc_pos]
      _ < 1 / 2 := ht_mul_lt
  unfold openUnitSquare
  constructor
  · simpa [hproj₁] using hfirst_abs
  · simpa [hproj₂] using hsecond_abs

/--
Central-region unit segment for Lemma `lem:short-offset-square-chord`.

The raw central chord has length at least `1 / c`.  Since `0 < c ≤ 1` in the
ordered coordinate normalization, it contains the centered open unit segment.
-/
lemma centralUnitChord_mem_openUnitSquare
    {c s x t : ℝ}
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hx : |x| < (c - s) / 2)
    (ht : |t| < (1 : ℝ) / 2) :
    ((x, x * s / c + t) : Point) ∈ openUnitSquare (0, 0) c s := by
  have hc_pos : 0 < c := orderedCircle_firstCoord_pos hs0 hsc hcircle
  have hc_sq_le_one : c ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
  have hc_le_one : c ≤ 1 := by
    nlinarith [sq_nonneg (c - 1)]
  have hden_pos : 0 < 2 * c := by nlinarith
  have hhalf_le : (1 : ℝ) / 2 ≤ 1 / (2 * c) := by
    rw [le_div_iff₀ hden_pos]
    nlinarith
  exact centralVerticalChord_mem_openUnitSquare
    hs0 hsc hcircle hx (lt_of_lt_of_le ht hhalf_le)

/--
Right-hand off-central vertical chord section for Lemmas
`lem:short-offset-square-chord` and `lem:offset-square-chord`.

When `(c - s) / 2 ≤ x < (c + s) / 2`, the vertical line at horizontal offset
`x` contains the open segment of length `((c + s) / 2 - x) / (s * c)` whose
lower endpoint is controlled by the lower side-axis constraint.
-/
lemma rightOffCentralVerticalChord_mem_openUnitSquare
    {c s x t : ℝ}
    (hs0 : 0 < s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hxcentral : (c - s) / 2 ≤ x)
    (_hxedge : x < (c + s) / 2)
    (ht0 : 0 < t)
    (ht : t < ((c + s) / 2 - x) / (s * c)) :
    ((x, (x * s - 1 / 2) / c + t) : Point) ∈ openUnitSquare (0, 0) c s := by
  have hs_nonneg : 0 ≤ s := le_of_lt hs0
  have hc_pos : 0 < c := orderedCircle_firstCoord_pos hs_nonneg hsc hcircle
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  have hs_ne : s ≠ 0 := ne_of_gt hs0
  have hsc_pos : 0 < s * c := mul_pos hs0 hc_pos
  have hcircle_div : c + s ^ 2 / c = 1 / c := by
    field_simp [hc_ne]
    nlinarith [hcircle]
  have hproj₁ :
      x * c + ((x * s - 1 / 2) / c + t) * s =
        x / c - s / (2 * c) + t * s := by
    calc
      x * c + ((x * s - 1 / 2) / c + t) * s =
          x * (c + s ^ 2 / c) - s / (2 * c) + t * s := by
        ring
      _ = x * (1 / c) - s / (2 * c) + t * s := by rw [hcircle_div]
      _ = x / c - s / (2 * c) + t * s := by ring
  have hproj₂ :
      -(x * s) + ((x * s - 1 / 2) / c + t) * c = -1 / 2 + t * c := by
    field_simp [hc_ne]
    ring
  have hLs_eq :
      (((c + s) / 2 - x) / (s * c)) * s = ((c + s) / 2 - x) / c := by
    field_simp [hc_ne, hs_ne]
  have htc_eq :
      (((c + s) / 2 - x) / (s * c)) * c = ((c + s) / 2 - x) / s := by
    field_simp [hc_ne, hs_ne]
  have ht_s_lt : t * s < ((c + s) / 2 - x) / c := by
    have hmul := mul_lt_mul_of_pos_right ht hs0
    rwa [hLs_eq] at hmul
  have hfirst_upper : x / c - s / (2 * c) + t * s < 1 / 2 := by
    have htarget :
        x / c - s / (2 * c) + ((c + s) / 2 - x) / c = 1 / 2 := by
      field_simp [hc_ne]
      ring
    nlinarith
  have hbase_lower : -(1 : ℝ) / 2 ≤ x / c - s / (2 * c) := by
    have heq : x / c - s / (2 * c) = (x - s / 2) / c := by ring
    rw [heq, le_div_iff₀ hc_pos]
    nlinarith
  have ht_s_pos : 0 < t * s := mul_pos ht0 hs0
  have hfirst_lower : -(1 : ℝ) / 2 < x / c - s / (2 * c) + t * s := by
    nlinarith
  have ht_c_pos : 0 < t * c := mul_pos ht0 hc_pos
  have ht_c_lt : t * c < ((c + s) / 2 - x) / s := by
    have hmul := mul_lt_mul_of_pos_right ht hc_pos
    rwa [htc_eq] at hmul
  have htop_le_one : ((c + s) / 2 - x) / s ≤ 1 := by
    rw [div_le_iff₀ hs0]
    nlinarith
  have hsecond_upper : -1 / 2 + t * c < (1 : ℝ) / 2 := by
    nlinarith
  have hsecond_lower : -(1 : ℝ) / 2 < -1 / 2 + t * c := by
    nlinarith
  have hfirst_abs :
      |x * c + ((x * s - 1 / 2) / c + t) * s| < 1 / 2 := by
    rw [hproj₁, abs_lt]
    constructor
    · nlinarith
    · exact hfirst_upper
  have hsecond_abs :
      |-(x * s) + ((x * s - 1 / 2) / c + t) * c| < 1 / 2 := by
    rw [hproj₂, abs_lt]
    constructor
    · nlinarith
    · exact hsecond_upper
  unfold openUnitSquare
  simp only [sub_zero, one_div, neg_mul, Set.mem_setOf_eq]
  exact ⟨by simpa using hfirst_abs, by simpa using hsecond_abs⟩

/--
Left-hand off-central vertical chord section for Lemmas
`lem:short-offset-square-chord` and `lem:offset-square-chord`.

This is the reflected companion to
`rightOffCentralVerticalChord_mem_openUnitSquare`.
-/
lemma leftOffCentralVerticalChord_mem_openUnitSquare
    {c s x t : ℝ}
    (hs0 : 0 < s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hxcentral : x ≤ -((c - s) / 2))
    (hxedge : -((c + s) / 2) < x)
    (ht0 : 0 < t)
    (ht : t < ((c + s) / 2 + x) / (s * c)) :
    ((x, (x * s + 1 / 2) / c - t) : Point) ∈ openUnitSquare (0, 0) c s := by
  have hright :
      ((-x, ((-x) * s - 1 / 2) / c + t) : Point) ∈
        openUnitSquare (0, 0) c s := by
    apply rightOffCentralVerticalChord_mem_openUnitSquare
        (c := c) (s := s) (x := -x) (t := t) hs0 hsc hcircle
    · linarith
    · linarith
    · exact ht0
    · simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using ht
  have hreflect :
      reflectOrigin ((x, (x * s + 1 / 2) / c - t) : Point) =
        ((-x, ((-x) * s - 1 / 2) / c + t) : Point) := by
    ext <;> simp [reflectOrigin]
    ring
  have hpre :
      ((x, (x * s + 1 / 2) / c - t) : Point) ∈
        reflectOrigin ⁻¹' openUnitSquare (0, 0) c s := by
    change reflectOrigin ((x, (x * s + 1 / 2) / c - t) : Point) ∈
      openUnitSquare (0, 0) c s
    rw [hreflect]
    exact hright
  simpa [reflectOrigin_preimage_openUnitSquare_origin (c := c) (s := s)] using hpre

/--
Right-hand off-central unit segment under the short-offset hypothesis.

This packages `rightOffCentralVerticalChord_mem_openUnitSquare` with the
scalar inequality from Lemma `lem:short-offset-square-chord`: if
`|x| < (sqrt 2 - 1) / 2`, then the right off-central chord has length greater
than `1`, so every point of a centered open unit parameter interval lies in
the square.
-/
lemma rightOffCentralShortOffsetUnitChord_mem_openUnitSquare
    {c s x t : ℝ}
    (hs0 : 0 < s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hxcentral : (c - s) / 2 ≤ x)
    (hxshort : |x| < (Real.sqrt 2 - 1) / 2)
    (ht : |t| < (1 : ℝ) / 2) :
    ((x, (x * s - 1 / 2) / c + (1 / 2 + t)) : Point) ∈
      openUnitSquare (0, 0) c s := by
  have hs_nonneg : 0 ≤ s := le_of_lt hs0
  have hc_pos : 0 < c := orderedCircle_firstCoord_pos hs_nonneg hsc hcircle
  have hsc_pos : 0 < s * c := mul_pos hs0 hc_pos
  have hx_lt_tau : x < (Real.sqrt 2 - 1) / 2 :=
    lt_of_le_of_lt (le_abs_self x) hxshort
  have halg := shortOffsetSquareChord_algebra hs_nonneg hsc hcircle
  have hlength_num : s * c < (c + s) / 2 - x := by
    nlinarith
  have hxedge : x < (c + s) / 2 := by nlinarith
  have hlength_gt_one : (1 : ℝ) < ((c + s) / 2 - x) / (s * c) := by
    rw [lt_div_iff₀ hsc_pos]
    nlinarith
  rw [abs_lt] at ht
  have hT0 : 0 < (1 : ℝ) / 2 + t := by linarith
  have hTlt : (1 : ℝ) / 2 + t < ((c + s) / 2 - x) / (s * c) := by
    nlinarith
  exact rightOffCentralVerticalChord_mem_openUnitSquare
    hs0 hsc hcircle hxcentral hxedge hT0 hTlt

/--
Left-hand off-central unit segment under the short-offset hypothesis.

This is the reflected companion to
`rightOffCentralShortOffsetUnitChord_mem_openUnitSquare`.
-/
lemma leftOffCentralShortOffsetUnitChord_mem_openUnitSquare
    {c s x t : ℝ}
    (hs0 : 0 < s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hxcentral : x ≤ -((c - s) / 2))
    (hxshort : |x| < (Real.sqrt 2 - 1) / 2)
    (ht : |t| < (1 : ℝ) / 2) :
    ((x, (x * s + 1 / 2) / c - (1 / 2 - t)) : Point) ∈
      openUnitSquare (0, 0) c s := by
  have hs_nonneg : 0 ≤ s := le_of_lt hs0
  have hc_pos : 0 < c := orderedCircle_firstCoord_pos hs_nonneg hsc hcircle
  have hsc_pos : 0 < s * c := mul_pos hs0 hc_pos
  rw [abs_lt] at hxshort
  have hnegx_lt_tau : -x < (Real.sqrt 2 - 1) / 2 := by linarith
  have halg := shortOffsetSquareChord_algebra hs_nonneg hsc hcircle
  have hlength_num : s * c < (c + s) / 2 + x := by
    nlinarith
  have hxedge : -((c + s) / 2) < x := by nlinarith
  have hlength_gt_one : (1 : ℝ) < ((c + s) / 2 + x) / (s * c) := by
    rw [lt_div_iff₀ hsc_pos]
    nlinarith
  rw [abs_lt] at ht
  have hT0 : 0 < (1 : ℝ) / 2 - t := by linarith
  have hTlt : (1 : ℝ) / 2 - t < ((c + s) / 2 + x) / (s * c) := by
    nlinarith
  exact leftOffCentralVerticalChord_mem_openUnitSquare
    hs0 hsc hcircle hxcentral hxedge hT0 hTlt

private lemma shortOffset_tau_lt_half :
    (Real.sqrt 2 - 1) / 2 < (1 : ℝ) / 2 := by
  have hsqrt2_sq : (Real.sqrt 2) ^ 2 = (2 : ℝ) :=
    Real.sq_sqrt (by norm_num)
  have hsqrt2_lt_two : Real.sqrt 2 < 2 := by
    nlinarith [sq_nonneg (Real.sqrt 2 - 2)]
  nlinarith

private lemma orderedCircle_firstCoord_gt_half
    {c s : ℝ}
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1) :
    (1 : ℝ) / 2 < c := by
  have hc_nonneg : 0 ≤ c := le_trans hs0 hsc
  have hs_sq_le_c_sq : s ^ 2 ≤ c ^ 2 := (sq_le_sq₀ hs0 hc_nonneg).2 hsc
  have hquarter_lt_csq : ((1 : ℝ) / 2) ^ 2 < c ^ 2 := by
    nlinarith
  exact (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2) hc_nonneg).1
    hquarter_lt_csq

private lemma orderedCircle_firstCoord_le_one
    {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1) :
    c ≤ 1 := by
  have hc_sq_le_one : c ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
  nlinarith [hc_sq_le_one, sq_nonneg (c - 1)]

private lemma orderedCircle_secondCoord_le_one
    {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1) :
    s ≤ 1 := by
  have hs_sq_le_one : s ^ 2 ≤ 1 := by nlinarith [sq_nonneg c]
  nlinarith [hs_sq_le_one, sq_nonneg (s - 1)]

/--
Right-hand off-central unit segment under the closed short-offset hypothesis.

The square is open, but the parameter interval is open as well.  Thus the
endpoint case `|x| = (sqrt 2 - 1) / 2`, where the available vertical chord has
exactly unit length, still contains a translated open unit parameter interval.
-/
lemma rightOffCentralShortOffsetUnitChord_mem_openUnitSquare_of_abs_le
    {c s x t : ℝ}
    (hs0 : 0 < s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hxcentral : (c - s) / 2 ≤ x)
    (hxshort : |x| ≤ (Real.sqrt 2 - 1) / 2)
    (ht : |t| < (1 : ℝ) / 2) :
    ((x, (x * s - 1 / 2) / c + (1 / 2 + t)) : Point) ∈
      openUnitSquare (0, 0) c s := by
  have hs_nonneg : 0 ≤ s := le_of_lt hs0
  have hc_pos : 0 < c := orderedCircle_firstCoord_pos hs_nonneg hsc hcircle
  have hsc_pos : 0 < s * c := mul_pos hs0 hc_pos
  have hx_le_tau : x ≤ (Real.sqrt 2 - 1) / 2 :=
    le_trans (le_abs_self x) hxshort
  have halg := shortOffsetSquareChord_algebra hs_nonneg hsc hcircle
  have hlength_num : s * c ≤ (c + s) / 2 - x := by
    nlinarith
  have hxedge : x < (c + s) / 2 := by nlinarith
  have hlength_ge_one : (1 : ℝ) ≤ ((c + s) / 2 - x) / (s * c) := by
    rw [le_div_iff₀ hsc_pos]
    nlinarith
  rw [abs_lt] at ht
  have hT0 : 0 < (1 : ℝ) / 2 + t := by linarith
  have hTlt : (1 : ℝ) / 2 + t < ((c + s) / 2 - x) / (s * c) := by
    linarith
  exact rightOffCentralVerticalChord_mem_openUnitSquare
    hs0 hsc hcircle hxcentral hxedge hT0 hTlt

/--
Left-hand off-central unit segment under the closed short-offset hypothesis.
-/
lemma leftOffCentralShortOffsetUnitChord_mem_openUnitSquare_of_abs_le
    {c s x t : ℝ}
    (hs0 : 0 < s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hxcentral : x ≤ -((c - s) / 2))
    (hxshort : |x| ≤ (Real.sqrt 2 - 1) / 2)
    (ht : |t| < (1 : ℝ) / 2) :
    ((x, (x * s + 1 / 2) / c - (1 / 2 - t)) : Point) ∈
      openUnitSquare (0, 0) c s := by
  have hs_nonneg : 0 ≤ s := le_of_lt hs0
  have hc_pos : 0 < c := orderedCircle_firstCoord_pos hs_nonneg hsc hcircle
  have hsc_pos : 0 < s * c := mul_pos hs0 hc_pos
  have hnegx_le_tau : -x ≤ (Real.sqrt 2 - 1) / 2 := by
    have hle : -x ≤ |x| := neg_le_abs x
    exact le_trans hle hxshort
  have halg := shortOffsetSquareChord_algebra hs_nonneg hsc hcircle
  have hlength_num : s * c ≤ (c + s) / 2 + x := by
    nlinarith
  have hxedge : -((c + s) / 2) < x := by nlinarith
  have hlength_ge_one : (1 : ℝ) ≤ ((c + s) / 2 + x) / (s * c) := by
    rw [le_div_iff₀ hsc_pos]
    nlinarith
  rw [abs_lt] at ht
  have hT0 : 0 < (1 : ℝ) / 2 - t := by linarith
  have hTlt : (1 : ℝ) / 2 - t < ((c + s) / 2 + x) / (s * c) := by
    linarith
  exact leftOffCentralVerticalChord_mem_openUnitSquare
    hs0 hsc hcircle hxcentral hxedge hT0 hTlt

private lemma offsetChordLength_pos
    {x : ℝ}
    (hxhalf : |x| < (1 : ℝ) / 2) :
    0 < min (1 : ℝ) (Real.sqrt 2 - 2 * |x|) := by
  have hsqrt2_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsqrt2_sq : (Real.sqrt 2) ^ 2 = (2 : ℝ) :=
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsqrt2_gt_one : (1 : ℝ) < Real.sqrt 2 := by
    have hsquares : (1 : ℝ) ^ 2 < (Real.sqrt 2) ^ 2 := by
      rw [hsqrt2_sq]
      norm_num
    exact (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hsqrt2_nonneg).1 hsquares
  have htwox_lt_one : 2 * |x| < 1 := by nlinarith
  exact lt_min (by norm_num) (by linarith)

private lemma exists_center_abs_lt_half_and_Ioo_subset
    {α β L : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hLpos : 0 < L) (hL : L ≤ α + β) :
    ∃ y : ℝ, |y| < L / 2 ∧
      ∀ {t : ℝ}, |t| < L / 2 → -α < y + t ∧ y + t < β := by
  by_cases hαL : L / 2 ≤ α
  · by_cases hβL : L / 2 ≤ β
    · refine ⟨0, ?_, ?_⟩
      · rw [abs_zero]
        linarith
      · intro t ht
        rw [abs_lt] at ht
        constructor <;> linarith
    · have hβlt : β < L / 2 := lt_of_not_ge hβL
      refine ⟨β - L / 2, ?_, ?_⟩
      · rw [abs_lt]
        constructor <;> linarith
      · intro t ht
        rw [abs_lt] at ht
        constructor <;> linarith
  · have hαlt : α < L / 2 := lt_of_not_ge hαL
    refine ⟨L / 2 - α, ?_, ?_⟩
    · rw [abs_lt]
      constructor <;> linarith
    · intro t ht
      rw [abs_lt] at ht
      constructor <;> linarith

/--
All-cases vertical unit chord for Lemma `lem:short-offset-square-chord`.

For a normalized rotated square with `0 ≤ s ≤ c` and `c^2+s^2=1`, every
vertical line whose horizontal offset is strictly less than
`(sqrt 2 - 1) / 2` from the center contains an open unit segment lying inside
the open square.
-/
lemma shortOffsetVerticalUnitChord_exists_openUnitSquare
    {c s x : ℝ}
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hxshort : |x| < (Real.sqrt 2 - 1) / 2) :
    ∃ y : ℝ, ∀ {t : ℝ}, |t| < (1 : ℝ) / 2 →
      ((x, y + t) : Point) ∈ openUnitSquare (0, 0) c s := by
  by_cases hcentral : |x| < (c - s) / 2
  · refine ⟨x * s / c, ?_⟩
    intro t ht
    exact centralUnitChord_mem_openUnitSquare hs0 hsc hcircle hcentral ht
  have hc_pos : 0 < c := orderedCircle_firstCoord_pos hs0 hsc hcircle
  have hs_pos : 0 < s := by
    by_contra hnot
    have hs_eq : s = 0 := le_antisymm (le_of_not_gt hnot) hs0
    have hc_sq : c ^ 2 = (1 : ℝ) ^ 2 := by
      rw [one_pow]
      nlinarith [hcircle, hs_eq]
    have hc_eq : c = 1 :=
      (sq_eq_sq₀ (le_of_lt hc_pos) (by norm_num : (0 : ℝ) ≤ 1)).1 hc_sq
    have hx_half : |x| < (1 : ℝ) / 2 :=
      lt_trans hxshort shortOffset_tau_lt_half
    have hcentral' : |x| < (c - s) / 2 := by
      simpa [hc_eq, hs_eq] using hx_half
    exact hcentral hcentral'
  have hxcentral_abs : (c - s) / 2 ≤ |x| := le_of_not_gt hcentral
  by_cases hx_nonneg : 0 ≤ x
  · have hxcentral : (c - s) / 2 ≤ x := by
      simpa [abs_of_nonneg hx_nonneg] using hxcentral_abs
    refine ⟨(x * s - 1 / 2) / c + 1 / 2, ?_⟩
    intro t ht
    have hmem :=
      rightOffCentralShortOffsetUnitChord_mem_openUnitSquare
        hs_pos hsc hcircle hxcentral hxshort ht
    convert hmem using 2
    ring
  · have hx_nonpos : x ≤ 0 := le_of_lt (lt_of_not_ge hx_nonneg)
    have hxcentral_neg : (c - s) / 2 ≤ -x := by
      simpa [abs_of_nonpos hx_nonpos] using hxcentral_abs
    have hxcentral : x ≤ -((c - s) / 2) := by linarith
    refine ⟨(x * s + 1 / 2) / c - 1 / 2, ?_⟩
    intro t ht
    have hmem :=
      leftOffCentralShortOffsetUnitChord_mem_openUnitSquare
        hs_pos hsc hcircle hxcentral hxshort ht
    convert hmem using 2
    ring

/--
Short-offset vertical unit chord whose parameter interval contains the foot.

This strengthens `shortOffsetVerticalUnitChord_exists_openUnitSquare` with the
extra conclusion `|y| < 1 / 2`, so the perpendicular foot at parameter `0`
lies inside the same open unit parameter interval.
-/
lemma shortOffsetVerticalUnitChord_withFootParameter_openUnitSquare
    {c s x : ℝ}
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hxshort : |x| < (Real.sqrt 2 - 1) / 2) :
    ∃ y : ℝ, |y| < (1 : ℝ) / 2 ∧
      ∀ {t : ℝ}, |t| < (1 : ℝ) / 2 →
        ((x, y + t) : Point) ∈ openUnitSquare (0, 0) c s := by
  by_cases hcentral : |x| < (c - s) / 2
  · have hc_pos : 0 < c := orderedCircle_firstCoord_pos hs0 hsc hcircle
    have hratio_le : s / c ≤ 1 := by
      rw [div_le_one hc_pos]
      exact hsc
    have hy_abs_le : |x * s / c| ≤ |x| := by
      calc
        |x * s / c| = |x| * (s / c) := by
          rw [abs_div, abs_mul, abs_of_nonneg hs0, abs_of_pos hc_pos]
          ring
        _ ≤ |x| * 1 := mul_le_mul_of_nonneg_left hratio_le (abs_nonneg x)
        _ = |x| := by ring
    refine ⟨x * s / c, lt_of_le_of_lt hy_abs_le
      (lt_trans hxshort shortOffset_tau_lt_half), ?_⟩
    intro t ht
    exact centralUnitChord_mem_openUnitSquare hs0 hsc hcircle hcentral ht
  have hc_pos : 0 < c := orderedCircle_firstCoord_pos hs0 hsc hcircle
  have hc_gt_half : (1 : ℝ) / 2 < c :=
    orderedCircle_firstCoord_gt_half hs0 hsc hcircle
  have hs_le_one : s ≤ 1 := orderedCircle_secondCoord_le_one hcircle
  have hs_pos : 0 < s := by
    by_contra hnot
    have hs_eq : s = 0 := le_antisymm (le_of_not_gt hnot) hs0
    have hc_sq : c ^ 2 = (1 : ℝ) ^ 2 := by
      rw [one_pow]
      nlinarith [hcircle, hs_eq]
    have hc_eq : c = 1 :=
      (sq_eq_sq₀ (le_of_lt hc_pos) (by norm_num : (0 : ℝ) ≤ 1)).1 hc_sq
    have hx_half : |x| < (1 : ℝ) / 2 :=
      lt_trans hxshort shortOffset_tau_lt_half
    have hcentral' : |x| < (c - s) / 2 := by
      simpa [hc_eq, hs_eq] using hx_half
    exact hcentral hcentral'
  have hxcentral_abs : (c - s) / 2 ≤ |x| := le_of_not_gt hcentral
  by_cases hx_nonneg : 0 ≤ x
  · have hxcentral : (c - s) / 2 ≤ x := by
      simpa [abs_of_nonneg hx_nonneg] using hxcentral_abs
    have hx_lt_half : x < (1 : ℝ) / 2 := by
      have hx_lt_tau : x < (Real.sqrt 2 - 1) / 2 := by
        simpa [abs_of_nonneg hx_nonneg] using hxshort
      exact lt_trans hx_lt_tau shortOffset_tau_lt_half
    have hxs_nonneg : 0 ≤ x * s := mul_nonneg hx_nonneg hs0
    have hxs_le_x : x * s ≤ x := by
      simpa using mul_le_mul_of_nonneg_left hs_le_one hx_nonneg
    have hxs_lt_half : x * s < (1 : ℝ) / 2 := by linarith
    refine ⟨(x * s - 1 / 2) / c + 1 / 2, ?_, ?_⟩
    · have hdiv_lower : -(1 : ℝ) < (x * s - 1 / 2) / c := by
        rw [lt_div_iff₀ hc_pos]
        nlinarith
      have hdiv_upper : (x * s - 1 / 2) / c < 0 := by
        rw [div_lt_iff₀ hc_pos]
        nlinarith
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · intro t ht
      have hmem :=
        rightOffCentralShortOffsetUnitChord_mem_openUnitSquare
          hs_pos hsc hcircle hxcentral hxshort ht
      convert hmem using 2
      ring
  · have hx_nonpos : x ≤ 0 := le_of_lt (lt_of_not_ge hx_nonneg)
    have hxcentral_neg : (c - s) / 2 ≤ -x := by
      simpa [abs_of_nonpos hx_nonpos] using hxcentral_abs
    have hxcentral : x ≤ -((c - s) / 2) := by linarith
    have hnegx_nonneg : 0 ≤ -x := by linarith
    have hnegx_lt_half : -x < (1 : ℝ) / 2 := by
      have hnegx_lt_tau : -x < (Real.sqrt 2 - 1) / 2 := by
        simpa [abs_of_nonpos hx_nonpos] using hxshort
      exact lt_trans hnegx_lt_tau shortOffset_tau_lt_half
    have hnegxs_le_negx : (-x) * s ≤ -x := by
      simpa using mul_le_mul_of_nonneg_left hs_le_one hnegx_nonneg
    have hnegxs_lt_half : (-x) * s < (1 : ℝ) / 2 := by linarith
    have hxs_gt_neg_half : -(1 : ℝ) / 2 < x * s := by nlinarith
    have hxs_nonpos : x * s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx_nonpos hs0
    refine ⟨(x * s + 1 / 2) / c - 1 / 2, ?_, ?_⟩
    · have hdiv_pos : 0 < (x * s + 1 / 2) / c := by
        rw [div_pos_iff_of_pos_right hc_pos]
        nlinarith
      have hdiv_lt_one : (x * s + 1 / 2) / c < 1 := by
        rw [div_lt_one hc_pos]
        nlinarith
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · intro t ht
      have hmem :=
        leftOffCentralShortOffsetUnitChord_mem_openUnitSquare
          hs_pos hsc hcircle hxcentral hxshort ht
      convert hmem using 2
      ring

/--
Closed-short-offset version of
`shortOffsetVerticalUnitChord_withFootParameter_openUnitSquare`.

This is the boundary form needed when a later argument only proves
`|x| <= (sqrt 2 - 1) / 2`.  The produced unit parameter interval is still open,
so the endpoint chord length case is harmless.
-/
lemma shortOffsetVerticalUnitChord_withFootParameter_openUnitSquare_of_abs_le
    {c s x : ℝ}
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hxshort : |x| ≤ (Real.sqrt 2 - 1) / 2) :
    ∃ y : ℝ, |y| < (1 : ℝ) / 2 ∧
      ∀ {t : ℝ}, |t| < (1 : ℝ) / 2 →
        ((x, y + t) : Point) ∈ openUnitSquare (0, 0) c s := by
  by_cases hcentral : |x| < (c - s) / 2
  · have hc_pos : 0 < c := orderedCircle_firstCoord_pos hs0 hsc hcircle
    have hratio_le : s / c ≤ 1 := by
      rw [div_le_one hc_pos]
      exact hsc
    have hy_abs_le : |x * s / c| ≤ |x| := by
      calc
        |x * s / c| = |x| * (s / c) := by
          rw [abs_div, abs_mul, abs_of_nonneg hs0, abs_of_pos hc_pos]
          ring
        _ ≤ |x| * 1 := mul_le_mul_of_nonneg_left hratio_le (abs_nonneg x)
        _ = |x| := by ring
    refine ⟨x * s / c, lt_of_le_of_lt (le_trans hy_abs_le hxshort)
      shortOffset_tau_lt_half, ?_⟩
    intro t ht
    exact centralUnitChord_mem_openUnitSquare hs0 hsc hcircle hcentral ht
  have hc_pos : 0 < c := orderedCircle_firstCoord_pos hs0 hsc hcircle
  have hc_gt_half : (1 : ℝ) / 2 < c :=
    orderedCircle_firstCoord_gt_half hs0 hsc hcircle
  have hs_le_one : s ≤ 1 := orderedCircle_secondCoord_le_one hcircle
  have hs_pos : 0 < s := by
    by_contra hnot
    have hs_eq : s = 0 := le_antisymm (le_of_not_gt hnot) hs0
    have hc_sq : c ^ 2 = (1 : ℝ) ^ 2 := by
      rw [one_pow]
      nlinarith [hcircle, hs_eq]
    have hc_eq : c = 1 :=
      (sq_eq_sq₀ (le_of_lt hc_pos) (by norm_num : (0 : ℝ) ≤ 1)).1 hc_sq
    have hx_half : |x| < (1 : ℝ) / 2 :=
      lt_of_le_of_lt hxshort shortOffset_tau_lt_half
    have hcentral' : |x| < (c - s) / 2 := by
      simpa [hc_eq, hs_eq] using hx_half
    exact hcentral hcentral'
  have hxcentral_abs : (c - s) / 2 ≤ |x| := le_of_not_gt hcentral
  by_cases hx_nonneg : 0 ≤ x
  · have hxcentral : (c - s) / 2 ≤ x := by
      simpa [abs_of_nonneg hx_nonneg] using hxcentral_abs
    have hx_lt_half : x < (1 : ℝ) / 2 := by
      have hx_le_tau : x ≤ (Real.sqrt 2 - 1) / 2 :=
        le_trans (le_abs_self x) hxshort
      exact lt_of_le_of_lt hx_le_tau shortOffset_tau_lt_half
    have hxs_nonneg : 0 ≤ x * s := mul_nonneg hx_nonneg hs0
    have hxs_le_x : x * s ≤ x := by
      simpa using mul_le_mul_of_nonneg_left hs_le_one hx_nonneg
    have hxs_lt_half : x * s < (1 : ℝ) / 2 := by linarith
    refine ⟨(x * s - 1 / 2) / c + 1 / 2, ?_, ?_⟩
    · have hdiv_lower : -(1 : ℝ) < (x * s - 1 / 2) / c := by
        rw [lt_div_iff₀ hc_pos]
        nlinarith
      have hdiv_upper : (x * s - 1 / 2) / c < 0 := by
        rw [div_lt_iff₀ hc_pos]
        nlinarith
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · intro t ht
      have hmem :=
        rightOffCentralShortOffsetUnitChord_mem_openUnitSquare_of_abs_le
          hs_pos hsc hcircle hxcentral hxshort ht
      convert hmem using 2
      ring
  · have hx_nonpos : x ≤ 0 := le_of_lt (lt_of_not_ge hx_nonneg)
    have hxcentral_neg : (c - s) / 2 ≤ -x := by
      simpa [abs_of_nonpos hx_nonpos] using hxcentral_abs
    have hxcentral : x ≤ -((c - s) / 2) := by linarith
    have hnegx_nonneg : 0 ≤ -x := by linarith
    have hnegx_lt_half : -x < (1 : ℝ) / 2 := by
      have hnegx_le_tau : -x ≤ (Real.sqrt 2 - 1) / 2 :=
        le_trans (neg_le_abs x) hxshort
      exact lt_of_le_of_lt hnegx_le_tau shortOffset_tau_lt_half
    have hnegxs_le_negx : (-x) * s ≤ -x := by
      simpa using mul_le_mul_of_nonneg_left hs_le_one hnegx_nonneg
    have hnegxs_lt_half : (-x) * s < (1 : ℝ) / 2 := by linarith
    have hxs_gt_neg_half : -(1 : ℝ) / 2 < x * s := by nlinarith
    have hxs_nonpos : x * s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx_nonpos hs0
    refine ⟨(x * s + 1 / 2) / c - 1 / 2, ?_, ?_⟩
    · have hdiv_pos : 0 < (x * s + 1 / 2) / c := by
        rw [div_pos_iff_of_pos_right hc_pos]
        nlinarith
      have hdiv_lt_one : (x * s + 1 / 2) / c < 1 := by
        rw [div_lt_one hc_pos]
        nlinarith
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · intro t ht
      have hmem :=
        leftOffCentralShortOffsetUnitChord_mem_openUnitSquare_of_abs_le
          hs_pos hsc hcircle hxcentral hxshort ht
      convert hmem using 2
      ring

/--
Right-hand off-central segment for Lemma `lem:offset-square-chord`.

The segment length is the normalized lower bound
`min 1 (sqrt 2 - 2*x)` for a right-hand offset `x`.
-/
lemma rightOffCentralOffsetChord_mem_openUnitSquare
    {c s x t : ℝ}
    (hs0 : 0 < s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hxcentral : (c - s) / 2 ≤ x)
    (hxhalf : x < (1 : ℝ) / 2)
    (ht : |t| < (min (1 : ℝ) (Real.sqrt 2 - 2 * x)) / 2) :
    ((x, (x * s - 1 / 2) / c +
        (min (1 : ℝ) (Real.sqrt 2 - 2 * x)) / 2 + t) : Point) ∈
      openUnitSquare (0, 0) c s := by
  have hs_nonneg : 0 ≤ s := le_of_lt hs0
  have hx0 : 0 ≤ x := by nlinarith
  have hc_pos : 0 < c := orderedCircle_firstCoord_pos hs_nonneg hsc hcircle
  have hsc_pos : 0 < s * c := mul_pos hs0 hc_pos
  have hsum_gt_one :
      1 < c + s :=
    orderedCircle_coord_sum_gt_one_of_secondCoord_pos hs0 hsc hcircle
  have hxedge : x < (c + s) / 2 := by nlinarith
  have hlength_ge_sqrt :
      Real.sqrt 2 - 2 * x ≤ ((c + s) / 2 - x) / (s * c) :=
    offsetSquareChord_offCentral_length_bound hs0 hsc hcircle hx0 (le_of_lt hxhalf)
  have hbound_le_length :
      min (1 : ℝ) (Real.sqrt 2 - 2 * x) ≤ ((c + s) / 2 - x) / (s * c) :=
    le_trans (min_le_right _ _) hlength_ge_sqrt
  rw [abs_lt] at ht
  have hT0 : 0 < (min (1 : ℝ) (Real.sqrt 2 - 2 * x)) / 2 + t := by
    linarith
  have hTlt :
      (min (1 : ℝ) (Real.sqrt 2 - 2 * x)) / 2 + t <
        ((c + s) / 2 - x) / (s * c) := by
    nlinarith
  have hmem := rightOffCentralVerticalChord_mem_openUnitSquare
    hs0 hsc hcircle hxcentral hxedge hT0 hTlt
  simpa [add_assoc] using hmem

/--
Left-hand off-central segment for Lemma `lem:offset-square-chord`.

This is the reflected companion to
`rightOffCentralOffsetChord_mem_openUnitSquare`.
-/
lemma leftOffCentralOffsetChord_mem_openUnitSquare
    {c s x t : ℝ}
    (hs0 : 0 < s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hxcentral : x ≤ -((c - s) / 2))
    (hxhalf : -x < (1 : ℝ) / 2)
    (ht : |t| < (min (1 : ℝ) (Real.sqrt 2 - 2 * (-x))) / 2) :
    ((x, (x * s + 1 / 2) / c -
        (min (1 : ℝ) (Real.sqrt 2 - 2 * (-x))) / 2 + t) : Point) ∈
      openUnitSquare (0, 0) c s := by
  have hs_nonneg : 0 ≤ s := le_of_lt hs0
  have hx_nonpos : x ≤ 0 := by nlinarith
  have hnegx0 : 0 ≤ -x := by linarith
  have hc_pos : 0 < c := orderedCircle_firstCoord_pos hs_nonneg hsc hcircle
  have hsc_pos : 0 < s * c := mul_pos hs0 hc_pos
  have hsum_gt_one :
      1 < c + s :=
    orderedCircle_coord_sum_gt_one_of_secondCoord_pos hs0 hsc hcircle
  have hxedge : -((c + s) / 2) < x := by nlinarith
  have hlength_ge_sqrt :
      Real.sqrt 2 - 2 * (-x) ≤ ((c + s) / 2 + x) / (s * c) := by
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
      offsetSquareChord_offCentral_length_bound
        (c := c) (s := s) (r := -x) hs0 hsc hcircle hnegx0 (le_of_lt hxhalf)
  have hbound_le_length :
      min (1 : ℝ) (Real.sqrt 2 - 2 * (-x)) ≤ ((c + s) / 2 + x) / (s * c) :=
    le_trans (min_le_right _ _) hlength_ge_sqrt
  rw [abs_lt] at ht
  have hT0 : 0 < (min (1 : ℝ) (Real.sqrt 2 - 2 * (-x))) / 2 - t := by
    linarith
  have hTlt :
      (min (1 : ℝ) (Real.sqrt 2 - 2 * (-x))) / 2 - t <
        ((c + s) / 2 + x) / (s * c) := by
    nlinarith
  have hmem := leftOffCentralVerticalChord_mem_openUnitSquare
    hs0 hsc hcircle hxcentral hxedge hT0 hTlt
  convert hmem using 2
  ring

/--
All-cases vertical chord package for Lemma `lem:offset-square-chord`.

For a normalized rotated square with `0 ≤ s ≤ c` and `c^2+s^2=1`, every
vertical line at strict offset less than `1 / 2` contains an open segment of
length `min 1 (sqrt 2 - 2*|x|)` lying inside the open square.
-/
lemma offsetVerticalChord_exists_openUnitSquare
    {c s x : ℝ}
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hxhalf : |x| < (1 : ℝ) / 2) :
    ∃ y : ℝ, ∀ {t : ℝ},
      |t| < (min (1 : ℝ) (Real.sqrt 2 - 2 * |x|)) / 2 →
      ((x, y + t) : Point) ∈ openUnitSquare (0, 0) c s := by
  by_cases hcentral : |x| < (c - s) / 2
  · refine ⟨x * s / c, ?_⟩
    intro t ht
    have hbound_le_one :
        min (1 : ℝ) (Real.sqrt 2 - 2 * |x|) ≤ 1 :=
      min_le_left _ _
    exact centralUnitChord_mem_openUnitSquare hs0 hsc hcircle hcentral
      (by nlinarith)
  have hc_pos : 0 < c := orderedCircle_firstCoord_pos hs0 hsc hcircle
  have hs_pos : 0 < s := by
    by_contra hnot
    have hs_eq : s = 0 := le_antisymm (le_of_not_gt hnot) hs0
    have hc_sq : c ^ 2 = (1 : ℝ) ^ 2 := by
      rw [one_pow]
      nlinarith [hcircle, hs_eq]
    have hc_eq : c = 1 :=
      (sq_eq_sq₀ (le_of_lt hc_pos) (by norm_num : (0 : ℝ) ≤ 1)).1 hc_sq
    have hcentral' : |x| < (c - s) / 2 := by
      simpa [hc_eq, hs_eq] using hxhalf
    exact hcentral hcentral'
  have hxcentral_abs : (c - s) / 2 ≤ |x| := le_of_not_gt hcentral
  by_cases hx_nonneg : 0 ≤ x
  · have hxcentral : (c - s) / 2 ≤ x := by
      simpa [abs_of_nonneg hx_nonneg] using hxcentral_abs
    have hxhalf_pos : x < (1 : ℝ) / 2 := by
      simpa [abs_of_nonneg hx_nonneg] using hxhalf
    refine ⟨(x * s - 1 / 2) / c +
        (min (1 : ℝ) (Real.sqrt 2 - 2 * x)) / 2, ?_⟩
    intro t ht
    have ht' : |t| < (min (1 : ℝ) (Real.sqrt 2 - 2 * x)) / 2 := by
      simpa [abs_of_nonneg hx_nonneg] using ht
    exact rightOffCentralOffsetChord_mem_openUnitSquare
      hs_pos hsc hcircle hxcentral hxhalf_pos ht'
  · have hx_nonpos : x ≤ 0 := le_of_lt (lt_of_not_ge hx_nonneg)
    have hxcentral_neg : (c - s) / 2 ≤ -x := by
      simpa [abs_of_nonpos hx_nonpos] using hxcentral_abs
    have hxcentral : x ≤ -((c - s) / 2) := by linarith
    have hxhalf_neg : -x < (1 : ℝ) / 2 := by
      simpa [abs_of_nonpos hx_nonpos] using hxhalf
    refine ⟨(x * s + 1 / 2) / c -
        (min (1 : ℝ) (Real.sqrt 2 - 2 * (-x))) / 2, ?_⟩
    intro t ht
    have ht' : |t| < (min (1 : ℝ) (Real.sqrt 2 - 2 * (-x))) / 2 := by
      simpa [abs_of_nonpos hx_nonpos] using ht
    exact leftOffCentralOffsetChord_mem_openUnitSquare
      hs_pos hsc hcircle hxcentral hxhalf_neg ht'

/--
Offset vertical chord whose parameter interval contains the foot.

This strengthens `offsetVerticalChord_exists_openUnitSquare` with the
additional conclusion that the chosen chord parameter interval contains the
perpendicular foot at parameter `0`.
-/
lemma offsetVerticalChord_withFootParameter_openUnitSquare
    {c s x : ℝ}
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hxhalf : |x| < (1 : ℝ) / 2) :
    ∃ y : ℝ, |y| < (min (1 : ℝ) (Real.sqrt 2 - 2 * |x|)) / 2 ∧
      ∀ {t : ℝ},
        |t| < (min (1 : ℝ) (Real.sqrt 2 - 2 * |x|)) / 2 →
        ((x, y + t) : Point) ∈ openUnitSquare (0, 0) c s := by
  let L : ℝ := min (1 : ℝ) (Real.sqrt 2 - 2 * |x|)
  have hLpos : 0 < L := by
    dsimp [L]
    exact offsetChordLength_pos hxhalf
  by_cases hcentral : |x| < (c - s) / 2
  · have hc_pos : 0 < c := orderedCircle_firstCoord_pos hs0 hsc hcircle
    have hratio_le : s / c ≤ 1 := by
      rw [div_le_one hc_pos]
      exact hsc
    have hy0_abs_le : |x * s / c| ≤ |x| := by
      calc
        |x * s / c| = |x| * (s / c) := by
          rw [abs_div, abs_mul, abs_of_nonneg hs0, abs_of_pos hc_pos]
          ring
        _ ≤ |x| * 1 := mul_le_mul_of_nonneg_left hratio_le (abs_nonneg x)
        _ = |x| := by ring
    have hy0_abs_lt_half : |x * s / c| < (1 : ℝ) / 2 :=
      lt_of_le_of_lt hy0_abs_le hxhalf
    have hα : 0 < (1 : ℝ) / 2 - x * s / c := by
      rw [abs_lt] at hy0_abs_lt_half
      linarith
    have hβ : 0 < (1 : ℝ) / 2 + x * s / c := by
      rw [abs_lt] at hy0_abs_lt_half
      linarith
    have hLle : L ≤ ((1 : ℝ) / 2 - x * s / c) + ((1 : ℝ) / 2 + x * s / c) := by
      dsimp [L]
      have hmin : min (1 : ℝ) (Real.sqrt 2 - 2 * |x|) ≤ 1 := min_le_left _ _
      linarith
    obtain ⟨y, hy, hsub⟩ :=
      exists_center_abs_lt_half_and_Ioo_subset hα hβ hLpos hLle
    refine ⟨y, by simpa [L] using hy, ?_⟩
    intro t ht
    have htL : |t| < L / 2 := by simpa [L] using ht
    have hz := hsub htL
    have hcenter : |y + t - x * s / c| < (1 : ℝ) / 2 := by
      rw [abs_lt]
      constructor <;> linarith
    have hmem :=
      centralUnitChord_mem_openUnitSquare
        hs0 hsc hcircle hcentral (t := y + t - x * s / c) hcenter
    convert hmem using 2
    ring
  have hc_pos : 0 < c := orderedCircle_firstCoord_pos hs0 hsc hcircle
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  have hc_le_one : c ≤ 1 := orderedCircle_firstCoord_le_one hcircle
  have hs_le_one : s ≤ 1 := orderedCircle_secondCoord_le_one hcircle
  have hs_pos : 0 < s := by
    by_contra hnot
    have hs_eq : s = 0 := le_antisymm (le_of_not_gt hnot) hs0
    have hc_sq : c ^ 2 = (1 : ℝ) ^ 2 := by
      rw [one_pow]
      nlinarith [hcircle, hs_eq]
    have hc_eq : c = 1 :=
      (sq_eq_sq₀ (le_of_lt hc_pos) (by norm_num : (0 : ℝ) ≤ 1)).1 hc_sq
    have hcentral' : |x| < (c - s) / 2 := by
      simpa [hc_eq, hs_eq] using hxhalf
    exact hcentral hcentral'
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hsc_pos : 0 < s * c := mul_pos hs_pos hc_pos
  have hxcentral_abs : (c - s) / 2 ≤ |x| := le_of_not_gt hcentral
  by_cases hx_nonneg : 0 ≤ x
  · have hxcentral : (c - s) / 2 ≤ x := by
      simpa [abs_of_nonneg hx_nonneg] using hxcentral_abs
    have hxhalf_pos : x < (1 : ℝ) / 2 := by
      simpa [abs_of_nonneg hx_nonneg] using hxhalf
    have hxs_le_x : x * s ≤ x := by
      simpa using mul_le_mul_of_nonneg_left hs_le_one hx_nonneg
    have hxs_lt_half : x * s < (1 : ℝ) / 2 := by linarith
    have hxc_le_x : x * c ≤ x := by
      simpa using mul_le_mul_of_nonneg_left hc_le_one hx_nonneg
    have hxc_lt_half : x * c < (1 : ℝ) / 2 := by linarith
    let α : ℝ := ((1 : ℝ) / 2 - x * s) / c
    let β : ℝ := (x * s - (1 : ℝ) / 2) / c + ((c + s) / 2 - x) / (s * c)
    have hα : 0 < α := by
      dsimp [α]
      exact div_pos (by linarith) hc_pos
    have hβ_eq : β = ((1 : ℝ) / 2 - x * c) / s := by
      dsimp [β]
      field_simp [hc_ne, hs_ne]
      nlinarith [hcircle]
    have hβ : 0 < β := by
      rw [hβ_eq]
      exact div_pos (by linarith) hs_pos
    have hlength_ge :
        L ≤ ((c + s) / 2 - x) / (s * c) := by
      have hlength_ge_sqrt :
          Real.sqrt 2 - 2 * x ≤ ((c + s) / 2 - x) / (s * c) :=
        offsetSquareChord_offCentral_length_bound
          hs_pos hsc hcircle hx_nonneg (le_of_lt hxhalf_pos)
      have hbound_le_length :
          min (1 : ℝ) (Real.sqrt 2 - 2 * x) ≤ ((c + s) / 2 - x) / (s * c) :=
        le_trans (min_le_right _ _) hlength_ge_sqrt
      simpa [L, abs_of_nonneg hx_nonneg] using hbound_le_length
    have hαβ :
        α + β = ((c + s) / 2 - x) / (s * c) := by
      dsimp [α, β]
      ring
    have hLle : L ≤ α + β := by
      rw [hαβ]
      exact hlength_ge
    obtain ⟨y, hy, hsub⟩ :=
      exists_center_abs_lt_half_and_Ioo_subset hα hβ hLpos hLle
    refine ⟨y, by simpa [L] using hy, ?_⟩
    intro t ht
    have htL : |t| < L / 2 := by simpa [L] using ht
    have hz := hsub htL
    let T : ℝ := y + t + α
    have hT0 : 0 < T := by
      dsimp [T]
      linarith [hz.1]
    have hTlt : T < ((c + s) / 2 - x) / (s * c) := by
      dsimp [T]
      have hzβ : y + t < β := hz.2
      nlinarith [hzβ, hαβ]
    have hmem :=
      rightOffCentralVerticalChord_mem_openUnitSquare
        hs_pos hsc hcircle hxcentral
        (by
          have hsum_gt_one :
              1 < c + s :=
            orderedCircle_coord_sum_gt_one_of_secondCoord_pos hs_pos hsc hcircle
          nlinarith)
        hT0 hTlt
    convert hmem using 2
    · dsimp [T, α]
      ring
  · have hx_nonpos : x ≤ 0 := le_of_lt (lt_of_not_ge hx_nonneg)
    have hnegx_nonneg : 0 ≤ -x := by linarith
    have hxcentral : x ≤ -((c - s) / 2) := by
      have hxcentral_neg : (c - s) / 2 ≤ -x := by
        simpa [abs_of_nonpos hx_nonpos] using hxcentral_abs
      linarith
    have hxhalf_neg : -x < (1 : ℝ) / 2 := by
      simpa [abs_of_nonpos hx_nonpos] using hxhalf
    have hnegxs_le_negx : (-x) * s ≤ -x := by
      simpa using mul_le_mul_of_nonneg_left hs_le_one hnegx_nonneg
    have hxs_gt_neg_half : -(1 : ℝ) / 2 < x * s := by nlinarith
    have hnegxc_le_negx : (-x) * c ≤ -x := by
      simpa using mul_le_mul_of_nonneg_left hc_le_one hnegx_nonneg
    have hxc_gt_neg_half : -(1 : ℝ) / 2 < x * c := by nlinarith
    let α : ℝ := ((c + s) / 2 + x) / (s * c) - (x * s + (1 : ℝ) / 2) / c
    let β : ℝ := (x * s + (1 : ℝ) / 2) / c
    have hα_eq : α = ((1 : ℝ) / 2 + x * c) / s := by
      dsimp [α]
      field_simp [hc_ne, hs_ne]
      nlinarith [hcircle]
    have hα : 0 < α := by
      rw [hα_eq]
      exact div_pos (by linarith) hs_pos
    have hβ : 0 < β := by
      dsimp [β]
      exact div_pos (by linarith) hc_pos
    have hlength_ge :
        L ≤ ((c + s) / 2 + x) / (s * c) := by
      have hlength_ge_sqrt :
          Real.sqrt 2 - 2 * (-x) ≤ ((c + s) / 2 + x) / (s * c) := by
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
          offsetSquareChord_offCentral_length_bound
            (c := c) (s := s) (r := -x)
            hs_pos hsc hcircle hnegx_nonneg (le_of_lt hxhalf_neg)
      have hbound_le_length :
          min (1 : ℝ) (Real.sqrt 2 - 2 * (-x)) ≤
            ((c + s) / 2 + x) / (s * c) :=
        le_trans (min_le_right _ _) hlength_ge_sqrt
      simpa [L, abs_of_nonpos hx_nonpos] using hbound_le_length
    have hαβ :
        α + β = ((c + s) / 2 + x) / (s * c) := by
      dsimp [α, β]
      ring
    have hLle : L ≤ α + β := by
      rw [hαβ]
      exact hlength_ge
    obtain ⟨y, hy, hsub⟩ :=
      exists_center_abs_lt_half_and_Ioo_subset hα hβ hLpos hLle
    refine ⟨y, by simpa [L] using hy, ?_⟩
    intro t ht
    have htL : |t| < L / 2 := by simpa [L] using ht
    have hz := hsub htL
    let T : ℝ := β - (y + t)
    have hT0 : 0 < T := by
      dsimp [T]
      linarith [hz.2]
    have hTlt : T < ((c + s) / 2 + x) / (s * c) := by
      have hzα : -α < y + t := hz.1
      have hTlt_sum : T < α + β := by
        dsimp [T]
        linarith
      rwa [hαβ] at hTlt_sum
    have hxedge : -((c + s) / 2) < x := by
      have hsum_gt_one : 1 < c + s :=
        orderedCircle_coord_sum_gt_one_of_secondCoord_pos hs_pos hsc hcircle
      linarith
    have hmem :=
      leftOffCentralVerticalChord_mem_openUnitSquare
        hs_pos hsc hcircle hxcentral hxedge hT0 hTlt
    convert hmem using 2
    · dsimp [T, β]
      ring

/--
Signed short-offset vertical chord with a foot-containing parameter interval.

The normalized vertical chord theorem assumes `0 <= s <= c`.  For the chord
applications the square orientation may have the opposite signed second
coordinate; reflecting the local vertical coordinate reduces that case to the
already checked normalized package.
-/
lemma shortOffsetVerticalUnitChord_withFootParameter_openUnitSquare_of_abs_second_le
    {c s x : ℝ}
    (habs : |s| ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hxshort : |x| < (Real.sqrt 2 - 1) / 2) :
    ∃ y : ℝ, |y| < (1 : ℝ) / 2 ∧
      ∀ {t : ℝ}, |t| < (1 : ℝ) / 2 →
        ((x, y + t) : Point) ∈ openUnitSquare (0, 0) c s := by
  by_cases hs0 : 0 ≤ s
  · have hsc : s ≤ c := by
      simpa [abs_of_nonneg hs0] using habs
    exact shortOffsetVerticalUnitChord_withFootParameter_openUnitSquare
      hs0 hsc hcircle hxshort
  · have hs_nonpos : s ≤ 0 := le_of_not_ge hs0
    have hneg0 : 0 ≤ -s := by linarith
    have hneg_le : -s ≤ c := by
      simpa [abs_of_nonpos hs_nonpos] using habs
    have hcircle_neg : c ^ 2 + (-s) ^ 2 = 1 := by
      nlinarith [hcircle]
    obtain ⟨y, hy, hmem⟩ :=
      shortOffsetVerticalUnitChord_withFootParameter_openUnitSquare
        hneg0 hneg_le hcircle_neg hxshort
    refine ⟨-y, by simpa [abs_neg] using hy, ?_⟩
    intro t ht
    have hmem' := hmem (t := -t) (by simpa [abs_neg] using ht)
    rw [← reflectX_preimage_openUnitSquare_origin_neg c s]
    change reflectX ((x, -y + t) : Point) ∈ openUnitSquare (0, 0) c (-s)
    simpa [reflectX, add_comm, add_left_comm, add_assoc] using hmem'

/--
Signed closed-short-offset vertical chord with a foot-containing parameter
interval.

This is the non-strict-offset companion to
`shortOffsetVerticalUnitChord_withFootParameter_openUnitSquare_of_abs_second_le`.
-/
lemma shortOffsetVerticalUnitChord_withFootParameter_openUnitSquare_of_abs_second_le_of_abs_le
    {c s x : ℝ}
    (habs : |s| ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hxshort : |x| ≤ (Real.sqrt 2 - 1) / 2) :
    ∃ y : ℝ, |y| < (1 : ℝ) / 2 ∧
      ∀ {t : ℝ}, |t| < (1 : ℝ) / 2 →
        ((x, y + t) : Point) ∈ openUnitSquare (0, 0) c s := by
  by_cases hs0 : 0 ≤ s
  · have hsc : s ≤ c := by
      simpa [abs_of_nonneg hs0] using habs
    exact shortOffsetVerticalUnitChord_withFootParameter_openUnitSquare_of_abs_le
      hs0 hsc hcircle hxshort
  · have hs_nonpos : s ≤ 0 := le_of_not_ge hs0
    have hneg0 : 0 ≤ -s := by linarith
    have hneg_le : -s ≤ c := by
      simpa [abs_of_nonpos hs_nonpos] using habs
    have hcircle_neg : c ^ 2 + (-s) ^ 2 = 1 := by
      nlinarith [hcircle]
    obtain ⟨y, hy, hmem⟩ :=
      shortOffsetVerticalUnitChord_withFootParameter_openUnitSquare_of_abs_le
        hneg0 hneg_le hcircle_neg hxshort
    refine ⟨-y, by simpa [abs_neg] using hy, ?_⟩
    intro t ht
    have hmem' := hmem (t := -t) (by simpa [abs_neg] using ht)
    rw [← reflectX_preimage_openUnitSquare_origin_neg c s]
    change reflectX ((x, -y + t) : Point) ∈ openUnitSquare (0, 0) c (-s)
    simpa [reflectX, add_comm, add_left_comm, add_assoc] using hmem'

/--
Signed offset vertical chord with a foot-containing parameter interval.

This is the variable-length analogue of
`shortOffsetVerticalUnitChord_withFootParameter_openUnitSquare_of_abs_second_le`.
-/
lemma offsetVerticalChord_withFootParameter_openUnitSquare_of_abs_second_le
    {c s x : ℝ}
    (habs : |s| ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hxhalf : |x| < (1 : ℝ) / 2) :
    ∃ y : ℝ, |y| < (min (1 : ℝ) (Real.sqrt 2 - 2 * |x|)) / 2 ∧
      ∀ {t : ℝ},
        |t| < (min (1 : ℝ) (Real.sqrt 2 - 2 * |x|)) / 2 →
        ((x, y + t) : Point) ∈ openUnitSquare (0, 0) c s := by
  by_cases hs0 : 0 ≤ s
  · have hsc : s ≤ c := by
      simpa [abs_of_nonneg hs0] using habs
    exact offsetVerticalChord_withFootParameter_openUnitSquare
      hs0 hsc hcircle hxhalf
  · have hs_nonpos : s ≤ 0 := le_of_not_ge hs0
    have hneg0 : 0 ≤ -s := by linarith
    have hneg_le : -s ≤ c := by
      simpa [abs_of_nonpos hs_nonpos] using habs
    have hcircle_neg : c ^ 2 + (-s) ^ 2 = 1 := by
      nlinarith [hcircle]
    obtain ⟨y, hy, hmem⟩ :=
      offsetVerticalChord_withFootParameter_openUnitSquare
        hneg0 hneg_le hcircle_neg hxhalf
    refine ⟨-y, by simpa [abs_neg] using hy, ?_⟩
    intro t ht
    have hmem' := hmem (t := -t) (by simpa [abs_neg] using ht)
    rw [← reflectX_preimage_openUnitSquare_origin_neg c s]
    change reflectX ((x, -y + t) : Point) ∈ openUnitSquare (0, 0) c (-s)
    simpa [reflectX, add_comm, add_left_comm, add_assoc] using hmem'

/--
The perpendicular foot on a vertical line at strict offset less than `1 / 2`
lies in the open rotated square.  This is the open-square version of the
inscribed disk step used in the chord obstruction arguments.
-/
lemma verticalFoot_mem_openUnitSquare_of_abs_lt_half
    {c s x : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hxhalf : |x| < (1 : ℝ) / 2) :
    ((x, 0) : Point) ∈ openUnitSquare (0, 0) c s := by
  apply mem_openUnitSquare_of_sqDistance_lt_quarter hcircle
  rw [abs_lt] at hxhalf
  change (x - 0) ^ 2 + (0 - 0) ^ 2 < ((1 : ℝ) / 2) ^ 2
  nlinarith [sq_nonneg (x + (1 : ℝ) / 2), sq_nonneg (x - (1 : ℝ) / 2)]

/--
Short-offset vertical chord package with the perpendicular foot included.

This is the normalized open-square data needed before the one-dimensional
interval separation step in Theorem `thm:small-area-chord-three`.
-/
lemma shortOffsetVerticalUnitChord_withFoot_openUnitSquare
    {c s x : ℝ}
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hxshort : |x| < (Real.sqrt 2 - 1) / 2) :
    ((x, 0) : Point) ∈ openUnitSquare (0, 0) c s ∧
      ∃ y : ℝ, ∀ {t : ℝ}, |t| < (1 : ℝ) / 2 →
        ((x, y + t) : Point) ∈ openUnitSquare (0, 0) c s := by
  have hxhalf : |x| < (1 : ℝ) / 2 :=
    lt_trans hxshort shortOffset_tau_lt_half
  exact ⟨verticalFoot_mem_openUnitSquare_of_abs_lt_half hcircle hxhalf,
    shortOffsetVerticalUnitChord_exists_openUnitSquare hs0 hsc hcircle hxshort⟩

/--
Offset vertical chord package with the perpendicular foot included.

This is the normalized strict open-square data needed before the
one-dimensional interval separation step in Theorem `thm:offset-chord-three`.
-/
lemma offsetVerticalChord_withFoot_openUnitSquare
    {c s x : ℝ}
    (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hxhalf : |x| < (1 : ℝ) / 2) :
    ((x, 0) : Point) ∈ openUnitSquare (0, 0) c s ∧
      ∃ y : ℝ, ∀ {t : ℝ},
        |t| < (min (1 : ℝ) (Real.sqrt 2 - 2 * |x|)) / 2 →
        ((x, y + t) : Point) ∈ openUnitSquare (0, 0) c s := by
  exact ⟨verticalFoot_mem_openUnitSquare_of_abs_lt_half hcircle hxhalf,
    offsetVerticalChord_exists_openUnitSquare hs0 hsc hcircle hxhalf⟩

lemma lineLocal_orientation_sq
    {u : Point} {c s : ℝ}
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1)
    (hcircle : c ^ 2 + s ^ 2 = 1) :
    (u.2 * c - u.1 * s) ^ 2 + (u.1 * c + u.2 * s) ^ 2 = 1 := by
  have hfactor :
      (u.2 * c - u.1 * s) ^ 2 + (u.1 * c + u.2 * s) ^ 2 =
        (u.1 ^ 2 + u.2 ^ 2) * (c ^ 2 + s ^ 2) := by
    ring
  rw [hfactor, hu, hcircle]
  ring

private lemma lineLocal_exists_abs_second_le_orientation
    {p u : Point} {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1) :
    ∃ c' s' : ℝ,
      c' ^ 2 + s' ^ 2 = 1 ∧
        |u.1 * c' + u.2 * s'| ≤ u.2 * c' - u.1 * s' ∧
        openUnitSquare p c' s' = openUnitSquare p c s := by
  by_cases hba : |u.1 * c + u.2 * s| ≤ |u.2 * c - u.1 * s|
  · by_cases ha0 : 0 ≤ u.2 * c - u.1 * s
    · refine ⟨c, s, hcircle, ?_, rfl⟩
      simpa [abs_of_nonneg ha0] using hba
    · have ha_nonpos : u.2 * c - u.1 * s ≤ 0 := le_of_not_ge ha0
      refine ⟨-c, -s, ?_, ?_, openUnitSquare_neg_neg p c s⟩
      · nlinarith [hcircle]
      · have hnorm : |u.1 * c + u.2 * s| ≤ -(u.2 * c - u.1 * s) := by
          simpa [abs_of_nonpos ha_nonpos] using hba
        calc
          |u.1 * (-c) + u.2 * (-s)| ≤ -(u.2 * c - u.1 * s) := by
            rw [show u.1 * (-c) + u.2 * (-s) =
              -(u.1 * c + u.2 * s) by ring, abs_neg]
            exact hnorm
          _ = u.2 * (-c) - u.1 * (-s) := by ring
  · have hab_lt : |u.2 * c - u.1 * s| < |u.1 * c + u.2 * s| :=
      lt_of_not_ge hba
    by_cases hb0 : 0 ≤ u.1 * c + u.2 * s
    · refine ⟨s, -c, ?_, ?_, openUnitSquare_quarterTurn' p c s⟩
      · nlinarith [hcircle]
      · have hnorm : |u.2 * c - u.1 * s| ≤ u.1 * c + u.2 * s := by
          simpa [abs_of_nonneg hb0] using le_of_lt hab_lt
        calc
          |u.1 * s + u.2 * (-c)| ≤ u.1 * c + u.2 * s := by
            rw [show u.1 * s + u.2 * (-c) =
              -(u.2 * c - u.1 * s) by ring, abs_neg]
            exact hnorm
          _ = u.2 * s - u.1 * (-c) := by ring
    · have hb_nonpos : u.1 * c + u.2 * s ≤ 0 := le_of_not_ge hb0
      refine ⟨-s, c, ?_, ?_, openUnitSquare_quarterTurn p c s⟩
      · nlinarith [hcircle]
      · have hnorm : |u.2 * c - u.1 * s| ≤ -(u.1 * c + u.2 * s) := by
          simpa [abs_of_nonpos hb_nonpos] using le_of_lt hab_lt
        calc
          |u.1 * (-s) + u.2 * c| ≤ -(u.1 * c + u.2 * s) := by
            rw [show u.1 * (-s) + u.2 * c =
              u.2 * c - u.1 * s by ring]
            exact hnorm
          _ = u.2 * (-s) - u.1 * c := by ring

/--
Coordinate transport for line chords.

If local coordinates use the line direction `u` as the vertical axis and
`(u.2, -u.1)` as the perpendicular horizontal axis, then membership in the
normalized square with local orientation
`(u.2 * c - u.1 * s, u.1 * c + u.2 * s)` transfers to membership in the
original square centered at `m` with global orientation `(c,s)`.
-/
lemma lineLocalCoord_mem_openUnitSquare
    {m u : Point} {x y c s : ℝ}
    (hlocal :
      ((x, y) : Point) ∈
        openUnitSquare (0, 0) (u.2 * c - u.1 * s) (u.1 * c + u.2 * s)) :
    ((m.1 + x * u.2 + y * u.1, m.2 - x * u.1 + y * u.2) : Point) ∈
      openUnitSquare m c s := by
  have hfirst :
      (((m.1 + x * u.2 + y * u.1) - m.1) * c +
          ((m.2 - x * u.1 + y * u.2) - m.2) * s) =
        x * (u.2 * c - u.1 * s) + y * (u.1 * c + u.2 * s) := by
    ring
  have hsecond :
      -(((m.1 + x * u.2 + y * u.1) - m.1)) * s +
          ((m.2 - x * u.1 + y * u.2) - m.2) * c =
        -(x * (u.1 * c + u.2 * s)) + y * (u.2 * c - u.1 * s) := by
    ring
  unfold openUnitSquare at hlocal ⊢
  rcases hlocal with ⟨hlocal₁, hlocal₂⟩
  constructor
  · rw [hfirst]
    simpa [add_comm, add_left_comm, add_assoc, mul_comm, mul_left_comm,
      mul_assoc] using hlocal₁
  · rw [hsecond]
    simpa [add_comm, add_left_comm, add_assoc, mul_comm, mul_left_comm,
      mul_assoc] using hlocal₂

/--
Transported short-offset line chord package.

This is the coordinate-normalized form of Lemma
`lem:short-offset-square-chord` for an arbitrary line direction `u`: in the
ordered local orientation, a line at signed perpendicular offset `x` contains
an open unit segment in the original square, and the perpendicular foot is
also in the original square.
-/
lemma shortOffsetLineChord_withFoot_openUnitSquare
    {m u : Point} {c s x : ℝ}
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hs0 : 0 ≤ u.1 * c + u.2 * s)
    (hsc : u.1 * c + u.2 * s ≤ u.2 * c - u.1 * s)
    (hxshort : |x| < (Real.sqrt 2 - 1) / 2) :
    ((m.1 + x * u.2, m.2 - x * u.1) : Point) ∈ openUnitSquare m c s ∧
      ∃ y : ℝ, ∀ {t : ℝ}, |t| < (1 : ℝ) / 2 →
        ((m.1 + x * u.2 + (y + t) * u.1,
          m.2 - x * u.1 + (y + t) * u.2) : Point) ∈ openUnitSquare m c s := by
  have hlocal_circle :
      (u.2 * c - u.1 * s) ^ 2 + (u.1 * c + u.2 * s) ^ 2 = 1 :=
    lineLocal_orientation_sq hu hcircle
  obtain ⟨hfoot, y, hy⟩ :=
    shortOffsetVerticalUnitChord_withFoot_openUnitSquare
      hs0 hsc hlocal_circle hxshort
  constructor
  · simpa using
      lineLocalCoord_mem_openUnitSquare
        (m := m) (u := u) (x := x) (y := 0) (c := c) (s := s) hfoot
  · refine ⟨y, ?_⟩
    intro t ht
    exact lineLocalCoord_mem_openUnitSquare
      (m := m) (u := u) (x := x) (y := y + t) (c := c) (s := s) (hy ht)

/--
Transported short-offset line chord whose parameter interval contains the
perpendicular foot.

This strengthens `shortOffsetLineChord_withFoot_openUnitSquare` with the
parameter condition needed by
`endpointDistance_lower_of_lineChord_withFootParameter`.
-/
lemma shortOffsetLineChord_withFootParameter_openUnitSquare
    {m u : Point} {c s x : ℝ}
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hs0 : 0 ≤ u.1 * c + u.2 * s)
    (hsc : u.1 * c + u.2 * s ≤ u.2 * c - u.1 * s)
    (hxshort : |x| < (Real.sqrt 2 - 1) / 2) :
    ∃ y : ℝ, |y| < (1 : ℝ) / 2 ∧
      ∀ {t : ℝ}, |t| < (1 : ℝ) / 2 →
        ((m.1 + x * u.2 + (y + t) * u.1,
          m.2 - x * u.1 + (y + t) * u.2) : Point) ∈ openUnitSquare m c s := by
  have hlocal_circle :
      (u.2 * c - u.1 * s) ^ 2 + (u.1 * c + u.2 * s) ^ 2 = 1 :=
    lineLocal_orientation_sq hu hcircle
  obtain ⟨y, hy, hmem⟩ :=
    shortOffsetVerticalUnitChord_withFootParameter_openUnitSquare
      hs0 hsc hlocal_circle hxshort
  refine ⟨y, hy, ?_⟩
  intro t ht
  exact lineLocalCoord_mem_openUnitSquare
    (m := m) (u := u) (x := x) (y := y + t) (c := c) (s := s) (hmem ht)

/--
Transported offset line chord package.

This is the coordinate-normalized form of Lemma `lem:offset-square-chord` for
an arbitrary line direction `u`, still under the ordered local-orientation
hypotheses used by the normalized vertical package.
-/
lemma offsetLineChord_withFoot_openUnitSquare
    {m u : Point} {c s x : ℝ}
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hs0 : 0 ≤ u.1 * c + u.2 * s)
    (hsc : u.1 * c + u.2 * s ≤ u.2 * c - u.1 * s)
    (hxhalf : |x| < (1 : ℝ) / 2) :
    ((m.1 + x * u.2, m.2 - x * u.1) : Point) ∈ openUnitSquare m c s ∧
      ∃ y : ℝ, ∀ {t : ℝ},
        |t| < (min (1 : ℝ) (Real.sqrt 2 - 2 * |x|)) / 2 →
        ((m.1 + x * u.2 + (y + t) * u.1,
          m.2 - x * u.1 + (y + t) * u.2) : Point) ∈ openUnitSquare m c s := by
  have hlocal_circle :
      (u.2 * c - u.1 * s) ^ 2 + (u.1 * c + u.2 * s) ^ 2 = 1 :=
    lineLocal_orientation_sq hu hcircle
  obtain ⟨hfoot, y, hy⟩ :=
    offsetVerticalChord_withFoot_openUnitSquare
      hs0 hsc hlocal_circle hxhalf
  constructor
  · simpa using
      lineLocalCoord_mem_openUnitSquare
        (m := m) (u := u) (x := x) (y := 0) (c := c) (s := s) hfoot
  · refine ⟨y, ?_⟩
    intro t ht
    exact lineLocalCoord_mem_openUnitSquare
      (m := m) (u := u) (x := x) (y := y + t) (c := c) (s := s) (hy ht)

/--
Transported offset line chord whose parameter interval contains the
perpendicular foot.
-/
lemma offsetLineChord_withFootParameter_openUnitSquare
    {m u : Point} {c s x : ℝ}
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hs0 : 0 ≤ u.1 * c + u.2 * s)
    (hsc : u.1 * c + u.2 * s ≤ u.2 * c - u.1 * s)
    (hxhalf : |x| < (1 : ℝ) / 2) :
    ∃ y : ℝ, |y| < (min (1 : ℝ) (Real.sqrt 2 - 2 * |x|)) / 2 ∧
      ∀ {t : ℝ},
        |t| < (min (1 : ℝ) (Real.sqrt 2 - 2 * |x|)) / 2 →
        ((m.1 + x * u.2 + (y + t) * u.1,
          m.2 - x * u.1 + (y + t) * u.2) : Point) ∈ openUnitSquare m c s := by
  have hlocal_circle :
      (u.2 * c - u.1 * s) ^ 2 + (u.1 * c + u.2 * s) ^ 2 = 1 :=
    lineLocal_orientation_sq hu hcircle
  obtain ⟨y, hy, hmem⟩ :=
    offsetVerticalChord_withFootParameter_openUnitSquare
      hs0 hsc hlocal_circle hxhalf
  refine ⟨y, hy, ?_⟩
  intro t ht
  exact lineLocalCoord_mem_openUnitSquare
    (m := m) (u := u) (x := x) (y := y + t) (c := c) (s := s) (hmem ht)

/--
Transported short-offset line chord with arbitrary square orientation.

The preceding transported theorem assumes an ordered local orientation.  This
wrapper uses the square's quarter-turn/sign symmetries and the signed vertical
chord package to remove that artificial normalization hypothesis.
-/
lemma shortOffsetLineChord_withFootParameter_anyOrientation_openUnitSquare
    {m u : Point} {c s x : ℝ}
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hxshort : |x| < (Real.sqrt 2 - 1) / 2) :
    ∃ y : ℝ, |y| < (1 : ℝ) / 2 ∧
      ∀ {t : ℝ}, |t| < (1 : ℝ) / 2 →
        ((m.1 + x * u.2 + (y + t) * u.1,
          m.2 - x * u.1 + (y + t) * u.2) : Point) ∈ openUnitSquare m c s := by
  obtain ⟨c', s', hcircle', hlocal_abs, heq⟩ :=
    lineLocal_exists_abs_second_le_orientation
      (p := m) (u := u) (c := c) (s := s) hcircle
  have hlocal_circle :
      (u.2 * c' - u.1 * s') ^ 2 + (u.1 * c' + u.2 * s') ^ 2 = 1 :=
    lineLocal_orientation_sq hu hcircle'
  obtain ⟨y, hy, hmem⟩ :=
    shortOffsetVerticalUnitChord_withFootParameter_openUnitSquare_of_abs_second_le
      (c := u.2 * c' - u.1 * s') (s := u.1 * c' + u.2 * s')
      hlocal_abs hlocal_circle hxshort
  refine ⟨y, hy, ?_⟩
  intro t ht
  have htransport :=
    lineLocalCoord_mem_openUnitSquare
      (m := m) (u := u) (x := x) (y := y + t) (c := c') (s := s') (hmem ht)
  simpa [heq] using htransport

/--
Transported closed-short-offset line chord with arbitrary square orientation.

This is the boundary version of
`shortOffsetLineChord_withFootParameter_anyOrientation_openUnitSquare`.
-/
lemma shortOffsetLineChord_withFootParameter_anyOrientation_openUnitSquare_of_abs_le
    {m u : Point} {c s x : ℝ}
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hxshort : |x| ≤ (Real.sqrt 2 - 1) / 2) :
    ∃ y : ℝ, |y| < (1 : ℝ) / 2 ∧
      ∀ {t : ℝ}, |t| < (1 : ℝ) / 2 →
        ((m.1 + x * u.2 + (y + t) * u.1,
          m.2 - x * u.1 + (y + t) * u.2) : Point) ∈ openUnitSquare m c s := by
  obtain ⟨c', s', hcircle', hlocal_abs, heq⟩ :=
    lineLocal_exists_abs_second_le_orientation
      (p := m) (u := u) (c := c) (s := s) hcircle
  have hlocal_circle :
      (u.2 * c' - u.1 * s') ^ 2 + (u.1 * c' + u.2 * s') ^ 2 = 1 :=
    lineLocal_orientation_sq hu hcircle'
  obtain ⟨y, hy, hmem⟩ :=
    shortOffsetVerticalUnitChord_withFootParameter_openUnitSquare_of_abs_second_le_of_abs_le
      (c := u.2 * c' - u.1 * s') (s := u.1 * c' + u.2 * s')
      hlocal_abs hlocal_circle hxshort
  refine ⟨y, hy, ?_⟩
  intro t ht
  have htransport :=
    lineLocalCoord_mem_openUnitSquare
      (m := m) (u := u) (x := x) (y := y + t) (c := c') (s := s') (hmem ht)
  simpa [heq] using htransport

/--
Transported offset line chord with arbitrary square orientation.
-/
lemma offsetLineChord_withFootParameter_anyOrientation_openUnitSquare
    {m u : Point} {c s x : ℝ}
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hxhalf : |x| < (1 : ℝ) / 2) :
    ∃ y : ℝ, |y| < (min (1 : ℝ) (Real.sqrt 2 - 2 * |x|)) / 2 ∧
      ∀ {t : ℝ},
        |t| < (min (1 : ℝ) (Real.sqrt 2 - 2 * |x|)) / 2 →
        ((m.1 + x * u.2 + (y + t) * u.1,
          m.2 - x * u.1 + (y + t) * u.2) : Point) ∈ openUnitSquare m c s := by
  obtain ⟨c', s', hcircle', hlocal_abs, heq⟩ :=
    lineLocal_exists_abs_second_le_orientation
      (p := m) (u := u) (c := c) (s := s) hcircle
  have hlocal_circle :
      (u.2 * c' - u.1 * s') ^ 2 + (u.1 * c' + u.2 * s') ^ 2 = 1 :=
    lineLocal_orientation_sq hu hcircle'
  obtain ⟨y, hy, hmem⟩ :=
    offsetVerticalChord_withFootParameter_openUnitSquare_of_abs_second_le
      (c := u.2 * c' - u.1 * s') (s := u.1 * c' + u.2 * s')
      hlocal_abs hlocal_circle hxhalf
  refine ⟨y, hy, ?_⟩
  intro t ht
  have htransport :=
    lineLocalCoord_mem_openUnitSquare
      (m := m) (u := u) (x := x) (y := y + t) (c := c') (s := s') (hmem ht)
  simpa [heq] using htransport

/--
Transfer disjointness of two open squares to disjointness of parameter intervals
on a common line parametrization.

This is the set-theoretic bridge used when the chord obstruction proofs turn
square-line intersections into one-dimensional intervals.
-/
lemma lineParameterIntervals_disjoint_of_disjoint_openUnitSquares
    {γ : ℝ → Point} {I J : Set ℝ}
    {p q : Point} {c₁ s₁ c₂ s₂ : ℝ}
    (hdisj : Disjoint (openUnitSquare p c₁ s₁) (openUnitSquare q c₂ s₂))
    (hI : ∀ {t : ℝ}, t ∈ I → γ t ∈ openUnitSquare p c₁ s₁)
    (hJ : ∀ {t : ℝ}, t ∈ J → γ t ∈ openUnitSquare q c₂ s₂) :
    Disjoint I J := by
  rw [Set.disjoint_left]
  intro t htI htJ
  exact (Set.disjoint_left.mp hdisj (hI htI) (hJ htJ))

/--
The positive half of a center-line chord, written as a line-parameter interval.
-/
lemma centerLine_leftHalfChord_mem_openUnitSquare
    {p u : Point} {t c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) ((1 : ℝ) / 2)) :
    ((p.1 + t * u.1, p.2 + t * u.2) : Point) ∈ openUnitSquare p c s := by
  exact centerLine_mem_openUnitSquare hcircle hu (by
    rw [abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)

/--
The negative half of a center-line chord at the right endpoint of a segment,
written in the original left-endpoint line parameter.
-/
lemma centerLine_rightHalfChord_mem_openUnitSquare
    {p q u : Point} {ell t c s : ℝ}
    (hq : q = ((p.1 + ell * u.1, p.2 + ell * u.2) : Point))
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1)
    (ht : t ∈ Set.Ioo (ell - (1 : ℝ) / 2) ell) :
    ((p.1 + t * u.1, p.2 + t * u.2) : Point) ∈ openUnitSquare q c s := by
  have hparam :
      ((p.1 + t * u.1, p.2 + t * u.2) : Point) =
        ((q.1 + (t - ell) * u.1, q.2 + (t - ell) * u.2) : Point) := by
    rw [hq]
    ext <;> simp
    · ring
    · ring
  rw [hparam]
  exact centerLine_mem_openUnitSquare hcircle hu (by
    rw [abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)

/--
Left endpoint bound from disjointness from the left endpoint half-chord.

If an open interval `(u,v)` contains `f >= 0` and is disjoint from
`(0,1/2)`, then its left endpoint is at least `1/2`.
-/
lemma lineInterval_left_endpoint_ge_half_of_disjoint_left_half
    {u v f : ℝ}
    (huf : u < f) (hfv : f < v) (hf0 : 0 ≤ f)
    (hdisj : Disjoint (Set.Ioo u v) (Set.Ioo (0 : ℝ) ((1 : ℝ) / 2))) :
    (1 : ℝ) / 2 ≤ u := by
  by_contra hnot
  have hu_lt_half : u < (1 : ℝ) / 2 := lt_of_not_ge hnot
  have hu_lt_v : u < v := lt_trans huf hfv
  have hzero_lt_v : 0 < v := lt_of_le_of_lt hf0 hfv
  have hmax_lt_min : max u 0 < min v ((1 : ℝ) / 2) := by
    exact lt_min (max_lt hu_lt_v hzero_lt_v) (max_lt hu_lt_half (by norm_num))
  obtain ⟨z, hzlo, hzhi⟩ := exists_between hmax_lt_min
  have hz_mid : z ∈ Set.Ioo u v := by
    exact ⟨lt_of_le_of_lt (le_max_left _ _) hzlo,
      lt_of_lt_of_le hzhi (min_le_left _ _)⟩
  have hz_left : z ∈ Set.Ioo (0 : ℝ) ((1 : ℝ) / 2) := by
    exact ⟨lt_of_le_of_lt (le_max_right _ _) hzlo,
      lt_of_lt_of_le hzhi (min_le_right _ _)⟩
  exact (Set.disjoint_left.mp hdisj hz_mid hz_left)

/--
Right endpoint bound from disjointness from the right endpoint half-chord.

If an open interval `(u,v)` contains `f <= c` and is disjoint from
`(c-1/2,c)`, then its right endpoint is at most `c-1/2`.
-/
lemma lineInterval_right_endpoint_le_of_disjoint_right_half
    {u v f c : ℝ}
    (huf : u < f) (hfv : f < v) (hfc : f ≤ c)
    (hdisj : Disjoint (Set.Ioo u v) (Set.Ioo (c - (1 : ℝ) / 2) c)) :
    v ≤ c - (1 : ℝ) / 2 := by
  by_contra hnot
  have hright_lt_v : c - (1 : ℝ) / 2 < v := lt_of_not_ge hnot
  have hu_lt_v : u < v := lt_trans huf hfv
  have hu_lt_c : u < c := lt_of_lt_of_le huf hfc
  have hright_lt_c : c - (1 : ℝ) / 2 < c := by norm_num
  have hmax_lt_min : max u (c - (1 : ℝ) / 2) < min v c := by
    exact lt_min (max_lt hu_lt_v hright_lt_v) (max_lt hu_lt_c hright_lt_c)
  obtain ⟨z, hzlo, hzhi⟩ := exists_between hmax_lt_min
  have hz_mid : z ∈ Set.Ioo u v := by
    exact ⟨lt_of_le_of_lt (le_max_left _ _) hzlo,
      lt_of_lt_of_le hzhi (min_le_left _ _)⟩
  have hz_right : z ∈ Set.Ioo (c - (1 : ℝ) / 2) c := by
    exact ⟨lt_of_le_of_lt (le_max_right _ _) hzlo,
      lt_of_lt_of_le hzhi (min_le_right _ _)⟩
  exact (Set.disjoint_left.mp hdisj hz_mid hz_right)

/--
One-dimensional interval-separation step for the chord obstruction arguments.

If a middle open interval `(u, v)` contains a point `f` on the endpoint segment
`[0, c]`, has length at least `L`, and is disjoint from the two inward open
half-chords `(0, 1/2)` and `(c - 1/2, c)`, then the endpoint distance is at
least `1 + L`.
-/
lemma lineInterval_length_le_endpoint_distance_of_disjoint_half_chords
    {c u v f L : ℝ}
    (hf0 : 0 ≤ f) (hfc : f ≤ c)
    (huf : u < f) (hfv : f < v)
    (hL : L ≤ v - u)
    (hleft : Disjoint (Set.Ioo u v) (Set.Ioo (0 : ℝ) ((1 : ℝ) / 2)))
    (hright : Disjoint (Set.Ioo u v) (Set.Ioo (c - (1 : ℝ) / 2) c)) :
    1 + L ≤ c := by
  have hu : (1 : ℝ) / 2 ≤ u :=
    lineInterval_left_endpoint_ge_half_of_disjoint_left_half huf hfv hf0 hleft
  have hv : v ≤ c - (1 : ℝ) / 2 :=
    lineInterval_right_endpoint_le_of_disjoint_right_half huf hfv hfc hright
  nlinarith

/--
Composed one-dimensional chord framework for the three-square obstruction
arguments.

If the endpoint squares contribute the two inward open half-chords on a unit
line from `p` to `q`, and a middle square contributes an open interval
`(a,b)` on the same line containing a point `f` between the endpoints, then
pairwise square disjointness and the line-interval length lower bound force
the endpoint parameter `ell` to be at least `1 + L`.
-/
lemma endpointDistance_lower_of_middleLineInterval
    {p q m u : Point} {ell a b f L cP sP cQ sQ cM sM : ℝ}
    (hq : q = ((p.1 + ell * u.1, p.2 + ell * u.2) : Point))
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1)
    (hcircleP : cP ^ 2 + sP ^ 2 = 1)
    (hcircleQ : cQ ^ 2 + sQ ^ 2 = 1)
    (hPM : Disjoint (openUnitSquare p cP sP) (openUnitSquare m cM sM))
    (hMQ : Disjoint (openUnitSquare m cM sM) (openUnitSquare q cQ sQ))
    (hmid : ∀ {t : ℝ}, t ∈ Set.Ioo a b →
      ((p.1 + t * u.1, p.2 + t * u.2) : Point) ∈ openUnitSquare m cM sM)
    (hf0 : 0 ≤ f) (hfell : f ≤ ell)
    (haf : a < f) (hfb : f < b)
    (hL : L ≤ b - a) :
    1 + L ≤ ell := by
  let γ : ℝ → Point := fun t => ((p.1 + t * u.1, p.2 + t * u.2) : Point)
  have hleft :
      Disjoint (Set.Ioo a b) (Set.Ioo (0 : ℝ) ((1 : ℝ) / 2)) := by
    exact lineParameterIntervals_disjoint_of_disjoint_openUnitSquares
      (γ := γ) (I := Set.Ioo a b) (J := Set.Ioo (0 : ℝ) ((1 : ℝ) / 2))
      hPM.symm
      (by intro t ht; exact hmid ht)
      (by intro t ht; exact centerLine_leftHalfChord_mem_openUnitSquare hcircleP hu ht)
  have hright :
      Disjoint (Set.Ioo a b) (Set.Ioo (ell - (1 : ℝ) / 2) ell) := by
    exact lineParameterIntervals_disjoint_of_disjoint_openUnitSquares
      (γ := γ) (I := Set.Ioo a b) (J := Set.Ioo (ell - (1 : ℝ) / 2) ell)
      hMQ
      (by intro t ht; exact hmid ht)
      (by intro t ht; exact centerLine_rightHalfChord_mem_openUnitSquare hq hcircleQ hu ht)
  exact lineInterval_length_le_endpoint_distance_of_disjoint_half_chords
    hf0 hfell haf hfb hL hleft hright

/-- Parameter of the perpendicular foot of `m` on the oriented line `p + t u`. -/
def lineFootParameter (p m u : Point) : ℝ :=
  (m.1 - p.1) * u.1 + (m.2 - p.2) * u.2

/--
Signed perpendicular offset from `m` to the oriented line `p + t u`, in the
local coordinate convention used by `lineLocalCoord_mem_openUnitSquare`.
-/
def signedLineOffset (p m u : Point) : ℝ :=
  (p.1 - m.1) * u.2 + (m.2 - p.2) * u.1

/--
Rewrite a point on the line `p + t u` in local coordinates centered at `m`.

The perpendicular coordinate is the signed offset from `m` to the line, and the
parallel coordinate is measured from the perpendicular foot parameter.
-/
lemma linePoint_eq_offsetFootCoord
    {p m u : Point} {t : ℝ}
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1) :
    ((p.1 + t * u.1, p.2 + t * u.2) : Point) =
      ((m.1 + signedLineOffset p m u * u.2 +
          (t - lineFootParameter p m u) * u.1,
        m.2 - signedLineOffset p m u * u.1 +
          (t - lineFootParameter p m u) * u.2) : Point) := by
  unfold signedLineOffset lineFootParameter
  ext
  · ring_nf
    have hp : p.1 * u.1 ^ 2 + p.1 * u.2 ^ 2 = p.1 := by
      rw [← mul_add, hu, mul_one]
    have hm : u.1 ^ 2 * m.1 + m.1 * u.2 ^ 2 = m.1 := by
      rw [mul_comm (u.1 ^ 2) m.1, ← mul_add, hu, mul_one]
    linarith
  · ring_nf
    have hp : p.2 * u.2 ^ 2 + p.2 * u.1 ^ 2 = p.2 := by
      rw [show p.2 * u.2 ^ 2 + p.2 * u.1 ^ 2 =
        p.2 * (u.1 ^ 2 + u.2 ^ 2) by ring, hu, mul_one]
    have hm : u.2 ^ 2 * m.2 + m.2 * u.1 ^ 2 = m.2 := by
      rw [show u.2 ^ 2 * m.2 + m.2 * u.1 ^ 2 =
        m.2 * (u.1 ^ 2 + u.2 ^ 2) by ring, hu, mul_one]
    linarith

/-- Unit direction from `p` to `q`, normalized by an explicit endpoint distance. -/
noncomputable def endpointDirection (p q : Point) (ell : ℝ) : Point :=
  ((q.1 - p.1) / ell, (q.2 - p.2) / ell)

lemma endpointDirection_sq
    {p q : Point} {ell : ℝ}
    (hdist : sqDistance p q = ell ^ 2) (hell_ne : ell ≠ 0) :
    (endpointDirection p q ell).1 ^ 2 + (endpointDirection p q ell).2 ^ 2 = 1 := by
  dsimp [endpointDirection, sqDistance]
  unfold sqDistance at hdist
  field_simp [hell_ne]
  nlinarith

lemma endpointDirection_param
    {p q : Point} {ell : ℝ}
    (hell_ne : ell ≠ 0) :
    q = ((p.1 + ell * (endpointDirection p q ell).1,
      p.2 + ell * (endpointDirection p q ell).2) : Point) := by
  unfold endpointDirection
  ext <;> field_simp [hell_ne] <;> ring

/--
The coordinate foot identity for the line parametrization used by the chord
packages.
-/
lemma lineFootParameter_eq_offsetBase
    {p m u : Point}
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1) :
    ((p.1 + lineFootParameter p m u * u.1,
      p.2 + lineFootParameter p m u * u.2) : Point) =
      ((m.1 + signedLineOffset p m u * u.2,
        m.2 - signedLineOffset p m u * u.1) : Point) := by
  ext
  · dsimp [lineFootParameter, signedLineOffset]
    calc
      p.1 + ((m.1 - p.1) * u.1 + (m.2 - p.2) * u.2) * u.1 =
          m.1 + ((p.1 - m.1) * u.2 + (m.2 - p.2) * u.1) * u.2 +
            (p.1 - m.1) * (1 - (u.1 ^ 2 + u.2 ^ 2)) := by
        ring
      _ = m.1 + ((p.1 - m.1) * u.2 + (m.2 - p.2) * u.1) * u.2 := by
        rw [hu]
        ring
  · dsimp [lineFootParameter, signedLineOffset]
    calc
      p.2 + ((m.1 - p.1) * u.1 + (m.2 - p.2) * u.2) * u.2 =
          m.2 - ((p.1 - m.1) * u.2 + (m.2 - p.2) * u.1) * u.1 +
            (p.2 - m.2) * (1 - (u.1 ^ 2 + u.2 ^ 2)) := by
        ring
      _ = m.2 - ((p.1 - m.1) * u.2 + (m.2 - p.2) * u.1) * u.1 := by
        rw [hu]
        ring

lemma dotAt_leftEndpoint_eq_mul_lineFootParameter
    {p q m u : Point} {ell : ℝ}
    (hq : q = ((p.1 + ell * u.1, p.2 + ell * u.2) : Point)) :
    dotAt p m q = ell * lineFootParameter p m u := by
  unfold dotAt lineFootParameter
  rw [hq]
  ring

lemma dotAt_rightEndpoint_eq_mul_lineFootParameter_complement
    {p q m u : Point} {ell : ℝ}
    (hq : q = ((p.1 + ell * u.1, p.2 + ell * u.2) : Point))
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1) :
    dotAt q m p = ell * (ell - lineFootParameter p m u) := by
  unfold dotAt lineFootParameter
  rw [hq]
  calc
    ((m.1 - (p.1 + ell * u.1, p.2 + ell * u.2).1) *
          (p.1 - (p.1 + ell * u.1, p.2 + ell * u.2).1) +
        (m.2 - (p.1 + ell * u.1, p.2 + ell * u.2).2) *
          (p.2 - (p.1 + ell * u.1, p.2 + ell * u.2).2)) =
        ell * (ell - ((m.1 - p.1) * u.1 + (m.2 - p.2) * u.2)) +
          ell ^ 2 * (u.1 ^ 2 + u.2 ^ 2 - 1) := by
      ring
    _ = ell * (ell - ((m.1 - p.1) * u.1 + (m.2 - p.2) * u.2)) := by
      rw [hu]
      ring

lemma lineFootParameter_between_of_endpoint_dots
    {p q m u : Point} {ell : ℝ}
    (hq : q = ((p.1 + ell * u.1, p.2 + ell * u.2) : Point))
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1)
    (hell : 0 < ell)
    (hleft : 0 ≤ dotAt p m q)
    (hright : 0 ≤ dotAt q m p) :
    0 ≤ lineFootParameter p m u ∧ lineFootParameter p m u ≤ ell := by
  have hleft_eq := dotAt_leftEndpoint_eq_mul_lineFootParameter
    (p := p) (q := q) (m := m) (u := u) (ell := ell) hq
  have hright_eq := dotAt_rightEndpoint_eq_mul_lineFootParameter_complement
    (p := p) (q := q) (m := m) (u := u) (ell := ell) hq hu
  rw [hleft_eq] at hleft
  rw [hright_eq] at hright
  constructor <;> nlinarith

lemma signedTwiceTriangleArea_eq_mul_signedLineOffset
    {p q m u : Point} {ell : ℝ}
    (hq : q = ((p.1 + ell * u.1, p.2 + ell * u.2) : Point)) :
    signedTwiceTriangleArea p q m = ell * signedLineOffset p m u := by
  unfold signedTwiceTriangleArea signedLineOffset
  rw [hq]
  ring

lemma twiceTriangleArea_eq_mul_abs_signedLineOffset
    {p q m u : Point} {ell : ℝ}
    (hq : q = ((p.1 + ell * u.1, p.2 + ell * u.2) : Point))
    (hell : 0 ≤ ell) :
    twiceTriangleArea p q m = ell * |signedLineOffset p m u| := by
  unfold twiceTriangleArea
  rw [signedTwiceTriangleArea_eq_mul_signedLineOffset hq, abs_mul,
    abs_of_nonneg hell]

lemma abs_signedLineOffset_lt_of_twiceTriangleArea_lt_mul
    {p q m u : Point} {ell R : ℝ}
    (hq : q = ((p.1 + ell * u.1, p.2 + ell * u.2) : Point))
    (hell : 0 < ell)
    (harea : twiceTriangleArea p q m < ell * R) :
    |signedLineOffset p m u| < R := by
  have htwice :=
    twiceTriangleArea_eq_mul_abs_signedLineOffset
      (p := p) (q := q) (m := m) (u := u) (ell := ell) hq (le_of_lt hell)
  rw [htwice] at harea
  nlinarith

lemma abs_signedLineOffset_le_of_twiceTriangleArea_le_mul
    {p q m u : Point} {ell R : ℝ}
    (hq : q = ((p.1 + ell * u.1, p.2 + ell * u.2) : Point))
    (hell : 0 < ell)
    (harea : twiceTriangleArea p q m ≤ ell * R) :
    |signedLineOffset p m u| ≤ R := by
  have htwice :=
    twiceTriangleArea_eq_mul_abs_signedLineOffset
      (p := p) (q := q) (m := m) (u := u) (ell := ell) hq (le_of_lt hell)
  rw [htwice] at harea
  nlinarith

/--
Non-strict area-to-offset bound used in Theorem `thm:offset-chord-three`.

The strict version feeds the open-square chord theorem; this non-strict version
is the TeX inequality `r <= P/c` used in the final scalar comparison.
-/
lemma abs_signedLineOffset_endpointDirection_le_of_triangleArea_le
    {p q m : Point} {ell P : ℝ}
    (hell : 0 < ell)
    (harea : triangleArea p q m ≤ P / 2) :
    |signedLineOffset p m (endpointDirection p q ell)| ≤ P / ell := by
  let u : Point := endpointDirection p q ell
  have hell_ne : ell ≠ 0 := ne_of_gt hell
  have hq : q = ((p.1 + ell * u.1, p.2 + ell * u.2) : Point) := by
    simpa [u] using endpointDirection_param (p := p) (q := q) (ell := ell) hell_ne
  have htwice_eq :
      twiceTriangleArea p q m =
        ell * |signedLineOffset p m (endpointDirection p q ell)| := by
    simpa [u] using
      twiceTriangleArea_eq_mul_abs_signedLineOffset
        (p := p) (q := q) (m := m) (u := u) (ell := ell) hq (le_of_lt hell)
  have htwice_le : twiceTriangleArea p q m ≤ P := by
    rw [twiceTriangleArea_eq_two_mul_triangleArea]
    nlinarith
  rw [htwice_eq] at htwice_le
  rw [le_div_iff₀ hell]
  nlinarith

/--
Endpoint-distance framework fed by a line-coordinate chord segment.

The transported middle-square chord packages produce points in the form
`m + x * (u.2, -u.1) + (y + r) * u`.  If the perpendicular foot
`p + f * u` is the local base point `m + x * (u.2, -u.1)` and the segment
center parameter `y` is close enough that the foot lies inside the segment's
endpoint-parameter interval, then the composed interval framework gives the
endpoint lower bound.
-/
lemma endpointDistance_lower_of_lineChord_withFootParameter
    {p q m u : Point} {ell f x y L cP sP cQ sQ cM sM : ℝ}
    (hq : q = ((p.1 + ell * u.1, p.2 + ell * u.2) : Point))
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1)
    (hcircleP : cP ^ 2 + sP ^ 2 = 1)
    (hcircleQ : cQ ^ 2 + sQ ^ 2 = 1)
    (hPM : Disjoint (openUnitSquare p cP sP) (openUnitSquare m cM sM))
    (hMQ : Disjoint (openUnitSquare m cM sM) (openUnitSquare q cQ sQ))
    (hfoot :
      ((p.1 + f * u.1, p.2 + f * u.2) : Point) =
        ((m.1 + x * u.2, m.2 - x * u.1) : Point))
    (hchord : ∀ {r : ℝ}, |r| < L / 2 →
      ((m.1 + x * u.2 + (y + r) * u.1,
        m.2 - x * u.1 + (y + r) * u.2) : Point) ∈ openUnitSquare m cM sM)
    (hy : |y| < L / 2)
    (hf0 : 0 ≤ f) (hfell : f ≤ ell) :
    1 + L ≤ ell := by
  let a : ℝ := f + y - L / 2
  let b : ℝ := f + y + L / 2
  have hy_bounds : -(L / 2) < y ∧ y < L / 2 := by
    simpa using (abs_lt.mp hy)
  have haf : a < f := by
    dsimp [a]
    linarith [hy_bounds.2]
  have hfb : f < b := by
    dsimp [b]
    linarith [hy_bounds.1]
  have hL : L ≤ b - a := by
    dsimp [a, b]
    ring_nf
    exact le_rfl
  have hfoot₁ : p.1 + f * u.1 = m.1 + x * u.2 := congrArg Prod.fst hfoot
  have hfoot₂ : p.2 + f * u.2 = m.2 - x * u.1 := congrArg Prod.snd hfoot
  have hmid : ∀ {t : ℝ}, t ∈ Set.Ioo a b →
      ((p.1 + t * u.1, p.2 + t * u.2) : Point) ∈ openUnitSquare m cM sM := by
    intro t ht
    have ht_abs : |t - (f + y)| < L / 2 := by
      dsimp [a, b] at ht
      exact abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hmem := hchord (r := t - (f + y)) ht_abs
    convert hmem using 2
    · rw [← hfoot₁]
      ring
    · rw [← hfoot₂]
      ring
  exact endpointDistance_lower_of_middleLineInterval
    (p := p) (q := q) (m := m) (u := u) (ell := ell)
    (a := a) (b := b) (f := f) (L := L)
    hq hu hcircleP hcircleQ hPM hMQ hmid hf0 hfell haf hfb hL

/--
Short-offset line-chord endpoint obstruction.

Under the remaining coordinate-normalization hypotheses for the middle square,
the short-offset chord package supplies a foot-containing unit parameter
interval, and the endpoint-distance framework forces the endpoint distance to
be at least `2`.
-/
lemma endpointDistance_lower_of_shortOffsetLineChord
    {p q m u : Point} {ell f x cP sP cQ sQ cM sM : ℝ}
    (hq : q = ((p.1 + ell * u.1, p.2 + ell * u.2) : Point))
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1)
    (hcircleP : cP ^ 2 + sP ^ 2 = 1)
    (hcircleQ : cQ ^ 2 + sQ ^ 2 = 1)
    (hcircleM : cM ^ 2 + sM ^ 2 = 1)
    (hlocal_nonneg : 0 ≤ u.1 * cM + u.2 * sM)
    (hlocal_order : u.1 * cM + u.2 * sM ≤ u.2 * cM - u.1 * sM)
    (hPM : Disjoint (openUnitSquare p cP sP) (openUnitSquare m cM sM))
    (hMQ : Disjoint (openUnitSquare m cM sM) (openUnitSquare q cQ sQ))
    (hfoot :
      ((p.1 + f * u.1, p.2 + f * u.2) : Point) =
        ((m.1 + x * u.2, m.2 - x * u.1) : Point))
    (hxshort : |x| < (Real.sqrt 2 - 1) / 2)
    (hf0 : 0 ≤ f) (hfell : f ≤ ell) :
    2 ≤ ell := by
  obtain ⟨y, hy, hchord⟩ :=
    shortOffsetLineChord_withFootParameter_openUnitSquare
      (m := m) (u := u) (c := cM) (s := sM) (x := x)
      hu hcircleM hlocal_nonneg hlocal_order hxshort
  have hlower :
      1 + (1 : ℝ) ≤ ell :=
    endpointDistance_lower_of_lineChord_withFootParameter
      (p := p) (q := q) (m := m) (u := u) (ell := ell)
      (f := f) (x := x) (y := y) (L := 1)
      hq hu hcircleP hcircleQ hPM hMQ hfoot hchord hy hf0 hfell
  linarith

/--
Offset line-chord endpoint obstruction.

Under the remaining coordinate-normalization hypotheses for the middle square,
the offset chord package supplies a foot-containing parameter interval of
length `min 1 (sqrt 2 - 2*|x|)`, and the endpoint-distance framework gives
the corresponding endpoint lower bound.
-/
lemma endpointDistance_lower_of_offsetLineChord
    {p q m u : Point} {ell f x cP sP cQ sQ cM sM : ℝ}
    (hq : q = ((p.1 + ell * u.1, p.2 + ell * u.2) : Point))
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1)
    (hcircleP : cP ^ 2 + sP ^ 2 = 1)
    (hcircleQ : cQ ^ 2 + sQ ^ 2 = 1)
    (hcircleM : cM ^ 2 + sM ^ 2 = 1)
    (hlocal_nonneg : 0 ≤ u.1 * cM + u.2 * sM)
    (hlocal_order : u.1 * cM + u.2 * sM ≤ u.2 * cM - u.1 * sM)
    (hPM : Disjoint (openUnitSquare p cP sP) (openUnitSquare m cM sM))
    (hMQ : Disjoint (openUnitSquare m cM sM) (openUnitSquare q cQ sQ))
    (hfoot :
      ((p.1 + f * u.1, p.2 + f * u.2) : Point) =
        ((m.1 + x * u.2, m.2 - x * u.1) : Point))
    (hxhalf : |x| < (1 : ℝ) / 2)
    (hf0 : 0 ≤ f) (hfell : f ≤ ell) :
    1 + min (1 : ℝ) (Real.sqrt 2 - 2 * |x|) ≤ ell := by
  obtain ⟨y, hy, hchord⟩ :=
    offsetLineChord_withFootParameter_openUnitSquare
      (m := m) (u := u) (c := cM) (s := sM) (x := x)
      hu hcircleM hlocal_nonneg hlocal_order hxhalf
  exact endpointDistance_lower_of_lineChord_withFootParameter
    (p := p) (q := q) (m := m) (u := u) (ell := ell)
    (f := f) (x := x) (y := y)
    (L := min (1 : ℝ) (Real.sqrt 2 - 2 * |x|))
    hq hu hcircleP hcircleQ hPM hMQ hfoot hchord hy hf0 hfell

/--
Short-offset line-chord endpoint obstruction with arbitrary middle-square
orientation.

This removes the ordered local-orientation side condition from
`endpointDistance_lower_of_shortOffsetLineChord`; the remaining hypotheses are
the geometric line-coordinate facts needed by the interval-separation
framework.
-/
lemma endpointDistance_lower_of_shortOffsetLineChord_anyOrientation
    {p q m u : Point} {ell f x cP sP cQ sQ cM sM : ℝ}
    (hq : q = ((p.1 + ell * u.1, p.2 + ell * u.2) : Point))
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1)
    (hcircleP : cP ^ 2 + sP ^ 2 = 1)
    (hcircleQ : cQ ^ 2 + sQ ^ 2 = 1)
    (hcircleM : cM ^ 2 + sM ^ 2 = 1)
    (hPM : Disjoint (openUnitSquare p cP sP) (openUnitSquare m cM sM))
    (hMQ : Disjoint (openUnitSquare m cM sM) (openUnitSquare q cQ sQ))
    (hfoot :
      ((p.1 + f * u.1, p.2 + f * u.2) : Point) =
        ((m.1 + x * u.2, m.2 - x * u.1) : Point))
    (hxshort : |x| < (Real.sqrt 2 - 1) / 2)
    (hf0 : 0 ≤ f) (hfell : f ≤ ell) :
    2 ≤ ell := by
  obtain ⟨y, hy, hchord⟩ :=
    shortOffsetLineChord_withFootParameter_anyOrientation_openUnitSquare
      (m := m) (u := u) (c := cM) (s := sM) (x := x)
      hu hcircleM hxshort
  have hlower :
      1 + (1 : ℝ) ≤ ell :=
    endpointDistance_lower_of_lineChord_withFootParameter
      (p := p) (q := q) (m := m) (u := u) (ell := ell)
      (f := f) (x := x) (y := y) (L := 1)
      hq hu hcircleP hcircleQ hPM hMQ hfoot hchord hy hf0 hfell
  linarith

/--
Closed-short-offset line-chord endpoint obstruction with arbitrary
middle-square orientation.
-/
lemma endpointDistance_lower_of_shortOffsetLineChord_anyOrientation_of_abs_le
    {p q m u : Point} {ell f x cP sP cQ sQ cM sM : ℝ}
    (hq : q = ((p.1 + ell * u.1, p.2 + ell * u.2) : Point))
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1)
    (hcircleP : cP ^ 2 + sP ^ 2 = 1)
    (hcircleQ : cQ ^ 2 + sQ ^ 2 = 1)
    (hcircleM : cM ^ 2 + sM ^ 2 = 1)
    (hPM : Disjoint (openUnitSquare p cP sP) (openUnitSquare m cM sM))
    (hMQ : Disjoint (openUnitSquare m cM sM) (openUnitSquare q cQ sQ))
    (hfoot :
      ((p.1 + f * u.1, p.2 + f * u.2) : Point) =
        ((m.1 + x * u.2, m.2 - x * u.1) : Point))
    (hxshort : |x| ≤ (Real.sqrt 2 - 1) / 2)
    (hf0 : 0 ≤ f) (hfell : f ≤ ell) :
    2 ≤ ell := by
  obtain ⟨y, hy, hchord⟩ :=
    shortOffsetLineChord_withFootParameter_anyOrientation_openUnitSquare_of_abs_le
      (m := m) (u := u) (c := cM) (s := sM) (x := x)
      hu hcircleM hxshort
  have hlower :
      1 + (1 : ℝ) ≤ ell :=
    endpointDistance_lower_of_lineChord_withFootParameter
      (p := p) (q := q) (m := m) (u := u) (ell := ell)
      (f := f) (x := x) (y := y) (L := 1)
      hq hu hcircleP hcircleQ hPM hMQ hfoot hchord hy hf0 hfell
  linarith

/--
Offset line-chord endpoint obstruction with arbitrary middle-square
orientation.
-/
lemma endpointDistance_lower_of_offsetLineChord_anyOrientation
    {p q m u : Point} {ell f x cP sP cQ sQ cM sM : ℝ}
    (hq : q = ((p.1 + ell * u.1, p.2 + ell * u.2) : Point))
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1)
    (hcircleP : cP ^ 2 + sP ^ 2 = 1)
    (hcircleQ : cQ ^ 2 + sQ ^ 2 = 1)
    (hcircleM : cM ^ 2 + sM ^ 2 = 1)
    (hPM : Disjoint (openUnitSquare p cP sP) (openUnitSquare m cM sM))
    (hMQ : Disjoint (openUnitSquare m cM sM) (openUnitSquare q cQ sQ))
    (hfoot :
      ((p.1 + f * u.1, p.2 + f * u.2) : Point) =
        ((m.1 + x * u.2, m.2 - x * u.1) : Point))
    (hxhalf : |x| < (1 : ℝ) / 2)
    (hf0 : 0 ≤ f) (hfell : f ≤ ell) :
    1 + min (1 : ℝ) (Real.sqrt 2 - 2 * |x|) ≤ ell := by
  obtain ⟨y, hy, hchord⟩ :=
    offsetLineChord_withFootParameter_anyOrientation_openUnitSquare
      (m := m) (u := u) (c := cM) (s := sM) (x := x)
      hu hcircleM hxhalf
  exact endpointDistance_lower_of_lineChord_withFootParameter
    (p := p) (q := q) (m := m) (u := u) (ell := ell)
    (f := f) (x := x) (y := y)
    (L := min (1 : ℝ) (Real.sqrt 2 - 2 * |x|))
    hq hu hcircleP hcircleQ hPM hMQ hfoot hchord hy hf0 hfell

/--
Short-offset endpoint obstruction from raw line-coordinate data.

The nonnegative dot products say that the perpendicular foot of the middle
center lies between the two endpoint centers.  The foot identity and parameter
position hypotheses required by
`endpointDistance_lower_of_shortOffsetLineChord_anyOrientation` are derived
from the explicit line direction.
-/
lemma endpointDistance_lower_of_shortOffsetLineChord_fromEndpointDots
    {p q m u : Point} {ell cP sP cQ sQ cM sM : ℝ}
    (hq : q = ((p.1 + ell * u.1, p.2 + ell * u.2) : Point))
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1)
    (hell : 0 < ell)
    (hcircleP : cP ^ 2 + sP ^ 2 = 1)
    (hcircleQ : cQ ^ 2 + sQ ^ 2 = 1)
    (hcircleM : cM ^ 2 + sM ^ 2 = 1)
    (hPM : Disjoint (openUnitSquare p cP sP) (openUnitSquare m cM sM))
    (hMQ : Disjoint (openUnitSquare m cM sM) (openUnitSquare q cQ sQ))
    (hleft : 0 ≤ dotAt p m q)
    (hright : 0 ≤ dotAt q m p)
    (hxshort : |signedLineOffset p m u| < (Real.sqrt 2 - 1) / 2) :
    2 ≤ ell := by
  have hbetween :=
    lineFootParameter_between_of_endpoint_dots
      (p := p) (q := q) (m := m) (u := u) (ell := ell)
      hq hu hell hleft hright
  exact endpointDistance_lower_of_shortOffsetLineChord_anyOrientation
    (p := p) (q := q) (m := m) (u := u) (ell := ell)
    (f := lineFootParameter p m u) (x := signedLineOffset p m u)
    hq hu hcircleP hcircleQ hcircleM hPM hMQ
    (lineFootParameter_eq_offsetBase (p := p) (m := m) (u := u) hu)
    hxshort hbetween.1 hbetween.2

/--
Closed-short-offset endpoint obstruction from raw line-coordinate data.

This is the boundary version of
`endpointDistance_lower_of_shortOffsetLineChord_fromEndpointDots`.
-/
lemma endpointDistance_lower_of_shortOffsetLineChord_fromEndpointDots_of_abs_le
    {p q m u : Point} {ell cP sP cQ sQ cM sM : ℝ}
    (hq : q = ((p.1 + ell * u.1, p.2 + ell * u.2) : Point))
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1)
    (hell : 0 < ell)
    (hcircleP : cP ^ 2 + sP ^ 2 = 1)
    (hcircleQ : cQ ^ 2 + sQ ^ 2 = 1)
    (hcircleM : cM ^ 2 + sM ^ 2 = 1)
    (hPM : Disjoint (openUnitSquare p cP sP) (openUnitSquare m cM sM))
    (hMQ : Disjoint (openUnitSquare m cM sM) (openUnitSquare q cQ sQ))
    (hleft : 0 ≤ dotAt p m q)
    (hright : 0 ≤ dotAt q m p)
    (hxshort : |signedLineOffset p m u| ≤ (Real.sqrt 2 - 1) / 2) :
    2 ≤ ell := by
  have hbetween :=
    lineFootParameter_between_of_endpoint_dots
      (p := p) (q := q) (m := m) (u := u) (ell := ell)
      hq hu hell hleft hright
  exact endpointDistance_lower_of_shortOffsetLineChord_anyOrientation_of_abs_le
    (p := p) (q := q) (m := m) (u := u) (ell := ell)
    (f := lineFootParameter p m u) (x := signedLineOffset p m u)
    hq hu hcircleP hcircleQ hcircleM hPM hMQ
    (lineFootParameter_eq_offsetBase (p := p) (m := m) (u := u) hu)
    hxshort hbetween.1 hbetween.2

/--
Offset endpoint obstruction from raw line-coordinate data.
-/
lemma endpointDistance_lower_of_offsetLineChord_fromEndpointDots
    {p q m u : Point} {ell cP sP cQ sQ cM sM : ℝ}
    (hq : q = ((p.1 + ell * u.1, p.2 + ell * u.2) : Point))
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1)
    (hell : 0 < ell)
    (hcircleP : cP ^ 2 + sP ^ 2 = 1)
    (hcircleQ : cQ ^ 2 + sQ ^ 2 = 1)
    (hcircleM : cM ^ 2 + sM ^ 2 = 1)
    (hPM : Disjoint (openUnitSquare p cP sP) (openUnitSquare m cM sM))
    (hMQ : Disjoint (openUnitSquare m cM sM) (openUnitSquare q cQ sQ))
    (hleft : 0 ≤ dotAt p m q)
    (hright : 0 ≤ dotAt q m p)
    (hxhalf : |signedLineOffset p m u| < (1 : ℝ) / 2) :
    1 + min (1 : ℝ) (Real.sqrt 2 - 2 * |signedLineOffset p m u|) ≤ ell := by
  have hbetween :=
    lineFootParameter_between_of_endpoint_dots
      (p := p) (q := q) (m := m) (u := u) (ell := ell)
      hq hu hell hleft hright
  exact endpointDistance_lower_of_offsetLineChord_anyOrientation
    (p := p) (q := q) (m := m) (u := u) (ell := ell)
    (f := lineFootParameter p m u) (x := signedLineOffset p m u)
    hq hu hcircleP hcircleQ hcircleM hPM hMQ
    (lineFootParameter_eq_offsetBase (p := p) (m := m) (u := u) hu)
    hxhalf hbetween.1 hbetween.2

/--
Short-offset endpoint obstruction from endpoint dots and a strict area bound.

The strict twice-area bound is the open-square version of the informal
`distance from the middle center to the endpoint line is at most tau` step.
-/
lemma endpointDistance_lower_of_shortOffsetLineChord_fromEndpointDotsAndArea
    {p q m u : Point} {ell cP sP cQ sQ cM sM : ℝ}
    (hq : q = ((p.1 + ell * u.1, p.2 + ell * u.2) : Point))
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1)
    (hell : 0 < ell)
    (hcircleP : cP ^ 2 + sP ^ 2 = 1)
    (hcircleQ : cQ ^ 2 + sQ ^ 2 = 1)
    (hcircleM : cM ^ 2 + sM ^ 2 = 1)
    (hPM : Disjoint (openUnitSquare p cP sP) (openUnitSquare m cM sM))
    (hMQ : Disjoint (openUnitSquare m cM sM) (openUnitSquare q cQ sQ))
    (hleft : 0 ≤ dotAt p m q)
    (hright : 0 ≤ dotAt q m p)
    (harea : twiceTriangleArea p q m <
      ell * ((Real.sqrt 2 - 1) / 2)) :
    2 ≤ ell := by
  have hxshort :
      |signedLineOffset p m u| < (Real.sqrt 2 - 1) / 2 :=
    abs_signedLineOffset_lt_of_twiceTriangleArea_lt_mul
      (p := p) (q := q) (m := m) (u := u) (ell := ell)
      hq hell harea
  exact endpointDistance_lower_of_shortOffsetLineChord_fromEndpointDots
    (p := p) (q := q) (m := m) (u := u) (ell := ell)
    hq hu hell hcircleP hcircleQ hcircleM hPM hMQ hleft hright hxshort

/--
Closed-short-offset endpoint obstruction from endpoint dots and a non-strict
twice-area bound.
-/
lemma endpointDistance_lower_of_shortOffsetLineChord_fromEndpointDotsAndArea_le
    {p q m u : Point} {ell cP sP cQ sQ cM sM : ℝ}
    (hq : q = ((p.1 + ell * u.1, p.2 + ell * u.2) : Point))
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1)
    (hell : 0 < ell)
    (hcircleP : cP ^ 2 + sP ^ 2 = 1)
    (hcircleQ : cQ ^ 2 + sQ ^ 2 = 1)
    (hcircleM : cM ^ 2 + sM ^ 2 = 1)
    (hPM : Disjoint (openUnitSquare p cP sP) (openUnitSquare m cM sM))
    (hMQ : Disjoint (openUnitSquare m cM sM) (openUnitSquare q cQ sQ))
    (hleft : 0 ≤ dotAt p m q)
    (hright : 0 ≤ dotAt q m p)
    (harea : twiceTriangleArea p q m ≤
      ell * ((Real.sqrt 2 - 1) / 2)) :
    2 ≤ ell := by
  have hxshort :
      |signedLineOffset p m u| ≤ (Real.sqrt 2 - 1) / 2 :=
    abs_signedLineOffset_le_of_twiceTriangleArea_le_mul
      (p := p) (q := q) (m := m) (u := u) (ell := ell)
      hq hell harea
  exact endpointDistance_lower_of_shortOffsetLineChord_fromEndpointDots_of_abs_le
    (p := p) (q := q) (m := m) (u := u) (ell := ell)
    hq hu hell hcircleP hcircleQ hcircleM hPM hMQ hleft hright hxshort

/--
Offset endpoint obstruction from endpoint dots and a strict area bound placing
the middle center inside the open radius-`1/2` disk around its center.
-/
lemma endpointDistance_lower_of_offsetLineChord_fromEndpointDotsAndArea
    {p q m u : Point} {ell cP sP cQ sQ cM sM : ℝ}
    (hq : q = ((p.1 + ell * u.1, p.2 + ell * u.2) : Point))
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1)
    (hell : 0 < ell)
    (hcircleP : cP ^ 2 + sP ^ 2 = 1)
    (hcircleQ : cQ ^ 2 + sQ ^ 2 = 1)
    (hcircleM : cM ^ 2 + sM ^ 2 = 1)
    (hPM : Disjoint (openUnitSquare p cP sP) (openUnitSquare m cM sM))
    (hMQ : Disjoint (openUnitSquare m cM sM) (openUnitSquare q cQ sQ))
    (hleft : 0 ≤ dotAt p m q)
    (hright : 0 ≤ dotAt q m p)
    (harea : twiceTriangleArea p q m < ell * ((1 : ℝ) / 2)) :
    1 + min (1 : ℝ) (Real.sqrt 2 - 2 * |signedLineOffset p m u|) ≤ ell := by
  have hxhalf :
      |signedLineOffset p m u| < (1 : ℝ) / 2 :=
    abs_signedLineOffset_lt_of_twiceTriangleArea_lt_mul
      (p := p) (q := q) (m := m) (u := u) (ell := ell)
      hq hell harea
  exact endpointDistance_lower_of_offsetLineChord_fromEndpointDots
    (p := p) (q := q) (m := m) (u := u) (ell := ell)
    hq hu hell hcircleP hcircleQ hcircleM hPM hMQ hleft hright hxhalf

/--
Short-offset endpoint obstruction using the ordinary triangle area `Delta`.
-/
lemma endpointDistance_lower_of_shortOffsetLineChord_fromEndpointDotsAndTriangleArea
    {p q m u : Point} {ell cP sP cQ sQ cM sM : ℝ}
    (hq : q = ((p.1 + ell * u.1, p.2 + ell * u.2) : Point))
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1)
    (hell : 0 < ell)
    (hcircleP : cP ^ 2 + sP ^ 2 = 1)
    (hcircleQ : cQ ^ 2 + sQ ^ 2 = 1)
    (hcircleM : cM ^ 2 + sM ^ 2 = 1)
    (hPM : Disjoint (openUnitSquare p cP sP) (openUnitSquare m cM sM))
    (hMQ : Disjoint (openUnitSquare m cM sM) (openUnitSquare q cQ sQ))
    (hleft : 0 ≤ dotAt p m q)
    (hright : 0 ≤ dotAt q m p)
    (harea : triangleArea p q m <
      ell * ((Real.sqrt 2 - 1) / 4)) :
    2 ≤ ell := by
  have htwice : twiceTriangleArea p q m <
      ell * ((Real.sqrt 2 - 1) / 2) := by
    rw [twiceTriangleArea_eq_two_mul_triangleArea]
    nlinarith
  exact endpointDistance_lower_of_shortOffsetLineChord_fromEndpointDotsAndArea
    (p := p) (q := q) (m := m) (u := u) (ell := ell)
    hq hu hell hcircleP hcircleQ hcircleM hPM hMQ hleft hright htwice

/--
Closed-short-offset endpoint obstruction using the ordinary triangle area
`Delta`.
-/
lemma endpointDistance_lower_of_shortOffsetLineChord_fromEndpointDotsAndTriangleArea_le
    {p q m u : Point} {ell cP sP cQ sQ cM sM : ℝ}
    (hq : q = ((p.1 + ell * u.1, p.2 + ell * u.2) : Point))
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1)
    (hell : 0 < ell)
    (hcircleP : cP ^ 2 + sP ^ 2 = 1)
    (hcircleQ : cQ ^ 2 + sQ ^ 2 = 1)
    (hcircleM : cM ^ 2 + sM ^ 2 = 1)
    (hPM : Disjoint (openUnitSquare p cP sP) (openUnitSquare m cM sM))
    (hMQ : Disjoint (openUnitSquare m cM sM) (openUnitSquare q cQ sQ))
    (hleft : 0 ≤ dotAt p m q)
    (hright : 0 ≤ dotAt q m p)
    (harea : triangleArea p q m ≤
      ell * ((Real.sqrt 2 - 1) / 4)) :
    2 ≤ ell := by
  have htwice : twiceTriangleArea p q m ≤
      ell * ((Real.sqrt 2 - 1) / 2) := by
    rw [twiceTriangleArea_eq_two_mul_triangleArea]
    nlinarith
  exact endpointDistance_lower_of_shortOffsetLineChord_fromEndpointDotsAndArea_le
    (p := p) (q := q) (m := m) (u := u) (ell := ell)
    hq hu hell hcircleP hcircleQ hcircleM hPM hMQ hleft hright htwice

/--
Offset endpoint obstruction using the ordinary triangle area `Delta`.
-/
lemma endpointDistance_lower_of_offsetLineChord_fromEndpointDotsAndTriangleArea
    {p q m u : Point} {ell cP sP cQ sQ cM sM : ℝ}
    (hq : q = ((p.1 + ell * u.1, p.2 + ell * u.2) : Point))
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1)
    (hell : 0 < ell)
    (hcircleP : cP ^ 2 + sP ^ 2 = 1)
    (hcircleQ : cQ ^ 2 + sQ ^ 2 = 1)
    (hcircleM : cM ^ 2 + sM ^ 2 = 1)
    (hPM : Disjoint (openUnitSquare p cP sP) (openUnitSquare m cM sM))
    (hMQ : Disjoint (openUnitSquare m cM sM) (openUnitSquare q cQ sQ))
    (hleft : 0 ≤ dotAt p m q)
    (hright : 0 ≤ dotAt q m p)
    (harea : triangleArea p q m < ell * ((1 : ℝ) / 4)) :
    1 + min (1 : ℝ) (Real.sqrt 2 - 2 * |signedLineOffset p m u|) ≤ ell := by
  have htwice : twiceTriangleArea p q m < ell * ((1 : ℝ) / 2) := by
    rw [twiceTriangleArea_eq_two_mul_triangleArea]
    nlinarith
  exact endpointDistance_lower_of_offsetLineChord_fromEndpointDotsAndArea
    (p := p) (q := q) (m := m) (u := u) (ell := ell)
    hq hu hell hcircleP hcircleQ hcircleM hPM hMQ hleft hright htwice

/--
Short-offset endpoint obstruction with the endpoint direction constructed from
the two endpoint centers and their distance.
-/
lemma endpointDistance_lower_of_shortOffsetLineChord_fromEndpointDistanceAndTriangleArea
    {p q m : Point} {ell cP sP cQ sQ cM sM : ℝ}
    (hell : 0 < ell)
    (hdist : sqDistance p q = ell ^ 2)
    (hcircleP : cP ^ 2 + sP ^ 2 = 1)
    (hcircleQ : cQ ^ 2 + sQ ^ 2 = 1)
    (hcircleM : cM ^ 2 + sM ^ 2 = 1)
    (hPM : Disjoint (openUnitSquare p cP sP) (openUnitSquare m cM sM))
    (hMQ : Disjoint (openUnitSquare m cM sM) (openUnitSquare q cQ sQ))
    (hleft : 0 ≤ dotAt p m q)
    (hright : 0 ≤ dotAt q m p)
    (harea : triangleArea p q m <
      ell * ((Real.sqrt 2 - 1) / 4)) :
    2 ≤ ell := by
  let u : Point := endpointDirection p q ell
  have hell_ne : ell ≠ 0 := ne_of_gt hell
  have hu : u.1 ^ 2 + u.2 ^ 2 = 1 := by
    simpa [u] using endpointDirection_sq (p := p) (q := q) hdist hell_ne
  have hq : q = ((p.1 + ell * u.1, p.2 + ell * u.2) : Point) := by
    simpa [u] using endpointDirection_param (p := p) (q := q) (ell := ell) hell_ne
  exact endpointDistance_lower_of_shortOffsetLineChord_fromEndpointDotsAndTriangleArea
    (p := p) (q := q) (m := m) (u := u) (ell := ell)
    hq hu hell hcircleP hcircleQ hcircleM hPM hMQ hleft hright harea

/--
Closed-short-offset endpoint obstruction with the endpoint direction
constructed from the two endpoint centers and their distance.
-/
lemma endpointDistance_lower_of_shortOffsetLineChord_fromEndpointDistanceAndTriangleArea_le
    {p q m : Point} {ell cP sP cQ sQ cM sM : ℝ}
    (hell : 0 < ell)
    (hdist : sqDistance p q = ell ^ 2)
    (hcircleP : cP ^ 2 + sP ^ 2 = 1)
    (hcircleQ : cQ ^ 2 + sQ ^ 2 = 1)
    (hcircleM : cM ^ 2 + sM ^ 2 = 1)
    (hPM : Disjoint (openUnitSquare p cP sP) (openUnitSquare m cM sM))
    (hMQ : Disjoint (openUnitSquare m cM sM) (openUnitSquare q cQ sQ))
    (hleft : 0 ≤ dotAt p m q)
    (hright : 0 ≤ dotAt q m p)
    (harea : triangleArea p q m ≤
      ell * ((Real.sqrt 2 - 1) / 4)) :
    2 ≤ ell := by
  let u : Point := endpointDirection p q ell
  have hell_ne : ell ≠ 0 := ne_of_gt hell
  have hu : u.1 ^ 2 + u.2 ^ 2 = 1 := by
    simpa [u] using endpointDirection_sq (p := p) (q := q) hdist hell_ne
  have hq : q = ((p.1 + ell * u.1, p.2 + ell * u.2) : Point) := by
    simpa [u] using endpointDirection_param (p := p) (q := q) (ell := ell) hell_ne
  exact endpointDistance_lower_of_shortOffsetLineChord_fromEndpointDotsAndTriangleArea_le
    (p := p) (q := q) (m := m) (u := u) (ell := ell)
    hq hu hell hcircleP hcircleQ hcircleM hPM hMQ hleft hright harea

/--
Offset endpoint obstruction with the endpoint direction constructed from the
two endpoint centers and their distance.
-/
lemma endpointDistance_lower_of_offsetLineChord_fromEndpointDistanceAndTriangleArea
    {p q m : Point} {ell cP sP cQ sQ cM sM : ℝ}
    (hell : 0 < ell)
    (hdist : sqDistance p q = ell ^ 2)
    (hcircleP : cP ^ 2 + sP ^ 2 = 1)
    (hcircleQ : cQ ^ 2 + sQ ^ 2 = 1)
    (hcircleM : cM ^ 2 + sM ^ 2 = 1)
    (hPM : Disjoint (openUnitSquare p cP sP) (openUnitSquare m cM sM))
    (hMQ : Disjoint (openUnitSquare m cM sM) (openUnitSquare q cQ sQ))
    (hleft : 0 ≤ dotAt p m q)
    (hright : 0 ≤ dotAt q m p)
    (harea : triangleArea p q m < ell * ((1 : ℝ) / 4)) :
    1 + min (1 : ℝ)
        (Real.sqrt 2 - 2 * |signedLineOffset p m (endpointDirection p q ell)|) ≤ ell := by
  let u : Point := endpointDirection p q ell
  have hell_ne : ell ≠ 0 := ne_of_gt hell
  have hu : u.1 ^ 2 + u.2 ^ 2 = 1 := by
    simpa [u] using endpointDirection_sq (p := p) (q := q) hdist hell_ne
  have hq : q = ((p.1 + ell * u.1, p.2 + ell * u.2) : Point) := by
    simpa [u] using endpointDirection_param (p := p) (q := q) (ell := ell) hell_ne
  simpa [u] using
    endpointDistance_lower_of_offsetLineChord_fromEndpointDotsAndTriangleArea
      (p := p) (q := q) (m := m) (u := u) (ell := ell)
      hq hu hell hcircleP hcircleQ hcircleM hPM hMQ hleft hright harea

/--
Short-offset endpoint obstruction when the middle angle is right or obtuse.

The middle nonpositive dot product supplies the two endpoint dot-product
hypotheses needed by the endpoint-distance framework.
-/
lemma endpointDistance_lower_of_shortOffsetLineChord_fromEndpointDistanceAndMiddleDot
    {p q m : Point} {ell cP sP cQ sQ cM sM : ℝ}
    (hell : 0 < ell)
    (hdist : sqDistance p q = ell ^ 2)
    (hcircleP : cP ^ 2 + sP ^ 2 = 1)
    (hcircleQ : cQ ^ 2 + sQ ^ 2 = 1)
    (hcircleM : cM ^ 2 + sM ^ 2 = 1)
    (hPM : Disjoint (openUnitSquare p cP sP) (openUnitSquare m cM sM))
    (hMQ : Disjoint (openUnitSquare m cM sM) (openUnitSquare q cQ sQ))
    (hmiddle : dotAt m p q ≤ 0)
    (harea : triangleArea p q m <
      ell * ((Real.sqrt 2 - 1) / 4)) :
    2 ≤ ell := by
  have hdots := endpoint_dots_nonneg_of_middleDot_nonpos
    (p := p) (m := m) (q := q) hmiddle
  exact endpointDistance_lower_of_shortOffsetLineChord_fromEndpointDistanceAndTriangleArea
    (p := p) (q := q) (m := m) (ell := ell)
    hell hdist hcircleP hcircleQ hcircleM hPM hMQ hdots.1 hdots.2 harea

/--
Closed-short-offset endpoint obstruction when the middle angle is right or
obtuse.
-/
lemma endpointDistance_lower_of_shortOffsetLineChord_fromEndpointDistanceAndMiddleDot_le
    {p q m : Point} {ell cP sP cQ sQ cM sM : ℝ}
    (hell : 0 < ell)
    (hdist : sqDistance p q = ell ^ 2)
    (hcircleP : cP ^ 2 + sP ^ 2 = 1)
    (hcircleQ : cQ ^ 2 + sQ ^ 2 = 1)
    (hcircleM : cM ^ 2 + sM ^ 2 = 1)
    (hPM : Disjoint (openUnitSquare p cP sP) (openUnitSquare m cM sM))
    (hMQ : Disjoint (openUnitSquare m cM sM) (openUnitSquare q cQ sQ))
    (hmiddle : dotAt m p q ≤ 0)
    (harea : triangleArea p q m ≤
      ell * ((Real.sqrt 2 - 1) / 4)) :
    2 ≤ ell := by
  have hdots := endpoint_dots_nonneg_of_middleDot_nonpos
    (p := p) (m := m) (q := q) hmiddle
  exact endpointDistance_lower_of_shortOffsetLineChord_fromEndpointDistanceAndTriangleArea_le
    (p := p) (q := q) (m := m) (ell := ell)
    hell hdist hcircleP hcircleQ hcircleM hPM hMQ hdots.1 hdots.2 harea

/--
Offset endpoint obstruction when the middle angle is right or obtuse.
-/
lemma endpointDistance_lower_of_offsetLineChord_fromEndpointDistanceAndMiddleDot
    {p q m : Point} {ell cP sP cQ sQ cM sM : ℝ}
    (hell : 0 < ell)
    (hdist : sqDistance p q = ell ^ 2)
    (hcircleP : cP ^ 2 + sP ^ 2 = 1)
    (hcircleQ : cQ ^ 2 + sQ ^ 2 = 1)
    (hcircleM : cM ^ 2 + sM ^ 2 = 1)
    (hPM : Disjoint (openUnitSquare p cP sP) (openUnitSquare m cM sM))
    (hMQ : Disjoint (openUnitSquare m cM sM) (openUnitSquare q cQ sQ))
    (hmiddle : dotAt m p q ≤ 0)
    (harea : triangleArea p q m < ell * ((1 : ℝ) / 4)) :
    1 + min (1 : ℝ)
        (Real.sqrt 2 - 2 * |signedLineOffset p m (endpointDirection p q ell)|) ≤ ell := by
  have hdots := endpoint_dots_nonneg_of_middleDot_nonpos
    (p := p) (m := m) (q := q) hmiddle
  exact endpointDistance_lower_of_offsetLineChord_fromEndpointDistanceAndTriangleArea
    (p := p) (q := q) (m := m) (ell := ell)
    hell hdist hcircleP hcircleQ hcircleM hPM hMQ hdots.1 hdots.2 harea

/--
Scalar conversion used after the endpoint-distance conclusion in Theorem
`thm:offset-chord-three`.

If the chord lower bound gives
`1 + min 1 (sqrt 2 - 2*r) <= ell`, the area-per-distance ratio is at least
`(sqrt 2 - 1) / 2`, and the actual offset `r` is bounded by that ratio, then
the TeX inequality `1 + sqrt 2 <= ell + 2*P/ell` follows.
-/
lemma offsetChord_endpointLower_to_areaRatio
    {ell P r : ℝ}
    (hPratio : (Real.sqrt 2 - 1) / 2 ≤ P / ell)
    (hr : r ≤ P / ell)
    (hlower : 1 + min (1 : ℝ) (Real.sqrt 2 - 2 * r) ≤ ell) :
    1 + Real.sqrt 2 ≤ ell + 2 * (P / ell) := by
  by_cases hcentral : (1 : ℝ) ≤ Real.sqrt 2 - 2 * r
  · have hmin :
        min (1 : ℝ) (Real.sqrt 2 - 2 * r) = 1 :=
      min_eq_left hcentral
    rw [hmin] at hlower
    have hratio : Real.sqrt 2 - 1 ≤ 2 * (P / ell) := by
      nlinarith
    nlinarith
  · have hmin :
        min (1 : ℝ) (Real.sqrt 2 - 2 * r) = Real.sqrt 2 - 2 * r :=
      min_eq_right (le_of_not_ge hcentral)
    rw [hmin] at hlower
    have hoffset : 2 * r ≤ 2 * (P / ell) := by
      nlinarith
    nlinarith

/--
Monotonicity of `x + 2*P/x` on the interval used in Theorem
`thm:offset-chord-three`, expressed in the algebraic form needed by Lean.
-/
lemma offsetChord_areaRatio_mono_on_endpoint_interval
    {P c D d : ℝ}
    (hd : 0 < d)
    (hc_low : 2 * d ≤ c)
    (hcD : c ≤ D)
    (hP : P ≤ 2 * d ^ 2) :
    c + 2 * (P / c) ≤ D + 2 * (P / D) := by
  have hc_pos : 0 < c := by nlinarith
  have hD_pos : 0 < D := by nlinarith
  have hD_low : 2 * d ≤ D := le_trans hc_low hcD
  have hcd_low : (2 * d) * (2 * d) ≤ c * D :=
    mul_le_mul hc_low hD_low (by nlinarith) (by nlinarith)
  have htwop_cd : 2 * P ≤ c * D := by
    nlinarith
  have hden_pos : 0 < c * D := mul_pos hc_pos hD_pos
  have hmain :
      (c + 2 * (P / c)) * (c * D) ≤
        (D + 2 * (P / D)) * (c * D) := by
    field_simp [ne_of_gt hc_pos, ne_of_gt hD_pos]
    nlinarith [mul_nonneg (sub_nonneg.mpr hcD) (sub_nonneg.mpr htwop_cd)]
  exact le_of_mul_le_mul_right hmain hden_pos

/--
Final scalar contradiction in Theorem `thm:offset-chord-three`, after the
endpoint-distance lower bound and endpoint-distance interval have been
established.
-/
lemma offsetChord_scalar_contradiction_from_endpoint_bounds
    {P ell D d r : ℝ}
    (hP0 : 0 ≤ P)
    (hell : 0 < ell)
    (hD : 0 < D)
    (hd : 0 < d)
    (hPratioD : (Real.sqrt 2 - 1) / 2 ≤ P / D)
    (hr : r ≤ P / ell)
    (hlower : 1 + min (1 : ℝ) (Real.sqrt 2 - 2 * r) ≤ ell)
    (hell_low : 2 * d ≤ ell)
    (hell_D : ell ≤ D)
    (hPmono : P ≤ 2 * d ^ 2)
    (hfinal : D + 2 * (P / D) < 1 + Real.sqrt 2) :
    False := by
  have hden_pos : 0 < ell * D := mul_pos hell hD
  have hdiv_le : P / D ≤ P / ell := by
    have hmul :
        (P / D) * (ell * D) ≤ (P / ell) * (ell * D) := by
      field_simp [ne_of_gt hell, ne_of_gt hD]
      nlinarith [mul_nonneg hP0 (sub_nonneg.mpr hell_D)]
    exact le_of_mul_le_mul_right hmul hden_pos
  have hPratio_ell : (Real.sqrt 2 - 1) / 2 ≤ P / ell :=
    le_trans hPratioD hdiv_le
  have hleft : 1 + Real.sqrt 2 ≤ ell + 2 * (P / ell) :=
    offsetChord_endpointLower_to_areaRatio hPratio_ell hr hlower
  have hright : ell + 2 * (P / ell) ≤ D + 2 * (P / D) :=
    offsetChord_areaRatio_mono_on_endpoint_interval hd hell_low hell_D hPmono
  linarith

private lemma sqrt_two_lt_five_thirds : Real.sqrt 2 < (5 : ℝ) / 3 := by
  have hsquares : (Real.sqrt 2) ^ 2 < ((5 : ℝ) / 3) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  exact (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).1 hsquares

private lemma one_add_sqrt_two_lt_eight_thirds :
    1 + Real.sqrt 2 < (8 : ℝ) / 3 := by
  have hsqrt := sqrt_two_lt_five_thirds
  nlinarith

private lemma offsetChord_final_lower_of_D_d_bounds
    {D d : ℝ}
    (hD : 0 < D)
    (hD_ge : (5 : ℝ) / 3 ≤ D)
    (hd_ge : (5 : ℝ) / 6 ≤ d) :
    (8 : ℝ) / 3 ≤ D + 2 * (d / D) := by
  have hpoly : 0 ≤ (3 * D - 5) * (D - 1) := by
    exact mul_nonneg (by nlinarith) (by nlinarith)
  have hpoly' : 0 ≤ 3 * D ^ 2 - 8 * D + 6 * d := by
    nlinarith
  have hmul :
      ((8 : ℝ) / 3) * (3 * D) ≤ (D + 2 * (d / D)) * (3 * D) := by
    have hleft : ((8 : ℝ) / 3) * (3 * D) = 8 * D := by ring
    have hright : (D + 2 * (d / D)) * (3 * D) = 3 * D ^ 2 + 6 * d := by
      field_simp [ne_of_gt hD]
      ring
    rw [hleft, hright]
    nlinarith
  exact le_of_mul_le_mul_right hmul (by nlinarith)

/--
The non-strict area-gap hypothesis in Theorem `thm:offset-chord-three` becomes
strict in any ordered three-center configuration satisfying the final scalar
hypothesis.

If equality `w*h = d` held, the two adjacent vertical gaps would force
`w <= 1/2`, hence `d >= 5/6` and `D >= 5/3`; then
`D + 2*d/D >= 8/3 > 1 + sqrt 2`, contradicting the final hypothesis.
-/
lemma offsetChord_area_gap_strict_of_height_span_and_final
    {w h D : ℝ}
    (hw0 : 0 ≤ w) (hw1 : w < 1)
    (hD : 0 < D)
    (hDsq : D ^ 2 = w ^ 2 + h ^ 2)
    (hheight : 2 * Real.sqrt (1 - w ^ 2) ≤ h)
    (harea_le_gap : w * h ≤ Real.sqrt (1 - w ^ 2))
    (hfinal : D + 2 * ((w * h) / D) < 1 + Real.sqrt 2) :
    w * h < Real.sqrt (1 - w ^ 2) := by
  let d : ℝ := Real.sqrt (1 - w ^ 2)
  have hwle : w ≤ 1 := le_of_lt hw1
  have hrad : 0 ≤ 1 - w ^ 2 := by
    have hsq : w ^ 2 ≤ (1 : ℝ) ^ 2 :=
      (sq_le_sq₀ hw0 (by norm_num)).2 hwle
    nlinarith
  have hrad_pos : 0 < 1 - w ^ 2 := by
    have hsq : w ^ 2 < (1 : ℝ) ^ 2 :=
      (sq_lt_sq₀ hw0 (by norm_num)).2 hw1
    nlinarith
  have hd_pos : 0 < d := by
    simpa [d] using Real.sqrt_pos.2 hrad_pos
  have hd_sq : d ^ 2 = 1 - w ^ 2 := by
    simpa [d] using Real.sq_sqrt hrad
  by_contra hnot
  have hgap_le : d ≤ w * h := by
    simpa [d] using le_of_not_gt hnot
  have hP_eq : w * h = d := by
    have hP_le : w * h ≤ d := by simpa [d] using harea_le_gap
    linarith
  have hw_half : w ≤ (1 : ℝ) / 2 := by
    have hmul : 2 * w * d ≤ w * h := by
      have h := mul_le_mul_of_nonneg_left hheight hw0
      nlinarith
    have h2wd : 2 * w * d ≤ d := by
      rw [hP_eq] at hmul
      exact hmul
    have hdiv : 2 * w ≤ d / d := by
      rw [le_div_iff₀ hd_pos]
      simpa [mul_assoc] using h2wd
    have hd_ne : d ≠ 0 := ne_of_gt hd_pos
    rw [div_self hd_ne] at hdiv
    nlinarith
  have hw_sq_le : w ^ 2 ≤ ((1 : ℝ) / 2) ^ 2 :=
    (sq_le_sq₀ hw0 (by norm_num)).2 hw_half
  have hd_ge : (5 : ℝ) / 6 ≤ d := by
    have hsq : ((5 : ℝ) / 6) ^ 2 ≤ d ^ 2 := by
      rw [hd_sq]
      nlinarith
    exact (sq_le_sq₀ (by norm_num) (le_of_lt hd_pos)).1 hsq
  have hh_nonneg : 0 ≤ h := by
    linarith
  have hD_ge_h : h ≤ D := by
    have hsq : h ^ 2 ≤ D ^ 2 := by
      rw [hDsq]
      nlinarith [sq_nonneg w]
    exact (sq_le_sq₀ hh_nonneg (le_of_lt hD)).1 hsq
  have hD_ge : (5 : ℝ) / 3 ≤ D := by
    have hh_ge : (5 : ℝ) / 3 ≤ h := by
      nlinarith
    linarith
  have htarget_lt : 1 + Real.sqrt 2 < (8 : ℝ) / 3 :=
    one_add_sqrt_two_lt_eight_thirds
  have hlower : (8 : ℝ) / 3 ≤ D + 2 * (d / D) :=
    offsetChord_final_lower_of_D_d_bounds hD hD_ge hd_ge
  have hfinal_d : D + 2 * (d / D) < 1 + Real.sqrt 2 := by
    simpa [hP_eq, d] using hfinal
  linarith

private lemma inv_sqrt_two_sq : (1 / Real.sqrt 2 : ℝ) ^ 2 = (1 : ℝ) / 2 := by
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma wideStrip_width_pos
    {w : ℝ}
    (hw : 1 / Real.sqrt 2 ≤ w) :
    0 < w := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hinv_pos : 0 < (1 : ℝ) / Real.sqrt 2 := one_div_pos.mpr hsqrt_pos
  linarith

private lemma half_le_sq_of_inv_sqrt_two_le
    {w : ℝ}
    (hw : 1 / Real.sqrt 2 ≤ w) :
    (1 : ℝ) / 2 ≤ w ^ 2 := by
  have hinv_nonneg : 0 ≤ (1 : ℝ) / Real.sqrt 2 := by
    positivity
  have hw_nonneg : 0 ≤ w := le_of_lt (wideStrip_width_pos hw)
  have hsq := (sq_le_sq₀ hinv_nonneg hw_nonneg).2 hw
  simpa [inv_sqrt_two_sq] using hsq

private lemma one_sub_sq_nonneg_of_width_lt_one
    {w : ℝ}
    (hw0 : 0 ≤ w) (hw1 : w < 1) :
    0 ≤ 1 - w ^ 2 := by
  have hwle : w ≤ 1 := le_of_lt hw1
  have hsq : w ^ 2 ≤ (1 : ℝ) ^ 2 :=
    (sq_le_sq₀ hw0 (by norm_num)).2 hwle
  nlinarith

private lemma one_sub_sq_nonneg_of_width_le_one
    {w : ℝ}
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    0 ≤ 1 - w ^ 2 := by
  have hsq : w ^ 2 ≤ (1 : ℝ) ^ 2 :=
    (sq_le_sq₀ hw0 (by norm_num)).2 hw1
  nlinarith

/--
Scalar inequality used in Lemma `lem:wide-strip-obtuse-triple` from
`doc/chapters/nmax_two_obstructions.tex`.
-/
lemma wideStrip_one_sub_sq_le_mul_sqrt
    {w : ℝ}
    (hw : 1 / Real.sqrt 2 ≤ w) (hw1 : w < 1) :
    1 - w ^ 2 ≤ w * Real.sqrt (1 - w ^ 2) := by
  have hw0 : 0 ≤ w := le_of_lt (wideStrip_width_pos hw)
  have hhalf : (1 : ℝ) / 2 ≤ w ^ 2 := half_le_sq_of_inv_sqrt_two_le hw
  have hz : 0 ≤ 1 - w ^ 2 := one_sub_sq_nonneg_of_width_lt_one hw0 hw1
  have hright_nonneg : 0 ≤ w * Real.sqrt (1 - w ^ 2) :=
    mul_nonneg hw0 (Real.sqrt_nonneg _)
  have hsquares :
      (1 - w ^ 2) ^ 2 ≤ (w * Real.sqrt (1 - w ^ 2)) ^ 2 := by
    have hsqrt_sq : (Real.sqrt (1 - w ^ 2)) ^ 2 = 1 - w ^ 2 :=
      Real.sq_sqrt hz
    nlinarith
  exact (sq_le_sq₀ hz hright_nonneg).1 hsquares

/--
Scalar inequality used in the same-sign case of Lemma
`lem:wide-strip-obtuse-triple`.
-/
lemma wideStrip_inv_le_width_add_sqrt
    {w : ℝ}
    (hw : 1 / Real.sqrt 2 ≤ w) (hw1 : w < 1) :
    1 / w ≤ w + Real.sqrt (1 - w ^ 2) := by
  have hwpos : 0 < w := wideStrip_width_pos hw
  have hkey : 1 - w ^ 2 ≤ w * Real.sqrt (1 - w ^ 2) :=
    wideStrip_one_sub_sq_le_mul_sqrt hw hw1
  rw [div_le_iff₀ hwpos]
  nlinarith

/--
Endpoint inequality used in the opposite-horizontal-side case of Lemma
`lem:wide-strip-obtuse-triple`.
-/
lemma wideStrip_inv_le_one_add_sqrt
    {w : ℝ}
    (hw : 1 / Real.sqrt 2 ≤ w) (hw1 : w < 1) :
    1 / w ≤ 1 + Real.sqrt (1 - w ^ 2) := by
  have hmain : 1 / w ≤ w + Real.sqrt (1 - w ^ 2) :=
    wideStrip_inv_le_width_add_sqrt hw hw1
  nlinarith

/--
Scalar contradiction used in the same-vertical-side case of Lemma
`lem:wide-strip-obtuse-triple`.
-/
lemma wideStrip_sameVerticalSide_scalar_contradiction
    {a b P Q w : ℝ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hP0 : 0 ≤ P) (hQ0 : 0 ≤ Q)
    (habw : a + b ≤ w) (hw1 : w < 1)
    (hPdist : 1 ≤ a ^ 2 + P ^ 2)
    (hQdist : 1 ≤ b ^ 2 + Q ^ 2)
    (hPQ : P * Q ≤ a * b) :
    False := by
  have hab_nonneg : 0 ≤ a + b := by linarith
  have hab_lt_one : a + b < 1 := by linarith
  have hsum_sq_lt : (a + b) ^ 2 < (1 : ℝ) ^ 2 :=
    (sq_lt_sq₀ hab_nonneg (by norm_num)).2 hab_lt_one
  have hsumsq_lt : a ^ 2 + b ^ 2 < 1 := by
    have hab_prod_nonneg : 0 ≤ 2 * a * b := by positivity
    nlinarith
  have hPa : 1 - a ^ 2 ≤ P ^ 2 := by nlinarith
  have hQb : 1 - b ^ 2 ≤ Q ^ 2 := by nlinarith
  have hPa_nonneg : 0 ≤ 1 - a ^ 2 := by nlinarith
  have hQb_nonneg : 0 ≤ 1 - b ^ 2 := by nlinarith
  have hprod_lower : (1 - a ^ 2) * (1 - b ^ 2) ≤ P ^ 2 * Q ^ 2 :=
    mul_le_mul hPa hQb hQb_nonneg (sq_nonneg P)
  have hPQ_nonneg : 0 ≤ P * Q := mul_nonneg hP0 hQ0
  have hab_nonneg' : 0 ≤ a * b := mul_nonneg ha0 hb0
  have hprod_upper : P ^ 2 * Q ^ 2 ≤ a ^ 2 * b ^ 2 := by
    have hsq : (P * Q) ^ 2 ≤ (a * b) ^ 2 :=
      (sq_le_sq₀ hPQ_nonneg hab_nonneg').2 hPQ
    nlinarith
  nlinarith

private lemma sqrt_one_sub_add_sq_le_sqrt_mul_add_mul
    {a b : ℝ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hab1 : a + b ≤ 1) :
    Real.sqrt (1 - (a + b) ^ 2) ≤
      Real.sqrt ((1 - a ^ 2) * (1 - b ^ 2)) + a * b := by
  have hab0 : 0 ≤ a + b := by linarith
  have ha1 : a ≤ 1 := by linarith
  have hb1 : b ≤ 1 := by linarith
  have ha_rad : 0 ≤ 1 - a ^ 2 := by
    have hsq : a ^ 2 ≤ (1 : ℝ) ^ 2 := (sq_le_sq₀ ha0 (by norm_num)).2 ha1
    nlinarith
  have hb_rad : 0 ≤ 1 - b ^ 2 := by
    have hsq : b ^ 2 ≤ (1 : ℝ) ^ 2 := (sq_le_sq₀ hb0 (by norm_num)).2 hb1
    nlinarith
  have hab_rad : 0 ≤ 1 - (a + b) ^ 2 := by
    have hsq : (a + b) ^ 2 ≤ (1 : ℝ) ^ 2 :=
      (sq_le_sq₀ hab0 (by norm_num)).2 hab1
    nlinarith
  have hprod_rad : 0 ≤ (1 - a ^ 2) * (1 - b ^ 2) :=
    mul_nonneg ha_rad hb_rad
  have hright_nonneg :
      0 ≤ Real.sqrt ((1 - a ^ 2) * (1 - b ^ 2)) + a * b := by
    exact add_nonneg (Real.sqrt_nonneg _) (mul_nonneg ha0 hb0)
  have hsq :
      (Real.sqrt (1 - (a + b) ^ 2)) ^ 2 ≤
        (Real.sqrt ((1 - a ^ 2) * (1 - b ^ 2)) + a * b) ^ 2 := by
    rw [Real.sq_sqrt hab_rad]
    nlinarith [Real.sq_sqrt hprod_rad, mul_nonneg ha0 hb0,
      Real.sqrt_nonneg ((1 - a ^ 2) * (1 - b ^ 2))]
  exact (sq_le_sq₀ (Real.sqrt_nonneg _) hright_nonneg).1 hsq

/--
Endpoint-minimum scalar inequality used in the opposite-horizontal-side case of
Lemma `lem:wide-strip-obtuse-triple`.
-/
lemma wideStrip_sqrt_sum_lower_of_add_le
    {a b w : ℝ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (habw : a + b ≤ w) (hw1 : w < 1) :
    1 + Real.sqrt (1 - w ^ 2) ≤
      Real.sqrt (1 - a ^ 2) + Real.sqrt (1 - b ^ 2) := by
  have hw0 : 0 ≤ w := by linarith
  have hab0 : 0 ≤ a + b := by linarith
  have hab1 : a + b ≤ 1 := by linarith
  have ha_lt_one : a < 1 := by linarith
  have hb_lt_one : b < 1 := by linarith
  have ha_rad : 0 ≤ 1 - a ^ 2 := one_sub_sq_nonneg_of_width_lt_one ha0 ha_lt_one
  have hb_rad : 0 ≤ 1 - b ^ 2 := one_sub_sq_nonneg_of_width_lt_one hb0 hb_lt_one
  have hw_rad : 0 ≤ 1 - w ^ 2 := one_sub_sq_nonneg_of_width_lt_one hw0 hw1
  have hw_le_sum_rad : 1 - w ^ 2 ≤ 1 - (a + b) ^ 2 := by
    have hsq : (a + b) ^ 2 ≤ w ^ 2 :=
      (sq_le_sq₀ hab0 hw0).2 habw
    nlinarith
  have hsqrt_w_le_sum :
      Real.sqrt (1 - w ^ 2) ≤ Real.sqrt (1 - (a + b) ^ 2) :=
    Real.sqrt_le_sqrt hw_le_sum_rad
  have hcos :
      Real.sqrt (1 - w ^ 2) ≤
        Real.sqrt ((1 - a ^ 2) * (1 - b ^ 2)) + a * b :=
    le_trans hsqrt_w_le_sum
      (sqrt_one_sub_add_sq_le_sqrt_mul_add_mul ha0 hb0 hab1)
  have hsum_square : a ^ 2 + b ^ 2 + 2 * a * b ≤ w ^ 2 := by
    have hsq : (a + b) ^ 2 ≤ w ^ 2 :=
      (sq_le_sq₀ hab0 hw0).2 habw
    nlinarith
  have hprod_sqrt :
      Real.sqrt ((1 - a ^ 2) * (1 - b ^ 2)) =
        Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2) := by
    rw [Real.sqrt_mul ha_rad]
  rw [hprod_sqrt] at hcos
  have htarget_nonneg : 0 ≤ 1 + Real.sqrt (1 - w ^ 2) := by positivity
  have hsum_nonneg :
      0 ≤ Real.sqrt (1 - a ^ 2) + Real.sqrt (1 - b ^ 2) := by positivity
  have hsq :
      (1 + Real.sqrt (1 - w ^ 2)) ^ 2 ≤
        (Real.sqrt (1 - a ^ 2) + Real.sqrt (1 - b ^ 2)) ^ 2 := by
    rw [add_sq, add_sq, Real.sq_sqrt hw_rad, Real.sq_sqrt ha_rad, Real.sq_sqrt hb_rad]
    nlinarith
  exact (sq_le_sq₀ htarget_nonneg hsum_nonneg).1 hsq

private lemma sqrt_one_sub_sq_le_of_sq_add_ge_one
    {a P : ℝ}
    (hP0 : 0 ≤ P) (hdist : 1 ≤ a ^ 2 + P ^ 2) :
    Real.sqrt (1 - a ^ 2) ≤ P := by
  rw [Real.sqrt_le_left hP0]
  nlinarith

/--
Scalar branch of Lemma `lem:wide-strip-obtuse-triple` where the two horizontal
offsets from the obtuse vertex have opposite signs.
-/
lemma wideStrip_oppositeHorizontalSide_scalar
    {a b P Q w : ℝ}
    (hw : 1 / Real.sqrt 2 ≤ w) (hw1 : w < 1)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hP0 : 0 ≤ P) (hQ0 : 0 ≤ Q)
    (habw : a + b ≤ w)
    (hPdist : 1 ≤ a ^ 2 + P ^ 2)
    (hQdist : 1 ≤ b ^ 2 + Q ^ 2) :
    1 / w ≤ P + Q := by
  have hP_lower : Real.sqrt (1 - a ^ 2) ≤ P :=
    sqrt_one_sub_sq_le_of_sq_add_ge_one hP0 hPdist
  have hQ_lower : Real.sqrt (1 - b ^ 2) ≤ Q :=
    sqrt_one_sub_sq_le_of_sq_add_ge_one hQ0 hQdist
  have hsqrt_sum :
      1 + Real.sqrt (1 - w ^ 2) ≤
        Real.sqrt (1 - a ^ 2) + Real.sqrt (1 - b ^ 2) :=
    wideStrip_sqrt_sum_lower_of_add_le ha0 hb0 habw hw1
  have hinv : 1 / w ≤ 1 + Real.sqrt (1 - w ^ 2) :=
    wideStrip_inv_le_one_add_sqrt hw hw1
  linarith

/--
Same-horizontal-side scalar branch of Lemma `lem:wide-strip-obtuse-triple` in
the subcase `1 <= a ^ 2 + b ^ 2`.
-/
lemma wideStrip_sameHorizontalSide_large_sq_scalar
    {a b P Q w : ℝ}
    (hw : 1 / Real.sqrt 2 ≤ w) (hw1 : w < 1)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hP0 : 0 ≤ P) (hQ0 : 0 ≤ Q)
    (haw : a ≤ w) (hbw : b ≤ w)
    (hsum : 1 ≤ a ^ 2 + b ^ 2)
    (hPdist : 1 ≤ a ^ 2 + P ^ 2)
    (hQdist : 1 ≤ b ^ 2 + Q ^ 2)
    (hPQ : a * b ≤ P * Q) :
    1 / w ≤ P + Q := by
  set d : ℝ := Real.sqrt (1 - w ^ 2) with hd_def
  have hw0 : 0 ≤ w := le_of_lt (wideStrip_width_pos hw)
  have hd0 : 0 ≤ d := by positivity
  have hz : 0 ≤ 1 - w ^ 2 := one_sub_sq_nonneg_of_width_lt_one hw0 hw1
  have hd_sq : d ^ 2 = 1 - w ^ 2 := by
    rw [hd_def, Real.sq_sqrt hz]
  have ha_le_w_sq : a ^ 2 ≤ w ^ 2 := (sq_le_sq₀ ha0 hw0).2 haw
  have hb_le_w_sq : b ^ 2 ≤ w ^ 2 := (sq_le_sq₀ hb0 hw0).2 hbw
  have hd_le_a : d ≤ a := by
    have hsq : d ^ 2 ≤ a ^ 2 := by nlinarith
    exact (sq_le_sq₀ hd0 ha0).1 hsq
  have hd_le_b : d ≤ b := by
    have hsq : d ^ 2 ≤ b ^ 2 := by nlinarith
    exact (sq_le_sq₀ hd0 hb0).1 hsq
  have hd_le_w : d ≤ w := le_trans hd_le_a haw
  have hwd_nonneg : 0 ≤ w - d := by linarith
  have habs : |a - b| ≤ w - d := by
    rw [abs_le]
    constructor <;> linarith
  have hdiff_sq : (a - b) ^ 2 ≤ (w - d) ^ 2 := by
    have hsq := (sq_le_sq₀ (abs_nonneg (a - b)) hwd_nonneg).2 habs
    simpa [sq_abs] using hsq
  have hside_sq :
      (w + d) ^ 2 ≤ (P + Q) ^ 2 := by
    have hlower : 2 - (a - b) ^ 2 ≤ (P + Q) ^ 2 := by
      nlinarith
    have hwd : (w + d) ^ 2 = 2 - (w - d) ^ 2 := by
      nlinarith
    nlinarith
  have hleft_nonneg : 0 ≤ w + d := add_nonneg hw0 hd0
  have hright_nonneg : 0 ≤ P + Q := add_nonneg hP0 hQ0
  have hside : w + d ≤ P + Q :=
    (sq_le_sq₀ hleft_nonneg hright_nonneg).1 hside_sq
  have hinv : 1 / w ≤ w + d := by
    simpa [hd_def] using wideStrip_inv_le_width_add_sqrt hw hw1
  linarith

private lemma wideStrip_radical_product_ge_endpoint
    {a b w : ℝ}
    (hw : 1 / Real.sqrt 2 ≤ w) (hw1 : w < 1)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (haw : a ≤ w) (hbw : b ≤ w)
    (hsum : a ^ 2 + b ^ 2 ≤ 1) :
    w ^ 2 * (1 - w ^ 2) ≤ (1 - a ^ 2) * (1 - b ^ 2) := by
  have hw0 : 0 ≤ w := le_of_lt (wideStrip_width_pos hw)
  have hhalf : (1 : ℝ) / 2 ≤ w ^ 2 := half_le_sq_of_inv_sqrt_two_le hw
  have hz : 0 ≤ 1 - w ^ 2 := one_sub_sq_nonneg_of_width_lt_one hw0 hw1
  have ha_le_w_sq : a ^ 2 ≤ w ^ 2 := (sq_le_sq₀ ha0 hw0).2 haw
  have hb_le_w_sq : b ^ 2 ≤ w ^ 2 := (sq_le_sq₀ hb0 hw0).2 hbw
  by_cases ha_small : a ^ 2 ≤ 1 - w ^ 2
  · have hleft : w ^ 2 ≤ 1 - a ^ 2 := by nlinarith
    have hright : 1 - w ^ 2 ≤ 1 - b ^ 2 := by nlinarith
    have hrad_a : 0 ≤ 1 - a ^ 2 := by nlinarith
    exact mul_le_mul hleft hright hz hrad_a
  · have ha_low : 1 - w ^ 2 ≤ a ^ 2 := by linarith
    have hrad_a : 0 ≤ 1 - a ^ 2 := by nlinarith
    have hendpoint : w ^ 2 * (1 - w ^ 2) ≤ a ^ 2 * (1 - a ^ 2) := by
      have hprod : 0 ≤ (a ^ 2 - (1 - w ^ 2)) * (w ^ 2 - a ^ 2) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    have hb_bound : b ^ 2 ≤ 1 - a ^ 2 := by nlinarith
    have hright : a ^ 2 ≤ 1 - b ^ 2 := by nlinarith
    have hmul : a ^ 2 * (1 - a ^ 2) ≤ (1 - a ^ 2) * (1 - b ^ 2) := by
      have h := mul_le_mul_of_nonneg_left hright hrad_a
      nlinarith
    linarith

/--
Same-horizontal-side scalar branch of Lemma `lem:wide-strip-obtuse-triple` in
the subcase `a ^ 2 + b ^ 2 <= 1`.
-/
lemma wideStrip_sameHorizontalSide_small_sq_scalar
    {a b P Q w : ℝ}
    (hw : 1 / Real.sqrt 2 ≤ w) (hw1 : w < 1)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hP0 : 0 ≤ P) (hQ0 : 0 ≤ Q)
    (haw : a ≤ w) (hbw : b ≤ w)
    (hsum : a ^ 2 + b ^ 2 ≤ 1)
    (hPdist : 1 ≤ a ^ 2 + P ^ 2)
    (hQdist : 1 ≤ b ^ 2 + Q ^ 2) :
    1 / w ≤ P + Q := by
  set d : ℝ := Real.sqrt (1 - w ^ 2) with hd_def
  set A : ℝ := Real.sqrt (1 - a ^ 2) with hA_def
  set B : ℝ := Real.sqrt (1 - b ^ 2) with hB_def
  have hw0 : 0 ≤ w := le_of_lt (wideStrip_width_pos hw)
  have hd0 : 0 ≤ d := by positivity
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hz : 0 ≤ 1 - w ^ 2 := one_sub_sq_nonneg_of_width_lt_one hw0 hw1
  have ha_le_w_sq : a ^ 2 ≤ w ^ 2 := (sq_le_sq₀ ha0 hw0).2 haw
  have hb_le_w_sq : b ^ 2 ≤ w ^ 2 := (sq_le_sq₀ hb0 hw0).2 hbw
  have ha_rad : 0 ≤ 1 - a ^ 2 := by nlinarith
  have hb_rad : 0 ≤ 1 - b ^ 2 := by nlinarith
  have hd_sq : d ^ 2 = 1 - w ^ 2 := by
    rw [hd_def, Real.sq_sqrt hz]
  have hA_sq : A ^ 2 = 1 - a ^ 2 := by
    rw [hA_def, Real.sq_sqrt ha_rad]
  have hB_sq : B ^ 2 = 1 - b ^ 2 := by
    rw [hB_def, Real.sq_sqrt hb_rad]
  have hprod :
      w ^ 2 * (1 - w ^ 2) ≤ (1 - a ^ 2) * (1 - b ^ 2) :=
    wideStrip_radical_product_ge_endpoint hw hw1 ha0 hb0 haw hbw hsum
  have hAB : w * d ≤ A * B := by
    have hleft_nonneg : 0 ≤ w * d := mul_nonneg hw0 hd0
    have hright_nonneg : 0 ≤ A * B := mul_nonneg hA0 hB0
    have hsq : (w * d) ^ 2 ≤ (A * B) ^ 2 := by
      nlinarith
    exact (sq_le_sq₀ hleft_nonneg hright_nonneg).1 hsq
  have hsqrt_sum : w + d ≤ A + B := by
    have hleft_nonneg : 0 ≤ w + d := add_nonneg hw0 hd0
    have hright_nonneg : 0 ≤ A + B := add_nonneg hA0 hB0
    have hsq : (w + d) ^ 2 ≤ (A + B) ^ 2 := by
      nlinarith
    exact (sq_le_sq₀ hleft_nonneg hright_nonneg).1 hsq
  have hP_lower : A ≤ P := by
    rw [hA_def]
    exact sqrt_one_sub_sq_le_of_sq_add_ge_one hP0 hPdist
  have hQ_lower : B ≤ Q := by
    rw [hB_def]
    exact sqrt_one_sub_sq_le_of_sq_add_ge_one hQ0 hQdist
  have hinv : 1 / w ≤ w + d := by
    simpa [hd_def] using wideStrip_inv_le_width_add_sqrt hw hw1
  linarith

/--
Combined same-horizontal-side scalar branch of Lemma
`lem:wide-strip-obtuse-triple`.
-/
lemma wideStrip_sameHorizontalSide_scalar
    {a b P Q w : ℝ}
    (hw : 1 / Real.sqrt 2 ≤ w) (hw1 : w < 1)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hP0 : 0 ≤ P) (hQ0 : 0 ≤ Q)
    (haw : a ≤ w) (hbw : b ≤ w)
    (hPdist : 1 ≤ a ^ 2 + P ^ 2)
    (hQdist : 1 ≤ b ^ 2 + Q ^ 2)
    (hPQ : a * b ≤ P * Q) :
    1 / w ≤ P + Q := by
  by_cases hsum : a ^ 2 + b ^ 2 ≤ 1
  · exact wideStrip_sameHorizontalSide_small_sq_scalar
      hw hw1 ha0 hb0 hP0 hQ0 haw hbw hsum hPdist hQdist
  · have hsum_ge : 1 ≤ a ^ 2 + b ^ 2 := by linarith
    exact wideStrip_sameHorizontalSide_large_sq_scalar
      hw hw1 ha0 hb0 hP0 hQ0 haw hbw hsum_ge hPdist hQdist hPQ

/--
Relative-coordinate form of Lemma `lem:wide-strip-obtuse-triple` at a chosen
right or obtuse vertex.  The obtuse vertex is translated to `(0, 0)`, and the
other two points are `(alpha, p)` and `(beta, q)`.
-/
theorem wideStrip_relative_obtuse_verticalSpan
    {alpha beta p q w : ℝ}
    (hw : 1 / Real.sqrt 2 ≤ w) (hw1 : w < 1)
    (hspan : span3 0 alpha beta ≤ w)
    (hfirst : 1 ≤ alpha ^ 2 + p ^ 2)
    (hsecond : 1 ≤ beta ^ 2 + q ^ 2)
    (hdot : alpha * beta + p * q ≤ 0) :
    1 / w ≤ span3 0 p q := by
  set a : ℝ := |alpha| with ha_def
  set b : ℝ := |beta| with hb_def
  set P : ℝ := |p| with hP_def
  set Q : ℝ := |q| with hQ_def
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hP0 : 0 ≤ P := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  have ha_sq : a ^ 2 = alpha ^ 2 := by simp [ha_def, sq_abs]
  have hb_sq : b ^ 2 = beta ^ 2 := by simp [hb_def, sq_abs]
  have hP_sq : P ^ 2 = p ^ 2 := by simp [hP_def, sq_abs]
  have hQ_sq : Q ^ 2 = q ^ 2 := by simp [hQ_def, sq_abs]
  have hPdist : 1 ≤ a ^ 2 + P ^ 2 := by nlinarith
  have hQdist : 1 ≤ b ^ 2 + Q ^ 2 := by nlinarith
  have ha_span : a ≤ span3 0 alpha beta := by
    simpa [ha_def, abs_neg] using abs_sub_left_mid_le_span3 0 alpha beta
  have hb_span : b ≤ span3 0 alpha beta := by
    simpa [hb_def, abs_neg] using abs_sub_left_right_le_span3 0 alpha beta
  have haw : a ≤ w := by linarith
  have hbw : b ≤ w := by linarith
  by_cases hpq_nonneg : 0 ≤ p * q
  · have hab_nonpos : alpha * beta ≤ 0 := by nlinarith
    have habw : a + b ≤ w := by
      have hsum := abs_add_le_span3_zero_of_mul_nonpos hab_nonpos
      simpa [ha_def, hb_def] using le_trans hsum hspan
    have hPQ : P * Q ≤ a * b := by
      have hPQ_eq : P * Q = p * q := by
        rw [hP_def, hQ_def, ← abs_mul, abs_of_nonneg hpq_nonneg]
      have hab_eq : a * b = -(alpha * beta) := by
        rw [ha_def, hb_def, ← abs_mul, abs_of_nonpos hab_nonpos]
      nlinarith
    exact False.elim
      (wideStrip_sameVerticalSide_scalar_contradiction
        ha0 hb0 hP0 hQ0 habw hw1 hPdist hQdist hPQ)
  · have hpq_neg : p * q < 0 := lt_of_not_ge hpq_nonneg
    have hPQ_span : P + Q ≤ span3 0 p q := by
      have hsum := abs_add_le_span3_zero_of_mul_nonpos (le_of_lt hpq_neg)
      simpa [hP_def, hQ_def] using hsum
    by_cases hab_nonpos : alpha * beta ≤ 0
    · have habw : a + b ≤ w := by
        have hsum := abs_add_le_span3_zero_of_mul_nonpos hab_nonpos
        simpa [ha_def, hb_def] using le_trans hsum hspan
      have hscalar : 1 / w ≤ P + Q :=
        wideStrip_oppositeHorizontalSide_scalar
          hw hw1 ha0 hb0 hP0 hQ0 habw hPdist hQdist
      linarith
    · have hab_nonneg : 0 ≤ alpha * beta := by linarith
      have hPQ : a * b ≤ P * Q := by
        have hab_eq : a * b = alpha * beta := by
          rw [ha_def, hb_def, ← abs_mul, abs_of_nonneg hab_nonneg]
        have hPQ_eq : P * Q = -(p * q) := by
          rw [hP_def, hQ_def, ← abs_mul, abs_of_nonpos (le_of_lt hpq_neg)]
        nlinarith
      have hscalar : 1 / w ≤ P + Q :=
        wideStrip_sameHorizontalSide_scalar
          hw hw1 ha0 hb0 hP0 hQ0 haw hbw hPdist hQdist hPQ
      linarith

/--
Point-coordinate version of Lemma `lem:wide-strip-obtuse-triple` for a chosen
right or obtuse angle at `B`.
-/
theorem wideStrip_obtuse_at_verticalSpan
    {A B C : Point} {w : ℝ}
    (hw : 1 / Real.sqrt 2 ≤ w) (hw1 : w < 1)
    (hspan : horizontalSpan3 A B C ≤ w)
    (hBA : 1 ≤ sqDistance B A)
    (hBC : 1 ≤ sqDistance B C)
    (hdot : dotAt B A C ≤ 0) :
    1 / w ≤ verticalSpan3 A B C := by
  have hspan_rel :
      span3 0 (A.1 - B.1) (C.1 - B.1) ≤ w := by
    have htranslate :
        span3 0 (A.1 - B.1) (C.1 - B.1) = horizontalSpan3 A B C := by
      calc
        span3 0 (A.1 - B.1) (C.1 - B.1)
            = span3 (B.1 - B.1) (A.1 - B.1) (C.1 - B.1) := by
                rw [show B.1 - B.1 = (0 : ℝ) by ring]
        _ = span3 B.1 A.1 C.1 := span3_sub_right B.1 A.1 C.1 B.1
        _ = horizontalSpan3 A B C := by
              rw [span3_swap_left]
              rfl
    linarith
  have hfirst : 1 ≤ (A.1 - B.1) ^ 2 + (A.2 - B.2) ^ 2 := by
    simpa [sqDistance] using hBA
  have hsecond : 1 ≤ (C.1 - B.1) ^ 2 + (C.2 - B.2) ^ 2 := by
    simpa [sqDistance] using hBC
  have hdot_rel :
      (A.1 - B.1) * (C.1 - B.1) + (A.2 - B.2) * (C.2 - B.2) ≤ 0 := by
    simpa [dotAt] using hdot
  have hrel :
      1 / w ≤ span3 0 (A.2 - B.2) (C.2 - B.2) :=
    wideStrip_relative_obtuse_verticalSpan
      hw hw1 hspan_rel hfirst hsecond hdot_rel
  have hvertical :
      span3 0 (A.2 - B.2) (C.2 - B.2) = verticalSpan3 A B C := by
    calc
      span3 0 (A.2 - B.2) (C.2 - B.2)
          = span3 (B.2 - B.2) (A.2 - B.2) (C.2 - B.2) := by
              rw [show B.2 - B.2 = (0 : ℝ) by ring]
      _ = span3 B.2 A.2 C.2 := span3_sub_right B.2 A.2 C.2 B.2
      _ = verticalSpan3 A B C := by
            rw [span3_swap_left]
            rfl
  simpa [hvertical] using hrel

/--
Point-coordinate form of Lemma `lem:wide-strip-obtuse-triple`: if a triangle
with pairwise squared distances at least `1` has a right or obtuse angle and
horizontal span at most `w`, its vertical span is at least `1 / w`.
-/
theorem wideStrip_obtuse_triangle_verticalSpan
    {A B C : Point} {w : ℝ}
    (hw : 1 / Real.sqrt 2 ≤ w) (hw1 : w < 1)
    (hspan : horizontalSpan3 A B C ≤ w)
    (hAB : 1 ≤ sqDistance A B)
    (hAC : 1 ≤ sqDistance A C)
    (hBC : 1 ≤ sqDistance B C)
    (hnot : ¬ NonobtuseTriangle A B C) :
    1 / w ≤ verticalSpan3 A B C := by
  by_cases hAdot : 0 ≤ dotAt A B C
  · by_cases hBdot : 0 ≤ dotAt B A C
    · by_cases hCdot : 0 ≤ dotAt C A B
      · exact False.elim (hnot ⟨hAdot, hBdot, hCdot⟩)
      · have hCdot_le : dotAt C A B ≤ 0 := by
          have hlt : dotAt C A B < 0 := lt_of_not_ge hCdot
          linarith
        have hCA : 1 ≤ sqDistance C A := by simpa [sqDistance_comm] using hAC
        have hCB : 1 ≤ sqDistance C B := by simpa [sqDistance_comm] using hBC
        have hspan' : horizontalSpan3 A C B ≤ w := by
          simpa [horizontalSpan3, span3_swap_right] using hspan
        have h := wideStrip_obtuse_at_verticalSpan
          (A := A) (B := C) (C := B) hw hw1 hspan' hCA hCB hCdot_le
        simpa [verticalSpan3, span3_swap_right] using h
    · have hBdot_le : dotAt B A C ≤ 0 := by
        have hlt : dotAt B A C < 0 := lt_of_not_ge hBdot
        linarith
      have hBA : 1 ≤ sqDistance B A := by simpa [sqDistance_comm] using hAB
      exact wideStrip_obtuse_at_verticalSpan
        (A := A) (B := B) (C := C) hw hw1 hspan hBA hBC hBdot_le
  · have hAdot_le : dotAt A B C ≤ 0 := by
      have hlt : dotAt A B C < 0 := lt_of_not_ge hAdot
      linarith
    have hspan' : horizontalSpan3 B A C ≤ w := by
      simpa [horizontalSpan3, span3_swap_left] using hspan
    have h := wideStrip_obtuse_at_verticalSpan
      (A := B) (B := A) (C := C) hw hw1 hspan' hAB hAC hAdot_le
    simpa [verticalSpan3, span3_swap_left] using h

private lemma dotAt_nonneg_of_sqDistance_bounds
    {p q r : Point}
    (hpq : 1 ≤ sqDistance p q)
    (hpr : 1 ≤ sqDistance p r)
    (hqr : sqDistance q r < 2) :
    0 ≤ dotAt p q r := by
  have hdot := two_mul_dotAt_eq_sqDistances p q r
  nlinarith

/--
If all three side lengths are at least `1` and all three squared side lengths
are less than `2`, then the coordinate triangle is non-obtuse.
-/
theorem nonobtuse_of_sqDistance_ge_one_lt_two
    {p q r : Point}
    (hpq_ge : 1 ≤ sqDistance p q)
    (hpr_ge : 1 ≤ sqDistance p r)
    (hqr_ge : 1 ≤ sqDistance q r)
    (hpq_lt : sqDistance p q < 2)
    (hpr_lt : sqDistance p r < 2)
    (hqr_lt : sqDistance q r < 2) :
    NonobtuseTriangle p q r := by
  constructor
  · exact dotAt_nonneg_of_sqDistance_bounds hpq_ge hpr_ge hqr_lt
  constructor
  · have hqp_ge : 1 ≤ sqDistance q p := by simpa [sqDistance_comm] using hpq_ge
    exact dotAt_nonneg_of_sqDistance_bounds hqp_ge hqr_ge hpr_lt
  · have hrp_ge : 1 ≤ sqDistance r p := by simpa [sqDistance_comm] using hpr_ge
    have hrq_ge : 1 ≤ sqDistance r q := by simpa [sqDistance_comm] using hqr_ge
    exact dotAt_nonneg_of_sqDistance_bounds hrp_ge hrq_ge hpq_lt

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

/--
Endpoint-distance form of `sqDistance_le_rectangle_diagonal`.

If `ell` is the distance between two points in an `a × b` rectangle, then it is
at most the rectangle diagonal.
-/
theorem endpointDistance_le_rectangle_diagonal
    {a b : ℝ} {p q : Point} {ell : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : p ∈ RectangleScore.rectangle a b)
    (hq : q ∈ RectangleScore.rectangle a b)
    (hell : 0 ≤ ell)
    (hdist : sqDistance p q = ell ^ 2) :
    ell ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
  have hsqdist := sqDistance_le_rectangle_diagonal ha hb hp hq
  have hdiag_nonneg : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  have hell_sq :
      ell ^ 2 ≤ (Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 := by
    rw [Real.sq_sqrt hdiag_nonneg]
    simpa [hdist] using hsqdist
  exact (sq_le_sq₀ hell (Real.sqrt_nonneg _)).1 hell_sq

theorem sqDistance_lt_two_of_mem_one_by_s
    {s : ℝ} {p q : Point}
    (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hp : p ∈ RectangleScore.rectangle 1 s)
    (hq : q ∈ RectangleScore.rectangle 1 s) :
    sqDistance p q < 2 := by
  have hdiag := sqDistance_le_rectangle_diagonal
    (a := 1) (b := s) (p := p) (q := q) (by norm_num) hs0 hp hq
  nlinarith

private lemma twiceTriangleArea_swap_left (p q r : Point) :
    twiceTriangleArea q p r = twiceTriangleArea p q r := by
  unfold twiceTriangleArea signedTwiceTriangleArea
  have h :
      (p.1 - q.1) * (r.2 - q.2) - (p.2 - q.2) * (r.1 - q.1)
        = -((q.1 - p.1) * (r.2 - p.2)
            - (q.2 - p.2) * (r.1 - p.1)) := by
    ring
  rw [h, abs_neg]

private lemma twiceTriangleArea_swap_right (p q r : Point) :
    twiceTriangleArea p r q = twiceTriangleArea p q r := by
  unfold twiceTriangleArea signedTwiceTriangleArea
  have h :
      (r.1 - p.1) * (q.2 - p.2) - (r.2 - p.2) * (q.1 - p.1)
        = -((q.1 - p.1) * (r.2 - p.2)
            - (q.2 - p.2) * (r.1 - p.1)) := by
    ring
  rw [h, abs_neg]

private lemma twiceTriangleArea_cycle (p q r : Point) :
    twiceTriangleArea q r p = twiceTriangleArea p q r := by
  unfold twiceTriangleArea signedTwiceTriangleArea
  congr 1
  ring

lemma triangleArea_swap_left (p q r : Point) :
    triangleArea q p r = triangleArea p q r := by
  unfold triangleArea
  rw [twiceTriangleArea_swap_left]

lemma triangleArea_swap_right (p q r : Point) :
    triangleArea p r q = triangleArea p q r := by
  unfold triangleArea
  rw [twiceTriangleArea_swap_right]

lemma triangleArea_cycle (p q r : Point) :
    triangleArea q r p = triangleArea p q r := by
  unfold triangleArea
  rw [twiceTriangleArea_cycle]

lemma triangleArea_rotate_two (p q r : Point) :
    triangleArea r p q = triangleArea p q r := by
  calc
    triangleArea r p q = triangleArea q r p := triangleArea_cycle q r p
    _ = triangleArea p q r := triangleArea_cycle p q r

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
          rw [twiceTriangleArea, signedTwiceTriangleArea, hdet]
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

/--
If two centers are horizontally within a strip of width `w ≤ 1`, then squared
distance at least `1` forces their ordered vertical gap to be at least
`sqrt (1 - w ^ 2)`.
-/
theorem vertical_gap_ge_sqrt_one_sub_sq_of_sqDistance_ge_one
    {p q : Point} {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hhorizontal : |q.1 - p.1| ≤ w) (hvertical : p.2 ≤ q.2)
    (hdist : 1 ≤ sqDistance p q) :
    Real.sqrt (1 - w ^ 2) ≤ q.2 - p.2 := by
  have hrad : 0 ≤ 1 - w ^ 2 :=
    one_sub_sq_nonneg_of_width_le_one hw0 hw1
  have hdy0 : 0 ≤ q.2 - p.2 := by linarith
  have hx_sq : (q.1 - p.1) ^ 2 ≤ w ^ 2 := by
    simpa [sq_abs] using
      (sq_le_sq₀ (abs_nonneg (q.1 - p.1)) hw0).2 hhorizontal
  have hdy_sq : 1 - w ^ 2 ≤ (q.2 - p.2) ^ 2 := by
    unfold sqDistance at hdist
    nlinarith
  have hsqrt_sq :
      (Real.sqrt (1 - w ^ 2)) ^ 2 ≤ (q.2 - p.2) ^ 2 := by
    rwa [Real.sq_sqrt hrad]
  exact (sq_le_sq₀ (Real.sqrt_nonneg _) hdy0).1 hsqrt_sq

private lemma mul_ge_neg_sq_of_abs_le
    {x y w : ℝ} (hw0 : 0 ≤ w) (hx : |x| ≤ w) (hy : |y| ≤ w) :
    -w ^ 2 ≤ x * y := by
  have hprod_abs : |x * y| ≤ w ^ 2 := by
    calc
      |x * y| = |x| * |y| := abs_mul x y
      _ ≤ w * w := mul_le_mul hx hy (abs_nonneg y) hw0
      _ = w ^ 2 := by ring
  have hneg : -|x * y| ≤ x * y := neg_abs_le (x * y)
  nlinarith

lemma width_le_half_of_area_le_gap
    {w h d : ℝ}
    (hw0 : 0 ≤ w) (hd : 0 < d)
    (hheight : 2 * d ≤ h)
    (harea : w * h ≤ d) :
    w ≤ (1 : ℝ) / 2 := by
  have hmul : 2 * w * d ≤ w * h := by
    have h := mul_le_mul_of_nonneg_left hheight hw0
    nlinarith
  have hbound : 2 * w * d ≤ d := le_trans hmul harea
  nlinarith

/--
Endpoint dot products from the ordered-rectangle estimate used in
Theorem `thm:offset-chord-three`.

If the horizontal spread is at most `w <= 1/2` and both adjacent vertical gaps
are at least `d = sqrt (1 - w^2)`, then the perpendicular foot from the middle
point to the endpoint line lies between the endpoints.
-/
lemma endpoint_dots_nonneg_of_width_half_and_vertical_gaps
    {p m q : Point} {w d : ℝ}
    (hw0 : 0 ≤ w) (hd0 : 0 ≤ d)
    (hd_sq : d ^ 2 = 1 - w ^ 2)
    (hw_half : w ≤ (1 : ℝ) / 2)
    (hpm_x : |m.1 - p.1| ≤ w)
    (hpq_x : |q.1 - p.1| ≤ w)
    (hmq_x : |m.1 - q.1| ≤ w)
    (hqp_x : |p.1 - q.1| ≤ w)
    (hpm_y : d ≤ m.2 - p.2)
    (hmq_y : d ≤ q.2 - m.2) :
    0 ≤ dotAt p m q ∧ 0 ≤ dotAt q m p := by
  have hpq_y : 2 * d ≤ q.2 - p.2 := by linarith
  have hw_sq_le : w ^ 2 ≤ ((1 : ℝ) / 2) ^ 2 :=
    (sq_le_sq₀ hw0 (by norm_num)).2 hw_half
  have hmargin : 0 ≤ 2 * d ^ 2 - w ^ 2 := by
    nlinarith
  constructor
  · have hx :
        -w ^ 2 ≤ (m.1 - p.1) * (q.1 - p.1) :=
      mul_ge_neg_sq_of_abs_le hw0 hpm_x hpq_x
    have hy :
        2 * d ^ 2 ≤ (m.2 - p.2) * (q.2 - p.2) := by
      have hmul :
          d * (2 * d) ≤ (m.2 - p.2) * (q.2 - p.2) :=
        mul_le_mul hpm_y hpq_y (by nlinarith) (by nlinarith)
      nlinarith
    unfold dotAt
    nlinarith
  · have hx :
        -w ^ 2 ≤ (m.1 - q.1) * (p.1 - q.1) :=
      mul_ge_neg_sq_of_abs_le hw0 hmq_x hqp_x
    have hy :
        2 * d ^ 2 ≤ (m.2 - q.2) * (p.2 - q.2) := by
      have hmul :
          d * (2 * d) ≤ (q.2 - m.2) * (q.2 - p.2) :=
        mul_le_mul hmq_y hpq_y (by nlinarith) (by nlinarith)
      have hrewrite :
          (m.2 - q.2) * (p.2 - q.2) =
            (q.2 - m.2) * (q.2 - p.2) := by ring
      nlinarith
    unfold dotAt
    nlinarith

/--
Rectangle/disjointness form of the endpoint-dot estimate for the ordered setup
in Theorem `thm:offset-chord-three`.

The two adjacent disjointness hypotheses give the two vertical gaps; the
rectangle width gives the horizontal estimates.
-/
lemma endpoint_dots_nonneg_of_ordered_rectangle_disjoint
    {w h : ℝ} (hw0 : 0 ≤ w) (hw_half : w ≤ (1 : ℝ) / 2)
    {p m q : Point} {cP sP cM sM cQ sQ : ℝ}
    (hp : p ∈ RectangleScore.rectangle w h)
    (hm : m ∈ RectangleScore.rectangle w h)
    (hq : q ∈ RectangleScore.rectangle w h)
    (hpm_order : p.2 ≤ m.2)
    (hmq_order : m.2 ≤ q.2)
    (hcircleP : cP ^ 2 + sP ^ 2 = 1)
    (hcircleM : cM ^ 2 + sM ^ 2 = 1)
    (hcircleQ : cQ ^ 2 + sQ ^ 2 = 1)
    (hPM : Disjoint (openUnitSquare p cP sP) (openUnitSquare m cM sM))
    (hMQ : Disjoint (openUnitSquare m cM sM) (openUnitSquare q cQ sQ)) :
    0 ≤ dotAt p m q ∧ 0 ≤ dotAt q m p := by
  have hw1 : w ≤ 1 := by nlinarith
  let d : ℝ := Real.sqrt (1 - w ^ 2)
  have hd0 : 0 ≤ d := by positivity
  have hrad : 0 ≤ 1 - w ^ 2 :=
    one_sub_sq_nonneg_of_width_le_one hw0 hw1
  have hd_sq : d ^ 2 = 1 - w ^ 2 := by
    simpa [d] using Real.sq_sqrt hrad
  have hpm_x : |m.1 - p.1| ≤ w :=
    horizontal_gap_le_rectangle_width hp hm
  have hpq_x : |q.1 - p.1| ≤ w :=
    horizontal_gap_le_rectangle_width hp hq
  have hmq_x : |m.1 - q.1| ≤ w := by
    simpa [abs_sub_comm] using horizontal_gap_le_rectangle_width hq hm
  have hqp_x : |p.1 - q.1| ≤ w :=
    horizontal_gap_le_rectangle_width hq hp
  have hPMdist : 1 ≤ sqDistance p m := by
    simpa [sqDistance] using
      center_sq_distance_ge_one_of_disjoint_openUnitSquare hcircleP hcircleM hPM
  have hMQdist : 1 ≤ sqDistance m q := by
    simpa [sqDistance] using
      center_sq_distance_ge_one_of_disjoint_openUnitSquare hcircleM hcircleQ hMQ
  have hpm_y : d ≤ m.2 - p.2 :=
    vertical_gap_ge_sqrt_one_sub_sq_of_sqDistance_ge_one
      hw0 hw1 hpm_x hpm_order hPMdist
  have hmq_y : d ≤ q.2 - m.2 :=
    vertical_gap_ge_sqrt_one_sub_sq_of_sqDistance_ge_one
      hw0 hw1 (horizontal_gap_le_rectangle_width hm hq) hmq_order hMQdist
  exact endpoint_dots_nonneg_of_width_half_and_vertical_gaps
    (p := p) (m := m) (q := q) (w := w) (d := d)
    hw0 hd0 hd_sq hw_half hpm_x hpq_x hmq_x hqp_x hpm_y hmq_y

/--
In the ordered three-center rectangle setup, adjacent disjoint unit squares force
the full rectangle height to contain two gaps of size `sqrt (1 - w ^ 2)`.
-/
lemma offsetChord_height_span_of_ordered_rectangle_disjoint
    {w h : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1)
    {p m q : Point} {cP sP cM sM cQ sQ : ℝ}
    (hp : p ∈ RectangleScore.rectangle w h)
    (hm : m ∈ RectangleScore.rectangle w h)
    (hq : q ∈ RectangleScore.rectangle w h)
    (hpm_order : p.2 ≤ m.2)
    (hmq_order : m.2 ≤ q.2)
    (hcircleP : cP ^ 2 + sP ^ 2 = 1)
    (hcircleM : cM ^ 2 + sM ^ 2 = 1)
    (hcircleQ : cQ ^ 2 + sQ ^ 2 = 1)
    (hPM : Disjoint (openUnitSquare p cP sP) (openUnitSquare m cM sM))
    (hMQ : Disjoint (openUnitSquare m cM sM) (openUnitSquare q cQ sQ)) :
    2 * Real.sqrt (1 - w ^ 2) ≤ h := by
  have hwle : w ≤ 1 := le_of_lt hw1
  have hpm_x : |m.1 - p.1| ≤ w :=
    horizontal_gap_le_rectangle_width hp hm
  have hmq_x : |q.1 - m.1| ≤ w :=
    horizontal_gap_le_rectangle_width hm hq
  have hPMdist : 1 ≤ sqDistance p m := by
    simpa [sqDistance] using
      center_sq_distance_ge_one_of_disjoint_openUnitSquare hcircleP hcircleM hPM
  have hMQdist : 1 ≤ sqDistance m q := by
    simpa [sqDistance] using
      center_sq_distance_ge_one_of_disjoint_openUnitSquare hcircleM hcircleQ hMQ
  have hpm_y : Real.sqrt (1 - w ^ 2) ≤ m.2 - p.2 :=
    vertical_gap_ge_sqrt_one_sub_sq_of_sqDistance_ge_one
      hw0 hwle hpm_x hpm_order hPMdist
  have hmq_y : Real.sqrt (1 - w ^ 2) ≤ q.2 - m.2 :=
    vertical_gap_ge_sqrt_one_sub_sq_of_sqDistance_ge_one
      hw0 hwle hmq_x hmq_order hMQdist
  have hpq_height : q.2 - p.2 ≤ h := vertical_gap_le_rectangle_height hp hq
  linarith

/--
Ordered-rectangle endpoint-dot estimate with the `w <= 1/2` fact derived from
the TeX hypotheses `P = w*h <= d` and the two adjacent vertical gaps.
-/
lemma endpoint_dots_nonneg_of_ordered_rectangle_disjoint_of_area_le_gap
    {w h : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1)
    {p m q : Point} {cP sP cM sM cQ sQ : ℝ}
    (hp : p ∈ RectangleScore.rectangle w h)
    (hm : m ∈ RectangleScore.rectangle w h)
    (hq : q ∈ RectangleScore.rectangle w h)
    (hpm_order : p.2 ≤ m.2)
    (hmq_order : m.2 ≤ q.2)
    (hcircleP : cP ^ 2 + sP ^ 2 = 1)
    (hcircleM : cM ^ 2 + sM ^ 2 = 1)
    (hcircleQ : cQ ^ 2 + sQ ^ 2 = 1)
    (hPM : Disjoint (openUnitSquare p cP sP) (openUnitSquare m cM sM))
    (hMQ : Disjoint (openUnitSquare m cM sM) (openUnitSquare q cQ sQ))
    (harea_le_gap : w * h ≤ Real.sqrt (1 - w ^ 2)) :
    0 ≤ dotAt p m q ∧ 0 ≤ dotAt q m p := by
  let d : ℝ := Real.sqrt (1 - w ^ 2)
  have hwle : w ≤ 1 := le_of_lt hw1
  have hrad_nonneg : 0 ≤ 1 - w ^ 2 :=
    one_sub_sq_nonneg_of_width_le_one hw0 hwle
  have hrad_pos : 0 < 1 - w ^ 2 := by
    have hsq : w ^ 2 < (1 : ℝ) ^ 2 :=
      (sq_lt_sq₀ hw0 (by norm_num)).2 hw1
    nlinarith
  have hd_pos : 0 < d := by
    simpa [d] using Real.sqrt_pos.2 hrad_pos
  have hpm_x : |m.1 - p.1| ≤ w :=
    horizontal_gap_le_rectangle_width hp hm
  have hmq_x : |q.1 - m.1| ≤ w :=
    horizontal_gap_le_rectangle_width hm hq
  have hPMdist : 1 ≤ sqDistance p m := by
    simpa [sqDistance] using
      center_sq_distance_ge_one_of_disjoint_openUnitSquare hcircleP hcircleM hPM
  have hMQdist : 1 ≤ sqDistance m q := by
    simpa [sqDistance] using
      center_sq_distance_ge_one_of_disjoint_openUnitSquare hcircleM hcircleQ hMQ
  have hpm_y : d ≤ m.2 - p.2 :=
    vertical_gap_ge_sqrt_one_sub_sq_of_sqDistance_ge_one
      hw0 hwle hpm_x hpm_order hPMdist
  have hmq_y : d ≤ q.2 - m.2 :=
    vertical_gap_ge_sqrt_one_sub_sq_of_sqDistance_ge_one
      hw0 hwle hmq_x hmq_order hMQdist
  have hheight : 2 * d ≤ h := by
    have hpq_height : q.2 - p.2 ≤ h := vertical_gap_le_rectangle_height hp hq
    linarith
  have hw_half : w ≤ (1 : ℝ) / 2 :=
    width_le_half_of_area_le_gap
      (w := w) (h := h) (d := d) hw0 hd_pos hheight (by simpa [d] using harea_le_gap)
  exact endpoint_dots_nonneg_of_ordered_rectangle_disjoint
    (w := w) (h := h) (p := p) (m := m) (q := q)
    (cP := cP) (sP := sP) (cM := cM) (sM := sM)
    (cQ := cQ) (sQ := sQ)
    hw0 hw_half hp hm hq hpm_order hmq_order
    hcircleP hcircleM hcircleQ hPM hMQ

/--
Area bound for a height-ordered triple in a width-`w` rectangle, using the
endpoint vertical gap rather than the full rectangle height.
-/
lemma triangleArea_le_width_mul_endpoint_vertical_gap_of_ordered_rectangle
    {w h : ℝ}
    {p m q : Point}
    (hp : p ∈ RectangleScore.rectangle w h)
    (hm : m ∈ RectangleScore.rectangle w h)
    (hq : q ∈ RectangleScore.rectangle w h)
    (hpm_order : p.2 ≤ m.2)
    (hmq_order : m.2 ≤ q.2) :
    triangleArea p q m ≤ w * (q.2 - p.2) / 2 := by
  have hpm_x : |m.1 - p.1| ≤ w :=
    horizontal_gap_le_rectangle_width hp hm
  have hmq_x : |q.1 - m.1| ≤ w :=
    horizontal_gap_le_rectangle_width hm hq
  have hA : 0 ≤ m.2 - p.2 := by linarith
  have hB : 0 ≤ q.2 - m.2 := by linarith
  have hdet :
      signedTwiceTriangleArea p q m =
        (m.2 - p.2) * (q.1 - m.1) -
          (q.2 - m.2) * (m.1 - p.1) := by
    unfold signedTwiceTriangleArea
    ring
  have htwice : twiceTriangleArea p q m ≤ w * (q.2 - p.2) := by
    calc
      twiceTriangleArea p q m =
          |(m.2 - p.2) * (q.1 - m.1) -
            (q.2 - m.2) * (m.1 - p.1)| := by
            rw [twiceTriangleArea, hdet]
      _ ≤ |(m.2 - p.2) * (q.1 - m.1)| +
          |(q.2 - m.2) * (m.1 - p.1)| := by
            simpa [sub_eq_add_neg, abs_neg] using
              abs_add_le ((m.2 - p.2) * (q.1 - m.1))
                (-((q.2 - m.2) * (m.1 - p.1)))
      _ = (m.2 - p.2) * |q.1 - m.1| +
          (q.2 - m.2) * |m.1 - p.1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hA, abs_of_nonneg hB]
      _ ≤ (m.2 - p.2) * w + (q.2 - m.2) * w := by
            exact add_le_add
              (mul_le_mul_of_nonneg_left hmq_x hA)
              (mul_le_mul_of_nonneg_left hpm_x hB)
      _ = w * (q.2 - p.2) := by ring
  unfold triangleArea
  nlinarith

lemma endpoint_vertical_gap_le_endpointDistance
    {p q : Point} {ell : ℝ}
    (hell : 0 < ell)
    (hdist : sqDistance p q = ell ^ 2)
    (hpq_order : p.2 ≤ q.2) :
    q.2 - p.2 ≤ ell := by
  have hdy_nonneg : 0 ≤ q.2 - p.2 := by linarith
  have hdy_sq : (q.2 - p.2) ^ 2 ≤ ell ^ 2 := by
    unfold sqDistance at hdist
    nlinarith [sq_nonneg (q.1 - p.1)]
  exact (sq_le_sq₀ hdy_nonneg (le_of_lt hell)).1 hdy_sq

/--
Closed short-offset endpoint obstruction with endpoint dot products supplied by
an ordered rectangle.
-/
lemma endpointDistance_lower_of_shortOffsetLineChord_fromOrderedRectangleAndTriangleArea_le
    {w h : ℝ} {p q m : Point} {ell cP sP cQ sQ cM sM : ℝ}
    (hw0 : 0 ≤ w) (hw_half : w ≤ (1 : ℝ) / 2)
    (hp : p ∈ RectangleScore.rectangle w h)
    (hm : m ∈ RectangleScore.rectangle w h)
    (hq : q ∈ RectangleScore.rectangle w h)
    (hpm_order : p.2 ≤ m.2)
    (hmq_order : m.2 ≤ q.2)
    (hell : 0 < ell)
    (hdist : sqDistance p q = ell ^ 2)
    (hcircleP : cP ^ 2 + sP ^ 2 = 1)
    (hcircleQ : cQ ^ 2 + sQ ^ 2 = 1)
    (hcircleM : cM ^ 2 + sM ^ 2 = 1)
    (hPM : Disjoint (openUnitSquare p cP sP) (openUnitSquare m cM sM))
    (hMQ : Disjoint (openUnitSquare m cM sM) (openUnitSquare q cQ sQ))
    (harea : triangleArea p q m ≤
      ell * ((Real.sqrt 2 - 1) / 4)) :
    2 ≤ ell := by
  have hdots :=
    endpoint_dots_nonneg_of_ordered_rectangle_disjoint
      (w := w) (h := h) (p := p) (m := m) (q := q)
      (cP := cP) (sP := sP) (cM := cM) (sM := sM)
      (cQ := cQ) (sQ := sQ)
      hw0 hw_half hp hm hq hpm_order hmq_order
      hcircleP hcircleM hcircleQ hPM hMQ
  exact endpointDistance_lower_of_shortOffsetLineChord_fromEndpointDistanceAndTriangleArea_le
    (p := p) (q := q) (m := m) (ell := ell)
    hell hdist hcircleP hcircleQ hcircleM hPM hMQ hdots.1 hdots.2 harea

/--
Very-narrow ordered-rectangle endpoint obstruction.

If the rectangle width is at most `(sqrt 2 - 1) / 2`, the height-ordered
triangle area estimate supplies the closed short-offset hypothesis directly.
-/
lemma endpointDistance_lower_of_shortOffsetLineChord_fromOrderedRectangleAndWidth_le_tau
    {w h : ℝ} {p q m : Point} {ell cP sP cQ sQ cM sM : ℝ}
    (hw0 : 0 ≤ w)
    (hwtau : w ≤ (Real.sqrt 2 - 1) / 2)
    (hp : p ∈ RectangleScore.rectangle w h)
    (hm : m ∈ RectangleScore.rectangle w h)
    (hq : q ∈ RectangleScore.rectangle w h)
    (hpm_order : p.2 ≤ m.2)
    (hmq_order : m.2 ≤ q.2)
    (hell : 0 < ell)
    (hdist : sqDistance p q = ell ^ 2)
    (hcircleP : cP ^ 2 + sP ^ 2 = 1)
    (hcircleQ : cQ ^ 2 + sQ ^ 2 = 1)
    (hcircleM : cM ^ 2 + sM ^ 2 = 1)
    (hPM : Disjoint (openUnitSquare p cP sP) (openUnitSquare m cM sM))
    (hMQ : Disjoint (openUnitSquare m cM sM) (openUnitSquare q cQ sQ)) :
    2 ≤ ell := by
  have hw_half : w ≤ (1 : ℝ) / 2 :=
    le_of_lt (lt_of_le_of_lt hwtau shortOffset_tau_lt_half)
  have hY_nonneg : 0 ≤ q.2 - p.2 := by linarith
  have htau_nonneg : 0 ≤ (Real.sqrt 2 - 1) / 2 := le_trans hw0 hwtau
  have hY_le_ell : q.2 - p.2 ≤ ell :=
    endpoint_vertical_gap_le_endpointDistance
      (p := p) (q := q) (ell := ell) hell hdist (le_trans hpm_order hmq_order)
  have harea_width :
      triangleArea p q m ≤ w * (q.2 - p.2) / 2 :=
    triangleArea_le_width_mul_endpoint_vertical_gap_of_ordered_rectangle
      (w := w) (h := h) (p := p) (m := m) (q := q)
      hp hm hq hpm_order hmq_order
  have hmul : w * (q.2 - p.2) ≤ ((Real.sqrt 2 - 1) / 2) * ell :=
    mul_le_mul hwtau hY_le_ell hY_nonneg htau_nonneg
  have harea :
      triangleArea p q m ≤ ell * ((Real.sqrt 2 - 1) / 4) := by
    nlinarith
  exact endpointDistance_lower_of_shortOffsetLineChord_fromOrderedRectangleAndTriangleArea_le
    (w := w) (h := h) (p := p) (q := q) (m := m) (ell := ell)
    (cP := cP) (sP := sP) (cQ := cQ) (sQ := sQ)
    (cM := cM) (sM := sM)
    hw0 hw_half hp hm hq hpm_order hmq_order hell hdist
    hcircleP hcircleQ hcircleM hPM hMQ harea

/--
Very-narrow ordered-rectangle short-offset data.

For a height-ordered middle center in a rectangle of width at most
`(sqrt 2 - 1) / 2`, the endpoint line sees that middle center at signed offset
at most `(sqrt 2 - 1) / 2`, and the perpendicular foot parameter lies between
the two endpoints.
-/
lemma shortOffsetData_of_orderedRectangleAndWidth_le_tau
    {w h : ℝ} {p q m : Point} {ell cP sP cQ sQ cM sM : ℝ}
    (hw0 : 0 ≤ w)
    (hwtau : w ≤ (Real.sqrt 2 - 1) / 2)
    (hp : p ∈ RectangleScore.rectangle w h)
    (hm : m ∈ RectangleScore.rectangle w h)
    (hq : q ∈ RectangleScore.rectangle w h)
    (hpm_order : p.2 ≤ m.2)
    (hmq_order : m.2 ≤ q.2)
    (hell : 0 < ell)
    (hdist : sqDistance p q = ell ^ 2)
    (hcircleP : cP ^ 2 + sP ^ 2 = 1)
    (hcircleQ : cQ ^ 2 + sQ ^ 2 = 1)
    (hcircleM : cM ^ 2 + sM ^ 2 = 1)
    (hPM : Disjoint (openUnitSquare p cP sP) (openUnitSquare m cM sM))
    (hMQ : Disjoint (openUnitSquare m cM sM) (openUnitSquare q cQ sQ)) :
    |signedLineOffset p m (endpointDirection p q ell)| ≤ (Real.sqrt 2 - 1) / 2 ∧
      0 ≤ lineFootParameter p m (endpointDirection p q ell) ∧
        lineFootParameter p m (endpointDirection p q ell) ≤ ell := by
  let u : Point := endpointDirection p q ell
  let τ : ℝ := (Real.sqrt 2 - 1) / 2
  have hell_ne : ell ≠ 0 := ne_of_gt hell
  have hu : u.1 ^ 2 + u.2 ^ 2 = 1 := by
    simpa [u] using endpointDirection_sq (p := p) (q := q) (ell := ell) hdist hell_ne
  have hqparam : q = ((p.1 + ell * u.1, p.2 + ell * u.2) : Point) := by
    simpa [u] using endpointDirection_param (p := p) (q := q) (ell := ell) hell_ne
  have hw_half : w ≤ (1 : ℝ) / 2 :=
    le_of_lt (lt_of_le_of_lt hwtau shortOffset_tau_lt_half)
  have hdots :=
    endpoint_dots_nonneg_of_ordered_rectangle_disjoint
      (w := w) (h := h) (p := p) (m := m) (q := q)
      (cP := cP) (sP := sP) (cM := cM) (sM := sM)
      (cQ := cQ) (sQ := sQ)
      hw0 hw_half hp hm hq hpm_order hmq_order
      hcircleP hcircleM hcircleQ hPM hMQ
  have hfoot :
      0 ≤ lineFootParameter p m u ∧ lineFootParameter p m u ≤ ell :=
    lineFootParameter_between_of_endpoint_dots
      (p := p) (q := q) (m := m) (u := u) (ell := ell)
      hqparam hu hell hdots.1 hdots.2
  have hY_nonneg : 0 ≤ q.2 - p.2 := by
    linarith
  have hτ_nonneg : 0 ≤ τ := by
    exact le_trans hw0 hwtau
  have hY_le_ell : q.2 - p.2 ≤ ell :=
    endpoint_vertical_gap_le_endpointDistance
      (p := p) (q := q) (ell := ell) hell hdist (le_trans hpm_order hmq_order)
  have harea_width :
      triangleArea p q m ≤ w * (q.2 - p.2) / 2 :=
    triangleArea_le_width_mul_endpoint_vertical_gap_of_ordered_rectangle
      (w := w) (h := h) (p := p) (m := m) (q := q)
      hp hm hq hpm_order hmq_order
  have hmul : w * (q.2 - p.2) ≤ τ * ell :=
    mul_le_mul hwtau hY_le_ell hY_nonneg hτ_nonneg
  have harea : triangleArea p q m ≤ (ell * τ) / 2 := by
    nlinarith
  have hoff_raw :
      |signedLineOffset p m (endpointDirection p q ell)| ≤ (ell * τ) / ell :=
    abs_signedLineOffset_endpointDirection_le_of_triangleArea_le
      (p := p) (q := q) (m := m) (ell := ell) (P := ell * τ)
      hell harea
  have hoff : |signedLineOffset p m (endpointDirection p q ell)| ≤ τ := by
    have hdiv : (ell * τ) / ell = τ := by
      field_simp [hell_ne]
    simpa [hdiv] using hoff_raw
  exact ⟨by simpa [τ] using hoff, by simpa [u] using hfoot⟩

/--
Very-narrow ordered-rectangle endpoint bounds.

The local three-center obstruction gives the lower bound `2 <= ell`, while the
ambient rectangle gives the diagonal upper bound.
-/
lemma endpointDistance_bounds_of_shortOffsetLineChord_fromOrderedRectangleAndWidth_le_tau
    {w h : ℝ} {p q m : Point} {ell cP sP cQ sQ cM sM : ℝ}
    (hw0 : 0 ≤ w)
    (hh0 : 0 ≤ h)
    (hwtau : w ≤ (Real.sqrt 2 - 1) / 2)
    (hp : p ∈ RectangleScore.rectangle w h)
    (hm : m ∈ RectangleScore.rectangle w h)
    (hq : q ∈ RectangleScore.rectangle w h)
    (hpm_order : p.2 ≤ m.2)
    (hmq_order : m.2 ≤ q.2)
    (hell : 0 < ell)
    (hdist : sqDistance p q = ell ^ 2)
    (hcircleP : cP ^ 2 + sP ^ 2 = 1)
    (hcircleQ : cQ ^ 2 + sQ ^ 2 = 1)
    (hcircleM : cM ^ 2 + sM ^ 2 = 1)
    (hPM : Disjoint (openUnitSquare p cP sP) (openUnitSquare m cM sM))
    (hMQ : Disjoint (openUnitSquare m cM sM) (openUnitSquare q cQ sQ)) :
    2 ≤ ell ∧ ell ≤ Real.sqrt (w ^ 2 + h ^ 2) := by
  constructor
  · exact endpointDistance_lower_of_shortOffsetLineChord_fromOrderedRectangleAndWidth_le_tau
      (w := w) (h := h) (p := p) (q := q) (m := m) (ell := ell)
      (cP := cP) (sP := sP) (cQ := cQ) (sQ := sQ)
      (cM := cM) (sM := sM)
      hw0 hwtau hp hm hq hpm_order hmq_order hell hdist
      hcircleP hcircleQ hcircleM hPM hMQ
  · exact endpointDistance_le_rectangle_diagonal
      (a := w) (b := h) (p := p) (q := q) (ell := ell)
      hw0 hh0 hp hq (le_of_lt hell) hdist

/--
Offset endpoint obstruction with endpoint dot products supplied by the ordered
rectangle setup from Theorem `thm:offset-chord-three`.
-/
lemma endpointDistance_lower_of_offsetLineChord_fromOrderedRectangleAndTriangleArea
    {w h : ℝ} {p q m : Point} {ell cP sP cQ sQ cM sM : ℝ}
    (hw0 : 0 ≤ w) (hw_half : w ≤ (1 : ℝ) / 2)
    (hp : p ∈ RectangleScore.rectangle w h)
    (hm : m ∈ RectangleScore.rectangle w h)
    (hq : q ∈ RectangleScore.rectangle w h)
    (hpm_order : p.2 ≤ m.2)
    (hmq_order : m.2 ≤ q.2)
    (hell : 0 < ell)
    (hdist : sqDistance p q = ell ^ 2)
    (hcircleP : cP ^ 2 + sP ^ 2 = 1)
    (hcircleQ : cQ ^ 2 + sQ ^ 2 = 1)
    (hcircleM : cM ^ 2 + sM ^ 2 = 1)
    (hPM : Disjoint (openUnitSquare p cP sP) (openUnitSquare m cM sM))
    (hMQ : Disjoint (openUnitSquare m cM sM) (openUnitSquare q cQ sQ))
    (harea : triangleArea p q m < ell * ((1 : ℝ) / 4)) :
    1 + min (1 : ℝ)
        (Real.sqrt 2 - 2 * |signedLineOffset p m (endpointDirection p q ell)|) ≤ ell := by
  have hdots :=
    endpoint_dots_nonneg_of_ordered_rectangle_disjoint
      (w := w) (h := h) (p := p) (m := m) (q := q)
      (cP := cP) (sP := sP) (cM := cM) (sM := sM)
      (cQ := cQ) (sQ := sQ)
      hw0 hw_half hp hm hq hpm_order hmq_order
      hcircleP hcircleM hcircleQ hPM hMQ
  exact endpointDistance_lower_of_offsetLineChord_fromEndpointDistanceAndTriangleArea
    (p := p) (q := q) (m := m) (ell := ell)
    hell hdist hcircleP hcircleQ hcircleM hPM hMQ hdots.1 hdots.2 harea

/--
Offset endpoint obstruction where the ordered rectangle supplies both the
endpoint dot products and the `w <= 1/2` hypothesis from `w*h <= sqrt(1-w^2)`.
-/
lemma endpointDistance_lower_of_offsetLineChord_fromOrderedRectangleAreaGapAndTriangleArea
    {w h : ℝ} {p q m : Point} {ell cP sP cQ sQ cM sM : ℝ}
    (hw0 : 0 ≤ w) (hw1 : w < 1)
    (hp : p ∈ RectangleScore.rectangle w h)
    (hm : m ∈ RectangleScore.rectangle w h)
    (hq : q ∈ RectangleScore.rectangle w h)
    (hpm_order : p.2 ≤ m.2)
    (hmq_order : m.2 ≤ q.2)
    (hell : 0 < ell)
    (hdist : sqDistance p q = ell ^ 2)
    (hcircleP : cP ^ 2 + sP ^ 2 = 1)
    (hcircleQ : cQ ^ 2 + sQ ^ 2 = 1)
    (hcircleM : cM ^ 2 + sM ^ 2 = 1)
    (hPM : Disjoint (openUnitSquare p cP sP) (openUnitSquare m cM sM))
    (hMQ : Disjoint (openUnitSquare m cM sM) (openUnitSquare q cQ sQ))
    (harea_le_gap : w * h ≤ Real.sqrt (1 - w ^ 2))
    (harea : triangleArea p q m < ell * ((1 : ℝ) / 4)) :
    1 + min (1 : ℝ)
        (Real.sqrt 2 - 2 * |signedLineOffset p m (endpointDirection p q ell)|) ≤ ell := by
  have hdots :=
    endpoint_dots_nonneg_of_ordered_rectangle_disjoint_of_area_le_gap
      (w := w) (h := h) (p := p) (m := m) (q := q)
      (cP := cP) (sP := sP) (cM := cM) (sM := sM)
      (cQ := cQ) (sQ := sQ)
      hw0 hw1 hp hm hq hpm_order hmq_order
      hcircleP hcircleM hcircleQ hPM hMQ harea_le_gap
  exact endpointDistance_lower_of_offsetLineChord_fromEndpointDistanceAndTriangleArea
    (p := p) (q := q) (m := m) (ell := ell)
    hell hdist hcircleP hcircleQ hcircleM hPM hMQ hdots.1 hdots.2 harea

/--
Endpoint-distance interval `2d <= c <= D` from the ordered rectangle setup in
Theorem `thm:offset-chord-three`.
-/
lemma offsetChord_endpointDistance_bounds_of_ordered_rectangle_disjoint
    {w h D ell : ℝ} {p m q : Point} {cP sP cM sM cQ sQ : ℝ}
    (hw0 : 0 ≤ w) (hw1 : w < 1)
    (hD0 : 0 ≤ D)
    (hDsq : D ^ 2 = w ^ 2 + h ^ 2)
    (hp : p ∈ RectangleScore.rectangle w h)
    (hm : m ∈ RectangleScore.rectangle w h)
    (hq : q ∈ RectangleScore.rectangle w h)
    (hpm_order : p.2 ≤ m.2)
    (hmq_order : m.2 ≤ q.2)
    (hell : 0 < ell)
    (hdist : sqDistance p q = ell ^ 2)
    (hcircleP : cP ^ 2 + sP ^ 2 = 1)
    (hcircleM : cM ^ 2 + sM ^ 2 = 1)
    (hcircleQ : cQ ^ 2 + sQ ^ 2 = 1)
    (hPM : Disjoint (openUnitSquare p cP sP) (openUnitSquare m cM sM))
    (hMQ : Disjoint (openUnitSquare m cM sM) (openUnitSquare q cQ sQ)) :
    2 * Real.sqrt (1 - w ^ 2) ≤ ell ∧ ell ≤ D := by
  let d : ℝ := Real.sqrt (1 - w ^ 2)
  have hwle : w ≤ 1 := le_of_lt hw1
  have hrad : 0 ≤ 1 - w ^ 2 :=
    one_sub_sq_nonneg_of_width_le_one hw0 hwle
  have hd0 : 0 ≤ d := by positivity
  have hpm_x : |m.1 - p.1| ≤ w :=
    horizontal_gap_le_rectangle_width hp hm
  have hmq_x : |q.1 - m.1| ≤ w :=
    horizontal_gap_le_rectangle_width hm hq
  have hPMdist : 1 ≤ sqDistance p m := by
    simpa [sqDistance] using
      center_sq_distance_ge_one_of_disjoint_openUnitSquare hcircleP hcircleM hPM
  have hMQdist : 1 ≤ sqDistance m q := by
    simpa [sqDistance] using
      center_sq_distance_ge_one_of_disjoint_openUnitSquare hcircleM hcircleQ hMQ
  have hpm_y : d ≤ m.2 - p.2 :=
    vertical_gap_ge_sqrt_one_sub_sq_of_sqDistance_ge_one
      hw0 hwle hpm_x hpm_order hPMdist
  have hmq_y : d ≤ q.2 - m.2 :=
    vertical_gap_ge_sqrt_one_sub_sq_of_sqDistance_ge_one
      hw0 hwle hmq_x hmq_order hMQdist
  have hpq_y_lower : 2 * d ≤ q.2 - p.2 := by linarith
  have hpq_y_nonneg : 0 ≤ q.2 - p.2 := by nlinarith
  have hpq_y_le_ell : q.2 - p.2 ≤ ell := by
    have hsq : (q.2 - p.2) ^ 2 ≤ ell ^ 2 := by
      unfold sqDistance at hdist
      nlinarith [sq_nonneg (q.1 - p.1)]
    exact (sq_le_sq₀ hpq_y_nonneg (le_of_lt hell)).1 hsq
  have hell_low : 2 * Real.sqrt (1 - w ^ 2) ≤ ell := by
    simpa [d] using le_trans hpq_y_lower hpq_y_le_ell
  have hh0 : 0 ≤ h := by
    rcases (by simpa [RectangleScore.rectangle] using hp) with ⟨hplo, hphi⟩
    exact le_trans hplo.2 hphi.2
  have hdiag : sqDistance p q ≤ w ^ 2 + h ^ 2 :=
    sqDistance_le_rectangle_diagonal hw0 hh0 hp hq
  have hell_sq_le_D_sq : ell ^ 2 ≤ D ^ 2 := by
    nlinarith
  have hell_D : ell ≤ D :=
    (sq_le_sq₀ (le_of_lt hell) hD0).1 hell_sq_le_D_sq
  exact ⟨hell_low, hell_D⟩

/--
Conditional ordered-rectangle assembly of Theorem `thm:offset-chord-three`.

This packages all checked pieces of the proof after the remaining strict
open-square area hypothesis has been supplied.
-/
theorem offsetChord_orderedRectangle_contradiction_of_strict_area
    {w h D ell : ℝ} {p m q : Point} {cP sP cM sM cQ sQ : ℝ}
    (hw0 : 0 ≤ w) (hw1 : w < 1)
    (hD : 0 < D)
    (hDsq : D ^ 2 = w ^ 2 + h ^ 2)
    (hPratioD : (Real.sqrt 2 - 1) / 2 ≤ (w * h) / D)
    (harea_le_gap : w * h ≤ Real.sqrt (1 - w ^ 2))
    (hPmono : w * h ≤ 2 * (Real.sqrt (1 - w ^ 2)) ^ 2)
    (hfinal : D + 2 * ((w * h) / D) < 1 + Real.sqrt 2)
    (hp : p ∈ RectangleScore.rectangle w h)
    (hm : m ∈ RectangleScore.rectangle w h)
    (hq : q ∈ RectangleScore.rectangle w h)
    (hpm_order : p.2 ≤ m.2)
    (hmq_order : m.2 ≤ q.2)
    (hell : 0 < ell)
    (hdist : sqDistance p q = ell ^ 2)
    (hcircleP : cP ^ 2 + sP ^ 2 = 1)
    (hcircleM : cM ^ 2 + sM ^ 2 = 1)
    (hcircleQ : cQ ^ 2 + sQ ^ 2 = 1)
    (hPM : Disjoint (openUnitSquare p cP sP) (openUnitSquare m cM sM))
    (hMQ : Disjoint (openUnitSquare m cM sM) (openUnitSquare q cQ sQ))
    (harea_strict : triangleArea p q m < ell * ((1 : ℝ) / 4)) :
    False := by
  let P : ℝ := w * h
  let d : ℝ := Real.sqrt (1 - w ^ 2)
  have hbounds :=
    offsetChord_endpointDistance_bounds_of_ordered_rectangle_disjoint
      (w := w) (h := h) (D := D) (ell := ell)
      (p := p) (m := m) (q := q)
      (cP := cP) (sP := sP) (cM := cM) (sM := sM)
      (cQ := cQ) (sQ := sQ)
      hw0 hw1 (le_of_lt hD) hDsq hp hm hq hpm_order hmq_order
      hell hdist hcircleP hcircleM hcircleQ hPM hMQ
  have hlower :
      1 + min (1 : ℝ)
          (Real.sqrt 2 - 2 * |signedLineOffset p m (endpointDirection p q ell)|) ≤ ell :=
    endpointDistance_lower_of_offsetLineChord_fromOrderedRectangleAreaGapAndTriangleArea
      (w := w) (h := h) (p := p) (q := q) (m := m) (ell := ell)
      (cP := cP) (sP := sP) (cQ := cQ) (sQ := sQ)
      (cM := cM) (sM := sM)
      hw0 hw1 hp hm hq hpm_order hmq_order hell hdist
      hcircleP hcircleQ hcircleM hPM hMQ harea_le_gap harea_strict
  have hh0 : 0 ≤ h := by
    rcases (by simpa [RectangleScore.rectangle] using hp) with ⟨hplo, hphi⟩
    exact le_trans hplo.2 hphi.2
  have hP0 : 0 ≤ P := by
    dsimp [P]
    exact mul_nonneg hw0 hh0
  have harea_rect : triangleArea p q m ≤ P / 2 := by
    dsimp [P]
    exact triangleArea_le_rectangle hw0 hh0 hp hq hm
  have hr :
      |signedLineOffset p m (endpointDirection p q ell)| ≤ P / ell := by
    dsimp [P]
    exact abs_signedLineOffset_endpointDirection_le_of_triangleArea_le
      (p := p) (q := q) (m := m) (ell := ell) (P := w * h)
      hell harea_rect
  have hd_pos : 0 < d := by
    have hrad_pos : 0 < 1 - w ^ 2 := by
      have hsq : w ^ 2 < (1 : ℝ) ^ 2 :=
        (sq_lt_sq₀ hw0 (by norm_num)).2 hw1
      nlinarith
    simpa [d] using Real.sqrt_pos.2 hrad_pos
  exact offsetChord_scalar_contradiction_from_endpoint_bounds
    (P := P) (ell := ell) (D := D) (d := d)
    (r := |signedLineOffset p m (endpointDirection p q ell)|)
    hP0 hell hD hd_pos
    (by simpa [P] using hPratioD)
    hr
    (by simpa [d] using hlower)
    (by simpa [d] using hbounds.1)
    hbounds.2
    (by simpa [P, d] using hPmono)
    (by simpa [P] using hfinal)

/--
Ordered-rectangle assembly of Theorem `thm:offset-chord-three`.

The ordered height span forces the non-strict area-gap bound to be strict under
the final scalar hypothesis, so this theorem no longer needs the strict
triangle-area hypothesis as an input.
-/
theorem offsetChord_orderedRectangle_contradiction
    {w h D ell : ℝ} {p m q : Point} {cP sP cM sM cQ sQ : ℝ}
    (hw0 : 0 ≤ w) (hw1 : w < 1)
    (hD : 0 < D)
    (hDsq : D ^ 2 = w ^ 2 + h ^ 2)
    (hPratioD : (Real.sqrt 2 - 1) / 2 ≤ (w * h) / D)
    (harea_le_gap : w * h ≤ Real.sqrt (1 - w ^ 2))
    (hPmono : w * h ≤ 2 * (Real.sqrt (1 - w ^ 2)) ^ 2)
    (hfinal : D + 2 * ((w * h) / D) < 1 + Real.sqrt 2)
    (hp : p ∈ RectangleScore.rectangle w h)
    (hm : m ∈ RectangleScore.rectangle w h)
    (hq : q ∈ RectangleScore.rectangle w h)
    (hpm_order : p.2 ≤ m.2)
    (hmq_order : m.2 ≤ q.2)
    (hell : 0 < ell)
    (hdist : sqDistance p q = ell ^ 2)
    (hcircleP : cP ^ 2 + sP ^ 2 = 1)
    (hcircleM : cM ^ 2 + sM ^ 2 = 1)
    (hcircleQ : cQ ^ 2 + sQ ^ 2 = 1)
    (hPM : Disjoint (openUnitSquare p cP sP) (openUnitSquare m cM sM))
    (hMQ : Disjoint (openUnitSquare m cM sM) (openUnitSquare q cQ sQ)) :
    False := by
  have hbounds :=
    offsetChord_endpointDistance_bounds_of_ordered_rectangle_disjoint
      (w := w) (h := h) (D := D) (ell := ell)
      (p := p) (m := m) (q := q)
      (cP := cP) (sP := sP) (cM := cM) (sM := sM)
      (cQ := cQ) (sQ := sQ)
      hw0 hw1 (le_of_lt hD) hDsq hp hm hq hpm_order hmq_order
      hell hdist hcircleP hcircleM hcircleQ hPM hMQ
  have hheight : 2 * Real.sqrt (1 - w ^ 2) ≤ h :=
    offsetChord_height_span_of_ordered_rectangle_disjoint
      (w := w) (h := h) (p := p) (m := m) (q := q)
      (cP := cP) (sP := sP) (cM := cM) (sM := sM)
      (cQ := cQ) (sQ := sQ)
      hw0 hw1 hp hm hq hpm_order hmq_order
      hcircleP hcircleM hcircleQ hPM hMQ
  have harea_gap_strict : w * h < Real.sqrt (1 - w ^ 2) :=
    offsetChord_area_gap_strict_of_height_span_and_final
      hw0 hw1 hD hDsq hheight harea_le_gap hfinal
  have hh0 : 0 ≤ h := by
    rcases (by simpa [RectangleScore.rectangle] using hp) with ⟨hplo, hphi⟩
    exact le_trans hplo.2 hphi.2
  have harea_rect : triangleArea p q m ≤ (w * h) / 2 :=
    triangleArea_le_rectangle hw0 hh0 hp hq hm
  have harea_strict : triangleArea p q m < ell * ((1 : ℝ) / 4) := by
    nlinarith [harea_rect, harea_gap_strict, hbounds.1]
  exact offsetChord_orderedRectangle_contradiction_of_strict_area
    (w := w) (h := h) (D := D) (ell := ell)
    (p := p) (m := m) (q := q)
    (cP := cP) (sP := sP) (cM := cM) (sM := sM)
    (cQ := cQ) (sQ := sQ)
    hw0 hw1 hD hDsq hPratioD harea_le_gap hPmono hfinal
    hp hm hq hpm_order hmq_order hell hdist
    hcircleP hcircleM hcircleQ hPM hMQ harea_strict

/--
Ordered-rectangle offset chord contradiction with all three pairwise
disjointness hypotheses supplied.  This constructs the endpoint distance
internally from the endpoint centers.
-/
theorem offsetChord_orderedRectangle_contradiction_of_pairwise
    {w h D : ℝ} {p m q : Point} {cP sP cM sM cQ sQ : ℝ}
    (hw0 : 0 ≤ w) (hw1 : w < 1)
    (hD : 0 < D)
    (hDsq : D ^ 2 = w ^ 2 + h ^ 2)
    (hPratioD : (Real.sqrt 2 - 1) / 2 ≤ (w * h) / D)
    (harea_le_gap : w * h ≤ Real.sqrt (1 - w ^ 2))
    (hPmono : w * h ≤ 2 * (Real.sqrt (1 - w ^ 2)) ^ 2)
    (hfinal : D + 2 * ((w * h) / D) < 1 + Real.sqrt 2)
    (hp : p ∈ RectangleScore.rectangle w h)
    (hm : m ∈ RectangleScore.rectangle w h)
    (hq : q ∈ RectangleScore.rectangle w h)
    (hpm_order : p.2 ≤ m.2)
    (hmq_order : m.2 ≤ q.2)
    (hcircleP : cP ^ 2 + sP ^ 2 = 1)
    (hcircleM : cM ^ 2 + sM ^ 2 = 1)
    (hcircleQ : cQ ^ 2 + sQ ^ 2 = 1)
    (hPM : Disjoint (openUnitSquare p cP sP) (openUnitSquare m cM sM))
    (hPQ : Disjoint (openUnitSquare p cP sP) (openUnitSquare q cQ sQ))
    (hMQ : Disjoint (openUnitSquare m cM sM) (openUnitSquare q cQ sQ)) :
    False := by
  let ell : ℝ := Real.sqrt (sqDistance p q)
  have hPQdist : 1 ≤ sqDistance p q := by
    simpa [sqDistance] using
      center_sq_distance_ge_one_of_disjoint_openUnitSquare hcircleP hcircleQ hPQ
  have hell : 0 < ell := by
    exact Real.sqrt_pos.2 (by nlinarith)
  have hdist : sqDistance p q = ell ^ 2 := by
    have hnonneg : 0 ≤ sqDistance p q := sqDistance_nonneg p q
    simpa [ell] using (Real.sq_sqrt hnonneg).symm
  exact offsetChord_orderedRectangle_contradiction
    (w := w) (h := h) (D := D) (ell := ell)
    (p := p) (m := m) (q := q)
    (cP := cP) (sP := sP) (cM := cM) (sM := sM)
    (cQ := cQ) (sQ := sQ)
    hw0 hw1 hD hDsq hPratioD harea_le_gap hPmono hfinal
    hp hm hq hpm_order hmq_order hell hdist
    hcircleP hcircleM hcircleQ hPM hMQ

/--
Formal point-level version of Theorem `thm:offset-chord-three`.

Under the scalar offset-chord hypotheses, three pairwise-disjoint rotated
unit-square interiors cannot all have centers in a `w × h` rectangle.
-/
theorem no_three_openUnitSquare_centers_in_rectangle_of_offset_chord
    {w h D : ℝ}
    (hw0 : 0 ≤ w) (hw1 : w < 1)
    (hD : 0 < D)
    (hDsq : D ^ 2 = w ^ 2 + h ^ 2)
    (hPratioD : (Real.sqrt 2 - 1) / 2 ≤ (w * h) / D)
    (harea_le_gap : w * h ≤ Real.sqrt (1 - w ^ 2))
    (hPmono : w * h ≤ 2 * (Real.sqrt (1 - w ^ 2)) ^ 2)
    (hfinal : D + 2 * ((w * h) / D) < 1 + Real.sqrt 2)
    {A B C : Point} {cA sA cB sB cC sC : ℝ}
    (hA : A ∈ RectangleScore.rectangle w h)
    (hB : B ∈ RectangleScore.rectangle w h)
    (hC : C ∈ RectangleScore.rectangle w h)
    (hcircleA : cA ^ 2 + sA ^ 2 = 1)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hAB : Disjoint (openUnitSquare A cA sA) (openUnitSquare B cB sB))
    (hAC : Disjoint (openUnitSquare A cA sA) (openUnitSquare C cC sC))
    (hBC : Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC)) :
    False := by
  by_cases hAB_y : A.2 ≤ B.2
  · by_cases hBC_y : B.2 ≤ C.2
    · exact offsetChord_orderedRectangle_contradiction_of_pairwise
        (w := w) (h := h) (D := D)
        (p := A) (m := B) (q := C)
        (cP := cA) (sP := sA) (cM := cB) (sM := sB)
        (cQ := cC) (sQ := sC)
        hw0 hw1 hD hDsq hPratioD harea_le_gap hPmono hfinal
        hA hB hC hAB_y hBC_y
        hcircleA hcircleB hcircleC hAB hAC hBC
    · have hCB_y : C.2 ≤ B.2 := le_of_not_ge hBC_y
      by_cases hAC_y : A.2 ≤ C.2
      · exact offsetChord_orderedRectangle_contradiction_of_pairwise
          (w := w) (h := h) (D := D)
          (p := A) (m := C) (q := B)
          (cP := cA) (sP := sA) (cM := cC) (sM := sC)
          (cQ := cB) (sQ := sB)
          hw0 hw1 hD hDsq hPratioD harea_le_gap hPmono hfinal
          hA hC hB hAC_y hCB_y
          hcircleA hcircleC hcircleB hAC hAB hBC.symm
      · have hCA_y : C.2 ≤ A.2 := le_of_not_ge hAC_y
        exact offsetChord_orderedRectangle_contradiction_of_pairwise
          (w := w) (h := h) (D := D)
          (p := C) (m := A) (q := B)
          (cP := cC) (sP := sC) (cM := cA) (sM := sA)
          (cQ := cB) (sQ := sB)
          hw0 hw1 hD hDsq hPratioD harea_le_gap hPmono hfinal
          hC hA hB hCA_y hAB_y
          hcircleC hcircleA hcircleB hAC.symm hBC.symm hAB
  · have hBA_y : B.2 ≤ A.2 := le_of_not_ge hAB_y
    by_cases hAC_y : A.2 ≤ C.2
    · exact offsetChord_orderedRectangle_contradiction_of_pairwise
        (w := w) (h := h) (D := D)
        (p := B) (m := A) (q := C)
        (cP := cB) (sP := sB) (cM := cA) (sM := sA)
        (cQ := cC) (sQ := sC)
        hw0 hw1 hD hDsq hPratioD harea_le_gap hPmono hfinal
        hB hA hC hBA_y hAC_y
        hcircleB hcircleA hcircleC hAB.symm hBC hAC
    · have hCA_y : C.2 ≤ A.2 := le_of_not_ge hAC_y
      by_cases hBC_y : B.2 ≤ C.2
      · exact offsetChord_orderedRectangle_contradiction_of_pairwise
          (w := w) (h := h) (D := D)
          (p := B) (m := C) (q := A)
          (cP := cB) (sP := sB) (cM := cC) (sM := sC)
          (cQ := cA) (sQ := sA)
          hw0 hw1 hD hDsq hPratioD harea_le_gap hPmono hfinal
          hB hC hA hBC_y hCA_y
          hcircleB hcircleC hcircleA hBC hAB.symm hAC.symm
      · have hCB_y : C.2 ≤ B.2 := le_of_not_ge hBC_y
        exact offsetChord_orderedRectangle_contradiction_of_pairwise
          (w := w) (h := h) (D := D)
          (p := C) (m := B) (q := A)
          (cP := cC) (sP := sC) (cM := cB) (sM := sB)
          (cQ := cA) (sQ := sA)
          hw0 hw1 hD hDsq hPratioD harea_le_gap hPmono hfinal
          hC hB hA hCB_y hBA_y
          hcircleC hcircleB hcircleA hBC.symm hAC.symm hAB.symm

/--
Finite bookkeeping wrapper for three-point obstructions.

If every triple of distinct indices is impossible, then the finite family has
cardinality at most two.
-/
private lemma card_le_two_of_no_three_distinct
    {ι : Type*} [Fintype ι]
    (hno : ∀ i j k : ι, i ≠ j → i ≠ k → j ≠ k → False) :
    Fintype.card ι ≤ 2 := by
  classical
  by_contra hnot
  have hthree : 3 ≤ Fintype.card ι := by omega
  obtain ⟨t, _ht_subset, ht_card⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) hthree
  obtain ⟨i, j, k, hij, hik, hjk, _ht_eq⟩ := Finset.card_eq_three.mp ht_card
  exact hno i j k hij hik hjk

/--
Finite-cardinality form of Theorem `thm:offset-chord-three`.

Under the scalar offset-chord hypotheses, a finite pairwise-disjoint family of
rotated unit-square interiors with centers in the `w × h` rectangle has at most
two members.
-/
theorem card_le_two_of_openUnitSquare_centers_in_rectangle_of_offset_chord
    {ι : Type*} [Fintype ι] {w h D : ℝ}
    (hw0 : 0 ≤ w) (hw1 : w < 1)
    (hD : 0 < D)
    (hDsq : D ^ 2 = w ^ 2 + h ^ 2)
    (hPratioD : (Real.sqrt 2 - 1) / 2 ≤ (w * h) / D)
    (harea_le_gap : w * h ≤ Real.sqrt (1 - w ^ 2))
    (hPmono : w * h ≤ 2 * (Real.sqrt (1 - w ^ 2)) ^ 2)
    (hfinal : D + 2 * ((w * h) / D) < 1 + Real.sqrt 2)
    (center : ι → Point) (cos sin : ι → ℝ)
    (hcenter : ∀ i, center i ∈ RectangleScore.rectangle w h)
    (hcircle : ∀ i, (cos i) ^ 2 + (sin i) ^ 2 = 1)
    (hdisj :
      Pairwise
        (fun i j =>
          Disjoint (openUnitSquare (center i) (cos i) (sin i))
            (openUnitSquare (center j) (cos j) (sin j)))) :
    Fintype.card ι ≤ 2 := by
  exact card_le_two_of_no_three_distinct (fun i j k hij hik hjk =>
    no_three_openUnitSquare_centers_in_rectangle_of_offset_chord
      (w := w) (h := h) (D := D)
      (A := center i) (B := center j) (C := center k)
      (cA := cos i) (sA := sin i)
      (cB := cos j) (sB := sin j)
      (cC := cos k) (sC := sin k)
      hw0 hw1 hD hDsq hPratioD harea_le_gap hPmono hfinal
      (hcenter i) (hcenter j) (hcenter k)
      (hcircle i) (hcircle j) (hcircle k)
      (hdisj hij) (hdisj hik) (hdisj hjk))

/--
Metric branch of the center-area lemma for actual disjoint unit squares.

Pairwise disjointness gives all three squared center distances at least `1`.
If any squared side length is at least `2`, the purely metric non-obtuse
triangle estimate already gives area at least `1 / 2`.  The remaining
center-area work is therefore the compact branch where all squared side lengths
are `< 2`.
-/
theorem centerArea_metricBranch_of_sqDistance_ge_two
    {A B C : Point} {cA sA cB sB cC sC : ℝ}
    (hcircleA : cA ^ 2 + sA ^ 2 = 1)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hAB : Disjoint (openUnitSquare A cA sA) (openUnitSquare B cB sB))
    (hAC : Disjoint (openUnitSquare A cA sA) (openUnitSquare C cC sC))
    (hBC : Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC))
    (hnonobtuse : NonobtuseTriangle A B C)
    (hlarge :
      2 ≤ sqDistance A B ∨ 2 ≤ sqDistance A C ∨ 2 ≤ sqDistance B C) :
    (1 : ℝ) / 2 ≤ triangleArea A B C := by
  have hABge : 1 ≤ sqDistance A B := by
    simpa [sqDistance] using
      center_sq_distance_ge_one_of_disjoint_openUnitSquare hcircleA hcircleB hAB
  have hACge : 1 ≤ sqDistance A C := by
    simpa [sqDistance] using
      center_sq_distance_ge_one_of_disjoint_openUnitSquare hcircleA hcircleC hAC
  have hBCge : 1 ≤ sqDistance B C := by
    simpa [sqDistance] using
      center_sq_distance_ge_one_of_disjoint_openUnitSquare hcircleB hcircleC hBC
  rcases hlarge with hABlarge | hAClarge | hBClarge
  · have hCAge : 1 ≤ sqDistance C A := by simpa [sqDistance_comm] using hACge
    have hCBge : 1 ≤ sqDistance C B := by simpa [sqDistance_comm] using hBCge
    have harea :=
      triangleArea_ge_half_of_nonobtuse_sqDistance_ge_one_of_sqDistance_ge_two
        (p := C) (q := A) (r := B)
        hCAge hCBge (by simpa [sqDistance_comm] using hABlarge)
        hnonobtuse.rotate_two
    simpa [triangleArea_rotate_two] using harea
  · have hBAge : 1 ≤ sqDistance B A := by simpa [sqDistance_comm] using hABge
    have harea :=
      triangleArea_ge_half_of_nonobtuse_sqDistance_ge_one_of_sqDistance_ge_two
        (p := B) (q := A) (r := C)
        hBAge hBCge (by simpa [sqDistance_comm] using hAClarge)
        hnonobtuse.swap_left
    simpa [triangleArea_swap_left] using harea
  · exact
      triangleArea_ge_half_of_nonobtuse_sqDistance_ge_one_of_sqDistance_ge_two
        (p := A) (q := B) (r := C)
        hABge hACge hBClarge hnonobtuse

/--
If a rotated unit square is entirely beyond the right supporting line
`x = 1 / 2` of the axis-aligned unit square centered at the origin, then its
center has horizontal coordinate at least `1`.

This is the formal support-radius fact used by the restored corner argument:
even without knowing the square's orientation, its open half-chord in the
horizontal direction has radius `1 / 2`.
-/
lemma center_firstCoord_ge_one_of_openUnitSquare_right_of_axisAligned
    {q : Point} {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hright : ∀ {z : Point}, z ∈ openUnitSquare q c s → (1 : ℝ) / 2 ≤ z.1) :
    1 ≤ q.1 := by
  have hq_half : (1 : ℝ) / 2 ≤ q.1 :=
    hright (center_mem_openUnitSquare q c s)
  by_contra hnot
  have hq_lt : q.1 < 1 := lt_of_not_ge hnot
  let u : Point := ((-1, 0) : Point)
  let z : Point := ((q.1 / 2, q.2) : Point)
  have hu : u.1 ^ 2 + u.2 ^ 2 = 1 := by
    dsimp [u]
    norm_num
  have ht : |q.1 / 2| < (1 : ℝ) / 2 := by
    rw [abs_of_nonneg (by nlinarith : 0 ≤ q.1 / 2)]
    nlinarith
  have hz_mem : z ∈ openUnitSquare q c s := by
    have hmem := centerLine_mem_openUnitSquare
      (p := q) (u := u) (t := q.1 / 2) (c := c) (s := s)
      hcircle hu ht
    have hz_eq :
        z = ((q.1 + (q.1 / 2) * u.1, q.2 + (q.1 / 2) * u.2) : Point) := by
      ext
      · dsimp [z, u]
        ring_nf
      · dsimp [z, u]
        ring_nf
    rw [hz_eq]
    exact hmem
  have hz_right : (1 : ℝ) / 2 ≤ z.1 := hright hz_mem
  dsimp [z] at hz_right
  nlinarith

/--
If a rotated unit square is entirely beyond the left supporting line
`x = -1 / 2` of the axis-aligned unit square centered at the origin, then its
center has horizontal coordinate at most `-1`.
-/
lemma center_firstCoord_le_neg_one_of_openUnitSquare_left_of_axisAligned
    {q : Point} {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hleft : ∀ {z : Point}, z ∈ openUnitSquare q c s → z.1 ≤ -(1 : ℝ) / 2) :
    q.1 ≤ -1 := by
  have hq_half : q.1 ≤ -(1 : ℝ) / 2 :=
    hleft (center_mem_openUnitSquare q c s)
  by_contra hnot
  have hq_gt : -1 < q.1 := lt_of_not_ge hnot
  let u : Point := ((1, 0) : Point)
  let z : Point := ((q.1 / 2, q.2) : Point)
  have hu : u.1 ^ 2 + u.2 ^ 2 = 1 := by
    dsimp [u]
    norm_num
  have ht : |-q.1 / 2| < (1 : ℝ) / 2 := by
    rw [abs_of_nonneg (by nlinarith : 0 ≤ -q.1 / 2)]
    nlinarith
  have hz_mem : z ∈ openUnitSquare q c s := by
    have hmem := centerLine_mem_openUnitSquare
      (p := q) (u := u) (t := -q.1 / 2) (c := c) (s := s)
      hcircle hu ht
    have hz_eq :
        z = ((q.1 + (-q.1 / 2) * u.1, q.2 + (-q.1 / 2) * u.2) : Point) := by
      ext
      · dsimp [z, u]
        ring_nf
      · dsimp [z, u]
        ring_nf
    rw [hz_eq]
    exact hmem
  have hz_left : z.1 ≤ -(1 : ℝ) / 2 := hleft hz_mem
  dsimp [z] at hz_left
  nlinarith

/--
If a rotated unit square is entirely beyond the upper supporting line
`y = 1 / 2` of the axis-aligned unit square centered at the origin, then its
center has vertical coordinate at least `1`.
-/
lemma center_secondCoord_ge_one_of_openUnitSquare_above_of_axisAligned
    {q : Point} {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (habove : ∀ {z : Point}, z ∈ openUnitSquare q c s → (1 : ℝ) / 2 ≤ z.2) :
    1 ≤ q.2 := by
  have hq_half : (1 : ℝ) / 2 ≤ q.2 :=
    habove (center_mem_openUnitSquare q c s)
  by_contra hnot
  have hq_lt : q.2 < 1 := lt_of_not_ge hnot
  let u : Point := ((0, -1) : Point)
  let z : Point := ((q.1, q.2 / 2) : Point)
  have hu : u.1 ^ 2 + u.2 ^ 2 = 1 := by
    dsimp [u]
    norm_num
  have ht : |q.2 / 2| < (1 : ℝ) / 2 := by
    rw [abs_of_nonneg (by nlinarith : 0 ≤ q.2 / 2)]
    nlinarith
  have hz_mem : z ∈ openUnitSquare q c s := by
    have hmem := centerLine_mem_openUnitSquare
      (p := q) (u := u) (t := q.2 / 2) (c := c) (s := s)
      hcircle hu ht
    have hz_eq :
        z = ((q.1 + (q.2 / 2) * u.1, q.2 + (q.2 / 2) * u.2) : Point) := by
      ext
      · dsimp [z, u]
        ring_nf
      · dsimp [z, u]
        ring_nf
    rw [hz_eq]
    exact hmem
  have hz_above : (1 : ℝ) / 2 ≤ z.2 := habove hz_mem
  dsimp [z] at hz_above
  nlinarith

/--
If a rotated unit square is entirely beyond the lower supporting line
`y = -1 / 2` of the axis-aligned unit square centered at the origin, then its
center has vertical coordinate at most `-1`.
-/
lemma center_secondCoord_le_neg_one_of_openUnitSquare_below_of_axisAligned
    {q : Point} {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hbelow : ∀ {z : Point}, z ∈ openUnitSquare q c s → z.2 ≤ -(1 : ℝ) / 2) :
    q.2 ≤ -1 := by
  have hq_half : q.2 ≤ -(1 : ℝ) / 2 :=
    hbelow (center_mem_openUnitSquare q c s)
  by_contra hnot
  have hq_gt : -1 < q.2 := lt_of_not_ge hnot
  let u : Point := ((0, 1) : Point)
  let z : Point := ((q.1, q.2 / 2) : Point)
  have hu : u.1 ^ 2 + u.2 ^ 2 = 1 := by
    dsimp [u]
    norm_num
  have ht : |-q.2 / 2| < (1 : ℝ) / 2 := by
    rw [abs_of_nonneg (by nlinarith : 0 ≤ -q.2 / 2)]
    nlinarith
  have hz_mem : z ∈ openUnitSquare q c s := by
    have hmem := centerLine_mem_openUnitSquare
      (p := q) (u := u) (t := -q.2 / 2) (c := c) (s := s)
      hcircle hu ht
    have hz_eq :
        z = ((q.1 + (-q.2 / 2) * u.1, q.2 + (-q.2 / 2) * u.2) : Point) := by
      ext
      · dsimp [z, u]
        ring_nf
      · dsimp [z, u]
        ring_nf
    rw [hz_eq]
    exact hmem
  have hz_below : z.2 ≤ -(1 : ℝ) / 2 := hbelow hz_mem
  dsimp [z] at hz_below
  nlinarith

/--
Displayed-coordinate right-support bound.

If every point of the open square lies to the right of `x = 1 / 2`, then its
center is at least `(c + s) / 2` past that supporting line.  This is the sharp
horizontal half-width bound when the displayed orientation has `0 <= c` and
`0 <= s`; sign-normalized variants will use square symmetries before applying
this lemma.
-/
lemma center_firstCoord_ge_half_add_half_sum_of_openUnitSquare_right
    {q : Point} {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hright : ∀ {z : Point}, z ∈ openUnitSquare q c s → (1 : ℝ) / 2 ≤ z.1) :
    ((1 : ℝ) + c + s) / 2 ≤ q.1 := by
  by_contra hnot
  have hq_lt : q.1 < ((1 : ℝ) + c + s) / 2 := lt_of_not_ge hnot
  by_cases hq_half_lt : q.1 < (1 : ℝ) / 2
  · have hq_right : (1 : ℝ) / 2 ≤ q.1 := hright (center_mem_openUnitSquare q c s)
    linarith
  have hq_half : (1 : ℝ) / 2 ≤ q.1 := le_of_not_gt hq_half_lt
  have hsum_pos : 0 < c + s := by
    nlinarith
  let d : ℝ := ((1 : ℝ) + c + s) / 2 - q.1
  have hd_pos : 0 < d := by
    dsimp [d]
    linarith
  have hd_lt_sum : d < c + s := by
    dsimp [d]
    nlinarith
  have hden_pos : 0 < 2 * (c + s) := by positivity
  let r : ℝ := (1 : ℝ) / 2 - d / (2 * (c + s))
  have hfrac_pos : 0 < d / (2 * (c + s)) := div_pos hd_pos hden_pos
  have hfrac_lt_half : d / (2 * (c + s)) < (1 : ℝ) / 2 := by
    rw [div_lt_iff₀ hden_pos]
    nlinarith
  have hr_nonneg : 0 ≤ r := by
    dsimp [r]
    nlinarith
  have hr_lt_half : r < (1 : ℝ) / 2 := by
    dsimp [r]
    nlinarith
  let z : Point := (q.1 - r * c - r * s, q.2 - r * s + r * c)
  have hz_mem : z ∈ openUnitSquare q c s := by
    unfold openUnitSquare
    constructor
    · have hcoord :
          (z.1 - q.1) * c + (z.2 - q.2) * s = -r := by
        dsimp [z]
        nlinarith
      rw [hcoord, abs_neg, abs_of_nonneg hr_nonneg]
      exact hr_lt_half
    · have hcoord :
          -(z.1 - q.1) * s + (z.2 - q.2) * c = r := by
        dsimp [z]
        nlinarith
      rw [hcoord, abs_of_nonneg hr_nonneg]
      exact hr_lt_half
  have hz_x_lt : z.1 < (1 : ℝ) / 2 := by
    have hzx_eq : z.1 = (1 : ℝ) / 2 - d / 2 := by
      dsimp [z, r, d]
      field_simp [ne_of_gt hsum_pos]
      ring
    rw [hzx_eq]
    nlinarith
  have hz_right : (1 : ℝ) / 2 ≤ z.1 := hright hz_mem
  linarith

/--
Displayed-coordinate upper-support bound.
-/
lemma center_secondCoord_ge_half_add_half_sum_of_openUnitSquare_above
    {q : Point} {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (habove : ∀ {z : Point}, z ∈ openUnitSquare q c s → (1 : ℝ) / 2 ≤ z.2) :
    ((1 : ℝ) + c + s) / 2 ≤ q.2 := by
  by_contra hnot
  have hq_lt : q.2 < ((1 : ℝ) + c + s) / 2 := lt_of_not_ge hnot
  by_cases hq_half_lt : q.2 < (1 : ℝ) / 2
  · have hq_above : (1 : ℝ) / 2 ≤ q.2 := habove (center_mem_openUnitSquare q c s)
    linarith
  have hq_half : (1 : ℝ) / 2 ≤ q.2 := le_of_not_gt hq_half_lt
  have hsum_pos : 0 < c + s := by
    nlinarith
  let d : ℝ := ((1 : ℝ) + c + s) / 2 - q.2
  have hd_pos : 0 < d := by
    dsimp [d]
    linarith
  have hd_lt_sum : d < c + s := by
    dsimp [d]
    nlinarith
  have hden_pos : 0 < 2 * (c + s) := by positivity
  let r : ℝ := (1 : ℝ) / 2 - d / (2 * (c + s))
  have hfrac_pos : 0 < d / (2 * (c + s)) := div_pos hd_pos hden_pos
  have hfrac_lt_half : d / (2 * (c + s)) < (1 : ℝ) / 2 := by
    rw [div_lt_iff₀ hden_pos]
    nlinarith
  have hr_nonneg : 0 ≤ r := by
    dsimp [r]
    nlinarith
  have hr_lt_half : r < (1 : ℝ) / 2 := by
    dsimp [r]
    nlinarith
  let z : Point := (q.1 - r * c + r * s, q.2 - r * s - r * c)
  have hz_mem : z ∈ openUnitSquare q c s := by
    unfold openUnitSquare
    constructor
    · have hcoord :
          (z.1 - q.1) * c + (z.2 - q.2) * s = -r := by
        dsimp [z]
        nlinarith
      rw [hcoord, abs_neg, abs_of_nonneg hr_nonneg]
      exact hr_lt_half
    · have hcoord :
          -(z.1 - q.1) * s + (z.2 - q.2) * c = -r := by
        dsimp [z]
        nlinarith
      rw [hcoord, abs_neg, abs_of_nonneg hr_nonneg]
      exact hr_lt_half
  have hz_y_lt : z.2 < (1 : ℝ) / 2 := by
    have hzy_eq : z.2 = (1 : ℝ) / 2 - d / 2 := by
      dsimp [z, r, d]
      field_simp [ne_of_gt hsum_pos]
      ring
    rw [hzy_eq]
    nlinarith
  have hz_above : (1 : ℝ) / 2 ≤ z.2 := habove hz_mem
  linarith

/--
Choose an equivalent displayed orientation of the same open square whose two
displayed direction coordinates are nonnegative.  This removes sign artefacts
from support estimates while preserving the underlying square.
-/
private lemma exists_nonneg_orientation_openUnitSquare_eq
    (p : Point) (c s : ℝ)
    (hcircle : c ^ 2 + s ^ 2 = 1) :
    ∃ c' s' : ℝ,
      0 ≤ c' ∧ 0 ≤ s' ∧ c' ^ 2 + s' ^ 2 = 1 ∧
        c' + s' = |c| + |s| ∧
        openUnitSquare p c' s' = openUnitSquare p c s := by
  by_cases hc0 : 0 ≤ c
  · by_cases hs0 : 0 ≤ s
    · refine ⟨c, s, hc0, hs0, hcircle, ?_, rfl⟩
      rw [abs_of_nonneg hc0, abs_of_nonneg hs0]
    · have hs_nonpos : s ≤ 0 := le_of_not_ge hs0
      refine ⟨-s, c, by linarith, hc0, ?_, ?_, openUnitSquare_quarterTurn p c s⟩
      · nlinarith [hcircle]
      · rw [abs_of_nonneg hc0, abs_of_nonpos hs_nonpos]
        ring
  · have hc_nonpos : c ≤ 0 := le_of_not_ge hc0
    by_cases hs0 : 0 ≤ s
    · refine ⟨s, -c, hs0, by linarith, ?_, ?_, openUnitSquare_quarterTurn' p c s⟩
      · nlinarith [hcircle]
      · rw [abs_of_nonpos hc_nonpos, abs_of_nonneg hs0]
        ring
    · have hs_nonpos : s ≤ 0 := le_of_not_ge hs0
      refine ⟨-c, -s, by linarith, by linarith, ?_, ?_, openUnitSquare_neg_neg p c s⟩
      · nlinarith [hcircle]
      · rw [abs_of_nonpos hc_nonpos, abs_of_nonpos hs_nonpos]

/--
Choose a sign-normalized displayed orientation without changing the projected
half-width in any linear direction.
-/
private lemma exists_nonneg_orientation_halfWidth_eq
    (c s : ℝ)
    (hcircle : c ^ 2 + s ^ 2 = 1) :
    ∃ c' s' : ℝ,
      0 ≤ c' ∧ 0 ≤ s' ∧ c' ^ 2 + s' ^ 2 = 1 ∧
        c' + s' = |c| + |s| ∧
        ∀ a b : ℝ,
          |a * c' + b * s'| + |-(a * s') + b * c'| =
            |a * c + b * s| + |-(a * s) + b * c| := by
  by_cases hc0 : 0 ≤ c
  · by_cases hs0 : 0 ≤ s
    · refine ⟨c, s, hc0, hs0, hcircle, ?_, ?_⟩
      · rw [abs_of_nonneg hc0, abs_of_nonneg hs0]
      · intro a b
        rfl
    · have hs_nonpos : s ≤ 0 := le_of_not_ge hs0
      refine ⟨-s, c, by linarith, hc0, ?_, ?_, ?_⟩
      · nlinarith [hcircle]
      · rw [abs_of_nonneg hc0, abs_of_nonpos hs_nonpos]
        ring
      · intro a b
        have h₁ : a * (-s) + b * c = -(a * s) + b * c := by ring
        have h₂ : -(a * c) + b * (-s) = -(a * c + b * s) := by ring
        rw [h₁, h₂, abs_neg, add_comm]
  · have hc_nonpos : c ≤ 0 := le_of_not_ge hc0
    by_cases hs0 : 0 ≤ s
    · refine ⟨s, -c, hs0, by linarith, ?_, ?_, ?_⟩
      · nlinarith [hcircle]
      · rw [abs_of_nonpos hc_nonpos, abs_of_nonneg hs0]
        ring
      · intro a b
        have h₁ : a * s + b * (-c) = - (-(a * s) + b * c) := by ring
        have h₂ : -(a * (-c)) + b * s = a * c + b * s := by ring
        rw [h₁, h₂, abs_neg, add_comm]
    · have hs_nonpos : s ≤ 0 := le_of_not_ge hs0
      refine ⟨-c, -s, by linarith, by linarith, ?_, ?_, ?_⟩
      · nlinarith [hcircle]
      · rw [abs_of_nonpos hc_nonpos, abs_of_nonpos hs_nonpos]
      · intro a b
        have h₁ : a * (-c) + b * (-s) = -(a * c + b * s) := by ring
        have h₂ : -(a * (-s)) + b * (-c) = - (-(a * s) + b * c) := by ring
        rw [h₁, h₂, abs_neg, abs_neg]

/--
Choose one equivalent nonnegative displayed orientation simultaneously for two
squares with the same displayed side directions.
-/
private lemma exists_nonneg_orientation_openUnitSquare_eq_two
    (p q : Point) (c s : ℝ)
    (hcircle : c ^ 2 + s ^ 2 = 1) :
    ∃ c' s' : ℝ,
      0 ≤ c' ∧ 0 ≤ s' ∧ c' ^ 2 + s' ^ 2 = 1 ∧
        c' + s' = |c| + |s| ∧
        openUnitSquare p c' s' = openUnitSquare p c s ∧
        openUnitSquare q c' s' = openUnitSquare q c s := by
  by_cases hc0 : 0 ≤ c
  · by_cases hs0 : 0 ≤ s
    · refine ⟨c, s, hc0, hs0, hcircle, ?_, rfl, rfl⟩
      rw [abs_of_nonneg hc0, abs_of_nonneg hs0]
    · have hs_nonpos : s ≤ 0 := le_of_not_ge hs0
      refine ⟨-s, c, by linarith, hc0, ?_, ?_,
        openUnitSquare_quarterTurn p c s, openUnitSquare_quarterTurn q c s⟩
      · nlinarith [hcircle]
      · rw [abs_of_nonneg hc0, abs_of_nonpos hs_nonpos]
        ring
  · have hc_nonpos : c ≤ 0 := le_of_not_ge hc0
    by_cases hs0 : 0 ≤ s
    · refine ⟨s, -c, hs0, by linarith, ?_, ?_,
        openUnitSquare_quarterTurn' p c s, openUnitSquare_quarterTurn' q c s⟩
      · nlinarith [hcircle]
      · rw [abs_of_nonpos hc_nonpos, abs_of_nonneg hs0]
        ring
    · have hs_nonpos : s ≤ 0 := le_of_not_ge hs0
      refine ⟨-c, -s, by linarith, by linarith, ?_, ?_,
        openUnitSquare_neg_neg p c s, openUnitSquare_neg_neg q c s⟩
      · nlinarith [hcircle]
      · rw [abs_of_nonpos hc_nonpos, abs_of_nonpos hs_nonpos]

/--
Orientation-invariant right-support bound.

If every point of a rotated open unit square lies to the right of `x = 1 / 2`,
then the center is at least the horizontal half-width
`(|c| + |s|) / 2` past that line.
-/
lemma center_firstCoord_ge_half_add_half_abs_sum_of_openUnitSquare_right
    {q : Point} {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hright : ∀ {z : Point}, z ∈ openUnitSquare q c s → (1 : ℝ) / 2 ≤ z.1) :
    ((1 : ℝ) + |c| + |s|) / 2 ≤ q.1 := by
  obtain ⟨c', s', _hc'0, _hs'0, hcircle', hsum, heq⟩ :=
    exists_nonneg_orientation_openUnitSquare_eq q c s hcircle
  have hright' :
      ∀ {z : Point}, z ∈ openUnitSquare q c' s' → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    exact hright (by simpa [heq] using hz)
  have hbound :=
    center_firstCoord_ge_half_add_half_sum_of_openUnitSquare_right
      (q := q) (c := c') (s := s') hcircle' hright'
  nlinarith

/--
Orientation-invariant upper-support bound.
-/
lemma center_secondCoord_ge_half_add_half_abs_sum_of_openUnitSquare_above
    {q : Point} {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (habove : ∀ {z : Point}, z ∈ openUnitSquare q c s → (1 : ℝ) / 2 ≤ z.2) :
    ((1 : ℝ) + |c| + |s|) / 2 ≤ q.2 := by
  obtain ⟨c', s', _hc'0, _hs'0, hcircle', hsum, heq⟩ :=
    exists_nonneg_orientation_openUnitSquare_eq q c s hcircle
  have habove' :
      ∀ {z : Point}, z ∈ openUnitSquare q c' s' → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    exact habove (by simpa [heq] using hz)
  have hbound :=
    center_secondCoord_ge_half_add_half_sum_of_openUnitSquare_above
      (q := q) (c := c') (s := s') hcircle' habove'
  nlinarith

/--
Orientation-invariant left-support bound.
-/
lemma center_firstCoord_le_neg_half_add_half_abs_sum_of_openUnitSquare_left
    {q : Point} {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hleft : ∀ {z : Point}, z ∈ openUnitSquare q c s → z.1 ≤ -(1 : ℝ) / 2) :
    q.1 ≤ -(((1 : ℝ) + |c| + |s|) / 2) := by
  let q' : Point := (-q.1, q.2)
  have hcircle' : c ^ 2 + (-s) ^ 2 = 1 := by
    nlinarith [hcircle]
  have hright :
      ∀ {z : Point}, z ∈ openUnitSquare q' c (-s) → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    let w : Point := (-z.1, z.2)
    have hw_mem : w ∈ openUnitSquare q c s := by
      dsimp [w, q', openUnitSquare] at hz ⊢
      constructor
      · have hcoord :
            ((-z.1) - q.1) * c + (z.2 - q.2) * s =
              -((z.1 - -q.1) * c + (z.2 - q.2) * -s) := by
          ring
        rw [hcoord, abs_neg]
        exact hz.1
      · have hcoord :
            -((-z.1) - q.1) * s + (z.2 - q.2) * c =
              -(z.1 - -q.1) * (-s) + (z.2 - q.2) * c := by
          ring
        rw [hcoord]
        exact hz.2
    have hw_left : w.1 ≤ -(1 : ℝ) / 2 := hleft hw_mem
    dsimp [w] at hw_left
    linarith
  have hbound :=
    center_firstCoord_ge_half_add_half_abs_sum_of_openUnitSquare_right
      (q := q') (c := c) (s := -s) hcircle' hright
  dsimp [q'] at hbound
  rw [abs_neg] at hbound
  linarith

/--
Orientation-invariant lower-support bound.
-/
lemma center_secondCoord_le_neg_half_add_half_abs_sum_of_openUnitSquare_below
    {q : Point} {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hbelow : ∀ {z : Point}, z ∈ openUnitSquare q c s → z.2 ≤ -(1 : ℝ) / 2) :
    q.2 ≤ -(((1 : ℝ) + |c| + |s|) / 2) := by
  let q' : Point := (q.1, -q.2)
  have hcircle' : c ^ 2 + (-s) ^ 2 = 1 := by
    nlinarith [hcircle]
  have habove :
      ∀ {z : Point}, z ∈ openUnitSquare q' c (-s) → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    let w : Point := (z.1, -z.2)
    have hw_mem : w ∈ openUnitSquare q c s := by
      dsimp [w, q', openUnitSquare] at hz ⊢
      constructor
      · have hcoord :
            (z.1 - q.1) * c + ((-z.2) - q.2) * s =
              (z.1 - q.1) * c + (z.2 - -q.2) * (-s) := by
          ring
        rw [hcoord]
        exact hz.1
      · have hcoord :
            -(z.1 - q.1) * s + ((-z.2) - q.2) * c =
              - (-(z.1 - q.1) * (-s) + (z.2 - -q.2) * c) := by
          ring
        rw [hcoord, abs_neg]
        exact hz.2
    have hw_below : w.2 ≤ -(1 : ℝ) / 2 := hbelow hw_mem
    dsimp [w] at hw_below
    linarith
  have hbound :=
    center_secondCoord_ge_half_add_half_abs_sum_of_openUnitSquare_above
      (q := q') (c := c) (s := -s) hcircle' habove
  dsimp [q'] at hbound
  rw [abs_neg] at hbound
  linarith

/--
Horizontal projection radius of a rotated open unit square.

Every point of the square has first coordinate within the sharp horizontal
half-width `(|c| + |s|) / 2` of the center.
-/
lemma abs_firstCoord_sub_center_le_half_abs_sum_of_mem_openUnitSquare
    {q z : Point} {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hz : z ∈ openUnitSquare q c s) :
    |z.1 - q.1| ≤ (|c| + |s|) / 2 := by
  rcases (by simpa [openUnitSquare] using hz) with ⟨hα_raw, hβ_raw⟩
  let α : ℝ := (z.1 - q.1) * c + (z.2 - q.2) * s
  let β : ℝ := -(z.1 - q.1) * s + (z.2 - q.2) * c
  have hα : |α| ≤ (1 : ℝ) / 2 := le_of_lt (by simpa [α] using hα_raw)
  have hβ : |β| ≤ (1 : ℝ) / 2 := by
    have hrewrite :
        (q.1 - z.1) * s + (z.2 - q.2) * c =
          -(z.1 - q.1) * s + (z.2 - q.2) * c := by ring
    exact le_of_lt (by simpa [β, hrewrite] using hβ_raw)
  have hcoord : z.1 - q.1 = α * c - β * s := by
    dsimp [α, β]
    calc
      z.1 - q.1 = (c ^ 2 + s ^ 2) * (z.1 - q.1) := by
        rw [hcircle]
        ring
      _ =
          ((z.1 - q.1) * c + (z.2 - q.2) * s) * c
            - (-(z.1 - q.1) * s + (z.2 - q.2) * c) * s := by ring
  have htri : |α * c - β * s| ≤ |α * c| + |β * s| := by
    simpa [sub_eq_add_neg, abs_neg] using abs_add_le (α * c) (-(β * s))
  have hαc : |α * c| ≤ ((1 : ℝ) / 2) * |c| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hα (abs_nonneg c)
  have hβs : |β * s| ≤ ((1 : ℝ) / 2) * |s| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hβ (abs_nonneg s)
  calc
    |z.1 - q.1| = |α * c - β * s| := by rw [hcoord]
    _ ≤ |α * c| + |β * s| := htri
    _ ≤ ((1 : ℝ) / 2) * |c| + ((1 : ℝ) / 2) * |s| := add_le_add hαc hβs
    _ = (|c| + |s|) / 2 := by ring

/--
Vertical projection radius of a rotated open unit square.

Every point of the square has second coordinate within the sharp vertical
half-width `(|c| + |s|) / 2` of the center.
-/
lemma abs_secondCoord_sub_center_le_half_abs_sum_of_mem_openUnitSquare
    {q z : Point} {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hz : z ∈ openUnitSquare q c s) :
    |z.2 - q.2| ≤ (|c| + |s|) / 2 := by
  rcases (by simpa [openUnitSquare] using hz) with ⟨hα_raw, hβ_raw⟩
  let α : ℝ := (z.1 - q.1) * c + (z.2 - q.2) * s
  let β : ℝ := -(z.1 - q.1) * s + (z.2 - q.2) * c
  have hα : |α| ≤ (1 : ℝ) / 2 := le_of_lt (by simpa [α] using hα_raw)
  have hβ : |β| ≤ (1 : ℝ) / 2 := by
    have hrewrite :
        (q.1 - z.1) * s + (z.2 - q.2) * c =
          -(z.1 - q.1) * s + (z.2 - q.2) * c := by ring
    exact le_of_lt (by simpa [β, hrewrite] using hβ_raw)
  have hcoord : z.2 - q.2 = α * s + β * c := by
    dsimp [α, β]
    calc
      z.2 - q.2 = (c ^ 2 + s ^ 2) * (z.2 - q.2) := by
        rw [hcircle]
        ring
      _ =
          ((z.1 - q.1) * c + (z.2 - q.2) * s) * s
            + (-(z.1 - q.1) * s + (z.2 - q.2) * c) * c := by ring
  have htri : |α * s + β * c| ≤ |α * s| + |β * c| := abs_add_le _ _
  have hαs : |α * s| ≤ ((1 : ℝ) / 2) * |s| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hα (abs_nonneg s)
  have hβc : |β * c| ≤ ((1 : ℝ) / 2) * |c| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hβ (abs_nonneg c)
  calc
    |z.2 - q.2| = |α * s + β * c| := by rw [hcoord]
    _ ≤ |α * s| + |β * c| := htri
    _ ≤ ((1 : ℝ) / 2) * |s| + ((1 : ℝ) / 2) * |c| := add_le_add hαs hβc
    _ = (|c| + |s|) / 2 := by ring

/--
Sharp converse to the right-support bound.
-/
lemma openUnitSquare_right_of_center_firstCoord_ge_half_add_half_abs_sum
    {q : Point} {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hcenter : ((1 : ℝ) + |c| + |s|) / 2 ≤ q.1) :
    ∀ {z : Point}, z ∈ openUnitSquare q c s → (1 : ℝ) / 2 ≤ z.1 := by
  intro z hz
  have hproj :=
    abs_firstCoord_sub_center_le_half_abs_sum_of_mem_openUnitSquare hcircle hz
  have hlow : -((|c| + |s|) / 2) ≤ z.1 - q.1 := (abs_le.mp hproj).1
  linarith

/--
Sharp converse to the left-support bound.
-/
lemma openUnitSquare_left_of_center_firstCoord_le_neg_half_add_half_abs_sum
    {q : Point} {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hcenter : q.1 ≤ -(((1 : ℝ) + |c| + |s|) / 2)) :
    ∀ {z : Point}, z ∈ openUnitSquare q c s → z.1 ≤ -(1 : ℝ) / 2 := by
  intro z hz
  have hproj :=
    abs_firstCoord_sub_center_le_half_abs_sum_of_mem_openUnitSquare hcircle hz
  have hupper : z.1 - q.1 ≤ (|c| + |s|) / 2 := (abs_le.mp hproj).2
  linarith

/--
Sharp converse to the upper-support bound.
-/
lemma openUnitSquare_above_of_center_secondCoord_ge_half_add_half_abs_sum
    {q : Point} {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hcenter : ((1 : ℝ) + |c| + |s|) / 2 ≤ q.2) :
    ∀ {z : Point}, z ∈ openUnitSquare q c s → (1 : ℝ) / 2 ≤ z.2 := by
  intro z hz
  have hproj :=
    abs_secondCoord_sub_center_le_half_abs_sum_of_mem_openUnitSquare hcircle hz
  have hlow : -((|c| + |s|) / 2) ≤ z.2 - q.2 := (abs_le.mp hproj).1
  linarith

/--
Sharp converse to the lower-support bound.
-/
lemma openUnitSquare_below_of_center_secondCoord_le_neg_half_add_half_abs_sum
    {q : Point} {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hcenter : q.2 ≤ -(((1 : ℝ) + |c| + |s|) / 2)) :
    ∀ {z : Point}, z ∈ openUnitSquare q c s → z.2 ≤ -(1 : ℝ) / 2 := by
  intro z hz
  have hproj :=
    abs_secondCoord_sub_center_le_half_abs_sum_of_mem_openUnitSquare hcircle hz
  have hupper : z.2 - q.2 ≤ (|c| + |s|) / 2 := (abs_le.mp hproj).2
  linarith

/--
Side support to the right is exactly the sharp center-coordinate bound.
-/
lemma openUnitSquare_right_iff_center_firstCoord_ge_half_add_half_abs_sum
    {q : Point} {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1) :
    (∀ {z : Point}, z ∈ openUnitSquare q c s → (1 : ℝ) / 2 ≤ z.1) ↔
      ((1 : ℝ) + |c| + |s|) / 2 ≤ q.1 := by
  constructor
  · exact center_firstCoord_ge_half_add_half_abs_sum_of_openUnitSquare_right hcircle
  · exact openUnitSquare_right_of_center_firstCoord_ge_half_add_half_abs_sum hcircle

/--
Side support to the left is exactly the sharp center-coordinate bound.
-/
lemma openUnitSquare_left_iff_center_firstCoord_le_neg_half_add_half_abs_sum
    {q : Point} {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1) :
    (∀ {z : Point}, z ∈ openUnitSquare q c s → z.1 ≤ -(1 : ℝ) / 2) ↔
      q.1 ≤ -(((1 : ℝ) + |c| + |s|) / 2) := by
  constructor
  · exact center_firstCoord_le_neg_half_add_half_abs_sum_of_openUnitSquare_left hcircle
  · exact openUnitSquare_left_of_center_firstCoord_le_neg_half_add_half_abs_sum hcircle

/--
Side support above is exactly the sharp center-coordinate bound.
-/
lemma openUnitSquare_above_iff_center_secondCoord_ge_half_add_half_abs_sum
    {q : Point} {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1) :
    (∀ {z : Point}, z ∈ openUnitSquare q c s → (1 : ℝ) / 2 ≤ z.2) ↔
      ((1 : ℝ) + |c| + |s|) / 2 ≤ q.2 := by
  constructor
  · exact center_secondCoord_ge_half_add_half_abs_sum_of_openUnitSquare_above hcircle
  · exact openUnitSquare_above_of_center_secondCoord_ge_half_add_half_abs_sum hcircle

/--
Side support below is exactly the sharp center-coordinate bound.
-/
lemma openUnitSquare_below_iff_center_secondCoord_le_neg_half_add_half_abs_sum
    {q : Point} {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1) :
    (∀ {z : Point}, z ∈ openUnitSquare q c s → z.2 ≤ -(1 : ℝ) / 2) ↔
      q.2 ≤ -(((1 : ℝ) + |c| + |s|) / 2) := by
  constructor
  · exact center_secondCoord_le_neg_half_add_half_abs_sum_of_openUnitSquare_below hcircle
  · exact openUnitSquare_below_of_center_secondCoord_le_neg_half_add_half_abs_sum hcircle

/--
An outside square is side-supported relative to the normalized central square if
it lies beyond one of the four supporting lines of the central axis-aligned unit
square.
-/
def originSideSupported (q : Point) (c s : ℝ) : Prop :=
  (∀ {z : Point}, z ∈ openUnitSquare q c s → (1 : ℝ) / 2 ≤ z.1) ∨
    (∀ {z : Point}, z ∈ openUnitSquare q c s → z.1 ≤ -(1 : ℝ) / 2) ∨
    (∀ {z : Point}, z ∈ openUnitSquare q c s → (1 : ℝ) / 2 ≤ z.2) ∨
    (∀ {z : Point}, z ∈ openUnitSquare q c s → z.2 ≤ -(1 : ℝ) / 2)

/--
The central-crossing alternative for an outside square relative to the
normalized central square.
-/
def originCentralCrossing (q : Point) (c s : ℝ) : Prop :=
  ¬ originSideSupported q c s

/--
Projection-crossing form of the central-crossing alternative.

Failing all four side supports means that the outside square has points on both
sides of each horizontal and vertical supporting line of the normalized central
square.
-/
lemma originCentralCrossing_iff_exists_crosses_support_lines
    {q : Point} {c s : ℝ} :
    originCentralCrossing q c s ↔
      (∃ z : Point, z ∈ openUnitSquare q c s ∧ z.1 < (1 : ℝ) / 2) ∧
        (∃ z : Point, z ∈ openUnitSquare q c s ∧ -(1 : ℝ) / 2 < z.1) ∧
        (∃ z : Point, z ∈ openUnitSquare q c s ∧ z.2 < (1 : ℝ) / 2) ∧
        (∃ z : Point, z ∈ openUnitSquare q c s ∧ -(1 : ℝ) / 2 < z.2) := by
  classical
  unfold originCentralCrossing originSideSupported
  constructor
  · intro hcross
    have hnot_right :
        ¬ (∀ {z : Point}, z ∈ openUnitSquare q c s → (1 : ℝ) / 2 ≤ z.1) := by
      intro hright
      exact hcross (Or.inl hright)
    have hnot_left :
        ¬ (∀ {z : Point}, z ∈ openUnitSquare q c s → z.1 ≤ -(1 : ℝ) / 2) := by
      intro hleft
      exact hcross (Or.inr (Or.inl hleft))
    have hnot_above :
        ¬ (∀ {z : Point}, z ∈ openUnitSquare q c s → (1 : ℝ) / 2 ≤ z.2) := by
      intro habove
      exact hcross (Or.inr (Or.inr (Or.inl habove)))
    have hnot_below :
        ¬ (∀ {z : Point}, z ∈ openUnitSquare q c s → z.2 ≤ -(1 : ℝ) / 2) := by
      intro hbelow
      exact hcross (Or.inr (Or.inr (Or.inr hbelow)))
    have hright_exists :
        ∃ z : Point, z ∈ openUnitSquare q c s ∧ z.1 < (1 : ℝ) / 2 := by
      by_contra hnone
      exact hnot_right (by
        intro z hz
        exact le_of_not_gt (by
          intro hzlt
          exact hnone ⟨z, hz, hzlt⟩))
    have hleft_exists :
        ∃ z : Point, z ∈ openUnitSquare q c s ∧ -(1 : ℝ) / 2 < z.1 := by
      by_contra hnone
      exact hnot_left (by
        intro z hz
        exact le_of_not_gt (by
          intro hzlt
          exact hnone ⟨z, hz, hzlt⟩))
    have habove_exists :
        ∃ z : Point, z ∈ openUnitSquare q c s ∧ z.2 < (1 : ℝ) / 2 := by
      by_contra hnone
      exact hnot_above (by
        intro z hz
        exact le_of_not_gt (by
          intro hzlt
          exact hnone ⟨z, hz, hzlt⟩))
    have hbelow_exists :
        ∃ z : Point, z ∈ openUnitSquare q c s ∧ -(1 : ℝ) / 2 < z.2 := by
      by_contra hnone
      exact hnot_below (by
        intro z hz
        exact le_of_not_gt (by
          intro hzlt
          exact hnone ⟨z, hz, hzlt⟩))
    exact ⟨hright_exists, hleft_exists, habove_exists, hbelow_exists⟩
  · rintro ⟨hright_exists, hleft_exists, habove_exists, hbelow_exists⟩ hside
    rcases hside with hright | hside
    · obtain ⟨z, hz, hzlt⟩ := hright_exists
      exact not_lt_of_ge (hright hz) hzlt
    · rcases hside with hleft | hside
      · obtain ⟨z, hz, hzlt⟩ := hleft_exists
        exact not_lt_of_ge (hleft hz) hzlt
      · rcases hside with habove | hbelow
        · obtain ⟨z, hz, hzlt⟩ := habove_exists
          exact not_lt_of_ge (habove hz) hzlt
        · obtain ⟨z, hz, hzlt⟩ := hbelow_exists
          exact not_lt_of_ge (hbelow hz) hzlt

/--
Algebraic form of the central-crossing alternative.

For a square with displayed unit orientation, failing to lie beyond any of the
four supporting sides of the normalized central square is exactly the statement
that its center lies strictly inside the box cut out by the sharp horizontal and
vertical projection half-widths.
-/
lemma not_sideSupported_openUnitSquare_iff_center_inside_support_box
    {q : Point} {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1) :
    (¬ (∀ {z : Point}, z ∈ openUnitSquare q c s → (1 : ℝ) / 2 ≤ z.1) ∧
      ¬ (∀ {z : Point}, z ∈ openUnitSquare q c s → z.1 ≤ -(1 : ℝ) / 2) ∧
      ¬ (∀ {z : Point}, z ∈ openUnitSquare q c s → (1 : ℝ) / 2 ≤ z.2) ∧
      ¬ (∀ {z : Point}, z ∈ openUnitSquare q c s → z.2 ≤ -(1 : ℝ) / 2)) ↔
      q.1 < ((1 : ℝ) + |c| + |s|) / 2 ∧
        -(((1 : ℝ) + |c| + |s|) / 2) < q.1 ∧
        q.2 < ((1 : ℝ) + |c| + |s|) / 2 ∧
        -(((1 : ℝ) + |c| + |s|) / 2) < q.2 := by
  rw [openUnitSquare_right_iff_center_firstCoord_ge_half_add_half_abs_sum hcircle,
    openUnitSquare_left_iff_center_firstCoord_le_neg_half_add_half_abs_sum hcircle,
    openUnitSquare_above_iff_center_secondCoord_ge_half_add_half_abs_sum hcircle,
    openUnitSquare_below_iff_center_secondCoord_le_neg_half_add_half_abs_sum hcircle]
  constructor
  · intro h
    exact ⟨lt_of_not_ge h.1, lt_of_not_ge h.2.1, lt_of_not_ge h.2.2.1,
      lt_of_not_ge h.2.2.2⟩
  · intro h
    exact ⟨not_le_of_gt h.1, not_le_of_gt h.2.1, not_le_of_gt h.2.2.1,
      not_le_of_gt h.2.2.2⟩

/--
Named-predicate form of the central-crossing support box equivalence.
-/
lemma originCentralCrossing_iff_center_inside_support_box
    {q : Point} {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1) :
    originCentralCrossing q c s ↔
      q.1 < ((1 : ℝ) + |c| + |s|) / 2 ∧
        -(((1 : ℝ) + |c| + |s|) / 2) < q.1 ∧
        q.2 < ((1 : ℝ) + |c| + |s|) / 2 ∧
        -(((1 : ℝ) + |c| + |s|) / 2) < q.2 := by
  simpa [originCentralCrossing, originSideSupported, not_or] using
    not_sideSupported_openUnitSquare_iff_center_inside_support_box hcircle

/--
The center of an outside square disjoint from the normalized central square
cannot lie in the central open square.
-/
lemma center_abs_first_or_second_ge_half_of_disjoint_origin
    {q : Point} {c s : ℝ}
    (hdisj : Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare q c s)) :
    (1 : ℝ) / 2 ≤ |q.1| ∨ (1 : ℝ) / 2 ≤ |q.2| := by
  by_contra hnot
  have hxlt : |q.1| < (1 : ℝ) / 2 := by
    by_contra hxnot
    exact hnot (Or.inl (le_of_not_gt hxnot))
  have hylt : |q.2| < (1 : ℝ) / 2 := by
    by_contra hynot
    exact hnot (Or.inr (le_of_not_gt hynot))
  have hq_origin : q ∈ openUnitSquare ((0, 0) : Point) 1 0 := by
    simpa [openUnitSquare] using And.intro hxlt hylt
  exact Set.disjoint_left.mp hdisj hq_origin (center_mem_openUnitSquare q c s)

/--
Central-crossing outside squares disjoint from the normalized central square
have centers in the strict support box but outside the central open square.
-/
lemma originCentralCrossing_center_in_annular_support_box
    {q : Point} {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hdisj : Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare q c s))
    (hcross : originCentralCrossing q c s) :
    ((1 : ℝ) / 2 ≤ |q.1| ∨ (1 : ℝ) / 2 ≤ |q.2|) ∧
      q.1 < ((1 : ℝ) + |c| + |s|) / 2 ∧
      -(((1 : ℝ) + |c| + |s|) / 2) < q.1 ∧
      q.2 < ((1 : ℝ) + |c| + |s|) / 2 ∧
      -(((1 : ℝ) + |c| + |s|) / 2) < q.2 := by
  exact ⟨center_abs_first_or_second_ge_half_of_disjoint_origin hdisj,
    (originCentralCrossing_iff_center_inside_support_box hcircle).1 hcross⟩

/--
An outside square disjoint from the normalized central square has its center on
or beyond one of the four center lines of the central closed square.
-/
lemma center_four_cases_of_disjoint_origin
    {q : Point} {c s : ℝ}
    (hdisj : Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare q c s)) :
    (1 : ℝ) / 2 ≤ q.1 ∨ q.1 ≤ -(1 : ℝ) / 2 ∨
      (1 : ℝ) / 2 ≤ q.2 ∨ q.2 ≤ -(1 : ℝ) / 2 := by
  have h :=
    center_abs_first_or_second_ge_half_of_disjoint_origin (q := q) (c := c) (s := s) hdisj
  rcases h with hx | hy
  · by_cases hqx : 0 ≤ q.1
    · left
      rwa [abs_of_nonneg hqx] at hx
    · right
      left
      have hqxlt : q.1 < 0 := lt_of_not_ge hqx
      rw [abs_of_neg hqxlt] at hx
      linarith
  · by_cases hqy : 0 ≤ q.2
    · right
      right
      left
      rwa [abs_of_nonneg hqy] at hy
    · right
      right
      right
      have hqylt : q.2 < 0 := lt_of_not_ge hqy
      rw [abs_of_neg hqylt] at hy
      linarith

/--
Inscribed-disk strengthening of the crude center-line alternative.

If the center of a rotated unit square lies on or to the right of the central
vertical midline, but its vertical coordinate is still in the open central
strip, then disjointness from the normalized central square forces the center at
least one full unit to the right.
-/
lemma center_firstCoord_ge_one_of_disjoint_origin_right_of_abs_second_lt_half
    {q : Point} {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hdisj : Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare q c s))
    (hx : (1 : ℝ) / 2 ≤ q.1)
    (hy : |q.2| < (1 : ℝ) / 2) :
    1 ≤ q.1 := by
  by_contra hx_not
  have hx_lt_one : q.1 < 1 := lt_of_not_ge hx_not
  let z : Point := (q.1 / 2, q.2)
  have hx_nonneg : 0 ≤ q.1 := by linarith
  have hx_half_nonneg : 0 ≤ q.1 / 2 := by linarith
  have hx_half_lt : q.1 / 2 < (1 : ℝ) / 2 := by linarith
  have hz0 : z ∈ openUnitSquare ((0, 0) : Point) 1 0 := by
    dsimp [z, openUnitSquare]
    constructor
    · have hcoord :
          (q.1 / 2 - 0) * 1 + (q.2 - 0) * 0 = q.1 / 2 := by ring
      rw [hcoord, abs_of_nonneg hx_half_nonneg]
      exact hx_half_lt
    · simpa using hy
  have hx_sq_lt : q.1 ^ 2 < 1 := by
    simpa using
      (sq_lt_sq₀ hx_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2 hx_lt_one
  have hzq : z ∈ openUnitSquare q c s := by
    apply mem_openUnitSquare_of_sqDistance_lt_quarter hcircle
    dsimp [z]
    have hcoord : q.1 / 2 - q.1 = -(q.1 / 2) := by ring
    rw [hcoord]
    nlinarith
  exact Set.disjoint_left.mp hdisj hz0 hzq

/--
Central-crossing outside squares disjoint from the normalized central square
have centers in one of the four coordinate half-planes outside the central open
square and in the strict support box.
-/
lemma originCentralCrossing_center_in_four_case_support_box
    {q : Point} {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hdisj : Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare q c s))
    (hcross : originCentralCrossing q c s) :
    ((1 : ℝ) / 2 ≤ q.1 ∨ q.1 ≤ -(1 : ℝ) / 2 ∨
      (1 : ℝ) / 2 ≤ q.2 ∨ q.2 ≤ -(1 : ℝ) / 2) ∧
      q.1 < ((1 : ℝ) + |c| + |s|) / 2 ∧
      -(((1 : ℝ) + |c| + |s|) / 2) < q.1 ∧
      q.2 < ((1 : ℝ) + |c| + |s|) / 2 ∧
      -(((1 : ℝ) + |c| + |s|) / 2) < q.2 := by
  exact ⟨center_four_cases_of_disjoint_origin hdisj,
    (originCentralCrossing_iff_center_inside_support_box hcircle).1 hcross⟩

/--
Reflecting in the vertical axis preserves the central-crossing alternative.
-/
lemma originCentralCrossing_reflectFirst
    {q : Point} {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hcross : originCentralCrossing q c s) :
    originCentralCrossing ((-q.1, q.2) : Point) c (-s) := by
  have hcircle' : c ^ 2 + (-s) ^ 2 = 1 := by
    nlinarith [hcircle]
  have hbox := (originCentralCrossing_iff_center_inside_support_box hcircle).1 hcross
  refine (originCentralCrossing_iff_center_inside_support_box hcircle').2 ?_
  simpa [abs_neg] using
    (show
      (-q.1) < ((1 : ℝ) + |c| + |s|) / 2 ∧
        -(((1 : ℝ) + |c| + |s|) / 2) < (-q.1) ∧
        q.2 < ((1 : ℝ) + |c| + |s|) / 2 ∧
        -(((1 : ℝ) + |c| + |s|) / 2) < q.2 from
      ⟨by linarith [hbox.2.1], by linarith [hbox.1], hbox.2.2.1, hbox.2.2.2⟩)

/--
Reflecting in the horizontal axis preserves the central-crossing alternative.
-/
lemma originCentralCrossing_reflectSecond
    {q : Point} {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hcross : originCentralCrossing q c s) :
    originCentralCrossing ((q.1, -q.2) : Point) c (-s) := by
  have hcircle' : c ^ 2 + (-s) ^ 2 = 1 := by
    nlinarith [hcircle]
  have hbox := (originCentralCrossing_iff_center_inside_support_box hcircle).1 hcross
  refine (originCentralCrossing_iff_center_inside_support_box hcircle').2 ?_
  simpa [abs_neg] using
    (show
      q.1 < ((1 : ℝ) + |c| + |s|) / 2 ∧
        -(((1 : ℝ) + |c| + |s|) / 2) < q.1 ∧
        (-q.2) < ((1 : ℝ) + |c| + |s|) / 2 ∧
        -(((1 : ℝ) + |c| + |s|) / 2) < (-q.2) from
      ⟨hbox.1, hbox.2.1, by linarith [hbox.2.2.2], by linarith [hbox.2.2.1]⟩)

lemma sqDistance_ge_four_of_firstCoord_opposite
    {B C : Point}
    (hB : 1 ≤ B.1) (hC : C.1 ≤ -1) :
    4 ≤ sqDistance B C := by
  have hdx : C.1 - B.1 ≤ -2 := by linarith
  have hx_sq : 4 ≤ (C.1 - B.1) ^ 2 := by
    nlinarith [sq_nonneg ((C.1 - B.1) + 2)]
  have hy_sq : 0 ≤ (C.2 - B.2) ^ 2 := sq_nonneg _
  unfold sqDistance
  nlinarith

lemma sqDistance_ge_four_of_secondCoord_opposite
    {B C : Point}
    (hB : 1 ≤ B.2) (hC : C.2 ≤ -1) :
    4 ≤ sqDistance B C := by
  have hdy : C.2 - B.2 ≤ -2 := by linarith
  have hy_sq : 4 ≤ (C.2 - B.2) ^ 2 := by
    nlinarith [sq_nonneg ((C.2 - B.2) + 2)]
  have hx_sq : 0 ≤ (C.1 - B.1) ^ 2 := sq_nonneg _
  unfold sqDistance
  nlinarith

/--
Opposite horizontal side branch of the restored center-area proof, normalized
around an axis-aligned central square at the origin.
-/
lemma oppositeHorizontal_sqDistance_ge_four_of_openUnitSquare_sides
    {B C : Point} {cB sB cC sC : ℝ}
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_left :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → z.1 ≤ -(1 : ℝ) / 2) :
    4 ≤ sqDistance B C := by
  have hB : 1 ≤ B.1 :=
    center_firstCoord_ge_one_of_openUnitSquare_right_of_axisAligned
      (q := B) (c := cB) (s := sB) hcircleB hB_right
  have hC : C.1 ≤ -1 :=
    center_firstCoord_le_neg_one_of_openUnitSquare_left_of_axisAligned
      (q := C) (c := cC) (s := sC) hcircleC hC_left
  exact sqDistance_ge_four_of_firstCoord_opposite hB hC

/--
Opposite vertical side branch of the restored center-area proof, normalized
around an axis-aligned central square at the origin.
-/
lemma oppositeVertical_sqDistance_ge_four_of_openUnitSquare_sides
    {B C : Point} {cB sB cC sC : ℝ}
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_above :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.2)
    (hC_below :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → z.2 ≤ -(1 : ℝ) / 2) :
    4 ≤ sqDistance B C := by
  have hB : 1 ≤ B.2 :=
    center_secondCoord_ge_one_of_openUnitSquare_above_of_axisAligned
      (q := B) (c := cB) (s := sB) hcircleB hB_above
  have hC : C.2 ≤ -1 :=
    center_secondCoord_le_neg_one_of_openUnitSquare_below_of_axisAligned
      (q := C) (c := cC) (s := sC) hcircleC hC_below
  exact sqDistance_ge_four_of_secondCoord_opposite hB hC

private lemma sameSide_right_det_sq_ge_one
    {x y u v : ℝ}
    (hx : 1 ≤ x) (hu : 1 ≤ u)
    (hBC : 1 ≤ (u - x) ^ 2 + (v - y) ^ 2)
    (hBdot : 0 ≤ x * (x - u) + y * (y - v))
    (hCdot : 0 ≤ u * (u - x) + v * (v - y)) :
    1 ≤ (x * v - y * u) ^ 2 := by
  let a : ℝ := u - x
  let b : ℝ := v - y
  let L : ℝ := a ^ 2 + b ^ 2
  let bd : ℝ := x * a + y * b
  let D : ℝ := x * b - y * a
  let N : ℝ := x * L - bd * a
  have hL : 1 ≤ L := by
    dsimp [L, a, b]
    simpa [sub_eq_add_neg] using hBC
  have hL_nonneg : 0 ≤ L := by linarith
  have hL_pos : 0 < L := by linarith
  have hbd_nonpos : bd ≤ 0 := by
    dsimp [bd, a, b] at *
    nlinarith
  have hbd_lower : -L ≤ bd := by
    dsimp [bd, L, a, b] at *
    nlinarith
  have hN : L ≤ N := by
    have hx_minus_nonneg : 0 ≤ x - 1 := by linarith
    by_cases ha : 0 ≤ a
    · have hbd_a_nonpos : bd * a ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hbd_nonpos ha
      have hmain : 0 ≤ (x - 1) * L - bd * a := by
        have hleft : 0 ≤ (x - 1) * L :=
          mul_nonneg hx_minus_nonneg hL_nonneg
        nlinarith
      dsimp [N]
      nlinarith
    · have ha_nonpos : a ≤ 0 := le_of_not_ge ha
      have hneg_a_nonneg : 0 ≤ -a := by linarith
      have hneg_a_le : -a ≤ x - 1 := by
        dsimp [a] at *
        linarith
      have hneg_bd_nonneg : 0 ≤ -bd := by linarith
      have hneg_bd_le : -bd ≤ L := by linarith
      have hprod : (-bd) * (-a) ≤ L * (x - 1) :=
        mul_le_mul hneg_bd_le hneg_a_le hneg_a_nonneg hL_nonneg
      have hrewrite : bd * a = (-bd) * (-a) := by ring
      have hmain : bd * a ≤ (x - 1) * L := by
        rw [hrewrite]
        nlinarith
      dsimp [N]
      nlinarith
  have hN_nonneg : 0 ≤ N := le_trans hL_nonneg hN
  have hN_sq : L ^ 2 ≤ N ^ 2 :=
    (sq_le_sq₀ hL_nonneg hN_nonneg).2 hN
  have hidentity :
      L * D ^ 2 = N ^ 2 + (y * L - bd * b) ^ 2 := by
    dsimp [L, D, N, bd, a, b]
    ring
  have hLD : L * L ≤ L * D ^ 2 := by
    rw [hidentity]
    nlinarith [sq_nonneg (y * L - bd * b)]
  have hD_ge_L : L ≤ D ^ 2 := by
    by_contra hnot
    have hlt : D ^ 2 < L := lt_of_not_ge hnot
    have hmul_lt : L * D ^ 2 < L * L :=
      mul_lt_mul_of_pos_left hlt hL_pos
    nlinarith
  dsimp [D, a, b] at hD_ge_L
  have hD_eq : x * b - y * a = x * v - y * u := by
    dsimp [a, b]
    ring
  rw [hD_eq] at hD_ge_L
  exact le_trans hL hD_ge_L

private lemma triangleArea_origin_ge_half_of_det_sq_ge_one
    {B C : Point}
    (hdet_sq : 1 ≤ (B.1 * C.2 - B.2 * C.1) ^ 2) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  have hdet_abs : 1 ≤ |B.1 * C.2 - B.2 * C.1| := by
    have hsq : (1 : ℝ) ^ 2 ≤ |B.1 * C.2 - B.2 * C.1| ^ 2 := by
      simpa [sq_abs] using hdet_sq
    exact (sq_le_sq₀ (by norm_num) (abs_nonneg _)).1 hsq
  unfold triangleArea twiceTriangleArea signedTwiceTriangleArea
  simp only [sub_zero]
  norm_num
  linarith

/--
Same-side branch of the restored center-area proof, in coordinates.

If the two outside centers both lie beyond the same right supporting side of
the central square, are at mutual distance at least `1`, and the endpoint
angles are non-obtuse, then the center-triangle area is at least `1 / 2`.
-/
lemma sameSideRight_triangleArea_ge_half
    {B C : Point}
    (hBx : 1 ≤ B.1) (hCx : 1 ≤ C.1)
    (hBC : 1 ≤ sqDistance B C)
    (hBdot : 0 ≤ dotAt B ((0, 0) : Point) C)
    (hCdot : 0 ≤ dotAt C ((0, 0) : Point) B) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  have hdet_sq :
      1 ≤ (B.1 * C.2 - B.2 * C.1) ^ 2 :=
    sameSide_right_det_sq_ge_one
      (x := B.1) (y := B.2) (u := C.1) (v := C.2)
      hBx hCx
      (by simpa [sqDistance, sub_eq_add_neg] using hBC)
      (by
        dsimp [dotAt] at hBdot ⊢
        nlinarith)
      (by
        dsimp [dotAt] at hCdot ⊢
        nlinarith)
  exact triangleArea_origin_ge_half_of_det_sq_ge_one hdet_sq

/--
Same-side coordinate branch for two centers beyond the left supporting side.
-/
lemma sameSideLeft_triangleArea_ge_half
    {B C : Point}
    (hBx : B.1 ≤ -1) (hCx : C.1 ≤ -1)
    (hBC : 1 ≤ sqDistance B C)
    (hBdot : 0 ≤ dotAt B ((0, 0) : Point) C)
    (hCdot : 0 ≤ dotAt C ((0, 0) : Point) B) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  have hBCcoord : 1 ≤ (C.1 - B.1) ^ 2 + (C.2 - B.2) ^ 2 := by
    simpa [sqDistance] using hBC
  have hBCreflected : 1 ≤ ((-C.1) - (-B.1)) ^ 2 + (C.2 - B.2) ^ 2 := by
    have hrewrite :
        ((-C.1) - (-B.1)) ^ 2 + (C.2 - B.2) ^ 2 =
          (C.1 - B.1) ^ 2 + (C.2 - B.2) ^ 2 := by ring
    rwa [hrewrite]
  have hdet_sq_reflected :
      1 ≤ ((-B.1) * C.2 - B.2 * (-C.1)) ^ 2 :=
    sameSide_right_det_sq_ge_one
      (x := -B.1) (y := B.2) (u := -C.1) (v := C.2)
      (by linarith) (by linarith)
      hBCreflected
      (by
        dsimp [dotAt] at hBdot ⊢
        nlinarith)
      (by
        dsimp [dotAt] at hCdot ⊢
        nlinarith)
  have hdet_sq : 1 ≤ (B.1 * C.2 - B.2 * C.1) ^ 2 := by
    have hrewrite :
        ((-B.1) * C.2 - B.2 * (-C.1)) ^ 2 =
          (B.1 * C.2 - B.2 * C.1) ^ 2 := by ring
    rwa [hrewrite] at hdet_sq_reflected
  exact triangleArea_origin_ge_half_of_det_sq_ge_one hdet_sq

/--
Same-side coordinate branch for two centers beyond the upper supporting side.
-/
lemma sameSideAbove_triangleArea_ge_half
    {B C : Point}
    (hBy : 1 ≤ B.2) (hCy : 1 ≤ C.2)
    (hBC : 1 ≤ sqDistance B C)
    (hBdot : 0 ≤ dotAt B ((0, 0) : Point) C)
    (hCdot : 0 ≤ dotAt C ((0, 0) : Point) B) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  have hBCcoord : 1 ≤ (C.1 - B.1) ^ 2 + (C.2 - B.2) ^ 2 := by
    simpa [sqDistance] using hBC
  have hBCswapped : 1 ≤ (C.2 - B.2) ^ 2 + (C.1 - B.1) ^ 2 := by
    nlinarith
  have hdet_sq_swapped :
      1 ≤ (B.2 * C.1 - B.1 * C.2) ^ 2 :=
    sameSide_right_det_sq_ge_one
      (x := B.2) (y := B.1) (u := C.2) (v := C.1)
      hBy hCy
      hBCswapped
      (by
        dsimp [dotAt] at hBdot ⊢
        nlinarith)
      (by
        dsimp [dotAt] at hCdot ⊢
        nlinarith)
  have hdet_sq : 1 ≤ (B.1 * C.2 - B.2 * C.1) ^ 2 := by
    have hrewrite :
        (B.2 * C.1 - B.1 * C.2) ^ 2 =
          (B.1 * C.2 - B.2 * C.1) ^ 2 := by ring
    rwa [hrewrite] at hdet_sq_swapped
  exact triangleArea_origin_ge_half_of_det_sq_ge_one hdet_sq

/--
Same-side coordinate branch for two centers beyond the lower supporting side.
-/
lemma sameSideBelow_triangleArea_ge_half
    {B C : Point}
    (hBy : B.2 ≤ -1) (hCy : C.2 ≤ -1)
    (hBC : 1 ≤ sqDistance B C)
    (hBdot : 0 ≤ dotAt B ((0, 0) : Point) C)
    (hCdot : 0 ≤ dotAt C ((0, 0) : Point) B) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  have hBCcoord : 1 ≤ (C.1 - B.1) ^ 2 + (C.2 - B.2) ^ 2 := by
    simpa [sqDistance] using hBC
  have hBCtransformed : 1 ≤ ((-C.2) - (-B.2)) ^ 2 + (C.1 - B.1) ^ 2 := by
    have hrewrite :
        ((-C.2) - (-B.2)) ^ 2 + (C.1 - B.1) ^ 2 =
          (C.1 - B.1) ^ 2 + (C.2 - B.2) ^ 2 := by ring
    rwa [hrewrite]
  have hdet_sq_transformed :
      1 ≤ ((-B.2) * C.1 - B.1 * (-C.2)) ^ 2 :=
    sameSide_right_det_sq_ge_one
      (x := -B.2) (y := B.1) (u := -C.2) (v := C.1)
      (by linarith) (by linarith)
      hBCtransformed
      (by
        dsimp [dotAt] at hBdot ⊢
        nlinarith)
      (by
        dsimp [dotAt] at hCdot ⊢
        nlinarith)
  have hdet_sq : 1 ≤ (B.1 * C.2 - B.2 * C.1) ^ 2 := by
    have hrewrite :
        ((-B.2) * C.1 - B.1 * (-C.2)) ^ 2 =
          (B.1 * C.2 - B.2 * C.1) ^ 2 := by ring
    rwa [hrewrite] at hdet_sq_transformed
  exact triangleArea_origin_ge_half_of_det_sq_ge_one hdet_sq

/--
Same-side branch for actual rotated outside squares, normalized so the central
axis-aligned square is centered at the origin and both outside squares lie
beyond its right supporting side.
-/
lemma sameSideRight_triangleArea_ge_half_of_openUnitSquare_right
    {B C : Point} {cB sB cC sC : ℝ}
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_right :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.1)
    (hBC : Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC))
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  have hBx : 1 ≤ B.1 :=
    center_firstCoord_ge_one_of_openUnitSquare_right_of_axisAligned
      (q := B) (c := cB) (s := sB) hcircleB hB_right
  have hCx : 1 ≤ C.1 :=
    center_firstCoord_ge_one_of_openUnitSquare_right_of_axisAligned
      (q := C) (c := cC) (s := sC) hcircleC hC_right
  have hBCge : 1 ≤ sqDistance B C := by
    simpa [sqDistance] using
      center_sq_distance_ge_one_of_disjoint_openUnitSquare hcircleB hcircleC hBC
  exact sameSideRight_triangleArea_ge_half hBx hCx hBCge
    hnonobtuse.2.1 hnonobtuse.2.2

/--
Same-side branch for actual rotated outside squares beyond the left supporting
side of the normalized central square.
-/
lemma sameSideLeft_triangleArea_ge_half_of_openUnitSquare_left
    {B C : Point} {cB sB cC sC : ℝ}
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_left :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → z.1 ≤ -(1 : ℝ) / 2)
    (hC_left :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → z.1 ≤ -(1 : ℝ) / 2)
    (hBC : Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC))
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  have hBx : B.1 ≤ -1 :=
    center_firstCoord_le_neg_one_of_openUnitSquare_left_of_axisAligned
      (q := B) (c := cB) (s := sB) hcircleB hB_left
  have hCx : C.1 ≤ -1 :=
    center_firstCoord_le_neg_one_of_openUnitSquare_left_of_axisAligned
      (q := C) (c := cC) (s := sC) hcircleC hC_left
  have hBCge : 1 ≤ sqDistance B C := by
    simpa [sqDistance] using
      center_sq_distance_ge_one_of_disjoint_openUnitSquare hcircleB hcircleC hBC
  exact sameSideLeft_triangleArea_ge_half hBx hCx hBCge
    hnonobtuse.2.1 hnonobtuse.2.2

/--
Same-side branch for actual rotated outside squares beyond the upper
supporting side of the normalized central square.
-/
lemma sameSideAbove_triangleArea_ge_half_of_openUnitSquare_above
    {B C : Point} {cB sB cC sC : ℝ}
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_above :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.2)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBC : Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC))
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  have hBy : 1 ≤ B.2 :=
    center_secondCoord_ge_one_of_openUnitSquare_above_of_axisAligned
      (q := B) (c := cB) (s := sB) hcircleB hB_above
  have hCy : 1 ≤ C.2 :=
    center_secondCoord_ge_one_of_openUnitSquare_above_of_axisAligned
      (q := C) (c := cC) (s := sC) hcircleC hC_above
  have hBCge : 1 ≤ sqDistance B C := by
    simpa [sqDistance] using
      center_sq_distance_ge_one_of_disjoint_openUnitSquare hcircleB hcircleC hBC
  exact sameSideAbove_triangleArea_ge_half hBy hCy hBCge
    hnonobtuse.2.1 hnonobtuse.2.2

/--
Same-side branch for actual rotated outside squares beyond the lower
supporting side of the normalized central square.
-/
lemma sameSideBelow_triangleArea_ge_half_of_openUnitSquare_below
    {B C : Point} {cB sB cC sC : ℝ}
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_below :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → z.2 ≤ -(1 : ℝ) / 2)
    (hC_below :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → z.2 ≤ -(1 : ℝ) / 2)
    (hBC : Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC))
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  have hBy : B.2 ≤ -1 :=
    center_secondCoord_le_neg_one_of_openUnitSquare_below_of_axisAligned
      (q := B) (c := cB) (s := sB) hcircleB hB_below
  have hCy : C.2 ≤ -1 :=
    center_secondCoord_le_neg_one_of_openUnitSquare_below_of_axisAligned
      (q := C) (c := cC) (s := sC) hcircleC hC_below
  have hBCge : 1 ≤ sqDistance B C := by
    simpa [sqDistance] using
      center_sq_distance_ge_one_of_disjoint_openUnitSquare hcircleB hcircleC hBC
  exact sameSideBelow_triangleArea_ge_half hBy hCy hBCge
    hnonobtuse.2.1 hnonobtuse.2.2

/--
In the normalized right/upper corner geometry, if the determinant were smaller
than `1`, then the two off-axis coordinates would both have to be positive.

This is a reusable contradiction step for the remaining adjacent-side contact
analysis: the hypotheses are exactly the right-side lower bound for `x`, the
upper-side lower bound for `v`, and non-obtuseness at the origin.
-/
lemma rightUpper_det_lt_one_forces_positive_cross
    {x y u v : ℝ}
    (hx : 1 ≤ x) (hv : 1 ≤ v)
    (hdot : 0 ≤ x * u + y * v)
    (hdet : x * v - y * u < 1) :
    0 < y ∧ 0 < u := by
  have hx0 : 0 < x := by linarith
  have hv0 : 0 < v := by linarith
  have hxv_ge_one : 1 ≤ x * v := by nlinarith
  have hyu_gt : x * v - 1 < y * u := by linarith
  have hyu_pos : 0 < y * u := by linarith
  have hy_ne : y ≠ 0 := by
    intro hy
    rw [hy] at hyu_pos
    nlinarith
  have hu_ne : u ≠ 0 := by
    intro hu
    rw [hu] at hyu_pos
    nlinarith
  constructor
  · by_contra hy_not
    have hy_nonpos : y ≤ 0 := le_of_not_gt hy_not
    have hu_neg : u < 0 := by
      by_contra hu_not
      have hu_nonneg : 0 ≤ u := le_of_not_gt hu_not
      nlinarith
    have hxu_neg : x * u < 0 := mul_neg_of_pos_of_neg hx0 hu_neg
    have hyv_nonpos : y * v ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hy_nonpos (le_of_lt hv0)
    nlinarith
  · by_contra hu_not
    have hu_nonpos : u ≤ 0 := le_of_not_gt hu_not
    have hy_neg : y < 0 := by
      by_contra hy_not
      have hy_nonneg : 0 ≤ y := le_of_not_gt hy_not
      nlinarith
    have hxu_nonpos : x * u ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hx0) hu_nonpos
    have hyv_neg : y * v < 0 := mul_neg_of_neg_of_pos hy_neg hv0
    nlinarith

/--
If the normalized right/upper determinant is smaller than `1`, the off-axis
coordinates must exceed the disk-capacity left by the two compact-branch
distance bounds.

This packages the strict capacity inequality that the remaining adjacent-side
scalar proof has to contradict using the square-contact information.
-/
lemma rightUpper_det_lt_one_forces_capacity
    {x y u v : ℝ}
    (hx : 1 ≤ x) (hv : 1 ≤ v)
    (hB : x ^ 2 + y ^ 2 < 2)
    (hC : u ^ 2 + v ^ 2 < 2)
    (hdot : 0 ≤ x * u + y * v)
    (hdet : x * v - y * u < 1) :
    (x * v - 1) ^ 2 < (2 - x ^ 2) * (2 - v ^ 2) := by
  have hpos := rightUpper_det_lt_one_forces_positive_cross hx hv hdot hdet
  have hxv_ge_one : 1 ≤ x * v := by nlinarith
  have hyu_gt : x * v - 1 < y * u := by linarith
  have hsq_lt : (x * v - 1) ^ 2 < (y * u) ^ 2 := by
    have hdiff_pos : 0 < y * u - (x * v - 1) := by linarith
    have hsum_pos : 0 < y * u + (x * v - 1) := by nlinarith
    have hprod_pos : 0 < (y * u - (x * v - 1)) * (y * u + (x * v - 1)) :=
      mul_pos hdiff_pos hsum_pos
    have hidentity :
        (y * u) ^ 2 - (x * v - 1) ^ 2 =
          (y * u - (x * v - 1)) * (y * u + (x * v - 1)) := by ring
    nlinarith
  have hy_sq_lt : y ^ 2 < 2 - x ^ 2 := by nlinarith
  have hu_sq_lt : u ^ 2 < 2 - v ^ 2 := by nlinarith
  have hy_sq_pos : 0 < y ^ 2 := sq_pos_of_ne_zero (by nlinarith [hpos.1])
  have hu_sq_pos : 0 < u ^ 2 := sq_pos_of_ne_zero (by nlinarith [hpos.2])
  have hcap_pos_x : 0 < 2 - x ^ 2 := by nlinarith
  have hprod_lt : y ^ 2 * u ^ 2 < (2 - x ^ 2) * (2 - v ^ 2) := by
    exact mul_lt_mul hy_sq_lt (le_of_lt hu_sq_lt) hu_sq_pos
      (le_of_lt hcap_pos_x)
  have hyu_sq : (y * u) ^ 2 = y ^ 2 * u ^ 2 := by ring
  nlinarith

/--
In the compact normalized right/upper corner geometry, determinant failure
already forces the outside-center displacement to point up and left.

Unlike `rightUpper_det_lt_one_forces_delta_signs_of_beta`, this version uses the
two compact origin-distance bounds and does not require a local separating-axis
hypothesis.
-/
lemma rightUpper_det_lt_one_forces_delta_signs
    {x y u v : ℝ}
    (hx : 1 ≤ x) (hv : 1 ≤ v)
    (hB : x ^ 2 + y ^ 2 < 2)
    (hC : u ^ 2 + v ^ 2 < 2)
    (hdot : 0 ≤ x * u + y * v)
    (hdet : x * v - y * u < 1) :
    u - x < 0 ∧ 0 < v - y := by
  have hpos := rightUpper_det_lt_one_forces_positive_cross hx hv hdot hdet
  have hu_lt_one : u < 1 := by
    have hu_sq_lt : u ^ 2 < 1 := by nlinarith
    by_contra hnot
    have hu_ge_one : 1 ≤ u := le_of_not_gt hnot
    have hu_sq_ge : 1 ≤ u ^ 2 := by
      simpa using
        (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) (le_of_lt hpos.2)).2 hu_ge_one
    linarith
  have hy_lt_one : y < 1 := by
    have hy_sq_lt : y ^ 2 < 1 := by nlinarith
    by_contra hnot
    have hy_ge_one : 1 ≤ y := le_of_not_gt hnot
    have hy_sq_ge : 1 ≤ y ^ 2 := by
      simpa using
        (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) (le_of_lt hpos.1)).2 hy_ge_one
    linarith
  constructor
  · linarith
  · linarith

/--
In the normalized right/upper adjacent geometry, determinant failure plus the
two endpoint non-obtuse inequalities force the outside-center displacement to
point genuinely up and left.

This is the sign information missing from the capacity-only contradiction
step above.  The displayed separation hypothesis is the positive second local
coordinate of the displacement in a common orientation.
-/
lemma rightUpper_det_lt_one_forces_delta_signs_of_beta
    {c s x y u v : ℝ}
    (hc0 : 0 ≤ c) (hs0 : 0 ≤ s)
    (hx : 1 ≤ x) (hv : 1 ≤ v)
    (hdot : 0 ≤ x * u + y * v)
    (hleft : x * (u - x) + y * (v - y) ≤ 0)
    (hright : 0 ≤ u * (u - x) + v * (v - y))
    (hbeta : 1 ≤ -(u - x) * s + (v - y) * c)
    (hdet : x * v - y * u < 1) :
    u - x < 0 ∧ 0 < v - y := by
  have hpos := rightUpper_det_lt_one_forces_positive_cross hx hv hdot hdet
  have hxpos : 0 < x := by linarith
  have hvpos : 0 < v := by linarith
  have hypos : 0 < y := hpos.1
  have hupos : 0 < u := hpos.2
  have hdx_neg : u - x < 0 := by
    by_contra hnot
    have hdx_nonneg : 0 ≤ u - x := le_of_not_gt hnot
    by_cases hdy_nonneg : 0 ≤ v - y
    · have hxdx_nonneg : 0 ≤ x * (u - x) :=
        mul_nonneg (le_of_lt hxpos) hdx_nonneg
      have hydy_nonneg : 0 ≤ y * (v - y) :=
        mul_nonneg (le_of_lt hypos) hdy_nonneg
      have hxdx_zero : x * (u - x) = 0 := by nlinarith
      have hydy_zero : y * (v - y) = 0 := by nlinarith
      have hdx_zero : u - x = 0 := by
        rcases mul_eq_zero.mp hxdx_zero with hxzero | hdxzero
        · nlinarith
        · exact hdxzero
      have hdy_zero : v - y = 0 := by
        rcases mul_eq_zero.mp hydy_zero with hyzero | hdyzero
        · nlinarith
        · exact hdyzero
      nlinarith
    · have hdy_neg : v - y < 0 := lt_of_not_ge hdy_nonneg
      have hbeta_nonpos : -(u - x) * s + (v - y) * c ≤ 0 := by
        have hfirst : -(u - x) * s ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) hs0
        have hsecond : (v - y) * c ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (le_of_lt hdy_neg) hc0
        linarith
      linarith
  have hdy_pos : 0 < v - y := by
    by_contra hnot
    have hdy_nonpos : v - y ≤ 0 := le_of_not_gt hnot
    have hudx_neg : u * (u - x) < 0 :=
      mul_neg_of_pos_of_neg hupos hdx_neg
    have hvdy_nonpos : v * (v - y) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hvpos) hdy_nonpos
    nlinarith
  exact ⟨hdx_neg, hdy_pos⟩

/--
Auxiliary one-sided form of the scalar support inequality for the signed
right/upper adjacent branch.

The proof uses the local-separation lower bound to minimize in the second
coordinate once the first displacement coordinate is at most `1`.
-/
private lemma cornerSupport_lower_bound_of_first_le_one
    {c s X Y : ℝ}
    (hc0 : 0 < c) (hs0 : 0 ≤ s)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hX : 0 ≤ X) (hXle : X ≤ 1)
    (hsep : 1 ≤ X * s + Y * c) :
    1 ≤ ((1 + c + s) / 2) * (X + Y) - X * Y := by
  have hs_le_one : s ≤ 1 := by nlinarith [sq_nonneg c, sq_nonneg (s - 1)]
  have hHgeX : X ≤ (1 + c + s) / 2 := by nlinarith
  have hYlower : (1 - X * s) / c ≤ Y := by
    rw [div_le_iff₀ hc0]
    nlinarith
  have hfactor_nonneg : 0 ≤ (1 + c + s) / 2 - X := by linarith
  have hmul := mul_le_mul_of_nonneg_left hYlower hfactor_nonneg
  have hmin :
      1 ≤ ((1 + c + s) / 2) * (X + (1 - X * s) / c)
        - X * ((1 - X * s) / c) := by
    have hdisc : ((c - s) * (1 + c + s) - 2) ^ 2 ≤
        8 * s * (1 - c + s) := by
      nlinarith [sq_nonneg (c + s - 1), sq_nonneg (c - 1),
        sq_nonneg (s - 1), sq_nonneg (c - s)]
    have hquad :
        0 ≤ 2 * s * X ^ 2 + ((c - s) * (1 + c + s) - 2) * X
          + (1 - c + s) := by
      by_cases hs_eq : s = 0
      · subst s
        nlinarith [sq_nonneg (c - 1)]
      · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_eq)
        have hsq :
            0 ≤ (2 * (2 * s) * X + ((c - s) * (1 + c + s) - 2)) ^ 2 :=
          sq_nonneg _
        have hcert :
            0 ≤ 4 * (2 * s) *
              (2 * s * X ^ 2 + ((c - s) * (1 + c + s) - 2) * X
                + (1 - c + s)) := by
          nlinarith
        have hmulpos : 0 < 4 * (2 * s) := by positivity
        have hcert' :
            0 ≤ (2 * s * X ^ 2 + ((c - s) * (1 + c + s) - 2) * X
                + (1 - c + s)) * (4 * (2 * s)) := by
          simpa [mul_comm, mul_left_comm, mul_assoc] using hcert
        exact nonneg_of_mul_nonneg_left hcert' hmulpos
    field_simp [ne_of_gt hc0]
    nlinarith
  nlinarith

/--
Scalar support inequality for the signed right/upper adjacent branch.

If the displacement from the right square to the upper square is `(-X, Y)`,
has squared length at most `2`, and has local second-coordinate separation at
least `1` in a displayed orientation with `0 <= c, s`, then the determinant of
the two support-corner centers is already at least `1`.
-/
lemma rightUpper_cornerSupport_det_ge_one_of_localSep
    {c s X Y : ℝ}
    (hc0 : 0 ≤ c) (hs0 : 0 ≤ s)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hsep : 1 ≤ X * s + Y * c)
    (hd : X ^ 2 + Y ^ 2 ≤ 2) :
    1 ≤ ((1 + c + s) / 2) * (X + Y) - X * Y := by
  by_cases hXle : X ≤ 1
  · by_cases hc_eq : c = 0
    · subst c
      have hs_one : s = 1 := by nlinarith [sq_nonneg (s - 1)]
      subst s
      have hXge : 1 ≤ X := by simpa using hsep
      have hXeq : X = 1 := le_antisymm hXle hXge
      subst X
      nlinarith
    · have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc_eq)
      exact cornerSupport_lower_bound_of_first_le_one
        hc_pos hs0 hcircle hX hXle hsep
  · have hXgt : 1 < X := lt_of_not_ge hXle
    have hYle : Y ≤ 1 := by
      by_contra hnot
      have hYgt : 1 < Y := lt_of_not_ge hnot
      nlinarith
    by_cases hs_eq : s = 0
    · subst s
      have hc_one : c = 1 := by nlinarith [sq_nonneg (c - 1)]
      subst c
      have hYge : 1 ≤ Y := by simpa using hsep
      have hYeq : Y = 1 := le_antisymm hYle hYge
      subst Y
      nlinarith
    · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_eq)
      have hswap := cornerSupport_lower_bound_of_first_le_one
        (c := s) (s := c) (X := Y) (Y := X)
        hs_pos hc0 (by nlinarith) hY hYle (by nlinarith [hsep])
      nlinarith

/--
Scalar support inequality for the signed right/upper adjacent branch when the
positive separation is in the first local coordinate.

In the subcase where the upper square is not itself beyond the right support
line, determinant failure forces the displacement to have the form `(-X, Y)`;
this lemma is the corresponding support calculation.
-/
lemma rightUpper_cornerSupport_det_ge_one_of_firstLocalSep
    {c s X Y : ℝ}
    (hc0 : 0 ≤ c) (hs0 : 0 ≤ s)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hsep : 1 ≤ -X * c + Y * s)
    (hd : X ^ 2 + Y ^ 2 ≤ 2) :
    1 ≤ ((1 + c + s) / 2) * (X + Y) - X * Y := by
  have hs_pos : 0 < s := by
    by_contra hnot
    have hs_nonpos : s ≤ 0 := le_of_not_gt hnot
    have hs_eq : s = 0 := le_antisymm hs_nonpos hs0
    subst s
    nlinarith
  have hs_le_one : s ≤ 1 := by nlinarith [sq_nonneg c, sq_nonneg (s - 1)]
  have hYge : 1 ≤ Y := by
    have hYposprod : 1 ≤ Y * s := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hs_le_one hY]
  have hXle : X ≤ 1 := by
    by_contra hnot
    have hXgt : 1 < X := lt_of_not_ge hnot
    nlinarith
  have hYlower : (1 + X * c) / s ≤ Y := by
    rw [div_le_iff₀ hs_pos]
    nlinarith
  have hfactor_nonneg : 0 ≤ (1 + c + s) / 2 - X := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hYlower hfactor_nonneg
  have hmin :
      1 ≤ ((1 + c + s) / 2) * (X + (1 + X * c) / s)
        - X * ((1 + X * c) / s) := by
    have hF0 : 0 ≤ 1 + c - s := by nlinarith
    have hX01 : 0 ≤ 1 - X := by linarith
    have hrepr :
        (1 + c + s) * (s * X + (1 + X * c)) - 2 * X * (1 + X * c) - s * 2 =
          (1 - X) * (1 + c - s) + X * (2 * c * s) + 2 * c * X * (1 - X) := by
      nlinarith
    have hFnonneg :
        0 ≤ (1 + c + s) * (s * X + (1 + X * c))
          - 2 * X * (1 + X * c) - s * 2 := by
      rw [hrepr]
      positivity
    field_simp [ne_of_gt hs_pos]
    nlinarith
  nlinarith

/--
Positive local-separation determinant branch for the normalized right/upper
adjacent geometry.

The support hypotheses use the sharp displayed half-width `(c + s) / 2`.
Together with the full non-obtuse endpoint constraints and the compact
outside-center distance bound, a positive second local-coordinate separation
already forces the origin determinant to be at least `1`.
-/
lemma rightUpper_det_ge_one_of_localSep
    {c s x y u v : ℝ}
    (hc0 : 0 ≤ c) (hs0 : 0 ≤ s)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hx : (1 + c + s) / 2 ≤ x)
    (hv : (1 + c + s) / 2 ≤ v)
    (hBC : (u - x) ^ 2 + (v - y) ^ 2 ≤ 2)
    (hdot : 0 ≤ x * u + y * v)
    (hleft : x * (u - x) + y * (v - y) ≤ 0)
    (hright : 0 ≤ u * (u - x) + v * (v - y))
    (hbeta : 1 ≤ -(u - x) * s + (v - y) * c) :
    1 ≤ x * v - y * u := by
  have hcs_nonneg : 0 ≤ c + s := by positivity
  have hcs_sq_ge_one : 1 ≤ (c + s) ^ 2 := by
    nlinarith [mul_nonneg hc0 hs0]
  have hcs_ge_one : 1 ≤ c + s :=
    (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hcs_nonneg).1
      (by simpa using hcs_sq_ge_one)
  have hHge_one : 1 ≤ (1 + c + s) / 2 := by nlinarith
  have hx_one : 1 ≤ x := le_trans hHge_one hx
  have hv_one : 1 ≤ v := le_trans hHge_one hv
  by_contra hnot
  have hdet_lt : x * v - y * u < 1 := lt_of_not_ge hnot
  have hsigns := rightUpper_det_lt_one_forces_delta_signs_of_beta
    hc0 hs0 hx_one hv_one hdot hleft hright hbeta hdet_lt
  set X : ℝ := x - u
  set Y : ℝ := v - y
  have hX_nonneg : 0 ≤ X := by dsimp [X]; linarith
  have hY_nonneg : 0 ≤ Y := by dsimp [Y]; linarith
  have hsepXY : 1 ≤ X * s + Y * c := by
    dsimp [X, Y]
    convert hbeta using 1
    ring
  have hdXY : X ^ 2 + Y ^ 2 ≤ 2 := by
    dsimp [X, Y]
    nlinarith
  have hcorner : 1 ≤ ((1 + c + s) / 2) * (X + Y) - X * Y :=
    rightUpper_cornerSupport_det_ge_one_of_localSep
      hc0 hs0 hcircle hX_nonneg hY_nonneg hsepXY hdXY
  have hcorner_le_det :
      ((1 + c + s) / 2) * (X + Y) - X * Y ≤ x * v - y * u := by
    have hxpart : ((1 + c + s) / 2) * Y ≤ x * Y :=
      mul_le_mul_of_nonneg_right hx hY_nonneg
    have hvpart : ((1 + c + s) / 2) * X ≤ v * X :=
      mul_le_mul_of_nonneg_right hv hX_nonneg
    have hdet_expr : x * v - y * u = x * Y + v * X - X * Y := by
      dsimp [X, Y]
      ring
    rw [hdet_expr]
    nlinarith
  linarith

set_option maxHeartbeats 1000000 in
-- The discriminant-style `nlinarith` certificate in the `X <= 1` branch is large.
/--
Stronger scalar support inequality for the positive second local-coordinate
branch.

If the local separation reaches the right square's own displayed half-width
threshold `(1 + c + s) / 2`, then the upper-center support bound only has to
give `1 <= v`.  This is the scalar improvement needed when the separating axis
belongs to the larger of the two adjacent outside squares.
-/
lemma rightUpper_strongLocalSep_support_det_ge_one
    {c s X Y v : ℝ}
    (hc0 : 0 ≤ c) (hs0 : 0 ≤ s)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hv : 1 ≤ v)
    (hsep : (1 + c + s) / 2 ≤ X * s + Y * c)
    (hd : X ^ 2 + Y ^ 2 ≤ 2) :
    1 ≤ v * X + ((1 + c + s) / 2) * Y - X * Y := by
  let H : ℝ := (1 + c + s) / 2
  have hsepH : H ≤ X * s + Y * c := by simpa [H] using hsep
  change 1 ≤ v * X + H * Y - X * Y
  have hcs_nonneg : 0 ≤ c + s := by positivity
  have hcs_sq_ge_one : 1 ≤ (c + s) ^ 2 := by
    nlinarith [mul_nonneg hc0 hs0]
  have hcs_ge_one : 1 ≤ c + s :=
    (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hcs_nonneg).1
      (by simpa using hcs_sq_ge_one)
  have hHge_one : 1 ≤ H := by dsimp [H]; nlinarith
  by_cases hXle : X ≤ 1
  · have hHgeX : X ≤ H := by linarith
    by_cases hc_eq : c = 0
    · subst c
      have hs_one : s = 1 := by nlinarith [sq_nonneg (s - 1)]
      subst s
      have hXge : 1 ≤ X := by simpa [H] using hsepH
      have hXeq : X = 1 := le_antisymm hXle hXge
      subst X
      nlinarith
    · have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc_eq)
      have hYlower : (H - X * s) / c ≤ Y := by
        rw [div_le_iff₀ hc_pos]
        nlinarith
      have hfactor : 0 ≤ H - X := by linarith
      have hmul := mul_le_mul_of_nonneg_left hYlower hfactor
      have hdisc : (c - H * (s + 1)) ^ 2 ≤ 4 * s * (H ^ 2 - c) := by
        dsimp [H]
        nlinarith [sq_nonneg (c + s - 1), sq_nonneg (c - s),
          sq_nonneg (c - 1), sq_nonneg (s - 1), sq_nonneg (c * s)]
      have hquad : 0 ≤ s * X ^ 2 + (c - H * (s + 1)) * X + (H ^ 2 - c) := by
        by_cases hs_eq : s = 0
        · subst s
          dsimp [H]
          nlinarith [sq_nonneg (c - 1)]
        · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_eq)
          have hsq : 0 ≤ (2 * s * X + (c - H * (s + 1))) ^ 2 := sq_nonneg _
          have hcert :
              0 ≤ 4 * s * (s * X ^ 2 + (c - H * (s + 1)) * X + (H ^ 2 - c)) := by
            nlinarith
          have hcert' :
              0 ≤ (s * X ^ 2 + (c - H * (s + 1)) * X + (H ^ 2 - c)) * (4 * s) := by
            simpa [mul_comm, mul_left_comm, mul_assoc] using hcert
          exact nonneg_of_mul_nonneg_left hcert' (by positivity)
      have hbase : 1 ≤ X + (H - X) * ((H - X * s) / c) := by
        have hre : X + (H - X) * ((H - X * s) / c) =
            1 + (s * X ^ 2 + (c - H * (s + 1)) * X + (H ^ 2 - c)) / c := by
          field_simp [ne_of_gt hc_pos]
          ring
        rw [hre]
        have hdiv : 0 ≤ (s * X ^ 2 + (c - H * (s + 1)) * X + (H ^ 2 - c)) / c :=
          div_nonneg hquad (le_of_lt hc_pos)
        linarith
      have hmul' : X + (H - X) * ((H - X * s) / c) ≤ X + (H - X) * Y := by
        simpa [add_comm, add_left_comm, add_assoc] using add_le_add_left hmul X
      have hbaseY : 1 ≤ X + (H - X) * Y := le_trans hbase hmul'
      have hrewrite : v * X + H * Y - X * Y = X + (H - X) * Y + (v - 1) * X := by
        ring
      rw [hrewrite]
      exact le_trans hbaseY (le_add_of_nonneg_right (mul_nonneg (by linarith) hX))
  · have hXgt : 1 < X := lt_of_not_ge hXle
    have hYle : Y ≤ 1 := by
      by_contra hnot
      have hYgt : 1 < Y := lt_of_not_ge hnot
      nlinarith
    have hconv : 1 ≤ X + Y * (H - X) := by
      have h1Y_nonneg : 0 ≤ 1 - Y := by linarith
      have hterm1 : 1 - Y ≤ (1 - Y) * X := by
        simpa [mul_comm] using mul_le_mul_of_nonneg_left (le_of_lt hXgt) h1Y_nonneg
      have hterm2 : Y ≤ Y * H := by
        simpa [mul_comm] using mul_le_mul_of_nonneg_left hHge_one hY
      calc
        1 = (1 - Y) + Y := by ring
        _ ≤ (1 - Y) * X + Y * H := add_le_add hterm1 hterm2
        _ = X + Y * (H - X) := by ring
    have hrewrite : v * X + H * Y - X * Y = X + Y * (H - X) + (v - 1) * X := by
      ring
    rw [hrewrite]
    exact le_trans hconv (le_add_of_nonneg_right (mul_nonneg (by linarith) hX))

/--
Stronger scalar support inequality for the positive first local-coordinate
branch.

As in `rightUpper_strongLocalSep_support_det_ge_one`, the local separation is
measured against the right square's own support threshold.  The proof is
slightly simpler here: after reducing to the lower support value for `Y`, the
remaining quadratic is concave in `X`, so its endpoint lower bounds suffice.
-/
lemma rightUpper_strongFirstLocalSep_support_det_ge_one
    {c s X Y v : ℝ}
    (hc0 : 0 ≤ c) (hs0 : 0 ≤ s)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hv : 1 ≤ v)
    (hsep : (1 + c + s) / 2 ≤ -X * c + Y * s)
    (hd : X ^ 2 + Y ^ 2 ≤ 2) :
    1 ≤ v * X + ((1 + c + s) / 2) * Y - X * Y := by
  let H : ℝ := (1 + c + s) / 2
  have hsepH : H ≤ -X * c + Y * s := by simpa [H] using hsep
  change 1 ≤ v * X + H * Y - X * Y
  have hcs_nonneg : 0 ≤ c + s := by positivity
  have hcs_sq_ge_one : 1 ≤ (c + s) ^ 2 := by
    nlinarith [mul_nonneg hc0 hs0]
  have hcs_ge_one : 1 ≤ c + s :=
    (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hcs_nonneg).1
      (by simpa using hcs_sq_ge_one)
  have hHge_one : 1 ≤ H := by dsimp [H]; nlinarith
  have hHpos : 0 < H := by linarith
  by_cases hXle : X ≤ H
  · have hfactor : 0 ≤ H - X := by linarith
    by_cases hs_eq : s = 0
    · subst s
      have hc_one : c = 1 := by nlinarith [sq_nonneg (c - 1)]
      subst c
      dsimp [H] at hsepH
      nlinarith
    · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_eq)
      have hYlower : (H + X * c) / s ≤ Y := by
        rw [div_le_iff₀ hs_pos]
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left hYlower hfactor
      have hE0 : 0 ≤ H ^ 2 - s := by
        dsimp [H]
        nlinarith [hcircle, mul_nonneg hc0 hs0]
      have hEH : 0 ≤ s * (H - 1) := mul_nonneg hs0 (by linarith)
      have hE_nonneg :
          0 ≤ s * (X - 1) + (H - X) * (H + X * c) := by
        have hrepr :
            H * (s * (X - 1) + (H - X) * (H + X * c)) =
              (H - X) * (H ^ 2 - s) + X * (s * (H - 1)) +
                c * H * X * (H - X) := by
          ring
        have hprod :
            0 ≤ H * (s * (X - 1) + (H - X) * (H + X * c)) := by
          rw [hrepr]
          positivity
        exact nonneg_of_mul_nonneg_left (by simpa [mul_comm] using hprod) hHpos
      have hbase : 1 ≤ X + (H - X) * ((H + X * c) / s) := by
        have hdiff_nonneg :
            0 ≤ X + (H - X) * ((H + X * c) / s) - 1 := by
          have hre :
              X + (H - X) * ((H + X * c) / s) - 1 =
                (s * (X - 1) + (H - X) * (H + X * c)) / s := by
            field_simp [ne_of_gt hs_pos]
            ring
          rw [hre]
          exact div_nonneg hE_nonneg (le_of_lt hs_pos)
        linarith
      have hmul' :
          X + (H - X) * ((H + X * c) / s) ≤ X + (H - X) * Y := by
        simpa [add_comm, add_left_comm, add_assoc] using add_le_add_left hmul X
      have hbaseY : 1 ≤ X + (H - X) * Y := le_trans hbase hmul'
      have hrewrite :
          v * X + H * Y - X * Y = X + (H - X) * Y + (v - 1) * X := by
        ring
      rw [hrewrite]
      exact le_trans hbaseY (le_add_of_nonneg_right (mul_nonneg (by linarith) hX))
  · have hXgt : H < X := lt_of_not_ge hXle
    have hXgt_one : 1 < X := lt_of_le_of_lt hHge_one hXgt
    have hYle : Y ≤ 1 := by
      by_contra hnot
      have hYgt : 1 < Y := lt_of_not_ge hnot
      nlinarith
    have hconv : 1 ≤ X + Y * (H - X) := by
      have h1Y_nonneg : 0 ≤ 1 - Y := by linarith
      have hterm1 : 1 - Y ≤ (1 - Y) * X := by
        simpa [mul_comm] using mul_le_mul_of_nonneg_left (le_of_lt hXgt_one) h1Y_nonneg
      have hterm2 : Y ≤ Y * H := by
        simpa [mul_comm] using mul_le_mul_of_nonneg_left hHge_one hY
      calc
        1 = (1 - Y) + Y := by ring
        _ ≤ (1 - Y) * X + Y * H := add_le_add hterm1 hterm2
        _ = X + Y * (H - X) := by ring
    have hrewrite :
        v * X + H * Y - X * Y = X + Y * (H - X) + (v - 1) * X := by
      ring
    rw [hrewrite]
    exact le_trans hconv (le_add_of_nonneg_right (mul_nonneg (by linarith) hX))

/--
Positive local-separation determinant branch with the strengthened separation
threshold.  Compared with `rightUpper_det_ge_one_of_localSep`, the upper
coordinate only needs the basic side-support bound `1 <= v`.
-/
lemma rightUpper_det_ge_one_of_strongLocalSep
    {c s x y u v : ℝ}
    (hc0 : 0 ≤ c) (hs0 : 0 ≤ s)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hx : (1 + c + s) / 2 ≤ x)
    (hv : 1 ≤ v)
    (hBC : (u - x) ^ 2 + (v - y) ^ 2 ≤ 2)
    (hdot : 0 ≤ x * u + y * v)
    (hleft : x * (u - x) + y * (v - y) ≤ 0)
    (hright : 0 ≤ u * (u - x) + v * (v - y))
    (hsep : (1 + c + s) / 2 ≤ -(u - x) * s + (v - y) * c) :
    1 ≤ x * v - y * u := by
  by_contra hnot
  have hdet_lt : x * v - y * u < 1 := lt_of_not_ge hnot
  set X : ℝ := x - u
  set Y : ℝ := v - y
  have hcs_nonneg : 0 ≤ c + s := by positivity
  have hcs_sq_ge_one : 1 ≤ (c + s) ^ 2 := by
    nlinarith [mul_nonneg hc0 hs0]
  have hcs_ge_one : 1 ≤ c + s :=
    (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hcs_nonneg).1
      (by simpa using hcs_sq_ge_one)
  have hHge_one : 1 ≤ (1 + c + s) / 2 := by nlinarith
  have hx_one : 1 ≤ x := le_trans hHge_one hx
  have hsep_one : 1 ≤ -(u - x) * s + (v - y) * c := le_trans hHge_one hsep
  have hsigns := rightUpper_det_lt_one_forces_delta_signs_of_beta
    hc0 hs0 hx_one hv hdot hleft hright hsep_one hdet_lt
  have hX_nonneg : 0 ≤ X := by dsimp [X]; linarith
  have hY_nonneg : 0 ≤ Y := by dsimp [Y]; linarith
  have hsepXY : (1 + c + s) / 2 ≤ X * s + Y * c := by
    dsimp [X, Y]
    convert hsep using 1
    ring
  have hdXY : X ^ 2 + Y ^ 2 ≤ 2 := by
    dsimp [X, Y]
    nlinarith
  have hcorner : 1 ≤ v * X + ((1 + c + s) / 2) * Y - X * Y :=
    rightUpper_strongLocalSep_support_det_ge_one
      hc0 hs0 hcircle hX_nonneg hY_nonneg hv hsepXY hdXY
  have hcorner_le_det :
      v * X + ((1 + c + s) / 2) * Y - X * Y ≤ x * v - y * u := by
    have hxpart : ((1 + c + s) / 2) * Y ≤ x * Y :=
      mul_le_mul_of_nonneg_right hx hY_nonneg
    have hdet_expr : x * v - y * u = x * Y + v * X - X * Y := by
      dsimp [X, Y]
      ring
    rw [hdet_expr]
    nlinarith
  linarith

private lemma half_add_half_sum_ge_one_of_nonneg_circle
    {c s : ℝ} (hc0 : 0 ≤ c) (hs0 : 0 ≤ s)
    (hcircle : c ^ 2 + s ^ 2 = 1) :
    1 ≤ ((1 : ℝ) + c + s) / 2 := by
  have hcs_nonneg : 0 ≤ c + s := by positivity
  have hcs_sq_ge_one : 1 ≤ (c + s) ^ 2 := by
    nlinarith [mul_nonneg hc0 hs0]
  have hcs_ge_one : 1 ≤ c + s :=
    (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hcs_nonneg).1
      (by simpa using hcs_sq_ge_one)
  nlinarith

/--
Scalar determinant support estimate for a northeast-pointing separating normal.

If determinant failure has already forced the displacement from the right square
to the upper square to be `(-X, Y)` with `X, Y >= 0`, then any unit separator
with nonnegative coordinates gives enough vertical separation by itself.  The
only support input used is that two unit squares have total projected half-width
at least `1` in every unit direction.
-/
private lemma rightUpper_support_det_ge_one_of_northeast_unitSeparator
    {c s p q a b X Y : ℝ}
    (hc0 : 0 ≤ c) (hs0 : 0 ≤ s)
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hcircle' : p ^ 2 + q ^ 2 = 1)
    (hunit : a ^ 2 + b ^ 2 = 1)
    (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hsep :
      (|a * c + b * s| + |-(a * s) + b * c|) / 2
          + (|a * p + b * q| + |-(a * q) + b * p|) / 2
        ≤ -a * X + b * Y)
    (hd : X ^ 2 + Y ^ 2 ≤ 2) :
    1 ≤ ((1 + p + q) / 2) * X + ((1 + c + s) / 2) * Y - X * Y := by
  let H : ℝ := ((1 : ℝ) + c + s) / 2
  let K : ℝ := ((1 : ℝ) + p + q) / 2
  have hHge_one : 1 ≤ H := by
    simpa [H] using half_add_half_sum_ge_one_of_nonneg_circle hc0 hs0 hcircle
  have hKge_one : 1 ≤ K := by
    simpa [K] using half_add_half_sum_ge_one_of_nonneg_circle hp0 hq0 hcircle'
  have hsupport_ge :
      1 ≤
        (|a * c + b * s| + |-(a * s) + b * c|) / 2
          + (|a * p + b * q| + |-(a * q) + b * p|) / 2 :=
    linearFunctional_halfWidth_sum_ge_one_of_unitDirection
      (a := a) (b := b) (c₁ := c) (s₁ := s) (c₂ := p) (s₂ := q)
      hunit hcircle hcircle'
  have hlin : 1 ≤ -a * X + b * Y := le_trans hsupport_ge hsep
  have hb_le_one : b ≤ 1 := by
    have hb_sq_le : b ^ 2 ≤ 1 := by nlinarith [sq_nonneg a]
    exact (sq_le_sq₀ hb0 (by norm_num : (0 : ℝ) ≤ 1)).1 (by simpa using hb_sq_le)
  have hneg_part : -a * X ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha0) hX
  have hY_ge_one : 1 ≤ Y := by
    have hbY_ge_one : 1 ≤ b * Y := by nlinarith
    have hbY_le_Y : b * Y ≤ Y := by
      simpa [one_mul] using mul_le_mul_of_nonneg_right hb_le_one hY
    exact le_trans hbY_ge_one hbY_le_Y
  have hX_le_one : X ≤ 1 := by
    have hYsq_ge_one : 1 ≤ Y ^ 2 := by
      have hsq := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hY).2 hY_ge_one
      simpa using hsq
    have hXsq_le_one : X ^ 2 ≤ 1 := by nlinarith
    exact (sq_le_sq₀ hX (by norm_num : (0 : ℝ) ≤ 1)).1 (by simpa using hXsq_le_one)
  change 1 ≤ K * X + H * Y - X * Y
  have hbase : 1 ≤ X + Y - X * Y := by
    have hprod : 0 ≤ (1 - X) * (Y - 1) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hKextra : 0 ≤ (K - 1) * X := mul_nonneg (by linarith) hX
  have hHextra : 0 ≤ (H - 1) * Y := mul_nonneg (by linarith) hY
  have hrewrite :
      K * X + H * Y - X * Y =
        (X + Y - X * Y) + (K - 1) * X + (H - 1) * Y := by
    ring
  rw [hrewrite]
  nlinarith

/--
Scalar determinant support estimate for a southwest-pointing separating normal.

This is the horizontal analogue of
`rightUpper_support_det_ge_one_of_northeast_unitSeparator`.
-/
private lemma rightUpper_support_det_ge_one_of_southwest_unitSeparator
    {c s p q a b X Y : ℝ}
    (hc0 : 0 ≤ c) (hs0 : 0 ≤ s)
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hcircle' : p ^ 2 + q ^ 2 = 1)
    (hunit : a ^ 2 + b ^ 2 = 1)
    (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (ha0 : a ≤ 0) (hb0 : b ≤ 0)
    (hsep :
      (|a * c + b * s| + |-(a * s) + b * c|) / 2
          + (|a * p + b * q| + |-(a * q) + b * p|) / 2
        ≤ -a * X + b * Y)
    (hd : X ^ 2 + Y ^ 2 ≤ 2) :
    1 ≤ ((1 + p + q) / 2) * X + ((1 + c + s) / 2) * Y - X * Y := by
  let H : ℝ := ((1 : ℝ) + c + s) / 2
  let K : ℝ := ((1 : ℝ) + p + q) / 2
  have hHge_one : 1 ≤ H := by
    simpa [H] using half_add_half_sum_ge_one_of_nonneg_circle hc0 hs0 hcircle
  have hKge_one : 1 ≤ K := by
    simpa [K] using half_add_half_sum_ge_one_of_nonneg_circle hp0 hq0 hcircle'
  have hsupport_ge :
      1 ≤
        (|a * c + b * s| + |-(a * s) + b * c|) / 2
          + (|a * p + b * q| + |-(a * q) + b * p|) / 2 :=
    linearFunctional_halfWidth_sum_ge_one_of_unitDirection
      (a := a) (b := b) (c₁ := c) (s₁ := s) (c₂ := p) (s₂ := q)
      hunit hcircle hcircle'
  have hlin : 1 ≤ -a * X + b * Y := le_trans hsupport_ge hsep
  have hnega_nonneg : 0 ≤ -a := by linarith
  have hnega_le_one : -a ≤ 1 := by
    have ha_sq_le : (-a) ^ 2 ≤ 1 := by nlinarith [sq_nonneg b]
    exact (sq_le_sq₀ hnega_nonneg (by norm_num : (0 : ℝ) ≤ 1)).1
      (by simpa using ha_sq_le)
  have hb_part : b * Y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb0 hY
  have hX_ge_one : 1 ≤ X := by
    have haX_ge_one : 1 ≤ (-a) * X := by nlinarith
    have haX_le_X : (-a) * X ≤ X := by
      simpa [one_mul] using mul_le_mul_of_nonneg_right hnega_le_one hX
    exact le_trans haX_ge_one haX_le_X
  have hY_le_one : Y ≤ 1 := by
    have hXsq_ge_one : 1 ≤ X ^ 2 := by
      have hsq := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hX).2 hX_ge_one
      simpa using hsq
    have hYsq_le_one : Y ^ 2 ≤ 1 := by nlinarith
    exact (sq_le_sq₀ hY (by norm_num : (0 : ℝ) ≤ 1)).1 (by simpa using hYsq_le_one)
  change 1 ≤ K * X + H * Y - X * Y
  have hbase : 1 ≤ X + Y - X * Y := by
    have hprod : 0 ≤ (X - 1) * (1 - Y) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hKextra : 0 ≤ (K - 1) * X := mul_nonneg (by linarith) hX
  have hHextra : 0 ≤ (H - 1) * Y := mul_nonneg (by linarith) hY
  have hrewrite :
      K * X + H * Y - X * Y =
        (X + Y - X * Y) + (K - 1) * X + (H - 1) * Y := by
    ring
  rw [hrewrite]
  nlinarith

/--
Positive first-local-coordinate branch for the normalized right/upper adjacent
geometry.

This branch has to be stated as a squared determinant estimate: the signed
determinant can be negative in this case, but its absolute value is still at
least `1`.
-/
lemma rightUpper_det_sq_ge_one_of_firstLocalSep
    {c s x y u v : ℝ}
    (hc0 : 0 ≤ c) (hs0 : 0 ≤ s)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hx : (1 + c + s) / 2 ≤ x)
    (hv : (1 + c + s) / 2 ≤ v)
    (hBC : (u - x) ^ 2 + (v - y) ^ 2 ≤ 2)
    (hleft : x * (u - x) + y * (v - y) ≤ 0)
    (hright : 0 ≤ u * (u - x) + v * (v - y))
    (halpha : 1 ≤ (u - x) * c + (v - y) * s) :
    1 ≤ (x * v - y * u) ^ 2 := by
  have hcs_nonneg : 0 ≤ c + s := by positivity
  have hcs_sq_ge_one : 1 ≤ (c + s) ^ 2 := by
    nlinarith [mul_nonneg hc0 hs0]
  have hcs_ge_one : 1 ≤ c + s :=
    (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hcs_nonneg).1
      (by simpa using hcs_sq_ge_one)
  have hHge_one : 1 ≤ (1 + c + s) / 2 := by nlinarith
  have hx_one : 1 ≤ x := le_trans hHge_one hx
  have hBCge : 1 ≤ (u - x) ^ 2 + (v - y) ^ 2 := by
    have hperp_nonneg : 0 ≤ (-(u - x) * s + (v - y) * c) ^ 2 := sq_nonneg _
    have halpha_nonneg : 0 ≤ (u - x) * c + (v - y) * s := by linarith
    have halpha_sq : 1 ≤ ((u - x) * c + (v - y) * s) ^ 2 :=
      by
        have hsq := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) halpha_nonneg).2 halpha
        simpa using hsq
    have hsum :
        ((u - x) * c + (v - y) * s) ^ 2
          + (-(u - x) * s + (v - y) * c) ^ 2 =
            (u - x) ^ 2 + (v - y) ^ 2 := by
      nlinarith
    nlinarith
  by_cases hu : 1 ≤ u
  · have hBdot : 0 ≤ x * (x - u) + y * (y - v) := by nlinarith
    exact sameSide_right_det_sq_ge_one hx_one hu hBCge hBdot hright
  · have hu_lt : u < 1 := lt_of_not_ge hu
    set X : ℝ := x - u
    set Y : ℝ := v - y
    have hX_nonneg : 0 ≤ X := by dsimp [X]; linarith
    have hY_nonneg : 0 ≤ Y := by
      dsimp [Y]
      by_contra hnot
      have hY_neg : v - y < 0 := lt_of_not_ge hnot
      have hsep_nonpos : (u - x) * c + (v - y) * s ≤ 0 := by
        have hdx_nonpos : u - x ≤ 0 := by linarith
        have hfirst : (u - x) * c ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hdx_nonpos hc0
        have hsecond : (v - y) * s ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (le_of_lt hY_neg) hs0
        linarith
      linarith
    have hsepXY : 1 ≤ -X * c + Y * s := by
      dsimp [X, Y]
      simpa using halpha
    have hdXY : X ^ 2 + Y ^ 2 ≤ 2 := by
      dsimp [X, Y]
      nlinarith
    have hcorner : 1 ≤ ((1 + c + s) / 2) * (X + Y) - X * Y :=
      rightUpper_cornerSupport_det_ge_one_of_firstLocalSep
        hc0 hs0 hcircle hX_nonneg hY_nonneg hsepXY hdXY
    have hcorner_le_det :
        ((1 + c + s) / 2) * (X + Y) - X * Y ≤ x * v - y * u := by
      have hxpart : ((1 + c + s) / 2) * Y ≤ x * Y :=
        mul_le_mul_of_nonneg_right hx hY_nonneg
      have hvpart : ((1 + c + s) / 2) * X ≤ v * X :=
        mul_le_mul_of_nonneg_right hv hX_nonneg
      have hdet_expr : x * v - y * u = x * Y + v * X - X * Y := by
        dsimp [X, Y]
        ring
      rw [hdet_expr]
      nlinarith
    have hdet_ge : 1 ≤ x * v - y * u := by linarith
    have hdet_nonneg : 0 ≤ x * v - y * u := by linarith
    have hsq := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hdet_nonneg).2 hdet_ge
    simpa using hsq

/--
Positive first-local-coordinate branch with the strengthened separation
threshold.

The signed determinant may still be negative in the same-right-side subcase, so
the conclusion is stated in squared determinant form.
-/
lemma rightUpper_det_sq_ge_one_of_strongFirstLocalSep
    {c s x y u v : ℝ}
    (hc0 : 0 ≤ c) (hs0 : 0 ≤ s)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hx : (1 + c + s) / 2 ≤ x)
    (hv : 1 ≤ v)
    (hBC : (u - x) ^ 2 + (v - y) ^ 2 ≤ 2)
    (hleft : x * (u - x) + y * (v - y) ≤ 0)
    (hright : 0 ≤ u * (u - x) + v * (v - y))
    (halpha : (1 + c + s) / 2 ≤ (u - x) * c + (v - y) * s) :
    1 ≤ (x * v - y * u) ^ 2 := by
  have hcs_nonneg : 0 ≤ c + s := by positivity
  have hcs_sq_ge_one : 1 ≤ (c + s) ^ 2 := by
    nlinarith [mul_nonneg hc0 hs0]
  have hcs_ge_one : 1 ≤ c + s :=
    (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hcs_nonneg).1
      (by simpa using hcs_sq_ge_one)
  have hHge_one : 1 ≤ (1 + c + s) / 2 := by nlinarith
  have hx_one : 1 ≤ x := le_trans hHge_one hx
  have halpha_one : 1 ≤ (u - x) * c + (v - y) * s :=
    le_trans hHge_one halpha
  have hBCge : 1 ≤ (u - x) ^ 2 + (v - y) ^ 2 := by
    have hperp_nonneg : 0 ≤ (-(u - x) * s + (v - y) * c) ^ 2 := sq_nonneg _
    have halpha_nonneg : 0 ≤ (u - x) * c + (v - y) * s := by linarith
    have halpha_sq : 1 ≤ ((u - x) * c + (v - y) * s) ^ 2 := by
      have hsq := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) halpha_nonneg).2
        halpha_one
      simpa using hsq
    have hsum :
        ((u - x) * c + (v - y) * s) ^ 2
          + (-(u - x) * s + (v - y) * c) ^ 2 =
            (u - x) ^ 2 + (v - y) ^ 2 := by
      nlinarith
    nlinarith
  by_cases hu : 1 ≤ u
  · have hBdot : 0 ≤ x * (x - u) + y * (y - v) := by nlinarith
    exact sameSide_right_det_sq_ge_one hx_one hu hBCge hBdot hright
  · have hu_lt : u < 1 := lt_of_not_ge hu
    set X : ℝ := x - u
    set Y : ℝ := v - y
    have hX_nonneg : 0 ≤ X := by dsimp [X]; linarith
    have hY_nonneg : 0 ≤ Y := by
      dsimp [Y]
      by_contra hnot
      have hY_neg : v - y < 0 := lt_of_not_ge hnot
      have hsep_nonpos : (u - x) * c + (v - y) * s ≤ 0 := by
        have hdx_nonpos : u - x ≤ 0 := by linarith
        have hfirst : (u - x) * c ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hdx_nonpos hc0
        have hsecond : (v - y) * s ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (le_of_lt hY_neg) hs0
        linarith
      nlinarith
    have hsepXY : (1 + c + s) / 2 ≤ -X * c + Y * s := by
      dsimp [X, Y]
      simpa using halpha
    have hdXY : X ^ 2 + Y ^ 2 ≤ 2 := by
      dsimp [X, Y]
      nlinarith
    have hcorner : 1 ≤ v * X + ((1 + c + s) / 2) * Y - X * Y :=
      rightUpper_strongFirstLocalSep_support_det_ge_one
        hc0 hs0 hcircle hX_nonneg hY_nonneg hv hsepXY hdXY
    have hcorner_le_det :
        v * X + ((1 + c + s) / 2) * Y - X * Y ≤ x * v - y * u := by
      have hxpart : ((1 + c + s) / 2) * Y ≤ x * Y :=
        mul_le_mul_of_nonneg_right hx hY_nonneg
      have hdet_expr : x * v - y * u = x * Y + v * X - X * Y := by
        dsimp [X, Y]
        ring
      rw [hdet_expr]
      nlinarith
    have hdet_ge : 1 ≤ x * v - y * u := by linarith
    have hdet_nonneg : 0 ≤ x * v - y * u := by linarith
    have hsq := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hdet_nonneg).2 hdet_ge
    simpa using hsq

/--
Negative second-local-coordinate branch for the normalized right/upper
adjacent geometry.

This branch is naturally an absolute-determinant estimate.  If the upper
center is also to the right, the same-right-side determinant lemma applies; if
not, the negative local separation forces the right center to lie above the
upper supporting line, reducing to the same-above-side case after swapping
coordinates.
-/
lemma rightUpper_det_sq_ge_one_of_negSecondLocalSep
    {c s x y u v : ℝ}
    (hc0 : 0 ≤ c) (hs0 : 0 ≤ s)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hx : (1 + c + s) / 2 ≤ x)
    (hv : (1 + c + s) / 2 ≤ v)
    (hleft : x * (u - x) + y * (v - y) ≤ 0)
    (hright : 0 ≤ u * (u - x) + v * (v - y))
    (hbeta_neg : 1 ≤ (u - x) * s - (v - y) * c) :
    1 ≤ (x * v - y * u) ^ 2 := by
  have hcs_nonneg : 0 ≤ c + s := by positivity
  have hcs_sq_ge_one : 1 ≤ (c + s) ^ 2 := by
    nlinarith [mul_nonneg hc0 hs0]
  have hcs_ge_one : 1 ≤ c + s :=
    (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hcs_nonneg).1
      (by simpa using hcs_sq_ge_one)
  have hHge_one : 1 ≤ (1 + c + s) / 2 := by nlinarith
  have hx_one : 1 ≤ x := le_trans hHge_one hx
  have hv_one : 1 ≤ v := le_trans hHge_one hv
  have hBCge : 1 ≤ (u - x) ^ 2 + (v - y) ^ 2 := by
    have hbeta_nonneg : 0 ≤ (u - x) * s - (v - y) * c := by linarith
    have hbeta_sq : 1 ≤ ((u - x) * s - (v - y) * c) ^ 2 := by
      have hsq := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hbeta_nonneg).2
        hbeta_neg
      simpa using hsq
    have halpha_sq_nonneg : 0 ≤ ((u - x) * c + (v - y) * s) ^ 2 :=
      sq_nonneg _
    have hsum :
        ((u - x) * s - (v - y) * c) ^ 2
          + ((u - x) * c + (v - y) * s) ^ 2 =
            (u - x) ^ 2 + (v - y) ^ 2 := by
      nlinarith
    nlinarith
  by_cases hu : 1 ≤ u
  · have hBdot : 0 ≤ x * (x - u) + y * (y - v) := by nlinarith
    exact sameSide_right_det_sq_ge_one hx_one hu hBCge hBdot hright
  · have hu_lt : u < 1 := lt_of_not_ge hu
    have hc_pos : 0 < c := by
      by_contra hnot
      have hc_nonpos : c ≤ 0 := le_of_not_gt hnot
      have hc_eq : c = 0 := le_antisymm hc_nonpos hc0
      subst c
      nlinarith
    have hc_le_one : c ≤ 1 := by nlinarith [sq_nonneg s, sq_nonneg (c - 1)]
    have hdx_s_nonpos : (u - x) * s ≤ 0 := by
      have hdx_nonpos : u - x ≤ 0 := by linarith
      exact mul_nonpos_of_nonpos_of_nonneg hdx_nonpos hs0
    have hyv_c_ge : 1 ≤ (y - v) * c := by nlinarith
    have hyv_nonneg : 0 ≤ y - v := by nlinarith
    have hyv_ge : 1 ≤ y - v := by
      nlinarith [mul_le_mul_of_nonneg_left hc_le_one hyv_nonneg]
    have hy_one : 1 ≤ y := by nlinarith
    have hBdot_swap : 0 ≤ y * (y - v) + x * (x - u) := by nlinarith
    have hright_swap : 0 ≤ v * (v - y) + u * (u - x) := by nlinarith
    have hBCge_swap : 1 ≤ (v - y) ^ 2 + (u - x) ^ 2 := by nlinarith
    have hsq := sameSide_right_det_sq_ge_one
      (x := y) (y := x) (u := v) (v := u)
      hy_one hv_one hBCge_swap hBdot_swap hright_swap
    have hrewrite : y * u - x * v = -(x * v - y * u) := by ring
    rw [hrewrite] at hsq
    nlinarith

/--
Negative second-local-coordinate branch with the strengthened separation
threshold.

Once the local separation reaches the right square's own support threshold,
the upper support hypothesis only needs to give `1 <= v`.
-/
lemma rightUpper_det_sq_ge_one_of_strongNegSecondLocalSep
    {c s x y u v : ℝ}
    (hc0 : 0 ≤ c) (hs0 : 0 ≤ s)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hx : (1 + c + s) / 2 ≤ x)
    (hv : 1 ≤ v)
    (hleft : x * (u - x) + y * (v - y) ≤ 0)
    (hright : 0 ≤ u * (u - x) + v * (v - y))
    (hbeta_neg : (1 + c + s) / 2 ≤ (u - x) * s - (v - y) * c) :
    1 ≤ (x * v - y * u) ^ 2 := by
  have hcs_nonneg : 0 ≤ c + s := by positivity
  have hcs_sq_ge_one : 1 ≤ (c + s) ^ 2 := by
    nlinarith [mul_nonneg hc0 hs0]
  have hcs_ge_one : 1 ≤ c + s :=
    (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hcs_nonneg).1
      (by simpa using hcs_sq_ge_one)
  have hHge_one : 1 ≤ (1 + c + s) / 2 := by nlinarith
  have hx_one : 1 ≤ x := le_trans hHge_one hx
  have hbeta_one : 1 ≤ (u - x) * s - (v - y) * c :=
    le_trans hHge_one hbeta_neg
  have hBCge : 1 ≤ (u - x) ^ 2 + (v - y) ^ 2 := by
    have hbeta_nonneg : 0 ≤ (u - x) * s - (v - y) * c := by linarith
    have hbeta_sq : 1 ≤ ((u - x) * s - (v - y) * c) ^ 2 := by
      have hsq := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hbeta_nonneg).2
        hbeta_one
      simpa using hsq
    have halpha_sq_nonneg : 0 ≤ ((u - x) * c + (v - y) * s) ^ 2 :=
      sq_nonneg _
    have hsum :
        ((u - x) * s - (v - y) * c) ^ 2
          + ((u - x) * c + (v - y) * s) ^ 2 =
            (u - x) ^ 2 + (v - y) ^ 2 := by
      nlinarith
    nlinarith
  by_cases hu : 1 ≤ u
  · have hBdot : 0 ≤ x * (x - u) + y * (y - v) := by nlinarith
    exact sameSide_right_det_sq_ge_one hx_one hu hBCge hBdot hright
  · have hu_lt : u < 1 := lt_of_not_ge hu
    have hc_pos : 0 < c := by
      by_contra hnot
      have hc_nonpos : c ≤ 0 := le_of_not_gt hnot
      have hc_eq : c = 0 := le_antisymm hc_nonpos hc0
      subst c
      nlinarith
    have hc_le_one : c ≤ 1 := by nlinarith [sq_nonneg s, sq_nonneg (c - 1)]
    have hdx_s_nonpos : (u - x) * s ≤ 0 := by
      have hdx_nonpos : u - x ≤ 0 := by linarith
      exact mul_nonpos_of_nonpos_of_nonneg hdx_nonpos hs0
    have hyv_c_ge : 1 ≤ (y - v) * c := by nlinarith
    have hyv_nonneg : 0 ≤ y - v := by nlinarith
    have hyv_ge : 1 ≤ y - v := by
      nlinarith [mul_le_mul_of_nonneg_left hc_le_one hyv_nonneg]
    have hy_one : 1 ≤ y := by nlinarith
    have hBdot_swap : 0 ≤ y * (y - v) + x * (x - u) := by nlinarith
    have hright_swap : 0 ≤ v * (v - y) + u * (u - x) := by nlinarith
    have hBCge_swap : 1 ≤ (v - y) ^ 2 + (u - x) ^ 2 := by nlinarith
    have hsq := sameSide_right_det_sq_ge_one
      (x := y) (y := x) (u := v) (v := u)
      hy_one hv hBCge_swap hBdot_swap hright_swap
    have hrewrite : y * u - x * v = -(x * v - y * u) := by ring
    rw [hrewrite] at hsq
    rw [neg_sq] at hsq
    exact hsq

private lemma localLinear_sq_le_norm_sq
    {c s X Y : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1) :
    (X * c + Y * s) ^ 2 ≤ X ^ 2 + Y ^ 2 := by
  have hidentity :
      X ^ 2 + Y ^ 2 - (X * c + Y * s) ^ 2 =
        (X * s - Y * c) ^ 2 := by
    calc
      X ^ 2 + Y ^ 2 - (X * c + Y * s) ^ 2
          = (X ^ 2 + Y ^ 2) * (c ^ 2 + s ^ 2) - (X * c + Y * s) ^ 2 := by
            rw [hcircle]
            ring
      _ = (X * s - Y * c) ^ 2 := by ring
  have hsub_nonneg : 0 ≤ X ^ 2 + Y ^ 2 - (X * c + Y * s) ^ 2 := by
    rw [hidentity]
    exact sq_nonneg _
  exact sub_nonneg.mp hsub_nonneg

private lemma one_le_norm_sq_of_one_le_localLinear_sq
    {c s X Y : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hsep_sq : 1 ≤ (X * c + Y * s) ^ 2) :
    1 ≤ X ^ 2 + Y ^ 2 :=
  le_trans hsep_sq (localLinear_sq_le_norm_sq (c := c) (s := s)
    (X := X) (Y := Y) hcircle)

private lemma nonneg_le_sq_sum_of_one_le_sq_sum
    {X Y : ℝ}
    (hX : 0 ≤ X) (hL : 1 ≤ X ^ 2 + Y ^ 2) :
    X ≤ X ^ 2 + Y ^ 2 := by
  by_cases hXle_one : X ≤ 1
  · exact le_trans hXle_one hL
  · have hX_ge_one : 1 ≤ X := le_of_lt (lt_of_not_ge hXle_one)
    have hX_le_Xsq : X ≤ X ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hX_ge_one hX
      calc
        X = X * 1 := by ring
        _ ≤ X * X := hmul
        _ = X ^ 2 := by ring
    exact le_trans hX_le_Xsq (le_add_of_nonneg_right (sq_nonneg Y))

private lemma real_nonneg_of_one_le {a : ℝ} (h : 1 ≤ a) : 0 ≤ a := by
  linarith

private lemma real_one_le_sq_of_one_le {a : ℝ} (h : 1 ≤ a) : 1 ≤ a ^ 2 := by
  have hm : 0 ≤ a - 1 := by linarith
  have hp : 0 ≤ a + 1 := by linarith
  have hprod : 0 ≤ (a - 1) * (a + 1) := mul_nonneg hm hp
  have hdiff : a ^ 2 - 1 = (a - 1) * (a + 1) := by ring
  have hdiff_nonneg : 0 ≤ a ^ 2 - 1 := by
    rw [hdiff]
    exact hprod
  exact sub_nonneg.mp hdiff_nonneg

private lemma nonneg_le_mul_sq_sum_of_one_le_sq_sum
    {X Y v : ℝ}
    (hX : 0 ≤ X) (hv : 1 ≤ v) (hL : 1 ≤ X ^ 2 + Y ^ 2) :
    X ≤ v * (X ^ 2 + Y ^ 2) := by
  have hX_le_L : X ≤ X ^ 2 + Y ^ 2 :=
    nonneg_le_sq_sum_of_one_le_sq_sum (X := X) (Y := Y) hX hL
  have hL_nonneg : 0 ≤ X ^ 2 + Y ^ 2 := real_nonneg_of_one_le hL
  have hL_le_vL : X ^ 2 + Y ^ 2 ≤ v * (X ^ 2 + Y ^ 2) := by
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hv hL_nonneg
  exact le_trans hX_le_L hL_le_vL

private lemma real_le_sub_of_add_le {a b c : ℝ} (h : a + c ≤ b) :
    a ≤ b - c := by
  linarith

private lemma real_xXY_le_sqY_sub_vYsq_of_xX_add_vY_le_sq
    {x X v Y : ℝ}
    (h : x * X + v * Y ≤ X ^ 2) (hY : 0 ≤ Y) :
    x * X * Y ≤ X ^ 2 * Y - v * Y ^ 2 := by
  have hxX_le : x * X ≤ X ^ 2 - v * Y :=
    real_le_sub_of_add_le h
  calc
    x * X * Y ≤ (X ^ 2 - v * Y) * Y :=
      mul_le_mul_of_nonneg_right hxX_le hY
    _ = X ^ 2 * Y - v * Y ^ 2 := by ring

private lemma localDet_ge_one_of_pos_pos
    {X Y x v D : ℝ}
    (hX_pos : 0 < X) (hY_nonneg : 0 ≤ Y) (hv : 1 ≤ v)
    (hL_ge_one : 1 ≤ X ^ 2 + Y ^ 2)
    (hrightXY : x * X + v * Y ≤ X ^ 2)
    (hDexpr : D = v * X - x * Y + X * Y) :
    1 ≤ D := by
  have hmulY' : x * X * Y ≤ X ^ 2 * Y - v * Y ^ 2 :=
    real_xXY_le_sqY_sub_vYsq_of_xX_add_vY_le_sq hrightXY hY_nonneg
  have hDX_ge_vL : v * (X ^ 2 + Y ^ 2) ≤ D * X := by
    have hdiff :
        D * X - v * (X ^ 2 + Y ^ 2) =
          (X ^ 2 * Y - v * Y ^ 2) - x * X * Y := by
      rw [hDexpr]
      ring
    have hdiff_nonneg : 0 ≤ D * X - v * (X ^ 2 + Y ^ 2) := by
      rw [hdiff]
      exact sub_nonneg.mpr hmulY'
    exact sub_nonneg.mp hdiff_nonneg
  have hvL_ge_X : X ≤ v * (X ^ 2 + Y ^ 2) :=
    nonneg_le_mul_sq_sum_of_one_le_sq_sum
      (X := X) (Y := Y) (v := v) (le_of_lt hX_pos) hv hL_ge_one
  have hDX_ge_X : X ≤ D * X := le_trans hvL_ge_X hDX_ge_vL
  have hmul : (1 : ℝ) * X ≤ D * X := by
    simpa only [one_mul] using hDX_ge_X
  exact le_of_mul_le_mul_right hmul hX_pos

/--
Negative first-local-coordinate branch with the strengthened separation
threshold.

This is the remaining signed scalar branch needed for the support-threshold
adjacent-side estimates.  Unlike the unstrengthened version below, it cannot be
obtained just by swapping coordinates in the positive first-coordinate branch:
after the swap that would require the upper center at the full displayed
half-width.  The direct proof instead splits by the signs of the local
displacement coordinates.
-/
lemma rightUpper_det_sq_ge_one_of_strongNegFirstLocalSep
    {c s x y u v : ℝ}
    (hc0 : 0 ≤ c) (hs0 : 0 ≤ s)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hx : (1 + c + s) / 2 ≤ x)
    (hv : 1 ≤ v)
    (hBC : (u - x) ^ 2 + (v - y) ^ 2 ≤ 2)
    (_hleft : x * (u - x) + y * (v - y) ≤ 0)
    (hright : 0 ≤ u * (u - x) + v * (v - y))
    (halpha_neg : (1 + c + s) / 2 ≤ -((u - x) * c + (v - y) * s)) :
    1 ≤ (x * v - y * u) ^ 2 := by
  let H : ℝ := (1 + c + s) / 2
  set X : ℝ := x - u
  set Y : ℝ := y - v
  let D : ℝ := x * v - y * u
  have hD_def : D = x * v - y * u := rfl
  have hsepXY : H ≤ X * c + Y * s := by
    dsimp [H, X, Y]
    convert halpha_neg using 1
    ring
  have hdXY : X ^ 2 + Y ^ 2 ≤ 2 := by
    dsimp [X, Y]
    nlinarith
  have hDexpr : D = v * X - x * Y + X * Y := by
    dsimp [D, X, Y]
    ring
  have hcs_nonneg : 0 ≤ c + s := by positivity
  have hcs_sq_ge_one : 1 ≤ (c + s) ^ 2 := by
    nlinarith [mul_nonneg hc0 hs0]
  have hcs_ge_one : 1 ≤ c + s :=
    (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hcs_nonneg).1
      (by simpa using hcs_sq_ge_one)
  have hHge_one : 1 ≤ H := by dsimp [H]; nlinarith
  have hHpos : 0 < H := by linarith
  have hx_one : 1 ≤ x := le_trans hHge_one hx
  by_cases hX_nonpos : X ≤ 0
  · have hs_pos : 0 < s := by
      by_contra hnot
      have hs_nonpos : s ≤ 0 := le_of_not_gt hnot
      have hs_eq : s = 0 := le_antisymm hs_nonpos hs0
      subst s
      have hXc_nonpos : X * c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hX_nonpos hc0
      dsimp [H] at hsepXY
      nlinarith
    have hXc_nonpos : X * c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hX_nonpos hc0
    have hYs_ge : H ≤ Y * s := by nlinarith
    have hY_nonneg : 0 ≤ Y := by nlinarith
    have hYlower : H / s ≤ Y := by
      rw [div_le_iff₀ hs_pos]
      nlinarith
    have hHsq_ge_s : s ≤ H ^ 2 := by
      dsimp [H]
      nlinarith [hcircle, mul_nonneg hc0 hs0]
    have hHsq_div_ge_one : 1 ≤ H ^ 2 / s := by
      rw [le_div_iff₀ hs_pos]
      simpa [one_mul] using hHsq_ge_s
    have hHY_ge : H ^ 2 / s ≤ H * Y := by
      have hmul := mul_le_mul_of_nonneg_left hYlower (le_of_lt hHpos)
      have hrewrite : H * (H / s) = H ^ 2 / s := by ring
      simpa [hrewrite] using hmul
    have hHY_le_xY : H * Y ≤ x * Y :=
      mul_le_mul_of_nonneg_right hx hY_nonneg
    have hxY_ge_one : 1 ≤ x * Y := by linarith
    have hy_nonneg : 0 ≤ v + Y := by linarith
    have hXy_nonpos : X * (v + Y) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hX_nonpos hy_nonneg
    have hD_le_neg_one : D ≤ -1 := by
      have hDalt : D = X * (v + Y) - x * Y := by
        dsimp [D, X, Y]
        ring
      rw [hDalt]
      nlinarith
    have hnegD_ge : 1 ≤ -D := by linarith
    have hnegD_nonneg : 0 ≤ -D := by linarith
    have hsq := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hnegD_nonneg).2 hnegD_ge
    have hDsq : (-D) ^ 2 = D ^ 2 := by ring
    rw [hDsq] at hsq
    simpa [D] using hsq
  · have hX_nonneg : 0 ≤ X := le_of_lt (lt_of_not_ge hX_nonpos)
    by_cases hY_nonpos : Y ≤ 0
    · have hc_le_one : c ≤ 1 := by nlinarith [sq_nonneg s, sq_nonneg (c - 1)]
      have hXc_le_X : X * c ≤ X := by
        have h := mul_le_mul_of_nonneg_left hc_le_one hX_nonneg
        simpa [mul_comm] using h
      have hYs_nonpos : Y * s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hY_nonpos hs0
      have hX_ge_H : H ≤ X := by nlinarith only [hsepXY, hXc_le_X, hYs_nonpos]
      have hX_one : 1 ≤ X := le_trans hHge_one hX_ge_H
      have hnegY_nonneg : 0 ≤ -Y := neg_nonneg.mpr hY_nonpos
      have hnegY_le_one : -Y ≤ 1 := by
        have hXsq_ge_one : 1 ≤ X ^ 2 :=
          by
            have hsq := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hX_nonneg).2 hX_one
            simpa using hsq
        have hsq : (-Y) ^ 2 ≤ (1 : ℝ) ^ 2 := by
          nlinarith only [hdXY, hXsq_ge_one]
        exact (sq_le_sq₀ hnegY_nonneg (by norm_num : (0 : ℝ) ≤ 1)).1 hsq
      have hconv : 1 ≤ X + (x - X) * (-Y) := by
        have hone_minus : 0 ≤ 1 - (-Y) := by linarith
        have htermX : 1 - (-Y) ≤ X * (1 - (-Y)) := by
          simpa [mul_comm] using mul_le_mul_of_nonneg_left hX_one hone_minus
        have htermx : -Y ≤ x * (-Y) := by
          simpa [mul_comm] using mul_le_mul_of_nonneg_left hx_one hnegY_nonneg
        calc
          1 = (1 - (-Y)) + (-Y) := by ring
          _ ≤ X * (1 - (-Y)) + x * (-Y) := add_le_add htermX htermx
          _ = X + (x - X) * (-Y) := by ring
      have hD_ge_one : 1 ≤ D := by
        have hrewrite : D = X + (x - X) * (-Y) + (v - 1) * X := by
          dsimp [D, X, Y]
          ring
        rw [hrewrite]
        have hv_minus : 0 ≤ v - 1 := sub_nonneg.mpr hv
        have htail : 0 ≤ (v - 1) * X := mul_nonneg hv_minus hX_nonneg
        exact le_trans hconv (le_add_of_nonneg_right htail)
      have hD_nonneg : 0 ≤ D := le_trans (by norm_num : (0 : ℝ) ≤ 1) hD_ge_one
      have hsq := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hD_nonneg).2 hD_ge_one
      simpa [D] using hsq
    · have hY_pos : 0 < Y := lt_of_not_ge hY_nonpos
      have hright_eq :
          u * (u - x) + v * (v - y) = X ^ 2 - x * X - v * Y := by
        dsimp [X, Y]
        ring
      have hright_raw : 0 ≤ X ^ 2 - x * X - v * Y := by
        simpa [hright_eq] using hright
      have hrightXY : x * X + v * Y ≤ X ^ 2 := by linarith
      have hX_pos : 0 < X := by
        by_contra hnot
        have hX_nonpos' : X ≤ 0 := le_of_not_gt hnot
        have hX_eq : X = 0 := le_antisymm hX_nonpos' hX_nonneg
        have hvY_nonpos : v * Y ≤ 0 := by
          have htmp := hrightXY
          rw [hX_eq] at htmp
          simpa using htmp
        have hv_pos : 0 < v := by linarith
        have hvY_pos : 0 < v * Y := mul_pos hv_pos hY_pos
        exact (not_lt_of_ge hvY_nonpos hvY_pos).elim
      have hsep_one : 1 ≤ X * c + Y * s := le_trans hHge_one hsepXY
      have hsep_nonneg : 0 ≤ X * c + Y * s :=
        le_trans (by norm_num : (0 : ℝ) ≤ 1) hsep_one
      have hsep_sq : 1 ≤ (X * c + Y * s) ^ 2 := by
        have hsq :=
          (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hsep_nonneg).2 hsep_one
        simpa using hsq
      have hL_ge_one : 1 ≤ X ^ 2 + Y ^ 2 :=
        one_le_norm_sq_of_one_le_localLinear_sq (c := c) (s := s)
          (X := X) (Y := Y) hcircle hsep_sq
      have hD_ge_one : 1 ≤ D :=
        localDet_ge_one_of_pos_pos (X := X) (Y := Y) (x := x) (v := v) (D := D)
          hX_pos (le_of_lt hY_pos) hv hL_ge_one hrightXY hDexpr
      have hsq : 1 ≤ D ^ 2 := real_one_le_sq_of_one_le hD_ge_one
      rw [← hD_def]
      exact hsq

/--
Negative first-local-coordinate branch for the normalized right/upper adjacent
geometry.

This is the coordinate-swap symmetry of
`rightUpper_det_sq_ge_one_of_firstLocalSep`.
-/
lemma rightUpper_det_sq_ge_one_of_negFirstLocalSep
    {c s x y u v : ℝ}
    (hc0 : 0 ≤ c) (hs0 : 0 ≤ s)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hx : (1 + c + s) / 2 ≤ x)
    (hv : (1 + c + s) / 2 ≤ v)
    (hBC : (u - x) ^ 2 + (v - y) ^ 2 ≤ 2)
    (hleft : x * (u - x) + y * (v - y) ≤ 0)
    (hright : 0 ≤ u * (u - x) + v * (v - y))
    (halpha_neg : 1 ≤ -((u - x) * c + (v - y) * s)) :
    1 ≤ (x * v - y * u) ^ 2 := by
  have hx_swap : (1 + s + c) / 2 ≤ v := by nlinarith
  have hv_swap : (1 + s + c) / 2 ≤ x := by nlinarith
  have hswap := rightUpper_det_sq_ge_one_of_firstLocalSep
    (c := s) (s := c) (x := v) (y := u) (u := y) (v := x)
    hs0 hc0 (by nlinarith) hx_swap hv_swap
    (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
  have hdet_eq : v * x - u * y = x * v - y * u := by ring
  rwa [hdet_eq] at hswap

/--
Point-level right/upper determinant-failure positivity step.
-/
lemma adjacentRightAbove_det_lt_one_forces_positive_cross
    {B C : Point} {cB sB cC sC : ℝ}
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hdet : B.1 * C.2 - B.2 * C.1 < 1) :
    0 < B.2 ∧ 0 < C.1 := by
  have hx : 1 ≤ B.1 :=
    center_firstCoord_ge_one_of_openUnitSquare_right_of_axisAligned
      (q := B) (c := cB) (s := sB) hcircleB hB_right
  have hv : 1 ≤ C.2 :=
    center_secondCoord_ge_one_of_openUnitSquare_above_of_axisAligned
      (q := C) (c := cC) (s := sC) hcircleC hC_above
  have hdotcoord : 0 ≤ B.1 * C.1 + B.2 * C.2 := by
    simpa [dotAt] using hdot
  exact rightUpper_det_lt_one_forces_positive_cross
    (x := B.1) (y := B.2) (u := C.1) (v := C.2)
    hx hv hdotcoord hdet

/--
Point-level right/upper determinant-failure capacity step.

In the actual adjacent-side hypotheses, determinant failure forces the same
strict disk-capacity inequality for the right coordinate of `B` and the upper
coordinate of `C`.
-/
lemma adjacentRightAbove_det_lt_one_forces_capacity
    {B C : Point} {cB sB cC sC : ℝ}
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hdet : B.1 * C.2 - B.2 * C.1 < 1) :
    (B.1 * C.2 - 1) ^ 2 < (2 - B.1 ^ 2) * (2 - C.2 ^ 2) := by
  have hx : 1 ≤ B.1 :=
    center_firstCoord_ge_one_of_openUnitSquare_right_of_axisAligned
      (q := B) (c := cB) (s := sB) hcircleB hB_right
  have hv : 1 ≤ C.2 :=
    center_secondCoord_ge_one_of_openUnitSquare_above_of_axisAligned
      (q := C) (c := cC) (s := sC) hcircleC hC_above
  have hBcoord : B.1 ^ 2 + B.2 ^ 2 < 2 := by
    simpa [sqDistance] using hBsmall
  have hCcoord : C.1 ^ 2 + C.2 ^ 2 < 2 := by
    simpa [sqDistance] using hCsmall
  have hdotcoord : 0 ≤ B.1 * C.1 + B.2 * C.2 := by
    simpa [dotAt] using hdot
  exact rightUpper_det_lt_one_forces_capacity
    (x := B.1) (y := B.2) (u := C.1) (v := C.2)
    hx hv hBcoord hCcoord hdotcoord hdet

/--
Point-level compact right/upper sign step.

If the center triangle determinant is below `1`, the compact distance bounds
from the origin force the displacement from the right-side center to the
upper-side center to point up and left.  No local separating-axis hypothesis is
needed for this sign conclusion.
-/
lemma adjacentRightAbove_det_lt_one_forces_delta_signs
    {B C : Point} {cB sB cC sC : ℝ}
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hdet : B.1 * C.2 - B.2 * C.1 < 1) :
    C.1 - B.1 < 0 ∧ 0 < C.2 - B.2 := by
  have hx : 1 ≤ B.1 :=
    center_firstCoord_ge_one_of_openUnitSquare_right_of_axisAligned
      (q := B) (c := cB) (s := sB) hcircleB hB_right
  have hv : 1 ≤ C.2 :=
    center_secondCoord_ge_one_of_openUnitSquare_above_of_axisAligned
      (q := C) (c := cC) (s := sC) hcircleC hC_above
  have hBcoord : B.1 ^ 2 + B.2 ^ 2 < 2 := by
    simpa [sqDistance] using hBsmall
  have hCcoord : C.1 ^ 2 + C.2 ^ 2 < 2 := by
    simpa [sqDistance] using hCsmall
  have hdotcoord : 0 ≤ B.1 * C.1 + B.2 * C.2 := by
    simpa [dotAt] using hdot
  exact rightUpper_det_lt_one_forces_delta_signs
    (x := B.1) (y := B.2) (u := C.1) (v := C.2)
    hx hv hBcoord hCcoord hdotcoord hdet

/--
In the compact right/upper branch, any unit separating direction satisfying the
support-function inequality cannot point southeast if the determinant is below
`1`.

The reason is geometric: determinant failure forces the displacement from the
right square's center to the upper square's center to point up-left, while the
left side of the support inequality is strictly positive.
-/
lemma adjacentRightAbove_unitSeparator_not_southeast_of_det_lt_one
    {B C : Point} {cB sB cC sC a b : ℝ}
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hdet : B.1 * C.2 - B.2 * C.1 < 1)
    (hunit : a ^ 2 + b ^ 2 = 1)
    (hsep :
      (|a * cB + b * sB| + |-(a * sB) + b * cB|) / 2
          + (|a * cC + b * sC| + |-(a * sC) + b * cC|) / 2
        ≤ a * (C.1 - B.1) + b * (C.2 - B.2)) :
    ¬ (0 ≤ a ∧ b ≤ 0) := by
  intro hquad
  have hsigns :=
    adjacentRightAbove_det_lt_one_forces_delta_signs
      hcircleB hcircleC hB_right hC_above hBsmall hCsmall hdot hdet
  have hleft_pos :
      0 <
        (|a * cB + b * sB| + |-(a * sB) + b * cB|) / 2
          + (|a * cC + b * sC| + |-(a * sC) + b * cC|) / 2 :=
    linearFunctional_halfWidth_sum_pos_of_unitDirection hunit hcircleB hcircleC
  have hrhs_pos : 0 < a * (C.1 - B.1) + b * (C.2 - B.2) :=
    lt_of_lt_of_le hleft_pos hsep
  have hfirst_nonpos : a * (C.1 - B.1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hquad.1 (le_of_lt hsigns.1)
  have hsecond_nonpos : b * (C.2 - B.2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hquad.2 (le_of_lt hsigns.2)
  linarith

/--
Disjointness supplies a unit separating direction in the compact right/upper
branch, and determinant failure forces every such supplied direction to avoid
the southeast closed quadrant.
-/
theorem exists_unitSeparator_not_southeast_of_adjacentRightAbove_det_lt_one
    {B C : Point} {cB sB cC sC : ℝ}
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hBC : Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC))
    (hdet : B.1 * C.2 - B.2 * C.1 < 1) :
    ∃ a b : ℝ,
      a ^ 2 + b ^ 2 = 1 ∧
      (|a * cB + b * sB| + |-(a * sB) + b * cB|) / 2
          + (|a * cC + b * sC| + |-(a * sC) + b * cC|) / 2
        ≤ a * (C.1 - B.1) + b * (C.2 - B.2) ∧
      ¬ (0 ≤ a ∧ b ≤ 0) := by
  obtain ⟨a, b, hunit, hsep⟩ :=
    exists_unitDirection_halfWidth_sum_le_center_projection_of_disjoint_openUnitSquare
      hcircleB hcircleC hBC
  exact ⟨a, b, hunit, hsep,
    adjacentRightAbove_unitSeparator_not_southeast_of_det_lt_one
      hcircleB hcircleC hB_right hC_above hBsmall hCsmall hdot hdet hunit hsep⟩

/--
If a separating normal in the compact right/upper adjacent branch points
northeast, then it already forces the determinant bound.

This uses only the universal `>= 1` lower bound for the total projected
half-width of two unit squares.  Thus, under determinant failure, a supplied
separator cannot point northeast.
-/
lemma adjacentRightAbove_det_ge_one_of_northeast_unitSeparator
    {B C : Point} {cB sB cC sC a b : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : 0 ≤ sB)
    (hcC0 : 0 ≤ cC) (hsC0 : 0 ≤ sC)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hunit : a ^ 2 + b ^ 2 = 1)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hsep :
      (|a * cB + b * sB| + |-(a * sB) + b * cB|) / 2
          + (|a * cC + b * sC| + |-(a * sC) + b * cC|) / 2
        ≤ a * (C.1 - B.1) + b * (C.2 - B.2)) :
    1 ≤ B.1 * C.2 - B.2 * C.1 := by
  by_contra hnot
  have hdet : B.1 * C.2 - B.2 * C.1 < 1 := lt_of_not_ge hnot
  have hsigns :=
    adjacentRightAbove_det_lt_one_forces_delta_signs
      hcircleB hcircleC hB_right hC_above hBsmall hCsmall hdot hdet
  set X : ℝ := B.1 - C.1
  set Y : ℝ := C.2 - B.2
  have hX : 0 ≤ X := by dsimp [X]; linarith
  have hY : 0 ≤ Y := by dsimp [Y]; linarith
  have hsepXY :
      (|a * cB + b * sB| + |-(a * sB) + b * cB|) / 2
          + (|a * cC + b * sC| + |-(a * sC) + b * cC|) / 2
        ≤ -a * X + b * Y := by
    dsimp [X, Y]
    convert hsep using 1
    ring
  have hdXY : X ^ 2 + Y ^ 2 ≤ 2 := by
    have hBCle : sqDistance B C ≤ 2 := le_of_lt hBCsmall
    have hBCcoord : (C.1 - B.1) ^ 2 + (C.2 - B.2) ^ 2 ≤ 2 := by
      simpa [sqDistance] using hBCle
    have hsq_eq : (B.1 - C.1) ^ 2 = (C.1 - B.1) ^ 2 := by ring
    dsimp [X, Y]
    nlinarith
  have hcorner :
      1 ≤ ((1 + cC + sC) / 2) * X + ((1 + cB + sB) / 2) * Y - X * Y :=
    rightUpper_support_det_ge_one_of_northeast_unitSeparator
      hcB0 hsB0 hcC0 hsC0 hcircleB hcircleC hunit hX hY ha0 hb0 hsepXY hdXY
  have hx : ((1 : ℝ) + cB + sB) / 2 ≤ B.1 :=
    center_firstCoord_ge_half_add_half_sum_of_openUnitSquare_right
      (q := B) (c := cB) (s := sB) hcircleB hB_right
  have hv : ((1 : ℝ) + cC + sC) / 2 ≤ C.2 :=
    center_secondCoord_ge_half_add_half_sum_of_openUnitSquare_above
      (q := C) (c := cC) (s := sC) hcircleC hC_above
  have hcorner_le_det :
      ((1 + cC + sC) / 2) * X + ((1 + cB + sB) / 2) * Y - X * Y
        ≤ B.1 * C.2 - B.2 * C.1 := by
    have hxpart : ((1 + cB + sB) / 2) * Y ≤ B.1 * Y :=
      mul_le_mul_of_nonneg_right hx hY
    have hvpart : ((1 + cC + sC) / 2) * X ≤ C.2 * X :=
      mul_le_mul_of_nonneg_right hv hX
    have hdet_expr :
        B.1 * C.2 - B.2 * C.1 = C.2 * X + B.1 * Y - X * Y := by
      dsimp [X, Y]
      ring
    rw [hdet_expr]
    have hsum :
        ((1 + cC + sC) / 2) * X + ((1 + cB + sB) / 2) * Y
          ≤ C.2 * X + B.1 * Y := add_le_add hvpart hxpart
    exact sub_le_sub_right hsum (X * Y)
  linarith

/--
If a separating normal in the compact right/upper adjacent branch points
southwest, then it already forces the determinant bound.
-/
lemma adjacentRightAbove_det_ge_one_of_southwest_unitSeparator
    {B C : Point} {cB sB cC sC a b : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : 0 ≤ sB)
    (hcC0 : 0 ≤ cC) (hsC0 : 0 ≤ sC)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hunit : a ^ 2 + b ^ 2 = 1)
    (ha0 : a ≤ 0) (hb0 : b ≤ 0)
    (hsep :
      (|a * cB + b * sB| + |-(a * sB) + b * cB|) / 2
          + (|a * cC + b * sC| + |-(a * sC) + b * cC|) / 2
        ≤ a * (C.1 - B.1) + b * (C.2 - B.2)) :
    1 ≤ B.1 * C.2 - B.2 * C.1 := by
  by_contra hnot
  have hdet : B.1 * C.2 - B.2 * C.1 < 1 := lt_of_not_ge hnot
  have hsigns :=
    adjacentRightAbove_det_lt_one_forces_delta_signs
      hcircleB hcircleC hB_right hC_above hBsmall hCsmall hdot hdet
  set X : ℝ := B.1 - C.1
  set Y : ℝ := C.2 - B.2
  have hX : 0 ≤ X := by dsimp [X]; linarith
  have hY : 0 ≤ Y := by dsimp [Y]; linarith
  have hsepXY :
      (|a * cB + b * sB| + |-(a * sB) + b * cB|) / 2
          + (|a * cC + b * sC| + |-(a * sC) + b * cC|) / 2
        ≤ -a * X + b * Y := by
    dsimp [X, Y]
    convert hsep using 1
    ring
  have hdXY : X ^ 2 + Y ^ 2 ≤ 2 := by
    have hBCle : sqDistance B C ≤ 2 := le_of_lt hBCsmall
    have hBCcoord : (C.1 - B.1) ^ 2 + (C.2 - B.2) ^ 2 ≤ 2 := by
      simpa [sqDistance] using hBCle
    have hsq_eq : (B.1 - C.1) ^ 2 = (C.1 - B.1) ^ 2 := by ring
    dsimp [X, Y]
    nlinarith
  have hcorner :
      1 ≤ ((1 + cC + sC) / 2) * X + ((1 + cB + sB) / 2) * Y - X * Y :=
    rightUpper_support_det_ge_one_of_southwest_unitSeparator
      hcB0 hsB0 hcC0 hsC0 hcircleB hcircleC hunit hX hY ha0 hb0 hsepXY hdXY
  have hx : ((1 : ℝ) + cB + sB) / 2 ≤ B.1 :=
    center_firstCoord_ge_half_add_half_sum_of_openUnitSquare_right
      (q := B) (c := cB) (s := sB) hcircleB hB_right
  have hv : ((1 : ℝ) + cC + sC) / 2 ≤ C.2 :=
    center_secondCoord_ge_half_add_half_sum_of_openUnitSquare_above
      (q := C) (c := cC) (s := sC) hcircleC hC_above
  have hcorner_le_det :
      ((1 + cC + sC) / 2) * X + ((1 + cB + sB) / 2) * Y - X * Y
        ≤ B.1 * C.2 - B.2 * C.1 := by
    have hxpart : ((1 + cB + sB) / 2) * Y ≤ B.1 * Y :=
      mul_le_mul_of_nonneg_right hx hY
    have hvpart : ((1 + cC + sC) / 2) * X ≤ C.2 * X :=
      mul_le_mul_of_nonneg_right hv hX
    have hdet_expr :
        B.1 * C.2 - B.2 * C.1 = C.2 * X + B.1 * Y - X * Y := by
      dsimp [X, Y]
      ring
    rw [hdet_expr]
    have hsum :
        ((1 + cC + sC) / 2) * X + ((1 + cB + sB) / 2) * Y
          ≤ C.2 * X + B.1 * Y := add_le_add hvpart hxpart
    exact sub_le_sub_right hsum (X * Y)
  linarith

/--
In the compact right/upper branch, finite-axis separation along the right
square's positive displayed first axis already forces the signed determinant
bound.

This is the northeast unit-separator case specialized to the natural
relative-orientation threshold for the right square's first displayed axis.
-/
lemma adjacentRightAbove_det_ge_one_of_rightOrientation_relativeFirstSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : 0 ≤ sB)
    (hcC0 : 0 ≤ cC) (hsC0 : 0 ≤ sC)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hsep :
      ((1 : ℝ) + |cC * cB + sC * sB| + |-(cC * sB) + sC * cB|) / 2 ≤
        (C.1 - B.1) * cB + (C.2 - B.2) * sB) :
    1 ≤ B.1 * C.2 - B.2 * C.1 := by
  have hunit : cB ^ 2 + sB ^ 2 = 1 := hcircleB
  have hsupport :
      (|cB * cB + sB * sB| + |-(cB * sB) + sB * cB|) / 2
          + (|cB * cC + sB * sC| + |-(cB * sC) + sB * cC|) / 2
        ≤ cB * (C.1 - B.1) + sB * (C.2 - B.2) := by
    have hself₁ : cB * cB + sB * sB = 1 := by nlinarith [hcircleB]
    have hself₂ : -(cB * sB) + sB * cB = 0 := by ring
    have hother₁ : cB * cC + sB * sC = cC * cB + sC * sB := by ring
    have hother₂ : -(cB * sC) + sB * cC = - (-(cC * sB) + sC * cB) := by ring
    have hrhs :
        cB * (C.1 - B.1) + sB * (C.2 - B.2) =
          (C.1 - B.1) * cB + (C.2 - B.2) * sB := by ring
    rw [hself₁, hself₂, hother₁, hother₂, abs_one, abs_zero, abs_neg, hrhs]
    nlinarith [hsep]
  exact adjacentRightAbove_det_ge_one_of_northeast_unitSeparator
    (B := B) (C := C) (cB := cB) (sB := sB) (cC := cC) (sC := sC)
    (a := cB) (b := sB)
    hcB0 hsB0 hcC0 hsC0 hcircleB hcircleC hB_right hC_above
    hBsmall hCsmall hBCsmall hdot hunit hcB0 hsB0 hsupport

/--
Triangle-area form of
`adjacentRightAbove_det_ge_one_of_rightOrientation_relativeFirstSep`.
-/
lemma adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_relativeFirstSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : 0 ≤ sB)
    (hcC0 : 0 ≤ cC) (hsC0 : 0 ≤ sC)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hsep :
      ((1 : ℝ) + |cC * cB + sC * sB| + |-(cC * sB) + sC * cB|) / 2 ≤
        (C.1 - B.1) * cB + (C.2 - B.2) * sB) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  have hdet :
      1 ≤ B.1 * C.2 - B.2 * C.1 :=
    adjacentRightAbove_det_ge_one_of_rightOrientation_relativeFirstSep
      hcB0 hsB0 hcC0 hsC0 hcircleB hcircleC hB_right hC_above
      hBsmall hCsmall hBCsmall hdot hsep
  unfold triangleArea twiceTriangleArea signedTwiceTriangleArea
  have hdet_nonneg : 0 ≤ B.1 * C.2 - B.2 * C.1 := by linarith
  norm_num
  rw [abs_of_nonneg hdet_nonneg]
  linarith

/--
In the compact right/upper branch, finite-axis separation along the right
square's negative displayed first axis already forces the signed determinant
bound.

This is the southwest unit-separator case specialized to the natural
relative-orientation threshold for the right square's first displayed axis.
-/
lemma adjacentRightAbove_det_ge_one_of_rightOrientation_relativeNegFirstSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : 0 ≤ sB)
    (hcC0 : 0 ≤ cC) (hsC0 : 0 ≤ sC)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hsep :
      ((1 : ℝ) + |cC * cB + sC * sB| + |-(cC * sB) + sC * cB|) / 2 ≤
        -((C.1 - B.1) * cB + (C.2 - B.2) * sB)) :
    1 ≤ B.1 * C.2 - B.2 * C.1 := by
  have hunit : (-cB) ^ 2 + (-sB) ^ 2 = 1 := by nlinarith [hcircleB]
  have hsupport :
      (|(-cB) * cB + (-sB) * sB| + |-((-cB) * sB) + (-sB) * cB|) / 2
          + (|(-cB) * cC + (-sB) * sC| + |-((-cB) * sC) + (-sB) * cC|) / 2
        ≤ (-cB) * (C.1 - B.1) + (-sB) * (C.2 - B.2) := by
    have hself₁ : (-cB) * cB + (-sB) * sB = -1 := by nlinarith [hcircleB]
    have hself₂ : -((-cB) * sB) + (-sB) * cB = 0 := by ring
    have hother₁ : (-cB) * cC + (-sB) * sC = - (cC * cB + sC * sB) := by ring
    have hother₂ :
        -((-cB) * sC) + (-sB) * cC = -(cC * sB) + sC * cB := by ring
    have hrhs :
        (-cB) * (C.1 - B.1) + (-sB) * (C.2 - B.2) =
          -((C.1 - B.1) * cB + (C.2 - B.2) * sB) := by ring
    rw [hself₁, hself₂, hother₁, hother₂, hrhs]
    simp only [abs_neg, abs_zero, abs_one]
    nlinarith [hsep]
  exact adjacentRightAbove_det_ge_one_of_southwest_unitSeparator
    (B := B) (C := C) (cB := cB) (sB := sB) (cC := cC) (sC := sC)
    (a := -cB) (b := -sB)
    hcB0 hsB0 hcC0 hsC0 hcircleB hcircleC hB_right hC_above
    hBsmall hCsmall hBCsmall hdot hunit (by linarith) (by linarith) hsupport

/--
Triangle-area form of
`adjacentRightAbove_det_ge_one_of_rightOrientation_relativeNegFirstSep`.
-/
lemma adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_relativeNegFirstSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : 0 ≤ sB)
    (hcC0 : 0 ≤ cC) (hsC0 : 0 ≤ sC)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hsep :
      ((1 : ℝ) + |cC * cB + sC * sB| + |-(cC * sB) + sC * cB|) / 2 ≤
        -((C.1 - B.1) * cB + (C.2 - B.2) * sB)) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  have hdet :
      1 ≤ B.1 * C.2 - B.2 * C.1 :=
    adjacentRightAbove_det_ge_one_of_rightOrientation_relativeNegFirstSep
      hcB0 hsB0 hcC0 hsC0 hcircleB hcircleC hB_right hC_above
      hBsmall hCsmall hBCsmall hdot hsep
  unfold triangleArea twiceTriangleArea signedTwiceTriangleArea
  have hdet_nonneg : 0 ≤ B.1 * C.2 - B.2 * C.1 := by linarith
  norm_num
  rw [abs_of_nonneg hdet_nonneg]
  linarith

/--
In the compact right/upper branch, finite-axis separation along the upper
square's positive displayed first axis already forces the signed determinant
bound.

This is the southwest unit-separator case specialized to the natural
relative-orientation threshold for the upper square's first displayed axis.
-/
lemma adjacentRightAbove_det_ge_one_of_upperOrientation_relativeFirstSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : 0 ≤ sB)
    (hcC0 : 0 ≤ cC) (hsC0 : 0 ≤ sC)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hsep :
      ((1 : ℝ) + |cB * cC + sB * sC| + |-(cB * sC) + sB * cC|) / 2 ≤
        (B.1 - C.1) * cC + (B.2 - C.2) * sC) :
    1 ≤ B.1 * C.2 - B.2 * C.1 := by
  have hunit : (-cC) ^ 2 + (-sC) ^ 2 = 1 := by nlinarith [hcircleC]
  have hsupport :
      (|(-cC) * cB + (-sC) * sB| + |-((-cC) * sB) + (-sC) * cB|) / 2
          + (|(-cC) * cC + (-sC) * sC| + |-((-cC) * sC) + (-sC) * cC|) / 2
        ≤ (-cC) * (C.1 - B.1) + (-sC) * (C.2 - B.2) := by
    have hself₁ : (-cC) * cC + (-sC) * sC = -1 := by nlinarith [hcircleC]
    have hself₂ : -((-cC) * sC) + (-sC) * cC = 0 := by ring
    have hother₁ : (-cC) * cB + (-sC) * sB = - (cB * cC + sB * sC) := by ring
    have hother₂ :
        -((-cC) * sB) + (-sC) * cB = -(cB * sC) + sB * cC := by ring
    have hrhs :
        (-cC) * (C.1 - B.1) + (-sC) * (C.2 - B.2) =
          (B.1 - C.1) * cC + (B.2 - C.2) * sC := by ring
    rw [hself₁, hself₂, hother₁, hother₂, hrhs]
    simp only [abs_neg, abs_zero, abs_one]
    nlinarith [hsep]
  exact adjacentRightAbove_det_ge_one_of_southwest_unitSeparator
    (B := B) (C := C) (cB := cB) (sB := sB) (cC := cC) (sC := sC)
    (a := -cC) (b := -sC)
    hcB0 hsB0 hcC0 hsC0 hcircleB hcircleC hB_right hC_above
    hBsmall hCsmall hBCsmall hdot hunit (by linarith) (by linarith) hsupport

/--
Triangle-area form of
`adjacentRightAbove_det_ge_one_of_upperOrientation_relativeFirstSep`.
-/
lemma adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_relativeFirstSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : 0 ≤ sB)
    (hcC0 : 0 ≤ cC) (hsC0 : 0 ≤ sC)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hsep :
      ((1 : ℝ) + |cB * cC + sB * sC| + |-(cB * sC) + sB * cC|) / 2 ≤
        (B.1 - C.1) * cC + (B.2 - C.2) * sC) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  have hdet :
      1 ≤ B.1 * C.2 - B.2 * C.1 :=
    adjacentRightAbove_det_ge_one_of_upperOrientation_relativeFirstSep
      hcB0 hsB0 hcC0 hsC0 hcircleB hcircleC hB_right hC_above
      hBsmall hCsmall hBCsmall hdot hsep
  unfold triangleArea twiceTriangleArea signedTwiceTriangleArea
  have hdet_nonneg : 0 ≤ B.1 * C.2 - B.2 * C.1 := by linarith
  norm_num
  rw [abs_of_nonneg hdet_nonneg]
  linarith

/--
In the compact right/upper branch, finite-axis separation along the upper
square's negative displayed first axis already forces the signed determinant
bound.

This is the northeast unit-separator case specialized to the natural
relative-orientation threshold for the upper square's first displayed axis.
-/
lemma adjacentRightAbove_det_ge_one_of_upperOrientation_relativeNegFirstSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : 0 ≤ sB)
    (hcC0 : 0 ≤ cC) (hsC0 : 0 ≤ sC)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hsep :
      ((1 : ℝ) + |cB * cC + sB * sC| + |-(cB * sC) + sB * cC|) / 2 ≤
        -((B.1 - C.1) * cC + (B.2 - C.2) * sC)) :
    1 ≤ B.1 * C.2 - B.2 * C.1 := by
  have hunit : cC ^ 2 + sC ^ 2 = 1 := hcircleC
  have hsupport :
      (|cC * cB + sC * sB| + |-(cC * sB) + sC * cB|) / 2
          + (|cC * cC + sC * sC| + |-(cC * sC) + sC * cC|) / 2
        ≤ cC * (C.1 - B.1) + sC * (C.2 - B.2) := by
    have hself₁ : cC * cC + sC * sC = 1 := by nlinarith [hcircleC]
    have hself₂ : -(cC * sC) + sC * cC = 0 := by ring
    have hother₁ : cC * cB + sC * sB = cB * cC + sB * sC := by ring
    have hother₂ : -(cC * sB) + sC * cB = - (-(cB * sC) + sB * cC) := by ring
    have hrhs :
        cC * (C.1 - B.1) + sC * (C.2 - B.2) =
          -((B.1 - C.1) * cC + (B.2 - C.2) * sC) := by ring
    rw [hself₁, hself₂, hother₁, hother₂, abs_one, abs_zero, abs_neg, hrhs]
    nlinarith [hsep]
  exact adjacentRightAbove_det_ge_one_of_northeast_unitSeparator
    (B := B) (C := C) (cB := cB) (sB := sB) (cC := cC) (sC := sC)
    (a := cC) (b := sC)
    hcB0 hsB0 hcC0 hsC0 hcircleB hcircleC hB_right hC_above
    hBsmall hCsmall hBCsmall hdot hunit hcC0 hsC0 hsupport

/--
Triangle-area form of
`adjacentRightAbove_det_ge_one_of_upperOrientation_relativeNegFirstSep`.
-/
lemma adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_relativeNegFirstSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : 0 ≤ sB)
    (hcC0 : 0 ≤ cC) (hsC0 : 0 ≤ sC)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hsep :
      ((1 : ℝ) + |cB * cC + sB * sC| + |-(cB * sC) + sB * cC|) / 2 ≤
        -((B.1 - C.1) * cC + (B.2 - C.2) * sC)) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  have hdet :
      1 ≤ B.1 * C.2 - B.2 * C.1 :=
    adjacentRightAbove_det_ge_one_of_upperOrientation_relativeNegFirstSep
      hcB0 hsB0 hcC0 hsC0 hcircleB hcircleC hB_right hC_above
      hBsmall hCsmall hBCsmall hdot hsep
  unfold triangleArea twiceTriangleArea signedTwiceTriangleArea
  have hdet_nonneg : 0 ≤ B.1 * C.2 - B.2 * C.1 := by linarith
  norm_num
  rw [abs_of_nonneg hdet_nonneg]
  linarith

/--
Northwest endpoint criterion for the compact right/upper adjacent branch.

When determinant failure has forced the displacement from `B` to `C` to be
up-left, a northwest unit direction `(a, b)` is enough to prove the determinant
bound if its projected displacement reaches the direction's own value on the
corner vector `(-1, 1)`.  The remaining northwest problem is therefore sharper:
one must extract this weighted endpoint threshold, or a direct substitute for
it, from the actual square-contact/separation information.
-/
lemma adjacentRightAbove_det_ge_one_of_northwest_weighted_unit_sum
    {B C : Point} {cB sB cC sC a b : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : 0 ≤ sB)
    (hcC0 : 0 ≤ cC) (hsC0 : 0 ≤ sC)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hunit : a ^ 2 + b ^ 2 = 1)
    (ha0 : a ≤ 0) (hb0 : 0 ≤ b)
    (hweighted :
      -a + b ≤ a * (C.1 - B.1) + b * (C.2 - B.2)) :
    1 ≤ B.1 * C.2 - B.2 * C.1 := by
  by_contra hnot
  have hdet : B.1 * C.2 - B.2 * C.1 < 1 := lt_of_not_ge hnot
  have hsigns :=
    adjacentRightAbove_det_lt_one_forces_delta_signs
      hcircleB hcircleC hB_right hC_above hBsmall hCsmall hdot hdet
  set X : ℝ := B.1 - C.1
  set Y : ℝ := C.2 - B.2
  let H : ℝ := ((1 : ℝ) + cB + sB) / 2
  let K : ℝ := ((1 : ℝ) + cC + sC) / 2
  have hX : 0 ≤ X := by dsimp [X]; linarith
  have hY : 0 ≤ Y := by dsimp [Y]; linarith
  have hdXY : X ^ 2 + Y ^ 2 ≤ 2 := by
    have hBCle : sqDistance B C ≤ 2 := le_of_lt hBCsmall
    have hBCcoord : (C.1 - B.1) ^ 2 + (C.2 - B.2) ^ 2 ≤ 2 := by
      simpa [sqDistance] using hBCle
    have hsq_eq : (B.1 - C.1) ^ 2 = (C.1 - B.1) ^ 2 := by ring
    dsimp [X, Y]
    nlinarith
  have hHge_one : 1 ≤ H := by
    simpa [H] using half_add_half_sum_ge_one_of_nonneg_circle hcB0 hsB0 hcircleB
  have hKge_one : 1 ≤ K := by
    simpa [K] using half_add_half_sum_ge_one_of_nonneg_circle hcC0 hsC0 hcircleC
  have hunit' : (-a) ^ 2 + b ^ 2 = 1 := by nlinarith
  have hweightedXY : (-a) + b ≤ (-a) * X + b * Y := by
    dsimp [X, Y]
    convert hweighted using 1
    ring
  have hcorner :
      1 ≤ K * X + H * Y - X * Y :=
    weighted_unit_sum_cornerSupport_det_ge_one
      (α := -a) (β := b) (H := H) (K := K) (X := X) (Y := Y)
      (by linarith) hb0 hunit' hHge_one hKge_one hX hY hweightedXY hdXY
  have hx : H ≤ B.1 := by
    simpa [H] using
      center_firstCoord_ge_half_add_half_sum_of_openUnitSquare_right
        (q := B) (c := cB) (s := sB) hcircleB hB_right
  have hv : K ≤ C.2 := by
    simpa [K] using
      center_secondCoord_ge_half_add_half_sum_of_openUnitSquare_above
        (q := C) (c := cC) (s := sC) hcircleC hC_above
  have hcorner_le_det :
      K * X + H * Y - X * Y ≤ B.1 * C.2 - B.2 * C.1 := by
    have hxpart : H * Y ≤ B.1 * Y := mul_le_mul_of_nonneg_right hx hY
    have hvpart : K * X ≤ C.2 * X := mul_le_mul_of_nonneg_right hv hX
    have hdet_expr :
        B.1 * C.2 - B.2 * C.1 = C.2 * X + B.1 * Y - X * Y := by
      dsimp [X, Y]
      ring
    rw [hdet_expr]
    have hsum : K * X + H * Y ≤ C.2 * X + B.1 * Y := add_le_add hvpart hxpart
    exact sub_le_sub_right hsum (X * Y)
  linarith

/--
Negative-threshold northwest criterion for the compact right/upper adjacent
branch.

If the projected support value `S` is already at least the weighted corner
value in the northwest direction, then determinant failure is impossible.
Together with the quadratic-threshold wrapper below, this isolates the remaining
square-support calculation as a disjunction.
-/
lemma adjacentRightAbove_det_ge_one_of_northwest_threshold_nonpos
    {B C : Point} {cB sB cC sC a b S : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : 0 ≤ sB)
    (hcC0 : 0 ≤ cC) (hsC0 : 0 ≤ sC)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hunit : a ^ 2 + b ^ 2 = 1)
    (ha0 : a ≤ 0) (hb0 : 0 ≤ b)
    (hsep : S ≤ a * (C.1 - B.1) + b * (C.2 - B.2))
    (hthreshold_nonpos :
      (-a) * (((1 : ℝ) + cB + sB) / 2)
          + b * (((1 : ℝ) + cC + sC) / 2) - S ≤ 0) :
    1 ≤ B.1 * C.2 - B.2 * C.1 := by
  by_contra hnot
  have hdet : B.1 * C.2 - B.2 * C.1 < 1 := lt_of_not_ge hnot
  have hsigns :=
    adjacentRightAbove_det_lt_one_forces_delta_signs
      hcircleB hcircleC hB_right hC_above hBsmall hCsmall hdot hdet
  set X : ℝ := B.1 - C.1
  set Y : ℝ := C.2 - B.2
  let H : ℝ := ((1 : ℝ) + cB + sB) / 2
  let K : ℝ := ((1 : ℝ) + cC + sC) / 2
  have hX : 0 ≤ X := by dsimp [X]; linarith
  have hY : 0 ≤ Y := by dsimp [Y]; linarith
  have hdXY : X ^ 2 + Y ^ 2 ≤ 2 := by
    have hBCle : sqDistance B C ≤ 2 := le_of_lt hBCsmall
    have hBCcoord : (C.1 - B.1) ^ 2 + (C.2 - B.2) ^ 2 ≤ 2 := by
      simpa [sqDistance] using hBCle
    have hsq_eq : (B.1 - C.1) ^ 2 = (C.1 - B.1) ^ 2 := by ring
    dsimp [X, Y]
    nlinarith
  have hHge_one : 1 ≤ H := by
    simpa [H] using half_add_half_sum_ge_one_of_nonneg_circle hcB0 hsB0 hcircleB
  have hKge_one : 1 ≤ K := by
    simpa [K] using half_add_half_sum_ge_one_of_nonneg_circle hcC0 hsC0 hcircleC
  have hunit' : (-a) ^ 2 + b ^ 2 = 1 := by nlinarith
  have hsepXY : S ≤ (-a) * X + b * Y := by
    dsimp [X, Y]
    convert hsep using 1
    ring
  have hthreshold_nonpos' : (-a) * H + b * K - S ≤ 0 := by
    simpa [H, K] using hthreshold_nonpos
  have hcorner :
      1 ≤ K * X + H * Y - X * Y :=
    cornerSupport_det_ge_one_of_weighted_threshold_nonpos
      (α := -a) (β := b) (H := H) (K := K) (S := S) (X := X) (Y := Y)
      (by linarith) hb0 hunit' hHge_one hKge_one hX hY hsepXY
      hthreshold_nonpos' hdXY
  have hx : H ≤ B.1 := by
    simpa [H] using
      center_firstCoord_ge_half_add_half_sum_of_openUnitSquare_right
        (q := B) (c := cB) (s := sB) hcircleB hB_right
  have hv : K ≤ C.2 := by
    simpa [K] using
      center_secondCoord_ge_half_add_half_sum_of_openUnitSquare_above
        (q := C) (c := cC) (s := sC) hcircleC hC_above
  have hcorner_le_det :
      K * X + H * Y - X * Y ≤ B.1 * C.2 - B.2 * C.1 := by
    have hxpart : H * Y ≤ B.1 * Y := mul_le_mul_of_nonneg_right hx hY
    have hvpart : K * X ≤ C.2 * X := mul_le_mul_of_nonneg_right hv hX
    have hdet_expr :
        B.1 * C.2 - B.2 * C.1 = C.2 * X + B.1 * Y - X * Y := by
      dsimp [X, Y]
      ring
    rw [hdet_expr]
    have hsum : K * X + H * Y ≤ C.2 * X + B.1 * Y := add_le_add hvpart hxpart
    exact sub_le_sub_right hsum (X * Y)
  linarith

/--
Sharp northwest threshold criterion for the compact right/upper adjacent
branch.

This is the point-level form of
`cornerSupport_det_ge_one_of_weighted_quadratic_threshold`.  The parameter `S`
is the amount of projected support supplied in a northwest direction.  If `S`
lies above the exact quadratic threshold determined by the corner coefficients
and the actual center displacement projects at least `S`, then determinant
failure is impossible.
-/
lemma adjacentRightAbove_det_ge_one_of_northwest_quadratic_threshold
    {B C : Point} {cB sB cC sC a b S : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : 0 ≤ sB)
    (hcC0 : 0 ≤ cC) (hsC0 : 0 ≤ sC)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hunit : a ^ 2 + b ^ 2 = 1)
    (ha0 : a ≤ 0) (hb0 : 0 ≤ b)
    (hsep : S ≤ a * (C.1 - B.1) + b * (C.2 - B.2))
    (hthreshold_sq :
      ((-a) * (((1 : ℝ) + cB + sB) / 2)
          + b * (((1 : ℝ) + cC + sC) / 2) - S) ^ 2
        ≤
          4 * (-a) * b *
            ((((1 : ℝ) + cB + sB) / 2) * (((1 : ℝ) + cC + sC) / 2) - 1)) :
    1 ≤ B.1 * C.2 - B.2 * C.1 := by
  by_contra hnot
  have hdet : B.1 * C.2 - B.2 * C.1 < 1 := lt_of_not_ge hnot
  have hsigns :=
    adjacentRightAbove_det_lt_one_forces_delta_signs
      hcircleB hcircleC hB_right hC_above hBsmall hCsmall hdot hdet
  set X : ℝ := B.1 - C.1
  set Y : ℝ := C.2 - B.2
  let H : ℝ := ((1 : ℝ) + cB + sB) / 2
  let K : ℝ := ((1 : ℝ) + cC + sC) / 2
  have hX : 0 ≤ X := by dsimp [X]; linarith
  have hY : 0 ≤ Y := by dsimp [Y]; linarith
  have hdXY : X ^ 2 + Y ^ 2 ≤ 2 := by
    have hBCle : sqDistance B C ≤ 2 := le_of_lt hBCsmall
    have hBCcoord : (C.1 - B.1) ^ 2 + (C.2 - B.2) ^ 2 ≤ 2 := by
      simpa [sqDistance] using hBCle
    have hsq_eq : (B.1 - C.1) ^ 2 = (C.1 - B.1) ^ 2 := by ring
    dsimp [X, Y]
    nlinarith
  have hHge_one : 1 ≤ H := by
    simpa [H] using half_add_half_sum_ge_one_of_nonneg_circle hcB0 hsB0 hcircleB
  have hKge_one : 1 ≤ K := by
    simpa [K] using half_add_half_sum_ge_one_of_nonneg_circle hcC0 hsC0 hcircleC
  have hunit' : (-a) ^ 2 + b ^ 2 = 1 := by nlinarith
  have hsepXY : S ≤ (-a) * X + b * Y := by
    dsimp [X, Y]
    convert hsep using 1
    ring
  have hthreshold_sq' :
      ((-a) * H + b * K - S) ^ 2 ≤ 4 * (-a) * b * (H * K - 1) := by
    simpa [H, K] using hthreshold_sq
  have hcorner :
      1 ≤ K * X + H * Y - X * Y :=
    cornerSupport_det_ge_one_of_weighted_quadratic_threshold
      (α := -a) (β := b) (H := H) (K := K) (S := S) (X := X) (Y := Y)
      (by linarith) hb0 hunit' hHge_one hKge_one hX hY hsepXY
      hthreshold_sq' hdXY
  have hx : H ≤ B.1 := by
    simpa [H] using
      center_firstCoord_ge_half_add_half_sum_of_openUnitSquare_right
        (q := B) (c := cB) (s := sB) hcircleB hB_right
  have hv : K ≤ C.2 := by
    simpa [K] using
      center_secondCoord_ge_half_add_half_sum_of_openUnitSquare_above
        (q := C) (c := cC) (s := sC) hcircleC hC_above
  have hcorner_le_det :
      K * X + H * Y - X * Y ≤ B.1 * C.2 - B.2 * C.1 := by
    have hxpart : H * Y ≤ B.1 * Y := mul_le_mul_of_nonneg_right hx hY
    have hvpart : K * X ≤ C.2 * X := mul_le_mul_of_nonneg_right hv hX
    have hdet_expr :
        B.1 * C.2 - B.2 * C.1 = C.2 * X + B.1 * Y - X * Y := by
      dsimp [X, Y]
      ring
    rw [hdet_expr]
    have hsum : K * X + H * Y ≤ C.2 * X + B.1 * Y := add_le_add hvpart hxpart
    exact sub_le_sub_right hsum (X * Y)
  linarith

/--
Disjunctive northwest threshold criterion for the compact right/upper adjacent
branch.

This is the point-level package for the remaining northwest support
calculation: determinant failure is impossible if the support value `S` is
either already above the weighted corner value or satisfies the sharp quadratic
threshold.
-/
lemma adjacentRightAbove_det_ge_one_of_northwest_threshold_disjunction
    {B C : Point} {cB sB cC sC a b S : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : 0 ≤ sB)
    (hcC0 : 0 ≤ cC) (hsC0 : 0 ≤ sC)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hunit : a ^ 2 + b ^ 2 = 1)
    (ha0 : a ≤ 0) (hb0 : 0 ≤ b)
    (hsep : S ≤ a * (C.1 - B.1) + b * (C.2 - B.2))
    (hthreshold :
      (-a) * (((1 : ℝ) + cB + sB) / 2)
          + b * (((1 : ℝ) + cC + sC) / 2) - S ≤ 0 ∨
        ((-a) * (((1 : ℝ) + cB + sB) / 2)
            + b * (((1 : ℝ) + cC + sC) / 2) - S) ^ 2
          ≤
            4 * (-a) * b *
              ((((1 : ℝ) + cB + sB) / 2) * (((1 : ℝ) + cC + sC) / 2) - 1)) :
    1 ≤ B.1 * C.2 - B.2 * C.1 := by
  rcases hthreshold with hthreshold_nonpos | hthreshold_sq
  · exact adjacentRightAbove_det_ge_one_of_northwest_threshold_nonpos
      hcB0 hsB0 hcC0 hsC0 hcircleB hcircleC hB_right hC_above
      hBsmall hCsmall hBCsmall hdot hunit ha0 hb0 hsep hthreshold_nonpos
  · exact adjacentRightAbove_det_ge_one_of_northwest_quadratic_threshold
      hcB0 hsB0 hcC0 hsC0 hcircleB hcircleC hB_right hC_above
      hBsmall hCsmall hBCsmall hdot hunit ha0 hb0 hsep hthreshold_sq

/--
Actual-support form of the disjunctive northwest threshold criterion.

Here `S` has been specialized to the real projected half-width sum of the two
outside squares in the northwest separating direction.  This is the form wanted
by the remaining support calculation.
-/
lemma adjacentRightAbove_det_ge_one_of_northwest_actualSupport_disjunction
    {B C : Point} {cB sB cC sC a b : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : 0 ≤ sB)
    (hcC0 : 0 ≤ cC) (hsC0 : 0 ≤ sC)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hunit : a ^ 2 + b ^ 2 = 1)
    (ha0 : a ≤ 0) (hb0 : 0 ≤ b)
    (hsep :
      (|a * cB + b * sB| + |-(a * sB) + b * cB|) / 2
          + (|a * cC + b * sC| + |-(a * sC) + b * cC|) / 2
        ≤ a * (C.1 - B.1) + b * (C.2 - B.2))
    (hthreshold :
      (-a) * (((1 : ℝ) + cB + sB) / 2)
          + b * (((1 : ℝ) + cC + sC) / 2)
          - ((|a * cB + b * sB| + |-(a * sB) + b * cB|) / 2
              + (|a * cC + b * sC| + |-(a * sC) + b * cC|) / 2) ≤ 0 ∨
        ((-a) * (((1 : ℝ) + cB + sB) / 2)
            + b * (((1 : ℝ) + cC + sC) / 2)
            - ((|a * cB + b * sB| + |-(a * sB) + b * cB|) / 2
                + (|a * cC + b * sC| + |-(a * sC) + b * cC|) / 2)) ^ 2
          ≤
            4 * (-a) * b *
              ((((1 : ℝ) + cB + sB) / 2) * (((1 : ℝ) + cC + sC) / 2) - 1)) :
    1 ≤ B.1 * C.2 - B.2 * C.1 := by
  exact adjacentRightAbove_det_ge_one_of_northwest_threshold_disjunction
    (B := B) (C := C) (cB := cB) (sB := sB) (cC := cC) (sC := sC)
    (a := a) (b := b)
    (S :=
      (|a * cB + b * sB| + |-(a * sB) + b * cB|) / 2
        + (|a * cC + b * sC| + |-(a * sC) + b * cC|) / 2)
    hcB0 hsB0 hcC0 hsC0 hcircleB hcircleC hB_right hC_above
    hBsmall hCsmall hBCsmall hdot hunit ha0 hb0 hsep hthreshold

/--
Arbitrary-orientation northwest support calculation.

For nonnegative displayed orientations, the scalar support-threshold package
proves the disjunction required by
`adjacentRightAbove_det_ge_one_of_northwest_actualSupport_disjunction`.  Thus a
supplied northwest separating unit normal already forces the determinant bound.
-/
lemma adjacentRightAbove_det_ge_one_of_northwest_actualSupport
    {B C : Point} {cB sB cC sC a b : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : 0 ≤ sB)
    (hcC0 : 0 ≤ cC) (hsC0 : 0 ≤ sC)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hunit : a ^ 2 + b ^ 2 = 1)
    (ha0 : a ≤ 0) (hbpos : 0 < b)
    (hsep :
      (|a * cB + b * sB| + |-(a * sB) + b * cB|) / 2
          + (|a * cC + b * sC| + |-(a * sC) + b * cC|) / 2
        ≤ a * (C.1 - B.1) + b * (C.2 - B.2)) :
    1 ≤ B.1 * C.2 - B.2 * C.1 := by
  have hthreshold₀ :=
    actualSupport_threshold_disjunction_nonneg
      (α := -a) (β := b) (c := cB) (s := sB) (p := cC) (q := sC)
      (by linarith) hbpos hcB0 hcC0 hsB0 hsC0 hcircleB hcircleC
  have habsB₁ : |b * sB - (-a) * cB| = |a * cB + b * sB| := by
    have hinner : b * sB - (-a) * cB = a * cB + b * sB := by ring
    rw [hinner]
  have habsC₁ : |b * sC - (-a) * cC| = |a * cC + b * sC| := by
    have hinner : b * sC - (-a) * cC = a * cC + b * sC := by ring
    rw [hinner]
  have hb0 : 0 ≤ b := le_of_lt hbpos
  have habsB₂ : |-(a * sB) + b * cB| = -(a * sB) + b * cB := by
    exact abs_of_nonneg (by
      have hleft : 0 ≤ -(a * sB) := by
        have hmul : a * sB ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha0 hsB0
        linarith
      have hright : 0 ≤ b * cB := mul_nonneg hb0 hcB0
      linarith)
  have habsC₂ : |-(a * sC) + b * cC| = -(a * sC) + b * cC := by
    exact abs_of_nonneg (by
      have hleft : 0 ≤ -(a * sC) := by
        have hmul : a * sC ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha0 hsC0
        linarith
      have hright : 0 ≤ b * cC := mul_nonneg hb0 hcC0
      linarith)
  have habsB₂' : |cB * b + -(sB * a)| = cB * b + -(sB * a) := by
    exact abs_of_nonneg (by
      have hleft : 0 ≤ cB * b := mul_nonneg hcB0 hb0
      have hright : 0 ≤ -(sB * a) := by
        have hmul : sB * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hsB0 ha0
        linarith
      linarith)
  have habsC₂' : |cC * b + -(sC * a)| = cC * b + -(sC * a) := by
    exact abs_of_nonneg (by
      have hleft : 0 ≤ cC * b := mul_nonneg hcC0 hb0
      have hright : 0 ≤ -(sC * a) := by
        have hmul : sC * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hsC0 ha0
        linarith
      linarith)
  have hsupport_eq :
      (|b * sB - (-a) * cB| + (-a) * sB + b * cB) / 2
          + (|b * sC - (-a) * cC| + (-a) * sC + b * cC) / 2
        =
        (|a * cB + b * sB| + |-(a * sB) + b * cB|) / 2
          + (|a * cC + b * sC| + |-(a * sC) + b * cC|) / 2 := by
    rw [habsB₁, habsC₁, habsB₂, habsC₂]
    ring
  have hthreshold :
      (-a) * (((1 : ℝ) + cB + sB) / 2)
          + b * (((1 : ℝ) + cC + sC) / 2)
          - ((|a * cB + b * sB| + |-(a * sB) + b * cB|) / 2
              + (|a * cC + b * sC| + |-(a * sC) + b * cC|) / 2) ≤ 0 ∨
        ((-a) * (((1 : ℝ) + cB + sB) / 2)
            + b * (((1 : ℝ) + cC + sC) / 2)
            - ((|a * cB + b * sB| + |-(a * sB) + b * cB|) / 2
                + (|a * cC + b * sC| + |-(a * sC) + b * cC|) / 2)) ^ 2
          ≤
            4 * (-a) * b *
              ((((1 : ℝ) + cB + sB) / 2) * (((1 : ℝ) + cC + sC) / 2) - 1) := by
    simpa [hsupport_eq, habsB₂', habsC₂', sub_eq_add_neg, add_comm,
      add_left_comm, add_assoc, mul_comm, mul_left_comm, mul_assoc] using hthreshold₀
  exact adjacentRightAbove_det_ge_one_of_northwest_actualSupport_disjunction
    (B := B) (C := C) (cB := cB) (sB := sB) (cC := cC) (sC := sC)
    (a := a) (b := b)
    hcB0 hsB0 hcC0 hsC0 hcircleB hcircleC hB_right hC_above
    hBsmall hCsmall hBCsmall hdot hunit ha0 hb0 hsep hthreshold

/--
Axis-aligned right-square subcase of the northwest support calculation.

When the right outside square has displayed orientation `(1, 0)`, the actual
projected half-width sum satisfies the northwest threshold disjunction, so any
unit northwest separator supplied by disjointness already forces the determinant
bound.
-/
lemma adjacentRightAbove_det_ge_one_of_northwest_axisRight_actualSupport
    {B C : Point} {cC sC a b : ℝ}
    (hcC0 : 0 ≤ cC) (hsC0 : 0 ≤ sC)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B 1 0 → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hunit : a ^ 2 + b ^ 2 = 1)
    (ha0 : a ≤ 0) (hb0 : 0 ≤ b)
    (hsep :
      (|a| + |b|) / 2
          + (|a * cC + b * sC| + |-(a * sC) + b * cC|) / 2
        ≤ a * (C.1 - B.1) + b * (C.2 - B.2)) :
    1 ≤ B.1 * C.2 - B.2 * C.1 := by
  have hthreshold₀ :=
    axisRight_actualSupport_threshold_disjunction
      (α := -a) (β := b) (p := cC) (q := sC)
      (by linarith) hb0 hcC0 hsC0 hcircleC
  have habsa : |a| = -a := abs_of_nonpos ha0
  have habsb : |b| = b := abs_of_nonneg hb0
  have habsC₂ : |-(a * sC) + b * cC| = -(a * sC) + b * cC := by
    exact abs_of_nonneg (by
      have hleft : 0 ≤ -(a * sC) := by
        have hmul : a * sC ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha0 hsC0
        linarith
      have hright : 0 ≤ b * cC := mul_nonneg hb0 hcC0
      linarith)
  have habsC₂' : |cC * b + -(sC * a)| = cC * b + -(sC * a) := by
    exact abs_of_nonneg (by
      have hleft : 0 ≤ cC * b := mul_nonneg hcC0 hb0
      have hright : 0 ≤ -(sC * a) := by
        have hmul : sC * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hsC0 ha0
        linarith
      linarith)
  have hthreshold :
      (-a) * (((1 : ℝ) + 1 + 0) / 2)
          + b * (((1 : ℝ) + cC + sC) / 2)
          - ((|a * 1 + b * 0| + |-(a * 0) + b * 1|) / 2
              + (|a * cC + b * sC| + |-(a * sC) + b * cC|) / 2) ≤ 0 ∨
        ((-a) * (((1 : ℝ) + 1 + 0) / 2)
            + b * (((1 : ℝ) + cC + sC) / 2)
            - ((|a * 1 + b * 0| + |-(a * 0) + b * 1|) / 2
                + (|a * cC + b * sC| + |-(a * sC) + b * cC|) / 2)) ^ 2
          ≤
            4 * (-a) * b *
              ((((1 : ℝ) + 1 + 0) / 2) * (((1 : ℝ) + cC + sC) / 2) - 1) := by
    simpa [habsa, habsb, habsC₂, habsC₂', sub_eq_add_neg, add_comm,
      add_left_comm, add_assoc, mul_comm, mul_left_comm, mul_assoc] using hthreshold₀
  have hsep' :
      (|a * 1 + b * 0| + |-(a * 0) + b * 1|) / 2
          + (|a * cC + b * sC| + |-(a * sC) + b * cC|) / 2
        ≤ a * (C.1 - B.1) + b * (C.2 - B.2) := by
    simpa [habsa, habsb] using hsep
  exact adjacentRightAbove_det_ge_one_of_northwest_actualSupport_disjunction
    (B := B) (C := C) (cB := 1) (sB := 0) (cC := cC) (sC := sC)
    (a := a) (b := b)
    (by norm_num) (by norm_num) hcC0 hsC0 (by norm_num) hcircleC
    hB_right hC_above hBsmall hCsmall hBCsmall hdot hunit ha0 hb0 hsep'
    hthreshold

/--
Axis-aligned upper-square subcase of the northwest support calculation.

When the upper outside square has displayed orientation `(1, 0)`, the actual
projected half-width sum satisfies the northwest threshold disjunction, so any
unit northwest separator supplied by disjointness already forces the determinant
bound.
-/
lemma adjacentRightAbove_det_ge_one_of_northwest_axisUpper_actualSupport
    {B C : Point} {cB sB a b : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : 0 ≤ sB)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C 1 0 → (1 : ℝ) / 2 ≤ z.2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hunit : a ^ 2 + b ^ 2 = 1)
    (ha0 : a ≤ 0) (hb0 : 0 ≤ b)
    (hsep :
      (|a * cB + b * sB| + |-(a * sB) + b * cB|) / 2
          + (|a| + |b|) / 2
        ≤ a * (C.1 - B.1) + b * (C.2 - B.2)) :
    1 ≤ B.1 * C.2 - B.2 * C.1 := by
  have hthreshold₀ :=
    axisUpper_actualSupport_threshold_disjunction
      (α := -a) (β := b) (c := cB) (s := sB)
      (by linarith) hb0 hcB0 hsB0 hcircleB
  have habsa : |a| = -a := abs_of_nonpos ha0
  have habsb : |b| = b := abs_of_nonneg hb0
  have habsB₂ : |-(a * sB) + b * cB| = -(a * sB) + b * cB := by
    exact abs_of_nonneg (by
      have hleft : 0 ≤ -(a * sB) := by
        have hmul : a * sB ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha0 hsB0
        linarith
      have hright : 0 ≤ b * cB := mul_nonneg hb0 hcB0
      linarith)
  have habsB₂' : |cB * b + -(sB * a)| = cB * b + -(sB * a) := by
    exact abs_of_nonneg (by
      have hleft : 0 ≤ cB * b := mul_nonneg hcB0 hb0
      have hright : 0 ≤ -(sB * a) := by
        have hmul : sB * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hsB0 ha0
        linarith
      linarith)
  have hthreshold :
      (-a) * (((1 : ℝ) + cB + sB) / 2)
          + b * (((1 : ℝ) + 1 + 0) / 2)
          - ((|a * cB + b * sB| + |-(a * sB) + b * cB|) / 2
              + (|a * 1 + b * 0| + |-(a * 0) + b * 1|) / 2) ≤ 0 ∨
        ((-a) * (((1 : ℝ) + cB + sB) / 2)
            + b * (((1 : ℝ) + 1 + 0) / 2)
            - ((|a * cB + b * sB| + |-(a * sB) + b * cB|) / 2
                + (|a * 1 + b * 0| + |-(a * 0) + b * 1|) / 2)) ^ 2
          ≤
            4 * (-a) * b *
              ((((1 : ℝ) + cB + sB) / 2) * (((1 : ℝ) + 1 + 0) / 2) - 1) := by
    simpa [habsa, habsb, habsB₂, habsB₂', sub_eq_add_neg, add_comm,
      add_left_comm, add_assoc, mul_comm, mul_left_comm, mul_assoc] using hthreshold₀
  have hsep' :
      (|a * cB + b * sB| + |-(a * sB) + b * cB|) / 2
          + (|a * 1 + b * 0| + |-(a * 0) + b * 1|) / 2
        ≤ a * (C.1 - B.1) + b * (C.2 - B.2) := by
    simpa [habsa, habsb] using hsep
  exact adjacentRightAbove_det_ge_one_of_northwest_actualSupport_disjunction
    (B := B) (C := C) (cB := cB) (sB := sB) (cC := 1) (sC := 0)
    (a := a) (b := b)
    hcB0 hsB0 (by norm_num) (by norm_num) hcircleB (by norm_num)
    hB_right hC_above hBsmall hCsmall hBCsmall hdot hunit ha0 hb0 hsep'
    hthreshold

/--
Under determinant failure in the sign-normalized compact right/upper branch, any
separating unit normal supplied by disjointness must point northwest.

The earlier lemma ruled out the southeast quadrant.  The two determinant
estimates above rule out the northeast and southwest quadrants, leaving
`a < 0` and `0 < b`.
-/
lemma adjacentRightAbove_unitSeparator_northwest_of_det_lt_one
    {B C : Point} {cB sB cC sC a b : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : 0 ≤ sB)
    (hcC0 : 0 ≤ cC) (hsC0 : 0 ≤ sC)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hdet : B.1 * C.2 - B.2 * C.1 < 1)
    (hunit : a ^ 2 + b ^ 2 = 1)
    (hsep :
      (|a * cB + b * sB| + |-(a * sB) + b * cB|) / 2
          + (|a * cC + b * sC| + |-(a * sC) + b * cC|) / 2
        ≤ a * (C.1 - B.1) + b * (C.2 - B.2)) :
    a < 0 ∧ 0 < b := by
  have hnot_southeast :=
    adjacentRightAbove_unitSeparator_not_southeast_of_det_lt_one
      hcircleB hcircleC hB_right hC_above hBsmall hCsmall hdot hdet hunit hsep
  constructor
  · by_contra hnot_a
    have ha0 : 0 ≤ a := le_of_not_gt hnot_a
    by_cases hbpos : 0 < b
    · have hdet_ge :=
        adjacentRightAbove_det_ge_one_of_northeast_unitSeparator
          hcB0 hsB0 hcC0 hsC0 hcircleB hcircleC hB_right hC_above
          hBsmall hCsmall hBCsmall hdot hunit ha0 (le_of_lt hbpos) hsep
      linarith
    · have hb_nonpos : b ≤ 0 := le_of_not_gt hbpos
      exact hnot_southeast ⟨ha0, hb_nonpos⟩
  · by_contra hnot_b
    have hb_nonpos : b ≤ 0 := le_of_not_gt hnot_b
    by_cases ha_neg : a < 0
    · have hdet_ge :=
        adjacentRightAbove_det_ge_one_of_southwest_unitSeparator
          hcB0 hsB0 hcC0 hsC0 hcircleB hcircleC hB_right hC_above
          hBsmall hCsmall hBCsmall hdot hunit (le_of_lt ha_neg) hb_nonpos hsep
      linarith
    · have ha0 : 0 ≤ a := le_of_not_gt ha_neg
      exact hnot_southeast ⟨ha0, hb_nonpos⟩

/--
Disjointness supplies a unit separating direction in the compact right/upper
branch, and determinant failure forces that supplied direction to point
northwest.
-/
theorem exists_unitSeparator_northwest_of_adjacentRightAbove_det_lt_one
    {B C : Point} {cB sB cC sC : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : 0 ≤ sB)
    (hcC0 : 0 ≤ cC) (hsC0 : 0 ≤ sC)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hBC : Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC))
    (hdet : B.1 * C.2 - B.2 * C.1 < 1) :
    ∃ a b : ℝ,
      a ^ 2 + b ^ 2 = 1 ∧
      (|a * cB + b * sB| + |-(a * sB) + b * cB|) / 2
          + (|a * cC + b * sC| + |-(a * sC) + b * cC|) / 2
        ≤ a * (C.1 - B.1) + b * (C.2 - B.2) ∧
      a < 0 ∧ 0 < b := by
  obtain ⟨a, b, hunit, hsep⟩ :=
    exists_unitDirection_halfWidth_sum_le_center_projection_of_disjoint_openUnitSquare
      hcircleB hcircleC hBC
  exact ⟨a, b, hunit, hsep,
    adjacentRightAbove_unitSeparator_northwest_of_det_lt_one
      hcB0 hsB0 hcC0 hsC0 hcircleB hcircleC hB_right hC_above
      hBsmall hCsmall hBCsmall hdot hdet hunit hsep⟩

/--
Arbitrary-orientation right/upper adjacent branch from actual disjointness.

After replacing each displayed orientation by an equivalent nonnegative one,
determinant failure would supply a northwest unit separator.  The arbitrary
northwest support calculation rules that out, so the determinant is at least
`1`.
-/
lemma adjacentRightAbove_det_ge_one_of_arbitrary_disjoint
    {B C : Point} {cB sB cC sC : ℝ}
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hBC : Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC)) :
    1 ≤ B.1 * C.2 - B.2 * C.1 := by
  obtain ⟨cB', sB', hcB'0, hsB'0, hcircleB', _hsumB', hBeq⟩ :=
    exists_nonneg_orientation_openUnitSquare_eq B cB sB hcircleB
  obtain ⟨cC', sC', hcC'0, hsC'0, hcircleC', _hsumC', hCeq⟩ :=
    exists_nonneg_orientation_openUnitSquare_eq C cC sC hcircleC
  have hB_right' :
      ∀ {z : Point}, z ∈ openUnitSquare B cB' sB' → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    exact hB_right (by simpa [hBeq] using hz)
  have hC_above' :
      ∀ {z : Point}, z ∈ openUnitSquare C cC' sC' → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    exact hC_above (by simpa [hCeq] using hz)
  have hBC' :
      Disjoint (openUnitSquare B cB' sB') (openUnitSquare C cC' sC') := by
    simpa [hBeq, hCeq] using hBC
  by_contra hnot
  have hdet : B.1 * C.2 - B.2 * C.1 < 1 := lt_of_not_ge hnot
  obtain ⟨a, b, hunit, hsep, ha_neg, hb_pos⟩ :=
    exists_unitSeparator_northwest_of_adjacentRightAbove_det_lt_one
      (B := B) (C := C) (cB := cB') (sB := sB') (cC := cC') (sC := sC')
      hcB'0 hsB'0 hcC'0 hsC'0 hcircleB' hcircleC'
      hB_right' hC_above' hBsmall hCsmall hBCsmall hdot hBC' hdet
  have hdet_ge :
      1 ≤ B.1 * C.2 - B.2 * C.1 :=
    adjacentRightAbove_det_ge_one_of_northwest_actualSupport
      (B := B) (C := C) (cB := cB') (sB := sB') (cC := cC') (sC := sC')
      (a := a) (b := b)
      hcB'0 hsB'0 hcC'0 hsC'0 hcircleB' hcircleC'
      hB_right' hC_above' hBsmall hCsmall hBCsmall hdot hunit
      (le_of_lt ha_neg) hb_pos hsep
  linarith

/--
Triangle-area form of
`adjacentRightAbove_det_ge_one_of_arbitrary_disjoint`.
-/
lemma adjacentRightAbove_triangleArea_ge_half_of_arbitrary_disjoint
    {B C : Point} {cB sB cC sC : ℝ}
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hBC : Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC)) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  have hdet :
      1 ≤ B.1 * C.2 - B.2 * C.1 :=
    adjacentRightAbove_det_ge_one_of_arbitrary_disjoint
      hcircleB hcircleC hB_right hC_above hBsmall hCsmall hBCsmall
      hnonobtuse.1 hBC
  unfold triangleArea twiceTriangleArea signedTwiceTriangleArea
  have hdet_nonneg : 0 ≤ B.1 * C.2 - B.2 * C.1 := by linarith
  norm_num
  rw [abs_of_nonneg hdet_nonneg]
  linarith

/--
Axis-aligned right-square adjacent branch from actual disjointness.

The earlier axis-right northwest support theorem assumed a supplied northwest
separator.  In the compact determinant-failure branch, disjointness supplies a
unit separator and the preceding quadrant argument forces it to be northwest,
so the explicit separator hypothesis can be discharged here.
-/
lemma adjacentRightAbove_det_ge_one_of_axisRight_disjoint
    {B C : Point} {cC sC : ℝ}
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B 1 0 → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hBC : Disjoint (openUnitSquare B 1 0) (openUnitSquare C cC sC)) :
    1 ≤ B.1 * C.2 - B.2 * C.1 := by
  obtain ⟨cC', sC', hcC'0, hsC'0, hcircleC', _hsumC', hCeq⟩ :=
    exists_nonneg_orientation_openUnitSquare_eq C cC sC hcircleC
  have hC_above' :
      ∀ {z : Point}, z ∈ openUnitSquare C cC' sC' → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    exact hC_above (by simpa [hCeq] using hz)
  have hBC' : Disjoint (openUnitSquare B 1 0) (openUnitSquare C cC' sC') := by
    simpa [hCeq] using hBC
  by_contra hnot
  have hdet : B.1 * C.2 - B.2 * C.1 < 1 := lt_of_not_ge hnot
  obtain ⟨a, b, hunit, hsep, ha_neg, hb_pos⟩ :=
    exists_unitSeparator_northwest_of_adjacentRightAbove_det_lt_one
      (B := B) (C := C) (cB := 1) (sB := 0) (cC := cC') (sC := sC')
      (by norm_num) (by norm_num) hcC'0 hsC'0 (by norm_num) hcircleC'
      hB_right hC_above' hBsmall hCsmall hBCsmall hdot hBC' hdet
  have hsep_axis :
      (|a| + |b|) / 2
          + (|a * cC' + b * sC'| + |-(a * sC') + b * cC'|) / 2
        ≤ a * (C.1 - B.1) + b * (C.2 - B.2) := by
    simpa using hsep
  have hdet_ge :
      1 ≤ B.1 * C.2 - B.2 * C.1 :=
    adjacentRightAbove_det_ge_one_of_northwest_axisRight_actualSupport
      hcC'0 hsC'0 hcircleC' hB_right hC_above' hBsmall hCsmall hBCsmall hdot
      hunit (le_of_lt ha_neg) (le_of_lt hb_pos) hsep_axis
  linarith

/--
Triangle-area form of
`adjacentRightAbove_det_ge_one_of_axisRight_disjoint`.
-/
lemma adjacentRightAbove_triangleArea_ge_half_of_axisRight_disjoint
    {B C : Point} {cC sC : ℝ}
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B 1 0 → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hBC : Disjoint (openUnitSquare B 1 0) (openUnitSquare C cC sC)) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  have hdet :
      1 ≤ B.1 * C.2 - B.2 * C.1 :=
    adjacentRightAbove_det_ge_one_of_axisRight_disjoint
      hcircleC hB_right hC_above hBsmall hCsmall hBCsmall
      hnonobtuse.1 hBC
  unfold triangleArea twiceTriangleArea signedTwiceTriangleArea
  have hdet_nonneg : 0 ≤ B.1 * C.2 - B.2 * C.1 := by linarith
  norm_num
  rw [abs_of_nonneg hdet_nonneg]
  linarith

/--
Axis-aligned upper-square adjacent branch from actual disjointness.

This is the upper-square analogue of
`adjacentRightAbove_det_ge_one_of_axisRight_disjoint`.
-/
lemma adjacentRightAbove_det_ge_one_of_axisUpper_disjoint
    {B C : Point} {cB sB : ℝ}
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C 1 0 → (1 : ℝ) / 2 ≤ z.2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hBC : Disjoint (openUnitSquare B cB sB) (openUnitSquare C 1 0)) :
    1 ≤ B.1 * C.2 - B.2 * C.1 := by
  obtain ⟨cB', sB', hcB'0, hsB'0, hcircleB', _hsumB', hBeq⟩ :=
    exists_nonneg_orientation_openUnitSquare_eq B cB sB hcircleB
  have hB_right' :
      ∀ {z : Point}, z ∈ openUnitSquare B cB' sB' → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    exact hB_right (by simpa [hBeq] using hz)
  have hBC' : Disjoint (openUnitSquare B cB' sB') (openUnitSquare C 1 0) := by
    simpa [hBeq] using hBC
  by_contra hnot
  have hdet : B.1 * C.2 - B.2 * C.1 < 1 := lt_of_not_ge hnot
  obtain ⟨a, b, hunit, hsep, ha_neg, hb_pos⟩ :=
    exists_unitSeparator_northwest_of_adjacentRightAbove_det_lt_one
      (B := B) (C := C) (cB := cB') (sB := sB') (cC := 1) (sC := 0)
      hcB'0 hsB'0 (by norm_num) (by norm_num) hcircleB' (by norm_num)
      hB_right' hC_above hBsmall hCsmall hBCsmall hdot hBC' hdet
  have hsep_axis :
      (|a * cB' + b * sB'| + |-(a * sB') + b * cB'|) / 2
          + (|a| + |b|) / 2
        ≤ a * (C.1 - B.1) + b * (C.2 - B.2) := by
    simpa [add_comm, add_left_comm, add_assoc] using hsep
  have hdet_ge :
      1 ≤ B.1 * C.2 - B.2 * C.1 :=
    adjacentRightAbove_det_ge_one_of_northwest_axisUpper_actualSupport
      hcB'0 hsB'0 hcircleB' hB_right' hC_above hBsmall hCsmall hBCsmall hdot
      hunit (le_of_lt ha_neg) (le_of_lt hb_pos) hsep_axis
  linarith

/--
Triangle-area form of
`adjacentRightAbove_det_ge_one_of_axisUpper_disjoint`.
-/
lemma adjacentRightAbove_triangleArea_ge_half_of_axisUpper_disjoint
    {B C : Point} {cB sB : ℝ}
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C 1 0 → (1 : ℝ) / 2 ≤ z.2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hBC : Disjoint (openUnitSquare B cB sB) (openUnitSquare C 1 0)) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  have hdet :
      1 ≤ B.1 * C.2 - B.2 * C.1 :=
    adjacentRightAbove_det_ge_one_of_axisUpper_disjoint
      hcircleB hB_right hC_above hBsmall hCsmall hBCsmall
      hnonobtuse.1 hBC
  unfold triangleArea twiceTriangleArea signedTwiceTriangleArea
  have hdet_nonneg : 0 ≤ B.1 * C.2 - B.2 * C.1 := by linarith
  norm_num
  rw [abs_of_nonneg hdet_nonneg]
  linarith

/--
In the compact right/upper branch, a natural separating-axis inequality along
the right square's southeast-pointing displayed normal already forces the
signed determinant to be at least `1`.

If the determinant were below `1`, the preceding separator-direction lemma
would forbid this southeast unit normal.
-/
lemma adjacentRightAbove_det_ge_one_of_rightOrientation_relativeNegSecondSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : 0 ≤ sB)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hsep :
      ((1 : ℝ) + |cC * cB + sC * sB| + |-(cC * sB) + sC * cB|) / 2 ≤
        (C.1 - B.1) * sB - (C.2 - B.2) * cB) :
    1 ≤ B.1 * C.2 - B.2 * C.1 := by
  by_contra hnot
  have hdet : B.1 * C.2 - B.2 * C.1 < 1 := lt_of_not_ge hnot
  have hunit : sB ^ 2 + (-cB) ^ 2 = 1 := by nlinarith [hcircleB]
  have hsupport :
      (|sB * cB + (-cB) * sB| + |-(sB * sB) + (-cB) * cB|) / 2
          + (|sB * cC + (-cB) * sC| + |-(sB * sC) + (-cB) * cC|) / 2
        ≤ sB * (C.1 - B.1) + (-cB) * (C.2 - B.2) := by
    have hleft :
        (|sB * cB + (-cB) * sB| + |-(sB * sB) + (-cB) * cB|) / 2
            + (|sB * cC + (-cB) * sC| + |-(sB * sC) + (-cB) * cC|) / 2 =
          ((1 : ℝ) + |cC * cB + sC * sB| + |-(cC * sB) + sC * cB|) / 2 := by
      rw [linearFunctional_halfWidth_negSecondAxis_self hcircleB,
        linearFunctional_halfWidth_negSecondAxis_other (c := cB) (s := sB)
          (c' := cC) (s' := sC)]
      ring
    have hrhs :
        sB * (C.1 - B.1) + (-cB) * (C.2 - B.2) =
          (C.1 - B.1) * sB - (C.2 - B.2) * cB := by ring
    rwa [hleft, hrhs]
  have hnot_southeast :=
    adjacentRightAbove_unitSeparator_not_southeast_of_det_lt_one
      hcircleB hcircleC hB_right hC_above hBsmall hCsmall hdot hdet hunit hsupport
  exact hnot_southeast ⟨hsB0, by linarith⟩

/--
Triangle-area form of
`adjacentRightAbove_det_ge_one_of_rightOrientation_relativeNegSecondSep`.
-/
lemma adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_relativeNegSecondSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : 0 ≤ sB)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hsep :
      ((1 : ℝ) + |cC * cB + sC * sB| + |-(cC * sB) + sC * cB|) / 2 ≤
        (C.1 - B.1) * sB - (C.2 - B.2) * cB) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  have hdet :
      1 ≤ B.1 * C.2 - B.2 * C.1 :=
    adjacentRightAbove_det_ge_one_of_rightOrientation_relativeNegSecondSep
      hcB0 hsB0 hcircleB hcircleC hB_right hC_above hBsmall hCsmall hdot hsep
  unfold triangleArea twiceTriangleArea signedTwiceTriangleArea
  have hdet_nonneg : 0 ≤ B.1 * C.2 - B.2 * C.1 := by linarith
  norm_num
  rw [abs_of_nonneg hdet_nonneg]
  linarith

/--
Upper-square analogue of
`adjacentRightAbove_det_ge_one_of_rightOrientation_relativeNegSecondSep`.

The separating direction is again the southeast-oriented displayed second
normal, now for the upper square.
-/
lemma adjacentRightAbove_det_ge_one_of_upperOrientation_relativeNegSecondSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcC0 : 0 ≤ cC) (hsC0 : 0 ≤ sC)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hsep :
      ((1 : ℝ) + |cB * cC + sB * sC| + |-(cB * sC) + sB * cC|) / 2 ≤
        -((B.1 - C.1) * sC) + (B.2 - C.2) * cC) :
    1 ≤ B.1 * C.2 - B.2 * C.1 := by
  by_contra hnot
  have hdet : B.1 * C.2 - B.2 * C.1 < 1 := lt_of_not_ge hnot
  have hunit : sC ^ 2 + (-cC) ^ 2 = 1 := by nlinarith [hcircleC]
  have hsupport :
      (|sC * cB + (-cC) * sB| + |-(sC * sB) + (-cC) * cB|) / 2
          + (|sC * cC + (-cC) * sC| + |-(sC * sC) + (-cC) * cC|) / 2
        ≤ sC * (C.1 - B.1) + (-cC) * (C.2 - B.2) := by
    have hleft :
        (|sC * cB + (-cC) * sB| + |-(sC * sB) + (-cC) * cB|) / 2
            + (|sC * cC + (-cC) * sC| + |-(sC * sC) + (-cC) * cC|) / 2 =
          ((1 : ℝ) + |cB * cC + sB * sC| + |-(cB * sC) + sB * cC|) / 2 := by
      rw [linearFunctional_halfWidth_negSecondAxis_other (c := cC) (s := sC)
          (c' := cB) (s' := sB),
        linearFunctional_halfWidth_negSecondAxis_self hcircleC]
      ring
    have hrhs :
        sC * (C.1 - B.1) + (-cC) * (C.2 - B.2) =
          -((B.1 - C.1) * sC) + (B.2 - C.2) * cC := by ring
    rwa [hleft, hrhs]
  have hnot_southeast :=
    adjacentRightAbove_unitSeparator_not_southeast_of_det_lt_one
      hcircleB hcircleC hB_right hC_above hBsmall hCsmall hdot hdet hunit hsupport
  exact hnot_southeast ⟨hsC0, by linarith⟩

/--
Triangle-area form of
`adjacentRightAbove_det_ge_one_of_upperOrientation_relativeNegSecondSep`.
-/
lemma adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_relativeNegSecondSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcC0 : 0 ≤ cC) (hsC0 : 0 ≤ sC)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hsep :
      ((1 : ℝ) + |cB * cC + sB * sC| + |-(cB * sC) + sB * cC|) / 2 ≤
        -((B.1 - C.1) * sC) + (B.2 - C.2) * cC) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  have hdet :
      1 ≤ B.1 * C.2 - B.2 * C.1 :=
    adjacentRightAbove_det_ge_one_of_upperOrientation_relativeNegSecondSep
      hcC0 hsC0 hcircleB hcircleC hB_right hC_above hBsmall hCsmall hdot hsep
  unfold triangleArea twiceTriangleArea signedTwiceTriangleArea
  have hdet_nonneg : 0 ≤ B.1 * C.2 - B.2 * C.1 := by linarith
  norm_num
  rw [abs_of_nonneg hdet_nonneg]
  linarith

/--
Point-level right/upper sign step for the positive local-coordinate adjacent
separation case.

If the determinant is still below `1`, the full non-obtuse endpoint conditions
force the center displacement from `B` to `C` to have negative horizontal and
positive vertical components.
-/
lemma adjacentRightAbove_det_lt_one_forces_delta_signs_of_beta
    {B C : Point} {cB sB cC sC c s : ℝ}
    (hc0 : 0 ≤ c) (hs0 : 0 ≤ s)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hbeta : 1 ≤ -(C.1 - B.1) * s + (C.2 - B.2) * c)
    (hdet : B.1 * C.2 - B.2 * C.1 < 1) :
    C.1 - B.1 < 0 ∧ 0 < C.2 - B.2 := by
  have hx : 1 ≤ B.1 :=
    center_firstCoord_ge_one_of_openUnitSquare_right_of_axisAligned
      (q := B) (c := cB) (s := sB) hcircleB hB_right
  have hv : 1 ≤ C.2 :=
    center_secondCoord_ge_one_of_openUnitSquare_above_of_axisAligned
      (q := C) (c := cC) (s := sC) hcircleC hC_above
  have hdotcoord : 0 ≤ B.1 * C.1 + B.2 * C.2 := by
    simpa [dotAt] using hnonobtuse.1
  have hleft : B.1 * (C.1 - B.1) + B.2 * (C.2 - B.2) ≤ 0 := by
    have hBdot : 0 ≤ dotAt B ((0, 0) : Point) C := hnonobtuse.2.1
    unfold dotAt at hBdot
    norm_num at hBdot
    linarith
  have hright :
      0 ≤ C.1 * (C.1 - B.1) + C.2 * (C.2 - B.2) := by
    have hCdot : 0 ≤ dotAt C ((0, 0) : Point) B := hnonobtuse.2.2
    unfold dotAt at hCdot
    norm_num at hCdot
    linarith
  exact rightUpper_det_lt_one_forces_delta_signs_of_beta
    (c := c) (s := s) (x := B.1) (y := B.2) (u := C.1) (v := C.2)
    hc0 hs0 hx hv hdotcoord hleft hright hbeta hdet

/--
Point-level determinant branch for same-orientation right/upper adjacent
outside squares with positive second local-coordinate separation.

This is a direct rotated-contact estimate for one common-orientation subcase:
the sharper support bounds, compact outside-center distance, and full
non-obtuse endpoint constraints imply the determinant lower bound without
using the false global coordinate gap.
-/
lemma adjacentRightAbove_det_ge_one_of_sameOrientation_localSep
    {B C : Point} {c s : ℝ}
    (hc0 : 0 ≤ c) (hs0 : 0 ≤ s)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B c s → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C c s → (1 : ℝ) / 2 ≤ z.2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hbeta : 1 ≤ -(C.1 - B.1) * s + (C.2 - B.2) * c) :
    1 ≤ B.1 * C.2 - B.2 * C.1 := by
  have hx : ((1 : ℝ) + c + s) / 2 ≤ B.1 :=
    center_firstCoord_ge_half_add_half_sum_of_openUnitSquare_right
      (q := B) (c := c) (s := s) hcircle hB_right
  have hv : ((1 : ℝ) + c + s) / 2 ≤ C.2 :=
    center_secondCoord_ge_half_add_half_sum_of_openUnitSquare_above
      (q := C) (c := c) (s := s) hcircle hC_above
  have hBCcoord : (C.1 - B.1) ^ 2 + (C.2 - B.2) ^ 2 ≤ 2 := by
    have hBCle : sqDistance B C ≤ 2 := le_of_lt hBCsmall
    simpa [sqDistance] using hBCle
  have hdotcoord : 0 ≤ B.1 * C.1 + B.2 * C.2 := by
    simpa [dotAt] using hnonobtuse.1
  have hleft : B.1 * (C.1 - B.1) + B.2 * (C.2 - B.2) ≤ 0 := by
    have hBdot : 0 ≤ dotAt B ((0, 0) : Point) C := hnonobtuse.2.1
    unfold dotAt at hBdot
    norm_num at hBdot
    linarith
  have hright :
      0 ≤ C.1 * (C.1 - B.1) + C.2 * (C.2 - B.2) := by
    have hCdot : 0 ≤ dotAt C ((0, 0) : Point) B := hnonobtuse.2.2
    unfold dotAt at hCdot
    norm_num at hCdot
    linarith
  exact rightUpper_det_ge_one_of_localSep
    (c := c) (s := s) (x := B.1) (y := B.2) (u := C.1) (v := C.2)
    hc0 hs0 hcircle hx hv hBCcoord hdotcoord hleft hright hbeta

/--
Triangle-area form of
`adjacentRightAbove_det_ge_one_of_sameOrientation_localSep`.
-/
lemma adjacentRightAbove_triangleArea_ge_half_of_sameOrientation_localSep
    {B C : Point} {c s : ℝ}
    (hc0 : 0 ≤ c) (hs0 : 0 ≤ s)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B c s → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C c s → (1 : ℝ) / 2 ≤ z.2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hbeta : 1 ≤ -(C.1 - B.1) * s + (C.2 - B.2) * c) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  have hdet : 1 ≤ B.1 * C.2 - B.2 * C.1 :=
    adjacentRightAbove_det_ge_one_of_sameOrientation_localSep
      hc0 hs0 hcircle hB_right hC_above hBCsmall hnonobtuse hbeta
  unfold triangleArea twiceTriangleArea signedTwiceTriangleArea
  have hdet_nonneg : 0 ≤ B.1 * C.2 - B.2 * C.1 := by linarith
  norm_num
  rw [abs_of_nonneg hdet_nonneg]
  linarith

/--
Point-level determinant branch for same-orientation right/upper adjacent
outside squares with positive first local-coordinate separation.

Unlike the positive second-coordinate branch, the signed determinant is not
forced to be positive here; the checked conclusion is the absolute determinant
bound in squared form.
-/
lemma adjacentRightAbove_det_sq_ge_one_of_sameOrientation_firstLocalSep
    {B C : Point} {c s : ℝ}
    (hc0 : 0 ≤ c) (hs0 : 0 ≤ s)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B c s → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C c s → (1 : ℝ) / 2 ≤ z.2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (halpha : 1 ≤ (C.1 - B.1) * c + (C.2 - B.2) * s) :
    1 ≤ (B.1 * C.2 - B.2 * C.1) ^ 2 := by
  have hx : ((1 : ℝ) + c + s) / 2 ≤ B.1 :=
    center_firstCoord_ge_half_add_half_sum_of_openUnitSquare_right
      (q := B) (c := c) (s := s) hcircle hB_right
  have hv : ((1 : ℝ) + c + s) / 2 ≤ C.2 :=
    center_secondCoord_ge_half_add_half_sum_of_openUnitSquare_above
      (q := C) (c := c) (s := s) hcircle hC_above
  have hBCcoord : (C.1 - B.1) ^ 2 + (C.2 - B.2) ^ 2 ≤ 2 := by
    have hBCle : sqDistance B C ≤ 2 := le_of_lt hBCsmall
    simpa [sqDistance] using hBCle
  have hleft : B.1 * (C.1 - B.1) + B.2 * (C.2 - B.2) ≤ 0 := by
    have hBdot : 0 ≤ dotAt B ((0, 0) : Point) C := hnonobtuse.2.1
    unfold dotAt at hBdot
    norm_num at hBdot
    linarith
  have hright :
      0 ≤ C.1 * (C.1 - B.1) + C.2 * (C.2 - B.2) := by
    have hCdot : 0 ≤ dotAt C ((0, 0) : Point) B := hnonobtuse.2.2
    unfold dotAt at hCdot
    norm_num at hCdot
    linarith
  exact rightUpper_det_sq_ge_one_of_firstLocalSep
    (c := c) (s := s) (x := B.1) (y := B.2) (u := C.1) (v := C.2)
    hc0 hs0 hcircle hx hv hBCcoord hleft hright halpha

/--
Triangle-area form of
`adjacentRightAbove_det_sq_ge_one_of_sameOrientation_firstLocalSep`.
-/
lemma adjacentRightAbove_triangleArea_ge_half_of_sameOrientation_firstLocalSep
    {B C : Point} {c s : ℝ}
    (hc0 : 0 ≤ c) (hs0 : 0 ≤ s)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B c s → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C c s → (1 : ℝ) / 2 ≤ z.2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (halpha : 1 ≤ (C.1 - B.1) * c + (C.2 - B.2) * s) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  exact triangleArea_origin_ge_half_of_det_sq_ge_one
    (adjacentRightAbove_det_sq_ge_one_of_sameOrientation_firstLocalSep
      hc0 hs0 hcircle hB_right hC_above hBCsmall hnonobtuse halpha)

/--
Point-level determinant branch for same-orientation right/upper adjacent
outside squares with negative second local-coordinate separation.
-/
lemma adjacentRightAbove_det_sq_ge_one_of_sameOrientation_negSecondLocalSep
    {B C : Point} {c s : ℝ}
    (hc0 : 0 ≤ c) (hs0 : 0 ≤ s)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B c s → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C c s → (1 : ℝ) / 2 ≤ z.2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hbeta_neg : 1 ≤ (C.1 - B.1) * s - (C.2 - B.2) * c) :
    1 ≤ (B.1 * C.2 - B.2 * C.1) ^ 2 := by
  have hx : ((1 : ℝ) + c + s) / 2 ≤ B.1 :=
    center_firstCoord_ge_half_add_half_sum_of_openUnitSquare_right
      (q := B) (c := c) (s := s) hcircle hB_right
  have hv : ((1 : ℝ) + c + s) / 2 ≤ C.2 :=
    center_secondCoord_ge_half_add_half_sum_of_openUnitSquare_above
      (q := C) (c := c) (s := s) hcircle hC_above
  have hleft : B.1 * (C.1 - B.1) + B.2 * (C.2 - B.2) ≤ 0 := by
    have hBdot : 0 ≤ dotAt B ((0, 0) : Point) C := hnonobtuse.2.1
    unfold dotAt at hBdot
    norm_num at hBdot
    linarith
  have hright :
      0 ≤ C.1 * (C.1 - B.1) + C.2 * (C.2 - B.2) := by
    have hCdot : 0 ≤ dotAt C ((0, 0) : Point) B := hnonobtuse.2.2
    unfold dotAt at hCdot
    norm_num at hCdot
    linarith
  exact rightUpper_det_sq_ge_one_of_negSecondLocalSep
    (c := c) (s := s) (x := B.1) (y := B.2) (u := C.1) (v := C.2)
    hc0 hs0 hcircle hx hv hleft hright hbeta_neg

/--
Triangle-area form of
`adjacentRightAbove_det_sq_ge_one_of_sameOrientation_negSecondLocalSep`.
-/
lemma adjacentRightAbove_triangleArea_ge_half_of_sameOrientation_negSecondLocalSep
    {B C : Point} {c s : ℝ}
    (hc0 : 0 ≤ c) (hs0 : 0 ≤ s)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B c s → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C c s → (1 : ℝ) / 2 ≤ z.2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hbeta_neg : 1 ≤ (C.1 - B.1) * s - (C.2 - B.2) * c) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  exact triangleArea_origin_ge_half_of_det_sq_ge_one
    (adjacentRightAbove_det_sq_ge_one_of_sameOrientation_negSecondLocalSep
      hc0 hs0 hcircle hB_right hC_above hnonobtuse hbeta_neg)

/--
Point-level determinant branch for same-orientation right/upper adjacent
outside squares with negative first local-coordinate separation.
-/
lemma adjacentRightAbove_det_sq_ge_one_of_sameOrientation_negFirstLocalSep
    {B C : Point} {c s : ℝ}
    (hc0 : 0 ≤ c) (hs0 : 0 ≤ s)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B c s → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C c s → (1 : ℝ) / 2 ≤ z.2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (halpha_neg : 1 ≤ -((C.1 - B.1) * c + (C.2 - B.2) * s)) :
    1 ≤ (B.1 * C.2 - B.2 * C.1) ^ 2 := by
  have hx : ((1 : ℝ) + c + s) / 2 ≤ B.1 :=
    center_firstCoord_ge_half_add_half_sum_of_openUnitSquare_right
      (q := B) (c := c) (s := s) hcircle hB_right
  have hv : ((1 : ℝ) + c + s) / 2 ≤ C.2 :=
    center_secondCoord_ge_half_add_half_sum_of_openUnitSquare_above
      (q := C) (c := c) (s := s) hcircle hC_above
  have hBCcoord : (C.1 - B.1) ^ 2 + (C.2 - B.2) ^ 2 ≤ 2 := by
    have hBCle : sqDistance B C ≤ 2 := le_of_lt hBCsmall
    simpa [sqDistance] using hBCle
  have hleft : B.1 * (C.1 - B.1) + B.2 * (C.2 - B.2) ≤ 0 := by
    have hBdot : 0 ≤ dotAt B ((0, 0) : Point) C := hnonobtuse.2.1
    unfold dotAt at hBdot
    norm_num at hBdot
    linarith
  have hright :
      0 ≤ C.1 * (C.1 - B.1) + C.2 * (C.2 - B.2) := by
    have hCdot : 0 ≤ dotAt C ((0, 0) : Point) B := hnonobtuse.2.2
    unfold dotAt at hCdot
    norm_num at hCdot
    linarith
  exact rightUpper_det_sq_ge_one_of_negFirstLocalSep
    (c := c) (s := s) (x := B.1) (y := B.2) (u := C.1) (v := C.2)
    hc0 hs0 hcircle hx hv hBCcoord hleft hright halpha_neg

/--
Triangle-area form of
`adjacentRightAbove_det_sq_ge_one_of_sameOrientation_negFirstLocalSep`.
-/
lemma adjacentRightAbove_triangleArea_ge_half_of_sameOrientation_negFirstLocalSep
    {B C : Point} {c s : ℝ}
    (hc0 : 0 ≤ c) (hs0 : 0 ≤ s)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B c s → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C c s → (1 : ℝ) / 2 ≤ z.2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (halpha_neg : 1 ≤ -((C.1 - B.1) * c + (C.2 - B.2) * s)) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  exact triangleArea_origin_ge_half_of_det_sq_ge_one
    (adjacentRightAbove_det_sq_ge_one_of_sameOrientation_negFirstLocalSep
      hc0 hs0 hcircle hB_right hC_above hBCsmall hnonobtuse halpha_neg)

/--
Point-level determinant branch for arbitrary outside orientations when the
right square supplies the separating displayed axis.

The upper square need not share the right square's orientation.  Instead of
assuming a common displayed orientation, the explicit height hypothesis says
that the upper center is at least the right square's displayed half-width past
the central square's upper supporting line.  This is the positive second local
coordinate branch.
-/
lemma adjacentRightAbove_det_ge_one_of_rightOrientation_localSep
    {B C : Point} {cB sB : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : 0 ≤ sB)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_height : ((1 : ℝ) + cB + sB) / 2 ≤ C.2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hbeta : 1 ≤ -(C.1 - B.1) * sB + (C.2 - B.2) * cB) :
    1 ≤ B.1 * C.2 - B.2 * C.1 := by
  have hx : ((1 : ℝ) + cB + sB) / 2 ≤ B.1 :=
    center_firstCoord_ge_half_add_half_sum_of_openUnitSquare_right
      (q := B) (c := cB) (s := sB) hcircleB hB_right
  have hBCcoord : (C.1 - B.1) ^ 2 + (C.2 - B.2) ^ 2 ≤ 2 := by
    have hBCle : sqDistance B C ≤ 2 := le_of_lt hBCsmall
    simpa [sqDistance] using hBCle
  have hdotcoord : 0 ≤ B.1 * C.1 + B.2 * C.2 := by
    simpa [dotAt] using hnonobtuse.1
  have hleft : B.1 * (C.1 - B.1) + B.2 * (C.2 - B.2) ≤ 0 := by
    have hBdot : 0 ≤ dotAt B ((0, 0) : Point) C := hnonobtuse.2.1
    unfold dotAt at hBdot
    norm_num at hBdot
    linarith
  have hright :
      0 ≤ C.1 * (C.1 - B.1) + C.2 * (C.2 - B.2) := by
    have hCdot : 0 ≤ dotAt C ((0, 0) : Point) B := hnonobtuse.2.2
    unfold dotAt at hCdot
    norm_num at hCdot
    linarith
  exact rightUpper_det_ge_one_of_localSep
    (c := cB) (s := sB) (x := B.1) (y := B.2) (u := C.1) (v := C.2)
    hcB0 hsB0 hcircleB hx hC_height hBCcoord hdotcoord hleft hright hbeta

/-- Triangle-area form of
`adjacentRightAbove_det_ge_one_of_rightOrientation_localSep`. -/
lemma adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_localSep
    {B C : Point} {cB sB : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : 0 ≤ sB)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_height : ((1 : ℝ) + cB + sB) / 2 ≤ C.2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hbeta : 1 ≤ -(C.1 - B.1) * sB + (C.2 - B.2) * cB) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  have hdet : 1 ≤ B.1 * C.2 - B.2 * C.1 :=
    adjacentRightAbove_det_ge_one_of_rightOrientation_localSep
      hcB0 hsB0 hcircleB hB_right hC_height hBCsmall hnonobtuse hbeta
  unfold triangleArea twiceTriangleArea signedTwiceTriangleArea
  have hdet_nonneg : 0 ≤ B.1 * C.2 - B.2 * C.1 := by linarith
  norm_num
  rw [abs_of_nonneg hdet_nonneg]
  linarith

/--
Point-level strengthened positive second local-coordinate branch for arbitrary
outside orientations.

Here the local separation in the right square's displayed axes reaches the
right square's own support threshold `(1 + cB + sB) / 2`.  This removes the
half-width comparison needed by
`adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_sep_of_halfWidth_le`
for this signed branch.
-/
lemma adjacentRightAbove_det_ge_one_of_rightOrientation_strongLocalSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : 0 ≤ sB)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hbeta :
      ((1 : ℝ) + cB + sB) / 2 ≤
        -(C.1 - B.1) * sB + (C.2 - B.2) * cB) :
    1 ≤ B.1 * C.2 - B.2 * C.1 := by
  have hx : ((1 : ℝ) + cB + sB) / 2 ≤ B.1 :=
    center_firstCoord_ge_half_add_half_sum_of_openUnitSquare_right
      (q := B) (c := cB) (s := sB) hcircleB hB_right
  have hv : 1 ≤ C.2 :=
    center_secondCoord_ge_one_of_openUnitSquare_above_of_axisAligned
      (q := C) (c := cC) (s := sC) hcircleC hC_above
  have hBCcoord : (C.1 - B.1) ^ 2 + (C.2 - B.2) ^ 2 ≤ 2 := by
    have hBCle : sqDistance B C ≤ 2 := le_of_lt hBCsmall
    simpa [sqDistance] using hBCle
  have hdotcoord : 0 ≤ B.1 * C.1 + B.2 * C.2 := by
    simpa [dotAt] using hnonobtuse.1
  have hleft : B.1 * (C.1 - B.1) + B.2 * (C.2 - B.2) ≤ 0 := by
    have hBdot : 0 ≤ dotAt B ((0, 0) : Point) C := hnonobtuse.2.1
    unfold dotAt at hBdot
    norm_num at hBdot
    linarith
  have hright :
      0 ≤ C.1 * (C.1 - B.1) + C.2 * (C.2 - B.2) := by
    have hCdot : 0 ≤ dotAt C ((0, 0) : Point) B := hnonobtuse.2.2
    unfold dotAt at hCdot
    norm_num at hCdot
    linarith
  exact rightUpper_det_ge_one_of_strongLocalSep
    (c := cB) (s := sB) (x := B.1) (y := B.2) (u := C.1) (v := C.2)
    hcB0 hsB0 hcircleB hx hv hBCcoord hdotcoord hleft hright hbeta

/-- Triangle-area form of
`adjacentRightAbove_det_ge_one_of_rightOrientation_strongLocalSep`. -/
lemma adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_strongLocalSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : 0 ≤ sB)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hbeta :
      ((1 : ℝ) + cB + sB) / 2 ≤
        -(C.1 - B.1) * sB + (C.2 - B.2) * cB) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  have hdet : 1 ≤ B.1 * C.2 - B.2 * C.1 :=
    adjacentRightAbove_det_ge_one_of_rightOrientation_strongLocalSep
      hcB0 hsB0 hcircleB hcircleC hB_right hC_above hBCsmall hnonobtuse hbeta
  unfold triangleArea twiceTriangleArea signedTwiceTriangleArea
  have hdet_nonneg : 0 ≤ B.1 * C.2 - B.2 * C.1 := by linarith
  norm_num
  rw [abs_of_nonneg hdet_nonneg]
  linarith

/--
Arbitrary-orientation right/upper branch with positive first local-coordinate
separation in the right square's displayed axes.
-/
lemma adjacentRightAbove_det_sq_ge_one_of_rightOrientation_firstLocalSep
    {B C : Point} {cB sB : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : 0 ≤ sB)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_height : ((1 : ℝ) + cB + sB) / 2 ≤ C.2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (halpha : 1 ≤ (C.1 - B.1) * cB + (C.2 - B.2) * sB) :
    1 ≤ (B.1 * C.2 - B.2 * C.1) ^ 2 := by
  have hx : ((1 : ℝ) + cB + sB) / 2 ≤ B.1 :=
    center_firstCoord_ge_half_add_half_sum_of_openUnitSquare_right
      (q := B) (c := cB) (s := sB) hcircleB hB_right
  have hBCcoord : (C.1 - B.1) ^ 2 + (C.2 - B.2) ^ 2 ≤ 2 := by
    have hBCle : sqDistance B C ≤ 2 := le_of_lt hBCsmall
    simpa [sqDistance] using hBCle
  have hleft : B.1 * (C.1 - B.1) + B.2 * (C.2 - B.2) ≤ 0 := by
    have hBdot : 0 ≤ dotAt B ((0, 0) : Point) C := hnonobtuse.2.1
    unfold dotAt at hBdot
    norm_num at hBdot
    linarith
  have hright :
      0 ≤ C.1 * (C.1 - B.1) + C.2 * (C.2 - B.2) := by
    have hCdot : 0 ≤ dotAt C ((0, 0) : Point) B := hnonobtuse.2.2
    unfold dotAt at hCdot
    norm_num at hCdot
    linarith
  exact rightUpper_det_sq_ge_one_of_firstLocalSep
    (c := cB) (s := sB) (x := B.1) (y := B.2) (u := C.1) (v := C.2)
    hcB0 hsB0 hcircleB hx hC_height hBCcoord hleft hright halpha

/-- Triangle-area form of
`adjacentRightAbove_det_sq_ge_one_of_rightOrientation_firstLocalSep`. -/
lemma adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_firstLocalSep
    {B C : Point} {cB sB : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : 0 ≤ sB)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_height : ((1 : ℝ) + cB + sB) / 2 ≤ C.2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (halpha : 1 ≤ (C.1 - B.1) * cB + (C.2 - B.2) * sB) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  exact triangleArea_origin_ge_half_of_det_sq_ge_one
    (adjacentRightAbove_det_sq_ge_one_of_rightOrientation_firstLocalSep
      hcB0 hsB0 hcircleB hB_right hC_height hBCsmall hnonobtuse halpha)

/--
Arbitrary-orientation right/upper branch with strengthened positive first
local-coordinate separation in the right square's displayed axes.

The upper square is only required to be genuinely above the normalized central
square; no comparison with its displayed vertical half-width is needed.
-/
lemma adjacentRightAbove_det_sq_ge_one_of_rightOrientation_strongFirstLocalSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : 0 ≤ sB)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (halpha :
      ((1 : ℝ) + cB + sB) / 2 ≤
        (C.1 - B.1) * cB + (C.2 - B.2) * sB) :
    1 ≤ (B.1 * C.2 - B.2 * C.1) ^ 2 := by
  have hx : ((1 : ℝ) + cB + sB) / 2 ≤ B.1 :=
    center_firstCoord_ge_half_add_half_sum_of_openUnitSquare_right
      (q := B) (c := cB) (s := sB) hcircleB hB_right
  have hv : 1 ≤ C.2 :=
    center_secondCoord_ge_one_of_openUnitSquare_above_of_axisAligned
      (q := C) (c := cC) (s := sC) hcircleC hC_above
  have hBCcoord : (C.1 - B.1) ^ 2 + (C.2 - B.2) ^ 2 ≤ 2 := by
    have hBCle : sqDistance B C ≤ 2 := le_of_lt hBCsmall
    simpa [sqDistance] using hBCle
  have hleft : B.1 * (C.1 - B.1) + B.2 * (C.2 - B.2) ≤ 0 := by
    have hBdot : 0 ≤ dotAt B ((0, 0) : Point) C := hnonobtuse.2.1
    unfold dotAt at hBdot
    norm_num at hBdot
    linarith
  have hright :
      0 ≤ C.1 * (C.1 - B.1) + C.2 * (C.2 - B.2) := by
    have hCdot : 0 ≤ dotAt C ((0, 0) : Point) B := hnonobtuse.2.2
    unfold dotAt at hCdot
    norm_num at hCdot
    linarith
  exact rightUpper_det_sq_ge_one_of_strongFirstLocalSep
    (c := cB) (s := sB) (x := B.1) (y := B.2) (u := C.1) (v := C.2)
    hcB0 hsB0 hcircleB hx hv hBCcoord hleft hright halpha

/-- Triangle-area form of
`adjacentRightAbove_det_sq_ge_one_of_rightOrientation_strongFirstLocalSep`. -/
lemma adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_strongFirstLocalSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : 0 ≤ sB)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (halpha :
      ((1 : ℝ) + cB + sB) / 2 ≤
        (C.1 - B.1) * cB + (C.2 - B.2) * sB) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  exact triangleArea_origin_ge_half_of_det_sq_ge_one
    (adjacentRightAbove_det_sq_ge_one_of_rightOrientation_strongFirstLocalSep
      hcB0 hsB0 hcircleB hcircleC hB_right hC_above hBCsmall hnonobtuse halpha)

/--
Arbitrary-orientation right/upper branch with negative second local-coordinate
separation in the right square's displayed axes.
-/
lemma adjacentRightAbove_det_sq_ge_one_of_rightOrientation_negSecondLocalSep
    {B C : Point} {cB sB : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : 0 ≤ sB)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_height : ((1 : ℝ) + cB + sB) / 2 ≤ C.2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hbeta_neg : 1 ≤ (C.1 - B.1) * sB - (C.2 - B.2) * cB) :
    1 ≤ (B.1 * C.2 - B.2 * C.1) ^ 2 := by
  have hx : ((1 : ℝ) + cB + sB) / 2 ≤ B.1 :=
    center_firstCoord_ge_half_add_half_sum_of_openUnitSquare_right
      (q := B) (c := cB) (s := sB) hcircleB hB_right
  have hleft : B.1 * (C.1 - B.1) + B.2 * (C.2 - B.2) ≤ 0 := by
    have hBdot : 0 ≤ dotAt B ((0, 0) : Point) C := hnonobtuse.2.1
    unfold dotAt at hBdot
    norm_num at hBdot
    linarith
  have hright :
      0 ≤ C.1 * (C.1 - B.1) + C.2 * (C.2 - B.2) := by
    have hCdot : 0 ≤ dotAt C ((0, 0) : Point) B := hnonobtuse.2.2
    unfold dotAt at hCdot
    norm_num at hCdot
    linarith
  exact rightUpper_det_sq_ge_one_of_negSecondLocalSep
    (c := cB) (s := sB) (x := B.1) (y := B.2) (u := C.1) (v := C.2)
    hcB0 hsB0 hcircleB hx hC_height hleft hright hbeta_neg

/-- Triangle-area form of
`adjacentRightAbove_det_sq_ge_one_of_rightOrientation_negSecondLocalSep`. -/
lemma adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_negSecondLocalSep
    {B C : Point} {cB sB : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : 0 ≤ sB)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_height : ((1 : ℝ) + cB + sB) / 2 ≤ C.2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hbeta_neg : 1 ≤ (C.1 - B.1) * sB - (C.2 - B.2) * cB) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  exact triangleArea_origin_ge_half_of_det_sq_ge_one
    (adjacentRightAbove_det_sq_ge_one_of_rightOrientation_negSecondLocalSep
      hcB0 hsB0 hcircleB hB_right hC_height hnonobtuse hbeta_neg)

/--
Arbitrary-orientation right/upper branch with strengthened negative second
local-coordinate separation in the right square's displayed axes.

The upper square only has to lie above the normalized central square; the
separation threshold supplies the missing displayed half-width.
-/
lemma adjacentRightAbove_det_sq_ge_one_of_rightOrientation_strongNegSecondLocalSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : 0 ≤ sB)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hbeta_neg :
      ((1 : ℝ) + cB + sB) / 2 ≤
        (C.1 - B.1) * sB - (C.2 - B.2) * cB) :
    1 ≤ (B.1 * C.2 - B.2 * C.1) ^ 2 := by
  have hx : ((1 : ℝ) + cB + sB) / 2 ≤ B.1 :=
    center_firstCoord_ge_half_add_half_sum_of_openUnitSquare_right
      (q := B) (c := cB) (s := sB) hcircleB hB_right
  have hv : 1 ≤ C.2 :=
    center_secondCoord_ge_one_of_openUnitSquare_above_of_axisAligned
      (q := C) (c := cC) (s := sC) hcircleC hC_above
  have hleft : B.1 * (C.1 - B.1) + B.2 * (C.2 - B.2) ≤ 0 := by
    have hBdot : 0 ≤ dotAt B ((0, 0) : Point) C := hnonobtuse.2.1
    unfold dotAt at hBdot
    norm_num at hBdot
    linarith
  have hright :
      0 ≤ C.1 * (C.1 - B.1) + C.2 * (C.2 - B.2) := by
    have hCdot : 0 ≤ dotAt C ((0, 0) : Point) B := hnonobtuse.2.2
    unfold dotAt at hCdot
    norm_num at hCdot
    linarith
  exact rightUpper_det_sq_ge_one_of_strongNegSecondLocalSep
    (c := cB) (s := sB) (x := B.1) (y := B.2) (u := C.1) (v := C.2)
    hcB0 hsB0 hcircleB hx hv hleft hright hbeta_neg

/-- Triangle-area form of
`adjacentRightAbove_det_sq_ge_one_of_rightOrientation_strongNegSecondLocalSep`. -/
lemma adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_strongNegSecondLocalSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : 0 ≤ sB)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hbeta_neg :
      ((1 : ℝ) + cB + sB) / 2 ≤
        (C.1 - B.1) * sB - (C.2 - B.2) * cB) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  exact triangleArea_origin_ge_half_of_det_sq_ge_one
    (adjacentRightAbove_det_sq_ge_one_of_rightOrientation_strongNegSecondLocalSep
      hcB0 hsB0 hcircleB hcircleC hB_right hC_above hnonobtuse hbeta_neg)

/--
Arbitrary-orientation right/upper branch with strengthened negative first
local-coordinate separation in the right square's displayed axes.

The separation threshold is the right square's own support threshold, so the
upper square only has to be genuinely above the normalized central square.  The
compact outside-center distance bound is still used in this signed branch.
-/
lemma adjacentRightAbove_det_sq_ge_one_of_rightOrientation_strongNegFirstLocalSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : 0 ≤ sB)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (halpha_neg :
      ((1 : ℝ) + cB + sB) / 2 ≤
        -((C.1 - B.1) * cB + (C.2 - B.2) * sB)) :
    1 ≤ (B.1 * C.2 - B.2 * C.1) ^ 2 := by
  have hx : ((1 : ℝ) + cB + sB) / 2 ≤ B.1 :=
    center_firstCoord_ge_half_add_half_sum_of_openUnitSquare_right
      (q := B) (c := cB) (s := sB) hcircleB hB_right
  have hv : 1 ≤ C.2 :=
    center_secondCoord_ge_one_of_openUnitSquare_above_of_axisAligned
      (q := C) (c := cC) (s := sC) hcircleC hC_above
  have hBCcoord : (C.1 - B.1) ^ 2 + (C.2 - B.2) ^ 2 ≤ 2 := by
    have hBCle : sqDistance B C ≤ 2 := le_of_lt hBCsmall
    simpa [sqDistance] using hBCle
  have hleft : B.1 * (C.1 - B.1) + B.2 * (C.2 - B.2) ≤ 0 := by
    have hBdot : 0 ≤ dotAt B ((0, 0) : Point) C := hnonobtuse.2.1
    unfold dotAt at hBdot
    norm_num at hBdot
    linarith
  have hright :
      0 ≤ C.1 * (C.1 - B.1) + C.2 * (C.2 - B.2) := by
    have hCdot : 0 ≤ dotAt C ((0, 0) : Point) B := hnonobtuse.2.2
    unfold dotAt at hCdot
    norm_num at hCdot
    linarith
  exact rightUpper_det_sq_ge_one_of_strongNegFirstLocalSep
    (c := cB) (s := sB) (x := B.1) (y := B.2) (u := C.1) (v := C.2)
    hcB0 hsB0 hcircleB hx hv hBCcoord hleft hright halpha_neg

/-- Triangle-area form of
`adjacentRightAbove_det_sq_ge_one_of_rightOrientation_strongNegFirstLocalSep`. -/
lemma adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_strongNegFirstLocalSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : 0 ≤ sB)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (halpha_neg :
      ((1 : ℝ) + cB + sB) / 2 ≤
        -((C.1 - B.1) * cB + (C.2 - B.2) * sB)) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  exact triangleArea_origin_ge_half_of_det_sq_ge_one
    (adjacentRightAbove_det_sq_ge_one_of_rightOrientation_strongNegFirstLocalSep
      hcB0 hsB0 hcircleB hcircleC hB_right hC_above hBCsmall hnonobtuse halpha_neg)

/--
Right/upper adjacent branch for arbitrary outside orientations when one of the
right square's displayed-axis separations reaches the right square's own support
threshold.

This packages the four strengthened signed branches into the endpoint needed by
the remaining adjacent-contact sliding/replacement argument.
-/
lemma adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_strongSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : 0 ≤ sB)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hsep :
      ((1 : ℝ) + cB + sB) / 2 ≤
          -(C.1 - B.1) * sB + (C.2 - B.2) * cB ∨
      ((1 : ℝ) + cB + sB) / 2 ≤
          (C.1 - B.1) * cB + (C.2 - B.2) * sB ∨
      ((1 : ℝ) + cB + sB) / 2 ≤
          (C.1 - B.1) * sB - (C.2 - B.2) * cB ∨
      ((1 : ℝ) + cB + sB) / 2 ≤
          -((C.1 - B.1) * cB + (C.2 - B.2) * sB)) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  rcases hsep with hbeta | hsep
  · exact adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_strongLocalSep
      hcB0 hsB0 hcircleB hcircleC hB_right hC_above hBCsmall hnonobtuse hbeta
  rcases hsep with halpha | hsep
  · exact adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_strongFirstLocalSep
      hcB0 hsB0 hcircleB hcircleC hB_right hC_above hBCsmall hnonobtuse halpha
  rcases hsep with hbeta_neg | halpha_neg
  · exact adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_strongNegSecondLocalSep
      hcB0 hsB0 hcircleB hcircleC hB_right hC_above hnonobtuse hbeta_neg
  · exact adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_strongNegFirstLocalSep
      hcB0 hsB0 hcircleB hcircleC hB_right hC_above hBCsmall hnonobtuse halpha_neg

/--
Right-square-axis branch at the natural relative-orientation projection
threshold.

If a future separating-axis argument supplies separation along one of the right
square's displayed axes by the sum of half-widths in that axis, then this lemma
bridges it to the support-threshold package whenever that projected half-width
dominates the right square's own central support half-width.
-/
lemma adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_relativeSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : 0 ≤ sB)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hwidth :
      cB + sB ≤ |cC * cB + sC * sB| + |-(cC * sB) + sC * cB|)
    (hsep :
      ((1 : ℝ) + |cC * cB + sC * sB| + |-(cC * sB) + sC * cB|) / 2 ≤
          |-(C.1 - B.1) * sB + (C.2 - B.2) * cB| ∨
      ((1 : ℝ) + |cC * cB + sC * sB| + |-(cC * sB) + sC * cB|) / 2 ≤
          |(C.1 - B.1) * cB + (C.2 - B.2) * sB|) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let H : ℝ := ((1 : ℝ) + cB + sB) / 2
  let Hrel : ℝ :=
    ((1 : ℝ) + |cC * cB + sC * sB| + |-(cC * sB) + sC * cB|) / 2
  have hH_le_Hrel : H ≤ Hrel := by
    dsimp [H, Hrel]
    nlinarith
  have hstrong :
      H ≤ -(C.1 - B.1) * sB + (C.2 - B.2) * cB ∨
      H ≤ (C.1 - B.1) * cB + (C.2 - B.2) * sB ∨
      H ≤ (C.1 - B.1) * sB - (C.2 - B.2) * cB ∨
      H ≤ -((C.1 - B.1) * cB + (C.2 - B.2) * sB) := by
    rcases hsep with hbeta_abs | halpha_abs
    · by_cases hbeta_nonneg :
          0 ≤ -(C.1 - B.1) * sB + (C.2 - B.2) * cB
      · exact Or.inl (by
          rw [abs_of_nonneg hbeta_nonneg] at hbeta_abs
          exact le_trans hH_le_Hrel hbeta_abs)
      · have hbeta_neg :
            -(C.1 - B.1) * sB + (C.2 - B.2) * cB < 0 :=
          lt_of_not_ge hbeta_nonneg
        exact Or.inr (Or.inr (Or.inl (by
          rw [abs_of_neg hbeta_neg] at hbeta_abs
          have hneg :
              - (-(C.1 - B.1) * sB + (C.2 - B.2) * cB) =
                (C.1 - B.1) * sB - (C.2 - B.2) * cB := by ring
          rw [hneg] at hbeta_abs
          exact le_trans hH_le_Hrel hbeta_abs)))
    · by_cases halpha_nonneg :
          0 ≤ (C.1 - B.1) * cB + (C.2 - B.2) * sB
      · exact Or.inr (Or.inl (by
          rw [abs_of_nonneg halpha_nonneg] at halpha_abs
          exact le_trans hH_le_Hrel halpha_abs))
      · have halpha_neg :
            (C.1 - B.1) * cB + (C.2 - B.2) * sB < 0 :=
          lt_of_not_ge halpha_nonneg
        exact Or.inr (Or.inr (Or.inr (by
          rw [abs_of_neg halpha_neg] at halpha_abs
          exact le_trans hH_le_Hrel halpha_abs)))
  exact adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_strongSep
    (B := B) (C := C) (cB := cB) (sB := sB) (cC := cC) (sC := sC)
    hcB0 hsB0 hcircleB hcircleC hB_right hC_above hBCsmall hnonobtuse
    (by simpa [H] using hstrong)

/--
Arbitrary-orientation right/upper branch with negative first local-coordinate
separation in the right square's displayed axes.
-/
lemma adjacentRightAbove_det_sq_ge_one_of_rightOrientation_negFirstLocalSep
    {B C : Point} {cB sB : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : 0 ≤ sB)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_height : ((1 : ℝ) + cB + sB) / 2 ≤ C.2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (halpha_neg : 1 ≤ -((C.1 - B.1) * cB + (C.2 - B.2) * sB)) :
    1 ≤ (B.1 * C.2 - B.2 * C.1) ^ 2 := by
  have hx : ((1 : ℝ) + cB + sB) / 2 ≤ B.1 :=
    center_firstCoord_ge_half_add_half_sum_of_openUnitSquare_right
      (q := B) (c := cB) (s := sB) hcircleB hB_right
  have hBCcoord : (C.1 - B.1) ^ 2 + (C.2 - B.2) ^ 2 ≤ 2 := by
    have hBCle : sqDistance B C ≤ 2 := le_of_lt hBCsmall
    simpa [sqDistance] using hBCle
  have hleft : B.1 * (C.1 - B.1) + B.2 * (C.2 - B.2) ≤ 0 := by
    have hBdot : 0 ≤ dotAt B ((0, 0) : Point) C := hnonobtuse.2.1
    unfold dotAt at hBdot
    norm_num at hBdot
    linarith
  have hright :
      0 ≤ C.1 * (C.1 - B.1) + C.2 * (C.2 - B.2) := by
    have hCdot : 0 ≤ dotAt C ((0, 0) : Point) B := hnonobtuse.2.2
    unfold dotAt at hCdot
    norm_num at hCdot
    linarith
  exact rightUpper_det_sq_ge_one_of_negFirstLocalSep
    (c := cB) (s := sB) (x := B.1) (y := B.2) (u := C.1) (v := C.2)
    hcB0 hsB0 hcircleB hx hC_height hBCcoord hleft hright halpha_neg

/-- Triangle-area form of
`adjacentRightAbove_det_sq_ge_one_of_rightOrientation_negFirstLocalSep`. -/
lemma adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_negFirstLocalSep
    {B C : Point} {cB sB : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : 0 ≤ sB)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_height : ((1 : ℝ) + cB + sB) / 2 ≤ C.2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (halpha_neg : 1 ≤ -((C.1 - B.1) * cB + (C.2 - B.2) * sB)) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  exact triangleArea_origin_ge_half_of_det_sq_ge_one
    (adjacentRightAbove_det_sq_ge_one_of_rightOrientation_negFirstLocalSep
      hcB0 hsB0 hcircleB hB_right hC_height hBCsmall hnonobtuse halpha_neg)

/--
Right/upper adjacent branch for arbitrary outside orientations when the
separating axis is one of the right square's displayed axes and that square's
horizontal half-width is no larger than the upper square's vertical half-width.

This is a checked subcase of the informal corner estimate: the remaining
contact/sliding proof only has to handle the complementary axis and half-width
choices.
-/
lemma adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_sep_of_halfWidth_le
    {B C : Point} {cB sB cC sC : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : 0 ≤ sB)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hwidth : cB + sB ≤ |cC| + |sC|)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hsep :
      1 ≤ -(C.1 - B.1) * sB + (C.2 - B.2) * cB ∨
      1 ≤ (C.1 - B.1) * cB + (C.2 - B.2) * sB ∨
      1 ≤ (C.1 - B.1) * sB - (C.2 - B.2) * cB ∨
      1 ≤ -((C.1 - B.1) * cB + (C.2 - B.2) * sB)) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  have hC_abs_height :
      ((1 : ℝ) + |cC| + |sC|) / 2 ≤ C.2 :=
    center_secondCoord_ge_half_add_half_abs_sum_of_openUnitSquare_above
      (q := C) (c := cC) (s := sC) hcircleC hC_above
  have hC_height : ((1 : ℝ) + cB + sB) / 2 ≤ C.2 := by
    nlinarith
  rcases hsep with hbeta | hsep
  · exact adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_localSep
      hcB0 hsB0 hcircleB hB_right hC_height hBCsmall hnonobtuse hbeta
  rcases hsep with halpha | hsep
  · exact adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_firstLocalSep
      hcB0 hsB0 hcircleB hB_right hC_height hBCsmall hnonobtuse halpha
  rcases hsep with hbeta_neg | halpha_neg
  · exact adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_negSecondLocalSep
      hcB0 hsB0 hcircleB hB_right hC_height hnonobtuse hbeta_neg
  · exact adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_negFirstLocalSep
      hcB0 hsB0 hcircleB hB_right hC_height hBCsmall hnonobtuse halpha_neg

private def swapCoords (p : Point) : Point := (p.2, p.1)

private lemma swapCoords_mem_openUnitSquare_iff
    (c s : ℝ) {p z : Point} :
    z ∈ openUnitSquare (swapCoords p) s c ↔
      swapCoords z ∈ openUnitSquare p c s := by
  dsimp [swapCoords, openUnitSquare]
  constructor
  · intro h
    constructor
    · convert h.1 using 2
      ring
    · have hcoord :
          -(z.2 - p.1) * s + (z.1 - p.2) * c =
            - (-(z.1 - p.2) * c + (z.2 - p.1) * s) := by ring
      rw [hcoord, abs_neg]
      exact h.2
  · intro h
    constructor
    · convert h.1 using 2
      ring
    · have hcoord :
          -(z.1 - p.2) * c + (z.2 - p.1) * s =
            - (-(z.2 - p.1) * s + (z.1 - p.2) * c) := by ring
      rw [hcoord, abs_neg]
      exact h.2

private lemma triangleArea_swapCoords_swap (B C : Point) :
    triangleArea ((0, 0) : Point) (swapCoords C) (swapCoords B) =
      triangleArea ((0, 0) : Point) B C := by
  unfold triangleArea twiceTriangleArea signedTwiceTriangleArea swapCoords
  simp only [sub_zero]
  have hdet : C.2 * B.1 - C.1 * B.2 = B.1 * C.2 - B.2 * C.1 := by ring
  rw [hdet]

private lemma sqDistance_swapCoords_swap (B C : Point) :
    sqDistance (swapCoords C) (swapCoords B) = sqDistance B C := by
  unfold sqDistance swapCoords
  ring

private lemma NonobtuseTriangle_swapCoords_swap
    {B C : Point} (h : NonobtuseTriangle ((0, 0) : Point) B C) :
    NonobtuseTriangle ((0, 0) : Point) (swapCoords C) (swapCoords B) := by
  have hswap := h.swap_right
  rcases hswap with ⟨hO, hC, hB⟩
  refine ⟨?_, ?_, ?_⟩ <;>
    dsimp [dotAt, swapCoords] at hO hC hB ⊢ <;> nlinarith

private lemma triangleArea_swapCoords_origin (B C : Point) :
    triangleArea ((0, 0) : Point) (swapCoords B) (swapCoords C) =
      triangleArea ((0, 0) : Point) B C := by
  unfold triangleArea twiceTriangleArea signedTwiceTriangleArea swapCoords
  simp only [sub_zero]
  have hdet : B.2 * C.1 - B.1 * C.2 =
      -(B.1 * C.2 - B.2 * C.1) := by
    ring
  rw [hdet, abs_neg]

private lemma sqDistance_swapCoords_origin (P : Point) :
    sqDistance ((0, 0) : Point) (swapCoords P) =
      sqDistance ((0, 0) : Point) P := by
  unfold sqDistance swapCoords
  ring

private lemma sqDistance_swapCoords (B C : Point) :
    sqDistance (swapCoords B) (swapCoords C) = sqDistance B C := by
  unfold sqDistance swapCoords
  ring

private lemma NonobtuseTriangle_swapCoords_origin
    {B C : Point} (h : NonobtuseTriangle ((0, 0) : Point) B C) :
    NonobtuseTriangle ((0, 0) : Point) (swapCoords B) (swapCoords C) := by
  rcases h with ⟨hO, hB, hC⟩
  refine ⟨?_, ?_, ?_⟩ <;>
    dsimp [dotAt, swapCoords] at hO hB hC ⊢ <;> nlinarith

private lemma swapCoords_mem_origin_openUnitSquare
    {z : Point}
    (hz : z ∈ openUnitSquare ((0, 0) : Point) 1 0) :
    swapCoords z ∈ openUnitSquare ((0, 0) : Point) 1 0 := by
  dsimp [swapCoords, openUnitSquare] at hz ⊢
  constructor
  · convert hz.2 using 2
    ring
  · convert hz.1 using 2
    ring

private lemma originCentralCrossing_swapCoords
    {q : Point} {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hcross : originCentralCrossing q c s) :
    originCentralCrossing (swapCoords q) s c := by
  have hcircle' : s ^ 2 + c ^ 2 = 1 := by
    nlinarith [hcircle]
  have hbox := (originCentralCrossing_iff_center_inside_support_box hcircle).1 hcross
  refine (originCentralCrossing_iff_center_inside_support_box hcircle').2 ?_
  dsimp [swapCoords]
  have hsum :
      ((1 : ℝ) + |s| + |c|) / 2 =
        ((1 : ℝ) + |c| + |s|) / 2 := by
    ring
  simpa [hsum] using ⟨hbox.2.2.1, hbox.2.2.2, hbox.1, hbox.2.1⟩

private lemma disjoint_origin_swapCoords_openUnitSquare
    {P : Point} {c s : ℝ}
    (h : Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare P c s)) :
    Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare (swapCoords P) s c) := by
  rw [Set.disjoint_left]
  intro z hz0 hzP
  exact Set.disjoint_left.mp h
    (swapCoords_mem_origin_openUnitSquare hz0)
    ((swapCoords_mem_openUnitSquare_iff c s (p := P) (z := z)).1 hzP)

private lemma disjoint_swapCoords_openUnitSquare
    {B C : Point} {cB sB cC sC : ℝ}
    (h : Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC)) :
    Disjoint (openUnitSquare (swapCoords B) sB cB)
      (openUnitSquare (swapCoords C) sC cC) := by
  rw [Set.disjoint_left]
  intro z hzB hzC
  exact Set.disjoint_left.mp h
    ((swapCoords_mem_openUnitSquare_iff cB sB (p := B) (z := z)).1 hzB)
    ((swapCoords_mem_openUnitSquare_iff cC sC (p := C) (z := z)).1 hzC)

/--
Right/upper adjacent branch for arbitrary outside orientations when the
separating axis is one of the upper square's displayed axes and that square's
vertical half-width is no larger than the right square's horizontal half-width.

This is the coordinate-transpose companion to
`adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_sep_of_halfWidth_le`.
-/
lemma adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_sep_of_halfWidth_le
    {B C : Point} {cB sB cC sC : ℝ}
    (hcC0 : 0 ≤ cC) (hsC0 : 0 ≤ sC)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hwidth : cC + sC ≤ |cB| + |sB|)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hsep :
      1 ≤ (B.1 - C.1) * sC - (B.2 - C.2) * cC ∨
      1 ≤ (B.1 - C.1) * cC + (B.2 - C.2) * sC ∨
      1 ≤ -((B.1 - C.1) * sC) + (B.2 - C.2) * cC ∨
      1 ≤ -((B.1 - C.1) * cC + (B.2 - C.2) * sC)) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := swapCoords C
  let C' : Point := swapCoords B
  have hB'_right :
      ∀ {z : Point}, z ∈ openUnitSquare B' sC cC → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    have hzC : swapCoords z ∈ openUnitSquare C cC sC := by
      exact (swapCoords_mem_openUnitSquare_iff cC sC (p := C) (z := z)).1
        (by simpa [B'] using hz)
    have h := hC_above hzC
    simpa [swapCoords] using h
  have hC'_above :
      ∀ {z : Point}, z ∈ openUnitSquare C' sB cB → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    have hzB : swapCoords z ∈ openUnitSquare B cB sB := by
      exact (swapCoords_mem_openUnitSquare_iff cB sB (p := B) (z := z)).1
        (by simpa [C'] using hz)
    have h := hB_right hzB
    simpa [swapCoords] using h
  have hcircleB' : sC ^ 2 + cC ^ 2 = 1 := by nlinarith [hcircleC]
  have hcircleC' : sB ^ 2 + cB ^ 2 = 1 := by nlinarith [hcircleB]
  have hwidth' : sC + cC ≤ |sB| + |cB| := by nlinarith [hwidth]
  have hBCsmall' : sqDistance B' C' < 2 := by
    simpa [B', C', sqDistance_swapCoords_swap B C] using hBCsmall
  have hnonobtuse' : NonobtuseTriangle ((0, 0) : Point) B' C' := by
    simpa [B', C'] using NonobtuseTriangle_swapCoords_swap hnonobtuse
  have hsep' :
      1 ≤ -(C'.1 - B'.1) * cC + (C'.2 - B'.2) * sC ∨
      1 ≤ (C'.1 - B'.1) * sC + (C'.2 - B'.2) * cC ∨
      1 ≤ (C'.1 - B'.1) * cC - (C'.2 - B'.2) * sC ∨
      1 ≤ -((C'.1 - B'.1) * sC + (C'.2 - B'.2) * cC) := by
    rcases hsep with hsep | hsep
    · exact Or.inl (by dsimp [B', C', swapCoords]; convert hsep using 1; ring)
    rcases hsep with hsep | hsep
    · exact Or.inr
        (Or.inl (by dsimp [B', C', swapCoords]; convert hsep using 1; ring))
    rcases hsep with hsep | hsep
    · exact Or.inr
        (Or.inr
          (Or.inl (by dsimp [B', C', swapCoords]; convert hsep using 1; ring)))
    · exact Or.inr
        (Or.inr
          (Or.inr (by dsimp [B', C', swapCoords]; convert hsep using 1; ring)))
  have harea' : (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_sep_of_halfWidth_le
      (B := B') (C := C') (cB := sC) (sB := cC) (cC := sB) (sC := cB)
      hsC0 hcC0 hcircleB' hcircleC' hwidth' hB'_right hC'_above
      hBCsmall' hnonobtuse' hsep'
  simpa [B', C', triangleArea_swapCoords_swap B C] using harea'

/--
Coordinate-transposed strengthened positive local-coordinate branch.

The upper square supplies the separating displayed axis, and the separation
reaches the upper square's own support threshold.
-/
lemma adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_strongLocalSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcC0 : 0 ≤ cC) (hsC0 : 0 ≤ sC)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hsep :
      ((1 : ℝ) + cC + sC) / 2 ≤
        (B.1 - C.1) * sC - (B.2 - C.2) * cC) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := swapCoords C
  let C' : Point := swapCoords B
  have hB'_right :
      ∀ {z : Point}, z ∈ openUnitSquare B' sC cC → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    have hzC : swapCoords z ∈ openUnitSquare C cC sC := by
      exact (swapCoords_mem_openUnitSquare_iff cC sC (p := C) (z := z)).1
        (by simpa [B'] using hz)
    have h := hC_above hzC
    simpa [swapCoords] using h
  have hC'_above :
      ∀ {z : Point}, z ∈ openUnitSquare C' sB cB → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    have hzB : swapCoords z ∈ openUnitSquare B cB sB := by
      exact (swapCoords_mem_openUnitSquare_iff cB sB (p := B) (z := z)).1
        (by simpa [C'] using hz)
    have h := hB_right hzB
    simpa [swapCoords] using h
  have hcircleB' : sC ^ 2 + cC ^ 2 = 1 := by nlinarith [hcircleC]
  have hcircleC' : sB ^ 2 + cB ^ 2 = 1 := by nlinarith [hcircleB]
  have hBCsmall' : sqDistance B' C' < 2 := by
    simpa [B', C', sqDistance_swapCoords_swap B C] using hBCsmall
  have hnonobtuse' : NonobtuseTriangle ((0, 0) : Point) B' C' := by
    simpa [B', C'] using NonobtuseTriangle_swapCoords_swap hnonobtuse
  have hsep' :
      ((1 : ℝ) + sC + cC) / 2 ≤
        -(C'.1 - B'.1) * cC + (C'.2 - B'.2) * sC := by
    dsimp [B', C', swapCoords]
    convert hsep using 1 <;> ring
  have harea' : (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_strongLocalSep
      (B := B') (C := C') (cB := sC) (sB := cC) (cC := sB) (sC := cB)
      hsC0 hcC0 hcircleB' hcircleC' hB'_right hC'_above hBCsmall'
      hnonobtuse' hsep'
  simpa [B', C', triangleArea_swapCoords_swap B C] using harea'

/--
Coordinate-transposed strengthened positive first local-coordinate branch.

The upper square supplies the separating displayed axis, and the separation in
its side direction reaches the upper square's own support threshold.
-/
lemma adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_strongFirstLocalSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcC0 : 0 ≤ cC) (hsC0 : 0 ≤ sC)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hsep :
      ((1 : ℝ) + cC + sC) / 2 ≤
        (B.1 - C.1) * cC + (B.2 - C.2) * sC) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := swapCoords C
  let C' : Point := swapCoords B
  have hB'_right :
      ∀ {z : Point}, z ∈ openUnitSquare B' sC cC → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    have hzC : swapCoords z ∈ openUnitSquare C cC sC := by
      exact (swapCoords_mem_openUnitSquare_iff cC sC (p := C) (z := z)).1
        (by simpa [B'] using hz)
    have h := hC_above hzC
    simpa [swapCoords] using h
  have hC'_above :
      ∀ {z : Point}, z ∈ openUnitSquare C' sB cB → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    have hzB : swapCoords z ∈ openUnitSquare B cB sB := by
      exact (swapCoords_mem_openUnitSquare_iff cB sB (p := B) (z := z)).1
        (by simpa [C'] using hz)
    have h := hB_right hzB
    simpa [swapCoords] using h
  have hcircleB' : sC ^ 2 + cC ^ 2 = 1 := by nlinarith [hcircleC]
  have hcircleC' : sB ^ 2 + cB ^ 2 = 1 := by nlinarith [hcircleB]
  have hBCsmall' : sqDistance B' C' < 2 := by
    simpa [B', C', sqDistance_swapCoords_swap B C] using hBCsmall
  have hnonobtuse' : NonobtuseTriangle ((0, 0) : Point) B' C' := by
    simpa [B', C'] using NonobtuseTriangle_swapCoords_swap hnonobtuse
  have hsep' :
      ((1 : ℝ) + sC + cC) / 2 ≤
        (C'.1 - B'.1) * sC + (C'.2 - B'.2) * cC := by
    dsimp [B', C', swapCoords]
    convert hsep using 1 <;> ring
  have harea' : (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_strongFirstLocalSep
      (B := B') (C := C') (cB := sC) (sB := cC) (cC := sB) (sC := cB)
      hsC0 hcC0 hcircleB' hcircleC' hB'_right hC'_above hBCsmall'
      hnonobtuse' hsep'
  simpa [B', C', triangleArea_swapCoords_swap B C] using harea'

/--
Coordinate-transposed strengthened negative second local-coordinate branch.

The upper square supplies the separating displayed axis, and the negative
second local-coordinate separation reaches that square's own support
threshold.
-/
lemma adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_strongNegSecondLocalSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcC0 : 0 ≤ cC) (hsC0 : 0 ≤ sC)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hsep :
      ((1 : ℝ) + cC + sC) / 2 ≤
        -((B.1 - C.1) * sC) + (B.2 - C.2) * cC) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := swapCoords C
  let C' : Point := swapCoords B
  have hB'_right :
      ∀ {z : Point}, z ∈ openUnitSquare B' sC cC → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    have hzC : swapCoords z ∈ openUnitSquare C cC sC := by
      exact (swapCoords_mem_openUnitSquare_iff cC sC (p := C) (z := z)).1
        (by simpa [B'] using hz)
    have h := hC_above hzC
    simpa [swapCoords] using h
  have hC'_above :
      ∀ {z : Point}, z ∈ openUnitSquare C' sB cB → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    have hzB : swapCoords z ∈ openUnitSquare B cB sB := by
      exact (swapCoords_mem_openUnitSquare_iff cB sB (p := B) (z := z)).1
        (by simpa [C'] using hz)
    have h := hB_right hzB
    simpa [swapCoords] using h
  have hcircleB' : sC ^ 2 + cC ^ 2 = 1 := by nlinarith [hcircleC]
  have hcircleC' : sB ^ 2 + cB ^ 2 = 1 := by nlinarith [hcircleB]
  have hnonobtuse' : NonobtuseTriangle ((0, 0) : Point) B' C' := by
    simpa [B', C'] using NonobtuseTriangle_swapCoords_swap hnonobtuse
  have hsep' :
      ((1 : ℝ) + sC + cC) / 2 ≤
        (C'.1 - B'.1) * cC - (C'.2 - B'.2) * sC := by
    dsimp [B', C', swapCoords]
    convert hsep using 1 <;> ring
  have harea' : (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_strongNegSecondLocalSep
      (B := B') (C := C') (cB := sC) (sB := cC) (cC := sB) (sC := cB)
      hsC0 hcC0 hcircleB' hcircleC' hB'_right hC'_above hnonobtuse' hsep'
  simpa [B', C', triangleArea_swapCoords_swap B C] using harea'

/--
Coordinate-transposed strengthened negative first local-coordinate branch.

The upper square supplies the separating displayed axis, and the negative first
local-coordinate separation reaches that square's own support threshold.
-/
lemma adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_strongNegFirstLocalSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcC0 : 0 ≤ cC) (hsC0 : 0 ≤ sC)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hsep :
      ((1 : ℝ) + cC + sC) / 2 ≤
        -((B.1 - C.1) * cC + (B.2 - C.2) * sC)) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := swapCoords C
  let C' : Point := swapCoords B
  have hB'_right :
      ∀ {z : Point}, z ∈ openUnitSquare B' sC cC → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    have hzC : swapCoords z ∈ openUnitSquare C cC sC := by
      exact (swapCoords_mem_openUnitSquare_iff cC sC (p := C) (z := z)).1
        (by simpa [B'] using hz)
    have h := hC_above hzC
    simpa [swapCoords] using h
  have hC'_above :
      ∀ {z : Point}, z ∈ openUnitSquare C' sB cB → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    have hzB : swapCoords z ∈ openUnitSquare B cB sB := by
      exact (swapCoords_mem_openUnitSquare_iff cB sB (p := B) (z := z)).1
        (by simpa [C'] using hz)
    have h := hB_right hzB
    simpa [swapCoords] using h
  have hcircleB' : sC ^ 2 + cC ^ 2 = 1 := by nlinarith [hcircleC]
  have hcircleC' : sB ^ 2 + cB ^ 2 = 1 := by nlinarith [hcircleB]
  have hBCsmall' : sqDistance B' C' < 2 := by
    simpa [B', C', sqDistance_swapCoords_swap B C] using hBCsmall
  have hnonobtuse' : NonobtuseTriangle ((0, 0) : Point) B' C' := by
    simpa [B', C'] using NonobtuseTriangle_swapCoords_swap hnonobtuse
  have hsep' :
      ((1 : ℝ) + sC + cC) / 2 ≤
        -((C'.1 - B'.1) * sC + (C'.2 - B'.2) * cC) := by
    dsimp [B', C', swapCoords]
    convert hsep using 1 <;> ring
  have harea' : (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_strongNegFirstLocalSep
      (B := B') (C := C') (cB := sC) (sB := cC) (cC := sB) (sC := cB)
      hsC0 hcC0 hcircleB' hcircleC' hB'_right hC'_above hBCsmall'
      hnonobtuse' hsep'
  simpa [B', C', triangleArea_swapCoords_swap B C] using harea'

/--
Coordinate-transposed support-threshold package for the upper square's displayed
axes.

This is the upper-square-axis counterpart of
`adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_strongSep`.
-/
lemma adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_strongSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcC0 : 0 ≤ cC) (hsC0 : 0 ≤ sC)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hsep :
      ((1 : ℝ) + cC + sC) / 2 ≤
          (B.1 - C.1) * sC - (B.2 - C.2) * cC ∨
      ((1 : ℝ) + cC + sC) / 2 ≤
          (B.1 - C.1) * cC + (B.2 - C.2) * sC ∨
      ((1 : ℝ) + cC + sC) / 2 ≤
          -((B.1 - C.1) * sC) + (B.2 - C.2) * cC ∨
      ((1 : ℝ) + cC + sC) / 2 ≤
          -((B.1 - C.1) * cC + (B.2 - C.2) * sC)) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  rcases hsep with hsep | hsep
  · exact adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_strongLocalSep
      hcC0 hsC0 hcircleB hcircleC hB_right hC_above hBCsmall hnonobtuse hsep
  rcases hsep with hsep | hsep
  · exact adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_strongFirstLocalSep
      hcC0 hsC0 hcircleB hcircleC hB_right hC_above hBCsmall hnonobtuse hsep
  rcases hsep with hsep | hsep
  · exact adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_strongNegSecondLocalSep
      hcC0 hsC0 hcircleB hcircleC hB_right hC_above hnonobtuse hsep
  · exact adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_strongNegFirstLocalSep
      hcC0 hsC0 hcircleB hcircleC hB_right hC_above hBCsmall hnonobtuse hsep

/--
Upper-square-axis branch at the natural relative-orientation projection
threshold.

This is the coordinate-transposed analogue of
`adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_relativeSep`.
-/
lemma adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_relativeSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcC0 : 0 ≤ cC) (hsC0 : 0 ≤ sC)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hwidth :
      cC + sC ≤ |cB * cC + sB * sC| + |-(cB * sC) + sB * cC|)
    (hsep :
      ((1 : ℝ) + |cB * cC + sB * sC| + |-(cB * sC) + sB * cC|) / 2 ≤
          |(B.1 - C.1) * sC - (B.2 - C.2) * cC| ∨
      ((1 : ℝ) + |cB * cC + sB * sC| + |-(cB * sC) + sB * cC|) / 2 ≤
          |(B.1 - C.1) * cC + (B.2 - C.2) * sC|) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let H : ℝ := ((1 : ℝ) + cC + sC) / 2
  let Hrel : ℝ :=
    ((1 : ℝ) + |cB * cC + sB * sC| + |-(cB * sC) + sB * cC|) / 2
  have hH_le_Hrel : H ≤ Hrel := by
    dsimp [H, Hrel]
    nlinarith
  have hstrong :
      H ≤ (B.1 - C.1) * sC - (B.2 - C.2) * cC ∨
      H ≤ (B.1 - C.1) * cC + (B.2 - C.2) * sC ∨
      H ≤ -((B.1 - C.1) * sC) + (B.2 - C.2) * cC ∨
      H ≤ -((B.1 - C.1) * cC + (B.2 - C.2) * sC) := by
    rcases hsep with hbeta_abs | halpha_abs
    · by_cases hbeta_nonneg :
          0 ≤ (B.1 - C.1) * sC - (B.2 - C.2) * cC
      · exact Or.inl (by
          rw [abs_of_nonneg hbeta_nonneg] at hbeta_abs
          exact le_trans hH_le_Hrel hbeta_abs)
      · have hbeta_neg :
            (B.1 - C.1) * sC - (B.2 - C.2) * cC < 0 :=
          lt_of_not_ge hbeta_nonneg
        exact Or.inr (Or.inr (Or.inl (by
          rw [abs_of_neg hbeta_neg] at hbeta_abs
          have hneg :
              -((B.1 - C.1) * sC - (B.2 - C.2) * cC) =
                -((B.1 - C.1) * sC) + (B.2 - C.2) * cC := by ring
          rw [hneg] at hbeta_abs
          exact le_trans hH_le_Hrel hbeta_abs)))
    · by_cases halpha_nonneg :
          0 ≤ (B.1 - C.1) * cC + (B.2 - C.2) * sC
      · exact Or.inr (Or.inl (by
          rw [abs_of_nonneg halpha_nonneg] at halpha_abs
          exact le_trans hH_le_Hrel halpha_abs))
      · have halpha_neg :
            (B.1 - C.1) * cC + (B.2 - C.2) * sC < 0 :=
          lt_of_not_ge halpha_nonneg
        exact Or.inr (Or.inr (Or.inr (by
          rw [abs_of_neg halpha_neg] at halpha_abs
          exact le_trans hH_le_Hrel halpha_abs)))
  exact adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_strongSep
    (B := B) (C := C) (cB := cB) (sB := sB) (cC := cC) (sC := sC)
    hcC0 hsC0 hcircleB hcircleC hB_right hC_above hBCsmall hnonobtuse
    (by simpa [H] using hstrong)

/--
Axis-aligned extremal corner calculation used by the restored center-area
argument.

After reducing to the case where one outside square is on the right of the
central square and the other is above it, this is the horizontal-separation
case for the two outside axis-aligned unit squares.  The side bounds
`x ^ 2 + y ^ 2 < 2` and `u ^ 2 + v ^ 2 < 2` are the reduced
all-center-distances-`< sqrt 2` branch.
-/
lemma axisAlignedCorner_det_ge_one_of_horizontal_gap
    {x y u v : ℝ}
    (hx : 1 ≤ x) (hv : 1 ≤ v)
    (hB : x ^ 2 + y ^ 2 < 2)
    (_hC : u ^ 2 + v ^ 2 < 2)
    (hdot : 0 ≤ x * u + y * v)
    (hgap : 1 ≤ x - u) :
    1 ≤ x * v - y * u := by
  have hx0 : 0 ≤ x := by linarith
  have hv0 : 0 ≤ v := by linarith
  have hvpos : 0 < v := by linarith
  have hxv_ge : x ≤ x * v := by
    nlinarith [mul_le_mul_of_nonneg_left hv hx0]
  by_cases hu_nonpos : u ≤ 0
  · have hxu_nonpos : x * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx0 hu_nonpos
    have hyv_nonneg : 0 ≤ y * v := by nlinarith
    have hy_nonneg : 0 ≤ y := by
      exact nonneg_of_mul_nonneg_right (by simpa [mul_comm] using hyv_nonneg) hvpos
    have hyu_nonpos : y * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hy_nonneg hu_nonpos
    nlinarith
  · have hu_nonneg : 0 ≤ u := le_of_lt (lt_of_not_ge hu_nonpos)
    have hu_le : u ≤ x - 1 := by linarith
    have hy_le_one : y ≤ 1 := by
      have hysq_lt : y ^ 2 < 1 := by nlinarith
      nlinarith [sq_nonneg (y - 1)]
    have hyu_le_u : y * u ≤ u := by
      nlinarith [mul_le_mul_of_nonneg_right hy_le_one hu_nonneg]
    have hyu_le : y * u ≤ x - 1 := by linarith
    nlinarith

/--
Axis-aligned extremal corner calculation, vertical-separation case.
-/
lemma axisAlignedCorner_det_ge_one_of_vertical_gap
    {x y u v : ℝ}
    (hx : 1 ≤ x) (hv : 1 ≤ v)
    (_hB : x ^ 2 + y ^ 2 < 2)
    (hC : u ^ 2 + v ^ 2 < 2)
    (hdot : 0 ≤ x * u + y * v)
    (hgap : 1 ≤ v - y) :
    1 ≤ x * v - y * u := by
  have hx0 : 0 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hv0 : 0 ≤ v := by linarith
  have hxv_ge : v ≤ x * v := by
    nlinarith [mul_le_mul_of_nonneg_right hx hv0]
  by_cases hy_nonpos : y ≤ 0
  · have hyv_nonpos : y * v ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hy_nonpos hv0
    have hxu_nonneg : 0 ≤ x * u := by nlinarith
    have hu_nonneg : 0 ≤ u := by
      exact nonneg_of_mul_nonneg_left (by simpa [mul_comm] using hxu_nonneg) hxpos
    have hyu_nonpos : y * u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hy_nonpos hu_nonneg
    nlinarith
  · have hy_nonneg : 0 ≤ y := le_of_lt (lt_of_not_ge hy_nonpos)
    have hy_le : y ≤ v - 1 := by linarith
    have hu_le_one : u ≤ 1 := by
      have husq_lt : u ^ 2 < 1 := by nlinarith
      nlinarith [sq_nonneg (u - 1)]
    have hyu_le_y : y * u ≤ y := by
      nlinarith [mul_le_mul_of_nonneg_left hu_le_one hy_nonneg]
    have hyu_le : y * u ≤ v - 1 := by linarith
    nlinarith

/-- Membership in an axis-aligned open unit square, expanded in coordinates. -/
lemma mem_axisAligned_openUnitSquare_iff
    {p q : Point} :
    q ∈ openUnitSquare p 1 0 ↔
      |q.1 - p.1| < (1 : ℝ) / 2 ∧ |q.2 - p.2| < (1 : ℝ) / 2 := by
  unfold openUnitSquare
  norm_num

/--
Disjoint axis-aligned open unit squares have centers separated by at least one
unit in one coordinate.
-/
lemma axisAligned_openUnitSquare_disjoint_coordinate_sep
    {p q : Point}
    (hdisj : Disjoint (openUnitSquare p 1 0) (openUnitSquare q 1 0)) :
    1 ≤ |q.1 - p.1| ∨ 1 ≤ |q.2 - p.2| := by
  by_contra hnot
  have hxlt : |q.1 - p.1| < 1 := by
    exact lt_of_not_ge (fun hx => hnot (Or.inl hx))
  have hylt : |q.2 - p.2| < 1 := by
    exact lt_of_not_ge (fun hy => hnot (Or.inr hy))
  let m : Point := ((p.1 + q.1) / 2, (p.2 + q.2) / 2)
  have hm_p : m ∈ openUnitSquare p 1 0 := by
    rw [mem_axisAligned_openUnitSquare_iff]
    constructor
    · have hcoord : m.1 - p.1 = (q.1 - p.1) / 2 := by
        dsimp [m]
        ring
      rw [hcoord, abs_div]
      norm_num
      nlinarith
    · have hcoord : m.2 - p.2 = (q.2 - p.2) / 2 := by
        dsimp [m]
        ring
      rw [hcoord, abs_div]
      norm_num
      nlinarith
  have hm_q : m ∈ openUnitSquare q 1 0 := by
    rw [mem_axisAligned_openUnitSquare_iff]
    constructor
    · have hcoord : m.1 - q.1 = (p.1 - q.1) / 2 := by
        dsimp [m]
        ring
      rw [hcoord, abs_div]
      norm_num
      have hxlt' : |p.1 - q.1| < 1 := by
        simpa [abs_sub_comm] using hxlt
      nlinarith
    · have hcoord : m.2 - q.2 = (p.2 - q.2) / 2 := by
        dsimp [m]
        ring
      rw [hcoord, abs_div]
      norm_num
      have hylt' : |p.2 - q.2| < 1 := by
        simpa [abs_sub_comm] using hylt
      nlinarith
  exact (Set.disjoint_left.mp hdisj hm_p hm_q)

/--
In the normalized axis-aligned corner branch, disjointness of the two outside
axis-aligned unit squares gives the oriented coordinate gap used by the corner
determinant estimate.
-/
lemma axisAlignedCorner_gap_of_disjoint_outside
    {x y u v : ℝ}
    (hx : 1 ≤ x) (hv : 1 ≤ v)
    (hB : x ^ 2 + y ^ 2 < 2)
    (hC : u ^ 2 + v ^ 2 < 2)
    (hBC :
      Disjoint (openUnitSquare ((x, y) : Point) 1 0)
        (openUnitSquare ((u, v) : Point) 1 0)) :
    1 ≤ x - u ∨ 1 ≤ v - y := by
  have hsep :
      1 ≤ |u - x| ∨ 1 ≤ |v - y| := by
    simpa using
      axisAligned_openUnitSquare_disjoint_coordinate_sep
        (p := ((x, y) : Point)) (q := ((u, v) : Point)) hBC
  rcases hsep with hxsep | hysep
  · by_cases hux : 0 ≤ u - x
    · exfalso
      have hu_ge : 1 ≤ u - x := by
        simpa [abs_of_nonneg hux] using hxsep
      have hu_two : 2 ≤ u := by linarith
      nlinarith [sq_nonneg (u - 2), sq_nonneg (v - 1)]
    · have hux_nonpos : u - x ≤ 0 := le_of_not_ge hux
      have hxgap : 1 ≤ x - u := by
        rw [abs_of_nonpos hux_nonpos] at hxsep
        linarith
      exact Or.inl hxgap
  · by_cases hvy : 0 ≤ v - y
    · have hygap : 1 ≤ v - y := by
        simpa [abs_of_nonneg hvy] using hysep
      exact Or.inr hygap
    · exfalso
      have hvy_nonpos : v - y ≤ 0 := le_of_not_ge hvy
      have hy_ge : 1 ≤ y - v := by
        rw [abs_of_nonpos hvy_nonpos] at hysep
        linarith
      have hy_two : 2 ≤ y := by linarith
      nlinarith [sq_nonneg (y - 2), sq_nonneg (x - 1)]

/--
Axis-aligned extremal corner calculation, packaged as a triangle-area bound.

The normalized centers are `A = (0,0)`, `B = (x,y)`, and `C = (u,v)`, with
`B` beyond the right side of the central square and `C` beyond the upper side.
The final hypothesis is the coordinate separation forced by the two outside
axis-aligned unit squares.
-/
lemma axisAlignedCorner_triangleArea_ge_half
    {x y u v : ℝ}
    (hx : 1 ≤ x) (hv : 1 ≤ v)
    (hB : x ^ 2 + y ^ 2 < 2)
    (hC : u ^ 2 + v ^ 2 < 2)
    (hdot : 0 ≤ x * u + y * v)
    (hgap : 1 ≤ x - u ∨ 1 ≤ v - y) :
    (1 : ℝ) / 2 ≤
      triangleArea ((0, 0) : Point) ((x, y) : Point) ((u, v) : Point) := by
  have hdet : 1 ≤ x * v - y * u := by
    rcases hgap with hgap | hgap
    · exact axisAlignedCorner_det_ge_one_of_horizontal_gap
        hx hv hB hC hdot hgap
    · exact axisAlignedCorner_det_ge_one_of_vertical_gap
        hx hv hB hC hdot hgap
  unfold triangleArea twiceTriangleArea signedTwiceTriangleArea
  have hdet_nonneg : 0 ≤ x * v - y * u := by linarith
  simp only [sub_zero]
  rw [abs_of_nonneg hdet_nonneg]
  norm_num
  linarith

/--
Point-level adjacent-side branch with the remaining coordinate gap explicit.

The central square is normalized to the axis-aligned unit square centered at
the origin.  The outside squares may be arbitrarily rotated: all that is used
from their support-side hypotheses is the center-coordinate bound.  The
unproved geometric reduction still has to supply the final coordinate gap
`1 ≤ B.1 - C.1 ∨ 1 ≤ C.2 - B.2` from the rotated contact configuration.
-/
lemma adjacentRightAbove_triangleArea_ge_half_of_coordinate_gap
    {B C : Point} {cB sB cC sC : ℝ}
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hgap : 1 ≤ B.1 - C.1 ∨ 1 ≤ C.2 - B.2) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  have hx : 1 ≤ B.1 :=
    center_firstCoord_ge_one_of_openUnitSquare_right_of_axisAligned
      (q := B) (c := cB) (s := sB) hcircleB hB_right
  have hv : 1 ≤ C.2 :=
    center_secondCoord_ge_one_of_openUnitSquare_above_of_axisAligned
      (q := C) (c := cC) (s := sC) hcircleC hC_above
  have hBcoord : B.1 ^ 2 + B.2 ^ 2 < 2 := by
    simpa [sqDistance] using hBsmall
  have hCcoord : C.1 ^ 2 + C.2 ^ 2 < 2 := by
    simpa [sqDistance] using hCsmall
  have hdotcoord : 0 ≤ B.1 * C.1 + B.2 * C.2 := by
    simpa [dotAt] using hdot
  exact axisAlignedCorner_triangleArea_ge_half
    (x := B.1) (y := B.2) (u := C.1) (v := C.2)
    hx hv hBcoord hCcoord hdotcoord hgap

private lemma triangleArea_reflectFirstCoord_origin (B C : Point) :
    triangleArea ((0, 0) : Point)
        ((-B.1, B.2) : Point) ((-C.1, C.2) : Point) =
      triangleArea ((0, 0) : Point) B C := by
  unfold triangleArea twiceTriangleArea signedTwiceTriangleArea
  simp only [sub_zero]
  have hdet :
      (-B.1) * C.2 - B.2 * (-C.1) =
        -(B.1 * C.2 - B.2 * C.1) := by
    ring
  rw [hdet, abs_neg]

private lemma triangleArea_reflectSecondCoord_origin (B C : Point) :
    triangleArea ((0, 0) : Point)
        ((B.1, -B.2) : Point) ((C.1, -C.2) : Point) =
      triangleArea ((0, 0) : Point) B C := by
  unfold triangleArea twiceTriangleArea signedTwiceTriangleArea
  simp only [sub_zero]
  have hdet :
      B.1 * (-C.2) - (-B.2) * C.1 =
        -(B.1 * C.2 - B.2 * C.1) := by
    ring
  rw [hdet, abs_neg]

private lemma triangleArea_reflectBothCoords_origin (B C : Point) :
    triangleArea ((0, 0) : Point)
        ((-B.1, -B.2) : Point) ((-C.1, -C.2) : Point) =
      triangleArea ((0, 0) : Point) B C := by
  unfold triangleArea twiceTriangleArea signedTwiceTriangleArea
  simp only [sub_zero]
  have hdet :
      (-B.1) * (-C.2) - (-B.2) * (-C.1) =
        B.1 * C.2 - B.2 * C.1 := by
    ring
  rw [hdet]

private lemma sqDistance_reflectFirst_origin (P : Point) :
    sqDistance ((0, 0) : Point) ((-P.1, P.2) : Point) =
      sqDistance ((0, 0) : Point) P := by
  unfold sqDistance
  ring

private lemma sqDistance_reflectSecond_origin (P : Point) :
    sqDistance ((0, 0) : Point) ((P.1, -P.2) : Point) =
      sqDistance ((0, 0) : Point) P := by
  unfold sqDistance
  ring

private lemma sqDistance_reflectBoth_origin (P : Point) :
    sqDistance ((0, 0) : Point) ((-P.1, -P.2) : Point) =
      sqDistance ((0, 0) : Point) P := by
  unfold sqDistance
  ring

private lemma sqDistance_reflectFirst (B C : Point) :
    sqDistance ((-B.1, B.2) : Point) ((-C.1, C.2) : Point) =
      sqDistance B C := by
  unfold sqDistance
  ring

private lemma sqDistance_reflectSecond (B C : Point) :
    sqDistance ((B.1, -B.2) : Point) ((C.1, -C.2) : Point) =
      sqDistance B C := by
  unfold sqDistance
  ring

private lemma sqDistance_reflectBoth (B C : Point) :
    sqDistance ((-B.1, -B.2) : Point) ((-C.1, -C.2) : Point) =
      sqDistance B C := by
  unfold sqDistance
  ring

/--
Adjacent left/upper branch with the remaining coordinate gap explicit.
-/
lemma adjacentLeftAbove_triangleArea_ge_half_of_coordinate_gap
    {B C : Point} {cB sB cC sC : ℝ}
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_left :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → z.1 ≤ -(1 : ℝ) / 2)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hgap : 1 ≤ C.1 - B.1 ∨ 1 ≤ C.2 - B.2) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  have hx : 1 ≤ -B.1 := by
    have hB : B.1 ≤ -1 :=
      center_firstCoord_le_neg_one_of_openUnitSquare_left_of_axisAligned
        (q := B) (c := cB) (s := sB) hcircleB hB_left
    linarith
  have hv : 1 ≤ C.2 :=
    center_secondCoord_ge_one_of_openUnitSquare_above_of_axisAligned
      (q := C) (c := cC) (s := sC) hcircleC hC_above
  have hBcoord : (-B.1) ^ 2 + B.2 ^ 2 < 2 := by
    simpa [sqDistance] using hBsmall
  have hCcoord : (-C.1) ^ 2 + C.2 ^ 2 < 2 := by
    simpa [sqDistance] using hCsmall
  have hdotcoord : 0 ≤ (-B.1) * (-C.1) + B.2 * C.2 := by
    dsimp [dotAt] at hdot ⊢
    nlinarith
  have hgap' : 1 ≤ -B.1 - -C.1 ∨ 1 ≤ C.2 - B.2 := by
    rcases hgap with hgap | hgap
    · exact Or.inl (by linarith)
    · exact Or.inr hgap
  have harea :=
    axisAlignedCorner_triangleArea_ge_half
      (x := -B.1) (y := B.2) (u := -C.1) (v := C.2)
      hx hv hBcoord hCcoord hdotcoord hgap'
  simpa [triangleArea_reflectFirstCoord_origin B C] using harea

/--
Adjacent right/lower branch with the remaining coordinate gap explicit.
-/
lemma adjacentRightBelow_triangleArea_ge_half_of_coordinate_gap
    {B C : Point} {cB sB cC sC : ℝ}
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_below :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → z.2 ≤ -(1 : ℝ) / 2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hgap : 1 ≤ B.1 - C.1 ∨ 1 ≤ B.2 - C.2) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  have hx : 1 ≤ B.1 :=
    center_firstCoord_ge_one_of_openUnitSquare_right_of_axisAligned
      (q := B) (c := cB) (s := sB) hcircleB hB_right
  have hv : 1 ≤ -C.2 := by
    have hC : C.2 ≤ -1 :=
      center_secondCoord_le_neg_one_of_openUnitSquare_below_of_axisAligned
        (q := C) (c := cC) (s := sC) hcircleC hC_below
    linarith
  have hBcoord : B.1 ^ 2 + (-B.2) ^ 2 < 2 := by
    simpa [sqDistance] using hBsmall
  have hCcoord : C.1 ^ 2 + (-C.2) ^ 2 < 2 := by
    simpa [sqDistance] using hCsmall
  have hdotcoord : 0 ≤ B.1 * C.1 + (-B.2) * (-C.2) := by
    dsimp [dotAt] at hdot ⊢
    nlinarith
  have hgap' : 1 ≤ B.1 - C.1 ∨ 1 ≤ -C.2 - -B.2 := by
    rcases hgap with hgap | hgap
    · exact Or.inl hgap
    · exact Or.inr (by linarith)
  have harea :=
    axisAlignedCorner_triangleArea_ge_half
      (x := B.1) (y := -B.2) (u := C.1) (v := -C.2)
      hx hv hBcoord hCcoord hdotcoord hgap'
  simpa [triangleArea_reflectSecondCoord_origin B C] using harea

/--
Adjacent left/lower branch with the remaining coordinate gap explicit.
-/
lemma adjacentLeftBelow_triangleArea_ge_half_of_coordinate_gap
    {B C : Point} {cB sB cC sC : ℝ}
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_left :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → z.1 ≤ -(1 : ℝ) / 2)
    (hC_below :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → z.2 ≤ -(1 : ℝ) / 2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hgap : 1 ≤ C.1 - B.1 ∨ 1 ≤ B.2 - C.2) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  have hx : 1 ≤ -B.1 := by
    have hB : B.1 ≤ -1 :=
      center_firstCoord_le_neg_one_of_openUnitSquare_left_of_axisAligned
        (q := B) (c := cB) (s := sB) hcircleB hB_left
    linarith
  have hv : 1 ≤ -C.2 := by
    have hC : C.2 ≤ -1 :=
      center_secondCoord_le_neg_one_of_openUnitSquare_below_of_axisAligned
        (q := C) (c := cC) (s := sC) hcircleC hC_below
    linarith
  have hBcoord : (-B.1) ^ 2 + (-B.2) ^ 2 < 2 := by
    simpa [sqDistance] using hBsmall
  have hCcoord : (-C.1) ^ 2 + (-C.2) ^ 2 < 2 := by
    simpa [sqDistance] using hCsmall
  have hdotcoord : 0 ≤ (-B.1) * (-C.1) + (-B.2) * (-C.2) := by
    dsimp [dotAt] at hdot ⊢
    nlinarith
  have hgap' : 1 ≤ -B.1 - -C.1 ∨ 1 ≤ -C.2 - -B.2 := by
    rcases hgap with hgap | hgap
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have harea :=
    axisAlignedCorner_triangleArea_ge_half
      (x := -B.1) (y := -B.2) (u := -C.1) (v := -C.2)
      hx hv hBcoord hCcoord hdotcoord hgap'
  simpa [triangleArea_reflectBothCoords_origin B C] using harea

/--
Axis-aligned extremal corner branch for actual axis-aligned outside squares.
-/
lemma axisAlignedCorner_triangleArea_ge_half_of_disjoint_axisAligned
    {x y u v : ℝ}
    (hx : 1 ≤ x) (hv : 1 ≤ v)
    (hB : x ^ 2 + y ^ 2 < 2)
    (hC : u ^ 2 + v ^ 2 < 2)
    (hdot : 0 ≤ x * u + y * v)
    (hBC :
      Disjoint (openUnitSquare ((x, y) : Point) 1 0)
        (openUnitSquare ((u, v) : Point) 1 0)) :
    (1 : ℝ) / 2 ≤
      triangleArea ((0, 0) : Point) ((x, y) : Point) ((u, v) : Point) := by
  exact axisAlignedCorner_triangleArea_ge_half hx hv hB hC hdot
    (axisAlignedCorner_gap_of_disjoint_outside hx hv hB hC hBC)

/--
Point-level normalized axis-aligned corner branch.

The central square is the axis-aligned open unit square centered at the origin.
The two outside axis-aligned unit squares are assumed to lie beyond its right
and upper supporting sides.  Together with their mutual disjointness, the
all-center-distances-`< sqrt 2` bounds, and the non-obtuse angle at the origin,
the center triangle has area at least `1 / 2`.
-/
lemma axisAlignedCorner_triangleArea_ge_half_of_sideSeparated_axisAligned
    {B C : Point}
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B 1 0 → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C 1 0 → (1 : ℝ) / 2 ≤ z.2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hBC : Disjoint (openUnitSquare B 1 0) (openUnitSquare C 1 0)) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  have hx : 1 ≤ B.1 :=
    center_firstCoord_ge_one_of_openUnitSquare_right_of_axisAligned
      (q := B) (c := 1) (s := 0) (by norm_num) hB_right
  have hv : 1 ≤ C.2 :=
    center_secondCoord_ge_one_of_openUnitSquare_above_of_axisAligned
      (q := C) (c := 1) (s := 0) (by norm_num) hC_above
  have hBcoord : B.1 ^ 2 + B.2 ^ 2 < 2 := by
    simpa [sqDistance] using hBsmall
  have hCcoord : C.1 ^ 2 + C.2 ^ 2 < 2 := by
    simpa [sqDistance] using hCsmall
  have hdotcoord : 0 ≤ B.1 * C.1 + B.2 * C.2 := by
    simpa [dotAt] using hdot
  have hBCcoord :
      Disjoint (openUnitSquare ((B.1, B.2) : Point) 1 0)
        (openUnitSquare ((C.1, C.2) : Point) 1 0) := by
    simpa using hBC
  simpa using
    axisAlignedCorner_triangleArea_ge_half_of_disjoint_axisAligned
      (x := B.1) (y := B.2) (u := C.1) (v := C.2)
      hx hv hBcoord hCcoord hdotcoord hBCcoord

/--
Algebraic upper-bound span step from Corollary
`cor:exact-four-square-sheared-threshold`.

The three-center obstruction supplies the first hypothesis, and the preceding
last-gap estimate supplies the second one from center distance.
-/
theorem fourSquareShearedUpperSpanLower
    {P₀ P₁ P₂ P₃ : Point} {w : ℝ}
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (h01 : P₀.2 ≤ P₁.2) (h12 : P₁.2 ≤ P₂.2) (h23 : P₂.2 ≤ P₃.2)
    (htriple : 1 / w ≤ verticalSpan3 P₀ P₁ P₂)
    (hhorizontal : |P₃.1 - P₂.1| ≤ w)
    (hdist : 1 ≤ sqDistance P₂ P₃) :
    1 / w + Real.sqrt (1 - w ^ 2) ≤ P₃.2 - P₀.2 := by
  have htriple_span : verticalSpan3 P₀ P₁ P₂ = P₂.2 - P₀.2 :=
    verticalSpan3_eq_right_sub_left_of_le h01 h12
  have htriple_gap : 1 / w ≤ P₂.2 - P₀.2 := by
    simpa [htriple_span] using htriple
  have hlast : Real.sqrt (1 - w ^ 2) ≤ P₃.2 - P₂.2 :=
    vertical_gap_ge_sqrt_one_sub_sq_of_sqDistance_ge_one
      hw0 hw1 hhorizontal h23 hdist
  linarith

/--
The full center-area statement from `doc/chapters/nmax_two_obstructions.tex`,
expressed against the coordinate notions in this file.

The first conditional reductions below take `CenterAreaCompactBranch`;
later normalized-input wrappers use `AxisAlignedCentralCompactBranch`, which is
reduced to this compact branch by
`centerAreaCompactBranch_of_axisAlignedCentralCompactBranch`.  In either case,
`centerAreaLemma_of_compactBranch` reconstructs this full statement using the
already checked metric branch.
-/
def CenterAreaLemma : Prop :=
  ∀ {A B C : Point} {cA sA cB sB cC sC : ℝ},
    cA ^ 2 + sA ^ 2 = 1 →
    cB ^ 2 + sB ^ 2 = 1 →
    cC ^ 2 + sC ^ 2 = 1 →
    Disjoint (openUnitSquare A cA sA) (openUnitSquare B cB sB) →
    Disjoint (openUnitSquare A cA sA) (openUnitSquare C cC sC) →
    Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC) →
    NonobtuseTriangle A B C →
    (1 : ℝ) / 2 ≤ triangleArea A B C

/--
The exact remaining compact branch of the quoted center-area lemma.

The metric branch above proves the center-area conclusion as soon as one
squared center distance is at least `2`.  Thus this is the only branch not yet
proved directly in Lean: all three squared center distances are strictly below
`2`, while pairwise disjointness still gives them all at least `1`.
-/
def CenterAreaCompactBranch : Prop :=
  ∀ {A B C : Point} {cA sA cB sB cC sC : ℝ},
    cA ^ 2 + sA ^ 2 = 1 →
    cB ^ 2 + sB ^ 2 = 1 →
    cC ^ 2 + sC ^ 2 = 1 →
    Disjoint (openUnitSquare A cA sA) (openUnitSquare B cB sB) →
    Disjoint (openUnitSquare A cA sA) (openUnitSquare C cC sC) →
    Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC) →
    NonobtuseTriangle A B C →
    sqDistance A B < 2 →
    sqDistance A C < 2 →
    sqDistance B C < 2 →
    (1 : ℝ) / 2 ≤ triangleArea A B C

/--
The quoted center-area lemma is equivalent to its compact branch, because the
large-distance branch has already been checked by
`centerArea_metricBranch_of_sqDistance_ge_two`.
-/
theorem centerAreaLemma_of_compactBranch
    (hcompact : CenterAreaCompactBranch) : CenterAreaLemma := by
  intro A B C cA sA cB sB cC sC hcircleA hcircleB hcircleC hAB hAC hBC hnonobtuse
  by_cases hABlarge : 2 ≤ sqDistance A B
  · exact centerArea_metricBranch_of_sqDistance_ge_two
      hcircleA hcircleB hcircleC hAB hAC hBC hnonobtuse
      (Or.inl hABlarge)
  by_cases hAClarge : 2 ≤ sqDistance A C
  · exact centerArea_metricBranch_of_sqDistance_ge_two
      hcircleA hcircleB hcircleC hAB hAC hBC hnonobtuse
      (Or.inr (Or.inl hAClarge))
  by_cases hBClarge : 2 ≤ sqDistance B C
  · exact centerArea_metricBranch_of_sqDistance_ge_two
      hcircleA hcircleB hcircleC hAB hAC hBC hnonobtuse
      (Or.inr (Or.inr hBClarge))
  exact hcompact hcircleA hcircleB hcircleC hAB hAC hBC hnonobtuse
    (lt_of_not_ge hABlarge) (lt_of_not_ge hAClarge) (lt_of_not_ge hBClarge)

/--
Conversely, the full center-area lemma immediately supplies the compact branch.
Together with `centerAreaLemma_of_compactBranch`, this records the exact current
formal gap.
-/
theorem centerAreaCompactBranch_of_centerAreaLemma
    (hcenterArea : CenterAreaLemma) : CenterAreaCompactBranch := by
  intro A B C cA sA cB sB cC sC hcircleA hcircleB hcircleC hAB hAC hBC
    hnonobtuse _hABlt _hAClt _hBClt
  exact hcenterArea hcircleA hcircleB hcircleC hAB hAC hBC hnonobtuse

/--
The formal reduction behind Theorem `thm:three-square-thin`.

The only geometric input is the compact branch of the center-area lemma; the
large-distance branch is supplied by `centerAreaLemma_of_compactBranch`.
-/
theorem no_three_openUnitSquare_centers_in_one_by_s_of_centerArea
    (hcompact : CenterAreaCompactBranch)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    {A B C : Point} {cA sA cB sB cC sC : ℝ}
    (hA : A ∈ RectangleScore.rectangle 1 s)
    (hB : B ∈ RectangleScore.rectangle 1 s)
    (hC : C ∈ RectangleScore.rectangle 1 s)
    (hcircleA : cA ^ 2 + sA ^ 2 = 1)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hAB : Disjoint (openUnitSquare A cA sA) (openUnitSquare B cB sB))
    (hAC : Disjoint (openUnitSquare A cA sA) (openUnitSquare C cC sC))
    (hBC : Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC)) :
    False := by
  have hcenterArea : CenterAreaLemma := centerAreaLemma_of_compactBranch hcompact
  have hABge : 1 ≤ sqDistance A B := by
    simpa [sqDistance] using
      center_sq_distance_ge_one_of_disjoint_openUnitSquare hcircleA hcircleB hAB
  have hACge : 1 ≤ sqDistance A C := by
    simpa [sqDistance] using
      center_sq_distance_ge_one_of_disjoint_openUnitSquare hcircleA hcircleC hAC
  have hBCge : 1 ≤ sqDistance B C := by
    simpa [sqDistance] using
      center_sq_distance_ge_one_of_disjoint_openUnitSquare hcircleB hcircleC hBC
  have hABlt : sqDistance A B < 2 :=
    sqDistance_lt_two_of_mem_one_by_s hs0 hs1 hA hB
  have hAClt : sqDistance A C < 2 :=
    sqDistance_lt_two_of_mem_one_by_s hs0 hs1 hA hC
  have hBClt : sqDistance B C < 2 :=
    sqDistance_lt_two_of_mem_one_by_s hs0 hs1 hB hC
  have hnonobtuse : NonobtuseTriangle A B C :=
    nonobtuse_of_sqDistance_ge_one_lt_two hABge hACge hBCge hABlt hAClt hBClt
  have harea_low : (1 : ℝ) / 2 ≤ triangleArea A B C :=
    hcenterArea hcircleA hcircleB hcircleC hAB hAC hBC hnonobtuse
  have harea_high : triangleArea A B C ≤ (1 : ℝ) * s / 2 :=
    triangleArea_le_rectangle (a := 1) (b := s) (p := A) (q := B) (r := C)
      (by norm_num) hs0 hA hB hC
  have harea_lt : triangleArea A B C < (1 : ℝ) / 2 := by
    nlinarith
  exact not_lt_of_ge harea_low harea_lt

/--
The formal reduction behind Theorem `thm:area-diameter-three-square`.

Assuming only the compact branch of the center-area lemma, no three
pairwise-disjoint rotated unit-square interiors can have centers in an
`a × b` rectangle when `a * b < 1` and `a ^ 2 + b ^ 2 < 2`.
-/
theorem no_three_openUnitSquare_centers_in_rectangle_of_area_diameter_of_centerArea
    (hcompact : CenterAreaCompactBranch)
    {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (harea : a * b < 1) (hdiag : a ^ 2 + b ^ 2 < 2)
    {A B C : Point} {cA sA cB sB cC sC : ℝ}
    (hA : A ∈ RectangleScore.rectangle a b)
    (hB : B ∈ RectangleScore.rectangle a b)
    (hC : C ∈ RectangleScore.rectangle a b)
    (hcircleA : cA ^ 2 + sA ^ 2 = 1)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hAB : Disjoint (openUnitSquare A cA sA) (openUnitSquare B cB sB))
    (hAC : Disjoint (openUnitSquare A cA sA) (openUnitSquare C cC sC))
    (hBC : Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC)) :
    False := by
  have hcenterArea : CenterAreaLemma := centerAreaLemma_of_compactBranch hcompact
  have hABge : 1 ≤ sqDistance A B := by
    simpa [sqDistance] using
      center_sq_distance_ge_one_of_disjoint_openUnitSquare hcircleA hcircleB hAB
  have hACge : 1 ≤ sqDistance A C := by
    simpa [sqDistance] using
      center_sq_distance_ge_one_of_disjoint_openUnitSquare hcircleA hcircleC hAC
  have hBCge : 1 ≤ sqDistance B C := by
    simpa [sqDistance] using
      center_sq_distance_ge_one_of_disjoint_openUnitSquare hcircleB hcircleC hBC
  have hABle := sqDistance_le_rectangle_diagonal ha0 hb0 hA hB
  have hACle := sqDistance_le_rectangle_diagonal ha0 hb0 hA hC
  have hBCle := sqDistance_le_rectangle_diagonal ha0 hb0 hB hC
  have hABlt : sqDistance A B < 2 := lt_of_le_of_lt hABle hdiag
  have hAClt : sqDistance A C < 2 := lt_of_le_of_lt hACle hdiag
  have hBClt : sqDistance B C < 2 := lt_of_le_of_lt hBCle hdiag
  have hnonobtuse : NonobtuseTriangle A B C :=
    nonobtuse_of_sqDistance_ge_one_lt_two hABge hACge hBCge hABlt hAClt hBClt
  have harea_low : (1 : ℝ) / 2 ≤ triangleArea A B C :=
    hcenterArea hcircleA hcircleB hcircleC hAB hAC hBC hnonobtuse
  have harea_high : triangleArea A B C ≤ a * b / 2 :=
    triangleArea_le_rectangle (a := a) (b := b) (p := A) (q := B) (r := C)
      ha0 hb0 hA hB hC
  have harea_lt : triangleArea A B C < (1 : ℝ) / 2 := by
    nlinarith
  exact not_lt_of_ge harea_low harea_lt

/--
Squared-coordinate formal version of Theorem
`thm:three-square-area-diagonal` from
`doc/chapters/nmax_two_obstructions.tex`, conditional on the quoted
center-area lemma.

The TeX statement is written in the same squared-coordinate form.  This avoids
carrying a separate `sqrt (a ^ 2 + b ^ 2) < 2` hypothesis: the polynomial
hypothesis is used directly in the final contradiction.  The squared obtuse
estimate below does not need a separate `a ^ 2 + b ^ 2 < 4` side condition; if
the diagonal domain fails, its lower bound is simply nonpositive.  The only
center-area input is the compact branch; the metric branch reconstructs the
full lemma when needed.
-/
theorem no_three_openUnitSquare_centers_in_rectangle_of_area_diagonal_of_centerArea
    (hcompact : CenterAreaCompactBranch)
    {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (harea_diag : 4 * (a * b) ^ 2 < (a ^ 2 + b ^ 2) * (4 - (a ^ 2 + b ^ 2)))
    {A B C : Point} {cA sA cB sB cC sC : ℝ}
    (hA : A ∈ RectangleScore.rectangle a b)
    (hB : B ∈ RectangleScore.rectangle a b)
    (hC : C ∈ RectangleScore.rectangle a b)
    (hcircleA : cA ^ 2 + sA ^ 2 = 1)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hAB : Disjoint (openUnitSquare A cA sA) (openUnitSquare B cB sB))
    (hAC : Disjoint (openUnitSquare A cA sA) (openUnitSquare C cC sC))
    (hBC : Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC)) :
    False := by
  have hcenterArea : CenterAreaLemma := centerAreaLemma_of_compactBranch hcompact
  let R : ℝ := a ^ 2 + b ^ 2
  have hABge : 1 ≤ sqDistance A B := by
    simpa [sqDistance] using
      center_sq_distance_ge_one_of_disjoint_openUnitSquare hcircleA hcircleB hAB
  have hACge : 1 ≤ sqDistance A C := by
    simpa [sqDistance] using
      center_sq_distance_ge_one_of_disjoint_openUnitSquare hcircleA hcircleC hAC
  have hBCge : 1 ≤ sqDistance B C := by
    simpa [sqDistance] using
      center_sq_distance_ge_one_of_disjoint_openUnitSquare hcircleB hcircleC hBC
  have hABle : sqDistance A B ≤ R := by
    simpa [R] using sqDistance_le_rectangle_diagonal ha0 hb0 hA hB
  have hACle : sqDistance A C ≤ R := by
    simpa [R] using sqDistance_le_rectangle_diagonal ha0 hb0 hA hC
  have hBCle : sqDistance B C ≤ R := by
    simpa [R] using sqDistance_le_rectangle_diagonal ha0 hb0 hB hC
  have harea_sq_low :
      R * (4 - R) / 16 ≤ triangleArea A B C ^ 2 := by
    by_cases hnonobtuse : NonobtuseTriangle A B C
    · have harea_low : (1 : ℝ) / 2 ≤ triangleArea A B C :=
        hcenterArea hcircleA hcircleB hcircleC hAB hAC hBC hnonobtuse
      have harea_sq :
          ((1 : ℝ) / 2) ^ 2 ≤ triangleArea A B C ^ 2 := by
        exact (sq_le_sq₀ (by norm_num) (triangleArea_nonneg A B C)).2 harea_low
      have hRterm : R * (4 - R) ≤ 4 := by
        have hsq : 0 ≤ (R - 2) ^ 2 := sq_nonneg _
        nlinarith
      nlinarith
    · by_cases hAdot : 0 ≤ dotAt A B C
      · by_cases hBdot : 0 ≤ dotAt B A C
        · by_cases hCdot : 0 ≤ dotAt C A B
          · exact False.elim (hnonobtuse ⟨hAdot, hBdot, hCdot⟩)
          · have hCdot_le : dotAt C A B ≤ 0 := by
              have hlt : dotAt C A B < 0 := lt_of_not_ge hCdot
              linarith
            have hCAge : 1 ≤ sqDistance C A := by
              simpa [sqDistance_comm] using hACge
            have hCBge : 1 ≤ sqDistance C B := by
              simpa [sqDistance_comm] using hBCge
            have hsq :=
              triangleArea_sq_ge_diagonal_term_of_obtuse_at
                (p := C) (q := A) (r := B) (R := R)
                hCAge hCBge hCdot_le hABle
            simpa [triangleArea_rotate_two] using hsq
        · have hBdot_le : dotAt B A C ≤ 0 := by
            have hlt : dotAt B A C < 0 := lt_of_not_ge hBdot
            linarith
          have hBAge : 1 ≤ sqDistance B A := by
            simpa [sqDistance_comm] using hABge
          have hsq :=
            triangleArea_sq_ge_diagonal_term_of_obtuse_at
              (p := B) (q := A) (r := C) (R := R)
              hBAge hBCge hBdot_le hACle
          simpa [triangleArea_swap_left] using hsq
      · have hAdot_le : dotAt A B C ≤ 0 := by
          have hlt : dotAt A B C < 0 := lt_of_not_ge hAdot
          linarith
        exact
          triangleArea_sq_ge_diagonal_term_of_obtuse_at
            (p := A) (q := B) (r := C) (R := R)
            hABge hACge hAdot_le hBCle
  have harea_high : triangleArea A B C ≤ a * b / 2 :=
    triangleArea_le_rectangle (a := a) (b := b) (p := A) (q := B) (r := C)
      ha0 hb0 hA hB hC
  have hab_half_nonneg : 0 ≤ a * b / 2 := by
    have hab : 0 ≤ a * b := mul_nonneg ha0 hb0
    nlinarith
  have harea_sq_high : triangleArea A B C ^ 2 ≤ (a * b / 2) ^ 2 := by
    exact (sq_le_sq₀ (triangleArea_nonneg A B C) hab_half_nonneg).2 harea_high
  nlinarith

/--
Formal upper-bound reduction behind Theorem
`thm:wide-three-square-sheared-threshold`, conditional only on the compact
branch of the center-area lemma: for `1 / sqrt 2 <= w < 1`, three
pairwise-disjoint rotated unit-square interiors cannot have centers in a
`w × h` rectangle when `h < 1 / w`.
-/
theorem no_three_openUnitSquare_centers_in_wide_strip_of_centerArea
    (hcompact : CenterAreaCompactBranch)
    {w h : ℝ} (hw : 1 / Real.sqrt 2 ≤ w) (hw1 : w < 1) (hh0 : 0 ≤ h)
    (hh : h < 1 / w)
    {A B C : Point} {cA sA cB sB cC sC : ℝ}
    (hA : A ∈ RectangleScore.rectangle w h)
    (hB : B ∈ RectangleScore.rectangle w h)
    (hC : C ∈ RectangleScore.rectangle w h)
    (hcircleA : cA ^ 2 + sA ^ 2 = 1)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hAB : Disjoint (openUnitSquare A cA sA) (openUnitSquare B cB sB))
    (hAC : Disjoint (openUnitSquare A cA sA) (openUnitSquare C cC sC))
    (hBC : Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC)) :
    False := by
  have hcenterArea : CenterAreaLemma := centerAreaLemma_of_compactBranch hcompact
  have hw0 : 0 ≤ w := le_of_lt (wideStrip_width_pos hw)
  have hwpos : 0 < w := wideStrip_width_pos hw
  have hwh : w * h < 1 := by
    have hmul : w * h < w * (1 / w) := mul_lt_mul_of_pos_left hh hwpos
    have hwinv : w * (1 / w) = 1 := by
      field_simp [ne_of_gt hwpos]
    nlinarith
  have hABge : 1 ≤ sqDistance A B := by
    simpa [sqDistance] using
      center_sq_distance_ge_one_of_disjoint_openUnitSquare hcircleA hcircleB hAB
  have hACge : 1 ≤ sqDistance A C := by
    simpa [sqDistance] using
      center_sq_distance_ge_one_of_disjoint_openUnitSquare hcircleA hcircleC hAC
  have hBCge : 1 ≤ sqDistance B C := by
    simpa [sqDistance] using
      center_sq_distance_ge_one_of_disjoint_openUnitSquare hcircleB hcircleC hBC
  by_cases hnonobtuse : NonobtuseTriangle A B C
  · have harea_low : (1 : ℝ) / 2 ≤ triangleArea A B C :=
      hcenterArea hcircleA hcircleB hcircleC hAB hAC hBC hnonobtuse
    have harea_high : triangleArea A B C ≤ w * h / 2 :=
      triangleArea_le_rectangle (a := w) (b := h) (p := A) (q := B) (r := C)
        hw0 hh0 hA hB hC
    have harea_lt : triangleArea A B C < (1 : ℝ) / 2 := by
      nlinarith
    exact not_lt_of_ge harea_low harea_lt
  · have hhorizontal : horizontalSpan3 A B C ≤ w :=
      horizontalSpan3_le_rectangle hA hB hC
    have hvertical_low : 1 / w ≤ verticalSpan3 A B C :=
      wideStrip_obtuse_triangle_verticalSpan
        hw hw1 hhorizontal hABge hACge hBCge hnonobtuse
    have hvertical_high : verticalSpan3 A B C ≤ h :=
      verticalSpan3_le_rectangle hA hB hC
    linarith

/--
Conditional span form of Theorem `thm:wide-three-square-sheared-threshold`.

Assuming the compact branch of the center-area lemma, any three
pairwise-disjoint rotated unit-square interiors whose centers have horizontal
span at most `w` in the wide-strip regime must have vertical span at least
`1 / w`.
-/
theorem wideStrip_three_verticalSpan_lower_of_centerArea
    (hcompact : CenterAreaCompactBranch)
    {w : ℝ} (hw : 1 / Real.sqrt 2 ≤ w) (hw1 : w < 1)
    {A B C : Point} {cA sA cB sB cC sC : ℝ}
    (hhorizontal : horizontalSpan3 A B C ≤ w)
    (hcircleA : cA ^ 2 + sA ^ 2 = 1)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hAB : Disjoint (openUnitSquare A cA sA) (openUnitSquare B cB sB))
    (hAC : Disjoint (openUnitSquare A cA sA) (openUnitSquare C cC sC))
    (hBC : Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC)) :
    1 / w ≤ verticalSpan3 A B C := by
  by_contra hnot
  have hspan_lt : verticalSpan3 A B C < 1 / w := lt_of_not_ge hnot
  have hspan_nonneg : 0 ≤ verticalSpan3 A B C := by
    simpa [verticalSpan3] using span3_nonneg A.2 B.2 C.2
  let t : Point := (min A.1 (min B.1 C.1), min A.2 (min B.2 C.2))
  let A' : Point := translateFromCenter t A
  let B' : Point := translateFromCenter t B
  let C' : Point := translateFromCenter t C
  have hA_span :
      A' ∈ RectangleScore.rectangle (horizontalSpan3 A B C) (verticalSpan3 A B C) := by
    simpa [A', t] using firstPoint_translateFromLowerLeft_mem_span3Rectangle A B C
  have hB_span :
      B' ∈ RectangleScore.rectangle (horizontalSpan3 A B C) (verticalSpan3 A B C) := by
    simpa [B', t] using secondPoint_translateFromLowerLeft_mem_span3Rectangle A B C
  have hC_span :
      C' ∈ RectangleScore.rectangle (horizontalSpan3 A B C) (verticalSpan3 A B C) := by
    simpa [C', t] using thirdPoint_translateFromLowerLeft_mem_span3Rectangle A B C
  have hA_rect : A' ∈ RectangleScore.rectangle w (verticalSpan3 A B C) :=
    rectangle_mem_of_width_le hhorizontal hA_span
  have hB_rect : B' ∈ RectangleScore.rectangle w (verticalSpan3 A B C) :=
    rectangle_mem_of_width_le hhorizontal hB_span
  have hC_rect : C' ∈ RectangleScore.rectangle w (verticalSpan3 A B C) :=
    rectangle_mem_of_width_le hhorizontal hC_span
  have hAB' : Disjoint (openUnitSquare A' cA sA) (openUnitSquare B' cB sB) := by
    simpa [A', B'] using disjoint_openUnitSquare_translateFromCenter t hAB
  have hAC' : Disjoint (openUnitSquare A' cA sA) (openUnitSquare C' cC sC) := by
    simpa [A', C'] using disjoint_openUnitSquare_translateFromCenter t hAC
  have hBC' : Disjoint (openUnitSquare B' cB sB) (openUnitSquare C' cC sC) := by
    simpa [B', C'] using disjoint_openUnitSquare_translateFromCenter t hBC
  exact no_three_openUnitSquare_centers_in_wide_strip_of_centerArea
    hcompact hw hw1 hspan_nonneg hspan_lt
    hA_rect hB_rect hC_rect
    hcircleA hcircleB hcircleC hAB' hAC' hBC'

/--
The adjacent-gap estimate used in the upper-bound half of
Corollary `cor:exact-wide-sheared-strip-bands`.

In a width-`w` strip, two ordered disjoint centers have vertical gap at least
`sqrt (1 - w ^ 2)`.
-/
theorem wideStrip_ordered_pair_gap_lower
    {w h : ℝ} (hw : 1 / Real.sqrt 2 ≤ w) (hw1 : w < 1)
    {P Q : Point} {cP sP cQ sQ : ℝ}
    (hP : P ∈ RectangleScore.rectangle w h)
    (hQ : Q ∈ RectangleScore.rectangle w h)
    (horder : P.2 ≤ Q.2)
    (hcircleP : cP ^ 2 + sP ^ 2 = 1)
    (hcircleQ : cQ ^ 2 + sQ ^ 2 = 1)
    (hdisj : Disjoint (openUnitSquare P cP sP) (openUnitSquare Q cQ sQ)) :
    Real.sqrt (1 - w ^ 2) ≤ Q.2 - P.2 := by
  have hw0 : 0 ≤ w := le_of_lt (wideStrip_width_pos hw)
  have hwle : w ≤ 1 := le_of_lt hw1
  have hhoriz : |Q.1 - P.1| ≤ w := by
    rcases (by simpa [RectangleScore.rectangle] using hP) with ⟨hPlo, hPhi⟩
    rcases (by simpa [RectangleScore.rectangle] using hQ) with ⟨hQlo, hQhi⟩
    simpa using abs_sub_le_of_mem_span hQlo.1 hQhi.1 hPlo.1 hPhi.1
  have hdist : 1 ≤ sqDistance P Q := by
    simpa [sqDistance] using
      center_sq_distance_ge_one_of_disjoint_openUnitSquare hcircleP hcircleQ hdisj
  exact vertical_gap_ge_sqrt_one_sub_sq_of_sqDistance_ge_one
    hw0 hwle hhoriz horder hdist

/--
The consecutive-triple gap estimate used in the upper-bound half of
Corollary `cor:exact-wide-sheared-strip-bands`.

Assuming the compact branch of the center-area lemma, three ordered disjoint
centers in a width-`w` strip have the sum of their two adjacent vertical gaps at
least `1 / w`.
-/
theorem wideStrip_ordered_triple_gap_sum_lower_of_centerArea
    (hcompact : CenterAreaCompactBranch)
    {w h : ℝ} (hw : 1 / Real.sqrt 2 ≤ w) (hw1 : w < 1)
    {P₀ P₁ P₂ : Point} {c₀ s₀ c₁ s₁ c₂ s₂ : ℝ}
    (hP₀ : P₀ ∈ RectangleScore.rectangle w h)
    (hP₁ : P₁ ∈ RectangleScore.rectangle w h)
    (hP₂ : P₂ ∈ RectangleScore.rectangle w h)
    (h01_order : P₀.2 ≤ P₁.2) (h12_order : P₁.2 ≤ P₂.2)
    (hcircle₀ : c₀ ^ 2 + s₀ ^ 2 = 1)
    (hcircle₁ : c₁ ^ 2 + s₁ ^ 2 = 1)
    (hcircle₂ : c₂ ^ 2 + s₂ ^ 2 = 1)
    (h01 : Disjoint (openUnitSquare P₀ c₀ s₀) (openUnitSquare P₁ c₁ s₁))
    (h02 : Disjoint (openUnitSquare P₀ c₀ s₀) (openUnitSquare P₂ c₂ s₂))
    (h12 : Disjoint (openUnitSquare P₁ c₁ s₁) (openUnitSquare P₂ c₂ s₂)) :
    1 / w ≤ (P₁.2 - P₀.2) + (P₂.2 - P₁.2) := by
  have hspan : 1 / w ≤ verticalSpan3 P₀ P₁ P₂ :=
    wideStrip_three_verticalSpan_lower_of_centerArea
      hcompact hw hw1
      (horizontalSpan3_le_rectangle hP₀ hP₁ hP₂)
      hcircle₀ hcircle₁ hcircle₂ h01 h02 h12
  have hspan_eq : verticalSpan3 P₀ P₁ P₂ = P₂.2 - P₀.2 :=
    verticalSpan3_eq_right_sub_left_of_le h01_order h12_order
  linarith

/--
Ordered-center upper-bound reduction for
Corollary `cor:exact-four-square-sheared-threshold`.

Assuming the compact branch of the center-area lemma, four pairwise-disjoint
rotated unit-square interiors cannot have centers in a `w × h` rectangle below
the threshold `1 / w + sqrt (1 - w ^ 2)` once the centers are ordered by height.
-/
theorem no_four_ordered_openUnitSquare_centers_in_wide_strip_of_centerArea
    (hcompact : CenterAreaCompactBranch)
    {w h : ℝ} (hw : 1 / Real.sqrt 2 ≤ w) (hw1 : w < 1)
    (hh : h < 1 / w + Real.sqrt (1 - w ^ 2))
    {P₀ P₁ P₂ P₃ : Point} {c₀ s₀ c₁ s₁ c₂ s₂ c₃ s₃ : ℝ}
    (hP₀ : P₀ ∈ RectangleScore.rectangle w h)
    (hP₁ : P₁ ∈ RectangleScore.rectangle w h)
    (hP₂ : P₂ ∈ RectangleScore.rectangle w h)
    (hP₃ : P₃ ∈ RectangleScore.rectangle w h)
    (hcircle₀ : c₀ ^ 2 + s₀ ^ 2 = 1)
    (hcircle₁ : c₁ ^ 2 + s₁ ^ 2 = 1)
    (hcircle₂ : c₂ ^ 2 + s₂ ^ 2 = 1)
    (hcircle₃ : c₃ ^ 2 + s₃ ^ 2 = 1)
    (h01_order : P₀.2 ≤ P₁.2) (h12_order : P₁.2 ≤ P₂.2)
    (h23_order : P₂.2 ≤ P₃.2)
    (h01 : Disjoint (openUnitSquare P₀ c₀ s₀) (openUnitSquare P₁ c₁ s₁))
    (h02 : Disjoint (openUnitSquare P₀ c₀ s₀) (openUnitSquare P₂ c₂ s₂))
    (h12 : Disjoint (openUnitSquare P₁ c₁ s₁) (openUnitSquare P₂ c₂ s₂))
    (h23 : Disjoint (openUnitSquare P₂ c₂ s₂) (openUnitSquare P₃ c₃ s₃)) :
    False := by
  have hw0 : 0 ≤ w := le_of_lt (wideStrip_width_pos hw)
  have hwle : w ≤ 1 := le_of_lt hw1
  have htriple : 1 / w ≤ verticalSpan3 P₀ P₁ P₂ :=
    wideStrip_three_verticalSpan_lower_of_centerArea
      hcompact hw hw1
      (horizontalSpan3_le_rectangle hP₀ hP₁ hP₂)
      hcircle₀ hcircle₁ hcircle₂ h01 h02 h12
  have hhorizontal : |P₃.1 - P₂.1| ≤ w := by
    rcases (by simpa [RectangleScore.rectangle] using hP₂) with ⟨hP₂lo, hP₂hi⟩
    rcases (by simpa [RectangleScore.rectangle] using hP₃) with ⟨hP₃lo, hP₃hi⟩
    simpa using abs_sub_le_of_mem_span hP₃lo.1 hP₃hi.1 hP₂lo.1 hP₂hi.1
  have hdist : 1 ≤ sqDistance P₂ P₃ := by
    simpa [sqDistance] using
      center_sq_distance_ge_one_of_disjoint_openUnitSquare hcircle₂ hcircle₃ h23
  have hthreshold :
      1 / w + Real.sqrt (1 - w ^ 2) ≤ P₃.2 - P₀.2 :=
    fourSquareShearedUpperSpanLower
      hw0 hwle h01_order h12_order h23_order htriple hhorizontal hdist
  have hspan_le : P₃.2 - P₀.2 ≤ h := by
    rcases (by simpa [RectangleScore.rectangle] using hP₀) with ⟨hP₀lo, _hP₀hi⟩
    rcases (by simpa [RectangleScore.rectangle] using hP₃) with ⟨_hP₃lo, hP₃hi⟩
    have hP₀y_nonneg : 0 ≤ P₀.2 := by simpa using hP₀lo.2
    have hP₃y_le : P₃.2 ≤ h := by simpa using hP₃hi.2
    linarith
  linarith

/--
Arbitrary four-center upper-bound reduction for
Corollary `cor:exact-four-square-sheared-threshold`.

This is the unordered four-point wrapper around
`no_four_ordered_openUnitSquare_centers_in_wide_strip_of_centerArea`: the proof
orders the four named centers by height and applies the checked ordered
reduction.
-/
theorem no_four_openUnitSquare_centers_in_wide_strip_of_centerArea
    (hcompact : CenterAreaCompactBranch)
    {w h : ℝ} (hw : 1 / Real.sqrt 2 ≤ w) (hw1 : w < 1)
    (hh : h < 1 / w + Real.sqrt (1 - w ^ 2))
    {A B C D : Point} {cA sA cB sB cC sC cD sD : ℝ}
    (hA : A ∈ RectangleScore.rectangle w h)
    (hB : B ∈ RectangleScore.rectangle w h)
    (hC : C ∈ RectangleScore.rectangle w h)
    (hD : D ∈ RectangleScore.rectangle w h)
    (hcircleA : cA ^ 2 + sA ^ 2 = 1)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hcircleD : cD ^ 2 + sD ^ 2 = 1)
    (hAB : Disjoint (openUnitSquare A cA sA) (openUnitSquare B cB sB))
    (hAC : Disjoint (openUnitSquare A cA sA) (openUnitSquare C cC sC))
    (hAD : Disjoint (openUnitSquare A cA sA) (openUnitSquare D cD sD))
    (hBC : Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC))
    (hBD : Disjoint (openUnitSquare B cB sB) (openUnitSquare D cD sD))
    (hCD : Disjoint (openUnitSquare C cC sC) (openUnitSquare D cD sD)) :
    False := by
  have ordered
      {P₀ P₁ P₂ P₃ : Point} {c₀ s₀ c₁ s₁ c₂ s₂ c₃ s₃ : ℝ}
      (hP₀ : P₀ ∈ RectangleScore.rectangle w h)
      (hP₁ : P₁ ∈ RectangleScore.rectangle w h)
      (hP₂ : P₂ ∈ RectangleScore.rectangle w h)
      (hP₃ : P₃ ∈ RectangleScore.rectangle w h)
      (hcircle₀ : c₀ ^ 2 + s₀ ^ 2 = 1)
      (hcircle₁ : c₁ ^ 2 + s₁ ^ 2 = 1)
      (hcircle₂ : c₂ ^ 2 + s₂ ^ 2 = 1)
      (hcircle₃ : c₃ ^ 2 + s₃ ^ 2 = 1)
      (h01_order : P₀.2 ≤ P₁.2) (h12_order : P₁.2 ≤ P₂.2)
      (h23_order : P₂.2 ≤ P₃.2)
      (h01 : Disjoint (openUnitSquare P₀ c₀ s₀) (openUnitSquare P₁ c₁ s₁))
      (h02 : Disjoint (openUnitSquare P₀ c₀ s₀) (openUnitSquare P₂ c₂ s₂))
      (h12 : Disjoint (openUnitSquare P₁ c₁ s₁) (openUnitSquare P₂ c₂ s₂))
      (h23 : Disjoint (openUnitSquare P₂ c₂ s₂) (openUnitSquare P₃ c₃ s₃)) :
      False :=
    no_four_ordered_openUnitSquare_centers_in_wide_strip_of_centerArea
      hcompact hw hw1 hh hP₀ hP₁ hP₂ hP₃ hcircle₀ hcircle₁ hcircle₂ hcircle₃
      h01_order h12_order h23_order h01 h02 h12 h23
  have insert_sorted
      {P₀ P₁ P₂ P₃ : Point} {c₀ s₀ c₁ s₁ c₂ s₂ c₃ s₃ : ℝ}
      (hP₀ : P₀ ∈ RectangleScore.rectangle w h)
      (hP₁ : P₁ ∈ RectangleScore.rectangle w h)
      (hP₂ : P₂ ∈ RectangleScore.rectangle w h)
      (hP₃ : P₃ ∈ RectangleScore.rectangle w h)
      (hcircle₀ : c₀ ^ 2 + s₀ ^ 2 = 1)
      (hcircle₁ : c₁ ^ 2 + s₁ ^ 2 = 1)
      (hcircle₂ : c₂ ^ 2 + s₂ ^ 2 = 1)
      (hcircle₃ : c₃ ^ 2 + s₃ ^ 2 = 1)
      (h01 : Disjoint (openUnitSquare P₀ c₀ s₀) (openUnitSquare P₁ c₁ s₁))
      (h02 : Disjoint (openUnitSquare P₀ c₀ s₀) (openUnitSquare P₂ c₂ s₂))
      (h03 : Disjoint (openUnitSquare P₀ c₀ s₀) (openUnitSquare P₃ c₃ s₃))
      (h12 : Disjoint (openUnitSquare P₁ c₁ s₁) (openUnitSquare P₂ c₂ s₂))
      (h13 : Disjoint (openUnitSquare P₁ c₁ s₁) (openUnitSquare P₃ c₃ s₃))
      (h23 : Disjoint (openUnitSquare P₂ c₂ s₂) (openUnitSquare P₃ c₃ s₃))
      (h01_order : P₀.2 ≤ P₁.2) (h12_order : P₁.2 ≤ P₂.2) :
      False := by
    by_cases h23_order : P₂.2 ≤ P₃.2
    · exact ordered hP₀ hP₁ hP₂ hP₃ hcircle₀ hcircle₁ hcircle₂ hcircle₃
        h01_order h12_order h23_order h01 h02 h12 h23
    · have h32_order : P₃.2 ≤ P₂.2 := le_of_not_ge h23_order
      by_cases h13_order : P₁.2 ≤ P₃.2
      · exact ordered hP₀ hP₁ hP₃ hP₂ hcircle₀ hcircle₁ hcircle₃ hcircle₂
          h01_order h13_order h32_order h01 h03 h13 h23.symm
      · have h31_order : P₃.2 ≤ P₁.2 := le_of_not_ge h13_order
        by_cases h03_order : P₀.2 ≤ P₃.2
        · exact ordered hP₀ hP₃ hP₁ hP₂ hcircle₀ hcircle₃ hcircle₁ hcircle₂
            h03_order h31_order h12_order h03 h01 h13.symm h12
        · have h30_order : P₃.2 ≤ P₀.2 := le_of_not_ge h03_order
          exact ordered hP₃ hP₀ hP₁ hP₂ hcircle₃ hcircle₀ hcircle₁ hcircle₂
            h30_order h01_order h12_order h03.symm h13.symm h01 h12
  by_cases hAB_order : A.2 ≤ B.2
  · by_cases hBC_order : B.2 ≤ C.2
    · exact insert_sorted hA hB hC hD hcircleA hcircleB hcircleC hcircleD
        hAB hAC hAD hBC hBD hCD hAB_order hBC_order
    · have hCB_order : C.2 ≤ B.2 := le_of_not_ge hBC_order
      by_cases hAC_order : A.2 ≤ C.2
      · exact insert_sorted hA hC hB hD hcircleA hcircleC hcircleB hcircleD
          hAC hAB hAD hBC.symm hCD hBD hAC_order hCB_order
      · have hCA_order : C.2 ≤ A.2 := le_of_not_ge hAC_order
        exact insert_sorted hC hA hB hD hcircleC hcircleA hcircleB hcircleD
          hAC.symm hBC.symm hCD hAB hAD hBD hCA_order hAB_order
  · have hBA_order : B.2 ≤ A.2 := le_of_not_ge hAB_order
    by_cases hAC_order : A.2 ≤ C.2
    · exact insert_sorted hB hA hC hD hcircleB hcircleA hcircleC hcircleD
        hAB.symm hBC hBD hAC hAD hCD hBA_order hAC_order
    · have hCA_order : C.2 ≤ A.2 := le_of_not_ge hAC_order
      by_cases hBC_order : B.2 ≤ C.2
      · exact insert_sorted hB hC hA hD hcircleB hcircleC hcircleA hcircleD
          hBC hAB.symm hBD hAC.symm hCD hAD hBC_order hCA_order
      · have hCB_order : C.2 ≤ B.2 := le_of_not_ge hBC_order
        exact insert_sorted hC hB hA hD hcircleC hcircleB hcircleA hcircleD
          hBC.symm hAC.symm hCD hAB.symm hBD hAD hCB_order hBA_order

/--
Finite bookkeeping wrapper for four-point obstructions.

If every quadruple of distinct indices is impossible, then the finite family
has cardinality at most three.
-/
private lemma card_le_three_of_no_four_distinct
    {ι : Type*} [Fintype ι]
    (hno :
      ∀ i j k l : ι,
        i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → False) :
    Fintype.card ι ≤ 3 := by
  classical
  by_contra hnot
  have hfour : 4 ≤ Fintype.card ι := by omega
  obtain ⟨t, _ht_subset, ht_card⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) hfour
  obtain ⟨i, j, k, l, hij, hik, hil, hjk, hjl, hkl, _ht_eq⟩ :=
    Finset.card_eq_four.mp ht_card
  exact hno i j k l hij hik hil hjk hjl hkl

/--
Finite-cardinality upper-bound reduction for
Corollary `cor:exact-four-square-sheared-threshold`.

Under the wide-strip threshold and the compact center-area input, a finite
pairwise-disjoint family of rotated unit-square interiors with centers in the
`w × h` rectangle has at most three members.
-/
theorem card_le_three_of_openUnitSquare_centers_in_wide_strip_of_centerArea
    (hcompact : CenterAreaCompactBranch)
    {ι : Type*} [Fintype ι] {w h : ℝ}
    (hw : 1 / Real.sqrt 2 ≤ w) (hw1 : w < 1)
    (hh : h < 1 / w + Real.sqrt (1 - w ^ 2))
    (center : ι → Point) (cos sin : ι → ℝ)
    (hcenter : ∀ i, center i ∈ RectangleScore.rectangle w h)
    (hcircle : ∀ i, (cos i) ^ 2 + (sin i) ^ 2 = 1)
    (hdisj :
      Pairwise
        (fun i j =>
          Disjoint (openUnitSquare (center i) (cos i) (sin i))
            (openUnitSquare (center j) (cos j) (sin j)))) :
    Fintype.card ι ≤ 3 := by
  exact card_le_three_of_no_four_distinct (fun i j k l hij hik hil hjk hjl hkl =>
    no_four_openUnitSquare_centers_in_wide_strip_of_centerArea
      hcompact hw hw1 hh
      (hcenter i) (hcenter j) (hcenter k) (hcenter l)
      (hcircle i) (hcircle j) (hcircle k) (hcircle l)
      (hdisj hij) (hdisj hik) (hdisj hil)
      (hdisj hjk) (hdisj hjl) (hdisj hkl))

/--
Squared center distance in local coordinates for a common displayed
orientation.
-/
lemma sameOrientation_local_sqDistance
    {B C : Point} {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1) :
    ((C.1 - B.1) * c + (C.2 - B.2) * s) ^ 2
      + (-(C.1 - B.1) * s + (C.2 - B.2) * c) ^ 2 =
        sqDistance B C := by
  unfold sqDistance
  nlinarith [hcircle]

/--
Twice-area determinant from the origin in local coordinates for a common
displayed orientation.
-/
lemma sameOrientation_local_det_origin
    {B C : Point} {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1) :
    (B.1 * c + B.2 * s)
        * (-(C.1 - B.1) * s + (C.2 - B.2) * c)
      - (-(B.1) * s + B.2 * c)
        * ((C.1 - B.1) * c + (C.2 - B.2) * s)
        = B.1 * C.2 - B.2 * C.1 := by
  calc
    (B.1 * c + B.2 * s)
          * (-(C.1 - B.1) * s + (C.2 - B.2) * c)
        - (-(B.1) * s + B.2 * c)
          * ((C.1 - B.1) * c + (C.2 - B.2) * s)
        = (c ^ 2 + s ^ 2) * (B.1 * C.2 - B.2 * C.1) := by ring
    _ = B.1 * C.2 - B.2 * C.1 := by rw [hcircle]; ring

/--
Origin dot product in local coordinates for a common displayed orientation.
-/
lemma sameOrientation_local_origin_dot
    {B C : Point} {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1) :
    (B.1 * c + B.2 * s)
        * (C.1 * c + C.2 * s)
      + (-(B.1) * s + B.2 * c)
        * (-(C.1) * s + C.2 * c)
        = B.1 * C.1 + B.2 * C.2 := by
  calc
    (B.1 * c + B.2 * s)
          * (C.1 * c + C.2 * s)
        + (-(B.1) * s + B.2 * c)
          * (-(C.1) * s + C.2 * c)
        = (c ^ 2 + s ^ 2) * (B.1 * C.1 + B.2 * C.2) := by ring
    _ = B.1 * C.1 + B.2 * C.2 := by rw [hcircle]; ring

/--
The endpoint dot product at `B`, expressed in local coordinates of a common
displayed orientation and the local center difference from `B` to `C`.
-/
lemma sameOrientation_local_dotAt_left
    {B C : Point} {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1) :
    (B.1 * c + B.2 * s)
        * ((C.1 - B.1) * c + (C.2 - B.2) * s)
      + (-(B.1) * s + B.2 * c)
        * (-(C.1 - B.1) * s + (C.2 - B.2) * c)
        = -dotAt B ((0, 0) : Point) C := by
  unfold dotAt
  calc
    (B.1 * c + B.2 * s)
          * ((C.1 - B.1) * c + (C.2 - B.2) * s)
        + (-(B.1) * s + B.2 * c)
          * (-(C.1 - B.1) * s + (C.2 - B.2) * c)
        = (c ^ 2 + s ^ 2)
          * (B.1 * (C.1 - B.1) + B.2 * (C.2 - B.2)) := by ring
    _ = -(0 - B.1) * (C.1 - B.1) - (0 - B.2) * (C.2 - B.2) := by
      rw [hcircle]
      ring
    _ = -(((0, 0).1 - B.1) * (C.1 - B.1)
          + ((0, 0).2 - B.2) * (C.2 - B.2)) := by
      norm_num
      ring

/--
The endpoint dot product at `C`, expressed in local coordinates of a common
displayed orientation and the local center difference from `B` to `C`.
-/
lemma sameOrientation_local_dotAt_right
    {B C : Point} {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1) :
    (C.1 * c + C.2 * s)
        * ((C.1 - B.1) * c + (C.2 - B.2) * s)
      + (-(C.1) * s + C.2 * c)
        * (-(C.1 - B.1) * s + (C.2 - B.2) * c)
        = dotAt C ((0, 0) : Point) B := by
  unfold dotAt
  calc
    (C.1 * c + C.2 * s)
          * ((C.1 - B.1) * c + (C.2 - B.2) * s)
        + (-(C.1) * s + C.2 * c)
          * (-(C.1 - B.1) * s + (C.2 - B.2) * c)
        = (c ^ 2 + s ^ 2)
          * (C.1 * (C.1 - B.1) + C.2 * (C.2 - B.2)) := by ring
    _ = (0 - C.1) * (B.1 - C.1) + (0 - C.2) * (B.2 - C.2) := by
      rw [hcircle]
      ring

/--
For two open unit squares with the same orientation, disjointness is equivalent
to separation by at least one unit in one of their common local coordinates.

This is the midpoint half of that equivalence: if both local center-coordinate
differences were strictly smaller than `1`, the midpoint of the two centers
would lie in both open squares.
-/
lemma sameOrientation_openUnitSquare_disjoint_coordinate_sep
    {p q : Point} {c s : ℝ}
    (hdisj : Disjoint (openUnitSquare p c s) (openUnitSquare q c s)) :
    1 ≤ |(q.1 - p.1) * c + (q.2 - p.2) * s| ∨
      1 ≤ |-(q.1 - p.1) * s + (q.2 - p.2) * c| := by
  by_contra hnot
  have hxlt : |(q.1 - p.1) * c + (q.2 - p.2) * s| < 1 := by
    exact lt_of_not_ge (fun hx => hnot (Or.inl hx))
  have hylt : |-(q.1 - p.1) * s + (q.2 - p.2) * c| < 1 := by
    exact lt_of_not_ge (fun hy => hnot (Or.inr hy))
  let m : Point := ((p.1 + q.1) / 2, (p.2 + q.2) / 2)
  have hylt' : |(p.1 - q.1) * s + (q.2 - p.2) * c| < 1 := by
    have hrewrite :
        (p.1 - q.1) * s + (q.2 - p.2) * c =
          -(q.1 - p.1) * s + (q.2 - p.2) * c := by
      ring
    rwa [hrewrite]
  have hm_p : m ∈ openUnitSquare p c s := by
    unfold openUnitSquare
    constructor
    · have hcoord :
          (m.1 - p.1) * c + (m.2 - p.2) * s =
            ((q.1 - p.1) * c + (q.2 - p.2) * s) / 2 := by
        dsimp [m]
        ring
      rw [hcoord, abs_div]
      norm_num
      nlinarith [hylt']
    · have hcoord :
          -(m.1 - p.1) * s + (m.2 - p.2) * c =
            (-(q.1 - p.1) * s + (q.2 - p.2) * c) / 2 := by
        dsimp [m]
        ring
      rw [hcoord, abs_div]
      norm_num
      nlinarith
  have hm_q : m ∈ openUnitSquare q c s := by
    unfold openUnitSquare
    constructor
    · have hcoord :
          (m.1 - q.1) * c + (m.2 - q.2) * s =
            -(((q.1 - p.1) * c + (q.2 - p.2) * s) / 2) := by
        dsimp [m]
        ring
      rw [hcoord, abs_neg, abs_div]
      norm_num
      nlinarith [hylt']
    · have hcoord :
          -(m.1 - q.1) * s + (m.2 - q.2) * c =
            -((-(q.1 - p.1) * s + (q.2 - p.2) * c) / 2) := by
        dsimp [m]
        ring
      rw [hcoord, abs_neg, abs_div]
      norm_num
      nlinarith
  exact (Set.disjoint_left.mp hdisj hm_p hm_q)

private lemma disjoint_openUnitSquare_same_orientation_of_firstCoord_sep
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

private lemma disjoint_openUnitSquare_same_orientation_of_secondCoord_sep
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

/--
Common-orientation disjointness criterion for open unit squares.

Two open unit squares with the same side directions are disjoint exactly when
their centers are separated by at least one unit in one of the two corresponding
local coordinates.
-/
theorem sameOrientation_openUnitSquare_disjoint_iff_coordinate_sep
    {p q : Point} {c s : ℝ} :
    Disjoint (openUnitSquare p c s) (openUnitSquare q c s) ↔
      1 ≤ |(q.1 - p.1) * c + (q.2 - p.2) * s| ∨
        1 ≤ |-(q.1 - p.1) * s + (q.2 - p.2) * c| := by
  constructor
  · exact sameOrientation_openUnitSquare_disjoint_coordinate_sep
  · intro hsep
    rcases hsep with hsep | hsep
    · exact disjoint_openUnitSquare_same_orientation_of_firstCoord_sep hsep
    · exact disjoint_openUnitSquare_same_orientation_of_secondCoord_sep hsep

/--
Projection of a point of one rotated square onto another displayed first axis.

If `z` lies in the open square centered at `q` with displayed direction
`(c₂,s₂)`, then its displacement from `q`, projected onto the displayed first
axis `(c₁,s₁)`, is bounded by the projected half-width of the second square.
-/
private lemma firstCoord_abs_le_relative_halfWidth_of_mem_openUnitSquare
    {q z : Point} {c₁ s₁ c₂ s₂ : ℝ}
    (hcircle₂ : c₂ ^ 2 + s₂ ^ 2 = 1)
    (hz : z ∈ openUnitSquare q c₂ s₂) :
    |(z.1 - q.1) * c₁ + (z.2 - q.2) * s₁| ≤
      (|c₂ * c₁ + s₂ * s₁| + |-(c₂ * s₁) + s₂ * c₁|) / 2 := by
  rcases (by simpa [openUnitSquare] using hz) with ⟨ha_raw, hb_raw⟩
  let a : ℝ := (z.1 - q.1) * c₂ + (z.2 - q.2) * s₂
  let b : ℝ := -(z.1 - q.1) * s₂ + (z.2 - q.2) * c₂
  let A : ℝ := c₂ * c₁ + s₂ * s₁
  let B : ℝ := c₂ * s₁ - s₂ * c₁
  have ha : |a| ≤ (1 : ℝ) / 2 := by
    exact le_of_lt (by simpa [a] using ha_raw)
  have hb : |b| ≤ (1 : ℝ) / 2 := by
    have hb' : |b| < (1 : ℝ) / 2 := by
      have hrewrite :
          (q.1 - z.1) * s₂ + (z.2 - q.2) * c₂ =
            -(z.1 - q.1) * s₂ + (z.2 - q.2) * c₂ := by ring
      simpa [b, hrewrite] using hb_raw
    exact le_of_lt hb'
  have hcoord :
      (z.1 - q.1) * c₁ + (z.2 - q.2) * s₁ = a * A + b * B := by
    dsimp [a, b, A, B]
    calc
      (z.1 - q.1) * c₁ + (z.2 - q.2) * s₁
          = (c₂ ^ 2 + s₂ ^ 2) *
              ((z.1 - q.1) * c₁ + (z.2 - q.2) * s₁) := by
            rw [hcircle₂]
            ring
      _ =
          ((z.1 - q.1) * c₂ + (z.2 - q.2) * s₂) *
              (c₂ * c₁ + s₂ * s₁) +
            (-(z.1 - q.1) * s₂ + (z.2 - q.2) * c₂) *
              (c₂ * s₁ - s₂ * c₁) := by ring
  have htri : |a * A + b * B| ≤ |a * A| + |b * B| :=
    abs_add_le _ _
  have haA : |a * A| ≤ ((1 : ℝ) / 2) * |A| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ha (abs_nonneg A)
  have hbB : |b * B| ≤ ((1 : ℝ) / 2) * |B| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hb (abs_nonneg B)
  have hsum : |a * A| + |b * B| ≤ ((1 : ℝ) / 2) * |A| + ((1 : ℝ) / 2) * |B| :=
    add_le_add haA hbB
  calc
    |(z.1 - q.1) * c₁ + (z.2 - q.2) * s₁|
        = |a * A + b * B| := by rw [hcoord]
    _ ≤ |a * A| + |b * B| := htri
    _ ≤ ((1 : ℝ) / 2) * |A| + ((1 : ℝ) / 2) * |B| := hsum
    _ = (|c₂ * c₁ + s₂ * s₁| + |-(c₂ * s₁) + s₂ * c₁|) / 2 := by
      dsimp [A, B]
      have hBabs : |c₂ * s₁ - s₂ * c₁| = |-(c₂ * s₁) + s₂ * c₁| := by
        have hneg : c₂ * s₁ - s₂ * c₁ = - (-(c₂ * s₁) + s₂ * c₁) := by ring
        rw [hneg, abs_neg]
      rw [hBabs]
      ring

/--
Projection of a point of one rotated square onto another displayed second axis.
-/
private lemma secondCoord_abs_le_relative_halfWidth_of_mem_openUnitSquare
    {q z : Point} {c₁ s₁ c₂ s₂ : ℝ}
    (hcircle₂ : c₂ ^ 2 + s₂ ^ 2 = 1)
    (hz : z ∈ openUnitSquare q c₂ s₂) :
    |-(z.1 - q.1) * s₁ + (z.2 - q.2) * c₁| ≤
      (|c₂ * c₁ + s₂ * s₁| + |-(c₂ * s₁) + s₂ * c₁|) / 2 := by
  rcases (by simpa [openUnitSquare] using hz) with ⟨ha_raw, hb_raw⟩
  let a : ℝ := (z.1 - q.1) * c₂ + (z.2 - q.2) * s₂
  let b : ℝ := -(z.1 - q.1) * s₂ + (z.2 - q.2) * c₂
  let A : ℝ := -(c₂ * s₁) + s₂ * c₁
  let B : ℝ := c₂ * c₁ + s₂ * s₁
  have ha : |a| ≤ (1 : ℝ) / 2 := by
    exact le_of_lt (by simpa [a] using ha_raw)
  have hb : |b| ≤ (1 : ℝ) / 2 := by
    have hb' : |b| < (1 : ℝ) / 2 := by
      have hrewrite :
          (q.1 - z.1) * s₂ + (z.2 - q.2) * c₂ =
            -(z.1 - q.1) * s₂ + (z.2 - q.2) * c₂ := by ring
      simpa [b, hrewrite] using hb_raw
    exact le_of_lt hb'
  have hcoord :
      -(z.1 - q.1) * s₁ + (z.2 - q.2) * c₁ = a * A + b * B := by
    dsimp [a, b, A, B]
    calc
      -(z.1 - q.1) * s₁ + (z.2 - q.2) * c₁
          = (c₂ ^ 2 + s₂ ^ 2) *
              (-(z.1 - q.1) * s₁ + (z.2 - q.2) * c₁) := by
            rw [hcircle₂]
            ring
      _ =
          ((z.1 - q.1) * c₂ + (z.2 - q.2) * s₂) *
              (-(c₂ * s₁) + s₂ * c₁) +
            (-(z.1 - q.1) * s₂ + (z.2 - q.2) * c₂) *
              (c₂ * c₁ + s₂ * s₁) := by ring
  have htri : |a * A + b * B| ≤ |a * A| + |b * B| :=
    abs_add_le _ _
  have haA : |a * A| ≤ ((1 : ℝ) / 2) * |A| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ha (abs_nonneg A)
  have hbB : |b * B| ≤ ((1 : ℝ) / 2) * |B| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hb (abs_nonneg B)
  have hsum : |a * A| + |b * B| ≤ ((1 : ℝ) / 2) * |A| + ((1 : ℝ) / 2) * |B| :=
    add_le_add haA hbB
  calc
    |-(z.1 - q.1) * s₁ + (z.2 - q.2) * c₁|
        = |a * A + b * B| := by rw [hcoord]
    _ ≤ |a * A| + |b * B| := htri
    _ ≤ ((1 : ℝ) / 2) * |A| + ((1 : ℝ) / 2) * |B| := hsum
    _ = (|c₂ * c₁ + s₂ * s₁| + |-(c₂ * s₁) + s₂ * c₁|) / 2 := by
      dsimp [A, B]
      ring

private lemma disjoint_openUnitSquare_of_firstCoord_relativeSep
    {p q : Point} {c₁ s₁ c₂ s₂ : ℝ}
    (hcircle₂ : c₂ ^ 2 + s₂ ^ 2 = 1)
    (hsep :
      ((1 : ℝ) + |c₂ * c₁ + s₂ * s₁| + |-(c₂ * s₁) + s₂ * c₁|) / 2 ≤
        |(q.1 - p.1) * c₁ + (q.2 - p.2) * s₁|) :
    Disjoint (openUnitSquare p c₁ s₁) (openUnitSquare q c₂ s₂) := by
  rw [Set.disjoint_left]
  intro z hz_p hz_q
  rcases (by simpa [openUnitSquare] using hz_p) with ⟨hx_p, _hy_p⟩
  let xp : ℝ := (z.1 - p.1) * c₁ + (z.2 - p.2) * s₁
  let xq : ℝ := (z.1 - q.1) * c₁ + (z.2 - q.2) * s₁
  let R : ℝ := |c₂ * c₁ + s₂ * s₁| + |-(c₂ * s₁) + s₂ * c₁|
  have hxp : |xp| < (1 : ℝ) / 2 := by
    simpa [xp] using hx_p
  have hxq : |xq| ≤ R / 2 := by
    simpa [xq, R] using
      firstCoord_abs_le_relative_halfWidth_of_mem_openUnitSquare
        (q := q) (z := z) (c₁ := c₁) (s₁ := s₁) hcircle₂ hz_q
  have hcoord :
      (q.1 - p.1) * c₁ + (q.2 - p.2) * s₁ = xp - xq := by
    dsimp [xp, xq]
    ring
  have htri : |xp - xq| ≤ |xp| + |xq| := by
    simpa [sub_eq_add_neg, abs_neg] using abs_add_le xp (-xq)
  have hlt :
      |(q.1 - p.1) * c₁ + (q.2 - p.2) * s₁| < ((1 : ℝ) + R) / 2 := by
    calc
      |(q.1 - p.1) * c₁ + (q.2 - p.2) * s₁|
          = |xp - xq| := by rw [hcoord]
      _ ≤ |xp| + |xq| := htri
      _ < (1 : ℝ) / 2 + R / 2 := add_lt_add_of_lt_of_le hxp hxq
      _ = ((1 : ℝ) + R) / 2 := by ring
  exact not_lt_of_ge (by simpa [R, add_assoc] using hsep) hlt

private lemma disjoint_openUnitSquare_of_secondCoord_relativeSep
    {p q : Point} {c₁ s₁ c₂ s₂ : ℝ}
    (hcircle₂ : c₂ ^ 2 + s₂ ^ 2 = 1)
    (hsep :
      ((1 : ℝ) + |c₂ * c₁ + s₂ * s₁| + |-(c₂ * s₁) + s₂ * c₁|) / 2 ≤
        |-(q.1 - p.1) * s₁ + (q.2 - p.2) * c₁|) :
    Disjoint (openUnitSquare p c₁ s₁) (openUnitSquare q c₂ s₂) := by
  rw [Set.disjoint_left]
  intro z hz_p hz_q
  rcases (by simpa [openUnitSquare] using hz_p) with ⟨_hx_p, hy_p⟩
  let yp : ℝ := -(z.1 - p.1) * s₁ + (z.2 - p.2) * c₁
  let yq : ℝ := -(z.1 - q.1) * s₁ + (z.2 - q.2) * c₁
  let R : ℝ := |c₂ * c₁ + s₂ * s₁| + |-(c₂ * s₁) + s₂ * c₁|
  have hyp : |yp| < (1 : ℝ) / 2 := by
    have hrewrite :
        (p.1 - z.1) * s₁ + (z.2 - p.2) * c₁ =
          -(z.1 - p.1) * s₁ + (z.2 - p.2) * c₁ := by ring
    simpa [yp, hrewrite] using hy_p
  have hyq : |yq| ≤ R / 2 := by
    simpa [yq, R] using
      secondCoord_abs_le_relative_halfWidth_of_mem_openUnitSquare
        (q := q) (z := z) (c₁ := c₁) (s₁ := s₁) hcircle₂ hz_q
  have hcoord :
      -(q.1 - p.1) * s₁ + (q.2 - p.2) * c₁ = yp - yq := by
    dsimp [yp, yq]
    ring
  have htri : |yp - yq| ≤ |yp| + |yq| := by
    simpa [sub_eq_add_neg, abs_neg] using abs_add_le yp (-yq)
  have hlt :
      |-(q.1 - p.1) * s₁ + (q.2 - p.2) * c₁| < ((1 : ℝ) + R) / 2 := by
    calc
      |-(q.1 - p.1) * s₁ + (q.2 - p.2) * c₁|
          = |yp - yq| := by rw [hcoord]
      _ ≤ |yp| + |yq| := htri
      _ < (1 : ℝ) / 2 + R / 2 := add_lt_add_of_lt_of_le hyp hyq
      _ = ((1 : ℝ) + R) / 2 := by ring
  exact not_lt_of_ge (by simpa [R, add_assoc] using hsep) hlt

/--
Sufficient relative separating-axis criterion for arbitrary orientations.

If the center displacement is separated by the sum of projected half-widths
along one of the first square's displayed axes, then the two open squares are
disjoint.  The converse is the harder separating-axis theorem still needed by
the center-area contact reduction.
-/
theorem openUnitSquare_disjoint_of_relative_coordinate_sep
    {p q : Point} {c₁ s₁ c₂ s₂ : ℝ}
    (hcircle₂ : c₂ ^ 2 + s₂ ^ 2 = 1)
    (hsep :
      ((1 : ℝ) + |c₂ * c₁ + s₂ * s₁| + |-(c₂ * s₁) + s₂ * c₁|) / 2 ≤
          |(q.1 - p.1) * c₁ + (q.2 - p.2) * s₁| ∨
      ((1 : ℝ) + |c₂ * c₁ + s₂ * s₁| + |-(c₂ * s₁) + s₂ * c₁|) / 2 ≤
          |-(q.1 - p.1) * s₁ + (q.2 - p.2) * c₁|) :
    Disjoint (openUnitSquare p c₁ s₁) (openUnitSquare q c₂ s₂) := by
  rcases hsep with hsep | hsep
  · exact disjoint_openUnitSquare_of_firstCoord_relativeSep hcircle₂ hsep
  · exact disjoint_openUnitSquare_of_secondCoord_relativeSep hcircle₂ hsep

/--
Common-orientation right/upper adjacent branch after choosing a displayed
orientation with nonnegative direction coordinates.

If the two outside squares have the same displayed orientation with
nonnegative direction coordinates, then same-orientation disjointness supplies
one of the four signed local-coordinate separations, and the preceding four
branches prove the center-area lower bound.
-/
lemma adjacentRightAbove_triangleArea_ge_half_of_sameOrientation_nonneg
    {B C : Point} {c s : ℝ}
    (hc0 : 0 ≤ c) (hs0 : 0 ≤ s)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B c s → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C c s → (1 : ℝ) / 2 ≤ z.2)
    (hBC : Disjoint (openUnitSquare B c s) (openUnitSquare C c s))
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  have hsep := sameOrientation_openUnitSquare_disjoint_coordinate_sep hBC
  rcases hsep with halpha_abs | hbeta_abs
  · by_cases halpha_nonneg : 0 ≤ (C.1 - B.1) * c + (C.2 - B.2) * s
    · have halpha : 1 ≤ (C.1 - B.1) * c + (C.2 - B.2) * s := by
        rwa [abs_of_nonneg halpha_nonneg] at halpha_abs
      exact adjacentRightAbove_triangleArea_ge_half_of_sameOrientation_firstLocalSep
        hc0 hs0 hcircle hB_right hC_above hBCsmall hnonobtuse halpha
    · have halpha_neg' : (C.1 - B.1) * c + (C.2 - B.2) * s < 0 :=
        lt_of_not_ge halpha_nonneg
      have halpha_neg :
          1 ≤ -((C.1 - B.1) * c + (C.2 - B.2) * s) := by
        rwa [abs_of_neg halpha_neg'] at halpha_abs
      exact adjacentRightAbove_triangleArea_ge_half_of_sameOrientation_negFirstLocalSep
        hc0 hs0 hcircle hB_right hC_above hBCsmall hnonobtuse halpha_neg
  · by_cases hbeta_nonneg : 0 ≤ -(C.1 - B.1) * s + (C.2 - B.2) * c
    · have hbeta : 1 ≤ -(C.1 - B.1) * s + (C.2 - B.2) * c := by
        rwa [abs_of_nonneg hbeta_nonneg] at hbeta_abs
      exact adjacentRightAbove_triangleArea_ge_half_of_sameOrientation_localSep
        hc0 hs0 hcircle hB_right hC_above hBCsmall hnonobtuse hbeta
    · have hbeta_neg' : -(C.1 - B.1) * s + (C.2 - B.2) * c < 0 :=
        lt_of_not_ge hbeta_nonneg
      have hbeta_neg :
          1 ≤ (C.1 - B.1) * s - (C.2 - B.2) * c := by
        rw [abs_of_neg hbeta_neg'] at hbeta_abs
        linarith
      exact adjacentRightAbove_triangleArea_ge_half_of_sameOrientation_negSecondLocalSep
        hc0 hs0 hcircle hB_right hC_above hnonobtuse hbeta_neg

/--
Common-orientation right/upper adjacent branch.

If the two outside squares have the same displayed orientation, then
same-orientation disjointness supplies one of the four signed local-coordinate
separations after sign-normalizing the common displayed orientation.  The
underlying open squares are unchanged by this normalization.
-/
lemma adjacentRightAbove_triangleArea_ge_half_of_sameOrientation
    {B C : Point} {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B c s → (1 : ℝ) / 2 ≤ z.1)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C c s → (1 : ℝ) / 2 ≤ z.2)
    (hBC : Disjoint (openUnitSquare B c s) (openUnitSquare C c s))
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  obtain ⟨c', s', hc'0, hs'0, hcircle', _hsum, heqB, heqC⟩ :=
    exists_nonneg_orientation_openUnitSquare_eq_two B C c s hcircle
  have hB_right' :
      ∀ {z : Point}, z ∈ openUnitSquare B c' s' → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    exact hB_right (by simpa [heqB] using hz)
  have hC_above' :
      ∀ {z : Point}, z ∈ openUnitSquare C c' s' → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    exact hC_above (by simpa [heqC] using hz)
  have hBC' : Disjoint (openUnitSquare B c' s') (openUnitSquare C c' s') := by
    simpa [heqB, heqC] using hBC
  exact adjacentRightAbove_triangleArea_ge_half_of_sameOrientation_nonneg
    hc'0 hs'0 hcircle' hB_right' hC_above' hBC' hBCsmall hnonobtuse

private lemma reflectFirst_mem_openUnitSquare
    {p z : Point} {c s : ℝ}
    (hz : z ∈ openUnitSquare ((-p.1, p.2) : Point) c (-s)) :
    ((-z.1, z.2) : Point) ∈ openUnitSquare p c s := by
  dsimp [openUnitSquare] at hz ⊢
  constructor
  · have hcoord :
        ((-z.1) - p.1) * c + (z.2 - p.2) * s =
          -((z.1 - -p.1) * c + (z.2 - p.2) * (-s)) := by
      ring
    rw [hcoord, abs_neg]
    exact hz.1
  · have hcoord :
        -((-z.1) - p.1) * s + (z.2 - p.2) * c =
          -(z.1 - -p.1) * (-s) + (z.2 - p.2) * c := by
      ring
    rw [hcoord]
    exact hz.2

private lemma reflectSecond_mem_openUnitSquare
    {p z : Point} {c s : ℝ}
    (hz : z ∈ openUnitSquare ((p.1, -p.2) : Point) c (-s)) :
    ((z.1, -z.2) : Point) ∈ openUnitSquare p c s := by
  dsimp [openUnitSquare] at hz ⊢
  constructor
  · have hcoord :
        (z.1 - p.1) * c + ((-z.2) - p.2) * s =
          (z.1 - p.1) * c + (z.2 - -p.2) * (-s) := by
      ring
    rw [hcoord]
    exact hz.1
  · have hcoord :
        -(z.1 - p.1) * s + ((-z.2) - p.2) * c =
          - (-(z.1 - p.1) * (-s) + (z.2 - -p.2) * c) := by
      ring
    rw [hcoord, abs_neg]
    exact hz.2

private lemma reflectBoth_mem_openUnitSquare
    {p z : Point} {c s : ℝ}
    (hz : z ∈ openUnitSquare ((-p.1, -p.2) : Point) c s) :
    ((-z.1, -z.2) : Point) ∈ openUnitSquare p c s := by
  dsimp [openUnitSquare] at hz ⊢
  constructor
  · have hcoord :
        ((-z.1) - p.1) * c + ((-z.2) - p.2) * s =
          -((z.1 - -p.1) * c + (z.2 - -p.2) * s) := by
      ring
    rw [hcoord, abs_neg]
    exact hz.1
  · have hcoord :
        -((-z.1) - p.1) * s + ((-z.2) - p.2) * c =
          - (-(z.1 - -p.1) * s + (z.2 - -p.2) * c) := by
      ring
    rw [hcoord, abs_neg]
    exact hz.2

private lemma NonobtuseTriangle_reflectFirstCoord_origin
    {B C : Point}
    (h : NonobtuseTriangle ((0, 0) : Point) B C) :
    NonobtuseTriangle ((0, 0) : Point)
      ((-B.1, B.2) : Point) ((-C.1, C.2) : Point) := by
  rcases h with ⟨hO, hB, hC⟩
  refine ⟨?_, ?_, ?_⟩ <;> dsimp [dotAt] at hO hB hC ⊢ <;> nlinarith

private lemma NonobtuseTriangle_reflectSecondCoord_origin
    {B C : Point}
    (h : NonobtuseTriangle ((0, 0) : Point) B C) :
    NonobtuseTriangle ((0, 0) : Point)
      ((B.1, -B.2) : Point) ((C.1, -C.2) : Point) := by
  rcases h with ⟨hO, hB, hC⟩
  refine ⟨?_, ?_, ?_⟩ <;> dsimp [dotAt] at hO hB hC ⊢ <;> nlinarith

private lemma NonobtuseTriangle_reflectBothCoords_origin
    {B C : Point}
    (h : NonobtuseTriangle ((0, 0) : Point) B C) :
    NonobtuseTriangle ((0, 0) : Point)
      ((-B.1, -B.2) : Point) ((-C.1, -C.2) : Point) := by
  rcases h with ⟨hO, hB, hC⟩
  refine ⟨?_, ?_, ?_⟩ <;> dsimp [dotAt] at hO hB hC ⊢ <;> nlinarith

private lemma reflectFirst_mem_origin_openUnitSquare
    {z : Point}
    (hz : z ∈ openUnitSquare ((0, 0) : Point) 1 0) :
    ((-z.1, z.2) : Point) ∈ openUnitSquare ((0, 0) : Point) 1 0 := by
  dsimp [openUnitSquare] at hz ⊢
  simpa [abs_neg] using hz

private lemma reflectSecond_mem_origin_openUnitSquare
    {z : Point}
    (hz : z ∈ openUnitSquare ((0, 0) : Point) 1 0) :
    ((z.1, -z.2) : Point) ∈ openUnitSquare ((0, 0) : Point) 1 0 := by
  dsimp [openUnitSquare] at hz ⊢
  simpa [abs_neg] using hz

private lemma disjoint_origin_reflectFirst_openUnitSquare
    {P : Point} {c s : ℝ}
    (h : Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare P c s)) :
    Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare ((-P.1, P.2) : Point) c (-s)) := by
  rw [Set.disjoint_left]
  intro z hz0 hzP
  exact Set.disjoint_left.mp h
    (reflectFirst_mem_origin_openUnitSquare hz0)
    (reflectFirst_mem_openUnitSquare (p := P) (z := z) hzP)

private lemma disjoint_origin_reflectSecond_openUnitSquare
    {P : Point} {c s : ℝ}
    (h : Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare P c s)) :
    Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare ((P.1, -P.2) : Point) c (-s)) := by
  rw [Set.disjoint_left]
  intro z hz0 hzP
  exact Set.disjoint_left.mp h
    (reflectSecond_mem_origin_openUnitSquare hz0)
    (reflectSecond_mem_openUnitSquare (p := P) (z := z) hzP)

private lemma disjoint_reflectFirst_openUnitSquare
    {B C : Point} {cB sB cC sC : ℝ}
    (h : Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC)) :
    Disjoint (openUnitSquare ((-B.1, B.2) : Point) cB (-sB))
      (openUnitSquare ((-C.1, C.2) : Point) cC (-sC)) := by
  rw [Set.disjoint_left]
  intro z hzB hzC
  exact Set.disjoint_left.mp h
    (reflectFirst_mem_openUnitSquare (p := B) (z := z) hzB)
    (reflectFirst_mem_openUnitSquare (p := C) (z := z) hzC)

private lemma disjoint_reflectSecond_openUnitSquare
    {B C : Point} {cB sB cC sC : ℝ}
    (h : Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC)) :
    Disjoint (openUnitSquare ((B.1, -B.2) : Point) cB (-sB))
      (openUnitSquare ((C.1, -C.2) : Point) cC (-sC)) := by
  rw [Set.disjoint_left]
  intro z hzB hzC
  exact Set.disjoint_left.mp h
    (reflectSecond_mem_openUnitSquare (p := B) (z := z) hzB)
    (reflectSecond_mem_openUnitSquare (p := C) (z := z) hzC)

/--
Left/upper adjacent branch at the right square's relative-projection threshold,
obtained by reflecting the checked right/upper representative.
-/
lemma adjacentLeftAbove_triangleArea_ge_half_of_rightOrientation_relativeSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : sB ≤ 0)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_left :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → z.1 ≤ -(1 : ℝ) / 2)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hwidth :
      cB - sB ≤ |cC * cB + sC * sB| + |cC * sB - sC * cB|)
    (hsep :
      ((1 : ℝ) + |cC * cB + sC * sB| + |cC * sB - sC * cB|) / 2 ≤
          |-(C.1 - B.1) * sB + (C.2 - B.2) * cB| ∨
      ((1 : ℝ) + |cC * cB + sC * sB| + |cC * sB - sC * cB|) / 2 ≤
          |-((C.1 - B.1) * cB + (C.2 - B.2) * sB)|) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := (-B.1, B.2)
  let C' : Point := (-C.1, C.2)
  have hsB'0 : 0 ≤ -sB := by linarith
  have hcircleB' : cB ^ 2 + (-sB) ^ 2 = 1 := by nlinarith [hcircleB]
  have hcircleC' : cC ^ 2 + (-sC) ^ 2 = 1 := by nlinarith [hcircleC]
  have hB'_right :
      ∀ {z : Point}, z ∈ openUnitSquare B' cB (-sB) → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    have hzB : ((-z.1, z.2) : Point) ∈ openUnitSquare B cB sB := by
      simpa [B'] using reflectFirst_mem_openUnitSquare (p := B) (z := z) hz
    have hleft := hB_left (z := ((-z.1, z.2) : Point)) hzB
    dsimp at hleft
    linarith
  have hC'_above :
      ∀ {z : Point}, z ∈ openUnitSquare C' cC (-sC) → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    have hzC : ((-z.1, z.2) : Point) ∈ openUnitSquare C cC sC := by
      simpa [C'] using reflectFirst_mem_openUnitSquare (p := C) (z := z) hz
    exact hC_above (z := ((-z.1, z.2) : Point)) hzC
  have hwidth' :
      cB + (-sB) ≤
        |cC * cB + (-sC) * (-sB)| + |-(cC * (-sB)) + (-sC) * cB| := by
    convert hwidth using 1
    ring_nf
  have hsep' :
      ((1 : ℝ) + |cC * cB + (-sC) * (-sB)|
          + |-(cC * (-sB)) + (-sC) * cB|) / 2 ≤
          |-(C'.1 - B'.1) * (-sB) + (C'.2 - B'.2) * cB| ∨
      ((1 : ℝ) + |cC * cB + (-sC) * (-sB)|
          + |-(cC * (-sB)) + (-sC) * cB|) / 2 ≤
          |(C'.1 - B'.1) * cB + (C'.2 - B'.2) * (-sB)| := by
    rcases hsep with hsep | hsep
    · exact Or.inl (by
        dsimp [B', C']
        convert hsep using 1
        · ring_nf
        · congr 1
          ring)
    · exact Or.inr (by
        dsimp [B', C']
        convert hsep using 1
        · ring_nf
        · congr 1
          ring)
  have harea' :
      (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_relativeSep
      (B := B') (C := C') (cB := cB) (sB := -sB) (cC := cC) (sC := -sC)
      hcB0 hsB'0 hcircleB' hcircleC' hB'_right hC'_above
      (by simpa [B', C', sqDistance_reflectFirst B C] using hBCsmall)
      (NonobtuseTriangle_reflectFirstCoord_origin hnonobtuse)
      hwidth' hsep'
  simpa [B', C', triangleArea_reflectFirstCoord_origin B C] using harea'

/--
Right/lower adjacent branch at the right square's relative-projection threshold,
obtained by reflecting the checked right/upper representative.
-/
lemma adjacentRightBelow_triangleArea_ge_half_of_rightOrientation_relativeSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : sB ≤ 0)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_below :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → z.2 ≤ -(1 : ℝ) / 2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hwidth :
      cB - sB ≤ |cC * cB + sC * sB| + |cC * sB - sC * cB|)
    (hsep :
      ((1 : ℝ) + |cC * cB + sC * sB| + |cC * sB - sC * cB|) / 2 ≤
          |(C.1 - B.1) * sB - (C.2 - B.2) * cB| ∨
      ((1 : ℝ) + |cC * cB + sC * sB| + |cC * sB - sC * cB|) / 2 ≤
          |(C.1 - B.1) * cB + (C.2 - B.2) * sB|) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := (B.1, -B.2)
  let C' : Point := (C.1, -C.2)
  have hsB'0 : 0 ≤ -sB := by linarith
  have hcircleB' : cB ^ 2 + (-sB) ^ 2 = 1 := by nlinarith [hcircleB]
  have hcircleC' : cC ^ 2 + (-sC) ^ 2 = 1 := by nlinarith [hcircleC]
  have hB'_right :
      ∀ {z : Point}, z ∈ openUnitSquare B' cB (-sB) → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    have hzB : ((z.1, -z.2) : Point) ∈ openUnitSquare B cB sB := by
      simpa [B'] using reflectSecond_mem_openUnitSquare (p := B) (z := z) hz
    exact hB_right (z := ((z.1, -z.2) : Point)) hzB
  have hC'_above :
      ∀ {z : Point}, z ∈ openUnitSquare C' cC (-sC) → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    have hzC : ((z.1, -z.2) : Point) ∈ openUnitSquare C cC sC := by
      simpa [C'] using reflectSecond_mem_openUnitSquare (p := C) (z := z) hz
    have hbelow := hC_below (z := ((z.1, -z.2) : Point)) hzC
    dsimp at hbelow
    linarith
  have hwidth' :
      cB + (-sB) ≤
        |cC * cB + (-sC) * (-sB)| + |-(cC * (-sB)) + (-sC) * cB| := by
    convert hwidth using 1
    ring_nf
  have hsep' :
      ((1 : ℝ) + |cC * cB + (-sC) * (-sB)|
          + |-(cC * (-sB)) + (-sC) * cB|) / 2 ≤
          |-(C'.1 - B'.1) * (-sB) + (C'.2 - B'.2) * cB| ∨
      ((1 : ℝ) + |cC * cB + (-sC) * (-sB)|
          + |-(cC * (-sB)) + (-sC) * cB|) / 2 ≤
          |(C'.1 - B'.1) * cB + (C'.2 - B'.2) * (-sB)| := by
    rcases hsep with hsep | hsep
    · exact Or.inl (by
        dsimp [B', C']
        convert hsep using 1
        · ring_nf
        · apply congrArg abs
          ring)
    · exact Or.inr (by
        dsimp [B', C']
        convert hsep using 1
        · ring_nf
        · apply congrArg abs
          ring)
  have harea' :
      (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_relativeSep
      (B := B') (C := C') (cB := cB) (sB := -sB) (cC := cC) (sC := -sC)
      hcB0 hsB'0 hcircleB' hcircleC' hB'_right hC'_above
      (by simpa [B', C', sqDistance_reflectSecond B C] using hBCsmall)
      (NonobtuseTriangle_reflectSecondCoord_origin hnonobtuse)
      hwidth' hsep'
  simpa [B', C', triangleArea_reflectSecondCoord_origin B C] using harea'

/--
Left/lower adjacent branch at the right square's relative-projection threshold,
obtained by reflecting the checked right/upper representative.
-/
lemma adjacentLeftBelow_triangleArea_ge_half_of_rightOrientation_relativeSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : 0 ≤ sB)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_left :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → z.1 ≤ -(1 : ℝ) / 2)
    (hC_below :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → z.2 ≤ -(1 : ℝ) / 2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hwidth :
      cB + sB ≤ |cC * cB + sC * sB| + |-(cC * sB) + sC * cB|)
    (hsep :
      ((1 : ℝ) + |cC * cB + sC * sB| + |-(cC * sB) + sC * cB|) / 2 ≤
          |(C.1 - B.1) * sB - (C.2 - B.2) * cB| ∨
      ((1 : ℝ) + |cC * cB + sC * sB| + |-(cC * sB) + sC * cB|) / 2 ≤
          |-((C.1 - B.1) * cB + (C.2 - B.2) * sB)|) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := (-B.1, -B.2)
  let C' : Point := (-C.1, -C.2)
  have hB'_right :
      ∀ {z : Point}, z ∈ openUnitSquare B' cB sB → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    have hzB : ((-z.1, -z.2) : Point) ∈ openUnitSquare B cB sB := by
      simpa [B'] using reflectBoth_mem_openUnitSquare (p := B) (z := z) hz
    have hleft := hB_left (z := ((-z.1, -z.2) : Point)) hzB
    dsimp at hleft
    linarith
  have hC'_above :
      ∀ {z : Point}, z ∈ openUnitSquare C' cC sC → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    have hzC : ((-z.1, -z.2) : Point) ∈ openUnitSquare C cC sC := by
      simpa [C'] using reflectBoth_mem_openUnitSquare (p := C) (z := z) hz
    have hbelow := hC_below (z := ((-z.1, -z.2) : Point)) hzC
    dsimp at hbelow
    linarith
  have hsep' :
      ((1 : ℝ) + |cC * cB + sC * sB| + |-(cC * sB) + sC * cB|) / 2 ≤
          |-(C'.1 - B'.1) * sB + (C'.2 - B'.2) * cB| ∨
      ((1 : ℝ) + |cC * cB + sC * sB| + |-(cC * sB) + sC * cB|) / 2 ≤
          |(C'.1 - B'.1) * cB + (C'.2 - B'.2) * sB| := by
    rcases hsep with hsep | hsep
    · exact Or.inl (by dsimp [B', C']; convert hsep using 1; ring_nf)
    · exact Or.inr (by dsimp [B', C']; convert hsep using 1; ring_nf)
  have harea' :
      (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_relativeSep
      (B := B') (C := C') (cB := cB) (sB := sB) (cC := cC) (sC := sC)
      hcB0 hsB0 hcircleB hcircleC hB'_right hC'_above
      (by simpa [B', C', sqDistance_reflectBoth B C] using hBCsmall)
      (NonobtuseTriangle_reflectBothCoords_origin hnonobtuse)
      hwidth hsep'
  simpa [B', C', triangleArea_reflectBothCoords_origin B C] using harea'

/--
Left/upper adjacent branch for arbitrary outside orientations when the
separating axis is one of the left square's displayed axes and that square's
horizontal half-width is no larger than the upper square's vertical half-width.
-/
lemma adjacentLeftAbove_triangleArea_ge_half_of_rightOrientation_sep_of_halfWidth_le
    {B C : Point} {cB sB cC sC : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : sB ≤ 0)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hwidth : cB - sB ≤ |cC| + |sC|)
    (hB_left :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → z.1 ≤ -(1 : ℝ) / 2)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hsep :
      1 ≤ -(C.1 - B.1) * sB + (C.2 - B.2) * cB ∨
      1 ≤ (C.1 - B.1) * cB + (C.2 - B.2) * sB ∨
      1 ≤ (C.1 - B.1) * sB - (C.2 - B.2) * cB ∨
      1 ≤ -((C.1 - B.1) * cB + (C.2 - B.2) * sB)) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := (-B.1, B.2)
  let C' : Point := (-C.1, C.2)
  have hsB'0 : 0 ≤ -sB := by linarith
  have hcircleB' : cB ^ 2 + (-sB) ^ 2 = 1 := by nlinarith [hcircleB]
  have hcircleC' : cC ^ 2 + (-sC) ^ 2 = 1 := by nlinarith [hcircleC]
  have hwidth' : cB + (-sB) ≤ |cC| + |-sC| := by
    simpa [abs_neg] using hwidth
  have hB'_right :
      ∀ {z : Point}, z ∈ openUnitSquare B' cB (-sB) → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    have hzB : ((-z.1, z.2) : Point) ∈ openUnitSquare B cB sB := by
      simpa [B'] using reflectFirst_mem_openUnitSquare (p := B) (z := z) hz
    have hleft := hB_left (z := ((-z.1, z.2) : Point)) hzB
    dsimp at hleft
    linarith
  have hC'_above :
      ∀ {z : Point}, z ∈ openUnitSquare C' cC (-sC) → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    have hzC : ((-z.1, z.2) : Point) ∈ openUnitSquare C cC sC := by
      simpa [C'] using reflectFirst_mem_openUnitSquare (p := C) (z := z) hz
    exact hC_above (z := ((-z.1, z.2) : Point)) hzC
  have hsep' :
      1 ≤ -(C'.1 - B'.1) * (-sB) + (C'.2 - B'.2) * cB ∨
      1 ≤ (C'.1 - B'.1) * cB + (C'.2 - B'.2) * (-sB) ∨
      1 ≤ (C'.1 - B'.1) * (-sB) - (C'.2 - B'.2) * cB ∨
      1 ≤ -((C'.1 - B'.1) * cB + (C'.2 - B'.2) * (-sB)) := by
    rcases hsep with h₁ | hsep
    · exact Or.inl (by dsimp [B', C']; convert h₁ using 1; ring)
    rcases hsep with h₂ | hsep
    · exact Or.inr (Or.inr (Or.inr (by dsimp [B', C']; convert h₂ using 1; ring)))
    rcases hsep with h₃ | h₄
    · exact Or.inr (Or.inr (Or.inl (by dsimp [B', C']; convert h₃ using 1; ring)))
    · exact Or.inr (Or.inl (by dsimp [B', C']; convert h₄ using 1; ring))
  have harea' :
      (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_sep_of_halfWidth_le
      (B := B') (C := C') (cB := cB) (sB := -sB) (cC := cC) (sC := -sC)
      hcB0 hsB'0 hcircleB' hcircleC' hwidth' hB'_right hC'_above
      (by simpa [B', C', sqDistance_reflectFirst B C] using hBCsmall)
      (NonobtuseTriangle_reflectFirstCoord_origin hnonobtuse)
      hsep'
  simpa [B', C', triangleArea_reflectFirstCoord_origin B C] using harea'

/--
Right/lower adjacent branch for arbitrary outside orientations when the
separating axis is one of the right square's displayed axes and that square's
horizontal half-width is no larger than the lower square's vertical half-width.
-/
lemma adjacentRightBelow_triangleArea_ge_half_of_rightOrientation_sep_of_halfWidth_le
    {B C : Point} {cB sB cC sC : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : sB ≤ 0)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hwidth : cB - sB ≤ |cC| + |sC|)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_below :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → z.2 ≤ -(1 : ℝ) / 2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hsep :
      1 ≤ -(C.1 - B.1) * sB + (C.2 - B.2) * cB ∨
      1 ≤ (C.1 - B.1) * cB + (C.2 - B.2) * sB ∨
      1 ≤ (C.1 - B.1) * sB - (C.2 - B.2) * cB ∨
      1 ≤ -((C.1 - B.1) * cB + (C.2 - B.2) * sB)) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := (B.1, -B.2)
  let C' : Point := (C.1, -C.2)
  have hsB'0 : 0 ≤ -sB := by linarith
  have hcircleB' : cB ^ 2 + (-sB) ^ 2 = 1 := by nlinarith [hcircleB]
  have hcircleC' : cC ^ 2 + (-sC) ^ 2 = 1 := by nlinarith [hcircleC]
  have hwidth' : cB + (-sB) ≤ |cC| + |-sC| := by
    simpa [abs_neg] using hwidth
  have hB'_right :
      ∀ {z : Point}, z ∈ openUnitSquare B' cB (-sB) → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    have hzB : ((z.1, -z.2) : Point) ∈ openUnitSquare B cB sB := by
      simpa [B'] using reflectSecond_mem_openUnitSquare (p := B) (z := z) hz
    exact hB_right (z := ((z.1, -z.2) : Point)) hzB
  have hC'_above :
      ∀ {z : Point}, z ∈ openUnitSquare C' cC (-sC) → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    have hzC : ((z.1, -z.2) : Point) ∈ openUnitSquare C cC sC := by
      simpa [C'] using reflectSecond_mem_openUnitSquare (p := C) (z := z) hz
    have hbelow := hC_below (z := ((z.1, -z.2) : Point)) hzC
    dsimp at hbelow
    linarith
  have hsep' :
      1 ≤ -(C'.1 - B'.1) * (-sB) + (C'.2 - B'.2) * cB ∨
      1 ≤ (C'.1 - B'.1) * cB + (C'.2 - B'.2) * (-sB) ∨
      1 ≤ (C'.1 - B'.1) * (-sB) - (C'.2 - B'.2) * cB ∨
      1 ≤ -((C'.1 - B'.1) * cB + (C'.2 - B'.2) * (-sB)) := by
    rcases hsep with h₁ | hsep
    · exact Or.inr (Or.inr (Or.inl (by dsimp [B', C']; convert h₁ using 1; ring)))
    rcases hsep with h₂ | hsep
    · exact Or.inr (Or.inl (by dsimp [B', C']; convert h₂ using 1; ring))
    rcases hsep with h₃ | h₄
    · exact Or.inl (by dsimp [B', C']; convert h₃ using 1; ring)
    · exact Or.inr (Or.inr (Or.inr (by dsimp [B', C']; convert h₄ using 1; ring)))
  have harea' :
      (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_sep_of_halfWidth_le
      (B := B') (C := C') (cB := cB) (sB := -sB) (cC := cC) (sC := -sC)
      hcB0 hsB'0 hcircleB' hcircleC' hwidth' hB'_right hC'_above
      (by simpa [B', C', sqDistance_reflectSecond B C] using hBCsmall)
      (NonobtuseTriangle_reflectSecondCoord_origin hnonobtuse)
      hsep'
  simpa [B', C', triangleArea_reflectSecondCoord_origin B C] using harea'

/--
Left/lower adjacent branch for arbitrary outside orientations when the
separating axis is one of the left square's displayed axes and that square's
horizontal half-width is no larger than the lower square's vertical half-width.
-/
lemma adjacentLeftBelow_triangleArea_ge_half_of_rightOrientation_sep_of_halfWidth_le
    {B C : Point} {cB sB cC sC : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : 0 ≤ sB)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hwidth : cB + sB ≤ |cC| + |sC|)
    (hB_left :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → z.1 ≤ -(1 : ℝ) / 2)
    (hC_below :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → z.2 ≤ -(1 : ℝ) / 2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hsep :
      1 ≤ -(C.1 - B.1) * sB + (C.2 - B.2) * cB ∨
      1 ≤ (C.1 - B.1) * cB + (C.2 - B.2) * sB ∨
      1 ≤ (C.1 - B.1) * sB - (C.2 - B.2) * cB ∨
      1 ≤ -((C.1 - B.1) * cB + (C.2 - B.2) * sB)) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := (-B.1, -B.2)
  let C' : Point := (-C.1, -C.2)
  have hB'_right :
      ∀ {z : Point}, z ∈ openUnitSquare B' cB sB → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    have hzB : ((-z.1, -z.2) : Point) ∈ openUnitSquare B cB sB := by
      simpa [B'] using reflectBoth_mem_openUnitSquare (p := B) (z := z) hz
    have hleft := hB_left (z := ((-z.1, -z.2) : Point)) hzB
    dsimp at hleft
    linarith
  have hC'_above :
      ∀ {z : Point}, z ∈ openUnitSquare C' cC sC → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    have hzC : ((-z.1, -z.2) : Point) ∈ openUnitSquare C cC sC := by
      simpa [C'] using reflectBoth_mem_openUnitSquare (p := C) (z := z) hz
    have hbelow := hC_below (z := ((-z.1, -z.2) : Point)) hzC
    dsimp at hbelow
    linarith
  have hsep' :
      1 ≤ -(C'.1 - B'.1) * sB + (C'.2 - B'.2) * cB ∨
      1 ≤ (C'.1 - B'.1) * cB + (C'.2 - B'.2) * sB ∨
      1 ≤ (C'.1 - B'.1) * sB - (C'.2 - B'.2) * cB ∨
      1 ≤ -((C'.1 - B'.1) * cB + (C'.2 - B'.2) * sB) := by
    rcases hsep with h₁ | hsep
    · exact Or.inr (Or.inr (Or.inl (by dsimp [B', C']; convert h₁ using 1; ring)))
    rcases hsep with h₂ | hsep
    · exact Or.inr (Or.inr (Or.inr (by dsimp [B', C']; convert h₂ using 1; ring)))
    rcases hsep with h₃ | h₄
    · exact Or.inl (by dsimp [B', C']; convert h₃ using 1; ring)
    · exact Or.inr (Or.inl (by dsimp [B', C']; convert h₄ using 1; ring))
  have harea' :
      (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_sep_of_halfWidth_le
      (B := B') (C := C') (cB := cB) (sB := sB) (cC := cC) (sC := sC)
      hcB0 hsB0 hcircleB hcircleC hwidth hB'_right hC'_above
      (by simpa [B', C', sqDistance_reflectBoth B C] using hBCsmall)
      (NonobtuseTriangle_reflectBothCoords_origin hnonobtuse)
      hsep'
  simpa [B', C', triangleArea_reflectBothCoords_origin B C] using harea'

/--
Left/upper adjacent branch at the upper square's relative-projection threshold,
obtained by reflecting the checked right/upper representative.
-/
lemma adjacentLeftAbove_triangleArea_ge_half_of_upperOrientation_relativeSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcC0 : 0 ≤ cC) (hsC0 : sC ≤ 0)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_left :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → z.1 ≤ -(1 : ℝ) / 2)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hwidth :
      cC - sC ≤ |cB * cC + sB * sC| + |cB * sC - sB * cC|)
    (hsep :
      ((1 : ℝ) + |cB * cC + sB * sC| + |cB * sC - sB * cC|) / 2 ≤
          |-(C.1 - B.1) * sC + (C.2 - B.2) * cC| ∨
      ((1 : ℝ) + |cB * cC + sB * sC| + |cB * sC - sB * cC|) / 2 ≤
          |(C.1 - B.1) * cC + (C.2 - B.2) * sC|) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := (-B.1, B.2)
  let C' : Point := (-C.1, C.2)
  have hsC'0 : 0 ≤ -sC := by linarith
  have hcircleB' : cB ^ 2 + (-sB) ^ 2 = 1 := by nlinarith [hcircleB]
  have hcircleC' : cC ^ 2 + (-sC) ^ 2 = 1 := by nlinarith [hcircleC]
  have hB'_right :
      ∀ {z : Point}, z ∈ openUnitSquare B' cB (-sB) → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    have hzB : ((-z.1, z.2) : Point) ∈ openUnitSquare B cB sB := by
      simpa [B'] using reflectFirst_mem_openUnitSquare (p := B) (z := z) hz
    have hleft := hB_left (z := ((-z.1, z.2) : Point)) hzB
    dsimp at hleft
    linarith
  have hC'_above :
      ∀ {z : Point}, z ∈ openUnitSquare C' cC (-sC) → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    have hzC : ((-z.1, z.2) : Point) ∈ openUnitSquare C cC sC := by
      simpa [C'] using reflectFirst_mem_openUnitSquare (p := C) (z := z) hz
    exact hC_above (z := ((-z.1, z.2) : Point)) hzC
  have hwidth' :
      cC + (-sC) ≤
        |cB * cC + (-sB) * (-sC)| + |-(cB * (-sC)) + (-sB) * cC| := by
    convert hwidth using 1
    ring_nf
  have hsep' :
      ((1 : ℝ) + |cB * cC + (-sB) * (-sC)|
          + |-(cB * (-sC)) + (-sB) * cC|) / 2 ≤
          |(B'.1 - C'.1) * (-sC) - (B'.2 - C'.2) * cC| ∨
      ((1 : ℝ) + |cB * cC + (-sB) * (-sC)|
          + |-(cB * (-sC)) + (-sB) * cC|) / 2 ≤
          |(B'.1 - C'.1) * cC + (B'.2 - C'.2) * (-sC)| := by
    rcases hsep with hsep | hsep
    · exact Or.inl (by
        dsimp [B', C']
        convert hsep using 1
        · ring_nf
        · apply congrArg abs
          ring)
    · exact Or.inr (by
        dsimp [B', C']
        convert hsep using 1
        · ring_nf
        · apply congrArg abs
          ring)
  have harea' :
      (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_relativeSep
      (B := B') (C := C') (cB := cB) (sB := -sB) (cC := cC) (sC := -sC)
      hcC0 hsC'0 hcircleB' hcircleC' hB'_right hC'_above
      (by simpa [B', C', sqDistance_reflectFirst B C] using hBCsmall)
      (NonobtuseTriangle_reflectFirstCoord_origin hnonobtuse)
      hwidth' hsep'
  simpa [B', C', triangleArea_reflectFirstCoord_origin B C] using harea'

/--
Right/lower adjacent branch at the lower square's relative-projection threshold,
obtained by reflecting the checked right/upper representative.
-/
lemma adjacentRightBelow_triangleArea_ge_half_of_lowerOrientation_relativeSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcC0 : 0 ≤ cC) (hsC0 : sC ≤ 0)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_below :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → z.2 ≤ -(1 : ℝ) / 2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hwidth :
      cC - sC ≤ |cB * cC + sB * sC| + |cB * sC - sB * cC|)
    (hsep :
      ((1 : ℝ) + |cB * cC + sB * sC| + |cB * sC - sB * cC|) / 2 ≤
          |(C.1 - B.1) * sC - (C.2 - B.2) * cC| ∨
      ((1 : ℝ) + |cB * cC + sB * sC| + |cB * sC - sB * cC|) / 2 ≤
          |-((C.1 - B.1) * cC + (C.2 - B.2) * sC)|) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := (B.1, -B.2)
  let C' : Point := (C.1, -C.2)
  have hsC'0 : 0 ≤ -sC := by linarith
  have hcircleB' : cB ^ 2 + (-sB) ^ 2 = 1 := by nlinarith [hcircleB]
  have hcircleC' : cC ^ 2 + (-sC) ^ 2 = 1 := by nlinarith [hcircleC]
  have hB'_right :
      ∀ {z : Point}, z ∈ openUnitSquare B' cB (-sB) → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    have hzB : ((z.1, -z.2) : Point) ∈ openUnitSquare B cB sB := by
      simpa [B'] using reflectSecond_mem_openUnitSquare (p := B) (z := z) hz
    exact hB_right (z := ((z.1, -z.2) : Point)) hzB
  have hC'_above :
      ∀ {z : Point}, z ∈ openUnitSquare C' cC (-sC) → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    have hzC : ((z.1, -z.2) : Point) ∈ openUnitSquare C cC sC := by
      simpa [C'] using reflectSecond_mem_openUnitSquare (p := C) (z := z) hz
    have hbelow := hC_below (z := ((z.1, -z.2) : Point)) hzC
    dsimp at hbelow
    linarith
  have hwidth' :
      cC + (-sC) ≤
        |cB * cC + (-sB) * (-sC)| + |-(cB * (-sC)) + (-sB) * cC| := by
    convert hwidth using 1
    ring_nf
  have hsep' :
      ((1 : ℝ) + |cB * cC + (-sB) * (-sC)|
          + |-(cB * (-sC)) + (-sB) * cC|) / 2 ≤
          |(B'.1 - C'.1) * (-sC) - (B'.2 - C'.2) * cC| ∨
      ((1 : ℝ) + |cB * cC + (-sB) * (-sC)|
          + |-(cB * (-sC)) + (-sB) * cC|) / 2 ≤
          |(B'.1 - C'.1) * cC + (B'.2 - C'.2) * (-sC)| := by
    rcases hsep with hsep | hsep
    · exact Or.inl (by
        dsimp [B', C']
        convert hsep using 1
        · ring_nf
        · apply congrArg abs
          ring)
    · exact Or.inr (by
        dsimp [B', C']
        convert hsep using 1
        · ring_nf
        · apply congrArg abs
          ring)
  have harea' :
      (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_relativeSep
      (B := B') (C := C') (cB := cB) (sB := -sB) (cC := cC) (sC := -sC)
      hcC0 hsC'0 hcircleB' hcircleC' hB'_right hC'_above
      (by simpa [B', C', sqDistance_reflectSecond B C] using hBCsmall)
      (NonobtuseTriangle_reflectSecondCoord_origin hnonobtuse)
      hwidth' hsep'
  simpa [B', C', triangleArea_reflectSecondCoord_origin B C] using harea'

/--
Left/lower adjacent branch at the lower square's relative-projection threshold,
obtained by reflecting the checked right/upper representative.
-/
lemma adjacentLeftBelow_triangleArea_ge_half_of_lowerOrientation_relativeSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcC0 : 0 ≤ cC) (hsC0 : 0 ≤ sC)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_left :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → z.1 ≤ -(1 : ℝ) / 2)
    (hC_below :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → z.2 ≤ -(1 : ℝ) / 2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hwidth :
      cC + sC ≤ |cB * cC + sB * sC| + |-(cB * sC) + sB * cC|)
    (hsep :
      ((1 : ℝ) + |cB * cC + sB * sC| + |-(cB * sC) + sB * cC|) / 2 ≤
          |(C.1 - B.1) * sC - (C.2 - B.2) * cC| ∨
      ((1 : ℝ) + |cB * cC + sB * sC| + |-(cB * sC) + sB * cC|) / 2 ≤
          |(C.1 - B.1) * cC + (C.2 - B.2) * sC|) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := (-B.1, -B.2)
  let C' : Point := (-C.1, -C.2)
  have hB'_right :
      ∀ {z : Point}, z ∈ openUnitSquare B' cB sB → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    have hzB : ((-z.1, -z.2) : Point) ∈ openUnitSquare B cB sB := by
      simpa [B'] using reflectBoth_mem_openUnitSquare (p := B) (z := z) hz
    have hleft := hB_left (z := ((-z.1, -z.2) : Point)) hzB
    dsimp at hleft
    linarith
  have hC'_above :
      ∀ {z : Point}, z ∈ openUnitSquare C' cC sC → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    have hzC : ((-z.1, -z.2) : Point) ∈ openUnitSquare C cC sC := by
      simpa [C'] using reflectBoth_mem_openUnitSquare (p := C) (z := z) hz
    have hbelow := hC_below (z := ((-z.1, -z.2) : Point)) hzC
    dsimp at hbelow
    linarith
  have hsep' :
      ((1 : ℝ) + |cB * cC + sB * sC| + |-(cB * sC) + sB * cC|) / 2 ≤
          |(B'.1 - C'.1) * sC - (B'.2 - C'.2) * cC| ∨
      ((1 : ℝ) + |cB * cC + sB * sC| + |-(cB * sC) + sB * cC|) / 2 ≤
          |(B'.1 - C'.1) * cC + (B'.2 - C'.2) * sC| := by
    rcases hsep with hsep | hsep
    · exact Or.inl (by dsimp [B', C']; convert hsep using 1; ring_nf)
    · exact Or.inr (by dsimp [B', C']; convert hsep using 1; ring_nf)
  have harea' :
      (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_relativeSep
      (B := B') (C := C') (cB := cB) (sB := sB) (cC := cC) (sC := sC)
      hcC0 hsC0 hcircleB hcircleC hB'_right hC'_above
      (by simpa [B', C', sqDistance_reflectBoth B C] using hBCsmall)
      (NonobtuseTriangle_reflectBothCoords_origin hnonobtuse)
      hwidth hsep'
  simpa [B', C', triangleArea_reflectBothCoords_origin B C] using harea'

/--
Left/upper adjacent branch for arbitrary outside orientations when the
separating axis is one of the upper square's displayed axes and that square's
vertical half-width is no larger than the left square's horizontal half-width.
-/
lemma adjacentLeftAbove_triangleArea_ge_half_of_upperOrientation_sep_of_halfWidth_le
    {B C : Point} {cB sB cC sC : ℝ}
    (hcC0 : 0 ≤ cC) (hsC0 : sC ≤ 0)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hwidth : cC - sC ≤ |cB| + |sB|)
    (hB_left :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → z.1 ≤ -(1 : ℝ) / 2)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hsep :
      1 ≤ -(C.1 - B.1) * sC + (C.2 - B.2) * cC ∨
      1 ≤ -((C.1 - B.1) * cC + (C.2 - B.2) * sC) ∨
      1 ≤ (C.1 - B.1) * sC - (C.2 - B.2) * cC ∨
      1 ≤ (C.1 - B.1) * cC + (C.2 - B.2) * sC) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := (-B.1, B.2)
  let C' : Point := (-C.1, C.2)
  have hsC'0 : 0 ≤ -sC := by linarith
  have hcircleB' : cB ^ 2 + (-sB) ^ 2 = 1 := by nlinarith [hcircleB]
  have hcircleC' : cC ^ 2 + (-sC) ^ 2 = 1 := by nlinarith [hcircleC]
  have hwidth' : cC + (-sC) ≤ |cB| + |-sB| := by
    simpa [abs_neg] using hwidth
  have hB'_right :
      ∀ {z : Point}, z ∈ openUnitSquare B' cB (-sB) → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    have hzB : ((-z.1, z.2) : Point) ∈ openUnitSquare B cB sB := by
      simpa [B'] using reflectFirst_mem_openUnitSquare (p := B) (z := z) hz
    have hleft := hB_left (z := ((-z.1, z.2) : Point)) hzB
    dsimp at hleft
    linarith
  have hC'_above :
      ∀ {z : Point}, z ∈ openUnitSquare C' cC (-sC) → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    have hzC : ((-z.1, z.2) : Point) ∈ openUnitSquare C cC sC := by
      simpa [C'] using reflectFirst_mem_openUnitSquare (p := C) (z := z) hz
    exact hC_above (z := ((-z.1, z.2) : Point)) hzC
  have hsep' :
      1 ≤ (B'.1 - C'.1) * (-sC) - (B'.2 - C'.2) * cC ∨
      1 ≤ (B'.1 - C'.1) * cC + (B'.2 - C'.2) * (-sC) ∨
      1 ≤ -((B'.1 - C'.1) * (-sC)) + (B'.2 - C'.2) * cC ∨
      1 ≤ -((B'.1 - C'.1) * cC + (B'.2 - C'.2) * (-sC)) := by
    rcases hsep with h₁ | hsep
    · exact Or.inl (by dsimp [B', C']; convert h₁ using 1; ring)
    rcases hsep with h₂ | hsep
    · exact Or.inr (Or.inr (Or.inr (by dsimp [B', C']; convert h₂ using 1; ring)))
    rcases hsep with h₃ | h₄
    · exact Or.inr (Or.inr (Or.inl (by dsimp [B', C']; convert h₃ using 1; ring)))
    · exact Or.inr (Or.inl (by dsimp [B', C']; convert h₄ using 1; ring))
  have harea' :
      (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_sep_of_halfWidth_le
      (B := B') (C := C') (cB := cB) (sB := -sB) (cC := cC) (sC := -sC)
      hcC0 hsC'0 hcircleB' hcircleC' hwidth' hB'_right hC'_above
      (by simpa [B', C', sqDistance_reflectFirst B C] using hBCsmall)
      (NonobtuseTriangle_reflectFirstCoord_origin hnonobtuse)
      hsep'
  simpa [B', C', triangleArea_reflectFirstCoord_origin B C] using harea'

/--
Right/lower adjacent branch for arbitrary outside orientations when the
separating axis is one of the lower square's displayed axes and that square's
vertical half-width is no larger than the right square's horizontal half-width.
-/
lemma adjacentRightBelow_triangleArea_ge_half_of_lowerOrientation_sep_of_halfWidth_le
    {B C : Point} {cB sB cC sC : ℝ}
    (hcC0 : 0 ≤ cC) (hsC0 : sC ≤ 0)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hwidth : cC - sC ≤ |cB| + |sB|)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_below :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → z.2 ≤ -(1 : ℝ) / 2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hsep :
      1 ≤ -(C.1 - B.1) * sC + (C.2 - B.2) * cC ∨
      1 ≤ -((C.1 - B.1) * cC + (C.2 - B.2) * sC) ∨
      1 ≤ (C.1 - B.1) * sC - (C.2 - B.2) * cC ∨
      1 ≤ (C.1 - B.1) * cC + (C.2 - B.2) * sC) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := (B.1, -B.2)
  let C' : Point := (C.1, -C.2)
  have hsC'0 : 0 ≤ -sC := by linarith
  have hcircleB' : cB ^ 2 + (-sB) ^ 2 = 1 := by nlinarith [hcircleB]
  have hcircleC' : cC ^ 2 + (-sC) ^ 2 = 1 := by nlinarith [hcircleC]
  have hwidth' : cC + (-sC) ≤ |cB| + |-sB| := by
    simpa [abs_neg] using hwidth
  have hB'_right :
      ∀ {z : Point}, z ∈ openUnitSquare B' cB (-sB) → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    have hzB : ((z.1, -z.2) : Point) ∈ openUnitSquare B cB sB := by
      simpa [B'] using reflectSecond_mem_openUnitSquare (p := B) (z := z) hz
    exact hB_right (z := ((z.1, -z.2) : Point)) hzB
  have hC'_above :
      ∀ {z : Point}, z ∈ openUnitSquare C' cC (-sC) → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    have hzC : ((z.1, -z.2) : Point) ∈ openUnitSquare C cC sC := by
      simpa [C'] using reflectSecond_mem_openUnitSquare (p := C) (z := z) hz
    have hbelow := hC_below (z := ((z.1, -z.2) : Point)) hzC
    dsimp at hbelow
    linarith
  have hsep' :
      1 ≤ (B'.1 - C'.1) * (-sC) - (B'.2 - C'.2) * cC ∨
      1 ≤ (B'.1 - C'.1) * cC + (B'.2 - C'.2) * (-sC) ∨
      1 ≤ -((B'.1 - C'.1) * (-sC)) + (B'.2 - C'.2) * cC ∨
      1 ≤ -((B'.1 - C'.1) * cC + (B'.2 - C'.2) * (-sC)) := by
    rcases hsep with h₁ | hsep
    · exact Or.inr (Or.inr (Or.inl (by dsimp [B', C']; convert h₁ using 1; ring)))
    rcases hsep with h₂ | hsep
    · exact Or.inr (Or.inl (by dsimp [B', C']; convert h₂ using 1; ring))
    rcases hsep with h₃ | h₄
    · exact Or.inl (by dsimp [B', C']; convert h₃ using 1; ring)
    · exact Or.inr (Or.inr (Or.inr (by dsimp [B', C']; convert h₄ using 1; ring)))
  have harea' :
      (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_sep_of_halfWidth_le
      (B := B') (C := C') (cB := cB) (sB := -sB) (cC := cC) (sC := -sC)
      hcC0 hsC'0 hcircleB' hcircleC' hwidth' hB'_right hC'_above
      (by simpa [B', C', sqDistance_reflectSecond B C] using hBCsmall)
      (NonobtuseTriangle_reflectSecondCoord_origin hnonobtuse)
      hsep'
  simpa [B', C', triangleArea_reflectSecondCoord_origin B C] using harea'

/--
Left/lower adjacent branch for arbitrary outside orientations when the
separating axis is one of the lower square's displayed axes and that square's
vertical half-width is no larger than the left square's horizontal half-width.
-/
lemma adjacentLeftBelow_triangleArea_ge_half_of_lowerOrientation_sep_of_halfWidth_le
    {B C : Point} {cB sB cC sC : ℝ}
    (hcC0 : 0 ≤ cC) (hsC0 : 0 ≤ sC)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hwidth : cC + sC ≤ |cB| + |sB|)
    (hB_left :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → z.1 ≤ -(1 : ℝ) / 2)
    (hC_below :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → z.2 ≤ -(1 : ℝ) / 2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hsep :
      1 ≤ -(C.1 - B.1) * sC + (C.2 - B.2) * cC ∨
      1 ≤ -((C.1 - B.1) * cC + (C.2 - B.2) * sC) ∨
      1 ≤ (C.1 - B.1) * sC - (C.2 - B.2) * cC ∨
      1 ≤ (C.1 - B.1) * cC + (C.2 - B.2) * sC) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := (-B.1, -B.2)
  let C' : Point := (-C.1, -C.2)
  have hB'_right :
      ∀ {z : Point}, z ∈ openUnitSquare B' cB sB → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    have hzB : ((-z.1, -z.2) : Point) ∈ openUnitSquare B cB sB := by
      simpa [B'] using reflectBoth_mem_openUnitSquare (p := B) (z := z) hz
    have hleft := hB_left (z := ((-z.1, -z.2) : Point)) hzB
    dsimp at hleft
    linarith
  have hC'_above :
      ∀ {z : Point}, z ∈ openUnitSquare C' cC sC → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    have hzC : ((-z.1, -z.2) : Point) ∈ openUnitSquare C cC sC := by
      simpa [C'] using reflectBoth_mem_openUnitSquare (p := C) (z := z) hz
    have hbelow := hC_below (z := ((-z.1, -z.2) : Point)) hzC
    dsimp at hbelow
    linarith
  have hsep' :
      1 ≤ (B'.1 - C'.1) * sC - (B'.2 - C'.2) * cC ∨
      1 ≤ (B'.1 - C'.1) * cC + (B'.2 - C'.2) * sC ∨
      1 ≤ -((B'.1 - C'.1) * sC) + (B'.2 - C'.2) * cC ∨
      1 ≤ -((B'.1 - C'.1) * cC + (B'.2 - C'.2) * sC) := by
    rcases hsep with h₁ | hsep
    · exact Or.inr (Or.inr (Or.inl (by dsimp [B', C']; convert h₁ using 1; ring)))
    rcases hsep with h₂ | hsep
    · exact Or.inr (Or.inr (Or.inr (by dsimp [B', C']; convert h₂ using 1; ring)))
    rcases hsep with h₃ | h₄
    · exact Or.inl (by dsimp [B', C']; convert h₃ using 1; ring)
    · exact Or.inr (Or.inl (by dsimp [B', C']; convert h₄ using 1; ring))
  have harea' :
      (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_sep_of_halfWidth_le
      (B := B') (C := C') (cB := cB) (sB := sB) (cC := cC) (sC := sC)
      hcC0 hsC0 hcircleB hcircleC hwidth hB'_right hC'_above
      (by simpa [B', C', sqDistance_reflectBoth B C] using hBCsmall)
      (NonobtuseTriangle_reflectBothCoords_origin hnonobtuse)
      hsep'
  simpa [B', C', triangleArea_reflectBothCoords_origin B C] using harea'

/--
Left/upper finite-axis branch using the left square's displayed negative
second normal after reflecting to the checked right/upper representative.
-/
lemma adjacentLeftAbove_triangleArea_ge_half_of_rightOrientation_relativeNegSecondSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : sB ≤ 0)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_left :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → z.1 ≤ -(1 : ℝ) / 2)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hsep :
      ((1 : ℝ) + |cC * cB + sC * sB| + |cC * sB - sC * cB|) / 2 ≤
        (C.1 - B.1) * sB - (C.2 - B.2) * cB) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := (-B.1, B.2)
  let C' : Point := (-C.1, C.2)
  have hsB'0 : 0 ≤ -sB := by linarith
  have hcircleB' : cB ^ 2 + (-sB) ^ 2 = 1 := by nlinarith [hcircleB]
  have hcircleC' : cC ^ 2 + (-sC) ^ 2 = 1 := by nlinarith [hcircleC]
  have hB'_right :
      ∀ {z : Point}, z ∈ openUnitSquare B' cB (-sB) → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    have hzB : ((-z.1, z.2) : Point) ∈ openUnitSquare B cB sB := by
      simpa [B'] using reflectFirst_mem_openUnitSquare (p := B) (z := z) hz
    have hleft := hB_left (z := ((-z.1, z.2) : Point)) hzB
    dsimp at hleft
    linarith
  have hC'_above :
      ∀ {z : Point}, z ∈ openUnitSquare C' cC (-sC) → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    have hzC : ((-z.1, z.2) : Point) ∈ openUnitSquare C cC sC := by
      simpa [C'] using reflectFirst_mem_openUnitSquare (p := C) (z := z) hz
    exact hC_above (z := ((-z.1, z.2) : Point)) hzC
  have hdot' : 0 ≤ dotAt ((0, 0) : Point) B' C' := by
    dsimp [B', C', dotAt] at hdot ⊢
    nlinarith
  have hsep' :
      ((1 : ℝ) + |cC * cB + (-sC) * (-sB)|
          + |-(cC * (-sB)) + (-sC) * cB|) / 2 ≤
        (C'.1 - B'.1) * (-sB) - (C'.2 - B'.2) * cB := by
    dsimp [B', C']
    convert hsep using 1 <;> ring_nf
  have harea' :
      (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_relativeNegSecondSep
      (B := B') (C := C') (cB := cB) (sB := -sB) (cC := cC) (sC := -sC)
      hcB0 hsB'0 hcircleB' hcircleC' hB'_right hC'_above
      (by simpa [B', sqDistance_reflectFirst_origin B] using hBsmall)
      (by simpa [C', sqDistance_reflectFirst_origin C] using hCsmall)
      hdot' hsep'
  simpa [B', C', triangleArea_reflectFirstCoord_origin B C] using harea'

/--
Right/lower finite-axis branch using the right square's displayed negative
second normal after reflecting to the checked right/upper representative.
-/
lemma adjacentRightBelow_triangleArea_ge_half_of_rightOrientation_relativeNegSecondSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : sB ≤ 0)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_below :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → z.2 ≤ -(1 : ℝ) / 2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hsep :
      ((1 : ℝ) + |cC * cB + sC * sB| + |cC * sB - sC * cB|) / 2 ≤
        -((C.1 - B.1) * sB) + (C.2 - B.2) * cB) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := (B.1, -B.2)
  let C' : Point := (C.1, -C.2)
  have hsB'0 : 0 ≤ -sB := by linarith
  have hcircleB' : cB ^ 2 + (-sB) ^ 2 = 1 := by nlinarith [hcircleB]
  have hcircleC' : cC ^ 2 + (-sC) ^ 2 = 1 := by nlinarith [hcircleC]
  have hB'_right :
      ∀ {z : Point}, z ∈ openUnitSquare B' cB (-sB) → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    have hzB : ((z.1, -z.2) : Point) ∈ openUnitSquare B cB sB := by
      simpa [B'] using reflectSecond_mem_openUnitSquare (p := B) (z := z) hz
    exact hB_right (z := ((z.1, -z.2) : Point)) hzB
  have hC'_above :
      ∀ {z : Point}, z ∈ openUnitSquare C' cC (-sC) → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    have hzC : ((z.1, -z.2) : Point) ∈ openUnitSquare C cC sC := by
      simpa [C'] using reflectSecond_mem_openUnitSquare (p := C) (z := z) hz
    have hbelow := hC_below (z := ((z.1, -z.2) : Point)) hzC
    dsimp at hbelow
    linarith
  have hdot' : 0 ≤ dotAt ((0, 0) : Point) B' C' := by
    dsimp [B', C', dotAt] at hdot ⊢
    nlinarith
  have hsep' :
      ((1 : ℝ) + |cC * cB + (-sC) * (-sB)|
          + |-(cC * (-sB)) + (-sC) * cB|) / 2 ≤
        (C'.1 - B'.1) * (-sB) - (C'.2 - B'.2) * cB := by
    dsimp [B', C']
    convert hsep using 1 <;> ring_nf
  have harea' :
      (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_relativeNegSecondSep
      (B := B') (C := C') (cB := cB) (sB := -sB) (cC := cC) (sC := -sC)
      hcB0 hsB'0 hcircleB' hcircleC' hB'_right hC'_above
      (by simpa [B', sqDistance_reflectSecond_origin B] using hBsmall)
      (by simpa [C', sqDistance_reflectSecond_origin C] using hCsmall)
      hdot' hsep'
  simpa [B', C', triangleArea_reflectSecondCoord_origin B C] using harea'

/--
Left/lower finite-axis branch using the left square's displayed negative second
normal after reflecting to the checked right/upper representative.
-/
lemma adjacentLeftBelow_triangleArea_ge_half_of_rightOrientation_relativeNegSecondSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : 0 ≤ sB)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_left :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → z.1 ≤ -(1 : ℝ) / 2)
    (hC_below :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → z.2 ≤ -(1 : ℝ) / 2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hsep :
      ((1 : ℝ) + |cC * cB + sC * sB| + |-(cC * sB) + sC * cB|) / 2 ≤
        -((C.1 - B.1) * sB) + (C.2 - B.2) * cB) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := (-B.1, -B.2)
  let C' : Point := (-C.1, -C.2)
  have hB'_right :
      ∀ {z : Point}, z ∈ openUnitSquare B' cB sB → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    have hzB : ((-z.1, -z.2) : Point) ∈ openUnitSquare B cB sB := by
      simpa [B'] using reflectBoth_mem_openUnitSquare (p := B) (z := z) hz
    have hleft := hB_left (z := ((-z.1, -z.2) : Point)) hzB
    dsimp at hleft
    linarith
  have hC'_above :
      ∀ {z : Point}, z ∈ openUnitSquare C' cC sC → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    have hzC : ((-z.1, -z.2) : Point) ∈ openUnitSquare C cC sC := by
      simpa [C'] using reflectBoth_mem_openUnitSquare (p := C) (z := z) hz
    have hbelow := hC_below (z := ((-z.1, -z.2) : Point)) hzC
    dsimp at hbelow
    linarith
  have hdot' : 0 ≤ dotAt ((0, 0) : Point) B' C' := by
    dsimp [B', C', dotAt] at hdot ⊢
    nlinarith
  have hsep' :
      ((1 : ℝ) + |cC * cB + sC * sB|
          + |-(cC * sB) + sC * cB|) / 2 ≤
        (C'.1 - B'.1) * sB - (C'.2 - B'.2) * cB := by
    dsimp [B', C']
    convert hsep using 1; ring_nf
  have harea' :
      (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_relativeNegSecondSep
      (B := B') (C := C') (cB := cB) (sB := sB) (cC := cC) (sC := sC)
      hcB0 hsB0 hcircleB hcircleC hB'_right hC'_above
      (by simpa [B', sqDistance_reflectBoth_origin B] using hBsmall)
      (by simpa [C', sqDistance_reflectBoth_origin C] using hCsmall)
      hdot' hsep'
  simpa [B', C', triangleArea_reflectBothCoords_origin B C] using harea'

/--
Left/upper finite-axis branch using the upper square's displayed negative
second normal after reflecting to the checked right/upper representative.
-/
lemma adjacentLeftAbove_triangleArea_ge_half_of_upperOrientation_relativeNegSecondSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcC0 : 0 ≤ cC) (hsC0 : sC ≤ 0)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_left :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → z.1 ≤ -(1 : ℝ) / 2)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hsep :
      ((1 : ℝ) + |cB * cC + sB * sC| + |cB * sC - sB * cC|) / 2 ≤
        (C.1 - B.1) * sC - (C.2 - B.2) * cC) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := (-B.1, B.2)
  let C' : Point := (-C.1, C.2)
  have hsC'0 : 0 ≤ -sC := by linarith
  have hcircleB' : cB ^ 2 + (-sB) ^ 2 = 1 := by nlinarith [hcircleB]
  have hcircleC' : cC ^ 2 + (-sC) ^ 2 = 1 := by nlinarith [hcircleC]
  have hB'_right :
      ∀ {z : Point}, z ∈ openUnitSquare B' cB (-sB) → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    have hzB : ((-z.1, z.2) : Point) ∈ openUnitSquare B cB sB := by
      simpa [B'] using reflectFirst_mem_openUnitSquare (p := B) (z := z) hz
    have hleft := hB_left (z := ((-z.1, z.2) : Point)) hzB
    dsimp at hleft
    linarith
  have hC'_above :
      ∀ {z : Point}, z ∈ openUnitSquare C' cC (-sC) → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    have hzC : ((-z.1, z.2) : Point) ∈ openUnitSquare C cC sC := by
      simpa [C'] using reflectFirst_mem_openUnitSquare (p := C) (z := z) hz
    exact hC_above (z := ((-z.1, z.2) : Point)) hzC
  have hdot' : 0 ≤ dotAt ((0, 0) : Point) B' C' := by
    dsimp [B', C', dotAt] at hdot ⊢
    nlinarith
  have hsep' :
      ((1 : ℝ) + |cB * cC + (-sB) * (-sC)|
          + |-(cB * (-sC)) + (-sB) * cC|) / 2 ≤
        -((B'.1 - C'.1) * (-sC)) + (B'.2 - C'.2) * cC := by
    dsimp [B', C']
    convert hsep using 1 <;> ring_nf
  have harea' :
      (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_relativeNegSecondSep
      (B := B') (C := C') (cB := cB) (sB := -sB) (cC := cC) (sC := -sC)
      hcC0 hsC'0 hcircleB' hcircleC' hB'_right hC'_above
      (by simpa [B', sqDistance_reflectFirst_origin B] using hBsmall)
      (by simpa [C', sqDistance_reflectFirst_origin C] using hCsmall)
      hdot' hsep'
  simpa [B', C', triangleArea_reflectFirstCoord_origin B C] using harea'

/--
Right/lower finite-axis branch using the lower square's displayed negative
second normal after reflecting to the checked right/upper representative.
-/
lemma adjacentRightBelow_triangleArea_ge_half_of_lowerOrientation_relativeNegSecondSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcC0 : 0 ≤ cC) (hsC0 : sC ≤ 0)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_below :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → z.2 ≤ -(1 : ℝ) / 2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hsep :
      ((1 : ℝ) + |cB * cC + sB * sC| + |cB * sC - sB * cC|) / 2 ≤
        -((C.1 - B.1) * sC) + (C.2 - B.2) * cC) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := (B.1, -B.2)
  let C' : Point := (C.1, -C.2)
  have hsC'0 : 0 ≤ -sC := by linarith
  have hcircleB' : cB ^ 2 + (-sB) ^ 2 = 1 := by nlinarith [hcircleB]
  have hcircleC' : cC ^ 2 + (-sC) ^ 2 = 1 := by nlinarith [hcircleC]
  have hB'_right :
      ∀ {z : Point}, z ∈ openUnitSquare B' cB (-sB) → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    have hzB : ((z.1, -z.2) : Point) ∈ openUnitSquare B cB sB := by
      simpa [B'] using reflectSecond_mem_openUnitSquare (p := B) (z := z) hz
    exact hB_right (z := ((z.1, -z.2) : Point)) hzB
  have hC'_above :
      ∀ {z : Point}, z ∈ openUnitSquare C' cC (-sC) → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    have hzC : ((z.1, -z.2) : Point) ∈ openUnitSquare C cC sC := by
      simpa [C'] using reflectSecond_mem_openUnitSquare (p := C) (z := z) hz
    have hbelow := hC_below (z := ((z.1, -z.2) : Point)) hzC
    dsimp at hbelow
    linarith
  have hdot' : 0 ≤ dotAt ((0, 0) : Point) B' C' := by
    dsimp [B', C', dotAt] at hdot ⊢
    nlinarith
  have hsep' :
      ((1 : ℝ) + |cB * cC + (-sB) * (-sC)|
          + |-(cB * (-sC)) + (-sB) * cC|) / 2 ≤
        -((B'.1 - C'.1) * (-sC)) + (B'.2 - C'.2) * cC := by
    dsimp [B', C']
    convert hsep using 1 <;> ring_nf
  have harea' :
      (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_relativeNegSecondSep
      (B := B') (C := C') (cB := cB) (sB := -sB) (cC := cC) (sC := -sC)
      hcC0 hsC'0 hcircleB' hcircleC' hB'_right hC'_above
      (by simpa [B', sqDistance_reflectSecond_origin B] using hBsmall)
      (by simpa [C', sqDistance_reflectSecond_origin C] using hCsmall)
      hdot' hsep'
  simpa [B', C', triangleArea_reflectSecondCoord_origin B C] using harea'

/--
Left/lower finite-axis branch using the lower square's displayed negative
second normal after reflecting to the checked right/upper representative.
-/
lemma adjacentLeftBelow_triangleArea_ge_half_of_lowerOrientation_relativeNegSecondSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcC0 : 0 ≤ cC) (hsC0 : 0 ≤ sC)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_left :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → z.1 ≤ -(1 : ℝ) / 2)
    (hC_below :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → z.2 ≤ -(1 : ℝ) / 2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hsep :
      ((1 : ℝ) + |cB * cC + sB * sC| + |-(cB * sC) + sB * cC|) / 2 ≤
        -((C.1 - B.1) * sC) + (C.2 - B.2) * cC) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := (-B.1, -B.2)
  let C' : Point := (-C.1, -C.2)
  have hB'_right :
      ∀ {z : Point}, z ∈ openUnitSquare B' cB sB → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    have hzB : ((-z.1, -z.2) : Point) ∈ openUnitSquare B cB sB := by
      simpa [B'] using reflectBoth_mem_openUnitSquare (p := B) (z := z) hz
    have hleft := hB_left (z := ((-z.1, -z.2) : Point)) hzB
    dsimp at hleft
    linarith
  have hC'_above :
      ∀ {z : Point}, z ∈ openUnitSquare C' cC sC → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    have hzC : ((-z.1, -z.2) : Point) ∈ openUnitSquare C cC sC := by
      simpa [C'] using reflectBoth_mem_openUnitSquare (p := C) (z := z) hz
    have hbelow := hC_below (z := ((-z.1, -z.2) : Point)) hzC
    dsimp at hbelow
    linarith
  have hdot' : 0 ≤ dotAt ((0, 0) : Point) B' C' := by
    dsimp [B', C', dotAt] at hdot ⊢
    nlinarith
  have hsep' :
      ((1 : ℝ) + |cB * cC + sB * sC|
          + |-(cB * sC) + sB * cC|) / 2 ≤
        -((B'.1 - C'.1) * sC) + (B'.2 - C'.2) * cC := by
    dsimp [B', C']
    convert hsep using 1; ring_nf
  have harea' :
      (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_relativeNegSecondSep
      (B := B') (C := C') (cB := cB) (sB := sB) (cC := cC) (sC := sC)
      hcC0 hsC0 hcircleB hcircleC hB'_right hC'_above
      (by simpa [B', sqDistance_reflectBoth_origin B] using hBsmall)
      (by simpa [C', sqDistance_reflectBoth_origin C] using hCsmall)
      hdot' hsep'
  simpa [B', C', triangleArea_reflectBothCoords_origin B C] using harea'

/--
Left/upper finite-axis branch using the left square's displayed positive first
normal after reflecting to the checked right/upper representative.
-/
lemma adjacentLeftAbove_triangleArea_ge_half_of_rightOrientation_relativeFirstSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : sB ≤ 0)
    (hcC0 : 0 ≤ cC) (hsC0 : sC ≤ 0)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_left :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → z.1 ≤ -(1 : ℝ) / 2)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hsep :
      ((1 : ℝ) + |cC * cB + sC * sB| + |cC * sB - sC * cB|) / 2 ≤
        -((C.1 - B.1) * cB + (C.2 - B.2) * sB)) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := (-B.1, B.2)
  let C' : Point := (-C.1, C.2)
  have hsB'0 : 0 ≤ -sB := by linarith
  have hsC'0 : 0 ≤ -sC := by linarith
  have hcircleB' : cB ^ 2 + (-sB) ^ 2 = 1 := by nlinarith [hcircleB]
  have hcircleC' : cC ^ 2 + (-sC) ^ 2 = 1 := by nlinarith [hcircleC]
  have hB'_right :
      ∀ {z : Point}, z ∈ openUnitSquare B' cB (-sB) → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    have hzB : ((-z.1, z.2) : Point) ∈ openUnitSquare B cB sB := by
      simpa [B'] using reflectFirst_mem_openUnitSquare (p := B) (z := z) hz
    have hleft := hB_left (z := ((-z.1, z.2) : Point)) hzB
    dsimp at hleft
    linarith
  have hC'_above :
      ∀ {z : Point}, z ∈ openUnitSquare C' cC (-sC) → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    have hzC : ((-z.1, z.2) : Point) ∈ openUnitSquare C cC sC := by
      simpa [C'] using reflectFirst_mem_openUnitSquare (p := C) (z := z) hz
    exact hC_above (z := ((-z.1, z.2) : Point)) hzC
  have hdot' : 0 ≤ dotAt ((0, 0) : Point) B' C' := by
    dsimp [B', C', dotAt] at hdot ⊢
    nlinarith
  have hsep' :
      ((1 : ℝ) + |cC * cB + (-sC) * (-sB)|
          + |-(cC * (-sB)) + (-sC) * cB|) / 2 ≤
        (C'.1 - B'.1) * cB + (C'.2 - B'.2) * (-sB) := by
    dsimp [B', C']
    convert hsep using 1 <;> ring_nf
  have harea' :
      (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_relativeFirstSep
      (B := B') (C := C') (cB := cB) (sB := -sB) (cC := cC) (sC := -sC)
      hcB0 hsB'0 hcC0 hsC'0 hcircleB' hcircleC' hB'_right hC'_above
      (by simpa [B', sqDistance_reflectFirst_origin B] using hBsmall)
      (by simpa [C', sqDistance_reflectFirst_origin C] using hCsmall)
      (by simpa [B', C', sqDistance_reflectFirst B C] using hBCsmall)
      hdot' hsep'
  simpa [B', C', triangleArea_reflectFirstCoord_origin B C] using harea'

/--
Left/upper finite-axis branch using the left square's displayed negative first
normal after reflecting to the checked right/upper representative.
-/
lemma adjacentLeftAbove_triangleArea_ge_half_of_rightOrientation_relativeNegFirstSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : sB ≤ 0)
    (hcC0 : 0 ≤ cC) (hsC0 : sC ≤ 0)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_left :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → z.1 ≤ -(1 : ℝ) / 2)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hsep :
      ((1 : ℝ) + |cC * cB + sC * sB| + |cC * sB - sC * cB|) / 2 ≤
        (C.1 - B.1) * cB + (C.2 - B.2) * sB) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := (-B.1, B.2)
  let C' : Point := (-C.1, C.2)
  have hsB'0 : 0 ≤ -sB := by linarith
  have hsC'0 : 0 ≤ -sC := by linarith
  have hcircleB' : cB ^ 2 + (-sB) ^ 2 = 1 := by nlinarith [hcircleB]
  have hcircleC' : cC ^ 2 + (-sC) ^ 2 = 1 := by nlinarith [hcircleC]
  have hB'_right :
      ∀ {z : Point}, z ∈ openUnitSquare B' cB (-sB) → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    have hzB : ((-z.1, z.2) : Point) ∈ openUnitSquare B cB sB := by
      simpa [B'] using reflectFirst_mem_openUnitSquare (p := B) (z := z) hz
    have hleft := hB_left (z := ((-z.1, z.2) : Point)) hzB
    dsimp at hleft
    linarith
  have hC'_above :
      ∀ {z : Point}, z ∈ openUnitSquare C' cC (-sC) → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    have hzC : ((-z.1, z.2) : Point) ∈ openUnitSquare C cC sC := by
      simpa [C'] using reflectFirst_mem_openUnitSquare (p := C) (z := z) hz
    exact hC_above (z := ((-z.1, z.2) : Point)) hzC
  have hdot' : 0 ≤ dotAt ((0, 0) : Point) B' C' := by
    dsimp [B', C', dotAt] at hdot ⊢
    nlinarith
  have hsep' :
      ((1 : ℝ) + |cC * cB + (-sC) * (-sB)|
          + |-(cC * (-sB)) + (-sC) * cB|) / 2 ≤
        -((C'.1 - B'.1) * cB + (C'.2 - B'.2) * (-sB)) := by
    dsimp [B', C']
    convert hsep using 1 <;> ring_nf
  have harea' :
      (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_relativeNegFirstSep
      (B := B') (C := C') (cB := cB) (sB := -sB) (cC := cC) (sC := -sC)
      hcB0 hsB'0 hcC0 hsC'0 hcircleB' hcircleC' hB'_right hC'_above
      (by simpa [B', sqDistance_reflectFirst_origin B] using hBsmall)
      (by simpa [C', sqDistance_reflectFirst_origin C] using hCsmall)
      (by simpa [B', C', sqDistance_reflectFirst B C] using hBCsmall)
      hdot' hsep'
  simpa [B', C', triangleArea_reflectFirstCoord_origin B C] using harea'

/--
Right/lower finite-axis branch using the right square's displayed positive first
normal after reflecting to the checked right/upper representative.
-/
lemma adjacentRightBelow_triangleArea_ge_half_of_rightOrientation_relativeFirstSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : sB ≤ 0)
    (hcC0 : 0 ≤ cC) (hsC0 : sC ≤ 0)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_below :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → z.2 ≤ -(1 : ℝ) / 2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hsep :
      ((1 : ℝ) + |cC * cB + sC * sB| + |cC * sB - sC * cB|) / 2 ≤
        (C.1 - B.1) * cB + (C.2 - B.2) * sB) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := (B.1, -B.2)
  let C' : Point := (C.1, -C.2)
  have hsB'0 : 0 ≤ -sB := by linarith
  have hsC'0 : 0 ≤ -sC := by linarith
  have hcircleB' : cB ^ 2 + (-sB) ^ 2 = 1 := by nlinarith [hcircleB]
  have hcircleC' : cC ^ 2 + (-sC) ^ 2 = 1 := by nlinarith [hcircleC]
  have hB'_right :
      ∀ {z : Point}, z ∈ openUnitSquare B' cB (-sB) → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    have hzB : ((z.1, -z.2) : Point) ∈ openUnitSquare B cB sB := by
      simpa [B'] using reflectSecond_mem_openUnitSquare (p := B) (z := z) hz
    exact hB_right (z := ((z.1, -z.2) : Point)) hzB
  have hC'_above :
      ∀ {z : Point}, z ∈ openUnitSquare C' cC (-sC) → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    have hzC : ((z.1, -z.2) : Point) ∈ openUnitSquare C cC sC := by
      simpa [C'] using reflectSecond_mem_openUnitSquare (p := C) (z := z) hz
    have hbelow := hC_below (z := ((z.1, -z.2) : Point)) hzC
    dsimp at hbelow
    linarith
  have hdot' : 0 ≤ dotAt ((0, 0) : Point) B' C' := by
    dsimp [B', C', dotAt] at hdot ⊢
    nlinarith
  have hsep' :
      ((1 : ℝ) + |cC * cB + (-sC) * (-sB)|
          + |-(cC * (-sB)) + (-sC) * cB|) / 2 ≤
        (C'.1 - B'.1) * cB + (C'.2 - B'.2) * (-sB) := by
    dsimp [B', C']
    convert hsep using 1 <;> ring_nf
  have harea' :
      (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_relativeFirstSep
      (B := B') (C := C') (cB := cB) (sB := -sB) (cC := cC) (sC := -sC)
      hcB0 hsB'0 hcC0 hsC'0 hcircleB' hcircleC' hB'_right hC'_above
      (by simpa [B', sqDistance_reflectSecond_origin B] using hBsmall)
      (by simpa [C', sqDistance_reflectSecond_origin C] using hCsmall)
      (by simpa [B', C', sqDistance_reflectSecond B C] using hBCsmall)
      hdot' hsep'
  simpa [B', C', triangleArea_reflectSecondCoord_origin B C] using harea'

/--
Right/lower finite-axis branch using the right square's displayed negative first
normal after reflecting to the checked right/upper representative.
-/
lemma adjacentRightBelow_triangleArea_ge_half_of_rightOrientation_relativeNegFirstSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : sB ≤ 0)
    (hcC0 : 0 ≤ cC) (hsC0 : sC ≤ 0)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_below :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → z.2 ≤ -(1 : ℝ) / 2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hsep :
      ((1 : ℝ) + |cC * cB + sC * sB| + |cC * sB - sC * cB|) / 2 ≤
        -((C.1 - B.1) * cB + (C.2 - B.2) * sB)) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := (B.1, -B.2)
  let C' : Point := (C.1, -C.2)
  have hsB'0 : 0 ≤ -sB := by linarith
  have hsC'0 : 0 ≤ -sC := by linarith
  have hcircleB' : cB ^ 2 + (-sB) ^ 2 = 1 := by nlinarith [hcircleB]
  have hcircleC' : cC ^ 2 + (-sC) ^ 2 = 1 := by nlinarith [hcircleC]
  have hB'_right :
      ∀ {z : Point}, z ∈ openUnitSquare B' cB (-sB) → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    have hzB : ((z.1, -z.2) : Point) ∈ openUnitSquare B cB sB := by
      simpa [B'] using reflectSecond_mem_openUnitSquare (p := B) (z := z) hz
    exact hB_right (z := ((z.1, -z.2) : Point)) hzB
  have hC'_above :
      ∀ {z : Point}, z ∈ openUnitSquare C' cC (-sC) → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    have hzC : ((z.1, -z.2) : Point) ∈ openUnitSquare C cC sC := by
      simpa [C'] using reflectSecond_mem_openUnitSquare (p := C) (z := z) hz
    have hbelow := hC_below (z := ((z.1, -z.2) : Point)) hzC
    dsimp at hbelow
    linarith
  have hdot' : 0 ≤ dotAt ((0, 0) : Point) B' C' := by
    dsimp [B', C', dotAt] at hdot ⊢
    nlinarith
  have hsep' :
      ((1 : ℝ) + |cC * cB + (-sC) * (-sB)|
          + |-(cC * (-sB)) + (-sC) * cB|) / 2 ≤
        -((C'.1 - B'.1) * cB + (C'.2 - B'.2) * (-sB)) := by
    dsimp [B', C']
    convert hsep using 1 <;> ring_nf
  have harea' :
      (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_relativeNegFirstSep
      (B := B') (C := C') (cB := cB) (sB := -sB) (cC := cC) (sC := -sC)
      hcB0 hsB'0 hcC0 hsC'0 hcircleB' hcircleC' hB'_right hC'_above
      (by simpa [B', sqDistance_reflectSecond_origin B] using hBsmall)
      (by simpa [C', sqDistance_reflectSecond_origin C] using hCsmall)
      (by simpa [B', C', sqDistance_reflectSecond B C] using hBCsmall)
      hdot' hsep'
  simpa [B', C', triangleArea_reflectSecondCoord_origin B C] using harea'

/--
Left/lower finite-axis branch using the left square's displayed positive first
normal after reflecting to the checked right/upper representative.
-/
lemma adjacentLeftBelow_triangleArea_ge_half_of_rightOrientation_relativeFirstSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : 0 ≤ sB)
    (hcC0 : 0 ≤ cC) (hsC0 : 0 ≤ sC)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_left :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → z.1 ≤ -(1 : ℝ) / 2)
    (hC_below :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → z.2 ≤ -(1 : ℝ) / 2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hsep :
      ((1 : ℝ) + |cC * cB + sC * sB| + |-(cC * sB) + sC * cB|) / 2 ≤
        -((C.1 - B.1) * cB + (C.2 - B.2) * sB)) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := (-B.1, -B.2)
  let C' : Point := (-C.1, -C.2)
  have hB'_right :
      ∀ {z : Point}, z ∈ openUnitSquare B' cB sB → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    have hzB : ((-z.1, -z.2) : Point) ∈ openUnitSquare B cB sB := by
      simpa [B'] using reflectBoth_mem_openUnitSquare (p := B) (z := z) hz
    have hleft := hB_left (z := ((-z.1, -z.2) : Point)) hzB
    dsimp at hleft
    linarith
  have hC'_above :
      ∀ {z : Point}, z ∈ openUnitSquare C' cC sC → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    have hzC : ((-z.1, -z.2) : Point) ∈ openUnitSquare C cC sC := by
      simpa [C'] using reflectBoth_mem_openUnitSquare (p := C) (z := z) hz
    have hbelow := hC_below (z := ((-z.1, -z.2) : Point)) hzC
    dsimp at hbelow
    linarith
  have hdot' : 0 ≤ dotAt ((0, 0) : Point) B' C' := by
    dsimp [B', C', dotAt] at hdot ⊢
    nlinarith
  have hsep' :
      ((1 : ℝ) + |cC * cB + sC * sB| + |-(cC * sB) + sC * cB|) / 2 ≤
        (C'.1 - B'.1) * cB + (C'.2 - B'.2) * sB := by
    dsimp [B', C']
    convert hsep using 1; ring_nf
  have harea' :
      (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_relativeFirstSep
      (B := B') (C := C') (cB := cB) (sB := sB) (cC := cC) (sC := sC)
      hcB0 hsB0 hcC0 hsC0 hcircleB hcircleC hB'_right hC'_above
      (by simpa [B', sqDistance_reflectBoth_origin B] using hBsmall)
      (by simpa [C', sqDistance_reflectBoth_origin C] using hCsmall)
      (by simpa [B', C', sqDistance_reflectBoth B C] using hBCsmall)
      hdot' hsep'
  simpa [B', C', triangleArea_reflectBothCoords_origin B C] using harea'

/--
Left/lower finite-axis branch using the left square's displayed negative first
normal after reflecting to the checked right/upper representative.
-/
lemma adjacentLeftBelow_triangleArea_ge_half_of_rightOrientation_relativeNegFirstSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : 0 ≤ sB)
    (hcC0 : 0 ≤ cC) (hsC0 : 0 ≤ sC)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_left :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → z.1 ≤ -(1 : ℝ) / 2)
    (hC_below :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → z.2 ≤ -(1 : ℝ) / 2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hsep :
      ((1 : ℝ) + |cC * cB + sC * sB| + |-(cC * sB) + sC * cB|) / 2 ≤
        (C.1 - B.1) * cB + (C.2 - B.2) * sB) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := (-B.1, -B.2)
  let C' : Point := (-C.1, -C.2)
  have hB'_right :
      ∀ {z : Point}, z ∈ openUnitSquare B' cB sB → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    have hzB : ((-z.1, -z.2) : Point) ∈ openUnitSquare B cB sB := by
      simpa [B'] using reflectBoth_mem_openUnitSquare (p := B) (z := z) hz
    have hleft := hB_left (z := ((-z.1, -z.2) : Point)) hzB
    dsimp at hleft
    linarith
  have hC'_above :
      ∀ {z : Point}, z ∈ openUnitSquare C' cC sC → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    have hzC : ((-z.1, -z.2) : Point) ∈ openUnitSquare C cC sC := by
      simpa [C'] using reflectBoth_mem_openUnitSquare (p := C) (z := z) hz
    have hbelow := hC_below (z := ((-z.1, -z.2) : Point)) hzC
    dsimp at hbelow
    linarith
  have hdot' : 0 ≤ dotAt ((0, 0) : Point) B' C' := by
    dsimp [B', C', dotAt] at hdot ⊢
    nlinarith
  have hsep' :
      ((1 : ℝ) + |cC * cB + sC * sB| + |-(cC * sB) + sC * cB|) / 2 ≤
        -((C'.1 - B'.1) * cB + (C'.2 - B'.2) * sB) := by
    dsimp [B', C']
    convert hsep using 1; ring_nf
  have harea' :
      (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_relativeNegFirstSep
      (B := B') (C := C') (cB := cB) (sB := sB) (cC := cC) (sC := sC)
      hcB0 hsB0 hcC0 hsC0 hcircleB hcircleC hB'_right hC'_above
      (by simpa [B', sqDistance_reflectBoth_origin B] using hBsmall)
      (by simpa [C', sqDistance_reflectBoth_origin C] using hCsmall)
      (by simpa [B', C', sqDistance_reflectBoth B C] using hBCsmall)
      hdot' hsep'
  simpa [B', C', triangleArea_reflectBothCoords_origin B C] using harea'

/--
Left/upper finite-axis branch using the upper square's displayed positive first
normal after reflecting to the checked right/upper representative.
-/
lemma adjacentLeftAbove_triangleArea_ge_half_of_upperOrientation_relativeFirstSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : sB ≤ 0)
    (hcC0 : 0 ≤ cC) (hsC0 : sC ≤ 0)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_left :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → z.1 ≤ -(1 : ℝ) / 2)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hsep :
      ((1 : ℝ) + |cB * cC + sB * sC| + |cB * sC - sB * cC|) / 2 ≤
        (C.1 - B.1) * cC + (C.2 - B.2) * sC) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := (-B.1, B.2)
  let C' : Point := (-C.1, C.2)
  have hsB'0 : 0 ≤ -sB := by linarith
  have hsC'0 : 0 ≤ -sC := by linarith
  have hcircleB' : cB ^ 2 + (-sB) ^ 2 = 1 := by nlinarith [hcircleB]
  have hcircleC' : cC ^ 2 + (-sC) ^ 2 = 1 := by nlinarith [hcircleC]
  have hB'_right :
      ∀ {z : Point}, z ∈ openUnitSquare B' cB (-sB) → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    have hzB : ((-z.1, z.2) : Point) ∈ openUnitSquare B cB sB := by
      simpa [B'] using reflectFirst_mem_openUnitSquare (p := B) (z := z) hz
    have hleft := hB_left (z := ((-z.1, z.2) : Point)) hzB
    dsimp at hleft
    linarith
  have hC'_above :
      ∀ {z : Point}, z ∈ openUnitSquare C' cC (-sC) → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    have hzC : ((-z.1, z.2) : Point) ∈ openUnitSquare C cC sC := by
      simpa [C'] using reflectFirst_mem_openUnitSquare (p := C) (z := z) hz
    exact hC_above (z := ((-z.1, z.2) : Point)) hzC
  have hdot' : 0 ≤ dotAt ((0, 0) : Point) B' C' := by
    dsimp [B', C', dotAt] at hdot ⊢
    nlinarith
  have hsep' :
      ((1 : ℝ) + |cB * cC + (-sB) * (-sC)|
          + |-(cB * (-sC)) + (-sB) * cC|) / 2 ≤
        (B'.1 - C'.1) * cC + (B'.2 - C'.2) * (-sC) := by
    dsimp [B', C']
    convert hsep using 1 <;> ring_nf
  have harea' :
      (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_relativeFirstSep
      (B := B') (C := C') (cB := cB) (sB := -sB) (cC := cC) (sC := -sC)
      hcB0 hsB'0 hcC0 hsC'0 hcircleB' hcircleC' hB'_right hC'_above
      (by simpa [B', sqDistance_reflectFirst_origin B] using hBsmall)
      (by simpa [C', sqDistance_reflectFirst_origin C] using hCsmall)
      (by simpa [B', C', sqDistance_reflectFirst B C] using hBCsmall)
      hdot' hsep'
  simpa [B', C', triangleArea_reflectFirstCoord_origin B C] using harea'

/--
Left/upper finite-axis branch using the upper square's displayed negative first
normal after reflecting to the checked right/upper representative.
-/
lemma adjacentLeftAbove_triangleArea_ge_half_of_upperOrientation_relativeNegFirstSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : sB ≤ 0)
    (hcC0 : 0 ≤ cC) (hsC0 : sC ≤ 0)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_left :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → z.1 ≤ -(1 : ℝ) / 2)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hsep :
      ((1 : ℝ) + |cB * cC + sB * sC| + |cB * sC - sB * cC|) / 2 ≤
        -((C.1 - B.1) * cC + (C.2 - B.2) * sC)) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := (-B.1, B.2)
  let C' : Point := (-C.1, C.2)
  have hsB'0 : 0 ≤ -sB := by linarith
  have hsC'0 : 0 ≤ -sC := by linarith
  have hcircleB' : cB ^ 2 + (-sB) ^ 2 = 1 := by nlinarith [hcircleB]
  have hcircleC' : cC ^ 2 + (-sC) ^ 2 = 1 := by nlinarith [hcircleC]
  have hB'_right :
      ∀ {z : Point}, z ∈ openUnitSquare B' cB (-sB) → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    have hzB : ((-z.1, z.2) : Point) ∈ openUnitSquare B cB sB := by
      simpa [B'] using reflectFirst_mem_openUnitSquare (p := B) (z := z) hz
    have hleft := hB_left (z := ((-z.1, z.2) : Point)) hzB
    dsimp at hleft
    linarith
  have hC'_above :
      ∀ {z : Point}, z ∈ openUnitSquare C' cC (-sC) → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    have hzC : ((-z.1, z.2) : Point) ∈ openUnitSquare C cC sC := by
      simpa [C'] using reflectFirst_mem_openUnitSquare (p := C) (z := z) hz
    exact hC_above (z := ((-z.1, z.2) : Point)) hzC
  have hdot' : 0 ≤ dotAt ((0, 0) : Point) B' C' := by
    dsimp [B', C', dotAt] at hdot ⊢
    nlinarith
  have hsep' :
      ((1 : ℝ) + |cB * cC + (-sB) * (-sC)|
          + |-(cB * (-sC)) + (-sB) * cC|) / 2 ≤
        -((B'.1 - C'.1) * cC + (B'.2 - C'.2) * (-sC)) := by
    dsimp [B', C']
    convert hsep using 1 <;> ring_nf
  have harea' :
      (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_relativeNegFirstSep
      (B := B') (C := C') (cB := cB) (sB := -sB) (cC := cC) (sC := -sC)
      hcB0 hsB'0 hcC0 hsC'0 hcircleB' hcircleC' hB'_right hC'_above
      (by simpa [B', sqDistance_reflectFirst_origin B] using hBsmall)
      (by simpa [C', sqDistance_reflectFirst_origin C] using hCsmall)
      (by simpa [B', C', sqDistance_reflectFirst B C] using hBCsmall)
      hdot' hsep'
  simpa [B', C', triangleArea_reflectFirstCoord_origin B C] using harea'

/--
Right/lower finite-axis branch using the lower square's displayed positive first
normal after reflecting to the checked right/upper representative.
-/
lemma adjacentRightBelow_triangleArea_ge_half_of_lowerOrientation_relativeFirstSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : sB ≤ 0)
    (hcC0 : 0 ≤ cC) (hsC0 : sC ≤ 0)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_below :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → z.2 ≤ -(1 : ℝ) / 2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hsep :
      ((1 : ℝ) + |cB * cC + sB * sC| + |cB * sC - sB * cC|) / 2 ≤
        (B.1 - C.1) * cC + (B.2 - C.2) * sC) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := (B.1, -B.2)
  let C' : Point := (C.1, -C.2)
  have hsB'0 : 0 ≤ -sB := by linarith
  have hsC'0 : 0 ≤ -sC := by linarith
  have hcircleB' : cB ^ 2 + (-sB) ^ 2 = 1 := by nlinarith [hcircleB]
  have hcircleC' : cC ^ 2 + (-sC) ^ 2 = 1 := by nlinarith [hcircleC]
  have hB'_right :
      ∀ {z : Point}, z ∈ openUnitSquare B' cB (-sB) → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    have hzB : ((z.1, -z.2) : Point) ∈ openUnitSquare B cB sB := by
      simpa [B'] using reflectSecond_mem_openUnitSquare (p := B) (z := z) hz
    exact hB_right (z := ((z.1, -z.2) : Point)) hzB
  have hC'_above :
      ∀ {z : Point}, z ∈ openUnitSquare C' cC (-sC) → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    have hzC : ((z.1, -z.2) : Point) ∈ openUnitSquare C cC sC := by
      simpa [C'] using reflectSecond_mem_openUnitSquare (p := C) (z := z) hz
    have hbelow := hC_below (z := ((z.1, -z.2) : Point)) hzC
    dsimp at hbelow
    linarith
  have hdot' : 0 ≤ dotAt ((0, 0) : Point) B' C' := by
    dsimp [B', C', dotAt] at hdot ⊢
    nlinarith
  have hsep' :
      ((1 : ℝ) + |cB * cC + (-sB) * (-sC)|
          + |-(cB * (-sC)) + (-sB) * cC|) / 2 ≤
        (B'.1 - C'.1) * cC + (B'.2 - C'.2) * (-sC) := by
    dsimp [B', C']
    convert hsep using 1 <;> ring_nf
  have harea' :
      (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_relativeFirstSep
      (B := B') (C := C') (cB := cB) (sB := -sB) (cC := cC) (sC := -sC)
      hcB0 hsB'0 hcC0 hsC'0 hcircleB' hcircleC' hB'_right hC'_above
      (by simpa [B', sqDistance_reflectSecond_origin B] using hBsmall)
      (by simpa [C', sqDistance_reflectSecond_origin C] using hCsmall)
      (by simpa [B', C', sqDistance_reflectSecond B C] using hBCsmall)
      hdot' hsep'
  simpa [B', C', triangleArea_reflectSecondCoord_origin B C] using harea'

/--
Right/lower finite-axis branch using the lower square's displayed negative first
normal after reflecting to the checked right/upper representative.
-/
lemma adjacentRightBelow_triangleArea_ge_half_of_lowerOrientation_relativeNegFirstSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : sB ≤ 0)
    (hcC0 : 0 ≤ cC) (hsC0 : sC ≤ 0)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_below :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → z.2 ≤ -(1 : ℝ) / 2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hsep :
      ((1 : ℝ) + |cB * cC + sB * sC| + |cB * sC - sB * cC|) / 2 ≤
        -((B.1 - C.1) * cC + (B.2 - C.2) * sC)) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := (B.1, -B.2)
  let C' : Point := (C.1, -C.2)
  have hsB'0 : 0 ≤ -sB := by linarith
  have hsC'0 : 0 ≤ -sC := by linarith
  have hcircleB' : cB ^ 2 + (-sB) ^ 2 = 1 := by nlinarith [hcircleB]
  have hcircleC' : cC ^ 2 + (-sC) ^ 2 = 1 := by nlinarith [hcircleC]
  have hB'_right :
      ∀ {z : Point}, z ∈ openUnitSquare B' cB (-sB) → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    have hzB : ((z.1, -z.2) : Point) ∈ openUnitSquare B cB sB := by
      simpa [B'] using reflectSecond_mem_openUnitSquare (p := B) (z := z) hz
    exact hB_right (z := ((z.1, -z.2) : Point)) hzB
  have hC'_above :
      ∀ {z : Point}, z ∈ openUnitSquare C' cC (-sC) → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    have hzC : ((z.1, -z.2) : Point) ∈ openUnitSquare C cC sC := by
      simpa [C'] using reflectSecond_mem_openUnitSquare (p := C) (z := z) hz
    have hbelow := hC_below (z := ((z.1, -z.2) : Point)) hzC
    dsimp at hbelow
    linarith
  have hdot' : 0 ≤ dotAt ((0, 0) : Point) B' C' := by
    dsimp [B', C', dotAt] at hdot ⊢
    nlinarith
  have hsep' :
      ((1 : ℝ) + |cB * cC + (-sB) * (-sC)|
          + |-(cB * (-sC)) + (-sB) * cC|) / 2 ≤
        -((B'.1 - C'.1) * cC + (B'.2 - C'.2) * (-sC)) := by
    dsimp [B', C']
    convert hsep using 1 <;> ring_nf
  have harea' :
      (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_relativeNegFirstSep
      (B := B') (C := C') (cB := cB) (sB := -sB) (cC := cC) (sC := -sC)
      hcB0 hsB'0 hcC0 hsC'0 hcircleB' hcircleC' hB'_right hC'_above
      (by simpa [B', sqDistance_reflectSecond_origin B] using hBsmall)
      (by simpa [C', sqDistance_reflectSecond_origin C] using hCsmall)
      (by simpa [B', C', sqDistance_reflectSecond B C] using hBCsmall)
      hdot' hsep'
  simpa [B', C', triangleArea_reflectSecondCoord_origin B C] using harea'

/--
Left/lower finite-axis branch using the lower square's displayed positive first
normal after reflecting to the checked right/upper representative.
-/
lemma adjacentLeftBelow_triangleArea_ge_half_of_lowerOrientation_relativeFirstSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : 0 ≤ sB)
    (hcC0 : 0 ≤ cC) (hsC0 : 0 ≤ sC)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_left :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → z.1 ≤ -(1 : ℝ) / 2)
    (hC_below :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → z.2 ≤ -(1 : ℝ) / 2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hsep :
      ((1 : ℝ) + |cB * cC + sB * sC| + |-(cB * sC) + sB * cC|) / 2 ≤
        -((B.1 - C.1) * cC + (B.2 - C.2) * sC)) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := (-B.1, -B.2)
  let C' : Point := (-C.1, -C.2)
  have hB'_right :
      ∀ {z : Point}, z ∈ openUnitSquare B' cB sB → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    have hzB : ((-z.1, -z.2) : Point) ∈ openUnitSquare B cB sB := by
      simpa [B'] using reflectBoth_mem_openUnitSquare (p := B) (z := z) hz
    have hleft := hB_left (z := ((-z.1, -z.2) : Point)) hzB
    dsimp at hleft
    linarith
  have hC'_above :
      ∀ {z : Point}, z ∈ openUnitSquare C' cC sC → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    have hzC : ((-z.1, -z.2) : Point) ∈ openUnitSquare C cC sC := by
      simpa [C'] using reflectBoth_mem_openUnitSquare (p := C) (z := z) hz
    have hbelow := hC_below (z := ((-z.1, -z.2) : Point)) hzC
    dsimp at hbelow
    linarith
  have hdot' : 0 ≤ dotAt ((0, 0) : Point) B' C' := by
    dsimp [B', C', dotAt] at hdot ⊢
    nlinarith
  have hsep' :
      ((1 : ℝ) + |cB * cC + sB * sC| + |-(cB * sC) + sB * cC|) / 2 ≤
        (B'.1 - C'.1) * cC + (B'.2 - C'.2) * sC := by
    dsimp [B', C']
    convert hsep using 1; ring_nf
  have harea' :
      (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_relativeFirstSep
      (B := B') (C := C') (cB := cB) (sB := sB) (cC := cC) (sC := sC)
      hcB0 hsB0 hcC0 hsC0 hcircleB hcircleC hB'_right hC'_above
      (by simpa [B', sqDistance_reflectBoth_origin B] using hBsmall)
      (by simpa [C', sqDistance_reflectBoth_origin C] using hCsmall)
      (by simpa [B', C', sqDistance_reflectBoth B C] using hBCsmall)
      hdot' hsep'
  simpa [B', C', triangleArea_reflectBothCoords_origin B C] using harea'

/--
Left/lower finite-axis branch using the lower square's displayed negative first
normal after reflecting to the checked right/upper representative.
-/
lemma adjacentLeftBelow_triangleArea_ge_half_of_lowerOrientation_relativeNegFirstSep
    {B C : Point} {cB sB cC sC : ℝ}
    (hcB0 : 0 ≤ cB) (hsB0 : 0 ≤ sB)
    (hcC0 : 0 ≤ cC) (hsC0 : 0 ≤ sC)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_left :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → z.1 ≤ -(1 : ℝ) / 2)
    (hC_below :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → z.2 ≤ -(1 : ℝ) / 2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C)
    (hsep :
      ((1 : ℝ) + |cB * cC + sB * sC| + |-(cB * sC) + sB * cC|) / 2 ≤
        (B.1 - C.1) * cC + (B.2 - C.2) * sC) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := (-B.1, -B.2)
  let C' : Point := (-C.1, -C.2)
  have hB'_right :
      ∀ {z : Point}, z ∈ openUnitSquare B' cB sB → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    have hzB : ((-z.1, -z.2) : Point) ∈ openUnitSquare B cB sB := by
      simpa [B'] using reflectBoth_mem_openUnitSquare (p := B) (z := z) hz
    have hleft := hB_left (z := ((-z.1, -z.2) : Point)) hzB
    dsimp at hleft
    linarith
  have hC'_above :
      ∀ {z : Point}, z ∈ openUnitSquare C' cC sC → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    have hzC : ((-z.1, -z.2) : Point) ∈ openUnitSquare C cC sC := by
      simpa [C'] using reflectBoth_mem_openUnitSquare (p := C) (z := z) hz
    have hbelow := hC_below (z := ((-z.1, -z.2) : Point)) hzC
    dsimp at hbelow
    linarith
  have hdot' : 0 ≤ dotAt ((0, 0) : Point) B' C' := by
    dsimp [B', C', dotAt] at hdot ⊢
    nlinarith
  have hsep' :
      ((1 : ℝ) + |cB * cC + sB * sC| + |-(cB * sC) + sB * cC|) / 2 ≤
        -((B'.1 - C'.1) * cC + (B'.2 - C'.2) * sC) := by
    dsimp [B', C']
    convert hsep using 1; ring_nf
  have harea' :
      (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_relativeNegFirstSep
      (B := B') (C := C') (cB := cB) (sB := sB) (cC := cC) (sC := sC)
      hcB0 hsB0 hcC0 hsC0 hcircleB hcircleC hB'_right hC'_above
      (by simpa [B', sqDistance_reflectBoth_origin B] using hBsmall)
      (by simpa [C', sqDistance_reflectBoth_origin C] using hCsmall)
      (by simpa [B', C', sqDistance_reflectBoth B C] using hBCsmall)
      hdot' hsep'
  simpa [B', C', triangleArea_reflectBothCoords_origin B C] using harea'

/--
Left/upper adjacent branch for arbitrary orientations.

Reflecting the first coordinate reduces this to the checked right/upper
arbitrary-orientation branch.
-/
lemma adjacentLeftAbove_triangleArea_ge_half_of_arbitrary_disjoint
    {B C : Point} {cB sB cC sC : ℝ}
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_left :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → z.1 ≤ -(1 : ℝ) / 2)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hBC : Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC)) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := (-B.1, B.2)
  let C' : Point := (-C.1, C.2)
  have hcircleB' : cB ^ 2 + (-sB) ^ 2 = 1 := by nlinarith [hcircleB]
  have hcircleC' : cC ^ 2 + (-sC) ^ 2 = 1 := by nlinarith [hcircleC]
  have hB'_right :
      ∀ {z : Point}, z ∈ openUnitSquare B' cB (-sB) → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    have hzB : ((-z.1, z.2) : Point) ∈ openUnitSquare B cB sB := by
      simpa [B'] using reflectFirst_mem_openUnitSquare (p := B) (z := z) hz
    have hleft := hB_left (z := ((-z.1, z.2) : Point)) hzB
    dsimp at hleft
    linarith
  have hC'_above :
      ∀ {z : Point}, z ∈ openUnitSquare C' cC (-sC) → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    have hzC : ((-z.1, z.2) : Point) ∈ openUnitSquare C cC sC := by
      simpa [C'] using reflectFirst_mem_openUnitSquare (p := C) (z := z) hz
    exact hC_above (z := ((-z.1, z.2) : Point)) hzC
  have hBC' :
      Disjoint (openUnitSquare B' cB (-sB)) (openUnitSquare C' cC (-sC)) := by
    rw [Set.disjoint_left]
    intro z hzB hzC
    have hzB' : ((-z.1, z.2) : Point) ∈ openUnitSquare B cB sB := by
      simpa [B'] using reflectFirst_mem_openUnitSquare (p := B) (z := z) hzB
    have hzC' : ((-z.1, z.2) : Point) ∈ openUnitSquare C cC sC := by
      simpa [C'] using reflectFirst_mem_openUnitSquare (p := C) (z := z) hzC
    exact Set.disjoint_left.mp hBC hzB' hzC'
  have harea' :
      (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    adjacentRightAbove_triangleArea_ge_half_of_arbitrary_disjoint
      hcircleB' hcircleC' hB'_right hC'_above
      (by simpa [B', sqDistance_reflectFirst_origin B] using hBsmall)
      (by simpa [C', sqDistance_reflectFirst_origin C] using hCsmall)
      (by simpa [B', C', sqDistance_reflectFirst B C] using hBCsmall)
      (by simpa [B', C'] using NonobtuseTriangle_reflectFirstCoord_origin hnonobtuse)
      hBC'
  simpa [B', C', triangleArea_reflectFirstCoord_origin B C] using harea'

/--
Right/lower adjacent branch for arbitrary orientations.

Reflecting the second coordinate reduces this to the checked right/upper
arbitrary-orientation branch.
-/
lemma adjacentRightBelow_triangleArea_ge_half_of_arbitrary_disjoint
    {B C : Point} {cB sB cC sC : ℝ}
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_below :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → z.2 ≤ -(1 : ℝ) / 2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hBC : Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC)) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := (B.1, -B.2)
  let C' : Point := (C.1, -C.2)
  have hcircleB' : cB ^ 2 + (-sB) ^ 2 = 1 := by nlinarith [hcircleB]
  have hcircleC' : cC ^ 2 + (-sC) ^ 2 = 1 := by nlinarith [hcircleC]
  have hB'_right :
      ∀ {z : Point}, z ∈ openUnitSquare B' cB (-sB) → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    have hzB : ((z.1, -z.2) : Point) ∈ openUnitSquare B cB sB := by
      simpa [B'] using reflectSecond_mem_openUnitSquare (p := B) (z := z) hz
    exact hB_right (z := ((z.1, -z.2) : Point)) hzB
  have hC'_above :
      ∀ {z : Point}, z ∈ openUnitSquare C' cC (-sC) → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    have hzC : ((z.1, -z.2) : Point) ∈ openUnitSquare C cC sC := by
      simpa [C'] using reflectSecond_mem_openUnitSquare (p := C) (z := z) hz
    have hbelow := hC_below (z := ((z.1, -z.2) : Point)) hzC
    dsimp at hbelow
    linarith
  have hBC' :
      Disjoint (openUnitSquare B' cB (-sB)) (openUnitSquare C' cC (-sC)) := by
    rw [Set.disjoint_left]
    intro z hzB hzC
    have hzB' : ((z.1, -z.2) : Point) ∈ openUnitSquare B cB sB := by
      simpa [B'] using reflectSecond_mem_openUnitSquare (p := B) (z := z) hzB
    have hzC' : ((z.1, -z.2) : Point) ∈ openUnitSquare C cC sC := by
      simpa [C'] using reflectSecond_mem_openUnitSquare (p := C) (z := z) hzC
    exact Set.disjoint_left.mp hBC hzB' hzC'
  have harea' :
      (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    adjacentRightAbove_triangleArea_ge_half_of_arbitrary_disjoint
      hcircleB' hcircleC' hB'_right hC'_above
      (by simpa [B', sqDistance_reflectSecond_origin B] using hBsmall)
      (by simpa [C', sqDistance_reflectSecond_origin C] using hCsmall)
      (by simpa [B', C', sqDistance_reflectSecond B C] using hBCsmall)
      (by simpa [B', C'] using NonobtuseTriangle_reflectSecondCoord_origin hnonobtuse)
      hBC'
  simpa [B', C', triangleArea_reflectSecondCoord_origin B C] using harea'

/--
Left/lower adjacent branch for arbitrary orientations.

Reflecting both coordinates reduces this to the checked right/upper
arbitrary-orientation branch.
-/
lemma adjacentLeftBelow_triangleArea_ge_half_of_arbitrary_disjoint
    {B C : Point} {cB sB cC sC : ℝ}
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_left :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → z.1 ≤ -(1 : ℝ) / 2)
    (hC_below :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → z.2 ≤ -(1 : ℝ) / 2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hBC : Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC)) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := (-B.1, -B.2)
  let C' : Point := (-C.1, -C.2)
  have hB'_right :
      ∀ {z : Point}, z ∈ openUnitSquare B' cB sB → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    have hzB : ((-z.1, -z.2) : Point) ∈ openUnitSquare B cB sB := by
      simpa [B'] using reflectBoth_mem_openUnitSquare (p := B) (z := z) hz
    have hleft := hB_left (z := ((-z.1, -z.2) : Point)) hzB
    dsimp at hleft
    linarith
  have hC'_above :
      ∀ {z : Point}, z ∈ openUnitSquare C' cC sC → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    have hzC : ((-z.1, -z.2) : Point) ∈ openUnitSquare C cC sC := by
      simpa [C'] using reflectBoth_mem_openUnitSquare (p := C) (z := z) hz
    have hbelow := hC_below (z := ((-z.1, -z.2) : Point)) hzC
    dsimp at hbelow
    linarith
  have hBC' :
      Disjoint (openUnitSquare B' cB sB) (openUnitSquare C' cC sC) := by
    rw [Set.disjoint_left]
    intro z hzB hzC
    have hzB' : ((-z.1, -z.2) : Point) ∈ openUnitSquare B cB sB := by
      simpa [B'] using reflectBoth_mem_openUnitSquare (p := B) (z := z) hzB
    have hzC' : ((-z.1, -z.2) : Point) ∈ openUnitSquare C cC sC := by
      simpa [C'] using reflectBoth_mem_openUnitSquare (p := C) (z := z) hzC
    exact Set.disjoint_left.mp hBC hzB' hzC'
  have harea' :
      (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    adjacentRightAbove_triangleArea_ge_half_of_arbitrary_disjoint
      hcircleB hcircleC hB'_right hC'_above
      (by simpa [B', sqDistance_reflectBoth_origin B] using hBsmall)
      (by simpa [C', sqDistance_reflectBoth_origin C] using hCsmall)
      (by simpa [B', C', sqDistance_reflectBoth B C] using hBCsmall)
      (by simpa [B', C'] using NonobtuseTriangle_reflectBothCoords_origin hnonobtuse)
      hBC'
  simpa [B', C', triangleArea_reflectBothCoords_origin B C] using harea'

/--
Left/upper adjacent branch with an axis-aligned left square.

Reflecting the first coordinate reduces this to the checked right/upper branch
where the right square is axis-aligned.
-/
lemma adjacentLeftAbove_triangleArea_ge_half_of_axisLeft_disjoint
    {B C : Point} {cC sC : ℝ}
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_left :
      ∀ {z : Point}, z ∈ openUnitSquare B 1 0 → z.1 ≤ -(1 : ℝ) / 2)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hBC : Disjoint (openUnitSquare B 1 0) (openUnitSquare C cC sC)) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := (-B.1, B.2)
  let C' : Point := (-C.1, C.2)
  have hcircleC' : cC ^ 2 + (-sC) ^ 2 = 1 := by nlinarith [hcircleC]
  have hB'_right :
      ∀ {z : Point}, z ∈ openUnitSquare B' 1 0 → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    have hzB : ((-z.1, z.2) : Point) ∈ openUnitSquare B 1 0 := by
      have hz0 : z ∈ openUnitSquare B' 1 (-0) := by simpa [B'] using hz
      simpa [B'] using reflectFirst_mem_openUnitSquare (p := B) (z := z) hz0
    have hleft := hB_left (z := ((-z.1, z.2) : Point)) hzB
    dsimp at hleft
    linarith
  have hC'_above :
      ∀ {z : Point}, z ∈ openUnitSquare C' cC (-sC) → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    have hzC : ((-z.1, z.2) : Point) ∈ openUnitSquare C cC sC := by
      simpa [C'] using reflectFirst_mem_openUnitSquare (p := C) (z := z) hz
    exact hC_above (z := ((-z.1, z.2) : Point)) hzC
  have hBC' :
      Disjoint (openUnitSquare B' 1 0) (openUnitSquare C' cC (-sC)) := by
    rw [Set.disjoint_left]
    intro z hzB hzC
    have hzB' : ((-z.1, z.2) : Point) ∈ openUnitSquare B 1 0 := by
      have hzB0 : z ∈ openUnitSquare B' 1 (-0) := by simpa [B'] using hzB
      simpa [B'] using reflectFirst_mem_openUnitSquare (p := B) (z := z) hzB0
    have hzC' : ((-z.1, z.2) : Point) ∈ openUnitSquare C cC sC := by
      simpa [C'] using reflectFirst_mem_openUnitSquare (p := C) (z := z) hzC
    exact Set.disjoint_left.mp hBC hzB' hzC'
  have harea' :
      (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    adjacentRightAbove_triangleArea_ge_half_of_axisRight_disjoint
      hcircleC' hB'_right hC'_above
      (by simpa [B', sqDistance_reflectFirst_origin B] using hBsmall)
      (by simpa [C', sqDistance_reflectFirst_origin C] using hCsmall)
      (by simpa [B', C', sqDistance_reflectFirst B C] using hBCsmall)
      (by simpa [B', C'] using NonobtuseTriangle_reflectFirstCoord_origin hnonobtuse)
      hBC'
  simpa [B', C', triangleArea_reflectFirstCoord_origin B C] using harea'

/--
Left/upper adjacent branch with an axis-aligned upper square.
-/
lemma adjacentLeftAbove_triangleArea_ge_half_of_axisUpper_disjoint
    {B C : Point} {cB sB : ℝ}
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hB_left :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → z.1 ≤ -(1 : ℝ) / 2)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C 1 0 → (1 : ℝ) / 2 ≤ z.2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hBC : Disjoint (openUnitSquare B cB sB) (openUnitSquare C 1 0)) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := (-B.1, B.2)
  let C' : Point := (-C.1, C.2)
  have hcircleB' : cB ^ 2 + (-sB) ^ 2 = 1 := by nlinarith [hcircleB]
  have hB'_right :
      ∀ {z : Point}, z ∈ openUnitSquare B' cB (-sB) → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    have hzB : ((-z.1, z.2) : Point) ∈ openUnitSquare B cB sB := by
      simpa [B'] using reflectFirst_mem_openUnitSquare (p := B) (z := z) hz
    have hleft := hB_left (z := ((-z.1, z.2) : Point)) hzB
    dsimp at hleft
    linarith
  have hC'_above :
      ∀ {z : Point}, z ∈ openUnitSquare C' 1 0 → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    have hzC : ((-z.1, z.2) : Point) ∈ openUnitSquare C 1 0 := by
      have hz0 : z ∈ openUnitSquare C' 1 (-0) := by simpa [C'] using hz
      simpa [C'] using reflectFirst_mem_openUnitSquare (p := C) (z := z) hz0
    exact hC_above (z := ((-z.1, z.2) : Point)) hzC
  have hBC' :
      Disjoint (openUnitSquare B' cB (-sB)) (openUnitSquare C' 1 0) := by
    rw [Set.disjoint_left]
    intro z hzB hzC
    have hzB' : ((-z.1, z.2) : Point) ∈ openUnitSquare B cB sB := by
      simpa [B'] using reflectFirst_mem_openUnitSquare (p := B) (z := z) hzB
    have hzC' : ((-z.1, z.2) : Point) ∈ openUnitSquare C 1 0 := by
      have hzC0 : z ∈ openUnitSquare C' 1 (-0) := by simpa [C'] using hzC
      simpa [C'] using reflectFirst_mem_openUnitSquare (p := C) (z := z) hzC0
    exact Set.disjoint_left.mp hBC hzB' hzC'
  have harea' :
      (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    adjacentRightAbove_triangleArea_ge_half_of_axisUpper_disjoint
      hcircleB' hB'_right hC'_above
      (by simpa [B', sqDistance_reflectFirst_origin B] using hBsmall)
      (by simpa [C', sqDistance_reflectFirst_origin C] using hCsmall)
      (by simpa [B', C', sqDistance_reflectFirst B C] using hBCsmall)
      (by simpa [B', C'] using NonobtuseTriangle_reflectFirstCoord_origin hnonobtuse)
      hBC'
  simpa [B', C', triangleArea_reflectFirstCoord_origin B C] using harea'

/--
Right/lower adjacent branch with an axis-aligned right square.
-/
lemma adjacentRightBelow_triangleArea_ge_half_of_axisRight_disjoint
    {B C : Point} {cC sC : ℝ}
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B 1 0 → (1 : ℝ) / 2 ≤ z.1)
    (hC_below :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → z.2 ≤ -(1 : ℝ) / 2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hBC : Disjoint (openUnitSquare B 1 0) (openUnitSquare C cC sC)) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := (B.1, -B.2)
  let C' : Point := (C.1, -C.2)
  have hcircleC' : cC ^ 2 + (-sC) ^ 2 = 1 := by nlinarith [hcircleC]
  have hB'_right :
      ∀ {z : Point}, z ∈ openUnitSquare B' 1 0 → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    have hzB : ((z.1, -z.2) : Point) ∈ openUnitSquare B 1 0 := by
      have hz0 : z ∈ openUnitSquare B' 1 (-0) := by simpa [B'] using hz
      simpa [B'] using reflectSecond_mem_openUnitSquare (p := B) (z := z) hz0
    exact hB_right (z := ((z.1, -z.2) : Point)) hzB
  have hC'_above :
      ∀ {z : Point}, z ∈ openUnitSquare C' cC (-sC) → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    have hzC : ((z.1, -z.2) : Point) ∈ openUnitSquare C cC sC := by
      simpa [C'] using reflectSecond_mem_openUnitSquare (p := C) (z := z) hz
    have hbelow := hC_below (z := ((z.1, -z.2) : Point)) hzC
    dsimp at hbelow
    linarith
  have hBC' :
      Disjoint (openUnitSquare B' 1 0) (openUnitSquare C' cC (-sC)) := by
    rw [Set.disjoint_left]
    intro z hzB hzC
    have hzB' : ((z.1, -z.2) : Point) ∈ openUnitSquare B 1 0 := by
      have hzB0 : z ∈ openUnitSquare B' 1 (-0) := by simpa [B'] using hzB
      simpa [B'] using reflectSecond_mem_openUnitSquare (p := B) (z := z) hzB0
    have hzC' : ((z.1, -z.2) : Point) ∈ openUnitSquare C cC sC := by
      simpa [C'] using reflectSecond_mem_openUnitSquare (p := C) (z := z) hzC
    exact Set.disjoint_left.mp hBC hzB' hzC'
  have harea' :
      (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    adjacentRightAbove_triangleArea_ge_half_of_axisRight_disjoint
      hcircleC' hB'_right hC'_above
      (by simpa [B', sqDistance_reflectSecond_origin B] using hBsmall)
      (by simpa [C', sqDistance_reflectSecond_origin C] using hCsmall)
      (by simpa [B', C', sqDistance_reflectSecond B C] using hBCsmall)
      (by simpa [B', C'] using NonobtuseTriangle_reflectSecondCoord_origin hnonobtuse)
      hBC'
  simpa [B', C', triangleArea_reflectSecondCoord_origin B C] using harea'

/--
Right/lower adjacent branch with an axis-aligned lower square.
-/
lemma adjacentRightBelow_triangleArea_ge_half_of_axisLower_disjoint
    {B C : Point} {cB sB : ℝ}
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1)
    (hC_below :
      ∀ {z : Point}, z ∈ openUnitSquare C 1 0 → z.2 ≤ -(1 : ℝ) / 2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hBC : Disjoint (openUnitSquare B cB sB) (openUnitSquare C 1 0)) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := (B.1, -B.2)
  let C' : Point := (C.1, -C.2)
  have hcircleB' : cB ^ 2 + (-sB) ^ 2 = 1 := by nlinarith [hcircleB]
  have hB'_right :
      ∀ {z : Point}, z ∈ openUnitSquare B' cB (-sB) → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    have hzB : ((z.1, -z.2) : Point) ∈ openUnitSquare B cB sB := by
      simpa [B'] using reflectSecond_mem_openUnitSquare (p := B) (z := z) hz
    exact hB_right (z := ((z.1, -z.2) : Point)) hzB
  have hC'_above :
      ∀ {z : Point}, z ∈ openUnitSquare C' 1 0 → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    have hzC : ((z.1, -z.2) : Point) ∈ openUnitSquare C 1 0 := by
      have hz0 : z ∈ openUnitSquare C' 1 (-0) := by simpa [C'] using hz
      simpa [C'] using reflectSecond_mem_openUnitSquare (p := C) (z := z) hz0
    have hbelow := hC_below (z := ((z.1, -z.2) : Point)) hzC
    dsimp at hbelow
    linarith
  have hBC' :
      Disjoint (openUnitSquare B' cB (-sB)) (openUnitSquare C' 1 0) := by
    rw [Set.disjoint_left]
    intro z hzB hzC
    have hzB' : ((z.1, -z.2) : Point) ∈ openUnitSquare B cB sB := by
      simpa [B'] using reflectSecond_mem_openUnitSquare (p := B) (z := z) hzB
    have hzC' : ((z.1, -z.2) : Point) ∈ openUnitSquare C 1 0 := by
      have hzC0 : z ∈ openUnitSquare C' 1 (-0) := by simpa [C'] using hzC
      simpa [C'] using reflectSecond_mem_openUnitSquare (p := C) (z := z) hzC0
    exact Set.disjoint_left.mp hBC hzB' hzC'
  have harea' :
      (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    adjacentRightAbove_triangleArea_ge_half_of_axisUpper_disjoint
      hcircleB' hB'_right hC'_above
      (by simpa [B', sqDistance_reflectSecond_origin B] using hBsmall)
      (by simpa [C', sqDistance_reflectSecond_origin C] using hCsmall)
      (by simpa [B', C', sqDistance_reflectSecond B C] using hBCsmall)
      (by simpa [B', C'] using NonobtuseTriangle_reflectSecondCoord_origin hnonobtuse)
      hBC'
  simpa [B', C', triangleArea_reflectSecondCoord_origin B C] using harea'

/--
Left/lower adjacent branch with an axis-aligned left square.
-/
lemma adjacentLeftBelow_triangleArea_ge_half_of_axisLeft_disjoint
    {B C : Point} {cC sC : ℝ}
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hB_left :
      ∀ {z : Point}, z ∈ openUnitSquare B 1 0 → z.1 ≤ -(1 : ℝ) / 2)
    (hC_below :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → z.2 ≤ -(1 : ℝ) / 2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hBC : Disjoint (openUnitSquare B 1 0) (openUnitSquare C cC sC)) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := (-B.1, -B.2)
  let C' : Point := (-C.1, -C.2)
  have hB'_right :
      ∀ {z : Point}, z ∈ openUnitSquare B' 1 0 → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    have hzB : ((-z.1, -z.2) : Point) ∈ openUnitSquare B 1 0 := by
      simpa [B'] using reflectBoth_mem_openUnitSquare (p := B) (z := z) hz
    have hleft := hB_left (z := ((-z.1, -z.2) : Point)) hzB
    dsimp at hleft
    linarith
  have hC'_above :
      ∀ {z : Point}, z ∈ openUnitSquare C' cC sC → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    have hzC : ((-z.1, -z.2) : Point) ∈ openUnitSquare C cC sC := by
      simpa [C'] using reflectBoth_mem_openUnitSquare (p := C) (z := z) hz
    have hbelow := hC_below (z := ((-z.1, -z.2) : Point)) hzC
    dsimp at hbelow
    linarith
  have hBC' :
      Disjoint (openUnitSquare B' 1 0) (openUnitSquare C' cC sC) := by
    rw [Set.disjoint_left]
    intro z hzB hzC
    have hzB' : ((-z.1, -z.2) : Point) ∈ openUnitSquare B 1 0 := by
      simpa [B'] using reflectBoth_mem_openUnitSquare (p := B) (z := z) hzB
    have hzC' : ((-z.1, -z.2) : Point) ∈ openUnitSquare C cC sC := by
      simpa [C'] using reflectBoth_mem_openUnitSquare (p := C) (z := z) hzC
    exact Set.disjoint_left.mp hBC hzB' hzC'
  have harea' :
      (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    adjacentRightAbove_triangleArea_ge_half_of_axisRight_disjoint
      hcircleC hB'_right hC'_above
      (by simpa [B', sqDistance_reflectBoth_origin B] using hBsmall)
      (by simpa [C', sqDistance_reflectBoth_origin C] using hCsmall)
      (by simpa [B', C', sqDistance_reflectBoth B C] using hBCsmall)
      (by simpa [B', C'] using NonobtuseTriangle_reflectBothCoords_origin hnonobtuse)
      hBC'
  simpa [B', C', triangleArea_reflectBothCoords_origin B C] using harea'

/--
Left/lower adjacent branch with an axis-aligned lower square.
-/
lemma adjacentLeftBelow_triangleArea_ge_half_of_axisLower_disjoint
    {B C : Point} {cB sB : ℝ}
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hB_left :
      ∀ {z : Point}, z ∈ openUnitSquare B cB sB → z.1 ≤ -(1 : ℝ) / 2)
    (hC_below :
      ∀ {z : Point}, z ∈ openUnitSquare C 1 0 → z.2 ≤ -(1 : ℝ) / 2)
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hBC : Disjoint (openUnitSquare B cB sB) (openUnitSquare C 1 0)) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := (-B.1, -B.2)
  let C' : Point := (-C.1, -C.2)
  have hB'_right :
      ∀ {z : Point}, z ∈ openUnitSquare B' cB sB → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    have hzB : ((-z.1, -z.2) : Point) ∈ openUnitSquare B cB sB := by
      simpa [B'] using reflectBoth_mem_openUnitSquare (p := B) (z := z) hz
    have hleft := hB_left (z := ((-z.1, -z.2) : Point)) hzB
    dsimp at hleft
    linarith
  have hC'_above :
      ∀ {z : Point}, z ∈ openUnitSquare C' 1 0 → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    have hzC : ((-z.1, -z.2) : Point) ∈ openUnitSquare C 1 0 := by
      simpa [C'] using reflectBoth_mem_openUnitSquare (p := C) (z := z) hz
    have hbelow := hC_below (z := ((-z.1, -z.2) : Point)) hzC
    dsimp at hbelow
    linarith
  have hBC' :
      Disjoint (openUnitSquare B' cB sB) (openUnitSquare C' 1 0) := by
    rw [Set.disjoint_left]
    intro z hzB hzC
    have hzB' : ((-z.1, -z.2) : Point) ∈ openUnitSquare B cB sB := by
      simpa [B'] using reflectBoth_mem_openUnitSquare (p := B) (z := z) hzB
    have hzC' : ((-z.1, -z.2) : Point) ∈ openUnitSquare C 1 0 := by
      simpa [C'] using reflectBoth_mem_openUnitSquare (p := C) (z := z) hzC
    exact Set.disjoint_left.mp hBC hzB' hzC'
  have harea' :
      (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    adjacentRightAbove_triangleArea_ge_half_of_axisUpper_disjoint
      hcircleB hB'_right hC'_above
      (by simpa [B', sqDistance_reflectBoth_origin B] using hBsmall)
      (by simpa [C', sqDistance_reflectBoth_origin C] using hCsmall)
      (by simpa [B', C', sqDistance_reflectBoth B C] using hBCsmall)
      (by simpa [B', C'] using NonobtuseTriangle_reflectBothCoords_origin hnonobtuse)
      hBC'
  simpa [B', C', triangleArea_reflectBothCoords_origin B C] using harea'

/--
Common-orientation left/upper adjacent branch, obtained from the right/upper
branch by reflecting the first coordinate.
-/
lemma adjacentLeftAbove_triangleArea_ge_half_of_sameOrientation
    {B C : Point} {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hB_left :
      ∀ {z : Point}, z ∈ openUnitSquare B c s → z.1 ≤ -(1 : ℝ) / 2)
    (hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C c s → (1 : ℝ) / 2 ≤ z.2)
    (hBC : Disjoint (openUnitSquare B c s) (openUnitSquare C c s))
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := (-B.1, B.2)
  let C' : Point := (-C.1, C.2)
  have hcircle' : c ^ 2 + (-s) ^ 2 = 1 := by nlinarith [hcircle]
  have hB'_right :
      ∀ {z : Point}, z ∈ openUnitSquare B' c (-s) → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    have hw_mem : ((-z.1, z.2) : Point) ∈ openUnitSquare B c s := by
      simpa [B'] using reflectFirst_mem_openUnitSquare (p := B) (z := z) hz
    have hw_left := hB_left hw_mem
    dsimp at hw_left
    linarith
  have hC'_above :
      ∀ {z : Point}, z ∈ openUnitSquare C' c (-s) → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    have hw_mem : ((-z.1, z.2) : Point) ∈ openUnitSquare C c s := by
      simpa [C'] using reflectFirst_mem_openUnitSquare (p := C) (z := z) hz
    exact hC_above (z := ((-z.1, z.2) : Point)) hw_mem
  have hBC' : Disjoint (openUnitSquare B' c (-s)) (openUnitSquare C' c (-s)) := by
    rw [Set.disjoint_left]
    intro z hzB hzC
    have hzB' : ((-z.1, z.2) : Point) ∈ openUnitSquare B c s := by
      simpa [B'] using reflectFirst_mem_openUnitSquare (p := B) (z := z) hzB
    have hzC' : ((-z.1, z.2) : Point) ∈ openUnitSquare C c s := by
      simpa [C'] using reflectFirst_mem_openUnitSquare (p := C) (z := z) hzC
    exact (Set.disjoint_left.mp hBC hzB' hzC')
  have hBCsmall' : sqDistance B' C' < 2 := by
    have hrewrite : sqDistance B' C' = sqDistance B C := by
      dsimp [B', C', sqDistance]
      ring
    rwa [hrewrite]
  have hnonobtuse' : NonobtuseTriangle ((0, 0) : Point) B' C' := by
    simpa [B', C'] using NonobtuseTriangle_reflectFirstCoord_origin hnonobtuse
  have harea' :
      (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    adjacentRightAbove_triangleArea_ge_half_of_sameOrientation
      hcircle' hB'_right hC'_above hBC' hBCsmall' hnonobtuse'
  simpa [B', C', triangleArea_reflectFirstCoord_origin B C] using harea'

/--
Common-orientation right/lower adjacent branch, obtained from the right/upper
branch by reflecting the second coordinate.
-/
lemma adjacentRightBelow_triangleArea_ge_half_of_sameOrientation
    {B C : Point} {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B c s → (1 : ℝ) / 2 ≤ z.1)
    (hC_below :
      ∀ {z : Point}, z ∈ openUnitSquare C c s → z.2 ≤ -(1 : ℝ) / 2)
    (hBC : Disjoint (openUnitSquare B c s) (openUnitSquare C c s))
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := (B.1, -B.2)
  let C' : Point := (C.1, -C.2)
  have hcircle' : c ^ 2 + (-s) ^ 2 = 1 := by nlinarith [hcircle]
  have hB'_right :
      ∀ {z : Point}, z ∈ openUnitSquare B' c (-s) → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    have hw_mem : ((z.1, -z.2) : Point) ∈ openUnitSquare B c s := by
      simpa [B'] using reflectSecond_mem_openUnitSquare (p := B) (z := z) hz
    exact hB_right (z := ((z.1, -z.2) : Point)) hw_mem
  have hC'_above :
      ∀ {z : Point}, z ∈ openUnitSquare C' c (-s) → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    have hw_mem : ((z.1, -z.2) : Point) ∈ openUnitSquare C c s := by
      simpa [C'] using reflectSecond_mem_openUnitSquare (p := C) (z := z) hz
    have hw_below := hC_below hw_mem
    dsimp at hw_below
    linarith
  have hBC' : Disjoint (openUnitSquare B' c (-s)) (openUnitSquare C' c (-s)) := by
    rw [Set.disjoint_left]
    intro z hzB hzC
    have hzB' : ((z.1, -z.2) : Point) ∈ openUnitSquare B c s := by
      simpa [B'] using reflectSecond_mem_openUnitSquare (p := B) (z := z) hzB
    have hzC' : ((z.1, -z.2) : Point) ∈ openUnitSquare C c s := by
      simpa [C'] using reflectSecond_mem_openUnitSquare (p := C) (z := z) hzC
    exact (Set.disjoint_left.mp hBC hzB' hzC')
  have hBCsmall' : sqDistance B' C' < 2 := by
    have hrewrite : sqDistance B' C' = sqDistance B C := by
      dsimp [B', C', sqDistance]
      ring
    rwa [hrewrite]
  have hnonobtuse' : NonobtuseTriangle ((0, 0) : Point) B' C' := by
    simpa [B', C'] using NonobtuseTriangle_reflectSecondCoord_origin hnonobtuse
  have harea' :
      (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    adjacentRightAbove_triangleArea_ge_half_of_sameOrientation
      hcircle' hB'_right hC'_above hBC' hBCsmall' hnonobtuse'
  simpa [B', C', triangleArea_reflectSecondCoord_origin B C] using harea'

/--
Common-orientation left/lower adjacent branch, obtained from the right/upper
branch by reflecting both coordinates.
-/
lemma adjacentLeftBelow_triangleArea_ge_half_of_sameOrientation
    {B C : Point} {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hB_left :
      ∀ {z : Point}, z ∈ openUnitSquare B c s → z.1 ≤ -(1 : ℝ) / 2)
    (hC_below :
      ∀ {z : Point}, z ∈ openUnitSquare C c s → z.2 ≤ -(1 : ℝ) / 2)
    (hBC : Disjoint (openUnitSquare B c s) (openUnitSquare C c s))
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := (-B.1, -B.2)
  let C' : Point := (-C.1, -C.2)
  have hB'_right :
      ∀ {z : Point}, z ∈ openUnitSquare B' c s → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    have hw_mem : ((-z.1, -z.2) : Point) ∈ openUnitSquare B c s := by
      simpa [B'] using reflectBoth_mem_openUnitSquare (p := B) (z := z) hz
    have hw_left := hB_left hw_mem
    dsimp at hw_left
    linarith
  have hC'_above :
      ∀ {z : Point}, z ∈ openUnitSquare C' c s → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    have hw_mem : ((-z.1, -z.2) : Point) ∈ openUnitSquare C c s := by
      simpa [C'] using reflectBoth_mem_openUnitSquare (p := C) (z := z) hz
    have hw_below := hC_below hw_mem
    dsimp at hw_below
    linarith
  have hBC' : Disjoint (openUnitSquare B' c s) (openUnitSquare C' c s) := by
    rw [Set.disjoint_left]
    intro z hzB hzC
    have hzB' : ((-z.1, -z.2) : Point) ∈ openUnitSquare B c s := by
      simpa [B'] using reflectBoth_mem_openUnitSquare (p := B) (z := z) hzB
    have hzC' : ((-z.1, -z.2) : Point) ∈ openUnitSquare C c s := by
      simpa [C'] using reflectBoth_mem_openUnitSquare (p := C) (z := z) hzC
    exact (Set.disjoint_left.mp hBC hzB' hzC')
  have hBCsmall' : sqDistance B' C' < 2 := by
    have hrewrite : sqDistance B' C' = sqDistance B C := by
      dsimp [B', C', sqDistance]
      ring
    rwa [hrewrite]
  have hnonobtuse' : NonobtuseTriangle ((0, 0) : Point) B' C' := by
    simpa [B', C'] using NonobtuseTriangle_reflectBothCoords_origin hnonobtuse
  have harea' :
      (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    adjacentRightAbove_triangleArea_ge_half_of_sameOrientation
      hcircle hB'_right hC'_above hBC' hBCsmall' hnonobtuse'
  simpa [B', C', triangleArea_reflectBothCoords_origin B C] using harea'

private lemma axisAligned_sideSupport_of_disjoint_origin
    {P : Point}
    (hdisj : Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare P 1 0)) :
    (∀ {z : Point}, z ∈ openUnitSquare P 1 0 → (1 : ℝ) / 2 ≤ z.1) ∨
      (∀ {z : Point}, z ∈ openUnitSquare P 1 0 → z.1 ≤ -(1 : ℝ) / 2) ∨
      (∀ {z : Point}, z ∈ openUnitSquare P 1 0 → (1 : ℝ) / 2 ≤ z.2) ∨
      (∀ {z : Point}, z ∈ openUnitSquare P 1 0 → z.2 ≤ -(1 : ℝ) / 2) := by
  have hsep :
      1 ≤ |P.1| ∨ 1 ≤ |P.2| := by
    simpa using
      axisAligned_openUnitSquare_disjoint_coordinate_sep
        (p := ((0, 0) : Point)) (q := P) hdisj
  rcases hsep with hxsep | hysep
  · by_cases hPx0 : 0 ≤ P.1
    · have hPx : 1 ≤ P.1 := by
        rwa [abs_of_nonneg hPx0] at hxsep
      exact Or.inl (by
        intro z hz
        have hzmem := (mem_axisAligned_openUnitSquare_iff (p := P) (q := z)).1 hz
        have hlow := (abs_lt.mp hzmem.1).1
        linarith)
    · have hPx_neg : P.1 < 0 := lt_of_not_ge hPx0
      have hPx : P.1 ≤ -1 := by
        rw [abs_of_neg hPx_neg] at hxsep
        linarith
      exact Or.inr (Or.inl (by
        intro z hz
        have hzmem := (mem_axisAligned_openUnitSquare_iff (p := P) (q := z)).1 hz
        have hupper : z.1 - P.1 < (1 : ℝ) / 2 := (abs_lt.mp hzmem.1).2
        linarith))
  · by_cases hPy0 : 0 ≤ P.2
    · have hPy : 1 ≤ P.2 := by
        rwa [abs_of_nonneg hPy0] at hysep
      exact Or.inr (Or.inr (Or.inl (by
        intro z hz
        have hzmem := (mem_axisAligned_openUnitSquare_iff (p := P) (q := z)).1 hz
        have hlow := (abs_lt.mp hzmem.2).1
        linarith)))
    · have hPy_neg : P.2 < 0 := lt_of_not_ge hPy0
      have hPy : P.2 ≤ -1 := by
        rw [abs_of_neg hPy_neg] at hysep
        linarith
      exact Or.inr (Or.inr (Or.inr (by
        intro z hz
        have hzmem := (mem_axisAligned_openUnitSquare_iff (p := P) (q := z)).1 hz
        have hupper : z.2 - P.2 < (1 : ℝ) / 2 := (abs_lt.mp hzmem.2).2
        linarith)))

/--
Normalized compact side-supported branch for arbitrary outside orientations.

If each outside square is entirely beyond one side of the normalized central
axis-aligned square, then the same-side, opposite-side, and adjacent-side
packages cover all side choices.
-/
lemma sideSupportedCompactBranch_origin
    {B C : Point} {cB sB cC sC : ℝ}
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hBside :
      (∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1) ∨
      (∀ {z : Point}, z ∈ openUnitSquare B cB sB → z.1 ≤ -(1 : ℝ) / 2) ∨
      (∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.2) ∨
      (∀ {z : Point}, z ∈ openUnitSquare B cB sB → z.2 ≤ -(1 : ℝ) / 2))
    (hCside :
      (∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.1) ∨
      (∀ {z : Point}, z ∈ openUnitSquare C cC sC → z.1 ≤ -(1 : ℝ) / 2) ∨
      (∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2) ∨
      (∀ {z : Point}, z ∈ openUnitSquare C cC sC → z.2 ≤ -(1 : ℝ) / 2))
    (hBC : Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC))
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  have hBCsmall_sym : sqDistance C B < 2 := by
    simpa [sqDistance_comm] using hBCsmall
  have hnonobtuse_swap : NonobtuseTriangle ((0, 0) : Point) C B :=
    hnonobtuse.swap_right
  rcases hBside with hB_right | hBside
  · rcases hCside with hC_right | hCside
    · exact sameSideRight_triangleArea_ge_half_of_openUnitSquare_right
        hcircleB hcircleC hB_right hC_right hBC hnonobtuse
    · rcases hCside with hC_left | hCside
      · exfalso
        have hfour : 4 ≤ sqDistance B C :=
          oppositeHorizontal_sqDistance_ge_four_of_openUnitSquare_sides
            hcircleB hcircleC hB_right hC_left
        nlinarith
      · rcases hCside with hC_above | hC_below
        · exact adjacentRightAbove_triangleArea_ge_half_of_arbitrary_disjoint
            hcircleB hcircleC hB_right hC_above hBsmall hCsmall
            hBCsmall hnonobtuse hBC
        · exact adjacentRightBelow_triangleArea_ge_half_of_arbitrary_disjoint
            hcircleB hcircleC hB_right hC_below hBsmall hCsmall
            hBCsmall hnonobtuse hBC
  · rcases hBside with hB_left | hBside
    · rcases hCside with hC_right | hCside
      · exfalso
        have hfourCB : 4 ≤ sqDistance C B :=
          oppositeHorizontal_sqDistance_ge_four_of_openUnitSquare_sides
            (B := C) (C := B) hcircleC hcircleB hC_right hB_left
        have hfour : 4 ≤ sqDistance B C := by
          simpa [sqDistance_comm] using hfourCB
        nlinarith
      · rcases hCside with hC_left | hCside
        · exact sameSideLeft_triangleArea_ge_half_of_openUnitSquare_left
            hcircleB hcircleC hB_left hC_left hBC hnonobtuse
        · rcases hCside with hC_above | hC_below
          · exact adjacentLeftAbove_triangleArea_ge_half_of_arbitrary_disjoint
              hcircleB hcircleC hB_left hC_above hBsmall hCsmall
              hBCsmall hnonobtuse hBC
          · exact adjacentLeftBelow_triangleArea_ge_half_of_arbitrary_disjoint
              hcircleB hcircleC hB_left hC_below hBsmall hCsmall
              hBCsmall hnonobtuse hBC
    · rcases hBside with hB_above | hB_below
      · rcases hCside with hC_right | hCside
        · have harea :
              (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) C B :=
            adjacentRightAbove_triangleArea_ge_half_of_arbitrary_disjoint
              (B := C) (C := B) hcircleC hcircleB hC_right hB_above
              hCsmall hBsmall hBCsmall_sym hnonobtuse_swap hBC.symm
          simpa [triangleArea_swap_right] using harea
        · rcases hCside with hC_left | hCside
          · have harea :
                (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) C B :=
              adjacentLeftAbove_triangleArea_ge_half_of_arbitrary_disjoint
                (B := C) (C := B) hcircleC hcircleB hC_left hB_above
                hCsmall hBsmall hBCsmall_sym hnonobtuse_swap hBC.symm
            simpa [triangleArea_swap_right] using harea
          · rcases hCside with hC_above | hC_below
            · exact sameSideAbove_triangleArea_ge_half_of_openUnitSquare_above
                hcircleB hcircleC hB_above hC_above hBC hnonobtuse
            · exfalso
              have hfour : 4 ≤ sqDistance B C :=
                oppositeVertical_sqDistance_ge_four_of_openUnitSquare_sides
                  hcircleB hcircleC hB_above hC_below
              nlinarith
      · rcases hCside with hC_right | hCside
        · have harea :
              (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) C B :=
            adjacentRightBelow_triangleArea_ge_half_of_arbitrary_disjoint
              (B := C) (C := B) hcircleC hcircleB hC_right hB_below
              hCsmall hBsmall hBCsmall_sym hnonobtuse_swap hBC.symm
          simpa [triangleArea_swap_right] using harea
        · rcases hCside with hC_left | hCside
          · have harea :
                (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) C B :=
              adjacentLeftBelow_triangleArea_ge_half_of_arbitrary_disjoint
                (B := C) (C := B) hcircleC hcircleB hC_left hB_below
                hCsmall hBsmall hBCsmall_sym hnonobtuse_swap hBC.symm
            simpa [triangleArea_swap_right] using harea
          · rcases hCside with hC_above | hC_below
            · exfalso
              have hfourCB : 4 ≤ sqDistance C B :=
                oppositeVertical_sqDistance_ge_four_of_openUnitSquare_sides
                  (B := C) (C := B) hcircleC hcircleB hC_above hB_below
              have hfour : 4 ≤ sqDistance B C := by
                simpa [sqDistance_comm] using hfourCB
              nlinarith
            · exact sameSideBelow_triangleArea_ge_half_of_openUnitSquare_below
                hcircleB hcircleC hB_below hC_below hBC hnonobtuse

/--
Normalized compact side-supported branch when the first outside square is
axis-aligned.

The arbitrary-orientation outside square is still assumed to have an actual
supporting side of the normalized central square.  The proof then has no
remaining contact hypothesis: same-side and opposite-side branches are already
checked, while the adjacent branches use the one-axis-aligned adjacent
theorems.
-/
lemma sideSupportedCompactBranch_origin_of_axisFirst
    {B C : Point} {cC sC : ℝ}
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hOB : Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare B 1 0))
    (hCside :
      (∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.1) ∨
      (∀ {z : Point}, z ∈ openUnitSquare C cC sC → z.1 ≤ -(1 : ℝ) / 2) ∨
      (∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2) ∨
      (∀ {z : Point}, z ∈ openUnitSquare C cC sC → z.2 ≤ -(1 : ℝ) / 2))
    (hBC : Disjoint (openUnitSquare B 1 0) (openUnitSquare C cC sC))
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  have hBside := axisAligned_sideSupport_of_disjoint_origin (P := B) hOB
  have hBCsmall_sym : sqDistance C B < 2 := by
    simpa [sqDistance_comm] using hBCsmall
  have hnonobtuse_swap : NonobtuseTriangle ((0, 0) : Point) C B :=
    hnonobtuse.swap_right
  rcases hBside with hB_right | hBside
  · rcases hCside with hC_right | hCside
    · exact sameSideRight_triangleArea_ge_half_of_openUnitSquare_right
        (cB := 1) (sB := 0) (cC := cC) (sC := sC)
        (by norm_num) hcircleC hB_right hC_right hBC hnonobtuse
    · rcases hCside with hC_left | hCside
      · exfalso
        have hfour : 4 ≤ sqDistance B C :=
          oppositeHorizontal_sqDistance_ge_four_of_openUnitSquare_sides
            (cB := 1) (sB := 0) (cC := cC) (sC := sC)
            (by norm_num) hcircleC hB_right hC_left
        nlinarith
      · rcases hCside with hC_above | hC_below
        · exact adjacentRightAbove_triangleArea_ge_half_of_axisRight_disjoint
            hcircleC hB_right hC_above hBsmall hCsmall hBCsmall hnonobtuse hBC
        · exact adjacentRightBelow_triangleArea_ge_half_of_axisRight_disjoint
            hcircleC hB_right hC_below hBsmall hCsmall hBCsmall hnonobtuse hBC
  · rcases hBside with hB_left | hBside
    · rcases hCside with hC_right | hCside
      · exfalso
        have hfourCB : 4 ≤ sqDistance C B :=
          oppositeHorizontal_sqDistance_ge_four_of_openUnitSquare_sides
            (B := C) (C := B) (cB := cC) (sB := sC) (cC := 1) (sC := 0)
            hcircleC (by norm_num) hC_right hB_left
        have hfour : 4 ≤ sqDistance B C := by
          simpa [sqDistance_comm] using hfourCB
        nlinarith
      · rcases hCside with hC_left | hCside
        · exact sameSideLeft_triangleArea_ge_half_of_openUnitSquare_left
            (cB := 1) (sB := 0) (cC := cC) (sC := sC)
            (by norm_num) hcircleC hB_left hC_left hBC hnonobtuse
        · rcases hCside with hC_above | hC_below
          · exact adjacentLeftAbove_triangleArea_ge_half_of_axisLeft_disjoint
              hcircleC hB_left hC_above hBsmall hCsmall hBCsmall hnonobtuse hBC
          · exact adjacentLeftBelow_triangleArea_ge_half_of_axisLeft_disjoint
              hcircleC hB_left hC_below hBsmall hCsmall hBCsmall hnonobtuse hBC
    · rcases hBside with hB_above | hB_below
      · rcases hCside with hC_right | hCside
        · have harea :
              (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) C B :=
            adjacentRightAbove_triangleArea_ge_half_of_axisUpper_disjoint
              (B := C) (C := B) (cB := cC) (sB := sC)
              hcircleC hC_right hB_above hCsmall hBsmall hBCsmall_sym
              hnonobtuse_swap hBC.symm
          simpa [triangleArea_swap_right] using harea
        · rcases hCside with hC_left | hCside
          · have harea :
                (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) C B :=
              adjacentLeftAbove_triangleArea_ge_half_of_axisUpper_disjoint
                (B := C) (C := B) (cB := cC) (sB := sC)
                hcircleC hC_left hB_above hCsmall hBsmall hBCsmall_sym
                hnonobtuse_swap hBC.symm
            simpa [triangleArea_swap_right] using harea
          · rcases hCside with hC_above | hC_below
            · exact sameSideAbove_triangleArea_ge_half_of_openUnitSquare_above
                (cB := 1) (sB := 0) (cC := cC) (sC := sC)
                (by norm_num) hcircleC hB_above hC_above hBC hnonobtuse
            · exfalso
              have hfour : 4 ≤ sqDistance B C :=
                oppositeVertical_sqDistance_ge_four_of_openUnitSquare_sides
                  (cB := 1) (sB := 0) (cC := cC) (sC := sC)
                  (by norm_num) hcircleC hB_above hC_below
              nlinarith
      · rcases hCside with hC_right | hCside
        · have harea :
              (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) C B :=
            adjacentRightBelow_triangleArea_ge_half_of_axisLower_disjoint
              (B := C) (C := B) (cB := cC) (sB := sC)
              hcircleC hC_right hB_below hCsmall hBsmall hBCsmall_sym
              hnonobtuse_swap hBC.symm
          simpa [triangleArea_swap_right] using harea
        · rcases hCside with hC_left | hCside
          · have harea :
                (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) C B :=
              adjacentLeftBelow_triangleArea_ge_half_of_axisLower_disjoint
                (B := C) (C := B) (cB := cC) (sB := sC)
                hcircleC hC_left hB_below hCsmall hBsmall hBCsmall_sym
                hnonobtuse_swap hBC.symm
            simpa [triangleArea_swap_right] using harea
          · rcases hCside with hC_above | hC_below
            · exfalso
              have hfourCB : 4 ≤ sqDistance C B :=
                oppositeVertical_sqDistance_ge_four_of_openUnitSquare_sides
                  (B := C) (C := B) (cB := cC) (sB := sC) (cC := 1) (sC := 0)
                  hcircleC (by norm_num) hC_above hB_below
              have hfour : 4 ≤ sqDistance B C := by
                simpa [sqDistance_comm] using hfourCB
              nlinarith
            · exact sameSideBelow_triangleArea_ge_half_of_openUnitSquare_below
                (cB := 1) (sB := 0) (cC := cC) (sC := sC)
                (by norm_num) hcircleC hB_below hC_below hBC hnonobtuse

/--
Normalized compact side-supported branch when the second outside square is
axis-aligned.
-/
lemma sideSupportedCompactBranch_origin_of_axisSecond
    {B C : Point} {cB sB : ℝ}
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hBside :
      (∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.1) ∨
      (∀ {z : Point}, z ∈ openUnitSquare B cB sB → z.1 ≤ -(1 : ℝ) / 2) ∨
      (∀ {z : Point}, z ∈ openUnitSquare B cB sB → (1 : ℝ) / 2 ≤ z.2) ∨
      (∀ {z : Point}, z ∈ openUnitSquare B cB sB → z.2 ≤ -(1 : ℝ) / 2))
    (hOC : Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare C 1 0))
    (hBC : Disjoint (openUnitSquare B cB sB) (openUnitSquare C 1 0))
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hCsmall : sqDistance ((0, 0) : Point) C < 2)
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  have hBCsmall_sym : sqDistance C B < 2 := by
    simpa [sqDistance_comm] using hBCsmall
  have harea :
      (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) C B :=
    sideSupportedCompactBranch_origin_of_axisFirst
      (B := C) (C := B) (cC := cB) (sC := sB)
      hcircleB hOC hBside hBC.symm hCsmall hBsmall hBCsmall_sym
      hnonobtuse.swap_right
  simpa [triangleArea_swap_right] using harea

/--
Normalized axis-aligned compact center-area branch.

The central square is the axis-aligned open unit square centered at the origin,
and the two outside squares are also axis-aligned.  Disjointness from the
central square puts each outside square beyond one of the four supporting
sides.  Same-side, opposite-side, and adjacent-side branches then cover every
pair of side choices.
-/
lemma axisAlignedCompactBranch_origin
    {B C : Point}
    (hOB : Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare B 1 0))
    (hOC : Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare C 1 0))
    (hBC : Disjoint (openUnitSquare B 1 0) (openUnitSquare C 1 0))
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  have hBside := axisAligned_sideSupport_of_disjoint_origin (P := B) hOB
  have hCside := axisAligned_sideSupport_of_disjoint_origin (P := C) hOC
  have hBCsmall_sym : sqDistance C B < 2 := by
    simpa [sqDistance_comm] using hBCsmall
  have hnonobtuse_swap : NonobtuseTriangle ((0, 0) : Point) C B :=
    hnonobtuse.swap_right
  rcases hBside with hB_right | hBside
  · rcases hCside with hC_right | hCside
    · exact sameSideRight_triangleArea_ge_half_of_openUnitSquare_right
        (cB := 1) (sB := 0) (cC := 1) (sC := 0)
        (by norm_num) (by norm_num) hB_right hC_right hBC hnonobtuse
    · rcases hCside with hC_left | hCside
      · exfalso
        have hfour : 4 ≤ sqDistance B C :=
          oppositeHorizontal_sqDistance_ge_four_of_openUnitSquare_sides
            (cB := 1) (sB := 0) (cC := 1) (sC := 0)
            (by norm_num) (by norm_num) hB_right hC_left
        nlinarith
      · rcases hCside with hC_above | hC_below
        · exact adjacentRightAbove_triangleArea_ge_half_of_sameOrientation
            (c := 1) (s := 0) (by norm_num) hB_right hC_above hBC
            hBCsmall hnonobtuse
        · exact adjacentRightBelow_triangleArea_ge_half_of_sameOrientation
            (c := 1) (s := 0) (by norm_num) hB_right hC_below hBC
            hBCsmall hnonobtuse
  · rcases hBside with hB_left | hBside
    · rcases hCside with hC_right | hCside
      · exfalso
        have hfourCB : 4 ≤ sqDistance C B :=
          oppositeHorizontal_sqDistance_ge_four_of_openUnitSquare_sides
            (B := C) (C := B) (cB := 1) (sB := 0) (cC := 1) (sC := 0)
            (by norm_num) (by norm_num) hC_right hB_left
        have hfour : 4 ≤ sqDistance B C := by
          simpa [sqDistance_comm] using hfourCB
        nlinarith
      · rcases hCside with hC_left | hCside
        · exact sameSideLeft_triangleArea_ge_half_of_openUnitSquare_left
            (cB := 1) (sB := 0) (cC := 1) (sC := 0)
            (by norm_num) (by norm_num) hB_left hC_left hBC hnonobtuse
        · rcases hCside with hC_above | hC_below
          · exact adjacentLeftAbove_triangleArea_ge_half_of_sameOrientation
              (c := 1) (s := 0) (by norm_num) hB_left hC_above hBC
              hBCsmall hnonobtuse
          · exact adjacentLeftBelow_triangleArea_ge_half_of_sameOrientation
              (c := 1) (s := 0) (by norm_num) hB_left hC_below hBC
              hBCsmall hnonobtuse
    · rcases hBside with hB_above | hB_below
      · rcases hCside with hC_right | hCside
        · have harea :
              (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) C B :=
            adjacentRightAbove_triangleArea_ge_half_of_sameOrientation
              (c := 1) (s := 0) (by norm_num) hC_right hB_above hBC.symm
              hBCsmall_sym hnonobtuse_swap
          simpa [triangleArea_swap_right] using harea
        · rcases hCside with hC_left | hCside
          · have harea :
                (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) C B :=
              adjacentLeftAbove_triangleArea_ge_half_of_sameOrientation
                (c := 1) (s := 0) (by norm_num) hC_left hB_above hBC.symm
                hBCsmall_sym hnonobtuse_swap
            simpa [triangleArea_swap_right] using harea
          · rcases hCside with hC_above | hC_below
            · exact sameSideAbove_triangleArea_ge_half_of_openUnitSquare_above
                (cB := 1) (sB := 0) (cC := 1) (sC := 0)
                (by norm_num) (by norm_num) hB_above hC_above hBC hnonobtuse
            · exfalso
              have hfour : 4 ≤ sqDistance B C :=
                oppositeVertical_sqDistance_ge_four_of_openUnitSquare_sides
                  (cB := 1) (sB := 0) (cC := 1) (sC := 0)
                  (by norm_num) (by norm_num) hB_above hC_below
              nlinarith
      · rcases hCside with hC_right | hCside
        · have harea :
              (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) C B :=
            adjacentRightBelow_triangleArea_ge_half_of_sameOrientation
              (c := 1) (s := 0) (by norm_num) hC_right hB_below hBC.symm
              hBCsmall_sym hnonobtuse_swap
          simpa [triangleArea_swap_right] using harea
        · rcases hCside with hC_left | hCside
          · have harea :
                (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) C B :=
              adjacentLeftBelow_triangleArea_ge_half_of_sameOrientation
                (c := 1) (s := 0) (by norm_num) hC_left hB_below hBC.symm
                hBCsmall_sym hnonobtuse_swap
            simpa [triangleArea_swap_right] using harea
          · rcases hCside with hC_above | hC_below
            · exfalso
              have hfourCB : 4 ≤ sqDistance C B :=
                oppositeVertical_sqDistance_ge_four_of_openUnitSquare_sides
                  (B := C) (C := B) (cB := 1) (sB := 0) (cC := 1) (sC := 0)
                  (by norm_num) (by norm_num) hC_above hB_below
              have hfour : 4 ≤ sqDistance B C := by
                simpa [sqDistance_comm] using hfourCB
              nlinarith
            · exact sameSideBelow_triangleArea_ge_half_of_openUnitSquare_below
                (cB := 1) (sB := 0) (cC := 1) (sC := 0)
                (by norm_num) (by norm_num) hB_below hC_below hBC hnonobtuse

private def orientationLocalPoint (c s : ℝ) (p : Point) : Point :=
  (p.1 * c + p.2 * s, -p.1 * s + p.2 * c)

private def orientationGlobalPoint (c s : ℝ) (p : Point) : Point :=
  (p.1 * c - p.2 * s, p.1 * s + p.2 * c)

private lemma orientationLocalPoint_globalPoint
    {c s : ℝ} (hcircle : c ^ 2 + s ^ 2 = 1) (p : Point) :
    orientationLocalPoint c s (orientationGlobalPoint c s p) = p := by
  ext
  · dsimp [orientationLocalPoint, orientationGlobalPoint]
    calc
      (p.1 * c - p.2 * s) * c + (p.1 * s + p.2 * c) * s
          = p.1 * (c ^ 2 + s ^ 2) := by ring
      _ = p.1 := by rw [hcircle]; ring
  · dsimp [orientationLocalPoint, orientationGlobalPoint]
    calc
      -(p.1 * c - p.2 * s) * s + (p.1 * s + p.2 * c) * c
          = p.2 * (c ^ 2 + s ^ 2) := by ring
      _ = p.2 := by rw [hcircle]; ring

private lemma orientationLocalPoint_mem_axisAligned_iff
    (c s : ℝ) {p z : Point} :
    orientationLocalPoint c s z ∈
        openUnitSquare (orientationLocalPoint c s p) 1 0 ↔
      z ∈ openUnitSquare p c s := by
  dsimp [orientationLocalPoint, openUnitSquare]
  constructor
  · intro h
    constructor
    · convert h.1 using 2
      ring
    · convert h.2 using 2
      ring
  · intro h
    constructor
    · convert h.1 using 2
      ring
    · convert h.2 using 2
      ring

private lemma relativeOrientation_circle
    {c₀ s₀ c s : ℝ}
    (hbase : c₀ ^ 2 + s₀ ^ 2 = 1)
    (hcircle : c ^ 2 + s ^ 2 = 1) :
    (c * c₀ + s * s₀) ^ 2 + (-(c * s₀) + s * c₀) ^ 2 = 1 := by
  calc
    (c * c₀ + s * s₀) ^ 2 + (-(c * s₀) + s * c₀) ^ 2
        = (c ^ 2 + s ^ 2) * (c₀ ^ 2 + s₀ ^ 2) := by ring
    _ = 1 := by rw [hcircle, hbase]; ring

private lemma orientationLocalPoint_mem_openUnitSquare_iff
    {c₀ s₀ : ℝ} (hbase : c₀ ^ 2 + s₀ ^ 2 = 1)
    (c s : ℝ) {p z : Point} :
    orientationLocalPoint c₀ s₀ z ∈
        openUnitSquare (orientationLocalPoint c₀ s₀ p)
          (c * c₀ + s * s₀) (-(c * s₀) + s * c₀) ↔
      z ∈ openUnitSquare p c s := by
  have hcoord₁ :
      ((orientationLocalPoint c₀ s₀ z).1 - (orientationLocalPoint c₀ s₀ p).1) *
            (c * c₀ + s * s₀) +
          ((orientationLocalPoint c₀ s₀ z).2 - (orientationLocalPoint c₀ s₀ p).2) *
            (-(c * s₀) + s * c₀) =
        (z.1 - p.1) * c + (z.2 - p.2) * s := by
    dsimp [orientationLocalPoint]
    calc
      ((z.1 * c₀ + z.2 * s₀) - (p.1 * c₀ + p.2 * s₀)) *
            (c * c₀ + s * s₀) +
          ((-z.1 * s₀ + z.2 * c₀) - (-p.1 * s₀ + p.2 * c₀)) *
            (-(c * s₀) + s * c₀)
          = (c₀ ^ 2 + s₀ ^ 2) * ((z.1 - p.1) * c + (z.2 - p.2) * s) := by ring
      _ = (z.1 - p.1) * c + (z.2 - p.2) * s := by rw [hbase]; ring
  have hcoord₂ :
      ((orientationLocalPoint c₀ s₀ p).1 - (orientationLocalPoint c₀ s₀ z).1) *
            (-(c * s₀) + s * c₀) +
          ((orientationLocalPoint c₀ s₀ z).2 - (orientationLocalPoint c₀ s₀ p).2) *
            (c * c₀ + s * s₀) =
        (p.1 - z.1) * s + (z.2 - p.2) * c := by
    dsimp [orientationLocalPoint]
    calc
      ((p.1 * c₀ + p.2 * s₀) - (z.1 * c₀ + z.2 * s₀)) *
            (-(c * s₀) + s * c₀) +
          ((-z.1 * s₀ + z.2 * c₀) - (-p.1 * s₀ + p.2 * c₀)) *
            (c * c₀ + s * s₀)
          = (c₀ ^ 2 + s₀ ^ 2) * ((p.1 - z.1) * s + (z.2 - p.2) * c) := by ring
      _ = (p.1 - z.1) * s + (z.2 - p.2) * c := by rw [hbase]; ring
  constructor
  · intro h
    exact ⟨by simpa [hcoord₁] using h.1, by simpa [hcoord₂] using h.2⟩
  · intro h
    exact ⟨by simpa [hcoord₁] using h.1, by simpa [hcoord₂] using h.2⟩

private lemma orientationLocalPoint_disjoint_axisAligned
    {A B : Point} {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hdisj : Disjoint (openUnitSquare A c s) (openUnitSquare B c s)) :
    Disjoint
      (openUnitSquare (orientationLocalPoint c s A) 1 0)
      (openUnitSquare (orientationLocalPoint c s B) 1 0) := by
  rw [Set.disjoint_left]
  intro z hzA hzB
  let w : Point := orientationGlobalPoint c s z
  have hw_local : orientationLocalPoint c s w = z :=
    orientationLocalPoint_globalPoint hcircle z
  have hwA : w ∈ openUnitSquare A c s := by
    have hzA' :
        orientationLocalPoint c s w ∈
          openUnitSquare (orientationLocalPoint c s A) 1 0 := by
      simpa [hw_local] using hzA
    exact (orientationLocalPoint_mem_axisAligned_iff c s (p := A) (z := w)).1 hzA'
  have hwB : w ∈ openUnitSquare B c s := by
    have hzB' :
        orientationLocalPoint c s w ∈
          openUnitSquare (orientationLocalPoint c s B) 1 0 := by
      simpa [hw_local] using hzB
    exact (orientationLocalPoint_mem_axisAligned_iff c s (p := B) (z := w)).1 hzB'
  exact (Set.disjoint_left.mp hdisj hwA hwB)

private lemma orientationLocalPoint_disjoint_openUnitSquare
    {A B : Point} {c₀ s₀ cA sA cB sB : ℝ}
    (hbase : c₀ ^ 2 + s₀ ^ 2 = 1)
    (hdisj : Disjoint (openUnitSquare A cA sA) (openUnitSquare B cB sB)) :
    Disjoint
      (openUnitSquare (orientationLocalPoint c₀ s₀ A)
        (cA * c₀ + sA * s₀) (-(cA * s₀) + sA * c₀))
      (openUnitSquare (orientationLocalPoint c₀ s₀ B)
        (cB * c₀ + sB * s₀) (-(cB * s₀) + sB * c₀)) := by
  rw [Set.disjoint_left]
  intro z hzA hzB
  let w : Point := orientationGlobalPoint c₀ s₀ z
  have hw_local : orientationLocalPoint c₀ s₀ w = z :=
    orientationLocalPoint_globalPoint hbase z
  have hwA : w ∈ openUnitSquare A cA sA := by
    have hzA' :
        orientationLocalPoint c₀ s₀ w ∈
          openUnitSquare (orientationLocalPoint c₀ s₀ A)
            (cA * c₀ + sA * s₀) (-(cA * s₀) + sA * c₀) := by
      simpa [hw_local] using hzA
    exact (orientationLocalPoint_mem_openUnitSquare_iff hbase cA sA
      (p := A) (z := w)).1 hzA'
  have hwB : w ∈ openUnitSquare B cB sB := by
    have hzB' :
        orientationLocalPoint c₀ s₀ w ∈
          openUnitSquare (orientationLocalPoint c₀ s₀ B)
            (cB * c₀ + sB * s₀) (-(cB * s₀) + sB * c₀) := by
      simpa [hw_local] using hzB
    exact (orientationLocalPoint_mem_openUnitSquare_iff hbase cB sB
      (p := B) (z := w)).1 hzB'
  exact (Set.disjoint_left.mp hdisj hwA hwB)

private lemma sqDistance_orientationLocalPoint
    {P Q : Point} {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1) :
    sqDistance (orientationLocalPoint c s P) (orientationLocalPoint c s Q) =
      sqDistance P Q := by
  dsimp [sqDistance, orientationLocalPoint]
  nlinarith [hcircle]

private lemma triangleArea_orientationLocalPoint_origin
    {B C : Point} {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1) :
    triangleArea ((0, 0) : Point)
      (orientationLocalPoint c s B) (orientationLocalPoint c s C) =
        triangleArea ((0, 0) : Point) B C := by
  have hdet :
      signedTwiceTriangleArea ((0, 0) : Point)
        (orientationLocalPoint c s B) (orientationLocalPoint c s C) =
          signedTwiceTriangleArea ((0, 0) : Point) B C := by
    unfold signedTwiceTriangleArea orientationLocalPoint
    simp only [sub_zero]
    calc
      (B.1 * c + B.2 * s) * (-C.1 * s + C.2 * c)
          - (-B.1 * s + B.2 * c) * (C.1 * c + C.2 * s)
          = (c ^ 2 + s ^ 2) * (B.1 * C.2 - B.2 * C.1) := by ring
      _ = B.1 * C.2 - B.2 * C.1 := by rw [hcircle]; ring
  unfold triangleArea twiceTriangleArea
  rw [hdet]

private lemma NonobtuseTriangle_orientationLocalPoint_origin
    {B C : Point} {c s : ℝ}
    (h : NonobtuseTriangle ((0, 0) : Point) B C) :
    NonobtuseTriangle ((0, 0) : Point)
      (orientationLocalPoint c s B) (orientationLocalPoint c s C) := by
  rcases h with ⟨hO, hB, hC⟩
  refine ⟨?_, ?_, ?_⟩ <;>
    dsimp [dotAt, orientationLocalPoint] at hO hB hC ⊢ <;>
    nlinarith [sq_nonneg c, sq_nonneg s]

/--
Normalized common-orientation compact center-area branch.

When the central square is centered at the origin and the two outside squares
share its displayed orientation, local coordinates for that common orientation
turn the configuration into the checked normalized axis-aligned compact branch.
-/
lemma sameOrientationCompactBranch_origin
    {B C : Point} {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hOB : Disjoint (openUnitSquare ((0, 0) : Point) c s)
      (openUnitSquare B c s))
    (hOC : Disjoint (openUnitSquare ((0, 0) : Point) c s)
      (openUnitSquare C c s))
    (hBC : Disjoint (openUnitSquare B c s) (openUnitSquare C c s))
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  let B' : Point := orientationLocalPoint c s B
  let C' : Point := orientationLocalPoint c s C
  have hOB' :
      Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
        (openUnitSquare B' 1 0) := by
    have h :=
      orientationLocalPoint_disjoint_axisAligned
        (A := ((0, 0) : Point)) (B := B) hcircle hOB
    simpa [B', orientationLocalPoint] using h
  have hOC' :
      Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
        (openUnitSquare C' 1 0) := by
    have h :=
      orientationLocalPoint_disjoint_axisAligned
        (A := ((0, 0) : Point)) (B := C) hcircle hOC
    simpa [C', orientationLocalPoint] using h
  have hBC' : Disjoint (openUnitSquare B' 1 0) (openUnitSquare C' 1 0) := by
    have h :=
      orientationLocalPoint_disjoint_axisAligned
        (A := B) (B := C) hcircle hBC
    simpa [B', C'] using h
  have hBCsmall' : sqDistance B' C' < 2 := by
    simpa [B', C', sqDistance_orientationLocalPoint (P := B) (Q := C) hcircle]
      using hBCsmall
  have hnonobtuse' : NonobtuseTriangle ((0, 0) : Point) B' C' := by
    simpa [B', C'] using
      NonobtuseTriangle_orientationLocalPoint_origin (c := c) (s := s) hnonobtuse
  have harea' :
      (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    axisAlignedCompactBranch_origin hOB' hOC' hBC' hBCsmall' hnonobtuse'
  simpa [B', C', triangleArea_orientationLocalPoint_origin hcircle] using harea'

private lemma translateFromCenter_self (A : Point) :
    translateFromCenter A A = ((0, 0) : Point) := by
  ext <;> simp [translateFromCenter]

private lemma sqDistance_translateFromCenter
    (t P Q : Point) :
    sqDistance (translateFromCenter t P) (translateFromCenter t Q) =
      sqDistance P Q := by
  unfold sqDistance translateFromCenter
  ring

private lemma triangleArea_translateFromCenter
    (t A B C : Point) :
    triangleArea (translateFromCenter t A) (translateFromCenter t B)
        (translateFromCenter t C) =
      triangleArea A B C := by
  unfold triangleArea twiceTriangleArea signedTwiceTriangleArea translateFromCenter
  congr 1
  ring_nf

private lemma dotAt_translateFromCenter
    (t A B C : Point) :
    dotAt (translateFromCenter t A) (translateFromCenter t B)
        (translateFromCenter t C) =
      dotAt A B C := by
  unfold dotAt translateFromCenter
  ring

private lemma NonobtuseTriangle_translateFromCenter
    {A B C t : Point}
    (h : NonobtuseTriangle A B C) :
    NonobtuseTriangle (translateFromCenter t A) (translateFromCenter t B)
      (translateFromCenter t C) := by
  rcases h with ⟨hA, hB, hC⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa [dotAt_translateFromCenter] using hA
  · simpa [dotAt_translateFromCenter] using hB
  · simpa [dotAt_translateFromCenter] using hC

/--
Common-orientation compact center-area branch with arbitrary central center.

Translating the central square to the origin reduces this to
`sameOrientationCompactBranch_origin`.  The only compact distance hypothesis
needed in this special branch is the distance between the two outside centers;
the side classification comes from disjointness from the central square.
-/
lemma sameOrientationCompactBranch
    {A B C : Point} {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hAB : Disjoint (openUnitSquare A c s) (openUnitSquare B c s))
    (hAC : Disjoint (openUnitSquare A c s) (openUnitSquare C c s))
    (hBC : Disjoint (openUnitSquare B c s) (openUnitSquare C c s))
    (hBCsmall : sqDistance B C < 2)
    (hnonobtuse : NonobtuseTriangle A B C) :
    (1 : ℝ) / 2 ≤ triangleArea A B C := by
  let B' : Point := translateFromCenter A B
  let C' : Point := translateFromCenter A C
  have hA0 : translateFromCenter A A = ((0, 0) : Point) :=
    translateFromCenter_self A
  have hAB' :
      Disjoint (openUnitSquare ((0, 0) : Point) c s)
        (openUnitSquare B' c s) := by
    have h := disjoint_openUnitSquare_translateFromCenter A hAB
    simpa [B', hA0] using h
  have hAC' :
      Disjoint (openUnitSquare ((0, 0) : Point) c s)
        (openUnitSquare C' c s) := by
    have h := disjoint_openUnitSquare_translateFromCenter A hAC
    simpa [C', hA0] using h
  have hBC' : Disjoint (openUnitSquare B' c s) (openUnitSquare C' c s) := by
    have h := disjoint_openUnitSquare_translateFromCenter A hBC
    simpa [B', C'] using h
  have hBCsmall' : sqDistance B' C' < 2 := by
    simpa [B', C', sqDistance_translateFromCenter A B C] using hBCsmall
  have hnonobtuse' : NonobtuseTriangle ((0, 0) : Point) B' C' := by
    have h :=
      NonobtuseTriangle_translateFromCenter (t := A) hnonobtuse
    simpa [B', C', hA0] using h
  have harea' :
      (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    sameOrientationCompactBranch_origin hcircle hAB' hAC' hBC' hBCsmall'
      hnonobtuse'
  have harea_trans :
      (1 : ℝ) / 2 ≤
        triangleArea (translateFromCenter A A) (translateFromCenter A B)
          (translateFromCenter A C) := by
    simpa [B', C', hA0] using harea'
  simpa [triangleArea_translateFromCenter] using harea_trans

/--
Full same-orientation special case of the center-area lemma.

The metric branch handles any squared center distance at least `2`; otherwise
the checked common-orientation compact branch applies after taking `A` as the
central square.
-/
theorem centerAreaLemma_of_sameOrientation
    {A B C : Point} {c s : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hAB : Disjoint (openUnitSquare A c s) (openUnitSquare B c s))
    (hAC : Disjoint (openUnitSquare A c s) (openUnitSquare C c s))
    (hBC : Disjoint (openUnitSquare B c s) (openUnitSquare C c s))
    (hnonobtuse : NonobtuseTriangle A B C) :
    (1 : ℝ) / 2 ≤ triangleArea A B C := by
  by_cases hABlarge : 2 ≤ sqDistance A B
  · exact centerArea_metricBranch_of_sqDistance_ge_two
      hcircle hcircle hcircle hAB hAC hBC hnonobtuse
      (Or.inl hABlarge)
  by_cases hAClarge : 2 ≤ sqDistance A C
  · exact centerArea_metricBranch_of_sqDistance_ge_two
      hcircle hcircle hcircle hAB hAC hBC hnonobtuse
      (Or.inr (Or.inl hAClarge))
  by_cases hBClarge : 2 ≤ sqDistance B C
  · exact centerArea_metricBranch_of_sqDistance_ge_two
      hcircle hcircle hcircle hAB hAC hBC hnonobtuse
      (Or.inr (Or.inr hBClarge))
  exact sameOrientationCompactBranch hcircle hAB hAC hBC
    (lt_of_not_ge hBClarge) hnonobtuse

/--
Normalized arbitrary-orientation compact branch of the center-area lemma.

This is the compact branch after translating the chosen central square to the
origin and rotating its displayed orientation to the axis-aligned one.  The two
outside squares still have arbitrary displayed orientations.  The two
origin-distance bounds are retained, matching the actual compact branch rather
than asking for a stronger normalized statement.
-/
def AxisAlignedCentralCompactBranch : Prop :=
  ∀ {B C : Point} {cB sB cC sC : ℝ},
    cB ^ 2 + sB ^ 2 = 1 →
    cC ^ 2 + sC ^ 2 = 1 →
    Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare B cB sB) →
    Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare C cC sC) →
    Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC) →
    NonobtuseTriangle ((0, 0) : Point) B C →
    sqDistance ((0, 0) : Point) B < 2 →
    sqDistance ((0, 0) : Point) C < 2 →
    sqDistance B C < 2 →
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C

/--
Representative upper-right central-crossing branch.

This is the right-half-plane representative with the crossing center also
reflected into the upper half-plane.  It is the current smallest named residual
input for the central-crossing center-area work.
-/
def UpperRightCentralCrossingCompactBranch : Prop :=
  ∀ {B C : Point} {cB sB cC sC : ℝ},
    cB ^ 2 + sB ^ 2 = 1 →
    cC ^ 2 + sC ^ 2 = 1 →
    Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare B cB sB) →
    Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare C cC sC) →
    Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC) →
    NonobtuseTriangle ((0, 0) : Point) B C →
    sqDistance ((0, 0) : Point) B < 2 →
    sqDistance ((0, 0) : Point) C < 2 →
    sqDistance B C < 2 →
    originCentralCrossing B cB sB →
    (1 : ℝ) / 2 ≤ B.1 →
    0 ≤ B.2 →
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C

/--
Actual residual upper-right central-crossing branch.

The already checked left- and below-side placements of the second outside square
are removed from this input.  A proof of this narrower branch is enough for the
full upper-right representative by
`upperRightCentralCrossingCompactBranch_of_remaining`.
-/
def UpperRightCentralCrossingRemainingBranch : Prop :=
  ∀ {B C : Point} {cB sB cC sC : ℝ},
    cB ^ 2 + sB ^ 2 = 1 →
    cC ^ 2 + sC ^ 2 = 1 →
    Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare B cB sB) →
    Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare C cC sC) →
    Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC) →
    NonobtuseTriangle ((0, 0) : Point) B C →
    sqDistance ((0, 0) : Point) B < 2 →
    sqDistance ((0, 0) : Point) C < 2 →
    sqDistance B C < 2 →
    originCentralCrossing B cB sB →
    (1 : ℝ) / 2 ≤ B.1 →
    0 ≤ B.2 →
    ¬ (∀ {z : Point}, z ∈ openUnitSquare C cC sC → z.1 ≤ -(1 : ℝ) / 2) →
    ¬ (∀ {z : Point}, z ∈ openUnitSquare C cC sC → z.2 ≤ -(1 : ℝ) / 2) →
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C

/--
Right/above side-supported part of the residual upper-right branch.

After removing the already checked left and below side placements, this is the
only remaining side-supported possibility for the second outside square.
-/
def UpperRightCentralCrossingRightAboveSideBranch : Prop :=
  ∀ {B C : Point} {cB sB cC sC : ℝ},
    cB ^ 2 + sB ^ 2 = 1 →
    cC ^ 2 + sC ^ 2 = 1 →
    Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare B cB sB) →
    Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare C cC sC) →
    Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC) →
    NonobtuseTriangle ((0, 0) : Point) B C →
    sqDistance ((0, 0) : Point) B < 2 →
    sqDistance ((0, 0) : Point) C < 2 →
    sqDistance B C < 2 →
    originCentralCrossing B cB sB →
    (1 : ℝ) / 2 ≤ B.1 →
    0 ≤ B.2 →
    ((∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.1) ∨
      (∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2)) →
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C

/--
Right-side residual after the low crossing-center case has been discharged.

The second square lies beyond the right side of the normalized central square,
and the first central-crossing center is in the upper half of the central
support box.
-/
def UpperRightCentralCrossingRightSideHighBranch : Prop :=
  ∀ {B C : Point} {cB sB cC sC : ℝ},
    cB ^ 2 + sB ^ 2 = 1 →
    cC ^ 2 + sC ^ 2 = 1 →
    Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare B cB sB) →
    Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare C cC sC) →
    Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC) →
    NonobtuseTriangle ((0, 0) : Point) B C →
    sqDistance ((0, 0) : Point) B < 2 →
    sqDistance ((0, 0) : Point) C < 2 →
    sqDistance B C < 2 →
    originCentralCrossing B cB sB →
    (1 : ℝ) / 2 ≤ B.1 →
    (1 : ℝ) / 2 ≤ B.2 →
    (∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.1) →
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C

/--
Above-side residual for the upper-right central-crossing representative.
-/
def UpperRightCentralCrossingAboveSideBranch : Prop :=
  ∀ {B C : Point} {cB sB cC sC : ℝ},
    cB ^ 2 + sB ^ 2 = 1 →
    cC ^ 2 + sC ^ 2 = 1 →
    Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare B cB sB) →
    Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare C cC sC) →
    Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC) →
    NonobtuseTriangle ((0, 0) : Point) B C →
    sqDistance ((0, 0) : Point) B < 2 →
    sqDistance ((0, 0) : Point) C < 2 →
    sqDistance B C < 2 →
    originCentralCrossing B cB sB →
    (1 : ℝ) / 2 ≤ B.1 →
    0 ≤ B.2 →
    (∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.2) →
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C

/--
Double-central-crossing part of the residual upper-right branch.

Both outside squares cross the support box of the normalized central square;
the first crossing square is in the upper-right representative.
-/
def UpperRightDoubleCentralCrossingBranch : Prop :=
  ∀ {B C : Point} {cB sB cC sC : ℝ},
    cB ^ 2 + sB ^ 2 = 1 →
    cC ^ 2 + sC ^ 2 = 1 →
    Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare B cB sB) →
    Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare C cC sC) →
    Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC) →
    NonobtuseTriangle ((0, 0) : Point) B C →
    sqDistance ((0, 0) : Point) B < 2 →
    sqDistance ((0, 0) : Point) C < 2 →
    sqDistance B C < 2 →
    originCentralCrossing B cB sB →
    (1 : ℝ) / 2 ≤ B.1 →
    0 ≤ B.2 →
    originCentralCrossing C cC sC →
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C

/--
Remaining double-central-crossing branch after removing the southwest
second-center quadrant.
-/
def UpperRightDoubleCentralCrossingNonSouthwestBranch : Prop :=
  ∀ {B C : Point} {cB sB cC sC : ℝ},
    cB ^ 2 + sB ^ 2 = 1 →
    cC ^ 2 + sC ^ 2 = 1 →
    Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare B cB sB) →
    Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare C cC sC) →
    Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC) →
    NonobtuseTriangle ((0, 0) : Point) B C →
    sqDistance ((0, 0) : Point) B < 2 →
    sqDistance ((0, 0) : Point) C < 2 →
    sqDistance B C < 2 →
    originCentralCrossing B cB sB →
    (1 : ℝ) / 2 ≤ B.1 →
    0 ≤ B.2 →
    originCentralCrossing C cC sC →
    ¬ (C.1 ≤ 0 ∧ C.2 ≤ 0) →
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C

/--
Remaining double-central-crossing branch after also removing the low-right-band
second-center subcase.

The removed case has the first crossing center below the horizontal midline and
the second center in the right central horizontal band.  The inscribed-disk
strengthening then puts both centers at `x >= 1`, so the same-side-right
determinant estimate applies.
-/
def UpperRightDoubleCentralCrossingNoLowRightBandBranch : Prop :=
  ∀ {B C : Point} {cB sB cC sC : ℝ},
    cB ^ 2 + sB ^ 2 = 1 →
    cC ^ 2 + sC ^ 2 = 1 →
    Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare B cB sB) →
    Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare C cC sC) →
    Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC) →
    NonobtuseTriangle ((0, 0) : Point) B C →
    sqDistance ((0, 0) : Point) B < 2 →
    sqDistance ((0, 0) : Point) C < 2 →
    sqDistance B C < 2 →
    originCentralCrossing B cB sB →
    (1 : ℝ) / 2 ≤ B.1 →
    0 ≤ B.2 →
    originCentralCrossing C cC sC →
    ¬ (C.1 ≤ 0 ∧ C.2 ≤ 0) →
    ¬ (B.2 < (1 : ℝ) / 2 ∧ (1 : ℝ) / 2 ≤ C.1 ∧
      |C.2| < (1 : ℝ) / 2) →
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C

private lemma nonneg_orientation_supportTerm_southeast_bound
    {A B c s : ℝ}
    (_hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hc0 : 0 ≤ c) (_hs0 : 0 ≤ s)
    (hcircle : c ^ 2 + s ^ 2 = 1) :
    A * (c + s) ≤ B + |A * c - B * s| + (A * s + B * c) := by
  have hc_le_one : c ≤ 1 := by
    nlinarith [sq_nonneg s, sq_nonneg (1 - c)]
  have hs_le_one : s ≤ 1 := by
    nlinarith [sq_nonneg c, sq_nonneg (1 - s)]
  by_cases hcase : B * s ≤ A * c
  · have habs : |A * c - B * s| = A * c - B * s := by
      rw [abs_of_nonneg]
      linarith
    rw [habs]
    nlinarith [mul_nonneg hB0 (by linarith : 0 ≤ 1 + c - s)]
  · have hlt : A * c < B * s := lt_of_not_ge hcase
    have habs : |A * c - B * s| = B * s - A * c := by
      rw [abs_of_neg (sub_neg.mpr hlt)]
      ring
    rw [habs]
    have hs_le_one_add_c : s ≤ 1 + c := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hs_le_one_add_c hB0, hlt]

private lemma nonneg_orientation_supportTerm_northwest_bound
    {A B c s : ℝ}
    (hA0 : 0 ≤ A) (_hB0 : 0 ≤ B)
    (_hc0 : 0 ≤ c) (hs0 : 0 ≤ s)
    (hcircle : c ^ 2 + s ^ 2 = 1) :
    B * (c + s) - 2 * A ≤ |B * s - A * c| + (A * s + B * c) := by
  have hc_le_one : c ≤ 1 := by
    nlinarith [sq_nonneg s, sq_nonneg (1 - c)]
  by_cases hcase : A * c ≤ B * s
  · have habs : |B * s - A * c| = B * s - A * c := by
      rw [abs_of_nonneg]
      linarith
    rw [habs]
    nlinarith [mul_nonneg hA0 (by linarith : 0 ≤ 2 + s - c)]
  · have hlt : B * s < A * c := lt_of_not_ge hcase
    have habs : |B * s - A * c| = A * c - B * s := by
      rw [abs_of_neg (sub_neg.mpr hlt)]
      ring
    rw [habs]
    have htwo_c_le : 2 * c ≤ 2 + c + s := by linarith
    nlinarith [mul_le_mul_of_nonneg_left htwo_c_le hA0, hlt]

private lemma nonneg_orientation_halfWidth_southeast_box_le
    {a b c s : ℝ}
    (ha0 : 0 ≤ a) (hb0 : b ≤ 0)
    (hc0 : 0 ≤ c) (hs0 : 0 ≤ s)
    (hcircle : c ^ 2 + s ^ 2 = 1) :
    a * ((1 : ℝ) + c + s) / 2 ≤
      (|a| + |b|) / 2 + (|a * c + b * s| + |-(a * s) + b * c|) / 2 := by
  have hB0 : 0 ≤ -b := by linarith
  have hraw :=
    nonneg_orientation_supportTerm_southeast_bound
      (A := a) (B := -b) (c := c) (s := s)
      ha0 hB0 hc0 hs0 hcircle
  have hterm₂_nonneg : 0 ≤ a * s + (-b) * c := by positivity
  have hsupport :
      |a * c + b * s| + |-(a * s) + b * c| =
        |a * c - (-b) * s| + (a * s + (-b) * c) := by
    have h₁ : a * c + b * s = a * c - (-b) * s := by ring
    have h₂ : -(a * s) + b * c = -(a * s + (-b) * c) := by ring
    rw [h₁, h₂, abs_neg, abs_of_nonneg hterm₂_nonneg]
  rw [hsupport, abs_of_nonneg ha0, abs_of_nonpos hb0]
  nlinarith [hraw]

private lemma nonneg_orientation_halfWidth_northwest_box_le
    {a b c s : ℝ}
    (ha0 : a ≤ 0) (hb0 : 0 ≤ b)
    (hc0 : 0 ≤ c) (hs0 : 0 ≤ s)
    (hcircle : c ^ 2 + s ^ 2 = 1) :
    a / 2 + b * ((1 : ℝ) + c + s) / 2 ≤
      (|a| + |b|) / 2 + (|a * c + b * s| + |-(a * s) + b * c|) / 2 := by
  have hA0 : 0 ≤ -a := by linarith
  have hraw :=
    nonneg_orientation_supportTerm_northwest_bound
      (A := -a) (B := b) (c := c) (s := s)
      hA0 hb0 hc0 hs0 hcircle
  have hterm₂_nonneg : 0 ≤ (-a) * s + b * c := by positivity
  have hsupport :
      |a * c + b * s| + |-(a * s) + b * c| =
        |b * s - (-a) * c| + ((-a) * s + b * c) := by
    have h₁ : a * c + b * s = b * s - (-a) * c := by ring
    have h₂ : -(a * s) + b * c = (-a) * s + b * c := by ring
    rw [h₁, h₂, abs_of_nonneg hterm₂_nonneg]
  rw [hsupport, abs_of_nonpos ha0, abs_of_nonneg hb0]
  nlinarith [hraw]

/--
The scalar center constraints carried by the upper-right central-crossing
representative.

The crossing center lies in the compact annulus forced by disjointness from the
central square and by the compact branch, lies in the strict central-crossing
support box, and can overhang the right and upper sides of the central square
only by the displayed rotated half-width.
-/
lemma upperRightCentralCrossing_center_constraints
    {B : Point} {cB sB : ℝ}
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hOB : Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare B cB sB))
    (hBsmall : sqDistance ((0, 0) : Point) B < 2)
    (hBcross : originCentralCrossing B cB sB)
    (hB_right : (1 : ℝ) / 2 ≤ B.1)
    (hB_upper : 0 ≤ B.2) :
    1 ≤ B.1 ^ 2 + B.2 ^ 2 ∧
      B.1 ^ 2 + B.2 ^ 2 < 2 ∧
      (1 : ℝ) / 2 ≤ B.1 ∧
      0 ≤ B.2 ∧
      B.1 < ((1 : ℝ) + |cB| + |sB|) / 2 ∧
      -(((1 : ℝ) + |cB| + |sB|) / 2) < B.1 ∧
      B.2 < ((1 : ℝ) + |cB| + |sB|) / 2 ∧
      -(((1 : ℝ) + |cB| + |sB|) / 2) < B.2 ∧
      2 * B.1 - 1 < |cB| + |sB| ∧
      2 * B.2 - 1 < |cB| + |sB| := by
  have hOBge_coord : 1 ≤ B.1 ^ 2 + B.2 ^ 2 := by
    have hdist :
        1 ≤ ((B.1 - (0 : ℝ)) ^ 2 + (B.2 - (0 : ℝ)) ^ 2) :=
      center_sq_distance_ge_one_of_disjoint_openUnitSquare
        (p := ((0, 0) : Point)) (q := B)
        (c₁ := 1) (s₁ := 0) (c₂ := cB) (s₂ := sB)
        (by norm_num) hcircleB hOB
    simpa using hdist
  have hBsmall_coord : B.1 ^ 2 + B.2 ^ 2 < 2 := by
    simpa [sqDistance] using hBsmall
  have hbox := (originCentralCrossing_iff_center_inside_support_box hcircleB).1 hBcross
  have hover_x : 2 * B.1 - 1 < |cB| + |sB| := by
    nlinarith [hbox.1]
  have hover_y : 2 * B.2 - 1 < |cB| + |sB| := by
    nlinarith [hbox.2.2.1]
  exact ⟨hOBge_coord, hBsmall_coord, hB_right, hB_upper,
    hbox.1, hbox.2.1, hbox.2.2.1, hbox.2.2.2, hover_x, hover_y⟩

/--
In the upper-right central-crossing representative, any unit separating
support direction between the normalized central square and the crossing square
must point northeast.

This is a formal contact-geometry consequence of central crossing: southeast
or northwest separators would put the center beyond one of the sharp support
thresholds, while southwest separators point away from the upper-right center.
-/
lemma upperRightCentralCrossing_unitSeparator_northeast
    {B : Point} {cB sB a b : ℝ}
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hBcross : originCentralCrossing B cB sB)
    (hB_right : (1 : ℝ) / 2 ≤ B.1)
    (hB_upper : 0 ≤ B.2)
    (hunit : a ^ 2 + b ^ 2 = 1)
    (hsep :
      (|a| + |b|) / 2
          + (|a * cB + b * sB| + |-(a * sB) + b * cB|) / 2
        ≤ a * B.1 + b * B.2) :
    0 < a ∧ 0 < b := by
  obtain ⟨c, s, hc0, hs0, hcircle, hsum, hwidth_eq⟩ :=
    exists_nonneg_orientation_halfWidth_eq cB sB hcircleB
  have hbox := (originCentralCrossing_iff_center_inside_support_box hcircleB).1 hBcross
  have hx_box : B.1 < ((1 : ℝ) + c + s) / 2 := by
    nlinarith [hbox.1, hsum]
  have hy_box : B.2 < ((1 : ℝ) + c + s) / 2 := by
    nlinarith [hbox.2.2.1, hsum]
  have hsep' :
      (|a| + |b|) / 2
          + (|a * c + b * s| + |-(a * s) + b * c|) / 2
        ≤ a * B.1 + b * B.2 := by
    simpa [hwidth_eq a b] using hsep
  have hleft_pos :
      0 <
        (|a| + |b|) / 2
          + (|a * c + b * s| + |-(a * s) + b * c|) / 2 := by
    have hcentral : 0 ≤ (|a| + |b|) / 2 := by positivity
    have hsupport :
        0 < (|a * c + b * s| + |-(a * s) + b * c|) / 2 :=
      linearFunctional_halfWidth_pos_of_unitDirection hunit hcircle
    positivity
  constructor
  · by_contra hnot_a
    have ha0 : a ≤ 0 := le_of_not_gt hnot_a
    by_cases hb0 : b ≤ 0
    · have hrhs_nonpos : a * B.1 + b * B.2 ≤ 0 := by
        have hax : a * B.1 ≤ a * ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonpos_left hB_right ha0
        have hay : a * ((1 : ℝ) / 2) ≤ 0 := by nlinarith
        have hby : b * B.2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb0 hB_upper
        linarith
      have hleft_le_nonpos :
          (|a| + |b|) / 2
              + (|a * c + b * s| + |-(a * s) + b * c|) / 2 ≤ 0 :=
        le_trans hsep' hrhs_nonpos
      linarith
    · have hbpos : 0 < b := lt_of_not_ge hb0
      have hbox_le :
          a / 2 + b * ((1 : ℝ) + c + s) / 2 ≤
            (|a| + |b|) / 2
              + (|a * c + b * s| + |-(a * s) + b * c|) / 2 :=
        nonneg_orientation_halfWidth_northwest_box_le
          ha0 (le_of_lt hbpos) hc0 hs0 hcircle
      have hrhs_lt :
          a * B.1 + b * B.2 <
            a / 2 + b * ((1 : ℝ) + c + s) / 2 := by
        have hax : a * B.1 ≤ a * ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonpos_left hB_right ha0
        have hby : b * B.2 < b * (((1 : ℝ) + c + s) / 2) :=
          mul_lt_mul_of_pos_left hy_box hbpos
        nlinarith
      linarith
  · by_contra hnot_b
    have hb0 : b ≤ 0 := le_of_not_gt hnot_b
    by_cases hapos : 0 < a
    · have ha0 : 0 ≤ a := le_of_lt hapos
      have hbox_le :
          a * ((1 : ℝ) + c + s) / 2 ≤
            (|a| + |b|) / 2
              + (|a * c + b * s| + |-(a * s) + b * c|) / 2 :=
        nonneg_orientation_halfWidth_southeast_box_le
          ha0 hb0 hc0 hs0 hcircle
      have hrhs_lt :
          a * B.1 + b * B.2 < a * ((1 : ℝ) + c + s) / 2 := by
        have hax : a * B.1 < a * (((1 : ℝ) + c + s) / 2) :=
          mul_lt_mul_of_pos_left hx_box hapos
        have hby : b * B.2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb0 hB_upper
        nlinarith
      linarith
    · have ha_nonpos : a ≤ 0 := le_of_not_gt hapos
      have hrhs_nonpos : a * B.1 + b * B.2 ≤ 0 := by
        have hax : a * B.1 ≤ a * ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonpos_left hB_right ha_nonpos
        have hay : a * ((1 : ℝ) / 2) ≤ 0 := by nlinarith
        have hby : b * B.2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb0 hB_upper
        linarith
      have hleft_le_nonpos :
          (|a| + |b|) / 2
              + (|a * c + b * s| + |-(a * s) + b * c|) / 2 ≤ 0 :=
        le_trans hsep' hrhs_nonpos
      linarith

/--
Disjointness from the normalized central square supplies a northeast unit
support separator for the upper-right central-crossing representative.
-/
theorem exists_northeast_unitSeparator_of_upperRightCentralCrossing
    {B : Point} {cB sB : ℝ}
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hOB : Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare B cB sB))
    (hBcross : originCentralCrossing B cB sB)
    (hB_right : (1 : ℝ) / 2 ≤ B.1)
    (hB_upper : 0 ≤ B.2) :
    ∃ a b : ℝ,
      a ^ 2 + b ^ 2 = 1 ∧
      (|a| + |b|) / 2
          + (|a * cB + b * sB| + |-(a * sB) + b * cB|) / 2
        ≤ a * B.1 + b * B.2 ∧
      0 < a ∧ 0 < b := by
  obtain ⟨a, b, hunit, hsep⟩ :=
    exists_unitDirection_halfWidth_sum_le_center_projection_of_disjoint_openUnitSquare
      (p := ((0, 0) : Point)) (q := B)
      (c₁ := 1) (s₁ := 0) (c₂ := cB) (s₂ := sB)
      (by norm_num) hcircleB hOB
  have hsep' :
      (|a| + |b|) / 2
          + (|a * cB + b * sB| + |-(a * sB) + b * cB|) / 2
        ≤ a * B.1 + b * B.2 := by
    simpa using hsep
  exact ⟨a, b, hunit, hsep',
    upperRightCentralCrossing_unitSeparator_northeast
      hcircleB hBcross hB_right hB_upper hunit hsep'⟩

/--
First-quadrant central-crossing separator direction.

If the crossing center lies in the closed first quadrant, then disjointness from
the normalized central square forces it outside the central open square in
either the right or upper coordinate.  The right case is the upper-right
representative above; the upper case follows by swapping coordinates.
-/
lemma originCentralCrossing_unitSeparator_northeast_of_nonneg
    {B : Point} {cB sB a b : ℝ}
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hBcross : originCentralCrossing B cB sB)
    (hBoutside :
      (1 : ℝ) / 2 ≤ B.1 ∨ B.1 ≤ -(1 : ℝ) / 2 ∨
        (1 : ℝ) / 2 ≤ B.2 ∨ B.2 ≤ -(1 : ℝ) / 2)
    (hB_x_nonneg : 0 ≤ B.1)
    (hB_y_nonneg : 0 ≤ B.2)
    (hunit : a ^ 2 + b ^ 2 = 1)
    (hsep :
      (|a| + |b|) / 2
          + (|a * cB + b * sB| + |-(a * sB) + b * cB|) / 2
        ≤ a * B.1 + b * B.2) :
    0 < a ∧ 0 < b := by
  rcases hBoutside with hright | hleft | habove | hbelow
  · exact upperRightCentralCrossing_unitSeparator_northeast
      hcircleB hBcross hright hB_y_nonneg hunit hsep
  · exfalso
    linarith
  · let B' : Point := swapCoords B
    have hcircleB' : sB ^ 2 + cB ^ 2 = 1 := by nlinarith [hcircleB]
    have hBcross' : originCentralCrossing B' sB cB := by
      simpa [B'] using originCentralCrossing_swapCoords hcircleB hBcross
    have hunit' : b ^ 2 + a ^ 2 = 1 := by nlinarith [hunit]
    have hsep' :
        (|b| + |a|) / 2
            + (|b * sB + a * cB| + |-(b * cB) + a * sB|) / 2
          ≤ b * B'.1 + a * B'.2 := by
      have hleft_eq :
          (|b| + |a|) / 2
              + (|b * sB + a * cB| + |-(b * cB) + a * sB|) / 2 =
            (|a| + |b|) / 2
              + (|a * cB + b * sB| + |-(a * sB) + b * cB|) / 2 := by
        have h₁ : b * sB + a * cB = a * cB + b * sB := by ring
        have h₂ : -(b * cB) + a * sB = - (-(a * sB) + b * cB) := by ring
        rw [h₁, h₂, abs_neg]
        ring
      have hrhs_eq : b * B'.1 + a * B'.2 = a * B.1 + b * B.2 := by
        dsimp [B', swapCoords]
        ring
      rwa [hleft_eq, hrhs_eq]
    have hsigns :=
      upperRightCentralCrossing_unitSeparator_northeast
        (B := B') (cB := sB) (sB := cB) (a := b) (b := a)
        hcircleB' hBcross' habove hB_x_nonneg hunit' hsep'
    exact ⟨hsigns.2, hsigns.1⟩
  · exfalso
    linarith

/--
Disjointness supplies a northeast unit support separator for any
central-crossing square whose center lies in the closed first quadrant.
-/
theorem exists_northeast_unitSeparator_of_originCentralCrossing_nonneg
    {B : Point} {cB sB : ℝ}
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hOB : Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare B cB sB))
    (hBcross : originCentralCrossing B cB sB)
    (hB_x_nonneg : 0 ≤ B.1)
    (hB_y_nonneg : 0 ≤ B.2) :
    ∃ a b : ℝ,
      a ^ 2 + b ^ 2 = 1 ∧
      (|a| + |b|) / 2
          + (|a * cB + b * sB| + |-(a * sB) + b * cB|) / 2
        ≤ a * B.1 + b * B.2 ∧
      0 < a ∧ 0 < b := by
  obtain ⟨a, b, hunit, hsep⟩ :=
    exists_unitDirection_halfWidth_sum_le_center_projection_of_disjoint_openUnitSquare
      (p := ((0, 0) : Point)) (q := B)
      (c₁ := 1) (s₁ := 0) (c₂ := cB) (s₂ := sB)
      (by norm_num) hcircleB hOB
  have hsep' :
      (|a| + |b|) / 2
          + (|a * cB + b * sB| + |-(a * sB) + b * cB|) / 2
        ≤ a * B.1 + b * B.2 := by
    simpa using hsep
  exact ⟨a, b, hunit, hsep',
    originCentralCrossing_unitSeparator_northeast_of_nonneg
      hcircleB hBcross (center_four_cases_of_disjoint_origin hOB)
      hB_x_nonneg hB_y_nonneg hunit hsep'⟩

/--
Second-quadrant central-crossing separator direction.

This is the first-quadrant direction reflected in the vertical axis.
-/
lemma originCentralCrossing_unitSeparator_northwest_of_nonpos_nonneg
    {B : Point} {cB sB a b : ℝ}
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hBcross : originCentralCrossing B cB sB)
    (hBoutside :
      (1 : ℝ) / 2 ≤ B.1 ∨ B.1 ≤ -(1 : ℝ) / 2 ∨
        (1 : ℝ) / 2 ≤ B.2 ∨ B.2 ≤ -(1 : ℝ) / 2)
    (hB_x_nonpos : B.1 ≤ 0)
    (hB_y_nonneg : 0 ≤ B.2)
    (hunit : a ^ 2 + b ^ 2 = 1)
    (hsep :
      (|a| + |b|) / 2
          + (|a * cB + b * sB| + |-(a * sB) + b * cB|) / 2
        ≤ a * B.1 + b * B.2) :
    a < 0 ∧ 0 < b := by
  let B' : Point := ((-B.1, B.2) : Point)
  have hcircleB' : cB ^ 2 + (-sB) ^ 2 = 1 := by
    nlinarith [hcircleB]
  have hBcross' : originCentralCrossing B' cB (-sB) := by
    simpa [B'] using originCentralCrossing_reflectFirst hcircleB hBcross
  have houtside' :
      (1 : ℝ) / 2 ≤ B'.1 ∨ B'.1 ≤ -(1 : ℝ) / 2 ∨
        (1 : ℝ) / 2 ≤ B'.2 ∨ B'.2 ≤ -(1 : ℝ) / 2 := by
    rcases hBoutside with hright | hleft | habove | hbelow
    · right
      left
      dsimp [B']
      linarith
    · left
      dsimp [B']
      linarith
    · right
      right
      left
      simpa [B'] using habove
    · right
      right
      right
      simpa [B'] using hbelow
  have hunit' : (-a) ^ 2 + b ^ 2 = 1 := by
    nlinarith [hunit]
  have hsep' :
      (|-a| + |b|) / 2
          + (|(-a) * cB + b * (-sB)| + |-((-a) * (-sB)) + b * cB|) / 2
        ≤ (-a) * B'.1 + b * B'.2 := by
    have hleft_eq :
        (|-a| + |b|) / 2
            + (|(-a) * cB + b * (-sB)| + |-((-a) * (-sB)) + b * cB|) / 2 =
          (|a| + |b|) / 2
            + (|a * cB + b * sB| + |-(a * sB) + b * cB|) / 2 := by
      have h₁ : (-a) * cB + b * (-sB) = -(a * cB + b * sB) := by
        ring
      have h₂ : -((-a) * (-sB)) + b * cB = -(a * sB) + b * cB := by
        ring
      rw [h₁, h₂, abs_neg, abs_neg]
    have hrhs_eq : (-a) * B'.1 + b * B'.2 = a * B.1 + b * B.2 := by
      dsimp [B']
      ring
    rwa [hleft_eq, hrhs_eq]
  have hsigns :=
    originCentralCrossing_unitSeparator_northeast_of_nonneg
      (B := B') (cB := cB) (sB := -sB) (a := -a) (b := b)
      hcircleB' hBcross' houtside'
      (by dsimp [B']; linarith) (by simpa [B'] using hB_y_nonneg)
      hunit' hsep'
  exact ⟨by linarith [hsigns.1], hsigns.2⟩

/--
Disjointness supplies a northwest unit support separator for any
central-crossing square whose center lies in the closed second quadrant.
-/
theorem exists_northwest_unitSeparator_of_originCentralCrossing_nonpos_nonneg
    {B : Point} {cB sB : ℝ}
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hOB : Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare B cB sB))
    (hBcross : originCentralCrossing B cB sB)
    (hB_x_nonpos : B.1 ≤ 0)
    (hB_y_nonneg : 0 ≤ B.2) :
    ∃ a b : ℝ,
      a ^ 2 + b ^ 2 = 1 ∧
      (|a| + |b|) / 2
          + (|a * cB + b * sB| + |-(a * sB) + b * cB|) / 2
        ≤ a * B.1 + b * B.2 ∧
      a < 0 ∧ 0 < b := by
  obtain ⟨a, b, hunit, hsep⟩ :=
    exists_unitDirection_halfWidth_sum_le_center_projection_of_disjoint_openUnitSquare
      (p := ((0, 0) : Point)) (q := B)
      (c₁ := 1) (s₁ := 0) (c₂ := cB) (s₂ := sB)
      (by norm_num) hcircleB hOB
  have hsep' :
      (|a| + |b|) / 2
          + (|a * cB + b * sB| + |-(a * sB) + b * cB|) / 2
        ≤ a * B.1 + b * B.2 := by
    simpa using hsep
  exact ⟨a, b, hunit, hsep',
    originCentralCrossing_unitSeparator_northwest_of_nonpos_nonneg
      hcircleB hBcross (center_four_cases_of_disjoint_origin hOB)
      hB_x_nonpos hB_y_nonneg hunit hsep'⟩

/--
Fourth-quadrant central-crossing separator direction.

This is the first-quadrant direction reflected in the horizontal axis.
-/
lemma originCentralCrossing_unitSeparator_southeast_of_nonneg_nonpos
    {B : Point} {cB sB a b : ℝ}
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hBcross : originCentralCrossing B cB sB)
    (hBoutside :
      (1 : ℝ) / 2 ≤ B.1 ∨ B.1 ≤ -(1 : ℝ) / 2 ∨
        (1 : ℝ) / 2 ≤ B.2 ∨ B.2 ≤ -(1 : ℝ) / 2)
    (hB_x_nonneg : 0 ≤ B.1)
    (hB_y_nonpos : B.2 ≤ 0)
    (hunit : a ^ 2 + b ^ 2 = 1)
    (hsep :
      (|a| + |b|) / 2
          + (|a * cB + b * sB| + |-(a * sB) + b * cB|) / 2
        ≤ a * B.1 + b * B.2) :
    0 < a ∧ b < 0 := by
  let B' : Point := ((B.1, -B.2) : Point)
  have hcircleB' : cB ^ 2 + (-sB) ^ 2 = 1 := by
    nlinarith [hcircleB]
  have hBcross' : originCentralCrossing B' cB (-sB) := by
    simpa [B'] using originCentralCrossing_reflectSecond hcircleB hBcross
  have houtside' :
      (1 : ℝ) / 2 ≤ B'.1 ∨ B'.1 ≤ -(1 : ℝ) / 2 ∨
        (1 : ℝ) / 2 ≤ B'.2 ∨ B'.2 ≤ -(1 : ℝ) / 2 := by
    rcases hBoutside with hright | hleft | habove | hbelow
    · left
      simpa [B'] using hright
    · right
      left
      simpa [B'] using hleft
    · right
      right
      right
      dsimp [B']
      linarith
    · right
      right
      left
      dsimp [B']
      linarith
  have hunit' : a ^ 2 + (-b) ^ 2 = 1 := by
    nlinarith [hunit]
  have hsep' :
      (|a| + |-b|) / 2
          + (|a * cB + (-b) * (-sB)| + |-(a * (-sB)) + (-b) * cB|) / 2
        ≤ a * B'.1 + (-b) * B'.2 := by
    have hleft_eq :
        (|a| + |-b|) / 2
            + (|a * cB + (-b) * (-sB)| + |-(a * (-sB)) + (-b) * cB|) / 2 =
          (|a| + |b|) / 2
            + (|a * cB + b * sB| + |-(a * sB) + b * cB|) / 2 := by
      have h₁ : a * cB + (-b) * (-sB) = a * cB + b * sB := by
        ring
      have h₂ : -(a * (-sB)) + (-b) * cB = - (-(a * sB) + b * cB) := by
        ring
      rw [h₁, h₂, abs_neg, abs_neg]
    have hrhs_eq : a * B'.1 + (-b) * B'.2 = a * B.1 + b * B.2 := by
      dsimp [B']
      ring
    rwa [hleft_eq, hrhs_eq]
  have hsigns :=
    originCentralCrossing_unitSeparator_northeast_of_nonneg
      (B := B') (cB := cB) (sB := -sB) (a := a) (b := -b)
      hcircleB' hBcross' houtside'
      (by simpa [B'] using hB_x_nonneg) (by dsimp [B']; linarith)
      hunit' hsep'
  exact ⟨hsigns.1, by linarith [hsigns.2]⟩

/--
Disjointness supplies a southeast unit support separator for any
central-crossing square whose center lies in the closed fourth quadrant.
-/
theorem exists_southeast_unitSeparator_of_originCentralCrossing_nonneg_nonpos
    {B : Point} {cB sB : ℝ}
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hOB : Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare B cB sB))
    (hBcross : originCentralCrossing B cB sB)
    (hB_x_nonneg : 0 ≤ B.1)
    (hB_y_nonpos : B.2 ≤ 0) :
    ∃ a b : ℝ,
      a ^ 2 + b ^ 2 = 1 ∧
      (|a| + |b|) / 2
          + (|a * cB + b * sB| + |-(a * sB) + b * cB|) / 2
        ≤ a * B.1 + b * B.2 ∧
      0 < a ∧ b < 0 := by
  obtain ⟨a, b, hunit, hsep⟩ :=
    exists_unitDirection_halfWidth_sum_le_center_projection_of_disjoint_openUnitSquare
      (p := ((0, 0) : Point)) (q := B)
      (c₁ := 1) (s₁ := 0) (c₂ := cB) (s₂ := sB)
      (by norm_num) hcircleB hOB
  have hsep' :
      (|a| + |b|) / 2
          + (|a * cB + b * sB| + |-(a * sB) + b * cB|) / 2
        ≤ a * B.1 + b * B.2 := by
    simpa using hsep
  exact ⟨a, b, hunit, hsep',
    originCentralCrossing_unitSeparator_southeast_of_nonneg_nonpos
      hcircleB hBcross (center_four_cases_of_disjoint_origin hOB)
      hB_x_nonneg hB_y_nonpos hunit hsep'⟩

/--
Third-quadrant central-crossing separator direction.

This is the fourth-quadrant direction reflected in the vertical axis.
-/
lemma originCentralCrossing_unitSeparator_southwest_of_nonpos_nonpos
    {B : Point} {cB sB a b : ℝ}
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hBcross : originCentralCrossing B cB sB)
    (hBoutside :
      (1 : ℝ) / 2 ≤ B.1 ∨ B.1 ≤ -(1 : ℝ) / 2 ∨
        (1 : ℝ) / 2 ≤ B.2 ∨ B.2 ≤ -(1 : ℝ) / 2)
    (hB_x_nonpos : B.1 ≤ 0)
    (hB_y_nonpos : B.2 ≤ 0)
    (hunit : a ^ 2 + b ^ 2 = 1)
    (hsep :
      (|a| + |b|) / 2
          + (|a * cB + b * sB| + |-(a * sB) + b * cB|) / 2
        ≤ a * B.1 + b * B.2) :
    a < 0 ∧ b < 0 := by
  let B' : Point := ((-B.1, B.2) : Point)
  have hcircleB' : cB ^ 2 + (-sB) ^ 2 = 1 := by
    nlinarith [hcircleB]
  have hBcross' : originCentralCrossing B' cB (-sB) := by
    simpa [B'] using originCentralCrossing_reflectFirst hcircleB hBcross
  have houtside' :
      (1 : ℝ) / 2 ≤ B'.1 ∨ B'.1 ≤ -(1 : ℝ) / 2 ∨
        (1 : ℝ) / 2 ≤ B'.2 ∨ B'.2 ≤ -(1 : ℝ) / 2 := by
    rcases hBoutside with hright | hleft | habove | hbelow
    · right
      left
      dsimp [B']
      linarith
    · left
      dsimp [B']
      linarith
    · right
      right
      left
      simpa [B'] using habove
    · right
      right
      right
      simpa [B'] using hbelow
  have hunit' : (-a) ^ 2 + b ^ 2 = 1 := by
    nlinarith [hunit]
  have hsep' :
      (|-a| + |b|) / 2
          + (|(-a) * cB + b * (-sB)| + |-((-a) * (-sB)) + b * cB|) / 2
        ≤ (-a) * B'.1 + b * B'.2 := by
    have hleft_eq :
        (|-a| + |b|) / 2
            + (|(-a) * cB + b * (-sB)| + |-((-a) * (-sB)) + b * cB|) / 2 =
          (|a| + |b|) / 2
            + (|a * cB + b * sB| + |-(a * sB) + b * cB|) / 2 := by
      have h₁ : (-a) * cB + b * (-sB) = -(a * cB + b * sB) := by
        ring
      have h₂ : -((-a) * (-sB)) + b * cB = -(a * sB) + b * cB := by
        ring
      rw [h₁, h₂, abs_neg, abs_neg]
    have hrhs_eq : (-a) * B'.1 + b * B'.2 = a * B.1 + b * B.2 := by
      dsimp [B']
      ring
    rwa [hleft_eq, hrhs_eq]
  have hsigns :=
    originCentralCrossing_unitSeparator_southeast_of_nonneg_nonpos
      (B := B') (cB := cB) (sB := -sB) (a := -a) (b := b)
      hcircleB' hBcross' houtside'
      (by dsimp [B']; linarith) (by simpa [B'] using hB_y_nonpos)
      hunit' hsep'
  exact ⟨by linarith [hsigns.1], hsigns.2⟩

/--
Disjointness supplies a southwest unit support separator for any
central-crossing square whose center lies in the closed third quadrant.
-/
theorem exists_southwest_unitSeparator_of_originCentralCrossing_nonpos_nonpos
    {B : Point} {cB sB : ℝ}
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hOB : Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare B cB sB))
    (hBcross : originCentralCrossing B cB sB)
    (hB_x_nonpos : B.1 ≤ 0)
    (hB_y_nonpos : B.2 ≤ 0) :
    ∃ a b : ℝ,
      a ^ 2 + b ^ 2 = 1 ∧
      (|a| + |b|) / 2
          + (|a * cB + b * sB| + |-(a * sB) + b * cB|) / 2
        ≤ a * B.1 + b * B.2 ∧
      a < 0 ∧ b < 0 := by
  obtain ⟨a, b, hunit, hsep⟩ :=
    exists_unitDirection_halfWidth_sum_le_center_projection_of_disjoint_openUnitSquare
      (p := ((0, 0) : Point)) (q := B)
      (c₁ := 1) (s₁ := 0) (c₂ := cB) (s₂ := sB)
      (by norm_num) hcircleB hOB
  have hsep' :
      (|a| + |b|) / 2
          + (|a * cB + b * sB| + |-(a * sB) + b * cB|) / 2
        ≤ a * B.1 + b * B.2 := by
    simpa using hsep
  exact ⟨a, b, hunit, hsep',
    originCentralCrossing_unitSeparator_southwest_of_nonpos_nonpos
      hcircleB hBcross (center_four_cases_of_disjoint_origin hOB)
      hB_x_nonpos hB_y_nonpos hunit hsep'⟩

private lemma upperRight_center_det_ge_one_of_left
    {x y u v : ℝ}
    (hBnorm : 1 ≤ x ^ 2 + y ^ 2)
    (hx : (1 : ℝ) / 2 ≤ x)
    (hy : 0 ≤ y)
    (hu : u ≤ -1)
    (hdot : 0 ≤ x * u + y * v) :
    1 ≤ x * v - y * u := by
  have hxpos : 0 < x := by linarith
  by_cases hy_zero : y = 0
  · subst y
    nlinarith
  have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy_zero)
  have hxu_le_negx : x * u ≤ -x := by
    have h := mul_le_mul_of_nonneg_left hu (le_of_lt hxpos)
    nlinarith
  have hx_le_yv : x ≤ y * v := by
    nlinarith
  have hx2_le_xyv : x ^ 2 ≤ x * (y * v) := by
    have h := mul_le_mul_of_nonneg_left hx_le_yv (le_of_lt hxpos)
    simpa [pow_two] using h
  have hy2_le_negy2u : y ^ 2 ≤ -(y ^ 2 * u) := by
    have hy2_nonneg : 0 ≤ y ^ 2 := sq_nonneg y
    have h := mul_le_mul_of_nonneg_left hu hy2_nonneg
    nlinarith
  have hnorm_le_y_det : x ^ 2 + y ^ 2 ≤ y * (x * v - y * u) := by
    nlinarith
  have hy_le_norm : y ≤ x ^ 2 + y ^ 2 := by
    by_cases hy_le_one : y ≤ 1
    · linarith
    · have hy_ge_one : 1 ≤ y := le_of_lt (lt_of_not_ge hy_le_one)
      nlinarith [sq_nonneg x]
  have hy_le_y_det : y ≤ y * (x * v - y * u) := le_trans hy_le_norm hnorm_le_y_det
  have hy_mul_one : y * 1 ≤ y * (x * v - y * u) := by
    simpa using hy_le_y_det
  exact le_of_mul_le_mul_left hy_mul_one hypos

private lemma upperRight_center_neg_det_ge_one_of_below
    {x y u v : ℝ}
    (hBnorm : 1 ≤ x ^ 2 + y ^ 2)
    (hx : (1 : ℝ) / 2 ≤ x)
    (hy : 0 ≤ y)
    (hv : v ≤ -1)
    (hdot : 0 ≤ x * u + y * v) :
    1 ≤ y * u - x * v := by
  have hxpos : 0 < x := by linarith
  have hyv_le_negy : y * v ≤ -y := by
    have h := mul_le_mul_of_nonneg_left hv hy
    nlinarith
  have hy_le_xu : y ≤ x * u := by
    nlinarith
  have hy2_le_xyu : y ^ 2 ≤ x * (y * u) := by
    have h := mul_le_mul_of_nonneg_left hy_le_xu hy
    nlinarith
  have hx2_le_negx2v : x ^ 2 ≤ -(x ^ 2 * v) := by
    have hx2_nonneg : 0 ≤ x ^ 2 := sq_nonneg x
    have h := mul_le_mul_of_nonneg_left hv hx2_nonneg
    nlinarith
  have hnorm_le_x_det : x ^ 2 + y ^ 2 ≤ x * (y * u - x * v) := by
    nlinarith
  have hx_le_norm : x ≤ x ^ 2 + y ^ 2 := by
    by_cases hx_le_one : x ≤ 1
    · linarith
    · have hx_ge_one : 1 ≤ x := le_of_lt (lt_of_not_ge hx_le_one)
      nlinarith [sq_nonneg y]
  have hx_le_x_det : x ≤ x * (y * u - x * v) := le_trans hx_le_norm hnorm_le_x_det
  have hx_mul_one : x * 1 ≤ x * (y * u - x * v) := by
    simpa using hx_le_x_det
  exact le_of_mul_le_mul_left hx_mul_one hxpos

private lemma upperRight_center_abs_det_ge_one_of_southwest
    {x y u v : ℝ}
    (hBnorm : 1 ≤ x ^ 2 + y ^ 2)
    (hx : (1 : ℝ) / 2 ≤ x)
    (hy : 0 ≤ y)
    (hCnorm : 1 ≤ u ^ 2 + v ^ 2)
    (hu : u ≤ 0)
    (hv : v ≤ 0)
    (hdot : 0 ≤ x * u + y * v) :
    1 ≤ |x * v - y * u| := by
  have hxpos : 0 < x := by linarith
  have hxu_nonpos : x * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hxpos) hu
  have hyv_nonpos : y * v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hy hv
  have hsum_nonpos : x * u + y * v ≤ 0 := by linarith
  have hsum_zero : x * u + y * v = 0 := le_antisymm hsum_nonpos hdot
  have hxu_zero : x * u = 0 := by linarith
  have hyv_zero : y * v = 0 := by linarith
  have hu_zero : u = 0 := by
    exact (mul_eq_zero.mp hxu_zero).resolve_left (ne_of_gt hxpos)
  subst u
  have hy_zero : y = 0 := by
    by_contra hy_ne
    have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy_ne)
    have hv_zero : v = 0 :=
      (mul_eq_zero.mp hyv_zero).resolve_left (ne_of_gt hypos)
    subst v
    nlinarith
  subst y
  have hx_ge_one : 1 ≤ x := by nlinarith
  have hv_le_neg_one : v ≤ -1 := by
    by_contra hv_not
    have hneg : -1 < v := lt_of_not_ge hv_not
    nlinarith
  have hdet_nonpos : x * v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hv
  have hdet_eq : x * v - 0 * 0 = x * v := by ring
  rw [hdet_eq, abs_of_nonpos hdet_nonpos]
  nlinarith

/--
Upper-right center branch when the second outside square is side-supported on
the left.

This is a scalar determinant consequence of the compact annulus for `B` and
non-obtuseness at the origin; it does not use a new contact assumption.
-/
lemma upperRight_center_triangleArea_ge_half_of_openUnitSquare_left
    {B C : Point} {cB sB cC sC : ℝ}
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hOB : Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare B cB sB))
    (hC_left :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → z.1 ≤ -(1 : ℝ) / 2)
    (hB_right : (1 : ℝ) / 2 ≤ B.1)
    (hB_upper : 0 ≤ B.2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  have hBnorm : 1 ≤ B.1 ^ 2 + B.2 ^ 2 := by
    have hdist :
        1 ≤ ((B.1 - (0 : ℝ)) ^ 2 + (B.2 - (0 : ℝ)) ^ 2) :=
      center_sq_distance_ge_one_of_disjoint_openUnitSquare
        (p := ((0, 0) : Point)) (q := B)
        (c₁ := 1) (s₁ := 0) (c₂ := cB) (s₂ := sB)
        (by norm_num) hcircleB hOB
    simpa using hdist
  have hC_left_center : C.1 ≤ -1 :=
    center_firstCoord_le_neg_one_of_openUnitSquare_left_of_axisAligned
      (q := C) (c := cC) (s := sC) hcircleC hC_left
  have hdotcoord : 0 ≤ B.1 * C.1 + B.2 * C.2 := by
    simpa [dotAt] using hdot
  have hdet :
      1 ≤ B.1 * C.2 - B.2 * C.1 :=
    upperRight_center_det_ge_one_of_left
      hBnorm hB_right hB_upper hC_left_center hdotcoord
  unfold triangleArea twiceTriangleArea signedTwiceTriangleArea
  have hdet_nonneg : 0 ≤ B.1 * C.2 - B.2 * C.1 := by linarith
  simp only [sub_zero]
  rw [abs_of_nonneg hdet_nonneg]
  norm_num
  linarith

/--
Upper-right center branch when the second outside square is side-supported
below the normalized central square.

This is the reflected scalar companion to the left-side case.
-/
lemma upperRight_center_triangleArea_ge_half_of_openUnitSquare_below
    {B C : Point} {cB sB cC sC : ℝ}
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hOB : Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare B cB sB))
    (hC_below :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → z.2 ≤ -(1 : ℝ) / 2)
    (hB_right : (1 : ℝ) / 2 ≤ B.1)
    (hB_upper : 0 ≤ B.2)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  have hBnorm : 1 ≤ B.1 ^ 2 + B.2 ^ 2 := by
    have hdist :
        1 ≤ ((B.1 - (0 : ℝ)) ^ 2 + (B.2 - (0 : ℝ)) ^ 2) :=
      center_sq_distance_ge_one_of_disjoint_openUnitSquare
        (p := ((0, 0) : Point)) (q := B)
        (c₁ := 1) (s₁ := 0) (c₂ := cB) (s₂ := sB)
        (by norm_num) hcircleB hOB
    simpa using hdist
  have hC_below_center : C.2 ≤ -1 :=
    center_secondCoord_le_neg_one_of_openUnitSquare_below_of_axisAligned
      (q := C) (c := cC) (s := sC) hcircleC hC_below
  have hdotcoord : 0 ≤ B.1 * C.1 + B.2 * C.2 := by
    simpa [dotAt] using hdot
  have hnegdet :
      1 ≤ B.2 * C.1 - B.1 * C.2 :=
    upperRight_center_neg_det_ge_one_of_below
      hBnorm hB_right hB_upper hC_below_center hdotcoord
  unfold triangleArea twiceTriangleArea signedTwiceTriangleArea
  have hdet_nonpos : B.1 * C.2 - B.2 * C.1 ≤ 0 := by linarith
  simp only [sub_zero]
  rw [abs_of_nonpos hdet_nonpos]
  norm_num
  linarith

/--
Upper-right center branch when the second center lies in the southwest closed
quadrant.

This is a genuine double-central-crossing subcase: it uses only the two annular
center-distance lower bounds and non-obtuseness at the origin.  No side-support
hypothesis on the second square is needed.
-/
lemma upperRight_center_triangleArea_ge_half_of_southwest_center
    {B C : Point} {cB sB cC sC : ℝ}
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hOB : Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare B cB sB))
    (hOC : Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare C cC sC))
    (hB_right : (1 : ℝ) / 2 ≤ B.1)
    (hB_upper : 0 ≤ B.2)
    (hC_left : C.1 ≤ 0)
    (hC_below : C.2 ≤ 0)
    (hdot : 0 ≤ dotAt ((0, 0) : Point) B C) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  have hBnorm : 1 ≤ B.1 ^ 2 + B.2 ^ 2 := by
    have hdist :
        1 ≤ ((B.1 - (0 : ℝ)) ^ 2 + (B.2 - (0 : ℝ)) ^ 2) :=
      center_sq_distance_ge_one_of_disjoint_openUnitSquare
        (p := ((0, 0) : Point)) (q := B)
        (c₁ := 1) (s₁ := 0) (c₂ := cB) (s₂ := sB)
        (by norm_num) hcircleB hOB
    simpa using hdist
  have hCnorm : 1 ≤ C.1 ^ 2 + C.2 ^ 2 := by
    have hdist :
        1 ≤ ((C.1 - (0 : ℝ)) ^ 2 + (C.2 - (0 : ℝ)) ^ 2) :=
      center_sq_distance_ge_one_of_disjoint_openUnitSquare
        (p := ((0, 0) : Point)) (q := C)
        (c₁ := 1) (s₁ := 0) (c₂ := cC) (s₂ := sC)
        (by norm_num) hcircleC hOC
    simpa using hdist
  have hdotcoord : 0 ≤ B.1 * C.1 + B.2 * C.2 := by
    simpa [dotAt] using hdot
  have hdet_abs :
      1 ≤ |B.1 * C.2 - B.2 * C.1| :=
    upperRight_center_abs_det_ge_one_of_southwest
      hBnorm hB_right hB_upper hCnorm hC_left hC_below hdotcoord
  unfold triangleArea twiceTriangleArea signedTwiceTriangleArea
  simp only [sub_zero]
  norm_num
  linarith

/--
Upper-right center branch when the second outside square is side-supported on
the right and the crossing center is still below the horizontal midline of the
central square.

The inscribed disk in the crossing square forces its center at least one unit
to the right, so the checked same-side-right determinant estimate applies.
-/
lemma upperRight_center_triangleArea_ge_half_of_openUnitSquare_right_low_center
    {B C : Point} {cB sB cC sC : ℝ}
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hOB : Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare B cB sB))
    (hBC : Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC))
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hB_right : (1 : ℝ) / 2 ≤ B.1)
    (hB_upper : 0 ≤ B.2)
    (hB_low : B.2 < (1 : ℝ) / 2)
    (hC_right :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → (1 : ℝ) / 2 ≤ z.1) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  have hB_abs_y : |B.2| < (1 : ℝ) / 2 := by
    rw [abs_of_nonneg hB_upper]
    exact hB_low
  have hBx : 1 ≤ B.1 :=
    center_firstCoord_ge_one_of_disjoint_origin_right_of_abs_second_lt_half
      hcircleB hOB hB_right hB_abs_y
  have hCx : 1 ≤ C.1 :=
    center_firstCoord_ge_one_of_openUnitSquare_right_of_axisAligned
      (q := C) (c := cC) (s := sC) hcircleC hC_right
  have hBCge : 1 ≤ sqDistance B C := by
    simpa [sqDistance] using
      center_sq_distance_ge_one_of_disjoint_openUnitSquare hcircleB hcircleC hBC
  exact sameSideRight_triangleArea_ge_half hBx hCx hBCge
    hnonobtuse.2.1 hnonobtuse.2.2

/--
Double-central-crossing low-right-band subcase.

If the first upper-right crossing center is still below height `1 / 2` and the
second center lies in the right central horizontal band, the inscribed-disk
strengthening puts both centers at `x >= 1`.  The same-side-right determinant
estimate then gives the area bound without using side support for either
outside square.
-/
lemma upperRight_center_triangleArea_ge_half_of_double_low_right_band
    {B C : Point} {cB sB cC sC : ℝ}
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hOB : Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare B cB sB))
    (hOC : Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare C cC sC))
    (hBC : Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC))
    (hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C)
    (hB_right : (1 : ℝ) / 2 ≤ B.1)
    (hB_upper : 0 ≤ B.2)
    (hB_low : B.2 < (1 : ℝ) / 2)
    (hC_right : (1 : ℝ) / 2 ≤ C.1)
    (hC_abs_y : |C.2| < (1 : ℝ) / 2) :
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C := by
  have hB_abs_y : |B.2| < (1 : ℝ) / 2 := by
    rw [abs_of_nonneg hB_upper]
    exact hB_low
  have hBx : 1 ≤ B.1 :=
    center_firstCoord_ge_one_of_disjoint_origin_right_of_abs_second_lt_half
      hcircleB hOB hB_right hB_abs_y
  have hCx : 1 ≤ C.1 :=
    center_firstCoord_ge_one_of_disjoint_origin_right_of_abs_second_lt_half
      hcircleC hOC hC_right hC_abs_y
  have hBCge : 1 ≤ sqDistance B C := by
    simpa [sqDistance] using
      center_sq_distance_ge_one_of_disjoint_openUnitSquare hcircleB hcircleC hBC
  exact sameSideRight_triangleArea_ge_half hBx hCx hBCge
    hnonobtuse.2.1 hnonobtuse.2.2

/--
The narrower remaining upper-right branch proves the original upper-right
representative branch.

The proof first discharges the already checked cases where the second outside
square is side-supported on the left or below; only the complement is passed to
`UpperRightCentralCrossingRemainingBranch`.
-/
theorem upperRightCentralCrossingCompactBranch_of_remaining
    (hremaining : UpperRightCentralCrossingRemainingBranch) :
    UpperRightCentralCrossingCompactBranch := by
  intro B C cB sB cC sC hcircleB hcircleC hOB hOC hBC hnonobtuse
    hBsmall hCsmall hBCsmall hBcross hB_right hB_upper
  by_cases hC_left :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → z.1 ≤ -(1 : ℝ) / 2
  · exact upperRight_center_triangleArea_ge_half_of_openUnitSquare_left
      hcircleB hcircleC hOB hC_left hB_right hB_upper hnonobtuse.1
  by_cases hC_below :
      ∀ {z : Point}, z ∈ openUnitSquare C cC sC → z.2 ≤ -(1 : ℝ) / 2
  · exact upperRight_center_triangleArea_ge_half_of_openUnitSquare_below
      hcircleB hcircleC hOB hC_below hB_right hB_upper hnonobtuse.1
  exact hremaining hcircleB hcircleC hOB hOC hBC hnonobtuse
    hBsmall hCsmall hBCsmall hBcross hB_right hB_upper hC_left hC_below

/--
The high-right and above-side residual branches prove the older right/above
side-supported residual branch.

If the second square is right-supported but the crossing center has
`B.2 < 1 / 2`, the inscribed-disk strengthening puts `B.1 >= 1`, and the
same-side-right determinant estimate closes the case.
-/
theorem upperRightCentralCrossingRightAboveSideBranch_of_rightHigh_or_above
    (hrightHigh : UpperRightCentralCrossingRightSideHighBranch)
    (habove : UpperRightCentralCrossingAboveSideBranch) :
    UpperRightCentralCrossingRightAboveSideBranch := by
  intro B C cB sB cC sC hcircleB hcircleC hOB hOC hBC hnonobtuse
    hBsmall hCsmall hBCsmall hBcross hB_right hB_upper hCside
  rcases hCside with hC_right | hC_above
  · by_cases hB_high : (1 : ℝ) / 2 ≤ B.2
    · exact hrightHigh hcircleB hcircleC hOB hOC hBC hnonobtuse
        hBsmall hCsmall hBCsmall hBcross hB_right hB_high hC_right
    · exact upperRight_center_triangleArea_ge_half_of_openUnitSquare_right_low_center
        hcircleB hcircleC hOB hBC hnonobtuse hB_right hB_upper
        (lt_of_not_ge hB_high) hC_right
  · exact habove hcircleB hcircleC hOB hOC hBC hnonobtuse
      hBsmall hCsmall hBCsmall hBcross hB_right hB_upper hC_above

/--
The narrowed residual upper-right branch splits into the remaining
side-supported placements for the second square, and the double-central-crossing
case.
-/
theorem upperRightCentralCrossingRemainingBranch_of_rightAboveSide_or_doubleCrossing
    (hside : UpperRightCentralCrossingRightAboveSideBranch)
    (hdouble : UpperRightDoubleCentralCrossingBranch) :
    UpperRightCentralCrossingRemainingBranch := by
  intro B C cB sB cC sC hcircleB hcircleC hOB hOC hBC hnonobtuse
    hBsmall hCsmall hBCsmall hBcross hB_right hB_upper hC_not_left hC_not_below
  by_cases hCside : originSideSupported C cC sC
  · rcases hCside with hC_right | hCside
    · exact hside hcircleB hcircleC hOB hOC hBC hnonobtuse
        hBsmall hCsmall hBCsmall hBcross hB_right hB_upper (Or.inl hC_right)
    · rcases hCside with hC_left | hCside
      · exact False.elim (hC_not_left hC_left)
      · rcases hCside with hC_above | hC_below
        · exact hside hcircleB hcircleC hOB hOC hBC hnonobtuse
            hBsmall hCsmall hBCsmall hBcross hB_right hB_upper (Or.inr hC_above)
        · exact False.elim (hC_not_below hC_below)
  · exact hdouble hcircleB hcircleC hOB hOC hBC hnonobtuse
      hBsmall hCsmall hBCsmall hBcross hB_right hB_upper hCside

/--
The right/above side-supported and double-central-crossing residual branches
prove the original upper-right representative branch.
-/
theorem upperRightCentralCrossingCompactBranch_of_rightAboveSide_or_doubleCrossing
    (hside : UpperRightCentralCrossingRightAboveSideBranch)
    (hdouble : UpperRightDoubleCentralCrossingBranch) :
    UpperRightCentralCrossingCompactBranch :=
  upperRightCentralCrossingCompactBranch_of_remaining
    (upperRightCentralCrossingRemainingBranch_of_rightAboveSide_or_doubleCrossing
      hside hdouble)

/--
The non-southwest double-crossing branch proves the full double-crossing
branch: the southwest second-center quadrant is already a checked determinant
estimate.
-/
theorem upperRightDoubleCentralCrossingBranch_of_nonSouthwest
    (hnonSouthwest : UpperRightDoubleCentralCrossingNonSouthwestBranch) :
    UpperRightDoubleCentralCrossingBranch := by
  intro B C cB sB cC sC hcircleB hcircleC hOB hOC hBC hnonobtuse
    hBsmall hCsmall hBCsmall hBcross hB_right hB_upper hCcross
  by_cases hC_southwest : C.1 ≤ 0 ∧ C.2 ≤ 0
  · exact upperRight_center_triangleArea_ge_half_of_southwest_center
      hcircleB hcircleC hOB hOC hB_right hB_upper
      hC_southwest.1 hC_southwest.2 hnonobtuse.1
  · exact hnonSouthwest hcircleB hcircleC hOB hOC hBC hnonobtuse
      hBsmall hCsmall hBCsmall hBcross hB_right hB_upper hCcross hC_southwest

/--
The no-low-right-band double-crossing residual proves the non-southwest
double-crossing branch.
-/
theorem upperRightDoubleCentralCrossingNonSouthwestBranch_of_noLowRightBand
    (hnoLowRight : UpperRightDoubleCentralCrossingNoLowRightBandBranch) :
    UpperRightDoubleCentralCrossingNonSouthwestBranch := by
  intro B C cB sB cC sC hcircleB hcircleC hOB hOC hBC hnonobtuse
    hBsmall hCsmall hBCsmall hBcross hB_right hB_upper hCcross hC_not_southwest
  by_cases hlowRight :
      B.2 < (1 : ℝ) / 2 ∧ (1 : ℝ) / 2 ≤ C.1 ∧ |C.2| < (1 : ℝ) / 2
  · exact upperRight_center_triangleArea_ge_half_of_double_low_right_band
      hcircleB hcircleC hOB hOC hBC hnonobtuse hB_right hB_upper
      hlowRight.1 hlowRight.2.1 hlowRight.2.2
  · exact hnoLowRight hcircleB hcircleC hOB hOC hBC hnonobtuse
      hBsmall hCsmall hBCsmall hBcross hB_right hB_upper hCcross
      hC_not_southwest hlowRight

/--
The right/above side-supported residual branch and the non-southwest
double-crossing branch prove the original upper-right representative branch.
-/
theorem upperRightCentralCrossingCompactBranch_of_rightAboveSide_or_nonSouthwestDoubleCrossing
    (hside : UpperRightCentralCrossingRightAboveSideBranch)
    (hnonSouthwest : UpperRightDoubleCentralCrossingNonSouthwestBranch) :
    UpperRightCentralCrossingCompactBranch :=
  upperRightCentralCrossingCompactBranch_of_rightAboveSide_or_doubleCrossing
    hside (upperRightDoubleCentralCrossingBranch_of_nonSouthwest hnonSouthwest)

/--
The high-right, above-side, and non-southwest double-crossing residual branches
prove the original upper-right representative branch.
-/
theorem upperRightCentralCrossingCompactBranch_of_rightHigh_or_above_or_nonSouthwestDoubleCrossing
    (hrightHigh : UpperRightCentralCrossingRightSideHighBranch)
    (habove : UpperRightCentralCrossingAboveSideBranch)
    (hnonSouthwest : UpperRightDoubleCentralCrossingNonSouthwestBranch) :
    UpperRightCentralCrossingCompactBranch :=
  upperRightCentralCrossingCompactBranch_of_rightAboveSide_or_nonSouthwestDoubleCrossing
    (upperRightCentralCrossingRightAboveSideBranch_of_rightHigh_or_above
      hrightHigh habove)
    hnonSouthwest

/--
The high-right, above-side, and no-low-right-band double-crossing residual
branches prove the original upper-right representative branch.
-/
theorem upperRightCentralCrossingCompactBranch_of_rightHigh_or_above_or_noLowRightBandDoubleCrossing
    (hrightHigh : UpperRightCentralCrossingRightSideHighBranch)
    (habove : UpperRightCentralCrossingAboveSideBranch)
    (hnoLowRight : UpperRightDoubleCentralCrossingNoLowRightBandBranch) :
    UpperRightCentralCrossingCompactBranch :=
  upperRightCentralCrossingCompactBranch_of_rightHigh_or_above_or_nonSouthwestDoubleCrossing
    hrightHigh habove
    (upperRightDoubleCentralCrossingNonSouthwestBranch_of_noLowRightBand
      hnoLowRight)

/--
Representative right-half-plane central-crossing branch.

By reflection, coordinate swap, and interchange of the two outside squares,
this is enough to prove the named central-crossing branch below.  It keeps only
the case where the first outside square is central-crossing and its center lies
on or to the right of the vertical center line of the normalized central square.
-/
def RightCentralCrossingCompactBranch : Prop :=
  ∀ {B C : Point} {cB sB cC sC : ℝ},
    cB ^ 2 + sB ^ 2 = 1 →
    cC ^ 2 + sC ^ 2 = 1 →
    Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare B cB sB) →
    Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare C cC sC) →
    Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC) →
    NonobtuseTriangle ((0, 0) : Point) B C →
    sqDistance ((0, 0) : Point) B < 2 →
    sqDistance ((0, 0) : Point) C < 2 →
    sqDistance B C < 2 →
    originCentralCrossing B cB sB →
    (1 : ℝ) / 2 ≤ B.1 →
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C

/--
First-square central-crossing branch.

This removes the disjunction over the two outside squares in
`CentralCrossingCompactBranch`.  The remaining symmetry reduction below shows
that the right-half-plane representative is enough for this branch.
-/
def FirstCentralCrossingCompactBranch : Prop :=
  ∀ {B C : Point} {cB sB cC sC : ℝ},
    cB ^ 2 + sB ^ 2 = 1 →
    cC ^ 2 + sC ^ 2 = 1 →
    Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare B cB sB) →
    Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare C cC sC) →
    Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC) →
    NonobtuseTriangle ((0, 0) : Point) B C →
    sqDistance ((0, 0) : Point) B < 2 →
    sqDistance ((0, 0) : Point) C < 2 →
    sqDistance B C < 2 →
    originCentralCrossing B cB sB →
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C

/--
The named remaining normalized central-crossing branch.

The existing side-supported theorem covers the case where both outside squares
lie beyond supporting sides of the normalized central square.  This proposition
therefore asks only for the complementary compact branch: at least one outside
square crosses the central support box in the precise sense of
`originCentralCrossing`.
-/
def CentralCrossingCompactBranch : Prop :=
  ∀ {B C : Point} {cB sB cC sC : ℝ},
    cB ^ 2 + sB ^ 2 = 1 →
    cC ^ 2 + sC ^ 2 = 1 →
    Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare B cB sB) →
    Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
      (openUnitSquare C cC sC) →
    Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC) →
    NonobtuseTriangle ((0, 0) : Point) B C →
    sqDistance ((0, 0) : Point) B < 2 →
    sqDistance ((0, 0) : Point) C < 2 →
    sqDistance B C < 2 →
    (originCentralCrossing B cB sB ∨ originCentralCrossing C cC sC) →
    (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B C

/--
The upper-right representative proves the right-half-plane representative.

If the crossing center has negative second coordinate, reflect the whole
normalized configuration across the horizontal axis; all compact hypotheses,
central crossing, and triangle area are preserved.
-/
theorem rightCentralCrossingCompactBranch_of_upperRightCentralCrossingCompactBranch
    (hupper : UpperRightCentralCrossingCompactBranch) :
    RightCentralCrossingCompactBranch := by
  intro B C cB sB cC sC hcircleB hcircleC hOB hOC hBC hnonobtuse
    hBsmall hCsmall hBCsmall hBcross hB_right
  by_cases hB_upper : 0 ≤ B.2
  · exact hupper hcircleB hcircleC hOB hOC hBC hnonobtuse
      hBsmall hCsmall hBCsmall hBcross hB_right hB_upper
  · let B' : Point := ((B.1, -B.2) : Point)
    let C' : Point := ((C.1, -C.2) : Point)
    have hcircleB' : cB ^ 2 + (-sB) ^ 2 = 1 := by
      nlinarith [hcircleB]
    have hcircleC' : cC ^ 2 + (-sC) ^ 2 = 1 := by
      nlinarith [hcircleC]
    have hOB' :
        Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
          (openUnitSquare B' cB (-sB)) := by
      simpa [B'] using disjoint_origin_reflectSecond_openUnitSquare
        (P := B) (c := cB) (s := sB) hOB
    have hOC' :
        Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
          (openUnitSquare C' cC (-sC)) := by
      simpa [C'] using disjoint_origin_reflectSecond_openUnitSquare
        (P := C) (c := cC) (s := sC) hOC
    have hBC' :
        Disjoint (openUnitSquare B' cB (-sB))
          (openUnitSquare C' cC (-sC)) := by
      simpa [B', C'] using disjoint_reflectSecond_openUnitSquare
        (B := B) (C := C) (cB := cB) (sB := sB) (cC := cC) (sC := sC) hBC
    have hnonobtuse' : NonobtuseTriangle ((0, 0) : Point) B' C' := by
      simpa [B', C'] using NonobtuseTriangle_reflectSecondCoord_origin hnonobtuse
    have hBsmall' : sqDistance ((0, 0) : Point) B' < 2 := by
      simpa [B', sqDistance_reflectSecond_origin B] using hBsmall
    have hCsmall' : sqDistance ((0, 0) : Point) C' < 2 := by
      simpa [C', sqDistance_reflectSecond_origin C] using hCsmall
    have hBCsmall' : sqDistance B' C' < 2 := by
      simpa [B', C', sqDistance_reflectSecond B C] using hBCsmall
    have hBcross' : originCentralCrossing B' cB (-sB) := by
      simpa [B'] using originCentralCrossing_reflectSecond hcircleB hBcross
    have hB'_right : (1 : ℝ) / 2 ≤ B'.1 := by
      simpa [B'] using hB_right
    have hB'_upper : 0 ≤ B'.2 := by
      dsimp [B']
      linarith [lt_of_not_ge hB_upper]
    have harea' :
        (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
      hupper hcircleB' hcircleC' hOB' hOC' hBC' hnonobtuse'
        hBsmall' hCsmall' hBCsmall' hBcross' hB'_right hB'_upper
    simpa [B', C', triangleArea_reflectSecondCoord_origin B C] using harea'

/--
The right-half-plane representative proves the first-square central-crossing
branch.

Disjointness from the normalized central square puts the crossing center in one
of the four coordinate half-planes.  Reflection in a coordinate axis and
coordinate swap reduce the three non-right cases to the right case.
-/
theorem firstCentralCrossingCompactBranch_of_rightCentralCrossingCompactBranch
    (hright : RightCentralCrossingCompactBranch) :
    FirstCentralCrossingCompactBranch := by
  intro B C cB sB cC sC hcircleB hcircleC hOB hOC hBC hnonobtuse
    hBsmall hCsmall hBCsmall hBcross
  have hcases :=
    center_four_cases_of_disjoint_origin (q := B) (c := cB) (s := sB) hOB
  rcases hcases with hB_right | hcases
  · exact hright hcircleB hcircleC hOB hOC hBC hnonobtuse
      hBsmall hCsmall hBCsmall hBcross hB_right
  rcases hcases with hB_left | hcases
  · let B' : Point := ((-B.1, B.2) : Point)
    let C' : Point := ((-C.1, C.2) : Point)
    have hcircleB' : cB ^ 2 + (-sB) ^ 2 = 1 := by
      nlinarith [hcircleB]
    have hcircleC' : cC ^ 2 + (-sC) ^ 2 = 1 := by
      nlinarith [hcircleC]
    have hOB' :
        Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
          (openUnitSquare B' cB (-sB)) := by
      simpa [B'] using disjoint_origin_reflectFirst_openUnitSquare
        (P := B) (c := cB) (s := sB) hOB
    have hOC' :
        Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
          (openUnitSquare C' cC (-sC)) := by
      simpa [C'] using disjoint_origin_reflectFirst_openUnitSquare
        (P := C) (c := cC) (s := sC) hOC
    have hBC' :
        Disjoint (openUnitSquare B' cB (-sB))
          (openUnitSquare C' cC (-sC)) := by
      simpa [B', C'] using disjoint_reflectFirst_openUnitSquare
        (B := B) (C := C) (cB := cB) (sB := sB) (cC := cC) (sC := sC) hBC
    have hnonobtuse' : NonobtuseTriangle ((0, 0) : Point) B' C' := by
      simpa [B', C'] using NonobtuseTriangle_reflectFirstCoord_origin hnonobtuse
    have hBsmall' : sqDistance ((0, 0) : Point) B' < 2 := by
      simpa [B', sqDistance_reflectFirst_origin B] using hBsmall
    have hCsmall' : sqDistance ((0, 0) : Point) C' < 2 := by
      simpa [C', sqDistance_reflectFirst_origin C] using hCsmall
    have hBCsmall' : sqDistance B' C' < 2 := by
      simpa [B', C', sqDistance_reflectFirst B C] using hBCsmall
    have hBcross' : originCentralCrossing B' cB (-sB) := by
      simpa [B'] using originCentralCrossing_reflectFirst hcircleB hBcross
    have hB'_right : (1 : ℝ) / 2 ≤ B'.1 := by
      dsimp [B']
      linarith
    have harea' :
        (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
      hright hcircleB' hcircleC' hOB' hOC' hBC' hnonobtuse'
        hBsmall' hCsmall' hBCsmall' hBcross' hB'_right
    simpa [B', C', triangleArea_reflectFirstCoord_origin B C] using harea'
  rcases hcases with hB_above | hB_below
  · let B' : Point := swapCoords B
    let C' : Point := swapCoords C
    have hcircleB' : sB ^ 2 + cB ^ 2 = 1 := by
      nlinarith [hcircleB]
    have hcircleC' : sC ^ 2 + cC ^ 2 = 1 := by
      nlinarith [hcircleC]
    have hOB' :
        Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
          (openUnitSquare B' sB cB) := by
      simpa [B'] using disjoint_origin_swapCoords_openUnitSquare
        (P := B) (c := cB) (s := sB) hOB
    have hOC' :
        Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
          (openUnitSquare C' sC cC) := by
      simpa [C'] using disjoint_origin_swapCoords_openUnitSquare
        (P := C) (c := cC) (s := sC) hOC
    have hBC' :
        Disjoint (openUnitSquare B' sB cB)
          (openUnitSquare C' sC cC) := by
      simpa [B', C'] using disjoint_swapCoords_openUnitSquare
        (B := B) (C := C) (cB := cB) (sB := sB) (cC := cC) (sC := sC) hBC
    have hnonobtuse' : NonobtuseTriangle ((0, 0) : Point) B' C' := by
      simpa [B', C'] using NonobtuseTriangle_swapCoords_origin hnonobtuse
    have hBsmall' : sqDistance ((0, 0) : Point) B' < 2 := by
      simpa [B', sqDistance_swapCoords_origin B] using hBsmall
    have hCsmall' : sqDistance ((0, 0) : Point) C' < 2 := by
      simpa [C', sqDistance_swapCoords_origin C] using hCsmall
    have hBCsmall' : sqDistance B' C' < 2 := by
      simpa [B', C', sqDistance_swapCoords B C] using hBCsmall
    have hBcross' : originCentralCrossing B' sB cB := by
      simpa [B'] using originCentralCrossing_swapCoords hcircleB hBcross
    have hB'_right : (1 : ℝ) / 2 ≤ B'.1 := by
      dsimp [B']
      exact hB_above
    have harea' :
        (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
      hright hcircleB' hcircleC' hOB' hOC' hBC' hnonobtuse'
        hBsmall' hCsmall' hBCsmall' hBcross' hB'_right
    simpa [B', C', triangleArea_swapCoords_origin B C] using harea'
  · let B₁ : Point := ((B.1, -B.2) : Point)
    let C₁ : Point := ((C.1, -C.2) : Point)
    let B' : Point := swapCoords B₁
    let C' : Point := swapCoords C₁
    have hcircleB₁ : cB ^ 2 + (-sB) ^ 2 = 1 := by
      nlinarith [hcircleB]
    have hcircleC₁ : cC ^ 2 + (-sC) ^ 2 = 1 := by
      nlinarith [hcircleC]
    have hcircleB' : (-sB) ^ 2 + cB ^ 2 = 1 := by
      nlinarith [hcircleB]
    have hcircleC' : (-sC) ^ 2 + cC ^ 2 = 1 := by
      nlinarith [hcircleC]
    have hOB₁ :
        Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
          (openUnitSquare B₁ cB (-sB)) := by
      simpa [B₁] using disjoint_origin_reflectSecond_openUnitSquare
        (P := B) (c := cB) (s := sB) hOB
    have hOC₁ :
        Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
          (openUnitSquare C₁ cC (-sC)) := by
      simpa [C₁] using disjoint_origin_reflectSecond_openUnitSquare
        (P := C) (c := cC) (s := sC) hOC
    have hBC₁ :
        Disjoint (openUnitSquare B₁ cB (-sB))
          (openUnitSquare C₁ cC (-sC)) := by
      simpa [B₁, C₁] using disjoint_reflectSecond_openUnitSquare
        (B := B) (C := C) (cB := cB) (sB := sB) (cC := cC) (sC := sC) hBC
    have hOB' :
        Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
          (openUnitSquare B' (-sB) cB) := by
      simpa [B'] using disjoint_origin_swapCoords_openUnitSquare
        (P := B₁) (c := cB) (s := -sB) hOB₁
    have hOC' :
        Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
          (openUnitSquare C' (-sC) cC) := by
      simpa [C'] using disjoint_origin_swapCoords_openUnitSquare
        (P := C₁) (c := cC) (s := -sC) hOC₁
    have hBC' :
        Disjoint (openUnitSquare B' (-sB) cB)
          (openUnitSquare C' (-sC) cC) := by
      simpa [B', C'] using disjoint_swapCoords_openUnitSquare
        (B := B₁) (C := C₁) (cB := cB) (sB := -sB) (cC := cC) (sC := -sC) hBC₁
    have hnonobtuse₁ : NonobtuseTriangle ((0, 0) : Point) B₁ C₁ := by
      simpa [B₁, C₁] using NonobtuseTriangle_reflectSecondCoord_origin hnonobtuse
    have hnonobtuse' : NonobtuseTriangle ((0, 0) : Point) B' C' := by
      simpa [B', C'] using NonobtuseTriangle_swapCoords_origin hnonobtuse₁
    have hBsmall₁ : sqDistance ((0, 0) : Point) B₁ < 2 := by
      simpa [B₁, sqDistance_reflectSecond_origin B] using hBsmall
    have hCsmall₁ : sqDistance ((0, 0) : Point) C₁ < 2 := by
      simpa [C₁, sqDistance_reflectSecond_origin C] using hCsmall
    have hBCsmall₁ : sqDistance B₁ C₁ < 2 := by
      simpa [B₁, C₁, sqDistance_reflectSecond B C] using hBCsmall
    have hBsmall' : sqDistance ((0, 0) : Point) B' < 2 := by
      simpa [B', sqDistance_swapCoords_origin B₁] using hBsmall₁
    have hCsmall' : sqDistance ((0, 0) : Point) C' < 2 := by
      simpa [C', sqDistance_swapCoords_origin C₁] using hCsmall₁
    have hBCsmall' : sqDistance B' C' < 2 := by
      simpa [B', C', sqDistance_swapCoords B₁ C₁] using hBCsmall₁
    have hBcross₁ : originCentralCrossing B₁ cB (-sB) := by
      simpa [B₁] using originCentralCrossing_reflectSecond hcircleB hBcross
    have hBcross' : originCentralCrossing B' (-sB) cB := by
      simpa [B'] using originCentralCrossing_swapCoords hcircleB₁ hBcross₁
    have hB'_right : (1 : ℝ) / 2 ≤ B'.1 := by
      dsimp [B', B₁, swapCoords]
      linarith
    have harea' :
        (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
      hright hcircleB' hcircleC' hOB' hOC' hBC' hnonobtuse'
        hBsmall' hCsmall' hBCsmall' hBcross' hB'_right
    have harea₁ :
        (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B₁ C₁ := by
      simpa [B', C', triangleArea_swapCoords_origin B₁ C₁] using harea'
    simpa [B₁, C₁, triangleArea_reflectSecondCoord_origin B C] using harea₁

/--
The first-square central-crossing branch proves the disjunctive named branch;
if the second square is the crossing one, swap the two outside squares.
-/
theorem centralCrossingCompactBranch_of_firstCentralCrossingCompactBranch
    (hfirst : FirstCentralCrossingCompactBranch) :
    CentralCrossingCompactBranch := by
  intro B C cB sB cC sC hcircleB hcircleC hOB hOC hBC hnonobtuse
    hBsmall hCsmall hBCsmall hcross
  rcases hcross with hBcross | hCcross
  · exact hfirst hcircleB hcircleC hOB hOC hBC hnonobtuse
      hBsmall hCsmall hBCsmall hBcross
  · have hBCsmall_sym : sqDistance C B < 2 := by
      simpa [sqDistance_comm] using hBCsmall
    have harea :
        (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) C B :=
      hfirst (B := C) (C := B) (cB := cC) (sB := sC) (cC := cB) (sC := sB)
        hcircleC hcircleB hOC hOB hBC.symm hnonobtuse.swap_right
        hCsmall hBsmall hBCsmall_sym hCcross
    simpa [triangleArea_swap_right] using harea

/--
The right-half-plane representative branch proves the full named
central-crossing branch.
-/
theorem centralCrossingCompactBranch_of_rightCentralCrossingCompactBranch
    (hright : RightCentralCrossingCompactBranch) :
    CentralCrossingCompactBranch :=
  centralCrossingCompactBranch_of_firstCentralCrossingCompactBranch
    (firstCentralCrossingCompactBranch_of_rightCentralCrossingCompactBranch hright)

/--
The normalized compact branch reduces to the central-crossing branch plus the
already checked side-supported branch.
-/
theorem axisAlignedCentralCompactBranch_of_centralCrossingCompactBranch
    (hcross : CentralCrossingCompactBranch) : AxisAlignedCentralCompactBranch := by
  intro B C cB sB cC sC hcircleB hcircleC hOB hOC hBC hnonobtuse
    hBsmall hCsmall hBCsmall
  by_cases hBside : originSideSupported B cB sB
  · by_cases hCside : originSideSupported C cC sC
    · exact sideSupportedCompactBranch_origin hcircleB hcircleC hBside hCside
        hBC hBsmall hCsmall hBCsmall hnonobtuse
    · have hCcross : originCentralCrossing C cC sC := by
        simpa [originCentralCrossing] using hCside
      exact hcross hcircleB hcircleC hOB hOC hBC hnonobtuse
        hBsmall hCsmall hBCsmall (Or.inr hCcross)
  · have hBcross : originCentralCrossing B cB sB := by
      simpa [originCentralCrossing] using hBside
    exact hcross hcircleB hcircleC hOB hOC hBC hnonobtuse
      hBsmall hCsmall hBCsmall (Or.inl hBcross)

/--
Conversely, the full normalized compact branch immediately supplies the named
central-crossing branch.  Together with
`axisAlignedCentralCompactBranch_of_centralCrossingCompactBranch`, this records
that `CentralCrossingCompactBranch` is exactly the residual normalized gap after
the side-supported theorem.
-/
theorem centralCrossingCompactBranch_of_axisAlignedCentralCompactBranch
    (haxis : AxisAlignedCentralCompactBranch) : CentralCrossingCompactBranch := by
  intro B C cB sB cC sC hcircleB hcircleC hOB hOC hBC hnonobtuse
    hBsmall hCsmall hBCsmall _hcross
  exact haxis hcircleB hcircleC hOB hOC hBC hnonobtuse
    hBsmall hCsmall hBCsmall

/--
The named central-crossing branch is equivalent to the normalized central-square
compact branch, because the side-supported complement is already checked.
-/
theorem axisAlignedCentralCompactBranch_iff_centralCrossingCompactBranch :
    AxisAlignedCentralCompactBranch ↔ CentralCrossingCompactBranch :=
  ⟨centralCrossingCompactBranch_of_axisAlignedCentralCompactBranch,
    axisAlignedCentralCompactBranch_of_centralCrossingCompactBranch⟩

/--
The full compact center-area branch reduces to the normalized branch with the
central square axis-aligned at the origin.

This removes the central square's translation and orientation from the
remaining proof obligation; only the relative positions and orientations of the
two outside squares remain.
-/
theorem centerAreaCompactBranch_of_axisAlignedCentralCompactBranch
    (haxis : AxisAlignedCentralCompactBranch) : CenterAreaCompactBranch := by
  intro A B C cA sA cB sB cC sC hcircleA hcircleB hcircleC hAB hAC hBC
    hnonobtuse hABlt hAClt hBClt
  let B₀ : Point := translateFromCenter A B
  let C₀ : Point := translateFromCenter A C
  let B' : Point := orientationLocalPoint cA sA B₀
  let C' : Point := orientationLocalPoint cA sA C₀
  let cB' : ℝ := cB * cA + sB * sA
  let sB' : ℝ := -(cB * sA) + sB * cA
  let cC' : ℝ := cC * cA + sC * sA
  let sC' : ℝ := -(cC * sA) + sC * cA
  have hA0 : translateFromCenter A A = ((0, 0) : Point) :=
    translateFromCenter_self A
  have hcentral_c : cA * cA + sA * sA = 1 := by
    simpa [pow_two] using hcircleA
  have hcentral_s : -(cA * sA) + sA * cA = 0 := by ring
  have hcircleB' : cB' ^ 2 + sB' ^ 2 = 1 := by
    simpa [cB', sB'] using relativeOrientation_circle hcircleA hcircleB
  have hcircleC' : cC' ^ 2 + sC' ^ 2 = 1 := by
    simpa [cC', sC'] using relativeOrientation_circle hcircleA hcircleC
  have hAB₀ :
      Disjoint (openUnitSquare ((0, 0) : Point) cA sA)
        (openUnitSquare B₀ cB sB) := by
    have h := disjoint_openUnitSquare_translateFromCenter A hAB
    simpa [B₀, hA0] using h
  have hAC₀ :
      Disjoint (openUnitSquare ((0, 0) : Point) cA sA)
        (openUnitSquare C₀ cC sC) := by
    have h := disjoint_openUnitSquare_translateFromCenter A hAC
    simpa [C₀, hA0] using h
  have hBC₀ : Disjoint (openUnitSquare B₀ cB sB) (openUnitSquare C₀ cC sC) := by
    have h := disjoint_openUnitSquare_translateFromCenter A hBC
    simpa [B₀, C₀] using h
  have hOB' :
      Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
        (openUnitSquare B' cB' sB') := by
    have hrot :=
      orientationLocalPoint_disjoint_openUnitSquare
        (c₀ := cA) (s₀ := sA) hcircleA hAB₀
    simpa [B', B₀, cB', sB', orientationLocalPoint, hcentral_c, hcentral_s] using hrot
  have hOC' :
      Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
        (openUnitSquare C' cC' sC') := by
    have hrot :=
      orientationLocalPoint_disjoint_openUnitSquare
        (c₀ := cA) (s₀ := sA) hcircleA hAC₀
    simpa [C', C₀, cC', sC', orientationLocalPoint, hcentral_c, hcentral_s] using hrot
  have hBC' : Disjoint (openUnitSquare B' cB' sB') (openUnitSquare C' cC' sC') := by
    have hrot :=
      orientationLocalPoint_disjoint_openUnitSquare
        (c₀ := cA) (s₀ := sA) hcircleA hBC₀
    simpa [B', C', B₀, C₀, cB', sB', cC', sC'] using hrot
  have hnonobtuse₀ : NonobtuseTriangle ((0, 0) : Point) B₀ C₀ := by
    have h :=
      NonobtuseTriangle_translateFromCenter (t := A) hnonobtuse
    simpa [B₀, C₀, hA0] using h
  have hnonobtuse' : NonobtuseTriangle ((0, 0) : Point) B' C' := by
    simpa [B', C'] using
      NonobtuseTriangle_orientationLocalPoint_origin (c := cA) (s := sA)
        hnonobtuse₀
  have hOBsmall₀ : sqDistance ((0, 0) : Point) B₀ < 2 := by
    have htrans :
        sqDistance (translateFromCenter A A) (translateFromCenter A B) =
          sqDistance A B :=
      sqDistance_translateFromCenter (t := A) (P := A) (Q := B)
    have htrans_lt :
        sqDistance (translateFromCenter A A) (translateFromCenter A B) < 2 := by
      rwa [htrans]
    simpa [B₀, hA0] using htrans_lt
  have hOCsmall₀ : sqDistance ((0, 0) : Point) C₀ < 2 := by
    have htrans :
        sqDistance (translateFromCenter A A) (translateFromCenter A C) =
          sqDistance A C :=
      sqDistance_translateFromCenter (t := A) (P := A) (Q := C)
    have htrans_lt :
        sqDistance (translateFromCenter A A) (translateFromCenter A C) < 2 := by
      rwa [htrans]
    simpa [C₀, hA0] using htrans_lt
  have hOBsmall' : sqDistance ((0, 0) : Point) B' < 2 := by
    have hrot :
        sqDistance (orientationLocalPoint cA sA ((0, 0) : Point))
            (orientationLocalPoint cA sA B₀) =
          sqDistance ((0, 0) : Point) B₀ :=
      sqDistance_orientationLocalPoint
        (P := ((0, 0) : Point)) (Q := B₀) hcircleA
    have hrot_lt :
        sqDistance (orientationLocalPoint cA sA ((0, 0) : Point))
            (orientationLocalPoint cA sA B₀) < 2 := by
      rwa [hrot]
    simpa [B', orientationLocalPoint] using hrot_lt
  have hOCsmall' : sqDistance ((0, 0) : Point) C' < 2 := by
    have hrot :
        sqDistance (orientationLocalPoint cA sA ((0, 0) : Point))
            (orientationLocalPoint cA sA C₀) =
          sqDistance ((0, 0) : Point) C₀ :=
      sqDistance_orientationLocalPoint
        (P := ((0, 0) : Point)) (Q := C₀) hcircleA
    have hrot_lt :
        sqDistance (orientationLocalPoint cA sA ((0, 0) : Point))
            (orientationLocalPoint cA sA C₀) < 2 := by
      rwa [hrot]
    simpa [C', orientationLocalPoint] using hrot_lt
  have hBCsmall₀ : sqDistance B₀ C₀ < 2 := by
    simpa [B₀, C₀, sqDistance_translateFromCenter A B C] using hBClt
  have hBCsmall' : sqDistance B' C' < 2 := by
    simpa [B', C', sqDistance_orientationLocalPoint (P := B₀) (Q := C₀) hcircleA]
      using hBCsmall₀
  have harea' :
      (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B' C' :=
    haxis hcircleB' hcircleC' hOB' hOC' hBC' hnonobtuse'
      hOBsmall' hOCsmall' hBCsmall'
  have harea₀ : (1 : ℝ) / 2 ≤ triangleArea ((0, 0) : Point) B₀ C₀ := by
    simpa [B', C', triangleArea_orientationLocalPoint_origin hcircleA] using harea'
  have harea_trans :
      (1 : ℝ) / 2 ≤
        triangleArea (translateFromCenter A A) (translateFromCenter A B)
          (translateFromCenter A C) := by
    simpa [B₀, C₀, hA0] using harea₀
  simpa [triangleArea_translateFromCenter] using harea_trans

/--
The full compact branch follows from the named central-crossing branch, since
the normalized side-supported cases are already checked.
-/
theorem centerAreaCompactBranch_of_centralCrossingCompactBranch
    (hcross : CentralCrossingCompactBranch) : CenterAreaCompactBranch :=
  centerAreaCompactBranch_of_axisAlignedCentralCompactBranch
    (axisAlignedCentralCompactBranch_of_centralCrossingCompactBranch hcross)

/--
The full center-area lemma follows from the normalized central-square compact
branch, via the checked metric branch and the normalization reduction above.
-/
theorem centerAreaLemma_of_axisAlignedCentralCompactBranch
    (haxis : AxisAlignedCentralCompactBranch) : CenterAreaLemma :=
  centerAreaLemma_of_compactBranch
    (centerAreaCompactBranch_of_axisAlignedCentralCompactBranch haxis)

/--
The full center-area lemma follows from the named central-crossing branch, via
the checked side-supported, normalization, and metric reductions.
-/
theorem centerAreaLemma_of_centralCrossingCompactBranch
    (hcross : CentralCrossingCompactBranch) : CenterAreaLemma :=
  centerAreaLemma_of_compactBranch
    (centerAreaCompactBranch_of_centralCrossingCompactBranch hcross)

/--
The normalized compact branch follows from the right-half-plane representative
central-crossing branch by the checked symmetry reductions.
-/
theorem axisAlignedCentralCompactBranch_of_rightCentralCrossingCompactBranch
    (hright : RightCentralCrossingCompactBranch) :
    AxisAlignedCentralCompactBranch :=
  axisAlignedCentralCompactBranch_of_centralCrossingCompactBranch
    (centralCrossingCompactBranch_of_rightCentralCrossingCompactBranch hright)

/--
The full compact center-area branch follows from the right-half-plane
representative central-crossing branch.
-/
theorem centerAreaCompactBranch_of_rightCentralCrossingCompactBranch
    (hright : RightCentralCrossingCompactBranch) : CenterAreaCompactBranch :=
  centerAreaCompactBranch_of_centralCrossingCompactBranch
    (centralCrossingCompactBranch_of_rightCentralCrossingCompactBranch hright)

/--
The full center-area lemma follows from the right-half-plane representative
central-crossing branch, via symmetry, the side-supported theorem, normalization,
and the metric branch.
-/
theorem centerAreaLemma_of_rightCentralCrossingCompactBranch
    (hright : RightCentralCrossingCompactBranch) : CenterAreaLemma :=
  centerAreaLemma_of_centralCrossingCompactBranch
    (centralCrossingCompactBranch_of_rightCentralCrossingCompactBranch hright)

/--
The upper-right representative branch proves the full named central-crossing
branch.
-/
theorem centralCrossingCompactBranch_of_upperRightCentralCrossingCompactBranch
    (hupper : UpperRightCentralCrossingCompactBranch) :
    CentralCrossingCompactBranch :=
  centralCrossingCompactBranch_of_rightCentralCrossingCompactBranch
    (rightCentralCrossingCompactBranch_of_upperRightCentralCrossingCompactBranch hupper)

/--
The normalized compact branch follows from the upper-right representative
central-crossing branch by the checked reflection and side-supported reductions.
-/
theorem axisAlignedCentralCompactBranch_of_upperRightCentralCrossingCompactBranch
    (hupper : UpperRightCentralCrossingCompactBranch) :
    AxisAlignedCentralCompactBranch :=
  axisAlignedCentralCompactBranch_of_rightCentralCrossingCompactBranch
    (rightCentralCrossingCompactBranch_of_upperRightCentralCrossingCompactBranch hupper)

/--
The full compact center-area branch follows from the upper-right representative
central-crossing branch.
-/
theorem centerAreaCompactBranch_of_upperRightCentralCrossingCompactBranch
    (hupper : UpperRightCentralCrossingCompactBranch) : CenterAreaCompactBranch :=
  centerAreaCompactBranch_of_rightCentralCrossingCompactBranch
    (rightCentralCrossingCompactBranch_of_upperRightCentralCrossingCompactBranch hupper)

/--
The full center-area lemma follows from the upper-right representative
central-crossing branch.
-/
theorem centerAreaLemma_of_upperRightCentralCrossingCompactBranch
    (hupper : UpperRightCentralCrossingCompactBranch) : CenterAreaLemma :=
  centerAreaLemma_of_rightCentralCrossingCompactBranch
    (rightCentralCrossingCompactBranch_of_upperRightCentralCrossingCompactBranch hupper)

/--
The full named central-crossing branch follows from the narrowed upper-right
remaining branch.
-/
theorem centralCrossingCompactBranch_of_upperRightCentralCrossingRemainingBranch
    (hremaining : UpperRightCentralCrossingRemainingBranch) :
    CentralCrossingCompactBranch :=
  centralCrossingCompactBranch_of_upperRightCentralCrossingCompactBranch
    (upperRightCentralCrossingCompactBranch_of_remaining hremaining)

/--
The normalized compact branch follows from the narrowed upper-right remaining
branch.
-/
theorem axisAlignedCentralCompactBranch_of_upperRightCentralCrossingRemainingBranch
    (hremaining : UpperRightCentralCrossingRemainingBranch) :
    AxisAlignedCentralCompactBranch :=
  axisAlignedCentralCompactBranch_of_upperRightCentralCrossingCompactBranch
    (upperRightCentralCrossingCompactBranch_of_remaining hremaining)

/--
The full compact center-area branch follows from the narrowed upper-right
remaining branch.
-/
theorem centerAreaCompactBranch_of_upperRightCentralCrossingRemainingBranch
    (hremaining : UpperRightCentralCrossingRemainingBranch) : CenterAreaCompactBranch :=
  centerAreaCompactBranch_of_upperRightCentralCrossingCompactBranch
    (upperRightCentralCrossingCompactBranch_of_remaining hremaining)

/--
The full center-area lemma follows from the narrowed upper-right remaining
branch.
-/
theorem centerAreaLemma_of_upperRightCentralCrossingRemainingBranch
    (hremaining : UpperRightCentralCrossingRemainingBranch) : CenterAreaLemma :=
  centerAreaLemma_of_upperRightCentralCrossingCompactBranch
    (upperRightCentralCrossingCompactBranch_of_remaining hremaining)

/--
The full named central-crossing branch follows from the two explicit residual
upper-right branches: right/above side support for the second square, or double
central crossing.
-/
theorem centralCrossingCompactBranch_of_rightAboveSide_or_doubleCrossing
    (hside : UpperRightCentralCrossingRightAboveSideBranch)
    (hdouble : UpperRightDoubleCentralCrossingBranch) :
    CentralCrossingCompactBranch :=
  centralCrossingCompactBranch_of_upperRightCentralCrossingCompactBranch
    (upperRightCentralCrossingCompactBranch_of_rightAboveSide_or_doubleCrossing
      hside hdouble)

/--
The normalized compact branch follows from the two explicit residual
upper-right branches.
-/
theorem axisAlignedCentralCompactBranch_of_rightAboveSide_or_doubleCrossing
    (hside : UpperRightCentralCrossingRightAboveSideBranch)
    (hdouble : UpperRightDoubleCentralCrossingBranch) :
    AxisAlignedCentralCompactBranch :=
  axisAlignedCentralCompactBranch_of_upperRightCentralCrossingCompactBranch
    (upperRightCentralCrossingCompactBranch_of_rightAboveSide_or_doubleCrossing
      hside hdouble)

/--
The full compact center-area branch follows from the two explicit residual
upper-right branches.
-/
theorem centerAreaCompactBranch_of_rightAboveSide_or_doubleCrossing
    (hside : UpperRightCentralCrossingRightAboveSideBranch)
    (hdouble : UpperRightDoubleCentralCrossingBranch) : CenterAreaCompactBranch :=
  centerAreaCompactBranch_of_upperRightCentralCrossingCompactBranch
    (upperRightCentralCrossingCompactBranch_of_rightAboveSide_or_doubleCrossing
      hside hdouble)

/--
The full center-area lemma follows from the two explicit residual upper-right
branches.
-/
theorem centerAreaLemma_of_rightAboveSide_or_doubleCrossing
    (hside : UpperRightCentralCrossingRightAboveSideBranch)
    (hdouble : UpperRightDoubleCentralCrossingBranch) : CenterAreaLemma :=
  centerAreaLemma_of_upperRightCentralCrossingCompactBranch
    (upperRightCentralCrossingCompactBranch_of_rightAboveSide_or_doubleCrossing
      hside hdouble)

/--
The full named central-crossing branch follows from the right/above
side-supported branch and the non-southwest double-crossing branch.
-/
theorem centralCrossingCompactBranch_of_rightAboveSide_or_nonSouthwestDoubleCrossing
    (hside : UpperRightCentralCrossingRightAboveSideBranch)
    (hnonSouthwest : UpperRightDoubleCentralCrossingNonSouthwestBranch) :
    CentralCrossingCompactBranch :=
  centralCrossingCompactBranch_of_upperRightCentralCrossingCompactBranch
    (upperRightCentralCrossingCompactBranch_of_rightAboveSide_or_nonSouthwestDoubleCrossing
      hside hnonSouthwest)

/--
The normalized compact branch follows from the right/above side-supported
branch and the non-southwest double-crossing branch.
-/
theorem axisAlignedCentralCompactBranch_of_rightAboveSide_or_nonSouthwestDoubleCrossing
    (hside : UpperRightCentralCrossingRightAboveSideBranch)
    (hnonSouthwest : UpperRightDoubleCentralCrossingNonSouthwestBranch) :
    AxisAlignedCentralCompactBranch :=
  axisAlignedCentralCompactBranch_of_upperRightCentralCrossingCompactBranch
    (upperRightCentralCrossingCompactBranch_of_rightAboveSide_or_nonSouthwestDoubleCrossing
      hside hnonSouthwest)

/--
The full compact center-area branch follows from the right/above side-supported
branch and the non-southwest double-crossing branch.
-/
theorem centerAreaCompactBranch_of_rightAboveSide_or_nonSouthwestDoubleCrossing
    (hside : UpperRightCentralCrossingRightAboveSideBranch)
    (hnonSouthwest : UpperRightDoubleCentralCrossingNonSouthwestBranch) :
    CenterAreaCompactBranch :=
  centerAreaCompactBranch_of_upperRightCentralCrossingCompactBranch
    (upperRightCentralCrossingCompactBranch_of_rightAboveSide_or_nonSouthwestDoubleCrossing
      hside hnonSouthwest)

/--
The full center-area lemma follows from the right/above side-supported branch
and the non-southwest double-crossing branch.
-/
theorem centerAreaLemma_of_rightAboveSide_or_nonSouthwestDoubleCrossing
    (hside : UpperRightCentralCrossingRightAboveSideBranch)
    (hnonSouthwest : UpperRightDoubleCentralCrossingNonSouthwestBranch) :
    CenterAreaLemma :=
  centerAreaLemma_of_upperRightCentralCrossingCompactBranch
    (upperRightCentralCrossingCompactBranch_of_rightAboveSide_or_nonSouthwestDoubleCrossing
      hside hnonSouthwest)

/--
The full named central-crossing branch follows from the high-right side,
above-side, and non-southwest double-crossing residual branches.
-/
theorem centralCrossingCompactBranch_of_rightHigh_or_above_or_nonSouthwestDoubleCrossing
    (hrightHigh : UpperRightCentralCrossingRightSideHighBranch)
    (habove : UpperRightCentralCrossingAboveSideBranch)
    (hnonSouthwest : UpperRightDoubleCentralCrossingNonSouthwestBranch) :
    CentralCrossingCompactBranch :=
  centralCrossingCompactBranch_of_upperRightCentralCrossingCompactBranch
    (upperRightCentralCrossingCompactBranch_of_rightHigh_or_above_or_nonSouthwestDoubleCrossing
      hrightHigh habove hnonSouthwest)

/--
The normalized compact branch follows from the high-right side, above-side, and
non-southwest double-crossing residual branches.
-/
theorem axisAlignedCentralCompactBranch_of_rightHigh_or_above_or_nonSouthwestDoubleCrossing
    (hrightHigh : UpperRightCentralCrossingRightSideHighBranch)
    (habove : UpperRightCentralCrossingAboveSideBranch)
    (hnonSouthwest : UpperRightDoubleCentralCrossingNonSouthwestBranch) :
    AxisAlignedCentralCompactBranch :=
  axisAlignedCentralCompactBranch_of_upperRightCentralCrossingCompactBranch
    (upperRightCentralCrossingCompactBranch_of_rightHigh_or_above_or_nonSouthwestDoubleCrossing
      hrightHigh habove hnonSouthwest)

/--
The full compact center-area branch follows from the high-right side,
above-side, and non-southwest double-crossing residual branches.
-/
theorem centerAreaCompactBranch_of_rightHigh_or_above_or_nonSouthwestDoubleCrossing
    (hrightHigh : UpperRightCentralCrossingRightSideHighBranch)
    (habove : UpperRightCentralCrossingAboveSideBranch)
    (hnonSouthwest : UpperRightDoubleCentralCrossingNonSouthwestBranch) :
    CenterAreaCompactBranch :=
  centerAreaCompactBranch_of_upperRightCentralCrossingCompactBranch
    (upperRightCentralCrossingCompactBranch_of_rightHigh_or_above_or_nonSouthwestDoubleCrossing
      hrightHigh habove hnonSouthwest)

/--
The full center-area lemma follows from the high-right side, above-side, and
non-southwest double-crossing residual branches.
-/
theorem centerAreaLemma_of_rightHigh_or_above_or_nonSouthwestDoubleCrossing
    (hrightHigh : UpperRightCentralCrossingRightSideHighBranch)
    (habove : UpperRightCentralCrossingAboveSideBranch)
    (hnonSouthwest : UpperRightDoubleCentralCrossingNonSouthwestBranch) :
    CenterAreaLemma :=
  centerAreaLemma_of_upperRightCentralCrossingCompactBranch
    (upperRightCentralCrossingCompactBranch_of_rightHigh_or_above_or_nonSouthwestDoubleCrossing
      hrightHigh habove hnonSouthwest)

/--
The full named central-crossing branch follows from the high-right side,
above-side, and no-low-right-band double-crossing residual branches.
-/
theorem centralCrossingCompactBranch_of_rightHigh_or_above_or_noLowRightBandDoubleCrossing
    (hrightHigh : UpperRightCentralCrossingRightSideHighBranch)
    (habove : UpperRightCentralCrossingAboveSideBranch)
    (hnoLowRight : UpperRightDoubleCentralCrossingNoLowRightBandBranch) :
    CentralCrossingCompactBranch :=
  centralCrossingCompactBranch_of_upperRightCentralCrossingCompactBranch
    (upperRightCentralCrossingCompactBranch_of_rightHigh_or_above_or_noLowRightBandDoubleCrossing
      hrightHigh habove hnoLowRight)

/--
The normalized compact branch follows from the high-right side, above-side, and
no-low-right-band double-crossing residual branches.
-/
theorem axisAlignedCentralCompactBranch_of_rightHigh_or_above_or_noLowRightBandDoubleCrossing
    (hrightHigh : UpperRightCentralCrossingRightSideHighBranch)
    (habove : UpperRightCentralCrossingAboveSideBranch)
    (hnoLowRight : UpperRightDoubleCentralCrossingNoLowRightBandBranch) :
    AxisAlignedCentralCompactBranch :=
  axisAlignedCentralCompactBranch_of_upperRightCentralCrossingCompactBranch
    (upperRightCentralCrossingCompactBranch_of_rightHigh_or_above_or_noLowRightBandDoubleCrossing
      hrightHigh habove hnoLowRight)

/--
The full compact center-area branch follows from the high-right side,
above-side, and no-low-right-band double-crossing residual branches.
-/
theorem centerAreaCompactBranch_of_rightHigh_or_above_or_noLowRightBandDoubleCrossing
    (hrightHigh : UpperRightCentralCrossingRightSideHighBranch)
    (habove : UpperRightCentralCrossingAboveSideBranch)
    (hnoLowRight : UpperRightDoubleCentralCrossingNoLowRightBandBranch) :
    CenterAreaCompactBranch :=
  centerAreaCompactBranch_of_upperRightCentralCrossingCompactBranch
    (upperRightCentralCrossingCompactBranch_of_rightHigh_or_above_or_noLowRightBandDoubleCrossing
      hrightHigh habove hnoLowRight)

/--
The full center-area lemma follows from the high-right side, above-side, and
no-low-right-band double-crossing residual branches.
-/
theorem centerAreaLemma_of_rightHigh_or_above_or_noLowRightBandDoubleCrossing
    (hrightHigh : UpperRightCentralCrossingRightSideHighBranch)
    (habove : UpperRightCentralCrossingAboveSideBranch)
    (hnoLowRight : UpperRightDoubleCentralCrossingNoLowRightBandBranch) :
    CenterAreaLemma :=
  centerAreaLemma_of_upperRightCentralCrossingCompactBranch
    (upperRightCentralCrossingCompactBranch_of_rightHigh_or_above_or_noLowRightBandDoubleCrossing
      hrightHigh habove hnoLowRight)

/--
Normalized-input reduction behind Theorem `thm:three-square-thin`.
-/
theorem no_three_openUnitSquare_centers_in_one_by_s_of_axisAlignedCentral
    (haxis : AxisAlignedCentralCompactBranch)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    {A B C : Point} {cA sA cB sB cC sC : ℝ}
    (hA : A ∈ RectangleScore.rectangle 1 s)
    (hB : B ∈ RectangleScore.rectangle 1 s)
    (hC : C ∈ RectangleScore.rectangle 1 s)
    (hcircleA : cA ^ 2 + sA ^ 2 = 1)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hAB : Disjoint (openUnitSquare A cA sA) (openUnitSquare B cB sB))
    (hAC : Disjoint (openUnitSquare A cA sA) (openUnitSquare C cC sC))
    (hBC : Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC)) :
    False :=
  no_three_openUnitSquare_centers_in_one_by_s_of_centerArea
    (centerAreaCompactBranch_of_axisAlignedCentralCompactBranch haxis)
    hs0 hs1 hA hB hC hcircleA hcircleB hcircleC hAB hAC hBC

/--
Normalized-input reduction behind Theorem `thm:area-diameter-three-square`.
-/
theorem no_three_openUnitSquare_centers_in_rectangle_of_area_diameter_of_axisAlignedCentral
    (haxis : AxisAlignedCentralCompactBranch)
    {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (harea : a * b < 1) (hdiag : a ^ 2 + b ^ 2 < 2)
    {A B C : Point} {cA sA cB sB cC sC : ℝ}
    (hA : A ∈ RectangleScore.rectangle a b)
    (hB : B ∈ RectangleScore.rectangle a b)
    (hC : C ∈ RectangleScore.rectangle a b)
    (hcircleA : cA ^ 2 + sA ^ 2 = 1)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hAB : Disjoint (openUnitSquare A cA sA) (openUnitSquare B cB sB))
    (hAC : Disjoint (openUnitSquare A cA sA) (openUnitSquare C cC sC))
    (hBC : Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC)) :
    False :=
  no_three_openUnitSquare_centers_in_rectangle_of_area_diameter_of_centerArea
    (centerAreaCompactBranch_of_axisAlignedCentralCompactBranch haxis)
    ha0 hb0 harea hdiag hA hB hC hcircleA hcircleB hcircleC hAB hAC hBC

/--
Normalized-input squared-coordinate reduction behind
Theorem `thm:three-square-area-diagonal`.
-/
theorem no_three_openUnitSquare_centers_in_rectangle_of_area_diagonal_of_axisAlignedCentral
    (haxis : AxisAlignedCentralCompactBranch)
    {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (harea_diag : 4 * (a * b) ^ 2 < (a ^ 2 + b ^ 2) * (4 - (a ^ 2 + b ^ 2)))
    {A B C : Point} {cA sA cB sB cC sC : ℝ}
    (hA : A ∈ RectangleScore.rectangle a b)
    (hB : B ∈ RectangleScore.rectangle a b)
    (hC : C ∈ RectangleScore.rectangle a b)
    (hcircleA : cA ^ 2 + sA ^ 2 = 1)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hAB : Disjoint (openUnitSquare A cA sA) (openUnitSquare B cB sB))
    (hAC : Disjoint (openUnitSquare A cA sA) (openUnitSquare C cC sC))
    (hBC : Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC)) :
    False :=
  no_three_openUnitSquare_centers_in_rectangle_of_area_diagonal_of_centerArea
    (centerAreaCompactBranch_of_axisAlignedCentralCompactBranch haxis)
    ha0 hb0 harea_diag hA hB hC hcircleA hcircleB hcircleC hAB hAC hBC

/--
Normalized-input reduction behind Theorem
`thm:wide-three-square-sheared-threshold`.
-/
theorem no_three_openUnitSquare_centers_in_wide_strip_of_axisAlignedCentral
    (haxis : AxisAlignedCentralCompactBranch)
    {w h : ℝ} (hw : 1 / Real.sqrt 2 ≤ w) (hw1 : w < 1) (hh0 : 0 ≤ h)
    (hh : h < 1 / w)
    {A B C : Point} {cA sA cB sB cC sC : ℝ}
    (hA : A ∈ RectangleScore.rectangle w h)
    (hB : B ∈ RectangleScore.rectangle w h)
    (hC : C ∈ RectangleScore.rectangle w h)
    (hcircleA : cA ^ 2 + sA ^ 2 = 1)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hAB : Disjoint (openUnitSquare A cA sA) (openUnitSquare B cB sB))
    (hAC : Disjoint (openUnitSquare A cA sA) (openUnitSquare C cC sC))
    (hBC : Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC)) :
    False :=
  no_three_openUnitSquare_centers_in_wide_strip_of_centerArea
    (centerAreaCompactBranch_of_axisAlignedCentralCompactBranch haxis)
    hw hw1 hh0 hh hA hB hC hcircleA hcircleB hcircleC hAB hAC hBC

/--
Normalized-input span form of Theorem
`thm:wide-three-square-sheared-threshold`.
-/
theorem wideStrip_three_verticalSpan_lower_of_axisAlignedCentral
    (haxis : AxisAlignedCentralCompactBranch)
    {w : ℝ} (hw : 1 / Real.sqrt 2 ≤ w) (hw1 : w < 1)
    {A B C : Point} {cA sA cB sB cC sC : ℝ}
    (hhorizontal : horizontalSpan3 A B C ≤ w)
    (hcircleA : cA ^ 2 + sA ^ 2 = 1)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hAB : Disjoint (openUnitSquare A cA sA) (openUnitSquare B cB sB))
    (hAC : Disjoint (openUnitSquare A cA sA) (openUnitSquare C cC sC))
    (hBC : Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC)) :
    1 / w ≤ verticalSpan3 A B C :=
  wideStrip_three_verticalSpan_lower_of_centerArea
    (centerAreaCompactBranch_of_axisAlignedCentralCompactBranch haxis)
    hw hw1 hhorizontal hcircleA hcircleB hcircleC hAB hAC hBC

/--
Normalized-input consecutive-triple gap estimate used in the wide-strip upper
bound.
-/
theorem wideStrip_ordered_triple_gap_sum_lower_of_axisAlignedCentral
    (haxis : AxisAlignedCentralCompactBranch)
    {w h : ℝ} (hw : 1 / Real.sqrt 2 ≤ w) (hw1 : w < 1)
    {P₀ P₁ P₂ : Point} {c₀ s₀ c₁ s₁ c₂ s₂ : ℝ}
    (hP₀ : P₀ ∈ RectangleScore.rectangle w h)
    (hP₁ : P₁ ∈ RectangleScore.rectangle w h)
    (hP₂ : P₂ ∈ RectangleScore.rectangle w h)
    (h01_order : P₀.2 ≤ P₁.2) (h12_order : P₁.2 ≤ P₂.2)
    (hcircle₀ : c₀ ^ 2 + s₀ ^ 2 = 1)
    (hcircle₁ : c₁ ^ 2 + s₁ ^ 2 = 1)
    (hcircle₂ : c₂ ^ 2 + s₂ ^ 2 = 1)
    (h01 : Disjoint (openUnitSquare P₀ c₀ s₀) (openUnitSquare P₁ c₁ s₁))
    (h02 : Disjoint (openUnitSquare P₀ c₀ s₀) (openUnitSquare P₂ c₂ s₂))
    (h12 : Disjoint (openUnitSquare P₁ c₁ s₁) (openUnitSquare P₂ c₂ s₂)) :
    1 / w ≤ (P₁.2 - P₀.2) + (P₂.2 - P₁.2) :=
  wideStrip_ordered_triple_gap_sum_lower_of_centerArea
    (centerAreaCompactBranch_of_axisAlignedCentralCompactBranch haxis)
    hw hw1 hP₀ hP₁ hP₂ h01_order h12_order hcircle₀ hcircle₁ hcircle₂ h01 h02 h12

/--
Normalized-input ordered-center upper-bound reduction for
Corollary `cor:exact-four-square-sheared-threshold`.
-/
theorem no_four_ordered_openUnitSquare_centers_in_wide_strip_of_axisAlignedCentral
    (haxis : AxisAlignedCentralCompactBranch)
    {w h : ℝ} (hw : 1 / Real.sqrt 2 ≤ w) (hw1 : w < 1)
    (hh : h < 1 / w + Real.sqrt (1 - w ^ 2))
    {P₀ P₁ P₂ P₃ : Point} {c₀ s₀ c₁ s₁ c₂ s₂ c₃ s₃ : ℝ}
    (hP₀ : P₀ ∈ RectangleScore.rectangle w h)
    (hP₁ : P₁ ∈ RectangleScore.rectangle w h)
    (hP₂ : P₂ ∈ RectangleScore.rectangle w h)
    (hP₃ : P₃ ∈ RectangleScore.rectangle w h)
    (hcircle₀ : c₀ ^ 2 + s₀ ^ 2 = 1)
    (hcircle₁ : c₁ ^ 2 + s₁ ^ 2 = 1)
    (hcircle₂ : c₂ ^ 2 + s₂ ^ 2 = 1)
    (hcircle₃ : c₃ ^ 2 + s₃ ^ 2 = 1)
    (h01_order : P₀.2 ≤ P₁.2) (h12_order : P₁.2 ≤ P₂.2)
    (h23_order : P₂.2 ≤ P₃.2)
    (h01 : Disjoint (openUnitSquare P₀ c₀ s₀) (openUnitSquare P₁ c₁ s₁))
    (h02 : Disjoint (openUnitSquare P₀ c₀ s₀) (openUnitSquare P₂ c₂ s₂))
    (h12 : Disjoint (openUnitSquare P₁ c₁ s₁) (openUnitSquare P₂ c₂ s₂))
    (h23 : Disjoint (openUnitSquare P₂ c₂ s₂) (openUnitSquare P₃ c₃ s₃)) :
    False :=
  no_four_ordered_openUnitSquare_centers_in_wide_strip_of_centerArea
    (centerAreaCompactBranch_of_axisAlignedCentralCompactBranch haxis)
    hw hw1 hh hP₀ hP₁ hP₂ hP₃ hcircle₀ hcircle₁ hcircle₂ hcircle₃
    h01_order h12_order h23_order h01 h02 h12 h23

/--
Normalized-input arbitrary four-center upper-bound reduction for
Corollary `cor:exact-four-square-sheared-threshold`.
-/
theorem no_four_openUnitSquare_centers_in_wide_strip_of_axisAlignedCentral
    (haxis : AxisAlignedCentralCompactBranch)
    {w h : ℝ} (hw : 1 / Real.sqrt 2 ≤ w) (hw1 : w < 1)
    (hh : h < 1 / w + Real.sqrt (1 - w ^ 2))
    {A B C D : Point} {cA sA cB sB cC sC cD sD : ℝ}
    (hA : A ∈ RectangleScore.rectangle w h)
    (hB : B ∈ RectangleScore.rectangle w h)
    (hC : C ∈ RectangleScore.rectangle w h)
    (hD : D ∈ RectangleScore.rectangle w h)
    (hcircleA : cA ^ 2 + sA ^ 2 = 1)
    (hcircleB : cB ^ 2 + sB ^ 2 = 1)
    (hcircleC : cC ^ 2 + sC ^ 2 = 1)
    (hcircleD : cD ^ 2 + sD ^ 2 = 1)
    (hAB : Disjoint (openUnitSquare A cA sA) (openUnitSquare B cB sB))
    (hAC : Disjoint (openUnitSquare A cA sA) (openUnitSquare C cC sC))
    (hAD : Disjoint (openUnitSquare A cA sA) (openUnitSquare D cD sD))
    (hBC : Disjoint (openUnitSquare B cB sB) (openUnitSquare C cC sC))
    (hBD : Disjoint (openUnitSquare B cB sB) (openUnitSquare D cD sD))
    (hCD : Disjoint (openUnitSquare C cC sC) (openUnitSquare D cD sD)) :
    False :=
  no_four_openUnitSquare_centers_in_wide_strip_of_centerArea
    (centerAreaCompactBranch_of_axisAlignedCentralCompactBranch haxis)
    hw hw1 hh hA hB hC hD hcircleA hcircleB hcircleC hcircleD
    hAB hAC hAD hBC hBD hCD

/--
Normalized-input finite-cardinality upper-bound reduction for
Corollary `cor:exact-four-square-sheared-threshold`.
-/
theorem card_le_three_of_openUnitSquare_centers_in_wide_strip_of_axisAlignedCentral
    (haxis : AxisAlignedCentralCompactBranch)
    {ι : Type*} [Fintype ι] {w h : ℝ}
    (hw : 1 / Real.sqrt 2 ≤ w) (hw1 : w < 1)
    (hh : h < 1 / w + Real.sqrt (1 - w ^ 2))
    (center : ι → Point) (cos sin : ι → ℝ)
    (hcenter : ∀ i, center i ∈ RectangleScore.rectangle w h)
    (hcircle : ∀ i, (cos i) ^ 2 + (sin i) ^ 2 = 1)
    (hdisj :
      Pairwise
        (fun i j =>
          Disjoint (openUnitSquare (center i) (cos i) (sin i))
            (openUnitSquare (center j) (cos j) (sin j)))) :
    Fintype.card ι ≤ 3 :=
  card_le_three_of_openUnitSquare_centers_in_wide_strip_of_centerArea
    (centerAreaCompactBranch_of_axisAlignedCentralCompactBranch haxis)
    hw hw1 hh center cos sin hcenter hcircle hdisj

/--
Concrete guardrail for the remaining upper-right central-crossing branch.

The right/above side-supported placements of the second outside square cannot
be discharged from center-coordinate inequalities alone.  The rational centers
`B = (3 / 5, 4 / 5)` and `C = (1, -1 / 5)` satisfy the upper-right annular
constraints for `B`, put `C` on the right side, have all three squared side
lengths in `[1, 2)`, and form a non-obtuse triangle, but their center-triangle
area is still `< 1 / 2`.
-/
theorem upperRight_rightSide_scalar_shortcut_counterexample :
    ∃ B C : Point,
      1 ≤ B.1 ^ 2 + B.2 ^ 2 ∧
      B.1 ^ 2 + B.2 ^ 2 < 2 ∧
      (1 : ℝ) / 2 ≤ B.1 ∧
      0 ≤ B.2 ∧
      1 ≤ C.1 ∧
      C.1 ^ 2 + C.2 ^ 2 < 2 ∧
      1 ≤ sqDistance B C ∧
      sqDistance B C < 2 ∧
      NonobtuseTriangle ((0, 0) : Point) B C ∧
      triangleArea ((0, 0) : Point) B C < (1 : ℝ) / 2 := by
  refine ⟨((3 / 5, 4 / 5) : Point), ((1, -1 / 5) : Point), ?_⟩
  constructor <;> norm_num [sqDistance, NonobtuseTriangle, dotAt,
    triangleArea, twiceTriangleArea, signedTwiceTriangleArea]

/--
Coordinate-swapped version of
`upperRight_rightSide_scalar_shortcut_counterexample`.

The same scalar shortcut also fails when the second center is on the upper
side: `B = (4 / 5, 3 / 5)` and `C = (-1 / 5, 1)` satisfy the corresponding
center-only hypotheses but still have area `< 1 / 2`.
-/
theorem upperRight_upperSide_scalar_shortcut_counterexample :
    ∃ B C : Point,
      1 ≤ B.1 ^ 2 + B.2 ^ 2 ∧
      B.1 ^ 2 + B.2 ^ 2 < 2 ∧
      (1 : ℝ) / 2 ≤ B.1 ∧
      0 ≤ B.2 ∧
      1 ≤ C.2 ∧
      C.1 ^ 2 + C.2 ^ 2 < 2 ∧
      1 ≤ sqDistance B C ∧
      sqDistance B C < 2 ∧
      NonobtuseTriangle ((0, 0) : Point) B C ∧
      triangleArea ((0, 0) : Point) B C < (1 : ℝ) / 2 := by
  refine ⟨((4 / 5, 3 / 5) : Point), ((-1 / 5, 1) : Point), ?_⟩
  constructor <;> norm_num [sqDistance, NonobtuseTriangle, dotAt,
    triangleArea, twiceTriangleArea, signedTwiceTriangleArea]

/--
Concrete guardrail for the normalized central-square compact branch.

For arbitrary rotated outside squares, disjointness from the normalized
axis-aligned central square does not imply that the outside square lies beyond
one of the four side-supporting lines.  A `45`-degree square centered at
`(7 / 8, 7 / 8)` is disjoint from the central open unit square and has center
distance `< sqrt 2`, but it crosses both the right and upper supporting lines
while its center itself rules out the left and lower side-support alternatives.
-/
theorem axisAlignedCentral_sideSupport_counterexample :
    ∃ (P : Point) (r : ℝ),
      r ^ 2 + r ^ 2 = 1 ∧
      Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
        (openUnitSquare P r r) ∧
      sqDistance ((0, 0) : Point) P < 2 ∧
      ¬ (∀ {z : Point}, z ∈ openUnitSquare P r r → (1 : ℝ) / 2 ≤ z.1) ∧
      ¬ (∀ {z : Point}, z ∈ openUnitSquare P r r → z.1 ≤ -(1 : ℝ) / 2) ∧
      ¬ (∀ {z : Point}, z ∈ openUnitSquare P r r → (1 : ℝ) / 2 ≤ z.2) ∧
      ¬ (∀ {z : Point}, z ∈ openUnitSquare P r r → z.2 ≤ -(1 : ℝ) / 2) := by
  let r : ℝ := Real.sqrt 2 / 2
  let u : ℝ := (7 : ℝ) / 8
  let P : Point := (u, u)
  refine ⟨P, r, ?_⟩
  have hr_nonneg : 0 ≤ r := by
    dsimp [r]
    positivity
  have hr_pos : 0 < r := by
    dsimp [r]
    positivity
  have hr_sq : r ^ 2 = (1 : ℝ) / 2 := by
    dsimp [r]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hcircle : r ^ 2 + r ^ 2 = 1 := by
    nlinarith
  have hr_lt_three_fourths : r < (3 : ℝ) / 4 := by
    by_contra hnot
    have hge : (3 : ℝ) / 4 ≤ r := le_of_not_gt hnot
    have hsqge : ((3 : ℝ) / 4) ^ 2 ≤ r ^ 2 :=
      (sq_le_sq₀ (by norm_num) hr_nonneg).2 hge
    nlinarith
  have hcentralP :
      Disjoint (openUnitSquare ((0, 0) : Point) 1 0)
        (openUnitSquare P r r) := by
    rw [Set.disjoint_left]
    intro z hz0 hzP
    rcases (by simpa [openUnitSquare] using hz0) with ⟨hx0, hy0⟩
    have hz0x : z.1 < (1 : ℝ) / 2 := by
      simpa [one_div] using (abs_lt.mp hx0).2
    have hz0y : z.2 < (1 : ℝ) / 2 := by
      simpa [one_div] using (abs_lt.mp hy0).2
    have hsum0 : z.1 + z.2 < 1 := by linarith
    rcases (by simpa [P, openUnitSquare] using hzP) with ⟨hxP, _hyP⟩
    let X : ℝ := (z.1 - u) * r + (z.2 - u) * r
    have hX_lower : -((1 : ℝ) / 2) < X := by
      have hxP' : |X| < (1 : ℝ) / 2 := by
        simpa [X, P] using hxP
      exact (abs_lt.mp hxP').1
    have hmul : (-((1 : ℝ) / 2)) * r < X * r :=
      mul_lt_mul_of_pos_right hX_lower hr_pos
    have hrel : X * r = (z.1 + z.2 - 2 * u) / 2 := by
      dsimp [X]
      nlinarith
    have hsumP : 1 < z.1 + z.2 := by
      rw [hrel] at hmul
      dsimp [u] at hmul
      nlinarith
    linarith
  have hPsmall : sqDistance ((0, 0) : Point) P < 2 := by
    dsimp [sqDistance, P, u]
    norm_num
  have hright_cross :
      ((1 / 3, u) : Point) ∈ openUnitSquare P r r := by
    dsimp [openUnitSquare, P, u]
    constructor
    · have hnonpos :
          ((1 : ℝ) / 3 - 7 / 8) * r + (7 / 8 - 7 / 8) * r ≤ 0 := by
        nlinarith [hr_nonneg]
      rw [abs_of_nonpos hnonpos]
      nlinarith
    · have hnonneg :
          -((1 : ℝ) / 3 - 7 / 8) * r + (7 / 8 - 7 / 8) * r ≥ 0 := by
        nlinarith [hr_nonneg]
      rw [abs_of_nonneg hnonneg]
      nlinarith
  have habove_cross :
      ((u, 1 / 3) : Point) ∈ openUnitSquare P r r := by
    dsimp [openUnitSquare, P, u]
    constructor
    · have hnonpos :
          ((7 : ℝ) / 8 - 7 / 8) * r + (1 / 3 - 7 / 8) * r ≤ 0 := by
        nlinarith [hr_nonneg]
      rw [abs_of_nonpos hnonpos]
      nlinarith
    · have hnonpos :
          -((7 : ℝ) / 8 - 7 / 8) * r + (1 / 3 - 7 / 8) * r ≤ 0 := by
        nlinarith [hr_nonneg]
      rw [abs_of_nonpos hnonpos]
      nlinarith
  have hcenter_mem : P ∈ openUnitSquare P r r := by
    dsimp [openUnitSquare]
    constructor <;> norm_num
  have hnot_right :
      ¬ (∀ {z : Point}, z ∈ openUnitSquare P r r → (1 : ℝ) / 2 ≤ z.1) := by
    intro hright
    have hle := hright (z := ((1 / 3, u) : Point)) hright_cross
    dsimp at hle
    norm_num at hle
  have hnot_left :
      ¬ (∀ {z : Point}, z ∈ openUnitSquare P r r → z.1 ≤ -(1 : ℝ) / 2) := by
    intro hleft
    have hle := hleft (z := P) hcenter_mem
    dsimp [P, u] at hle
    norm_num at hle
  have hnot_above :
      ¬ (∀ {z : Point}, z ∈ openUnitSquare P r r → (1 : ℝ) / 2 ≤ z.2) := by
    intro habove
    have hle := habove (z := ((u, 1 / 3) : Point)) habove_cross
    dsimp at hle
    norm_num at hle
  have hnot_below :
      ¬ (∀ {z : Point}, z ∈ openUnitSquare P r r → z.2 ≤ -(1 : ℝ) / 2) := by
    intro hbelow
    have hle := hbelow (z := P) hcenter_mem
    dsimp [P, u] at hle
    norm_num at hle
  exact ⟨hcircle, hcentralP, hPsmall, hnot_right, hnot_left, hnot_above,
    hnot_below⟩

/--
Concrete guardrail for the adjacent-side center-area reduction.

The right/upper coordinate gap used by the checked extremal determinant branch
is only a sufficient endpoint; it is not forced directly by rotated
adjacent-side disjointness.  Two `45`-degree outside squares with centers
`(1 / 2 + sqrt 2 / 2, 1 / 4)` and `(1 / 4, 1 / 2 + sqrt 2 / 2)` are beyond the
right/upper supporting sides of the normalized central square, mutually
interior-disjoint, and still fail both coordinate gaps.
-/
theorem adjacentRightAbove_coordinate_gap_counterexample :
    ∃ (B C : Point) (r : ℝ),
      r ^ 2 + r ^ 2 = 1 ∧
      (∀ {z : Point}, z ∈ openUnitSquare B r r → (1 : ℝ) / 2 ≤ z.1) ∧
      (∀ {z : Point}, z ∈ openUnitSquare C r r → (1 : ℝ) / 2 ≤ z.2) ∧
      Disjoint (openUnitSquare ((0, 0) : Point) 1 0) (openUnitSquare B r r) ∧
      Disjoint (openUnitSquare ((0, 0) : Point) 1 0) (openUnitSquare C r r) ∧
      Disjoint (openUnitSquare B r r) (openUnitSquare C r r) ∧
      sqDistance ((0, 0) : Point) B < 2 ∧
      sqDistance ((0, 0) : Point) C < 2 ∧
      sqDistance B C < 2 ∧
      NonobtuseTriangle ((0, 0) : Point) B C ∧
      ¬ (1 ≤ B.1 - C.1 ∨ 1 ≤ C.2 - B.2) ∧
      (1 : ℝ) / 2 < triangleArea ((0, 0) : Point) B C := by
  let r : ℝ := Real.sqrt 2 / 2
  let a : ℝ := (1 : ℝ) / 2 + r
  let t : ℝ := (1 : ℝ) / 4
  let B : Point := (a, t)
  let C : Point := (t, a)
  refine ⟨B, C, r, ?_⟩
  have hr_nonneg : 0 ≤ r := by
    dsimp [r]
    positivity
  have hr_pos : 0 < r := by
    dsimp [r]
    positivity
  have hr_sq : r ^ 2 = (1 : ℝ) / 2 := by
    dsimp [r]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hcircle : r ^ 2 + r ^ 2 = 1 := by
    nlinarith
  have hr_lt_one : r < 1 := by
    by_contra hnot
    have hge : (1 : ℝ) ≤ r := le_of_not_gt hnot
    have hsqge : (1 : ℝ) ^ 2 ≤ r ^ 2 :=
      (sq_le_sq₀ (by norm_num) hr_nonneg).2 hge
    nlinarith
  have hr_lt_three_fourths : r < (3 : ℝ) / 4 := by
    by_contra hnot
    have hge : (3 : ℝ) / 4 ≤ r := le_of_not_gt hnot
    have hsqge : ((3 : ℝ) / 4) ^ 2 ≤ r ^ 2 :=
      (sq_le_sq₀ (by norm_num) hr_nonneg).2 hge
    nlinarith
  have hr_lt_seven_eighths : r < (7 : ℝ) / 8 := by
    linarith
  have hr_gt_five_sixteenths : (5 : ℝ) / 16 < r := by
    by_contra hnot
    have hle : r ≤ (5 : ℝ) / 16 := le_of_not_gt hnot
    have hsqle : r ^ 2 ≤ ((5 : ℝ) / 16) ^ 2 :=
      (sq_le_sq₀ hr_nonneg (by norm_num)).2 hle
    nlinarith
  have hB_right :
      ∀ {z : Point}, z ∈ openUnitSquare B r r → (1 : ℝ) / 2 ≤ z.1 := by
    intro z hz
    rcases (by simpa [B, openUnitSquare] using hz) with ⟨hx, hy⟩
    let X : ℝ := (z.1 - a) * r + (z.2 - t) * r
    let Y : ℝ := -(z.1 - a) * r + (z.2 - t) * r
    have hx' : |X| < (1 : ℝ) / 2 := by
      simpa [X, B] using hx
    have hy' : |Y| < (1 : ℝ) / 2 := by
      simpa [Y, B] using hy
    have hX_lower : -((1 : ℝ) / 2) < X := (abs_lt.mp hx').1
    have hY_upper : Y < (1 : ℝ) / 2 := (abs_lt.mp hy').2
    have hdiff : -1 < X - Y := by linarith
    have hmul : (-1 : ℝ) * r < (X - Y) * r :=
      mul_lt_mul_of_pos_right hdiff hr_pos
    have hrel : (X - Y) * r = z.1 - a := by
      dsimp [X, Y]
      nlinarith
    have hz_gt : (1 : ℝ) / 2 < z.1 := by
      rw [hrel] at hmul
      dsimp [a] at hmul
      nlinarith
    exact le_of_lt hz_gt
  have hC_above :
      ∀ {z : Point}, z ∈ openUnitSquare C r r → (1 : ℝ) / 2 ≤ z.2 := by
    intro z hz
    rcases (by simpa [C, openUnitSquare] using hz) with ⟨hx, hy⟩
    let X : ℝ := (z.1 - t) * r + (z.2 - a) * r
    let Y : ℝ := -(z.1 - t) * r + (z.2 - a) * r
    have hx' : |X| < (1 : ℝ) / 2 := by
      simpa [X, C] using hx
    have hy' : |Y| < (1 : ℝ) / 2 := by
      simpa [Y, C] using hy
    have hX_lower : -((1 : ℝ) / 2) < X := (abs_lt.mp hx').1
    have hY_lower : -((1 : ℝ) / 2) < Y := (abs_lt.mp hy').1
    have hsum : -1 < X + Y := by linarith
    have hmul : (-1 : ℝ) * r < (X + Y) * r :=
      mul_lt_mul_of_pos_right hsum hr_pos
    have hrel : (X + Y) * r = z.2 - a := by
      dsimp [X, Y]
      nlinarith
    have hz_gt : (1 : ℝ) / 2 < z.2 := by
      rw [hrel] at hmul
      dsimp [a] at hmul
      nlinarith
    exact le_of_lt hz_gt
  have hcentralB :
      Disjoint (openUnitSquare ((0, 0) : Point) 1 0) (openUnitSquare B r r) := by
    rw [Set.disjoint_left]
    intro z hz0 hzB
    rcases (by simpa [openUnitSquare] using hz0) with ⟨hx0, _hy0⟩
    have hz0x : z.1 < (1 : ℝ) / 2 := by
      simpa [one_div] using (abs_lt.mp hx0).2
    have hzBx : (1 : ℝ) / 2 ≤ z.1 := hB_right hzB
    linarith
  have hcentralC :
      Disjoint (openUnitSquare ((0, 0) : Point) 1 0) (openUnitSquare C r r) := by
    rw [Set.disjoint_left]
    intro z hz0 hzC
    rcases (by simpa [openUnitSquare] using hz0) with ⟨_hx0, hy0⟩
    have hz0y : z.2 < (1 : ℝ) / 2 := by
      simpa [one_div] using (abs_lt.mp hy0).2
    have hzCy : (1 : ℝ) / 2 ≤ z.2 := hC_above hzC
    linarith
  have hBC :
      Disjoint (openUnitSquare B r r) (openUnitSquare C r r) := by
    apply disjoint_openUnitSquare_same_orientation_of_secondCoord_sep
    have hnonneg :
        0 ≤ -(C.1 - B.1) * r + (C.2 - B.2) * r := by
      dsimp [B, C, a, t]
      nlinarith
    rw [abs_of_nonneg hnonneg]
    dsimp [B, C, a, t]
    nlinarith
  have hBsmall : sqDistance ((0, 0) : Point) B < 2 := by
    dsimp [sqDistance, B, a, t]
    nlinarith
  have hCsmall : sqDistance ((0, 0) : Point) C < 2 := by
    dsimp [sqDistance, C, a, t]
    nlinarith
  have hBCsmall : sqDistance B C < 2 := by
    dsimp [sqDistance, B, C, a, t]
    nlinarith
  have hnonobtuse : NonobtuseTriangle ((0, 0) : Point) B C := by
    constructor
    · dsimp [dotAt, B, C, a, t]
      nlinarith
    constructor
    · dsimp [dotAt, B, C, a, t]
      nlinarith
    · dsimp [dotAt, B, C, a, t]
      nlinarith
  have hnot_gap : ¬ (1 ≤ B.1 - C.1 ∨ 1 ≤ C.2 - B.2) := by
    intro hgap
    have hd_lt : a - t < 1 := by
      dsimp [a, t]
      linarith
    rcases hgap with hgap | hgap
    · dsimp [B, C] at hgap
      linarith
    · dsimp [B, C] at hgap
      linarith
  have harea : (1 : ℝ) / 2 < triangleArea ((0, 0) : Point) B C := by
    unfold triangleArea twiceTriangleArea signedTwiceTriangleArea
    simp only [sub_zero]
    have hdet_pos : 0 < a * a - t * t := by
      dsimp [a, t]
      nlinarith
    rw [abs_of_pos hdet_pos]
    dsimp [B, C, a, t]
    nlinarith
  exact ⟨hcircle, hB_right, hC_above, hcentralB, hcentralC, hBC,
    hBsmall, hCsmall, hBCsmall, hnonobtuse, hnot_gap, harea⟩

/--
The `r = 1` case of Proposition `prop:two-column-odd-chain`, used for the
construction half of Theorem `thm:wide-three-square-sheared-threshold`.

The three centers are `(0, 0)`, `(0, 1 / w)`, and
`(w, sqrt (1 - w ^ 2))`; all three squares use the common side direction
`(w, sqrt (1 - w ^ 2))`.
-/
theorem wideStrip_three_openUnitSquares_construction
    {w h : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) (hh : 1 / w ≤ h) :
    let s : ℝ := Real.sqrt (1 - w ^ 2)
    (((0, 0) : Point) ∈ RectangleScore.rectangle w h) ∧
    (((0, 1 / w) : Point) ∈ RectangleScore.rectangle w h) ∧
    (((w, s) : Point) ∈ RectangleScore.rectangle w h) ∧
    w ^ 2 + s ^ 2 = 1 ∧
    Disjoint (openUnitSquare ((0, 0) : Point) w s)
      (openUnitSquare ((0, 1 / w) : Point) w s) ∧
    Disjoint (openUnitSquare ((0, 0) : Point) w s)
      (openUnitSquare ((w, s) : Point) w s) ∧
    Disjoint (openUnitSquare ((0, 1 / w) : Point) w s)
      (openUnitSquare ((w, s) : Point) w s) := by
  intro s
  have hne : w ≠ 0 := ne_of_gt hw0
  have hw_nonneg : 0 ≤ w := le_of_lt hw0
  have hh_nonneg : 0 ≤ h := by
    have hinv_pos : 0 < 1 / w := one_div_pos.mpr hw0
    linarith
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
  have hinv_ge_one : 1 ≤ 1 / w := by
    rw [le_div_iff₀ hw0]
    nlinarith
  have hs_le_one : s ≤ 1 := by
    rw [hs_def, Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 1)]
    nlinarith [sq_nonneg w]
  have hs_le_h : s ≤ h := by
    linarith
  have hL0 : ((0, 0) : Point) ∈ RectangleScore.rectangle w h := by
    change (0 : ℝ) ∈ Set.Icc (0 : ℝ) w ∧ (0 : ℝ) ∈ Set.Icc (0 : ℝ) h
    exact ⟨⟨by norm_num, hw_nonneg⟩, ⟨by norm_num, hh_nonneg⟩⟩
  have hL1 : ((0, 1 / w) : Point) ∈ RectangleScore.rectangle w h := by
    change (0 : ℝ) ∈ Set.Icc (0 : ℝ) w ∧ (1 / w : ℝ) ∈ Set.Icc (0 : ℝ) h
    exact ⟨⟨by norm_num, hw_nonneg⟩, ⟨le_of_lt (one_div_pos.mpr hw0), hh⟩⟩
  have hR0 : ((w, s) : Point) ∈ RectangleScore.rectangle w h := by
    change w ∈ Set.Icc (0 : ℝ) w ∧ s ∈ Set.Icc (0 : ℝ) h
    exact ⟨⟨hw_nonneg, le_rfl⟩, ⟨hs_nonneg, hs_le_h⟩⟩
  have hsep_L0_L1 :
      1 ≤ |-(((0, 1 / w) : Point).1 - ((0, 0) : Point).1) * s
          + (((0, 1 / w) : Point).2 - ((0, 0) : Point).2) * w| := by
    have hcalc :
        -(((0, 1 / w) : Point).1 - ((0, 0) : Point).1) * s
            + (((0, 1 / w) : Point).2 - ((0, 0) : Point).2) * w = 1 := by
      dsimp
      field_simp [hne]
      ring
    rw [hcalc, abs_one]
  have hsep_L0_R0 :
      1 ≤ |(((w, s) : Point).1 - ((0, 0) : Point).1) * w
          + (((w, s) : Point).2 - ((0, 0) : Point).2) * s| := by
    have hcalc :
        (((w, s) : Point).1 - ((0, 0) : Point).1) * w
            + (((w, s) : Point).2 - ((0, 0) : Point).2) * s = 1 := by
      dsimp
      nlinarith
    rw [hcalc, abs_one]
  have hsep_L1_R0 :
      1 ≤ |-(((w, s) : Point).1 - ((0, 1 / w) : Point).1) * s
          + (((w, s) : Point).2 - ((0, 1 / w) : Point).2) * w| := by
    have hcalc :
        -(((w, s) : Point).1 - ((0, 1 / w) : Point).1) * s
            + (((w, s) : Point).2 - ((0, 1 / w) : Point).2) * w = -1 := by
      dsimp
      field_simp [hne]
      ring
    rw [hcalc, abs_neg, abs_one]
  exact ⟨hL0, hL1, hR0, hcircle,
    disjoint_openUnitSquare_same_orientation_of_secondCoord_sep
      (p := ((0, 0) : Point)) (q := ((0, 1 / w) : Point))
      (c := w) (s := s) hsep_L0_L1,
    disjoint_openUnitSquare_same_orientation_of_firstCoord_sep
      (p := ((0, 0) : Point)) (q := ((w, s) : Point))
      (c := w) (s := s) hsep_L0_R0,
    disjoint_openUnitSquare_same_orientation_of_secondCoord_sep
      (p := ((0, 1 / w) : Point)) (q := ((w, s) : Point))
      (c := w) (s := s) hsep_L1_R0⟩

end ElementaryObstructions

end SquareFacts
