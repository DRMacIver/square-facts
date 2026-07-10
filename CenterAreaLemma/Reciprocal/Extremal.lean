import CenterAreaLemma.Reciprocal.FixedBranches
import CenterAreaLemma.Core

noncomputable section

open Set Module
open scoped EuclideanGeometry Topology

namespace CenterAreaLemma.Reciprocal

/-- The three frozen separating half-spaces, after translating the first
center to the origin. The cyclic edge vectors are `B`, `C - B`, and `-C`. -/
def FixedBranchConstraints
    (n₁ n₂ n₃ : Point) (H₁ H₂ H₃ : ℝ) (B C : Point) : Prop :=
  H₁ ≤ inner ℝ B n₁ ∧
    H₂ ≤ inner ℝ (C - B) n₂ ∧
      H₃ ≤ inner ℝ (-C) n₃

/-- A positive, subcritical fixed-branch configuration. -/
def FixedBranchCounterexample
    (n₁ n₂ n₃ : Point) (H₁ H₂ H₃ : ℝ) (B C : Point) : Prop :=
  FixedBranchConstraints n₁ n₂ n₃ H₁ H₂ H₃ B C ∧
    NonObtuseTriangle origin B C ∧
      0 < signedDoubleArea origin B C ∧
        signedDoubleArea origin B C < 1

/-- Strict versions of the three squared side inequalities. -/
def StrictlyAcuteTriangle (A B C : Point) : Prop :=
  dist A B ^ 2 + dist A C ^ 2 > dist B C ^ 2 ∧
    dist A B ^ 2 + dist B C ^ 2 > dist A C ^ 2 ∧
      dist A C ^ 2 + dist B C ^ 2 > dist A B ^ 2

/-- The data exposed by compact fixed-branch minimization. -/
structure FixedBranchMinimum
    (n₁ n₂ n₃ : Point) (H₁ H₂ H₃ D₀ : ℝ) where
  B : Point
  C : Point
  constraints : FixedBranchConstraints n₁ n₂ n₃ H₁ H₂ H₃ B C
  nonObtuse : NonObtuseTriangle origin B C
  area_pos : 0 < signedDoubleArea origin B C
  area_le_start : signedDoubleArea origin B C ≤ D₀
  area_lt_one : signedDoubleArea origin B C < 1
  side_ge_one :
    1 ≤ dist origin B ∧ 1 ≤ dist B C ∧ 1 ≤ dist origin C
  norm_lt_two : ‖B‖ < 2 ∧ ‖C‖ < 2
  acute : StrictlyAcuteTriangle origin B C
  minimal : ∀ B' C',
    FixedBranchCounterexample n₁ n₂ n₃ H₁ H₂ H₃ B' C' →
      signedDoubleArea origin B C ≤ signedDoubleArea origin B' C'

private theorem pair_sum_le_two_pair_products
    {alpha beta gamma : ℝ}
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta) (hgamma : 0 ≤ gamma)
    (halpha_beta : 1 ≤ alpha + beta)
    (halpha_gamma : 1 ≤ alpha + gamma) :
    beta + gamma ≤ 2 * (alpha * beta + alpha * gamma + beta * gamma) := by
  by_cases hhalf : (1 / 2 : ℝ) ≤ alpha
  · have hb : 0 ≤ (2 * alpha - 1) * beta :=
      mul_nonneg (by linarith) hbeta
    have hg : 0 ≤ (2 * alpha - 1) * gamma :=
      mul_nonneg (by linarith) hgamma
    have hbg : 0 ≤ beta * gamma := mul_nonneg hbeta hgamma
    nlinarith
  · have hu : 0 ≤ beta - (1 - alpha) := by linarith
    have hv : 0 ≤ gamma - (1 - alpha) := by linarith
    have huv : 0 ≤ (beta - (1 - alpha)) * (gamma - (1 - alpha)) :=
      mul_nonneg hu hv
    have haone : 0 ≤ alpha * (1 - alpha) :=
      mul_nonneg halpha (by linarith)
    nlinarith

private theorem side_sq_le_two_area_sq_scalar
    {x y z areaSq : ℝ}
    (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hx_nonobtuse : x ≤ y + z)
    (hy_nonobtuse : y ≤ x + z)
    (hz_nonobtuse : z ≤ x + y)
    (harea :
      4 * areaSq = 2 * x * y + 2 * x * z + 2 * y * z - x ^ 2 - y ^ 2 - z ^ 2) :
    x ≤ 2 * areaSq := by
  let alpha := (y + z - x) / 2
  let beta := (x + z - y) / 2
  let gamma := (x + y - z) / 2
  have halpha : 0 ≤ alpha := by dsimp [alpha]; linarith
  have hbeta : 0 ≤ beta := by dsimp [beta]; linarith
  have hgamma : 0 ≤ gamma := by dsimp [gamma]; linarith
  have hy_eq : y = alpha + gamma := by dsimp [alpha, gamma]; ring
  have hz_eq : z = alpha + beta := by dsimp [alpha, beta]; ring
  have hx_eq : x = beta + gamma := by dsimp [beta, gamma]; ring
  have harea_eq : areaSq = alpha * beta + alpha * gamma + beta * gamma := by
    dsimp [alpha, beta, gamma]
    nlinarith [harea]
  have hpair := pair_sum_le_two_pair_products halpha hbeta hgamma
    (by linarith [hz_eq, hz]) (by linarith [hy_eq, hy])
  linarith

/-- Heron's identity for the doubled signed area, written entirely in terms
of the three squared side lengths. -/
theorem signedDoubleArea_sq_heron (B C : Point) :
    4 * signedDoubleArea origin B C ^ 2 =
      2 * dist origin B ^ 2 * dist origin C ^ 2 +
        2 * dist origin B ^ 2 * dist B C ^ 2 +
        2 * dist origin C ^ 2 * dist B C ^ 2 -
        (dist origin B ^ 2) ^ 2 - (dist origin C ^ 2) ^ 2 -
          (dist B C ^ 2) ^ 2 := by
  have hgram := signedDoubleArea_sq_eq_gram origin B C
  have hsub := norm_sub_sq_real B C
  simp [origin, dist_eq_norm] at hgram ⊢
  nlinarith [hgram, hsub]

/-- A unit-normal half-space with threshold at least one forces its edge to
have length at least one. -/
theorem norm_ge_one_of_fixed_halfspace
    {n d : Point} {H : ℝ}
    (hn : ‖n‖ = (1 : ℝ)) (hH : 1 ≤ H) (hhold : H ≤ inner ℝ d n) :
    1 ≤ ‖d‖ := by
  have hinner : inner ℝ d n ≤ ‖d‖ * ‖n‖ := real_inner_le_norm d n
  rw [hn, mul_one] at hinner
  linarith

/-- The three frozen branch inequalities force all center distances to be at
least one. -/
theorem fixedBranchConstraints_side_ge_one
    {n₁ n₂ n₃ : Point} {H₁ H₂ H₃ : ℝ} {B C : Point}
    (hn₁ : ‖n₁‖ = (1 : ℝ)) (hn₂ : ‖n₂‖ = (1 : ℝ)) (hn₃ : ‖n₃‖ = (1 : ℝ))
    (hH₁ : 1 ≤ H₁) (hH₂ : 1 ≤ H₂) (hH₃ : 1 ≤ H₃)
    (hconstraints : FixedBranchConstraints n₁ n₂ n₃ H₁ H₂ H₃ B C) :
    1 ≤ dist origin B ∧ 1 ≤ dist B C ∧ 1 ≤ dist origin C := by
  rcases hconstraints with ⟨h₁, h₂, h₃⟩
  have hB := norm_ge_one_of_fixed_halfspace hn₁ hH₁ h₁
  have hCB := norm_ge_one_of_fixed_halfspace hn₂ hH₂ h₂
  have hC := norm_ge_one_of_fixed_halfspace hn₃ hH₃ h₃
  constructor
  · simpa [origin, dist_eq_norm] using hB
  constructor
  · simpa [dist_eq_norm, norm_sub_rev] using hCB
  · simpa [origin, dist_eq_norm] using hC

/-- In a nonobtuse triangle whose sides are all at least one, every squared
side is at most twice the squared doubled area. -/
theorem side_sq_le_two_signedDoubleArea_sq
    {B C : Point}
    (hsides : 1 ≤ dist origin B ∧ 1 ≤ dist B C ∧ 1 ≤ dist origin C)
    (hnonobtuse : NonObtuseTriangle origin B C) :
    dist origin B ^ 2 ≤ 2 * signedDoubleArea origin B C ^ 2 ∧
      dist B C ^ 2 ≤ 2 * signedDoubleArea origin B C ^ 2 ∧
        dist origin C ^ 2 ≤ 2 * signedDoubleArea origin B C ^ 2 := by
  rcases hsides with ⟨hB, hBC, hC⟩
  rcases hnonobtuse with ⟨hA, hBangle, hCangle⟩
  have hBsq : 1 ≤ dist origin B ^ 2 := by nlinarith [sq_nonneg (dist origin B - 1)]
  have hBCsq : 1 ≤ dist B C ^ 2 := by nlinarith [sq_nonneg (dist B C - 1)]
  have hCsq : 1 ≤ dist origin C ^ 2 := by nlinarith [sq_nonneg (dist origin C - 1)]
  have hheron := signedDoubleArea_sq_heron B C
  constructor
  · exact side_sq_le_two_area_sq_scalar hCsq hBCsq
      (by linarith [hCangle]) (by linarith [hBangle]) (by linarith [hA]) hheron
  constructor
  · exact side_sq_le_two_area_sq_scalar hBsq hCsq
      (by linarith [hA]) (by linarith [hCangle]) (by linarith [hBangle]) (by
      nlinarith [hheron])
  · exact side_sq_le_two_area_sq_scalar hBsq hBCsq
      (by linarith [hBangle]) (by linarith [hA]) (by linarith [hCangle]) (by
      nlinarith [hheron])

private theorem strict_triangle_slacks_scalar
    {x y z areaSq : ℝ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (harea_lt : areaSq < 1)
    (hx_nonobtuse : x ≤ y + z)
    (hy_nonobtuse : y ≤ x + z)
    (hz_nonobtuse : z ≤ x + y)
    (harea :
      4 * areaSq = 2 * x * y + 2 * x * z + 2 * y * z - x ^ 2 - y ^ 2 - z ^ 2) :
    x < y + z ∧ y < x + z ∧ z < x + y := by
  have hxy_nonneg : 0 ≤ (x - 1) * (y - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have hxz_nonneg : 0 ≤ (x - 1) * (z - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have hyz_nonneg : 0 ≤ (y - 1) * (z - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have hxy : 1 ≤ x * y := by nlinarith
  have hxz : 1 ≤ x * z := by nlinarith
  have hyz : 1 ≤ y * z := by nlinarith
  constructor
  · by_contra h
    have heq : x = y + z := by linarith
    nlinarith [harea, hyz]
  constructor
  · by_contra h
    have heq : y = x + z := by linarith
    nlinarith [harea, hxz]
  · by_contra h
    have heq : z = x + y := by linarith
    nlinarith [harea, hxy]

/-- Subcritical doubled area upgrades a nonobtuse unit-separated triangle to
a strictly acute triangle. -/
theorem strictlyAcute_of_nonObtuse_of_sides_ge_one_of_area_lt_one
    {B C : Point}
    (hsides : 1 ≤ dist origin B ∧ 1 ≤ dist B C ∧ 1 ≤ dist origin C)
    (hnonobtuse : NonObtuseTriangle origin B C)
    (harea_nonneg : 0 ≤ signedDoubleArea origin B C)
    (harea_lt : signedDoubleArea origin B C < 1) :
    StrictlyAcuteTriangle origin B C := by
  rcases hsides with ⟨hB, hBC, hC⟩
  rcases hnonobtuse with ⟨hA, hBangle, hCangle⟩
  have hBsq : 1 ≤ dist origin B ^ 2 := by nlinarith [sq_nonneg (dist origin B - 1)]
  have hBCsq : 1 ≤ dist B C ^ 2 := by nlinarith [sq_nonneg (dist B C - 1)]
  have hCsq : 1 ≤ dist origin C ^ 2 := by nlinarith [sq_nonneg (dist origin C - 1)]
  have harea_sq_lt : signedDoubleArea origin B C ^ 2 < 1 := by nlinarith
  have hstrict := strict_triangle_slacks_scalar hBsq hCsq hBCsq harea_sq_lt
    (by linarith [hCangle]) (by linarith [hBangle]) (by linarith [hA])
    (signedDoubleArea_sq_heron B C)
  exact ⟨by linarith [hstrict.2.2], by linarith [hstrict.2.1], by linarith [hstrict.1]⟩

/-- The side bound used to put every subcritical fixed-branch configuration
inside one fixed compact ball. -/
theorem norm_lt_two_of_fixedBranchCounterexample
    {n₁ n₂ n₃ : Point} {H₁ H₂ H₃ : ℝ} {B C : Point}
    (hn₁ : ‖n₁‖ = (1 : ℝ)) (hn₂ : ‖n₂‖ = (1 : ℝ)) (hn₃ : ‖n₃‖ = (1 : ℝ))
    (hH₁ : 1 ≤ H₁) (hH₂ : 1 ≤ H₂) (hH₃ : 1 ≤ H₃)
    (hconstraints : FixedBranchConstraints n₁ n₂ n₃ H₁ H₂ H₃ B C)
    (hnonobtuse : NonObtuseTriangle origin B C)
    (harea_nonneg : 0 ≤ signedDoubleArea origin B C)
    (harea_lt : signedDoubleArea origin B C < 1) :
    ‖B‖ < 2 ∧ ‖C‖ < 2 := by
  have hsides := fixedBranchConstraints_side_ge_one hn₁ hn₂ hn₃
    hH₁ hH₂ hH₃ hconstraints
  have hsq := side_sq_le_two_signedDoubleArea_sq hsides hnonobtuse
  have harea_sq_lt : signedDoubleArea origin B C ^ 2 < 1 := by nlinarith
  have hBsq : ‖B‖ ^ 2 < 2 := by
    simpa [origin, dist_eq_norm] using lt_of_le_of_lt hsq.1 (by nlinarith)
  have hCsq : ‖C‖ ^ 2 < 2 := by
    simpa [origin, dist_eq_norm] using lt_of_le_of_lt hsq.2.2 (by nlinarith)
  constructor <;> nlinarith [norm_nonneg B, norm_nonneg C]

private theorem continuous_signedDoubleArea_pair :
    Continuous (fun p : Point × Point ↦ signedDoubleArea origin p.1 p.2) := by
  simp only [signedDoubleArea, origin]
  fun_prop

private theorem isClosed_fixedBranchConstraints
    (n₁ n₂ n₃ : Point) (H₁ H₂ H₃ : ℝ) :
    IsClosed {p : Point × Point |
      FixedBranchConstraints n₁ n₂ n₃ H₁ H₂ H₃ p.1 p.2} := by
  unfold FixedBranchConstraints
  have hcont₁ : Continuous (fun p : Point × Point ↦ inner ℝ p.1 n₁) :=
    continuous_fst.inner continuous_const
  have hcont₂ : Continuous (fun p : Point × Point ↦ inner ℝ (p.2 - p.1) n₂) :=
    (continuous_snd.sub continuous_fst).inner continuous_const
  have hcont₃ : Continuous (fun p : Point × Point ↦ inner ℝ (-p.2) n₃) :=
    continuous_snd.neg.inner continuous_const
  exact (isClosed_le continuous_const hcont₁).inter
    ((isClosed_le continuous_const hcont₂).inter
      (isClosed_le continuous_const hcont₃))

private theorem isClosed_nonObtuseTriangle_origin :
    IsClosed {p : Point × Point | NonObtuseTriangle origin p.1 p.2} := by
  unfold NonObtuseTriangle
  have hdistB : Continuous (fun p : Point × Point ↦ dist origin p.1) :=
    continuous_const.dist continuous_fst
  have hdistC : Continuous (fun p : Point × Point ↦ dist origin p.2) :=
    continuous_const.dist continuous_snd
  have hdistBC : Continuous (fun p : Point × Point ↦ dist p.1 p.2) :=
    continuous_fst.dist continuous_snd
  exact (isClosed_le (hdistBC.pow 2) ((hdistB.pow 2).add (hdistC.pow 2))).inter
    ((isClosed_le (hdistC.pow 2) ((hdistB.pow 2).add (hdistBC.pow 2))).inter
      (isClosed_le (hdistB.pow 2) ((hdistC.pow 2).add (hdistBC.pow 2))))

/-- Closed sublevel set on which fixed-branch area minimization is performed. -/
def fixedBranchMinimizationSet
    (n₁ n₂ n₃ : Point) (H₁ H₂ H₃ D₀ : ℝ) : Set (Point × Point) :=
  (Metric.closedBall origin 2 ×ˢ Metric.closedBall origin 2) ∩
    {p : Point × Point |
      FixedBranchConstraints n₁ n₂ n₃ H₁ H₂ H₃ p.1 p.2 ∧
        NonObtuseTriangle origin p.1 p.2 ∧
          0 ≤ signedDoubleArea origin p.1 p.2 ∧
            signedDoubleArea origin p.1 p.2 ≤ D₀}

theorem fixedBranchMinimizationSet_isCompact
    (n₁ n₂ n₃ : Point) (H₁ H₂ H₃ D₀ : ℝ) :
    IsCompact (fixedBranchMinimizationSet n₁ n₂ n₃ H₁ H₂ H₃ D₀) := by
  apply ((isCompact_closedBall origin 2).prod (isCompact_closedBall origin 2)).inter_right
  exact (isClosed_fixedBranchConstraints n₁ n₂ n₃ H₁ H₂ H₃).inter
    (isClosed_nonObtuseTriangle_origin.inter
      ((isClosed_le continuous_const continuous_signedDoubleArea_pair).inter
        (isClosed_le continuous_signedDoubleArea_pair continuous_const)))

/-- Compact minimization for one fixed choice of the three separating
half-spaces. The returned triangle minimizes positive signed doubled area
among all subcritical configurations satisfying those same branches. -/
theorem exists_fixedBranchMinimum
    (n₁ n₂ n₃ : Point) (H₁ H₂ H₃ : ℝ) (B₀ C₀ : Point)
    (hn₁ : ‖n₁‖ = (1 : ℝ)) (hn₂ : ‖n₂‖ = (1 : ℝ)) (hn₃ : ‖n₃‖ = (1 : ℝ))
    (hH₁ : 1 ≤ H₁) (hH₂ : 1 ≤ H₂) (hH₃ : 1 ≤ H₃)
    (hconstraints₀ : FixedBranchConstraints n₁ n₂ n₃ H₁ H₂ H₃ B₀ C₀)
    (hnonobtuse₀ : NonObtuseTriangle origin B₀ C₀)
    (harea₀_pos : 0 < signedDoubleArea origin B₀ C₀)
    (harea₀_lt : signedDoubleArea origin B₀ C₀ < 1) :
    Nonempty (FixedBranchMinimum n₁ n₂ n₃ H₁ H₂ H₃
      (signedDoubleArea origin B₀ C₀)) := by
  let D₀ := signedDoubleArea origin B₀ C₀
  let K := fixedBranchMinimizationSet n₁ n₂ n₃ H₁ H₂ H₃ D₀
  have hnorm₀ := norm_lt_two_of_fixedBranchCounterexample hn₁ hn₂ hn₃
    hH₁ hH₂ hH₃ hconstraints₀ hnonobtuse₀ harea₀_pos.le harea₀_lt
  have hstart_mem : (B₀, C₀) ∈ K := by
    refine ⟨⟨?_, ?_⟩, hconstraints₀, hnonobtuse₀, harea₀_pos.le, le_rfl⟩
    · simpa [Metric.mem_closedBall, origin, dist_eq_norm] using hnorm₀.1.le
    · simpa [Metric.mem_closedBall, origin, dist_eq_norm] using hnorm₀.2.le
  have hKcompact : IsCompact K :=
    fixedBranchMinimizationSet_isCompact n₁ n₂ n₃ H₁ H₂ H₃ D₀
  obtain ⟨p, hpK, hpmin⟩ := hKcompact.exists_isMinOn
    ⟨(B₀, C₀), hstart_mem⟩ continuous_signedDoubleArea_pair.continuousOn
  rcases hpK with ⟨_hpball, hpconstraints, hpnonobtuse, hparea_nonneg, hparea_le⟩
  have hpsides := fixedBranchConstraints_side_ge_one hn₁ hn₂ hn₃
    hH₁ hH₂ hH₃ hpconstraints
  have hparea_lt : signedDoubleArea origin p.1 p.2 < 1 :=
    lt_of_le_of_lt hparea_le harea₀_lt
  have hpsq := side_sq_le_two_signedDoubleArea_sq hpsides hpnonobtuse
  have hparea_pos : 0 < signedDoubleArea origin p.1 p.2 := by
    have hside_sq : 1 ≤ dist origin p.1 ^ 2 := by
      nlinarith [hpsides.1, sq_nonneg (dist origin p.1 - 1)]
    nlinarith [hpsq.1]
  have hpnorm := norm_lt_two_of_fixedBranchCounterexample hn₁ hn₂ hn₃
    hH₁ hH₂ hH₃ hpconstraints hpnonobtuse hparea_nonneg hparea_lt
  have hpacute := strictlyAcute_of_nonObtuse_of_sides_ge_one_of_area_lt_one
    hpsides hpnonobtuse hparea_nonneg hparea_lt
  have hpmin' : ∀ q ∈ K,
      signedDoubleArea origin p.1 p.2 ≤ signedDoubleArea origin q.1 q.2 := by
    simpa [IsMinOn, IsMinFilter] using hpmin
  refine ⟨
    { B := p.1
      C := p.2
      constraints := hpconstraints
      nonObtuse := hpnonobtuse
      area_pos := hparea_pos
      area_le_start := hparea_le
      area_lt_one := hparea_lt
      side_ge_one := hpsides
      norm_lt_two := hpnorm
      acute := hpacute
      minimal := ?_ }⟩
  intro B' C' hcandidate
  rcases hcandidate with ⟨hconstraints', hnonobtuse', harea'_pos, harea'_lt⟩
  by_cases harea'_le : signedDoubleArea origin B' C' ≤ D₀
  · have hnorm' := norm_lt_two_of_fixedBranchCounterexample hn₁ hn₂ hn₃
      hH₁ hH₂ hH₃ hconstraints' hnonobtuse' harea'_pos.le harea'_lt
    apply hpmin' (B', C')
    refine ⟨⟨?_, ?_⟩, hconstraints', hnonobtuse', harea'_pos.le, harea'_le⟩
    · simpa [Metric.mem_closedBall, origin, dist_eq_norm] using hnorm'.1.le
    · simpa [Metric.mem_closedBall, origin, dist_eq_norm] using hnorm'.2.le
  · exact hparea_le.trans (le_of_not_ge harea'_le)

end CenterAreaLemma.Reciprocal
