import CenterAreaLemma.Core
import CenterAreaLemma.Reciprocal.Forces

noncomputable section

open Module
open scoped EuclideanGeometry

namespace CenterAreaLemma.Reciprocal

/-- The determinant of two vectors in the oriented coordinate plane. -/
def planarDet (u v : Point) : ℝ :=
  xCoord u * heightAboveXAxis v - heightAboveXAxis u * xCoord v

/-- Rotation by `sigma * pi / 2`.  In applications `sigma` is `1` or `-1`. -/
def quarterTurn (sigma : ℝ) (v : Point) : Point :=
  point (-sigma * heightAboveXAxis v) (sigma * xCoord v)

@[simp] theorem xCoord_quarterTurn (sigma : ℝ) (v : Point) :
    xCoord (quarterTurn sigma v) = -sigma * heightAboveXAxis v := by
  simp [quarterTurn, xCoord, point]

@[simp] theorem heightAboveXAxis_quarterTurn (sigma : ℝ) (v : Point) :
    heightAboveXAxis (quarterTurn sigma v) = sigma * xCoord v := by
  simp [quarterTurn, heightAboveXAxis, point]

theorem inner_eq_planar_coords (u v : Point) :
    inner ℝ u v =
      xCoord u * xCoord v + heightAboveXAxis u * heightAboveXAxis v := by
  simpa [xCoord, heightAboveXAxis] using inner_eq_coords u v

theorem inner_quarterTurn_left (sigma : ℝ) (u v : Point) :
    inner ℝ (quarterTurn sigma u) v = sigma * planarDet u v := by
  rw [inner_eq_planar_coords]
  simp [planarDet]
  ring

theorem planarDet_quarterTurn_quarterTurn
    (sigma : ℝ) (u v : Point) (hsigma : sigma ^ 2 = 1) :
    planarDet (quarterTurn sigma u) (quarterTurn sigma v) = planarDet u v := by
  simp [planarDet]
  calc
    -(sigma * heightAboveXAxis u * (sigma * xCoord v)) +
          sigma * xCoord u * (sigma * heightAboveXAxis v) =
        sigma ^ 2 * planarDet u v := by
      unfold planarDet
      ring
    _ = planarDet u v := by rw [hsigma, one_mul]

theorem planarDet_smul_left (a : ℝ) (u v : Point) :
    planarDet (a • u) v = a * planarDet u v := by
  simp [planarDet, xCoord, heightAboveXAxis]
  ring

theorem planarDet_smul_right (a : ℝ) (u v : Point) :
    planarDet u (a • v) = a * planarDet u v := by
  simp [planarDet, xCoord, heightAboveXAxis]
  ring

theorem planarDet_sub_left (u v w : Point) :
    planarDet (u - v) w = planarDet u w - planarDet v w := by
  simp [planarDet, xCoord, heightAboveXAxis]
  ring

theorem planarDet_sub_right (u v w : Point) :
    planarDet u (v - w) = planarDet u v - planarDet u w := by
  simp [planarDet, xCoord, heightAboveXAxis]
  ring

theorem planarDet_swap (u v : Point) :
    planarDet v u = -planarDet u v := by
  simp [planarDet]
  ring

@[simp] theorem planarDet_self (u : Point) : planarDet u u = 0 := by
  unfold planarDet
  ring

/-- The three reciprocal vector equations imply both the scalar sine system
and the Euler contact identity.  This is the linear-algebra heart of the new
center-area proof and is independent of the extremal argument producing the
multipliers. -/
theorem force_balance_scalar_system_and_euler
    (sigma lambda₁ lambda₂ lambda₃ H₁ H₂ H₃ : ℝ)
    (d₁ d₂ d₃ n₁ n₂ n₃ : Point)
    (hsigma : sigma ^ 2 = 1)
    (hd₁ : d₁ = quarterTurn sigma (lambda₃ • n₃ - lambda₂ • n₂))
    (hd₂ : d₂ = quarterTurn sigma (lambda₁ • n₁ - lambda₃ • n₃))
    (hd₃ : d₃ = quarterTurn sigma (lambda₂ • n₂ - lambda₁ • n₁))
    (hcontact₁ : inner ℝ d₁ n₁ = H₁)
    (hcontact₂ : inner ℝ d₂ n₂ = H₂)
    (hcontact₃ : inner ℝ d₃ n₃ = H₃) :
    let s₁ := sigma * planarDet n₁ n₂
    let s₂ := sigma * planarDet n₂ n₃
    let s₃ := sigma * planarDet n₃ n₁
    SineSystem lambda₁ lambda₂ lambda₃ H₁ H₂ H₃ s₁ s₂ s₃ ∧
      2 * (sigma * planarDet d₁ d₂) =
        lambda₁ * H₁ + lambda₂ * H₂ + lambda₃ * H₃ := by
  dsimp
  have heq₁ :
      H₁ = lambda₂ * (sigma * planarDet n₁ n₂) +
        lambda₃ * (sigma * planarDet n₃ n₁) := by
    rw [← hcontact₁, hd₁, inner_quarterTurn_left, planarDet_sub_left,
      planarDet_smul_left, planarDet_smul_left, planarDet_swap n₂ n₁]
    ring
  have heq₂ :
      H₂ = lambda₃ * (sigma * planarDet n₂ n₃) +
        lambda₁ * (sigma * planarDet n₁ n₂) := by
    rw [← hcontact₂, hd₂, inner_quarterTurn_left, planarDet_sub_left,
      planarDet_smul_left, planarDet_smul_left, planarDet_swap n₃ n₂]
    ring
  have heq₃ :
      H₃ = lambda₁ * (sigma * planarDet n₃ n₁) +
        lambda₂ * (sigma * planarDet n₂ n₃) := by
    rw [← hcontact₃, hd₃, inner_quarterTurn_left, planarDet_sub_left,
      planarDet_smul_left, planarDet_smul_left, planarDet_swap n₁ n₃]
    ring
  refine ⟨⟨heq₁, heq₂, heq₃⟩, ?_⟩
  rw [hd₁, hd₂, planarDet_quarterTurn_quarterTurn sigma _ _ hsigma,
    heq₁, heq₂, heq₃]
  simp [planarDet, xCoord, heightAboveXAxis]
  ring

end CenterAreaLemma.Reciprocal
