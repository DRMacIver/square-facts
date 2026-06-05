import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section

namespace CenterAreaLemma

/-- Polynomial factor left after clearing denominators in the half-angle
`K >= 0` dual-right discriminant certificate and substituting
`u = t + (1-t)z`. -/
def largeVerticalDualRightDiscriminantR (t z : ℝ) : ℝ :=
  z ^ 0 *
      (33 * t ^ 10 - 37 * t ^ 9 - 4 * t ^ 8 - 12 * t ^ 7 -
        78 * t ^ 6 + 62 * t ^ 5 - 4 * t ^ 4 + 12 * t ^ 3 +
        45 * t ^ 2 - 25 * t + 8) +
    z ^ 1 *
      (-198 * t ^ 10 + 335 * t ^ 9 - 221 * t ^ 8 + 204 * t ^ 7 +
        112 * t ^ 6 - 402 * t ^ 5 + 238 * t ^ 4 - 204 * t ^ 3 +
        86 * t ^ 2 + 67 * t - 17) +
    z ^ 2 *
      (495 * t ^ 10 - 1120 * t ^ 9 + 1177 * t ^ 8 - 1196 * t ^ 7 +
        702 * t ^ 6 + 156 * t ^ 5 - 366 * t ^ 4 + 412 * t ^ 3 -
        413 * t ^ 2 + 148 * t + 5) +
    z ^ 3 *
      (-660 * t ^ 10 + 1870 * t ^ 9 - 2418 * t ^ 8 + 2684 * t ^ 7 -
        2428 * t ^ 6 + 1304 * t ^ 5 - 664 * t ^ 4 + 340 * t ^ 3 +
        64 * t ^ 2 - 118 * t + 26) +
    z ^ 4 *
      (495 * t ^ 10 - 1685 * t ^ 9 + 2462 * t ^ 8 - 2736 * t ^ 7 +
        2822 * t ^ 6 - 2002 * t ^ 5 + 1108 * t ^ 4 - 824 * t ^ 3 +
        419 * t ^ 2 - 49 * t - 10) +
    z ^ 5 *
      (-198 * t ^ 10 + 787 * t ^ 9 - 1249 * t ^ 8 + 1256 * t ^ 7 -
        1260 * t ^ 6 + 1046 * t ^ 5 - 442 * t ^ 4 + 144 * t ^ 3 -
        166 * t ^ 2 + 95 * t - 13) +
    z ^ 6 *
      (33 * t ^ 10 - 150 * t ^ 9 + 253 * t ^ 8 - 200 * t ^ 7 +
        130 * t ^ 6 - 164 * t ^ 5 + 130 * t ^ 4 - 8 * t ^ 3 -
        35 * t ^ 2 + 10 * t + 1)

private def bernsteinMonomial (n i : Nat) (x : ℝ) : ℝ :=
  x ^ i * ((1 : ℝ) - x) ^ (n - i)

/-- Scaled Bernstein-basis certificate for `R(x/4,z)`.  The omitted
coefficient `(i,j)=(0,6)` is the unique zero control coefficient; all displayed
coefficients are the usual Bernstein controls multiplied by the corresponding
binomial factors, and are positive. -/
private def largeVerticalDualRightDiscriminantRBern (x z : ℝ) : ℝ :=
  (8 : ℝ) * bernsteinMonomial 10 0 x * bernsteinMonomial 6 0 z
    + (31 : ℝ) * bernsteinMonomial 10 0 x * bernsteinMonomial 6 1 z
    + (40 : ℝ) * bernsteinMonomial 10 0 x * bernsteinMonomial 6 2 z
    + (36 : ℝ) * bernsteinMonomial 10 0 x * bernsteinMonomial 6 3 z
    + (48 : ℝ) * bernsteinMonomial 10 0 x * bernsteinMonomial 6 4 z
    + (28 : ℝ) * bernsteinMonomial 10 0 x * bernsteinMonomial 6 5 z
    + ((295 : ℝ) / 4) * bernsteinMonomial 10 1 x * bernsteinMonomial 6 0 z
    + ((1157 : ℝ) / 4) * bernsteinMonomial 10 1 x * bernsteinMonomial 6 1 z
    + (427 : ℝ) * bernsteinMonomial 10 1 x * bernsteinMonomial 6 2 z
    + (521 : ℝ) * bernsteinMonomial 10 1 x * bernsteinMonomial 6 3 z
    + (675 : ℝ) * bernsteinMonomial 10 1 x * bernsteinMonomial 6 4 z
    + (385 : ℝ) * bernsteinMonomial 10 1 x * bernsteinMonomial 6 5 z
    + (32 : ℝ) * bernsteinMonomial 10 1 x * bernsteinMonomial 6 6 z
    + ((4905 : ℝ) / 16) * bernsteinMonomial 10 2 x * bernsteinMonomial 6 0 z
    + ((2461 : ℝ) / 2) * bernsteinMonomial 10 2 x * bernsteinMonomial 6 1 z
    + ((8345 : ℝ) / 4) * bernsteinMonomial 10 2 x * bernsteinMonomial 6 2 z
    + ((12319 : ℝ) / 4) * bernsteinMonomial 10 2 x * bernsteinMonomial 6 3 z
    + ((15577 : ℝ) / 4) * bernsteinMonomial 10 2 x * bernsteinMonomial 6 4 z
    + ((4399 : ℝ) / 2) * bernsteinMonomial 10 2 x * bernsteinMonomial 6 5 z
    + (288 : ℝ) * bernsteinMonomial 10 2 x * bernsteinMonomial 6 6 z
    + ((12123 : ℝ) / 16) * bernsteinMonomial 10 3 x * bernsteinMonomial 6 0 z
    + ((50383 : ℝ) / 16) * bernsteinMonomial 10 3 x * bernsteinMonomial 6 1 z
    + ((97781 : ℝ) / 16) * bernsteinMonomial 10 3 x * bernsteinMonomial 6 2 z
    + ((163279 : ℝ) / 16) * bernsteinMonomial 10 3 x * bernsteinMonomial 6 3 z
    + ((101013 : ℝ) / 8) * bernsteinMonomial 10 3 x * bernsteinMonomial 6 4 z
    + ((56795 : ℝ) / 8) * bernsteinMonomial 10 3 x * bernsteinMonomial 6 5 z
    + (1150 : ℝ) * bernsteinMonomial 10 3 x * bernsteinMonomial 6 6 z
    + ((79043 : ℝ) / 64) * bernsteinMonomial 10 4 x * bernsteinMonomial 6 0 z
    + ((688179 : ℝ) / 128) * bernsteinMonomial 10 4 x * bernsteinMonomial 6 1 z
    + ((757451 : ℝ) / 64) * bernsteinMonomial 10 4 x * bernsteinMonomial 6 2 z
    + ((1369999 : ℝ) / 64) * bernsteinMonomial 10 4 x * bernsteinMonomial 6 3 z
    + ((830861 : ℝ) / 32) * bernsteinMonomial 10 4 x * bernsteinMonomial 6 4 z
    + ((932327 : ℝ) / 64) * bernsteinMonomial 10 4 x * bernsteinMonomial 6 5 z
    + (2674 : ℝ) * bernsteinMonomial 10 4 x * bernsteinMonomial 6 6 z
    + ((711631 : ℝ) / 512) * bernsteinMonomial 10 5 x * bernsteinMonomial 6 0 z
    + ((3279449 : ℝ) / 512) * bernsteinMonomial 10 5 x * bernsteinMonomial 6 1 z
    + ((4039825 : ℝ) / 256) * bernsteinMonomial 10 5 x * bernsteinMonomial 6 2 z
    + ((7686371 : ℝ) / 256) * bernsteinMonomial 10 5 x * bernsteinMonomial 6 3 z
    + ((9152275 : ℝ) / 256) * bernsteinMonomial 10 5 x * bernsteinMonomial 6 4 z
    + ((5129401 : ℝ) / 256) * bernsteinMonomial 10 5 x * bernsteinMonomial 6 5 z
    + (3990 : ℝ) * bernsteinMonomial 10 5 x * bernsteinMonomial 6 6 z
    + ((2244581 : ℝ) / 2048) * bernsteinMonomial 10 6 x * bernsteinMonomial 6 0 z
    + ((5522553 : ℝ) / 1024) * bernsteinMonomial 10 6 x * bernsteinMonomial 6 1 z
    + ((14986971 : ℝ) / 1024) * bernsteinMonomial 10 6 x * bernsteinMonomial 6 2 z
    + ((29396189 : ℝ) / 1024) * bernsteinMonomial 10 6 x * bernsteinMonomial 6 3 z
    + ((34399825 : ℝ) / 1024) * bernsteinMonomial 10 6 x * bernsteinMonomial 6 4 z
    + ((4816025 : ℝ) / 256) * bernsteinMonomial 10 6 x * bernsteinMonomial 6 5 z
    + (3962 : ℝ) * bernsteinMonomial 10 6 x * bernsteinMonomial 6 6 z
    + ((2454645 : ℝ) / 4096) * bernsteinMonomial 10 7 x * bernsteinMonomial 6 0 z
    + ((12971617 : ℝ) / 4096) * bernsteinMonomial 10 7 x * bernsteinMonomial 6 1 z
    + ((38120119 : ℝ) / 4096) * bernsteinMonomial 10 7 x * bernsteinMonomial 6 2 z
    + ((75996581 : ℝ) / 4096) * bernsteinMonomial 10 7 x * bernsteinMonomial 6 3 z
    + ((5467603 : ℝ) / 256) * bernsteinMonomial 10 7 x * bernsteinMonomial 6 4 z
    + ((1529501 : ℝ) / 128) * bernsteinMonomial 10 7 x * bernsteinMonomial 6 5 z
    + (2618 : ℝ) * bernsteinMonomial 10 7 x * bernsteinMonomial 6 6 z
    + ((3570763 : ℝ) / 16384) * bernsteinMonomial 10 8 x * bernsteinMonomial 6 0 z
    + ((81227451 : ℝ) / 65536) * bernsteinMonomial 10 8 x * bernsteinMonomial 6 1 z
    + ((63543287 : ℝ) / 16384) * bernsteinMonomial 10 8 x * bernsteinMonomial 6 2 z
    + ((31868119 : ℝ) / 4096) * bernsteinMonomial 10 8 x * bernsteinMonomial 6 3 z
    + ((4514187 : ℝ) / 512) * bernsteinMonomial 10 8 x * bernsteinMonomial 6 4 z
    + ((630535 : ℝ) / 128) * bernsteinMonomial 10 8 x * bernsteinMonomial 6 5 z
    + (1110 : ℝ) * bernsteinMonomial 10 8 x * bernsteinMonomial 6 6 z
    + ((12502395 : ℝ) / 262144) * bernsteinMonomial 10 9 x * bernsteinMonomial 6 0 z
    + ((76375945 : ℝ) / 262144) * bernsteinMonomial 10 9 x * bernsteinMonomial 6 1 z
    + ((7828333 : ℝ) / 8192) * bernsteinMonomial 10 9 x * bernsteinMonomial 6 2 z
    + ((7845151 : ℝ) / 4096) * bernsteinMonomial 10 9 x * bernsteinMonomial 6 3 z
    + ((136837 : ℝ) / 64) * bernsteinMonomial 10 9 x * bernsteinMonomial 6 4 z
    + ((305213 : ℝ) / 256) * bernsteinMonomial 10 9 x * bernsteinMonomial 6 5 z
    + (274 : ℝ) * bernsteinMonomial 10 9 x * bernsteinMonomial 6 6 z
    + ((5006925 : ℝ) / 1048576) * bernsteinMonomial 10 10 x * bernsteinMonomial 6 0 z
    + ((8168925 : ℝ) / 262144) * bernsteinMonomial 10 10 x * bernsteinMonomial 6 1 z
    + ((1730895 : ℝ) / 16384) * bernsteinMonomial 10 10 x * bernsteinMonomial 6 2 z
    + ((862185 : ℝ) / 4096) * bernsteinMonomial 10 10 x * bernsteinMonomial 6 3 z
    + ((237153 : ℝ) / 1024) * bernsteinMonomial 10 10 x * bernsteinMonomial 6 4 z
    + ((32973 : ℝ) / 256) * bernsteinMonomial 10 10 x * bernsteinMonomial 6 5 z
    + (30 : ℝ) * bernsteinMonomial 10 10 x * bernsteinMonomial 6 6 z

private theorem largeVerticalDualRightDiscriminantRBern_nonneg
    (x z : ℝ)
    (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1)
    (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1) :
    0 ≤ largeVerticalDualRightDiscriminantRBern x z := by
  have hx1' : 0 ≤ (1 : ℝ) - x := by linarith
  have hz1' : 0 ≤ (1 : ℝ) - z := by linarith
  dsimp [largeVerticalDualRightDiscriminantRBern, bernsteinMonomial]
  positivity

-- Expanding the Bernstein basis creates a large but purely polynomial
-- normalization goal; keep the larger recursion budget local to this
-- certificate identity.
set_option maxRecDepth 8192 in
private theorem largeVerticalDualRightDiscriminantR_bernstein_identity
    (x z : ℝ) :
    largeVerticalDualRightDiscriminantR (x / 4) z =
      largeVerticalDualRightDiscriminantRBern x z := by
  dsimp [largeVerticalDualRightDiscriminantR, largeVerticalDualRightDiscriminantRBern,
    bernsteinMonomial]
  ring_nf

/-- Nonnegativity of the denominator-cleared dual-right discriminant factor on
the box `0 ≤ t < 1/4`, `0 ≤ z ≤ 1`.  This is proved by the Bernstein
certificate for `R(x/4,z)` on `[0,1]^2`. -/
theorem largeVerticalDualRightDiscriminantR_nonneg
    (t z : ℝ)
    (ht0 : 0 ≤ t)
    (ht_quarter : t < (1 / 4 : ℝ))
    (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1) :
    0 ≤ largeVerticalDualRightDiscriminantR t z := by
  let x : ℝ := 4 * t
  have hx0 : 0 ≤ x := by
    dsimp [x]
    positivity
  have hx1 : x ≤ 1 := by
    dsimp [x]
    linarith
  have hbern :=
    largeVerticalDualRightDiscriminantRBern_nonneg x z hx0 hx1 hz0 hz1
  have hid := largeVerticalDualRightDiscriminantR_bernstein_identity x z
  rw [← hid] at hbern
  have ht_eq : t = x / 4 := by
    dsimp [x]
    ring
  rwa [← ht_eq] at hbern

end CenterAreaLemma
