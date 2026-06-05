import Mathlib

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

set_option maxRecDepth 1000
set_option maxHeartbeats 800000 in
-- Generated Bernstein identity; `ring_nf` needs the larger heartbeat budget.
/-- First Bernstein coefficient in the cleared `U ≥ 0` certificate for the
wrong-half vertical denominator-free branch.

The polynomial is the coefficient of `(1-u)^2` after writing the cleared
three-variable certificate from `scripts/check_wrong_half_vertical_support.py`
in the Bernstein basis in the `u` variable. -/
theorem wrongHalf_vertical_U_coeff₀_nonnegative
    (s z : ℝ)
    (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1)
    (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1) :
    0 ≤
      (1 / 2 : ℝ) * s +
      (-21 / 16 : ℝ) * s * z +
      (45 / 32 : ℝ) * s * z ^ 2 +
      (-189 / 256 : ℝ) * s * z ^ 3 +
      (81 / 512 : ℝ) * s * z ^ 4 +
      (-3 / 8 : ℝ) * s ^ 2 * z +
      (27 / 32 : ℝ) * s ^ 2 * z ^ 2 +
      (-81 / 128 : ℝ) * s ^ 2 * z ^ 3 +
      (81 / 512 : ℝ) * s ^ 2 * z ^ 4 := by
  have hs01 : 0 ≤ 1 - s := by linarith
  have hz01 : 0 ≤ 1 - z := by linarith
  have hbern :
      (1 / 2 : ℝ) * s +
      (-21 / 16 : ℝ) * s * z +
      (45 / 32 : ℝ) * s * z ^ 2 +
      (-189 / 256 : ℝ) * s * z ^ 3 +
      (81 / 512 : ℝ) * s * z ^ 4 +
      (-3 / 8 : ℝ) * s ^ 2 * z +
      (27 / 32 : ℝ) * s ^ 2 * z ^ 2 +
      (-81 / 128 : ℝ) * s ^ 2 * z ^ 3 +
      (81 / 512 : ℝ) * s ^ 2 * z ^ 4
      =
        (1 / 2 : ℝ) * s * (1 - s) * (1 - z) ^ 4 +
        (11 / 16 : ℝ) * s * (1 - s) * z * (1 - z) ^ 3 +
        (15 / 32 : ℝ) * s * (1 - s) * z ^ 2 * (1 - z) ^ 2 +
        (35 / 256 : ℝ) * s * (1 - s) * z ^ 3 * (1 - z) +
        (7 / 512 : ℝ) * s * (1 - s) * z ^ 4 +
        (1 / 2 : ℝ) * s ^ 2 * (1 - z) ^ 4 +
        (5 / 16 : ℝ) * s ^ 2 * z * (1 - z) ^ 3 +
        (3 / 16 : ℝ) * s ^ 2 * z ^ 2 * (1 - z) ^ 2 +
        (17 / 256 : ℝ) * s ^ 2 * z ^ 3 * (1 - z) +
        (1 / 128 : ℝ) * s ^ 2 * z ^ 4 := by
    ring_nf
  rw [hbern]
  have h0 : 0 ≤ (1 / 2 : ℝ) * s * (1 - s) * (1 - z) ^ 4 := by positivity
  have h1 : 0 ≤ (11 / 16 : ℝ) * s * (1 - s) * z * (1 - z) ^ 3 := by positivity
  have h2 : 0 ≤ (15 / 32 : ℝ) * s * (1 - s) * z ^ 2 * (1 - z) ^ 2 := by positivity
  have h3 : 0 ≤ (35 / 256 : ℝ) * s * (1 - s) * z ^ 3 * (1 - z) := by positivity
  have h4 : 0 ≤ (7 / 512 : ℝ) * s * (1 - s) * z ^ 4 := by positivity
  have h5 : 0 ≤ (1 / 2 : ℝ) * s ^ 2 * (1 - z) ^ 4 := by positivity
  have h6 : 0 ≤ (5 / 16 : ℝ) * s ^ 2 * z * (1 - z) ^ 3 := by positivity
  have h7 : 0 ≤ (3 / 16 : ℝ) * s ^ 2 * z ^ 2 * (1 - z) ^ 2 := by positivity
  have h8 : 0 ≤ (17 / 256 : ℝ) * s ^ 2 * z ^ 3 * (1 - z) := by positivity
  have h9 : 0 ≤ (1 / 128 : ℝ) * s ^ 2 * z ^ 4 := by positivity
  nlinarith [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

set_option maxHeartbeats 800000 in
-- Generated Bernstein identity; `ring_nf` needs the larger heartbeat budget.
/-- Middle Bernstein coefficient in the cleared `U ≥ 0` certificate for the
wrong-half vertical denominator-free branch. -/
theorem wrongHalf_vertical_U_coeff₁_nonnegative
    (s z : ℝ)
    (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1)
    (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1) :
    0 ≤
      (1 / 2 : ℝ) * s +
      (-93 / 64 : ℝ) * s * z +
      (99 / 64 : ℝ) * s * z ^ 2 +
      (-675 / 1024 : ℝ) * s * z ^ 3 +
      (81 / 1024 : ℝ) * s * z ^ 4 +
      (3 / 64 : ℝ) * s ^ 2 * z +
      (-27 / 256 : ℝ) * s ^ 2 * z ^ 2 +
      (27 / 128 : ℝ) * s ^ 2 * z ^ 3 +
      (-567 / 2048 : ℝ) * s ^ 2 * z ^ 4 +
      (243 / 2048 : ℝ) * s ^ 2 * z ^ 5 +
      (-27 / 128 : ℝ) * s ^ 3 * z ^ 2 +
      (135 / 256 : ℝ) * s ^ 3 * z ^ 3 +
      (-891 / 2048 : ℝ) * s ^ 3 * z ^ 4 +
      (243 / 2048 : ℝ) * s ^ 3 * z ^ 5 := by
  have hs01 : 0 ≤ 1 - s := by linarith
  have hz01 : 0 ≤ 1 - z := by linarith
  have hbern :
      (1 / 2 : ℝ) * s +
      (-93 / 64 : ℝ) * s * z +
      (99 / 64 : ℝ) * s * z ^ 2 +
      (-675 / 1024 : ℝ) * s * z ^ 3 +
      (81 / 1024 : ℝ) * s * z ^ 4 +
      (3 / 64 : ℝ) * s ^ 2 * z +
      (-27 / 256 : ℝ) * s ^ 2 * z ^ 2 +
      (27 / 128 : ℝ) * s ^ 2 * z ^ 3 +
      (-567 / 2048 : ℝ) * s ^ 2 * z ^ 4 +
      (243 / 2048 : ℝ) * s ^ 2 * z ^ 5 +
      (-27 / 128 : ℝ) * s ^ 3 * z ^ 2 +
      (135 / 256 : ℝ) * s ^ 3 * z ^ 3 +
      (-891 / 2048 : ℝ) * s ^ 3 * z ^ 4 +
      (243 / 2048 : ℝ) * s ^ 3 * z ^ 5
      =
        (1 / 2 : ℝ) * s * (1 - s) ^ 2 * (1 - z) ^ 5 +
        (67 / 64 : ℝ) * s * (1 - s) ^ 2 * z * (1 - z) ^ 4 +
        (47 / 64 : ℝ) * s * (1 - s) ^ 2 * z ^ 2 * (1 - z) ^ 3 +
        (269 / 1024 : ℝ) * s * (1 - s) ^ 2 * z ^ 3 * (1 - z) ^ 2 +
        (91 / 1024 : ℝ) * s * (1 - s) ^ 2 * z ^ 4 * (1 - z) +
        (7 / 512 : ℝ) * s * (1 - s) ^ 2 * z ^ 5 +
        1 * s ^ 2 * (1 - s) * (1 - z) ^ 5 +
        (137 / 64 : ℝ) * s ^ 2 * (1 - s) * z * (1 - z) ^ 4 +
        (397 / 256 : ℝ) * s ^ 2 * (1 - s) * z ^ 2 * (1 - z) ^ 3 +
        (359 / 512 : ℝ) * s ^ 2 * (1 - s) * z ^ 3 * (1 - z) ^ 2 +
        (397 / 2048 : ℝ) * s ^ 2 * (1 - s) * z ^ 4 * (1 - z) +
        (11 / 512 : ℝ) * s ^ 2 * (1 - s) * z ^ 5 +
        (1 / 2 : ℝ) * s ^ 3 * (1 - z) ^ 5 +
        (35 / 32 : ℝ) * s ^ 3 * z * (1 - z) ^ 4 +
        (155 / 256 : ℝ) * s ^ 3 * z ^ 2 * (1 - z) ^ 3 +
        (341 / 1024 : ℝ) * s ^ 3 * z ^ 3 * (1 - z) ^ 2 +
        (47 / 512 : ℝ) * s ^ 3 * z ^ 4 * (1 - z) +
        (1 / 128 : ℝ) * s ^ 3 * z ^ 5 := by
    ring_nf
  rw [hbern]
  have h0 : 0 ≤ (1 / 2 : ℝ) * s * (1 - s) ^ 2 * (1 - z) ^ 5 := by positivity
  have h1 : 0 ≤ (67 / 64 : ℝ) * s * (1 - s) ^ 2 * z * (1 - z) ^ 4 := by positivity
  have h2 : 0 ≤ (47 / 64 : ℝ) * s * (1 - s) ^ 2 * z ^ 2 * (1 - z) ^ 3 := by positivity
  have h3 : 0 ≤ (269 / 1024 : ℝ) * s * (1 - s) ^ 2 * z ^ 3 * (1 - z) ^ 2 := by positivity
  have h4 : 0 ≤ (91 / 1024 : ℝ) * s * (1 - s) ^ 2 * z ^ 4 * (1 - z) := by positivity
  have h5 : 0 ≤ (7 / 512 : ℝ) * s * (1 - s) ^ 2 * z ^ 5 := by positivity
  have h6 : 0 ≤ 1 * s ^ 2 * (1 - s) * (1 - z) ^ 5 := by positivity
  have h7 : 0 ≤ (137 / 64 : ℝ) * s ^ 2 * (1 - s) * z * (1 - z) ^ 4 := by positivity
  have h8 : 0 ≤ (397 / 256 : ℝ) * s ^ 2 * (1 - s) * z ^ 2 * (1 - z) ^ 3 := by positivity
  have h9 : 0 ≤ (359 / 512 : ℝ) * s ^ 2 * (1 - s) * z ^ 3 * (1 - z) ^ 2 := by positivity
  have h10 : 0 ≤ (397 / 2048 : ℝ) * s ^ 2 * (1 - s) * z ^ 4 * (1 - z) := by positivity
  have h11 : 0 ≤ (11 / 512 : ℝ) * s ^ 2 * (1 - s) * z ^ 5 := by positivity
  have h12 : 0 ≤ (1 / 2 : ℝ) * s ^ 3 * (1 - z) ^ 5 := by positivity
  have h13 : 0 ≤ (35 / 32 : ℝ) * s ^ 3 * z * (1 - z) ^ 4 := by positivity
  have h14 : 0 ≤ (155 / 256 : ℝ) * s ^ 3 * z ^ 2 * (1 - z) ^ 3 := by positivity
  have h15 : 0 ≤ (341 / 1024 : ℝ) * s ^ 3 * z ^ 3 * (1 - z) ^ 2 := by positivity
  have h16 : 0 ≤ (47 / 512 : ℝ) * s ^ 3 * z ^ 4 * (1 - z) := by positivity
  have h17 : 0 ≤ (1 / 128 : ℝ) * s ^ 3 * z ^ 5 := by positivity
  nlinarith [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    h14, h15, h16, h17]

set_option maxHeartbeats 800000 in
-- Generated Bernstein identity; `ring_nf` needs the larger heartbeat budget.
/-- Final Bernstein coefficient in the cleared `U ≥ 0` certificate for the
wrong-half vertical denominator-free branch. -/
theorem wrongHalf_vertical_U_coeff₂_nonnegative
    (s z : ℝ)
    (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1)
    (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1) :
    0 ≤
      (1 / 2 : ℝ) * s +
      (-51 / 32 : ℝ) * s * z +
      (27 / 16 : ℝ) * s * z ^ 2 +
      (-297 / 512 : ℝ) * s * z ^ 3 +
      (15 / 32 : ℝ) * s ^ 2 * z +
      (-135 / 128 : ℝ) * s ^ 2 * z ^ 2 +
      (837 / 1024 : ℝ) * s ^ 2 * z ^ 3 +
      (-243 / 1024 : ℝ) * s ^ 2 * z ^ 4 +
      (-27 / 256 : ℝ) * s ^ 3 * z ^ 2 +
      (189 / 1024 : ℝ) * s ^ 3 * z ^ 3 +
      (-81 / 1024 : ℝ) * s ^ 3 * z ^ 4 := by
  have hs01 : 0 ≤ 1 - s := by linarith
  have hz01 : 0 ≤ 1 - z := by linarith
  have hbern :
      (1 / 2 : ℝ) * s +
      (-51 / 32 : ℝ) * s * z +
      (27 / 16 : ℝ) * s * z ^ 2 +
      (-297 / 512 : ℝ) * s * z ^ 3 +
      (15 / 32 : ℝ) * s ^ 2 * z +
      (-135 / 128 : ℝ) * s ^ 2 * z ^ 2 +
      (837 / 1024 : ℝ) * s ^ 2 * z ^ 3 +
      (-243 / 1024 : ℝ) * s ^ 2 * z ^ 4 +
      (-27 / 256 : ℝ) * s ^ 3 * z ^ 2 +
      (189 / 1024 : ℝ) * s ^ 3 * z ^ 3 +
      (-81 / 1024 : ℝ) * s ^ 3 * z ^ 4
      =
        (1 / 2 : ℝ) * s * (1 - s) ^ 2 * (1 - z) ^ 8 +
        (77 / 32 : ℝ) * s * (1 - s) ^ 2 * z * (1 - z) ^ 7 +
        (145 / 32 : ℝ) * s * (1 - s) ^ 2 * z ^ 2 * (1 - z) ^ 6 +
        (2087 / 512 : ℝ) * s * (1 - s) ^ 2 * z ^ 3 * (1 - z) ^ 5 +
        (835 / 512 : ℝ) * s * (1 - s) ^ 2 * z ^ 4 * (1 - z) ^ 4 +
        (43 / 256 : ℝ) * s * (1 - s) ^ 2 * z ^ 5 * (1 - z) ^ 3 +
        (11 / 256 : ℝ) * s * (1 - s) ^ 2 * z ^ 6 * (1 - z) ^ 2 +
        (35 / 512 : ℝ) * s * (1 - s) ^ 2 * z ^ 7 * (1 - z) +
        (7 / 512 : ℝ) * s * (1 - s) ^ 2 * z ^ 8 +
        1 * s ^ 2 * (1 - s) * (1 - z) ^ 8 +
        (169 / 32 : ℝ) * s ^ 2 * (1 - s) * z * (1 - z) ^ 7 +
        (1445 / 128 : ℝ) * s ^ 2 * (1 - s) * z ^ 2 * (1 - z) ^ 6 +
        (12785 / 1024 : ℝ) * s ^ 2 * (1 - s) * z ^ 3 * (1 - z) ^ 5 +
        (3941 / 512 : ℝ) * s ^ 2 * (1 - s) * z ^ 4 * (1 - z) ^ 4 +
        (1471 / 512 : ℝ) * s ^ 2 * (1 - s) * z ^ 5 * (1 - z) ^ 3 +
        (55 / 64 : ℝ) * s ^ 2 * (1 - s) * z ^ 6 * (1 - z) ^ 2 +
        (233 / 1024 : ℝ) * s ^ 2 * (1 - s) * z ^ 7 * (1 - z) +
        (11 / 512 : ℝ) * s ^ 2 * (1 - s) * z ^ 8 +
        (1 / 2 : ℝ) * s ^ 3 * (1 - z) ^ 8 +
        (23 / 8 : ℝ) * s ^ 3 * z * (1 - z) ^ 7 +
        (1703 / 256 : ℝ) * s ^ 3 * z ^ 2 * (1 - z) ^ 6 +
        (1019 / 128 : ℝ) * s ^ 3 * z ^ 3 * (1 - z) ^ 5 +
        (341 / 64 : ℝ) * s ^ 3 * z ^ 4 * (1 - z) ^ 4 +
        (17 / 8 : ℝ) * s ^ 3 * z ^ 5 * (1 - z) ^ 3 +
        (155 / 256 : ℝ) * s ^ 3 * z ^ 6 * (1 - z) ^ 2 +
        (17 / 128 : ℝ) * s ^ 3 * z ^ 7 * (1 - z) +
        (1 / 128 : ℝ) * s ^ 3 * z ^ 8 := by
    ring_nf
  rw [hbern]
  have h0 : 0 ≤ (1 / 2 : ℝ) * s * (1 - s) ^ 2 * (1 - z) ^ 8 := by positivity
  have h1 : 0 ≤ (77 / 32 : ℝ) * s * (1 - s) ^ 2 * z * (1 - z) ^ 7 := by positivity
  have h2 : 0 ≤ (145 / 32 : ℝ) * s * (1 - s) ^ 2 * z ^ 2 * (1 - z) ^ 6 := by positivity
  have h3 : 0 ≤ (2087 / 512 : ℝ) * s * (1 - s) ^ 2 * z ^ 3 * (1 - z) ^ 5 := by positivity
  have h4 : 0 ≤ (835 / 512 : ℝ) * s * (1 - s) ^ 2 * z ^ 4 * (1 - z) ^ 4 := by positivity
  have h5 : 0 ≤ (43 / 256 : ℝ) * s * (1 - s) ^ 2 * z ^ 5 * (1 - z) ^ 3 := by positivity
  have h6 : 0 ≤ (11 / 256 : ℝ) * s * (1 - s) ^ 2 * z ^ 6 * (1 - z) ^ 2 := by positivity
  have h7 : 0 ≤ (35 / 512 : ℝ) * s * (1 - s) ^ 2 * z ^ 7 * (1 - z) := by positivity
  have h8 : 0 ≤ (7 / 512 : ℝ) * s * (1 - s) ^ 2 * z ^ 8 := by positivity
  have h9 : 0 ≤ 1 * s ^ 2 * (1 - s) * (1 - z) ^ 8 := by positivity
  have h10 : 0 ≤ (169 / 32 : ℝ) * s ^ 2 * (1 - s) * z * (1 - z) ^ 7 := by positivity
  have h11 : 0 ≤ (1445 / 128 : ℝ) * s ^ 2 * (1 - s) * z ^ 2 * (1 - z) ^ 6 := by positivity
  have h12 : 0 ≤ (12785 / 1024 : ℝ) * s ^ 2 * (1 - s) * z ^ 3 * (1 - z) ^ 5 := by positivity
  have h13 : 0 ≤ (3941 / 512 : ℝ) * s ^ 2 * (1 - s) * z ^ 4 * (1 - z) ^ 4 := by positivity
  have h14 : 0 ≤ (1471 / 512 : ℝ) * s ^ 2 * (1 - s) * z ^ 5 * (1 - z) ^ 3 := by positivity
  have h15 : 0 ≤ (55 / 64 : ℝ) * s ^ 2 * (1 - s) * z ^ 6 * (1 - z) ^ 2 := by positivity
  have h16 : 0 ≤ (233 / 1024 : ℝ) * s ^ 2 * (1 - s) * z ^ 7 * (1 - z) := by positivity
  have h17 : 0 ≤ (11 / 512 : ℝ) * s ^ 2 * (1 - s) * z ^ 8 := by positivity
  have h18 : 0 ≤ (1 / 2 : ℝ) * s ^ 3 * (1 - z) ^ 8 := by positivity
  have h19 : 0 ≤ (23 / 8 : ℝ) * s ^ 3 * z * (1 - z) ^ 7 := by positivity
  have h20 : 0 ≤ (1703 / 256 : ℝ) * s ^ 3 * z ^ 2 * (1 - z) ^ 6 := by positivity
  have h21 : 0 ≤ (1019 / 128 : ℝ) * s ^ 3 * z ^ 3 * (1 - z) ^ 5 := by positivity
  have h22 : 0 ≤ (341 / 64 : ℝ) * s ^ 3 * z ^ 4 * (1 - z) ^ 4 := by positivity
  have h23 : 0 ≤ (17 / 8 : ℝ) * s ^ 3 * z ^ 5 * (1 - z) ^ 3 := by positivity
  have h24 : 0 ≤ (155 / 256 : ℝ) * s ^ 3 * z ^ 6 * (1 - z) ^ 2 := by positivity
  have h25 : 0 ≤ (17 / 128 : ℝ) * s ^ 3 * z ^ 7 * (1 - z) := by positivity
  have h26 : 0 ≤ (1 / 128 : ℝ) * s ^ 3 * z ^ 8 := by positivity
  nlinarith [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26]

/-- The cleared `U ≥ 0` polynomial after the substitution
`t = 3z/4`, `δ = u * s*t*(3/4-t)/(1-t)`, written in Bernstein form in
the interval parameter `u`. -/
theorem wrongHalf_vertical_U_bernstein_quadratic_nonnegative
    (s z u : ℝ)
    (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1)
    (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1)
    (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) :
    0 ≤
      ((1 / 2 : ℝ) * s +
        (-21 / 16 : ℝ) * s * z +
        (45 / 32 : ℝ) * s * z ^ 2 +
        (-189 / 256 : ℝ) * s * z ^ 3 +
        (81 / 512 : ℝ) * s * z ^ 4 +
        (-3 / 8 : ℝ) * s ^ 2 * z +
        (27 / 32 : ℝ) * s ^ 2 * z ^ 2 +
        (-81 / 128 : ℝ) * s ^ 2 * z ^ 3 +
        (81 / 512 : ℝ) * s ^ 2 * z ^ 4) * (1 - u) ^ 2 +
      2 *
        ((1 / 2 : ℝ) * s +
          (-93 / 64 : ℝ) * s * z +
          (99 / 64 : ℝ) * s * z ^ 2 +
          (-675 / 1024 : ℝ) * s * z ^ 3 +
          (81 / 1024 : ℝ) * s * z ^ 4 +
          (3 / 64 : ℝ) * s ^ 2 * z +
          (-27 / 256 : ℝ) * s ^ 2 * z ^ 2 +
          (27 / 128 : ℝ) * s ^ 2 * z ^ 3 +
          (-567 / 2048 : ℝ) * s ^ 2 * z ^ 4 +
          (243 / 2048 : ℝ) * s ^ 2 * z ^ 5 +
          (-27 / 128 : ℝ) * s ^ 3 * z ^ 2 +
          (135 / 256 : ℝ) * s ^ 3 * z ^ 3 +
          (-891 / 2048 : ℝ) * s ^ 3 * z ^ 4 +
          (243 / 2048 : ℝ) * s ^ 3 * z ^ 5) * u * (1 - u) +
      ((1 / 2 : ℝ) * s +
        (-51 / 32 : ℝ) * s * z +
        (27 / 16 : ℝ) * s * z ^ 2 +
        (-297 / 512 : ℝ) * s * z ^ 3 +
        (15 / 32 : ℝ) * s ^ 2 * z +
        (-135 / 128 : ℝ) * s ^ 2 * z ^ 2 +
        (837 / 1024 : ℝ) * s ^ 2 * z ^ 3 +
        (-243 / 1024 : ℝ) * s ^ 2 * z ^ 4 +
        (-27 / 256 : ℝ) * s ^ 3 * z ^ 2 +
        (189 / 1024 : ℝ) * s ^ 3 * z ^ 3 +
        (-81 / 1024 : ℝ) * s ^ 3 * z ^ 4) * u ^ 2 := by
  have hb0 :=
    wrongHalf_vertical_U_coeff₀_nonnegative s z hs0 hs1 hz0 hz1
  have hb1 :=
    wrongHalf_vertical_U_coeff₁_nonnegative s z hs0 hs1 hz0 hz1
  have hb2 :=
    wrongHalf_vertical_U_coeff₂_nonnegative s z hs0 hs1 hz0 hz1
  have hu01 : 0 ≤ 1 - u := by linarith
  have hterm0 :
      0 ≤
        ((1 / 2 : ℝ) * s +
          (-21 / 16 : ℝ) * s * z +
          (45 / 32 : ℝ) * s * z ^ 2 +
          (-189 / 256 : ℝ) * s * z ^ 3 +
          (81 / 512 : ℝ) * s * z ^ 4 +
          (-3 / 8 : ℝ) * s ^ 2 * z +
          (27 / 32 : ℝ) * s ^ 2 * z ^ 2 +
          (-81 / 128 : ℝ) * s ^ 2 * z ^ 3 +
          (81 / 512 : ℝ) * s ^ 2 * z ^ 4) * (1 - u) ^ 2 :=
    mul_nonneg hb0 (sq_nonneg _)
  have hterm1 :
      0 ≤
        2 *
          ((1 / 2 : ℝ) * s +
            (-93 / 64 : ℝ) * s * z +
            (99 / 64 : ℝ) * s * z ^ 2 +
            (-675 / 1024 : ℝ) * s * z ^ 3 +
            (81 / 1024 : ℝ) * s * z ^ 4 +
            (3 / 64 : ℝ) * s ^ 2 * z +
            (-27 / 256 : ℝ) * s ^ 2 * z ^ 2 +
            (27 / 128 : ℝ) * s ^ 2 * z ^ 3 +
            (-567 / 2048 : ℝ) * s ^ 2 * z ^ 4 +
            (243 / 2048 : ℝ) * s ^ 2 * z ^ 5 +
            (-27 / 128 : ℝ) * s ^ 3 * z ^ 2 +
            (135 / 256 : ℝ) * s ^ 3 * z ^ 3 +
            (-891 / 2048 : ℝ) * s ^ 3 * z ^ 4 +
            (243 / 2048 : ℝ) * s ^ 3 * z ^ 5) * u * (1 - u) := by
    positivity
  have hterm2 :
      0 ≤
        ((1 / 2 : ℝ) * s +
          (-51 / 32 : ℝ) * s * z +
          (27 / 16 : ℝ) * s * z ^ 2 +
          (-297 / 512 : ℝ) * s * z ^ 3 +
          (15 / 32 : ℝ) * s ^ 2 * z +
          (-135 / 128 : ℝ) * s ^ 2 * z ^ 2 +
          (837 / 1024 : ℝ) * s ^ 2 * z ^ 3 +
          (-243 / 1024 : ℝ) * s ^ 2 * z ^ 4 +
          (-27 / 256 : ℝ) * s ^ 3 * z ^ 2 +
          (189 / 1024 : ℝ) * s ^ 3 * z ^ 3 +
          (-81 / 1024 : ℝ) * s ^ 3 * z ^ 4) * u ^ 2 :=
    mul_nonneg hb2 (sq_nonneg _)
  nlinarith [hterm0, hterm1, hterm2]

set_option maxHeartbeats 1000000 in
-- Generated rational substitution identity; `field_simp` and `ring_nf` need the larger budget.
/-- The reduced lower bound `U₁` from the wrong-half vertical
denominator-free branch is nonnegative after the substitution
`t = 3z/4` and `δ = u*s*t*(3/4-t)/(1-t)`. -/
theorem wrongHalf_vertical_U₁_substituted_nonnegative
    (s z u : ℝ)
    (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1)
    (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1)
    (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) :
    let t : ℝ := 3 * z / 4
    let δ : ℝ := u * s * t * ((3 / 4 : ℝ) - t) / (1 - t)
    let U0 : ℝ :=
      s * ((1 / 2 : ℝ) - 3 * t / 4 + t ^ 2 / 2) -
        s ^ 2 * t * (1 - t) / 2
    let C1 : ℝ :=
      -(1 / 2 : ℝ) - t / 2 + s * ((3 / 2 : ℝ) - t + t ^ 2) -
        s ^ 2 * t * (1 - t)
    let C2 : ℝ := s * (1 - t) - t
    0 ≤ U0 + C1 * δ + C2 * δ ^ 2 := by
  intro t δ U0 C1 C2
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht_lt : t < 1 := by dsimp [t]; nlinarith
  have hden_pos : 0 < (1 - t) ^ 2 := sq_pos_of_pos (by linarith)
  have hquad :=
    wrongHalf_vertical_U_bernstein_quadratic_nonnegative s z u
      hs0 hs1 hz0 hz1 hu0 hu1
  have hidentity :
      (1 - t) ^ 2 * (U0 + C1 * δ + C2 * δ ^ 2) =
        ((1 / 2 : ℝ) * s +
          (-21 / 16 : ℝ) * s * z +
          (45 / 32 : ℝ) * s * z ^ 2 +
          (-189 / 256 : ℝ) * s * z ^ 3 +
          (81 / 512 : ℝ) * s * z ^ 4 +
          (-3 / 8 : ℝ) * s ^ 2 * z +
          (27 / 32 : ℝ) * s ^ 2 * z ^ 2 +
          (-81 / 128 : ℝ) * s ^ 2 * z ^ 3 +
          (81 / 512 : ℝ) * s ^ 2 * z ^ 4) * (1 - u) ^ 2 +
        2 *
          ((1 / 2 : ℝ) * s +
            (-93 / 64 : ℝ) * s * z +
            (99 / 64 : ℝ) * s * z ^ 2 +
            (-675 / 1024 : ℝ) * s * z ^ 3 +
            (81 / 1024 : ℝ) * s * z ^ 4 +
            (3 / 64 : ℝ) * s ^ 2 * z +
            (-27 / 256 : ℝ) * s ^ 2 * z ^ 2 +
            (27 / 128 : ℝ) * s ^ 2 * z ^ 3 +
            (-567 / 2048 : ℝ) * s ^ 2 * z ^ 4 +
            (243 / 2048 : ℝ) * s ^ 2 * z ^ 5 +
            (-27 / 128 : ℝ) * s ^ 3 * z ^ 2 +
            (135 / 256 : ℝ) * s ^ 3 * z ^ 3 +
            (-891 / 2048 : ℝ) * s ^ 3 * z ^ 4 +
            (243 / 2048 : ℝ) * s ^ 3 * z ^ 5) * u * (1 - u) +
        ((1 / 2 : ℝ) * s +
          (-51 / 32 : ℝ) * s * z +
          (27 / 16 : ℝ) * s * z ^ 2 +
          (-297 / 512 : ℝ) * s * z ^ 3 +
          (15 / 32 : ℝ) * s ^ 2 * z +
          (-135 / 128 : ℝ) * s ^ 2 * z ^ 2 +
          (837 / 1024 : ℝ) * s ^ 2 * z ^ 3 +
          (-243 / 1024 : ℝ) * s ^ 2 * z ^ 4 +
          (-27 / 256 : ℝ) * s ^ 3 * z ^ 2 +
          (189 / 1024 : ℝ) * s ^ 3 * z ^ 3 +
          (-81 / 1024 : ℝ) * s ^ 3 * z ^ 4) * u ^ 2 := by
    dsimp [t, δ, U0, C1, C2]
    field_simp [show (4 : ℝ) - 3 * z ≠ 0 by nlinarith]
    ring_nf
  have hcleared : 0 ≤ (1 - t) ^ 2 * (U0 + C1 * δ + C2 * δ ^ 2) := by
    rw [hidentity]
    exact hquad
  exact nonneg_of_mul_nonneg_right hcleared hden_pos

/-- The original denominator-free term `U` is bounded below by the reduced
quadratic `U₁` used in the Bernstein certificate.

After writing `A = 1/2 + δ` and `X = t*s`, all `r`-dependent terms in `U`
combine to `A*t*r*(X-A)`, whose coefficient is nonpositive in the remaining
vertical interval. -/
theorem wrongHalf_vertical_U₁_le_U
    (A δ X t r s : ℝ)
    (hA_def : A = (1 / 2 : ℝ) + δ)
    (hX_def : X = t * s)
    (hA_nonneg : 0 ≤ A)
    (ht_nonneg : 0 ≤ t)
    (hr_le_one : r ≤ 1)
    (hX_le_A : X ≤ A) :
    let P₀ : ℝ := X / 2 + t / 2 - 1 + t * r * X
    let K : ℝ := (1 / 2 : ℝ) + A - X
    let U : ℝ := A * (P₀ - t * r * A) + K * ((1 / 2 : ℝ) + A * (s - X))
    let U0 : ℝ :=
      s * ((1 / 2 : ℝ) - 3 * t / 4 + t ^ 2 / 2) -
        s ^ 2 * t * (1 - t) / 2
    let C1 : ℝ :=
      -(1 / 2 : ℝ) - t / 2 + s * ((3 / 2 : ℝ) - t + t ^ 2) -
        s ^ 2 * t * (1 - t)
    let C2 : ℝ := s * (1 - t) - t
    U0 + C1 * δ + C2 * δ ^ 2 ≤ U := by
  intro P₀ K U U0 C1 C2
  have hcoef_nonpos : A * t * (X - A) ≤ 0 := by
    have hAt_nonneg : 0 ≤ A * t := mul_nonneg hA_nonneg ht_nonneg
    exact mul_nonpos_of_nonneg_of_nonpos hAt_nonneg (by linarith)
  have hrt_ge : A * t * (X - A) ≤ r * (A * t * (X - A)) := by
    have h := mul_le_mul_of_nonpos_right hr_le_one hcoef_nonpos
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  have hdiff :
      U - (U0 + C1 * δ + C2 * δ ^ 2) =
        (r - 1) * A * t * (X - A) := by
    dsimp [U, U0, C1, C2, P₀, K]
    rw [hA_def, hX_def]
    ring
  nlinarith

/-- Nonnegativity of the denominator-free term `U` in the remaining vertical
branch, after the complementary-interval parametrization. -/
theorem wrongHalf_vertical_U_nonnegative_of_param
    (A δ X t r s z u : ℝ)
    (hA_def : A = (1 / 2 : ℝ) + δ)
    (hX_def : X = t * s)
    (ht_def : t = 3 * z / 4)
    (hδ_def : δ = u * s * t * ((3 / 4 : ℝ) - t) / (1 - t))
    (hA_nonneg : 0 ≤ A)
    (hX_le_A : X ≤ A)
    (_hr0 : 0 ≤ r)
    (hr_le_one : r ≤ 1)
    (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1)
    (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1)
    (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) :
    let P₀ : ℝ := X / 2 + t / 2 - 1 + t * r * X
    let K : ℝ := (1 / 2 : ℝ) + A - X
    let U : ℝ := A * (P₀ - t * r * A) + K * ((1 / 2 : ℝ) + A * (s - X))
    0 ≤ U := by
  intro P₀ K U
  have ht_nonneg : 0 ≤ t := by rw [ht_def]; positivity
  let U0 : ℝ :=
    s * ((1 / 2 : ℝ) - 3 * t / 4 + t ^ 2 / 2) -
      s ^ 2 * t * (1 - t) / 2
  let C1 : ℝ :=
    -(1 / 2 : ℝ) - t / 2 + s * ((3 / 2 : ℝ) - t + t ^ 2) -
      s ^ 2 * t * (1 - t)
  let C2 : ℝ := s * (1 - t) - t
  have hU1_nonneg : 0 ≤ U0 + C1 * δ + C2 * δ ^ 2 := by
    have hsub :=
      wrongHalf_vertical_U₁_substituted_nonnegative s z u hs0 hs1 hz0 hz1 hu0 hu1
    dsimp at hsub
    rw [← ht_def, ← hδ_def] at hsub
    simpa [U0, C1, C2] using hsub
  have hU1_le_U :
      U0 + C1 * δ + C2 * δ ^ 2 ≤ U := by
    have hle :=
      wrongHalf_vertical_U₁_le_U A δ X t r s hA_def hX_def hA_nonneg
        ht_nonneg hr_le_one hX_le_A
    simpa [P₀, K, U, U0, C1, C2] using hle
  exact le_trans hU1_nonneg hU1_le_U

/-- Rational parametrization of the first-quadrant unit semicircle used in the
wrong-half vertical square-comparison certificate. -/
theorem quadrant_unit_param
    (r s : ℝ)
    (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ s)
    (hunit : r ^ 2 + s ^ 2 = 1) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
      s = 2 * p / (1 + p ^ 2) ∧
      r = (1 - p ^ 2) / (1 + p ^ 2) := by
  let p : ℝ := s / (1 + r)
  have hden_pos : 0 < 1 + r := by linarith
  have hp0 : 0 ≤ p := div_nonneg hs0 (le_of_lt hden_pos)
  have hp1 : p ≤ 1 := by
    dsimp [p]
    rw [div_le_iff₀ hden_pos]
    have hs_le_one : s ≤ 1 := by nlinarith [hunit, hs0, sq_nonneg (s - 1)]
    linarith
  have hs_formula : s = 2 * p / (1 + p ^ 2) := by
    dsimp [p]
    field_simp [ne_of_gt hden_pos]
    nlinarith [hunit]
  have hr_formula : r = (1 - p ^ 2) / (1 + p ^ 2) := by
    dsimp [p]
    field_simp [ne_of_gt hden_pos]
    nlinarith [hunit]
  exact ⟨p, hp0, hp1, hs_formula, hr_formula⟩

/-- Normalize `0 ≤ t ≤ 3/4` to the unit interval by writing `t = 3z/4`. -/
theorem three_quarters_interval_param
    (t : ℝ)
    (ht0 : 0 ≤ t)
    (ht_le : t ≤ (3 / 4 : ℝ)) :
    ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧ t = 3 * z / 4 := by
  let z : ℝ := 4 * t / 3
  have hz0 : 0 ≤ z := by dsimp [z]; positivity
  have hz1 : z ≤ 1 := by dsimp [z]; nlinarith
  have ht : t = 3 * z / 4 := by dsimp [z]; ring
  exact ⟨z, hz0, hz1, ht⟩

/-- Normalize a nonnegative value below a positive upper bound to the unit
interval.  This is the `u` parameter in the complementary vertical branch. -/
theorem interval_upper_param
    (δ M : ℝ)
    (hδ0 : 0 ≤ δ)
    (hM_pos : 0 < M)
    (hδ_le : δ ≤ M) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ δ = u * M := by
  let u : ℝ := δ / M
  have hu0 : 0 ≤ u := div_nonneg hδ0 (le_of_lt hM_pos)
  have hu1 : u ≤ 1 := by
    dsimp [u]
    rw [div_le_iff₀ hM_pos]
    simpa using hδ_le
  have hδ : δ = u * M := by
    dsimp [u]
    field_simp [ne_of_gt hM_pos]
  exact ⟨u, hu0, hu1, hδ⟩

end CenterAreaLemma
