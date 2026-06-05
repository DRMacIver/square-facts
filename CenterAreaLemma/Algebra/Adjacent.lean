import CenterAreaLemma.Algebra.StraightSide

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma

/-- A unit normal that excludes the midpoint in the adjacent side-strip
geometry must point northwest.  This scalar lemma is the coordinate
consequence of `X,Y < 1`: neither a northeast-pointing nor a southwest-pointing
normal can have support at least `1` against the displacement `(-X,Y)`. -/
theorem adjacent_support_normal_points_northwest
    (X Y nx ny : ℝ)
    (hX0 : 0 ≤ X)
    (hXlt : X < 1)
    (hY0 : 0 ≤ Y)
    (hYlt : Y < 1)
    (hunit : nx ^ 2 + ny ^ 2 = 1)
    (hsupport : 1 ≤ -X * nx + Y * ny) :
    nx < 0 ∧ 0 < ny := by
  have hnx_le_one : nx ≤ 1 := by nlinarith [sq_nonneg nx, sq_nonneg (nx - 1)]
  have hneg_nx_le_one : -nx ≤ 1 := by nlinarith [sq_nonneg nx, sq_nonneg (nx + 1)]
  have hny_le_one : ny ≤ 1 := by nlinarith [sq_nonneg ny, sq_nonneg (ny - 1)]
  constructor
  · by_contra hnot
    have hnx_nonneg : 0 ≤ nx := le_of_not_gt hnot
    have hsupport_lt : -X * nx + Y * ny < 1 := by
      have hleft_nonpos : -X * nx ≤ 0 := by nlinarith
      have hright_le : Y * ny ≤ Y := by
        calc
          Y * ny ≤ Y * 1 := mul_le_mul_of_nonneg_left hny_le_one hY0
          _ = Y := by ring
      nlinarith
    nlinarith
  · by_contra hnot
    have hny_nonpos : ny ≤ 0 := le_of_not_gt hnot
    have hsupport_lt : -X * nx + Y * ny < 1 := by
      have hright_nonpos : Y * ny ≤ 0 := by nlinarith
      have hleft_le : -X * nx ≤ X := by
        calc
          -X * nx = X * (-nx) := by ring
          _ ≤ X * 1 := mul_le_mul_of_nonneg_left hneg_nx_le_one hX0
          _ = X := by ring
      nlinarith
    nlinarith

/-- The reflected scalar form: a unit normal with support at least `1` against
`(X,-Y)` with `X,Y < 1` must point southeast. -/
theorem support_normal_points_southeast
    (X Y nx ny : ℝ)
    (hX0 : 0 ≤ X)
    (hXlt : X < 1)
    (hY0 : 0 ≤ Y)
    (hYlt : Y < 1)
    (hunit : nx ^ 2 + ny ^ 2 = 1)
    (hsupport : 1 ≤ X * nx - Y * ny) :
    0 < nx ∧ ny < 0 := by
  have hunit_neg : (-nx) ^ 2 + (-ny) ^ 2 = 1 := by nlinarith
  have hsupport_neg : 1 ≤ -X * (-nx) + Y * (-ny) := by
    nlinarith
  rcases adjacent_support_normal_points_northwest X Y (-nx) (-ny)
      hX0 hXlt hY0 hYlt hunit_neg hsupport_neg with
    ⟨hx, hy⟩
  constructor <;> linarith

/-- Point-level version of `adjacent_support_normal_points_northwest` for the
right/top adjacent side-strip geometry. -/
theorem adjacent_side_strip_support_normal_points_northwest
    (B C n : Point)
    (hB : RightSideStrip B)
    (hC : TopSideStrip C)
    (harea : triangleArea origin B C < (1 / 2 : ℝ))
    (hunit : xCoord n ^ 2 + heightAboveXAxis n ^ 2 = (1 : ℝ))
    (hsupport : (1 : ℝ) ≤ inner ℝ (C - B) n) :
    xCoord n < 0 ∧ 0 < heightAboveXAxis n := by
  let p : ℝ := xCoord B - (1 / 2 : ℝ)
  let r : ℝ := (1 / 2 : ℝ) - heightAboveXAxis B
  let q : ℝ := heightAboveXAxis C - (1 / 2 : ℝ)
  let s : ℝ := (1 / 2 : ℝ) - xCoord C
  let X : ℝ := p + s
  let Y : ℝ := q + r
  rcases rightSideStrip_params B hB with ⟨hp, hr0, _hr1, _hxB, _hyB⟩
  rcases topSideStrip_params C hC with ⟨hq, _hs0, _hs1, _hyC, _hxC⟩
  have hdelta := adjacent_side_strip_delta_lt_one B C hB hC harea
  dsimp [p, r, q, s] at hdelta
  have hX0 : 0 ≤ X := by
    dsimp [X, p, s]
    nlinarith [hp]
  have hY0 : 0 ≤ Y := by
    dsimp [Y, q, r]
    nlinarith [hq, hr0]
  have hXlt : X < 1 := by
    dsimp [X, p, s]
    exact hdelta.1
  have hYlt : Y < 1 := by
    dsimp [Y, q, r]
    exact hdelta.2
  have hsupport_coords :
      (1 : ℝ) ≤ -X * xCoord n + Y * heightAboveXAxis n := by
    have hinner := inner_sub_left_eq_coords B C n
    have hxdisp : xCoord C - xCoord B = -X := by
      dsimp [X, p, s]
      ring
    have hydisp : heightAboveXAxis C - heightAboveXAxis B = Y := by
      dsimp [Y, q, r]
      ring
    rw [hinner, hxdisp, hydisp] at hsupport
    simpa using hsupport
  exact adjacent_support_normal_points_northwest X Y (xCoord n) (heightAboveXAxis n)
    hX0 hXlt hY0 hYlt hunit hsupport_coords

/-- Package an ordered northwest unit vector as `(-a,c)` with
`0 ≤ a ≤ c`. -/
theorem ordered_northwest_unit_vector_coordinates
    (n : Point)
    (hunit : xCoord n ^ 2 + heightAboveXAxis n ^ 2 = (1 : ℝ))
    (hx : xCoord n < 0)
    (_hy : 0 < heightAboveXAxis n)
    (horder : -xCoord n ≤ heightAboveXAxis n) :
    ∃ a c : ℝ,
      0 ≤ a ∧ a ≤ c ∧ a ^ 2 + c ^ 2 = 1 ∧
        n = point (-a) c := by
  refine ⟨-xCoord n, heightAboveXAxis n, ?_, ?_, ?_, ?_⟩
  · linarith
  · simpa using horder
  · nlinarith
  · ext i
    fin_cases i <;> simp [point, xCoord, heightAboveXAxis]

/-- The steep-normal oblique-clearance branch of the adjacent side-strip
midpoint trap.  This covers the complementary orientation `c < a` when the
square clears the fixed square by its oblique side. -/
theorem adjacent_steep_oblique_midpoint_inside_B_algebra
    (p q r s a c : ℝ)
    (hp : (1 / 2 : ℝ) ≤ p)
    (hq : (1 / 2 : ℝ) ≤ q)
    (hr0 : 0 ≤ r)
    (_hr1 : r ≤ (1 / 2 : ℝ))
    (hs0 : 0 ≤ s)
    (hs1 : s ≤ (1 / 2 : ℝ))
    (_ha0 : 0 ≤ a)
    (_hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hoblique : p * c - r * a ≥ (1 / 2 : ℝ))
    (hDlt :
      (1 / 2 : ℝ) * (p + q + r + s) + p * q - r * s < 1) :
    a * (p + s) + c * (q + r) < 1 := by
  by_contra hnot
  have hmid : 1 ≤ a * (p + s) + c * (q + r) := le_of_not_gt hnot
  nlinarith [sq_nonneg (a - c), sq_nonneg (a + c - 1),
    sq_nonneg (p * c - r * a - (1 / 2 : ℝ)), sq_nonneg (s - r)]

/-- Endpoint value used in the remaining steep-vertical adjacent branch.
After reducing to exact vertical contact, the endpoint `η = 1 / 2` of the
right-side height interval is nonnegative. -/
theorem adjacent_steep_vertical_endpoint_half
    (a c : ℝ)
    (_ha0 : 0 ≤ a)
    (_hc0 : 0 ≤ c)
    (_hca : c ≤ a)
    (hunit : a ^ 2 + c ^ 2 = 1) :
    a * (1 - ((1 + a + c) / 2) * (1 - (1 / 2 : ℝ))) +
        c * (1 - (1 / 2 : ℝ)) * (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) := by
  nlinarith [sq_nonneg (a - c), sq_nonneg (a + c - 1),
    sq_nonneg (1 - a), sq_nonneg (1 - c)]

/-- Reduced steep-vertical inequality for the adjacent side-strip branch.

After optimizing the support over the line `η * X + β * Y = 1`, exact vertical
contact gives `β = (1+a+c)/2`.  The remaining expression is a quadratic in
`η` on `[0,1/2]`; this proof writes it in Bernstein form on that interval. -/
theorem adjacent_steep_vertical_reduced_algebra
    (η a c : ℝ)
    (heta0 : 0 ≤ η)
    (hetahalf : η ≤ (1 / 2 : ℝ))
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c ≤ a)
    (hunit : a ^ 2 + c ^ 2 = 1) :
    a * (1 - ((1 + a + c) / 2) * (1 - η)) +
        c * (1 - η) * η ≤ η := by
  let v : ℝ := (1 + a + c) / 2
  let b0 : ℝ := a * (v - 1)
  let b1 : ℝ := b0 + (1 - a * v - c) / 4
  let b2 : ℝ :=
    (1 / 2 : ℝ) -
      (a * (1 - v * (1 - (1 / 2 : ℝ))) +
        c * (1 - (1 / 2 : ℝ)) * (1 / 2 : ℝ))
  have hb0 : 0 ≤ b0 := by
    dsimp [b0, v]
    have hac1 : 1 ≤ a + c := by
      nlinarith [sq_nonneg (a + c), sq_nonneg (a + c - 1)]
    nlinarith
  have hb1 : 0 ≤ b1 := by
    dsimp [b1, b0, v]
    nlinarith [sq_nonneg (a - c), sq_nonneg (a + c - 1),
      sq_nonneg (1 - a), sq_nonneg (1 - c)]
  have hb2 : 0 ≤ b2 := by
    dsimp [b2, v]
    have h := adjacent_steep_vertical_endpoint_half a c ha0 hc0 hca hunit
    linarith
  have hidentity :
      η - (a * (1 - v * (1 - η)) + c * (1 - η) * η) =
        (1 - 2 * η) ^ 2 * b0 + 4 * η * (1 - 2 * η) * b1 +
          (2 * η) ^ 2 * b2 := by
    dsimp [b0, b1, b2, v]
    ring
  have hweights0 : 0 ≤ (1 - 2 * η) ^ 2 * b0 := by
    exact mul_nonneg (sq_nonneg _) hb0
  have hweights1 : 0 ≤ 4 * η * (1 - 2 * η) * b1 := by
    have hη_nonneg : 0 ≤ η := heta0
    have hone_nonneg : 0 ≤ 1 - 2 * η := by nlinarith
    have hprod : 0 ≤ 4 * η * (1 - 2 * η) := by positivity
    exact mul_nonneg hprod hb1
  have hweights2 : 0 ≤ (2 * η) ^ 2 * b2 := by
    exact mul_nonneg (sq_nonneg _) hb2
  have hnonneg :
      0 ≤ (1 - 2 * η) ^ 2 * b0 + 4 * η * (1 - 2 * η) * b1 +
        (2 * η) ^ 2 * b2 := by
    nlinarith
  have hgap :
      0 ≤ η - (a * (1 - v * (1 - η)) + c * (1 - η) * η) := by
    rw [hidentity]
    exact hnonneg
  dsimp [v] at hgap
  nlinarith

/-- Linear-optimization form of the steep-vertical adjacent branch.

For steep normals `c < a`, the support `aX+cY` is maximized under
`ηX+βY<1` and `Y≥1-η` at the lower `Y` endpoint.  The exact vertical-contact
endpoint is controlled by `adjacent_steep_vertical_reduced_algebra`. -/
theorem adjacent_steep_vertical_area_support_bound
    (β η X Y a c : ℝ)
    (hβpos : 0 < β)
    (hβ_ge_one : 1 ≤ β)
    (hηpos : 0 < η)
    (heta_half : η ≤ (1 / 2 : ℝ))
    (hY_lower : 1 - η ≤ Y)
    (hDlt : η * X + β * Y < 1)
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hβ_ge_v : (1 + a + c) / 2 ≤ β) :
    a * X + c * Y < 1 := by
  let v : ℝ := (1 + a + c) / 2
  have heta0 : 0 ≤ η := le_of_lt hηpos
  have hY_bound : Y < (1 - η * X) / β := by
    rw [lt_div_iff₀ hβpos]
    nlinarith
  have hX_bound : X < (1 - β * (1 - η)) / η := by
    have hβY_lower : β * (1 - η) ≤ β * Y :=
      mul_le_mul_of_nonneg_left hY_lower (le_of_lt hβpos)
    have hηX_lt : η * X < 1 - β * (1 - η) := by
      nlinarith
    rw [lt_div_iff₀ hηpos]
    nlinarith
  have hcoef_pos : 0 < a - c * η / β := by
    have hfrac_le_one : η / β ≤ 1 := by
      rw [div_le_iff₀ hβpos]
      nlinarith
    have hcfrac_le : c * (η / β) ≤ c := by
      calc
        c * (η / β) ≤ c * 1 := mul_le_mul_of_nonneg_left hfrac_le_one hc0
        _ = c := by ring
    have hrewrite : c * η / β = c * (η / β) := by ring
    rw [hrewrite]
    nlinarith
  have hmid_le_area_endpoint :
      a * X + c * Y ≤ c / β + X * (a - c * η / β) := by
    have hY_le : Y ≤ (1 - η * X) / β := le_of_lt hY_bound
    have hcY_le : c * Y ≤ c * ((1 - η * X) / β) :=
      mul_le_mul_of_nonneg_left hY_le hc0
    have hid :
        a * X + c * ((1 - η * X) / β) =
          c / β + X * (a - c * η / β) := by
      field_simp [ne_of_gt hβpos]
      ring
    calc
      a * X + c * Y ≤ a * X + c * ((1 - η * X) / β) := by
        calc
          a * X + c * Y = c * Y + a * X := by ring
          _ ≤ c * ((1 - η * X) / β) + a * X :=
            add_le_add_left hcY_le (a * X)
          _ = a * X + c * ((1 - η * X) / β) := by ring
      _ = c / β + X * (a - c * η / β) := hid
  have harea_endpoint_lt_beta_endpoint :
      c / β + X * (a - c * η / β) <
        a * ((1 - β * (1 - η)) / η) + c * (1 - η) := by
    have hmono :
        X * (a - c * η / β) <
          ((1 - β * (1 - η)) / η) * (a - c * η / β) :=
      mul_lt_mul_of_pos_right hX_bound hcoef_pos
    have hid :
        c / β + ((1 - β * (1 - η)) / η) * (a - c * η / β) =
          a * ((1 - β * (1 - η)) / η) + c * (1 - η) := by
      field_simp [ne_of_gt hβpos, ne_of_gt hηpos]
      ring
    calc
      c / β + X * (a - c * η / β) =
          X * (a - c * η / β) + c / β := by ring
      _ < ((1 - β * (1 - η)) / η) * (a - c * η / β) + c / β :=
        add_lt_add_left hmono (c / β)
      _ = c / β + ((1 - β * (1 - η)) / η) * (a - c * η / β) := by ring
      _ = a * ((1 - β * (1 - η)) / η) + c * (1 - η) := hid
  have hbeta_endpoint_le_vertical_endpoint :
      a * ((1 - β * (1 - η)) / η) + c * (1 - η) ≤
        a * ((1 - v * (1 - η)) / η) + c * (1 - η) := by
    have hone_minus_nonneg : 0 ≤ 1 - η :=
      sub_nonneg.mpr (le_trans heta_half (by norm_num))
    have hnum_le : 1 - β * (1 - η) ≤ 1 - v * (1 - η) :=
      sub_le_sub_left (mul_le_mul_of_nonneg_right hβ_ge_v hone_minus_nonneg) 1
    have hdiv_le :
        (1 - β * (1 - η)) / η ≤ (1 - v * (1 - η)) / η :=
      div_le_div_of_nonneg_right hnum_le (le_of_lt hηpos)
    have hmul_le :
        a * ((1 - β * (1 - η)) / η) ≤
          a * ((1 - v * (1 - η)) / η) :=
      mul_le_mul_of_nonneg_left hdiv_le ha0
    exact add_le_add_left hmul_le (c * (1 - η))
  have hver_endpoint_le_one :
      a * ((1 - v * (1 - η)) / η) + c * (1 - η) ≤ 1 := by
    have hred :=
      adjacent_steep_vertical_reduced_algebra η a c
        heta0 heta_half ha0 hc0 (le_of_lt hca) hunit
    dsimp [v]
    have hηpos' : η ≠ 0 := ne_of_gt hηpos
    have hdiv_le :
        (a * (1 - ((1 + a + c) / 2) * (1 - η)) +
            c * (1 - η) * η) / η ≤ 1 := by
      rw [div_le_iff₀ hηpos]
      simpa using hred
    have hid :
        a * ((1 - ((1 + a + c) / 2) * (1 - η)) / η) + c * (1 - η) =
          (a * (1 - ((1 + a + c) / 2) * (1 - η)) +
            c * (1 - η) * η) / η := by
      field_simp [hηpos']
    rw [hid]
    exact hdiv_le
  exact lt_of_le_of_lt hmid_le_area_endpoint
    (lt_of_lt_of_le harea_endpoint_lt_beta_endpoint
      (le_trans hbeta_endpoint_le_vertical_endpoint hver_endpoint_le_one))

/-- The steep-normal vertical-clearance branch of the adjacent side-strip
midpoint trap.  This is the remaining complementary orientation `c < a` when
the right-side square clears vertically and not by the oblique side. -/
theorem adjacent_steep_vertical_midpoint_inside_B_algebra
    (p q r s a c : ℝ)
    (hp : (1 / 2 : ℝ) ≤ p)
    (hq : (1 / 2 : ℝ) ≤ q)
    (hr0 : 0 ≤ r)
    (hr1 : r ≤ (1 / 2 : ℝ))
    (hs0 : 0 ≤ s)
    (_hs1 : s ≤ (1 / 2 : ℝ))
    (ha0 : 0 ≤ a)
    (hc0 : 0 ≤ c)
    (hca : c < a)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hvertical : p ≥ (a + c) / 2)
    (_hoblique_fail : p * c - r * a < (1 / 2 : ℝ))
    (hDlt :
      (1 / 2 : ℝ) * (p + q + r + s) + p * q - r * s < 1) :
    a * (p + s) + c * (q + r) < 1 := by
  let β : ℝ := (1 / 2 : ℝ) + p
  let η : ℝ := (1 / 2 : ℝ) - r
  let X : ℝ := p + s
  let Y : ℝ := q + r
  have hβpos : 0 < β := by
    dsimp [β]
    linarith
  have hβ_ge_one : 1 ≤ β := by
    dsimp [β]
    linarith
  have heta0 : 0 ≤ η := by
    dsimp [η]
    linarith
  have heta_half : η ≤ (1 / 2 : ℝ) := by
    dsimp [η]
    linarith
  have hY_lower : 1 - η ≤ Y := by
    dsimp [η, Y]
    linarith
  have hD_expr :
      (1 / 2 : ℝ) * (p + q + r + s) + p * q - r * s = η * X + β * Y := by
    dsimp [β, η, X, Y]
    ring
  have hDlt_coords : η * X + β * Y < 1 := by
    rwa [hD_expr] at hDlt
  have hηpos : 0 < η := by
    by_contra hnot
    have hηle : η ≤ 0 := le_of_not_gt hnot
    have hηeq : η = 0 := by linarith
    have hY_ge_one : 1 ≤ Y := by nlinarith
    have hβY_ge_one : 1 ≤ β * Y := by
      have hβ_nonneg : 0 ≤ β := by linarith
      have hY_nonneg : 0 ≤ Y := by linarith
      nlinarith [mul_nonneg hβ_nonneg hY_nonneg]
    nlinarith
  have hβ_ge_v : (1 + a + c) / 2 ≤ β := by
    dsimp [β]
    nlinarith
  exact adjacent_steep_vertical_area_support_bound β η X Y a c
    hβpos hβ_ge_one hηpos heta_half hY_lower hDlt_coords
    ha0 hc0 hca hunit hβ_ge_v

/-- Scalar interval lemma behind the adjacent right-side clearance
alternative.  If an ordered normal pair `(c,a),(-a,c)` neither clears the
fixed square vertically nor by the oblique side through the northeast corner,
then the fixed right edge contains a point strictly inside the moving square.

The variable `t` is the vertical displacement from the moving center to that
point on the line `x = 1 / 2`. -/
theorem adjacent_right_edge_entry_interval
    (p r a c : ℝ)
    (hp : (1 / 2 : ℝ) ≤ p)
    (hr0 : 0 ≤ r)
    (hr1 : r ≤ (1 / 2 : ℝ))
    (ha0 : 0 ≤ a)
    (hac : a ≤ c)
    (hunit : a ^ 2 + c ^ 2 = 1)
    (hvertical_fail : p < (a + c) / 2)
    (hoblique_fail : p * c - r * a < (1 / 2 : ℝ)) :
    ∃ t : ℝ,
      r - 1 < t ∧ t < r ∧
        |a * t - p * c| < (1 / 2 : ℝ) ∧
          |p * a + c * t| < (1 / 2 : ℝ) := by
  have hc_nonneg : 0 ≤ c := le_trans ha0 hac
  have hc_pos : 0 < c := by nlinarith [hunit, ha0, hac]
  have ha_pos : 0 < a := by
    by_contra hnot
    have ha_nonpos : a ≤ 0 := le_of_not_gt hnot
    have ha_eq : a = 0 := by linarith
    have hc_sq : c ^ 2 = 1 := by nlinarith
    have hc_le_one : c ≤ 1 := by nlinarith [sq_nonneg (c - 1)]
    nlinarith
  let L1 : ℝ := (p * c - (1 / 2 : ℝ)) / a
  let L2 : ℝ := (-(1 / 2 : ℝ) - p * a) / c
  let L3 : ℝ := r - 1
  let L : ℝ := max (max L1 L2) L3
  let U1 : ℝ := ((1 / 2 : ℝ) - p * a) / c
  let U : ℝ := min U1 r
  have hL1_U1 : L1 < U1 := by
    dsimp [L1, U1]
    rw [div_lt_div_iff₀ ha_pos hc_pos]
    nlinarith
  have hL2_U1 : L2 < U1 := by
    dsimp [L2, U1]
    rw [div_lt_div_iff₀ hc_pos hc_pos]
    nlinarith
  have hL3_U1 : L3 < U1 := by
    dsimp [L3, U1]
    rw [lt_div_iff₀ hc_pos]
    have hp_upper_le : p ≤ (a + c) / 2 := le_of_lt hvertical_fail
    have ht0_nonneg : 0 ≤ (1 / 2 : ℝ) - p * a := by
      nlinarith [sq_nonneg (c - a)]
    nlinarith
  have hL_U1 : L < U1 := by
    dsimp [L]
    rw [max_lt_iff, max_lt_iff]
    exact ⟨⟨hL1_U1, hL2_U1⟩, hL3_U1⟩
  have hL1_r : L1 < r := by
    dsimp [L1]
    rw [div_lt_iff₀ ha_pos]
    nlinarith
  have hL2_r : L2 < r := by
    dsimp [L2]
    rw [div_lt_iff₀ hc_pos]
    nlinarith
  have hL3_r : L3 < r := by
    dsimp [L3]
    nlinarith
  have hL_r : L < r := by
    dsimp [L]
    rw [max_lt_iff, max_lt_iff]
    exact ⟨⟨hL1_r, hL2_r⟩, hL3_r⟩
  have hLU : L < U := by
    dsimp [U]
    exact lt_min hL_U1 hL_r
  rcases exists_between hLU with ⟨t, hLt, htU⟩
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · have hL3_le_L : L3 ≤ L := by
      dsimp [L]
      exact le_max_right _ _
    exact lt_of_le_of_lt hL3_le_L hLt
  · have hU_le_r : U ≤ r := by
      dsimp [U]
      exact min_le_right _ _
    exact lt_of_lt_of_le htU hU_le_r
  · have hL1_le_L : L1 ≤ L := by
      dsimp [L]
      exact le_trans (le_max_left _ _) (le_max_left _ _)
    have h_lower : -(1 / 2 : ℝ) < a * t - p * c := by
      have hL1_lt_t : L1 < t := lt_of_le_of_lt hL1_le_L hLt
      dsimp [L1] at hL1_lt_t
      rw [div_lt_iff₀ ha_pos] at hL1_lt_t
      nlinarith
    have h_upper : a * t - p * c < (1 / 2 : ℝ) := by
      have hU_le_U1 : U ≤ U1 := by
        dsimp [U]
        exact min_le_left _ _
      have htU1 : t < U1 := lt_of_lt_of_le htU hU_le_U1
      dsimp [U1] at htU1
      rw [lt_div_iff₀ hc_pos] at htU1
      nlinarith [hp, hac, sq_nonneg (c - a)]
    exact abs_lt.mpr ⟨h_lower, h_upper⟩
  · have hL2_le_L : L2 ≤ L := by
      dsimp [L]
      exact le_trans (le_max_right _ _) (le_max_left _ _)
    have h_lower : -(1 / 2 : ℝ) < p * a + c * t := by
      have hL2_lt_t : L2 < t := lt_of_le_of_lt hL2_le_L hLt
      dsimp [L2] at hL2_lt_t
      rw [div_lt_iff₀ hc_pos] at hL2_lt_t
      nlinarith
    have h_upper : p * a + c * t < (1 / 2 : ℝ) := by
      have hU_le_U1 : U ≤ U1 := by
        dsimp [U]
        exact min_le_left _ _
      have htU1 : t < U1 := lt_of_lt_of_le htU hU_le_U1
      dsimp [U1] at htU1
      rw [lt_div_iff₀ hc_pos] at htU1
      nlinarith
    exact abs_lt.mpr ⟨h_lower, h_upper⟩


end CenterAreaLemma
