# Formalization TODO

The first center-bound theorem is now formalized:

> If `N` interior-disjoint arbitrarily rotated unit squares have centers in an
> `a x b` rectangle, then `N <= (a + 1)(b + 1)`, with equality for integer
> `a,b`.

The main checked endpoint is:

```lean
SquareFacts.CenterBound.card_le_of_rotated_unit_square_centers
```

The supporting one-square score lower bound is also checked:

```lean
SquareFacts.RotatedSquare.centeredRectangleScoreMeasure_real_openUnitSquare_ge_one
```

Lean formalization has also started on the later TeX obstruction chapters.  In
`doc/chapters/nmax_two_obstructions.tex`, the center-distance lemma is checked
in squared-coordinate form, the rectangle diagonal distance estimate is checked
without square roots, and the triangle-in-rectangle estimate is checked in
explicit determinant-area form.  The metric branch of the restored
center-area proof is also checked: a non-obtuse triangle with all side lengths
at least `1` and one squared side length at least `2` has area at least
`1 / 2`.  This has also been wrapped for actual pairwise-disjoint
`openUnitSquare` hypotheses, so the remaining center-area gap is exactly the
all-squared-side-lengths-`< 2` arbitrary-orientation square-contact branch; Lean
now records this as the explicit `CenterAreaCompactBranch` and proves it
equivalent to the full quoted center-area lemma using the checked metric branch.
Lean also reduces this compact branch to the normalized branch where the chosen
central square is axis-aligned at the origin and the two outside squares retain
arbitrary orientations, while retaining the two origin-distance `< 2` bounds
from the actual compact branch.  The normalized fully axis-aligned compact
branch is now checked: disjointness from the central axis-aligned square
classifies each outside square by supporting side, and the same-side,
opposite-side, and adjacent-side theorems cover every pair of side choices.  The
full common-orientation center-area special case is also checked: the metric branch
handles large center distances, while the compact branch translates the central
square to the origin and then uses shared local coordinates to transport the
three common-orientation squares to the axis-aligned branch, preserving
disjointness, squared distances, non-obtuseness, and center-triangle area.  The
final axis-aligned extremal corner determinant calculation for that branch is
checked in horizontal- and vertical-gap forms and is packaged as a
`triangleArea >= 1/2` bound.  For
arbitrarily rotated outside squares already known to lie beyond adjacent sides
of a normalized central square, Lean checks that these coordinate bounds plus
the corresponding explicit corner coordinate gap imply the same area bound.
For actual axis-aligned outside squares, Lean also checks that their
disjointness gives the right/upper coordinate gap.  Lean now checks a concrete
counterexample showing that arbitrary rotated outside squares disjoint from the
normalized central square need not lie beyond any one of the four
side-supporting lines: a \(45\)-degree square centered at `(7/8, 7/8)` is
disjoint from the central open square, has squared center distance `< 2`, and
crosses the right and upper supporting lines while its center rules out the
left and lower alternatives.  Lean also checks a
concrete counterexample showing that this coordinate gap is not a direct
consequence of rotated adjacent-side disjointness: a pair of \(45\)-degree
outside squares with centers `(1/2 + sqrt 2 / 2, 1/4)` and
`(1/4, 1/2 + sqrt 2 / 2)` is disjoint and lies beyond the right/upper
supporting sides, but both coordinate gaps are `1/4 + sqrt 2 / 2 < 1`.  The
recovered `three_unit_squares_rectangle.tex` proof sketch follows the intended
minimal-counterexample and sliding-to-a-corner route, but it still contains
exactly the steps Lean has not justified: the side-neighbour classification
requires an additional contact or replacement argument, and the monotone
sliding step still has to prove preservation of disjointness and non-increase
of the determinant.  Do not count that recovered sketch as a proof of
`lem:center-area` until those steps are either formalized or replaced by a
cited theorem.  The opposite-side normalized branch is also checked: actual
rotated outside squares
beyond opposite horizontal or vertical supporting sides have squared center
distance at least `4`, so they cannot occur in the all-distances-`< 2` branch.
The same-supporting-side coordinate branch is also checked: if two outside
centers are both beyond the same side, have mutual squared distance at least
`1`, and the endpoint angles are non-obtuse, then the center-triangle area is
at least `1 / 2`.  This is also packaged for actual rotated outside squares
beyond any one of the four supporting sides of a normalized central square.
For the compact right/upper adjacent branch, Lean now also checks that if the
origin determinant is below `1`, then the right-to-upper center displacement
already points up and left; this uses only the side-support bounds, the compact
origin-distance bounds, and non-obtuseness at the origin, not a local
separating-axis hypothesis.
For the arbitrary-orientation right/upper adjacent branch, Lean now also checks
the subcases where separation occurs along one outside square's displayed axes
and that square has the smaller relevant displayed half-width: right-square
axes under the right-horizontal/upper-vertical half-width ordering, and the
coordinate-transposed upper-square-axis companion under the opposite ordering.
For all four signed local-coordinate branches, Lean now checks and packages the
stronger statement where the separation reaches the chosen square's own support
threshold, without any half-width ordering.  It also bridges the natural
relative-orientation projection threshold to these support-threshold packages
when the projected half-width dominates the chosen square's central support
half-width.  Lean also checks two separating-line facts for arbitrary rotated
open squares: such a projected half-width separation is sufficient for
disjointness, and, independently, convexity plus mathlib's Hahn-Banach
separation theorem gives a strict separating continuous linear functional for
any two disjoint open rotated squares.  Lean also checks the support-function
consequence of a strict separating line: the projected center displacement in
that line's nonzero normal direction is at least the sum of the two projected
half-widths.  This has also been packaged directly from disjointness by
expanding the abstract linear functional into nonzero scalar coordinate
coefficients, and then normalized to a unit direction.  In the compact
right/upper determinant-failure branch, Lean further combines the up-left
displacement sign with strict positivity of projected half-widths to show that
any unit separator obtained from disjointness cannot lie in the closed
southeast quadrant (`0 <= a` and `b <= 0`).
Lean now also applies this to the natural finite-axis relative-separation
threshold: if either outside square's southeast-oriented displayed second
normal separates the two outside squares in the compact right/upper branch,
then the determinant is already at least `1`, so the center-area bound follows
for that signed subcase.  The right/upper representative also has both signs
of each outside square's displayed first-normal finite-axis threshold checked:
each sign is just one of the northeast or southwest unit-separator cases.
Coordinate reflections now carry these first-normal triangle-area conclusions
to the left/upper, right/lower, and left/lower adjacent side positions, matching
the already-reflected southeast-oriented second-normal forms.
The arbitrary northwest support-threshold calculation is now checked directly:
with both outside orientations sign-normalized and a northwest unit separator
supplied by disjointness, the actual projected half-width sum satisfies the
disjunctive threshold.  Lean wires this into the arbitrary-orientation
right/upper adjacent branch, reflects it to the other adjacent side positions,
and packages the resulting arbitrary-orientation side-supported compact branch.
The remaining center-area work is therefore the central-crossing case, where an
outside rotated square fails all four sharp side-support inequalities for the
normalized central square.  Lean now names this exact residual normalized branch
as `CentralCrossingCompactBranch` and proves it equivalent to the full
normalized central compact branch, using the already checked side-supported
theorem for the complementary case.
It also proves that central crossing really means projection crossing of all
four supporting lines, and that a central-crossing square disjoint from the
normalized central square has its center in the strict support box but outside
the central open square, packaged as the four coordinate cases
`x >= 1 / 2`, `x <= -1 / 2`, `y >= 1 / 2`, or `y <= -1 / 2`.
Lean now uses reflection, coordinate swap, and interchange of the two outside
squares to reduce this residual branch to the representative input
`UpperRightCentralCrossingCompactBranch`: the first outside square is
central-crossing and its center satisfies `x >= 1 / 2` and `0 <= y`.  Lean now
also packages the representative center constraints `1 <= x^2 + y^2 < 2`, the
strict support box, and the right/upward overhang bounds
`2*x - 1 < |c| + |s|` and `2*y - 1 < |c| + |s|`.  Lean also proves that any
unit support-function separator between the normalized central square and this
upper-right crossing square points northeast.  The separator-direction lemma is
now generalized to all four closed quadrants by reflection: northeast,
northwest, southeast, or southwest according to the signs of the crossing
center, with existential separator versions packaged directly from
disjointness.  In this same upper-right representative, Lean now also checks
the side-supported subcases where the second outside square lies beyond the
left or lower side of the normalized central square.  In each case the compact
annulus for the crossing center and non-obtuseness at the origin force the
determinant-area bound directly.  Lean now names the actual remaining
upper-right input as `UpperRightCentralCrossingRemainingBranch`, explicitly
excluding those left/below second-square cases, and proves that this narrower
branch implies the old upper-right representative and hence the full
center-area lemma.  Lean further splits that remaining input into
`UpperRightCentralCrossingRightAboveSideBranch`, where the second square is
side-supported on the right or above, and
`UpperRightDoubleCentralCrossingBranch`, where both outside squares are
central-crossing.  Lean now also checks the right-supported subcase in which
the upper-right crossing center still has `B.2 < 1 / 2`: the inscribed disk in
the crossing square forces `1 <= B.1`, and the same-side-right determinant
estimate applies.  The side-supported residual is therefore narrowed to
`UpperRightCentralCrossingRightSideHighBranch`, where the second square is
right-supported and `1 / 2 <= B.2`, together with
`UpperRightCentralCrossingAboveSideBranch`.  Lean also checks the southwest
closed-quadrant subcase of this double-crossing branch: if the second center
has both coordinates nonpositive, the two annular center-distance lower bounds
and non-obtuseness at the origin force the determinant-area bound.  The
double-crossing input is therefore narrowed to
`UpperRightDoubleCentralCrossingNonSouthwestBranch`.
Lean also checks rational center-only
counterexamples to the analogous shortcut for the second square on the right
or upper side, so those remaining side-supported placements need genuine
square-disjointness or contact information rather than just the scalar center
constraints.
Numerical testing did not find a counterexample to the center-area lemma, but
the formal proof still needs a real argument for that case rather than a new
assumed input.
The sign split is nevertheless informative.  For example, in the sign case
`beta * s <= alpha * c` and `alpha * p <= beta * q`, the positive threshold
expression simplifies to
`(alpha * (1 + p - q) + beta * (1 - c + s)) / 2`; the two sign inequalities
bound the ratio `alpha / beta` between `s / c` and `q / p` when the displayed
coordinates are nonzero.  Lean now checks this representative sign
simplification, and it also checks the concave-quadratic interpolation step
showing that a squared threshold at an intermediate ratio follows from the two
endpoint thresholds.  Lean also checks the endpoint-coordinate order forced by
the orientation cross-inequality, both same-orientation endpoint inequalities,
the horizontal and vertical boundary inequalities for the left ratio endpoint,
the full left endpoint inequality under that cross-order, the full right
endpoint inequality under that cross-order, and the nonzero-coordinate wrapper:
under this sign case, the two endpoint threshold inequalities imply the full
squared threshold conclusion.  The same-orientation subcase and the whole
representative sign case, including the zero-coordinate orientation boundaries
compatible with that sign pattern, are now packaged all the way through that
wrapper.  Lean also rewrites this branch back into the original absolute-value
actual-support expression and exposes the threshold disjunction in the form
consumed by the adjacent-corner determinant criterion.  Thus the remaining
scalar work is to transport this branch across the other sign cases, not an
unstructured polynomial certificate.
Lean now also records that this cannot be reduced to independent one-square
positive-part threshold bounds: the axis-aligned orientation with northwest
weight `(1, 0)` is already a counterexample to that decomposition.
The proof of Theorem
`thm:three-square-thin` has also been formalized up to the compact center-area
branch, with that branch represented as an explicit Lean hypothesis rather than
as an axiom.  The same is true for Theorem
`thm:area-diameter-three-square` and Theorem
`thm:three-square-area-diagonal`.  The inscribed-disk and center-line
half-chord support lemmas used in the chord arguments are checked, as are the
scalar inequalities used inside the short-offset and offset square chord
lemmas.  The normalized vertical open-square forms of the short-offset and
offset chord lemmas are now packaged.  The short-offset package now includes
the closed endpoint hypothesis
`|x| <= (sqrt 2 - 1) / 2` for the foot-containing open unit interval and its
arbitrary-orientation endpoint-distance consequence, including the corresponding
endpoint-dot, middle-angle, ordered-rectangle, and area wrappers.  The offset
statement remains strict at `|x| < 1/2` to match the open-square model.  Lean
also checks the finite very-narrow short-offset assembly: once every middle
center has a signed offset at most `(sqrt 2 - 1) / 2` from the endpoint line
and its perpendicular foot lies on the endpoint segment, the closed
short-offset chord package supplies the unordered middle line intervals needed
for the finite interval-counting bridge.  Lean now also proves those
per-middle hypotheses from the height-ordered rectangle geometry and packages
the selected-endpoints cardinality bound `k + 2 <= floor(sqrt(w^2+h^2)) + 1`.
Lean now also checks the outer finite-cardinality wrapper: a hypothetical
overlarge finite subfamily is sorted by height, the bottom/top centers are used
as endpoints, the middle centers are enumerated between them, and the induced
order and pairwise-disjointness data feed the selected-endpoints theorem.  The
project-level finite-packing presentation of `N_max` is now explicit as
`NmaxLowerWitness`, `NmaxUpperBound`, and `NmaxValue`, and the exact
very-narrow equality is checked as `nmaxValue_very_narrow_strip`, using the
diagonal-chain construction for the lower bound and the finite-cardinality
theorem for the upper bound.  Lean
also checks Lemma
`lem:wide-strip-obtuse-triple` in coordinate form and the upper-bound reduction
in Theorem `thm:wide-three-square-sheared-threshold`, again with
the normalized central-square compact branch represented as the explicit
remaining center-area hypothesis.  The `r = 1`
two-column construction used for the construction half of that theorem is
checked as an explicit three-square configuration.  Lean also checks the
ordered-rectangle offset chord contradiction, the conditional ordered-center
no-four reduction in the upper-bound half of
Corollary `cor:exact-four-square-sheared-threshold`, deriving the first-three
vertical-span lower bound by translating those centers to their span rectangle.
Nat-indexed odd/even ordered-center bridge forms of Corollary
`cor:exact-wide-sheared-strip-bands` are also checked, combining the ordered
triple-gap estimates with the paired-gap summation contradictions.  The general
unordered finite odd/even threshold wrappers now remove the ordered-center
input by sorting an arbitrary embedded finite subfamily by height before
applying the checked ordered bridge.  The fixed five- and six-center wrappers
remain as named special cases, with corresponding finite-cardinality
`card <= 4` and `card <= 5` statements.
In
`doc/chapters/lattice_constructions.tex`, the diagonal chain, side-midpoint
three-center seed, alternating `45`-degree chain, alternating-axis zigzag
certificate, layered square-axis row certificate, the seven-square layered-row
corollary, small `45`-degree layered-square table, rectangular sheared grid,
four- and six-square sheared-grid corollaries, and full two-column odd-chain
construction are also checked.  The five-square corner-centre construction is
checked as a finite common-orientation certificate, as are the tiled
corner-centre construction and the side-interchanged sheared-grid construction
used for the even wide-strip lower thresholds.

## Checked Ingredients

- `SquareFacts.Basic.card_le_of_scores`: finite score bookkeeping.
- `SquareFacts.RectangleScore.card_le_of_score_ge_one`: rectangle area,
  boundary, and corner bookkeeping for pairwise-disjoint measurable sets.
- `SquareFacts.OneSquareScore.quadrantScoreCertificate_ge_quarter`: algebraic
  first-quadrant certificate lower bound.
- `SquareFacts.RegionBetween`: measure calculations for the explicit
  left-vertical and low-horizontal clipping formulas, plus the descending right
  cap, top cap, and peak-area decomposition.
- `SquareFacts.QuadrantGeometry`: containment of the explicit clipping regions
  in the normalized first-quadrant square.
- `SquareFacts.QuadrantScore.quadrantScore_ge_quarter`: normalized local
  first-quadrant score lower bound.
- `SquareFacts.RotatedSquare`: open rotated-square measurability, translation to
  centered score measure, four-quadrant decomposition, symmetry/reflection
  transport, open-square translation invariance for disjointness,
  arbitrary-orientation normalization, and the
  `mem_openUnitSquare_of_sqDistance_lt_quarter` /
  `centerLine_mem_openUnitSquare` inscribed-disk and center-line chord support
  lemmas.
- `SquareFacts.CenterBound.card_le_of_rotated_unit_square_centers`: final
  cardinality bound for finite families of pairwise-disjoint rotated-square
  interiors.
- `SquareFacts.ElementaryObstructions.center_sq_distance_ge_one_of_disjoint_openUnitSquare`:
  formal version of Lemma `lem:center-distance` from
  `doc/chapters/nmax_two_obstructions.tex`.
- `SquareFacts.ElementaryObstructions.sqDistance_le_rectangle_diagonal`:
  squared-coordinate version of the diagonal upper bound for two points in a
  rectangle, used in the proof of Theorem `thm:three-square-thin`.
- `SquareFacts.ElementaryObstructions.endpointDistance_le_rectangle_diagonal`:
  endpoint-distance version of the same diagonal upper bound, used in the
  exact very-narrow strip proof after the endpoint line has been selected.
- `SquareFacts.ElementaryObstructions.sqDistance_nonneg`,
  `SquareFacts.ElementaryObstructions.dotAt_leftEndpoint_eq_sqDistance_sub_middleDot`,
  `SquareFacts.ElementaryObstructions.dotAt_rightEndpoint_eq_sqDistance_sub_middleDot`,
  and
  `SquareFacts.ElementaryObstructions.endpoint_dots_nonneg_of_middleDot_nonpos`:
  checked the elementary coordinate fact that a right-or-obtuse middle angle
  makes both endpoint dot products nonnegative, matching the small-area chord
  proof's "other two angles are acute" step at the non-strict level needed by
  the endpoint framework.
- `SquareFacts.ElementaryObstructions.triangleArea_le_rectangle`: formal
  determinant-area version of Lemma `lem:triangle-rectangle` from
  `doc/chapters/nmax_two_obstructions.tex`.
- `SquareFacts.ElementaryObstructions.twiceTriangleArea_eq_two_mul_triangleArea`:
  checked the conversion between the determinant twice-area normalization and
  the ordinary triangle area used in the prose proofs.
- `SquareFacts.ElementaryObstructions.triangleArea_ge_half_of_nonobtuse_sqDistance_ge_one_of_sqDistance_ge_two`:
  checked the metric branch of the restored center-area proof: once a
  non-obtuse center triangle has all sides at least `1` and one side at least
  `sqrt 2`, its area is at least `1 / 2`.
- `SquareFacts.ElementaryObstructions.centerArea_metricBranch_of_sqDistance_ge_two`:
  applies that metric branch to actual pairwise-disjoint rotated open unit
  squares.  The only remaining center-area case is the one where all three
  squared side lengths are `< 2`.
- `SquareFacts.ElementaryObstructions.CenterAreaCompactBranch`,
  `SquareFacts.ElementaryObstructions.centerAreaLemma_of_compactBranch`, and
  `SquareFacts.ElementaryObstructions.centerAreaCompactBranch_of_centerAreaLemma`:
  isolate the exact remaining center-area proof obligation.  The full quoted
  center-area lemma is now checked equivalent to this compact branch, because
  the large-distance branch is already formalized.
- `SquareFacts.ElementaryObstructions.AxisAlignedCentralCompactBranch` and
  `SquareFacts.ElementaryObstructions.centerAreaCompactBranch_of_axisAlignedCentralCompactBranch`,
  together with
  `SquareFacts.ElementaryObstructions.centerAreaLemma_of_axisAlignedCentralCompactBranch`:
  reduce the remaining compact branch to the normalized case where the central
  square is the axis-aligned unit square at the origin, while the two outside
  squares still have arbitrary orientations.  The normalized branch now keeps
  the two origin-distance `< 2` hypotheses from the actual compact branch,
  then recovers the full quoted center-area lemma from that normalized branch.
- `SquareFacts.ElementaryObstructions.UpperRightCentralCrossingCompactBranch`,
  `SquareFacts.ElementaryObstructions.UpperRightCentralCrossingRemainingBranch`,
  `SquareFacts.ElementaryObstructions.UpperRightCentralCrossingRightAboveSideBranch`,
  `SquareFacts.ElementaryObstructions.UpperRightCentralCrossingRightSideHighBranch`,
  `SquareFacts.ElementaryObstructions.UpperRightCentralCrossingAboveSideBranch`,
  `SquareFacts.ElementaryObstructions.UpperRightDoubleCentralCrossingBranch`,
  `SquareFacts.ElementaryObstructions.UpperRightDoubleCentralCrossingNonSouthwestBranch`,
  `SquareFacts.ElementaryObstructions.center_firstCoord_ge_one_of_disjoint_origin_right_of_abs_second_lt_half`,
  `SquareFacts.ElementaryObstructions.upperRightCentralCrossing_center_constraints`,
  `SquareFacts.ElementaryObstructions.upperRightCentralCrossing_unitSeparator_northeast`,
  `SquareFacts.ElementaryObstructions.exists_northeast_unitSeparator_of_upperRightCentralCrossing`,
  `SquareFacts.ElementaryObstructions.originCentralCrossing_unitSeparator_northeast_of_nonneg`,
  `SquareFacts.ElementaryObstructions.exists_northeast_unitSeparator_of_originCentralCrossing_nonneg`,
  `SquareFacts.ElementaryObstructions.originCentralCrossing_unitSeparator_northwest_of_nonpos_nonneg`,
  `SquareFacts.ElementaryObstructions.exists_northwest_unitSeparator_of_originCentralCrossing_nonpos_nonneg`,
  `SquareFacts.ElementaryObstructions.originCentralCrossing_unitSeparator_southeast_of_nonneg_nonpos`,
  `SquareFacts.ElementaryObstructions.exists_southeast_unitSeparator_of_originCentralCrossing_nonneg_nonpos`,
  `SquareFacts.ElementaryObstructions.originCentralCrossing_unitSeparator_southwest_of_nonpos_nonpos`,
  `SquareFacts.ElementaryObstructions.exists_southwest_unitSeparator_of_originCentralCrossing_nonpos_nonpos`,
  `SquareFacts.ElementaryObstructions.upperRight_center_triangleArea_ge_half_of_openUnitSquare_left`,
  `SquareFacts.ElementaryObstructions.upperRight_center_triangleArea_ge_half_of_openUnitSquare_below`,
  `SquareFacts.ElementaryObstructions.upperRight_center_triangleArea_ge_half_of_southwest_center`,
  `SquareFacts.ElementaryObstructions.upperRight_center_triangleArea_ge_half_of_openUnitSquare_right_low_center`,
  `SquareFacts.ElementaryObstructions.upperRightCentralCrossingCompactBranch_of_remaining`,
  `SquareFacts.ElementaryObstructions.upperRightCentralCrossingRightAboveSideBranch_of_rightHigh_or_above`,
  `SquareFacts.ElementaryObstructions.upperRightCentralCrossingRemainingBranch_of_rightAboveSide_or_doubleCrossing`,
  `SquareFacts.ElementaryObstructions.upperRightCentralCrossingCompactBranch_of_rightAboveSide_or_doubleCrossing`,
  `SquareFacts.ElementaryObstructions.upperRightDoubleCentralCrossingBranch_of_nonSouthwest`,
  `SquareFacts.ElementaryObstructions.upperRightCentralCrossingCompactBranch_of_rightAboveSide_or_nonSouthwestDoubleCrossing`,
  `SquareFacts.ElementaryObstructions.upperRightCentralCrossingCompactBranch_of_rightHigh_or_above_or_nonSouthwestDoubleCrossing`,
  `SquareFacts.ElementaryObstructions.RightCentralCrossingCompactBranch`,
  `SquareFacts.ElementaryObstructions.FirstCentralCrossingCompactBranch`,
  `SquareFacts.ElementaryObstructions.CentralCrossingCompactBranch`,
  `SquareFacts.ElementaryObstructions.rightCentralCrossingCompactBranch_of_upperRightCentralCrossingCompactBranch`,
  `SquareFacts.ElementaryObstructions.firstCentralCrossingCompactBranch_of_rightCentralCrossingCompactBranch`,
  `SquareFacts.ElementaryObstructions.centralCrossingCompactBranch_of_firstCentralCrossingCompactBranch`,
  `SquareFacts.ElementaryObstructions.centralCrossingCompactBranch_of_rightCentralCrossingCompactBranch`,
  `SquareFacts.ElementaryObstructions.axisAlignedCentralCompactBranch_of_centralCrossingCompactBranch`,
  `SquareFacts.ElementaryObstructions.centralCrossingCompactBranch_of_axisAlignedCentralCompactBranch`,
  `SquareFacts.ElementaryObstructions.axisAlignedCentralCompactBranch_iff_centralCrossingCompactBranch`,
  `SquareFacts.ElementaryObstructions.centerAreaCompactBranch_of_centralCrossingCompactBranch`,
  `SquareFacts.ElementaryObstructions.centerAreaLemma_of_centralCrossingCompactBranch`,
  `SquareFacts.ElementaryObstructions.axisAlignedCentralCompactBranch_of_rightCentralCrossingCompactBranch`,
  `SquareFacts.ElementaryObstructions.centerAreaCompactBranch_of_rightCentralCrossingCompactBranch`,
  `SquareFacts.ElementaryObstructions.centerAreaLemma_of_rightCentralCrossingCompactBranch`,
  `SquareFacts.ElementaryObstructions.centralCrossingCompactBranch_of_upperRightCentralCrossingCompactBranch`,
  `SquareFacts.ElementaryObstructions.axisAlignedCentralCompactBranch_of_upperRightCentralCrossingCompactBranch`,
  `SquareFacts.ElementaryObstructions.centerAreaCompactBranch_of_upperRightCentralCrossingCompactBranch`,
  `SquareFacts.ElementaryObstructions.centerAreaLemma_of_upperRightCentralCrossingCompactBranch`,
  `SquareFacts.ElementaryObstructions.centralCrossingCompactBranch_of_upperRightCentralCrossingRemainingBranch`,
  `SquareFacts.ElementaryObstructions.axisAlignedCentralCompactBranch_of_upperRightCentralCrossingRemainingBranch`,
  `SquareFacts.ElementaryObstructions.centerAreaCompactBranch_of_upperRightCentralCrossingRemainingBranch`,
  `SquareFacts.ElementaryObstructions.centerAreaLemma_of_upperRightCentralCrossingRemainingBranch`,
  `SquareFacts.ElementaryObstructions.centralCrossingCompactBranch_of_rightAboveSide_or_doubleCrossing`,
  `SquareFacts.ElementaryObstructions.axisAlignedCentralCompactBranch_of_rightAboveSide_or_doubleCrossing`,
  `SquareFacts.ElementaryObstructions.centerAreaCompactBranch_of_rightAboveSide_or_doubleCrossing`,
  `SquareFacts.ElementaryObstructions.centerAreaLemma_of_rightAboveSide_or_doubleCrossing`,
  `SquareFacts.ElementaryObstructions.centralCrossingCompactBranch_of_rightAboveSide_or_nonSouthwestDoubleCrossing`,
  `SquareFacts.ElementaryObstructions.axisAlignedCentralCompactBranch_of_rightAboveSide_or_nonSouthwestDoubleCrossing`,
  `SquareFacts.ElementaryObstructions.centerAreaCompactBranch_of_rightAboveSide_or_nonSouthwestDoubleCrossing`,
  `SquareFacts.ElementaryObstructions.centerAreaLemma_of_rightAboveSide_or_nonSouthwestDoubleCrossing`,
  `SquareFacts.ElementaryObstructions.centralCrossingCompactBranch_of_rightHigh_or_above_or_nonSouthwestDoubleCrossing`,
  `SquareFacts.ElementaryObstructions.axisAlignedCentralCompactBranch_of_rightHigh_or_above_or_nonSouthwestDoubleCrossing`,
  `SquareFacts.ElementaryObstructions.centerAreaCompactBranch_of_rightHigh_or_above_or_nonSouthwestDoubleCrossing`,
  and
  `SquareFacts.ElementaryObstructions.centerAreaLemma_of_rightHigh_or_above_or_nonSouthwestDoubleCrossing`:
  name the exact residual branch after the arbitrary-orientation side-supported
  theorem.  The normalized compact branch is now equivalent to the case where
  at least one outside square is central-crossing, i.e. not side-supported
  relative to the normalized central square.  Lean further reduces this
  residual branch by symmetry to the representative case where the first
  outside square is central-crossing and its center satisfies `x >= 1 / 2` and
  `0 <= y`, then narrows that representative by removing the already checked
  cases where the second outside square is side-supported on the left or below.
  The remaining representative input is now explicitly split into side support
  for the second square versus double central crossing.  The side-supported
  branch is narrowed to the right-side high-center case and the above-side case
  by discharging the right-side low-center case, and the double-crossing branch
  is further narrowed by discharging the southwest closed-quadrant second-center
  case.
- `SquareFacts.ElementaryObstructions.axisAlignedCentral_sideSupport_counterexample`:
  checks that arbitrary rotated outside squares disjoint from the normalized
  central square do not automatically lie beyond one of the four
  side-supporting lines.  This rules out replacing the remaining compact branch
  by the axis-aligned side-classification argument without an additional
  contact/sliding or direct rotated-contact estimate.
- `SquareFacts.ElementaryObstructions.center_firstCoord_ge_one_of_openUnitSquare_right_of_axisAligned`
  and
  `SquareFacts.ElementaryObstructions.center_firstCoord_le_neg_one_of_openUnitSquare_left_of_axisAligned`,
  together with
  `SquareFacts.ElementaryObstructions.center_secondCoord_ge_one_of_openUnitSquare_above_of_axisAligned`
  and
  `SquareFacts.ElementaryObstructions.center_secondCoord_le_neg_one_of_openUnitSquare_below_of_axisAligned`:
  check the support-radius facts that a rotated unit square lying wholly beyond
  a supporting side of the central axis-aligned unit square has the expected
  center-coordinate bound.
- `SquareFacts.ElementaryObstructions.center_firstCoord_ge_half_add_half_sum_of_openUnitSquare_right`
  and
  `SquareFacts.ElementaryObstructions.center_secondCoord_ge_half_add_half_sum_of_openUnitSquare_above`:
  check sharper displayed-coordinate support bounds, giving the center at least
  `(c + s) / 2` past the supporting line.  These are sharp after sign
  normalization and are intended for the remaining compact adjacent-contact
  branch.
- `SquareFacts.ElementaryObstructions.center_firstCoord_ge_half_add_half_abs_sum_of_openUnitSquare_right`
  and
  `SquareFacts.ElementaryObstructions.center_secondCoord_ge_half_add_half_abs_sum_of_openUnitSquare_above`,
  together with
  `SquareFacts.ElementaryObstructions.center_firstCoord_le_neg_half_add_half_abs_sum_of_openUnitSquare_left`
  and
  `SquareFacts.ElementaryObstructions.center_secondCoord_le_neg_half_add_half_abs_sum_of_openUnitSquare_below`:
  check the orientation-invariant form of the previous support bounds on all
  four sides, with horizontal or vertical half-width `(|c| + |s|) / 2`.
  These remove the displayed-sign artefact from the remaining adjacent-contact
  branch.
- `SquareFacts.ElementaryObstructions.abs_firstCoord_sub_center_le_half_abs_sum_of_mem_openUnitSquare`,
  `SquareFacts.ElementaryObstructions.abs_secondCoord_sub_center_le_half_abs_sum_of_mem_openUnitSquare`,
  `SquareFacts.ElementaryObstructions.openUnitSquare_right_of_center_firstCoord_ge_half_add_half_abs_sum`,
  `SquareFacts.ElementaryObstructions.openUnitSquare_left_of_center_firstCoord_le_neg_half_add_half_abs_sum`,
  `SquareFacts.ElementaryObstructions.openUnitSquare_above_of_center_secondCoord_ge_half_add_half_abs_sum`,
  `SquareFacts.ElementaryObstructions.openUnitSquare_below_of_center_secondCoord_le_neg_half_add_half_abs_sum`,
  `SquareFacts.ElementaryObstructions.openUnitSquare_right_iff_center_firstCoord_ge_half_add_half_abs_sum`,
  `SquareFacts.ElementaryObstructions.openUnitSquare_left_iff_center_firstCoord_le_neg_half_add_half_abs_sum`,
  `SquareFacts.ElementaryObstructions.openUnitSquare_above_iff_center_secondCoord_ge_half_add_half_abs_sum`,
  `SquareFacts.ElementaryObstructions.openUnitSquare_below_iff_center_secondCoord_le_neg_half_add_half_abs_sum`,
  `SquareFacts.ElementaryObstructions.originSideSupported`,
  `SquareFacts.ElementaryObstructions.originCentralCrossing`,
  `SquareFacts.ElementaryObstructions.originCentralCrossing_iff_exists_crosses_support_lines`,
  `SquareFacts.ElementaryObstructions.not_sideSupported_openUnitSquare_iff_center_inside_support_box`,
  `SquareFacts.ElementaryObstructions.originCentralCrossing_iff_center_inside_support_box`,
  `SquareFacts.ElementaryObstructions.center_abs_first_or_second_ge_half_of_disjoint_origin`,
  `SquareFacts.ElementaryObstructions.originCentralCrossing_center_in_annular_support_box`,
  `SquareFacts.ElementaryObstructions.center_four_cases_of_disjoint_origin`,
  `SquareFacts.ElementaryObstructions.originCentralCrossing_center_in_four_case_support_box`,
  `SquareFacts.ElementaryObstructions.originCentralCrossing_reflectFirst`,
  and
  `SquareFacts.ElementaryObstructions.originCentralCrossing_reflectSecond`:
  check the converses to the sharp side-support bounds.  A square lies beyond a
  supporting side exactly when the corresponding center coordinate is at least
  the projected half-width past that side; failing all four side supports is
  therefore the strict central-crossing support box condition on its center.
  Lean also records the projection-crossing form and the annular fact forced by
  disjointness from the normalized central open square, packaged as the four
  coordinate cases `x >= 1 / 2`, `x <= -1 / 2`, `y >= 1 / 2`, or
  `y <= -1 / 2`.  The reflection lemmas record that central crossing is
  preserved by horizontal and vertical coordinate reflection, with the displayed
  orientation reflected accordingly.  The upper-right representative center
  lemma records the annular compact constraints, the strict support box, and the
  coordinate overhang bounds available after the symmetry reduction.  The
  corresponding separator lemma proves that every unit support-function
  separator between the normalized central square and that upper-right crossing
  square points northeast.  Reflection now gives the corresponding all-quadrant
  forms: northeast for nonnegative coordinates, northwest for `x <= 0 <= y`,
  southeast for `y <= 0 <= x`, and southwest for nonpositive coordinates, with
  existential versions packaged directly from disjointness.  Two more
  upper-right subcases are checked directly: if the second outside square is
  side-supported on the left or below, the determinant-area bound follows from
  the crossing center's annular lower bound and the origin non-obtuse dot
  product.
- `SquareFacts.ElementaryObstructions.upperRight_rightSide_scalar_shortcut_counterexample`
  and
  `SquareFacts.ElementaryObstructions.upperRight_upperSide_scalar_shortcut_counterexample`:
  record that the remaining upper-right side-supported positions for the
  second square cannot be proved from center-only scalar hypotheses.  There are
  rational center configurations satisfying the upper-right annulus, compact
  center-distance bounds, center separation, and non-obtuseness, with the
  second center on the right or upper side respectively, but with
  center-triangle area `< 1 / 2`.
- `SquareFacts.ElementaryObstructions.oppositeHorizontal_sqDistance_ge_four_of_openUnitSquare_sides`
  and
  `SquareFacts.ElementaryObstructions.oppositeVertical_sqDistance_ge_four_of_openUnitSquare_sides`:
  check the normalized opposite-side branch of the restored center-area proof:
  actual rotated outside squares beyond opposite supporting sides have squared
  center distance at least `4`.
- `SquareFacts.ElementaryObstructions.sameSideRight_triangleArea_ge_half`,
  `SquareFacts.ElementaryObstructions.sameSideLeft_triangleArea_ge_half`,
  `SquareFacts.ElementaryObstructions.sameSideAbove_triangleArea_ge_half`,
  and
  `SquareFacts.ElementaryObstructions.sameSideBelow_triangleArea_ge_half`:
  checks the same-supporting-side branch of the restored center-area proof in
  coordinates: if two centers both lie beyond the same supporting side, their
  mutual distance is at least `1`, and the two endpoint angles are non-obtuse,
  then the center-triangle area is at least `1 / 2`.
- `SquareFacts.ElementaryObstructions.sameSideRight_triangleArea_ge_half_of_openUnitSquare_right`,
  `SquareFacts.ElementaryObstructions.sameSideLeft_triangleArea_ge_half_of_openUnitSquare_left`,
  `SquareFacts.ElementaryObstructions.sameSideAbove_triangleArea_ge_half_of_openUnitSquare_above`,
  and
  `SquareFacts.ElementaryObstructions.sameSideBelow_triangleArea_ge_half_of_openUnitSquare_below`:
  packages the same-supporting-side branch for actual rotated outside squares
  lying beyond the same supporting side of the normalized central axis-aligned
  square.
- `SquareFacts.ElementaryObstructions.rightUpper_det_lt_one_forces_positive_cross`,
  `SquareFacts.ElementaryObstructions.rightUpper_det_lt_one_forces_capacity`,
  and `SquareFacts.ElementaryObstructions.rightUpper_det_lt_one_forces_delta_signs`:
  check the first contradiction steps for the normalized right/upper adjacent
  branch.  If the determinant were below `1`, then the off-axis coordinates
  `y` and `u` must both be positive, and the determinant failure forces the
  strict disk-capacity inequality
  `(x * v - 1)^2 < (2 - x^2) * (2 - v^2)`.  In the compact branch, the two
  origin-distance bounds also force the displacement from the right center to
  the upper center to point up and left, without any local separating-axis
  hypothesis.
- `SquareFacts.ElementaryObstructions.rightUpper_det_lt_one_forces_delta_signs_of_beta`:
  keeps the corresponding scalar sign step for local-coordinate branches where
  the proof uses endpoint non-obtuseness and a positive second local-coordinate
  separation instead of the compact origin-distance bounds.
- `SquareFacts.ElementaryObstructions.rightUpper_cornerSupport_det_ge_one_of_localSep`
  and `SquareFacts.ElementaryObstructions.rightUpper_det_ge_one_of_localSep`:
  check the scalar support calculation for that signed positive
  local-separation case.  With sharp `(1 + c + s) / 2` right/upper support
  bounds and outside-center displacement length at most `sqrt 2`, the
  determinant is at least `1`.
- `SquareFacts.ElementaryObstructions.rightUpper_cornerSupport_det_ge_one_of_firstLocalSep`
  and `SquareFacts.ElementaryObstructions.rightUpper_det_sq_ge_one_of_firstLocalSep`:
  check the positive first-local-coordinate branch.  This branch needs an
  absolute-determinant conclusion: the signed determinant can be negative, but
  its square is at least `1`.
- `SquareFacts.ElementaryObstructions.rightUpper_det_sq_ge_one_of_negSecondLocalSep`
  and `SquareFacts.ElementaryObstructions.rightUpper_det_sq_ge_one_of_negFirstLocalSep`:
  check the two negative local-coordinate branches in absolute-determinant
  form.  The negative second-coordinate branch reduces to same-side estimates;
  the negative first-coordinate branch follows by coordinate-swap symmetry from
  the positive first-coordinate branch.
- `SquareFacts.ElementaryObstructions.adjacentRightAbove_det_lt_one_forces_positive_cross`,
  `SquareFacts.ElementaryObstructions.adjacentRightAbove_det_lt_one_forces_capacity`,
  and `SquareFacts.ElementaryObstructions.adjacentRightAbove_det_lt_one_forces_delta_signs`:
  package the preceding determinant-failure steps for actual right/upper
  side-separated rotated outside squares.
- `SquareFacts.ElementaryObstructions.adjacentRightAbove_det_lt_one_forces_delta_signs_of_beta`:
  packages the local-separation scalar variant at point level for actual
  right/upper side-separated rotated outside squares.
- `SquareFacts.ElementaryObstructions.adjacentRightAbove_det_ge_one_of_sameOrientation_localSep`
  and
  `SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_sameOrientation_localSep`:
  prove the positive second-local-coordinate branch of the common-orientation
  right/upper adjacent case at point level.
- `SquareFacts.ElementaryObstructions.adjacentRightAbove_det_sq_ge_one_of_sameOrientation_firstLocalSep`
  and
  `SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_sameOrientation_firstLocalSep`:
  prove the positive first-local-coordinate branch of the common-orientation
  right/upper adjacent case at point level.
- `SquareFacts.ElementaryObstructions.adjacentRightAbove_det_sq_ge_one_of_sameOrientation_negSecondLocalSep`,
  `SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_sameOrientation_negSecondLocalSep`,
  `SquareFacts.ElementaryObstructions.adjacentRightAbove_det_sq_ge_one_of_sameOrientation_negFirstLocalSep`,
  and
  `SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_sameOrientation_negFirstLocalSep`:
  prove the two negative local-coordinate branches of the common-orientation
  right/upper adjacent case at point level.
- `SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_sameOrientation`:
  sign-normalizes an arbitrary common displayed orientation, then combines the
  four signed local-separation branches with the checked same-orientation
  disjointness criterion, completing the same-orientation right/upper adjacent
  subcase without a `c >= 0`, `s >= 0` display-orientation hypothesis.
- `SquareFacts.ElementaryObstructions.adjacentRightAbove_det_ge_one_of_rightOrientation_localSep`,
  `SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_localSep`,
  `SquareFacts.ElementaryObstructions.adjacentRightAbove_det_ge_one_of_rightOrientation_strongLocalSep`,
  `SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_strongLocalSep`,
  `SquareFacts.ElementaryObstructions.adjacentRightAbove_det_sq_ge_one_of_rightOrientation_firstLocalSep`,
  `SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_firstLocalSep`,
  `SquareFacts.ElementaryObstructions.adjacentRightAbove_det_sq_ge_one_of_rightOrientation_strongFirstLocalSep`,
  `SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_strongFirstLocalSep`,
  `SquareFacts.ElementaryObstructions.adjacentRightAbove_det_sq_ge_one_of_rightOrientation_negSecondLocalSep`,
  `SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_negSecondLocalSep`,
  `SquareFacts.ElementaryObstructions.adjacentRightAbove_det_sq_ge_one_of_rightOrientation_strongNegSecondLocalSep`,
  `SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_strongNegSecondLocalSep`,
  `SquareFacts.ElementaryObstructions.adjacentRightAbove_det_sq_ge_one_of_rightOrientation_negFirstLocalSep`,
  `SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_negFirstLocalSep`,
  `SquareFacts.ElementaryObstructions.adjacentRightAbove_det_sq_ge_one_of_rightOrientation_strongNegFirstLocalSep`,
  and
  `SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_strongNegFirstLocalSep`:
  extend the four right/upper local-separation branches from the
  same-orientation case to arbitrary outside orientations, provided the
  separating axes are those of the right square and the upper center is high
  enough for the right square's displayed half-width.
  The `strongLocalSep`, `strongFirstLocalSep`, `strongNegSecondLocalSep`, and
  `strongNegFirstLocalSep` variants cover all four signed local-coordinate
  branches under the right square's own support-threshold separation and do not
  require a comparison with the upper square's displayed half-width.
- `SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_strongSep`:
  packages the four strengthened right-square-axis branches into the single
  disjunctive support-threshold endpoint needed by a future adjacent-contact
  sliding/replacement proof.
- `SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_relativeSep`:
  bridges the natural right-square-axis separating-axis threshold, using the
  upper square's projected half-width in the right square's displayed axes, to
  the support-threshold package when that projected half-width dominates the
  right square's central support half-width.
- `SquareFacts.ElementaryObstructions.adjacentLeftAbove_triangleArea_ge_half_of_rightOrientation_relativeSep`,
  `SquareFacts.ElementaryObstructions.adjacentRightBelow_triangleArea_ge_half_of_rightOrientation_relativeSep`,
  and
  `SquareFacts.ElementaryObstructions.adjacentLeftBelow_triangleArea_ge_half_of_rightOrientation_relativeSep`:
  reflect the right-square-axis relative-projection bridge to the other
  adjacent side positions, with the corresponding reflected sign conventions.
- `SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_sep_of_halfWidth_le`:
  packages the preceding arbitrary-orientation right-square-axis branches for
  the case where the right square's displayed half-width is at most the upper
  square's displayed vertical half-width.  This narrows the remaining
  adjacent-contact work to the complementary axis and half-width choices.
- `SquareFacts.ElementaryObstructions.adjacentLeftAbove_triangleArea_ge_half_of_rightOrientation_sep_of_halfWidth_le`,
  `SquareFacts.ElementaryObstructions.adjacentRightBelow_triangleArea_ge_half_of_rightOrientation_sep_of_halfWidth_le`,
  and
  `SquareFacts.ElementaryObstructions.adjacentLeftBelow_triangleArea_ge_half_of_rightOrientation_sep_of_halfWidth_le`:
  reflect the right/upper right-square-axis half-width-ordered package to the
  other adjacent side positions, with the corresponding reflected sign
  conventions.
- `SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_sep_of_halfWidth_le`:
  proves the coordinate-transposed companion: if the separating axis is one of
  the upper square's displayed axes and the upper square's displayed vertical
  half-width is at most the right square's displayed horizontal half-width,
  then the right/upper adjacent branch also gives center-triangle area at least
  `1 / 2`.
- `SquareFacts.ElementaryObstructions.adjacentLeftAbove_triangleArea_ge_half_of_upperOrientation_sep_of_halfWidth_le`,
  `SquareFacts.ElementaryObstructions.adjacentRightBelow_triangleArea_ge_half_of_lowerOrientation_sep_of_halfWidth_le`,
  and
  `SquareFacts.ElementaryObstructions.adjacentLeftBelow_triangleArea_ge_half_of_lowerOrientation_sep_of_halfWidth_le`:
  reflect the upper/lower-square-axis half-width-ordered package to the other
  adjacent side positions, again with the reflected sign conventions.
- `SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_strongLocalSep`:
  proves the coordinate-transposed strengthened positive local-coordinate
  branch, again with the chosen square's own support-threshold separation and
  no half-width ordering assumption.
- `SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_strongFirstLocalSep`:
  proves the coordinate-transposed strengthened positive first-local-coordinate
  branch, again with the chosen square's own support-threshold separation and
  no half-width ordering assumption.
- `SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_strongNegSecondLocalSep`:
  proves the coordinate-transposed strengthened negative second-local-coordinate
  branch, again with the chosen square's own support-threshold separation and
  no half-width ordering assumption.
- `SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_strongNegFirstLocalSep`:
  proves the coordinate-transposed strengthened negative first-local-coordinate
  branch, again with the chosen square's own support-threshold separation and
  no half-width ordering assumption.
- `SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_strongSep`:
  packages the four strengthened upper-square-axis branches into the
  coordinate-transposed disjunctive support-threshold endpoint.
- `SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_relativeSep`:
  proves the coordinate-transposed relative-projection bridge for separations
  detected in the upper square's displayed axes.
- `SquareFacts.ElementaryObstructions.adjacentLeftAbove_triangleArea_ge_half_of_upperOrientation_relativeSep`,
  `SquareFacts.ElementaryObstructions.adjacentRightBelow_triangleArea_ge_half_of_lowerOrientation_relativeSep`,
  and
  `SquareFacts.ElementaryObstructions.adjacentLeftBelow_triangleArea_ge_half_of_lowerOrientation_relativeSep`:
  reflect the upper/lower-square-axis relative-projection bridge to the other
  adjacent side positions, again with the reflected sign conventions.
- `SquareFacts.ElementaryObstructions.adjacentLeftAbove_triangleArea_ge_half_of_sameOrientation`,
  `SquareFacts.ElementaryObstructions.adjacentRightBelow_triangleArea_ge_half_of_sameOrientation`,
  and
  `SquareFacts.ElementaryObstructions.adjacentLeftBelow_triangleArea_ge_half_of_sameOrientation`:
  reflect the checked right/upper theorem across the coordinate axes, so the
  same-orientation adjacent-side subcase is checked in all four reflected
  positions.
- `SquareFacts.ElementaryObstructions.axisAlignedCorner_det_ge_one_of_horizontal_gap`
  and `SquareFacts.ElementaryObstructions.axisAlignedCorner_det_ge_one_of_vertical_gap`:
  checked the final coordinate calculation in the restored corner proof for
  axis-aligned outside squares, in the two possible disjointness-coordinate
  gap cases.
- `SquareFacts.ElementaryObstructions.axisAlignedCorner_triangleArea_ge_half`:
  packages the two axis-aligned corner determinant cases as the corresponding
  normalized center-triangle area lower bound.
- `SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_coordinate_gap`,
  `SquareFacts.ElementaryObstructions.adjacentLeftAbove_triangleArea_ge_half_of_coordinate_gap`,
  `SquareFacts.ElementaryObstructions.adjacentRightBelow_triangleArea_ge_half_of_coordinate_gap`,
  and
  `SquareFacts.ElementaryObstructions.adjacentLeftBelow_triangleArea_ge_half_of_coordinate_gap`:
  package the four adjacent-side branches for actual rotated outside squares
  once the remaining contact reduction supplies the corresponding coordinate
  gap.  The coordinate gap is only a sufficient endpoint.
- `SquareFacts.ElementaryObstructions.adjacentRightAbove_coordinate_gap_counterexample`:
  checks a concrete right/upper adjacent-side configuration showing that the
  coordinate gap is false as a direct consequence of arbitrary rotated
  adjacent-side disjointness.
- `SquareFacts.ElementaryObstructions.sameOrientation_openUnitSquare_disjoint_coordinate_sep`:
  checks the common-orientation contact primitive: two disjoint open squares
  with the same side directions are separated by at least one unit in one of
  their shared local coordinates.  This is one reusable piece of the remaining
  compact contact analysis.
- `SquareFacts.ElementaryObstructions.sameOrientation_openUnitSquare_disjoint_iff_coordinate_sep`:
  packages the full common-orientation disjointness criterion by combining the
  midpoint separation direction with the checked coordinate-separation
  disjointness directions.
- `SquareFacts.ElementaryObstructions.convex_openUnitSquare` and
  `SquareFacts.ElementaryObstructions.exists_strictSeparatingFunctional_openUnitSquare_of_disjoint`:
  check the generic separating-line part of the old contact proof without
  assuming it: open rotated squares are convex, and mathlib's Hahn-Banach
  separation theorem gives a strict separating continuous linear functional for
  two disjoint open rotated squares.  The finite-axis specialization of this
  separator is still open.
- `SquareFacts.ElementaryObstructions.linearFunctional_center_add_halfWidth_le_of_openUnitSquare_lt`,
  `SquareFacts.ElementaryObstructions.linearFunctional_center_sub_halfWidth_ge_of_lt_openUnitSquare`,
  and
  `SquareFacts.ElementaryObstructions.linearFunctional_halfWidth_sum_le_center_projection_of_strictSeparates_openUnitSquare`:
  check the support-function calculation for an arbitrary strict separating
  line.  If a linear functional strictly separates two rotated open squares,
  then the center displacement in that functional's direction is at least the
  sum of the two projected half-widths.
- `SquareFacts.ElementaryObstructions.exists_linearFunctional_halfWidth_sum_le_center_projection_of_disjoint_openUnitSquare`:
  combines Hahn-Banach separation, coordinate expansion of a continuous linear
  functional on `R x R`, and the support-function calculation into a direct
  scalar theorem: any two disjoint rotated open squares have coefficients
  `(a,b)`, not both zero, whose projected center displacement is at least the sum
  of the two projected half-widths in direction `(a,b)`.
- `SquareFacts.ElementaryObstructions.exists_unitDirection_halfWidth_sum_le_center_projection_of_disjoint_openUnitSquare`:
  normalizes that nonzero scalar direction, giving the same support inequality
  with `a ^ 2 + b ^ 2 = 1`.
- `SquareFacts.ElementaryObstructions.linearFunctional_halfWidth_pos_of_unitDirection`
  and
  `SquareFacts.ElementaryObstructions.linearFunctional_halfWidth_sum_pos_of_unitDirection`:
  check that the projected half-width of one rotated unit square, and hence the
  sum of two such projected half-widths, is strictly positive in any unit
  direction.
- `SquareFacts.ElementaryObstructions.linearFunctional_halfWidth_ge_half_of_unitDirection`
  and
  `SquareFacts.ElementaryObstructions.linearFunctional_halfWidth_sum_ge_one_of_unitDirection`:
  sharpen this to the quantitative support bound used by the direct separator
  reduction: a unit square has projected half-width at least `1 / 2` in every
  unit direction, so two unit squares have total projected half-width at least
  `1`.
- `SquareFacts.ElementaryObstructions.linearFunctional_halfWidth_negSecondAxis_self`
  and
  `SquareFacts.ElementaryObstructions.linearFunctional_halfWidth_negSecondAxis_other`:
  rewrite the projected half-widths for a square's southeast-oriented displayed
  second normal into the relative-orientation threshold used by the finite-axis
  separation statements.
- `SquareFacts.ElementaryObstructions.adjacentRightAbove_unitSeparator_not_southeast_of_det_lt_one`
  and
  `SquareFacts.ElementaryObstructions.exists_unitSeparator_not_southeast_of_adjacentRightAbove_det_lt_one`:
  combine determinant failure in the compact right/upper branch with the
  support-function separator.  Since determinant failure forces the displacement
  from the right center to the upper center to point up-left while the projected
  half-width sum is strictly positive, a unit separator supplied by disjointness
  cannot lie in the closed southeast quadrant.
- `SquareFacts.ElementaryObstructions.adjacentRightAbove_det_ge_one_of_northeast_unitSeparator`,
  `SquareFacts.ElementaryObstructions.adjacentRightAbove_det_ge_one_of_southwest_unitSeparator`,
  `SquareFacts.ElementaryObstructions.adjacentRightAbove_unitSeparator_northwest_of_det_lt_one`,
  and
  `SquareFacts.ElementaryObstructions.exists_unitSeparator_northwest_of_adjacentRightAbove_det_lt_one`:
  further constrain the arbitrary separator in the sign-normalized compact
  right/upper determinant-failure branch.  Northeast and southwest unit
  separators already force the determinant bound, using the total half-width
  lower bound above; combined with the not-southeast lemma, any remaining
  determinant-failure separator must point northwest.  The final theorem packages
  this directly from disjointness as an existential northwest-separator result.
- `SquareFacts.ElementaryObstructions.one_le_x_add_y_sub_mul_of_weighted_unit_sum`,
  `SquareFacts.ElementaryObstructions.weighted_unit_sum_cornerSupport_det_ge_one`,
  `SquareFacts.ElementaryObstructions.cornerSupport_det_ge_one_of_weighted_threshold_nonpos`,
  `SquareFacts.ElementaryObstructions.cornerSupport_det_ge_one_of_weighted_quadratic_threshold`,
  `SquareFacts.ElementaryObstructions.cornerSupport_det_ge_one_of_weighted_threshold_disjunction`,
  `SquareFacts.ElementaryObstructions.concave_quadratic_threshold_of_endpoints`,
  `SquareFacts.ElementaryObstructions.concave_quadratic_threshold_of_conditional_endpoints`,
  `SquareFacts.ElementaryObstructions.concave_quadratic_threshold_of_left_endpoint_nonpos_slope`,
  `SquareFacts.ElementaryObstructions.concave_quadratic_threshold_of_right_endpoint_pos_slope`,
  `SquareFacts.ElementaryObstructions.actualSupport_threshold_expr_of_neg_pos_signs`,
  `SquareFacts.ElementaryObstructions.actualSupport_threshold_expr_of_neg_neg_signs`,
  `SquareFacts.ElementaryObstructions.actualSupport_threshold_expr_of_pos_neg_signs`,
  `SquareFacts.ElementaryObstructions.actualSupport_threshold_expr_of_pos_pos_signs`,
  `SquareFacts.ElementaryObstructions.ratio_bounds_of_neg_pos_signs`,
  `SquareFacts.ElementaryObstructions.ratio_bounds_of_neg_neg_signs`,
  `SquareFacts.ElementaryObstructions.ratio_bounds_of_pos_neg_signs`,
  `SquareFacts.ElementaryObstructions.ratio_bounds_of_pos_pos_signs`,
  `SquareFacts.ElementaryObstructions.orientation_cross_le_of_neg_pos_signs`,
  `SquareFacts.ElementaryObstructions.orientation_cross_ge_of_pos_neg_signs`,
  `SquareFacts.ElementaryObstructions.endpoint_coordinate_order_of_cross_le`,
  `SquareFacts.ElementaryObstructions.endpoint_coordinate_order_of_cross_ge`,
  `SquareFacts.ElementaryObstructions.one_le_add_of_nonneg_unit`,
  `SquareFacts.ElementaryObstructions.actualSupport_threshold_product_sub_four_nonneg`,
  `SquareFacts.ElementaryObstructions.actualSupport_left_endpoint_threshold_of_same_orientation`,
  `SquareFacts.ElementaryObstructions.actualSupport_right_endpoint_threshold_of_same_orientation`,
  `SquareFacts.ElementaryObstructions.actualSupport_left_endpoint_threshold_of_horizontal_orientation`,
  `SquareFacts.ElementaryObstructions.actualSupport_left_endpoint_threshold_of_vertical_orientation`,
  `SquareFacts.ElementaryObstructions.actualSupport_left_endpoint_threshold_of_cross_le`,
  `SquareFacts.ElementaryObstructions.actualSupport_right_endpoint_threshold_of_cross_le`,
  `SquareFacts.ElementaryObstructions.actualSupport_right_endpoint_threshold_of_horizontal_orientation`,
  `SquareFacts.ElementaryObstructions.actualSupport_lower_endpoint_threshold_of_pos_neg_cross_ge_of_pos`,
  `SquareFacts.ElementaryObstructions.actualSupport_upper_endpoint_threshold_of_pos_neg_cross_ge_of_pos`,
  `SquareFacts.ElementaryObstructions.actualSupport_threshold_sq_of_pos_neg_signs_cross_ge_of_pos`,
  `SquareFacts.ElementaryObstructions.actualSupport_threshold_disjunction_of_pos_neg_signs_cross_ge_of_pos`,
  `SquareFacts.ElementaryObstructions.actualSupport_threshold_disjunction_of_pos_neg_signs_nonneg`,
  `SquareFacts.ElementaryObstructions.actualSupport_threshold_sq_of_neg_neg_signs_of_pos`,
  `SquareFacts.ElementaryObstructions.actualSupport_threshold_disjunction_of_neg_neg_signs_nonneg`,
  `SquareFacts.ElementaryObstructions.actualSupport_threshold_sq_of_pos_pos_signs_of_pos`,
  `SquareFacts.ElementaryObstructions.actualSupport_threshold_disjunction_of_pos_pos_signs_nonneg`,
  `SquareFacts.ElementaryObstructions.actualSupport_threshold_sq_of_neg_pos_signs_of_endpoint_thresholds`,
  `SquareFacts.ElementaryObstructions.actualSupport_threshold_sq_of_neg_pos_signs_same_orientation`,
  `SquareFacts.ElementaryObstructions.actualSupport_threshold_sq_of_neg_pos_signs_cross_le`,
  `SquareFacts.ElementaryObstructions.actualSupport_threshold_sq_of_neg_pos_signs_cross_le_of_nonneg_right`,
  `SquareFacts.ElementaryObstructions.actualSupport_threshold_sq_of_neg_pos_signs_cross_le_nonneg`,
  `SquareFacts.ElementaryObstructions.actualSupport_threshold_disjunction_of_neg_pos_signs_nonneg`,
  `SquareFacts.ElementaryObstructions.actualSupport_threshold_disjunction_nonneg`,
  `SquareFacts.ElementaryObstructions.axisRight_actualSupport_threshold_disjunction`,
  `SquareFacts.ElementaryObstructions.axisUpper_actualSupport_threshold_disjunction`,
  `SquareFacts.ElementaryObstructions.single_actualSupport_positive_part_bound_counterexample`,
  and
  `SquareFacts.ElementaryObstructions.adjacentRightAbove_det_ge_one_of_northwest_weighted_unit_sum`,
  `SquareFacts.ElementaryObstructions.adjacentRightAbove_det_ge_one_of_northwest_threshold_nonpos`,
  `SquareFacts.ElementaryObstructions.adjacentRightAbove_det_ge_one_of_northwest_quadratic_threshold`,
  `SquareFacts.ElementaryObstructions.adjacentRightAbove_det_ge_one_of_northwest_threshold_disjunction`,
  `SquareFacts.ElementaryObstructions.adjacentRightAbove_det_ge_one_of_northwest_actualSupport_disjunction`,
  `SquareFacts.ElementaryObstructions.adjacentRightAbove_det_ge_one_of_northwest_actualSupport`,
  `SquareFacts.ElementaryObstructions.adjacentRightAbove_det_ge_one_of_northwest_axisRight_actualSupport`,
  `SquareFacts.ElementaryObstructions.adjacentRightAbove_det_ge_one_of_northwest_axisUpper_actualSupport`,
  `SquareFacts.ElementaryObstructions.adjacentRightAbove_det_ge_one_of_arbitrary_disjoint`,
  `SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_arbitrary_disjoint`,
  `SquareFacts.ElementaryObstructions.adjacentRightAbove_det_ge_one_of_axisRight_disjoint`,
  `SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_axisRight_disjoint`,
  `SquareFacts.ElementaryObstructions.adjacentRightAbove_det_ge_one_of_axisUpper_disjoint`,
  `SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_axisUpper_disjoint`,
  `SquareFacts.ElementaryObstructions.adjacentLeftAbove_triangleArea_ge_half_of_arbitrary_disjoint`,
  `SquareFacts.ElementaryObstructions.adjacentLeftAbove_triangleArea_ge_half_of_axisLeft_disjoint`,
  `SquareFacts.ElementaryObstructions.adjacentLeftAbove_triangleArea_ge_half_of_axisUpper_disjoint`,
  `SquareFacts.ElementaryObstructions.adjacentRightBelow_triangleArea_ge_half_of_arbitrary_disjoint`,
  `SquareFacts.ElementaryObstructions.adjacentRightBelow_triangleArea_ge_half_of_axisRight_disjoint`,
  `SquareFacts.ElementaryObstructions.adjacentRightBelow_triangleArea_ge_half_of_axisLower_disjoint`,
  `SquareFacts.ElementaryObstructions.adjacentLeftBelow_triangleArea_ge_half_of_arbitrary_disjoint`,
  `SquareFacts.ElementaryObstructions.adjacentLeftBelow_triangleArea_ge_half_of_axisLeft_disjoint`,
  `SquareFacts.ElementaryObstructions.adjacentLeftBelow_triangleArea_ge_half_of_axisLower_disjoint`:
  split out and apply a reusable northwest endpoint criterion.  In the compact
  right/upper branch, once a northwest unit direction sees the up-left
  displacement at least as far as it sees the corner vector `(-1, 1)`, the
  determinant is already at least `1`.  This endpoint has now been sharpened to
  the exact quadratic threshold obtained from the determinant sublevel hyperbola
  `(H - X) * (K - Y) = H * K - 1`.  No separate nonnegativity hypothesis on the
  threshold expression is needed: if that expression is negative, determinant
  failure is already contradictory, and that negative-threshold branch is now
  packaged separately.  The support calculation is stated as a disjunction: the
  actual northwest support sum either lies above the weighted corner value or
  satisfies the squared quadratic threshold.  This disjunctive endpoint is now
  packaged both as a reusable scalar lemma and at point level for the
  right/upper branch, specialized to the actual projected half-width sum.  The
  actual-support disjunction is proved for arbitrary nonnegative displayed
  orientations and connected back to the adjacent-contact theorem.  The
  single-square positive-part counterexample records why this proof has to use
  the two outside supports together rather than bounding each contribution
  independently.
  Combining the scalar package with the disjointness-supplied northwest
  separator theorem removes the explicit separator hypothesis: mutual
  disjointness of the two outside squares now gives both the determinant and
  triangle-area lower bounds directly in the right/upper representative case
  for arbitrary outside orientations.  Coordinate reflections extend the
  resulting triangle-area lower bound to the left/upper, right/lower, and
  left/lower adjacent side positions.
- `SquareFacts.ElementaryObstructions.sideSupportedCompactBranch_origin`,
  `SquareFacts.ElementaryObstructions.sideSupportedCompactBranch_origin_of_axisFirst`
  and
  `SquareFacts.ElementaryObstructions.sideSupportedCompactBranch_origin_of_axisSecond`:
  package these adjacent branches into normalized compact side-supported
  theorems.  If both outside squares are supplied with actual supporting sides
  of the normalized central square, then the same-side, opposite-side, and
  adjacent-side case split gives the center-area lower bound without any
  further contact input.  The older one-axis variants remain as specialized
  conveniences.
- `SquareFacts.ElementaryObstructions.adjacentRightAbove_det_ge_one_of_rightOrientation_relativeFirstSep`,
  `SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_relativeFirstSep`,
  `SquareFacts.ElementaryObstructions.adjacentRightAbove_det_ge_one_of_rightOrientation_relativeNegFirstSep`,
  `SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_relativeNegFirstSep`,
  `SquareFacts.ElementaryObstructions.adjacentRightAbove_det_ge_one_of_upperOrientation_relativeFirstSep`,
  `SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_relativeFirstSep`,
  `SquareFacts.ElementaryObstructions.adjacentRightAbove_det_ge_one_of_upperOrientation_relativeNegFirstSep`,
  and
  `SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_relativeNegFirstSep`:
  specialize the northeast and southwest unit-separator determinant theorems to
  the natural finite-axis thresholds given by either outside square's displayed
  first normal in the compact right/upper branch.  Both signs of either
  first-normal threshold now give the signed determinant bound, and hence the
  center-triangle area lower bound, without an additional half-width ordering
  hypothesis.
- Lean also proves the reflected first-normal triangle-area forms
  `SquareFacts.ElementaryObstructions.adjacentLeftAbove_triangleArea_ge_half_of_rightOrientation_relativeFirstSep`,
  `SquareFacts.ElementaryObstructions.adjacentLeftAbove_triangleArea_ge_half_of_rightOrientation_relativeNegFirstSep`,
  `SquareFacts.ElementaryObstructions.adjacentRightBelow_triangleArea_ge_half_of_rightOrientation_relativeFirstSep`,
  `SquareFacts.ElementaryObstructions.adjacentRightBelow_triangleArea_ge_half_of_rightOrientation_relativeNegFirstSep`,
  `SquareFacts.ElementaryObstructions.adjacentLeftBelow_triangleArea_ge_half_of_rightOrientation_relativeFirstSep`,
  `SquareFacts.ElementaryObstructions.adjacentLeftBelow_triangleArea_ge_half_of_rightOrientation_relativeNegFirstSep`,
  `SquareFacts.ElementaryObstructions.adjacentLeftAbove_triangleArea_ge_half_of_upperOrientation_relativeFirstSep`,
  `SquareFacts.ElementaryObstructions.adjacentLeftAbove_triangleArea_ge_half_of_upperOrientation_relativeNegFirstSep`,
  `SquareFacts.ElementaryObstructions.adjacentRightBelow_triangleArea_ge_half_of_lowerOrientation_relativeFirstSep`,
  `SquareFacts.ElementaryObstructions.adjacentRightBelow_triangleArea_ge_half_of_lowerOrientation_relativeNegFirstSep`,
  `SquareFacts.ElementaryObstructions.adjacentLeftBelow_triangleArea_ge_half_of_lowerOrientation_relativeFirstSep`,
  and
  `SquareFacts.ElementaryObstructions.adjacentLeftBelow_triangleArea_ge_half_of_lowerOrientation_relativeNegFirstSep`,
  covering both signs of the chosen side square's displayed first normal in the
  left/upper, right/lower, and left/lower adjacent side choices.
- `SquareFacts.ElementaryObstructions.adjacentRightAbove_det_ge_one_of_rightOrientation_relativeNegSecondSep`,
  `SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_rightOrientation_relativeNegSecondSep`,
  `SquareFacts.ElementaryObstructions.adjacentRightAbove_det_ge_one_of_upperOrientation_relativeNegSecondSep`,
  and
  `SquareFacts.ElementaryObstructions.adjacentRightAbove_triangleArea_ge_half_of_upperOrientation_relativeNegSecondSep`:
  use the not-southeast separator fact to discharge the natural relative
  finite-axis subcase where the separating normal is the southeast-oriented
  displayed second normal of either outside square.  Under determinant failure
  this normal would be forbidden, so the determinant must be at least `1`.
  Lean also proves the reflected triangle-area forms
  `SquareFacts.ElementaryObstructions.adjacentLeftAbove_triangleArea_ge_half_of_rightOrientation_relativeNegSecondSep`,
  `SquareFacts.ElementaryObstructions.adjacentRightBelow_triangleArea_ge_half_of_rightOrientation_relativeNegSecondSep`,
  `SquareFacts.ElementaryObstructions.adjacentLeftBelow_triangleArea_ge_half_of_rightOrientation_relativeNegSecondSep`,
  `SquareFacts.ElementaryObstructions.adjacentLeftAbove_triangleArea_ge_half_of_upperOrientation_relativeNegSecondSep`,
  `SquareFacts.ElementaryObstructions.adjacentRightBelow_triangleArea_ge_half_of_lowerOrientation_relativeNegSecondSep`,
  and
  `SquareFacts.ElementaryObstructions.adjacentLeftBelow_triangleArea_ge_half_of_lowerOrientation_relativeNegSecondSep`,
  covering the left/upper, right/lower, and left/lower adjacent side choices
  with the reflected sign convention for the selected displayed normal.
- `SquareFacts.ElementaryObstructions.openUnitSquare_disjoint_of_relative_coordinate_sep`:
  proves the sufficient half of the arbitrary-orientation separating-axis
  criterion: if two square centers are separated along one square's displayed
  axis by the sum of the projected half-widths, then the corresponding open
  squares are disjoint.  The converse is still part of the remaining compact
  adjacent-contact analysis.
- `SquareFacts.ElementaryObstructions.sameOrientation_local_sqDistance`,
  `SquareFacts.ElementaryObstructions.sameOrientation_local_det_origin`,
  `SquareFacts.ElementaryObstructions.sameOrientation_local_origin_dot`,
  `SquareFacts.ElementaryObstructions.sameOrientation_local_dotAt_left`, and
  `SquareFacts.ElementaryObstructions.sameOrientation_local_dotAt_right`:
  record the local-coordinate formulas for squared distance, the origin
  determinant, and the three non-obtuse dot products in the common-orientation
  adjacent branch.  These are the scalar coordinates in which the remaining
  same-orientation adjacent-contact inequality should be proved.
- `SquareFacts.ElementaryObstructions.axisAligned_openUnitSquare_disjoint_coordinate_sep`,
  `SquareFacts.ElementaryObstructions.axisAlignedCorner_gap_of_disjoint_outside`,
  and
  `SquareFacts.ElementaryObstructions.axisAlignedCorner_triangleArea_ge_half_of_disjoint_axisAligned`:
  bridge actual disjoint axis-aligned outside squares to the coordinate gap and
  normalized center-triangle area bound used by the restored corner proof.
- `SquareFacts.ElementaryObstructions.axisAlignedCorner_triangleArea_ge_half_of_sideSeparated_axisAligned`:
  packages the normalized corner branch at point level: side-separated
  axis-aligned outside squares with all relevant center distances `< sqrt 2`
  and a non-obtuse angle at the central square give center-triangle area at
  least `1 / 2`.
- `SquareFacts.ElementaryObstructions.axisAligned_sideSupport_of_disjoint_origin`
  and `SquareFacts.ElementaryObstructions.axisAlignedCompactBranch_origin`:
  classify two axis-aligned outside squares disjoint from the normalized central
  square into right/left/above/below supporting-side cases, then combine the
  checked same-side, opposite-side, and same-orientation adjacent branches to
  prove the normalized axis-aligned compact center-area branch.
- `SquareFacts.ElementaryObstructions.sameOrientationCompactBranch_origin`,
  `SquareFacts.ElementaryObstructions.sameOrientationCompactBranch`, and
  `SquareFacts.ElementaryObstructions.centerAreaLemma_of_sameOrientation`:
  use translation and shared orientation coordinates to reduce the
  common-orientation compact center-area branch to the checked axis-aligned
  compact branch, then combine it with the metric branch to prove the full
  common-orientation center-area special case.
- `SquareFacts.ElementaryObstructions.no_three_openUnitSquare_centers_in_one_by_s_of_centerArea`:
  checked reduction of Theorem `thm:three-square-thin` to the compact
  center-area branch.
- `SquareFacts.ElementaryObstructions.no_three_openUnitSquare_centers_in_one_by_s_of_axisAlignedCentral`:
  checked reduction of Theorem `thm:three-square-thin` to the normalized
  central-square compact branch.
- `SquareFacts.ElementaryObstructions.no_three_openUnitSquare_centers_in_rectangle_of_area_diameter_of_centerArea`:
  checked reduction of Theorem `thm:area-diameter-three-square` to the compact
  center-area branch.
- `SquareFacts.ElementaryObstructions.no_three_openUnitSquare_centers_in_rectangle_of_area_diameter_of_axisAlignedCentral`:
  checked reduction of Theorem `thm:area-diameter-three-square` to the
  normalized central-square compact branch.
- `SquareFacts.ElementaryObstructions.no_three_openUnitSquare_centers_in_rectangle_of_area_diagonal_of_centerArea`:
  checked squared-coordinate reduction of Theorem
  `thm:three-square-area-diagonal` to the compact center-area branch.  The
  formal statement does not carry a separate diagonal-domain hypothesis, and its
  auxiliary squared obtuse estimate also no longer needs one.
- `SquareFacts.ElementaryObstructions.no_three_openUnitSquare_centers_in_rectangle_of_area_diagonal_of_axisAlignedCentral`:
  checked squared-coordinate reduction of Theorem
  `thm:three-square-area-diagonal` to the normalized central-square compact
  branch, with the same redundant diagonal-domain hypothesis absent.
- `SquareFacts.ElementaryObstructions.shortOffsetSquareChord_algebra` and
  `SquareFacts.ElementaryObstructions.offsetSquareChord_algebra`: checked
  scalar inequalities used in Lemmas `lem:short-offset-square-chord` and
  `lem:offset-square-chord`.
- `SquareFacts.ElementaryObstructions.offsetSquareChord_endpoint_algebra` and
  `SquareFacts.ElementaryObstructions.offsetSquareChord_offCentral_length_bound`:
  checked the endpoint scalar inequality needed to derive the off-central
  lower bound in Lemma `lem:offset-square-chord`.
- `SquareFacts.ElementaryObstructions.centralVerticalChord_mem_openUnitSquare`:
  checked the central-region vertical line-section parameterization used in
  Lemma `lem:short-offset-square-chord`: if `|x| < (c - s)/2`, the open
  segment of length `1/c`, centered at height `x*s/c`, lies in the rotated
  square.
- `SquareFacts.ElementaryObstructions.centralUnitChord_mem_openUnitSquare`:
  checked that the central line section contains the centered open unit segment,
  using `c <= 1` in the normalized square coordinates.
- `SquareFacts.ElementaryObstructions.rightOffCentralVerticalChord_mem_openUnitSquare`:
  checked the right-hand off-central vertical line-section parameterization:
  if `(c - s)/2 <= x < (c + s)/2`, the open vertical segment of length
  `((c+s)/2 - x)/(s*c)` lies in the rotated square.
- `SquareFacts.ElementaryObstructions.leftOffCentralVerticalChord_mem_openUnitSquare`:
  checked the reflected left-hand off-central vertical line-section
  parameterization, completing the raw central/right/left line-section cases
  used by Lemmas `lem:short-offset-square-chord` and `lem:offset-square-chord`.
- `SquareFacts.ElementaryObstructions.rightOffCentralShortOffsetUnitChord_mem_openUnitSquare`
  and `SquareFacts.ElementaryObstructions.leftOffCentralShortOffsetUnitChord_mem_openUnitSquare`:
  checked the right/left off-central unit-segment consequences of the
  strict short-offset scalar inequality.
- `SquareFacts.ElementaryObstructions.rightOffCentralShortOffsetUnitChord_mem_openUnitSquare_of_abs_le`
  and
  `SquareFacts.ElementaryObstructions.leftOffCentralShortOffsetUnitChord_mem_openUnitSquare_of_abs_le`:
  checked the same right/left off-central unit-segment consequences at the
  closed endpoint `|x| <= (sqrt 2 - 1) / 2`.  The square is open, but the
  parameter interval is open as well, so equality in the chord-length bound
  still suffices.
- `SquareFacts.ElementaryObstructions.shortOffsetVerticalUnitChord_exists_openUnitSquare`:
  packaged the central, right, and left branches, including the `s = 0`
  boundary, into the normalized vertical open-square form of
  Lemma `lem:short-offset-square-chord`.
- `SquareFacts.ElementaryObstructions.rightOffCentralOffsetChord_mem_openUnitSquare`
  and `SquareFacts.ElementaryObstructions.leftOffCentralOffsetChord_mem_openUnitSquare`:
  checked the right/left off-central segment consequences of the offset scalar
  lower bound.
- `SquareFacts.ElementaryObstructions.offsetVerticalChord_exists_openUnitSquare`:
  packaged the central, right, and left branches, including the `s = 0`
  boundary, into the normalized strict vertical open-square form of
  Lemma `lem:offset-square-chord`.
- `SquareFacts.ElementaryObstructions.verticalFoot_mem_openUnitSquare_of_abs_lt_half`,
  `SquareFacts.ElementaryObstructions.shortOffsetVerticalUnitChord_withFoot_openUnitSquare`,
  and `SquareFacts.ElementaryObstructions.offsetVerticalChord_withFoot_openUnitSquare`:
  checked the strict open-square inscribed-disk foot fact and bundled it with
  the short-offset and offset vertical chord packages for the middle-square
  step in the three-square chord obstructions.
- `SquareFacts.ElementaryObstructions.shortOffsetVerticalUnitChord_withFootParameter_openUnitSquare`:
  strengthened the short-offset vertical chord package by choosing the unit
  parameter interval so that it contains the perpendicular foot.
- `SquareFacts.ElementaryObstructions.shortOffsetVerticalUnitChord_withFootParameter_openUnitSquare_of_abs_le`:
  checked the same foot-containing short-offset package under the closed
  endpoint hypothesis `|x| <= (sqrt 2 - 1) / 2`.
- `SquareFacts.ElementaryObstructions.offsetVerticalChord_withFootParameter_openUnitSquare`:
  strengthened the offset vertical chord package by choosing a chord interval
  of length `min 1 (sqrt 2 - 2*|x|)` that contains the perpendicular foot.
- `SquareFacts.ElementaryObstructions.shortOffsetVerticalUnitChord_withFootParameter_openUnitSquare_of_abs_second_le`
  and
  `SquareFacts.ElementaryObstructions.offsetVerticalChord_withFootParameter_openUnitSquare_of_abs_second_le`:
  extended the foot-containing vertical chord packages to the signed local
  orientation case `|s| <= c` by reflecting the local line coordinate.
- `SquareFacts.ElementaryObstructions.shortOffsetVerticalUnitChord_withFootParameter_openUnitSquare_of_abs_second_le_of_abs_le`:
  checked the signed local-orientation short-offset package under the closed
  endpoint hypothesis.
- `SquareFacts.ElementaryObstructions.lineLocal_orientation_sq`,
  `SquareFacts.ElementaryObstructions.lineLocalCoord_mem_openUnitSquare`,
  `SquareFacts.ElementaryObstructions.shortOffsetLineChord_withFoot_openUnitSquare`,
  `SquareFacts.ElementaryObstructions.shortOffsetLineChord_withFootParameter_openUnitSquare`,
  `SquareFacts.ElementaryObstructions.offsetLineChord_withFoot_openUnitSquare`,
  `SquareFacts.ElementaryObstructions.offsetLineChord_withFootParameter_openUnitSquare`,
  `SquareFacts.ElementaryObstructions.shortOffsetLineChord_withFootParameter_anyOrientation_openUnitSquare`,
  and
  `SquareFacts.ElementaryObstructions.offsetLineChord_withFootParameter_anyOrientation_openUnitSquare`:
  checked the coordinate transport from normalized vertical chord packages to
  arbitrary line coordinates, and then removed the ordered local-orientation
  hypothesis for the short-offset and offset foot-containing parameter
  intervals using square quarter-turn/sign symmetries.
- `SquareFacts.ElementaryObstructions.shortOffsetLineChord_withFootParameter_anyOrientation_openUnitSquare_of_abs_le`:
  checked the same arbitrary-orientation transported short-offset unit interval
  under the closed endpoint hypothesis.
- `SquareFacts.ElementaryObstructions.lineFootParameter_eq_offsetBase`,
  `SquareFacts.ElementaryObstructions.endpointDirection_sq`,
  `SquareFacts.ElementaryObstructions.endpointDirection_param`,
  `SquareFacts.ElementaryObstructions.linePoint_eq_offsetFootCoord`,
  `SquareFacts.ElementaryObstructions.dotAt_leftEndpoint_eq_mul_lineFootParameter`,
  `SquareFacts.ElementaryObstructions.dotAt_rightEndpoint_eq_mul_lineFootParameter_complement`,
  and
  `SquareFacts.ElementaryObstructions.lineFootParameter_between_of_endpoint_dots`:
  checked the coordinate algebra identifying the normalized endpoint direction,
  the perpendicular foot, and signed offset of a middle center relative to an
  endpoint line, rewrites endpoint-line points in the corresponding offset-foot
  local coordinates, and proved that the foot parameter lies between the
  endpoints when the two endpoint dot products are nonnegative.
- `SquareFacts.ElementaryObstructions.signedTwiceTriangleArea_eq_mul_signedLineOffset`,
  `SquareFacts.ElementaryObstructions.twiceTriangleArea_eq_mul_abs_signedLineOffset`,
  `SquareFacts.ElementaryObstructions.abs_signedLineOffset_lt_of_twiceTriangleArea_lt_mul`,
  `SquareFacts.ElementaryObstructions.abs_signedLineOffset_le_of_twiceTriangleArea_le_mul`,
  and
  `SquareFacts.ElementaryObstructions.abs_signedLineOffset_endpointDirection_le_of_triangleArea_le`:
  checked the determinant form of the TeX relation `r = 2*Delta/c`, converting
  strict and non-strict twice-area bounds into signed-offset bounds for the
  middle square and non-strict rectangle-area bounds into the final ratio
  `r <= P/c`.
- `SquareFacts.ElementaryObstructions.lineInterval_length_le_endpoint_distance_of_disjoint_half_chords`:
  checked the abstract one-dimensional interval-separation step used at the end
  of the small-area and offset chord three-square obstructions.
- `SquareFacts.ElementaryObstructions.lineParameterIntervals_disjoint_of_disjoint_openUnitSquares`,
  `SquareFacts.ElementaryObstructions.centerLine_leftHalfChord_mem_openUnitSquare`,
  and `SquareFacts.ElementaryObstructions.centerLine_rightHalfChord_mem_openUnitSquare`:
  checked the set-theoretic bridge from disjoint open squares to disjoint
  parameter intervals on a common line, plus the two endpoint half-chord
  parameter intervals.
- `SquareFacts.ElementaryObstructions.lineInterval_left_endpoint_ge_half_of_disjoint_left_half`
  and
  `SquareFacts.ElementaryObstructions.lineInterval_right_endpoint_le_of_disjoint_right_half`:
  exposed the endpoint half-chord exclusion bounds used by both the
  single-middle-square endpoint-distance argument and the finite very-narrow
  interval-counting bridge.
- `SquareFacts.ElementaryObstructions.endpointDistance_lower_of_middleLineInterval`:
  composed the endpoint half-chord parameter intervals, square-disjointness
  bridge, and real-line interval-separation lemma into the endpoint-distance
  lower bound used by the small-area and offset chord three-square
  obstructions, assuming the middle line interval has already been extracted.
- `SquareFacts.ElementaryObstructions.endpointDistance_lower_of_lineChord_withFootParameter`:
  checked the bridge from a transported middle-square line chord, whose
  endpoint-parameter interval contains the perpendicular-foot parameter, into
  the composed endpoint-distance lower-bound framework.
- `SquareFacts.ElementaryObstructions.endpointDistance_lower_of_shortOffsetLineChord`:
  checked the small-area short-offset endpoint-distance conclusion `2 ≤ ell`
  from the transported foot-containing short-offset chord package in the
  ordered local-orientation form.
- `SquareFacts.ElementaryObstructions.endpointDistance_lower_of_offsetLineChord`:
  checked the offset endpoint-distance conclusion
  `1 + min 1 (sqrt 2 - 2*|x|) ≤ ell` from the transported foot-containing
  offset chord package in the ordered local-orientation form.
- `SquareFacts.ElementaryObstructions.endpointDistance_lower_of_shortOffsetLineChord_anyOrientation`
  and
  `SquareFacts.ElementaryObstructions.endpointDistance_lower_of_offsetLineChord_anyOrientation`:
  removed the ordered local-orientation hypotheses from the two endpoint
  conclusions; the remaining assumptions are the line-coordinate foot identity,
  the foot lying between the endpoints, disjointness, and the offset bound.
- `SquareFacts.ElementaryObstructions.endpointDistance_lower_of_shortOffsetLineChord_anyOrientation_of_abs_le`:
  checked the closed-endpoint version of the arbitrary-orientation
  short-offset endpoint-distance conclusion.
- `SquareFacts.ElementaryObstructions.endpointDistance_lower_of_shortOffsetLineChord_fromEndpointDots`
  and
  `SquareFacts.ElementaryObstructions.endpointDistance_lower_of_offsetLineChord_fromEndpointDots`:
  derive the line-coordinate foot identity and between-endpoints hypotheses
  from the explicit unit endpoint direction and the two nonnegative endpoint
  dot products, leaving only disjointness and the signed offset bound.
- `SquareFacts.ElementaryObstructions.endpointDistance_lower_of_shortOffsetLineChord_fromEndpointDots_of_abs_le`:
  checked the closed-endpoint short-offset version of the endpoint-dot wrapper.
- `SquareFacts.ElementaryObstructions.endpointDistance_lower_of_shortOffsetLineChord_fromEndpointDotsAndArea`,
  `SquareFacts.ElementaryObstructions.endpointDistance_lower_of_offsetLineChord_fromEndpointDotsAndArea`,
  `SquareFacts.ElementaryObstructions.endpointDistance_lower_of_shortOffsetLineChord_fromEndpointDotsAndTriangleArea`,
  and
  `SquareFacts.ElementaryObstructions.endpointDistance_lower_of_offsetLineChord_fromEndpointDotsAndTriangleArea`:
  feed the area-to-offset bridge into the endpoint-distance conclusions, in
  both determinant twice-area and ordinary triangle-area forms.
- `SquareFacts.ElementaryObstructions.endpointDistance_lower_of_shortOffsetLineChord_fromEndpointDotsAndArea_le`,
  `SquareFacts.ElementaryObstructions.endpointDistance_lower_of_shortOffsetLineChord_fromEndpointDotsAndTriangleArea_le`,
  and
  `SquareFacts.ElementaryObstructions.endpointDistance_lower_of_shortOffsetLineChord_fromEndpointDistanceAndTriangleArea_le`:
  checked the closed-endpoint short-offset area wrappers needed when the TeX
  argument proves `r <= (sqrt 2 - 1) / 2` rather than a strict inequality.
- `SquareFacts.ElementaryObstructions.endpointDistance_lower_of_shortOffsetLineChord_fromEndpointDistanceAndTriangleArea`
  and
  `SquareFacts.ElementaryObstructions.endpointDistance_lower_of_offsetLineChord_fromEndpointDistanceAndTriangleArea`:
  additionally construct the unit endpoint direction from the two endpoint
  centers and the endpoint distance `ell`, matching the TeX notation
  `c = |AC|`.
- `SquareFacts.ElementaryObstructions.endpointDistance_lower_of_shortOffsetLineChord_fromEndpointDistanceAndMiddleDot`
  and
  `SquareFacts.ElementaryObstructions.endpointDistance_lower_of_offsetLineChord_fromEndpointDistanceAndMiddleDot`:
  replace the two endpoint dot-product hypotheses by a single nonpositive
  middle-angle dot product.
- `SquareFacts.ElementaryObstructions.endpointDistance_lower_of_shortOffsetLineChord_fromEndpointDistanceAndMiddleDot_le`
  and
  `SquareFacts.ElementaryObstructions.endpointDistance_lower_of_shortOffsetLineChord_fromOrderedRectangleAndTriangleArea_le`:
  checked the closed-endpoint short-offset middle-angle and ordered-rectangle
  wrappers.  The ordered-rectangle form supplies the endpoint dot products from
  height order and rectangle width `w <= 1/2`.
- `SquareFacts.ElementaryObstructions.triangleArea_le_width_mul_endpoint_vertical_gap_of_ordered_rectangle`,
  `SquareFacts.ElementaryObstructions.endpoint_vertical_gap_le_endpointDistance`,
  `SquareFacts.ElementaryObstructions.endpointDistance_lower_of_shortOffsetLineChord_fromOrderedRectangleAndWidth_le_tau`,
  `SquareFacts.ElementaryObstructions.shortOffsetData_of_orderedRectangleAndWidth_le_tau`,
  `SquareFacts.ElementaryObstructions.endpointDistance_bounds_of_shortOffsetLineChord_fromOrderedRectangleAndWidth_le_tau`,
  `SquareFacts.WideStrip.NmaxLowerWitness`,
  `SquareFacts.WideStrip.NmaxUpperBound`,
  `SquareFacts.WideStrip.NmaxValue`,
  `SquareFacts.WideStrip.ordered_unit_interval_chain_card_le_span`,
  `SquareFacts.WideStrip.right_endpoint_le_left_endpoint_of_disjoint_Ioo_of_ordered_points`,
  `SquareFacts.WideStrip.ordered_interval_endpoints_of_disjoint_Ioo_chain`,
  `SquareFacts.WideStrip.ordered_middle_unit_intervals_endpoint_distance_lower`,
  `SquareFacts.WideStrip.disjoint_ordered_middle_unit_intervals_endpoint_distance_lower`,
  `SquareFacts.WideStrip.finite_middle_unit_intervals_endpoint_distance_lower`,
  `SquareFacts.WideStrip.finite_middle_line_intervals_endpoint_distance_lower`,
  `SquareFacts.WideStrip.finite_middle_line_intervals_endpoint_distance_lower_of_shortOffset`,
  `SquareFacts.WideStrip.finite_middle_line_intervals_endpoint_distance_lower_of_orderedRectangleAndWidth_le_tau`,
  `SquareFacts.WideStrip.finite_middle_cardinality_bound_of_orderedRectangleAndWidth_le_tau`,
  `SquareFacts.WideStrip.card_le_floor_diag_add_one_of_openUnitSquare_centers_in_very_narrow_strip`,
  `SquareFacts.WideStrip.nmaxValue_very_narrow_strip`,
  and `SquareFacts.WideStrip.nat_le_floor_add_one_of_pred_le`:
  checked the width-`tau` height-ordered triple endpoint-distance core used in
  Theorem `thm:exact-very-narrow-strip`.  This proves the determinant area
  estimate with the endpoint vertical gap, compares that gap with endpoint
  distance, and feeds the resulting closed short-offset bound into the
  ordered-rectangle wrapper.  It also packages the endpoint upper bound by the
  ambient rectangle diagonal, the ordered one-dimensional interval-packing
  count, the ordering of disjoint intervals from sorted marked foot parameters,
  the finite sorting wrapper for unordered middle intervals, the finite
  line-parameter bridge from square disjointness and endpoint half-chords to
  the `k + 1 <= ell` interval count, the closed short-offset assembly that
  constructs those middle intervals from per-square signed-offset and
  foot-between hypotheses, the derivation of those hypotheses from the
  height-ordered rectangle geometry, and the selected-endpoints cardinality
  bound `k + 2 <= floor(sqrt(w^2+h^2)) + 1`, and the outer finite-cardinality
  wrapper that sorts a hypothetical overlarge finite subfamily by height and
  applies the selected-endpoints theorem.  It also introduces the project-level
  finite-packing `N_max` presentation and proves the very-narrow equality in
  that presentation, including the zero-diagonal one-square lower-bound case
  and the positive-diagonal chain lower bound.  The local endpoint,
  interval-ordering/counting, sorting, endpoint-half-chord, short-offset
  interval-construction, ordered-rectangle geometry, finite-family upper bound,
  lower construction, and floor steps are checked.
- `SquareFacts.ElementaryObstructions.horizontal_gap_le_rectangle_width`,
  `SquareFacts.ElementaryObstructions.vertical_gap_le_rectangle_height`,
  `SquareFacts.ElementaryObstructions.width_le_half_of_area_le_gap`,
  `SquareFacts.ElementaryObstructions.endpoint_dots_nonneg_of_width_half_and_vertical_gaps`,
  `SquareFacts.ElementaryObstructions.endpoint_dots_nonneg_of_ordered_rectangle_disjoint`,
  `SquareFacts.ElementaryObstructions.offsetChord_height_span_of_ordered_rectangle_disjoint`,
  `SquareFacts.ElementaryObstructions.endpointDistance_lower_of_offsetLineChord_fromOrderedRectangleAndTriangleArea`,
  `SquareFacts.ElementaryObstructions.endpoint_dots_nonneg_of_ordered_rectangle_disjoint_of_area_le_gap`,
  and
  `SquareFacts.ElementaryObstructions.endpointDistance_lower_of_offsetLineChord_fromOrderedRectangleAreaGapAndTriangleArea`:
  checked the ordered-rectangle endpoint-dot estimate used in Theorem
  `thm:offset-chord-three`: height-ordered adjacent disjoint centers force the
  perpendicular foot from the middle center to lie between the endpoint
  centers.  The `w <= 1/2` hypothesis is now derived from the TeX area-gap
  bound `w*h <= sqrt(1-w^2)` and the two adjacent vertical gaps, and the result
  feeds the offset endpoint-distance conclusion.
- `SquareFacts.ElementaryObstructions.offsetChord_endpointLower_to_areaRatio`
  and
  `SquareFacts.ElementaryObstructions.offsetChord_areaRatio_mono_on_endpoint_interval`:
  checked the final scalar steps in Theorem `thm:offset-chord-three`, turning
  the endpoint-distance lower bound into `1 + sqrt 2 <= c + 2*P/c` and
  comparing `c + 2*P/c` to `D + 2*P/D` on the ordered endpoint-distance
  interval.
- `SquareFacts.ElementaryObstructions.offsetChord_scalar_contradiction_from_endpoint_bounds`,
  `SquareFacts.ElementaryObstructions.offsetChord_area_gap_strict_of_height_span_and_final`,
  `SquareFacts.ElementaryObstructions.offsetChord_endpointDistance_bounds_of_ordered_rectangle_disjoint`,
  `SquareFacts.ElementaryObstructions.offsetChord_orderedRectangle_contradiction_of_strict_area`,
  `SquareFacts.ElementaryObstructions.offsetChord_orderedRectangle_contradiction_of_pairwise`,
  `SquareFacts.ElementaryObstructions.offsetChord_orderedRectangle_contradiction`,
  and
  `SquareFacts.ElementaryObstructions.no_three_openUnitSquare_centers_in_rectangle_of_offset_chord`:
  assembled the checked offset-chord proof pieces into a contradiction from the
  theorem-level scalar hypotheses, first for the ordered rectangle setup and
  then for arbitrary three named centers by case-splitting on height order.  The
  strict open-square area hypothesis is now derived from the ordered height span
  and final strict scalar hypothesis.
- `SquareFacts.ElementaryObstructions.card_le_two_of_openUnitSquare_centers_in_rectangle_of_offset_chord`:
  wraps the arbitrary three-center offset-chord contradiction into the finite
  cardinality statement: under the same scalar hypotheses, any finite
  pairwise-disjoint family of rotated unit-square interiors with centers in the
  rectangle has at most two members.
- `SquareFacts.ElementaryObstructions.horizontalSpan3_le_rectangle` and
  `SquareFacts.ElementaryObstructions.verticalSpan3_le_rectangle`: checked
  coordinate-span bridge from three points in a rectangle to horizontal and
  vertical span bounds.
- `SquareFacts.ElementaryObstructions.vertical_gap_ge_sqrt_one_sub_sq_of_sqDistance_ge_one`
  and `SquareFacts.ElementaryObstructions.fourSquareShearedUpperSpanLower`:
  checked the center-distance last-gap estimate and ordered-span calculation
  used in the upper-bound half of
  Corollary `cor:exact-four-square-sheared-threshold`.
- `SquareFacts.ElementaryObstructions.wideStrip_inv_le_width_add_sqrt`,
  `SquareFacts.ElementaryObstructions.wideStrip_inv_le_one_add_sqrt`, and
  `SquareFacts.ElementaryObstructions.wideStrip_sameVerticalSide_scalar_contradiction`:
  checked scalar ingredients for Lemma `lem:wide-strip-obtuse-triple`.
- `SquareFacts.ElementaryObstructions.wideStrip_sqrt_sum_lower_of_add_le` and
  `SquareFacts.ElementaryObstructions.wideStrip_oppositeHorizontalSide_scalar`:
  checked endpoint-minimum inequality and the opposite-horizontal-side scalar
  branch in the proof of Lemma `lem:wide-strip-obtuse-triple`.
- `SquareFacts.ElementaryObstructions.wideStrip_sameHorizontalSide_small_sq_scalar`,
  `SquareFacts.ElementaryObstructions.wideStrip_sameHorizontalSide_large_sq_scalar`,
  and `SquareFacts.ElementaryObstructions.wideStrip_sameHorizontalSide_scalar`:
  checked the two subcases and combined scalar statement for the
  same-horizontal-side branch in Lemma `lem:wide-strip-obtuse-triple`.
- `SquareFacts.ElementaryObstructions.wideStrip_relative_obtuse_verticalSpan`
  and `SquareFacts.ElementaryObstructions.wideStrip_obtuse_triangle_verticalSpan`:
  checked coordinate forms of Lemma `lem:wide-strip-obtuse-triple`.
- `SquareFacts.ElementaryObstructions.no_three_openUnitSquare_centers_in_wide_strip_of_centerArea`:
  checked upper-bound reduction of Theorem
  `thm:wide-three-square-sheared-threshold` to the compact center-area branch.
- `SquareFacts.ElementaryObstructions.no_three_openUnitSquare_centers_in_wide_strip_of_axisAlignedCentral`:
  checked upper-bound reduction of Theorem
  `thm:wide-three-square-sheared-threshold` to the normalized central-square
  compact branch.
- `SquareFacts.ElementaryObstructions.wideStrip_three_verticalSpan_lower_of_centerArea`:
  checked the span form used in the four-square threshold proof: in the
  wide-strip regime, three disjoint centers with horizontal span at most `w`
  have vertical span at least `1 / w`, conditional on the compact center-area
  branch.
- `SquareFacts.ElementaryObstructions.wideStrip_three_verticalSpan_lower_of_axisAlignedCentral`:
  checked the same span form conditional on the normalized central-square
  compact branch.
- `SquareFacts.ElementaryObstructions.wideStrip_ordered_pair_gap_lower`:
  checked the adjacent-gap estimate in the exact wide-strip upper proof:
  ordered disjoint centers in a width-`w` strip are separated vertically by at
  least `sqrt(1 - w^2)`.
- `SquareFacts.ElementaryObstructions.wideStrip_ordered_triple_gap_sum_lower_of_centerArea`:
  checked the consecutive-triple estimate in the exact wide-strip upper proof:
  in the wide-strip regime, the sum of two adjacent ordered gaps is at least
  `1 / w`, conditional on the compact center-area branch.
- `SquareFacts.ElementaryObstructions.wideStrip_ordered_triple_gap_sum_lower_of_axisAlignedCentral`:
  checked the same consecutive-triple estimate conditional on the normalized
  central-square compact branch.
- `SquareFacts.ElementaryObstructions.no_four_ordered_openUnitSquare_centers_in_wide_strip_of_centerArea`:
  checked the ordered-center upper-bound reduction for
  Corollary `cor:exact-four-square-sheared-threshold`, conditional on the
  compact center-area branch.
- `SquareFacts.ElementaryObstructions.no_four_ordered_openUnitSquare_centers_in_wide_strip_of_axisAlignedCentral`:
  checked the same ordered-center upper-bound reduction conditional on the
  normalized central-square compact branch.
- `SquareFacts.ElementaryObstructions.no_four_openUnitSquare_centers_in_wide_strip_of_centerArea`
  and
  `SquareFacts.ElementaryObstructions.no_four_openUnitSquare_centers_in_wide_strip_of_axisAlignedCentral`:
  remove the ordered-center input from the exact four-square upper reduction by
  sorting the four named centers by height.
- `SquareFacts.ElementaryObstructions.card_le_three_of_openUnitSquare_centers_in_wide_strip_of_centerArea`
  and
  `SquareFacts.ElementaryObstructions.card_le_three_of_openUnitSquare_centers_in_wide_strip_of_axisAlignedCentral`:
  wrap the arbitrary four-center contradiction into the finite cardinality
  statement for Corollary `cor:exact-four-square-sheared-threshold`.
- `SquareFacts.WideStrip.no_odd_ordered_openUnitSquare_centers_in_wide_strip_of_centerArea`
  and `SquareFacts.WideStrip.no_even_ordered_openUnitSquare_centers_in_wide_strip_of_centerArea`:
  checked Nat-indexed odd/even ordered-center bridge cases for
  Corollary `cor:exact-wide-sheared-strip-bands`, combining consecutive-triple
  and adjacent-pair gap estimates with the abstract paired-gap contradiction
  lemmas.  These bridges now expose the normalized central-square compact
  branch as their remaining geometric input.
- `SquareFacts.WideStrip.no_five_ordered_openUnitSquare_centers_in_wide_strip_of_centerArea`
  and `SquareFacts.WideStrip.no_six_ordered_openUnitSquare_centers_in_wide_strip_of_centerArea`:
  checked fixed five- and six-center specializations of the same ordered
  bridge pattern, again with the normalized central-square compact branch as
  the remaining geometric input.
- `SquareFacts.WideStrip.card_le_two_mul_of_openUnitSquare_centers_in_wide_strip_of_centerArea`
  and
  `SquareFacts.WideStrip.card_le_two_mul_add_one_of_openUnitSquare_centers_in_wide_strip_of_centerArea`:
  checked the general finite-cardinality odd/even upper bounds for Corollary
  `cor:exact-wide-sheared-strip-bands`, removing the ordered-center input by
  sorting an embedded finite subfamily with `Tuple.sort`.
- `SquareFacts.WideStrip.no_five_openUnitSquare_centers_in_wide_strip_of_centerArea`:
  removes the ordered-center input from the fixed five-center exact wide-strip
  bridge by sorting the named centers by height.
- `SquareFacts.WideStrip.card_le_four_of_openUnitSquare_centers_in_wide_strip_of_centerArea`:
  wraps the fixed five-center contradiction into the finite cardinality
  statement for the five-center exact wide-strip threshold.
- `SquareFacts.WideStrip.no_six_openUnitSquare_centers_in_wide_strip_of_centerArea`
  and
  `SquareFacts.WideStrip.card_le_five_of_openUnitSquare_centers_in_wide_strip_of_centerArea`:
  remove the ordered-center input from the fixed six-center exact wide-strip
  bridge and wrap it into the corresponding finite cardinality statement.
- `SquareFacts.ElementaryObstructions.wideStrip_three_openUnitSquares_construction`:
  checked the explicit `r = 1` case of Proposition
  `prop:two-column-odd-chain`, giving the construction half of Theorem
  `thm:wide-three-square-sheared-threshold`.
- `SquareFacts.LatticeConstructions.diagonalChain_openUnitSquares_construction`:
  checked the diagonal-chain construction from the start of
  `doc/chapters/lattice_constructions.tex`, in the finite form that gives
  `n + 1` centers whenever `n` is at most the diagonal length.
- `SquareFacts.LatticeConstructions.sideMidpointThree_openUnitSquares_construction`:
  checked the side-midpoint three-center seed construction from
  `doc/chapters/lattice_constructions.tex`.
- `SquareFacts.LatticeConstructions.alternating45Chain_openUnitSquares_construction`:
  checked Proposition `prop:alternating-45-chain` in finite construction form,
  with `1/sqrt(2)` represented as `sqrt(2)/2`.
- `SquareFacts.LatticeConstructions.alternatingAxisZigzag_openUnitSquares_construction`:
  checked Proposition `prop:alternating-axis-zigzag` as a finite certificate:
  the closed-form centers lie in the computed bounding rectangle, the
  integer square-axis direction is unit, the rightward and leftward step
  projections are `1`, and the displayed pairwise separation condition gives
  disjoint open unit-square interiors.
- `SquareFacts.LatticeConstructions.layeredSquareAxisRows_openUnitSquares_construction`:
  checked Proposition `prop:layered-square-axis-rows` in coordinate certificate
  form, with centers indexed by `Sigma j, Fin (q j)`, explicit bounding-box
  translation parameters, row/column separation, pairwise disjointness, and
  cardinality `sum q_j`.
- `SquareFacts.LatticeConstructions.sevenSquareLayeredRows_openUnitSquares_construction`
  and
  `SquareFacts.LatticeConstructions.sevenSquareLayeredRows_swapped_openUnitSquares_construction`:
  checked Corollary `cor:seven-square-layered-rows` in both side orders, with
  the row profile `(2, 3, 2)`, offsets `(-1/2, -1, -1/2)`, explicit translated
  bounding rectangles `4/sqrt(5) x sqrt(5)` and `sqrt(5) x 4/sqrt(5)`, and
  cardinality `7`.
- `SquareFacts.LatticeConstructions.small45LayeredRowsSix_openUnitSquares_construction`,
  `SquareFacts.LatticeConstructions.small45LayeredRowsTen_openUnitSquares_construction`,
  `SquareFacts.LatticeConstructions.small45LayeredRowsTwentyOne_openUnitSquares_construction`,
  and
  `SquareFacts.LatticeConstructions.small45LayeredRowsTwentyEight_openUnitSquares_construction`:
  checked Corollary `cor:small-45-layered-squares`, with centered row profiles
  `(1, 3, 2)`, `(1, 3, 4, 2)`, `(1, 3, 5, 6, 4, 2)`, and
  `(1, 3, 5, 7, 6, 4, 2)` in square bounding boxes of side
  `5/(2*sqrt(2))`, `7/(2*sqrt(2))`, `11/(2*sqrt(2))`, and `13/(2*sqrt(2))`.
- `SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsThreeOne_openUnitSquares_construction`:
  checked the first displayed example of Corollary
  `cor:rational-offset-layered-rows`, with row profile `(2, 3, 2)`, direction
  `(3, 1) / sqrt(10)`, offsets `(0, -2/3, -1/3)`, translated bounding
  rectangle `6/sqrt(10) x 20/(3*sqrt(10))`, and cardinality `7`.
- `SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsFiveTwo_openUnitSquares_construction`:
  checked the second displayed example of Corollary
  `cor:rational-offset-layered-rows`, with row profile `(2, 3, 2)`, direction
  `(5, 2) / sqrt(29)`, offsets `(0, -3/5, -1/5)`, translated bounding
  rectangle `10/sqrt(29) x 58/(5*sqrt(29))`, and cardinality `7`.
- `SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsThreeTwo_openUnitSquares_construction`:
  checked the third displayed example of Corollary
  `cor:rational-offset-layered-rows`, with row profile `(2, 3, 2)`, direction
  `(3, 2) / sqrt(13)`, offsets `(0, -1/3, 1/3)`, translated bounding
  rectangle `6/sqrt(13) x 26/(3*sqrt(13))`, and cardinality `7`.
- `SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsFiveThree_openUnitSquares_construction`:
  checked the fourth displayed example of Corollary
  `cor:rational-offset-layered-rows`, with row profile `(2, 3, 2)`, direction
  `(5, 3) / sqrt(34)`, offsets `(0, -2/5, 1/5)`, translated bounding
  rectangle `10/sqrt(34) x 68/(5*sqrt(34))`, and cardinality `7`.
- `SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsFiveOne_openUnitSquares_construction`:
  checked the fifth displayed example of Corollary
  `cor:rational-offset-layered-rows`, with row profile `(3, 3, 2)`, direction
  `(5, 1) / sqrt(26)`, offsets `(0, 1/5, 2/5)`, bounding rectangle
  `10/sqrt(26) x 57/(5*sqrt(26))`, and cardinality `8`.
- `SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsFourOne_openUnitSquares_construction`:
  checked the sixth displayed example of Corollary
  `cor:rational-offset-layered-rows`, with row profile `(3, 3, 2)`, direction
  `(4, 1) / sqrt(17)`, offsets `(0, 1/4, 1/2)`, bounding rectangle
  `8/sqrt(17) x 19/(2*sqrt(17))`, and cardinality `8`.
- `SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsThreeOneTen_openUnitSquares_construction`:
  checked the seventh displayed example of Corollary
  `cor:rational-offset-layered-rows`, with row profile `(2, 3, 3, 2)`,
  direction `(3, 1) / sqrt(10)`, offsets `(0, -2/3, -1/3, 0)`, translated
  bounding rectangle `6/sqrt(10) x sqrt(10)`, and cardinality `10`.
- `SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsFiveTwoTen_openUnitSquares_construction`:
  checked the eighth displayed example of Corollary
  `cor:rational-offset-layered-rows`, with row profile `(2, 3, 3, 2)`,
  direction `(5, 2) / sqrt(29)`, offsets `(0, -3/5, -1/5, 1/5)`, translated
  bounding rectangle `10/sqrt(29) x 87/(5*sqrt(29))`, and cardinality `10`.
- `SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsTwoOneTen_openUnitSquares_construction`:
  checked the ninth displayed example of Corollary
  `cor:rational-offset-layered-rows`, with row profile `(2, 3, 3, 2)`,
  direction `(2, 1) / sqrt(5)`, offsets `(0, -1/2, 0, 1/2)`, translated
  bounding rectangle `4/sqrt(5) x 15/(2*sqrt(5))`, and cardinality `10`.
- `SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsFiveThreeTen_openUnitSquares_construction`:
  checked the tenth displayed example of Corollary
  `cor:rational-offset-layered-rows`, with row profile `(2, 3, 3, 2)`,
  direction `(5, 3) / sqrt(34)`, offsets `(0, -2/5, 1/5, 4/5)`, translated
  bounding rectangle `10/sqrt(34) x 102/(5*sqrt(34))`, and cardinality `10`.
- `SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsThreeTwoTen_openUnitSquares_construction`:
  checked the eleventh displayed example of Corollary
  `cor:rational-offset-layered-rows`, with row profile `(2, 3, 3, 2)`,
  direction `(3, 2) / sqrt(13)`, offsets `(0, -1/3, 1/3, 1)`, translated
  bounding rectangle `6/sqrt(13) x sqrt(13)`, and cardinality `10`.
- `SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsFiveFourTen_openUnitSquares_construction`:
  checked the twelfth displayed example of Corollary
  `cor:rational-offset-layered-rows`, with row profile `(2, 3, 3, 2)`,
  direction `(5, 4) / sqrt(41)`, offsets `(0, -1/5, 3/5, 7/5)`, translated
  bounding rectangle `10/sqrt(41) x 123/(5*sqrt(41))`, and cardinality `10`.
- `SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsFourThreeTen_openUnitSquares_construction`:
  checked the thirteenth displayed example of Corollary
  `cor:rational-offset-layered-rows`, with row profile `(2, 3, 3, 2)`,
  direction `(4, 3) / 5`, offsets `(0, -1/4, 1/2, 5/4)`, translated
  bounding rectangle `8/5 x 15/4`, and cardinality `10`.
- `SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsTwoOneTwelve_openUnitSquares_construction`:
  checked the fourteenth displayed example of Corollary
  `cor:rational-offset-layered-rows`, with row profile `(2, 4, 4, 2)`,
  direction `(2, 1) / sqrt(5)`, offsets `(0, -3/2, -1, -1/2)`, translated
  bounding rectangle `6/sqrt(5) x 13/(2*sqrt(5))`, and cardinality `12`.
- `SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsFiveTwoTwelve_openUnitSquares_construction`:
  checked the fifteenth displayed example of Corollary
  `cor:rational-offset-layered-rows`, with row profile `(2, 4, 4, 2)`,
  direction `(5, 2) / sqrt(29)`, offsets `(0, -8/5, -6/5, -4/5)`, translated
  bounding rectangle `15/sqrt(29) x 77/(5*sqrt(29))`, and cardinality `12`.
- `SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsOneOneSeventeen_openUnitSquares_construction`:
  checked the final displayed example of Corollary
  `cor:rational-offset-layered-rows`, with row profile `(2, 4, 5, 4, 2)`,
  direction `(1, 1) / sqrt(2)`, offsets
  `(0, -17/16, -17/16, -15/16, 1/16)`, translated bounding rectangle
  `79/(16*sqrt(2)) x 41/(8*sqrt(2))`, and cardinality `17`.
- `SquareFacts.LatticeConstructions.rationalOffsetLayeredRows_openUnitSquares_construction`:
  checked the parameterized rational-offset layered-row family, including the
  capped row profile `(e0, m, ..., m, e1)`, optional integer shear in the
  offsets, rational direction `(p,q)/sqrt(p^2+q^2)`, pairwise disjointness, and
  cardinality `middleRows*m + e0 + e1`, conditional on an explicit bounding-box
  containment hypothesis.
- `SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsCenter_firstCoord_scaled_noShear`
  and
  `SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsCenter_secondCoord_scaled_noShear`:
  checked the unsheared endpoint-coordinate simplification for the general
  rational-offset profile after multiplying by the common square-root
  denominator.
- `SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsLengths_le_m` and
  `SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsColumn_lt_m`:
  checked row-length and column-index bounds for the capped rational-offset
  profile, needed by the remaining bounding-box span calculation.
- `SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsLengthAt` and
  `SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsLengths_eq_lengthAt`:
  checked a Nat-indexed form of the capped row profile and its agreement with
  the dependent `Fin` profile.
- `SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsHeightNumerator`,
  `SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsHeightEndpointNumerator`,
  and
  `SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsHeightNumerator_bounds_noShear`:
  checked scalar lower and upper bounds for the unsheared height numerator in
  the endpoint-controlled regime.
- `SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsShiftedCenter_firstCoord_scaled_noShear`
  and
  `SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsShiftedCenter_firstCoord_mem_Icc_noShear`:
  checked the translated first-coordinate formula and width-side interval bound
  for the unsheared rational-offset profile.
- `SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsShiftedCenter_secondCoord_scaled_noShear`:
  checked the corresponding translated second-coordinate formula for the
  unsheared rational-offset profile.
- `SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsShiftedCenter_secondCoord_scaled_eq_heightNumerator_noShear`:
  connected the shifted second-coordinate formula to the scalar height
  numerator.
- `SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsShiftedCenter_secondCoord_mem_Icc_noShear`
  and
  `SquareFacts.LatticeConstructions.rationalOffsetLayeredRowsShiftedCenter_mem_rectangle_noShear`:
  checked the height-side interval bound and full rectangle containment in the
  endpoint-controlled unsheared rational-offset regime.
- `SquareFacts.LatticeConstructions.rationalOffsetLayeredRows_noShear_openUnitSquares_construction`:
  packaged that endpoint-controlled unsheared containment into the general
  rational-offset construction theorem, removing the separate bounding-box
  hypothesis for this regime.
- `SquareFacts.LatticeConstructions.rectangularShearedGrid_openUnitSquares_construction`:
  checked Proposition `prop:rectangular-sheared-grid` with shifted parameters
  `R + 1` rows and `Q + 1` columns, including rectangle containment,
  pairwise disjointness, and cardinality `(R + 1) * (Q + 1)`.
- `SquareFacts.LatticeConstructions.swappedRectangularShearedGrid_openUnitSquares_construction`:
  checked the side-interchanged rectangular sheared grid, including rectangle
  containment in `R*s x (Q/s + R*sqrt(1 - s^2))`, pairwise disjointness, and
  cardinality `(R + 1) * (Q + 1)`.
- `SquareFacts.LatticeConstructions.wideStripTwo_openUnitSquares_construction`:
  checked the two-corner `n = 2` lower construction in
  Corollary `cor:exact-wide-sheared-strip-bands`, with centers at `(0,0)` and
  `(w, sqrt(1 - w^2))`, common direction `(w, sqrt(1 - w^2))`, rectangle
  containment, pairwise disjointness, and cardinality `2`.
- `SquareFacts.LatticeConstructions.wideStripEven_openUnitSquares_construction`:
  checked the even construction half of
  Corollary `cor:exact-wide-sheared-strip-bands`: for width `w` and height at
  least `r/w + sqrt(1 - w^2)`, it gives `2*r + 2` centers.
- `SquareFacts.LatticeConstructions.wideStripOddGapSumLower` and
  `SquareFacts.LatticeConstructions.wideStripEvenGapSumLower`, plus
  `SquareFacts.LatticeConstructions.wideStripOddGapThreshold_simplify` and
  `SquareFacts.LatticeConstructions.wideStripEvenGapThreshold_simplify`, and
  `SquareFacts.LatticeConstructions.wideStripOddGapThresholdLower` and
  `SquareFacts.LatticeConstructions.wideStripEvenGapThresholdLower`, and
  `SquareFacts.LatticeConstructions.wideStripOddGapThresholdContradiction` and
  `SquareFacts.LatticeConstructions.wideStripEvenGapThresholdContradiction`:
  checked the paired-gap summation and parity simplification in the upper-bound
  half of Corollary `cor:exact-wide-sheared-strip-bands`, converting disjoint
  adjacent pair lower bounds, plus the final single gap in the even-threshold
  case, into the displayed threshold span and contradiction form.
- `SquareFacts.LatticeConstructions.fourSquareShearedGrid_openUnitSquares_construction`:
  checked Corollary `prop:four-square-sheared-grid` as the `2 x 2`
  rectangular sheared-grid specialization, including enlargement to any
  rectangle whose other side is at least `1/h + sqrt(1 - h^2)`.
- `SquareFacts.LatticeConstructions.sixSquareShearedGrid_openUnitSquares_construction`:
  checked Corollary `prop:six-square-sheared-grid` as the `3 x 2`
  rectangular sheared-grid specialization, including the algebraic conversion
  from the `s = h/2` grid width to `2/h + sqrt(4 - h^2)`.
- `SquareFacts.LatticeConstructions.twoColumnOddChain_openUnitSquares_construction`:
  checked Proposition `prop:two-column-odd-chain`, with centers indexed by
  the sum type `Fin (r + 1)` / `Fin r`, membership in the `w x h` center
  rectangle, pairwise disjointness, and cardinality `2 * r + 1`.
- `SquareFacts.LatticeConstructions.cornerCenterFive_openUnitSquares_construction`:
  checked Proposition `prop:five-square-corner-center`, with centers at the
  four corners and rectangle center, common side direction
  `(1/a, sqrt(1 - (1/a)^2))`, rectangle containment, pairwise disjointness,
  and cardinality `5`.
- `SquareFacts.LatticeConstructions.tiledCornerCenter_openUnitSquares_construction`:
  checked Proposition `prop:tiled-corner-center`, with grid-vertex and
  cell-center indices for an `m x n` tiling, common side direction
  `(1/A, sqrt(1 - (1/A)^2))` for `A = a/m`, rectangle containment, pairwise
  disjointness, and cardinality `(m + 1) * (n + 1) + m * n`.
- `SquareFacts.Sharpness`: integer-grid sharpness construction.

## Follow-Up Tasks

1. Keep `doc/chapters/center_bound.tex`, `README.md`, and this file
   synchronized with theorem names after future refactors.
2. Consider refactoring long proof blocks in `SquareFacts/RotatedSquare.lean`
   into smaller reusable measure/symmetry lemmas.
3. Consider adding a short public API section or examples showing how to apply
   `CenterBound.card_le_of_rotated_unit_square_centers`.
4. Continue formalizing named results in the TeX chapters.  For
   `doc/chapters/nmax_two_obstructions.tex`, the next natural dependency is a
   proof or cited theorem replacement for the quoted center-area Lemma
   `lem:center-area`; the first three-center obstruction and the area-diameter
   and diagonal-sensitive obstructions, plus the upper-bound half of the
   wide-strip sheared threshold, are already checked conditionally on that
   input.  The `r = 1` construction half of the wide-strip threshold is also
   checked.  The central and both off-central vertical chord line sections are
   now checked, and the normalized vertical open-square forms of
   Lemmas `lem:short-offset-square-chord` and `lem:offset-square-chord` are
   packaged, including the strict middle-foot open-square fact and transport
   from normalized vertical coordinates to arbitrary line coordinates under an
   ordered local orientation.  In the short-offset case, the transported unit
   chord is now also checked with a parameter interval containing the
   perpendicular foot; the offset case is checked with the corresponding
   variable-length foot-containing parameter interval.  Square symmetries now
   remove the ordered local-orientation hypothesis in both endpoint-distance
   conclusions, and the explicit line-coordinate foot identity and
   between-endpoints condition are derived from endpoint dot products.  The
   unit endpoint direction is now constructed from the endpoint distance, and
   in the right-or-obtuse middle-angle case the endpoint dot products are
   derived automatically.  Strict area bounds are converted into the
   signed-offset hypotheses through the determinant form of `r = 2*Delta/c`,
   non-strict rectangle-area bounds are converted into `r <= P/c`, the offset
   proof's ordered-rectangle endpoint dot-product estimate is checked under
   the height-order and area-gap hypotheses, including the derivation of the
   width-half condition.  The ordered height span now also discharges the strict
   open-square area hypothesis under the final strict scalar inequality, and
   the endpoint-distance bounds plus final scalar comparison with `D + 2*P/D`
   are assembled into an ordered-rectangle contradiction.
   The endpoint half-chord parameter intervals,
   parameter-disjointness bridge, abstract real-line interval-separation step,
   composed endpoint-distance framework, and generic endpoint-parameter bridge
   for a transported chord interval containing the foot are also checked.  The
   corresponding finite-cardinality wrapper around the arbitrary three-center
   contradiction is now checked as well.
   The diagonal chain, side-midpoint three-center seed, alternating `45`-degree
   chain, alternating-axis zigzag certificate, layered square-axis row
   certificate, the seven-square layered-row corollary, small `45`-degree
   layered-square table, displayed rational-offset layered-row finite examples,
   the parameterized rational-offset count/disjointness certificate, rectangular
   sheared grid, four- and six-square sheared-grid lower corollaries, general
   two-column odd-chain construction, the two-corner `n = 2` exact wide-strip
   lower construction, the side-interchanged even wide-strip construction,
   the exact four-square ordered-span upper calculation,
   the conditional ordered no-four reduction below the exact four-square
   threshold,
   the exact wide-strip adjacent-gap and consecutive-triple geometric
   estimates,
   the exact wide-strip paired-gap upper summation and threshold-form parity
   simplification, including the contradiction form from a total span bound,
   the Nat-indexed odd/even ordered bridges into that exact wide-strip upper
   summation, the general unordered finite odd/even threshold wrappers, the
   unordered fixed five- and six-center wrappers, and their finite cardinality
   forms,
   the unsheared rational-offset endpoint-coordinate simplification,
   the unsheared rational-offset scalar height-numerator bounds, translated
   coordinate formulas, width-side interval bound, endpoint-controlled
   rectangle containment, and the endpoint-controlled unsheared construction
   theorem,
   five-square corner-centre construction, and tiled
   corner-centre construction are now checked.  The rational-offset
   unconditional/general height/full bounding-box span calculation remains a
   natural next construction target.

## Computational Atlas Tasks

The new informal goal is to determine `N_max(a,b)` and the contained-packing
variant `S_max(a,b)` for `0 <= a,b <= 5`, with complete maps on the `0.01`
grid as the first concrete target.

1. Maintain `make atlas` as pure consistency closure, and do not weaken or
   reinterpret this rule.  The
   persistent working files are `atlas/bounds.csv` for `N_max` and
   `atlas/s_bounds.csv` for `S_max`; derived summaries live under gitignored
   `build/atlas/` and `build/s_atlas/`.  Keep this target to pure consistency
   closure from the persisted CSV rows only.  During this target, the only
   valid updates are those forced by already stored bounds through symmetry,
   monotonicity, subadditivity/superadditivity, and the documented `N_max` /
   `S_max` comparison rules.  Do not put source imports, direct theorem/formula
   bounds, SAT/search/certification, literature imports, lattice scans, or
   bound-family calculations in `make atlas` or `scripts/bounds_atlas.py`,
   regardless of whether they seem cheap.  Any explicit source import or bound
   generation belongs in `scripts/update_atlas_bounds.py`, its
   `scripts/atlas_bound_sources.py` helper, or another separate one-off
   program; `make atlas-sources`, `make atlas-lowers`,
   `make atlas-direct`, and `make atlas-enrich` are just wrappers around that
   separate update step followed by propagation.
2. Improve upper bounds for unresolved grid points, preferably by analytic
   families that cover regions rather than isolated points.
   For the contained atlas, the observed `S_max(a,b) = floor(ab)` cases are
   exactly the axis-grid equality cases `floor(ab) = floor(a)floor(b)`.
   Proposition `prop:s-area-floor-grid-equality` proves the reachable
   direction generally, and Proposition
   `prop:nagamochi-area-floor-obstruction` plus the one-line strip corollary
   prove reusable parts of the converse.  The full area-floor rigidity
   statement remains a theorem target rather than an atlas rule.
3. Improve lower bounds with the Rust `packing-search` tool, starting from
   unresolved regimes identified by the atlas.
4. Keep numerical construction candidates in `witnesses/candidates/`, certify
   them with `make certify-packing`, and only promote lower bounds through
   committed certificates in `witnesses/certificates/`.
5. Promote any discovered general theorem into `doc/square_packing_book.tex`
   once the informal proof is stable.
6. Defer Lean formalization until the informal theorem statements and proof
   strategy have settled.
7. Continue improving the witness-tightening pass.  The current Rust tool can
   shrink a valid arrangement's enclosing center rectangle before
   certification; future work should tune its objective, try longer runs, and
   run it systematically over important saved witnesses.
8. Continue improving small-width strip recursion.  A basic center-distance
   version is now implemented in the atlas: if a width-`s < 1` rectangle gains
   a center in the top grid strip, all other centers lie at least
   `sqrt(1 - s^2)` below it.  The stronger inscribed-circle variant for very
   small `s` may still be worth making precise.
9. Do focused work on small rectangles `(a,b)`: these look like the easiest
   source of impossibility results, they feed subadditivity and strip
   recursion, and they will provide pruning information for any future
   exhaustive search.
   Current `a < 1` audit: in the present `atlas/bounds.csv`, after applying
   the narrow three-square parity-strip direct rule and the
   `0.93 x 1.44` SAT certificate, the `min(a,b) < 1` region
   has 1,060 unresolved rows, or 530 up to symmetry, and
   every one of these rows has gap `1`.  The unresolved lower values range from
   `3` through `9`.  The low-width near-integer bands, such as
   `0.21 x 2.99`, are upper-bound problems: existing construction searches and
   the current analytic lower sources do not reach the next value.  The
   tentative diagonal-threshold upper pattern
   `N_max(w,h) <= floor(sqrt(w^2+h^2)) + 1` matches every unresolved row with
   `w <= 0.41`, but it is already false for the atlas once `w=0.42`, where
   committed same-orientation zigzag lower bounds give more centers than that
   formula allows.  Thus the `a < 1` resolution likely splits into a genuinely
   narrow diagonal/endpoint-line obstruction and a wider-strip threshold problem
   where the existing lattice, sheared-grid, and zigzag lower constructions are
   close to sharp but still need matching upper bounds or stronger analytic
   constructions.
   More detailed current classification, up to symmetry: 391 unresolved rows
   still have lower source `axis_grid`, 75 have lower source `monotone_lower`,
   59 have the `45`-degree lattice-average lower source, and the remaining 5 are
   isolated stronger sources.  By lower value, the unresolved rows split as
   `148` with lower `3`, `100` with lower `4`, `184` with lower `5`, `21` with
   lower `6`, `37` with lower `7`, `26` with lower `8`, and `14` with lower
   `9`.  This makes the narrow diagonal band the most coherent analytic target:
   it covers every current unresolved row with `w <= 0.41`, but not the wider
   rows where zigzag/lattice lower bounds already beat the diagonal-chain count.
   A first completed subcase is now Theorem
   `thm:exact-very-narrow-strip`: for
   `w <= (sqrt(2)-1)/2`, the exact value is the diagonal-chain count
   `floor(sqrt(w^2+h^2))+1`.  On the `0.01` atlas this covers widths through
   `0.20`, so it explains why the first remaining diagonal-band difficulty
   appears at width `0.21`.  The first diagonal threshold is also exact:
   Corollary `cor:exact-first-diagonal-threshold` proves the diagonal-chain
   value whenever `w <= (4 sqrt(2) - 2 sqrt(3))/5` and
   `sqrt(w^2+h^2) < 2`.  This repackages the narrow three-square obstruction
   for the `N_max <= 2` threshold; it does not touch the four-square
   orientation-compatibility gap at `0.21 x 2.99`.  Corollary
   `cor:narrow-three-parity-strip` records the useful salvage of the
   consecutive-triples recursion: if `w <= 1/sqrt(2)` and
   `H(w)=min(sqrt(4-w^2), 2sqrt(2)-2w)`, then
   `N_max(w,h) <= 2(floor(h/H(w))+1)`.  The direct atlas updater source
   `narrow_three_parity_strip` closes 31 symmetry-unique gap-1 rows, but the
   remaining low-width near-integer rows still need compatibility information
   beyond independent three-center spans.  Corollary
   `cor:chord-certified-diagonal-band` now records the exact diagonal bands
   that are already certified by the variable-offset and short-offset
   chord-strip obstructions, so the remaining diagonal-band work can focus on
   cases not covered by those endpoint-line inequalities.  A complementary
   completed wider-strip subcase is Corollary
   `cor:exact-alternating-chain-band`: for
   `sqrt(2)-1 <= w <= 1/sqrt(2)`, the alternating `45`-degree chain is exact on
   each interval
   `(n-1)(sqrt(2)-w) <= h < sqrt(1-w^2) + (n-1)(sqrt(2)-w)`.
   The elementary axis-chain counterpart is also recorded as
   `cor:exact-axis-chain-band`, giving exact values on
   `n-1 <= h < n sqrt(1-w^2)`.
   The `0.93 x 1.44` SAT certificate mined the missing wider-strip pattern.
   Theorem `thm:wide-three-square-sheared-threshold` proves that, for
   `1/sqrt(2) <= w < 1`, three squares already need height at least `1/w`.
   Combining this with ordered center gaps gives the all-count exact bands of
   Corollary `cor:exact-wide-sheared-strip-bands`: with
   `d=sqrt(1-w^2)`, the thresholds are `tau_(2r+1)=r/w` and
   `tau_(2r+2)=r/w+d`.  The direct atlas source
   `wide_sheared_parity_strip` applies the corresponding larger-count upper
   bounds; the three- and four-square tests remain as special-case direct
   sources.
10. Generalize the new area-diameter obstruction for three squares.  The
    current rules prove `N_max(a,b) <= 2` from `ab < 1` plus
    `a^2 + b^2 < 2`, and from the sharper diagonal-sensitive area condition;
    look for analogous area, diameter, and angle arguments for four or more
    squares in small rectangles.
11. Sharpen strip obstructions beyond consecutive-center spacing.  The current
    ordered-strip rule proves
    `N_max(w,h) <= floor(h / sqrt(1 - w^2)) + 1` for `w < 1`; stronger
    arguments need to use more than adjacent vertical gaps.  A promising
    three-square target is to prove that, for `0 <= w <= 1`, three squares
    require at least one of `h^2 + w^2 >= 4`, `h + 2w >= 2sqrt(2)`, or
    `wh >= 1`, matching the existing straight-chain, side-midpoint, and
    sheared-L constructions on their natural ranges.  The wide sheared-L side
    is now proved by Theorem `thm:wide-three-square-sheared-threshold` for
    `w >= 1/sqrt(2)`, while the small-area and offset chord obstructions prove
    the very small-area part and resolve the old `0.15 x 1.99` and
    `0.21 x 1.98` gaps.  The remaining open part of this broad dichotomy is
    the transition between those regimes.  The same endpoint-line chord method
    now also gives a reusable multi-square strip obstruction for very thin
    longer chains.
    A possible route is a three-square corner-reduction lemma: if three
    arbitrarily rotated unit squares have centers in an `a x b` rectangle,
    then some three-square packing in the same rectangle has two centers at
    rectangle corners.  The naive "move extreme centers outward" proof is not
    sound for fixed rotations: for example two squares with angles
    `1.516708023777145` and `0.4377268954397679`, center difference
    `(0.14007950175301476,-1.1862573042076587)`, and moving the left center
    outward by `0.05800619233290541` changes the separating-axis margin from
    about `+0.0000976` to about `-0.00304`.  Thus any proof must either
    reorient/reconstruct the packing or use a stronger multi-square invariant.
    After shrinking to the axis-aligned center bounding box, the combinatorial
    edge analysis reduces the nontrivial part to the one-corner staircase
    pattern, up to symmetry:
    `(0,y)`, `(x,0)`, `(w,h)` with `0<x<w` and `0<y<h`.  All other edge
    patterns either already put two centers at corners of the shrunken box or
    have two centers on the same side and the third on the opposite side.  The
    latter same-side case and the staircase/opposite-corner cases now have
    rounded-square proofs in `doc/chapters/three_squares.tex`.  The resulting
    narrow obstruction proves that, for `w <= 1/sqrt(2)`, `w^2+h^2 < 4` and
    `h + 2w < 2sqrt(2)` imply `N_max(w,h) <= 2`.  This is the exact missing
    upper-bound side for the current `2 <= N_max <= 3` atlas band.
    An opt-in Rust diagnostic, `corner-three-search`, now checks the full
    two-corner search space with interval arithmetic.  On the 132 current
    `2 <= N_max <= 3` representatives up to symmetry, a capped run with
    `--max-nodes 250000 --max-depth 65` found no witnesses, proved
    corner-infeasibility for 96 cells, returned unknown for 31, and hit a
    per-cell timeout for 5.  This is evidence that the corner reduction would
    be powerful, but the checker output is not an atlas upper-bound rule until
    the reduction lemma is proved.
12. Improve diameter-cover upper bounds.  The current atlas only tries small
    rectangular grids of diameter-`< 1` cells; triangular, staggered, or
    adaptive covers may close additional small-rectangle cells.
13. Use the `S_max` atlas to look for contained-packing threshold problems that
    feed back into `N_max`, especially through the unit-margin and boundary
    cross-rules.
    The current rectangular variants of the Stromquist 10-square packing are
    only certified numerical witnesses; a useful next step is to extract a
    clean parameterized construction or proof explaining the feasible
    width-height tradeoff.
    The Kingbird 11-square packing is now certified as an open contained
    witness at `3.88 x 3.88`, with first rectangular variants at
    `3.87 x 3.91` and `3.91 x 3.85`.  These improve the `S_max` atlas but do
    not yet affect `N_max`: the current gap-7 boundary route would need an
    11-square contained witness closer to the `3.6 x 3.9` or `3.7 x 3.8`
    range.
    Recent no-search cross-atlas probes that did not improve the current
    atlas:
    - The shifted unit-margin lower route
      `S_max(a+1,b+1) <= N_max(a,b)` is already dominated by existing
      `N_max` lower bounds on the current grid.
    - One-sided boundary-strip constructions of the form "axis-aligned
      boundary rows plus a contained packing in the remaining shifted strip"
      are also dominated by the existing lower-bound sources.
    - A stacked boundary-row construction using an arbitrary shifted
      `N_max` packing is now implemented separately as
      `make atlas-n-boundary-stack`.  With clearance
      `ceil(100 (sqrt(2)-1)/2) = 21`, it improves 5,958 `N_max` lower bounds
      on the current atlas, mostly by reducing larger gaps in tall/wide
      rectangles; it does not yet resolve any cells by itself.
    - After the stacked boundary update, rerunning `make atlas-n-separated`,
      `make atlas-sources`, and `make atlas-rotated-witnesses` produced no
      further updates.  Several natural follow-up constructions were also
      dominated on the current atlas: two-sided row/column frames, corner
      blocks, interior row separators, rotated-lattice boundary gadgets, and
      committed-witness boundary gadgets.
    - Rotated-slab upper bounds from slicing a rectangle in primitive
      directions with small integer components also gave no updates in a
      vectorized probe.  The idea is sound but appears dominated by current
      subadditivity and strip bounds at this grid resolution.
    - Uniform cell-cover upper bounds may still be worth revisiting.  The
      exact-independence helper now has a row-mask transfer DP for small
      rectangular grid conflict graphs, falling back to the bitset graph solver
      when the transfer state space is too large.  Broad scans over many cells
      and partitions still need a better partition-selection strategy before
      they become a productive atlas-wide analytic source.
    - Higher exact sampled-lattice cosets do not appear to be the next small
      rectangle breakthrough.  A bounded check of primitive sum-of-two-squares
      directions with `501 <= D <= 1200` found no lower-bound improvements on
      unresolved cells with `a,b <= 2`.  Average coset bounds up to `D=10000`
      likewise gave no improvements anywhere on the current atlas.
    - Centered, left/right-aligned, and simple stair-offset layered-row
      profiles are currently dominated by the committed lower-bound sources;
      a follow-up left/center anchor probe through \(p\leq160\) found no direct
      improvements.  A small set of non-centered rational offsets did help:
      `make atlas-n-layered-rows` imports the profiles
      recorded in Corollary `rational-offset-layered-rows`.  The initial
      end-length-2 version improved 8,482 lower bounds; the equal-end
      extension improved 8,137 more `N_max` lower bounds and resolved 8 cells;
      the current unequal-end extension improved a further 8,263 `N_max` lower
      bounds, resolved 76 more cells, reduced the maximum `N_max` gap from 6 to
      5, and propagated 28 small `S_max` lower improvements through the
      `sqrt(2)` margin rule.  Raising the same exact family from
      \(p\leq18\) to \(p\leq160\) later improved 1,524 more `N_max` lower
      bounds, resolved 8 more cells, reduced the number of max-gap cells by
      114, and propagated 10 more `S_max` lower improvements through the
      `sqrt(2)` margin rule.  Adding a bounded row-sheared subfamily
      \(-8\leq s\leq-1\), \(p\leq80\), from the same layered-row proposition
      improved 854 more `N_max` lower bounds, resolved 156 more cells, and
      reduced the number of max-gap cells by another 49.  Extending that
      sheared subfamily to \(p\leq120\) added 82 more direct `N_max` lower
      updates, resolved 4 more cells after propagation, and reduced the
      number of max-gap cells by 8; this was a much smaller payoff for a
      noticeable runtime increase.  A wider-shear diagnostic over
      \(p\leq40\) and \(-24\leq s\leq24\), excluding the already imported
      shears and the unsheared case, found no direct lower-bound improvements.
      Broader profile mining should stay targeted; unbounded LP/profile sweeps
      get expensive quickly and need careful exactification before atlas import.
    - A new same-orientation alternating-axis zigzag source is available as
      `make atlas-n-axis-zigzag`.  It uses Pythagorean square-axis directions
      and exact rational pair checks for chains that alternate between the two
      sides of a strip, resolving 108 more `N_max` grid cells on the first
      import.  This is a useful construction family for narrow rectangles just
      below integer heights.  Raising the Pythagorean direction cap from
      `100` to `300` after that import found no further updates.
    - The companion `make atlas-n-quadratic-axis-zigzag` source removes the
      Pythagorean restriction for the same alternating-axis construction.  It
      uses floating-point arithmetic only as a candidate filter, then checks
      every imported candidate exactly in \(\mathbb Q(\sqrt{p^2+q^2})\).  The
      first import closes the narrow cell `0.64 x 3.87`, proving
      `N_max(0.64,3.87)=6`.
      Follow-up deterministic probes found no further immediate payoff from
      raising the integer-direction cap to `125` or from allowing up to `12`
      zigzag gaps at the current cap.
    - Isolated lattice probes suggest the remaining lower-bound gaps are not
      due to a cheap missed average-coset lattice bound: extending the average
      formula through `D <= 10000` gave no direct lower updates, and a
      vectorized exact-coset check for `500 < D <= 1000` also gave no updates.
      If larger exact cosets are revisited, use a targeted/vectorized tool
      rather than the broad `make atlas-enrich` path, which rebuilds too many
      families for interactive exploration.
    - A targeted deterministic LP probe for common-orientation layered rows
      found one useful exact pattern near the smaller max-gap island:
      row lengths `(2,4,5,4,2)`, square-axis direction `(1,1)`, denominator
      `16`, and offsets `(0,-17,-17,-15,1)`.  This proves
      `N_max(3.50,3.63) >= 17`, propagates to 14 more lower-bound updates, and
      reduces the two symmetric `3.53 x 3.64` max-gap cells from gap `5` to
      gap `4`.  Broader LP sweeps over many profiles were too slow; keep future
      layered-row LP mining targeted at specific gap islands and then
      exactify the resulting offsets.
    - Further targeted common-orientation layered-row LP probes did not find
      new exact candidates in three max-gap islands: five- and six-row
      21-center profiles for `3.32 x 4.79` through direction cap `p<=80`/`60`;
      five- and six-row 26-center profiles for `4.20 x 4.77` through
      `p<=80`; and six- and seven-row 31-center profiles for `4.92 x 4.92`
      through `p<=60`.  These checks only rule out the tested layered-row
      profile classes, not arbitrary constructions, but they suggest the next
      useful lower-bound work should use a different pattern family.
    - Optimizing the axis-aligned boundary-margin construction by choosing, at
      each corner, which incident side may use the unit collar gives no current
      improvement over the existing staggered count `2 floor(a) + 2 floor(b)`.
      The loss at the neighboring sides cancels the extra endpoint one can put
      on a side.
    - The middle-line strip proof appears tight at the endpoint reach level:
      the minimum one-sided reach of a vertical chord at offset `w/2` is just
      the inscribed-disk value `sqrt(1 - w^2) / 2`.  A hoped-for replacement
      by a uniform `1/2` reach is false for intermediate rotations.
      However, the middle intervals can use the existing offset-square chord
      lemma: every square in a width-`w <= 1` strip meets the middle line in a
      chord of length at least `min(1, sqrt(2) - w)`.  The direct atlas rule
      now uses the resulting obstruction
      `h >= sqrt(1 - w^2) + (n - 2) min(1, sqrt(2) - w)`, which added `1994`
      direct N upper bounds and resolved `2034` N grid cells after closure.
    - The default `make atlas-enrich` pass with `D_MAX=500` and
      `EXACT_D_MAX=500` is currently a fixed point after the small layered-row
      updates: it reports zero N/S lower or upper updates.
    - After adding the tiled corner-centre lower construction, rerunning the
      opt-in `make atlas-n-boundary-stack` pass found `2855` more explicit
      `N_max` lower updates.  This did not close any additional cells, but it
      shifted the gap distribution from
      `1:31884, 2:60154, 3:35597, 4:12376, 5:1928` to
      `1:32064, 2:60472, 3:36805, 4:11141, 5:1457`, so it substantially
      reduced the worst-gap island.  A follow-up `make atlas-n-separated`
      pass was still a fixed point.
    - Subsequent fixed-point checks after that boundary-stack update:
      `make atlas-n-boundary-stack`, `make atlas-n-layered-rows`,
      `make atlas-n-axis-zigzag`, `make atlas-n-quadratic-axis-zigzag`, and
      `make atlas-rotated-witnesses` all reported zero new `N_max` lower
      updates.  A temporary import of subset bounding boxes from certified
      contained `S_max` witnesses would add `40` direct `S_max` lower updates
      and raise the temporary resolved `S_max` count from `165311` to
      `165479`, but it produces no `N_max` row changes after cross-propagation,
      so it is not worth prioritising for the current `N_max` gap-reduction
      goal.
    - A `1/sqrt(2)` boundary-collar upper bound, with the inner centers
      bounded by `S_max(a,b)` and the collar bounded by thin `N_max` strips,
      gives no current upper-bound improvement.
    - Shifting the existing rectangular unavoidable-set certificates by the
      `sqrt(2)` safety margin gives no current `N_max` upper-bound
      improvement; the certified rectangles are too small after the margin.
    - Current `S_max(a,a)` diagonal audit after importing all current
      Friedman-survey Table 2 threshold rows below side 5 that are not already
      covered by proved Kingbird entries (`s(11)`, `s(12)`, `s(13)`,
      `s(17)`, `s(18)`, `s(19)`, `s(20)`, `s(21)`, and `s(22)`): the
      `0.01` diagonal has 76 unresolved grid points, down from 96.  The new
      Green threshold `s(17) >= (40 sqrt(2)+19)/17` closes
      `4.25 <= a <= 4.44` at value `16`.  The remaining open diagonal bands
      are `3.79..3.99` and `4.45..4.99`; they are upper-bound problems for
      the square thresholds around `s(11)`, `s(12)`, `s(17)`, `s(18)`,
      `s(19)`, `s(20)`, and `s(21)`, except where a stronger contained
      witness would raise the lower side.
      The current unresolved diagonal runs are:
      `3.79..3.87` with bounds `10..12`, `3.88..3.99` with bounds `11..12`,
      `4.45..4.49` with bounds `16..17`, `4.50..4.63` with bounds `16..18`,
      `4.64..4.67` with bounds `16..19`, `4.68..4.71` with bounds `17..19`,
      `4.72..4.79` with bounds `17..20`, `4.80..4.82` with bounds `17..21`,
      `4.83..4.88` with bounds `18..21`, and `4.89..4.99` with bounds
      `19..21`.
      A targeted `S_max(3.80,3.80) <= 10` SAT/orientation probe on the
      shrunken `2.80 x 2.80` center rectangle, grid `0.10`, did not certify
      the upper bound.  It found a center-cell survivor at
      `sat/survivors/19over5x19over5-n11-center2p80x2p80-grid0p10.json`.
      A direct interval check of that survivor was still running after about
      90 seconds and was stopped; a contained packing search from the survivor
      also failed to find a valid 11-square witness at side `3.80` in 30
      seconds, with best overlap about `0.067`.  This is a useful branch for
      tighter SAT refinement or longer constructive search, but not atlas
      evidence yet.
      The analogous `S_max(3.79,3.79) <= 10` SAT/orientation probe found a
      survivor at
      `sat/survivors/379over100x379over100-n11-center2p79x2p79-grid0p10.json`;
      a direct `check-cell-packing` retry with `100000` nodes, depth `80`, and
      position branch weight `1` also stopped as `unknown`.
      A dry-run subset mining pass over the current certified contained
      witnesses plus the Kingbird `11`, `17`, `18b`, and `19` SVG packings
      found no improving subset candidates.
14. Improve the orientation-aware SAT cuts.  The optional
    `--orientation-cell-cuts` path can now certify that a center-feasible SAT
    cell model cannot be realized by actual rotated unit squares, but it is
    still expensive and currently cuts only exact selected cell sets.  Useful
    next steps are stronger branching heuristics, reusable orientation
    certificates for families of cells, and box-style cuts analogous to the
    atlas upper-bound cuts.  There is also a finite `--corner-sat-cuts` layer:
    for each selected center cell it chooses exactly one grid cell for a
    distinguished square corner and adds pairwise corner-placement
    incompatibility clauses when interval projection bounds prove forced
    overlap.  If this inner SAT is UNSAT, the selected centers are greedily
    minimized and cut in the outer loop.

    The SAT tool now also has a center-only ordered-chain cut.  If selected
    cells form a vertically ordered chain whose mandatory adjacent vertical
    gaps exceed the available height, the chain can be cut; the implementation
    can batch many horizontally shifted variants of the same row pattern.  This
    removed the first lexicographically smallest-gap survivor for
    `N_max(0.07,4.99) >= 6`, whose chain needed height `4.9966468488 > 4.99`.
    The old saved survivor,
    `sat/survivors/0p07x4p99-n6-grid0p01.json`, is now explained by the
    middle-line chord strip obstruction rather than by SAT refinement:
    `N_max(0.07,4.99)=5`.  The corner SAT still supports joint
    center-subcell/corner-cell variables through `--corner-center-subdivisions`;
    with a `2 x 2` refinement and `0.005` corner grid this survivor remained
    SAT, showing that this finite abstraction was too weak for the target.
    Future work should mine similar SAT survivors for hand arguments before
    investing in much finer corner grids.
    A random rotated-box probe is available as
    `make sat-rotated-box-probe`.  With seed `20260523`, grid `0.05`, eight
    bounded gapped cells, and only atlas-box CEGAR cuts enabled, rotated
    projected boxes fired in 4/8 trials.  They added thousands of additional
    cardinality clauses in examples such as `4.94 x 0.36, n=6`, but did not
    turn any of those sampled runs from SAT into UNSAT.  So the idea is real,
    but the first small sample suggests it is a strengthening/diagnostic
    feature rather than an immediate certificate generator.  A fresh seed
    `202605231` rerun on eight more `0.05`-grid gapped cells fired in 6/8
    trials and added `51846` rotated-box clauses in total, again with no SAT to
    UNSAT status changes.  Another seed `202605232` sample on five gapped cells
    fired in 3/5 trials (`4.65 x 0.45`, `1.26 x 1.59`, and `0.40 x 4.94`),
    again changing clause counts and iteration paths without proving UNSAT.  A
    current-atlas seed `202605234` sample fired in 5/5 low-cardinality gap
    cells, adding rotated-box clauses for `0.53 x 3.45`, `0.49 x 1.82`,
    `0.39 x 3.98`, `1.11 x 1.91`, and `1.87 x 1.09`; every run still ended
    SAT, so the cut is useful as a tightening/diagnostic pass but has not yet
    produced a new certificate on random small samples.  A further
    current-atlas seed `202605235` sample fired in 3/5 trials, adding rotated
    clauses for `4.98 x 0.38`, `0.36 x 4.96`, and `1.79 x 0.82`; these again
    changed the CEGAR path without changing any final SAT status.
    The smallest-height `a < 1` frontier after the wide sheared strip update is
    a sequence of four-square gaps just below the alternating-axis zigzag lower
    thresholds.  A `0.05`-grid SAT/CEGAR run with orientation-cell cuts and
    `--orientation-cell-position-branch-weight 1` proves `N_max <= 3` for
    `0.66 x 2.26`, `0.65 x 2.29`, `0.64 x 2.32`, `0.63 x 2.35`,
    `0.60 x 2.43`, `0.59 x 2.46`, `0.58 x 2.49`, `0.57 x 2.52`,
    `0.56 x 2.54`, and `0.56 x 2.55`; the corresponding certificates are
    committed under `sat/certificates/`.  These runs all have the same broad
    shape: center-only CEGAR leaves alternating edge-to-edge four-cell zigzags,
    ordered-chain cuts remove the vertically too-short variants, and a small
    number of orientation-cell cuts removes the remaining nearly tight zigzags.
    This is probably not ten isolated facts.  The likely missing theorem is a
    four-square orientation-compatibility sharpening of the middle-line chord
    strip obstruction, strong enough to cover the small interval between the
    current upper bound
    `sqrt(1-w^2)+2(sqrt(2)-w)` and the best alternating-axis lower threshold.
    After importing these certificates, the next smallest-height unresolved
    `a < 1` row is `0.55 x 2.57`.
    Continuing the same sweep resolves ten more four-square frontier rows:
    `0.55 x 2.57`, `0.55 x 2.58`, `0.54 x 2.60`, `0.54 x 2.61`,
    `0.53 x 2.62`, `0.53 x 2.63`, `0.53 x 2.64`, `0.52 x 2.65`,
    `0.52 x 2.66`, and `0.51 x 2.67`.  The next target,
    `0.52 x 2.67`, was different: the same `0.05`-grid CEGAR run still
    returned SAT after orientation-cell, ordered-chain, and atlas cuts.  With
    center search enabled, the saved survivor
    `sat/survivors/0p52x2p67-n4-grid0p05.json` is a genuinely center-feasible
    alternating edge pattern with representative centers near
    `(0,0)`, `(0.52,0.90)`, `(0,1.80)`, and `(0.52,2.67)`.  Local numerical
    search from this seed found only a near miss, with maximum overlap about
    `0.00059`.

    A finer `0.025`-grid CEGAR run now certifies
    `N_max(0.52,2.67) <= 3`; the certificate is
    `sat/certificates/0p52x2p67-n4-grid0p025.json`.  The structured proof
    trace is a good proof-mining example.  Edge-strip constraints first force
    any four-cell model to touch each side of the center rectangle.  Then only
    12 atlas cuts fire, all on three-cell subsets with upper bound `2` in
    narrow rectangles such as `0.52 x 1.75`, `0.52 x 1.77`,
    `0.50 x 1.80`, and `0.48 x 1.83`; these are mostly
    `narrow_three_square` consequences, with one
    `middle_line_offset_chord_strip` consequence.  The remaining models are
    the expected alternating edge-to-edge four-cell zigzags, and 74
    orientation-cell interval checks remove them.  A simple middle-line chord
    span already explains 34 of those 74 orientation cuts, but the remaining
    40 include the symmetric pattern
    `(0,0)`, `(0.52,0.85)`, `(0,1.775)`, `(0.52,2.65)`, where the chord-span
    lower bound is only about `2.64259 < 2.67`.  The interval checker still
    proves these cases infeasible after angle splitting, so the missing hand
    proof is not a stronger one-square chord estimate; it must use
    compatibility between the orientations forced by the consecutive tight
    contacts.  The proof has now been compressed into a structured summary at
    `sat/proof_summaries/0p52x2p67-n4-grid0p025-structured.json`: all 74 exact
    orientation-cell cuts are covered by two broad alternating-side boxes
    (LRLR and RLRL), and each broad box is interval-certified infeasible in 7
    implicit checker nodes.  Thus the isolated SAT proof is no longer a list of
    74 unrelated local exclusions; it is edge/three-square reduction followed
    by two broad orientation-family exclusions.
    The adjacent frontier cell `0.51 x 2.68` is a second instance of the same
    family.  Its `0.05`-grid certificate is
    `sat/certificates/0p51x2p68-n4-grid0p05.json`, and the structured summary
    `sat/proof_summaries/0p51x2p68-n4-grid0p05-structured.json` covers all 10
    exact orientation-cell cuts by the analogous LRLR/RLRL broad boxes.  The
    boxes are much harder for the interval checker, taking about `120k`
    implicit nodes, so the remaining proof-mining task is to expose the
    low-dimensional orientation split behind those box certificates.
    This proof family is now wired back into the SAT workbench as the opt-in
    `--orientation-side-zigzag-cuts` mode.  On the two resolved frontier
    examples it reproves UNSAT without exact orientation-cell clauses:
    `0.51 x 2.68` at `0.05` grid finishes in 9 CEGAR iterations with
    `92` side-zigzag clauses, and `0.52 x 2.67` at `0.025` grid finishes in
    20 CEGAR iterations with `470` side-zigzag clauses.  These are still
    interval-certified broad cuts rather than a closed-form theorem, but they
    make the mined LRLR/RLRL obstruction reusable in the CEGAR loop.

    The four-square frontier proof has now been generalized beyond the two SAT
    cells.  The new Rust binary `certify-four-strip` proves `N_max(w,h) <= 3`
    directly for four centers in a width-`w` strip, without assuming the
    SAT-mined alternating side pattern.  Order the four centers by height.  For
    each adjacent pair, enumerate the four separating side axes.  Once the
    three branch choices are fixed, the forced vertical-span lower bound is
    affine in the four `x`-coordinates, so it is enough to check the `16`
    side vertices; the remaining four orientation variables are certified by
    interval branch-and-bound.  A second pass showed that the same proof
    also covers the narrow diagonal four-square frontier.  The compact maximal
    grid rows now recorded are `(0.24,2.99)`, `(0.34,2.98)`, `(0.41,2.97)`,
    then `(0.42,2.96)`, `(0.43,2.93)`, `(0.44,2.90)`, `(0.45,2.87)`,
    `(0.46,2.84)`, `(0.47,2.81)`, `(0.48,2.78)`, `(0.49,2.75)`,
    `(0.50,2.72)`, `(0.51,2.70)`, `(0.52,2.67)`, `(0.53,2.64)`,
    `(0.54,2.61)`, `(0.55,2.58)`, `(0.56,2.55)`, `(0.57,2.52)`,
    `(0.58,2.49)`, `(0.59,2.46)`, `(0.60,2.43)`, `(0.61,2.40)`,
    `(0.62,2.37)`, `(0.63,2.35)`, `(0.64,2.32)`, `(0.65,2.29)`, and
    `(0.66,2.26)`, with monotonicity covering all smaller rectangles.  The
    opt-in direct atlas source records these as `four_strip_interval:*` rows.
    The direct updater now also refreshes SAT-derived equal upper-bound
    provenance, so these cells and their symmetric counterparts no longer need
    to cite the SAT certificates as their upper-bound source.

    The diagnostic script `scripts/analyze_four_zigzag_threshold.py` is still
    useful for understanding the likely closed-form threshold.  For strip
    width `w`, write `c=cos(theta)`, `s=sin(theta)`,
    `A=(1-wc)/s`, and `B=(1-ws)/c`; the same-orientation alternating-axis
    construction has four-center heights `2A+B` and `A+2B`.  The numerical
    threshold `T_4(w)=min_theta min(2A+B,A+2B)` tracks the certified rows
    closely, with the diagonal branch winning around `w=0.21` and the
    alternating-axis branch winning around `0.42 <= w <= 0.52`.  The endpoint
    envelope in the diagnostic is now computed by finite stationary candidates
    rather than a black-box scalar optimizer; this exposed small nonsmooth
    misses in the old optimizer while preserving the common-orientation
    minimum on the tested widths.  A clean symbolic proof of the closed-form
    threshold remains desirable, but it is no longer blocking these atlas
    cells.

    The same proof-mining pattern also explains the later six-center
    line-SAT certificates at `0.67 x 3.72`, `0.66 x 3.77`, and
    `0.65 x 3.82`.  The useful general target is an alternating-edge chain
    theorem.  For `g` consecutive gaps in a width-`w` strip, define
    `p=ceil(g/2)`, `q=floor(g/2)`, and
    `Z_g(w)=min_theta p(1-w cos(theta))/sin(theta)
                   + q(1-w sin(theta))/cos(theta)`.
    The useful theorem schema is that any vertically ordered alternating
    side chain of `g+1` unit squares in a width-`w` strip, with alternating
    signed horizontal displacements of magnitude at most `w`, has vertical
    span at least `Z_g(w)`.  Equality is expected only in the limiting
    edge-to-edge common-orientation alternating-axis zigzag.  The new
    diagnostic
    `scripts/analyze_alternating_chain_threshold.py` checks this numerically
    by optimizing over independent orientations and can print the linear
    dual data for a certificate.  The companion proof-mining binary
    `certify-alternating-chain` interval-certifies the resulting two-angle
    dual inequalities with `--dual-check-all-branches --dual-dx-interval`.
    This now certifies the fully alternating six-center obstruction (`g=5`,
    e.g.
    `Z_5(0.67)=3.720714706... > 3.72`) for every separating-axis branch,
    replacing the local orientation-cell SAT cuts by a reusable
    alternating-chain threshold.  The proof shape is
    recorded in `doc/alternating_chain_dual.md`.  The four-square rows
    (`g=3`, e.g. `Z_3(0.66)=2.261711772... > 2.26`) are numerically consistent
    with the same threshold family and are now handled for atlas purposes by
    the stronger four-strip interval theorem, which does not assume the
    alternating side pattern.
    The side-sequence reduction is now also explicit: for every total order
    consistent with the line cells' strict y-interval partial order, maximal
    alternating left/right edge-strip runs contribute their `Z_g(w)`
    thresholds and every adjacent pair outside those runs contributes the
    elementary center-distance gap from its maximum possible horizontal
    separation.  The diagnostic `scripts/analyze_line_sat_side_chains.py`
    verifies this reduction on the stored six-square rows, including the
    `0.65 x 3.82` side-chain survivor as a `g=3` alternating run plus two
    center-distance gaps.  With `--side-chain-cuts`, the line-SAT CEGAR loop
    reproves all three six-center rows without orientation-cell cuts.

    The old lexicographically first `N_max` gaps `0.15 x 1.99`,
    `0.15 x 2.99`, `0.15 x 3.99`, `0.21 x 1.98`, and `0.21 x 2.98` are now
    explained by endpoint-line chord obstructions rather than by isolated SAT
    certificates.  The next former gap, `0.21 x 2.99` with
    `3 <= N_max <= 4`, is now explained by the four-strip interval certificate
    `four_strip_interval:24x299`.  The historical probes below remain useful
    evidence for the narrow diagonal proof shape.  Initial probes did not
    find a construction: `packing-search --a 0.21 --b 2.99 --n 4 --seconds 30`
    reached only a near miss with maximum overlap about `0.00116`, and a
    custom SLSQP refinement reached about `0.000878`.  The persisted SAT/corner
    survivor is `sat/survivors/0p21x2p99-n4-grid0p03-corner.json`; its center
    model is feasible, but the corner local search still reports
    `status=not_found`.  A direct orientation interval check with
    `check-cell-packing --max-nodes 1000000 --max-depth 100` was still running
    after about a minute and was stopped.  The near misses all have a common
    orientation close to `asin(0.21 / 3)`, suggesting the true threshold may be
    the alternating-chain value `sqrt(9 - 0.21^2) = 2.992640...`; a proof would
    need to capture the orientation conflict between consecutive near-unit
    separations, not just the endpoint-line chord lengths.
    A longer `180s` Rust search with seed `4242` also failed, with maximum
    overlap about `0.00118`.  A finer center SAT run,
    `scripts/sat_impossible.py --a 0.21 --b 2.99 --n 4 --grid 0.01
    --max-pair-clauses 50000000`, is still SAT but gives a sharper survivor at
    `sat/survivors/0p21x2p99-n4-grid0p01-corner.json`.  The selected center
    cells are near
    `(0.135,0.005)`, `(0.005,1.005)`, `(0.205,1.985)`, and
    `(0.115,2.985)`.  The corner abstraction with `--corner-grid 0.01` remains
    SAT, while local search from that corner assignment reports maximum
    overlap about `0.00486`.  Direct interval orientation checks on this fine
    survivor, including `--axis-assignment-limit 4`, did not return within
    roughly a minute and were stopped.

    One promising proof-mining reduction: order four centers by height and use
    the line through the bottom and top centers.  For the two middle centers,
    combine three necessary conditions: center distances at least `1`, disjoint
    chord intervals on the endpoint line, and the rectangle width constraint in
    endpoint-line coordinates.  A numerical constrained optimization over just
    these necessary conditions gives minimum height `sqrt(9 - 0.21^2)`, with
    endpoint distance `3` and middle foot coordinates essentially at `1` and
    `2`.  Turning this reduced optimization into a hand lemma for small `w`
    would likely close `0.21 x 2.99` and a family of nearby strip gaps.
    Additional probes on this cell:
    - `sat_impossible.py --grid 0.02 --orientation-cell-cuts --no-center-search`
      still returns `sat` after two CEGAR iterations.  The final survivor is a
      broad four-cell zigzag; `check-cell-packing` on that survivor reached the
      500k-node orientation budget with status `unknown`, so this abstraction
      is not currently a quick certificate path.
    - Directly interval-checking the whole ordered-center band forced by
      consecutive center distances (`y_i` in the four bands determined by
      `sqrt(1 - 0.21^2)`) also reached a 100k-node budget with status
      `unknown`.  The interval checker is useful on fine survivors, but it is
      not yet strong enough to certify the whole ordered strip box.
    - Combining the already-proved three-square endpoint obstruction on the
      triples `(0,1,2)` and `(1,2,3)` is too weak: optimizing those necessary
      inequalities gives only about `2.96665`, below even the middle-line chord
      bound `2 + sqrt(1 - 0.21^2)`.
    - The vertical middle-line chord proof is also locally sharp in the wrong
      way.  The worst one-sided endpoint chord at offset `0.105` is exactly the
      inscribed-disk value `sqrt(1/4 - 0.105^2)`, so improving the bound needs
      orientation compatibility across several squares, not a better
      single-square chord estimate.
    - A 20s Rust search with seed `20260522` again found only a near miss, with
      maximum overlap about `0.00109`.  The apparent limiting configuration is
      a two-column zigzag with a shared nearly vertical side direction.  The
      exact shared-orientation calculation gives the candidate threshold
      `sqrt(9 - w^2)`: for horizontal steps `+w,-w,+w`, minimizing
      `(3 - p w)/sqrt(1-p^2)` over the common side direction
      `(p,sqrt(1-p^2))` gives `p=w/3` and height `sqrt(9-w^2)`.  A proof has to
      justify why arbitrary orientations cannot beat this shared-orientation
      zigzag.
    - The Rust orientation checker now has `--position-branch-weight`, which is
      useful for these narrow-cell survivors.  With weight `1`, the fine saved
      survivor `build/sat/0p21x2p99-n4-grid0p01.json` certifies infeasible in
      `5217` nodes instead of `27499`.
    - Passing that branch weight through `sat_impossible.py` lets the `0.01`
      CEGAR workbench cut many orientation-infeasible survivors quickly:
      `--orientation-cell-cuts --orientation-cell-position-branch-weight 1
      --no-center-search --max-iterations 200` cut `58` survivors in about
      `80s`.  It then stopped at a harder survivor with cells approximately
      `(0.015,0.005)`, `(0.005,1.005)`, `(0.205,1.985)`,
      `(0.195,2.985)`.  A larger standalone interval check on this survivor
      did not return quickly.  This survivor isolates the likely missing local
      lemma: a square in a very tight vertical contact and a very tight diagonal
      contact has incompatible orientation requirements when the strip width is
      only `0.21`.
    - The orientation checker also has a conservative axis-alignment pruning
      pass: for very close center pairs, each square must have some axis near
      the center-to-center direction.  This trims the fine saved survivor from
      `5217` nodes to `4453`, but it does not by itself resolve the harder
      survivor above, and re-running the `0.01` CEGAR still stops at the same
      survivor after cutting `58` orientation-infeasible models.  Position-first
      weights `20`, `50`, and `100` also leave that survivor unknown at a
      300k-node standalone budget.
    - The center-feasible representative for the hard survivor is essentially
      `(0.015,0.005)`, `(0.005,1.005)`, `(0.205,1.985)`,
      `(0.195,2.985)`.  Optimizing only the four orientations for these fixed
      centers gives a best common angle near `1.47584` radians and still leaves
      maximum overlap about `0.00545`, with the three consecutive contacts all
      equally deficient.  This strongly suggests that the right hand proof is a
      four-square orientation-compatibility lemma, not a better center-only
      obstruction.
    - The checker now treats pairs whose center boxes are more than `sqrt(2)`
      apart as automatically disjoint, since the circumscribed disks of the two
      unit squares are then disjoint in every orientation.  This is mostly a
      proof-search improvement: on the hard `0.21 x 2.99` survivor it reduces
      the explicit four-square axis-assignment layer from `4096` assignments to
      `64`, but the first remaining assignment still hits a `500k` node budget.
    - Refined corner SAT also remains too weak on this cell.  The committed
      diagnostic survivors
      `sat/survivors/0p21x2p99-n4-grid0p01-corner-sub2-g0p01.json` and
      `sat/survivors/0p21x2p99-n4-grid0p01-corner-sub4-g0p02.json` are both
      SAT; their corner-seeded local searches still stop at positive overlap
      (`0.00821` and `0.01004`, respectively).  These are useful examples for
      proof mining, but they are not certificates.
    - A vertical line-intersection pruning pass is now implemented in the
      orientation checker.  For selected cell boxes of total width at most
      `1`, it intersects every candidate square with the middle vertical line,
      interval-bounds the possible lower and upper chord extents for each
      angle box, and rejects a branch if no ordering of those line intervals
      can fit inside the selected `y` boxes.  This cuts the earlier fine
      survivor `build/sat/0p21x2p99-n4-grid0p01.json` in `329` nodes and the
      harder survivor
      `build/sat/0p21x2p99-n4-grid0p01-orient-align-center-200.json` in
      `18537` nodes.  With this pruning, a `0.01` CEGAR run with orientation
      cuts eliminated `432` survivors before finding a model that needed a
      higher checker budget; at `200k` nodes per orientation check it reached
      the iteration limit after `1492` orientation cuts rather than UNSAT.
    - The SAT workbench also has `--orientation-cell-translate-cuts`, which
      turns one orientation-infeasible selected-cell pattern into exact cuts
      for all uniform grid translations of the same pattern.  On this specific
      `0.21 x 2.99` edge-spanning strip problem it did not improve the CEGAR
      count, because the surviving patterns already span essentially the full
      width and height.  It may still be useful on less edge-forced cells.
    - A natural next implementation step is a broader orientation cut that
      proves infeasibility for row-band or small box families and adds a
      cardinality cut over those bands.  A direct full-width row-band check for
      rows `0,100,199,298` was still `unknown` at a `1M` node budget, so this
      needs either a stronger line-chord theorem or more structure than simply
      widening each selected cell across the whole strip.
    - Current analytic reduction for the narrow diagonal band: order
      `m+1` centers by height, take the line through the bottom and top
      centers, and write the intermediate centers as `(s_i,t_i)` in endpoint
      line coordinates, with endpoints `(0,0)` and `(c,0)`.  A resolved
      diagonal-band theorem would follow from proving that, for
      `0 <= w <= sqrt(2)-1`, the following necessary conditions force
      `c >= m`.  Consecutive center-distance constraints give
      `(s_{i+1}-s_i)^2+(t_{i+1}-t_i)^2 >= 1`, with `t_0=t_m=0`;
      the endpoint-line chord intervals give
      `c >= 1 + sum_i min(1, sqrt(2)-2|t_i|)` for the `m-1` middle squares;
      and the original width-`w` rectangle gives a projection constraint:
      for some endpoint-line horizontal direction cosine `u`, with
      `0 <= u <= w/c`, the numbers
      `u s_i - sqrt(1-u^2) t_i` for all centers have range at most `w`.
      Proving this finite-dimensional inequality would give
      `N_max(w,h) <= floor(sqrt(w^2+h^2))+1` throughout that narrow band,
      matching the diagonal-chain construction there and closing the present
      low-width near-integer gaps.
    - The vertical chord checker now also folds in two analytic lower bounds
      before angle splitting: the inscribed-disk half-chord gives lower/upper
      extent at least `sqrt(1/4-r^2)`, and the offset-square chord lemma gives
      chord length at least `min(1, sqrt(2)-2r)`.  This makes
      `build/sat/0p21x2p99-n4-grid0p01.json` fail at the root.  A CEGAR run
      with this stronger root pruning still returned SAT after `432` exact
      orientation cuts, with survivor cells `(0,0)`, `(0,100)`, `(20,198)`,
      `(20,298)`.
    - An experimental `--orientation-box-cuts` SAT option now tries to widen
      non-edge selected cells across their whole row, verify that broader
      row/edge box family with `check-cell-packing`, and add a cardinality cut
      over the corresponding cell groups.  This is sound but currently too
      expensive as a routine per-iteration step: the first broad box check hit
      a `300k` node budget, and the related broadened survivor
      `0,100,198,298` needed about `552k` nodes to certify.  It should be used
      selectively or with caching, not blindly in long CEGAR runs.
    - The center-only SAT loop now has an optional `--rotated-box-cuts` pass.
      It tries primitive integer directions, computes a conservative rotated
      bounding rectangle for each selected subset, rounds projected side
      lengths up to atlas grid indices, and cuts the subset if the atlas upper
      bound is too small.  A small `0.10`-grid survey of gap cells showed that
      these cuts do fire, but only modestly so far:
      `1.63 x 1.61, n=6` changed from baseline UNSAT in `28` CEGAR iterations
      to UNSAT in `26`; `2.18 x 2.32, n=10` stayed UNSAT in `10`;
      `1.95 x 1.40, n=6` stayed SAT and needed more iterations; and
      `1.52 x 2.26, n=7` still hit the `40`-iteration limit.  Keep this as an
      opt-in proof-mining cut unless a stronger family-level version emerges.

15. Treat every nontrivial SAT or orientation-checker `unsat` result as a
    proof-mining prompt before moving on.  In particular, inspect the selected
    cells and failed geometric alternatives to see whether the obstruction has
    a short hand proof or a parameterized generalization that would be more
    valuable than the isolated certificate.
    Current concrete targets:
    - `sat/certificates/1p90x1p97-n8-grid0p05.json` proves the SAT abstraction
      for `N_max(1.90,1.97) <= 7`; mine its atlas, area, and distance-squeeze
      cuts for a possible hand proof of the low end of the `6..8` strip near
      `(2,2)`.
    - A follow-up batch of center-SAT upper certificates now imports
      `1p90x1p98`, `1p91x1p98`, `1p92x1p98`, `1p92x1p99`,
      `1p93x1p99`, `1p94x1p99`, `1p95x1p99`, `1p96x1p99`, and
      `1p97x1p99`, each proving the corresponding
      `N_max(a,b) <= 7` bound.  The orientation-cell follow-up
      `sat/certificates/1p98x1p99-n8-grid0p05-orientation.json` then proves
      `N_max(1.98,1.99) <= 7` and propagates to `1.98 x 1.98`.  After source
      import and atlas closure, a later edge batch also proves
      `N_max(a,2.00) <= 7` for `a=1.90,1.91,1.92,1.93,1.94`, using the
      center-SAT abstraction at `0.05` grid.  The `a,b <= 2` region still has
      3,498 unresolved grid rows, or 1,766 up to symmetry, but the gap-2 rows
      have fallen from 61 to 3.  The remaining gap-2 rows up to symmetry are
      the edge cell `1.95 x 2.00` and the corner cell `1.99 x 1.99`.
      Center SAT becomes feasible at
      `1.98 x 1.99`; the survivor is saved as
      `sat/survivors/1p98x1p99-n8-grid0p05.json`, but the orientation checker
      cuts it.  A progress-logged `1.99 x 1.99` orientation-cell attempt ran
      for about 21 minutes, reached 24 orientation cuts, and was stopped during
      the next checker call without producing a certificate; the visible
      progress output made clear that this is a harder frontier rather than a
      silent hang.  On the edge frontier, `1.95 x 2.00` is center-SAT feasible:
      the survivor is saved as `sat/survivors/1p95x2p00-n8-grid0p05.json`.
      The orientation-cell follow-up ran about 21 minutes, cut five
      orientation-infeasible survivors, and was stopped during the sixth checker
      call without producing a certificate.  This suggests the edge row is also
      an orientation/lower-bound frontier, not a cheap center-only obstruction.
      Enabling translated orientation-cell cuts at `1.95 x 2.00` did not
      broaden the cuts in practice: each infeasible survivor still yielded only
      one clause before the run was stopped.  Short eight-square packing
      searches seeded from the `2.00 x 1.96`, `1.98 x 1.99`, and
      `1.95 x 2.00` survivors still remained overlapping, with best overlaps
      about `0.0201`, `0.0104`, and `0.0254`; a fresh `60s` search from the
      current `1.95 x 2.00` SAT survivor again stopped at overlap
      `0.025346047430`.  A longer `2.00 x 1.99` search reached only about
      `0.00519`.  Gap-1 lower probes at `1.38 x 1.45, n=5` and
      `1.20 x 1.99, n=6` also remained just overlapping, with the
      `1.38 x 1.45` orientation checks hitting `unknown` before final SAT.
      The useful new orientation-checker setting for `1.95 x 2.00` is
      `--orientation-cell-position-branch-weight 1`: on the current survivor it
      proves infeasibility in `68,099` nodes, while weights `10` and `200` hit
      a `100,000` node cap.  A long SAT run with this weight plus rotated-box
      and corner-SAT cuts reached iteration `627` and cut `67`
      orientation-infeasible survivors without any `unknown`, but was stopped
      before a certificate.  Exact cuts are therefore viable but too numerous;
      the next upper-bound attempt should turn these edge survivors into a
      broader side/edge-family cut rather than only one-clause exact cuts.  A
      naive half-row grouped cut and a radius-1 same-row neighborhood grouped
      cut were both too broad for the current interval checker on the first
      survivor, so they were not kept.
      The next useful work is to mine these survivor patterns, try stronger
      orientation-specific upper cuts at `1.99 x 1.99` or `1.95 x 2.00`, or
      find a real eight-square construction near the `b=2.00` edge.
    - `sat/survivors/1p99x1p99-n8-grid0p05.json` is the corresponding
      center-feasible survivor near `1.99 x 1.99`, with four corner cells and
      four side-midpoint cells; use it to investigate whether the remaining
      obstruction is genuinely orientation-theoretic or whether an actual
      eight-square packing exists nearby.
    - After the four-strip provenance refresh, the still-active SAT upper
      sources are concentrated near the center-bound frontier rather than in
      the thin-strip family.  The diagnostic
      `scripts/sat_certificate_audit.py` prints the active SAT rows together
      with the center-bound gap and the lazy-cut families used by the saved
      certificate.  On the current atlas every remaining SAT row has
      center-bound gap `1` or `2`; the gap-`2` rows are
      `1.90 x 1.80`.  This suggests the next
      genuinely mathematical target should be a stability/refinement of the
      rectangle score proof or a finite family of local score cuts for the
      near-`2 x 2` regime, not another alternating-strip theorem.
    - The saved SAT proofs already use a small common library of sound local
      obstructions: atlas subrectangle capacity, rotated atlas boxes,
      three-center area, distance squeeze, ordered center chains, and a few
      orientation/corner interval cuts.  The computational-atlas chapter now
      spells out the three-center area and distance-squeeze lemmas alongside
      the existing ordered-chain cell lemma.  A good proof-mining path is to
      turn the remaining near-center-bound certificates into weighted
      score/cover arguments using this local library, then retire the
      corresponding `sat_certificate:*` sources the same way the four-strip
      rows were retired.
    - One more SAT row has been retired without using a SAT certificate:
      `N_max(1.91,1.64) <= 6` now follows from an edge-demand finite-cover
      theorem.  The smaller-strip direct bounds force any hypothetical
      seven-center packing to hit the left, bottom, and top `0.05` edge strips;
      an exact clique search in the cell compatibility graph proves that no
      seven compatible cells can meet all three edge-demand families.  The
      atlas source is `edge_demand_cell_cover:g0.05:left-bottom-top`, and the
      symmetric `1.64 x 1.91` row follows by ordinary atlas symmetry.  This
      reduces the active `sat_certificate:*` upper-source rows from `16` to
      `15`.  The same theorem is worth trying on other edge-forced rows, but
      the current direct certificate only covers this one row.  The audit tool
      now has `--check-edge-demand`, which tests this exact obstruction against
      the remaining SAT rows.  All other active edge-forced rows still have a
      compatible cell clique satisfying their edge demands, so they need some
      additional local obstruction such as area, distance-squeeze, ordered-chain,
      or orientation information.
    - Four further SAT rows are now retired by adding exactly those local
      obstructions to the finite cell-cover argument.  On a `0.10` center-cell
      grid, pairwise compatibility plus the three-center area and
      distance-squeeze tests leave no compatible seven-cell selection for
      `1.83 x 1.83` and `1.92 x 1.75`, and no compatible eight-cell selection
      for `2.00 x 1.89`.  The same check proves `N_max(1.95,1.70) <= 6` after
      the direct smaller-rectangle bounds force a hit in the left `0.10` edge
      strip.  The atlas sources are
      `local_obstruction_cell_cover:g0.1:area:squeeze` and
      `local_obstruction_cell_cover:g0.1:left:area:squeeze`, with symmetric rows
      following by atlas symmetry.  This reduces the active `sat_certificate:*`
      upper-source rows to `11`.
    - Adding translated direct-box capacities to the same finite-cover theorem
      retires three more SAT upper sources.  The proof checks every selected
      subfamily's axis-aligned bounding box against a table seeded by direct
      upper-bound formulas and closed under non-SAT consistency propagation,
      together with the already sound edge-demand, pairwise, area, and
      distance-squeeze tests.  This proves `N_max(1.97,1.16) <= 5`,
      `N_max(1.98,1.14) <= 5`, and `N_max(1.99,1.09) <= 5`, with sources
      ending in `direct-box`.  The first two rows are resolved; `1.99 x 1.09`
      still has lower `4`, upper `5`, but its upper provenance is no longer SAT.
      A targeted translated rotated-box triple check then retires
      `1.64 x 2.32`: using only primitive direction `(3,2)`, the finite cover
      proves `N_max(1.64,2.32) <= 7`.  The active `sat_certificate:*`
      upper-source rows are now down to `7`.  Broad rotated-box scans still time
      out on the remaining active rows, so the next useful step is probably
      certificate-specific rotated directions, a stronger search order for this
      finite-cover theorem, or a non-SAT proof of the edge demands used by
      `1.90 x 1.97`, `1.97 x 2.11`, `2.24 x 1.92`, and `2.47 x 1.98`.
    - A terminal center-interval subdivision step in the same finite-cover
      theorem now retires `1.90 x 1.80`, `1.90 x 1.97`, and `1.96 x 1.96`.
      After the pairwise, area, distance-squeeze, and direct-box tests, a
      surviving full selection is checked by exact interval subdivision of the
      center boxes; no terminal box can realize all pairwise center distances
      at least `1`.  For `1.96 x 1.96`, and for the edge-demand proof of
      `1.90 x 1.97`, the search learns small interval-infeasible subsets
      exposed by rejected full candidates and reuses them as sound finite-cover
      cuts.  The resulting sources are
      `local_obstruction_cell_cover:g0.1:area:squeeze:direct-box:center-interval8x50000`
      and
      `local_obstruction_cell_cover:g0.1:area:squeeze:direct-box:center-interval8x50000c4`,
      plus
      `local_obstruction_cell_cover:g0.1:left-right-bottom-top:area:squeeze:direct-box:center-interval8x50000c4`.
      This resolves these rows and reduces active `sat_certificate:*` upper
      sources to `4`.
    - Coarser `0.20`-grid variants of the same theorem, with ordered-chain
      cell obstructions and terminal center-interval subdivision, retire
      `1.97 x 2.11`, `2.24 x 1.92`, and `2.47 x 1.98`.  Their edge demands
      are justified by direct smaller-rectangle upper bounds, so the imported
      sources are non-SAT finite covers:
      `local_obstruction_cell_cover:g0.2:left-right-bottom:area:squeeze:chain:direct-box:center-interval8x50000c4`,
      `local_obstruction_cell_cover:g0.2:left-bottom:area:squeeze:chain:direct-box:center-interval8x50000c4`,
      and
      `local_obstruction_cell_cover:g0.2:bottom-top:area:squeeze:chain:direct-box:center-interval8x50000c4`.
      The final active SAT row, `1.71 x 3.60`, is now retired by a row-transfer
      finite-cover theorem.  The proof scans the `0.10` center grid row by row,
      with a finite state consisting of recent row masks, and allows only
      transitions that satisfy pairwise cell compatibility plus the local
      three-cell area, distance-squeeze, and ordered-chain lemmas.  This
      over-approximation has maximum count `11`, giving
      `N_max(1.71,3.60) <= 11` with source
      `row_transfer_cell_cover:g0.1:area:squeeze:chain3`.  After importing this
      source and running atlas closure, `scripts/sat_certificate_audit.py`
      reports no active `sat_certificate:*` upper-source rows.
    - The first unresolved exact value has since moved down to the
      `N_max=4` frontier.  The new line-side SAT auto-refinement mode proves
      `N_max(1.30,1.53) <= 4` by starting from the coarse threshold-line
      abstraction, then adding six suggested split lines and closing the
      refined SAT instance with only sound pairwise, rectangle, triple-area,
      distance-squeeze, and ordered-chain cuts.  The same proof shape now
      imports `1.32 x 1.51`, `1.34 x 1.49`, and `1.36 x 1.47` certificates.
      Closure also propagates a few `N_max <= 8` subadditivity consequences
      such as `1.49 x 2.67`.  The first remaining `N_max=4` target is
      `1.37 x 1.46`; a three-pass overlap-balanced refinement still leaves a
      SAT survivor, and square search finds a near common-orientation
      corner-centre configuration with maximum overlap about `9.6e-4`.
      The boundary therefore looks tied to the reciprocal corner-centre curve
      `1/a^2 + 1/b^2 = 1`, not merely to `ab=2`.  The tempting `ab < 2`
      proof route still has a real gap: the center-area lemma only applies to
      non-obtuse triples, so a small-area triple from the pigeonhole argument
      is not by itself a contradiction.
      The refined-line replay option (`--extra-lines-from-result`) makes it
      easy to reuse the 31-by-40 heavy survivor line set with stronger terminal
      checks.  On that line set, the Rust orientation checker proves the tight
      corner-centre survivor cell infeasible in about 19k nodes and exact
      replay reaches orientation no-goods from iteration 75 onward, but a
      100-iteration replay still leaves neighboring survivors after 23 exact
      orientation cuts.  The existing expanded-orientation mode does not
      generalize these boxes with the cheap `0.1s` speculative timeout
      (coverage stays 1).  One-step expansion timing shows that most useful
      enlargements take about `2.9s` to `3.4s` each, while center vertical
      enlargements can take over `10s`; a `3s` speculative timeout and 24
      expansion checks gives only coverage `4` in about `71s`.  The workbench
      now records the base and expanded orientation-cut boxes in result JSON,
      and tries smaller-span speculative enlargements first.  That improves
      the first expanded cut from coverage `1` to coverage `2` with one
      speculative check, but an eight-check run still only reaches coverage
      `2`.  The `expanded-batch` mode adds every separately certified
      speculative enlargement as its own sound no-good; on the first cut it
      adds three orientation no-goods from eight expansion checks, but an
      80-iteration replay still hits the iteration limit after eight
      orientation cuts and spends about `72s` in speculative expansion checks.
      The cheaper `expanded-neighborhood` mode spends the budget only on
      immediate neighboring enlargements; on the first cut it adds five
      certified no-goods from eight checks, but an 80-iteration run with four
      expansion checks per cut still hits the same limit with the same `72s`
      expansion cost.  Treat these modes as proof-mining tools rather than
      routine inner-loop settings.  Periodic exact orientation checks can also
      interrupt the cheap-cut churn (`--orientation-cell-period`), but on the
      heavy replay a 120-iteration run with period 25 still hits the limit
      after 33 exact orientation cuts and spends about `84s` in Rust checks.
      Minimizing exact orientation no-goods to separately certified square
      subsets is a much better use of the checker.  The new
      `--orientation-cell-minimize` mode tests smaller localized subsets after
      a full orientation-cell infeasibility and learns the first subset that the
      Rust checker also proves infeasible.  On the same heavy replay, the
      120-iteration periodic run drops from about `85.5s` with 33 five-square
      orientation cuts to about `27.9s` with 12 three-square orientation cuts;
      the minimization checks themselves take only about `0.09s` total.  A
      longer run with a `10s` primary orientation timeout reaches 450 iterations
      in about `73.6s`, after 62 minimized orientation cuts, but still ends with
      a SAT abstraction whose terminal orientation check times out and whose
      square search remains near the corner-centre boundary
      (`max_overlap ~= 9.9e-4`).  This is a useful inner-loop improvement, not
      yet an atlas proof for `1.37 x 1.46`.
      Batch minimization is useful only with a very short speculative timeout:
      `--orientation-cell-minimize-mode batch` with the old `2.5s` subset
      timeout spends about `70s` checking hard three-square subsets, but with a
      `0.05s` timeout the same 120-iteration replay takes about `11.3s`, adds
      eight minimized orientation no-goods from four primary orientation
      checks, and spends only about `1.8s` in subset checks.  A 500-iteration
      run with `10s` primary orientation checks still terminates SAT after 160
      iterations, with square search overlap about `1.06e-3`; one additional
      overlap-balanced refinement pass adds five vertical and five horizontal
      lines but again stops on a terminal orientation timeout with essentially
      the same overlap.  This points at needing either a sharper terminal
      orientation proof family or a line-refinement rule targeted specifically
      at these corner-centre survivors.
16. Park unavoidable-set search for now, but keep the workflow available for
    later proof mining.  Current state:

    - `certify-unavoidable` imports the Friedman corner lemma and has an
      interval-subdivision fallback for strict candidates.  It also accepts
      `--failure-out`, which records the first unresolved interval box when the
      checker exhausts its node or depth budget.  These failure artifacts are
      diagnostic only, not counterexamples.
    - `greedy-unavoidable` has constructive `center`, `random`, and `cover`
      modes, plus a deletion-greedy mode that starts from a dense random hitting
      set and removes sampled-redundant points.  This recovers some thin
      rectangular obstructions but is weak for square-like targets unless good
      anchor points are supplied.
    - `cegar-unavoidable` searches finite hitting-set certificates from sampled
      danger squares and point candidates generated from square centers,
      vertices, random interior points, and pairwise edge intersections.  It
      reliably certifies the known `2x2` singleton and recovers the existing
      two-point thin-rectangle certificates near the `S_max <= 2` frontier.
    - None of these naive or semi-naive searches has yet produced a new
      atlas-improving unavoidable certificate.  In particular, a targeted `2x3`
      run found sampled three- and four-point candidates, but the interval
      certifier did not accept them; the recorded failures looked like
      sharp-boundary/dependency problems rather than clean uncovered midpoint
      squares.

    Better future directions:

    - Implement a Friedman-style proof-template checker using the corner,
      short-triangle, and side-strip lemmas from the literature review.  This is
      more likely to produce generalizable human proofs than more random point
      search.
    - Make the interval certifier stronger near sharp boundaries, e.g. by
      splitting in coordinates adapted to square edges, adding boundary-aware
      margin tests, or producing a genuinely uncovered feasible square when a
      box is unresolved.
    - Treat promising CEGAR outputs as proof-mining prompts: inspect the
      point-set geometry, then try to cover the center-configuration domain by
      certified triangles, strips, and corner regions.
    - Certify the published `s(5)` and `s(8)` unavoidable sets from the
      literature review before investing much more in automated discovery.

## Verification Commands

```bash
make check
make atlas
```

The atlas reports are written to `build/atlas/` and `build/s_atlas/`; the
persistent atlases are `atlas/bounds.csv` and `atlas/s_bounds.csv`.
