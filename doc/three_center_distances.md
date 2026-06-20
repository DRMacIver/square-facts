# Three center distances

This note records the exact three-center distance test for arbitrary
orientations.  It is a direct separating-axis characterization, so it is an
if-and-only-if criterion rather than only a list of necessary metric
obstructions.

Throughout, a unit square has side length `1` and boundary contact is allowed.
Write the three desired distances as

```text
a = |P_2 - P_3|,   b = |P_1 - P_3|,   c = |P_1 - P_2|.
```

## The exact test

The first requirement is the ordinary triangle condition:

```text
a,b,c > 0,                 a <= b + c,   b <= a + c,   c <= a + b.
```

Assuming this, place

```text
P_1 = (0,0),        P_2 = (c,0),
P_3 = (x,y),
x = (b^2 + c^2 - a^2) / (2c),        y = sqrt(b^2 - x^2),
```

with `y = 0` in the degenerate case.  For an angle `theta`, put

```text
u(theta) = (cos theta, sin theta),        v(theta) = (-sin theta, cos theta).
```

For two angles `theta_i, theta_j`, define

```text
rho(theta_i, theta_j)
  = (1 + |cos(theta_i - theta_j)| + |sin(theta_i - theta_j)|) / 2.
```

Then `a,b,c` are the pairwise center distances of three pairwise
interior-disjoint unit squares if and only if there are angles
`theta_1, theta_2, theta_3` such that, for each pair `i < j`,

```text
max(
  |(P_j - P_i) dot u(theta_i)|,
  |(P_j - P_i) dot v(theta_i)|,
  |(P_j - P_i) dot u(theta_j)|,
  |(P_j - P_i) dot v(theta_j)|
) >= rho(theta_i, theta_j).
```

The angles may be restricted to `[0, pi/2)`, since rotating a square by
`pi/2` gives the same square.

## Why this is exact

The open unit square centered at `P_i` with orientation `theta_i` is

```text
P_i + {s u(theta_i) + t v(theta_i) : |s| < 1/2, |t| < 1/2}.
```

For two open rectangles, the separating-axis theorem says that their interiors
are disjoint exactly when one of the four side-normal axes separates them.
For the pair with orientations `theta_i, theta_j`, those four axes are

```text
u(theta_i), v(theta_i), u(theta_j), v(theta_j).
```

Along one of the axes of the `i`-th square, the `i`-th square has half-width
`1/2`.  The `j`-th square has half-width

```text
(|cos(theta_i - theta_j)| + |sin(theta_i - theta_j)|) / 2
```

along the same axis.  Their projected open intervals are therefore disjoint
exactly when the center projection along that axis is at least `rho`.
The same formula holds for the axes of the `j`-th square.  Applying this to
all three pairs gives the test above.  Conversely, if the displayed inequality
holds for each pair, the corresponding axes separate all three pairs of square
interiors.

## Immediate consequences

Every realizable triple has

```text
min(a,b,c) >= 1.
```

Indeed `rho >= 1`, while every projection of a side vector has absolute value
at most the side length.

The center-area lemma in the book gives another necessary condition: if the
triangle with side lengths `a,b,c` is non-obtuse, then its area must be at
least `1/2`.

These two metric conditions are not a complete characterization by themselves.
Exact unit contacts impose orientation compatibility.  If `|P_i - P_j| = 1`,
then the displayed test can hold only with

```text
rho(theta_i, theta_j) = 1
```

and the center-difference direction equal to one of the common square axes.
Thus two unit-distance contacts incident to the same center must use either
the same axis line or the perpendicular axis line.  In side-length terms, if
two of `a,b,c` are equal to `1`, then the third side must be either `sqrt(2)`
or `2`.  The value `sqrt(2)` is the right-angle contact case, and `2` is the
degenerate straight-chain contact case.

## Common-orientation sufficient test

A useful sufficient subtest is obtained by requiring

```text
theta_1 = theta_2 = theta_3 = theta.
```

Then `rho = 1`, and the exact test reduces to

```text
max(|(P_j - P_i) dot u(theta)|, |(P_j - P_i) dot v(theta)|) >= 1
```

for all three sides.  Equivalently, after one rotation of the center triangle,
every side vector has horizontal or vertical projection at least `1`; three
axis-parallel unit squares in that rotated coordinate frame then work.

This common-orientation test is often the simplest way to build examples, but
the separating-axis criterion above is the full characterization for arbitrary
independent orientations.
