# Three center distances

This note records exact necessary-and-sufficient tests for three prescribed
center distances.  The book chapter gives the sharper owner-interval
formulation: each side chooses which endpoint square supplies the separating
axis, giving six transitive two-frame arc-intersection tests and two cyclic
three-frame interval tests.  The normalized threshold `Lambda(T)` and the
max-min functional `Phi` below are compact equivalent packages of the same
separating-axis conditions, not the preferred way to state the answer.

Throughout, a unit square has side length `1` and boundary contact is allowed.
Write the three desired distances as

```text
a = |P_2 - P_3|,   b = |P_1 - P_3|,   c = |P_1 - P_2|.
```

In short:

```text
a,b,c are realizable
  iff they satisfy the triangle inequalities and max(a,b,c) >= Lambda(T),
```

where `T` is the labelled triangle shape obtained by normalizing the side
lengths by `max(a,b,c)`, and `Lambda(T)` is the eight-pattern threshold defined
below.  The rest of the note derives this threshold from the separating-axis
theorem and records useful closed-form branches.

## The exact characterization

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

It is slightly cleaner to regard a square orientation as a point of the circle
`R / (pi/2) Z`, since the two perpendicular side-axis lines are unchanged by
adding `pi/2`.  For two unoriented axis frames, define

```text
dist_4(phi, psi) = min_{k in Z} |phi - psi - k*pi/2| in [0, pi/4],
W(t) = cos t + sin t.
```

If the side `P_i P_j` has direction angle `alpha_ij` and length `d_ij`, set

```text
delta_i = dist_4(theta_i, alpha_ij),
delta_j = dist_4(theta_j, alpha_ij),
eta_ij  = dist_4(theta_i, theta_j).
```

For each pair put

```text
M_ij(theta_1, theta_2, theta_3)
  = d_ij * max(cos(delta_i), cos(delta_j))
      - (1 + W(eta_ij)) / 2.
```

Define

```text
Phi(a,b,c)
  = max over theta_1,theta_2,theta_3 in [0,pi/2)
      min(M_12, M_13, M_23).
```

Then `a,b,c` are the pairwise center distances of three pairwise
interior-disjoint unit squares if and only if the triangle inequalities hold
and

```text
Phi(a,b,c) >= 0.
```

Equivalently, there are angles `theta_1, theta_2, theta_3` such that, for each
pair `i < j`,

```text
d_ij * max(cos(delta_i), cos(delta_j)) >= (1 + W(eta_ij)) / 2.
```

The angles may be restricted to `[0, pi/2)`, since rotating a square by `pi/2`
gives the same square.  This formulation involves only the prescribed side
lengths and three compact angular variables; no square vertices or placement
variables remain.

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
exactly when the center projection along that axis is at least
`(1 + W(eta_ij)) / 2`.  Taking the better of the nearest axis of the
`i`-th square and the nearest axis of the `j`-th square gives the displayed
maximum.  Applying this to all three pairs gives the test above.  Conversely,
if the displayed inequality holds for each pair, the corresponding axes
separate all three pairs of square interiors.

## Axis-ownership form

The maximum in the exact test can be opened into a finite union.  For each
side `ij`, choose an owner `o_ij` from `{i,j}`; this means that the separating
axis for this pair is supplied by the square at the owner endpoint.  The eight
owner assignments give an exact disjunction.

For a directed side `i -> j`, write

```text
d = |P_j - P_i|,        alpha = direction angle of P_j - P_i,
delta = dist_4(theta_i, alpha),        eta = dist_4(theta_i, theta_j).
```

The directed-side constraint is

```text
d cos(delta) >= (1 + W(eta)) / 2.             (1)
```

Equivalently, first `delta <= arccos(1/d)` is necessary.  Once that holds, put

```text
R = 2 d cos(delta) - 1.
```

Since `W(eta) = cos eta + sin eta` is increasing for
`0 <= eta <= pi/4`, condition (1) is the interval constraint

```text
eta <= tau(R),
```

where

```text
tau(R) =
  0                                      if R <= 1,
  pi/4 - arccos(R / sqrt(2))             if 1 <= R <= sqrt(2),
  pi/4                                  if R >= sqrt(2).
```

Thus a fixed owner assignment is feasible exactly when there are frame angles
`theta_1,theta_2,theta_3` such that every directed side `i -> j` satisfies

```text
dist_4(theta_i, alpha_ij) <= arccos(1 / d_ij),
dist_4(theta_i, theta_j)
  <= tau(2 d_ij cos(dist_4(theta_i, alpha_ij)) - 1).
```

This form is often better for hand analysis: an outgoing side constrains the
owner frame to lie near the side direction, and then constrains the non-owner
frame to lie in an explicit interval around the owner frame.  For example, in
the owner pattern

```text
1 -> 2,        1 -> 3,        3 -> 2,
```

the variable `theta_2` only has to lie in the intersection of the two intervals
imposed by `1 -> 2` and `3 -> 2`; the remaining work is a two-frame problem in
`theta_1` and `theta_3`.

## Shape-threshold characterization

The preceding test is homogeneous in the center distances.  This gives a
distance-only way to package the answer.

Let `T` be the labelled triangle shape with vertices `P_1,P_2,P_3` and
normalized side lengths

```text
s_12 = c / m,        s_13 = b / m,        s_23 = a / m,
m = max(a,b,c).
```

Use the corresponding normalized side directions `alpha_ij`.  For an owner
assignment `O`, define its scale cost by

```text
Lambda_O(T)
  = inf over theta_1,theta_2,theta_3 in R/(pi/2)Z of
      max over directed sides i -> j in O
        (1 + W(dist_4(theta_i, theta_j)))
        / (2 s_ij cos(dist_4(theta_i, alpha_ij))).
```

Terms with `cos(dist_4(theta_i, alpha_ij)) = 0` are interpreted as `+infty`,
though this cannot occur for a minimizing frame because `dist_4 <= pi/4`.
Finally put

```text
Lambda(T) = min_O Lambda_O(T),
```

where `O` runs over the eight owner assignments.

Then the original side lengths `a,b,c` are realizable exactly when

```text
a,b,c satisfy the triangle inequalities,        and        m >= Lambda(T).
```

Indeed, after scaling the normalized triangle by `m`, the directed-side
inequality for `i -> j` is

```text
m s_ij cos(dist_4(theta_i, alpha_ij))
  >= (1 + W(dist_4(theta_i, theta_j))) / 2,
```

which is equivalent to saying that `m` is at least the corresponding term in
the maximum above.  Taking the maximum over the three directed sides gives the
scale needed for one owner assignment, and taking the minimum over owner
assignments gives the least scale for the shape.

This threshold form is not a new approximation: it is exactly equivalent to
the separating-axis theorem.  Its advantage is that all dependence on the
absolute size of the triangle has been isolated in the single inequality
`m >= Lambda(T)`.

The helper script

```text
scripts/three_center_distance_threshold.py a b c
```

numerically evaluates this eight-pattern threshold for concrete side lengths.
It is only a research aid; the characterization above is the mathematical
statement.

There are only two owner-pattern types to analyze.

* A transitive pattern has a source, a middle vertex, and a sink.  Up to
  relabelling it is

  ```text
  1 -> 2,        1 -> 3,        3 -> 2.
  ```

  The source frame `theta_1` owns the two sides adjacent to `P_1`; the middle
  frame `theta_3` owns the side to the sink; the sink frame `theta_2` only
  appears through the two relative-frame terms.

* A cyclic pattern has every vertex owning one outgoing side.  Up to reversing
  the cycle it is

  ```text
  1 -> 2,        2 -> 3,        3 -> 1.
  ```

The full threshold is therefore the minimum of six labelled transitive costs
and two labelled cyclic costs.  In a transitive pattern, fixing the source and
middle frames turns the sink-frame condition into an intersection of two
explicit intervals in `R/(pi/2)Z`.  Thus each transitive cost can be checked by
a two-frame minimization plus a one-dimensional interval-intersection test.
The cyclic patterns keep all three frames coupled around the cycle.

Here is the transitive reduction explicitly.  Consider

```text
p -> q,        p -> r,        r -> q,
```

so `p` is the source, `q` the sink, and `r` the middle vertex.  Fix a proposed
scale `lambda` and frame angles `theta_p, theta_r`.  Put

```text
D_pr = dist_4(theta_p, theta_r),
delta_pr = dist_4(theta_p, alpha_pr),
delta_pq = dist_4(theta_p, alpha_pq),
delta_rq = dist_4(theta_r, alpha_rq).
```

The owned side `p -> r` is feasible at scale `lambda` exactly when

```text
(1 + W(D_pr)) / (2 s_pr cos(delta_pr)) <= lambda.        (2)
```

The two remaining directed sides constrain the sink frame `theta_q` to lie in
two intervals:

```text
dist_4(theta_q, theta_p)
  <= tau(2 lambda s_pq cos(delta_pq) - 1),
dist_4(theta_q, theta_r)
  <= tau(2 lambda s_rq cos(delta_rq) - 1).
```

Because the frame space is the circle of circumference `pi/2` and both radii
are at most `pi/4`, these two intervals intersect if and only if

```text
D_pr
  <= tau(2 lambda s_pq cos(delta_pq) - 1)
   + tau(2 lambda s_rq cos(delta_rq) - 1).              (3)
```

Thus this transitive owner pattern works at scale `lambda` if and only if
there exist two frame angles `theta_p,theta_r` satisfying (2) and (3).  This is
equivalent to the original three-frame condition for the pattern, but removes
the sink frame entirely.

Numerical checks have not found a triangle shape for which a cyclic owner
pattern gives a smaller threshold than the best transitive pattern.  This
suggests the following possible next reduction:

```text
Lambda(T) = minimum over the six transitive owner patterns only.
```

This is not used as a theorem here.  Proving it would collapse the remaining
exact characterization to six two-frame interval-intersection tests.

One elementary case of this reduction is immediate.  Suppose a cyclic pattern
is feasible with frame angles `theta_1,theta_2,theta_3`, and consider one
directed side `i -> j`.  If

```text
dist_4(theta_j, alpha_ij) <= dist_4(theta_i, alpha_ij),
```

then reversing this one side gives a transitive pattern with no larger cost,
using the same three frame angles.  The numerator

```text
1 + W(dist_4(theta_i, theta_j))
```

is unchanged by reversal, while the denominator

```text
2 s_ij cos(dist_4(theta_owner, alpha_ij))
```

does not decrease because `cos` is decreasing on `[0,pi/4]`.  Therefore any
cyclic pattern that is genuinely better than all transitive patterns would
have to satisfy the strict three-edge condition that, around the directed
cycle, each owner frame is closer to its outgoing side direction than the
target frame is.  The sampled cyclic optima found so far fail this strict
condition by a tie, which explains the observed transitive equality in those
cases.

## Immediate consequences

Every realizable triple has

```text
min(a,b,c) >= 1.
```

Indeed `(1 + W(eta_ij)) / 2 >= 1`, while every projection of a side vector has
absolute value at most the side length.

The center-area lemma in the book gives another necessary condition: if the
triangle with side lengths `a,b,c` is non-obtuse, then its area must be at
least `1/2`.

There is also a closed-form degenerate branch.  If the triangle inequalities
hold with equality, say after sorting

```text
d_3 = d_1 + d_2,
```

then the three centers are collinear.  Such a triple is realizable exactly when

```text
d_1 >= 1        and        d_2 >= 1.
```

Necessity is the center-distance lemma applied to adjacent collinear centers.
For sufficiency, put the three centers on one line in their sorted order and
use a common square orientation with one side-axis parallel to that line.
Adjacent open unit squares are disjoint because the adjacent center gaps are at
least `1`, and the endpoint squares are then automatically disjoint.

These two metric conditions are not a complete characterization by themselves.
Exact unit contacts impose orientation compatibility.  If `|P_i - P_j| = 1`,
then the displayed test can hold only with

```text
W(eta_ij) = 1
```

and the center-difference direction equal to one of the common square axes.
Thus two unit-distance contacts incident to the same center must use either
the same axis line or the perpendicular axis line.  In side-length terms, if
two of `a,b,c` are equal to `1`, then the third side must be either `sqrt(2)`
or `2`.  The value `sqrt(2)` is the right-angle contact case, and `2` is the
degenerate straight-chain contact case.

With exactly one unit side the exact test drops to one angle.  Suppose, after
relabelling, that

```text
|P_1 - P_2| = 1,        |P_1 - P_3| = x,        |P_2 - P_3| = y.
```

Put

```text
P_1 = (0,0),        P_2 = (1,0),
P_3 = (u,v),        u = (x^2 + 1 - y^2) / 2,
v = sqrt(x^2 - u^2) >= 0.
```

The unit contact forces the first two square frames to have the line `P_1P_2`
as one of their common side-axis lines.  Thus, after rotating the whole
configuration, the first two square frames are the standard horizontal and
vertical frame.  If the third frame makes angle `theta` with the horizontal,
write

```text
H(theta) = (1 + cos theta + sin theta) / 2,
proj_theta(X,Y)
  = max(|X cos theta + Y sin theta|,
        |-X sin theta + Y cos theta|).
```

Then the one-contact triple is realizable exactly when there is
`0 <= theta <= pi/4` such that

```text
max(|u|, |v|, proj_theta(u,v)) >= H(theta),
max(|u - 1|, |v|, proj_theta(u - 1,v)) >= H(theta).
```

This is just the separating-axis test with the first two frames fixed by the
unit contact.  It is often sharper than applying the general three-frame
threshold, because all orientation freedom except the third frame has been
removed.

For the symmetric one-contact family this becomes a closed-form threshold.  If
the side lengths are

```text
1,        s,        s,
```

then the centers may be placed at

```text
(0,0),        (1,0),        (1/2, v),
v = sqrt(s^2 - 1/4).
```

The triple is realizable exactly when

```text
v >= 1,        equivalently        s >= sqrt(5) / 2.
```

Sufficiency is given by three axis-parallel squares: the third center is at
vertical distance at least `1` from the two touching bottom centers.  For
necessity, apply the one-angle criterion above.  If `v < 1`, then the fixed
horizontal/vertical frame does not separate the third square from either of
the two contact squares.  The third frame has one axis tilted by
`theta in [0,pi/4]`; checking the two possible third-frame projections against
the two symmetric vectors `(1/2,v)` and `(-1/2,v)` gives the pair of lower
bounds

```text
v >= (1 + sin theta) / (2 sin theta),
v >= (1 + cos theta) / (2 cos theta)
```

in the only branch where those tilted projections can separate both pairs.
The second bound is already at least `1`, and the remaining projection
branches give still stronger bounds.  Hence `v < 1` is impossible.

## Common-orientation sufficient test, not a characterization

A useful sufficient subtest is obtained by requiring

```text
theta_1 = theta_2 = theta_3 = theta.
```

Then `eta_ij = 0` for every pair, so `(1 + W(eta_ij)) / 2 = 1`, and the exact
test reduces to

```text
max(|(P_j - P_i) dot u(theta)|, |(P_j - P_i) dot v(theta)|) >= 1
```

for all three sides.  Equivalently, after one rotation of the center triangle,
every side vector has horizontal or vertical projection at least `1`; three
axis-parallel unit squares in that rotated coordinate frame then work.

This common-orientation test is often the simplest way to build examples, but
it is not necessary.  Independent rotations can do better.  For example,
numerical optimization of the separating-axis criterion finds feasible
independent orientations for an equilateral triangle of side `1.2`, while a
common orientation for an equilateral triangle would require side at least
`sqrt(2)`.

A useful closed-form corollary is the large-distance branch:

```text
min(a,b,c) >= sqrt(2)      implies realizability.
```

Indeed, for any side direction and any fixed square frame, the larger of the
two absolute projections onto the frame axes is at least the side length divided
by `sqrt(2)`.  If every side has length at least `sqrt(2)`, then every side has
horizontal or vertical projection at least `1` in that same frame, so the
common-orientation construction applies.

## Equilateral calibration

The equilateral family is a useful calibration case for proposed
side-length-only criteria.  Let the centers be

```text
P_1 = (0,0),       P_2 = (L,0),       P_3 = (L/2, sqrt(3)L/2).
```

The center-distance and center-area necessary conditions only give

```text
L >= 1,        sqrt(3)L^2/4 >= 1/2,
```

so the center-area threshold is

```text
L >= sqrt(2/sqrt(3)) = 1.074...
```

These inequalities do not by themselves provide compatible square
orientations.  The exact-contact case `L = 1` is impossible by the unit-contact
grid proposition in `continuity-work/tex`, but it is below the center-area
threshold.  Numerical optimization of `Phi` suggests a genuine equilateral gap
above the center-area threshold; that numerical observation is not used here as
a theorem.

A symmetric separating-axis branch gives feasible equilateral configurations
once

```text
L >= (1 + cos t + sin t) / (2 sin(pi/3 + t))
```

for some `0 <= t <= pi/6`, with the remaining third-pair inequality

```text
L cos t >= (1 + cos(2t) + sin(2t)) / 2.
```

The first expression is minimized at

```text
t_0 = arccos((sqrt(3) - 1)/2) - pi/3 = 0.14886...
```

and gives

```text
L_0 = (sqrt(3) + 1 + sqrt(2 sqrt(3))) / 4 = 1.14831...
```

To see the displayed value, write `u = pi/3 + t`.  The derivative vanishes
when

```text
cos u = (sqrt(3) - 1) / 2.
```

At this point `sin u = sqrt(sqrt(3) / 2)`, and substituting into the preceding
fraction gives the expression for `L_0`.  The third-pair inequality is slack
at `t_0`.  This supplies a concrete construction well below the
common-orientation threshold `sqrt(2) = 1.414...`, and also shows that the true
compatibility obstruction is not captured by the center-area lemma alone.

This calculation is only a calibration branch, not a proof that the displayed
number is the global equilateral threshold.  A global proof would have to rule
out all other separating-axis ownership patterns in the owner-interval test.

## Closed-form simplifications

The threshold characterization above is exact, but it is still a finite
optimization over frame angles.  The owner-interval formulation in the book is
the cleaner exact test: it exposes the eight separating-axis ownership
certificates and eliminates the sink frame in every transitive pattern.  The
material currently in the repository gives several closed-form branches and
strong necessary conditions, including the center-distance lemma, the
center-area lemma in the non-obtuse case, and exact-contact compatibility.
These do not simplify to a known single closed-form inequality in `a,b,c`
alone.
