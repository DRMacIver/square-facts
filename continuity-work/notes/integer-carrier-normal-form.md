# Integer carrier normal form and failed promotions

This note records the durable output of the July 2026 carrier investigation.
The carrier reduction itself is a theorem and has been promoted to the book.
The local and capacity arguments after it are counterexamples to proof
strategies, not counterexamples to continuity.

## Durable reduction

Suppose a discontinuity produces an inactive width minimizer with center
spans `A > 0` and `B < Y`.  For an arbitrarily small lower-triangular map

```text
L = [[1, 0], [r, s]],       r != 0,       s > 1 + |r|,
```

every horizontal center coordinate is unchanged.  A centered unit square can
be put in every transformed old square.  The inscription is strict unless the
old square has a horizontal side axis; a horizontal old square instead carries
the centered axis-parallel unit square, tight only against the two horizontal
facets.  For diagonal frames the strictness is second order in the shear: with
`p = 1/s` and `q = r/s`, the two equalized support sums are

```text
p / sqrt(p^2 + q^2) < 1.
```

Choosing the map close enough to the identity keeps the new vertical center
span below `Y`.  Every surviving contact is between two axis-parallel output
squares and has horizontal center difference exactly `1`.  A global width
minimizer must have a contact component meeting both exposed vertical sides;
otherwise its contact components can be translated inward.  A path across
that component changes the x-coordinate by integer steps, so `A` is an
integer.

Thus every possible discontinuity of `T_k` is at a positive integer width
(and, using the proved continuity on `[0,1]`, at an integer at least `2`).

## Why a local component squeeze is false

After a slightly stronger vertical separation, the following six
axis-parallel squares have only vertical-side contacts and form a strict local
minimum of horizontal center span:

```text
A = (0, 1111/800)       B = (1, 1111/800)
C = (2,  909/800)       D = (2, 1717/800)
E = (3, 1010/800)       F = (3, 2020/800).
```

The contacts are

```text
AB, BC, BD, CE, DE, DF,
```

with vertical offsets, oriented from left to right,

```text
0, -101/400, 303/400, 101/800, -707/800, 303/800.
```

For a contact `i -> j` of offset `q`, put `d = 1 - |q|`.  If `X_i` is the
horizontal center velocity and `omega_i` the angular velocity, both endpoint
branches of the contact give the necessary tangent inequalities

```text
L_ij^sigma = X_j - X_i
  + (q + sigma*d) omega_i / 2
  + (q - sigma*d) omega_j / 2 >= 0,       sigma in {-1,+1}.
```

Normalize `X_A = 0`.  The right-exposure inequalities are `-X_E >= 0` and
`-X_F >= 0`.  A strictly positive exact Farkas combination is obtained from
the following weights (the two entries on each contact are the `-` and `+`
branches):

```text
AB: 1/2,             1/2
BC: 35179/71760,     433/23920
BD: 499/23280,       3649/7760
CE: 35179/83880,     373/4194
DE: 1/6,             9/40
DF: 97/4970,         40/497
E exposure: 9/10
F exposure: 1/10.
```

The weighted sum is identically zero after the normalization.  Since every
weight is positive, every branch form must vanish.  Subtracting the paired
forms makes all angular velocities equal; the two exposed heights then force
the common angular velocity to vanish, after which all horizontal velocities
vanish.  Dividing a hypothetical sequence of narrower configurations by its
largest displacement gives the same tangent system, so the infinitesimal
certificate upgrades to genuine local width rigidity.

This component is not globally optimal: it has six squares in width `3` and
height less than `2`, while a tilted subset of the `3 x 2` center grid is
globally narrower under the same relaxed height cap.  Its role is to disprove
the claim that every pure-axis spanning component admits an arbitrarily small
squeeze.

## Why grid capacity does not promote the reduction

A stronger proposed lemma said that a tangent-rigid spanning axis component
would force the *whole* packing to obey integer-grid capacity.  The following
exact family disproves it.

Take `epsilon = 1/100`, `d = 1/50`, and, for columns `n = 0,1,2,3`, put

```text
l_n = 0  (n even),       l_n = d  (n odd),
```

with two axis-parallel square centers in column `n` at heights

```text
l_n,       l_n + 1 + epsilon.
```

Across every adjacent pair of columns the low-low and high-high squares
contact, together with the one cross contact whose vertical offset has
absolute value `1 + epsilon - d = 0.99`.  All endpoint contact inequalities
and all four left/right exposure inequalities admit a strictly positive exact
rational equilibrium.  In interface order, list the low-low, high-high, and
cross edges, and on each edge list its `-` and `+` endpoint-form weights.  One
normalized exact certificate is

```text
interface 0:
  LL     2475/39592,      297/4949
  HH     2575/119988,     5047/79992
  cross  2575/119988,     2575/119988

interface 1:
  LL     5047/79992,      2575/119988
  HH     2575/119988,     5047/79992
  cross  4853/119988,     4853/119988

interface 2:
  LL     5047/79992,      2575/119988
  HH     297/4949,        2475/39592
  cross  2575/119988,     2575/119988

left/right exposure pairs (low-low, low-high, high-low, high-high):
  24253/239976, 2575/119988, 3169/119988, 24253/239976.
```

Here an exposure form is `X_left - X_right >= 0`.  The displayed positive
weights sum to `1`, and their weighted row sum is identically zero.  As in the
six-square calculation, paired endpoint
forms force one common angular velocity, and the four exposure equalities
force it and every relative horizontal velocity to be zero.  Hence this
eight-square ladder is tangent-rigid.

Now put five squares of common angle `pi/4` above the ladder, with centers

```text
(j/sqrt(2), H + (j mod 2)/sqrt(2)),       j = 0,...,4,
H = 1 + epsilon + d + 1/2 + 1/sqrt(2) + eta,
```

where `eta > 0` is small.  Consecutive upper squares differ by alternating
side-axis vectors.  They have positive vertical clearance `eta` from the
axis ladder.  The total center spans are

```text
width  = 3,
height = 3/2 + sqrt(2) + epsilon + d + eta < 3
```

whenever `eta < 3/2 - sqrt(2) - epsilon - d`.  There are `13` squares, but

```text
(3 + 1) (floor(height) + 1) = 12.
```

So even a tangent-rigid spanning carrier component does not impose grid
capacity on the positively separated squares around it.  This packing is
again not a jump witness.  Indeed, replace the rigid ladder by the tilted
`4 x 2` grid with parameter `c < 1`.  Its center spans are

```text
3c,       G(c) = 1/c + 3 sqrt(1-c^2),
```

and `G(c) -> 1` as `c -> 1`.  Keep the five-square zigzag stacked above it at
physical clearance `eta`.  For `c` sufficiently close to `1`, its total spans
are

```text
max(3c, 2 sqrt(2)) < 3,
G(c) + 1/2 + sqrt(2) + eta
  < 1 + epsilon + d + 1/2 + sqrt(2) + eta.
```

Thus an explicit different construction family is both narrower and shorter.
(The persisted tiled-corner construction at `R_(2.99,2.70)` gives another
global replacement.)  The example only shows that the necessary replacement
can be genuinely global and can change construction families.

## Remaining target

### Exact shelf arithmetic

Suppose a jump occurs at the integer width `q`, and write

```text
b = T_k(q),   c = T_k(q-),   r = floor(b).
```

Then there is a unique `s` with

```text
k = (q + 1)(r + 1) + s,   1 <= s <= q,
r + s/(q + 1) <= b < c <= r + 1.
```

The lower count inequality is the grid-capacity no-jump criterion.  The
upper count and the lower bound on `b` are the center bound.  For the upper
bound on `c`, tilt a `k`-point subset of the
`(q + 1) x (r + 2)` integer grid and let the tilt tend to zero.

This has two useful carrier consequences.  Under a shelf cap below `c`, the
union of the spanning axis contact components contains at most `r + 1`
squares in each of its `q + 1` integer columns, hence at most `k - s`
squares in total.  At least the `s` arithmetic-excess squares therefore lie
outside every spanning contact component.

A full carrier column is stronger than a mere count.  If it contains
`r + 1` axis squares at heights `y_0 < ... < y_r` inside a center interval of
height less than `r + 1`, then

```text
y_0 < 1,   H - y_r < 1,   y_(i+1) - y_i < 2.
```

Every other unit square contains its radius-`1/2` incircle.  Throughout the
unit Voronoi slab of the full column, every possible center is at distance
less than `1/2` from one of the column's axis squares.  No outside square can
therefore have its center in that slab.  If

```text
d_j = (r + 1) - n_j
```

is the missing-slot count of carrier column `j`, all outside centers belong
to deficient columns and their total number is exactly

```text
sum_j d_j + s.
```

There is also a sharp per-column factor-two bound.  If `e_j` outside
centers are assigned to column `j`, then

```text
e_j <= 2 d_j.
```

Indeed, carrier heights in that column are pairwise `1`-separated, and the
incircle argument makes every carrier/outside pair vertically
`1`-separated.  If the assigned outside heights are
`b_1 <= ... <= b_e`, exactness of `T_3(1) = 1` gives
`b_(i+2) - b_i >= 1`: otherwise three of those squares would fit in center
width at most `1` and center height below `1`.  The carrier heights together
with `b_1,b_3,...` are therefore pairwise `1`-separated.  In height below
`r + 1` this forces `ceil(e_j/2) <= d_j`, proving the bound.  Summing it
against `sum_j e_j = sum_j d_j + s` yields the useful global deficit bound

```text
D := sum_j d_j >= s.
```

Alternating the outsiders also localizes that deficit away from the two
boundary columns.  Partition the global height interval into half-open floor
bands of height less than `1`.  In a band cell without a carrier center, let
`P`, `S`, and `E` mean that both alternating colors, one color, or neither
color occurs.  If `p,o,z` are their total counts, then

```text
D = p + o + z,
D + s = 2p + o,
o + 2z = D - s.
```

In one floor band, a split `P`-run starting at a boundary cannot terminate at
a carrier cell.  If its two horizontal coordinates in column `j` are
`a_j <= b_j`, exactness of `T_3(1)=1` gives
`a_(j+1) > a_j + 1`; a carrier at the first nonsplit column gives the
opposite terminal inequality.  Thus the run ends at an `S`- or `E`-cell.
Charge it one token there.  A left and a right run cannot use the same
`S`-cell, because their terminal triples put its center strictly on opposite
sides of the column center; an `E`-cell has two tokens.  Boundary `S/E` cells
charge themselves, and an all-`P` row would force a center past the opposite
edge.  Summing this injection over the floor bands gives the stronger bound

```text
d_0 + d_q <= D - s,
sum_(j=1)^(q-1) d_j >= s.
```

The end half-slabs give a further local estimate.  Two assigned outside
centers there have horizontal gap at most `1/2`, so their incircles force
vertical gap at least `u = sqrt(3)/2`.  With `n = r + 1 - d` carrier heights,
all carrier/carrier and carrier/outside gaps are at least `1`.  Ordering the
two types therefore gives total span at least `n + (e-1)u`.  Since the actual
height is below `r + 1`,

```text
e_endpoint <= ceil(2 d_endpoint / sqrt(3)).
```

The equality case has an exact rank-layer normal form.  Write the global
height as `H = r + t`, `0 < t < 1`, and color the sorted outside centers in
each slab alternately red and blue.  Each of

```text
carrier + red,   carrier + blue
```

is columnwise vertically `1`-separated.  Across all columns their two unused
capacities sum to `D - s`.  Hence, when `D = s`, both virtual layers are full
in every column, `e_j = 2 d_j`, and every point of vertical rank `i` lies in
the band `[i,i+t]`.  A carrier point has the same rank in both layers, so each
missing carrier rank contains one red and one blue outside center.  The two
centers in such a split cell have vertical difference at most `t`; their
incircles therefore force horizontal separation at least

```text
sqrt(1 - t^2).
```

In the sharp case, the boundary-token bound makes both boundary carrier
columns full.
Every one of their `r + 1` carrier squares must contact the adjacent column,
and one adjacent square can contact at most two of them.  Hence

```text
n_1, n_(q-1) >= ceil((r + 1)/2),
d_1, d_(q-1) <= floor((r + 1)/2).
```

Together with `sum_(j=1)^(q-1) d_j = s`, this excludes sharp maximal excess
for `(q,r)=(3,2)` as well as for every `r=1` case.  At width `q = 2`, the
sharp maximal-excess case `s = 2` is in fact impossible for every `r`.

Indeed, `D = s = 2` forces

```text
d_0 = d_2 = 0,   d_1 = 2,   e_1 = 4.
```

Thus the two endpoint columns are full, the middle carrier column has
`r - 1` centers, and all four outside centers lie in its unit slab.  Color
those four centers alternately red and blue by height.  Both virtual middle
columns have `r + 1` vertically `1`-separated points, as do the two endpoint
columns.  If `H = r + t`, `0 <= t < 1`, every rank-`i` point therefore lies
in `[i,i+t]`.  A middle carrier has the same rank in both virtual columns,
since two distinct rank bands are disjoint.  The middle rank word consequently
has exactly two `P` ranks, each containing one red and one blue outside
center, and `r - 1` `C` ranks containing carrier centers.

Fix a `P` rank.  Its two outside centers and the two endpoint carrier centers
have vertical span at most `t < 1`.  Exactness of `T_3(1) = 1` makes the two
outside centers straddle `x = 1`.  Write their distances from the nearer
endpoints as `d_L,d_R in [1/2,1]`, and put

```text
h = 2 - d_L - d_R,
eta = sqrt(1 - h^2),
F(d) = 1/2 + sqrt(d (1 - d)).
```

Their incircles give vertical separation at least `eta`.  If both endpoint
carriers contact the same neighbouring middle `C`, the two outside centers
lie on the other side of both endpoint carriers.  The short-gap bound then
gives

```text
t >= min(F(d_L), F(d_R)) + eta >= 1.
```

For the last inequality, put `p = 1-d_L`, `q = 1-d_R`, and
`m = min(p,q)`, so `h = p+q`.  If `h <= 1/2`, then `eta >= 1/2`.  If
`h >= 1/2`, then `m >= h-1/2`,
`sqrt(m(1-m)) >= h-1/2`, and `eta >= 1-h`.  Either way the displayed lower
bound is at least `1`, contradicting `t < 1`.

Carrier contacts join only equal or adjacent ranks: ranks two apart have
vertical separation at least `2-t > 1`, and the strict carrier normal form
has no same-column contacts.  Hence a `P` rank at an endpoint of the rank word
has a unique possible neighbouring `C`, and two consecutive `P` ranks give
one of them a unique neighbour.  Both situations have just been excluded.
The only remaining pattern has two isolated holes `C-P-C`.

At one isolated hole, let `c^-` and `c^+` be the offsets in `[0,t]` of its
lower and upper middle carrier centers.  Middle-slab separation forces both
outside offsets into `[c^-,c^+]`; in particular

```text
Delta = c^+ - c^- >= eta.
```

The endpoint carriers cannot both use the lower `C` or both use the upper
`C`, by the same-side argument.  They must cross: one uses the lower `C` and
the other the upper one.  If `Pphase` is their signed offset difference, the
two short-gap inequalities give, after choosing the sign of `Pphase`,

```text
Delta + |Pphase| >= F(d_L) + F(d_R).
```

The second scalar estimate is

```text
F(d_L) + F(d_R) + eta >= 2.
```

Equivalently, for `p,q in [0,1/2]` and `h=p+q`,

```text
sqrt(p(1-p)) + sqrt(q(1-q)) + sqrt(1-h^2) >= 1.
```

For fixed `h`, the first two terms form a concave function of `p`, so their
minimum is at an endpoint.  For `h <= 1/2` the result reduces, after
squaring, to `sqrt(h(1-h)) >= h/2`.  For `h >= 1/2` it reduces to

```text
1/2 + sqrt((h-1/2)(3/2-h)) + sqrt(1-h^2) >= 1.
```

This is immediate up to `h = sqrt(3)/2`; above that, squaring reduces it to
`sqrt(1-h^2) >= 2(1-h)`, or `(5h-3)(h-1) <= 0`.

Adding the crossed and incircle inequalities now gives

```text
2 Delta + |Pphase| >= 2,
Delta >= 1 - t/2,
```

because `|Pphase| <= t`.  The two isolated holes give disjoint nonnegative
jumps in the middle-column offset sequence.  Consecutive `C` offsets between
them are nondecreasing, so their two `Delta` values sum to at most `t`.  On
the other hand they sum to at least `2-t`.  Hence `t >= 1`, the final
contradiction.  Thus no sharp `q = 2`, `s = 2` carrier exists, in any height
band.

The finite rank-array structure remains a promising global handle outside
this case, but the two virtual layers share all carrier squares, so they
cannot simply be deformed independently.

Hence some consecutive deficient run contains more outside centers than its
missing carrier slots.  This is a genuine localization of the arithmetic
excess, but not a charge of individual outside squares to slots.

The full-column exclusion has a strict metric form.  If the actual carrier
height is `H = r + t`, with `0 < t < 1`, then every height is within
`(1 + t)/2` of a center in a full column.  The radius-`1/2` rounded extension
of an axis square therefore excludes every outside center at horizontal
distance less than

```text
D(t) = (1 + sqrt(1 - t^2))/2.
```

Consequently, if `m` consecutive deficient columns lie between two full
columns, the outside centers assigned to that run have width at most

```text
m - sqrt(1 - t^2) < m.
```

Including the carrier squares in those `m` columns does not enlarge that
width.  If the run has `e` outside squares and `d` missing carrier slots, it
therefore gives an actual packing of

```text
m (r + 1) + (e - d)
```

squares in a strictly subintegral width.  In particular, an excess run has
at least `m (r + 1) + 1` squares there.  This is stronger than Voronoi-slab
assignment, but an arbitrary narrower replacement need not match the full
columns at its endpoints, so it does not by itself give a global splice.

The splice gap can be stated exactly.  Normalize a proposed replacement to
have centers `(x_i,y_i)` with `0 <= x_i <= w`, and let `theta_i` be its frame
angles.  Put

```text
gamma_i = (1 + |cos(theta_i)| + |sin(theta_i)|)/2,
L = max_i (gamma_i - x_i),
U = max_i (gamma_i + x_i).
```

If the enclosing full columns are at `x=0,m+1`, then

```text
L + U < m + 1                                             (splice guard)
```

is sufficient for a splice.  Indeed, choose a horizontal translate `a` with
`L<a<m+1-U`.  The horizontal projection of every replacement square is then
strictly separated from the horizontal projection of every axis square in
either full column.  Uniformly in the replacement frames, this guard follows
from

```text
w < m - sqrt(2).
```

More generally, if `Gamma=max_i gamma_i` and the collar width is
`W=m-sqrt(1-t^2)`, centering the replacement is guaranteed to work only after
the fixed width gain

```text
W-w > 2 Gamma - 1 - sqrt(1-t^2).
```

Ordinary continuity of the isolated threshold supplies an arbitrarily small
positive gain below `W`, not this fixed gain.  The rounded collar is a
necessary center-exclusion radius, not a sufficient body-clearance radius.

There is an exact counterconfiguration with precisely the count of a smallest
excess run.  Take

```text
m=2,       r=1,       t=24/25,
H=49/25,   D(t)=16/25,   W=43/25.
```

Put `w=17/10<W`.  In the rectangle `[0,w] x [0,H]`, place four axis squares
at the four corner centers and one square of angle `pi/4` at the center.  The
center-to-corner projection on the appropriate diagonal-square axis is

```text
183/(100 sqrt(2)) > (1+sqrt(2))/2;
```

the inequality is equivalent to `83>50 sqrt(2)`, and hence to `6889>5000`
after squaring.  Thus these five squares form a packing, and

```text
5 = m(r+1)+1.
```

Now put the two enclosing full carrier columns at `x=0,3`, with axis centers
at heights `0,1`.  Centering the replacement gives side margins `13/20`,
which are strictly larger than the rounded collar `16/25`; its centers really
do fit in the collar interval.  Nevertheless no translate of the replacement
splices.  Its two horizontal side margins always sum to

```text
3-w = 13/10 < 2,
```

so one margin is strictly less than `1`.  The replacement already uses the
whole height `H`, hence has no vertical translation available.  On the close
side its lower axis corner is at the same height as the full-column square at
height zero, and the two axis squares overlap.  Thus even isolated continuity
for the exact localized count cannot finish the argument.  What is missing is
a boundary-ported continuity theorem producing a replacement with the splice
guard, or a relative deformation which preserves and opens the old boundary
trace.

Horizontal periodic amplification cannot amortize this boundary guard in the
third width-two band.  If `Nk` unit squares have center spans `A<Nq` and
`B<c`, their disjoint physical interiors lie in a rectangle of dimensions

```text
(A+sqrt(2)) x (B+sqrt(2)),
```

because every unit square has horizontal and vertical half-width at most
`sqrt(2)/2`.  Area therefore gives

```text
Nk <= (Nq+sqrt(2))(c+sqrt(2)).
```

If such amplifications existed for arbitrarily large `N`, division by `N`
would force `k<=q(c+sqrt(2))`.  But for `q=2`, `k=10`, and `c<3`,

```text
q(c+sqrt(2)) < 2(3+sqrt(2)) < 9 < 10.
```

Thus no same-height packing of `10N` squares in center width below `2N`
exists for all large `N`.  Finite center-span packings use the fixed physical
protrusion beyond their two side walls; that advantage is lost when the side
cost is amortized.  Periodic amplification is therefore not a substitute for
the missing boundary-compatible splice.

There is also an immediate scalar consequence.  A jump with threshold height
below `1` would have `r = 0`.  Every spanning component visits every integer
column, so all columns would be full; the full-column exclusion would then
leave no outside center, contradicting the required `s >= 1`.  Thus every
possible jump has threshold height at least `1`.

At width `q = 2`, the next whole height band is also excluded.  The reusable
geometric input is this: if an arbitrary square has positive clearance from
an axis square, their horizontal center gap lies in `[1/2,1]`, and the second
center is above the first, then the vertical gap is at least

```text
F(d) = 1/2 + sqrt(d (1 - d)).
```

This sharp sign-free bound follows by checking the coordinate axes and the
two axes of the rotated square; in particular it is always at least `1/2`.

A full middle carrier column then gives a sharp one-dimensional capacity
argument.  On either side, let `A` be the axis carrier centers in the boundary
column and `B` the outside centers in the outer half-slab.  The `A-A` gaps are
at least `1`, the `A-B` gaps at least `1`, the `B` gaps from the full middle
sequence at least `1/2`, and the `B-B` vertical gaps at least `sqrt(3)/2`.
Floor-counting the complementary intervals shows

```text
|A| + |B| <= r + 1.
```

Applying this on both sides would give outside count at most total carrier
deficit, contradicting the arithmetic excess.  Hence the middle column of a
width-two jump carrier is never full.

When `r = 1`, every column has capacity two.  The remaining carrier profiles
can be classified completely.  Singleton endpoint profiles squeeze by rigid
rotation; the only bracketed four-square tree has a strict leaf-opening
deformation; the `2-2-1` and `1-2-2` profiles have a forbidden full middle
column; and the `2-1-2` double star, together with the two required outside
squares, forces center height at least `2` by the short-gap separation bound.
The full `2-2-2` profile leaves no slab for an outside center.  Therefore a
jump at width `2` must have threshold height at least `2`; in particular the
candidate `k = 7,8` band is continuous there.

The interior-deficit bound has an all-width consequence in the second height
band.  For `r = 1`, every visited carrier column has `d_j <= 1`.  Maximal
excess `s = q` would require at least `q` deficit in the `q - 1` interior
columns, which is impossible.  Consequently

```text
r = 1 and s = q  (equivalently k = 3q + 2)
```

cannot be a jump for any `q >= 2`.  The width-two classification above also
excludes its remaining `s = 1` case.  Its bracketed four-square deformation
extends separately to any doubled endpoint followed by a singleton tail:
give the tail a common angular velocity, so its contact inequalities
telescopically reduce to one upper bound compatible with the only possible
leaf lower bound.

The third width-two height band now has one complete exclusion and one sharp
exclusion.  Write `H < 3` and partition the vertical interval into the three
floor rows.  For `s = 2`, so `k = 11`, the interior-deficit bound and the fact
that every carrier column is visited force `d_1 = 2`.  The middle column has a
single carrier center `M = (1,m)`.  Every spanning component contains `M`, so
the whole carrier is one component and every boundary carrier is a leaf of
`M`.  There are at most two leaves on either side.  The singleton profiles
`1-1-1`, `2-1-1`, and `1-1-2` squeeze by rotation or the bracketed-star
opening.  Thus a jump would have the double-star profile

```text
2-1-2,   (d_0,d_1,d_2) = (1,2,1),   D = 4,   E = 6.
```

Write the leaf heights as `a_L < m < b_L` and `a_R < m < b_R`; strict
same-column gaps give `b_j-a_j > 1`.  If a floor row has `p_i` split cells
and `z_i` empty cells, its actual population is `3 + p_i-z_i`.  Five centers
cannot lie in a width-two row of height below `1`: for five ordered
coordinates, the first, third, and fifth would have total horizontal span
strictly greater than `2`.  Hence `p_i-z_i <= 1`.  A four-center row has its
second center left of `1` and its third right of `1`, so it contains no
carrier at `x = 1`.  Since

```text
sum_i (p_i-z_i) = p-z = s = 2,
```

the row containing `M` has weight zero and the other two rows have weight
one.

Three elementary geometric observations finish the finite cell audit.

1. A deficient boundary `P`- or `S`-cell lies wholly below both leaves in
   that column or wholly above both.  A center between the leaves would have
   vertical distance strictly greater than `1` from each, by its positive
   clearance in the boundary half-slab, whereas the two leaves both contact
   `M` and have total span at most `2`.  A low deficient cell is therefore in
   row zero and forces the leaves into rows one and two; a high cell is the
   reflection.

2. A middle `P`-cell is in row zero when it lies below `M`, and in row two
   when it lies above.  Its two centers are on the same side of `M`, because
   both have vertical distance strictly greater than `1` from it.  The
   double-star estimate used in the `r = 1` proof gives

   ```text
   max(P) > a + 2
   ```

   for a pair above the star, where `a = min(a_L,a_R)`; reflection gives the
   lower version.

3. Put `tau = T_3(3/2) = sqrt(2)-3/4`.  A boundary singleton together with a
   middle `P` pair, or a boundary `P` pair together with a middle singleton,
   has horizontal span at most `3/2` and therefore vertical span at least
   `tau`.  Such a triple below and another above `M` would give

   ```text
   H >= 2 + 2 tau > 3.
   ```

There are four deficient cells.  The equations

```text
p + o + z = 4,   p-z = 2
```

leave exactly two cases.

* In case `A = (p,o,z) = (2,2,0)`, classify the two boundary deficient
  cells.  If they are `S,S`, the two middle cells are `P,P`.  The middle
  pairs occupy the bottom and top rows.  Boundary singletons on opposite
  sides give the two `tau` triples; on the same low side they force
  `a >= 1`, and the upper middle pair has `max(P) > a+2 >= 3`; reflect for
  the high side.  If the boundary types are `P,S`, the middle types are
  `S,P`.  The middle `S` shares the boundary-`P` excess row, because a
  four-center row cannot contain `M`.  Opposite sides again give the two
  `tau` triples.  On the same low side both boundary deficits occupy row
  zero: if `M` is in row two, the middle `P` is incorrectly in row one below
  it; if `M` is in row one, the middle `P` is above and the double-star bound
  reaches height at least `3`.  The `P,P` boundary case leaves `S,S` in the
  middle.  The two boundary pairs cannot share a row, so one is low and one
  high, forcing `M` into row one; each pair and its same-row middle singleton
  is one of the two `tau` triples.

* In case `B = (p,o,z) = (3,0,1)`, a neutral row containing `P+E` would also
  contain `M`; the boundary `P` pair and `M` would then put three centers in
  width and height both below `1`, impossible.  Hence the neutral row is
  `CCC`.  One excess row contains `2P+E`, the other the remaining `P`.
  Up to reflection the first word is `PEP` or `PPE`, and its boundary `P`
  makes it the bottom row.  The remaining `P` is the middle cell of the other
  excess row.  If `M` were in the top row, that pair would lie in row one
  below it, contrary to observation 2.  Thus `M` is in row one and the pair
  is in the top row.  In both `PEP` and `PPE`, the boundary deficits in the
  bottom row force both lower leaves into row one, so `a >= 1`; the upper
  middle pair again reaches height at least `3`.

This exhausts all cell states.  Therefore `k = 11` cannot produce a jump at
width `2` with threshold height below `3`, regardless of `D`.

For `s = 1`, so `k = 10`, the sharp branch `D = 1` is also impossible.
Here

```text
(d_0,d_1,d_2) = (0,1,0),   e_1 = 2,
```

and the equality array consists of two `CCC` ranks and one `CPC` rank `h`.
The following one-sided `CPC` cap will be reused.  Let the endpoint carrier
heights be `l,r`, and let the middle pair have ordered horizontal coordinates
`x_1 <= x_2`.  If both endpoints lie above both members of the pair, compare
the higher member with its nearer endpoint.  Its short horizontal distance
`d in [1/2,1]` gives a gap at least `F(d)`, while the pair's incircles give
gap

```text
eta = sqrt(1-(x_2-x_1)^2).
```

The scalar inequality already proved above,

```text
min(F(d_L),F(d_R)) + eta >= 1,
```

forces total row height at least `1`.  Reflection excludes both endpoints
below the pair.

If `h = 0`, let `c,d` be the middle carriers in ranks one and two.  Both
outside centers lie below `c-1`.  A boundary rank-zero carrier cannot contact
`d`, so it must contact `c` and has height at least `c-1`.  Both endpoints
are therefore above the pair, contradicting the one-sided cap.  The case
`h = 2` reflects this argument.

If `h = 1`, let the middle carriers be `c` in rank zero and `d` in rank two.
Positive clearance in the middle slab puts every outside height strictly
between `c+1` and `d-1`, so `d-c > 2`.  If the carrier is connected, its
contact graph is bipartite with middle part `{c,d}`; a simple path between
them is `c-leaf-d`, forcing `d-c <= 2`.  If there are two components, each
contains one middle carrier and spans.  Giving one rank-one boundary leaf to
each produces two independently squeezable `2-1-1`/`1-1-2` bracketed stars.
Giving both leaves to one component produces a `2-1-2` double star and a
`1-1-1` path.  If the star is centered at `c`, the middle pair is above it
and the double-star estimate forces it out of rank one; if centered at `d`,
reflection does the same.  Thus the sharp `k = 10` branch is excluded.

The active tool for the remaining nonsharp `k = 10` arrays is a crossed-arrow
version of the cap.  In a row with a middle `P` pair `p <= q` and an endpoint
carrier of height `c`, let a middle carrier of height `m` contact that
endpoint.  Positive clearance and contact give

```text
|m-p| > 1,   |m-q| > 1,   |m-c| <= 1,
```

while `p,q,c` share a floor band of height below `1`.  Hence `m` and `c` lie
strictly on the same side of the entire pair; in particular `c` cannot lie
between `p` and `q`.  In a `CPC` row the two endpoint carriers must lie on
opposite sides, since the one-sided cap excludes a common side, and every
middle contact neighbor inherits the corresponding below/above sign.  This
cross-barrier constraint goes beyond the token arithmetic, but `S`- and
`E`-rows can still interrupt its telescoping; the nonsharp `k = 10` branches
remain open.

### The two-deficit width-two branch

The smallest nonsharp `k = 10` branch has total deficit `D = 2`.  Up to
horizontal and vertical reflection, the token and crossed-arrow reductions
leave

```text
(n_0,n_1,n_2) = (2,2,3),   (e_0,e_1,e_2) = (1,2,0),
```

with one connected carrier and bottom floor word `SPC` or `PSC`; the other
two floor words are `CCC`.  Write the carrier heights as

```text
L1 < L2,       M1 < M2,       R0 < R1 < R2
```

in columns `0,1,2`.  The bottom-right carrier `R0` must contact `M1`.

There is a useful exact distinction between a genuine carrier lock and the
four-cycle which only looks locked to first order.  Suppose the carrier
stress is supported on the central cycle

```text
A -- B -- C -- D -- A,
```

where

```text
A = (0,h),   B = (1,h-u),   C = (2,h),   D = (1,h+v),
0 < u,v < 1,   u+v > 1.
```

The equality of the two exposed heights is forced by torque balance.  If the
lower and upper paths carry horizontal fluxes `p,q > 0`, summing all four
angular-balance equations cancels the internal torques and leaves

```text
(p+q) (y(C)-y(A)) = 0.
```

The cycle itself has an exact second-order squeeze: rotate it rigidly through
angle `theta` about `(1,h)`.  Its centers become

```text
A(theta) = (1-cos(theta), h-sin(theta)),
B(theta) = (1+u sin(theta), h-u cos(theta)),
C(theta) = (1+cos(theta), h+sin(theta)),
D(theta) = (1-v sin(theta), h+v cos(theta)).
```

For small nonzero `theta`, `B(theta),D(theta)` remain between the other two
centers and the cycle width is `2 cos(theta) < 2`.  The issue is exactly
whether the boundary attachments can follow this rotation.

Here is the precise infinitesimal test.  For a side contact `i -> j` of
vertical offset `z = y_j-y_i`, put `d=1-|z|`.  If `X` and `omega` denote
horizontal and angular velocities, its two active branches are

```text
X_j-X_i + (z+sigma*d) omega_i/2
          + (z-sigma*d) omega_j/2 >= 0,   sigma = -1,+1.       (10)
```

Consider first a lower right boundary attachment `E`, joined to `B`, and put
`z=y(E)-y(B)<0`.  For the positive cycle rotation one has
`X_B=u, omega_B=1`.  After choosing `omega_E`, both inequalities in (10)
hold precisely when

```text
X_E >= u - z(1+omega_E)/2
           + d |omega_E-1|/2.                              (11)
```

If `z < -1/2`, the right side tends to `-infinity` as
`omega_E -> -infinity`; hence one may choose `X_E < 0` and make both branch
inequalities strict.  If `z >= -1/2`, the right side of (11) is minimized at
`omega_E=1` and equals `u-z>0`, so an inward right-boundary velocity is
impossible.  Thus this attachment blocks the positive rotation exactly on
the half-offset side

```text
-1/2 <= z < 0.
```

The reflected calculation handles an upper left attachment.  For an upper
right attachment `E` joined to `D`, put `z=y(E)-y(D)>0` and use the negative
cycle rotation, parametrized positively, so `X_D=v, omega_D=-1`.  The two
branches reduce to

```text
X_E >= v + z(1-omega_E)/2
           + d |1+omega_E|/2.                              (12)
```

This has a strict solution with `X_E<0` when `z>1/2`, and none when
`0<z<=1/2`.  Consequently a degree-one boundary blocker always has
`|z|<=1/2`.

The same conclusion holds for a blocker with several incident contacts when
all their offsets have one sign, as they do at the extreme leaves here.  If
the two branch weights on an edge are `w_- , w_+`, put

```text
lambda = w_- + w_+,       mu = w_+ - w_-,       |mu| <= lambda.
```

On a loaded edge set `t_e=mu_e/lambda_e`.

Angular balance at a right leaf is

```text
sum_e lambda_e (z_e - t_e d_e) = 0,
|t_e| <= 1,
```

and the left-leaf formula has `z_e+t_e d_e` instead.  If every incident
offset had absolute value greater than `1/2` and the same sign, then every
summand would have that strict sign, which is impossible.  Hence every such
loaded extreme leaf has an incident loaded edge with `|z_e|<=1/2`; if both
branch weights on that edge are positive, the inequality is strict.  This is
the dual, stress form of (11)--(12).

These infinitesimal motions integrate whenever no attachment blocks them.
Choose finite angular velocities making every formerly active branch in
(10) strict and every noncycle exposed center move strictly inward.  The
cycle contacts are preserved by its rigid rotation.  Taylor expansion then
keeps the opened contacts disjoint for all sufficiently small `theta`; all
other carrier pairs have positive clearance.  Squares outside the carrier
union also have positive clearance from it and may be left fixed.  The
original inactive minimizer has vertical slack, so the small vertical motion
stays under the same cap.  The only first-order stationary exposed centers
are `A,C`, and their exact separation is `2 cos(theta)<2`.  Thus a failure of
both signs of the cycle rotation supplies genuine loaded-leaf half-offset
inequalities; the bare equal-height cycle by itself is not a nonlinear lock.

For the `2-2-3` profile, an equal-height cycle can use only equal floor ranks.
The upper possibility `L2=R2=h` is already impossible without the outside
squares: same-column gaps give `h>R0+2`, while the cycle contact gives
`h<M1+1` and the mandatory `R0--M1` contact gives `M1<R0+1`, hence
`h<R0+2`.

In the lower possibility put

```text
l = L1 = R1,       m = M1,       r = R0.
```

For `SPC`, the middle `P` pair lies below `m-1`; for `PSC`, the middle
singleton does.  The contact and same-column inequalities give

```text
m-1 < r < l-1.
```

Raise `M1` to `l` and `R0` to `l-1`.  The first move takes an axis square
farther above every bottom-row outside square.  In `SPC`, the second takes
`R0` farther above the `P` pair while the `S` square is horizontally at least
`3/2` away.  In `PSC`, it takes `R0` farther above the middle singleton while
the boundary `P` pair is horizontally at least `3/2` away.  Thus every
lower-cycle survivor reduces to the following closed flat-roof problem, with
`t=l-1<1`:

```text
axis roof: (0,1+t), (1,1+t), (2,1+t),
stacked carrier: (2,t),
bottom outsiders: SPC or PSC in [0,2] x [0,t].
```

The fixed-roof inequality needed for `PSC` is stronger than this particular
application.

> **Fixed-axis endpoint triple.**  Let an axis-parallel unit square have
> center `A=(0,Y)`.  Let two further interior-disjoint unit squares have
> centers `P=(x_0,y_0)` and `Q=(x_1,y_1)`, where
> `0 <= x_0,x_1 <= 1/2` and `y_0 <= y_1 <= Y`, and suppose both are disjoint
> from the square at `A`.  Then `Y-y_0 >= 2`.  Equality can occur only when
> all three frames are axis-parallel and the two consecutive vertical center
> gaps are both `1`.

Here is a finite exact separating-axis proof.  Reduce the frame angles of
`P,Q` modulo `pi/2` to `alpha,beta in [0,pi/2]`, and put

```text
P_0(theta) = ( cos(theta), sin(theta)),
P_1(theta) = (-sin(theta), cos(theta)).
```

Orient every selected separating axis to have positive vertical component.
This loses no branch.  For either vertically ordered pair, a negative signed
projection would have absolute value at most the horizontal center gap
`1/2`, while every relevant support sum is at least `1`.
For the pair `P,Q`, the selected axis `n_1` is one of

```text
P_0(alpha), P_1(alpha), P_0(beta), P_1(beta).
```

For `Q,A`, the selected axis `n_2` is one of

```text
P_0(beta), P_1(beta), V=(0,1).
```

The other axis of the roof square is horizontal and cannot separate: its
horizontal projection is at most `1/2`, while the support sum is at least
`1`.  Write

```text
v_i = (n_i)_y,        c_i = (n_i)_x / (n_i)_y,
R = (1 + |cos(alpha-beta)| + |sin(alpha-beta)|)/2,
S = (1 + cos(beta) + sin(beta))/2.
```

The two selected-axis inequalities give

```text
y_1-y_0 >= R/v_1 - (x_1-x_0)c_1,
Y-y_1   >= S/v_2 + x_1 c_2.
```

Minimizing the sum over the square `0 <= x_0,x_1 <= 1/2` is exact, not a
relaxation.  It gives

```text
Y-y_0 >= Phi(n_1,n_2),

Phi = R/v_1 + S/v_2
      + min(0,c_1)/2 + min(0,c_2-c_1)/2.                 (13)
```

For completeness, the following table records an exact rational Bernstein
certificate for all twelve choices in (13).  Put

```text
a = tan(alpha/2),       b = tan(beta/2).
```

On the chamber `alpha >= beta`, substitute `b=a z` and call `x=a`; on the
other chamber substitute `a=b z` and call `x=b`.  In either case
`0 <= x,z <= 1`.  Reduce `Phi-2=N/D`, changing both signs if necessary so
that `D>0` in the open square.  An entry

```text
(m,n)/(p,q)
```

means that the two chamber numerators have bidegrees `(m,n)` and `(p,q)`;
every Bernstein coefficient on the unit square is nonnegative and the
smallest is `0`.  The starred rows use the one indicated dyadic split in the
`x` coordinate.

| `n_1` | `n_2` | degrees / exact minimum Bernstein coefficient |
|---|---|---|
| `P_0(alpha)` | `P_0(beta)` | `(4,3)/(4,2)`, minimum `0/0` |
| `P_0(alpha)` | `P_1(beta)` | `* (6,4)/(6,2)`; on `x in [0,1/2],[1/2,1]`, minima `1/16,0` in both chambers |
| `P_0(alpha)` | `V` | `(4,2)/(4,2)`, minimum `0/0` |
| `P_1(alpha)` | `P_0(beta)` | `(5,3)/(5,2)`, minimum `0/0` |
| `P_1(alpha)` | `P_1(beta)` | `(5,3)/(6,2)`, minimum `0/0` |
| `P_1(alpha)` | `V` | `(4,2)/(4,2)`, minimum `0/0` |
| `P_0(beta)` | `P_0(beta)` | `(4,2)/(4,2)`, minimum `0/0` |
| `P_0(beta)` | `P_1(beta)` | `* (6,4)/(6,2)`; first chamber minima `1/16,0`, second chamber minima `1/16,25/64` |
| `P_0(beta)` | `V` | `(6,4)/(6,2)`, minimum `0/0` |
| `P_1(beta)` | `P_0(beta)` | `(5,3)/(5,2)`, minimum `0/0` |
| `P_1(beta)` | `P_1(beta)` | `(4,2)/(4,2)`, minimum `0/0` |
| `P_1(beta)` | `V` | `(6,4)/(6,2)`, minimum `0/0` |

The Bernstein convention in the table is the following explicit one.  If

```text
N(x,z) = sum n_ij x^i z^j
```

has bidegree `(m,n)`, its coefficient with indices `(k,l)` is

```text
B_kl = sum_{i<=k,j<=l} n_ij
       binom(k,i)/binom(m,i) binom(l,j)/binom(n,j).
```

Thus the table is a finite rational sign check for `N>=0`, and proves
`Phi>=2`.  The zero faces in the same table require
`alpha,beta in {0,pi/2}`; these are all the axis-parallel square frame modulo
`pi/2`.  Returning to the two original separating inequalities then gives
consecutive vertical gaps at least `1`, proving the equality statement.
Axes with zero vertical component follow by taking endpoint limits; as noted
above, the horizontal roof axis itself is never an admissible branch.

Apply the lemma to the axis roof square at `(0,1+t)` and the two members of a
boundary `P` cell.  Their centers lie in `[0,1/2] x [0,t]`, so

```text
1+t-min(y_0,y_1) >= 2.
```

Since the minimum height is nonnegative, this forces `t>=1`.  Consequently a
flat-roof `PSC` row is impossible for `t<1`; the middle singleton and the
right stacked carrier are not needed for this exclusion.

The `PSC` word is therefore excluded.  For `SPC`, the row triples force the
middle pair to straddle `x=1`.
The stacked carrier lies above both.  If the right member were also the
higher member, its short-gap separation `F(d_R)` from `(2,t)` and the
middle-pair incircle gap `eta` would give

```text
t >= F(d_R) + eta >= 1.
```

Hence only the zigzag phase remains: the left middle member is high and the
right member low.  The left singleton is also below the high middle member.
Indeed, if it were weakly above, put
`a=x_Q-x_S` and `b=x_P-x_Q`.  The row triple gives `a+b>1`, whereas the two
incircle gaps would give a row height at least

```text
sqrt(1-a^2) + sqrt(1-b^2) >= 1.
```

The remaining `SPC` inequality has a shorter orientation-free proof than the
sharp selected-axis calculation suggests.  Put

```text
C = 1913/2000.
```

We claim that every flat-roof `SPC` configuration has `t>C`.  Suppose instead
that `t<=C`, and put `c=2-x_P`.  Thus `1/2<=c<=1`.  Short-gap separation of
the low-right square from the stacked carrier gives `F(c)<C`.  On the other
hand

```text
F(7/10) > C,
```

because, after subtracting `1/2` and squaring, the positive difference is

```text
(7/10)(3/10) - (C-1/2)^2 = 6431/4000000.
```

The function `F` is decreasing on `[1/2,1]`, so `c>7/10` and hence
`x_P<13/10`.  Put

```text
d = min(x_Q-x_S, x_P-x_Q).
```

Since `x_S>=0`,

```text
d <= (x_P-x_S)/2 < 13/20.                            (14)
```

Let the high middle square have frame angle `beta`, and write

```text
sigma = |cos(beta)|+|sin(beta)|,       rho = 1/(2 sigma).
```

Then `1<=sigma<=sqrt(2)` and

```text
sqrt(2)/4 <= rho <= 1/2.
```

The high square contains the axis-parallel square of half-side `rho`: every
point `(x,y)` with `|x|,|y|<=rho` has absolute projection at most
`rho sigma=1/2` on either side axis.  The nearer of the two low squares
contains the open radius-`1/2` disk about its center.  Combining this with
(14), the vertical gap `g` from that low center to the high center satisfies

```text
g >= rho + sqrt(1/4-(13/20-rho)^2).                   (15)
```

Indeed, if the horizontal gap is at most `rho`, the stronger bound is
`g>=rho+1/2`; otherwise (15) is the rounded-corner distance from the
contained axis square, and its right side decreases with the horizontal gap.

The three roof squares form one solid horizontal bar.  The high square has
positive clearance from the carrier bar and must lie physically below it, so
its roof gap is strictly greater than

```text
(1+sigma)/2.
```

Its lower neighbour has nonnegative height.  Adding this roof gap to (15)
therefore gives

```text
t > Psi(rho)
  := rho + sqrt(1/4-(13/20-rho)^2) + 1/(4rho) - 1/2.  (16)
```

It remains only a one-variable rational check that `Psi(rho)>C`.  Enlarge
the interval slightly to

```text
7/20 <= rho <= 1/2;
```

the left inclusion follows from `sqrt(2)>7/5`.  Put

```text
B = 2913/2000 - rho - 1/(4rho).
```

This is positive on the interval: its derivative is nonnegative there and
`B(7/20)=5491/14000`.  We may therefore square the desired radical
inequality.  After multiplying by the positive factor `250000*16*rho^2`, it
reduces to

```text
Q(rho) = -8000000 rho^4 + 16852000 rho^3
         -11175569 rho^2 + 2913000 rho - 250000 > 0.   (17)
```

Using the Bernstein convention displayed above, the degree-four coefficients
of (17) on `[7/20,2/5]` are

```text
1208919/400,  305991/160,  2565247/2400,
13363/20,      20924/25,
```

and on `[2/5,1/2]` they are

```text
20924/25,      58729/50,   2274151/600,
387879/40,     76431/4.
```

Every coefficient is positive, proving (17), then (16), and finally the
claim `t>C`.

This is already above the explicit left-construction envelope.  If `mu` is
the root of

```text
1/mu + sqrt(1-mu^2) = 2
```

and `delta=(sqrt(2)-1)/2`, then

```text
mu < 749/1000,       delta < 83/400,
```

so `mu+delta<C`.  For the first inequality, the function on the left is
decreasing and its value at `749/1000` is below `2`; after isolating the
square root and squaring, the positive gap is

```text
1725122001/561001000000.
```

The second is the elementary bound `sqrt(2)<283/200`.  Thus the known
narrower construction globally replaces every flat-roof `SPC` survivor.

### The nonsharp width-two frontier beyond two deficits

There is one further height-independent deformation which is easy to miss.

> **A double star always opens.**  Let one axis square in the middle column
> contact two axis squares in each boundary column, and suppose the two
> same-column gaps are strictly greater than `1`.  Then the resulting
> `2-1-2` carrier admits an arbitrarily small deformation with center width
> strictly below `2`.

Here is a stress proof which also identifies the nonlinear zero mode.  If a
strict first-order squeeze were blocked, Farkas duality would give
nonnegative weights on the two tangent branches of every contact and on the
four exposed-center inequalities.  On an edge put

```text
f = w_- + w_+,       g = w_+ - w_-,       |g| <= f.
```

The `f`-weights form a nonnegative left-to-right horizontal flow.  At a
degree-one boundary leaf with positive flow, angular balance reads

```text
z f + d g = 0       or       z f - d g = 0,
d = 1-|z|.
```

Consequently every loaded leaf has `|z|<=1/2`.  The two leaves in one
boundary column lie on opposite sides of the middle height and their two
offset magnitudes sum to more than `1`; hence at most one of them is loaded.
Flow conservation now gives exactly one loaded leaf on each side, with the
same positive flow.  Summing angular balance over the loaded two-edge path,
or using the first-moment identity, gives

```text
y_left = y_right.
```

Rigidly rotate these three loaded squares about the middle center.  Their
two exposed centers have exact horizontal separation `2 cos(theta)`.  Each
unused leaf lies on the opposite side of the middle height and has contact
offset strictly greater than `1/2`.  The attachment calculation (10) then
allows an arbitrary prescribed relative horizontal velocity: choose the
unused left leaf strictly inward, the unused right leaf strictly inward, and
choose their angular velocities so that both old contact branches open.
The motion integrates by positive clearance.  Thus the supposed Farkas zero
mode is an actual second-order squeeze.  If there was no Farkas obstruction,
the strict first-order squeeze integrates directly.  This proves the claim.

This removes the last one-middle carrier in the `k=10` nonsharp audit.  To
see the complete finite remainder, write

```text
(n_0,n_1,n_2) = (3-d_0,3-d_1,3-d_2).
```

Every spanning component visits every column, the middle column is not full,
and one middle square can contact at most two same-column-separated boundary
squares.  Up to horizontal reflection, the possibilities with `D>=3` are

```text
D=3:  3-2-1,  2-2-2;
D=4:  2-2-1,  2-1-2;
D=5:  1-2-1,  2-1-1;
D=6:  1-1-1.
```

The `1-1-1`, `2-1-1`, and `1-2-1` profiles squeeze by the rotations and
bracketed-star opening already used above; `2-1-2` squeezes by the new lemma.
If a `2-2-2` carrier has two spanning components, they are two `1-1-1`
components and squeeze independently.  Thus the exact connected carrier
frontier is

```text
D=3:  3-2-1,  2-2-2;
D=4:  2-2-1.
```

The floor arithmetic makes this smaller still.  Every row has at most four
centers, so the three row populations are `4,3,3`; the population-four row
has no carrier at `x=1`.  The deficient-cell equations have only

```text
D=3:  PSS or PPE;
D=4:  PSSS or PPSE.
```

A boundary `P` cell is impossible when that boundary column has two carrier
centers.  Indeed, if the pair lies wholly outside the two carrier heights,
the fixed-axis endpoint triple gives span at least `2` from the nearer
carrier, and the other carrier adds more than `1`.  If the pair lies between
them, applying the same lemma from above and below gives

```text
upper carrier - min(P) >= 2,
max(P) - lower carrier >= 2.
```

Since the pair span is below `1`, the carrier span would be greater than `3`.

For `3-2-1`, the nominal `PPE` state also dies: if the middle hole is `E`,
each boundary `P` lies in a population-four row containing a middle carrier;
if the middle hole is `P`, the other `P` gives the same forbidden row.  Thus
only `PSS` remains.  Up to vertical reflection, its six arrays are

```text
CCC / CCS / CPS,       CCC / CCS / CSP,
CCC / CPS / CCS,       CCC / CSP / CCS,
CCS / CCC / CPS,       CCS / CCC / CSP.
```

Their horizontal reflections cover `1-2-3`.  For a connected `2-2-2`
carrier, boundary `P` exclusion forces the deficient column word `SPS`.
The crossed-arrow rule eliminates every `CPC` row except a crossed topology
consisting of two `1-1-1` spanning paths, and those paths squeeze
independently.  The remaining four arrays, up to horizontal and vertical
reflection, are

```text
CCC / CCC / SPS,       CCC / CCS / SPC,
CCC / CPS / SCC,       CCS / CCC / SPC.
```

The first array is genuinely realizable below the current construction cap,
even with a strictly rigid carrier.  This is a sharp warning against trying
to finish `D=3` by another local squeeze or by a scalar row bound alone.

Let

```text
mu in (1/sqrt(2),3/4),       gamma = sqrt(1-mu^2),
1/mu + gamma = 2.
```

Choose `0<epsilon<d<1/2`.  Put two axis squares in each carrier column, at
the following low and high center heights:

```text
column 0:  0,              1+epsilon,
column 1:  d,              1+epsilon+d,
column 2:  0,              1+epsilon.
```

The six contacts, ordered as left low--low, left high--high, left cross,
right low--low, right high--high, right cross, have offsets

```text
d, d, -(1+epsilon-d), -d, -d, 1+epsilon-d.             (18)
```

Thus the two interfaces are the opposite three-edge interlacings `D` and
`U`, and the contact graph is one six-cycle.  It has a particularly simple
strict Farkas stress.  For branch weights `w_- , w_+`, put

```text
f = w_-+w_+,       g = w_+-w_-,       q = 1+epsilon-d.
```

In the edge order (18), take

```text
f = (1,q,d, 1,q,d),
g = (-d/(1-d),0,0, -d/(1-d),0,0).                       (19)
```

Every branch weight `(f-g)/2,(f+g)/2` is positive because `d<1/2`.
The lower leaf balance is

```text
d - d/(1-d) (1-d) = 0,
```

and each upper boundary balance is `qd-dq=0`.  At the middle low square the
two low-edge torques and the two cross-edge torques cancel separately; at the
middle high square the two `qd` terms cancel.  Horizontal flow is also
balanced.  Its boundary marginals are

```text
(1,q+d) = (1,1+epsilon)
```

on both sides.  Equivalently, assign the four exposure forms
`X_(left,i)-X_(right,j)` the strictly positive weight matrix

```text
1/2       1/2
1/2       1/2+epsilon.
```

Its row and column marginals are exactly the carrier boundary flows, so the
contact and exposure forms sum identically to zero.

In any non-widening tangent, positivity makes all twelve contact branches
and all four exposure forms vanish.  Subtracting the two branches at each
contact makes all six angular velocities equal.  The averaged contact
equations then make `X+y omega` constant on the connected carrier.  The two
left exposed velocities agree while their heights differ by `1+epsilon`, so
`omega=0` and every horizontal velocity agrees.  The leading-tangent
argument used for the earlier exact rigid examples upgrades this certificate
to local nonlinear width rigidity.

Now give four further squares the common side axes

```text
u=(gamma,mu),       v=(-mu,gamma).
```

For a physical vertical clearance `eta>0`, put

```text
Y = 3/2 + epsilon+d+eta + (mu+gamma)/2
```

and use the four centers

```text
(0,Y),       (1/mu,Y),       (gamma,Y+mu),       (2,Y+mu).   (20)
```

These are the `2 x 2` rectangular sheared grid: their square-axis coordinates
are `k u + m(1/mu,0)`, for `k,m in {0,1}`.  They are pairwise
interior-disjoint.  The highest carrier body reaches
`3/2+epsilon+d`, while the lowest body in (20) starts at
`Y-(mu+gamma)/2`, so the groups have physical clearance `eta`.

Since `mu+gamma>1` and, from `mu<3/4` and `gamma<1/sqrt(2)<3/4`,
`3mu+gamma<3`, the bottom of (20) is above `2` and `H_*<3`.  For small
parameters the carrier levels therefore lie in floor rows zero and one and
the four centers (20) lie in row two.  Also `gamma` and `1/mu` both lie in
the middle Voronoi slab `[1/2,3/2]`; the other two horizontal coordinates are
`0,2`.  The resulting ten-square array is exactly

```text
CCC / CCC / SPS.
```

Its center height is

```text
H = H_* + epsilon+d+eta,
H_* = 3/2 + 3mu/2 + gamma/2
    = 2.9540412171... .                                  (21)
```

Put `delta=(sqrt(2)-1)/2`.  Since `mu^2+gamma^2=1` and `mu!=gamma`,

```text
(2+mu+delta)-H_* = (sqrt(2)-mu-gamma)/2 > 0.             (22)
```

Thus `epsilon,d,eta` can be positive, with `epsilon<d`, while this locally
rigid packing still has `H<2+mu+delta`.

It is nevertheless not a jump witness.  Replace the carrier by a tilted
`3 x 2` center grid of width below `2`; as the tilt vanishes, its center
height tends to `1` and its upper physical support tends to `3/2`.  At widths
tending to `2` from below, the exact four-square threshold and sheared-grid
construction tend continuously to center height `mu` and lower support
`(mu+gamma)/2`.  Stacking these two narrower constructions gives ten-square
packings whose heights tend to `H_*`.  For fixed positive
`epsilon,d,eta`, a sufficiently small tilt is therefore both narrower than
`2` and shorter than the displayed local survivor.  The replacement must
change both construction families.

The `2-2-1` branch has one genuinely new stressed carrier topology: a central
four-cycle together with one loaded leaf at the doubled boundary.  After the
same row, boundary-`P`, contact-rank, and loaded-leaf filters, its corrected
twelve horizontal/vertical orbits can be displayed compactly as follows; the
correction to the earlier fourteen-array list is justified immediately below.

```text
PSSS:
  CCC / CCS / {SPS,SSP},
  CCS / CCC / {SPS,SSP},
  CCS / SCC / {PSC,SPC},
  {CPS,CSP} / CCC / SCS;

PPSE:
  CCC / CCS / EPP,
  CCC / ECP / {CPS,CSP},
  CCS / CCC / EPP.
```

The two formerly listed arrays

```text
{CPS,CSP} / CCC / ECP
```

are impossible before any stress calculation.  Their top `ECP` row contains
the carrier at `x=1` and both centers of the boundary `P` cell in
`3/2 <= x <= 2`.  All three centers lie in the top floor band, whose height
is `H-2<1`, and have horizontal span at most `1`.  This contradicts the exact
identity `T_3(1)=1`.  The corrected `2-2-1` upper frontier therefore has
twelve rather than fourteen arrays.  These are still only survivors of the
carrier-stress and cell rules, not assertions that all twelve are
geometrically realizable.

There is a sharper common reduction of the whole corrected frontier.  Put

```text
h_* = 1/2 + 3mu/2 + gamma/2 = H_*-1.
```

The exact upper bound `T_7(2) <= h_*` comes from the axis row at
`(0,0),(1,0),(2,0)` together with the common-frame sheared grid

```text
(0,g), (1/mu,g), (gamma,g+mu), (2,g+mu),
g=(1+mu+gamma)/2.
```

All six `3-2-1` arrays, all four `2-2-2` arrays, and ten of the twelve
`2-2-1` arrays have three centers in the bottom floor row.  The seven centers
in the upper two rows consequently form a width-two packing of height at most
`H-1`.  In the remaining two arrays

```text
{CPS,CSP} / CCC / SCS,
```

each middle carrier has a same-column square in the top row.  The same-slab
carrier/outside separation, and the strict same-column carrier separation in
the middle column, put every middle carrier at height at most `H-1`.  The four
bottom centers together with the three middle carriers again give a
seven-square subpacking of height at most `H-1`.

Thus the single exact lower bound

```text
T_7(2) >= h_*
```

would imply `H>=H_*` in every remaining row array.  This is now the cleanest
metric target behind the archive audit.  It is stronger and more reusable
than certifying the twenty-two arrays separately.  The common-frame
flat-roof equality motif is analytically sharp, but that restricted roof
lemma is not by itself the general `T_7(2)` lower bound; mixed frames and
non-roof seven-square configurations remain to be excluded.

#### The mixed-frame roof certificate target

There is nevertheless a small exact certificate problem inside the new
`T_7(2)` target.  Keep the three axis roof squares at `(0,0),(1,0),(2,0)`,
and put four upper centers in `0<=x<=2`.  Represent the frame of square `i`
by an angle `theta_i in [0,pi/2]`, and write

```text
g_i = (1+cos(theta_i)+sin(theta_i))/2.
```

In a counterexample to the roof bound, `g_i<=y_i<h_*`, so every vertical
difference has absolute value below `1`.  If centers `i<j` are ordered by
`x`, put `z=y_j-y_i` and

```text
rho_ij = (1 + cos(theta_i-theta_j)
            + |sin(theta_i-theta_j)|)/2.
```

The separating axis can then only point in the positive `x` direction.  Its
four possible horizontal-gap lower bounds are

```text
(rho_ij-z sin(theta_i))/cos(theta_i),
(rho_ij+z cos(theta_i))/sin(theta_i),
(rho_ij-z sin(theta_j))/cos(theta_j),
(rho_ij+z cos(theta_j))/sin(theta_j).
```

Call the selected bound `G_ij`.  Once one branch is fixed for each of the six
pairs, the least possible total horizontal span is the longest-path value

```text
max(
  G_03,
  G_01+G_13,
  G_02+G_23,
  G_01+G_12+G_23
).
```

This full expression is essential.  The tempting relaxation using only the
last, consecutive path is false: alternating common-frame heights give a
minimum about `1.99989799`, while one of the two diagonal paths is already
greater than `2`.  This explains why an adjacent-only Bernstein enumeration
cannot prove the roof lemma.

For fixed branches and a fixed angle-order chamber, the four path expressions
are affine in the four heights.  A compact exact certificate can therefore
store nonnegative path weights `lambda_p` summing to one and verify at all
sixteen vertices of the height box that

```text
sum_p lambda_p P_p >= 2.
```

Affine interpolation then proves the inequality throughout the height box,
and the weighted average is bounded above by the longest path.  Half-angle
coordinates make every cleared vertex inequality polynomial on the standard
angle-order cube.  The algebraic cap is also mild:

```text
4 h_*^4 - 16 h_*^3 + 60 h_*^2 - 108 h_* + 43 = 0,
1.9540412 < h_* < 1.9540413.
```

Each cleared path polynomial is linear in `h_*`, so rational Bernstein
conversion may be applied separately to its two coefficient polynomials and
the final algebraic sign decided by root isolation.  Preliminary exact
sampling leaves only the alternating `APA/0101` branch pattern and its
reflected `PAP/1010` pattern near equality.  At the common-frame equality the
LP weights become simple expressions in `mu^2` and `gamma^2`.  This is the
smallest current certificate-development target, but completing it would
prove only the mixed-frame roof lemma; the general seven-square lower bound
still needs an extremal reduction to that roof setting or a broader argument.

Carrier rigidity alone cannot remove this last profile.  The following exact
`2-2-1` carrier lies below the relevant cap:

```text
left:    A = 9/5,       E = 29/10,
middle:  B = 1,         D = 5/2,
right:   C = 19/10.
```

Its side-contact offsets, directed left to right, are

```text
AB = -4/5,   AD = 7/10,   ED = -2/5,
BC = 9/10,   DC = -3/5.
```

It is genuinely locally width-rigid.  Write `I_(e,sigma)` for the two
tangent branches of contact `e`, normalize the two left exposed horizontal
velocities to `1` and the right exposed velocity to `0`, and take the
nonnegative combination

```text
  (4/11) I_(AB,+) + (6/11) I_(AD,-)
+ (1/66) I_(ED,-) + (5/66) I_(ED,+)
+ (4/11) I_(BC,+)
+ (19/44) I_(DC,-) + (9/44) I_(DC,+).
```

The two middle horizontal velocities and all five angular velocities cancel,
while the exposed terms sum to `-1`.  Thus no infinitesimal inward-width
motion exists.  The active side-axis chart has positive clearance from every
inactive separating branch.  Semialgebraic curve selection applied to any
hypothetical arbitrarily small nonlinear squeeze would give a leading Puiseux
tangent satisfying the same inequalities, so the tangent certificate also
proves local nonlinear rigidity.  Metric information from the outside cells
is therefore indispensable.

One numerically persistent chart in the array

```text
CCC / CCS / SPS
```

does have a short exact exclusion.  This is only a chart exclusion, not yet
an exclusion of the whole array.  Suppose the four top outsiders use a common
frame with angle `theta`, put

```text
c = cos(theta),   s = sin(theta),
g = (1+c+s)/2,
```

and suppose their five active contacts are the ones seen in the limiting
scout.  After translating the left singleton to `(0,0)`, the other three
centers are forced to be

```text
B = (2+s-1/c, y),
C = (2-1/c, y+c),
D = (2, y+c),
```

where the contact equations simplify to

```text
s y = 2(1-c)-cs.
```

In the locally locked upper-leaf topology, let `e` be the upper left leaf and
`d` the upper middle carrier.  If the two lower top squares make equal rounded
vertical contacts with those roofs, then `y=d-e`.  The same-column gap and
contact order give `e>d`, hence `y<0`.  For `c<=3/4` one has

```text
2(1-c) >= 1/2 >= c sqrt(1-c^2),
```

so the scalar identity forces `c>3/4`.  Since `d>1`, the total height in this
chart is therefore strictly greater than

```text
1 + g + c > (21+sqrt(7))/8.
```

This is already above the left-construction cap.  If `mu` is the root in
`(0,1)` of

```text
1/mu + sqrt(1-mu^2) = 2,
```

then `mu<1497/2000`: after the usual positive squaring, the residual at
`1497/2000` is

```text
10229338081/16000000000000 > 0.
```

Moreover

```text
(21+sqrt(7))/8
  > 2 + 1497/2000 + (sqrt(2)-1)/2;
```

twice squaring the equivalent inequality
`753/250+sqrt(7)>4sqrt(2)` leaves the positive rational

```text
1263418919/3906250000.
```

This explains the stable numerical floor near `2.977` for that active chart
without turning the numerical scout into evidence for the remaining charts.

There is also a sharp sign filter.  An axis component whose strict
left-to-right side-contact offsets all have one sign can be tilted by

```text
(x, y) -> (x cos(theta), x sin(theta) + y sec(theta)).
```

In the new square coordinates a difference is

```text
(Delta x + Delta y tan(theta), Delta y).
```

Choosing the sign of `theta` to match the offsets preserves all contacts and
reduces the component width to `q cos(theta)`.  Different positive-clearance
components may use different tilt signs.  Thus a counterexample must contain
a spanning component with both positive and negative strict offsets: the
mixed zigzag seen in the exact six-square local obstruction is essential,
not an artifact of that example.

### Why deficient-slot charging still fails

Neither the deficient-run localization nor the mixed-sign filter implies
that the outside squares can be injected into the missing carrier slots.  An
exact width-two family already defeats that strengthening.

Put

```text
gamma = sqrt(7)/4,   w = 3/4,
u = (gamma, w),      H = (4/3, 0).
```

For a small `zeta > 0`, four common-frame squares with centers

```text
(1 + zeta) (k u + m H),   k,m in {0,1},
```

form a strict packing.  Indeed `u` is a unit side-axis step, while the
projection of `H` on the other side axis is `-1`; the dilation makes all of
these former contacts strict.  Its center width is

```text
(1 + zeta) (4/3 + sqrt(7)/4) < 2
```

for small `zeta`, its center height is `3(1 + zeta)/4`, and its vertical
half-support is `(3 + sqrt(7))/8`.

For any `r >= 1`, put `r` axis rows across the three columns `0,1,2`.  Make
the bottom row the mixed zigzag

```text
(0,0), (1,h), (2,0)
```

with `h > 0` small, and put the remaining flat rows at heights

```text
h + j(1 + eta),   j=1,...,r-1.
```

Shift the strict four-pack above the highest row with a positive physical
clearance `epsilon`.  The resulting center height is

```text
b = r + (5 + sqrt(7))/8
      + h + (r - 1) eta + 3 zeta/4 + epsilon.
```

Because `(5 + sqrt(7))/8 < 1`, all four small parameters can be chosen
positive with `r < b < r + 1`.  The carrier union has `3r` squares and three
missing slots relative to `3(r + 1)`, but it has four strict outside squares.
Its bottom spanning component has both a positive and a negative contact
offset.  Thus even

```text
outside count > total deficit  +  a mixed spanning zigzag
```

is compatible with the exact carrier normal form.  The family is not a jump:
straightening and tilting the boundary rows gives the known left-hand
construction.  What it refutes is the proposed local counting proof.  A
successful argument must use the *global width minimality* of a shelf witness,
not just its carrier contacts, column deficits, or offset signs.

Even in the second height band, one connected carrier and a single bounded
deficient run do not make that local data decisive.  Let `q = 12` and
`epsilon = 1/1000`.  Put carrier centers at

```text
(j,0),                    j=1,...,11,
(0,-2 epsilon), (0,1-epsilon),
(12,-2 epsilon), (12,1-epsilon).
```

These `15` axis squares form one spanning component.  The boundary columns
are full, all eleven interior columns are deficient, and the total deficit
relative to two slots per column is `D = 11`.

Now put

```text
u = (sqrt(7)/4, 3/4),   v = (4/3,0),
```

and take the twelve common-frame centers

```text
(1 + epsilon) (k u + ell v),
k=0,1,   ell=0,...,5,
```

up to a common translation.  The vector `u` is a unit side-axis step, while
the projection of `v` on the other side axis is `-1`; the dilation makes the
whole block strict.  Its center width is

```text
(1 + epsilon) (20/3 + sqrt(7)/4) < 12.
```

Center it horizontally, and translate it vertically so that its physical
bottom is `1/2 + epsilon`.  It then has strict clearance above every interior
carrier square and ample horizontal clearance from the four boundary leaves.
The total center height of all `27` squares is

```text
h = (13 + sqrt(7))/8 + (15/4) epsilon < 2.
```

Thus this exact configuration has shelf arithmetic

```text
27 = 2(12 + 1) + 1,   D = 11,   E = 12 = D + 1,
```

one connected carrier, and all excess squares in the unique run bounded by
full columns.  It is nevertheless far from globally minimal: a tilted
`3 x 9` grid at the same height has center width

```text
16/h + sqrt(4 - h^2) < 8.6 < 12.
```

So even this combined local package cannot prove continuity without a global
replacement argument.

Bounded carrier faces are a genuine branch, not merely a large-width
pathology.  The following smaller exact example already has one more outside
square in a bounded face than the carrier's total deficit.

Take width `q = 19` and center height

```text
H = 1499/500 < 3.
```

Put axis carrier squares in the boundary columns `x = 0,19` at heights

```text
-6/5, 0, 6/5;
```

in the ramp columns `x = 1,18` at heights

```text
-999/1000, 999/1000;
```

and in every column `x = 2,...,17` at heights

```text
-1499/1000, 1499/1000.
```

Corresponding adjacent rows have side-contact offsets `201/1000`, `1/2`,
or `0`.  At either boundary, the middle square contacts both ramp squares
with offset magnitude `999/1000`.  Thus all `42` carrier squares belong to
one spanning component.  Its upper and lower paths, closed at the two
boundary-middle squares, enclose a bounded central face.

Inside that face put `19` squares of common angle `pi/4`, with centers

```text
x_i = 2003/1000 + (833/1000) i,
y_i = (-1)^i 291/1000,                  i = 0,...,18.
```

Consecutive diamonds are separated because

```text
(833/1000 + 582/1000) / sqrt(2)
  = 1415 / (1000 sqrt(2)) > 1,
```

and centers two indices apart have horizontal side-axis projection
`1666/(1000 sqrt(2)) > 1`.  The vertical clearance from either long carrier
row is

```text
1499/1000 - 291/1000
  = 1208/1000 > (1 + sqrt(2))/2.
```

At a ramp, the nearest same-sign carrier--diamond pair has horizontal and
vertical offsets `1003/1000` and `708/1000`; its appropriate diamond-axis
projection is

```text
1711 / (1000 sqrt(2)) > (1 + sqrt(2))/2.
```

The opposite-sign pair has vertical offset `1290/1000`, again greater than
`(1 + sqrt(2))/2`.  All other carrier pairs are farther away.  Hence the
diamonds have strict clearance from the carrier and genuinely lie in its
bounded face.

Relative to three slots in each of the `20` columns, the carrier deficit is

```text
D = 3 * 20 - 42 = 18,
```

while the bounded face contains `E = 19 = D + 1` outside squares.  The total
count has the exact shelf arithmetic

```text
61 = 3 * 20 + 1.
```

This is still not a jump witness.  Five consecutive height levels of the
common `pi/4` square lattice have center height `2 sqrt(2)`.  Taking row
lengths `13,11,13,11,13` gives `61` squares with horizontal center span at
most `12 sqrt(2) < 19`.  Thus the bounded-face packing is globally beaten by
a different construction.  Its role is to show that a complement-topology
dichotomy must retain a genuine trapped-face branch; neither shelf arithmetic
nor a local deficit charge removes it.

Even putting the excess in a run bounded by two full columns does not restore
missing-slot charging.  The following exact large example has one more square
inside such a run than the run's total deficit.

Take width `q = 53` and center height `H = 291/100`, so `r = 2`.  Put axis
squares in the two boundary columns `x = 0,53` at heights

```text
-6/5, 0, 6/5;
```

in columns `x = 1,52` at heights `-19/20,19/20`; and in every column
`x = 2,...,51` at heights `-291/200,291/200`.  Adjacent columns have
side contacts linking these `110` squares into a spanning component.  The
boundary columns are full, while the `52` interior columns have total deficit
`52` relative to three slots each.

Now add `53` squares of common angle `pi/4`, indexed by `i = 0,...,52`, with
centers

```text
x_i = 53/2 + (i - 26) 927/1000,
y_i = (-1)^i 49/200.
```

For consecutive diamonds the larger side-axis projection is

```text
(927/1000 + 49/100) / sqrt(2)
  = 1417 / (1000 sqrt(2)) > 1;
```

nonconsecutive pairs are farther apart.  Their vertical center clearance from
the two long carrier rows is

```text
291/200 - 49/200 = 121/100 > (1 + sqrt(2))/2,
```

and their horizontal clearance from columns `1` and `52` is at least
`1398/1000 > (1 + sqrt(2))/2`.  Thus all carrier/diamond separations are
strict.  The carrier has `110` squares and the bounded run has `53` outside
squares, for

```text
163 = 54 * 3 + 1
```

squares in total.  The outside count `53` exceeds the run deficit `52`.
The diamonds genuinely fit in the bounded central physical corridor: their
horizontal body span is less than `50`, and their vertical body span is less
than `191/100`.

This is again not globally minimal.  Five consecutive height levels of the
common `pi/4` square lattice have height `2 sqrt(2) < 291/100`; taking, for
example, `33,33,33,32,32` consecutive lattice points on those levels gives
`163` squares with horizontal span at most `32 sqrt(2) < 53`.  The example
therefore refutes a generalized face-score or bounded-run charge, not
continuity.  The strict rounded collar remains useful localization, but its
subpacking still has to be compared with a completely different global
construction.

### Why angular minimization does not finish the proof

The lower-triangular carrier can be chosen so that every nonhorizontal inner
frame moves strictly closer to horizontal.  This suggests minimizing the sum
of frame distances from the horizontal frame among width-`q` minimizers.
The compactness step fails at exactly the place where it is needed: an angle
minimizer under a height cap may use the full cap, even though a different
width minimizer has slack.  The carrier then leaves the comparison set.
Restricting to a lower cap merely moves the same saturation problem to the
new boundary.

This is a geometric obstruction, not just bad bookkeeping.  Take two
diagonal squares with centers

```text
(0, 0),   (1/sqrt(2), 1/sqrt(2)).
```

Any replacement whose horizontal and vertical center spans are both at most
`1/sqrt(2)` has center distance at most `1`.  Disjoint unit squares require
distance at least `1`, so equality holds.  The unit-distance contact theorem
then forces the center direction to remain a side axis of both squares.
Neither diagonal frame can move closer to horizontal without increasing at
least one of the two spans.  Thus no post-carrier contraction can universally
repair the saturated-cap gap.

The carrier theorem reduces the continuity question to integer widths, but it
does not solve the integer-width problem.  The missing statement is scalar and
global:

> For every integer `q >= 1` and every `k`, packings with horizontal center
> span `q` and vertical center span `b` can be approached, with arbitrarily
> small extra height, by `k`-packings of width strictly below `q`.

Neither componentwise local squeezing, replacement inside the union of the
old carriers, tangent rigidity, angular minimization, nor integer-grid
capacity proves this.  Any future proof must relocate the arithmetic-excess
squares together with a sign-mixed rigid backbone, or produce a universal
construction envelope at integer widths.

There is one useful minimal-counterexample sharpening.  Suppose `k` is the
least cardinality with a discontinuous threshold, the jump is at the integer
`q`, and its shelf is `[b,c)`.  For every `y` strictly between `b` and `c`,

```text
sup_{x<q} N_max(x,y) = k - 1,
while
N_max(q,y) >= k.
```

The upper bound is the lower-left exclusion defining the shelf.  For the lower
bound, `T_(k-1)(q) <= b < y`, and minimality of `k` makes `T_(k-1)` continuous
at `q`, so a width just below `q` already carries `k-1` squares below height
`y`.  Thus a first counterexample would be a genuine one-square birth at an
integer width.  This is sharper than an arbitrary atlas step, but it still
does not identify how to insert or rehouse that last square.

### The exact scale facet at a first birth

For `n >= 2`, let `Lambda_n(A,B)` be the largest common side length of `n`
congruent, independently oriented squares whose centers lie in `R_(A,B)`.
Rescaling the whole plane gives

```text
Lambda_n(A,B) >= lambda
    iff
N_max(A/lambda, B/lambda) >= n.
```

The one-square-birth statement has the following stronger uniform form.
Suppose again that `k` is the least discontinuous threshold, with integer jump
width `q` and shelf `[b,c)`.  Fix a compact shelf interval

```text
[B,Y] subset (b,c).
```

Then there are `eta > 0` and `lambda_0 > 1` such that throughout the left
collar

```text
q - eta < x <= q,       B <= t <= Y,
```

one has

```text
Lambda_k(x,t) = x/q,
Lambda_(k-1)(x,t) >= lambda_0 > 1.
```

Indeed, a unit `k`-packing in `R_(q,b)` exists.  Homothetically scaling it by
`x/q` gives squares of side `x/q` in `R_(x,bx/q)`, and
`bx/q <= b < B <= t`.  Hence `Lambda_k(x,t) >= x/q`.

For the reverse inequality, choose `eta` small enough that `x > qY/c`
whenever `q-eta < x <= q`.  If squares of some common side
`lambda > x/q` fitted in `R_(x,t)`, rescaling them to unit side would give a
unit `k`-packing in a rectangle of dimensions

```text
x/lambda < q,
t/lambda < tq/x <= Yq/x < c.
```

This contradicts the shelf's lower-left exclusion.  Thus
`Lambda_k(x,t) <= x/q`, proving the exact formula.  A first counterexample
would therefore force a genuine two-dimensional planar facet of the
`k`-square scale function, not merely the pointwise equality
`Lambda_k(q,t) = 1`.

For the uniform lower-count gap, minimality of `k` makes `T_(k-1)` continuous,
while `T_(k-1)(q) <= b < B`.  The function

```text
lambda * T_(k-1)(x/lambda)
```

is continuous near `(x,lambda)=(q,1)` and has value less than `B` there.
Choose `lambda_0 > 1` close enough to `1`, and then decrease `eta`, so that

```text
lambda_0 * T_(k-1)(x/lambda_0) < B
```

for every `q-eta < x <= q`.  A threshold-realizing unit `(k-1)`-packing at
width `x/lambda_0`, scaled by `lambda_0`, gives `(k-1)` squares of side
`lambda_0` in `R_(x,B)`, hence also in every `R_(x,t)` with `t >= B`.

This isolates the remaining difficulty sharply: one must rule out an exact
linear `k`-scale facet even though deleting one square moves the *global*
lower-count scale a fixed positive distance above it.  The strict gap alone
does not put the deleted subpacking in the same configuration-space component
as a larger `(k-1)`-packing, so it does not by itself supply a
removal-and-reinsertion proof.
