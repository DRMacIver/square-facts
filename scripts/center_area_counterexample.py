"""Z3 encoding of the purported counter-example to the center-area lemma.

Setup
-----
Three unit squares (side length 1, half-width 1/2) with arbitrary orientations:

  * square 0 has centre (0, 0),
  * square 1 has centre (w, 0),
  * square 2 has centre (x, y)   with   0 <= x <= w/2   and   0 <= y < 1/w.

We additionally assert that the three centres are pairwise at distance >= 1
(this is forced by interior-disjointness of unit squares, so it is logically
redundant, but it is cheap and helps the solver).

The three squares are required to be pairwise interior-disjoint, encoded via the
separating-axis theorem: two convex polygons have disjoint interiors iff some
edge normal of one of them separates them.  For a square the edge normals are
its two (orthogonal) edge directions, so for a pair of squares there are four
candidate axes.

Each orientation is encoded with a two-variable angle  (c_i, s_i)  satisfying
c_i^2 + s_i^2 = 1, which keeps every formula purely algebraic (no trig).

We expect Z3 to report `unsat`: there is no such configuration, i.e. the
configuration the lemma rules out really is impossible.
"""

from z3 import And, Or, Real, RealVal, Tactic, sat, unsat


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1]


# qfnra-nlsat is Z3's complete decision procedure for nonlinear real arithmetic,
# which is what this problem is.  A timeout (ms) keeps it from running forever.
s = Tactic("qfnra-nlsat").solver()
s.set("timeout", 1800000)  # 30 minutes

half = RealVal(1) / 2

# ---------------------------------------------------------------------------
# Variables
# ---------------------------------------------------------------------------
w = Real("w")  # second centre is at (w, 0)
x = Real("x")  # third centre is at (x, y)
y = Real("y")

# Orientation of each square as a unit vector (c_i, s_i) = (cos t_i, sin t_i).
c = [Real(f"c{i}") for i in range(3)]
sn = [Real(f"s{i}") for i in range(3)]
for i in range(3):
    s.add(c[i] * c[i] + sn[i] * sn[i] == 1)
    # A square is invariant under a 90-degree rotation, so WLOG each orientation
    # angle lies in [0, 90), i.e. (c_i, s_i) is in the first quadrant.  This is a
    # sound symmetry reduction that greatly shrinks the search space.
    s.add(c[i] >= 0)
    s.add(sn[i] >= 0)

# The two orthonormal edge directions of square i.
u = [(c[i], sn[i]) for i in range(3)]
v = [(-sn[i], c[i]) for i in range(3)]

# Centres.
C = [(RealVal(0), RealVal(0)), (w, RealVal(0)), (x, y)]


def vertices(k):
    """The four corners of square k: centre +/- (1/2)u +/- (1/2)v."""
    cx, cy = C[k]
    ux, uy = u[k]
    vx, vy = v[k]
    return [
        (cx + half * (su * ux + sv * vx), cy + half * (su * uy + sv * vy))
        for su in (1, -1)
        for sv in (1, -1)
    ]


V = [vertices(k) for k in range(3)]

# ---------------------------------------------------------------------------
# Domain constraints
# ---------------------------------------------------------------------------
s.add(w > 0)
s.add(w >= 1)        # |C1 - C0| = w >= 1
s.add(x >= 0)        # 0 <= x
s.add(2 * x <= w)    # x <= w/2
s.add(y >= 0)        # 0 <= y
s.add(y * w < 1)     # y < 1/w   (w > 0, so multiply through)

# Triangle A=(0,0), B=(w,0), C=(x,y) must be NON-OBTUSE (a hypothesis of the
# center-area lemma).  All three angles <= 90 degrees:
#   angle at A:  AB . AC >= 0  <=>  w*x >= 0      (covered by x >= 0)
#   angle at B:  BA . BC >= 0  <=>  w*(w-x) >= 0  (covered by x <= w/2 <= w)
#   angle at C:  CA . CB >= 0  <=>  x^2 + y^2 >= w*x
# Equivalently, C lies on/outside the circle with diameter AB.
s.add(x * x + y * y >= w * x)

# Pairwise centre distances >= 1  (redundant, but requested).
s.add(x * x + y * y >= 1)                          # |C2 - C0| >= 1
s.add((x - w) * (x - w) + y * y >= 1)              # |C2 - C1| >= 1
# |C1 - C0| = w >= 1 already asserted above.

# Derived bound: the constraints above already force w < sqrt(2).  Eliminating
# x and y from  x^2+y^2 >= 1,  x^2+y^2 >= w*x,  y < 1/w,  0 <= x <= w/2  gives
# the necessary condition  1 - sqrt(w^2 - 1) > 0,  i.e.  w^2 < 2.  This is
# therefore redundant (it cannot change sat/unsat), but compactifying w to
# [1, sqrt(2)) helps the solver a great deal.
s.add(w * w < 2)


# ---------------------------------------------------------------------------
# Interior-disjointness via separating axes
# ---------------------------------------------------------------------------
def separated_along(n, i, j):
    """Squares i and j have disjoint interiors when projected onto axis n.

    Purely polynomial: "i below j" means every vertex of i projects onto n at
    or below every vertex of j (and symmetrically for "j below i").  Touching
    (projections meeting at a point) is allowed.
    """
    pi = [dot(n, p) for p in V[i]]
    pj = [dot(n, p) for p in V[j]]
    i_below_j = And([a <= b for a in pi for b in pj])
    j_below_i = And([b <= a for a in pi for b in pj])
    return Or(i_below_j, j_below_i)


def interior_disjoint(i, j):
    axes = [u[i], v[i], u[j], v[j]]
    return Or([separated_along(n, i, j) for n in axes])


s.add(interior_disjoint(0, 1))
s.add(interior_disjoint(0, 2))
s.add(interior_disjoint(1, 2))

# ---------------------------------------------------------------------------
# Solve
# ---------------------------------------------------------------------------
result = s.check()
print(result)
if result == sat:
    print("Found a configuration (lemma counter-example exists):")
    print(s.model())
elif result == unsat:
    print("unsat: no such configuration exists (the lemma holds here).")
else:
    print("unknown: Z3 gave up (timeout or incompleteness).")
