# Web Search: Related Literature Reconnaissance

Search date: 2026-06-07.

This pass was prompted by the question of whether a broader literature search
would help the continuity project.  I focused on sources that might replace
local case analysis: exact square-packing reconstruction, rectangle variants,
fixed-contact rigidity, hard-particle configuration spaces, jamming tests, and
validated or complexity-theoretic guardrails.

## Queries

Representative searches:

```text
"packing unit squares" rectangle exact polynomial contact graph
"fixed contact graph" packing squares polynomial root
"optimal packings" "17" "unit squares" "polynomial"
"rectangle packing" "real algebraic" rotations squares
"configuration spaces" "hard squares" rectangle packing
"Min-type Morse theory" configuration spaces hard spheres packing
"jammed" "packing" contact graph polynomial map rigidity disks
"tensegrity" "packing" "self stress" "jamming"
```

## Main Takeaway

The search was useful, but it did not reveal a theorem that would settle
continuity of the threshold functions.  The strongest outside support is for
the proof architecture already emerging:

- use active charts and semialgebraic geometry for branch bookkeeping;
- use min-type, stress, and jamming language for candidate jump walls;
- avoid bare contact-graph enumeration;
- reserve interval or symbolic computation for small survivor motifs, not for
  a global atlas of packings.

## Sources and Usefulness

### Exact square-packing reconstruction

David Ellsworth's current "Squares in Squares" catalogue, based on Friedman's
collection, is the closest match to the user's polynomial-root example.  It
records exact expressions or polynomial roots for many best-known packings:
for example `s(11)` as a degree-8 root and `s(17)` as a degree-18 root.  The
page is especially useful as evidence about practice, not as a proof of
optimality for every entry.

Source:
<https://kingbird.myphotos.cc/packing/squares_in_squares.html>

Ellsworth's "Analytic Minimization of Underdetermined Nonlinear Systems" is
more directly relevant to our active-chart question.  It describes choosing
contact equations, treating the enclosing side length and angles/slopes as
variables, and adding Jacobian determinant conditions when the contact
equations leave a positive-dimensional family.  This is essentially a
hands-on KKT/singular-frontier method for finding algebraic candidates.

Use for us: cite as a concrete analogue of the fixed-chart algebraic branch
picture, while being clear that it is computational practice rather than a
published theorem.

Source:
<https://kingbird.myphotos.cc/packing/squares_in_squares__analytic_minimization.html>

Erich Friedman's survey remains the best standard entry point for the
square-in-square literature and construction motifs.  It emphasizes how many
good packings are built from diagonal strips, off-center strips, and mixed
angle patterns, and notes that the best known `s(17)` packing is the first
small example using three different angles.

Source:
<https://erich-friedman.github.io/papers/squares/squares.html>

### Rectangle-specific square packing

Nagamochi's "Packing Unit Squares in a Rectangle" is the closest classical
rectangle paper found.  It proves a global upper bound on the number of unit
squares packable in rectangles just below prescribed dimensions and derives
several square-in-square lower bounds.  It is relevant background for
rectangle parameters, but it is not a local continuity theorem and it does
not address center-threshold left squeezing.

Source:
<https://www.combinatorics.org/ojs/index.php/eljc/article/view/v12i1r37>

### Exact lower-bound methods

Kearney--Shiu's proof of `s(6)=s(7)=3` introduces a duality method.  Bentz's
proofs for `s(13)=4` and `s(46)=7` use non-avoidance and restricted-movement
lemmas: place test points/regions so that every unit square is forced into a
small number of geometric traps.  This is methodologically closer to our
"find a reusable obstruction certificate" approach than to contact-atlas
enumeration.

Sources:
<https://www.kurims.kyoto-u.ac.jp/EMIS/journals/EJC/Volume_9/PDF/v9i1r14.pdf>
<https://www.combinatorics.org/ojs/index.php/eljc/article/download/v17i1r126/pdf/>

### Min-type and hard-particle configuration spaces

Baryshnikov--Bubenik--Kahle develop min-type Morse theory for hard spheres in
a bounded region and identify mechanically balanced configurations as the
critical objects.  This is the strongest conceptual match for our jump-wall
certificates: the active clearances define a nonsmooth minimum, and a failed
one-sided squeeze should produce a balanced stress.

Source:
<https://arxiv.org/abs/1108.3061>

Alpert--Bauer--Kahle--MacPherson--Spendlove study hard squares in a
`p x q` rectangle and give a cubical cell complex homotopy equivalent to the
configuration space.  Their squares are axis-parallel and contained, so this
does not transfer directly to rotated center-threshold packings.  It is still
a useful boundary marker: rectangle hard-square configuration spaces can have
finite combinatorial models when the geometry has enough axis structure.

Source:
<https://arxiv.org/abs/2010.14480>

### Fixed-contact rigidity and jamming

Connelly--Gortler--Theran's sticky-disk rigidity paper is a useful analogue:
it studies packing spaces with a fixed contact graph, relates them to
framework rigidity, and applies the methods to jamming.  The generic-radius
disk hypotheses are different from congruent rotated squares, but the lesson
is relevant: the right object is not just a graph, but a fixed contact space
plus regularity and stress data.

Source:
<https://arxiv.org/abs/1809.02006>

Jamming-test literature gives another possible computational follow-up:
once a candidate wall packing is fixed, one can test for first-order
unjamming by linear constraints over active contacts.  I did not find a
square-specific theorem that removes our geometric work, but this supports
the existing Farkas/stress formulation.

### Complexity guardrails

Abrahamsen--Stade prove NP-hardness for packing axis-aligned unit squares into
simple orthogonal polygons.  This is not our rectangle problem, but it is a
warning against expecting a general packing atlas to be a clean route.
Similarly, `exists R`-style packing hardness results with rotations reinforce
that polynomial constraints are the natural language, while not providing a
continuity theorem.

Source:
<https://arxiv.org/abs/2404.09835>

## Consequences For The Continuity Project

1. The polynomial-root analogy is worth keeping, but it should be phrased as
   an active-chart theorem: fixed side-axis, boundary, sign, and active
   equality data cut out a semialgebraic set; regular isolated frontier
   points satisfy algebraic equations after elimination.  A bare contact graph
   is too coarse.

2. Literature support is strongest for a min-type stress certificate at a
   candidate jump wall.  This suggests improving exposition around the
   tautological clearance function and treating the current Farkas certificate
   as the mechanical-balance condition.

3. Exact-packing proofs suggest searching for small obstruction certificates,
   not enumerating all contact patterns.  The useful analogues are
   duality/non-avoidance lemmas and forced small regions.

4. Validated computation should wait until the stress reductions leave a short
   list of motifs.  The literature does not support launching a broad
   contact-graph or packing search as the next move.

5. No source found gives left-continuity of `T_k` directly.  The missing step
   remains geometric: rule out inactive width minimizers by producing a left
   squeeze or proving the resulting stress normal forms impossible.
