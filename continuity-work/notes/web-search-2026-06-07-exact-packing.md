# Web Search: Exact Packing, Piercing, and Validation Leads

Search date: 2026-06-07.

This is a second focused literature pass for the continuity project.  The
previous `web-search-2026-06-07.md` pass checked algebraic branch control,
semialgebraic optimization, and hard-particle topology.  This pass was aimed
at more concrete square-packing literature: exact small cases, rectangle
bounds, unavoidable or piercing methods, and rigorous computational
certification.

## Questions

1. Is there a known theorem close to continuity of the rectangle threshold
   functions `\mathcal T_k(a)`?
2. Is the "fixed contact graph gives a polynomial root" phenomenon documented
   in a way that transfers to fixed-width rectangles?
3. Are unavoidable-set, piercing, or validated-computation methods likely to
   replace the current local squeeze/stress proof?

## Searches Run

Representative queries:

```text
packing equal squares in a square 17 squares polynomial contact graph
minimum square containing 17 equal squares polynomial root contact graph
Packing Unit Squares in a Rectangle Friedman
unit squares rectangle packing Erich Friedman
congruent squares polynomial packing contact graph
square packing contact graph algebraic
Packing 10 or 11 Unit Squares in a Square Stromquist
Efficient Packing of Unit Squares in a Square Kearney Shiu
On optimal piercing of a square unit square packing
unavoidable set unit squares packing
rigorous verification packing unit squares interval arithmetic
interval arithmetic unit squares packing square
```

## Findings

### 1. No direct continuity theorem turned up

The search again found no result that appears to imply left-continuity, or full
continuity, of `\mathcal T_k(a)` for rotated unit-square center packings in
rectangles.

The nearest exact rectangle paper is Nagamochi's "Packing Unit Squares in a
Rectangle".  It gives a global upper bound on how many unit squares fit in
rectangles just below a prescribed `a x b`, and then derives lower bounds for
the square-in-square function `s(N)`.  This is relevant background, but it is
not a parameter-continuity theorem and it does not address local inactive
branch walls.

### 2. The classical exact literature supports obstruction methods, not graph
enumeration

Friedman's survey, Kearney--Shiu, Stromquist, and Bentz all reinforce the same
lesson:

- many exact square-in-square results are proved by carefully chosen
  unavoidable or almost-unavoidable sets;
- special small cases require tailored geometric arguments;
- the known exact results are sparse relative to the apparent number of
  contact patterns;
- the successful proofs are closer to "force every packing into one of a few
  geometric traps" than to solving every contact graph.

This lines up with the current chapter's direction.  We should keep using the
semialgebraic branch material to locate possible walls, but the proof of
continuity should still try to rule out a geometric obstruction, not enumerate
all active graphs.

### 3. The fixed-contact polynomial-root question has the expected answer, but
only after refining the data

The square-in-square catalogues are strong evidence for algebraic side-length
branches once enough active equations have been selected.  However, the search
did not find a clean theorem saying that a bare contact graph alone determines
a polynomial for the optimum.  The natural formulation remains the one already
in the TeX:

- fixed active chart/type gives a semialgebraic feasible set in `(a,b)`;
- regular one-dimensional lower-boundary pieces are algebraic/Nash branches;
- for algebraic fixed width `a`, an isolated branch height is algebraic;
- for symbolic `a`, the branch height is algebraic over `\mathbb Q(a)`.

The useful warning is that "contact graph" should not be used as the formal
datum unless it includes enough side-axis, boundary, orientation, and
active-inequality data to cut out the relevant semialgebraic branch.

### 4. Piercing/unavoidable-set papers may be useful for global lower bounds

The "optimal piercing of a square" line is close to the unavoidable-set
tradition.  It studies how many points are needed to hit every possible unit
square in a container, and explicitly connects this to lower bounds for
packing unit squares in the smallest square.

This is worth keeping as a citation lead, especially for global lower-bound
chapters.  For the continuity project, its main value is methodological:
instead of chasing all packings, find a small obstruction certificate whose
failure forces a controlled residual case.

I do not currently see a direct way to turn piercing numbers into
left-continuity of `\mathcal T_k`; piercing is a static hitting problem, while
the jump-wall question is about whether a limiting packing can be squeezed
left in width without losing its height slack.

### 5. Validated computation is a possible later tool, not the next proof move

Montanher--Neumaier--Markot--Domes--Schichl solve a small rotated-square
packing problem in a circle using interval branch-and-bound, tiling
constraints, and rigorous enclosures.  The useful lesson is not that we should
launch a broad search.  It is that, if the stress analysis eventually reduces
to a small finite list of survivor motifs, interval methods could certify
infeasibility or isolate exact configurations.

The computational warning is also clear: even for three squares in a circle,
the proof needs symmetry breaking and carefully designed subproblems.  This
supports using computation only after the local proof has produced a small
target family.

### 6. Complexity results are guardrails

Recent hardness work on packing axis-aligned unit squares into simple
orthogonal polygons is not directly about rectangles or rotated squares.
Still, it is another warning against expecting a general contact-pattern atlas
to be a pleasant route.  The continuity problem has special structure:
identical squares, rectangular container, center threshold, and local
one-parameter perturbation.  The proof should exploit that special structure.

## Consequence for the Current Strategy

This pass does not change the main proof strategy.  It makes the current split
look more justified:

1. Use semialgebraic geometry only for compactness, finite branch control, and
   algebraic wall data.
2. Use min-type/Farkas/stress language for the local obstruction at a
   candidate jump.
3. Avoid bare contact-graph enumeration except as a source of examples.
4. Consider piercing/unavoidable-set ideas only if they can be converted into
   a small residual obstruction certificate.
5. Save interval computation for later, after the stress reductions have
   produced a very small family of motifs.

## Sources Worth Revisiting

- Erich Friedman, "Packing Unit Squares in Squares: A Survey and New Results",
  Electronic Journal of Combinatorics, Dynamic Survey DS7.
  <https://www.combinatorics.org/ojs/index.php/eljc/article/view/DS7>
- Hiroshi Nagamochi, "Packing Unit Squares in a Rectangle", Electronic Journal
  of Combinatorics 12(1), R37 (2005).
  <https://www.combinatorics.org/ojs/index.php/eljc/article/view/v12i1r37>
- Michael J. Kearney and Peter Shiu, "Efficient Packing of Unit Squares in a
  Square", Electronic Journal of Combinatorics 9(1), R14 (2002).
  <https://eudml.org/doc/122003>
- Walter Stromquist, "Packing 10 or 11 Unit Squares in a Square", Electronic
  Journal of Combinatorics 10(1), R8 (2003).
  <https://www.combinatorics.org/ojs/index.php/eljc/article/view/v10i1r8>
- Wolfram Bentz, "Optimal Packings of 13 and 46 Unit Squares in a Square",
  Electronic Journal of Combinatorics 17(1), R126 (2010).
  <https://www.combinatorics.org/ojs/index.php/eljc/article/view/v17i1r126>
- Bojan Basic and Anna Slivkova, "On optimal piercing of a square", Discrete
  Applied Mathematics 247 (2018), 242--251.
  <https://www.sciencedirect.com/science/article/pii/S0166218X18301471>
- Tiago de Morais Montanher, Arnold Neumaier, Mihaly Markot, Ferenc Domes, and
  Hermann Schichl, "Rigorous packing of unit squares into a circle", Journal
  of Global Optimization 73(3), 547--565 (2019).
  <https://ucrisportal.univie.ac.at/en/publications/rigorous-packing-of-unit-squares-into-a-circle/>
- Mikkel Abrahamsen and Jack Stade, "Hardness of Packing, Covering and
  Partitioning Simple Polygons with Unit Squares", FOCS 2024 accepted paper.
  <https://focs.computer.org/2024/accepted-papers-with-abstracts/>
