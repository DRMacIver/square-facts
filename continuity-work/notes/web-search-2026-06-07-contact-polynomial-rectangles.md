# Web Search: Contact Types, Polynomial Branches, and Rectangles

Search date: 2026-06-07.

Question prompting this pass: for a fixed contact graph and fixed rectangle
width, is the least rectangle height for that contact graph a root of a
polynomial, analogously to the polynomial-root side lengths recorded for some
unit-square-in-square packings?

## Short Answer

Yes, but only after refining "contact graph" to a full finite active chart.
For a bare graph, the statement is too coarse: the same graph may have many
side-axis choices, boundary contacts, support signs, tangencies, flexes, and
singular endpoints.  For a fixed active chart, the feasible set is
semialgebraic.  Therefore the chart value function is semialgebraic in the
rectangle dimensions.  In particular:

- if the width `a` is algebraic and a fixed chart has a unique least height
  `b`, then `b` is algebraic over `Q(a)`;
- equivalently, for symbolic `a`, regular isolated branches should satisfy
  some nonzero relation `P(a,b)=0`, after eliminating center and orientation
  variables;
- on intervals, one should expect finitely many algebraic branches and lower
  envelopes, not one graph-only polynomial.

This is probably useful exposition and bookkeeping, but it is not a continuity
proof.  Semialgebraic lower envelopes can still have one-sided jumps at branch
walls unless the inactive-minimizer/squeeze obstruction is ruled out
geometrically.

## What The Literature Supports

1. Friedman records the standard unit-square-in-square problem and emphasizes
   how few exact optima are known.  The survey also records many algebraic
   construction motifs and several rectangle-derived square constructions.
   It is a useful citation for the square-packing background, but not a direct
   theorem about parametric rectangle thresholds.

2. The current Ellsworth/Friedman catalogue gives the concrete phenomenon the
   question points to: it records polynomial-root side lengths for many known
   square packings when exact forms are available.  Examples include a
   degree-8 polynomial for the best-known `s(11)` packing and a degree-18
   polynomial for the Bidwell `s(17)` packing.  This is evidence for fixed
   active-type algebraic reconstruction, not for a graph-only theorem.

3. Stromquist's 2003 paper is a useful warning about restricted orientation
   classes.  He proves `s(10)=3+sqrt(1/2)`, gives a lower bound for `s(11)`,
   and analyzes the special case where orientations are restricted to `0` or
   `45` degrees.  This is exactly the kind of finite chart restriction where
   polynomial/algebraic expressions naturally appear.

4. Basu's real algebraic geometry survey is the right general reference for
   the formal tool: effective quantifier elimination over the reals and
   semialgebraic sets.  In our language, a fixed side-axis chart is a finite
   Boolean combination of polynomial equalities and inequalities in center,
   orientation, width, and height variables.  Projection to `(a,b)` is
   semialgebraic.

5. Abrahamsen--Miltzow--Seiferth show that broad two-dimensional packing
   problems with rotations are `exists R`-complete.  This is not a direct
   result about congruent unit squares, but it is strong evidence against
   expecting a tame graph-only algorithmic classification.  Once rotations
   enter, packing feasibility is naturally expressed through real polynomial
   constraints.

6. Lubachevsky--Graham's variable-aspect-ratio circle-packing work is an
   adjacent model for optimizing over rectangles whose aspect ratio is not
   fixed in advance.  It reinforces that variable rectangles are a standard
   packing object, but the circle setting is smoother and its regular
   hexagonal families do not transfer directly to rotated squares.

7. Dewar's contact-count paper for oriented squares is not directly about our
   congruent-square rectangle thresholds, because it treats homothetic
   packings and generic side-length relations.  Still, it is useful as a
   reminder that contact graphs of squares have algebraic/genericity
   structure, and that equal unit squares are highly nongeneric.

## Proposed Local Lemma

For use in the continuity notes, a precise lemma should avoid overclaiming:

> Fix `k` and fix a full active side-axis/boundary chart `C` for `k` labelled
> unit squares, including which separating axes certify non-overlap, which
> pairs are tight, which boundary inequalities are tight, and which orientation
> signs/charts are used.  Let `F_C` be the set of pairs `(a,b)` for which there
> is a packing in `R_{a,b}` realizing chart `C`.  Then `F_C` is
> semialgebraic over `Q`.  If, for an algebraic width `a0`, the fiber has a
> least height `b0` uniquely determined by this chart, then `b0` is algebraic
> over `Q(a0)`.  On any compact parameter interval, the chart frontier is a
> finite union of semialgebraic arcs and points, and after stratification the
> one-dimensional regular arcs are algebraic branches.

This lemma is enough to justify "piecewise algebraic branch" language.  It
does not imply continuity of `T_k`, because `T_k` is a lower envelope over
many charts and over cardinalities, and the bad case is precisely a branch
wall with slack height.

## Consequence For Proof Strategy

This search reinforces the current split:

- use semialgebraic branch control to justify compactness, finite active
  charts, algebraic witnesses, and branch-wall language;
- do not try to enumerate contact graphs;
- prove continuity by excluding inactive width minimizers, using stress and
  local squeezing.

The polynomial-root analogy is a good explanatory paragraph near the
semialgebraicity section, but it is not a promising replacement for the
geometric obstruction work.

## Sources Checked

- Erich Friedman, "Packing Unit Squares in Squares: A Survey and New Results",
  Electronic Journal of Combinatorics, Dynamic Survey DS7.
  https://www.combinatorics.org/files/Surveys/ds7/ds7v5-2009/ds7-2009.html
- David Ellsworth, "Squares in Squares", based on Erich Friedman's catalogue.
  https://kingbird.myphotos.cc/packing/squares_in_squares.html
- Walter Stromquist, "Packing 10 or 11 Unit Squares in a Square", Electronic
  Journal of Combinatorics 10(1), R8 (2003).
  https://www.combinatorics.org/ojs/index.php/eljc/article/view/v10i1r8
- Saugata Basu, "Algorithms in Real Algebraic Geometry: A Survey".
  https://arxiv.org/abs/1409.1534
- Mikkel Abrahamsen, Tillmann Miltzow, and Nadja Seiferth, "Framework for
  exists R-Completeness of Two-Dimensional Packing Problems".
  https://arxiv.org/abs/2004.07558
- Boris D. Lubachevsky and Ronald Graham, "Dense Packings of Congruent Circles
  in Rectangles with a Variable Aspect Ratio".
  https://arxiv.org/abs/math/0405148
- Sean Dewar, "How many contacts can exist between oriented squares of various
  sizes?"
  https://arxiv.org/abs/2210.10422
