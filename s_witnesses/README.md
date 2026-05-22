# Contained-Square Witnesses

This directory stores persistent witnesses and source metadata for lower bounds
on `S_max(a,b)`, the maximum number of interior-disjoint unit squares wholly
contained in an `a` by `b` rectangle.

`kingbird/` contains the imported square-in-square records from
<https://kingbird.myphotos.cc/packing/squares_in_squares.html> for side length
at most `5`.

`literature_thresholds.csv` stores standalone published lower bounds for the
square-in-square threshold `s(n)`.  These rows do not provide witnesses; they
only give upper bounds for `S_max(t,t)` at grid side lengths strictly below the
recorded threshold.

`unavoidable_inputs/` and `unavoidable/` contain inputs and checked
certificates for finite unavoidable point sets.  A valid unavoidable
certificate with `k` points in an `a` by `b` rectangle is imported as
`S_max(a',b') <= k` for grid rectangles with `a' < a` and `b' < b`.
