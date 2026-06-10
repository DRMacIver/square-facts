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

The same directories also hold *weighted* unavoidable sets, where each point
carries a positive rational weight `weight_num / denominator` and every unit
square contained in the rectangle must hold total weight at least `1`.  A
valid `weighted_unavoidable_set_v1` certificate is imported as
`S_max(a',b') <= floor(total weight)` for grid rectangles strictly below the
certified rectangle.  Weighted inputs are produced by
`scripts/weighted_unavoidable_lp.py` plus
`scripts/rationalize_weighted_unavoidable.py` and checked by the
`certify-weighted-unavoidable` interval tool.
