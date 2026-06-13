# S17 4.6 Core Stress Certificate Target

This note records the current proof target for excluding the dominant
`S_max(4.6,4.6) >= 17` near-miss basin.  It is based on scratch artifacts under
`build/search/`, especially:

- `core15-fixed-support-stress-first-quadrant-with-opt.json`;
- `core15-fixed-support-rational-check.json`;
- `s17-nearmiss-signatures-deficit0p02-tol1e-5-anchor-full.json`.

The artifacts are numerical/search evidence, not committed certificates.  The
point of this note is to identify the small certificate that should be made
rigorous next.

## Dominant Near-Miss

The best saved 17-square candidate is
`build/search/nonsmooth-pair-ascent-s17-iter.json`, with minimum margin
approximately `-0.014508245563070288`.  Its geometry consists of:

- a locked 15-square core;
- two appendage squares;
- eight axis-aligned or nearly axis-aligned core squares;
- seven core squares at a common tilted angle near `0.879833293344`.

Deleting the two appendages leaves the same minimum deficit, so the obstruction
is entirely in the 15-square core.

An anchored scan of saved 17-square outputs with deficit cutoff `0.02` found
`103` candidate files and `56` coarse contact clusters.  After optimal
assignment to the best near-miss, all stored candidates were within RMS
distance `0.0183`, and `95` were within RMS distance `0.01`.  The first more
visibly different angle-pattern basin in this scan had deficit about `0.0188`,
substantially worse than the dominant `0.014508` basin.

## Fixed-Support Stress

For the structured 15-core sign chart, the current stress certificate uses the
following 13 selected inequalities.  Pair labels use the selected separating
axis from the left (`L`) or right (`R`) square frame.

| kind | square(s) | side/axis | coefficient at observed angle |
| --- | --- | --- | --- |
| pair | `0,1` | `L.v` | `0.050926085125417714` |
| pair | `1,7` | `L.v` | `0.050926085125417686` |
| pair | `3,4` | `R.u` | `0.07446891720175057` |
| pair | `4,12` | `R.u` | `0.09663348304710545` |
| pair | `7,8` | `R.v` | `0.07991167976469597` |
| pair | `8,13` | `R.v` | `0.07991167976469592` |
| pair | `12,14` | `L.u` | `0.09663348304710541` |
| pair | `13,14` | `L.u` | `0.09663348304710544` |
| boundary | `0` | `top` | `0.05092608512541771` |
| boundary | `3` | `top` | `0.07446891720175056` |
| boundary | `4` | `right` | `0.06158254961118478` |
| boundary | `7` | `left` | `0.061582549611184756` |
| boundary | `13` | `bottom` | `0.12539500232716824` |

For each fixed tilted angle in the first-quadrant structured sign chart, this
support solves the center-cancellation equations with nonnegative
coefficients, normalized to sum to `1`.  Therefore, if all 13 selected margins
were nonnegative, their stress-weighted sum would have to be nonnegative.
Numerically the remaining constant term is instead strictly negative across
the chart.

## One-Variable Check

After substituting `t = tan(theta/2)`, the fitted objective is a
quartic-over-quartic rational function on `0 <= t <= 1`.  The numerator and
denominator currently recorded by the scratch checker are:

```text
N(t) =
  -0.042944785277340726
  -0.08588957055447122 t
  +0.7730061349893445 t^2
  -1.2024539877576532 t^3
  +0.3865030674888577 t^4

D(t) =
  0.6441717791601121
  +1.0736196319310247 t
  +0.4294478528002692 t^2
  +0.214723926359566 t^3
  +0.21472392641790772 t^4
```

The root/critical-point check gives:

- maximum of `N(t)/D(t)` on `[0,1]`: about `-0.01413593496709553`;
- minimum denominator value: about `0.6441717791601121`;
- numerator has no roots in `[0,1]`;
- denominator has no roots in `[0,1]`.

The Bernstein sign check is more certificate-shaped:

- coefficient nonnegativity and denominator positivity pass on the whole
  interval, up to roundoff (`-2.9e-15`);
- objective negativity and denominator positivity pass after splitting
  `[0,1]` into two equal subintervals;
- the worst signed Bernstein lower bound for objective negativity after the
  split is about `0.01610429447902606`.

## Certificate Gap

The remaining local work is to replace the floating fitted rational functions
with an interval or exact derivation from the 13 cancellation equations.  The
desired certificate should include:

- the 13 selected inequalities and sign-chart assumptions;
- interval enclosures for the stress coefficients as rational functions of
  `t`;
- a proof that the coefficient functions are nonnegative on `0 <= t <= 1`;
- a proof that the weighted constant term is strictly negative on `0 <= t <= 1`;
- a check that the selected pair axes and boundary formulas are valid
  throughout the motif chart.

The remaining global work is separate: prove that any valid 17-square packing
surviving the weighted necessary-point obstruction must enter this structured
15-core motif chart, or produce analogous stress cuts for every other survivor
chart.
