# Alternating edge-chain dual certificate

This note records the proof-mined principle behind the six-center line-SAT
certificates at `0.67 x 3.72`, `0.66 x 3.77`, and `0.65 x 3.82`.

Consider a vertically ordered chain of square centers whose horizontal
displacements alternate in sign

```text
+d_0, -d_1, +d_2, -d_3, ...
```

after possibly reflecting the strip, with `0 <= d_i <= w`.  This is the
configuration forced by a left/right side chain in a width-`w` strip.  The
individual separating-axis formulas are not monotone in `d_i`, so the proof
must handle the full interval `0 <= d_i <= w`; it is not enough to check only
the endpoint displacement.

For a square orientation `theta`, define

```text
P_w(theta) = (1 - w cos(theta)) / sin(theta)
S_w(theta) = (1 - w sin(theta)) / cos(theta).
```

For `g` adjacent gaps, let `p = ceil(g/2)` and `q = floor(g/2)`, and set

```text
Z_g(w) = min_theta p P_w(theta) + q S_w(theta).
```

The proof target is that every alternating side chain with `g` gaps and
`0 <= d_i <= w` has vertical span at least `Z_g(w)`.  Equality is achieved, in
the limiting edge-to-edge case, by the common-orientation alternating-axis
zigzag.

The useful proof certificate is a telescoping dual.  Normalize all square
orientations to `[0, pi/2]`.  Fix a candidate minimizer `theta`, and choose
numbers

```text
lambda_0 = lambda_g = 0
lambda_{i+1} = lambda_i - B_i'(theta)
```

where `B_i` is `P_w` on even steps and `S_w` on odd steps.  If `theta` is an
interior stationary point of `sum_i B_i`, then `lambda_g = 0`.

For each adjacent step, it is enough to prove the two-angle inequality

```text
gap_i(alpha, beta)
  + lambda_{i+1} (beta - theta)
  - lambda_i (alpha - theta)
  >= B_i(theta),
```

for every separating-axis branch of the two squares, every
`alpha,beta in [0,pi/2]`, and every signed displacement of the appropriate sign
with magnitude at most `w`.  Here `gap_i` is the vertical gap forced by that
particular separating-axis branch.  Because the actual adjacent squares must
separate on at least one branch, proving the inequality for every branch gives
it for the branch chosen by the packing.  Summing over the chain telescopes the
lambda terms:

```text
sum_i [lambda_{i+1}(alpha_{i+1}-theta) - lambda_i(alpha_i-theta)] = 0,
```

since `lambda_0=lambda_g=0`.  The total vertical span is therefore at least
`sum_i B_i(theta)=Z_g(w)`.

The helper binary `certify-alternating-chain` interval-certifies these
two-angle inequalities with `--dual-theta`, `--dual-lambdas`, and
`--dual-check-all-branches`; the important side-chain runs also pass
`--dual-dx-interval`, so the local inequalities are checked uniformly over
`0 <= d_i <= w`.  The diagnostic script
`scripts/analyze_alternating_chain_threshold.py --dual-data` prints the
corresponding theta/lambda data.

For fully alternating six-center chains (`g = 5`) at the current SAT-frontier
widths, the all-branch dual certificate proves:

```text
w=0.67: Z_5(w) = 3.720714706213 > 3.72
w=0.66: Z_5(w) = 3.770512714818 > 3.77
w=0.65: Z_5(w) = 3.820271579287 > 3.82
```

This does not by itself classify every line-cell survivor: some side sequences
contain same-side adjacent pairs.  It does, however, replace the hard
orientation part of the proof with a reusable one-dimensional threshold plus
finite two-angle interval certificates.

## From line cells to side chains

For the line-SAT survivors in these rows, the remaining reduction is also
simple.  Sort the selected center boxes by height.  If some y-intervals overlap,
check every total order consistent with the strict y-interval partial order.
For each possible order, the side sequence gives a lower bound on the total
vertical span:

* each maximal alternating run with `g` adjacent side changes contributes
  `Z_g(w)`, where `w` is the full strip width;
* each adjacent pair not inside such a run contributes
  `sqrt(1 - d^2)`, where `d` is the maximum possible horizontal separation of
  the two center boxes.

The proof is just additivity over disjoint adjacent gaps.  The alternating
runs use the dual certificate above; all other adjacent gaps, including
same-side pairs and interior `?` cells, use the center-distance condition.  A
subset is impossible only if the minimum lower bound over all consistent
orders exceeds its available y-span.

The helper script `scripts/analyze_line_sat_side_chains.py` applies this
reduction to stored line-SAT JSON.  On the current six-center rows it reports:

```text
0.67 x 3.72: sides RLRLRL, lower 3.720714706213 > 3.72
0.66 x 3.77: sides LRLRLR, lower 3.770512714818 > 3.77
0.65 x 3.82: sides ?RLRL?, lower 4.067145136412 > 3.82
```

Thus `0.67 x 3.72` and `0.66 x 3.77` reduce directly to the `g=5`
alternating-chain certificate.  The stored `0.65 x 3.82` side-chain lazy-cut
survivor reduces to a `g=3` alternating run plus two elementary center-distance
gaps:

```text
center-gap ?R: 0.887918915217
Z_3(0.65):   2.291307305978
center-gap L?: 0.887918915217
```

The older orientation-cell survivor for the same row had side sequence
`RLRLRR` and reduces similarly to a `g=4` alternating run plus one elementary
same-side center-distance gap:

```text
Z_4(0.65): 3.056854249492
same-side: 0.981784090317
```

For four-center strip rows, the same scalar threshold appears with `g=3`, but
the atlas source uses the stronger `certify-four-strip` theorem instead.  That
certificate orders the four centers by height and checks all side-vertex
patterns, so it does not need a prior line-SAT reduction to an alternating
left/right side sequence.  The direct source currently records certified
frontier endpoints through `0.66 x 2.26`.
