# S17 core stress proof target

This note records the exact theorem target extracted from the current
`S_max(4.6,4.6)` near-miss stress certificate.

## Verified finite certificate

The certificate is:

```bash
continuity-work/certificates/s17-4p6-core-stress.json
```

It is verified by:

```bash
python continuity-work/scripts/verify_s17_core_stress_certificate.py \
  --certificate continuity-work/certificates/s17-4p6-core-stress.json \
  --out build/search/s17-core-stress-certificate-verify.json
```

The verifier reports `ok: true`.  The exact conclusion is:

- the 15-core uses the structured orientation model encoded by the verifier;
- the common tilted angle satisfies `0 <= t = tan(theta/2) <= 1`;
- the 13 selected signed pair and boundary margins are all nonnegative;
- then no such structured signed-margin chart can contain a valid packing,
  because a nonnegative stress-weighted sum of those margins equals a strictly
  negative rational objective.

The objective sign check is exact: the numerator is negative on the interval
after splitting into `2` Bernstein parts, with signed worst coefficient
`21/8`, and the denominator is positive with worst coefficient `105`.
The identity check cancels all `x_i` and `y_i` coordinates for the 15 core
squares and verifies the objective identity exactly.

## Support rows

The nonnegative rows used by the stress are:

| row | kind | data |
| ---: | --- | --- |
| 0 | pair | `0-1`, axis `L.v`, projection sign `-1` |
| 1 | pair | `1-7`, axis `L.v`, projection sign `-1` |
| 2 | pair | `3-4`, axis `R.u`, projection sign `-1` |
| 3 | pair | `4-12`, axis `R.u`, projection sign `-1` |
| 4 | pair | `7-8`, axis `R.v`, projection sign `-1` |
| 5 | pair | `8-13`, axis `R.v`, projection sign `-1` |
| 6 | pair | `12-14`, axis `L.u`, projection sign `-1` |
| 7 | pair | `13-14`, axis `L.u`, projection sign `1` |
| 8 | boundary | square `0`, side `top` |
| 9 | boundary | square `3`, side `top` |
| 10 | boundary | square `4`, side `right` |
| 11 | boundary | square `7`, side `left` |
| 12 | boundary | square `13`, side `bottom` |

All stress coefficient numerators are nonnegative on `0 <= t <= 1`; the only
row with positive Bernstein slack at the numerator level is row `12`, with
worst coefficient `21/128`.  The remaining rows are allowed to touch zero at
an endpoint.

## Reduction target

The formal proof target is now cleanly split.

1. Prove the exact stress lemma for the structured signed chart above.  This is
   a finite algebra theorem over `0 <= t <= 1`, and the verifier already gives
   the rational data needed for a Lean/prose proof.
2. Prove a chart-entry lemma: any valid 17-square contained packing in side
   `4.6` that survives the weighted-cell/global reduction has a 15-square core
   that can be relabelled into this structured orientation model, with the
   selected signed pair and boundary margins nonnegative.
3. Prove the global reduction: every possible 17-square contained packing in
   side `4.6` either is eliminated by the weighted-cell obstruction, enters
   this stress chart, or enters a separately certified chart.

The saved search evidence supports item 2 for the competitive basin: the
near-miss audit finds `95` saved candidates within RMS `0.01` of the anchor,
and all `95` pass the current chart test.  The top target-side near-misses have
anchor RMS at most about `3.3e-6`.

## Current gap

The exact stress certificate is not yet a proof of `S_max(4.6,4.6) < 17`.
It rules out one structured signed chart.  The missing step is not algebra in
that chart; it is a certified reduction from arbitrary surviving packings to
this chart, or to a finite list of similarly certified charts.
